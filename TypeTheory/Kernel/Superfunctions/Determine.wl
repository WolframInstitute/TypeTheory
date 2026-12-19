(* ::Package:: *)

(*
TypeTheoryDetermine: whether a proposition is "Proved", "Refuted" with a counterexample, "Independent"
with models of it and of its negation, or "Undetermined", each certificate checked by the kernel.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryDetermine]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[determineResult]
PackageScoped[determineResolvedProposition]
PackageScoped[instantiateUniversalCore]
PackageScoped[negatedInstanceTerm]
PackageScoped[tryBooleanCounterexample]
PackageScoped[tryNumericCounterexample]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryDetermine::usage = "TypeTheoryDetermine[proposition] determines whether proposition is \"Proved\", \"Refuted\", \"Independent\" or \"Undetermined\" in the default environment, returning an Association with kernel-checked certificates.\n\
TypeTheoryDetermine[proposition, environment] determines proposition in environment (a TypeTheoryEnvironment or library name).\n\
Options: Method -> Automatic (strictly offline heuristic; \"LLM\" or {\"Heuristic\", \"LLM\"} enables optional LLMFunction assistance), TimeConstraint -> 15, \"MaxModelSize\" -> 3, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."

determineResult::usage = "determineResult[status, surfaceTerm, proof, counterexample, witness, models, decidable, method, details] gives the Association TypeTheoryDetermine returns."
determineResolvedProposition::usage = "determineResolvedProposition[resolved, Hold[options]] searches the elaborated proposition given by resolveProposition."
instantiateUniversalCore::usage = "instantiateUniversalCore[environment, statement, values] gives the closed core statement with its leading universal binders instantiated at the core terms values."
negatedInstanceTerm::usage = "negatedInstanceTerm[environment, instance, universeParameters] gives the core proof term of the negation of the closed instance, decided by computation, or for an implication its premises decided true and its conclusion false; or a Failure."
tryNumericCounterexample::usage = "tryNumericCounterexample[environment, statement, negation, parameters, limit] tests small numeric instances and returns a checked refutation if one can be proved, together with the search evidence."
tryBooleanCounterexample::usage ="tryBooleanCounterexample[environment, universalCore, negatedStatement, universeParameters] refutes the universal statement over Booleans at a combination of their values that falsifies it, or gives a Failure."


(* ::Section:: *)
(*Options and Attributes*)


Options[TypeTheoryDetermine] = {
	Method -> Automatic,
	TimeConstraint -> 15,
	"MaxModelSize" -> 3,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

SetAttributes[TypeTheoryDetermine, HoldFirst]


(* ::Section:: *)
(*Function Definitions*)


TypeTheoryDetermine[proposition_, opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ determineProposition[HoldComplete[proposition], Automatic, Hold[opts]]

TypeTheoryDetermine[proposition_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ determineProposition[HoldComplete[proposition], environment, Hold[opts]]

SetAttributes[determineProposition, HoldFirst]

determineProposition[HoldComplete[proposition_], environmentSpec_, options_Hold] := Replace[
	resolveProposition[proposition, environmentSpec],
	resolved_Association :> determineResolvedProposition[resolved, options]
]

determineResolvedProposition[resolved_Association, Hold[opts___]] := Module[
	{environment = resolved["Environment"], coreStmt = resolved["CoreStatement"], uParams = resolved["UniverseParameters"],
	 surfaceTerm = resolved["SurfaceTerm"], methodOpt, timeBudget, maxModelSize, llmEval, progressOpt, compDecidable, negStmt},
	methodOpt = OptionValue[TypeTheoryDetermine, {opts}, Method];
	timeBudget = Replace[OptionValue[TypeTheoryDetermine, {opts}, TimeConstraint], Except[_?Positive] -> 15];
	maxModelSize = Replace[OptionValue[TypeTheoryDetermine, {opts}, "MaxModelSize"], Except[_Integer?Positive] -> 3];
	llmEval = OptionValue[TypeTheoryDetermine, {opts}, "LLMEvaluator"];
	progressOpt = OptionValue[TypeTheoryDetermine, {opts}, ProgressReporting];
	Block[{$superfunctionScale = superfunctionScale[timeBudget]}, withSuperfunctionProgress["TypeTheoryDetermine", progressOpt, timeBudget,
		reportProgress["Checking decidability...", 0.08];
		compDecidable = decidableInstanceQ[environment, coreStmt, uParams];
		negStmt = coreNegation[environment, coreStmt];
		Block[{$instanceEvidence = None}, determinePipeline[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable, methodOpt, timeBudget, maxModelSize, llmEval]]
	]]
]

(* The ordinary portfolio splits hypotheses and subtypes. Use the same
   budget to try a matching theorem on the unsplit goal first. *)
positivePortfolio::usage = "positivePortfolio[environment, statement, parameters, seconds] tries a direct instance of a theorem, then the ordinary proof search with the time left."

positivePortfolio[environment_, statement_, parameters_List, seconds_] := With[
	{started = AbsoluteTime[]},
	{direct = If[parameters === {}, theoremSpecialization[environment, statement, Automatic, seconds/4], None]},
	If[AssociationQ[direct], direct,
		enhancedProveCore[environment, statement, parameters, Max[0, seconds - (AbsoluteTime[] - started)]]
	]
]

determinePipeline[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, methodOpt_, timeBudget_, maxModelSize_Integer, llmEval_] := Module[
	{result, positive = None, positiveSlice = Infinity, positiveElapsed = 0},
	(* 1. Closed decision fast-path *)
	result = If[ compDecidable && ! MatchQ[weakHeadNormalForm[environment, <||>, coreStmt], _dependentFunctionType],
		reportProgress["Deciding closed proposition...", 0.15];
		tryDecideBoth[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable],
		None
	];
	If[ AssociationQ[result],
		result,

		(* 2. An instance can refute a universal statement or prove existence. *)
		result = Which[
			! useHeuristicQ[methodOpt] || deadlineExceededQ[], None,
			MatchQ[coreStmt, application[application[constantReference[HoldComplete[Exists], _], _], _lambdaAbstraction]],
				reportProgress["Looking for a witness...", 0.25];
				tryInstanceWitness[environment, coreStmt, uParams, surfaceTerm, compDecidable],
			MatchQ[weakHeadNormalForm[environment, <||>, coreStmt], _dependentFunctionType],
				reportProgress["Probing for counterexamples...", 0.25];
				tryQuickCounterexample[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable, remainingBudget[Min[2, timeBudget / 4]]],
			True, None
		];
		If[ AssociationQ[result],
			result,

			(* 3. Positive proof portfolio *)
			result = If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
				reportProgress["Running proof portfolio...", 0.45];
				(* the slice scales with TimeConstraint, 6 s at its default *)
				positiveSlice = remainingBudget[Min[budgetScaled[6], timeBudget / 2]];
				positiveElapsed = First[AbsoluteTiming[positive = positivePortfolio[environment, coreStmt, uParams, positiveSlice]]];
				positiveResult[environment, coreStmt, surfaceTerm, compDecidable, positive],
				None
			];
			If[ AssociationQ[result],
				result,

				(* 4. Negative proof portfolio *)
				result = If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
					reportProgress["Running refutation portfolio...", 0.62];
					Replace[negativePortfolio[environment, coreStmt, negStmt, uParams, remainingBudget[Min[budgetScaled[5], timeBudget / 3]]], {
						{neg_TypeTheoryProof, method_} :>
							determineResult["Refuted", surfaceTerm, neg, extractCounterexampleFromProof[environment, coreStmt, neg], None, None, compDecidable, method, <||>],
						_ -> None
					}],
					None
				];
				If[ AssociationQ[result],
					result,

					(* 5. Certified finite/concrete model independence for opaque signatures *)
					result = If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
						reportProgress["Searching concrete and finite independence models...", 0.78];
						tryModelIndependence[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable, maxModelSize],
						None
					];
					If[ AssociationQ[result],
						result,

						(* 6. Optional LLM tactic hint if Method includes "LLM" *)
						result = If[ useLLMQ[methodOpt],
							reportProgress["Querying LLMFunction for proof tactics...", 0.88];
							tryLLMDetermination[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable, llmEval, remainingBudget[timeBudget]],
							None
						];
						If[ AssociationQ[result],
							result,

							(* 6b. The positive portfolio again with the time left, where its slice ran out: the first
							   pass answers in its share what it can, and what is left of TimeConstraint proves the slow
							   ones, as the retry of TypeTheoryAssumptions does. That a prime divides Binomial[p, k + 1]
							   took 35 s of its 48 s slice at TimeConstraint -> 120 in one kernel and 49 s in the next,
							   and was then given up with 70 s left. A pass that used most of its slice ran out too,
							   where the time of a case or a split inside it ran out, which fails other than TimedOut:
							   absoluteValue[-x] == absoluteValue[x] two splits deep was undetermined after 10.8 s of
							   TimeConstraint -> 30 on a slow machine. *)
							result = If[ useHeuristicQ[methodOpt] && FailureQ[positive] && (MatchQ[positive, Failure["TimedOut", _]] || positiveElapsed >= 0.7 * positiveSlice) &&
									remainingBudget[Infinity] > budgetScaled[1],
								reportProgress["Running proof portfolio with the time left...", 0.9];
								positive = enhancedProveCore[environment, coreStmt, uParams, remainingBudget[Infinity] - budgetScaled[0.5]];
								positiveResult[environment, coreStmt, surfaceTerm, compDecidable, positive],
								None
							];
							If[ AssociationQ[result],
								result,

								(* 7. Axiom-sensitivity check (e.g. Constructive vs Prelude) + honest Undetermined *)
								reportProgress["Checking classical axiom sensitivity...", 0.95];
								buildUndeterminedResult[environment, coreStmt, uParams, surfaceTerm, compDecidable]
							]
						]
					]
				]
			]
		]
	]
]

(* the result of a proof of the statement by the positive portfolio, with the witness of an existential one; None where
   it failed *)
positiveResult::usage = "positiveResult[environment, statement, surface, decidable, proof] gives the proof search result with any witness or directly applied theorem."

positiveResult[environment_, coreStmt_, surfaceTerm_, compDecidable_, KeyValuePattern[{"Name" -> name_HoldComplete, "Proof" -> proof_TypeTheoryProof}]] :=
	positiveResult[environment, coreStmt, surfaceTerm, compDecidable, proof, <|"UsedPremises" -> {premiseName[name]}|>]
positiveResult[environment_, coreStmt_, surfaceTerm_, compDecidable_, proof_, details_ : <||>] := If[ FailureQ[proof] || proof === None,
	None,
	determineResult["Proved", surfaceTerm, proof, None, extractWitnessFromProof[environment, coreStmt, proof], None, compDecidable, "Portfolio", details]
]

determineResult[status_String, surfaceTerm_, proof_, counterexample_, witness_, models_, compDecidable_, method_String, details_Association] := Module[{axInfo},
	axInfo = If[MatchQ[proof, _TypeTheoryProof], proofAxiomSummary[proof], <|"Axioms" -> None, "Constructive" -> None|>];
	<|
		"Status" -> status,
		"Statement" -> surfaceTerm,
		"Proof" -> proof,
		"Counterexample" -> counterexample,
		"Witness" -> witness,
		"Models" -> models,
		"Axioms" -> axInfo["Axioms"],
		"Constructive" -> axInfo["Constructive"],
		"ComputationallyDecidable" -> compDecidable,
		"Method" -> method,
		"Details" -> details
	|>
]

tryDecideBoth[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_] := Module[{pPos, pNeg},
	pPos = proveFromCore[environment, coreStmt, uParams, {TypeTheoryTactic["Decide"]}];
	If[ ! FailureQ[pPos],
		determineResult["Proved", surfaceTerm, pPos, None, None, None, compDecidable, "Decide", <||>],

		pNeg = proveFromCore[environment, negStmt, uParams, {TypeTheoryTactic["Decide"]}];
		If[ ! FailureQ[pNeg],
			determineResult["Refuted", surfaceTerm, pNeg, None, None, None, compDecidable, "Decide", <||>],
			None
		]
	]
]

tryQuickCounterexample[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, timeLimit_] := Replace[
	TimeConstrained[
		Module[{pNeg},
			pNeg = proveFromCore[environment, negStmt, uParams, {TypeTheoryTactic["Counterexample"]}];
			If[ ! FailureQ[pNeg],
				determineResult["Refuted", surfaceTerm, pNeg, extractCounterexampleFromProof[environment, coreStmt, pNeg], None, None, compDecidable, "Counterexample", <||>],

				(* Also probe Boolean universal counterexample *)
				pNeg = tryBooleanCounterexample[environment, coreStmt, negStmt, uParams];
				If[ ! FailureQ[pNeg],
					determineResult["Refuted", surfaceTerm, pNeg, extractCounterexampleFromProof[environment, coreStmt, pNeg], None, None, compDecidable, "BooleanCounterexample", <||>],
					None
				]
			]
		],
		timeLimit,
		None
	],
	None :> numericRefutation[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable]
]

(* Instances of natural numbers and integers, evaluated by name, after the tactic: in a slice of their own, which scales
   with the budget, so that a tactic that takes its whole slice on a slow machine leaves the search its time; the search
   is counted in instances, about 2000, and their evidence is kept for an undetermined result *)
numericRefutation[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_] := If[ deadlineExceededQ[],
	None,
	With[{numeric = tryNumericCounterexample[environment, coreStmt, negStmt, uParams, remainingBudget[budgetScaled[6]]]},
		$instanceEvidence = numeric["Evidence"];
		If[ MatchQ[numeric["Proof"], _TypeTheoryProof],
			determineResult["Refuted", surfaceTerm, numeric["Proof"], extractCounterexampleFromProof[environment, coreStmt, numeric["Proof"]], None, None, compDecidable, "InstanceSearch", <||>],
			None
		]
	]
]

(* Refute ForAll[{Typed[b1, Booleans], ...}, body] by enumerating {false, true}^k *)
tryBooleanCounterexample[environment_, universalCore_, negStmt_, uParams_List] := Module[{binders, tuples, found},
	binders = collectBooleanUniversalBinders[environment, <||>, universalCore];
	If[ binders === {} || Length[binders] > 4,
		Failure["NotBooleanUniversal", <||>],

		tuples = Tuples[{coreConstant[HoldComplete["false"]], coreConstant[HoldComplete["true"]]}, Length[binders]];
		found = SelectFirst[
			tuples,
			Function[vals,
				With[{inst = instantiateUniversalCore[environment, universalCore, vals]},
					! FailureQ[proveFromCore[environment, coreNegation[environment, inst], uParams, {TypeTheoryTactic["Decide"]}]]
				]
			],
			None
		];
		If[ found === None,
			Failure["NoBooleanCounterexample", <||>],
			refuteByInstance[environment, universalCore, negStmt, uParams, found]
		]
	]
]

(* Compare the results of a closed expression equation before trying
   to prove its negation by general tactics. An open equation gets
   small closed instances. Both attempts share the refutation budget. *)
negativePortfolio::usage = "negativePortfolio[environment, statement, negation, parameters, seconds] gives a refutation and the method tried."

negativePortfolio[environment_, statement_, negation_, parameters_List, seconds_] := With[
	{count = expressionBinders[statement, 0], started = AbsoluteTime[]},
	{result = If[IntegerQ[count] && seconds > 0,
		TimeConstrained[Quiet[catchKernelFailure[expressionInstance[environment, statement, negation, parameters, count]]], Min[5, seconds], None],
		None
	]},
	If[MatchQ[result, _TypeTheoryProof],
		{result, If[count === 0, "NegationPortfolio", "InstanceSearch"]},
		With[{remaining = If[count === None, seconds, seconds - (AbsoluteTime[] - started)]},
			{If[remaining > 0, enhancedProveCore[environment, negation, parameters, remaining], Failure["TimedOut", <||>]], "NegationPortfolio"}
		]
	]
]

(* A difference between two Boolean observations refutes equality.
   Compare expressions to the expected expression with SameQ. For a
   rewrite, distinguish absence from a result before comparing the value.
   The observer does not require decidability of the original equation. *)
expressionObserver::usage = "expressionObserver[environment, type, right] gives a Boolean test of a quoted result against right, or None."

expressionObserver[_, type : constantReference[HoldComplete[Expressions], {}], right_] :=
	Construct[lambdaAbstraction, HoldComplete["candidate"], type,
		makeApplication[coreConstant[HoldComplete[SameQ]], {boundVariable[0], right}], "Explicit"]
expressionObserver[environment_, type : application[constantReference[HoldComplete[OptionType], {0}], expressions : constantReference[HoldComplete[Expressions], {}]], right_] :=
	Replace[applicationSpine[weakHeadNormalForm[environment, <||>, right]], {
		{constantReference[HoldComplete["none"], {0}], {_}} :>
			rewriteObserver[type, expressions, coreConstant[HoldComplete["true"]], coreConstant[HoldComplete["false"]]],
		{constantReference[HoldComplete["some"], {0}], {_, result_}} :>
			rewriteObserver[type, expressions, coreConstant[HoldComplete["false"]],
				makeApplication[coreConstant[HoldComplete[SameQ]], {boundVariable[0], result}]],
		_ -> None
	}]
expressionObserver[_, _, _] := None

rewriteObserver::usage = "rewriteObserver[type, expressions, absent, present] tests the result of a one-step rewrite by cases, the present case binding its expression."

rewriteObserver[type_, expressions_, absent_, present_] := Construct[lambdaAbstraction, HoldComplete["candidate"], type,
	makeApplication[coreConstant[recursorName[HoldComplete[OptionType]], {1, 0}], {
		expressions,
		Construct[lambdaAbstraction, HoldComplete["result"], type, coreBooleans[], "Explicit"],
		absent, Construct[lambdaAbstraction, HoldComplete["expression"], expressions, present, "Explicit"],
		boundVariable[0]
	}], "Explicit"]

(* Congruence would make the two Boolean results equal. Decide that
   equation false and use the proposed equality as the hypothesis. *)
unequalExpressions::usage = "unequalExpressions[environment, instance, parameters] gives a proof that a closed equation of quoted expressions is false if their observations differ."

unequalExpressions[environment_, instance_, parameters_List] := Replace[applicationSpine[instance], {
	{constantReference[HoldComplete[Equal], {1}], {type_, left_, right_}} :> With[
		{observe = expressionObserver[environment, type, right]},
		If[observe === None,
			Failure["NoObservation", <||>],
			With[{
				equation = coreEquality[coreBooleans[], Construct[application, observe, left], Construct[application, observe, right]],
				id = freshFreeVariable[]
			},
				Replace[proveFromCore[environment, coreNegation[environment, equation], parameters, {TypeTheoryTactic["Decide"]}], {
					proof_TypeTheoryProof :> makeLambda[extendContext[<||>, id, HoldComplete["equalResults"], instance, "Explicit"], {id},
						Construct[application, completedProofTerm[proof], makeApplication[coreConstant[HoldComplete["equalityCongruence"], {1, 1}], {
							type, coreBooleans[], left, right, observe, freeVariable[id]
						}]]
					]
				}]
			]
		]
	],
	_ :> Failure["NoExpressionEquation", <||>]
}]

(* A rule with a list pattern can agree at every integer and
   change its answer on a list. Try the empty list first where
   the proposed equation already contains it. *)
expressionSamples::usage = "expressionSamples[environment, statement, count] gives tuples of quoted arguments for an equation on expressions."

expressionSamples[_, _, 0] := {{}}
expressionSamples[environment_, statement_, count_Integer] := With[
	{empty = quotedEmptyList[environment]},
	{integers = Map[Function[index, Construct[application, coreConstant[HoldComplete["atom"]],
		Construct[application, coreConstant[HoldComplete["naturalAtom"]], Construct[naturalLiteral, index]]]],
		Range[0, Max[1, count - 1]]]},
	{distinct = Take[integers, count], repeated = Map[Function[value, ConstantArray[value, count]], Reverse[Take[integers, 2]]]},
	DeleteDuplicates[Which[
		empty === None, Prepend[repeated, distinct],
		FreeQ[statement, empty], Join[{distinct, First[repeated], ConstantArray[empty, count]}, Rest[repeated]],
		True, Join[{ConstantArray[empty, count], distinct}, repeated]
	]]
]

expressionInstance::usage = "expressionInstance[environment, statement, negation, parameters, count] tries quoted integers and empty lists to refute an equation."

expressionInstance[environment_, statement_, negation_, parameters_List, count_Integer] := Fold[
	Function[{proof, values}, If[MatchQ[proof, _TypeTheoryProof] || deadlineExceededQ[],
		proof,
		refuteByInstance[environment, statement, negation, parameters, values, unequalExpressions]
	]],
	None, expressionSamples[environment, statement, count]
]

(* The refutation of a universal statement by an instance, values the core terms of its leading binders: the negation of
   the instance, decided by computation, applied to the hypothesis at the values, checked by the kernel *)
refuteByInstance::usage = "refuteByInstance[environment, statement, negation, parameters, values, refute] lifts a checked refutation at the given values to a proof of the negation. The default tries to decide the instance."

refuteByInstance[environment_, universalCore_, negStmt_, uParams_List, values_List, refute_ : negatedInstanceTerm] := With[{inst = instantiateUniversalCore[environment, universalCore, values]},
	{negTerm = refute[environment, inst, uParams]},
	If[ FailureQ[negTerm],
		negTerm,
		With[{hId = freshFreeVariable[]},
			{
				ctx = extendContext[<||>, hId, HoldComplete["h"], universalCore, "Explicit"],
				body = Construct[application, negTerm, makeApplication[freeVariable[hId], values]]
			},
			{proofTerm = makeLambda[ctx, {hId}, body]},
			{
				st = newProofState[environment, negStmt, uParams]
			},
			verifyProofInKernel[
				environment,
				negStmt,
				uParams,
				proofState @ solveGoal[First[st], First[First[st]["Goals"]], proofTerm, {}]
			]
		]
	]
]

(* The proof term of the negation of a closed instance: its negation decided by computation, or, for an implication that
   has no decision as a whole, its premises decided true and its conclusion decided false, λf. ¬Q (f p1 ... pk) *)
negatedInstanceTerm[environment_, inst_, uParams_List] := With[{direct = proveFromCore[environment, coreNegation[environment, inst], uParams, {TypeTheoryTactic["Decide"]}]},
	If[ ! FailureQ[direct],
		completedProofTerm[direct],
		Replace[splitPropositionalImplication[environment, <||>, inst], {
			KeyValuePattern[{"Premises" -> premises : {__}, "Consequent" -> consequent_}] :> With[
				{
					premiseProofs = Map[Function[premise, proveFromCore[environment, premise, uParams, {TypeTheoryTactic["Decide"]}]], premises],
					consequentRefutation = proveFromCore[environment, coreNegation[environment, consequent], uParams, {TypeTheoryTactic["Decide"]}]
				},
				If[ AnyTrue[Append[premiseProofs, consequentRefutation], FailureQ],
					Failure["UndecidedInstance", <||>],
					With[{fId = freshFreeVariable[]},
						makeLambda[
							extendContext[<||>, fId, HoldComplete["f"], inst, "Explicit"],
							{fId},
							Construct[application, completedProofTerm[consequentRefutation], makeApplication[freeVariable[fId], Map[completedProofTerm, premiseProofs]]]
						]
					]
				]
			],
			_ :> direct
		}]
	]
]

(* Search for a counterexample to the universal exclusion of a witness.
   A successful test supplies only a tuple to try. Decide the original body
   at that tuple, then check the existential introductions in the kernel. *)
tryInstanceWitness::usage = "tryInstanceWitness[environment, statement, levels, surface, decidable] tries small witnesses of a closed existential statement."

tryInstanceWitness[environment_, statement_, levels_, surface_, decidable_] := With[{limit = remainingBudget[budgetScaled[5]]},
	Replace[
		TimeConstrained[
			Quiet[catchKernelFailure[With[
				{search = instanceSearch[environment, witnessExclusion[environment, statement], 2000, Min[2, limit / 3]]},
				checkedInstance[search, Function[literals, proveExistence[environment, statement, levels, literals]]]
			]]],
			limit, None
		],
		{
			proof_TypeTheoryProof :> determineResult["Proved", surface, proof, None,
				extractWitnessFromProof[environment, statement, proof], None, decidable, "InstanceSearch", <||>],
			_ -> None
		}
	]
]

witnessExclusion::usage = "witnessExclusion[environment, statement] excludes every tuple of values of the leading existential binders."

witnessExclusion[environment_, application[application[constantReference[HoldComplete[Exists], _], domain_],
		lambdaAbstraction[name_, _, body_, binder_]]] :=
	Construct[dependentFunctionType, name, domain, witnessExclusion[environment, body], binder]
witnessExclusion[environment_, body_] := coreNegation[environment, body]

proveExistence::usage = "proveExistence[environment, statement, levels, values] checks the proof of existence from a proposed tuple."

proveExistence[environment_, statement_, levels_, values : {__}] := With[
	{goal = freshMetavariableId[], data = First[newProofState[environment, statement, levels]]},
	Replace[witnessedProof[environment, <||>, statement, values, goal], {
		{term_, instance_} :> verifyProofInKernel[environment, statement, levels,
			TypeTheoryTactic["Decide"][proofState[solveGoal[
				data, First[data["Goals"]], term, {goal -> <|"Context" -> <||>, "Type" -> instance, "Case" -> None|>}
			]]]
		],
		_ -> Failure["NoExistentialBinder", <||>]
	}]
]

(* Try a second or third tuple only if the previous one failed. A test can
   agree with the predicate in the evaluator but fail to check in the kernel. *)
checkedInstance::usage = "checkedInstance[search, prove] checks proposed instances in order until one gives a proof."

checkedInstance[search_Association, prove_] := Fold[
	Function[{proof, values}, If[ MatchQ[proof, _TypeTheoryProof] || deadlineExceededQ[],
		proof,
		With[{literals = search["Literals"][values]},
			If[MemberQ[literals, $Failed], None, Replace[catchKernelFailure[prove[literals]], Except[_TypeTheoryProof] -> None]]
		]
	]],
	None,
	search["Counterexamples"]
]

(* A refutation of a universal statement over natural numbers and integers by an instance the search finds false and
   the kernel decides, the first of at most three that it decides; None where the search finds none, and the evidence
   either way, as instanceSearch gives it *)
tryNumericCounterexample[environment_, universalCore_, negStmt_, uParams_List, timeLimit_] := With[
	{search = instanceSearch[environment, universalCore, 2000, timeLimit]},
	<|
		"Proof" -> checkedInstance[search, Function[literals, refuteByInstance[environment, universalCore, negStmt, uParams, literals]]],
		(* When a candidate disagrees with the proposition but its refutation fails to check,
		   the other samples cannot be presented as an unbroken run of supporting evidence. *)
		"Evidence" -> If[search["Counterexamples"] === {}, KeyTake[search, {"Checked", "Bound", "MaximumLength"}], None]
	|>
]

collectBooleanUniversalBinders[environment_, context_, term_] := Replace[weakHeadNormalForm[environment, context, term], {
	dependentFunctionType[name_, domain_, codomain_, binder_] /; weakHeadNormalForm[environment, context, domain] === coreBooleans[] :> With[{id = freshFreeVariable[]},
		Prepend[
			collectBooleanUniversalBinders[environment, extendContext[context, id, name, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]]],
			name
		]
	],
	_ :> {}
}]

instantiateUniversalCore[environment_, term_, {}] := term
instantiateUniversalCore[environment_, term_, {val_, rest___}] := Replace[weakHeadNormalForm[environment, <||>, term], {
	dependentFunctionType[_, _, codomain_, _] :> instantiateUniversalCore[environment, betaNormalize[instantiateBoundVariable[codomain, val]], {rest}],
	_ :> term
}]

(* Certified Model Independence:
   Detects opaque signature axioms in coreStmt (e.g. opaque f : N -> N, c : N, or opaque type T with operations).
   Substitutes candidate concrete interpretations, verifies all constraining axioms of environment hold in each
   interpretation, and kernel-proves P in M_true and Not[P] in M_false. *)
tryModelIndependence[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, maxModelSize_Integer] := Module[
	{mentioned, opaqueAxioms, opaqueTypes, opaqueValues, propAxioms, candidates, trueModel, falseModel},
	mentioned = DeleteDuplicates[Cases[coreStmt, constantReference[name_, _] :> name, {0, Infinity}]];
	opaqueAxioms = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && ! MemberQ[$standardAxiomNames, name] && ! TrueQ[Quiet @ propositionQ[environment, <||>, rec["Type"]]]
		]
	]];
	(* a model must satisfy every propositional axiom on the opaque symbols, which only a scan of the whole environment
	   finds: a large one (smallEnvironmentQ) gives no verdict *)
	If[ opaqueAxioms === {} || ! smallEnvironmentQ[environment],
		None,

		(* Any propositional axioms in environment that mention these opaque symbols must also hold in any valid model. *)
		propAxioms = Select[environmentNames[environment], Function[name,
			With[{rec = constantRecord[environment, name]},
				rec["Kind"] === "Axiom" &&
				! MemberQ[$standardAxiomNames, name] &&
				TrueQ[Quiet @ propositionQ[environment, <||>, rec["Type"]]] &&
				! FreeQ[rec["Type"], constantReference[Alternatives @@ opaqueAxioms, _]]
			]
		]];
		opaqueTypes = Select[opaqueAxioms, Function[name, MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, name]["Type"]], _universeSort]]];
		opaqueValues = Complement[opaqueAxioms, opaqueTypes];

		candidates = Which[
			opaqueTypes === {} && Length[opaqueValues] <= 3,
				generateConcreteValueModels[environment, opaqueValues],
			Length[opaqueTypes] === 1 && Length[opaqueValues] <= 2,
				generateFiniteCarrierModels[environment, First[opaqueTypes], opaqueValues, maxModelSize],
			True,
				{}
		];
		If[ candidates === {},
			None,

			trueModel = None;
			falseModel = None;
			Scan[
				Function[model,
					If[ trueModel === None || falseModel === None,
						If[ modelSatisfiesAxiomsQ[environment, model["Substitution"], propAxioms, uParams],
							With[{instP = betaNormalize[substituteConstantsCore[coreStmt, model["Substitution"]]]},
								If[ trueModel === None,
									With[{pTrue = enhancedProveCore[environment, instP, uParams, budgetScaled[1.5]]},
										If[ ! FailureQ[pTrue],
											trueModel = Append[model, "Proof" -> pTrue]
										]
									]
								];
								If[ falseModel === None,
									With[{pFalse = enhancedProveCore[environment, coreNegation[environment, instP], uParams, 1.5]},
										If[ ! FailureQ[pFalse],
											falseModel = Append[model, "Proof" -> pFalse]
										]
									]
								]
							]
						]
					]
				],
				candidates
			];
			If[ trueModel =!= None && falseModel =!= None,
				determineResult[
					"Independent",
					surfaceTerm,
					None,
					None,
					None,
					<|
						"TrueModel" -> KeyDrop[trueModel, "Substitution"],
						"FalseModel" -> KeyDrop[falseModel, "Substitution"]
					|>,
					compDecidable,
					"CertifiedModelIndependence",
					<|"IndependenceKind" -> "CertifiedModelIndependence", "OpaqueConstants" -> (nameToKey /@ opaqueAxioms)|>
				],
				None
			]
		]
	]
]

substituteConstantsCore[term_, rules_Association] := ReplaceAll[
	term,
	constantReference[name_, _] /; KeyExistsQ[rules, name] :> With[{val = rules[name]}, val /; True]
]

modelSatisfiesAxiomsQ[environment_, sub_Association, propAxioms_List, uParams_List] := AllTrue[
	propAxioms,
	Function[axName,
		With[{axType = betaNormalize[substituteConstantsCore[constantRecord[environment, axName]["Type"], sub]]},
			! FailureQ[enhancedProveCore[environment, axType, uParams, budgetScaled[1]]]
		]
	]
]

(* Concrete interpretations for opaque constants/functions over Naturals, Integers, Booleans, Prop *)
generateConcreteValueModels[environment_, opaqueValues_List] := Module[{perSymbolOptions, combos},
	perSymbolOptions = Function[name, concreteInterpretationsForType[environment, name, constantRecord[environment, name]["Type"]]] /@ opaqueValues;
	If[ MemberQ[perSymbolOptions, {}],
		{},

		combos = Take[Tuples[perSymbolOptions], UpTo[24]];
		Function[combo,
			<|
				"Interpretation" -> Association[First /@ combo],
				"Substitution" -> Association[Last /@ combo]
			|>
		] /@ combos
	]
]

concreteInterpretationsForType[environment_, name_HoldComplete, type_] := Module[{key = nameToKey[name], whnf = weakHeadNormalForm[environment, <||>, type]},
	Which[
		(* Constant of NonNegativeIntegers *)
		whnf === coreNaturals[],
			{
				{key -> 0, name -> naturalLiteral[0]},
				{key -> 1, name -> naturalLiteral[1]},
				{key -> 2, name -> naturalLiteral[2]},
				{key -> 3, name -> naturalLiteral[3]},
				{key -> 4, name -> naturalLiteral[4]},
				{key -> 5, name -> naturalLiteral[5]}
			},

		(* Constant of Booleans *)
		whnf === coreBooleans[],
			{
				{key -> True, name -> coreConstant[HoldComplete["true"]]},
				{key -> False, name -> coreConstant[HoldComplete["false"]]}
			},

		(* Constant of Prop *)
		whnf === universeSort[0],
			{
				{key -> True, name -> coreTrue[]},
				{key -> False, name -> coreFalse[]}
			},

		(* Unary function N -> N *)
		MatchQ[whnf, dependentFunctionType[_, dom_, cod_, _] /; dom === coreNaturals[] && cod === coreNaturals[]],
			{
				{key -> "Identity", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], boundVariable[0], "Explicit"]},
				{key -> "Zero", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], naturalLiteral[0], "Explicit"]},
				{key -> "Successor", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], Construct[application, coreConstant[HoldComplete["successor"]], boundVariable[0]], "Explicit"]}
			},

		(* Binary function N -> N -> N *)
		MatchQ[whnf, dependentFunctionType[_, d1_, dependentFunctionType[_, d2_, c_, _], _] /; d1 === coreNaturals[] && d2 === coreNaturals[] && c === coreNaturals[]],
			{
				{key -> "Plus", name -> coreConstant[HoldComplete[Plus]]},
				{key -> "Times", name -> coreConstant[HoldComplete[Times]]},
				{key -> "FirstProjection", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], Construct[lambdaAbstraction, HoldComplete["y"], coreNaturals[], boundVariable[1], "Explicit"], "Explicit"]},
				{key -> "SecondProjection", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], Construct[lambdaAbstraction, HoldComplete["y"], coreNaturals[], boundVariable[0], "Explicit"], "Explicit"]}
			},

		(* Unary predicate N -> Prop *)
		MatchQ[whnf, dependentFunctionType[_, dom_, universeSort[0], _] /; dom === coreNaturals[]],
			{
				{key -> "AlwaysTrue", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], coreTrue[], "Explicit"]},
				{key -> "AlwaysFalse", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], coreFalse[], "Explicit"]},
				{key -> "EqualsZero", name -> Construct[lambdaAbstraction, HoldComplete["x"], coreNaturals[], coreEquality[coreNaturals[], boundVariable[0], naturalLiteral[0], {1}], "Explicit"]}
			},

		(* Constant of Integers *)
		integerTypeQ[environment, whnf],
			{
				{key -> 0, name -> coreIntegerLiteral[0]},
				{key -> 1, name -> coreIntegerLiteral[1]},
				{key -> -1, name -> coreIntegerLiteral[-1]}
			},

		True,
			{}
	]
]

(* Finite carrier models: interpret opaque carrier type T as Booleans (size 2) or Unit (True? no, True is Prop; use Booleans) *)
generateFiniteCarrierModels[environment_, carrierName_HoldComplete, opaqueValues_List, maxModelSize_Integer] := Module[
	{carrierKey = nameToKey[carrierName], boolCarrier = coreBooleans[], perSymbol, combos},
	If[ ! constantDeclaredQ[environment, HoldComplete[Booleans]],
		{},

		perSymbol = Function[name,
			finiteCarrierInterpretations[environment, carrierName, boolCarrier, name, constantRecord[environment, name]["Type"]]
		] /@ opaqueValues;
		If[ MemberQ[perSymbol, {}],
			{},

			combos = Take[Tuples[perSymbol], UpTo[24]];
			Function[combo,
				<|
					"Interpretation" -> Prepend[Association[First /@ combo], carrierKey -> "Booleans (size 2)"],
					"Substitution" -> Prepend[Association[Last /@ combo], carrierName -> boolCarrier]
				|>
			] /@ combos
		]
	]
]

finiteCarrierInterpretations[environment_, carrierName_HoldComplete, carrierTerm_, name_HoldComplete, type_] := Module[
	{key = nameToKey[name], subType = substituteConstantsCore[type, <|carrierName -> carrierTerm|>]},
	Which[
		(* Constant e : T *)
		subType === carrierTerm,
			{
				{key -> False, name -> coreConstant[HoldComplete["false"]]},
				{key -> True, name -> coreConstant[HoldComplete["true"]]}
			},

		(* Unary op f : T -> T *)
		MatchQ[subType, dependentFunctionType[_, d_, c_, _] /; d === carrierTerm && c === carrierTerm],
			{
				{key -> "Identity", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, boundVariable[0], "Explicit"]},
				{key -> "Not", name -> coreConstant[HoldComplete["not"]]},
				{key -> "ConstFalse", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, coreConstant[HoldComplete["false"]], "Explicit"]},
				{key -> "ConstTrue", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, coreConstant[HoldComplete["true"]], "Explicit"]}
			},

		(* Binary op f : T -> T -> T *)
		MatchQ[subType, dependentFunctionType[_, d1_, dependentFunctionType[_, d2_, c_, _], _] /; d1 === carrierTerm && d2 === carrierTerm && c === carrierTerm],
			{
				{key -> "And", name -> coreConstant[HoldComplete["and"]]},
				{key -> "Or", name -> coreConstant[HoldComplete["or"]]},
				{key -> "FirstProjection", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, Construct[lambdaAbstraction, HoldComplete["y"], carrierTerm, boundVariable[1], "Explicit"], "Explicit"]},
				{key -> "SecondProjection", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, Construct[lambdaAbstraction, HoldComplete["y"], carrierTerm, boundVariable[0], "Explicit"], "Explicit"]},
				{key -> "ImpliesNotLeft", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, Construct[lambdaAbstraction, HoldComplete["y"], carrierTerm, makeApplication[coreConstant[HoldComplete["and"]], {Construct[application, coreConstant[HoldComplete["not"]], boundVariable[1]], boundVariable[0]}], "Explicit"], "Explicit"]}
			},

		(* Binary relation R : T -> T -> Prop *)
		MatchQ[subType, dependentFunctionType[_, d1_, dependentFunctionType[_, d2_, universeSort[0], _], _] /; d1 === carrierTerm && d2 === carrierTerm],
			{
				{key -> "Equal", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, Construct[lambdaAbstraction, HoldComplete["y"], carrierTerm, coreEquality[carrierTerm, boundVariable[1], boundVariable[0], {1}], "Explicit"], "Explicit"]},
				{key -> "AlwaysTrue", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, Construct[lambdaAbstraction, HoldComplete["y"], carrierTerm, coreTrue[], "Explicit"], "Explicit"]},
				{key -> "AlwaysFalse", name -> Construct[lambdaAbstraction, HoldComplete["x"], carrierTerm, Construct[lambdaAbstraction, HoldComplete["y"], carrierTerm, coreFalse[], "Explicit"], "Explicit"]}
			},

		True,
			{}
	]
]

(* Honest Undetermined result, enriched with classical-provability / axiom sensitivity info when constructive *)
buildUndeterminedResult[environment_, coreStmt_, uParams_List, surfaceTerm_, compDecidable_] := Module[{details = <||>, prelude, classicalProof, axSummary},
	If[ ! constantDeclaredQ[environment, HoldComplete["excludedMiddle"]],
		prelude = TypeTheoryEnvironment["Prelude"];
		If[ AllTrue[DeleteDuplicates[Cases[coreStmt, constantReference[n_, _] :> n, {0, Infinity}]], Function[n, constantDeclaredQ[prelude, n]]],
			classicalProof = enhancedProveCore[prelude, coreStmt, uParams, budgetScaled[2]];
			If[ ! FailureQ[classicalProof],
				axSummary = proofAxiomSummary[classicalProof];
				details = <|
					"ClassicallyProvable" -> True,
					"RequiredAxioms" -> axSummary["Axioms"],
					"ClassicalProof" -> classicalProof
				|>
			]
		]
	];
	determineResult["Undetermined", surfaceTerm, None, None, None, None, compDecidable, "SearchExhausted", Join[details, evidenceDetails[$instanceEvidence]]]
]

(* the instances a search found true, where it found some: evidence for the statement, which proves nothing *)
$instanceEvidence = None

evidenceDetails[evidence : KeyValuePattern["Checked" -> checked_Integer /; checked > 0]] := <|"Evidence" -> evidence|>
evidenceDetails[_] := <||>
