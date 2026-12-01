(* ::Package:: *)

(*
Termination of rewriting: an expression's normal form reached under rules or DownValues, a lasso cycle proved by
induction, polynomial weight interpretations of a rule system proved to decrease, and the divergence of a
self-embedding rule.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[certifyRewriteRulesByWeight]
PackageScoped[certifySelfEmbeddingDivergence]
PackageScoped[inertSymbolQ]
PackageScoped[instantiatePatternWithZero]
PackageScoped[rightSidesInertQ]
PackageScoped[terminationGlobalRules]
PackageScoped[terminationPointwiseRules]
PackageScoped[terminationPointwiseSymbol]


(* ::Section:: *)
(*Usage Messages*)


certifyRewriteRulesByWeight::usage = "certifyRewriteRulesByWeight[environment, rules, HoldComplete[target]] gives the result \"Terminating\" with linear polynomial weights of the rules' heads and kernel proofs that each rule's right side weighs less than its left side, or None."
certifySelfEmbeddingDivergence::usage = "certifySelfEmbeddingDivergence[environment, HoldComplete[f], definitions] gives the result \"NonTerminating\" for a definition f[x_] := f[body], with a kernel proof that every step gives another call of f, or None."
inertSymbolQ::usage = "inertSymbolQ[HoldComplete[symbol]] gives True if symbol has no values and no attributes but Temporary, or is List."
instantiatePatternWithZero::usage = "instantiatePatternWithZero[HoldComplete[lhs]] gives the left side lhs with each pattern replaced by 0."
rightSidesInertQ::usage = "rightSidesInertQ[defined, rules] gives True if each symbol on the rules' right sides is a pattern variable, one of the defined symbols, or an inert one, so that evaluation is the rewriting the weights measure."
terminationGlobalRules::usage = "terminationGlobalRules[HoldComplete[rules], environment, Hold[options]] gives the termination result of the rewrite rules: a polynomial weight interpretation, or a witness of non-termination."
terminationPointwiseRules::usage = "terminationPointwiseRules[HoldComplete[expression], HoldComplete[rules], environment, Hold[options]] gives the termination result of expression under the rewrite rules: its normal form reached, or a lasso cycle."
terminationPointwiseSymbol::usage = "terminationPointwiseSymbol[HoldComplete[expression], HoldComplete[symbol], environment, Hold[options]] gives the termination result of expression under the DownValues of symbol read as rules: its normal form reached, or a lasso cycle."


(* ::Section:: *)
(*Function Definitions*)


(* ::Subsection:: *)
(*Pointwise Termination / Lasso Detection for Explicit Rule Lists*)
terminationPointwiseRules[heldExpr_HoldComplete, heldRules_HoldComplete, environmentSpec_, Hold[opts___]] := Module[
	{environment, maxSteps, rulesList, matchFnHeld, rulesEnv, iterEnv, stepHistory, exprCore, curCore, nextCore, visited, cycleStart, k, nfTerm, termStmt, proof},
	environment = If[environmentSpec === Automatic, TypeTheoryEnvironment["Prelude"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[environment],
		environment,

		maxSteps = Replace[OptionValue[TypeTheoryTermination, {opts}, "MaxSteps"], Except[_Integer?Positive] -> 100];
		rulesList = Replace[heldRules, HoldComplete[{rs___}] :> HoldComplete /@ Unevaluated[{rs}]];
		matchFnHeld = Quiet @ catchKernelFailure[rulesMatchFunction[rulesList]];
		If[ ! MatchQ[matchFnHeld, _HoldComplete],
			Failure["UntranslatableRules", <|"MessageTemplate" -> "The rewrite rules could not be formalized.", "MessageParameters" -> {}|>],

			withStoreCleanup[
				With[{rulesDef = Replace[matchFnHeld, HoldComplete[fn_] :> TypeTheoryDefinition["targetRules", Typed[fn, Expressions -> Match[Expressions]]]]},
					rulesEnv = Quiet @ TypeTheoryEnvironment[environment, {rulesDef}];
					If[ FailureQ[rulesEnv],
						rulesEnv,

						(* Formalize the initial expression as a term of Expressions *)
						exprCore = Replace[heldExpr, HoldComplete[e_] :> Quiet @ catchKernelFailure[
							First[elaborateClosedTerm[rulesEnv, HoldComplete[Unevaluated[e]], coreConstant[HoldComplete[Expressions]], {}]]
						]];
						If[ FailureQ[exprCore],
							exprCore,

							(* Simulate ReplaceAll[cur, "targetRules"] step by step using NormalForm *)
							reportProgress["Simulating rewrite steps...", 0.25];
							visited = <||>;
							stepHistory = {};
							curCore = exprCore;
							k = 0;
							cycleStart = None;
							While[ k < maxSteps && ! deadlineExceededQ[],
								If[ KeyExistsQ[visited, curCore],
									cycleStart = visited[curCore];
									Break[]
								];
								visited[curCore] = k;
								AppendTo[stepHistory, curCore];
								nextCore = reduceExpressionStep[rulesEnv, curCore];
								If[ nextCore === $Failed,
									Break[]
								];
								If[ withKernelCaches[definitionallyEqualQ[rulesEnv, <||>, nextCore, curCore]],
									(* Reached fixed point in k steps! *)
									Break[]
								];
								curCore = nextCore;
								k = k + 1
							];

							Which[
								nextCore === $Failed,
									<|"Status" -> "Undetermined", "Target" -> HoldForm @@ heldExpr, "Proof" -> None, "Method" -> "PointwiseRules"|>,

								cycleStart =!= None,
									(* True non-trivial cycle of period >= 2 under ReplaceAll *)
									buildPointwiseRulesLassoResult[rulesEnv, heldExpr, exprCore, stepHistory, cycleStart],

								withKernelCaches[definitionallyEqualQ[rulesEnv, <||>, nextCore, curCore]],
									(* Kernel-certify Exists[{Typed[n, NonNegativeIntegers]}, SameQ[ReplaceAll["replaceRepeatedSteps"[n, "targetRules"][e], "targetRules"], "replaceRepeatedSteps"[n, "targetRules"][e]] == "true"] *)
									buildPointwiseRulesTerminationResult[rulesEnv, heldExpr, exprCore, curCore, k],

								True,
									<|
										"Status" -> "Undetermined",
										"Target" -> HoldForm @@ heldExpr,
										"Proof" -> None,
										"Method" -> "PointwiseRules",
										"Details" -> <|"StepsExplored" -> maxSteps|>
									|>
							]
						]
					]
				]
			]
		]
	]
]

reduceExpressionStep[rulesEnv_, exprCore_] := Module[{stepTerm, nf},
	stepTerm = makeApplication[coreConstant[HoldComplete[ReplaceAll]], {exprCore, coreConstant[HoldComplete["targetRules"]]}];
	nf = Quiet @ catchKernelFailure[NormalForm[coreToTypeTheoryTerm[rulesEnv, <||>, stepTerm]]];
	If[ FailureQ[nf],
		$Failed,
		First[elaborateClosedTerm[rulesEnv, heldTerm[nf], coreConstant[HoldComplete[Expressions]], {}]]
	]
]

buildPointwiseRulesTerminationResult[rulesEnv_, heldExpr_, exprCore_, nfCore_, steps_Integer] := Module[
	{nId, ctx, iterN, eqTerm, exStmt, pred, witnessProof, verified},
	nId = freshFreeVariable[];
	ctx = extendContext[<||>, nId, HoldComplete["n"], coreNaturals[], "Explicit"];
	iterN = Construct[application, makeApplication[coreConstant[HoldComplete["replaceRepeatedSteps"]], {freeVariable[nId], coreConstant[HoldComplete["targetRules"]]}], exprCore];
	eqTerm = coreEquality[
		coreBooleans[],
		makeApplication[coreConstant[HoldComplete[SameQ]], {makeApplication[coreConstant[HoldComplete[ReplaceAll]], {iterN, coreConstant[HoldComplete["targetRules"]]}], iterN}],
		coreConstant[HoldComplete["true"]],
		{1}
	];
	pred = makeLambda[ctx, {nId}, eqTerm];
	exStmt = makeApplication[coreConstant[HoldComplete[Exists], {1}], {coreNaturals[], pred}];
	witnessProof = proveFromCore[rulesEnv, exStmt, {}, {TypeTheoryTactic["Witness", steps]}];
	If[ FailureQ[witnessProof],
		witnessProof = proveFromCore[rulesEnv, exStmt, {}, {TypeTheoryTactic["Witness", steps], TypeTheoryTactic["Reflexivity"]}]
	];
	<|
		"Status" -> If[FailureQ[witnessProof], "Undetermined", "Terminating"],
		"Target" -> HoldForm @@ heldExpr,
		"Steps" -> steps,
		"NormalForm" -> coreToTypeTheoryTerm[rulesEnv, <||>, nfCore],
		"Statement" -> coreToTypeTheoryTerm[rulesEnv, <||>, exStmt],
		"Proof" -> If[FailureQ[witnessProof], None, witnessProof],
		"Method" -> "ConcreteExecution",
		"Verified" -> ! FailureQ[witnessProof]
	|>
]

buildPointwiseRulesLassoResult[rulesEnv_, heldExpr_, exprCore_, stepHistory_List, cycleStart_Integer] := Module[
	{envWithIter, lassoProof, period = Length[stepHistory] - cycleStart},
	(* Define single-step iteration iterReplace[n, e] and prove by induction on n that ReplaceAll[iterReplace[n, e], rules] != iterReplace[n, e] (SameQ == "false") *)
	envWithIter = Quiet @ TypeTheoryEnvironment[rulesEnv, {
		TypeTheoryDefinition["iterateReplaceAll", Typed[
			Function[{Typed[n, NonNegativeIntegers], Typed[e, Expressions]},
				InductiveRecursor[NonNegativeIntegers][
					Typed[k, NonNegativeIntegers] |-> Expressions,
					e,
					{Typed[k, NonNegativeIntegers], Typed[acc, Expressions]} |-> ReplaceAll[acc, "targetRules"],
					n
				]
			],
			NonNegativeIntegers -> Expressions -> Expressions
		]]
	}];
	lassoProof = If[ FailureQ[envWithIter],
		envWithIter,
		buildLassoNonTerminationProof[envWithIter, exprCore, stepHistory, "Rules"]
	];
	<|
		"Status" -> If[FailureQ[lassoProof], "Undetermined", "NonTerminating"],
		"Target" -> HoldForm @@ heldExpr,
		"Cycle" -> <|
			"PrefixLength" -> cycleStart,
			"Period" -> period,
			"States" -> (coreToTypeTheoryTerm[rulesEnv, <||>, #] & /@ Drop[stepHistory, cycleStart])
		|>,
		"Statement" -> If[FailureQ[lassoProof], None, lassoProof["Statement"]],
		"Proof" -> If[FailureQ[lassoProof], None, lassoProof],
		"Method" -> "LassoCycleInduction",
		"Verified" -> ! FailureQ[lassoProof]
	|>
]

(* ::Subsection:: *)
(*Pointwise Termination / Lasso Proof for Symbol DownValues*)
terminationPointwiseSymbol[heldExpr_HoldComplete, heldHead : HoldComplete[head_Symbol], environmentSpec_, Hold[opts___]] := Module[
	{environment, maxSteps, rulesDecls, rulesEnv, dvName, iterEnv, exprCore, curCore, nextOpt, visited, stepHistory, k, cycleStart, result},
	environment = If[environmentSpec === Automatic, TypeTheoryEnvironment["Prelude"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[environment],
		environment,

		maxSteps = Replace[OptionValue[TypeTheoryTermination, {opts}, "MaxSteps"], Except[_Integer?Positive] -> 100];
		rulesDecls = Quiet @ catchKernelFailure[TypeTheoryFormalize[head, environment, "Meaning" -> "Rules"]];
		If[ FailureQ[rulesDecls],
			rulesDecls,

			dvName = "DownValues[" <> SymbolName[Unevaluated[head]] <> "]";
			rulesEnv = Quiet @ TypeTheoryEnvironment[environment, rulesDecls];
			If[ FailureQ[rulesEnv],
				rulesEnv,

				(* Add option-step iterator: iterStep[0, e] = some[e], iterStep[k+1, e] = bindOption[iterStep[k, e], dvName] *)
				iterEnv = With[{dv = dvName},
					Quiet @ TypeTheoryEnvironment[rulesEnv, {
						TypeTheoryDefinition["iterateDownValues", Typed[
							Function[{Typed[n, NonNegativeIntegers], Typed[e, Expressions]},
								InductiveRecursor[NonNegativeIntegers][
									Typed[k, NonNegativeIntegers] |-> Option[Expressions],
									"some"[e],
									{Typed[k, NonNegativeIntegers], Typed[acc, Option[Expressions]]} |->
										InductiveRecursor[Option][
											Typed[o, Option[Expressions]] |-> Option[Expressions],
											Typed["none", Option[Expressions]],
											Typed[x, Expressions] |-> dv[x],
											acc
										],
									n
								]
							],
							NonNegativeIntegers -> Expressions -> Option[Expressions]
						]]
					}]
				];
				If[ FailureQ[iterEnv],
					iterEnv,

					exprCore = Replace[heldExpr, HoldComplete[e_] :> Quiet @ catchKernelFailure[
						First[elaborateClosedTerm[iterEnv, HoldComplete[Unevaluated[e]], coreConstant[HoldComplete[Expressions]], {}]]
					]];
					If[ FailureQ[exprCore],
						exprCore,

						visited = <||>;
						stepHistory = {};
						curCore = exprCore;
						k = 0;
						cycleStart = None;
						While[ k < maxSteps,
							If[ KeyExistsQ[visited, curCore],
								cycleStart = visited[curCore];
								Break[]
							];
							If[ LeafCount[curCore] > 2500,
								Break[]
							];
							visited[curCore] = k;
							AppendTo[stepHistory, curCore];
							nextOpt = reduceDownValuesStep[iterEnv, dvName, curCore];
							If[ nextOpt === "None" || nextOpt === $Failed,
								Break[]
							];
							curCore = nextOpt;
							k = k + 1
						];

						Which[
							nextOpt === "None",
								(* Terminates in k steps: iterStep[k + 1, e] == none! *)
								buildDownValuesTerminationResult[iterEnv, heldExpr, exprCore, curCore, k],

							cycleStart =!= None,
								(* Lasso cycle: prove ForAll[n, Not[iterateDownValues[n, e] == none]] by kernel induction! *)
								With[{lassoProof = buildLassoNonTerminationProof[iterEnv, exprCore, stepHistory, "DownValues"]},
									<|
										"Status" -> If[FailureQ[lassoProof], "Undetermined", "NonTerminating"],
										"Target" -> HoldForm @@ heldExpr,
										"Cycle" -> <|
											"PrefixLength" -> cycleStart,
											"Period" -> Length[stepHistory] - cycleStart,
											"States" -> (coreToTypeTheoryTerm[iterEnv, <||>, #] & /@ Drop[stepHistory, cycleStart])
										|>,
										"Statement" -> If[FailureQ[lassoProof], None, lassoProof["Statement"]],
										"Proof" -> If[FailureQ[lassoProof], None, lassoProof],
										"Method" -> "LassoCycleInduction",
										"Verified" -> ! FailureQ[lassoProof]
									|>
								],

							True,
								<|
									"Status" -> "Undetermined",
									"Target" -> HoldForm @@ heldExpr,
									"Proof" -> None,
									"Method" -> "ConcreteExecution",
									"Details" -> <|"StepsExplored" -> maxSteps|>
								|>
						]
					]
				]
			]
		]
	]
]

reduceDownValuesStep[env_, dvName_String, exprCore_] := Module[{stepTerm, nf, nfCore},
	stepTerm = Construct[application, coreConstant[HoldComplete[dvName]], exprCore];
	nf = Quiet @ catchKernelFailure[NormalForm[coreToTypeTheoryTerm[env, <||>, stepTerm]]];
	If[ FailureQ[nf],
		$Failed,
		nfCore = First[elaborateClosedTerm[env, heldTerm[nf], Construct[application, coreConstant[HoldComplete[Option], {0}], coreConstant[HoldComplete[Expressions]]], {}]];
		Replace[applicationSpine[nfCore], {
			{constantReference[HoldComplete["none"], _], _} :> "None",
			{constantReference[HoldComplete["some"], _], {_, inner_}} :> inner,
			_ :> $Failed
		}]
	]
]

buildDownValuesTerminationResult[iterEnv_, heldExpr_, exprCore_, nfCore_, steps_Integer] := Module[
	{nId, ctx, optExpr, noneTerm, iterN, eqTerm, pred, exStmt, witProof},
	nId = freshFreeVariable[];
	ctx = extendContext[<||>, nId, HoldComplete["n"], coreNaturals[], "Explicit"];
	optExpr = Construct[application, coreConstant[HoldComplete[Option], {0}], coreConstant[HoldComplete[Expressions]]];
	noneTerm = Construct[application, coreConstant[HoldComplete["none"], {0}], coreConstant[HoldComplete[Expressions]]];
	iterN = makeApplication[coreConstant[HoldComplete["iterateDownValues"]], {freeVariable[nId], exprCore}];
	eqTerm = coreEquality[optExpr, iterN, noneTerm, {1}];
	pred = makeLambda[ctx, {nId}, eqTerm];
	exStmt = makeApplication[coreConstant[HoldComplete[Exists], {1}], {coreNaturals[], pred}];
	(* Witness is steps + 1, where iterateDownValues[steps + 1, e] computes to none by Reflexivity! *)
	witProof = proveFromCore[iterEnv, exStmt, {}, {
		TypeTheoryTactic["Witness", steps + 1],
		TypeTheoryTactic["Reflexivity"]
	}];
	<|
		"Status" -> If[FailureQ[witProof], "Undetermined", "Terminating"],
		"Target" -> HoldForm @@ heldExpr,
		"Steps" -> steps,
		"NormalForm" -> coreToTypeTheoryTerm[iterEnv, <||>, nfCore],
		"Statement" -> coreToTypeTheoryTerm[iterEnv, <||>, exStmt],
		"Proof" -> If[FailureQ[witProof], None, witProof],
		"Method" -> "ConcreteExecution",
		"Verified" -> ! FailureQ[witProof]
	|>
]

(* Kernel-checked induction proof of lasso non-termination for ANY prefix m >= 0 and period p >= 1!
   Proves: ForAll[n, Or[iter[n, e0] == state_0, ..., iter[n, e0] == state_{m+p-1}]],
   then derives ForAll[n, Not[halted[iter[n, e0]]]]! *)
buildLassoNonTerminationProof[env_, exprCore_, states_List, mode : "DownValues" | "Rules"] := Module[
	{nId, ctx, optExpr, noneTerm, iterN, invBody, invStmt, invProof, finalStmt, finalProof},
	nId = freshFreeVariable[];
	ctx = extendContext[<||>, nId, HoldComplete["n"], coreNaturals[], "Explicit"];
	If[ mode === "DownValues",
		optExpr = Construct[application, coreConstant[HoldComplete[Option], {0}], coreConstant[HoldComplete[Expressions]]];
		noneTerm = Construct[application, coreConstant[HoldComplete["none"], {0}], coreConstant[HoldComplete[Expressions]]];
		iterN = makeApplication[coreConstant[HoldComplete["iterateDownValues"]], {freeVariable[nId], exprCore}];
		invBody = Fold[
			Function[{acc, st}, coreDisjunction[acc, coreEquality[optExpr, iterN, makeApplication[coreConstant[HoldComplete["some"], {0}], {coreConstant[HoldComplete[Expressions]], st}], {1}]]],
			coreEquality[optExpr, iterN, makeApplication[coreConstant[HoldComplete["some"], {0}], {coreConstant[HoldComplete[Expressions]], First[states]}], {1}],
			Rest[states]
		];
		invStmt = makeDependentFunctionType[ctx, {nId}, invBody];
		invProof = proveLassoInvariant[env, invStmt, Length[states]];
		If[ FailureQ[invProof],
			invProof,

			(* Now derive ForAll[n, Not[iterateDownValues[n, e0] == none]] from invProof *)
			finalStmt = makeDependentFunctionType[ctx, {nId}, coreNegation[env, coreEquality[optExpr, iterN, noneTerm, {1}]]];
			deriveNotNoneFromLassoInvariant[env, finalStmt, invProof, optExpr, noneTerm, states]
		],

		(* Mode "Rules": ForAll[n, SameQ[ReplaceAll[iterateReplaceAll[n, e0], "targetRules"], iterateReplaceAll[n, e0]] == "false"] *)
		iterN = makeApplication[coreConstant[HoldComplete["iterateReplaceAll"]], {freeVariable[nId], exprCore}];
		invBody = Fold[
			Function[{acc, st}, coreDisjunction[acc, coreEquality[coreConstant[HoldComplete[Expressions]], iterN, st, {1}]]],
			coreEquality[coreConstant[HoldComplete[Expressions]], iterN, First[states], {1}],
			Rest[states]
		];
		invStmt = makeDependentFunctionType[ctx, {nId}, invBody];
		invProof = proveLassoInvariant[env, invStmt, Length[states]];
		If[ FailureQ[invProof],
			invProof,

			finalStmt = makeDependentFunctionType[ctx, {nId},
				coreEquality[
					coreBooleans[],
					makeApplication[coreConstant[HoldComplete[SameQ]], {makeApplication[coreConstant[HoldComplete[ReplaceAll]], {iterN, coreConstant[HoldComplete["targetRules"]]}], iterN}],
					coreConstant[HoldComplete["false"]],
					{1}
				]
			];
			deriveNotFixedFromLassoInvariant[env, finalStmt, invProof, states]
		]
	]
]

(* Prove the disjunctive lasso invariant by induction on n, splitting Or branches and rewriting + Reflexivity *)
proveLassoInvariant[env_, invStmt_, numStates_Integer] := Module[{state, indState, closed},
	state = newProofState[env, invStmt, {}];
	indState = Quiet @ catchKernelFailure[runTactics[state, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Induction", n]}]];
	If[ FailureQ[indState],
		indState,

		(* Goal 1 (base case n = 0): close first disjunct by Reflexivity *)
		closed = closeDisjunctByReflexivity[indState, 1, numStates];
		If[ FailureQ[closed],
			closed,

			(* Goal 2 (step case k + 1): introduce k, ih; recursively split ih (left-nested Or) *)
			closed = Quiet @ catchKernelFailure[runTactics[closed, {TypeTheoryTactic["Introduce", k, ih]}]];
			If[ FailureQ[closed],
				closed,

				closed = splitAndCloseLassoStep[closed, numStates];
				verifyProofInKernel[env, invStmt, {}, closed]
			]
		]
	]
]

(* Close a goal A_1 || A_2 || ... || A_m (left-nested) where branch idx holds by Reflexivity *)
closeDisjunctByReflexivity[proof_TypeTheoryProof, idx_Integer, total_Integer] := Module[{cur = proof, pos = total},
	(* Left-nested: ((A_1 || A_2) || A_3) ... || A_total *)
	While[ pos > 1 && ! FailureQ[cur],
		If[ idx === pos,
			cur = Quiet @ catchKernelFailure[TypeTheoryTactic["Apply", "orIntroductionRight"][cur]];
			Break[],
			cur = Quiet @ catchKernelFailure[TypeTheoryTactic["Apply", "orIntroductionLeft"][cur]];
			pos = pos - 1
		]
	];
	If[ FailureQ[cur], cur, Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][cur]]]
]

(* Recursively case-split left-nested Or hypothesis 'ih' and close each leaf by rewriting + matching disjunct Reflexivity *)
splitAndCloseLassoStep[proof_TypeTheoryProof, numStates_Integer] := closeAllGoalsWith[
	proof,
	Function[cur,
		With[{d = First[cur]},
			{g = First[d["Goals"]]},
			{ctx = currentGoal[d, g]["Context"]},
			{orId = SelectFirst[Reverse[Keys[ctx]], Function[id, MatchQ[weakHeadNormalForm[d["Environment"], ctx, ctx[id]["Type"]], application[application[constantReference[HoldComplete[Or], _], _], _]]], None]},
			If[ orId =!= None,
				With[{nm = ctx[orId]["Name"]},
					Quiet @ catchKernelFailure[
						runTactics[
							Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][cur]],
							{}
						]
					]
				],
				(* Leaf branch: introduce any remaining hypothesis, rewrite with the equality hypothesis, try each disjunct 1..numStates *)
				With[{intro = introduceAll[cur]},
					closeLassoLeafBranch[intro, numStates]
				]
			]
		]
	]
]

closeLassoLeafBranch[proof_TypeTheoryProof, numStates_Integer] := Module[{d = First[proof], g, ctx, eqId, unfolded, rewritten, found},
	g = First[d["Goals"]];
	ctx = currentGoal[d, g]["Context"];
	eqId = SelectFirst[Reverse[Keys[ctx]], Function[id, MatchQ[weakHeadNormalForm[d["Environment"], ctx, ctx[id]["Type"]], application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]]], None];
	(* Unfold one step of iterateDownValues / iterateReplaceAll on the goal so ih's LHS appears! *)
	unfolded = unfoldIterStepInGoal[proof];
	rewritten = If[ eqId === None,
		unfolded,
		With[{nm = ctx[eqId]["Name"]},
			Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Rewrite", sym][unfolded]]]
		]
	];
	If[ FailureQ[rewritten],
		rewritten,

		found = SelectFirst[
			Range[numStates],
			Function[idx,
				With[{attempt = closeDisjunctByReflexivity[rewritten, idx, numStates]},
					! FailureQ[attempt] && Length[attempt["Goals"]] < Length[rewritten["Goals"]]
				]
			],
			None
		];
		If[ found === None,
			Failure["LassoBranchFailed", <||>],
			closeDisjunctByReflexivity[rewritten, found, numStates]
		]
	]
]

(* Unfold one step of iterateDownValues[successor[k], e] or iterateReplaceAll[successor[k], e] while keeping the recursive call folded! *)
unfoldIterStepInGoal[proof_TypeTheoryProof] := Module[{d = First[proof], g, cur, env, newType, newG, dvConst},
	g = First[d["Goals"]];
	cur = currentGoal[d, g];
	env = d["Environment"];
	dvConst = SelectFirst[
		environmentNames[env],
		Function[name, MatchQ[name, HoldComplete[s_String] /; StringStartsQ[s, "DownValues["]]],
		None
	];
	newType = ReplaceAll[
		cur["Type"],
		{
			term : application[application[constantReference[HoldComplete["iterateDownValues"], _], application[constantReference[HoldComplete["successor"], _], k_]], e_] /; dvConst =!= None :>
				With[
					{
						optExpr = Construct[application, coreConstant[HoldComplete[Option], {0}], coreConstant[HoldComplete[Expressions]]],
						noneTerm = Construct[application, coreConstant[HoldComplete["none"], {0}], coreConstant[HoldComplete[Expressions]]],
						prevCall = makeApplication[coreConstant[HoldComplete["iterateDownValues"]], {k, e}]
					},
					{
						stepped = makeApplication[
							coreConstant[recursorName[HoldComplete[Option]], {1, 0}],
							{
								coreConstant[HoldComplete[Expressions]],
								Construct[lambdaAbstraction, HoldComplete["o"], optExpr, optExpr, "Explicit"],
								noneTerm,
								Construct[lambdaAbstraction, HoldComplete["x"], coreConstant[HoldComplete[Expressions]], Construct[application, coreConstant[dvConst], boundVariable[0]], "Explicit"],
								prevCall
							}
						]
					},
					stepped /; True
				],
			term : application[application[constantReference[HoldComplete["iterateReplaceAll"], _], application[constantReference[HoldComplete["successor"], _], k_]], e_] :>
				With[
					{
						stepped = makeApplication[
							coreConstant[HoldComplete[ReplaceAll]],
							{makeApplication[coreConstant[HoldComplete["iterateReplaceAll"]], {k, e}], coreConstant[HoldComplete["targetRules"]]}
						]
					},
					stepped /; True
				]
		}
	];
	If[ newType === cur["Type"],
		proof,

		newG = freshMetavariableId[];
		proofState @ solveGoal[
			d,
			g,
			metavariable[newG],
			{newG -> <|"Context" -> cur["Context"], "Type" -> newType, "Case" -> None|>}
		]
	]
]

(* From invProof : ForAll[n, Or[iter[n, e0] == some[s_i], ...]], prove ForAll[n, Not[iter[n, e0] == none]] *)
deriveNotNoneFromLassoInvariant[env_, finalStmt_, invProof_TypeTheoryProof, optExpr_, noneTerm_, states_List] := Module[
	{state, invTerm = completedProofTerm[invProof], nId, hEqId, invHypId, goalId, ctx, d, closed},
	state = newProofState[env, finalStmt, {}];
	state = Quiet @ catchKernelFailure[runTactics[state, {TypeTheoryTactic["Introduce", n, hEq]}]];
	If[ FailureQ[state],
		state,

		(* Add invApplied = invTerm[n] as a local hypothesis via pendingAbstraction *)
		d = First[state];
		goalId = First[d["Goals"]];
		ctx = currentGoal[d, goalId]["Context"];
		nId = First[Keys[ctx]];
		invHypId = freshFreeVariable[];
		With[
			{
				invApplied = Construct[application, invTerm, freeVariable[nId]],
				newGoal = freshMetavariableId[]
			},
			{
				invAppliedType = betaNormalize[inferType[env, ctx, invApplied]]
			},
			{
				ctx2 = extendContext[ctx, invHypId, HoldComplete["hInv"], invAppliedType, "Explicit"]
			},
			{
				stepState = proofState @ solveGoal[
					d,
					goalId,
					Construct[application, pendingAbstraction[ctx2, {invHypId}, metavariable[newGoal]], invApplied],
					{newGoal -> <|"Context" -> ctx2, "Type" -> currentGoal[d, goalId]["Type"], "Case" -> None|>}
				]
			},
			(* Split the Or invariant; each leaf has iter[n, e0] == some[s_i] and iter[n, e0] == none -> prove False by Option recursor! *)
			closed = closeAllGoalsWith[stepState, Function[cur,
				With[{cd = First[cur]},
					{cg = First[cd["Goals"]]},
					{cctx = currentGoal[cd, cg]["Context"]},
					{orId = SelectFirst[Reverse[Keys[cctx]], Function[id, MatchQ[weakHeadNormalForm[env, cctx, cctx[id]["Type"]], application[application[constantReference[HoldComplete[Or], _], _], _]]], None]},
					If[ orId =!= None,
						With[{nm = cctx[orId]["Name"]},
							Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][cur]]]
						],
						With[{intro = introduceAll[cur]},
							closeSomeEqualsNoneBranch[intro, optExpr]
						]
					]
				]
			]];
			verifyProofInKernel[env, finalStmt, {}, closed]
		]
	]
]

(* Prove False in a branch that has hEq : t == none and hSome : t == some[s] *)
closeSomeEqualsNoneBranch[proof_TypeTheoryProof, optExpr_] := Module[
	{d = First[proof], g, ctx, env, eqIds, someHypId, noneHypId, rewritten, motive, discProof},
	g = First[d["Goals"]];
	ctx = currentGoal[d, g]["Context"];
	env = d["Environment"];
	someHypId = SelectFirst[Keys[ctx], Function[id, MatchQ[ctx[id]["Type"], application[application[application[constantReference[HoldComplete[Equal], _], _], _], application[application[constantReference[HoldComplete["some"], _], _], _]]]], None];
	noneHypId = SelectFirst[Keys[ctx], Function[id, MatchQ[ctx[id]["Type"], application[application[application[constantReference[HoldComplete[Equal], _], _], _], application[constantReference[HoldComplete["none"], _], _]]]], None];
	If[ someHypId === None || noneHypId === None,
		Failure["MissingOptionEquations", <||>],

		(* Rewrite t -> none in someHypId, or transport True along equalitySymmetry[someHyp] ++ noneHyp!
		   Even cleaner: build isSome : Option[Expressions] -> Prop := Option_rec[False, _ |-> True],
		   prove isSome[some[s]] = True by "trueIntroduction", transport along sym[someHyp] and noneHyp to get isSome[none] = False! *)
		With[
			{
				tTerm = Last[First[ctx[someHypId]["Type"]]],
				someTerm = Last[ctx[someHypId]["Type"]],
				noneTerm = Last[ctx[noneHypId]["Type"]],
				oId = freshFreeVariable[],
				xId = freshFreeVariable[]
			},
			{
				isSomeFn = makeLambda[
					extendContext[ctx, oId, HoldComplete["o"], optExpr, "Explicit"],
					{oId},
					makeApplication[
						coreConstant[recursorName[HoldComplete[Option]], {1, 0}],
						{
							coreConstant[HoldComplete[Expressions]],
							Construct[lambdaAbstraction, HoldComplete["m"], optExpr, universeSort[0], "Explicit"],
							coreFalse[],
							Construct[lambdaAbstraction, HoldComplete["x"], coreConstant[HoldComplete[Expressions]], coreTrue[], "Explicit"],
							freeVariable[oId]
						}
					]
				],
				eqSomeNone = makeApplication[
					coreConstant[HoldComplete["equalityTransitivity"], {1}],
					{
						optExpr,
						someTerm,
						tTerm,
						noneTerm,
						makeApplication[coreConstant[HoldComplete["equalitySymmetry"], {1}], {optExpr, tTerm, someTerm, freeVariable[someHypId]}],
						freeVariable[noneHypId]
					}
				]
			},
			{
				falseTerm = makeApplication[
					coreConstant[HoldComplete["equalitySubstitution"], {1}],
					{optExpr, isSomeFn, someTerm, noneTerm, eqSomeNone, coreConstant[HoldComplete["trueIntroduction"]]}
				]
			},
			proofState @ solveGoal[d, g, falseTerm, {}]
		]
	]
]

deriveNotFixedFromLassoInvariant[env_, finalStmt_, invProof_TypeTheoryProof, states_List] := Module[
	{state, invTerm = completedProofTerm[invProof], d, goalId, ctx, nId, invHypId, closed},
	state = newProofState[env, finalStmt, {}];
	state = Quiet @ catchKernelFailure[TypeTheoryTactic["Introduce", n][state]];
	If[ FailureQ[state],
		state,

		d = First[state];
		goalId = First[d["Goals"]];
		ctx = currentGoal[d, goalId]["Context"];
		nId = First[Keys[ctx]];
		invHypId = freshFreeVariable[];
		With[
			{
				invApplied = Construct[application, invTerm, freeVariable[nId]],
				newGoal = freshMetavariableId[]
			},
			{invAppliedType = betaNormalize[inferType[env, ctx, invApplied]]},
			{ctx2 = extendContext[ctx, invHypId, HoldComplete["hInv"], invAppliedType, "Explicit"]},
			{
				stepState = proofState @ solveGoal[
					d,
					goalId,
					Construct[application, pendingAbstraction[ctx2, {invHypId}, metavariable[newGoal]], invApplied],
					{newGoal -> <|"Context" -> ctx2, "Type" -> currentGoal[d, goalId]["Type"], "Case" -> None|>}
				]
			},
			closed = closeAllGoalsWith[stepState, Function[cur,
				With[{cd = First[cur]},
					{cg = First[cd["Goals"]]},
					{cctx = currentGoal[cd, cg]["Context"]},
					{orId = SelectFirst[Reverse[Keys[cctx]], Function[id, MatchQ[weakHeadNormalForm[env, cctx, cctx[id]["Type"]], application[application[constantReference[HoldComplete[Or], _], _], _]]], None]},
					If[ orId =!= None,
						With[{nm = cctx[orId]["Name"]},
							Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][cur]]]
						],
						With[{intro = introduceAll[cur]},
							With[{id2 = First[intro], g2 = First[First[intro]["Goals"]]},
								With[{ctxL = currentGoal[id2, g2]["Context"]},
									With[{eqId = SelectFirst[Reverse[Keys[ctxL]], Function[id, MatchQ[ctxL[id]["Type"], application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]]], None]},
										With[{nm = ctxL[eqId]["Name"]},
											Quiet @ catchKernelFailure[runTactics[intro, {Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Rewrite", sym]], TypeTheoryTactic["Reflexivity"]}]]
										]
									]
								]
							]
						]
					]
				]
			]];
			verifyProofInKernel[env, finalStmt, {}, closed]
		]
	]
]

(* ::Subsection:: *)
(*Global Rewrite Rule System Termination*)
terminationGlobalRules[heldRules_HoldComplete, environmentSpec_, Hold[opts___]] := Module[
	{environment, rulesList, weightResult, methodOpt, llmEval},
	environment = If[environmentSpec === Automatic, TypeTheoryEnvironment["Prelude"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[environment],
		environment,

		methodOpt = OptionValue[TypeTheoryTermination, {opts}, Method];
		llmEval = OptionValue[TypeTheoryTermination, {opts}, "LLMEvaluator"];
		rulesList = Replace[heldRules, HoldComplete[{rs___}] :> HoldComplete /@ Unevaluated[{rs}]];

		(* First check M4: linear polynomial weight interpretation *)
		weightResult = If[ useHeuristicQ[methodOpt] && rightSidesInertQ[{}, rulesList],
			reportProgress["Synthesizing polynomial weight interpretation...", 0.30];
			certifyRewriteRulesByWeight[environment, rulesList, heldRules],
			None
		];
		If[ AssociationQ[weightResult],
			weightResult,

			(* Next check M1/M5: try finding a concrete non-terminating instance / self-embedding witness *)
			reportProgress["Probing for rewrite non-termination witnesses...", 0.72];
			With[{nonTermResult = findRulesNonTerminationWitness[environment, rulesList, heldRules, opts]},
				If[ AssociationQ[nonTermResult],
					nonTermResult,

					<|
						"Status" -> "Undetermined",
						"Target" -> HoldForm @@ heldRules,
						"Proof" -> None,
						"Method" -> "SearchExhausted",
						"Verified" -> False
					|>
				]
			]
		]
	]
]

(* Synthesize linear polynomial weights w_h(u_1, ..., u_m) = c0 + Sum[c_j * u_j] (c0 >= 0, c_j >= 1)
   and KERNEL-PROVE w(rhs) < w(lhs) for every rule using an InductiveRecursor[Expressions] measure! *)
certifyRewriteRulesByWeight[environment_, rulesList_List, heldRules_HoldComplete] := Module[
	{parsedRules, heads, weightParams, constraints, sol, weights, measureEnv, ruleProofs},
	parsedRules = parseFirstOrderRule /@ rulesList;
	If[ MemberQ[parsedRules, $Failed] || parsedRules === {},
		None,

		heads = DeleteDuplicates[Catenate[#["Heads"] & /@ parsedRules]];
		(* Create integer weight variables: for each {headFullName, arity}, c0 >= 0 and c1..cm >= 1 *)
		weightParams = Association @ MapIndexed[
			Function[{ha, idx},
				ha -> {Subscript[\[FormalC], First[idx], 0], Table[Subscript[\[FormalC], First[idx], j], {j, Last[ha]}]}
			],
			heads
		];
		constraints = Join[
			Catenate[KeyValueMap[Function[{ha, params}, Join[{0 <= First[params] <= 4}, Thread[1 <= Last[params] <= 3]]], weightParams]],
			Catenate[ruleWeightConstraints[#, weightParams] & /@ parsedRules]
		];
		sol = TimeConstrained[
			Quiet @ FindInstance[And @@ constraints, Flatten[Values[weightParams]], Integers],
			2,
			{}
		];
		(* Fallback for nonlinear polynomial weight constraints (e.g. a[b[x]] :> b[a[x]]): fast finite grid search! *)
		If[ ! MatchQ[sol, {_List, ___}],
			sol = searchSmallWeightAssignment[weightParams, parsedRules]
		];
		If[ ! MatchQ[sol, {_List, ___}],
			None,

			weights = Association @ KeyValueMap[
				Function[{ha, params}, ha -> ReplaceAll[params, First[sol]]],
				weightParams
			];
			(* Build kernel-checked TypeTheoryDefinition "expressionWeight" : Expressions -> NonNegativeIntegers *)
			measureEnv = buildExpressionWeightEnvironment[environment, weights];
			If[ FailureQ[measureEnv],
				None,

				(* Prove ForAll[xs, expressionWeight[rhs] < expressionWeight[lhs]] for EVERY rule in the kernel! *)
				ruleProofs = MapIndexed[
					Function[{rule, idx},
						reportProgress[
							"Proving weight decrease for rule " <> IntegerString[First[idx]] <> "/" <> IntegerString[Length[parsedRules]] <> " in kernel...",
							0.50 + 0.42 * (First[idx] / Max[1, Length[parsedRules]])
						];
						proveRuleWeightDecrease[measureEnv, rule]
					],
					parsedRules
				];
				If[ AnyTrue[ruleProofs, FailureQ],
					None,

					<|
						"Status" -> "Terminating",
						"Target" -> HoldForm @@ heldRules,
						"Measure" -> Association @ KeyValueMap[
							Function[{ha, vals}, First[ha] -> <|"Constant" -> First[vals], "Coefficients" -> Last[vals]|>],
							weights
						],
						"MeasureDefinition" -> measureEnv["expressionWeight"],
						"RuleProofs" -> ruleProofs,
						"Proof" -> If[Length[ruleProofs] === 1, First[ruleProofs], ruleProofs],
						"Method" -> "PolynomialWeightInterpretation",
						"Verified" -> True
					|>
				]
			]
		]
	]
]

$patternConstructs = Pattern | Blank | BlankSequence | BlankNullSequence | Optional | Repeated | RepeatedNull | Except | HoldPattern | Verbatim | OptionsPattern | PatternSequence | OrderlessPatternSequence | Condition | PatternTest | Alternatives | Longest | Shortest | KeyValuePattern

(* The weight interpretation treats every head of a right side as a free constructor. That models evaluation only
   when nothing on a right side evaluates by itself: each symbol there is a variable, one of the defined symbols, whose
   rewriting the rules are, or an inert symbol, one with no values and no attributes but Temporary (a Module's), or
   List. *)
rightSidesInertQ[defined_List, rulesList_List] := AllTrue[
	rulesList,
	Function[rule, Replace[rule, {
		HoldComplete[(Rule | RuleDelayed)[lhs_, rhs_]] :> With[
			{variables = Cases[HoldComplete[lhs], Verbatim[Pattern][x_Symbol, _] :> HoldComplete[x], {0, Infinity}]},
			AllTrue[
				DeleteCases[DeleteDuplicates[Cases[HoldComplete[rhs], s_Symbol :> HoldComplete[s], {0, Infinity}, Heads -> True]], HoldComplete[HoldComplete]],
				Function[symbol, MemberQ[variables, symbol] || MemberQ[defined, symbol] || inertSymbolQ[symbol]]
			]
		],
		_ -> False
	}]]
]

inertSymbolQ[HoldComplete[List]] := True
inertSymbolQ[HoldComplete[symbol_Symbol]] := And[
	SubsetQ[{Temporary}, Attributes[symbol]],
	OwnValues[symbol] === {},
	DownValues[symbol] === {},
	UpValues[symbol] === {},
	SubValues[symbol] === {}
]

parseFirstOrderRule[HoldComplete[(Rule | RuleDelayed)[lhs_, rhs_]]] := Module[{vars, heads},
	vars = DeleteDuplicates[Cases[HoldComplete[lhs], HoldPattern[Verbatim[Pattern][x_Symbol, Verbatim[Blank][] | Verbatim[Blank][_Symbol]]] :> HoldComplete[x], {0, Infinity}]];
	(* A named blank, x_ or x_h, is a variable. Any other pattern construct left on the left side would be weighed as
	   data, so the rule is not first order *)
	If[ ! FreeQ[ReplaceAll[HoldComplete[lhs], Verbatim[Pattern][_Symbol, Verbatim[Blank][] | Verbatim[Blank][_Symbol]] -> Null], $patternConstructs],
		$Failed,

		With[
			{
				lhsTree = exprToFirstOrderTree[HoldComplete[lhs], vars],
				rhsTree = exprToFirstOrderTree[HoldComplete[rhs], vars]
			},
			If[ lhsTree === $Failed || rhsTree === $Failed,
				$Failed,

				heads = DeleteDuplicates[Cases[{lhsTree, rhsTree}, foApply[h_, args_List] :> {h, Length[args]}, {0, Infinity}]];
				<|"Variables" -> vars, "Left" -> lhsTree, "Right" -> rhsTree, "Heads" -> heads|>
			]
		]
	]
]

parseFirstOrderRule[_] := $Failed

exprToFirstOrderTree[HoldComplete[Verbatim[Pattern][x_Symbol, Verbatim[Blank][] | Verbatim[Blank][_Symbol]]], vars_List] := foVar[HoldComplete[x]]
exprToFirstOrderTree[HoldComplete[x_Symbol], vars_List] /; MemberQ[vars, HoldComplete[x]] := foVar[HoldComplete[x]]
exprToFirstOrderTree[HoldComplete[h_Symbol[args___]], vars_List] := With[
	{parsedArgs = exprToFirstOrderTree[#, vars] & /@ (HoldComplete /@ Unevaluated[{args}])},
	If[ MemberQ[parsedArgs, $Failed],
		$Failed,
		foApply[fullName[h], parsedArgs]
	]
]

exprToFirstOrderTree[HoldComplete[s_Symbol], _] := foConst[fullName[s]]
exprToFirstOrderTree[HoldComplete[n_Integer?NonNegative], _] := foNat[n]
exprToFirstOrderTree[_, _] := $Failed

ruleWeightConstraints[rule_Association, weightParams_Association] := Module[
	{wlVars, varRules, wL, wR, diff, coeffRules, constCoeff, varCoeffs},
	wlVars = Table[Subscript[\[FormalU], j], {j, Length[rule["Variables"]]}];
	varRules = AssociationThread[rule["Variables"], wlVars];
	wL = evalTreeWeight[rule["Left"], varRules, weightParams];
	wR = evalTreeWeight[rule["Right"], varRules, weightParams];
	diff = Expand[wL - wR];
	If[ wlVars === {},
		{diff >= 1},

		coeffRules = CoefficientRules[diff, wlVars];
		constCoeff = Lookup[Association[coeffRules], Key[ConstantArray[0, Length[wlVars]]], 0];
		varCoeffs = Values[KeyDrop[Association[coeffRules], {Key[ConstantArray[0, Length[wlVars]]]}]];
		Prepend[Thread[varCoeffs >= 0], constCoeff >= 1]
	]
]

evalTreeWeight[foVar[v_], varRules_, _] := varRules[v]
evalTreeWeight[foConst[_], _, _] := 1
evalTreeWeight[foNat[_], _, _] := 1
evalTreeWeight[foApply[h_, args_List], varRules_, weightParams_] := With[
	{params = weightParams[{h, Length[args]}]},
	First[params] + Total[MapThread[Times, {Last[params], evalTreeWeight[#, varRules, weightParams] & /@ args}]]
]

(* Fast bounded enumeration for nonlinear polynomial weight constraints when FindInstance gives {} *)
searchSmallWeightAssignment[weightParams_Association, parsedRules_List] := Module[
	{allVars, c0Vars, cjVars, domains, ruleConds, tuples, found},
	c0Vars = First /@ Values[weightParams];
	cjVars = Catenate[Last /@ Values[weightParams]];
	allVars = Join[c0Vars, cjVars];
	If[ Length[allVars] > 8,
		{},

		domains = Join[ConstantArray[{1, 0, 2}, Length[c0Vars]], ConstantArray[{1, 2}, Length[cjVars]]];
		ruleConds = And @@ Catenate[ruleWeightConstraints[#, weightParams] & /@ parsedRules];
		tuples = Tuples[domains];
		found = SelectFirst[
			tuples,
			Function[vals, TrueQ[Quiet[ReplaceAll[ruleConds, Thread[allVars -> vals]]]]],
			None
		];
		If[ found === None, {}, {Thread[allVars -> found]}]
	]
]

(* Build a TypeTheoryEnvironment extending environment with:
   "weightSequence" : {NonNegativeIntegers} -> {NonNegativeIntegers} -> NonNegativeIntegers (dot product of coefficients and arg weights)
   "expressionWeight" : Expressions -> NonNegativeIntegers (InductiveRecursor[Expressions]) *)
buildExpressionWeightEnvironment[environment_, weights_Association] := Module[{branchExpr},
	branchExpr = buildHeadDispatchHeld[Normal[weights]];
	Replace[branchExpr, HoldComplete[dispatch_] :> Quiet @ TypeTheoryEnvironment[environment, {
			TypeTheoryDefinition["listSum", Typed[
				Function[{Typed[l, {NonNegativeIntegers}]},
					InductiveRecursor[List][
						Typed[t, {NonNegativeIntegers}] |-> NonNegativeIntegers,
						0,
						{Typed[x, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[r, NonNegativeIntegers]} |-> x + r,
						l
					]
				],
				{NonNegativeIntegers} -> NonNegativeIntegers
			]],
			TypeTheoryDefinition["weightedDot", Typed[
				Function[{Typed[cs, {NonNegativeIntegers}], Typed[ws, {NonNegativeIntegers}]},
					InductiveRecursor[List][
						Typed[t, {NonNegativeIntegers}] |-> ({NonNegativeIntegers} -> NonNegativeIntegers),
						Typed[u, {NonNegativeIntegers}] |-> 0,
						{Typed[c, NonNegativeIntegers], Typed[crest, {NonNegativeIntegers}], Typed[rec, {NonNegativeIntegers} -> NonNegativeIntegers]} |->
							Function[{Typed[u, {NonNegativeIntegers}]},
								InductiveRecursor[List][
									Typed[s, {NonNegativeIntegers}] |-> NonNegativeIntegers,
									0,
									{Typed[w, NonNegativeIntegers], Typed[wrest, {NonNegativeIntegers}], Typed[unused, NonNegativeIntegers]} |-> w * c + rec[wrest],
									u
								]
							],
						cs
					][ws]
				],
				{NonNegativeIntegers} -> {NonNegativeIntegers} -> NonNegativeIntegers
			]],
			TypeTheoryDefinition["expressionWeight", Typed[
				Function[{Typed[e, Expressions]},
					InductiveRecursor[Expressions][
						Typed[x, Expressions] |-> NonNegativeIntegers,
						Typed[xs, Expressions...] |-> {NonNegativeIntegers},
						Typed[a, Atoms] |-> 1,
						{Typed[h, Expressions], Typed[arguments, Expressions...], Typed[hr, NonNegativeIntegers], Typed[ar, {NonNegativeIntegers}]} |-> dispatch,
						Typed[{}, {NonNegativeIntegers}],
						{Typed[x, Expressions], Typed[rest, Expressions...], Typed[xr, NonNegativeIntegers], Typed[rr, {NonNegativeIntegers}]} |-> Prepend[xr][rr],
						e
					]
				],
				Expressions -> NonNegativeIntegers
			]]
		}]]
]

buildHeadDispatchHeld[{}] := HoldComplete[1 + "listSum"[ar]]
buildHeadDispatchHeld[{{hName_String, arity_Integer} -> {c0_Integer, coeffs_List}, rest___}] := With[
	{
		elseHeld = buildHeadDispatchHeld[{rest}],
		coeffListHeld = buildNaturalListHeld[coeffs]
	},
	Replace[{elseHeld, coeffListHeld}, {HoldComplete[elseExpr_], HoldComplete[cList_]} :>
		HoldComplete[
			InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> NonNegativeIntegers,
				elseExpr,
				c0 + "weightedDot"[cList, ar],
				"and"[SameQ[h, "atom"["symbolAtom"[hName]]], "equal"[Length[ar], arity]]
			]
		]
	]
]

buildNaturalListHeld[{}] := HoldComplete[Typed[{}, {NonNegativeIntegers}]]
buildNaturalListHeld[{c_Integer, rest___}] := Replace[buildNaturalListHeld[{rest}], HoldComplete[r_] :> HoldComplete[Prepend[c][r]]]

(* Prove ForAll[{Typed[x1, Expressions], ...}, expressionWeight[rhs] < expressionWeight[lhs]] in the kernel! *)
proveRuleWeightDecrease[measureEnv_, rule_Association] := Module[
	{varIds, varMap, ctx, lhsCore, rhsCore, ineqCore, stmtCore, proof},
	varIds = Table[freshFreeVariable[], Length[rule["Variables"]]];
	varMap = AssociationThread[rule["Variables"], varIds];
	ctx = Fold[
		Function[{c, pair}, extendContext[c, Last[pair], First[pair], coreConstant[HoldComplete[Expressions]], "Explicit"]],
		<||>,
		Thread[{rule["Variables"], varIds}]
	];
	lhsCore = foTreeToCoreExpression[rule["Left"], varMap];
	rhsCore = foTreeToCoreExpression[rule["Right"], varMap];
	ineqCore = coreNaturalLess[
		Construct[application, coreConstant[HoldComplete["expressionWeight"]], rhsCore],
		Construct[application, coreConstant[HoldComplete["expressionWeight"]], lhsCore]
	];
	stmtCore = makeDependentFunctionType[ctx, varIds, ineqCore];
	(* Introduce variables, compute expressionWeight symbolically by Change/NormalForm, close with LinearArithmetic! *)
	proof = enhancedProveCore[measureEnv, stmtCore, {}, 3.0];
	If[ ! FailureQ[proof],
		proof,

		(* Explicitly unfold expressionWeight on both sides to linear arithmetic over expressionWeight[x_i] *)
		With[{state = introduceAll[newProofState[measureEnv, stmtCore, {}]]},
			With[{d = First[state]},
				{g = First[d["Goals"]]},
				{cur = currentGoal[d, g]},
				(* Read the introduced lhs/rhs from cur["Type"] so free variable IDs match cur["Context"]! *)
				With[{sides = Replace[weakHeadNormalForm[measureEnv, cur["Context"], cur["Type"]], {
					application[application[constantReference[HoldComplete[LessEqual], _], application[constantReference[HoldComplete["successor"], _], r_]], l_] :> {r, l},
					application[application[constantReference[HoldComplete[LessEqual], _], application[application[constantReference[HoldComplete[Plus], _], r_], naturalLiteral[1]]], l_] :> {r, l},
					_ :> None
				}]},
					If[ sides === None,
						Failure["WeightGoalShape", <||>],

						With[
							{
								wR = reduceExpressionWeightCore[measureEnv, cur["Context"], First[sides]],
								wL = reduceExpressionWeightCore[measureEnv, cur["Context"], Last[sides]]
							},
							{reducedGoal = coreNaturalLessEqual[coreNaturalPlus[wR, naturalLiteral[1]], wL]},
							With[{newGoalId = freshMetavariableId[]},
								If[ withKernelCaches[definitionallyEqualQ[measureEnv, cur["Context"], cur["Type"], reducedGoal]],
									With[
										{
											st2 = proofState @ solveGoal[d, g, metavariable[newGoalId], {newGoalId -> <|"Context" -> cur["Context"], "Type" -> reducedGoal, "Case" -> None|>}]
										},
										verifyProofInKernel[measureEnv, stmtCore, {}, Quiet @ catchKernelFailure[TypeTheoryTactic["LinearArithmetic"][st2]]]
									],
									Failure["WeightReductionMismatch", <||>]
								]
							]
						]
					]
				]
			]
		]
	]
]

reduceExpressionWeightCore[env_, context_, term_] := FixedPoint[
	Function[t,
		With[{w = weakHeadNormalForm[env, context, t]},
			Replace[w, {
				application[constantReference[HoldComplete["successor"], _], a_] :>
					Construct[application, coreConstant[HoldComplete["successor"]], reduceExpressionWeightCore[env, context, a]],
				application[application[constantReference[HoldComplete[Plus], _], a_], b_] :> coreNaturalPlus[reduceExpressionWeightCore[env, context, a], reduceExpressionWeightCore[env, context, b]],
				application[application[constantReference[HoldComplete[Times], _], a_], b_] :> coreNaturalTimes[reduceExpressionWeightCore[env, context, a], reduceExpressionWeightCore[env, context, b]],
				other_ :> other
			}]
		]
	],
	term,
	20
]

foTreeToCoreExpression[foVar[v_], varMap_Association] := freeVariable[varMap[v]]
foTreeToCoreExpression[foConst[name_String], _] := Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["symbolAtom"]], stringLiteralCore[name]]]
foTreeToCoreExpression[foNat[n_Integer], _] := Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["naturalAtom"]], naturalLiteral[n]]]
foTreeToCoreExpression[foApply[hName_String, args_List], varMap_Association] := makeApplication[
	coreConstant[HoldComplete["Construct"]],
	{
		Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["symbolAtom"]], stringLiteralCore[hName]]],
		foArgSequenceCore[foTreeToCoreExpression[#, varMap] & /@ args]
	}
]

foArgSequenceCore[{}] := Construct[application, coreConstant[HoldComplete["emptySequenceOf"], {0}], coreConstant[HoldComplete[Expressions]]]
foArgSequenceCore[{a_, rest___}] := makeApplication[
	coreConstant[HoldComplete["sequenceOfPrepend"], {0}],
	{coreConstant[HoldComplete[Expressions]], a, foArgSequenceCore[{rest}]}
]

stringLiteralCore[s_String] := Construct[application, coreConstant[HoldComplete["string"]], buildNatListCore[ToCharacterCode[s]]]

buildNatListCore[{}] := Construct[application, coreConstant[HoldComplete["{}"], {0}], coreNaturals[]]
buildNatListCore[{c_Integer, rest___}] := makeApplication[coreConstant[HoldComplete["Prepend"], {0}], {coreNaturals[], naturalLiteral[c], buildNatListCore[{rest}]}]

(* Try concrete instances of rule LHSes to find a lasso non-termination witness *)
findRulesNonTerminationWitness[environment_, rulesList_List, heldRules_HoldComplete, opts___] := Module[{testExprs, hit},
	testExprs = DeleteCases[
		Function[r, Replace[r, {HoldComplete[(Rule | RuleDelayed)[lhs_, _]] :> instantiatePatternWithZero[HoldComplete[lhs]], _ :> None}]] /@ rulesList,
		None
	];
	hit = SelectFirst[
		testExprs,
		Function[heldE,
			With[{res = Replace[{heldE, heldRules}, {HoldComplete[e_], HoldComplete[rs_]} :> terminationPointwiseRules[HoldComplete[e], HoldComplete[rs], environment, Hold[opts]]]},
				AssociationQ[res] && res["Status"] === "NonTerminating"
			]
		],
		None
	];
	If[ hit === None,
		None,
		Replace[{hit, heldRules}, {HoldComplete[e_], HoldComplete[rs_]} :> Append[terminationPointwiseRules[HoldComplete[e], HoldComplete[rs], environment, Hold[opts]], "Witness" -> HoldForm[e]]]
	]
]

instantiatePatternWithZero[HoldComplete[lhs_]] := ReplaceAll[HoldComplete[lhs], {
	Verbatim[Pattern][_, _] :> 0,
	Verbatim[Blank][___] :> 0
}]

(* Certify unbounded non-termination for unary self-embedding rule f[x_] := f[body[x]] (e.g. g[x_] := g[x + 1])
   in "DownValues[f]":
   Proves by induction on n : NonNegativeIntegers that Exists[{e : Expressions}, iterateDownValues[n, f[0]] == some[Construct[f, e]]],
   hence ForAll[n, Not[iterateDownValues[n, f[0]] == none]]! *)
certifySelfEmbeddingDivergence[env_, HoldComplete[symbol_Symbol], dvs_List] := Module[
	{cleanDvs = unwrapHeldDefinition /@ dvs, matchSelf, rulesDecls, dvName, iterEnv, headAtomExpr, seedExpr, invStmt, invProof, finalStmt, finalProof},
	matchSelf = SelectFirst[
		cleanDvs,
		Function[d, MatchQ[d, HoldComplete[SetDelayed[symbol[Verbatim[Pattern][_, Verbatim[Blank][]]], symbol[_]]]]],
		None
	];
	If[ matchSelf === None,
		None,

		rulesDecls = Quiet @ catchKernelFailure[TypeTheoryFormalize[symbol, env, "Meaning" -> "Rules"]];
		If[ FailureQ[rulesDecls],
			None,

			dvName = "DownValues[" <> SymbolName[Unevaluated[symbol]] <> "]";
			iterEnv = With[{dv = dvName},
				Quiet @ TypeTheoryEnvironment[env, Append[rulesDecls,
					TypeTheoryDefinition["iterateDownValues", Typed[
						Function[{Typed[n, NonNegativeIntegers], Typed[e, Expressions]},
							InductiveRecursor[NonNegativeIntegers][
								Typed[k, NonNegativeIntegers] |-> Option[Expressions],
								"some"[e],
								{Typed[k, NonNegativeIntegers], Typed[acc, Option[Expressions]]} |->
									InductiveRecursor[Option][
										Typed[o, Option[Expressions]] |-> Option[Expressions],
										Typed["none", Option[Expressions]],
										Typed[x, Expressions] |-> dv[x],
										acc
									],
								n
							]
						],
						NonNegativeIntegers -> Expressions -> Option[Expressions]
					]]
				]]
			];
			If[ FailureQ[iterEnv],
				None,

				(* Build step-preservation proof: ForAll[x : Expressions, Exists[y : Expressions, dvName[Construct[f, x]] == some[Construct[f, y]]]] *)
				With[
					{
						fAtom = Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["symbolAtom"]], stringLiteralCore[fullName[symbol]]]],
						zeroAtom = Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["naturalAtom"]], naturalLiteral[0]]],
						optExpr = Construct[application, coreConstant[HoldComplete[Option], {0}], coreConstant[HoldComplete[Expressions]]],
						noneTerm = Construct[application, coreConstant[HoldComplete["none"], {0}], coreConstant[HoldComplete[Expressions]]]
					},
					{
						mkCall = Function[arg, makeApplication[coreConstant[HoldComplete["Construct"]], {fAtom, foArgSequenceCore[{arg}]}]],
						rhsTemplate = Replace[matchSelf, HoldComplete[SetDelayed[symbol[Verbatim[Pattern][v_Symbol, _]], symbol[rhsArg_]]] :> {HoldComplete[v], HoldComplete[rhsArg]}]
					},
					{
						seedCall = mkCall[zeroAtom],
						stepImgFn = buildQuotedUnaryRhs[First[rhsTemplate], Last[rhsTemplate]]
					},
					If[ stepImgFn === $Failed,
						None,

						(* Prove ForAll[n, Exists[x : Expressions, iterateDownValues[n, f[0]] == some[f[x]]]] by induction on n! *)
						With[{nId = freshFreeVariable[], xId = freshFreeVariable[]},
							{
								ctxN = extendContext[<||>, nId, HoldComplete["n"], coreNaturals[], "Explicit"],
								ctxX = extendContext[<||>, xId, HoldComplete["x"], coreConstant[HoldComplete[Expressions]], "Explicit"]
							},
							{
								iterN = makeApplication[coreConstant[HoldComplete["iterateDownValues"]], {freeVariable[nId], seedCall}],
								someFx = makeApplication[coreConstant[HoldComplete["some"], {0}], {coreConstant[HoldComplete[Expressions]], mkCall[freeVariable[xId]]}]
							},
							{
								exBody = coreExists[coreConstant[HoldComplete[Expressions]], HoldComplete["x"], abstractFreeVariable[coreEquality[optExpr, iterN, someFx, {1}], xId], {1}]
							},
							{
								invStmtCore = makeDependentFunctionType[ctxN, {nId}, exBody],
								finalStmtCore = makeDependentFunctionType[ctxN, {nId}, coreNegation[iterEnv, coreEquality[optExpr, iterN, noneTerm, {1}]]]
							},
							invProof = proveSelfEmbeddingInvariant[iterEnv, invStmtCore, zeroAtom, stepImgFn, mkCall, optExpr];
							If[ FailureQ[invProof],
								None,

								finalProof = deriveNotNoneFromExistsInvariant[iterEnv, finalStmtCore, invProof, optExpr, noneTerm];
								If[ FailureQ[finalProof],
									None,

									<|
										"Status" -> "NonTerminating",
										"Target" -> HoldForm[symbol],
										"Witness" -> HoldForm[symbol[0]],
										"DivergenceInvariant" -> coreToTypeTheoryTerm[iterEnv, <||>, invStmtCore],
										"Statement" -> coreToTypeTheoryTerm[iterEnv, <||>, finalStmtCore],
										"Proof" -> finalProof,
										"Method" -> "SelfEmbeddingDivergenceInvariant",
										"Verified" -> True
									|>
								]
							]
						]
					]
				]
			]
		]
	]
]

buildQuotedUnaryRhs[varHeld_HoldComplete, rhsHeld_HoldComplete] := Module[{tree},
	tree = exprToFirstOrderTree[rhsHeld, {varHeld}];
	If[ tree === $Failed,
		$Failed,
		Function[argCore, foTreeToCoreWithArg[tree, varHeld, argCore]]
	]
]

foTreeToCoreWithArg[foVar[v_], v_, argCore_] := argCore
foTreeToCoreWithArg[foConst[name_String], _, _] := Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["symbolAtom"]], stringLiteralCore[name]]]
foTreeToCoreWithArg[foNat[n_Integer], _, _] := Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["naturalAtom"]], naturalLiteral[n]]]
foTreeToCoreWithArg[foApply[hName_String, args_List], v_, argCore_] := makeApplication[
	coreConstant[HoldComplete["Construct"]],
	{
		Construct[application, coreConstant[HoldComplete["atom"]], Construct[application, coreConstant[HoldComplete["symbolAtom"]], stringLiteralCore[hName]]],
		foArgSequenceCore[foTreeToCoreWithArg[#, v, argCore] & /@ args]
	}
]

proveSelfEmbeddingInvariant[env_, invStmtCore_, zeroAtom_, stepImgFn_, mkCall_, optExpr_] := Module[
	{st, indSt, d1, g1, ctx1, pred1, baseSolved, d2, g2, ctx2, ihId, xId, eqId, newG, exPred, exType, motive, minor, elimSt, d3, g3, ctx3, eqName, rewSt, d4, g4, ctx4, pred4, finalSt},
	st = newProofState[env, invStmtCore, {}];
	indSt = Quiet @ catchKernelFailure[runTactics[st, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Induction", n]}]];
	If[ FailureQ[indSt],
		indSt,

		(* Base case: witness zeroAtom, prove Reflexivity *)
		d1 = First[indSt];
		g1 = First[d1["Goals"]];
		ctx1 = currentGoal[d1, g1]["Context"];
		pred1 = Last[currentGoal[d1, g1]["Type"]];
		With[{eqG = freshMetavariableId[], eqBody = betaNormalize[Construct[application, pred1, zeroAtom]]},
			baseSolved = proofState @ solveGoal[
				d1,
				g1,
				makeApplication[coreConstant[HoldComplete["existsIntroduction"], {1}], {coreConstant[HoldComplete[Expressions]], pred1, zeroAtom, metavariable[eqG]}],
				{eqG -> <|"Context" -> ctx1, "Type" -> eqBody, "Case" -> None|>}
			];
			baseSolved = Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][baseSolved]];
			If[ FailureQ[baseSolved],
				baseSolved,

				(* Inductive step: introduce k, ih; unpack ih : Exists[x, iter[k, f[0]] == some[f[x]]]; rewrite; witness stepImgFn[x]; Reflexivity! *)
				baseSolved = Quiet @ catchKernelFailure[runTactics[baseSolved, {TypeTheoryTactic["Introduce", k, ih]}]];
				If[ FailureQ[baseSolved],
					baseSolved,

					d2 = First[baseSolved];
					g2 = First[d2["Goals"]];
					ctx2 = currentGoal[d2, g2]["Context"];
					ihId = Last[Keys[ctx2]];
					exType = ctx2[ihId]["Type"];
					exPred = Last[exType];
					xId = freshFreeVariable[];
					eqId = freshFreeVariable[];
					newG = freshMetavariableId[];
					With[
						{
							xCtx = extendContext[ctx2, xId, HoldComplete["xCur"], coreConstant[HoldComplete[Expressions]], "Explicit"]
						},
						{
							eqCtx = extendContext[xCtx, eqId, HoldComplete["hCurEq"], betaNormalize[Construct[application, exPred, freeVariable[xId]]], "Explicit"]
						},
						motive = Construct[lambdaAbstraction, HoldComplete["w"], exType, liftBoundVariables[currentGoal[d2, g2]["Type"], 1, 0], "Explicit"];
						minor = pendingAbstraction[eqCtx, {xId, eqId}, metavariable[newG]];
						elimSt = proofState @ solveGoal[
							d2,
							g2,
							makeApplication[coreConstant[recursorName[HoldComplete[Exists]], {1}], {coreConstant[HoldComplete[Expressions]], exPred, motive, minor, freeVariable[ihId]}],
							{newG -> <|"Context" -> eqCtx, "Type" -> currentGoal[d2, g2]["Type"], "Case" -> None|>}
						];
						rewSt = Quiet @ catchKernelFailure[TypeTheoryTactic["Rewrite", "hCurEq"][unfoldIterStepInGoal[elimSt]]];
						If[ FailureQ[rewSt],
							rewSt,

							d4 = First[rewSt];
							g4 = First[d4["Goals"]];
							ctx4 = currentGoal[d4, g4]["Context"];
							pred4 = Last[currentGoal[d4, g4]["Type"]];
							With[{nextWitness = stepImgFn[freeVariable[xId]], eqG2 = freshMetavariableId[]},
								finalSt = proofState @ solveGoal[
									d4,
									g4,
									makeApplication[coreConstant[HoldComplete["existsIntroduction"], {1}], {coreConstant[HoldComplete[Expressions]], pred4, nextWitness, metavariable[eqG2]}],
									{eqG2 -> <|"Context" -> ctx4, "Type" -> betaNormalize[Construct[application, pred4, nextWitness]], "Case" -> None|>}
								];
								finalSt = Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][finalSt]];
								verifyProofInKernel[env, invStmtCore, {}, finalSt]
							]
						]
					]
				]
			]
		]
	]
]

deriveNotNoneFromExistsInvariant[env_, finalStmtCore_, invProof_TypeTheoryProof, optExpr_, noneTerm_] := Module[
	{st, d, g, ctx, nId, invTerm = completedProofTerm[invProof], invApplied, invType, exPred, xId, eqId, newG, ctx2, motive, minor, elimSt, closed},
	st = newProofState[env, finalStmtCore, {}];
	st = Quiet @ catchKernelFailure[runTactics[st, {TypeTheoryTactic["Introduce", n, hNone]}]];
	If[ FailureQ[st],
		st,

		d = First[st];
		g = First[d["Goals"]];
		ctx = currentGoal[d, g]["Context"];
		nId = First[Keys[ctx]];
		invApplied = Construct[application, invTerm, freeVariable[nId]];
		invType = betaNormalize[inferType[env, ctx, invApplied]];
		exPred = Last[invType];
		xId = freshFreeVariable[];
		eqId = freshFreeVariable[];
		newG = freshMetavariableId[];
		With[{ctx1 = extendContext[ctx, xId, HoldComplete["xVal"], coreConstant[HoldComplete[Expressions]], "Explicit"]},
			ctx2 = extendContext[ctx1, eqId, HoldComplete["hSomeEq"], betaNormalize[Construct[application, exPred, freeVariable[xId]]], "Explicit"];
			motive = Construct[lambdaAbstraction, HoldComplete["w"], invType, liftBoundVariables[currentGoal[d, g]["Type"], 1, 0], "Explicit"];
			minor = pendingAbstraction[ctx2, {xId, eqId}, metavariable[newG]];
			elimSt = proofState @ solveGoal[
				d,
				g,
				makeApplication[coreConstant[recursorName[HoldComplete[Exists]], {1}], {coreConstant[HoldComplete[Expressions]], exPred, motive, minor, invApplied}],
				{newG -> <|"Context" -> ctx2, "Type" -> currentGoal[d, g]["Type"], "Case" -> None|>}
			];
			closed = closeSomeEqualsNoneBranch[elimSt, optExpr];
			verifyProofInKernel[env, finalStmtCore, {}, closed]
		]
	]
]
