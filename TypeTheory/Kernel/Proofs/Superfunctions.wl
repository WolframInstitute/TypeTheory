(* ::Package:: *)

(*
Superfunctions: kernel-certified proposition determination, sensible assumption abduction,
sensible consequence discovery, and termination analysis for formalized Wolfram Language code.

Everything in this file is UNTRUSTED: it lies outside $trustedSources and never modifies the
kernel's trust boundary. Every proof returned as verified is explicitly checked by the kernel's
type checker (checkHasType) before leaving this module.

Four exported superfunctions:

	TypeTheoryDetermine[proposition, environment, options]
		Determines whether proposition is "Proved", "Refuted" (with counterexample witness),
		"Independent" (certified by models satisfying both proposition and its negation), or
		"Undetermined" (honestly reporting search exhaustion alongside "ComputationallyDecidable").

	TypeTheoryAssumptions[proposition | openProof, environment, options]
		Finds ranked, sensible, non-vacuous, non-trivial assumptions A that turn an unprovable
		proposition into a kernel-checked theorem A => P (or fill open proof goals), combining
		symbolic domain abduction (Reduce/Resolve), tactic-residual lemma abduction, axiom diff,
		counterexample refinement, algebraic property catalog, and optional LLMFunction.

	TypeTheoryConsequences[proposition, environment, options]
		Discovers ranked, sensible, non-trivial consequences C following from proposition P,
		with inconsistency short-circuiting, exact proof-term relevance checking (h must occur
		free in the normalized proof term), non-background novelty filtering, and subsumption
		pruning.

	TypeTheoryTermination[target, ..., options]
		Checks termination of formalized Wolfram Language rewrite rule systems, expressions,
		direct definitions, and fueled While/recursive functions: concrete execution and
		kernel-checked lasso cycle proofs, linear polynomial weight interpretations for rewrite
		rules, affine Farkas ranking functions, divergence invariants, and conditional
		termination preconditions.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryDetermine]
PackageExported[TypeTheoryAssumptions]
PackageExported[TypeTheoryConsequences]
PackageExported[TypeTheoryTermination]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[verifyProofInKernel]
PackageScoped[enhancedProveCore]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryDetermine::usage = "TypeTheoryDetermine[proposition] determines whether proposition is \"Proved\", \"Refuted\", \"Independent\" or \"Undetermined\" in the default environment, returning an Association with kernel-checked certificates.\n\
TypeTheoryDetermine[proposition, environment] determines proposition in environment (a TypeTheoryEnvironment or library name).\n\
Options: Method -> Automatic (strictly offline heuristic; \"LLM\" or {\"Heuristic\", \"LLM\"} enables optional LLMFunction assistance), TimeConstraint -> 15, \"MaxModelSize\" -> 3, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."

TypeTheoryAssumptions::usage = "TypeTheoryAssumptions[proposition] finds ranked, sensible, non-vacuous, non-trivial assumptions that make proposition a kernel-checked theorem in the default environment.\n\
TypeTheoryAssumptions[proposition, environment] searches in environment.\n\
TypeTheoryAssumptions[openProof] extracts and simplifies sensible assumptions filling the open goals of an unfinished TypeTheoryProof.\n\
Returns a list of Associations <|\"Assumption\" -> term, \"Statement\" -> implication, \"Proof\" -> proof, ...|>.\n\
Options: Method -> Automatic, TimeConstraint -> 15, MaxItems -> 5, \"EquivalentConditions\" -> True, \"IncludeOpen\" -> False, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."

TypeTheoryConsequences::usage = "TypeTheoryConsequences[proposition] discovers ranked, sensible, non-trivial consequences of proposition in the default environment, each kernel-checked and verified to genuinely use proposition in its proof term.\n\
TypeTheoryConsequences[proposition, environment] searches in environment.\n\
If Not[proposition] is provable, short-circuits and returns False tagged with \"Inconsistent\" -> True.\n\
Returns a list of Associations <|\"Consequence\" -> term, \"Statement\" -> implication, \"Proof\" -> proof, ...|>.\n\
Options: Method -> Automatic, TimeConstraint -> 15, MaxItems -> 8, \"IncludeEquivalents\" -> False, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."

TypeTheoryTermination::usage = "TypeTheoryTermination[symbol] analyzes termination of a Wolfram Language function or rewrite symbol (formalized via TypeTheoryFormalize) and returns an Association with \"Status\" -> \"Terminating\" | \"NonTerminating\" | \"ConditionallyTerminating\" | \"Undetermined\" and kernel-checked certificates.\n\
TypeTheoryTermination[symbol, environment] analyzes symbol in environment.\n\
TypeTheoryTermination[expression, rules] checks pointwise termination or non-termination (lasso cycle) of expression under rules.\n\
TypeTheoryTermination[rules] checks global termination of a list of rewrite rules via polynomial weight interpretations or divergence witnesses.\n\
Options: Method -> Automatic, \"Meaning\" -> Automatic, \"MaxSteps\" -> 100, TimeConstraint -> 15, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."

verifyProofInKernel::usage = "verifyProofInKernel[environment, coreStatement, universeParameters, proof] verifies with the trusted kernel that proof is finished and its proof term has type coreStatement in environment."
enhancedProveCore::usage = "enhancedProveCore[environment, coreStatement, universeParameters, timeLimit] attempts to build a kernel-checked TypeTheoryProof of coreStatement using Automatic plus untrusted induction, cancellation, subtraction, integer linear arithmetic and Boolean case-splitting heuristics."


(* ::Section:: *)
(*Options and Attributes*)


Options[TypeTheoryDetermine] = {
	Method -> Automatic,
	TimeConstraint -> 15,
	"MaxModelSize" -> 3,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

Options[TypeTheoryAssumptions] = {
	Method -> Automatic,
	TimeConstraint -> 15,
	MaxItems -> 5,
	"EquivalentConditions" -> True,
	"IncludeOpen" -> False,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

Options[TypeTheoryConsequences] = {
	Method -> Automatic,
	TimeConstraint -> 15,
	MaxItems -> 8,
	"IncludeEquivalents" -> False,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

Options[TypeTheoryTermination] = {
	Method -> Automatic,
	"Meaning" -> Automatic,
	"MaxSteps" -> 100,
	TimeConstraint -> 15,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

SetAttributes[TypeTheoryDetermine, HoldFirst]
SetAttributes[TypeTheoryAssumptions, HoldFirst]
SetAttributes[TypeTheoryConsequences, HoldFirst]
SetAttributes[TypeTheoryTermination, HoldAllComplete]


(* ::Section:: *)
(*Shared Core Infrastructure and Kernel Trust Gate*)


(* Local proof-state utilities (self-contained so Superfunctions.wl stays completely decoupled from ProofStates.wl internals) *)
statementQ[Unevaluated[_Association]] := False
statementQ[Unevaluated[statement_]] :=
	FreeQ[ReplaceAll[HoldComplete[statement], (Rule | RuleDelayed)[_, _] -> Null], _Pattern | _Blank | _BlankSequence | _BlankNullSequence]

termExpressionQ[Unevaluated[_TypeTheoryTerm]] := True
termExpressionQ[Unevaluated[symbol_Symbol]] := MatchQ[OwnValues[symbol], {Verbatim[RuleDelayed][_, _TypeTheoryTerm]}]
termExpressionQ[_] := False

proofState[data_Association] := TypeTheoryProof[data]

startProof[environment_, held_HoldComplete, Hold[___]] := Replace[held, HoldComplete[stmt_] :> TypeTheoryProof[stmt, environment]]

newProofState[environment_, statement_, universeParameters_List] := With[{root = freshMetavariableId[]},
	proofState[<|
		"Environment" -> environment,
		"Statement" -> statement,
		"UniverseParameters" -> universeParameters,
		"Root" -> root,
		"Goals" -> {root},
		"Metavariables" -> <|root -> <|"Context" -> <||>, "Type" -> statement, "Case" -> None|>|>,
		"Assignments" -> <||>
	|>]
]

runTactics[state_, tactics_List] := Fold[Function[{current, tactic}, If[FailureQ[current], current, tactic[current]]], state, tactics]

currentGoal[data_, goal_] := With[{entry = data["Metavariables"][goal]},
	<|
		"Context" -> Function[hypothesis, Append[hypothesis, "Type" -> instantiateProofTerm[data, hypothesis["Type"]]]] /@ entry["Context"],
		"Type" -> instantiateProofTerm[data, entry["Type"]]
	|>
]

solveGoal[data_, goal_, term_, newGoals_List] := Join[data, <|
	"Assignments" -> Append[data["Assignments"], goal -> term],
	"Metavariables" -> Join[data["Metavariables"], Association[newGoals]],
	"Goals" -> Join[Keys[newGoals], DeleteCases[data["Goals"], goal]]
|>]

contextScope[context_Association] := Association @ KeyValueMap[Function[{id, entry}, entry["Name"] -> {freeVariable[id], entry["Type"]}], context]

mentionedFreeVariables[term_] := Union[Cases[term, freeVariable[id_] :> id, {0, Infinity}]]

neededContext[context_Association, term_] := With[
	{
		needed = FixedPoint[
			Function[ids, Union[ids, mentionedFreeVariables[Function[id, {context[id]["Type"], Lookup[context[id], "Value", {}]}] /@ ids]]],
			Intersection[mentionedFreeVariables[term], Keys[context]]
		]
	},
	KeySelect[context, Function[id, MemberQ[needed, id]]]
]

naturalNumberTypeQ[environment_, context_, type_] := MatchQ[weakHeadNormalForm[environment, context, type], constantReference[HoldComplete[NonNegativeIntegers], _]]
integerTypeQ[environment_, type_] := type === constantReference[HoldComplete[Integers], {}] && constantDeclaredQ[environment, HoldComplete["integerRelation"]]
rationalTypeQ[environment_, type_] := type === constantReference[HoldComplete[Rationals], {}] && constantDeclaredQ[environment, HoldComplete["rationalRelation"]]

conclusionName[dependentFunctionType[_, _, codomain_, _]] := conclusionName[codomain]
conclusionName[type_] := Replace[First[applicationSpine[type]], {constantReference[name_, _] :> name, _ -> None}]

(* Introduce all leading universal binders and hypotheses via the exported "Introduce" tactic *)
introducedHypotheses[data_Association, goal_, _Integer] := Module[{cur = proofState[data], next},
	While[ ! FailureQ[cur] && ! goalsClosedQ[cur],
		next = Quiet @ catchKernelFailure[TypeTheoryTactic["Introduce"][cur]];
		If[ FailureQ[next],
			Break[],
			cur = next
		]
	];
	First[cur]
]

(* Resolve any local pendingAbstraction wrappers bottom-up BEFORE ProofStates's instantiateProofTerm runs,
   using memoization so each metavariable assignment is resolved at most once. *)
finalizeSuperProof[TypeTheoryProof[data_Association]] := If[ data["Goals"] =!= {},
	proofState[data],
	Module[{asg = data["Assignments"], memo = <||>, resolveTerm, rawTerm},
		resolveTerm[term_] := ReplaceAll[
			term,
			{
				metavariable[id_] /; KeyExistsQ[asg, id] :> With[{v = Lookup[memo, id, memo[id] = resolveTerm[asg[id]]]}, v /; True],
				pendingAbstraction[ctx_, ids_, body_] :> With[{v = makeLambda[ctx, ids, resolveTerm[body]]}, v /; True]
			}
		];
		rawTerm = resolveTerm[metavariable[data["Root"]]];
		rawTerm = instantiateProofTerm[Append[data, "Assignments" -> <|data["Root"] -> rawTerm|>], metavariable[data["Root"]]];
		proofState[Append[data, "Assignments" -> <|data["Root"] -> rawTerm|>]]
	]
]


(* Strict kernel check: every finished proof returned as verified must pass checkHasType in the trusted kernel. *)
verifyProofInKernel[environment_, coreStatement_, universeParameters_List, proof_TypeTheoryProof] := Module[{finalProof, term, checked},
	If[ ! goalsClosedQ[proof],
		Failure["ProofIncomplete", <|
			"MessageTemplate" -> "The proof still has open goals.",
			"MessageParameters" -> {}
		|>],

		finalProof = finalizeSuperProof[proof];
		term = Quiet @ catchKernelFailure[completedProofTerm[finalProof]];
		If[ FailureQ[term],
			term,

			checked = Quiet @ catchKernelFailure[
				withKernelCaches[
					Block[{$termsChecked = False, $universeParameterNames = universeParameters},
						checkHasType[environment, <||>, term, coreStatement]
					]
				]
			];
			If[ FailureQ[checked],
				Failure["KernelVerificationFailed", <|
					"MessageTemplate" -> "The kernel rejected the candidate proof term.",
					"MessageParameters" -> {},
					"Reason" -> checked
				|>],

				finalProof
			]
		]
	]
]
verifyProofInKernel[_, _, _, failure_Failure] := failure
verifyProofInKernel[_, _, _, other_] := Failure["KernelVerificationFailed", <|
	"MessageTemplate" -> "Expected a TypeTheoryProof, not `1`.",
	"MessageParameters" -> {other}
|>]


(* Resolve environment argument: TypeTheoryEnvironment, library name string, or default *)
resolveEnvironmentArg[environment_?environmentQ] := environment
resolveEnvironmentArg[name_String] := TypeTheoryEnvironment[name]
resolveEnvironmentArg[other_] := Failure["InvalidEnvironment", <|
	"MessageTemplate" -> "`1` is not a TypeTheoryEnvironment or library environment name.",
	"MessageParameters" -> {other}
|>]


(* Resolve a held proposition (surface statement or TypeTheoryTerm) in an environment and check it lives in Prop. *)
SetAttributes[resolveProposition, HoldFirst]
resolveProposition[statement_, environmentSpec_] := Module[{environment, held, started, coreStatement, universeParameters, isProp},
	If[ termExpressionQ[Unevaluated[statement]],
		With[{evaluated = statement},
			environment = If[ environmentSpec === Automatic,
				termEnvironment[evaluated],
				resolveEnvironmentArg[environmentSpec]
			];
			held = heldTerm[evaluated]
		],

		environment = If[ environmentSpec === Automatic,
			defaultEnvironment[],
			resolveEnvironmentArg[environmentSpec]
		];
		held = HoldComplete[statement]
	];
	If[ FailureQ[environment],
		environment,

		started = Quiet @ catchKernelFailure[startProof[environment, held, Hold[]]];
		If[ FailureQ[started],
			started,

			coreStatement = proofStatement[started];
			universeParameters = proofUniverseParameters[started];
			isProp = TrueQ @ Quiet @ catchKernelFailure[
				withKernelCaches[
					Block[{$universeParameterNames = universeParameters},
						propositionQ[environment, <||>, coreStatement]
					]
				]
			];
			If[ ! isProp,
				Failure["NotAProposition", <|
					"MessageTemplate" -> "The term `1` is not a proposition (its type does not reduce to Prop).",
					"MessageParameters" -> {coreToTypeTheoryTerm[environment, <||>, coreStatement]}
				|>],

				<|
					"Environment" -> environment,
					"CoreStatement" -> coreStatement,
					"UniverseParameters" -> universeParameters,
					"SurfaceTerm" -> coreToTypeTheoryTerm[environment, <||>, coreStatement]
				|>
			]
		]
	]
]


(* Method parsing: strictly offline by default (Method -> Automatic -> {"Heuristic"}). *)
resolveMethodList[Automatic] := {"Heuristic"}
resolveMethodList["Heuristic"] := {"Heuristic"}
resolveMethodList["LLM"] := {"LLM"}
resolveMethodList[methods_List] := Select[methods, MatchQ[#, "Heuristic" | "LLM"] &]
resolveMethodList[_] := {"Heuristic"}

useHeuristicQ[method_] := MemberQ[resolveMethodList[method], "Heuristic"]
useLLMQ[method_] := MemberQ[resolveMethodList[method], "LLM"]


(* Native Wolfram Language progress bar and shared deadline guard *)
$inSuperfunctionProgress = False
$progressText = ""
$progressFraction = Indeterminate
$superfunctionDeadline = Infinity

reportProgress[text_String, fraction_ : Indeterminate] := (
	$progressText = text;
	$progressFraction = fraction;
)

deadlineExceededQ[] := NumericQ[$superfunctionDeadline] && AbsoluteTime[] >= $superfunctionDeadline

remainingBudget[fallback_ : 5] := If[ NumericQ[$superfunctionDeadline],
	Max[0.2, Min[fallback, $superfunctionDeadline - AbsoluteTime[]]],
	fallback
]

(* The time a candidate's proof gets when it tries again after running out of floor seconds: twice its fair share of
   what is left of the budget and at least twice floor, bounded by the deadline; without a deadline, four times floor.
   Only the retry grows, so every answer the first pass finds stays found, and the time left over finds the slow
   ones: 4 <= n => n^2 <= 2^n took 2.0 s on one kernel and 2.9 s on the next, and a fixed 2.5 s dropped it. *)
(* A step's time limit given as its value at the default budget of 15 s, scaled with the budget of the call: TimeConstraint
   is then the one dial, and a slower machine given a larger budget gets it for every step, not only for the steps
   bounded by the deadline. At the default budget the scale is 1; findAssumptions sets it, and without a time limit
   it is 4, so that no step runs without a limit. *)
$superfunctionScale = 1

budgetScaled[seconds_] := seconds * $superfunctionScale

superfunctionScale[timeBudget_] := If[ timeBudget < Infinity, timeBudget / 15, 4 ]

retryProofBudget[floor_, candidatesLeft_Integer] := If[ NumericQ[$superfunctionDeadline],
	remainingBudget[Max[2 * floor, 2 * ($superfunctionDeadline - AbsoluteTime[]) / Max[1, candidatesLeft]]],
	4 * floor
]

SetAttributes[withSuperfunctionProgress, HoldAll]
withSuperfunctionProgress[title_String, progressOpt_, timeBudget_, body_] := Module[{effectiveProgress, deadline},
	effectiveProgress = Replace[progressOpt, {
		Automatic :> ($ProgressReporting =!= False),
		True -> True,
		_ -> False
	}];
	deadline = If[ NumericQ[timeBudget] && timeBudget > 0, AbsoluteTime[] + timeBudget, Infinity ];
	Block[
		{
			$superfunctionDeadline = If[ NumericQ[$superfunctionDeadline], Min[$superfunctionDeadline, deadline], deadline ],
			$progressText = "Starting...",
			$progressFraction = Indeterminate
		},
		If[ TrueQ[effectiveProgress] && ! TrueQ[$inSuperfunctionProgress] && NameQ["Progress`EvaluateWithProgress"],
			Block[{$inSuperfunctionProgress = True},
				Progress`EvaluateWithProgress[
					body,
					<|
						"Text" :> $progressText,
						"Progress" :> $progressFraction,
						"ElapsedTime" -> Automatic
					|>,
					ProgressReporting -> If[progressOpt === Automatic, Automatic, True],
					Title -> title
				]
			],
			body
		]
	]
]


(* Core term builders (always computing parts before wrapping held core heads). *)
coreConstant[name_HoldComplete, levels_List : {}] := Construct[constantReference, name, levels]
coreFalse[] := coreConstant[HoldComplete[False]]
coreTrue[] := coreConstant[HoldComplete[True]]
coreNaturals[] := coreConstant[HoldComplete[NonNegativeIntegers]]
coreBooleans[] := coreConstant[HoldComplete[Booleans]]
coreIntegers[] := coreConstant[HoldComplete[Integers]]
coreRationals[] := coreConstant[HoldComplete[Rationals]]

coreNegation[environment_, statement_] := If[ constantDeclaredQ[environment, HoldComplete[Not]],
	Construct[application, coreConstant[HoldComplete[Not]], statement],
	With[{lifted = liftBoundVariables[coreFalse[], 1, 0]},
		Construct[dependentFunctionType, HoldComplete[\[FormalX]], statement, lifted, "Explicit"]
	]
]

coreImplication[premise_, conclusion_] := With[{lifted = liftBoundVariables[conclusion, 1, 0]},
	Construct[dependentFunctionType, HoldComplete[\[FormalX]], premise, lifted, "Explicit"]
]

coreConjunction[left_, right_] := makeApplication[coreConstant[HoldComplete[And]], {left, right}]
coreDisjunction[left_, right_] := makeApplication[coreConstant[HoldComplete[Or]], {left, right}]
coreEquality[type_, left_, right_, levels_List : {1}] := makeApplication[coreConstant[HoldComplete[Equal], levels], {type, left, right}]
coreNaturalLessEqual[left_, right_] := makeApplication[coreConstant[HoldComplete[LessEqual]], {left, right}]
coreNaturalLess[left_, right_] := makeApplication[coreConstant[HoldComplete[Less]], {left, right}]
coreNaturalPlus[left_, right_] := makeApplication[coreConstant[HoldComplete[Plus]], {left, right}]
coreNaturalTimes[left_, right_] := makeApplication[coreConstant[HoldComplete[Times]], {left, right}]
coreNaturalPower[left_, right_] := makeApplication[coreConstant[HoldComplete[Power]], {left, right}]
coreNaturalSubtract[left_, right_] := makeApplication[coreConstant[HoldComplete[Subtract]], {left, right}]

coreIntegerOfNatural[term_] := Construct[application, coreConstant[HoldComplete["integerOfNatural"]], term]
coreIntegerNegation[term_] := Construct[application, coreConstant[HoldComplete["integerNegation"]], term]
coreIntegerLiteral[n_Integer?NonNegative] := coreIntegerOfNatural[naturalLiteral[n]]
coreIntegerLiteral[n_Integer?Negative] := coreIntegerNegation[coreIntegerOfNatural[naturalLiteral[-n]]]
coreIntegerAddition[left_, right_] := makeApplication[coreConstant[HoldComplete["integerAddition"]], {left, right}]
coreIntegerSubtraction[left_, right_] := makeApplication[coreConstant[HoldComplete["integerSubtraction"]], {left, right}]
coreIntegerMultiplication[left_, right_] := makeApplication[coreConstant[HoldComplete["integerMultiplication"]], {left, right}]
coreIntegerLessEqual[left_, right_] := makeApplication[coreConstant[HoldComplete["integerLessEqual"]], {left, right}]
coreIntegerLess[left_, right_] := makeApplication[coreConstant[HoldComplete["integerLess"]], {left, right}]

coreExists[type_, name_HoldComplete, body_, levels_List : {1}] := With[
	{predicate = Construct[lambdaAbstraction, name, type, body, "Explicit"]},
	makeApplication[coreConstant[HoldComplete[Exists], levels], {type, predicate}]
]

coreTermSize[term_] := LeafCount[term]

(* Complexity metric for non-triviality comparisons on core propositions *)
coreComplexity[application[f_, a_]] := 1 + coreComplexity[f] + coreComplexity[a]
coreComplexity[dependentFunctionType[_, dom_, cod_, _]] := 1 + coreComplexity[dom] + coreComplexity[cod]
coreComplexity[lambdaAbstraction[_, dom_, body_, _]] := 1 + coreComplexity[dom] + coreComplexity[body]
coreComplexity[localDefinition[_, type_, val_, body_]] := 1 + coreComplexity[type] + coreComplexity[val] + coreComplexity[body]
coreComplexity[projection[_, _, inner_]] := 1 + coreComplexity[inner]
coreComplexity[_] := 1


(* Check whether Decidable[coreStatement] synthesizes in environment *)
decidableInstanceQ[environment_, coreStatement_, universeParameters_List] := If[
	! constantDeclaredQ[environment, HoldComplete[Decidable]],
	False,

	TrueQ @ Quiet @ catchKernelFailure[
		withElaborationState[{environment, <||>, <||>, universeParameters},
			With[{decType = Construct[application, coreConstant[HoldComplete[Decidable]], coreStatement]},
				! FailureQ[findInstance[decType]]
			]
		]
	]
]


(* Extract axiom closure and constructivity boolean from a verified proof *)
proofAxiomSummary[proof_TypeTheoryProof] := Module[{axioms, nonConstructive},
	axioms = Quiet[TypeTheoryAxiomClosure[proof]];
	If[ AssociationQ[axioms],
		nonConstructive = {"choice", "propositionalExtensionality", "quotientSoundness", "excludedMiddle", "functionExtensionality"};
		<|
			"Axioms" -> axioms,
			"Constructive" -> ! AnyTrue[Keys[axioms], Function[key, MemberQ[nonConstructive, key]]]
		|>,

		<|"Axioms" -> <||>, "Constructive" -> True|>
	]
]


(* Convert a core value literal to a plain Wolfram Language value *)
coreLiteralToValue[naturalLiteral[n_Integer]] := n
coreLiteralToValue[constantReference[HoldComplete["zero"], _]] := 0
coreLiteralToValue[application[constantReference[HoldComplete["successor"], _], inner_]] := Replace[coreLiteralToValue[inner], n_Integer :> n + 1]
coreLiteralToValue[application[constantReference[HoldComplete["integerOfNatural"], _], inner_]] := coreLiteralToValue[inner]
coreLiteralToValue[application[constantReference[HoldComplete["integerNegation"], _], inner_]] := Replace[coreLiteralToValue[inner], n_Integer :> -n]
coreLiteralToValue[constantReference[HoldComplete["true"], _]] := True
coreLiteralToValue[constantReference[HoldComplete["false"], _]] := False
coreLiteralToValue[other_] := other

nameToKey[HoldComplete[name_Symbol]] := SymbolName[Unevaluated[name]]
nameToKey[HoldComplete[name_String]] := name
nameToKey[other_] := ToString[other]


(* Extract counterexample values from a kernel-checked proof of Not[ForAll[xs, body]] *)
extractCounterexampleFromProof[environment_, universalCore_, proof_TypeTheoryProof] := Module[
	{term, body, spine, arguments, binderNames, pairs},
	term = Quiet @ catchKernelFailure[betaNormalize[completedProofTerm[proof]]];
	If[ FailureQ[term],
		None,

		body = Replace[term, {
			lambdaAbstraction[_, _, inner_, _] :> inner,
			_ :> None
		}];
		If[ body === None,
			None,

			(* Find application of boundVariable[0] inside the negation proof body *)
			spine = Cases[body, app_application /; First[applicationSpine[app]] === boundVariable[0] :> Last[applicationSpine[app]], {0, Infinity}];
			If[ spine === {},
				None,

				arguments = First[SortBy[spine, -Length[#] &]];
				binderNames = universalBinderNames[environment, <||>, universalCore];
				pairs = MapThread[
					Function[{name, arg}, If[ MatchQ[coreLiteralToValue[arg], _Integer | True | False], name -> coreLiteralToValue[arg], Nothing]],
					{Take[binderNames, Min[Length[binderNames], Length[arguments]]], Take[arguments, Min[Length[binderNames], Length[arguments]]]}
				];
				If[pairs === {}, None, Association[pairs]]
			]
		]
	]
]

universalBinderNames[environment_, context_, term_] := Replace[weakHeadNormalForm[environment, context, term], {
	dependentFunctionType[name_, domain_, codomain_, binder_] :> With[{id = freshFreeVariable[]},
		If[ ! propositionQ[environment, context, domain],
			Prepend[
				universalBinderNames[environment, extendContext[context, id, name, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]]],
				nameToKey[name]
			],
			{}
		]
	],
	_ :> {}
}]


(* Extract witness values from a kernel-checked proof of Exists[xs, body] *)
extractWitnessFromProof[environment_, existentialCore_, proof_TypeTheoryProof] := Module[{term, values, names},
	term = Quiet @ catchKernelFailure[betaNormalize[completedProofTerm[proof]]];
	If[ FailureQ[term],
		None,

		values = extractExistsWitnessValues[term];
		names = existentialBinderNames[environment, <||>, existentialCore];
		If[ values === {} || Length[values] > Length[names],
			None,

			AssociationThread[Take[names, Length[values]], values]
		]
	]
]

extractExistsWitnessValues[term_] := Replace[applicationSpine[term], {
	{constantReference[HoldComplete["existsIntroduction"], _], {_, _, witness_, rest_}} :>
		Prepend[extractExistsWitnessValues[rest], coreLiteralToValue[witness]],
	_ :> {}
}]

existentialBinderNames[environment_, context_, term_] := Replace[weakHeadNormalForm[environment, context, term], {
	application[application[constantReference[HoldComplete[Exists], _], type_], predicate_] :> With[
		{name = Replace[predicate, {lambdaAbstraction[n_, _, _, _] :> nameToKey[n], _ :> "x"}], id = freshFreeVariable[]},
		Prepend[
			existentialBinderNames[
				environment,
				extendContext[context, id, HoldComplete[x], type, "Explicit"],
				betaNormalize[Construct[application, predicate, freeVariable[id]]]
			],
			name
		]
	],
	_ :> {}
}]


(* ::Section:: *)
(*Enhanced Untrusted Prover (All Outputs Strictly Kernel-Verified)*)


(* Start a proof directly from a core statement *)
proveFromCore[environment_, coreStatement_, universeParameters_List, tactics_List] := Module[{state, finished},
	state = newProofState[environment, coreStatement, universeParameters];
	finished = Quiet @ catchKernelFailure[runTactics[state, tactics]];
	verifyProofInKernel[environment, coreStatement, universeParameters, finished]
]

makeHeldName[prefix_String, id_Integer] := With[{s = prefix <> IntegerString[id]}, HoldComplete[s]]

(* Run tacticFn on remaining open goals, stopping immediately if a step makes no progress *)
closeAllGoalsWith[state_TypeTheoryProof, tacticFn_] := Module[{cur = state, next, step = 0},
	While[ ! FailureQ[cur] && ! goalsClosedQ[cur] && step < 40,
		next = tacticFn[cur];
		If[ FailureQ[next] || next === cur,
			cur = If[FailureQ[next], next, Failure["NoProgress", <||>]];
			Break[],
			cur = next
		];
		step = step + 1
	];
	cur
]

closeGoalBasic[proof_TypeTheoryProof] := Module[{prepared, attempt},
	attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][proof]];
	If[ ! FailureQ[attempt],
		attempt,

		attempt = Quiet @ catchKernelFailure[closeContradictoryDisequalityInState[proof]];
		If[ ! FailureQ[attempt],
			attempt,

			prepared = Quiet @ catchKernelFailure[applyEasyImplicationHypotheses[proof]];
			If[ MatchQ[prepared, _TypeTheoryProof] && prepared =!= proof,
				attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][prepared]];
				If[ ! FailureQ[attempt],
					attempt,
					trySpecializedBasicTactics[prepared]
				],
				trySpecializedBasicTactics[proof]
			]
		]
	]
]

(* Unfold Power[base, successor[exp]] -> Power[base, exp] * base inside goal (definitionally equal in Prelude) *)
unfoldPowerSuccessorInGoal[proof_TypeTheoryProof] := Module[{d = First[proof], g, cur, env, newType, newG},
	If[ d["Goals"] === {},
		proof,

		g = First[d["Goals"]];
		cur = currentGoal[d, g];
		env = d["Environment"];
		newType = ReplaceAll[
			cur["Type"],
			application[application[constantReference[HoldComplete[Power], _], base_], application[constantReference[HoldComplete["successor"], _], exp_]] :>
				With[{rew = coreNaturalTimes[coreNaturalPower[base, exp], base]}, rew /; True]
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
]

(* Prove natural inequality a <= b by contradiction via lessEqualTotality (handles x^2 + y^2 == 25 |- x <= 5 via NonlinearArithmetic!) *)
proveNaturalBoundByContradictionInState[proof_TypeTheoryProof] := Module[{d = First[proof], g, cur, env, aTerm, bTerm, totApplied, orType, idL, idR, gL, gR, ctxL, ctxR, motive, elimTerm, splitSt, closed},
	g = First[d["Goals"]];
	cur = currentGoal[d, g];
	env = d["Environment"];
	If[ ! constantDeclaredQ[env, HoldComplete["lessEqualTotality"]] || ! constantDeclaredQ[env, HoldComplete["falseElimination"]],
		Failure["Unavailable", <||>],

		Replace[weakHeadNormalForm[env, cur["Context"], cur["Type"]], {
			application[application[constantReference[HoldComplete[LessEqual], _], a_], b_] :> (
				aTerm = a;
				bTerm = b;
				totApplied = makeApplication[coreConstant[HoldComplete["lessEqualTotality"]], {aTerm, bTerm}];
				orType = weakHeadNormalForm[env, cur["Context"], inferType[env, cur["Context"], totApplied]];
				If[ ! MatchQ[orType, application[application[constantReference[HoldComplete[Or], _], _], _]],
					Failure["NotTotalityOr", <||>],

					With[{leftType = Last[First[orType]], rightType = Last[orType]},
						idL = freshFreeVariable[];
						idR = freshFreeVariable[];
						gR = freshMetavariableId[];
						ctxL = extendContext[cur["Context"], idL, makeHeldName["hLe", idL], leftType, "Explicit"];
						ctxR = extendContext[cur["Context"], idR, makeHeldName["hGt", idR], rightType, "Explicit"];
						motive = Construct[lambdaAbstraction, HoldComplete["tot"], orType, liftBoundVariables[cur["Type"], 1, 0], "Explicit"];
						elimTerm = makeApplication[
							coreConstant[recursorName[HoldComplete[Or]], {}],
							{
								leftType,
								rightType,
								motive,
								makeLambda[ctxL, {idL}, freeVariable[idL]],
								pendingAbstraction[ctxR, {idR}, makeApplication[coreConstant[HoldComplete["falseElimination"]], {cur["Type"], metavariable[gR]}]],
								totApplied
							}
						];
						splitSt = proofState @ solveGoal[d, g, elimTerm, {gR -> <|"Context" -> ctxR, "Type" -> coreFalse[], "Case" -> None|>}];
						closed = Quiet @ catchKernelFailure[TypeTheoryTactic["NonlinearArithmetic"][splitSt]];
						If[! FailureQ[closed] && goalsClosedQ[closed], closed, Failure["ContradictionFailed", <||>]]
					]
				]
			),
			_ :> Failure["NotNaturalLessEqual", <||>]
		}]
	]
]

trySpecializedBasicTactics[proof_TypeTheoryProof] := Module[{attempt, powUnfolded},
	powUnfolded = unfoldPowerSuccessorInGoal[proof];
	If[ powUnfolded =!= proof,
		attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][powUnfolded]];
		If[! FailureQ[attempt], attempt, trySpecializedBasicTacticsInner[powUnfolded]],
		trySpecializedBasicTacticsInner[proof]
	]
]

trySpecializedBasicTacticsInner[proof_TypeTheoryProof] := Module[{attempt},
	attempt = Quiet @ catchKernelFailure[proveIntegerLinearInState[proof]];
	If[ ! FailureQ[attempt],
		attempt,

		attempt = Quiet @ catchKernelFailure[proveNaturalBoundByContradictionInState[proof]];
		If[ ! FailureQ[attempt],
			attempt,

			attempt = Quiet @ catchKernelFailure[proveNaturalSubtractionInState[proof]];
			If[ ! FailureQ[attempt],
				attempt,

				attempt = Quiet @ catchKernelFailure[proveMultiplicationCancellationInState[proof]];
				If[ ! FailureQ[attempt],
					attempt,

					attempt = Quiet @ catchKernelFailure[proveEquationalWithConjunctionsInState[proof]];
					If[ ! FailureQ[attempt],
						attempt,

						attempt = Quiet @ catchKernelFailure[proveFromExcludedMiddleInState[proof]];
						If[ ! FailureQ[attempt],
							attempt,

							(* the environment's theorems over the goal's context, as an induction step's
							   Mod[a^n a, s] == Mod[b^n b, s] by the remainder of products and the hypothesis; else a
							   split of a variable the hypotheses make positive, as the prime p of an induction's 0^p *)
							Replace[
								Quiet @ catchKernelFailure[lemmaSaturationInState[introduceAll[proof]]],
								_Failure :> Quiet @ catchKernelFailure[positiveCasesInState[proof]]
							]
						]
					]
				]
			]
		]
	]
]

(* Close any goal when context contains h : Not[P] where P is provable by Reflexivity, Decide, or LinearArithmetic (e.g. 0 != 0) *)
closeContradictoryDisequalityInState[proof_TypeTheoryProof] := Module[{data, goal, current, env, ctx, negId, hit},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	ctx = current["Context"];
	If[ ! constantDeclaredQ[env, HoldComplete["falseElimination"]],
		Failure["Unavailable", <||>],

		hit = SelectFirst[
			Keys[ctx],
			Function[id,
				Replace[weakHeadNormalForm[env, ctx, ctx[id]["Type"]], {
					dependentFunctionType[_, inner_, constantReference[HoldComplete[False], _], _] :>
						With[{sub = proofSubgoalInContext[env, data["UniverseParameters"], ctx, inner]},
							! FailureQ[sub]
						],
					_ :> False
				}]
			],
			None
		];
		If[ hit === None,
			Failure["NoContradictoryNegation", <||>],

			With[{inner = First[Rest[weakHeadNormalForm[env, ctx, ctx[hit]["Type"]]]]},
				{pInner = proofSubgoalInContext[env, data["UniverseParameters"], ctx, inner]},
				{falseTerm = Construct[application, freeVariable[hit], pInner]},
				{elimTerm = makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], falseTerm}]},
				proofState @ solveGoal[data, goal, elimTerm, {}]
			]
		]
	]
]

(* Prove a small proposition 'target' in local context 'ctx' using Reflexivity, Decide, or LinearArithmetic; returns core proof term or Failure *)
proofSubgoalInContext[env_, uParams_List, ctx_Association, target_] := Module[{root, st, res},
	root = freshMetavariableId[];
	st = proofState[<|
		"Environment" -> env,
		"Statement" -> target,
		"UniverseParameters" -> uParams,
		"Root" -> root,
		"Goals" -> {root},
		"Metavariables" -> <|root -> <|"Context" -> ctx, "Type" -> target, "Case" -> None|>|>,
		"Assignments" -> <||>
	|>];
	res = SelectFirst[
		{
			Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][st]],
			Quiet @ catchKernelFailure[TypeTheoryTactic["Decide"][st]],
			Quiet @ catchKernelFailure[TypeTheoryTactic["LinearArithmetic"][st]]
		},
		Function[r, MatchQ[r, _TypeTheoryProof] && goalsClosedQ[r]],
		Failure["NotClosed", <||>]
	];
	If[ FailureQ[res],
		res,
		instantiateProofTerm[First[res], metavariable[root]]
	]
]

(* Specialize implication hypotheses ih : H => C in context when H is immediately provable (e.g. 4 <= k + 4 in shifted induction) *)
applyEasyImplicationHypotheses[proof_TypeTheoryProof] := Module[{data, goal, current, env, ctx, existingTypes, hit},
	data = First[proof];
	If[ data["Goals"] === {},
		proof,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		ctx = current["Context"];
		existingTypes = Lookup[Values[ctx], "Type"];
		hit = SelectFirst[
			Keys[ctx],
			Function[id,
				Replace[weakHeadNormalForm[env, ctx, ctx[id]["Type"]], {
					dependentFunctionType[_, premise_, conclusion_, _] /;
						looseBoundRange[conclusion] == 0 &&
						conclusion =!= coreFalse[] &&
						! MemberQ[existingTypes, conclusion] &&
						TrueQ[Quiet @ propositionQ[env, ctx, premise]] :>
							! FailureQ[proofSubgoalInContext[env, data["UniverseParameters"], ctx, premise]],
					_ :> False
				}]
			],
			None
		];
		If[ hit === None,
			proof,

			With[{hType = weakHeadNormalForm[env, ctx, ctx[hit]["Type"]]},
				{premise = First[Rest[hType]], conclusion = First[Drop[hType, 2]]},
				{pPrem = proofSubgoalInContext[env, data["UniverseParameters"], ctx, premise]},
				{
					cId = freshFreeVariable[],
					newGoal = freshMetavariableId[],
					conclProof = Construct[application, freeVariable[hit], pPrem]
				},
				{ctx2 = extendContext[ctx, cId, makeHeldName["hMP", cId], conclusion, "Explicit"]},
				{
					stepState = proofState @ solveGoal[
						data,
						goal,
						Construct[application, pendingAbstraction[ctx2, {cId}, metavariable[newGoal]], conclProof],
						{newGoal -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
					]
				},
				applyEasyImplicationHypotheses[stepState]
			]
		]
	]
]


(* Main enhanced prover: tries Automatic first, then specialized untrusted tactics, always kernel-verified. Running out of
   timeLimit gives Failure["TimedOut", ...] however the time limit's abort arrives: code inside the search can catch it
   and abort again, and that plain abort passes TimeConstrained to the CheckAbort here (4 <= n => n^2 <= 2^n, 2026-11-26),
   so an abort that comes once the time is up counts as the time limit's. *)
enhancedProveCore[environment_, coreStatement_, universeParameters_List, timeLimit_ : 5] := With[{started = AbsoluteTime[]}, CheckAbort[
	TimeConstrained[
		Module[{state, result},
			state = newProofState[environment, coreStatement, universeParameters];

			(* 1. Standard portfolio *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][state]]];
			If[! FailureQ[result], result,

			(* 1b. Instances of the environment's theorems at the statement's subterms as further hypotheses; it fails at
			   once where no theorem's conclusion applies a head of the statement *)
			result = Quiet @ catchKernelFailure[Block[{$saturationLocalLemmas = False}, lemmaSaturationProof[environment, coreStatement, universeParameters]]];
			If[! FailureQ[result], result,

			(* 2. Boolean domain universal/existential decision and Boolean counterexample *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryBooleanProof[state]]];
			If[! FailureQ[result], result,

			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryNegatedBooleanUniversalProof[environment, coreStatement, universeParameters]]];
			If[! FailureQ[result], result,

			(* 3. Specialized single-goal strategies after introducing binders *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[trySpecializedSingleGoal[state]]];
			If[! FailureQ[result], result,

			(* 4. Existential witness over algebraic/equational premises (e.g. Surjective from involution) *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryAlgebraicWitnessProof[state]]];
			If[! FailureQ[result], result,

			(* 5. Induction and shifted-induction / finite-case unrolling on NonNegativeIntegers *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryNaturalInductionProof[state]]];
			If[! FailureQ[result], result,

			(* 5b. A split of a variable the hypotheses make positive into q + 1, where a definition or a power by it
			   computes one step: x^p at p = q + 1 is x^q x *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[positiveCasesInState[state]]];
			If[! FailureQ[result], result,

			(* 6. The environment's theorems again, a backward instance's premise about a lemma's head proved by this
			   prover once more, as CongruentQ's Mod[x^n, m] == Mod[y^n, m] by induction *)
			result = If[ $saturationDepth == 0, Quiet @ catchKernelFailure[Block[{$saturationNesting = True}, lemmaSaturationProof[environment, coreStatement, universeParameters]]], Failure["Nested", <||>]];
			If[! FailureQ[result], result,

			(* 6b. The split of a positive variable with the theorems nested so, the last resort: after the split a
			   backward theorem's unknown may take a term of the goal, and its premise the whole prover *)
			result = If[ $saturationDepth == 0,
				verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[Block[{$saturationNesting = True}, positiveCasesInState[state]]]],
				Failure["Nested", <||>]
			];
			If[! FailureQ[result], result,

			Failure["NoProofFound", <|
				"MessageTemplate" -> "No kernel-verified proof was found for `1`.",
				"MessageParameters" -> {coreToTypeTheoryTerm[environment, <||>, coreStatement]}
			|>]
			]]]]]]]]]]
		],
		timeLimit,
		proofTimedOut[timeLimit]
	],
	If[ AbsoluteTime[] - started >= 0.95 * timeLimit,
		proofTimedOut[timeLimit],
		Failure["Aborted", <|"MessageTemplate" -> "Proof search aborted.", "MessageParameters" -> {}|>]
	]
]]

proofTimedOut[timeLimit_] := Failure["TimedOut", <|"MessageTemplate" -> "Proof search timed out after `1` seconds.", "MessageParameters" -> {timeLimit}|>]


(* ::Subsection:: *)
(*The environment's lemmas (S4)*)


(* The environment's theorems as hypotheses. A statement ForAll[{x...}, Implies[h..., target]], its data binders and its
   hypotheses in any order, as a goal's context has them, is proved where its target follows by arithmetic, or by
   rewriting, from its hypotheses and from instances of the environment's theorems, found two ways. Forward, a theorem
   is found by the applications in its conclusion that hold all its variables and have a head that is no arithmetic,
   Mod[n, s] of "divisionIdentity" or Mod[a + b, s] of "remainderAddition", matched against the statement's subterms;
   its premises are proved from the hypotheses by arithmetic. Backward, a theorem whose conclusion matches the target,
   as Mod[n, s] == r of "remainderUnique", has its other variable solved from an equation among its premises, as the
   quotient q of n == s q + r (equationSolution); its premises are proved by arithmetic from the hypotheses and the
   forward instances that share a subterm with them, the forward instances taking the backward premises' subterms too.
   Where that fails, a second round of forward instances at the subterms of the first round's conclusions, equations to
   rewrite with only, as Mod[Mod[a, s], s] == Mod[a, s], is tried by rewriting. The target, the hypotheses and the
   theorems are in the natural numbers' one form (naturalNormalized). The proof is λ x h. P[x, h, instances], P a proof of the
   statement with the instances as hypotheses, checked by the kernel.
   A statement it fails on fails again at once: the provers try it on the statement and again on each goal they make of
   it, and a store never changes; the last 64 failures are kept, by the statement with its binders' names left out. *)
$saturationFailures = <||>
lemmaSaturationProof[environment_, coreStatement_, universeParameters_List] := With[{key = {environment, universeParameters, $saturationDepth, TrueQ[$saturationNesting], TrueQ[$saturationLocalLemmas], namelessBinders[coreStatement]}},
	If[ KeyExistsQ[$saturationFailures, key],
		$saturationFailures[key],
		With[{result = Block[{$triggerEnvironment = environment}, Replace[
			conjunctionSaturationProof[environment, coreStatement, universeParameters],
			_Failure :> firstSuccess[{
				Function[totalitySaturationProof[environment, coreStatement, universeParameters]],
				Function[disjunctTargetProof[environment, coreStatement, universeParameters]],
				Function[disjunctionCasesProof[environment, coreStatement, universeParameters]]
			}]
		]]},
			If[ FailureQ[result], $saturationFailures = Append[Take[$saturationFailures, -Min[63, Length[$saturationFailures]]], key -> result]];
			result
		]
	]
]

(* By cases on a theorem's disjunctive conclusion, where the saturation alone fails: an instance at the statement's
   subterms whose conclusion is D1 || D2, its premises proved, and the statement with each disjunct as a further
   hypothesis proved by the saturation, a conjunct of it a hypothesis of its own: the step of the division identity at
   k + 1, where the remainder of k + 1 is 0 and the quotient one more, or the remainder one more and the quotient the same
   ("remainderQuotientSuccessor"). The proof applies the recursor of Or to the instance. Not nested: the cases are not
   split again. A Failure where no case analysis proves the statement. *)
(* Not in the provers' early saturation, without local lemmas ($saturationLocalLemmas), where the cases of every
   disjunctive instance took the time induction needed: the power laws of Mod went from 2 s to undetermined
   (2026-12-01); an induction's steps and the later strategies have them. *)
$disjunctionCases = False
disjunctionCasesProof[_, _, _List] /; TrueQ[$disjunctionCases] || ! TrueQ[$saturationLocalLemmas] := Failure["NoCases", <||>]
disjunctionCasesProof[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	With[
		{
			ids = Select[telescope["Order"], Function[id, ! MemberQ[telescope["HypothesisIds"], id]]],
			premises = Map[naturalNormalized, telescope["Premises"]],
			target = naturalNormalized[telescope["Target"]]
		},
		If[ MatchQ[target, constantReference[HoldComplete[False], _]],
			Failure["ContradictionTarget", <||>],
			With[
				{instances = Take[
					provedInstances[
						Take[Select[lemmaInstances[environment, Join[{target}, premises]], Function[instance, disjunctionQ[instance["Conclusion"]] && casesRelevantQ[instance["Conclusion"], target, premises]]], UpTo[4]],
						Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]]
					],
					UpTo[2]
				]},
				firstSuccess[Map[Function[instance, Function[casesOfInstance[environment, coreStatement, universeParameters, telescope, ids, instance]]], instances]]
			]
		]
	]
]

(* Whether the cases of a disjunction can settle an equation: with the equations of each disjunct and of the hypotheses,
   the target's sides are equal as polynomials, its difference in the ideal of theirs, as for the division identity at
   k + 1, where Mod[k + 1, s] == 0, Quotient[k + 1, s] == Quotient[k, s] + 1 and Mod[k, s] + 1 == s with the induction
   hypothesis make k + 1 == s Quotient[k + 1, s] + Mod[k + 1, s] an identity. A target that is no equation, an order or
   False, is not judged. The cases of a disjunction that cannot settle it, as at a remainder the target has but its sides
   do not need, took the time induction needed (2026-12-01). *)
casesRelevantQ[disjunction_, target : application[application[application[constantReference[HoldComplete[Equal], _], _], _], _], premises_List] :=
	AllTrue[disjunctsOf[disjunction], Function[disjunct, polynomialConsequenceQ[target, Join[premises, conjunctsOfProposition[disjunct]]]]]
casesRelevantQ[_, _, _List] := True

(* whether the sides of an equation are equal as polynomials given the equations among the propositions, the difference in
   the ideal of theirs, the terms other than arithmetic atoms (algebraOf); twelve equations at most *)
polynomialConsequenceQ[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_], propositions_List] := With[
	{relations = Take[DeleteCases[Map[equationPolynomial, Select[propositions, equationQ]], 0], UpTo[12]], difference = Expand[algebraOf[left] - algebraOf[right]]},
	difference === 0 || relations =!= {} && With[{basis = Quiet[TimeConstrained[GroebnerBasis[relations, Variables[Join[relations, {difference}]]], 2, $Aborted]]},
		ListQ[basis] && TrueQ[Expand[Last[Quiet[PolynomialReduce[difference, basis, Variables[Join[basis, {difference}]]]]]] === 0]
	]
]
polynomialConsequenceQ[_, _List] := False

disjunctsOf[application[application[constantReference[HoldComplete[Or], _], left_], right_]] := Join[disjunctsOf[left], disjunctsOf[right]]
disjunctsOf[disjunct_] := {disjunct}

conjunctsOfProposition[application[application[constantReference[HoldComplete[And], _], left_], right_]] := Join[conjunctsOfProposition[left], conjunctsOfProposition[right]]
conjunctsOfProposition[conjunct_] := {conjunct}

equationQ[proposition_] := MatchQ[proposition, application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]]

equationPolynomial[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_]] := Expand[algebraOf[left] - algebraOf[right]]

(* the statement by the two cases of the instance's disjunction, each proved by the saturation with the disjunct as a
   further hypothesis *)
casesOfInstance[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, instance_Association] := Replace[instance["Conclusion"], {
	disjunction : application[application[constantReference[HoldComplete[Or], _], left_], right_] :> With[
		{
			context = telescope["Context"],
			locals = Join[Map[freeVariable, ids], Map[freeVariable, telescope["HypothesisIds"]]],
			caseStatement = Function[disjunct, makeDependentFunctionType[
				telescope["Context"],
				ids,
				Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], coreImplication[disjunct, telescope["Target"]], Reverse[telescope["Premises"]]]
			]]
		},
		With[{cases = Block[{$disjunctionCases = True}, Map[Function[disjunct, lemmaSaturationProof[environment, caseStatement[disjunct], universeParameters]], {left, right}]]},
			If[ AnyTrue[cases, FailureQ],
				Failure["CaseNotProved", <||>],
				With[{hypothesis = freshFreeVariable[], state = newProofState[environment, coreStatement, universeParameters]},
					With[
						{caseFunctions = MapThread[
							Function[{disjunct, proof}, makeLambda[
								extendContext[context, hypothesis, HoldComplete["h"], disjunct, "Explicit"],
								{hypothesis},
								makeApplication[completedProofTerm[proof], Append[locals, freeVariable[hypothesis]]]
							]],
							{{left, right}, cases}
						]},
						verifyProofInKernel[
							environment,
							coreStatement,
							universeParameters,
							proofState @ solveGoal[First[state], First[First[state]["Goals"]],
								makeLambda[context, telescope["Order"], makeApplication[coreConstant[recursorName[HoldComplete[Or]], {}], {
									left,
									right,
									Construct[lambdaAbstraction, HoldComplete["t"], disjunction, liftBoundVariables[telescope["Target"], 1, 0], "Explicit"],
									First[caseFunctions],
									Last[caseFunctions],
									instanceTerm[instance, locals, {}]
								}]],
								{}
							]
						]
					]
				]
			]
		]
	],
	_ :> Failure["NoDisjunction", <||>]
}]

(* A disjunctive target by one of its disjuncts, where the saturation alone fails: the statement with each disjunct as the
   target, the left first, proved by the saturation, and the disjunction by "orIntroductionLeft" or "orIntroductionRight";
   a Failure where neither disjunct is proved *)
disjunctTargetProof[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	Replace[telescope["Target"], {
		application[application[constantReference[HoldComplete[Or], _], left_], right_] :> With[
			{
				ids = Select[telescope["Order"], Function[id, ! MemberQ[telescope["HypothesisIds"], id]]],
				context = telescope["Context"]
			},
			With[{locals = Join[Map[freeVariable, ids], Map[freeVariable, telescope["HypothesisIds"]]]},
				(* each disjunct alone, and then the cases of excluded middle on the left *)
				Replace[firstSuccess[Map[
					Function[choice, Function[With[
						{proof = lemmaSaturationProof[
							environment,
							makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], First[choice], Reverse[telescope["Premises"]]]],
							universeParameters
						]},
						If[ FailureQ[proof],
							proof,
							With[{state = newProofState[environment, coreStatement, universeParameters]},
								verifyProofInKernel[
									environment,
									coreStatement,
									universeParameters,
									proofState @ solveGoal[First[state], First[First[state]["Goals"]],
										makeLambda[context, telescope["Order"], makeApplication[coreConstant[HoldComplete[Last[choice]]], {left, right, makeApplication[completedProofTerm[proof], locals]}]],
										{}
									]
								]
							]
						]
					]]],
					{{left, "orIntroductionLeft"}, {right, "orIntroductionRight"}}
				]], _Failure :> excludedMiddleCases[environment, coreStatement, universeParameters, telescope, ids, locals, left, right]]
			]
		],
		_ :> Failure["NoDisjunctiveTarget", <||>]
	}]
]

(* D1 || D2 by the cases of "excludedMiddle"[D1]: D1 gives the left, and with Not[D1] a further hypothesis the saturation
   proves D2, the right, as Mod[b, p] == 0 where p does not divide a, the unit whose product with b it divides; where the
   environment has excluded middle, as the prelude's choice gives it. A Failure where the other case is not proved. *)
excludedMiddleCases[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, locals_List, left_, right_] := If[
	! constantDeclaredQ[environment, HoldComplete["excludedMiddle"]],
	Failure["NoExcludedMiddle", <||>],
	With[
		{
			context = telescope["Context"],
			negated = makeApplication[coreConstant[HoldComplete[Not]], {left}],
			disjunction = makeApplication[coreConstant[HoldComplete[Or]], {left, right}]
		},
		With[{other = lemmaSaturationProof[
			environment,
			makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], coreImplication[negated, right], Reverse[telescope["Premises"]]]],
			universeParameters
		]},
			If[ FailureQ[other],
				other,
				With[{hypothesis = freshFreeVariable[], state = newProofState[environment, coreStatement, universeParameters]},
					verifyProofInKernel[
						environment,
						coreStatement,
						universeParameters,
						proofState @ solveGoal[First[state], First[First[state]["Goals"]],
							makeLambda[context, telescope["Order"], makeApplication[coreConstant[recursorName[HoldComplete[Or]], {}], {
								left,
								negated,
								Construct[lambdaAbstraction, HoldComplete["t"], makeApplication[coreConstant[HoldComplete[Or]], {left, negated}], liftBoundVariables[disjunction, 1, 0], "Explicit"],
								makeLambda[extendContext[context, hypothesis, HoldComplete["h"], left, "Explicit"], {hypothesis},
									makeApplication[coreConstant[HoldComplete["orIntroductionLeft"]], {left, right, freeVariable[hypothesis]}]
								],
								makeLambda[extendContext[context, hypothesis, HoldComplete["h"], negated, "Explicit"], {hypothesis},
									makeApplication[coreConstant[HoldComplete["orIntroductionRight"]], {left, right, makeApplication[completedProofTerm[other], Append[locals, freeVariable[hypothesis]]]}]
								],
								makeApplication[coreConstant[HoldComplete["excludedMiddle"]], {left}]
							}]],
							{}
						]
					]
				]
			]
		]
	]
]

(* An order of natural numbers by its totality, where the saturation alone fails: of x <= y the cases x <= y, the target,
   and y < x, refuted by the saturation with it as a hypothesis and False as the target, where a theorem's instance
   contradicts a hypothesis ("Contradiction"): k <= n where Binomial[n, k] is not 0, since n < k makes it 0. Of x < y the
   cases y <= x, refuted, and x < y. The proof applies the recursor of Or to "lessEqualTotality"; a Failure where the
   target is no such order or the other case is not refuted. *)
totalitySaturationProof[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	Replace[telescope["Target"], {
		application[application[constantReference[HoldComplete[LessEqual], _], x_], y_] :> orderCasesProof[environment, coreStatement, universeParameters, telescope, {x, y}, "Left"],
		application[application[constantReference[HoldComplete[Less], _], x_], y_] :> orderCasesProof[environment, coreStatement, universeParameters, telescope, {y, x}, "Right"],
		_ :> Failure["NoOrderTarget", <||>]
	}]
]

(* the target as the case of "lessEqualTotality"[a, b], Or[a <= b, b < a], on the side given, and the other side refuted *)
orderCasesProof[environment_, coreStatement_, universeParameters_List, telescope_Association, {a_, b_}, side_String] := With[
	{
		context = telescope["Context"],
		order = telescope["Order"],
		target = telescope["Target"],
		totality = makeApplication[coreConstant[HoldComplete["lessEqualTotality"]], {a, b}]
	},
	Replace[Quiet[catchKernelFailure[weakHeadNormalForm[environment, context, inferType[environment, context, totality]]]], {
		orType : application[application[constantReference[HoldComplete[Or], _], left_], right_] :> With[
			{other = If[side === "Left", right, left]},
			With[{refutation = lemmaSaturationProof[environment, makeDependentFunctionType[context, order, coreImplication[other, coreFalse[]]], universeParameters]},
				If[ FailureQ[refutation],
					refutation,
					With[
						{
							hypothesis = freshFreeVariable[],
							refuting = makeApplication[completedProofTerm[refutation], Map[freeVariable, order]],
							state = newProofState[environment, coreStatement, universeParameters]
						},
						With[
							{
								identity = makeLambda[extendContext[context, hypothesis, HoldComplete["h"], If[side === "Left", left, right], "Explicit"], {hypothesis}, freeVariable[hypothesis]],
								absurd = makeLambda[
									extendContext[context, hypothesis, HoldComplete["h"], other, "Explicit"],
									{hypothesis},
									makeApplication[coreConstant[HoldComplete["falseElimination"]], {target, makeApplication[refuting, {freeVariable[hypothesis]}]}]
								]
							},
							verifyProofInKernel[
								environment,
								coreStatement,
								universeParameters,
								proofState @ solveGoal[First[state], First[First[state]["Goals"]],
									makeLambda[context, order, makeApplication[coreConstant[recursorName[HoldComplete[Or]], {}], {
										left,
										right,
										Construct[lambdaAbstraction, HoldComplete["t"], orType, liftBoundVariables[target, 1, 0], "Explicit"],
										If[side === "Left", identity, absurd],
										If[side === "Left", absurd, identity],
										totality
									}]],
									{}
								]
							]
						]
					]
				]
			]
		],
		_ :> Failure["NoTotality", <||>]
	}]
]

namelessBinders[term_] := ReplaceRepeated[term, dependentFunctionType[Except[None], domain_, codomain_, binder_] :> dependentFunctionType[None, domain, codomain, binder]]

(* Conjunctions and casts, as a congruence written as PureMath writes CongruentQ, m > 0 && Divisible[a - b, m], unfolds
   to with natural numbers for a and b. A hypothesis that is a conjunction gives each conjunct as a hypothesis of its
   own, by "andEliminationLeft" and "andEliminationRight"; a target that is one is proved conjunct by conjunct and joined
   by "andIntroduction"; a conjunct is proved by the hypotheses or by the environment's theorems. In each, an operation
   of the integers on casts of natural numbers, as x + z written where integers are expected, which reads as
   "integerOfNatural"[x] + "integerOfNatural"[z], is the cast of the natural numbers' operation, "integerOfNatural"[x + z],
   the form the theorems about natural numbers are stated in; the proofs go along "integerOfNaturalAddition",
   "integerOfNaturalMultiplication" and "integerOfNaturalPower" by "equalitySubstitution". A statement with neither is
   the saturation's as it stands. *)
conjunctionSaturationProof[environment_, coreStatement_, universeParameters_List] := Module[{telescope, ids, split, folded},
	telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}];
	ids = Select[telescope["Order"], Function[id, ! MemberQ[telescope["HypothesisIds"], id]]];
	(* a conjunction stays a hypothesis beside its conjuncts, PrimeQ[p] for a theorem whose premise it is *)
	split = Catenate[MapThread[
		Function[{id, premise}, With[{parts = conjunctsOf[environment, telescope["Context"], premise, freeVariable[id]]},
			If[Length[parts] > 1, Prepend[parts, {premise, freeVariable[id]}], parts]
		]],
		{telescope["HypothesisIds"], telescope["Premises"]}
	]];
	folded = Map[
		Function[pair, With[{casts = castsFolded[First[pair], {}]}, {casts["Term"], foldedHypothesisProof[telescope["Context"], casts["Steps"], Last[pair]]}]],
		split
	];
	If[ Length[split] == Length[telescope["Premises"]] && folded === split && castsFolded[telescope["Target"], {}]["Steps"] === {} &&
			! conjunctionQ[weakHeadNormalForm[environment, telescope["Context"], telescope["Target"]]],
		If[TrueQ[$conjunctTacticsOnly], Failure["NoConjunctions", <||>], saturationProofOf[environment, coreStatement, universeParameters]],
		With[{proof = conjunctTargetProof[environment, telescope["Context"], ids, Map[First, folded], telescope["Target"], universeParameters]},
			If[ FailureQ[proof],
				proof,
				With[{state = newProofState[environment, coreStatement, universeParameters]},
					verifyProofInKernel[
						environment,
						coreStatement,
						universeParameters,
						proofState @ solveGoal[First[state], First[First[state]["Goals"]],
							makeLambda[telescope["Context"], telescope["Order"], makeApplication[proof, Join[Map[freeVariable, ids], Map[Last, folded]]]],
							{}
						]
					]
				]
			]
		]
	]
]

conjunctionQ[application[application[constantReference[HoldComplete[And], _], _], _]] := True
conjunctionQ[_] := False

(* the conjuncts of a hypothesis, each with its proof from the hypothesis's proof: {{conjunct, proof}, ...} *)
conjunctsOf[environment_, context_, term_, proof_] := Replace[weakHeadNormalForm[environment, context, term], {
	application[application[constantReference[HoldComplete[And], _], left_], right_] :> Join[
		conjunctsOf[environment, context, left, makeApplication[coreConstant[HoldComplete["andEliminationLeft"]], {left, right, proof}]],
		conjunctsOf[environment, context, right, makeApplication[coreConstant[HoldComplete["andEliminationRight"]], {left, right, proof}]]
	],
	_ :> {{term, proof}}
}]

(* a closed term proving ForAll[{x...}, Implies[c..., target]], the target a conjunction or a conjunct, or a Failure *)
conjunctTargetProof[environment_, context_, ids_, conjuncts_List, target_, universeParameters_] := Replace[weakHeadNormalForm[environment, context, target], {
	application[application[constantReference[HoldComplete[And], _], left_], right_] :> With[
		{
			leftProof = conjunctTargetProof[environment, context, ids, conjuncts, left, universeParameters],
			rightProof = conjunctTargetProof[environment, context, ids, conjuncts, right, universeParameters]
		},
		If[ FailureQ[leftProof] || FailureQ[rightProof],
			Failure["NoConjunctProof", <||>],
			closedImplicationProof[context, ids, conjuncts, Function[locals,
				makeApplication[coreConstant[HoldComplete["andIntroduction"]], {left, right, makeApplication[leftProof, locals], makeApplication[rightProof, locals]}]
			]]
		]
	],
	_ :> With[{casts = castsFolded[target, {}]},
		Replace[conjunctProof[environment, context, ids, conjuncts, casts["Term"], universeParameters], {
			proof_ /; FailureQ[proof] || casts["Steps"] === {} :> proof,
			proof_ :> closedImplicationProof[context, ids, conjuncts, Function[locals, foldedTargetProof[context, casts["Steps"], makeApplication[proof, locals]]]]
		}]
	]
}]

(* a closed term proving ForAll[{x...}, Implies[c..., target]] for a target that is no conjunction: by the hypotheses,
   or by the environment's theorems *)
conjunctProof[environment_, context_, ids_, conjuncts_List, target_, universeParameters_] := Replace[
	premiseProof[environment, context, ids, conjuncts, <||>, target, universeParameters, {"Assumption", "LinearArithmetic"}],
	{
		proof_Association :> proof["Term"],
		(* a cheap fact, as the bound 1 <= p of a prime, wants the tactics alone *)
		failure_Failure /; TrueQ[$conjunctTacticsOnly] :> failure,
		(* the saturation itself, not split again: a conjunction stays among the hypotheses beside its conjuncts *)
		_Failure :> With[{saturated = saturationProofOf[environment, makeDependentFunctionType[context, ids, Fold[Function[{rest, premise}, coreImplication[premise, rest]], target, Reverse[conjuncts]]], universeParameters]},
			If[FailureQ[saturated], saturated, completedProofTerm[saturated]]
		]
	}
]

$conjunctTacticsOnly = False

(* λ x h. body[{x..., h...}], over the variables and new hypotheses of the conjuncts' types *)
closedImplicationProof[context_, ids_, conjuncts_List, body_] := With[{hypothesisIds = Table[freshFreeVariable[], Length[conjuncts]]},
	makeLambda[
		Fold[Function[{current, pair}, extendContext[current, First[pair], HoldComplete["h"], Last[pair], "Explicit"]], context, Transpose[{hypothesisIds, conjuncts}]],
		Join[ids, hypothesisIds],
		body[Join[Map[freeVariable, ids], Map[freeVariable, hypothesisIds]]]
	]
]

(* The term with each operation of the integers on casts folded into the cast of the natural numbers' operation, one at
   a time, innermost first: <|"Term" -> the folded term, "Steps" -> {<|"Before", "Site", "Folded", "Equation"|>, ...}|>,
   the equation a proof of Folded == Site *)
castsFolded[term_, steps_List] := With[{site = FirstCase[term, $castSitePattern, None, {0, Infinity}]},
	If[ site === None || Length[steps] >= 16,
		<|"Term" -> term, "Steps" -> steps|>,
		With[{fold = foldedCast[site]},
			castsFolded[ReplaceAll[term, site -> First[fold]], Append[steps, <|"Before" -> term, "Site" -> site, "Folded" -> First[fold], "Equation" -> Last[fold]|>]]
		]
	]
]

$castSitePattern = Alternatives[
	application[application[constantReference[HoldComplete["integerAddition" | "integerMultiplication"], _], application[constantReference[HoldComplete["integerOfNatural"], _], _]], application[constantReference[HoldComplete["integerOfNatural"], _], _]],
	application[application[constantReference[HoldComplete["integerPower"], _], application[constantReference[HoldComplete["integerOfNatural"], _], _]], _]
]

(* {the cast of the natural numbers' operation, a proof that it equals the site} *)
foldedCast[site_] := Replace[site, {
	application[application[constantReference[HoldComplete["integerAddition"], _], application[cast_, a_]], application[_, b_]] :>
		{Construct[application, cast, coreNaturalPlus[a, b]], makeApplication[coreConstant[HoldComplete["integerOfNaturalAddition"]], {a, b}]},
	application[application[constantReference[HoldComplete["integerMultiplication"], _], application[cast_, a_]], application[_, b_]] :>
		{Construct[application, cast, coreNaturalTimes[a, b]], makeApplication[coreConstant[HoldComplete["integerOfNaturalMultiplication"]], {a, b}]},
	application[application[constantReference[HoldComplete["integerPower"], _], application[cast_, a_]], n_] :>
		{Construct[application, cast, coreNaturalPower[a, n]], makeApplication[coreConstant[HoldComplete["integerOfNaturalPower"]], {a, n}]}
}]

(* the proof of a target from the proof of its folded form, each step back by "equalitySubstitution" *)
foldedTargetProof[context_, steps_List, proof_] := Fold[
	Function[{current, step}, makeApplication[coreConstant[HoldComplete["equalitySubstitution"], {1}], {coreIntegers[], castMotive[context, step], step["Folded"], step["Site"], step["Equation"], current}]],
	proof,
	Reverse[steps]
]

(* the proof of a hypothesis's folded form from the hypothesis's proof *)
foldedHypothesisProof[context_, steps_List, proof_] := Fold[
	Function[{current, step}, makeApplication[coreConstant[HoldComplete["equalitySubstitution"], {1}], {
		coreIntegers[],
		castMotive[context, step],
		step["Site"],
		step["Folded"],
		makeApplication[coreConstant[HoldComplete["equalitySymmetry"], {1}], {coreIntegers[], step["Folded"], step["Site"], step["Equation"]}],
		current
	}]],
	proof,
	steps
]

(* λ w. the term before the step with w for each copy of the site *)
castMotive[context_, step_Association] := With[{id = freshFreeVariable[]},
	makeLambda[extendContext[context, id, HoldComplete["w"], coreIntegers[], "Explicit"], {id}, ReplaceAll[step["Before"], step["Site"] -> freeVariable[id]]]
]

saturationProofOf[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	Block[{$localLemmas = localLemmas[environment, telescope["Context"], telescope["HypothesisIds"], Map[naturalNormalized, telescope["Premises"]]]},
		saturationProofOf[environment, coreStatement, universeParameters, telescope]
	]
]

saturationProofOf[environment_, coreStatement_, universeParameters_List, telescope_Association] := Module[
	{ids, hypothesisIds, premises, target, backward, first, firstProved},
	hypothesisIds = telescope["HypothesisIds"];
	ids = Select[telescope["Order"], Function[id, ! MemberQ[hypothesisIds, id]]];
	premises = Map[naturalNormalized, telescope["Premises"]];
	target = naturalNormalized[telescope["Target"]];
	(* an unknown a goal's term stands for only where the premises may nest the whole prover: elsewhere the hard premise
	   of each candidate, by the cofactor search, took most of an induction's steps (2026-12-01) *)
	backward = Take[
		backwardInstances[environment, target, If[TrueQ[$saturationNesting] && $saturationDepth == 0, goalCandidates[environment, telescope["Context"], target, premises], {}]],
		UpTo[4]
	];
	first = DeleteDuplicatesBy[
		Join[
			Take[
				Select[
					lemmaInstances[environment, Join[{target}, premises, Catenate[Map[Function[instance, instance["Premises"]], backward]]]],
					Function[instance, usableConclusionQ[instance["Conclusion"], target]]
				],
				UpTo[16]
			],
			(* the theorems a hypothesis is a premise of, last, so that rewriting with them comes after the rest *)
			Take[Select[hypothesisInstances[environment, premises], Function[instance, usableConclusionQ[instance["Conclusion"], target]]], UpTo[4]]
		],
		Function[instance, instance["Conclusion"]]
	];
	firstProved = provedInstances[first, Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]]];
	(* the forward instances alone, by assumption and rewriting, before the backward premises cost anything: a backward
	   theorem may restate the target, as "equalRemaindersOfDivisible" does Mod[x, m] == Mod[y, m] by Divisible *)
	With[
		{
			prove = Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]],
			(* with the equations to rewrite with at the subterms of the instances' conclusions, round by round, as
			   Pascal's rule at the Binomial[n + 1, k + 1] of an unfolded sum and then Binomial[n, 0] == 1 at what Pascal's
			   rule gives, after them *)
			closure = If[ firstProved === {},
				{},
				rewritingClosure[environment, firstProved, Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]], 2]
			]
		},
		(* each tried only where those before fail, the cheap first; the instances at the target as rewriting would
		   leave it computed once, for the two steps that take them *)
		Module[{drivenCache = None, drivenOnce},
		drivenOnce[] := If[ drivenCache === None,
			drivenCache = targetDrivenInstances[environment, target, premises, closure, prove, telescope, ids, universeParameters];
			drivenCache,
			drivenCache
		];
		firstSuccess[{
			(* the hypotheses' equations alone by the cofactor search, where the target follows from them as polynomials,
			   as x == y from y - x == 0 of the rationals *)
			Function[If[ polynomialConsequenceQ[target, premises] && ! closedEquationQ[target],
				saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, {}, {}, {"LinearArithmetic", "PolynomialReduce"}],
				Failure["NotAPolynomialConsequence", <||>]
			]],
			(* the forward instances alone, by assumption and rewriting *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, closure, {}, {"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}]
			]],
			(* the backward instances, their premises by tactics *)
			Function[backwardSaturationProof[environment, coreStatement, universeParameters, telescope, ids, premises, target, backward, firstProved, False]],
			(* a theorem's conclusion R[c, f[a, b]] at the target R[c, T], a and b the arguments of two known R[c, t], where
			   f[t1, t2] and T are equal as polynomials: 0 <= (y - x) + (z - y) of the closure of the nonnegative under
			   addition at 0 <= z - x, the bridge z - x == (y - x) + (z - y) by "Ring" *)
			Function[ringBridgeAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, closure, prove]],
			(* the instances at the target as rewriting would leave it: they cost a search *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				With[{driven = drivenOnce[]},
					If[ driven === closure,
						Failure["NoSaturatedProof", <||>],
						saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, driven, {}, {"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}]
					]
				]
			]],
			(* The equations of the instances combined by the cofactor search, where the target's sides are equal as
			   polynomials given them: absorption's step, (j + 2) Binomial[n + 2, j + 2] == (n + 2) Binomial[n + 1, j + 1]
			   from Pascal's rule twice and the induction hypothesis at j and j + 1, with the cofactors j + 2 and n + 1 *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				With[{driven = drivenOnce[]},
					With[{equations = Join[premises, Map[Function[instance, instance["Conclusion"]], driven]]},
						Which[
							polynomialConsequenceQ[target, equations],
								saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, driven, {}, {"LinearArithmetic", "PolynomialReduce"}],
							(* or the target as rewriting leaves it, the remainders inside it reduced: Mod[Mod[a, p] b, p] as
							   Mod[Mod[a, p] Mod[b, p], p], which the remainder of a product a b equals *)
							polynomialConsequenceQ[simulatedRewrite[target, premises, driven], equations],
								saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, driven, {}, {"RewritePolynomialReduce"}],
							True,
								Failure["NotAPolynomialConsequence", <||>]
						]
					]
				]
			]],
			(* The backward instances at the target as the definitions unfold it, the rules that feed on themselves left
			   out: Mod[s[n] + Binomial[p, n + 1] a^n a, p] == 1 by the uniqueness of the remainder, its quotient solved
			   with the remainders known, Mod[s[n], p] == 1 of the induction hypothesis and Mod[Binomial[p, n + 1], p] == 0,
			   and the division identities its premises need *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				unfoldedBackwardAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, drivenOnce[], prove]
			]],
			(* The backward premises by the whole prover: a backward theorem that restates the target would spend the time
			   a cheaper one does not need. Early, the whole prover takes only a premise of the natural numbers for a target
			   of the integers, as Mod[x + z, m] == Mod[y + z, m] for Divisible[x + z - (y + z), m], a step down; the
			   provers' last strategy takes any. *)
			Function[If[ $saturationDepth > 0 || backward === {} || ! (TrueQ[$saturationNesting] || integerTermQ[target]),
				Failure["NoNesting", <||>],
				backwardSaturationProof[environment, coreStatement, universeParameters, telescope, ids, premises, target, backward, firstProved, True]
			]]
		}]
		]
	]
]

(* The theorems with a conclusion R[c, f[v1, v2]], f an operation of arithmetic and v1, v2 two of its variables, met at
   the target R[c, T] modulo the ring: v1 and v2 bound to the arguments t1, t2 of known propositions R[c, t] among the
   hypotheses and instances, where f[t1, t2] is T as a polynomial and not as written. The bridge T == f[t1, t2] is proved
   by "Ring" and rewrites the target to the instance's conclusion, whose premises the facts prove. Sixteen pairs at most
   for each theorem; a Failure where none closes. *)
ringBridgeAttempt[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, premises_List, target_, closure_List, prove_] := Replace[target, {
	application[application[relation : constantReference[_, _], fixed_], argument_] /; triggerHeadQ[relation] :> With[
		{facts = Join[premises, Map[Function[instance, instance["Conclusion"]], closure]]},
		With[{known = DeleteDuplicates[Cases[facts, application[application[relation, fixed], t_] :> t]]},
			If[ Length[known] < 2,
				Failure["NoKnownTerms", <||>],
				firstSuccess[Catenate[Map[
					Function[lemma, Replace[lemma["Conclusion"], {
						application[application[relation, lemmaFixed_], application[application[operation_, freeVariable[v1_]], freeVariable[v2_]]] /;
							v1 =!= v2 && MemberQ[lemma["Variables"], v1] && MemberQ[lemma["Variables"], v2] && arithmeticSiteQ[application[application[operation, freeVariable[v1]], freeVariable[v2]]] :>
							With[{binding = coreMatch[lemmaFixed, fixed, lemma["Variables"], <||>]},
								If[ binding === None,
									{},
									Map[
										Function[pair, Function[ringBridgeCase[environment, coreStatement, universeParameters, telescope, ids, premises, target, closure, prove, lemma, binding, v1, v2, operation, argument, pair]]],
										Take[Select[Tuples[known, 2], Function[pair, ringEqualQ[makeApplication[operation, pair], argument]]], UpTo[16]]
									]
								]
							],
						_ -> {}
					}]],
					environmentLemmas[environment]
				]]]
			]
		]
	],
	_ :> Failure["NoRelationTarget", <||>]
}]

(* whether two terms differ as written but agree as polynomials *)
ringEqualQ[left_, right_] := left =!= right && TrueQ[Expand[algebraOf[left] - algebraOf[right]] === 0]

ringBridgeCase[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, premises_List, target_, closure_List, prove_, lemma_, binding_, v1_, v2_, operation_, argument_, pair_List] := With[
	{
		combined = makeApplication[operation, pair],
		order = Join[ids, telescope["HypothesisIds"]]
	},
	With[{equation = coreEquality[Quiet[catchKernelFailure[inferType[environment, telescope["Context"], argument]]], argument, combined]},
		With[{closed = makeDependentFunctionType[telescope["Context"], order, equation]},
			Replace[
				firstClosedState[{Function[Quiet[catchKernelFailure[TypeTheoryTactic["Ring"][introduceAll[newProofState[environment, closed, universeParameters]]]]]]}],
				{
					state_TypeTheoryProof /; goalsClosedQ[state] :> With[{verified = verifyProofInKernel[environment, closed, universeParameters, state]},
						If[ FailureQ[verified],
							verified,
							With[
								{
									bridge = <|
										"Lemma" -> None, "Proof" -> completedProofTerm[verified], "Slots" -> {}, "Premises" -> {}, "PremiseProofs" -> {},
										"Conclusion" -> equation, "Rewrites" -> True, "SelfFeeding" -> False
									|>,
									(* its premises from the hypotheses and the instances that share a subterm with them, as
									   0 <= y - x of x <= y *)
									backward = provedInstances[
										{instanceOf[lemma, Join[binding, <|v1 -> First[pair], v2 -> Last[pair]|>]]},
										Function[premise, premiseProof[environment, telescope["Context"], ids, premises, relevantConclusions[closure, premise], premise, universeParameters, {"Assumption", "LinearArithmetic"}]]
									]
								},
								If[ backward === {},
									Failure["PremisesNotProved", <||>],
									saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, Append[closure, bridge], backward, {"Assumption", "Rewrite"}]
								]
							]
						]
					],
					_ :> Failure["NoRingBridge", <||>]
				}
			]
		]
	]
]

(* The backward instances at the target unfolded by the instances whose rules do not feed on themselves, with the
   remainders the hypotheses and instances know for the quotients, the division identities at the subterms of their
   premises, and their premises proved from those; the statement then by rewriting, the backward instances last in
   the order and first in the reverse *)
unfoldedBackwardAttempt[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, driven_List, prove_] := With[
	{unfolded = simulatedRewrite[target, premises, Select[driven, Function[instance, ! TrueQ[instance["SelfFeeding"]]]]]},
	If[ unfolded === target,
		Failure["NothingUnfolded", <||>],
		Block[{$knownRemainders = remainderFacts[Join[premises, Map[Function[instance, instance["Conclusion"]], driven]]]},
			With[{backward = Take[backwardInstances[environment, unfolded], UpTo[4]]},
				If[ backward === {},
					Failure["NoBackwardInstances", <||>],
					With[{facts = Join[driven, provedInstances[
						Take[Select[lemmaInstances[environment, Catenate[Map[Function[instance, instance["Premises"]], backward]]], Function[instance, atomicConclusionQ[instance["Conclusion"]]]], UpTo[12]],
						prove
					]]},
						With[{proved = provedInstances[backward, Function[premise,
							premiseProof[environment, telescope["Context"], ids, premises, relevantConclusions[facts, premise], premise, universeParameters, {"Assumption", "LinearArithmetic", "PolynomialReduce"}]
						]]},
							If[ proved === {},
								Failure["NoBackwardInstances", <||>],
								saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, facts, proved, {"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}]
							]
						]
					]
				]
			]
		]
	]
]

(* the first result of the thunks that is no Failure, each called only when those before it fail *)
firstSuccess[thunks_List] := Catch[
	Scan[Function[thunk, With[{result = thunk[]}, If[ ! FailureQ[result], Throw[result, firstSuccess]]]], thunks];
	Failure["NoSaturatedProof", <||>],
	firstSuccess
]

(* the backward instances' premises proved, then the statement by every finisher, and a second round of rewriting *)
backwardSaturationProof[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, backward_, firstProved_, nested_] := Module[
	{backwardProved, attempt},
	backwardProved = provedInstances[backward, Function[premise, Replace[
		premiseProof[environment, telescope["Context"], ids, premises, relevantConclusions[firstProved, premise], premise, universeParameters, {"Assumption", "LinearArithmetic", "PolynomialReduce"}],
		(* a premise about a lemma's head, as Mod[x + z, m] == Mod[y + z, m], by the whole prover, once *)
		_Failure /; nested && triggerSites[premise] =!= {} && (TrueQ[$saturationNesting] || integerTermQ[target] && ! integerTermQ[premise]) :>
			nestedPremiseProof[environment, telescope["Context"], ids, premises, premise, universeParameters]
	]]];
	If[ firstProved === {} && backwardProved === {} || MatchQ[weakHeadNormalForm[environment, telescope["Context"], target], dependentFunctionType[_, domain_, _, _] /; ! TrueQ[Quiet[propositionQ[environment, telescope["Context"], domain]]]],
		Failure["NoLemmaInstances", <||>],
		attempt = saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, firstProved, backwardProved, {"Assumption", "Rewrite", "LinearArithmetic", "PolynomialReduce", "Contradiction"}];
		If[ ! FailureQ[attempt],
			attempt,
			With[
				{
					second = provedInstances[
						Take[
							Select[
								lemmaInstances[environment, Map[Function[instance, instance["Conclusion"]], Join[firstProved, backwardProved]]],
								Function[instance, rewritesQ[instance] && ! MemberQ[Map[Function[known, known["Conclusion"]], firstProved], instance["Conclusion"]]]
							],
							UpTo[8]
						],
						Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]]
					]
				},
				If[ second === {},
					attempt,
					saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, Join[firstProved, second], backwardProved, {"Rewrite"}]
				]
			]
		]
	]
]

(* The statement proved with the instances as further hypotheses, by the finishers given, and the proof of the
   statement itself, checked by the kernel, or a Failure *)
(* An attempt by assumption and rewriting alone is made only where the rewriting, as rules on the terms, in either order,
   leaves sides equal or equal as polynomials, or the target is a conclusion: a failing attempt's tactics, its
   introductions and rewrites under dozens of hypotheses, took most of a saturation's time (2026-12-01) *)
saturationAttempt[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, forwardProved_, backwardProved_, finishers_List] /;
	SubsetQ[{"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}, finishers] && ! simulatedClosableQ[target, premises, Join[forwardProved, backwardProved]] &&
		! contradictionVisibleQ[environment, telescope["Context"], Join[premises, Map[Function[instance, instance["Conclusion"]], Join[forwardProved, backwardProved]]]] := Failure["NotClosedByRewriting", <||>]

(* whether a proposition and its negation are among the hypotheses, or a disjunction whose disjuncts they each refute,
   which "Contradiction" closes *)
contradictionVisibleQ[environment_, context_, hypotheses_List] := With[
	{refuted = DeleteCases[Map[Function[hypothesis, Replace[negatedProposition[environment, context, hypothesis], x : Except[None] :> naturalNormalized[x]]], hypotheses], None]},
	refuted =!= {} && AnyTrue[hypotheses, Function[hypothesis, MemberQ[refuted, hypothesis] || disjunctionQ[hypothesis] && refutedDisjunctionQ[hypothesis, refuted]]]
]
saturationAttempt[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, forwardProved_, backwardProved_, finishers_List] := With[
	{context = telescope["Context"], conclusions = Map[Function[instance, instance["Conclusion"]], Join[forwardProved, backwardProved]]},
	With[
		{inner = saturatedFinish[
			environment,
			makeDependentFunctionType[context, ids, Fold[Function[{rest, premise}, coreImplication[premise, rest]], target, Reverse[Join[premises, conclusions]]]],
			universeParameters,
			Length[ids],
			Length[premises],
			conclusions,
			Map[rewritePriority, Join[forwardProved, backwardProved]],
			finishers
		]},
		If[ FailureQ[inner],
			inner,
			With[
				{
					locals = Join[Map[freeVariable, ids], Map[freeVariable, telescope["HypothesisIds"]]],
					state = newProofState[environment, coreStatement, universeParameters]
				},
				With[{forwardTerms = Map[Function[instance, instanceTerm[instance, locals, {}]], forwardProved]},
					verifyProofInKernel[
						environment,
						coreStatement,
						universeParameters,
						proofState @ solveGoal[First[state], First[First[state]["Goals"]],
							makeLambda[
								context,
								telescope["Order"],
								makeApplication[completedProofTerm[inner], Join[locals, forwardTerms, Map[Function[instance, instanceTerm[instance, locals, forwardTerms]], backwardProved]]]
							],
							{}
						]
					]
				]
			]
		]
	]
]

(* The binders of a statement, in their order, data and hypotheses, up to its target: a hypothesis on which the rest
   depends ends them *)
saturationTelescope[environment_, context_, term_, order_List, premises_List] := Replace[weakHeadNormalForm[environment, context, term], {
	dependentFunctionType[_, domain_, codomain_, _] /; TrueQ[Quiet[propositionQ[environment, context, domain]]] && looseBoundRange[codomain] == 0 :> With[{id = freshFreeVariable[]},
		saturationTelescope[environment, extendContext[context, id, HoldComplete["h"], domain, "Explicit"], codomain, Append[order, id], Append[premises, id -> domain]]
	],
	dependentFunctionType[name_, domain_, codomain_, binder_] /; ! TrueQ[Quiet[propositionQ[environment, context, domain]]] :> With[{id = freshFreeVariable[]},
		saturationTelescope[environment, extendContext[context, id, name, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]], Append[order, id], premises]
	],
	_ :> <|"Context" -> context, "Order" -> order, "HypothesisIds" -> Keys[premises], "Premises" -> Values[premises], "Target" -> term|>
}]

(* A closed term proving ForAll[context, target], the context's hypotheses among its binders, by the hypotheses and
   arithmetic alone, conjunctions such as PrimeQ[p] split; or a Failure *)
contextFactProof[environment_, context_, target_, universeParameters_] := With[{closed = makeDependentFunctionType[context, Keys[context], target]},
	Replace[
		firstClosedState[Map[
			Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduceAll[newProofState[environment, closed, universeParameters]]]]]]],
			{"Assumption", "LinearArithmetic"}
		]],
		{
			state_TypeTheoryProof :> Replace[verifyProofInKernel[environment, closed, universeParameters, state], verified_TypeTheoryProof :> completedProofTerm[verified]],
			_Failure :> Replace[
				Quiet[catchKernelFailure[Block[{$triggerEnvironment = environment, $conjunctTacticsOnly = True}, conjunctionSaturationProof[environment, closed, universeParameters]]]],
				verified_TypeTheoryProof :> completedProofTerm[verified]
			]
		}
	]
]

(* the first goal closed by False from its hypotheses, as PrimeQ[0], which is 2 <= 0 and more: a proof state or a Failure *)
contradictionInState[proof_TypeTheoryProof] := With[{data = First[introduceAll[proof]]},
	If[ data["Goals"] === {},
		proofState[data],
		With[{goal = First[data["Goals"]]},
			With[{current = currentGoal[data, goal]},
				With[{falsity = contextFactProof[data["Environment"], current["Context"], coreFalse[], data["UniverseParameters"]]},
					If[ FailureQ[falsity],
						falsity,
						proofState @ solveGoal[data, goal, makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], makeApplication[falsity, Map[freeVariable, Keys[current["Context"]]]]}], {}]
					]
				]
			]
		]
	]
]

(* The first goal split on a natural variable of it that its hypotheses make at least 1, as the prime p of 0^p: 0
   contradicts them, and the goal at q + 1 is closed by the basic tactics, where a power by q + 1 computes; a proof state
   or a Failure. Not nested: the goal at q + 1 is not split again. *)
$positiveCasesDepth = 0
positiveCasesInState[proof_TypeTheoryProof] := If[ $positiveCasesDepth > 0,
	Failure["NestedCases", <||>],
	With[{introduced = introduceAll[proof]},
		With[{data = First[introduced]},
			If[ data["Goals"] === {},
				introduced,
				With[{current = currentGoal[data, First[data["Goals"]]]},
					(* in the environment's terms, where a definition named by a string, as "choose", is a site too *)
					(* the variables the hypotheses make positive first, whose case 0 they refute; then the others, whose
					   case 0 is proved too, as k of (k + 1) Binomial[n + 1, k + 1] *)
					With[{candidates = Block[{$triggerEnvironment = data["Environment"]}, With[
						{sites = Select[Keys[current["Context"]], Function[id,
							naturalNumberTypeQ[data["Environment"], current["Context"], current["Context"][id]["Type"]] && positiveCaseSiteQ[current["Type"], id]
						]]},
						With[{positive = Select[sites, Function[id,
							! FailureQ[contextFactProof[data["Environment"], current["Context"], coreNaturalLessEqual[Construct[naturalLiteral, 1], freeVariable[id]], data["UniverseParameters"]]]
						]]},
							Join[positive, Complement[sites, positive]]
						]
					]]},
						(* the first goal alone is split and its cases closed, the goals after it kept as they are: in an
						   induction they are its other case, which the closers here, splitting nothing, would fail on *)
						With[{single = proofState[Join[data, <|"Goals" -> {First[data["Goals"]]}|>]], others = Rest[data["Goals"]]},
							Catch[
								Scan[
									Function[id, With[
										{cased = Quiet[catchKernelFailure[Replace[current["Context"][id]["Name"], HoldComplete[name_] :> TypeTheoryTactic["Cases", name][single]]]]},
										With[{closed = If[FailureQ[cased], cased, Block[{$positiveCasesDepth = 1}, closeAllGoalsWith[cased, Function[state,
											Replace[Quiet[catchKernelFailure[contradictionInState[state]]], _Failure :> Quiet[catchKernelFailure[closeGoalBasic[introduceAll[state]]]]]
										]]]]},
											If[ MatchQ[closed, _TypeTheoryProof] && goalsClosedQ[closed], Throw[proofState[Join[First[closed], <|"Goals" -> others|>]], positiveCasesInState]]
										]
									]],
									Take[candidates, UpTo[2]]
								];
								Failure["NoPositiveCases", <||>],
								positiveCasesInState
							]
						]
					]
				]
			]
		]
	]
]

(* whether the variable stands where a split at q + 1 computes: an exponent, as of 0^p, or an argument of a definition
   other than the remainder, quotient and divisibility, as n of Binomial[n, k] *)
positiveCaseSiteQ[term_, id_Integer] := exponentVariableQ[term, id] || ! FreeQ[
	term,
	site_application /; triggerHeadQ[First[applicationSpine[site]]] && ! MatchQ[First[applicationSpine[site]], constantReference[HoldComplete[Mod | Quotient | Divisible | PowerMod | "integerMod" | "integerQuotient" | "integerDivisible" | "integerPowerMod"], _]] &&
		MemberQ[Last[applicationSpine[site]], freeVariable[id]]
]

(* the first goal closed by the environment's theorems over its context, a proof state, or a Failure *)
lemmaSaturationInState[proof_TypeTheoryProof] := With[{data = First[proof]},
	If[ data["Goals"] === {},
		proof,
		With[{goal = First[data["Goals"]]},
			With[{current = currentGoal[data, goal]},
				With[{ids = Keys[current["Context"]]},
					With[{saturated = lemmaSaturationProof[data["Environment"], makeDependentFunctionType[current["Context"], ids, current["Type"]], data["UniverseParameters"]]},
						If[ FailureQ[saturated],
							saturated,
							proofState @ solveGoal[data, goal, makeApplication[completedProofTerm[saturated], Map[freeVariable, ids]], {}]
						]
					]
				]
			]
		]
	]
]

(* the instance's proof: the theorem at its arguments and, at its premises' places, their proofs at the locals and the
   proofs of the forward instances each used *)
(* an equation with a proof of its own, over the statement's variables and hypotheses, applied to them *)
instanceTerm[instance_Association, locals_List, _List] /; KeyExistsQ[instance, "Proof"] := makeApplication[instance["Proof"], locals]
instanceTerm[instance_Association, locals_List, forwardTerms_List] := makeApplication[
	(* a theorem of the environment by its name, a hypothesis by its free variable *)
	Replace[instance["Lemma"], name_HoldComplete :> coreConstant[name]],
	Fold[
		Function[{terms, slot}, Append[terms, Replace[slot, {
			{"Data", term_} :> term,
			{"Premise", k_Integer} :> With[{proof = Extract[instance["PremiseProofs"], k]},
				makeApplication[proof["Term"], Join[locals, Map[Function[index, Extract[forwardTerms, index]], proof["Forward"]]]]
			]
		}]]],
		{},
		instance["Slots"]
	]
]

(* the instances with the proofs of their premises, those with a premise not proved left out: each instance's premises
   in their order, none after the first that fails, as the hard Mod[a b, p] == 0 of a cancellation whose 1 <= a fails
   for the candidate; each distinct premise proved once. Of the instances whose unknown a goal's term stands for
   (backwardInstance), only the first proved of each theorem is kept and none tried after it: the k + 1 of a
   cancellation, before the q whose premise the whole prover would take its time to fail on. *)
(* proofOf is a Function, not a definition with a pattern: a pattern variable would be replaced inside the prover passed
   in as well, Function[premise, ...], whose own variable then names a term and whose body never evaluates *)
provedInstances[instances_List, prove_] := Module[{proofs = <||>, proofOf, settled = {}},
	proofOf = Function[asked, If[ KeyExistsQ[proofs, asked],
		proofs[asked],
		With[{proof = prove[asked]}, proofs[asked] = proof; proof]
	]];
	Select[
		Map[
			Function[instance, If[ TrueQ[instance["Enumerated"]] && MemberQ[settled, instance["Lemma"]],
				Append[instance, "PremiseProofs" -> {Failure["Settled", <||>]}],
				With[
					{proved = Append[instance, "PremiseProofs" -> Catch[
						Map[Function[premise, With[{proof = proofOf[premise]}, If[FailureQ[proof], Throw[{proof}, provedInstances], proof]]], instance["Premises"]],
						provedInstances
					]]},
					If[ TrueQ[instance["Enumerated"]] && ! MemberQ[proved["PremiseProofs"], _Failure], settled = Append[settled, instance["Lemma"]]];
					proved
				]
			]],
			instances
		],
		Function[instance, ! MemberQ[instance["PremiseProofs"], _Failure]]
	]
]

(* The instances of the theorems with a premise about a lemma's head that a hypothesis matches, as
   "equalRemaindersOfDivisible" at a hypothesis Divisible[x - y, m], each variable bound by the match *)
hypothesisInstances[environment_, hypotheses_List] := DeleteCases[
	Catenate[Map[
		Function[lemma, Catenate[Map[
			Function[premise, If[ triggerSites[premise] === {},
				{},
				Map[Function[hypothesis, instanceOf[lemma, completeBinding[coreMatch[premise, hypothesis, lemma["Variables"], <||>], lemma["Variables"]]]], hypotheses]
			]],
			lemma["Premises"]
		]]],
		environmentLemmas[environment]
	]],
	None
]

(* whether the term has a constant of the integers' library, "integerOfNatural" and the rest *)
integerTermQ[term_] := ! FreeQ[term, constantReference[HoldComplete[name_String /; StringStartsQ[name, "integer"]], _]]

completeBinding[None, _] := None
completeBinding[binding_Association, variables_List] := If[SubsetQ[Keys[binding], variables], binding, None]

(* A premise proved by enhancedProveCore, its induction and saturation among the rest, with nothing nested further:
   <|"Term" -> its term, "Forward" -> {}|>, the term applied to the locals, or a Failure. Only the provers' last
   strategy nests ($saturationNesting), after induction and the rest have had their time. *)
$saturationDepth = 0
$saturationNesting = False
nestedPremiseProof[environment_, context_, ids_, premises_, premise_, universeParameters_] := With[
	{statement = makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], premise, Reverse[premises]]]},
	Block[{$saturationDepth = 1},
		Replace[enhancedProveCore[environment, statement, universeParameters, budgetScaled[5]], {
			proof_TypeTheoryProof :> <|"Term" -> completedProofTerm[proof], "Forward" -> {}|>,
			failure_ :> failure
		}]
	]
]

(* the conclusions of the instances that share a subterm of a lemma's head with the term, by their positions *)
relevantConclusions[instances_List, term_] := With[{sites = triggerSites[term]},
	Association[Select[
		MapIndexed[Function[{instance, position}, First[position] -> instance["Conclusion"]], instances],
		Function[rule, Intersection[triggerSites[Last[rule]], sites] =!= {}]
	]]
]

(* the applications of heads that find lemmas among the subterms *)
(* the applications of heads that find lemmas among the subterms, none under a binder that uses its variable: an instance
   there, as Pascal's rule at the Binomial[n + 1, k + 1] of a hypothesis ForAll[k, ...], would hold a loose bound
   variable, and the kernel refuses the proof built with it *)
triggerSites[term_] := DeleteDuplicates[Cases[term, site_application /; triggerHeadQ[First[applicationSpine[site]]] && looseBoundRange[site] == 0, {0, Infinity}]]

(* A proof of ForAll[{x...}, Implies[h..., c..., premise]], the c the conclusions of the forward instances given by
   their positions, by the first of the tactics that proves it, each tried only when those before it fail:
   <|"Term" -> its term, "Forward" -> the positions|>, the term applied to the locals and those instances' proofs
   later, or a Failure *)
(* a closed premise, as PrimeQ[7] of a theorem used at 7, also by computation, "Decide" *)
premiseProof[environment_, context_, ids_, premises_, forward_Association, premise_, universeParameters_, tactics_List] := With[
	{
		statement = makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], premise, Reverse[Join[premises, Values[forward]]]]],
		closedTactics = If[FreeQ[premise, _freeVariable] && ! MemberQ[tactics, "Decide"], Append[tactics, "Decide"], tactics]
	},
	Replace[closedStatementProof[environment, statement, universeParameters, closedTactics], term : Except[_Failure] :> <|"Term" -> term, "Forward" -> Keys[forward]|>]
]

(* The proof term of a closed statement by the first of the tactics that proves it, or a Failure, remembered by the
   statement with its binders' names left out: the same premise comes back at each instance, round and step of a
   saturation, and its proofs took most of one once the rewriting was cheap (2026-12-01); the last 4000 are kept *)
$closedStatementProofs = <||>
closedStatementProof[environment_, statement_, universeParameters_, tactics_List] := With[{key = {environment, universeParameters, tactics, namelessBinders[statement]}},
	Lookup[$closedStatementProofs, Key[key], With[
		{result = With[{introduced = introduceAll[newProofState[environment, statement, universeParameters]]},
			Replace[
				firstClosedState[Map[Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduced]]]]], tactics]],
				state_TypeTheoryProof :> With[{verified = verifyProofInKernel[environment, statement, universeParameters, state]},
					If[FailureQ[verified], verified, completedProofTerm[verified]]
				]
			]
		]},
		$closedStatementProofs = Append[If[Length[$closedStatementProofs] > 4000, <||>, $closedStatementProofs], key -> result];
		result
	]]
]

(* The instances of the theorems whose conclusion matches the target and applies a head that finds lemmas, as
   Mod[n, s] == r, a variable the match leaves solved from an equation among the premises, or else, where it stands in
   the arithmetic of the natural numbers, each of the candidates, terms of the goal (goalCandidates); the solved first *)
backwardInstances[environment_, target_] := backwardInstances[environment, target, {}]
backwardInstances[environment_, target_, candidates_List] := With[
	{instances = Catenate[Map[
		Function[lemma, backwardInstance[lemma, coreMatch[lemma["Conclusion"], target, lemma["Variables"], <||>], candidates]],
		Select[environmentLemmas[environment], Function[lemma, ! FreeQ[lemma["Conclusion"], site_application /; triggerHeadQ[First[applicationSpine[site]]]]]]
	]]},
	Join[Select[instances, Function[instance, ! TrueQ[instance["Enumerated"]]]], Select[instances, Function[instance, TrueQ[instance["Enumerated"]]]]]
]

backwardInstance[_, None, _] := {}
backwardInstance[lemma_Association, binding_Association, candidates_List] := With[{left = Complement[lemma["Variables"], Keys[binding]]},
	Which[
		left === {}, {instanceOf[lemma, binding]},
		Length[left] == 1, With[
			{value = FirstCase[
				Map[Function[premise, equationSolution[boundTerm[premise, binding], First[left]]], lemma["Premises"]],
				Except[None],
				None,
				{1}
			]},
			Which[
				value =!= None, {instanceOf[lemma, Append[binding, First[left] -> value]]},
				naturalArithmeticVariableQ[lemma["Premises"], First[left]], Map[
					Function[candidate, Append[instanceOf[lemma, Append[binding, First[left] -> candidate]], "Enumerated" -> True]],
					candidates
				],
				True, {}
			]
		],
		True, {}
	]
]

(* whether the variable stands in the premises as an operand of the natural numbers' arithmetic or order, as the a of
   Mod[a b, p] == 0 and 1 <= a, and in no equation as a variable of its polynomial, as the quotient q of n == s q + r,
   which the equation determines where anything does *)
naturalArithmeticVariableQ[premises_List, id_Integer] := ! FreeQ[
	premises,
	application[application[constantReference[HoldComplete[Plus | Times | LessEqual | Less], _], left_], right_] /; MemberQ[{left, right}, freeVariable[id]]
] && NoneTrue[premises, Function[premise, MatchQ[premise,
	application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] /;
		! FreeQ[Variables[Expand[algebraOf[left] - algebraOf[right]]], coreAtom[freeVariable[id]]]
]]]

(* The terms of a goal an unknown of a backward instance may stand for: the sums of a variable and a number in the
   target, then the target's variables of the natural numbers, six at most. The cancellation of a unit by a prime,
   Mod[a b, p] == 0 for Mod[b, p] == 0, takes the k + 1 of Mod[Binomial[q + 1, k + 1], q + 1] for a, which its premises
   1 <= a and a < p admit and the absorption of k + 1 proves the rest of. *)
goalCandidates[environment_, context_Association, target_] := goalCandidates[environment, context, target, {}]
goalCandidates[environment_, context_Association, target_, premises_List] := Take[
	DeleteDuplicates[Join[
		Cases[target, sum : application[application[constantReference[HoldComplete[Plus], _], _freeVariable], _naturalLiteral] :> sum, {0, Infinity}],
		Select[
			DeleteDuplicates[Cases[target, _freeVariable, {0, Infinity}]],
			Function[variable, KeyExistsQ[context, First[variable]] && TrueQ[Quiet[naturalNumberTypeQ[environment, context, context[First[variable]]["Type"]]]]]
		],
		(* and the natural numbers a lemma's head gives in the target and the hypotheses, as Mod[a, p] of
		   Not[Mod[a, p] == 0], the unit whose product with b the prime divides *)
		Select[
			triggerSites[Join[{target}, premises]],
			Function[site, TrueQ[Quiet[naturalNumberTypeQ[environment, context, catchKernelFailure[inferType[environment, context, site]]]]]]
		]
	]],
	UpTo[8]
]

(* The value of the unknown, a free variable, that an equation of natural numbers linear in it determines, as a term
   with no subtraction: of n == s q + r, q = (n - r) / s, where n - r is divided by s once each variable x of a
   remainder or a quotient by d is written d Quotient[x, d] + Mod[x, d] and each remainder Mod[X, d] of a compound X is
   written X - d Quotient[X, d], as the division identity has it: n + s == s q + Mod[n, s] gives Quotient[n, s] + 1. None
   where no such value comes out. *)
equationSolution[
	application[application[application[constantReference[HoldComplete[Equal], _], constantReference[HoldComplete[NonNegativeIntegers], _]], left_], right_],
	unknown_Integer
] /; ! FreeQ[{left, right}, freeVariable[unknown]] := With[
	{difference = Expand[algebraOf[left] - algebraOf[right]], variable = coreAtom[freeVariable[unknown]]},
	If[ PolynomialQ[difference, variable] && Exponent[difference, variable] == 1,
		With[{divisor = -Coefficient[difference, variable]},
			With[{quotient = Together[remaindersExpanded[Expand[difference + divisor variable]] / divisor]},
				If[ FreeQ[quotient, variable] && naturalPolynomialQ[quotient], coreOfAlgebra[quotient], None]
			]
		],
		None
	]
]
equationSolution[_, _] := None

(* a term of natural numbers as a polynomial, the terms other than sums, products, powers by a number and numbers as
   atoms coreAtom[term] *)
algebraOf[term_] := Replace[term, {
	naturalLiteral[k_Integer] :> k,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], a_] :> algebraOf[a] + 1,
	application[application[constantReference[HoldComplete[Plus], _], l_], r_] :> algebraOf[l] + algebraOf[r],
	application[application[constantReference[HoldComplete[Times], _], l_], r_] :> algebraOf[l] algebraOf[r],
	application[application[constantReference[HoldComplete[Power], _], l_], naturalLiteral[k_Integer]] :> algebraOf[l]^k,
	(* the integers' and the rationals' ring operations and casts, named by strings: a cast of a value is the value *)
	application[application[constantReference[HoldComplete["integerAddition" | "rationalAddition"], _], l_], r_] :> algebraOf[l] + algebraOf[r],
	application[application[constantReference[HoldComplete["integerSubtraction" | "rationalSubtraction"], _], l_], r_] :> algebraOf[l] - algebraOf[r],
	application[application[constantReference[HoldComplete["integerMultiplication" | "rationalMultiplication"], _], l_], r_] :> algebraOf[l] algebraOf[r],
	application[constantReference[HoldComplete["integerNegation" | "rationalNegation"], _], a_] :> -algebraOf[a],
	application[constantReference[HoldComplete["integerOfNatural" | "rationalOfInteger"], _], a_] :> algebraOf[a],
	application[application[constantReference[HoldComplete["integerPower" | "rationalPower"], _], l_], naturalLiteral[k_Integer]] :> algebraOf[l]^k,
	(* a term that computes to a number, as Mod[0, p], is the number *)
	other_ :> Replace[computedNumber[other], None -> coreAtom[other]]
}]

(* the number a term other than arithmetic computes to in the environment a saturation works in, or None *)
computedNumber[_freeVariable] := None
computedNumber[term_] := If[ $triggerEnvironment === None,
	None,
	Replace[Quiet[catchKernelFailure[weakHeadNormalForm[$triggerEnvironment, <||>, term]]], {
		naturalLiteral[k_Integer] :> k,
		constantReference[HoldComplete["zero"], _] :> 0,
		_ -> None
	}]
]

(* the polynomial with each variable of a remainder or a quotient and each remainder of a compound written by the
   division identity, until nothing changes *)
remaindersExpanded[polynomial_] := FixedPoint[Function[current, Expand[ReplaceAll[current, remainderRules[current]]]], polynomial, 8]

remainderRules[polynomial_] := Join[
	(* first the remainders known, as Mod[s[n], p] == 1 of an induction hypothesis and Mod[Binomial[p, k], p] == 0: the
	   remainder is its value, and the term is d Quotient[X, d] plus it *)
	Catenate[Replace[
		$knownRemainders,
		{x_, d_, value_} :> {
			coreAtom[remainderTerm[x, d]] -> algebraOf[value],
			coreAtom[x] -> algebraOf[d] coreAtom[quotientTerm[x, d]] + algebraOf[value]
		},
		{1}
	]],
	Cases[
		polynomial,
		coreAtom[term : application[application[constantReference[HoldComplete[Mod], _], x : Except[_freeVariable]], d_]] :>(coreAtom[term] -> algebraOf[x] - algebraOf[d] coreAtom[quotientTerm[x, d]]),
		{0, Infinity}
	],
	DeleteDuplicatesBy[
		Cases[
			polynomial,
			coreAtom[application[application[constantReference[HoldComplete[Mod | Quotient], _], x_freeVariable], d_]] :> (coreAtom[x] -> algebraOf[d] coreAtom[quotientTerm[x, d]] + coreAtom[remainderTerm[x, d]]),
			{0, Infinity}
		],
		First
	]
]

(* {X, d, v} for each equation Mod[X, d] == v with v a number among the terms, the remainders the algebra may use *)
$knownRemainders = {}
remainderFacts[terms_List] := DeleteDuplicates[Cases[
	terms,
	application[application[application[constantReference[HoldComplete[Equal], _], _], application[application[constantReference[HoldComplete[Mod], _], x_], d_]], value : (_naturalLiteral | constantReference[HoldComplete["zero"], _])] :> {x, d, value}
]]

quotientTerm[x_, d_] := makeApplication[coreConstant[HoldComplete[Quotient]], {x, d}]
remainderTerm[x_, d_] := makeApplication[coreConstant[HoldComplete[Mod]], {x, d}]

(* a polynomial with natural numbers as its coefficients *)
naturalPolynomialQ[polynomial_] := Denominator[polynomial] === 1 && PolynomialQ[polynomial, Variables[polynomial]] && AllTrue[
	Values[CoefficientRules[polynomial, Variables[polynomial]]],
	Function[coefficient, IntegerQ[coefficient] && coefficient >= 0]
]

(* the polynomial as a term of natural numbers *)
coreOfAlgebra[polynomial_] := Replace[polynomial, {
	k_Integer :> naturalLiteral[k],
	coreAtom[term_] :> term,
	(* a sum with its number last, as x + 1, the natural numbers' one form of a successor *)
	sum_Plus :> With[{parts = Join[Select[List @@ sum, Function[part, ! IntegerQ[part]]], Select[List @@ sum, IntegerQ]]},
		Fold[Function[{total, part}, coreNaturalPlus[total, coreOfAlgebra[part]]], coreOfAlgebra[First[parts]], Rest[parts]]
	],
	product_Times :> Fold[Function[{total, part}, coreNaturalTimes[total, coreOfAlgebra[part]]], coreOfAlgebra[First[product]], Rest[product]],
	Power[base_, k_Integer] :> Fold[Function[{total, unused}, coreNaturalTimes[total, coreOfAlgebra[base]]], coreOfAlgebra[base], Range[k - 1]]
}]

(* The strengthened statement after its binders are introduced, by the first of the finishers that closes it, each tried
   only when those before it fail: "Assumption", where a backward instance is the target; "Rewrite", rewriting and
   reflexivity; "LinearArithmetic"; "PolynomialReduce". The rewriting takes the instances' equations whose left side is
   the application of a lemma's head, as Mod[a + b, s] == ..., then the hypotheses' equations, each where it applies; an
   instance as the division identity a + b == s Quotient[a + b, s] + Mod[a + b, s] would rewrite a sum everywhere, and
   only arithmetic uses it. *)
saturatedFinish[environment_, statement_, universeParameters_, dataCount_Integer, premiseCount_Integer, conclusions_List, rewritePriorities_List, finishers_List] := With[
	{names = Table[Symbol["WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`saturated" <> IntegerString[k]], {k, dataCount + premiseCount + Length[conclusions]}]},
	With[
		{
			introduced = Quiet[catchKernelFailure[(TypeTheoryTactic @@ Prepend[names, "Introduce"])[newProofState[environment, statement, universeParameters]]]],
			(* the instances that rewrite in turn, those of priority 1 first, the larger left side before the smaller, as the
			   rules of the simulated rewriting apply outermost first: the binomial theorem at (a + 1)^q (a + 1) before
			   the one at its (a + 1)^q; and those that rewrite eagerly with the hypotheses (rewritePriority) *)
			(* in the order found, and in the other for "RewriteReversed", each class reversed on its own, the larger left
			   side still first, where two rewrite the same subterm, as a definition's successor rule and a Pascal rule *)
			instanceRewrites = Function[ordered, With[
				{
					first = ordered[Pick[Take[names, -Length[conclusions]], rewritePriorities, 1]],
					sizes = ordered[Pick[Map[Function[conclusion, Replace[conclusion, {application[application[application[_, _], left_], _] :> LeafCount[left], _ -> 0}]], conclusions], rewritePriorities, 1]]
				},
				Join[Extract[first, List /@ Ordering[-sizes]], ordered[Pick[Take[names, -Length[conclusions]], rewritePriorities, 3]]]
			]],
			hypothesisRewrites = Join[Take[names, {dataCount + 1, dataCount + premiseCount}], Pick[Take[names, -Length[conclusions]], rewritePriorities, 2]]
		},
		If[ ! MatchQ[introduced, _TypeTheoryProof],
			Failure["NoIntroduction", <||>],
			Replace[
				firstClosedState[Map[
					Function[finisher, Replace[finisher, {
						(* each instance's equation in turn, the hypotheses' equations first and after each, so that an
						   induction hypothesis rewrites its side before an instance unfolds it; what is left by
						   reflexivity or arithmetic, and a rewrite that leaves both sides the same closes the goal itself *)
						(* "RewriteReversed", the instances in the other order, where two rewrite the same subterm, as a
						   definition's successor rule and a Pascal rule; the pass again while it changes the goal, four
						   times at most, since a rewrite late in a pass makes the subterm of one earlier *)
						(* "RewritePolynomialReduce", the pass in order and then the cofactor search among the closers, where
						   the rewritten target follows from the equations as polynomials *)
						rewrite : "Rewrite" | "RewriteReversed" | "RewritePolynomialReduce" :> Function[Replace[
							FixedPoint[
								Function[current, Fold[
									Function[{state, name}, rewrittenBy[rewrittenBy[state, {name}], hypothesisRewrites]],
									current,
									instanceRewrites[If[rewrite === "RewriteReversed", Reverse, Identity]]
								]],
								rewrittenBy[introduced, hypothesisRewrites],
								4,
								SameTest -> Function[{before, after}, before === after || goalsClosedQ[after]]
							],
							state_TypeTheoryProof /; ! goalsClosedQ[state] :> firstClosedState[Map[
								Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][state]]]]],
								If[rewrite === "RewritePolynomialReduce", {"Assumption", "Reflexivity", "Ring", "PolynomialReduce"}, {"Assumption", "Reflexivity", "Ring"}]
							]]
						]],
						(* a hypothesis and its negation, or a disjunction each of whose disjuncts the hypotheses refute *)
						"Contradiction" :> Function[Quiet[catchKernelFailure[closeAllGoalsWith[introduced, contradictionStep]]]],
						tactic_String :> Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduced]]]]
					}]],
					finishers
				]],
				state_TypeTheoryProof :> verifyProofInKernel[environment, statement, universeParameters, state]
			]
		]
	]
]

(* the instances with, round by round up to the rounds given, the proved instances of equations to rewrite with at
   the subterms of the last round's conclusions, eight at most in each round *)
rewritingClosure[environment_, instances_List, prove_, rounds_Integer] := Last[Nest[
	Function[pair, With[
		{
			(* at the subterms of each conclusion, a rule that feeds on itself not at its own conclusion's: the
			   remainder of a sum at the Mod[a^p + 1, p] another theorem gives, not at the one it gives *)
			next = provedInstances[
				Take[
					DeleteDuplicatesBy[
						Catenate[Map[
							Function[source, Select[
								lemmaInstances[environment, {source["Conclusion"]}],
								Function[instance, rewritesQ[instance] && ! (TrueQ[instance["SelfFeeding"]] && instance["Lemma"] === source["Lemma"]) &&
									! MemberQ[Map[Function[known, known["Conclusion"]], Last[pair]], instance["Conclusion"]]]
							]],
							First[pair]
						]],
						Function[instance, instance["Conclusion"]]
					],
					UpTo[8]
				],
				prove
			]
		},
		{next, Join[Last[pair], next]}
	]],
	{instances, instances},
	rounds
]]

(* The instances with those at the subterms of the target as rewriting would leave it, in two rounds: the instances'
   and the hypotheses' equations applied to it as rules, a cheap picture of the rewrites to come, show the Mod[1, p] that
   Binomial[p, 0] a^0 becomes, where "remainderBelow" applies, eight at most each round; and then the
   arithmetic left with a simpler normal form, as the 0 Mod[a^k, p] of a remainder of a product whose first factor is 0,
   an equation of its own proved by "Ring" *)
targetDrivenInstances[environment_, target_, premises_List, instances_List, prove_, telescope_Association, ids_List, universeParameters_] := Module[
	{all = instances, fresh = {None}, rounds = 0},
	(* round by round while a round finds something, six at most: an instance shows the subterm of the next, as the
	   remainder of a sum shows a remainder of a product, which shows Mod[Binomial[p, k], p]; a chain of a theorem, a
	   definition's step, a value, a normal form and a law of remainders takes five *)
	While[ rounds < 6 && fresh =!= {},
		With[{rewritten = simulatedRewrite[target, premises, all]},
			(* their premises proved before eight are taken, so that the instances whose premises fail, as the bound of
			   a remainder that does not hold, take no place; a rule that feeds on itself not at its own conclusion's
			   right side *)
			fresh = Select[
				Join[
					Take[
						provedInstances[
							Take[
								Select[
									lemmaInstances[environment, {rewritten}],
									Function[instance, rewritesQ[instance] && ! MemberQ[Map[Function[known, known["Conclusion"]], all], instance["Conclusion"]] && ! ownOutputQ[instance, all]]
								],
								UpTo[24]
							],
							prove
						],
						UpTo[8]
					],
					normalizationInstances[environment, telescope, ids, universeParameters, rewritten]
				],
				Function[instance, ! MemberQ[Map[Function[known, known["Conclusion"]], all], instance["Conclusion"]]]
			];
			all = Join[all, fresh]
		];
		rounds = rounds + 1
	];
	all
]

(* whether an instance of a rule that feeds on itself is at the right side of an instance of the same rule, the
   remainder of a sum at the Mod[Mod[a, s] + Mod[b, s], s] the remainder of a sum gives *)
ownOutputQ[instance_Association, known_List] := TrueQ[instance["SelfFeeding"]] && With[
	{site = Replace[instance["Conclusion"], {application[application[application[_, _], left_], _] :> left, _ -> None}]},
	site =!= None && AnyTrue[known, Function[other, other["Lemma"] === instance["Lemma"] && ! FreeQ[
		Replace[other["Conclusion"], {application[application[application[_, _], _], right_] :> right, _ -> None}],
		site
	]]]
]

(* whether rewriting by the instances, in their order or the other, leaves an equation with equal sides, or sides equal
   as polynomials, which Ring closes; or the target is an instance's conclusion *)
simulatedClosableQ[target_, premises_List, instances_List] := MemberQ[Map[Function[instance, instance["Conclusion"]], instances], target] || AnyTrue[
	{instances, Reverse[instances]},
	(* the rewritten target closed as an equation, or an instance's conclusion itself, as the 0 <= (y - x) + (z - y) the
	   bridge z - x == (y - x) + (z - y) makes of 0 <= z - x *)
	Function[ordered, With[{rewritten = simulatedRewrite[target, premises, ordered]},
		closedEquationQ[rewritten] || MemberQ[Map[Function[instance, instance["Conclusion"]], instances], rewritten]
	]]
]

closedEquationQ[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_]] :=
	left === right || TrueQ[Expand[algebraOf[left] - algebraOf[right]] === 0]
closedEquationQ[_] := False

(* the term with the instances' equations applied as rules until nothing changes, eight times at most, as the tactics
   rewrite (saturatedFinish): those of priority 1 first, then those of priorities 1 and 3, and after each step the
   hypotheses' and the eager instances' until nothing changes (rewritePriority) *)
simulatedRewrite[term_, premises_List, instances_List] := With[
	{
		premiseRules = Cases[premises, application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] :> (left -> right)],
		rulesOf = Function[priorities, Cases[
			Select[instances, Function[instance, MemberQ[priorities, rewritePriority[instance]]]],
			instance_ :> Replace[instance["Conclusion"], application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] :> (left -> right)]
		]]
	},
	With[{eager = With[{rules = Join[premiseRules, rulesOf[{2}]]}, Function[current, FixedPoint[Function[step, ReplaceAll[step, rules]], current, 8]]]},
		Fold[
			Function[{current, rules}, FixedPoint[Function[step, eager[ReplaceAll[step, rules]]], current, 8]],
			eager[term],
			{rulesOf[{1}], rulesOf[{1, 3}]}
		]
	]
]

(* An equation X == N for each outermost application of arithmetic X of the term whose normal form N as a polynomial
   with natural coefficients is smaller, proved by "Ring" over the statement's variables and hypotheses: an instance
   with its proof, which rewrites; six at most *)
normalizationInstances[environment_, telescope_Association, ids_List, universeParameters_, term_] := With[
	{candidates = DeleteDuplicates[Cases[term, site_application /; arithmeticApplicationQ[site] && looseBoundRange[site] == 0 && simplerNormalFormQ[site], {0, Infinity}]]},
	DeleteCases[
		Map[
			Function[site, With[
				{
					equation = coreEquality[coreNaturals[], site, coreOfAlgebra[Expand[algebraOf[site]]]],
					order = Join[ids, telescope["HypothesisIds"]]
				},
				With[{closed = makeDependentFunctionType[telescope["Context"], order, equation]},
					Replace[
						(* by Ring, or by computation where the term computes to its normal form, as 1 + Mod[0, p] to 1 *)
						firstClosedState[Map[
							Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduceAll[newProofState[environment, closed, universeParameters]]]]]]],
							{"Ring", "Reflexivity"}
						]],
						{
							state_TypeTheoryProof /; goalsClosedQ[state] :> Replace[verifyProofInKernel[environment, closed, universeParameters, state], {
								verified_TypeTheoryProof :> <|
									"Lemma" -> None, "Proof" -> completedProofTerm[verified], "Slots" -> {}, "Premises" -> {}, "PremiseProofs" -> {},
									"Conclusion" -> equation, "Rewrites" -> True, "SelfFeeding" -> False
								|>,
								_ -> None
							}],
							_ -> None
						}
					]
				]
			]],
			Take[Select[candidates, Function[site, ! AnyTrue[candidates, Function[other, other =!= site && ! FreeQ[other, site]]]]], UpTo[6]]
		],
		None
	]
]

arithmeticApplicationQ[site_] := MatchQ[First[applicationSpine[site]], constantReference[HoldComplete[Plus | Times | Power], _]]

(* an application of arithmetic where an equation of arithmetic is found: the natural numbers', or an operation of the
   integers or the rationals *)
arithmeticSiteQ[site_] := MatchQ[First[applicationSpine[site]], constantReference[head_, _] /; MemberQ[$arithmeticHeads, head] || numericOperationHeadQ[head]]

(* whether the term's normal form as a polynomial with natural coefficients is smaller than it, or the same sum with its
   number last, 1 + Mod[a, p] as Mod[a, p] + 1 *)
simplerNormalFormQ[site_] := With[{polynomial = Expand[algebraOf[site]]},
	naturalPolynomialQ[polynomial] && With[{normal = coreOfAlgebra[polynomial]},
		LeafCount[normal] < LeafCount[site] || MatchQ[site, application[application[constantReference[HoldComplete[Plus], _], _naturalLiteral], _]] && normal =!= site
	]
]

(* the state rewritten by each of the equations named where it applies, in turn; an equation whose left side is no
   subterm of the goal is not tried, a rewrite that would find nothing, which took most of a saturation's time *)
rewrittenBy[state_TypeTheoryProof, names_List] := Fold[
	Function[{current, name}, If[ goalsClosedQ[current] || ! leftSideInGoalQ[current, name],
		current,
		Replace[Quiet[catchKernelFailure[TypeTheoryTactic["Rewrite", name][current]]], Except[_TypeTheoryProof] -> current]
	]],
	state,
	names
]

(* whether the left side of the equation the hypothesis named is a subterm of the first goal; True for an equation under
   binders, which the rewrite instantiates, and where it cannot tell; False for a hypothesis that is no equation, as
   the parts of PrimeQ[p], whose failing rewrites took most of an attempt under such hypotheses (2026-12-01) *)
leftSideInGoalQ[state_TypeTheoryProof, name_] := With[{data = First[state]},
	With[{current = currentGoal[data, First[data["Goals"]]]},
		Replace[
			SelectFirst[Values[current["Context"]], Function[entry, entry["Name"] === HoldComplete[name]], None],
			{
				entry_Association :> Replace[weakHeadNormalForm[data["Environment"], current["Context"], entry["Type"]], {
					application[application[application[constantReference[HoldComplete[Equal], _], _], left_], _] :> ! FreeQ[current["Type"], left],
					dependentFunctionType[_, _, codomain_, _] :> quantifiedEquationQ[codomain],
					_ -> False
				}],
				None -> True
			}
		]
	]
]

(* whether a statement under binders, as written, ends in an equation *)
quantifiedEquationQ[dependentFunctionType[_, _, codomain_, _]] := quantifiedEquationQ[codomain]
quantifiedEquationQ[application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]] := True
quantifiedEquationQ[_] := False

(* The first goal of a proof state closed by a contradiction among its hypotheses, or split by cases on a disjunction
   among them each of whose disjuncts the hypotheses refute; the state, or a Failure. A hypothesis Not[X] and a hypothesis
   X prove any goal, by "falseElimination"; a disjunction is split with "Cases", whose goals the next steps close. *)
contradictionStep[proof_TypeTheoryProof] := With[{introduced = introduceAll[proof]},
	With[{data = First[introduced]},
		If[ data["Goals"] === {},
			introduced,
			With[{current = currentGoal[data, First[data["Goals"]]]},
				With[
					{
						negated = Association[KeyValueMap[Function[{id, entry}, Replace[negatedProposition[data["Environment"], current["Context"], entry["Type"]], {None -> Nothing, x_ :> (naturalNormalized[x] -> id)}]], current["Context"]]],
						positive = KeyValueMap[Function[{id, entry}, id -> naturalNormalized[entry["Type"]]], current["Context"]]
					},
					Replace[
						SelectFirst[positive, Function[rule, KeyExistsQ[negated, Last[rule]]], None],
						{
							(id_ -> type_) :> proofState @ solveGoal[data, First[data["Goals"]], makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], makeApplication[freeVariable[negated[type]], {freeVariable[id]}]}], {}],
							None :> Replace[
								SelectFirst[positive, Function[rule, disjunctionQ[Last[rule]] && refutedDisjunctionQ[Last[rule], Keys[negated]]], None],
								{
									(id_ -> _) :> Replace[current["Context"][id]["Name"], HoldComplete[name_] :> TypeTheoryTactic["Cases", name][introduced]],
									(* a negated equation the other hypotheses prove by arithmetic: Not[m + 1 == s] where
									   m < s and s <= m + 1 *)
									None :> Replace[
										FirstCase[
											Normal[negated],
											(equation : application[application[application[constantReference[HoldComplete[Equal], _], _], _], _] -> id_) :>
												With[{fact = contextFactProof[data["Environment"], current["Context"], equation, data["UniverseParameters"]]},
													{id, fact} /; ! FailureQ[fact]
												],
											None
										],
										{
											{id_, fact_} :> proofState @ solveGoal[data, First[data["Goals"]], makeApplication[coreConstant[HoldComplete["falseElimination"]], {
												current["Type"],
												makeApplication[freeVariable[id], {makeApplication[fact, Map[freeVariable, Keys[current["Context"]]]]}]
											}], {}],
											None -> Failure["NoContradiction", <||>]
										}
									]
								}
							]
						}
					]
				]
			]
		]
	]
]

(* X of a proposition Not[X] or X -> False, as written or after unfolding, or None *)
negatedProposition[environment_, context_, type_] := Replace[type, {
	application[constantReference[HoldComplete[Not], _], x_] :> x,
	dependentFunctionType[_, x_, constantReference[HoldComplete[False], _], _] :> x,
	_ :> Replace[Quiet[catchKernelFailure[weakHeadNormalForm[environment, context, type]]], {
		dependentFunctionType[_, x_, constantReference[HoldComplete[False], _], _] :> x,
		_ -> None
	}]
}]

(* whether each disjunct, through nested disjunctions, is among the refuted propositions *)
refutedDisjunctionQ[application[application[constantReference[HoldComplete[Or], _], left_], right_], refuted_List] :=
	refutedDisjunctionQ[left, refuted] && refutedDisjunctionQ[right, refuted]
refutedDisjunctionQ[disjunct_, refuted_List] := MemberQ[refuted, disjunct]

(* whether a proof state has no goals left, read from its data: its property "Goals" builds each goal's display, which
   took most of a saturation's rewriting under dozens of hypotheses (2026-12-01) *)
goalsClosedQ[TypeTheoryProof[data_Association]] := data["Goals"] === {}
goalsClosedQ[_] := False

(* the first proof state without goals that the thunks give, each called only when those before it give none *)
firstClosedState[thunks_List] := Catch[
	Scan[Function[thunk, With[{state = thunk[]}, If[ MatchQ[state, _TypeTheoryProof] && goalsClosedQ[state], Throw[state, firstClosedState]]]], thunks];
	Failure["NoSaturatedProof", <||>],
	firstClosedState
]

(* an equation whose left side applies a head that finds lemmas, to rewrite with *)
rewritingEquationQ[application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], _]] := triggerHeadQ[First[applicationSpine[left]]]
rewritingEquationQ[_] := False

(* whether an instance rewrites, by its theorem's left side as written (lemmaShape) *)
rewritesQ[instance_Association] := TrueQ[Lookup[instance, "Rewrites", False]]

(* When an instance rewrites: 0 never; 1 first, the outermost first; 3 after those; 2 eagerly, after every rewrite, as
   the hypotheses' equations (saturatedFinish, simulatedRewrite). After the rest come the laws that feed on themselves,
   as the remainder of a sum and of a product, which split whatever they find: a theorem about a product or a power,
   x^q x, the one form of x^(q + 1), or (k + 1) Binomial[n + 1, k + 1], rewrites it whole before the remainder of a
   product around it splits it; and the outermost first, a theorem about Mod[f[x], m] before one about f[x] inside it.
   Eager is an instance that reduces: its left side to a smaller term with no head that finds
   lemmas, a value as Binomial[q + 1, q + 1] == 1, which Pascal's rule would otherwise expand first; to a subterm of it,
   as Mod[Mod[x, s], s] == Mod[x, s], which keeps the remainder of a sum from nesting remainders without end; and an
   arithmetic normal form (normalizationInstances) (2026-12-01). *)
rewritePriority[instance_Association] := Replace[instance["Conclusion"], {
	_ /; ! rewritesQ[instance] :> 0,
	_ /; instance["Lemma"] === None :> 2,
	application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] /; LeafCount[right] < LeafCount[left] &&
		(FreeQ[right, site_application /; triggerHeadQ[First[applicationSpine[site]]]] || ! FreeQ[left, right]) :> 2,
	_ /; TrueQ[instance["SelfFeeding"]] :> 3,
	_ :> 1
}]

(* a conclusion that arithmetic or rewriting can use: no disjunction, conjunction, negation or implication *)
atomicConclusionQ[conclusion_] := ! MatchQ[conclusion, _dependentFunctionType] && ! MatchQ[First[applicationSpine[conclusion]], constantReference[HoldComplete[Or | And | Not], _]]

(* a conclusion the saturation takes: an atomic one, or a disjunction where the target is False, the statement a
   contradiction, whose disjuncts the hypotheses may each refute, as Euclid's lemma's Mod[a, p] == 0 || Mod[b, p] == 0
   against Not[Mod[a, p] == 0] and Not[Mod[b, p] == 0] ("Contradiction" in saturatedFinish) *)
usableConclusionQ[conclusion_, target_] := atomicConclusionQ[conclusion] || MatchQ[target, constantReference[HoldComplete[False], _]] && disjunctionQ[conclusion]

disjunctionQ[conclusion_] := MatchQ[conclusion, application[application[constantReference[HoldComplete[Or], _], _], _]]

(* The instances of the environment's theorems at the terms' subterms, distinct: each <|"Lemma" -> name, "Slots" ->
   {{"Data", term} | {"Premise", k}, ...}, "Premises" -> {premise, ...}, "Conclusion" -> conclusion|> *)
lemmaInstances[environment_, terms_List] := With[
	{
		sites = triggerSites[terms],
		(* the applications of arithmetic, for the theorems that rewrite by a left side of arithmetic *)
		arithmeticSites = If[ AnyTrue[environmentLemmas[environment], Function[lemma, TrueQ[lemma["Arithmetic"]]]],
			DeleteDuplicates[Cases[terms, site_application /; arithmeticSiteQ[site] && looseBoundRange[site] == 0, {0, Infinity}]],
			{}
		]
	},
	DeleteDuplicatesBy[
		Catenate[Map[
			Function[lemma, Catenate[Map[
				Function[pattern, DeleteCases[Map[Function[site, instanceOf[lemma, coreMatch[pattern, site, lemma["Variables"], <||>]]], If[TrueQ[lemma["Arithmetic"]] && arithmeticSiteQ[pattern], arithmeticSites, sites]], None]],
				lemma["Patterns"]
			]]],
			environmentLemmas[environment]
		]],
		Function[instance, instance["Conclusion"]]
	]
]

instanceOf[_, None] := None
instanceOf[lemma_Association, binding_Association] := <|
	"Lemma" -> lemma["Name"],
	"Rewrites" -> TrueQ[Lookup[lemma, "Rewrites", False]],
	"SelfFeeding" -> TrueQ[Lookup[lemma, "SelfFeeding", False]],
	"Slots" -> Map[Replace[{{"Data", id_} :> {"Data", binding[id]}, other_ :> other}], lemma["Slots"]],
	"Premises" -> Map[Function[premise, naturalNormalized[boundTerm[premise, binding]]], lemma["Premises"]],
	"Conclusion" -> naturalNormalized[boundTerm[lemma["Conclusion"], binding]]
|>

(* the term with the binding's values for its free variables: rules with values, since a delayed rule's right side
   stays unevaluated inside the held application *)
boundTerm[term_, binding_Association] := ReplaceAll[term, KeyValueMap[Function[{id, value}, freeVariable[id] -> value], binding]]

(* first-order matching of a pattern, its variables free variables of the lemma, against a term: the binding, or None *)
coreMatch[_, _, _, None] := None
coreMatch[freeVariable[id_], term_, variables_List, binding_Association] /; MemberQ[variables, id] := Which[
	! KeyExistsQ[binding, id], Append[binding, id -> term],
	binding[id] === term, binding,
	True, None
]
(* a power by a variable matches the product a power by a successor is, b^e b, the variable bound to e + 1: the
   binomial theorem's (a + 1)^n at the (a + 1)^q (a + 1) that (a + 1)^(q + 1) is in the natural numbers' one form *)
coreMatch[
	application[application[constantReference[HoldComplete[Power], _], base_], freeVariable[exponent_]],
	application[application[constantReference[HoldComplete[Times], _], application[application[constantReference[HoldComplete[Power], _], termBase_], termExponent_]], repeated_],
	variables_,
	binding_Association
] /; MemberQ[variables, exponent] && termBase === repeated := coreMatch[
	freeVariable[exponent],
	coreNaturalPlus[termExponent, Construct[naturalLiteral, 1]],
	variables,
	coreMatch[base, termBase, variables, binding]
]
(* a sum with a number matches a number at least as large, its other summand bound to the difference: Pascal's rule's
   Binomial[n + 1, k + 1] at Binomial[n + 1, 1], k bound to 0 *)
coreMatch[
	application[application[constantReference[HoldComplete[Plus], _], pattern_], naturalLiteral[c_Integer]],
	naturalLiteral[m_Integer],
	variables_,
	binding_Association
] /; m >= c := coreMatch[pattern, Construct[naturalLiteral, m - c], variables, binding]
(* and a sum with a larger number, its other summand bound to the term plus the difference: k + 1 at x + 2, k bound to
   x + 1, so that Pascal's rule meets Binomial[n + 2, j + 2] *)
coreMatch[
	application[application[constantReference[HoldComplete[Plus], _], pattern_], naturalLiteral[c_Integer]],
	application[application[constantReference[HoldComplete[Plus], _], term_], naturalLiteral[m_Integer]],
	variables_,
	binding_Association
] /; m > c := coreMatch[pattern, coreNaturalPlus[term, Construct[naturalLiteral, m - c]], variables, binding]
coreMatch[application[f_, a_], application[g_, b_], variables_, binding_] := coreMatch[a, b, variables, coreMatch[f, g, variables, binding]]
coreMatch[pattern_, term_, _, binding_] := If[pattern === term, binding, None]

(* The heads that find a lemma: constants other than the arithmetic, the comparisons, the connectives and equality. A
   constant named by a string is one where it is a definition of the environment the saturation works in
   ($triggerEnvironment) that is no coercion and none of the integers' or rationals' arithmetic, as a definition the
   user declares; the integers' remainder, quotient, divisibility and modular power are always. *)
$arithmeticHeads = HoldComplete /@ Unevaluated[{Plus, Times, Power, Subtract, Minus, Equal, Unequal, LessEqual, Less, GreaterEqual, Greater, And, Or, Not, Implies}]
$numericStringHeads = HoldComplete /@ {
	"successor", "zero", "integerOfNatural", "integerAddition", "integerMultiplication", "integerSubtraction", "integerNegation", "integerPower",
	"integerLessEqual", "integerLess", "integerGreaterEqual", "integerGreater", "rationalOfInteger", "rationalAddition", "rationalMultiplication",
	"rationalSubtraction", "rationalDivision", "rationalNegation", "rationalPower"
}
$triggerEnvironment = None
triggerHeadQ[constantReference[name_HoldComplete, _]] := ! MemberQ[$arithmeticHeads, name] && (! StringQ[First[name]] || stringTriggerQ[name])
triggerHeadQ[_] := False

stringTriggerQ[name_HoldComplete] := MemberQ[{HoldComplete["integerMod"], HoldComplete["integerQuotient"], HoldComplete["integerDivisible"], HoldComplete["integerPowerMod"]}, name] ||
	! MemberQ[$numericStringHeads, name] && environmentDefinitionQ[$triggerEnvironment, name]

(* whether the name is a definition of the environment that is no coercion, remembered for each environment and name *)
$definitionTriggers = <||>
environmentDefinitionQ[None, _] := False
environmentDefinitionQ[environment_, name_HoldComplete] := Lookup[$definitionTriggers, Key[{environment, name}], With[
	{answer = MatchQ[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], record_Association /; record["Kind"] === "Definition" && ! TrueQ[record["Coercion"]]]},
	$definitionTriggers = Append[If[Length[$definitionTriggers] > 20000, <||>, $definitionTriggers], {environment, name} -> answer];
	answer
]]

(* The natural numbers' terms in one form, the same by computation: 0 for "zero", x + 1 for a successor, and a power by a
   successor as the product it is defined as, a^n a; the provers put targets, hypotheses and the environment's theorems
   in it, so that a goal of an induction, with zero and successors, matches the theorems, written with 0 and n + 1 *)
naturalNormalized[term_] := ReplaceRepeated[term, {
	constantReference[HoldComplete["zero"], _] :> With[{zero = Construct[naturalLiteral, 0]}, zero /; True],
	application[application[constantReference[HoldComplete[Power], _], base_], application[constantReference[HoldComplete["successor"], _], exponent_]] :>
		With[{product = coreNaturalTimes[coreNaturalPower[base, exponent], base]}, product /; True],
	application[application[constantReference[HoldComplete[Power], _], base_], application[application[constantReference[HoldComplete[Plus], _], exponent_], naturalLiteral[1]]] :>
		With[{product = coreNaturalTimes[coreNaturalPower[base, exponent], base]}, product /; True],
	application[constantReference[HoldComplete["successor"], _], argument_] :> With[{sum = coreNaturalPlus[argument, Construct[naturalLiteral, 1]]}, sum /; True],
	(* a sum of a term and numbers is the term and one number, (x + 1) + 1 as x + 2, the one form patterns meet *)
	application[application[constantReference[HoldComplete[Plus], _], application[application[constantReference[HoldComplete[Plus], _], x : Except[_naturalLiteral]], naturalLiteral[a_Integer]]], naturalLiteral[b_Integer]] :>
		With[{sum = coreNaturalPlus[x, Construct[naturalLiteral, a + b]]}, sum /; True],
	(* addition recurses on its second argument, so x + 0 is x and x + (y + c) is (x + y) + c by computation: the
	   number outside, where a power or a definition by a successor meets it, as x^(a + (k + 1)) the step of an
	   induction on k gives *)
	application[application[constantReference[HoldComplete[Plus], _], x_], naturalLiteral[0]] :> x,
	application[application[constantReference[HoldComplete[Plus], _], x_], application[application[constantReference[HoldComplete[Plus], _], y : Except[_naturalLiteral]], naturalLiteral[c_Integer]]] :>
		With[{sum = coreNaturalPlus[coreNaturalPlus[x, y], Construct[naturalLiteral, c]]}, sum /; True],
	(* a sum or a product of numbers is the number it computes to, 0 + 1 as 1 *)
	application[application[constantReference[HoldComplete[Plus], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{sum = Construct[naturalLiteral, a + b]}, sum /; True],
	application[application[constantReference[HoldComplete[Times], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{product = Construct[naturalLiteral, a b]}, product /; True]
}]

(* The environment's theorems that a goal can find: each <|"Name", "Variables", "Slots", "Premises", "Conclusion",
   "Patterns"|>, its data binders free variables and its premises the propositions it assumes, its patterns the
   applications of trigger heads in its conclusion that hold all its variables, which find it forward, and none for
   a theorem found only backward, as "remainderUnique"; computed once for each environment, whose stores never change,
   and none for an environment of more than 5000 constants; the cache holds the last 16 *)
$environmentLemmas = <||>
environmentLemmas[environment_] := Join[
	Lookup[$environmentLemmas, Key[environment], With[{lemmas = lemmasOf[environment]},
		$environmentLemmas = Append[Take[$environmentLemmas, -Min[15, Length[$environmentLemmas]]], environment -> lemmas];
		lemmas
	]],
	(* and the hypotheses of the statement being saturated that are theorems themselves, an implication or a universal
	   statement, as an induction hypothesis Implies[m < p, Mod[s[m], p] == 1] *)
	$localLemmas
]
$localLemmas = {}

(* The hypotheses that are implications or universal statements, as theorems named by their free variables; none where
   $saturationLocalLemmas is False, as in the provers' early saturation, where an assumption's laws, commutativity and
   associativity of an operation, made instances whose rewriting took longer than the assumption's check has *)
$saturationLocalLemmas = True
localLemmas[_, _, _, _] /; ! TrueQ[$saturationLocalLemmas] := {}
localLemmas[environment_, context_, hypothesisIds_List, premises_List] := DeleteCases[
	MapThread[
		Function[{id, premise}, If[ MatchQ[weakHeadNormalForm[environment, context, premise], _dependentFunctionType],
			Quiet[catchKernelFailure[lemmaShape[environment, freeVariable[id], premise, context, True]]],
			None
		]],
		{hypothesisIds, premises}
	],
	None | _Failure
]
lemmasOf[environment_] := If[ environmentCount[environment] > 5000,
	{},
	Block[{$triggerEnvironment = environment}, DeleteCases[
		Map[
			Function[name, Replace[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], {
				record_Association /; record["Kind"] === "Theorem" && record["UniverseParameters"] === {} :> lemmaShape[environment, name, record["Type"]],
				(* an axiom that is a proposition, a hypothesis the environment assumes *)
				record_Association /; record["Kind"] === "Axiom" && record["UniverseParameters"] === {} && TrueQ[Quiet[propositionQ[environment, <||>, record["Type"]]]] :>
					lemmaShape[environment, name, record["Type"]],
				_ -> None
			}]],
			environmentNames[environment]
		],
		None
	]]
]

(* A theorem's shape, remembered by its name and statement across environments: an environment built on another, as
   each candidate of an assumption is, has the other's theorems, and their shapes took longer to compute again than an
   assumption's check has (2026-12-01) *)
$lemmaShapes = <||>
lemmaShape[environment_, name_, type_] := Lookup[$lemmaShapes, Key[{name, type}], With[{shape = lemmaShape[environment, name, type, <||>, False]},
	$lemmaShapes = Append[If[Length[$lemmaShapes] > 50000, <||>, $lemmaShapes], {name, type} -> shape];
	shape
]]

(* the shape of a theorem in a context, as a hypothesis of the goal, Implies[m < p, Mod[s[m], p] == 1] of an induction,
   whose name is the hypothesis's free variable; a hypothesis may have no variables of its own *)
lemmaShape[environment_, name_, type_, context_Association, local_] := Module[{telescope},
	telescope = Replace[lemmaTelescope[environment, context, type, {}, {}, {}], shape_Association :> Join[shape, <|
		"Premises" -> Map[naturalNormalized, shape["Premises"]],
		"Conclusion" -> naturalNormalized[shape["Conclusion"]]
	|>]];
	If[ telescope === None,
		None,
		With[{variables = Cases[telescope["Slots"], {"Data", id_} :> id]},
			With[{patterns = Replace[telescope["Conclusion"], {
				(* an equation whose left side applies a lemma's head and holds every variable is found by its left side
				   alone, the way it rewrites: Pascal's rule by Binomial[n + 1, k + 1], not by Binomial[n, k + 1], which
				   would find an instance a level up at each *)
				application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], _] /;
					triggerHeadQ[First[applicationSpine[left]]] && SubsetQ[DeleteDuplicates[Cases[left, freeVariable[id_] :> id, {0, Infinity}]], variables] :> {left},
				(* and an equation of arithmetic of a theorem beyond the integers' library, its left side holding every
				   variable and a number, as (a + 1)^n == s[n, a] or 0^n == 0: a rewrite of its own, where
				   the library's laws of arithmetic, a + b == b + a among them, would rewrite everything *)
				(* and by its applications of a lemma's head that hold every variable, as Binomial[n + 1, k + 1] of
				   (k + 1) Binomial[n + 1, k + 1] == (n + 1) Binomial[n, k], found at Binomial[n + 1, j + 1] where no
				   product shows it, an equation for the cofactor search ("PolynomialReduce") to combine *)
				application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] /;
					arithmeticRewriteQ[name, left, right, variables] :> Prepend[
						Select[
							DeleteDuplicates[Cases[left, site_application /; triggerHeadQ[First[applicationSpine[site]]], {1, Infinity}]],
							Function[pattern, SubsetQ[DeleteDuplicates[Cases[pattern, freeVariable[id_] :> id, {0, Infinity}]], variables]]
						],
						left
					],
				conclusion_ :> Select[
					DeleteDuplicates[Cases[conclusion, site_application /; triggerHeadQ[First[applicationSpine[site]]], {0, Infinity}]],
					Function[pattern, SubsetQ[DeleteDuplicates[Cases[pattern, freeVariable[id_] :> id, {0, Infinity}]], variables]]
				]
			}]},
				If[ variables === {} && ! TrueQ[local],
					None,
					<|
						"Name" -> name, "Variables" -> variables, "Slots" -> telescope["Slots"], "Premises" -> telescope["Premises"], "Conclusion" -> telescope["Conclusion"], "Patterns" -> patterns,
						(* an instance rewrites where its theorem's left side as written applies a lemma's head or is one of
						   arithmetic that rewrites; "divisionIdentity", whose left side is its variable n, never does, though
						   an instance's left side is Mod[a, s] where n is *)
						(* a permutation of its variables with no premise, as commutativity op[x, y] == op[y, x], never: its
						   instances at op[a, b] and op[b, a] would turn a term back and forth; one with a premise, as
						   Mod[x, m] == Mod[y, m] where m divides x - y, rewrites the one way its premise holds *)
						"Rewrites" -> MatchQ[telescope["Conclusion"], application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] /;
							(triggerHeadQ[First[applicationSpine[left]]] || arithmeticRewriteQ[name, left, right, variables]) &&
								! (telescope["Premises"] === {} && permutativeQ[left, right, variables])],
						(* found at the applications of arithmetic rather than of lemmas' heads *)
						"Arithmetic" -> MatchQ[telescope["Conclusion"], application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] /;
							! triggerHeadQ[First[applicationSpine[left]]] && arithmeticRewriteQ[name, left, right, variables]],
						(* a rule whose right side holds an instance of its left side, as "remainderAddition"'s
						   Mod[Mod[a, s] + Mod[b, s], s] of Mod[a + b, s], rewrites without end where its instances are
						   taken again at what it gives: the rewriting closure leaves it out *)
						"SelfFeeding" -> Replace[telescope["Conclusion"], {
							application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] :>
								! FreeQ[right, site_application /; coreMatch[left, site, variables, <||>] =!= None],
							_ -> False
						}]
					|>
				]
			]
		]
	]
]

(* Whether a left side of arithmetic rewrites: an application of arithmetic holding every variable and a number, of a
   theorem beyond the integers' library, or of one of the library's laws that makes a term smaller, as 0 x == 0 and
   1 x == x; the library's laws that do not, a + b == b + a and the successor's, never do *)
(* An equation of the integers' or the rationals' arithmetic, named by strings, rewrites too where it makes the term
   smaller and permutes nothing, as the rationals' (y + z) - (x + z) == y - x: their operations are no heads that find
   lemmas, so that their laws of a ring do not rewrite everything, and such a law was found nowhere (2026-12-01). *)
arithmeticRewriteQ[name_, left_, right_, variables_List] := ! baseTheoremQ[name] && SubsetQ[DeleteDuplicates[Cases[left, freeVariable[id_] :> id, {0, Infinity}]], variables] && Or[
	MatchQ[First[applicationSpine[left]], constantReference[head_, _] /; MemberQ[$arithmeticHeads, head]] && ! FreeQ[left, _naturalLiteral],
	MatchQ[First[applicationSpine[left]], constantReference[head_, _] /; numericOperationHeadQ[head]] && ! permutativeQ[left, right, variables] && Or[
		LeafCount[right] < LeafCount[left],
		(* or an equation that computes an operation at a natural number it recurses on, as the rationals' x^0 == 1
		   and x^(n + 1) == x^n x *)
		MemberQ[Rest[Last[applicationSpine[left]]], naturalLiteral[0] | application[application[constantReference[HoldComplete[Plus], _], _freeVariable], naturalLiteral[1]]]
	]
]

(* an operation of the integers or the rationals named by a string, as "rationalSubtraction" *)
numericOperationHeadQ[head_HoldComplete] := MemberQ[$numericStringHeads, head] && ! StringContainsQ[First[head], "Less" | "Greater"]
numericOperationHeadQ[_] := False

(* whether the right side is the left side with its variables permuted, as op[y, x] of op[x, y] *)
permutativeQ[left_, right_, variables_List] := Replace[coreMatch[left, right, variables, <||>], {
	binding_Association :> AllTrue[Values[binding], MatchQ[freeVariable[id_] /; MemberQ[variables, id]]],
	_ -> False
}]

(* The prelude's theorems, whose laws of arithmetic every environment has. The prelude is built already wherever a
   saturation runs; the integers' library would be built here otherwise, in seconds, inside the short time limits of
   an assumption's check, which aborted the building each time before it was remembered (2026-12-01). The integers'
   own laws are about "integerAddition" and the rest, no arithmetic of natural numbers. *)
baseTheoremQ[name_HoldComplete] := KeyExistsQ[$baseTheoremNames, name]
baseTheoremQ[_] := False
$baseTheoremNames := $baseTheoremNames = AssociationThread[environmentNames[TypeTheoryEnvironment["Prelude"]], True]

(* a theorem's telescope: its data binders as free variables, its nondependent premises, and its conclusion as written,
   Divisible[x - y, m] and not the remainder it unfolds to; None where a premise is depended on *)
lemmaTelescope[environment_, context_, type_, slots_, premises_, _] := Replace[weakHeadNormalForm[environment, context, type], {
	dependentFunctionType[binderName_, domain_, codomain_, binder_] /; TrueQ[Quiet[propositionQ[environment, context, domain]]] :> If[ looseBoundRange[codomain] == 0,
		lemmaTelescope[environment, context, codomain, Append[slots, {"Premise", Length[premises] + 1}], Append[premises, domain], {}],
		None
	],
	dependentFunctionType[binderName_, domain_, codomain_, binder_] :> With[{id = freshFreeVariable[]},
		lemmaTelescope[environment, extendContext[context, id, binderName, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]], Append[slots, {"Data", id}], premises, {}]
	],
	_ :> <|"Slots" -> slots, "Premises" -> premises, "Conclusion" -> type|>
}]


(* Refute a negated Boolean universal Not[ForAll[{b1 : Booleans, ...}, body]] directly inside enhancedProveCore *)
tryNegatedBooleanUniversalProof[environment_, coreStmt_, uParams_List] := Replace[weakHeadNormalForm[environment, <||>, coreStmt], {
	dependentFunctionType[_, universal_, constantReference[HoldComplete[False], _], _] :>
		tryBooleanCounterexample[environment, universal, coreStmt, uParams],
	_ :> Failure["NotNegatedUniversal", <||>]
}]

(* Introduce all leading binders of a proof state *)
introduceAll[TypeTheoryProof[data_Association]] := If[ data["Goals"] === {},
	TypeTheoryProof[data],
	proofState[introducedHypotheses[data, First[data["Goals"]], 0]]
]


(* Strategy 2: Depth-first case-split of all Boolean variables in each goal, closing leaves with Reflexivity/Decide/Automatic *)
tryBooleanProof[state_TypeTheoryProof] := Module[{introduced, data, goal, current, boolIds},
	introduced = introduceAll[state];
	data = First[introduced];
	If[ data["Goals"] === {},
		introduced,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		boolIds = Select[Keys[current["Context"]], Function[id,
			weakHeadNormalForm[data["Environment"], current["Context"], current["Context"][id]["Type"]] === coreBooleans[]
		]];
		If[ boolIds === {} || Length[boolIds] > 3,
			Failure["NoBooleanVariables", <||>],
			splitAndCloseBooleansDF[introduced, 32]
		]
	]
]

splitAndCloseBooleansDF[proof_TypeTheoryProof, 0] := Failure["BooleanSplitLimit", <||>]
splitAndCloseBooleansDF[proof_TypeTheoryProof, fuel_Integer] := If[ goalsClosedQ[proof],
	proof,
	Module[{d = First[proof], g, ctx, boolId, next},
		g = First[d["Goals"]];
		ctx = currentGoal[d, g]["Context"];
		boolId = SelectFirst[Keys[ctx], Function[id, weakHeadNormalForm[d["Environment"], ctx, ctx[id]["Type"]] === coreBooleans[]], None];
		If[ boolId =!= None,
			With[{nm = ctx[boolId]["Name"]},
				next = Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][proof]]];
				If[FailureQ[next], next, splitAndCloseBooleansDF[next, fuel - 1]]
			],
			next = Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][proof]];
			If[ FailureQ[next],
				next = Quiet @ catchKernelFailure[TypeTheoryTactic["Decide"][proof]]
			];
			If[ FailureQ[next],
				next = Quiet @ catchKernelFailure[decideByParts[proof]]
			];
			If[ FailureQ[next],
				next = Quiet @ catchKernelFailure[closeGoalBasic[proof]]
			];
			If[FailureQ[next], next, splitAndCloseBooleansDF[next, fuel - 1]]
		]
	]
]


(* The first goal decided by its parts, where an implication has no Decidable instance: its premises introduced, a
   closed one that "Decide" refutes closes the goal by "falseElimination", as the not[true] == true of a Boolean case;
   else the conclusion decided. A proof state, or a Failure. *)
decideByParts[proof_TypeTheoryProof] := With[{introduced = introduceAll[proof]},
	With[{data = First[introduced]},
		If[ data["Goals"] === {},
			introduced,
			With[{current = currentGoal[data, First[data["Goals"]]]},
				Replace[
					FirstCase[
						Normal[current["Context"]],
						(id_ -> entry_) /; FreeQ[entry["Type"], _freeVariable] && TrueQ[Quiet[propositionQ[data["Environment"], current["Context"], entry["Type"]]]] :>
							With[{refutation = proveFromCore[data["Environment"], coreNegation[data["Environment"], entry["Type"]], data["UniverseParameters"], {TypeTheoryTactic["Decide"]}]},
								{id, refutation} /; ! FailureQ[refutation]
							],
						None
					],
					{
						{id_, refutation_} :> proofState @ solveGoal[data, First[data["Goals"]], makeApplication[coreConstant[HoldComplete["falseElimination"]], {
							current["Type"],
							makeApplication[completedProofTerm[refutation], {freeVariable[id]}]
						}], {}],
						None :> TypeTheoryTactic["Decide"][introduced]
					}
				]
			]
		]
	]
]

(* Strategy 3: Introduce all variables/hypotheses and run specialized single-goal tactics *)
trySpecializedSingleGoal[state_TypeTheoryProof] := Module[{introduced},
	introduced = introduceAll[state];
	If[ FailureQ[introduced] || goalsClosedQ[introduced],
		introduced,
		closeAllGoalsWith[introduced, closeGoalBasic]
	]
]


(* Helper: unpack conjunction hypotheses And[A, B] in context into separate hypotheses *)
unpackConjunctionHypotheses[proof_TypeTheoryProof] := Module[{data, goal, current, env, andEntry, id, lhs, rhs, name1, name2, p1, p2, p3},
	data = First[proof];
	If[ data["Goals"] === {},
		proof,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		andEntry = SelectFirst[
			Keys[current["Context"]],
			Function[k, MatchQ[weakHeadNormalForm[env, current["Context"], current["Context"][k]["Type"]], application[application[constantReference[HoldComplete[And], _], _], _]]],
			None
		];
		If[ andEntry === None || ! constantDeclaredQ[env, HoldComplete["andEliminationLeft"]],
			proof,

			With[{andType = weakHeadNormalForm[env, current["Context"], current["Context"][andEntry]["Type"]]},
				{leftType = Last[First[andType]], rightType = Last[andType]},
				(* Avoid infinite unpacking if both conjuncts already exist in context *)
				With[{existingTypes = Lookup[Values[current["Context"]], "Type"]},
					If[ MemberQ[existingTypes, leftType] && MemberQ[existingTypes, rightType],
						proof,

						With[{id1 = freshFreeVariable[], id2 = freshFreeVariable[], newGoal = freshMetavariableId[], hTerm = freeVariable[andEntry]},
							{
								pLeft = makeApplication[coreConstant[HoldComplete["andEliminationLeft"]], {leftType, rightType, hTerm}],
								pRight = makeApplication[coreConstant[HoldComplete["andEliminationRight"]], {leftType, rightType, hTerm}]
							},
							{
								ctx1 = extendContext[current["Context"], id1, makeHeldName["hLeft", id1], leftType, "Explicit"]
							},
							{
								ctx2 = extendContext[ctx1, id2, makeHeldName["hRight", id2], rightType, "Explicit"]
							},
							{
								solved = solveGoal[
									data,
									goal,
									makeApplication[pendingAbstraction[ctx2, {id1, id2}, metavariable[newGoal]], {pLeft, pRight}],
									{newGoal -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
								]
							},
							unpackConjunctionHypotheses[proofState[solved]]
						]
					]
				]
			]
		]
	]
]


(* Specialized tactic A: Unpack conjunction hypotheses, then run Automatic / FindEquationalProof / LinearArithmetic *)
proveEquationalWithConjunctionsInState[proof_TypeTheoryProof] := Module[{unpacked, attempt},
	unpacked = Quiet @ catchKernelFailure[unpackConjunctionHypotheses[proof]];
	If[ FailureQ[unpacked] || unpacked === proof,
		Failure["NoConjunctions", <||>],

		attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][unpacked]];
		If[ ! FailureQ[attempt] && goalsClosedQ[attempt],
			attempt,
			Failure["NotClosedAfterUnpack", <||>]
		]
	]
]


(* Specialized tactic B: Natural number Subtract[a, b] elimination using b <= a *)
proveNaturalSubtractionInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, subTerms, subTerm, aTerm, bTerm, leHypId, kId, eqId, newGoalId, leType, existsType, eqType, witnessProof, subProof},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	If[ ! AllTrue[HoldComplete /@ {Subtract, LessEqual, Exists, "additionSubtractionCancellation", "additionCommutativity", "existsIntroduction"}, Function[c, constantDeclaredQ[env, c]]],
		Failure["Unavailable", <||>],

		subTerms = Cases[current["Type"], application[application[constantReference[HoldComplete[Subtract], _], a_], b_] :> {a, b}, {0, Infinity}];
		If[ subTerms === {},
			Failure["NoSubtraction", <||>],

			{aTerm, bTerm} = First[subTerms];
			leType = coreNaturalLessEqual[bTerm, aTerm];
			leHypId = SelectFirst[Keys[current["Context"]], Function[id, withKernelCaches[definitionallyEqualQ[env, current["Context"], current["Context"][id]["Type"], leType]]], None];
			If[ leHypId === None,
				Failure["NoOrderHypothesis", <||>],

				(* Build proof of Exists[{Typed[k, NonNegativeIntegers]}, a == k + b] from h : b <= a by LessEqual recursor *)
				witnessProof = buildLessEqualAdditionWitness[env, current["Context"], bTerm, aTerm, freeVariable[leHypId]];
				If[ FailureQ[witnessProof],
					witnessProof,

					kId = freshFreeVariable[];
					eqId = freshFreeVariable[];
					newGoalId = freshMetavariableId[];
					With[
						{
							kName = makeHeldName["kSub", kId],
							eqName = makeHeldName["hSubEq", eqId]
						},
						{
							eqBody = coreEquality[coreNaturals[], aTerm, coreNaturalPlus[freeVariable[kId], bTerm], {1}],
							ctx1 = extendContext[current["Context"], kId, kName, coreNaturals[], "Explicit"]
						},
						{
							ctx2 = extendContext[ctx1, eqId, eqName, eqBody, "Explicit"],
							existsPred = makeLambda[ctx1, {kId}, eqBody],
							motive = Construct[lambdaAbstraction, HoldComplete["w"], coreExists[coreNaturals[], kName, abstractFreeVariable[eqBody, kId]], liftBoundVariables[current["Type"], 1, 0], "Explicit"]
						},
						{
							minor = pendingAbstraction[ctx2, {kId, eqId}, metavariable[newGoalId]]
						},
						{
							elimTerm = makeApplication[
								coreConstant[recursorName[HoldComplete[Exists]], {1}],
								{coreNaturals[], existsPred, motive, minor, witnessProof}
							]
						},
						{
							stepState = proofState @ solveGoal[
								data,
								goal,
								elimTerm,
								{newGoalId -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
							]
						},
						(* Rewrite a -> k + b, then Subtract[k + b, b] -> k; stop as soon as Goals === {}! *)
						subProof = Quiet @ catchKernelFailure[
							With[{s1 = Replace[eqName, HoldComplete[sym_] :> TypeTheoryTactic["Rewrite", sym][stepState]]},
								If[ FailureQ[s1] || s1["Goals"] === {},
									s1,
									With[{s2 = TypeTheoryTactic["Rewrite", "additionSubtractionCancellation"][s1]},
										If[ FailureQ[s2] || s2["Goals"] === {},
											s2,
											TypeTheoryTactic[Automatic][s2]
										]
									]
								]
							]
						];
						If[ ! FailureQ[subProof] && goalsClosedQ[subProof],
							subProof,
							Failure["SubtractionEliminationFailed", <||>]
						]
					]
				]
			]
		]
	]
]

(* Prove Exists[{Typed[k, NonNegativeIntegers]}, a == k + b] from leProof : b <= a using InductiveRecursor[LessEqual] *)
buildLessEqualAdditionWitness[env_, context_, bTerm_, aTerm_, leProof_] := Module[
	{nId, kId, wId, hId, pId, motive, baseCase, stepCase, recTerm, existsType},
	nId = freshFreeVariable[];
	kId = freshFreeVariable[];
	wId = freshFreeVariable[];
	hId = freshFreeVariable[];
	pId = freshFreeVariable[];
	With[{eqFn = Function[{rhs, kVar}, coreEquality[coreNaturals[], rhs, coreNaturalPlus[kVar, bTerm], {1}]]},
		existsType = Function[rhs,
			With[{tmpId = freshFreeVariable[]},
				With[{tmpCtx = extendContext[context, tmpId, HoldComplete["k"], coreNaturals[], "Explicit"]},
					coreExists[coreNaturals[], HoldComplete["k"], abstractFreeVariable[eqFn[rhs, freeVariable[tmpId]], tmpId], {1}]
				]
			]
		];
		(* Base case: Exists[k, b == k + b], witness 0, proof 0 + b == b by equalitySymmetry[additionZeroLeft[b]] *)
		If[ ! constantDeclaredQ[env, HoldComplete["additionZeroLeft"]] || ! constantDeclaredQ[env, HoldComplete["additionSuccessorLeft"]],
			Failure["MissingPreludeLemmas", <||>],

			With[
				{
					ctxN = extendContext[context, nId, HoldComplete["n"], coreNaturals[], "Explicit"],
					ctxK = extendContext[context, kId, HoldComplete["k"], coreNaturals[], "Explicit"]
				},
				{
					motiveBody = existsType[freeVariable[nId]],
					basePred = makeLambda[ctxK, {kId}, eqFn[bTerm, freeVariable[kId]]],
					baseEqProof = makeApplication[
						coreConstant[HoldComplete["equalitySymmetry"], {1}],
						{coreNaturals[], coreNaturalPlus[naturalLiteral[0], bTerm], bTerm, makeApplication[coreConstant[HoldComplete["additionZeroLeft"]], {bTerm}]}
					]
				},
				{
					baseCase = makeApplication[
						coreConstant[HoldComplete["existsIntroduction"], {1}],
						{coreNaturals[], basePred, naturalLiteral[0], baseEqProof}
					],
					ctxM = extendContext[context, nId, HoldComplete["m"], coreNaturals[], "Explicit"]
				},
				{
					ctxML = extendContext[ctxM, hId, HoldComplete["hle"], coreNaturalLessEqual[bTerm, freeVariable[nId]], "Explicit"]
				},
				{
					ctxMIH = extendContext[ctxML, pId, HoldComplete["ih"], existsType[freeVariable[nId]], "Explicit"]
				},
				{
					ctxStepK = extendContext[ctxMIH, wId, HoldComplete["w"], coreNaturals[], "Explicit"]
				},
				{
					succN = Construct[application, coreConstant[HoldComplete["successor"]], freeVariable[nId]],
					succW = Construct[application, coreConstant[HoldComplete["successor"]], freeVariable[wId]]
				},
				{
					ctxStepEq = extendContext[ctxStepK, kId, HoldComplete["heq"], eqFn[freeVariable[nId], freeVariable[wId]], "Explicit"],
					succPred = makeLambda[ctxStepK, {wId}, eqFn[succN, freeVariable[wId]]],
					innerPred = makeLambda[ctxStepK, {wId}, eqFn[freeVariable[nId], freeVariable[wId]]]
				},
				{
					(* m + 1 == (w + b) + 1 == (w + 1) + b *)
					congStep = makeApplication[
						coreConstant[HoldComplete["equalityCongruence"], {1, 1}],
						{coreNaturals[], coreNaturals[], freeVariable[nId], coreNaturalPlus[freeVariable[wId], bTerm], coreConstant[HoldComplete["successor"]], freeVariable[kId]}
					],
					succLeftSym = makeApplication[
						coreConstant[HoldComplete["equalitySymmetry"], {1}],
						{
							coreNaturals[],
							coreNaturalPlus[succW, bTerm],
							Construct[application, coreConstant[HoldComplete["successor"]], coreNaturalPlus[freeVariable[wId], bTerm]],
							makeApplication[coreConstant[HoldComplete["additionSuccessorLeft"]], {freeVariable[wId], bTerm}]
						}
					]
				},
				{
					stepEqProof = makeApplication[
						coreConstant[HoldComplete["equalityTransitivity"], {1}],
						{
							coreNaturals[],
							succN,
							Construct[application, coreConstant[HoldComplete["successor"]], coreNaturalPlus[freeVariable[wId], bTerm]],
							coreNaturalPlus[succW, bTerm],
							congStep,
							succLeftSym
						}
					]
				},
				{
					stepWitness = makeApplication[
						coreConstant[HoldComplete["existsIntroduction"], {1}],
						{coreNaturals[], succPred, succW, stepEqProof}
					],
					existsMotive = Construct[lambdaAbstraction, HoldComplete["ex"], existsType[freeVariable[nId]], liftBoundVariables[existsType[succN], 1, 0], "Explicit"]
				},
				{
					stepBody = makeApplication[
						coreConstant[recursorName[HoldComplete[Exists]], {1}],
						{coreNaturals[], innerPred, existsMotive, makeLambda[ctxStepEq, {wId, kId}, stepWitness], freeVariable[pId]}
					]
				},
				{
					motiveFinal = makeLambda[ctxML, {nId, hId}, existsType[freeVariable[nId]]],
					stepFinal = makeLambda[ctxMIH, {nId, hId, pId}, stepBody]
				},
				recTerm = makeApplication[
					coreConstant[recursorName[HoldComplete[LessEqual]], {}],
					{bTerm, motiveFinal, baseCase, stepFinal, aTerm, leProof}
				];
				recTerm
			]
		]
	]
]


(* Specialized tactic C: Multiplication cancellation over NonNegativeIntegers (c != 0 or 1 <= c and a * c == b * c |- a == b) *)
proveMultiplicationCancellationInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, eqType, aTerm, bTerm, mulHyp, cVarId, cName, splitState, closed},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	If[ ! constantDeclaredQ[env, HoldComplete["multiplicationCancellation"]],
		Failure["Unavailable", <||>],

		eqType = weakHeadNormalForm[env, current["Context"], current["Type"]];
		If[ ! MatchQ[eqType, application[application[application[constantReference[HoldComplete[Equal], _], type_], _], _] /; naturalNumberTypeQ[env, current["Context"], type]],
			Failure["NotNaturalEquation", <||>],

			{aTerm, bTerm} = {Last[First[eqType]], Last[eqType]};
			(* Find an equation hypothesis of the form a * c == b * c or c * a == c * b *)
			mulHyp = SelectFirst[
				Keys[current["Context"]],
				Function[id, MatchQ[
					weakHeadNormalForm[env, current["Context"], current["Context"][id]["Type"]],
					application[application[application[constantReference[HoldComplete[Equal], _], type_],
						application[application[constantReference[HoldComplete[Times], _], _], _]],
						application[application[constantReference[HoldComplete[Times], _], _], _]] /; naturalNumberTypeQ[env, current["Context"], type]
				]],
				None
			];
			If[ mulHyp === None,
				Failure["NoProductEquation", <||>],

				With[{hType = weakHeadNormalForm[env, current["Context"], current["Context"][mulHyp]["Type"]]},
					{lhs = Last[First[hType]], rhs = Last[hType]},
					{l1 = Last[First[lhs]], l2 = Last[lhs], r1 = Last[First[rhs]], r2 = Last[rhs]},
					cVarId = Which[
						l2 === r2 && MatchQ[l2, freeVariable[_]], First[l2],
						l1 === r1 && MatchQ[l1, freeVariable[_]], First[l1],
						True, None
					];
					If[ cVarId === None || ! KeyExistsQ[current["Context"], cVarId],
						Failure["NoCommonFactorVariable", <||>],

						cName = current["Context"][cVarId]["Name"];
						splitState = Quiet @ catchKernelFailure[Replace[cName, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][proof]]];
						If[ FailureQ[splitState],
							splitState,

							closed = closeAllGoalsWith[splitState, Function[cur,
								With[{auto = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][cur]]},
									If[ ! FailureQ[auto],
										auto,
										With[{intro = introduceAll[cur]},
											With[{contra = Quiet @ catchKernelFailure[closeContradictoryDisequalityInState[intro]]},
												If[ ! FailureQ[contra],
													contra,
													applyMultiplicationCancellationStep[intro]
												]
											]
										]
									]
								]
							]];
							If[! FailureQ[closed] && goalsClosedQ[closed], closed, Failure["CancellationFailed", <||>]]
						]
					]
				]
			]
		]
	]
]

applyMultiplicationCancellationStep[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, eqType, aTerm, bTerm, mulHypId, kTerm, prodEq, commProof},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	eqType = weakHeadNormalForm[env, current["Context"], current["Type"]];
	If[ ! MatchQ[eqType, application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]],
		Failure["NotEquation", <||>],

		{aTerm, bTerm} = {Last[First[eqType]], Last[eqType]};
		mulHypId = SelectFirst[
			Keys[current["Context"]],
			Function[id, MatchQ[
				weakHeadNormalForm[env, current["Context"], current["Context"][id]["Type"]],
				application[application[application[constantReference[HoldComplete[Equal], _], _],
					application[application[constantReference[HoldComplete[Times], _], _], _]],
					application[application[constantReference[HoldComplete[Times], _], _], _]]
			]],
			None
		];
		If[ mulHypId === None,
			Failure["NoMulHyp", <||>],

			With[{hType = weakHeadNormalForm[env, current["Context"], current["Context"][mulHypId]["Type"]]},
				{lhs = Last[First[hType]], rhs = Last[hType]},
				{l1 = Last[First[lhs]], l2 = Last[lhs], r1 = Last[First[rhs]], r2 = Last[rhs]},
				kTerm = Replace[{l1, l2, r1, r2}, {
					{a_, application[constantReference[HoldComplete["successor"], _], k_], b_, application[constantReference[HoldComplete["successor"], _], k_]} :> k,
					{application[constantReference[HoldComplete["successor"], _], k_], a_, application[constantReference[HoldComplete["successor"], _], k_], b_} :> k,
					_ :> None
				}];
				If[ kTerm === None,
					Failure["NotSuccessorFactor", <||>],

					(* Build proof of (k + 1) * a == (k + 1) * b via PolynomialReduce / Ring from mulHypId *)
					prodEq = coreEquality[
						coreNaturals[],
						coreNaturalTimes[Construct[application, coreConstant[HoldComplete["successor"]], kTerm], aTerm],
						coreNaturalTimes[Construct[application, coreConstant[HoldComplete["successor"]], kTerm], bTerm],
						{1}
					];
					With[{eqGoalId = freshMetavariableId[]},
						{
							stepState = proofState @ solveGoal[
								data,
								goal,
								makeApplication[coreConstant[HoldComplete["multiplicationCancellation"]], {kTerm, aTerm, bTerm, metavariable[eqGoalId]}],
								{eqGoalId -> <|"Context" -> current["Context"], "Type" -> prodEq, "Case" -> None|>}
							]
						},
						Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][stepState]]
					]
				]
			]
		]
	]
]


(* Specialized tactic D: Kernel-checked linear arithmetic over Integers (in TypeTheoryEnvironment["Integers"]) *)
proveIntegerLinearInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, goalType, goalSides, isStrict, ineqHyps},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	If[ ! constantDeclaredQ[env, HoldComplete["integerLessEqual"]] || ! constantDeclaredQ[env, HoldComplete["integerAddition"]],
		Failure["IntegersUnavailable", <||>],

		goalType = current["Type"];
		goalSides = extractIntegerOrderGoal[env, current["Context"], goalType];
		If[ goalSides === None,
			Failure["NotIntegerInequality", <||>],

			(* Unpack every integerLessEqual / integerLess hypothesis via Exists elimination, then prove goal *)
			unpackIntegerInequalitiesAndSolve[proof, goalSides]
		]
	]
]

extractIntegerOrderGoal[env_, context_, type_] := Replace[type, {
	application[application[constantReference[HoldComplete["integerLessEqual"], _], a_], b_] :> {a, b, False},
	application[application[constantReference[HoldComplete["integerLess"], _], a_], b_] :> {coreIntegerAddition[a, coreIntegerLiteral[1]], b, True},
	application[application[constantReference[HoldComplete["integerGreaterEqual"], _], a_], b_] :> {b, a, False},
	application[application[constantReference[HoldComplete["integerGreater"], _], a_], b_] :> {coreIntegerAddition[b, coreIntegerLiteral[1]], a, True},
	constantReference[HoldComplete[False], _] :> "Contradiction",
	_ :> None
}]

unpackIntegerInequalitiesAndSolve[proof_TypeTheoryProof, goalInfo_] := Module[
	{data, goal, current, env, intIneqIds, unpackedState, slackIds},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	intIneqIds = Select[Keys[current["Context"]], Function[id,
		MatchQ[extractIntegerOrderGoal[env, current["Context"], current["Context"][id]["Type"]], {_, _, _}]
	]];
	(* Unpack each integer inequality hypothesis into (k_i : NonNegativeIntegers, eq_i : b == a + k_i) *)
	{unpackedState, slackIds} = Fold[
		Function[{acc, id},
			With[{st = First[acc], slacks = Last[acc]},
				If[ FailureQ[st],
					acc,
					unpackOneIntegerIneq[st, id, slacks]
				]
			]
		],
		{proof, {}},
		intIneqIds
	];
	If[ FailureQ[unpackedState],
		unpackedState,
		solveUnpackedIntegerLinearGoal[unpackedState, slackIds, goalInfo]
	]
]

unpackOneIntegerIneq[proof_TypeTheoryProof, hypId_Integer, slacks_List] := Module[
	{data, goal, current, env, sides, aTerm, bTerm, kId, eqId, newGoalId, eqBody, ctx1, ctx2, existsPred, existsType, motive, minor, elimTerm},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	sides = extractIntegerOrderGoal[env, current["Context"], current["Context"][hypId]["Type"]];
	If[ ! MatchQ[sides, {_, _, _}],
		{proof, slacks},

		{aTerm, bTerm} = Take[sides, 2];
		kId = freshFreeVariable[];
		eqId = freshFreeVariable[];
		newGoalId = freshMetavariableId[];
		ctx1 = extendContext[current["Context"], kId, makeHeldName["kInt", kId], coreNaturals[], "Explicit"];
		eqBody = coreEquality[coreIntegers[], bTerm, coreIntegerAddition[aTerm, coreIntegerOfNatural[freeVariable[kId]]], {1}];
		ctx2 = extendContext[ctx1, eqId, makeHeldName["hIntEq", eqId], eqBody, "Explicit"];
		existsPred = makeLambda[ctx1, {kId}, eqBody];
		existsType = makeApplication[coreConstant[HoldComplete[Exists], {1}], {coreNaturals[], existsPred}];
		motive = Construct[lambdaAbstraction, HoldComplete["w"], existsType, liftBoundVariables[current["Type"], 1, 0], "Explicit"];
		minor = pendingAbstraction[ctx2, {kId, eqId}, metavariable[newGoalId]];
		elimTerm = makeApplication[
			coreConstant[recursorName[HoldComplete[Exists]], {1}],
			{coreNaturals[], existsPred, motive, minor, freeVariable[hypId]}
		];
		{
			proofState @ solveGoal[
				data,
				goal,
				elimTerm,
				{newGoalId -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
			],
			Append[slacks, {kId, eqId, aTerm, bTerm}]
		}
	]
]

solveUnpackedIntegerLinearGoal[proof_TypeTheoryProof, slacks_List, "Contradiction"] := Failure["IntegerContradictionUnsupported", <||>]
solveUnpackedIntegerLinearGoal[proof_TypeTheoryProof, slacks_List, {goalA_, goalB_, _}] := Module[
	{data, goal, current, env, allEqHyps, goalDiffPoly, hypDiffPolys, atoms, wlVars, atomRules, goalWl, hypWls, multVars, cConst, expr, coeffs, sol, multVals, constVal, witnessNatTerm, eqGoalId, eqBody, existsPred, stepState, closed},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];

	(* Collect integer equation hypotheses (both original and unpacked) *)
	allEqHyps = KeyValueMap[
		Function[{id, entry}, Replace[weakHeadNormalForm[env, current["Context"], entry["Type"]], {
			application[application[application[constantReference[HoldComplete[Equal], _], type_], l_], r_] /; integerTypeQ[env, type] :> {id, l, r},
			_ :> Nothing
		}]],
		current["Context"]
	];
	(* Express goalB - goalA and each slack (b_i - a_i == k_i) as linear polynomials in atoms *)
	goalDiffPoly = integerLinearPoly[goalB] - integerLinearPoly[goalA];
	hypDiffPolys = Function[entry, integerLinearPoly[Last[entry]] - integerLinearPoly[First[Rest[entry]]]] /@ allEqHyps;
	(* Also track slack variables k_i *)
	atoms = DeleteDuplicates[Cases[{goalDiffPoly, hypDiffPolys, Function[s, integerAtom[coreIntegerOfNatural[freeVariable[First[s]]]]] /@ slacks}, integerAtom[atom_] :> atom, {0, Infinity}]];
	wlVars = Table[Subscript[\[FormalV], j], {j, Length[atoms]}];
	atomRules = Thread[(integerAtom /@ atoms) -> wlVars];
	goalWl = Expand[ReplaceAll[goalDiffPoly, atomRules]];
	hypWls = Expand[ReplaceAll[#, atomRules]] & /@ hypDiffPolys;

	(* Find nonnegative integer coefficients m_j for slack variables k_j, unrestricted integer coefficients for eq hypotheses, and constant c >= 0 such that
	   goalB - goalA == c + Sum[m_j * k_j] + Sum[r_i * (eqLhs_i - eqRhs_i)] identically in all atoms! *)
	With[
		{
			slackWlVars = Function[s, ReplaceAll[integerAtom[coreIntegerOfNatural[freeVariable[First[s]]]], atomRules]] /@ slacks,
			mVars = Table[Subscript[\[FormalM], j], {j, Length[slacks]}],
			rVars = Table[Subscript[\[FormalR], i], {i, Length[allEqHyps]}]
		},
		cConst = \[FormalC];
		expr = Expand[goalWl - cConst - Total[MapThread[Times, {mVars, slackWlVars}]] - Total[MapThread[Times, {rVars, hypWls}]]];
		coeffs = If[ wlVars === {},
			{expr == 0},
			Thread[Values[CoefficientRules[expr, wlVars]] == 0]
		];
		sol = TimeConstrained[
			Quiet @ FindInstance[
				And @@ Join[coeffs, {cConst >= 0}, Thread[mVars >= 0]],
				Join[{cConst}, mVars, rVars],
				Integers
			],
			3,
			{}
		];
		If[ ! MatchQ[sol, {_List, ___}],
			Failure["NoIntegerLinearCertificate", <||>],

			With[{inst = First[sol]},
				constVal = ReplaceAll[cConst, inst];
				multVals = ReplaceAll[mVars, inst];
				If[ ! IntegerQ[constVal] || constVal < 0 || ! AllTrue[multVals, IntegerQ[#] && # >= 0 &],
					Failure["InvalidIntegerLinearCertificate", <||>],

					witnessNatTerm = buildNaturalLinearCombination[constVal, MapThread[{#1, freeVariable[First[#2]]} &, {multVals, slacks}]];
					eqGoalId = freshMetavariableId[];
					With[{kTmp = freshFreeVariable[]},
						{ctxTmp = extendContext[current["Context"], kTmp, HoldComplete["k"], coreNaturals[], "Explicit"]},
						{
							existsPred = makeLambda[ctxTmp, {kTmp}, coreEquality[coreIntegers[], goalB, coreIntegerAddition[goalA, coreIntegerOfNatural[freeVariable[kTmp]]], {1}]],
							eqBody = coreEquality[coreIntegers[], goalB, coreIntegerAddition[goalA, coreIntegerOfNatural[witnessNatTerm]], {1}]
						},
						stepState = proofState @ solveGoal[
							data,
							goal,
							makeApplication[coreConstant[HoldComplete["existsIntroduction"], {1}], {coreNaturals[], existsPred, witnessNatTerm, metavariable[eqGoalId]}],
							{eqGoalId -> <|"Context" -> current["Context"], "Type" -> eqBody, "Case" -> None|>}
						];
						(* Prove goalB == goalA + integerOfNatural[witnessNatTerm] by rewriting integerOfNatural over +/* then PolynomialReduce / Ring *)
						closed = Quiet @ catchKernelFailure[closeIntegerWitnessEquation[stepState]];
						If[ ! FailureQ[closed] && goalsClosedQ[closed],
							closed,
							Failure["IntegerWitnessEquationFailed", <||>]
						]
					]
				]
			]
		]
	]
]

closeIntegerWitnessEquation[state_TypeTheoryProof] := Module[{rewritten, attempt},
	attempt = Quiet @ catchKernelFailure[TypeTheoryTactic["Ring"][state]];
	If[! FailureQ[attempt] && goalsClosedQ[attempt], attempt,
		attempt = Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][state]];
		If[! FailureQ[attempt] && goalsClosedQ[attempt], attempt,
			rewritten = Quiet @ catchKernelFailure[
				TypeTheoryTactic["RewriteRepeated", "integerOfNaturalAddition", "integerOfNaturalMultiplication"][state]
			];
			If[ FailureQ[rewritten],
				rewritten = state
			];
			If[ goalsClosedQ[rewritten],
				rewritten,
				attempt = Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][rewritten]];
				If[! FailureQ[attempt] && goalsClosedQ[attempt], attempt,
					Quiet @ catchKernelFailure[TypeTheoryTactic["Ring"][rewritten]]
				]
			]
		]
	]
]

buildNaturalLinearCombination[constVal_Integer, terms_List] := Module[{parts},
	parts = DeleteCases[
		Prepend[
			Function[pair, Replace[pair, {
				{0, _} :> Nothing,
				{1, var_} :> var,
				{c_Integer, var_} :> coreNaturalTimes[naturalLiteral[c], var]
			}]] /@ terms,
			If[constVal === 0, Nothing, naturalLiteral[constVal]]
		],
		Nothing
	];
	If[parts === {}, naturalLiteral[0], Fold[coreNaturalPlus, parts]]
]

integerLinearPoly[term_] := Replace[term, {
	application[application[constantReference[HoldComplete["integerAddition"], _], a_], b_] :> integerLinearPoly[a] + integerLinearPoly[b],
	application[application[constantReference[HoldComplete["integerSubtraction"], _], a_], b_] :> integerLinearPoly[a] - integerLinearPoly[b],
	application[application[constantReference[HoldComplete["integerMultiplication"], _], a_], b_] :> integerLinearPoly[a] * integerLinearPoly[b],
	application[constantReference[HoldComplete["integerNegation"], _], a_] :> -integerLinearPoly[a],
	application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[n_Integer]] :> n,
	application[constantReference[HoldComplete["integerOfNatural"], _], constantReference[HoldComplete["zero"], _]] :> 0,
	application[constantReference[HoldComplete["integerOfNatural"], _], application[constantReference[HoldComplete["successor"], _], a_]] :>
		integerLinearPoly[coreIntegerOfNatural[a]] + 1,
	other_ :> integerAtom[other]
}]


(* Specialized tactic E: Prove classical propositional goals in Constructive when excludedMiddle is a local hypothesis *)
proveFromExcludedMiddleInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, emHypId, atoms, splitState},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	emHypId = SelectFirst[
		Keys[current["Context"]],
		Function[id, excludedMiddleTypeQ[env, current["Context"], current["Context"][id]["Type"]]],
		None
	];
	If[ emHypId === None,
		Failure["NoExcludedMiddleHypothesis", <||>],

		(* Collect propositional free variables occurring in goal or hypotheses *)
		atoms = Select[
			Keys[current["Context"]],
			Function[id, id =!= emHypId && weakHeadNormalForm[env, current["Context"], current["Context"][id]["Type"]] === universeSort[0]]
		];
		If[ atoms === {},
			Failure["NoPropAtoms", <||>],

			splitState = Fold[
				Function[{st, atomId},
					If[ FailureQ[st] || goalsClosedQ[st],
						st,
						splitAllOpenGoalsOnAtom[st, emHypId, freeVariable[atomId]]
					]
				],
				proof,
				Take[atoms, Min[Length[atoms], 3]]
			];
			closeAllGoalsWith[splitState, Function[cur, Quiet @ catchKernelFailure[TypeTheoryTactic["Intuitionistic"][cur]]]]
		]
	]
]

(* Split each currently open goal at most once on atomTerm (closing with Intuitionistic first when possible) *)
splitAllOpenGoalsOnAtom[proof_TypeTheoryProof, emHypId_Integer, atomTerm_] := Module[{cur = proof, nGoals, step},
	nGoals = Length[First[proof]["Goals"]];
	Do[
		If[ FailureQ[cur] || goalsClosedQ[cur],
			Break[]
		];
		With[{intu = Quiet @ catchKernelFailure[TypeTheoryTactic["Intuitionistic"][cur]]},
			If[ ! FailureQ[intu],
				cur = intu,
				With[{d = First[cur]},
					{g = First[d["Goals"]]},
					{ctx = currentGoal[d, g]["Context"]},
					{existing = Lookup[Values[ctx], "Type"]},
					If[ MemberQ[existing, atomTerm] || MemberQ[existing, coreNegation[d["Environment"], atomTerm]],
						(* Already split on this atom in this goal; stop looping *)
						Break[],
						cur = splitByExcludedMiddleHypothesis[cur, emHypId, atomTerm]
					]
				]
			]
		],
		{step, nGoals}
	];
	cur
]

excludedMiddleTypeQ[env_, context_, type_] := MatchQ[
	weakHeadNormalForm[env, context, type],
	dependentFunctionType[_, universeSort[0],
		application[application[constantReference[HoldComplete[Or], _], boundVariable[0]],
			application[constantReference[HoldComplete[Not], _], boundVariable[0]] |
			dependentFunctionType[_, boundVariable[0], constantReference[HoldComplete[False], _], _]
		], _]
]

splitByExcludedMiddleHypothesis[proof_TypeTheoryProof, emHypId_Integer, atomTerm_] := Module[
	{data, goal, current, env, emApplied, orType, leftType, rightType, idL, idR, goalL, goalR, ctxL, ctxR, motive, elimTerm},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	emApplied = Construct[application, freeVariable[emHypId], atomTerm];
	orType = weakHeadNormalForm[env, current["Context"], inferType[env, current["Context"], emApplied]];
	If[ ! MatchQ[orType, application[application[constantReference[HoldComplete[Or], _], _], _]],
		Failure["NotOr", <||>],

		leftType = Last[First[orType]];
		rightType = Last[orType];
		idL = freshFreeVariable[];
		idR = freshFreeVariable[];
		goalL = freshMetavariableId[];
		goalR = freshMetavariableId[];
		ctxL = extendContext[current["Context"], idL, makeHeldName["hPos", idL], leftType, "Explicit"];
		ctxR = extendContext[current["Context"], idR, makeHeldName["hNeg", idR], rightType, "Explicit"];
		motive = Construct[lambdaAbstraction, HoldComplete["disj"], orType, liftBoundVariables[current["Type"], 1, 0], "Explicit"];
		elimTerm = makeApplication[
			coreConstant[recursorName[HoldComplete[Or]], {}],
			{leftType, rightType, motive, pendingAbstraction[ctxL, {idL}, metavariable[goalL]], pendingAbstraction[ctxR, {idR}, metavariable[goalR]], emApplied}
		];
		proofState @ solveGoal[
			data,
			goal,
			elimTerm,
			{
				goalL -> <|"Context" -> ctxL, "Type" -> current["Type"], "Case" -> None|>,
				goalR -> <|"Context" -> ctxR, "Type" -> current["Type"], "Case" -> None|>
			}
		]
	]
]


(* Strategy 4: Existential witness proof over algebraic/equational premises (e.g. f[f[x]] == x => Exists[x, f[x] == y]) *)
tryAlgebraicWitnessProof[state_TypeTheoryProof] := Module[
	{introduced, data, goal, current, env, target, type, pred, candidateTerms, tryTerm},
	introduced = introduceAll[state];
	data = First[introduced];
	If[ data["Goals"] === {},
		introduced,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		target = weakHeadNormalForm[env, current["Context"], current["Type"]];
		If[ ! MatchQ[target, application[application[constantReference[HoldComplete[Exists], _], _], _]] || ! constantDeclaredQ[env, HoldComplete["existsIntroduction"]],
			Failure["NotExistential", <||>],

			type = Last[First[target]];
			pred = Last[target];
			(* Candidate witnesses: context variables of type, and unary applications f[v] where f : type -> type *)
			candidateTerms = buildAlgebraicWitnessCandidates[env, current["Context"], type];
			tryTerm = SelectFirst[
				candidateTerms,
				Function[witness,
					With[{newGoal = freshMetavariableId[], instBody = betaNormalize[Construct[application, pred, witness]]},
						{
							step = proofState @ solveGoal[
								data,
								goal,
								makeApplication[coreConstant[HoldComplete["existsIntroduction"], Last[First[First[target]]]], {type, pred, witness, metavariable[newGoal]}],
								{newGoal -> <|"Context" -> current["Context"], "Type" -> instBody, "Case" -> None|>}
							]
						},
						With[{closed = Quiet @ catchKernelFailure[closeGoalBasic[step]]},
							! FailureQ[closed] && goalsClosedQ[closed]
						]
					]
				],
				None
			];
			If[ tryTerm === None,
				Failure["NoAlgebraicWitness", <||>],

				With[{newGoal = freshMetavariableId[], instBody = betaNormalize[Construct[application, pred, tryTerm]]},
					closeGoalBasic[
						proofState @ solveGoal[
							data,
							goal,
							makeApplication[coreConstant[HoldComplete["existsIntroduction"], Last[First[First[target]]]], {type, pred, tryTerm, metavariable[newGoal]}],
							{newGoal -> <|"Context" -> current["Context"], "Type" -> instBody, "Case" -> None|>}
						]
					]
				]
			]
		]
	]
]

buildAlgebraicWitnessCandidates[env_, context_, targetType_] := Module[{varsOfType, unaryFns, apps},
	varsOfType = Select[Keys[context], Function[id, withKernelCaches[definitionallyEqualQ[env, context, context[id]["Type"], targetType]]]];
	unaryFns = Select[
		environmentNames[env],
		Function[name,
			With[{rec = constantRecord[env, name]},
				MatchQ[rec["Kind"], "Axiom" | "Definition"] &&
				MatchQ[rec["Type"], dependentFunctionType[_, dom_, cod_, _] /; looseBoundRange[cod] == 0 &&
					withKernelCaches[definitionallyEqualQ[env, context, dom, targetType]] &&
					withKernelCaches[definitionallyEqualQ[env, context, cod, targetType]]]
			]
		]
	];
	apps = Flatten @ Outer[
		Function[{fn, id}, Construct[application, coreConstant[fn], freeVariable[id]]],
		Take[unaryFns, Min[Length[unaryFns], 6]],
		varsOfType
	];
	Join[freeVariable /@ varsOfType, apps]
]


(* Strategy 5: 1-step induction and bounded case-unrolling + shifted induction on NonNegativeIntegers *)
tryNaturalInductionProof[state_TypeTheoryProof] := Module[
	{introduced, data, goal, current, env, natVars, attempt, shiftCount},
	introduced = introduceAll[state];
	data = First[introduced];
	If[ data["Goals"] === {},
		introduced,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		natVars = Select[Keys[current["Context"]], Function[id, naturalNumberTypeQ[env, current["Context"], current["Context"][id]["Type"]]]];
		(* a variable no hypothesis is about first, as a of PrimeQ[p] => Mod[a^p, p] == Mod[a, p] rather than p, and an
		   exponent first among them: a^n unfolds at the successor of n, and induction on the base of a power rarely helps *)
		natVars = With[
			{
				free = Select[natVars, Function[id, FreeQ[Values[KeyDrop[Map[Function[entry, entry["Type"]], current["Context"]], natVars]], freeVariable[id]]]],
				(* first of all a variable where a theorem that rewrites has a successor, the variable a definition recurses
				   on, as m of s[n, m] with a rule s[n, m + 1] == ... *)
				recursive = With[{scores = AssociationMap[Function[id, recursionScore[env, current["Type"], id]], natVars]},
					SortBy[Select[natVars, Function[id, scores[id] > 0]], Function[id, -scores[id]]]
				]
			},
			DeleteDuplicates[Join[
				recursive,
				Select[free, Function[id, exponentVariableQ[current["Type"], id]]],
				Select[free, Function[id, ! exponentVariableQ[current["Type"], id]]],
				Complement[natVars, free]
			]]
		];
		If[ natVars === {},
			Failure["NoNaturalVariables", <||>],

			(* 5a. Standard 1-step induction on each natural variable, and then with the other variables and the
			   hypotheses generalized, an induction hypothesis for all of them, as for Binomial[n, k] == 0 where n < k,
			   whose step at k needs the hypothesis at k - 1 *)
			attempt = Catch[
				Scan[
					Function[pair, With[{res = runInductionOnVar[introduced, First[pair], Last[pair]]},
						If[ ! FailureQ[res] && goalsClosedQ[res], Throw[res, runInductionOnVar]]
					]],
					Join[Map[Function[id, {id, False}], Take[natVars, UpTo[3]]], Map[Function[id, {id, True}], Take[natVars, UpTo[2]]]]
				];
				None,
				runInductionOnVar
			];
			If[ attempt =!= None,
				attempt,

				(* 5b. Bounded case-unrolling + induction (handles 4 <= n => n^2 <= 2^n and n != 3 => n^2 <= 2^n) *)
				shiftCount = detectNaturalCaseShift[env, current["Context"], First[natVars]];
				If[ shiftCount > 0 && shiftCount <= 8,
					runUnrolledNaturalInduction[introduced, First[natVars], shiftCount],
					Failure["InductionFailed", <||>]
				]
			]
		]
	]
]

(* whether the variable is an argument of the term where a theorem of the environment that rewrites has x + 1 in its
   left side, as m of s[p, a, m] with the rule s[n, a, m + 1] == s[n, a, m] + ...: the place a definition recurses on *)
recursionVariableQ[environment_, term_, id_Integer] := recursionScore[environment, term, id] > 0

(* how many of the environment's theorems that rewrite have x + 1 where the variable is an argument of the term: the
   bound m of s[p, a, m] scores the successor rule s[n, a, m + 1] == ... and a Pascal rule for the sums, p only the
   latter's s[n + 1, a, m + 1] *)
recursionScore[environment_, term_, id_Integer] := With[
	{positions = Catenate[Map[
		Function[lemma, DeleteDuplicates[Catenate[Map[
			Function[pattern, With[{spine = applicationSpine[pattern]},
				Catenate[MapIndexed[
					Function[{argument, index}, If[MatchQ[argument, application[application[constantReference[HoldComplete[Plus], _], _], naturalLiteral[1]]], {{First[spine], First[index]}}, {}]],
					Last[spine]
				]]
			]],
			lemma["Patterns"]
		]]]],
		Select[Block[{$triggerEnvironment = environment}, environmentLemmas[environment]], Function[lemma, TrueQ[lemma["Rewrites"]]]]
	]]},
	Count[positions, position_ /; ! FreeQ[term, site_application /; With[{spine = applicationSpine[site]},
		First[spine] === First[position] && Length[Last[spine]] >= Last[position] && Extract[Last[spine], Last[position]] === freeVariable[id]
	]]]
]

(* whether the variable is an exponent of a power in the term *)
exponentVariableQ[term_, id_Integer] := ! FreeQ[term, application[application[constantReference[HoldComplete[Power | "integerPower" | "rationalPower"], _], _], freeVariable[id]]]

runInductionOnVar[proof_TypeTheoryProof, varId_Integer] := runInductionOnVar[proof, varId, False]
runInductionOnVar[proof_TypeTheoryProof, varId_Integer, generalized_] := Module[{data, goal, current, varName, indState, base},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	varName = current["Context"][varId]["Name"];
	(* the other entries of the context moved back into the goal first, where generalized *)
	base = If[ TrueQ[generalized] && Length[current["Context"]] > 1,
		Quiet @ catchKernelFailure[(TypeTheoryTactic @@ Prepend[
			Map[Function[entry, Replace[entry["Name"], HoldComplete[symbol_] :> symbol]], Values[KeyDrop[current["Context"], varId]]],
			"Generalize"
		])[proof]],
		proof
	];
	indState = If[ FailureQ[base], base, Quiet @ catchKernelFailure[Replace[varName, HoldComplete[sym_] :> TypeTheoryTactic["Induction", sym][base]]]];
	If[ FailureQ[indState],
		indState,

		closeAllGoalsWith[indState, Function[cur,
			With[{sub = introduceAll[cur]},
				closeGoalBasic[sub]
			]
		]]
	]
]

(* Detect if context has a bound like k <= n or n != k suggesting k or k+1 case splits before induction *)
detectNaturalCaseShift[env_, context_, varId_Integer] := Module[{shifts},
	shifts = KeyValueMap[
		Function[{id, entry}, Replace[weakHeadNormalForm[env, context, entry["Type"]], {
			application[application[constantReference[HoldComplete[LessEqual], _], naturalLiteral[k_Integer]], freeVariable[v_]] /; v === varId && k >= 1 && k <= 8 :> k,
			dependentFunctionType[_, application[application[application[constantReference[HoldComplete[Equal], _], _], freeVariable[v_]], naturalLiteral[k_Integer]], constantReference[HoldComplete[False], _], _] /; v === varId && k >= 0 && k <= 7 :> k + 1,
			dependentFunctionType[_, application[application[application[constantReference[HoldComplete[Equal], _], _], naturalLiteral[k_Integer]], freeVariable[v_]], constantReference[HoldComplete[False], _], _] /; v === varId && k >= 0 && k <= 7 :> k + 1,
			_ :> 0
		}]],
		context
	];
	Max[Prepend[shifts, 0]]
]

(* Unroll 'shift' Cases steps on varId, closing finite branches 0..shift-1, then run Induction on the remainder *)
runUnrolledNaturalInduction[proof_TypeTheoryProof, varId_Integer, shift_Integer] := Module[{currentState, currentVarId},
	currentState = proof;
	currentVarId = varId;
	Do[
		If[ FailureQ[currentState] || goalsClosedQ[currentState],
			Break[]
		];
		With[{d = First[currentState]},
			{g = First[d["Goals"]]},
			{ctx = currentGoal[d, g]["Context"]},
			If[ ! KeyExistsQ[ctx, currentVarId],
				currentState = Failure["VarLost", <||>];
				Break[]
			];
			With[{nm = ctx[currentVarId]["Name"]},
				currentState = Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][currentState]]];
				If[ FailureQ[currentState],
					Break[]
				];
				(* First subgoal is the 0 case — close it immediately *)
				currentState = Quiet @ catchKernelFailure[closeGoalBasic[introduceAll[currentState]]];
				If[ FailureQ[currentState] || goalsClosedQ[currentState],
					Break[]
				];
				(* Second subgoal starts with ForAll[{Typed[k, NonNegativeIntegers]}, ...] — introduce k and track its id *)
				currentState = Quiet @ catchKernelFailure[TypeTheoryTactic["Introduce"][currentState]];
				If[ FailureQ[currentState],
					Break[]
				];
				With[{d2 = First[currentState]},
					{ctx2 = currentGoal[d2, First[d2["Goals"]]]["Context"]},
					currentVarId = Last[Keys[ctx2]];
					currentState = introduceAll[currentState]
				]
			]
		],
		{step, shift}
	];
	If[ FailureQ[currentState],
		currentState,
		If[ goalsClosedQ[currentState],
			currentState,
			(* Now run induction on the shifted variable! *)
			runInductionOnVar[currentState, currentVarId]
		]
	]
]


(* ::Section:: *)
(*Superfunction 1: TypeTheoryDetermine*)


TypeTheoryDetermine[proposition_, opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ determineProposition[HoldComplete[proposition], Automatic, Hold[opts]]

TypeTheoryDetermine[proposition_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ determineProposition[HoldComplete[proposition], environment, Hold[opts]]

SetAttributes[determineProposition, HoldFirst]
determineProposition[HoldComplete[proposition_], environmentSpec_, Hold[opts___]] := Module[
	{resolved, environment, coreStmt, uParams, surfaceTerm, methodOpt, timeBudget, maxModelSize, llmEval, progressOpt,
	 compDecidable, negStmt},
	resolved = resolveProposition[proposition, environmentSpec];
	If[ FailureQ[resolved],
		resolved,

		environment = resolved["Environment"];
		coreStmt = resolved["CoreStatement"];
		uParams = resolved["UniverseParameters"];
		surfaceTerm = resolved["SurfaceTerm"];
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
]

(* Clean Return-free determination pipeline *)
determinePipeline[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, methodOpt_, timeBudget_, maxModelSize_Integer, llmEval_] := Module[
	{result},
	(* 1. Closed decision fast-path *)
	result = If[ compDecidable && ! MatchQ[weakHeadNormalForm[environment, <||>, coreStmt], _dependentFunctionType],
		reportProgress["Deciding closed proposition...", 0.15];
		tryDecideBoth[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable],
		None
	];
	If[ AssociationQ[result],
		result,

		(* 2. Quick counterexample probe on universal statements *)
		result = If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[] && MatchQ[weakHeadNormalForm[environment, <||>, coreStmt], _dependentFunctionType],
			reportProgress["Probing for counterexamples...", 0.25];
			tryQuickCounterexample[environment, coreStmt, negStmt, uParams, surfaceTerm, compDecidable, remainingBudget[Min[2, timeBudget / 4]]],
			None
		];
		If[ AssociationQ[result],
			result,

			(* 3. Positive proof portfolio *)
			result = If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
				reportProgress["Running proof portfolio...", 0.45];
				(* the slice scales with TimeConstraint, 6 s at its default *)
				With[{pos = enhancedProveCore[environment, coreStmt, uParams, remainingBudget[Min[budgetScaled[6], timeBudget / 2]]]},
					If[ ! FailureQ[pos],
						determineResult["Proved", surfaceTerm, pos, None, extractWitnessFromProof[environment, coreStmt, pos], None, compDecidable, "Portfolio", <||>],
						None
					]
				],
				None
			];
			If[ AssociationQ[result],
				result,

				(* 4. Negative proof portfolio *)
				result = If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
					reportProgress["Running refutation portfolio...", 0.62];
					With[{neg = enhancedProveCore[environment, negStmt, uParams, remainingBudget[Min[budgetScaled[5], timeBudget / 3]]]},
						If[ ! FailureQ[neg],
							determineResult["Refuted", surfaceTerm, neg, extractCounterexampleFromProof[environment, coreStmt, neg], None, None, compDecidable, "NegationPortfolio", <||>],
							None
						]
					],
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

(* The refutation of a universal statement by an instance, values the core terms of its leading binders: the negation of
   the instance, decided by computation, applied to the hypothesis at the values, checked by the kernel *)
refuteByInstance[environment_, universalCore_, negStmt_, uParams_List, values_List] := With[{inst = instantiateUniversalCore[environment, universalCore, values]},
	{negTerm = negatedInstanceTerm[environment, inst, uParams]},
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

(* --- Assumption Engine E6: predicate guards --- *)

(* The environment's predicates as guards: each predicate of one natural number or one integer that the environment names
   by a symbol, as PrimeQ or OddQ, applied to each variable of its type, is a candidate where the statement has a
   counterexample and the search finds none under the guard. The weakest come first, those the most instances meet;
   each carries its evidence, which an open assumption returns, as its proof is usually out of the heuristics' reach. *)
abducePredicateGuards[environment_, varContext_, varIds_List, bodyCore_, coreStmt_, uParams_List] := If[
	varIds === {} || Length[varIds] > 4 || instanceSearch[environment, coreStmt, 400, remainingBudget[budgetScaled[1]]]["Counterexamples"] === {},
	{},
	SortBy[
		Select[
			Catenate[Map[
				Function[id, Map[
					Function[guard, predicateGuardCandidate[environment, varContext, varIds, bodyCore, guard]],
					predicateGuards[environment, numberDomainExtended[environment, varContext, varContext[id]["Type"]], freeVariable[id]]
				]],
				varIds
			]],
			AssociationQ
		],
		Function[candidate, -candidate["Extra"]["Evidence"]["Checked"]]
	]
]

(* the guards of a variable: the predicates of its domain applied to it, and for a natural number those of the
   integers, applied to it as an integer *)
predicateGuards[environment_, NonNegativeIntegers, variable_] := Join[
	Map[Function[predicate, Construct[application, coreConstant[predicate], variable]], environmentPredicates[environment, NonNegativeIntegers]],
	Map[Function[predicate, Construct[application, coreConstant[predicate], coreIntegerOfNatural[variable]]], environmentPredicates[environment, Integers]]
]
predicateGuards[environment_, Integers, variable_] :=
	Map[Function[predicate, Construct[application, coreConstant[predicate], variable]], environmentPredicates[environment, Integers]]
predicateGuards[_, _, _] := {}

(* the guard where the search finds no counterexample under it, with the instances it found true; None otherwise *)
predicateGuardCandidate[environment_, varContext_, varIds_, bodyCore_, guard_] := With[
	{search = If[ deadlineExceededQ[],
		<|"Counterexamples" -> {}, "Checked" -> 0|>,
		instanceSearch[environment, makeDependentFunctionType[varContext, varIds, coreImplication[guard, bodyCore]], 600, remainingBudget[budgetScaled[1]]]
	]},
	If[ search["Counterexamples"] === {} && search["Checked"] > 0,
		<|"Scope" -> "Local", "CoreAssumption" -> guard, "Method" -> "PredicateGuard", "Extra" -> <|"Evidence" -> KeyTake[search, {"Checked", "Bound"}]|>|>,
		None
	]
]

(* the predicates of a domain, NonNegativeIntegers or Integers, that the environment names by symbols: constants of type
   domain -> Prop, in the order they were declared; none from an environment of more than 5000 constants *)
environmentPredicates[environment_, domain : NonNegativeIntegers | Integers] := If[ environmentCount[environment] > 5000,
	{},
	Select[
		Cases[environmentNames[environment], HoldComplete[_Symbol]],
		Function[name, MatchQ[
			Quiet[catchKernelFailure[constantStatementRecord[environment, name]["Type"]]],
			dependentFunctionType[_, constantReference[HoldComplete[domain], {}], universeSort[0], _]
		]]
	]
]
environmentPredicates[_, _] := {}

(* --- Assumption Engine E7: comparison guards --- *)

(* Comparisons of the statement's own terms as guards, u < v, u <= v and u == 0 for terms u and v of its natural numbers
   or its integers, as Mod[a, s] + Mod[b, s] < s of Mod[a + b, s] == Mod[a, s] + Mod[b, s], where Reduce solves nothing
   with a remainder in it. A guard is a candidate where the instances show a counterexample to the statement, none under
   the guard, and at least three that meet it; the weakest come first, those the most instances meet, and four at most
   go on to their proofs. *)
abduceComparisonGuards[environment_, varContext_, varIds_List, bodyCore_] := Module[
	{domains, domain, variables, varMap, body, terms, values, tuples, truths, premiseTruths, sides, guards},
	domains = Map[Function[id, numberDomainExtended[environment, varContext, varContext[id]["Type"]]], varIds];
	If[ varIds === {} || Length[varIds] > 4 || Length[DeleteDuplicates[domains]] =!= 1 || ! MemberQ[{NonNegativeIntegers, Integers}, First[domains]] || deadlineExceededQ[],
		{},
		domain = First[domains];
		variables = Table[Subscript[\[FormalX], k], {k, Length[varIds]}];
		varMap = AssociationThread[varIds, variables];
		body = Block[{$namedCalls = True}, corePropToWolfram[environment, varContext, varMap, bodyCore]];
		terms = comparisonTerms[domain, varIds, bodyCore];
		tuples = instanceTuples[domains, 400];
		If[ body === $Failed || Length[terms] < 2,
			{},
			truths = Map[Function[tuple, instanceTruth[body, variables, tuple]], tuples];
			(* an instance meets a guard only where it meets the statement's premises too: a guard that contradicts them
			   makes the statement hold vacuously *)
			premiseTruths = With[{premise = Replace[body, {Implies[premise_, _] :> premise, _ -> True}]},
				Map[Function[tuple, instanceTruth[premise, variables, tuple]], tuples]
			];
			(* and no guard compares the two sides of the conclusion, a strengthening of it *)
			sides = conclusionSides[bodyCore];
			(* each term's value at each instance, the instances where every term has one *)
			values = Map[
				Function[term, With[{wolfram = coreExprToWolfram[environment, varContext, varMap, term]},
					Map[Function[tuple, Quiet[ReplaceAll[wolfram, Thread[variables -> tuple]]]], tuples]
				]],
				terms
			];
			If[ ! MemberQ[truths, False],
				{},
				guards = Join[
					Catenate[Map[
						Function[pair, {{Less, First[pair], "Term" -> Last[pair]}, {LessEqual, First[pair], "Term" -> Last[pair]}}],
						Select[Tuples[Range[Length[terms]], 2], Function[pair, First[pair] =!= Last[pair] && ! SubsetQ[sides, Map[Function[index, Extract[terms, index]], pair]]]]
					]],
					Map[Function[index, {Equal, index, "Number" -> 0}], Range[Length[terms]]]
				];
				Take[
					SortBy[
						DeleteCases[Map[Function[guard, comparisonGuardCandidate[environment, domain, terms, values, truths, premiseTruths, guard, Max[Abs[Flatten[tuples]]]]], guards], None],
						Function[candidate, -candidate["Extra"]["Evidence"]["Checked"]]
					],
					UpTo[4]
				]
			]
		]
	]
]

(* the guard as a candidate where no instance meeting it is a counterexample and at least three meet it, None otherwise *)
comparisonGuardCandidate[environment_, domain_, terms_List, values_List, truths_List, premiseTruths_List, {relation_, first_Integer, second_Rule}, bound_] := With[
	{
		met = MapThread[
			Function[{left, right, premise}, IntegerQ[left] && IntegerQ[right] && TrueQ[relation[left, right]] && TrueQ[premise]],
			{Extract[values, first], Replace[second, {("Term" -> index_) :> Extract[values, index], ("Number" -> number_) :> ConstantArray[number, Length[truths]]}], premiseTruths}
		]
	},
	If[ Count[met, True] >= 3 && ! MemberQ[Pick[truths, met], Except[True]],
		With[
			{
				left = Extract[terms, first],
				right = Replace[second, {("Term" -> index_) :> Extract[terms, index], ("Number" -> number_) :> wlExprToCoreIn[environment, <||>, domain, number]}]
			},
			<|
				"Scope" -> "Local",
				"CoreAssumption" -> Replace[relation, {
					Less :> domainLessCore[domain, left, right],
					LessEqual :> domainLessEqualCore[domain, left, right],
					Equal :> coreEquality[domainTypeCore[domain], left, right, {1}]
				}],
				"Method" -> "ComparisonGuard",
				"Extra" -> <|"Evidence" -> <|"Checked" -> Count[met, True], "Bound" -> bound|>|>
			|>
		],
		None
	]
]

(* the two sides of the relation a statement concludes, past its premises; none where it concludes no relation *)
conclusionSides[dependentFunctionType[_, _, codomain_, _]] /; looseBoundRange[codomain] == 0 := conclusionSides[codomain]
conclusionSides[application[application[relation_, left_], right_]] := {left, right}
conclusionSides[_] := {}

(* the statement's terms of its domain, its variables and the applications of its arithmetic with them, the smallest
   first, ten at most *)
comparisonTerms[domain_, varIds_List, bodyCore_] := Take[
	SortBy[
		DeleteDuplicates[Cases[bodyCore, term : (_freeVariable | _application) /; comparisonTermQ[domain, varIds, term], {0, Infinity}]],
		LeafCount
	],
	UpTo[10]
]

comparisonTermQ[_, varIds_List, freeVariable[id_]] := MemberQ[varIds, id]
comparisonTermQ[domain_, varIds_List, term_application] := With[{spine = applicationSpine[term]},
	MatchQ[First[spine], constantReference[head_, _] /; Lookup[comparisonOperations[domain], Key[head], 0] === Length[Last[spine]]] &&
		AllTrue[Last[spine], Function[argument, comparisonTermQ[domain, varIds, argument] || comparisonLiteralQ[argument]]]
]
comparisonTermQ[_, _, _] := False

comparisonLiteralQ[naturalLiteral[_Integer]] := True
comparisonLiteralQ[application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[_Integer]]] := True
comparisonLiteralQ[_] := False

(* the operations of a domain with their arities *)
comparisonOperations[NonNegativeIntegers] := <|
	HoldComplete[Plus] -> 2, HoldComplete[Times] -> 2, HoldComplete[Power] -> 2, HoldComplete[Subtract] -> 2,
	HoldComplete[Mod] -> 2, HoldComplete[Quotient] -> 2
|>
comparisonOperations[Integers] := <|
	HoldComplete["integerAddition"] -> 2, HoldComplete["integerMultiplication"] -> 2, HoldComplete["integerSubtraction"] -> 2,
	HoldComplete["integerPower"] -> 2, HoldComplete["integerNegation"] -> 1, HoldComplete["integerMod"] -> 2, HoldComplete["integerQuotient"] -> 2
|>

(* Search of instances, as the Wolfram Language computes them: the leading binders of natural numbers and integers of a
   universal statement take small values, the smallest first, and its body is evaluated, each constant named by a
   function of the language called by that name (instanceTruth). The instances it finds false are counterexamples to
   try in the kernel, at most three; the instances it finds true are the evidence. Untrusted: the kernel decides each
   counterexample again, and evidence proves nothing. *)
instanceSearch[environment_, coreStmt_, count_Integer, timeLimit_] := Module[{unpacked, ids, context, domains, variables, body},
	unpacked = peelLeadingDataBinders[environment, <||>, coreStmt];
	ids = unpacked["VariableIds"];
	context = unpacked["Context"];
	domains = Map[Function[id, numberDomainExtended[environment, context, context[id]["Type"]]], ids];
	body = If[ ids === {} || Length[ids] > 4 || ! SubsetQ[{NonNegativeIntegers, Integers}, domains],
		$Failed,
		Block[{$namedCalls = True}, corePropToWolfram[environment, context, AssociationThread[ids, Table[Subscript[\[FormalX], k], {k, Length[ids]}]], unpacked["Body"]]]
	];
	If[ body === $Failed,
		<|"Domains" -> domains, "Counterexamples" -> {}, "Checked" -> 0, "Bound" -> 0|>,
		variables = Table[Subscript[\[FormalX], k], {k, Length[ids]}];
		With[{tuples = instanceTuples[domains, count]},
			Module[{counterexamples = {}, checked = 0},
				TimeConstrained[
					Catch[Scan[
						Function[values, Replace[instanceTruth[body, variables, values], {
							False :> (AppendTo[counterexamples, values]; If[Length[counterexamples] >= 3, Throw[Null, instanceSearch]]),
							True :> checked++,
							_ :> Null
						}]],
						tuples
					], instanceSearch],
					timeLimit
				];
				<|"Domains" -> domains, "Counterexamples" -> counterexamples, "Checked" -> checked, "Bound" -> Max[Abs[Flatten[tuples]]]|>
			]
		]
	]
]

(* the body's value at the values: the variables replaced, then each named call made; True, False, or what it gives
   where it is neither, as an unevaluated call *)
instanceTruth[body_, variables_List, values_List] := Quiet[TimeConstrained[
	ReplaceAll[ReplaceAll[body, Thread[variables -> values]], namedCall[HoldComplete[function_]][arguments___] :> function[arguments]],
	0.5,
	$Aborted
]]

(* about count tuples of values, the smallest first: the natural numbers from 0, the integers 0, 1, -1, 2, -2, ... *)
instanceTuples[domains_List, count_Integer] := With[{size = Max[2, Floor[count^(1 / Length[domains])]]},
	SortBy[
		Tuples[Map[Function[domain, Take[If[domain === Integers, Prepend[Riffle[Range[size], -Range[size]], 0], Range[0, size]], UpTo[size]]], domains]],
		{Max[Abs[#]] &, Total[Abs[#]] &, Count[#, _?Negative] &}
	]
]

(* the core literal of a value in its domain *)
instanceLiteral[NonNegativeIntegers, value_Integer] := naturalLiteral[value]
instanceLiteral[Integers, value_Integer] := coreIntegerLiteral[value]

(* A refutation of a universal statement over natural numbers and integers by an instance the search finds false and
   the kernel decides, the first of at most three that it decides; None where the search finds none, and the evidence
   either way, as instanceSearch gives it *)
tryNumericCounterexample[environment_, universalCore_, negStmt_, uParams_List, timeLimit_] := With[
	{search = instanceSearch[environment, universalCore, 2000, timeLimit]},
	<|
		"Proof" -> Replace[
			SelectFirst[
				Map[
					Function[values, refuteByInstance[environment, universalCore, negStmt, uParams, MapThread[instanceLiteral, {search["Domains"], values}]]],
					search["Counterexamples"]
				],
				Function[proof, ! FailureQ[proof]],
				None
			],
			Except[_TypeTheoryProof] -> None
		],
		"Evidence" -> KeyTake[search, {"Checked", "Bound"}]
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
   interpretation, and kernel-proves P in M_true and Not[P] in M_false! *)
tryModelIndependence[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, maxModelSize_Integer] := Module[
	{mentioned, opaqueAxioms, opaqueTypes, opaqueValues, propAxioms, candidates, trueModel, falseModel},
	mentioned = DeleteDuplicates[Cases[coreStmt, constantReference[name_, _] :> name, {0, Infinity}]];
	opaqueAxioms = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && ! MemberQ[$standardAxiomNames, name] && ! TrueQ[Quiet @ propositionQ[environment, <||>, rec["Type"]]]
		]
	]];
	If[ opaqueAxioms === {},
		None,

		(* Any propositional axioms in environment that mention these opaque symbols must also hold in any valid model! *)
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
									With[{pTrue = enhancedProveCore[environment, instP, uParams, 1.5]},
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

$standardAxiomNames = HoldComplete /@ {"choice", "propositionalExtensionality", "quotientSoundness", ExpressionEvaluate}

substituteConstantsCore[term_, rules_Association] := ReplaceAll[
	term,
	constantReference[name_, _] /; KeyExistsQ[rules, name] :> With[{val = rules[name]}, val /; True]
]

modelSatisfiesAxiomsQ[environment_, sub_Association, propAxioms_List, uParams_List] := AllTrue[
	propAxioms,
	Function[axName,
		With[{axType = betaNormalize[substituteConstantsCore[constantRecord[environment, axName]["Type"], sub]]},
			! FailureQ[enhancedProveCore[environment, axType, uParams, 1.0]]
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

(* Finite carrier models: interpret opaque carrier type T as Booleans (size 2) or Unit (True? no, True is Prop; use Booleans!) *)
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
			classicalProof = enhancedProveCore[prelude, coreStmt, uParams, 2.0];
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


(* ::Section:: *)
(*Superfunction 2: TypeTheoryAssumptions*)


(* Open TypeTheoryProof input (literal or held in a symbol): extract & simplify open goals as hole-filling assumptions *)
SetAttributes[openProofExpressionQ, HoldFirst]
openProofExpressionQ[_TypeTheoryProof] := True
openProofExpressionQ[symbol_Symbol] := MatchQ[symbol, _TypeTheoryProof] /; ValueQ[symbol]
openProofExpressionQ[_] := False

TypeTheoryAssumptions[openProof_, opts : OptionsPattern[]] /; openProofExpressionQ[openProof] :=
	catchKernelFailure @ assumptionsFromOpenProof[openProof, Hold[opts]]

TypeTheoryAssumptions[proposition_, opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findAssumptions[HoldComplete[proposition], Automatic, Hold[opts]]

TypeTheoryAssumptions[proposition_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findAssumptions[HoldComplete[proposition], environment, Hold[opts]]


assumptionsFromOpenProof[TypeTheoryProof[data_Association], Hold[opts___]] := Module[
	{environment = data["Environment"], uParams = data["UniverseParameters"], goals = data["Goals"], maxItems},
	maxItems = Replace[OptionValue[TypeTheoryAssumptions, {opts}, MaxItems], Except[_Integer?Positive] -> 5];
	If[ goals === {},
		{},

		Take[
			Function[goalId,
				With[{current = currentGoal[data, goalId]},
					{needed = neededContext[current["Context"], current["Type"]]},
					{abstracted = makeDependentFunctionType[needed, Keys[needed], current["Type"]]},
					{
						(* Verify that abstracted closes this goal when applied to the needed local variables *)
						hId = freshFreeVariable[],
						implicationCore = coreImplication[abstracted, makeDependentFunctionType[needed, Keys[needed], current["Type"]]]
					},
					{
						proof = proveFromCore[environment, implicationCore, uParams, {TypeTheoryTactic["Introduce"], TypeTheoryTactic["Assumption"]}]
					},
					<|
						"Assumption" -> coreToTypeTheoryTerm[environment, <||>, abstracted],
						"Statement" -> coreToTypeTheoryTerm[environment, <||>, implicationCore],
						"Proof" -> proof,
						"Scope" -> "GoalHole",
						"Witness" -> None,
						"Method" -> "OpenGoalAbstraction",
						"Verified" -> ! FailureQ[proof]
					|>
				]
			] /@ goals,
			UpTo[maxItems]
		]
	]
]


SetAttributes[findAssumptions, HoldFirst]
findAssumptions[HoldComplete[proposition_], environmentSpec_, Hold[opts___]] := Module[
	{resolved, environment, coreStmt, uParams, methodOpt, timeBudget, maxItems, allowEquiv, includeOpen, llmEval, progressOpt,
	 alreadyProved, unpacked, varContext, varIds, bodyCore, rawCandidates = {}, deduped, totalCands, verified = {}, timedOut = {}, ranked},
	resolved = resolveProposition[proposition, environmentSpec];
	If[ FailureQ[resolved],
		resolved,

		environment = resolved["Environment"];
		coreStmt = resolved["CoreStatement"];
		uParams = resolved["UniverseParameters"];
		methodOpt = OptionValue[TypeTheoryAssumptions, {opts}, Method];
		timeBudget = Replace[OptionValue[TypeTheoryAssumptions, {opts}, TimeConstraint], Except[_?Positive] -> 15];
		maxItems = Replace[OptionValue[TypeTheoryAssumptions, {opts}, MaxItems], Except[_Integer?Positive] -> 5];
		allowEquiv = TrueQ[OptionValue[TypeTheoryAssumptions, {opts}, "EquivalentConditions"]];
		includeOpen = TrueQ[OptionValue[TypeTheoryAssumptions, {opts}, "IncludeOpen"]];
		llmEval = OptionValue[TypeTheoryAssumptions, {opts}, "LLMEvaluator"];
		progressOpt = OptionValue[TypeTheoryAssumptions, {opts}, ProgressReporting];

		Block[{$superfunctionScale = superfunctionScale[timeBudget]}, withSuperfunctionProgress["TypeTheoryAssumptions", progressOpt, timeBudget,
			(* If already provable, no extra assumptions are needed *)
			reportProgress["Checking whether proposition is already provable...", 0.08];
			alreadyProved = enhancedProveCore[environment, coreStmt, uParams, remainingBudget[budgetScaled[1.5]]];
			If[ ! FailureQ[alreadyProved],
				{},

				unpacked = peelLeadingDataBinders[environment, <||>, coreStmt];
				varContext = unpacked["Context"];
				varIds = unpacked["VariableIds"];
				bodyCore = unpacked["Body"];

				If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
					reportProgress["Running symbolic domain abduction...", 0.18];
					rawCandidates = Join[rawCandidates, abduceSymbolicDomain[environment, varContext, varIds, bodyCore, uParams]];
					If[ ! deadlineExceededQ[],
						reportProgress["Running tactic-residual and axiom-diff abduction...", 0.30];
						rawCandidates = Join[
							rawCandidates,
							abduceLemmaResiduals[environment, varContext, varIds, bodyCore, uParams],
							abduceAxiomDiff[environment, coreStmt, uParams]
						]
					];
					If[ ! deadlineExceededQ[],
						reportProgress["Running counterexample refinement and algebraic catalog...", 0.42];
						rawCandidates = Join[
							rawCandidates,
							abduceCounterexampleGuards[environment, varContext, varIds, bodyCore, coreStmt, uParams],
							abduceAlgebraicProperties[environment, coreStmt, uParams],
							abducePredicateGuards[environment, varContext, varIds, bodyCore, coreStmt, uParams],
							abduceComparisonGuards[environment, varContext, varIds, bodyCore]
						]
					]
				];

				If[ useLLMQ[methodOpt],
					reportProgress["Querying LLMFunction for candidate assumptions...", 0.50];
					rawCandidates = Join[rawCandidates, abduceViaLLM[environment, coreStmt, varContext, varIds, bodyCore, uParams, llmEval, remainingBudget[timeBudget]]]
				];

				(* Gate 1-3: Kernel proof, non-vacuity, non-triviality with progress & deadline guard *)
				deduped = SortBy[deduplicateRawAssumptionCandidates[rawCandidates], coreComplexity[#["CoreAssumption"]] &];
				totalCands = Length[deduped];
				MapIndexed[
					Function[{cand, idx},
						If[ ! deadlineExceededQ[] || verified === {},
							reportProgress[
								"Verifying assumption candidate " <> IntegerString[First[idx]] <> "/" <> IntegerString[totalCands] <> " in kernel...",
								0.55 + 0.35 * (First[idx] / Max[1, totalCands])
							];
							With[{res = verifyAndFilterAssumption[environment, coreStmt, varContext, varIds, bodyCore, uParams, cand, allowEquiv, includeOpen, Function[budgetScaled[2.5]]]},
								Which[
									AssociationQ[res], AppendTo[verified, res],
									MatchQ[res, Missing["TimedOut"]], AppendTo[timedOut, cand]
								]
							]
						]
					],
					deduped
				];

				(* Second pass: a candidate whose sufficiency proof ran out of time tries again with what is left of the budget *)
				MapIndexed[
					Function[{cand, idx},
						With[{left = Length[timedOut] - First[idx] + 1},
							If[ ! deadlineExceededQ[] && retryProofBudget[budgetScaled[2.5], left] > budgetScaled[2.5],
								reportProgress[
									"Retrying assumption candidate " <> IntegerString[First[idx]] <> "/" <> IntegerString[Length[timedOut]] <> " with more time...",
									0.90 + 0.05 * (First[idx] / Max[1, Length[timedOut]])
								];
								With[{res = verifyAndFilterAssumption[environment, coreStmt, varContext, varIds, bodyCore, uParams, cand, allowEquiv, includeOpen, Function[retryProofBudget[budgetScaled[2.5], left]]]},
									If[ AssociationQ[res],
										AppendTo[verified, res]
									]
								]
							]
						]
					],
					timedOut
				];

				(* Gate 4: Deduplication & Pareto weakness ranking *)
				reportProgress["Pruning and ranking verified assumptions...", 0.95];
				ranked = rankAndDeduplicateAssumptions[environment, varContext, varIds, uParams, verified];
				Take[ranked, UpTo[maxItems]]
			]
		]]
	]
]


(* Peel leading non-propositional universal binders (e.g. ForAll[{Typed[a, N], Typed[b, N]}, body]) *)
peelLeadingDataBinders[environment_, context_, term_] := Replace[weakHeadNormalForm[environment, context, term], {
	dependentFunctionType[name_, domain_, codomain_, binder_] /; ! TrueQ[Quiet @ propositionQ[environment, context, domain]] :> With[
		{id = freshFreeVariable[]},
		{extCtx = extendContext[context, id, name, domain, binder]},
		{rest = peelLeadingDataBinders[environment, extCtx, betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]]]},
		<|
			"Context" -> rest["Context"],
			"VariableIds" -> Prepend[rest["VariableIds"], id],
			"Body" -> rest["Body"]
		|>
	],
	_ :> <|"Context" -> context, "VariableIds" -> {}, "Body" -> term|>
}]


(* Split bodyCore into existing propositional premises and final consequent *)
splitPropositionalImplication[environment_, context_, term_] := Replace[weakHeadNormalForm[environment, context, term], {
	dependentFunctionType[name_, domain_, codomain_, binder_] /; TrueQ[Quiet @ propositionQ[environment, context, domain]] && looseBoundRange[codomain] == 0 :> With[
		{rest = splitPropositionalImplication[environment, context, codomain]},
		<|"Premises" -> Prepend[rest["Premises"], domain], "Consequent" -> rest["Consequent"]|>
	],
	_ :> <|"Premises" -> {}, "Consequent" -> term|>
}]


deduplicateRawAssumptionCandidates[candidates_List] := DeleteDuplicatesBy[candidates, Function[c, {c["Scope"], c["CoreAssumption"]}]]


(* Gates 1, 2, 3 for a single assumption candidate: the verified item, None when a gate rejects it, or
   Missing["TimedOut"] when its sufficiency proof ran out of time. proofBudget[] is that proof's time, reckoned when
   the proof starts. *)
verifyAndFilterAssumption[environment_, coreStmt_, varContext_, varIds_List, bodyCore_, uParams_List, cand_Association, allowEquiv_, includeOpen_, proofBudget_] := Module[
	{scope = cand["Scope"], coreA = literalArithmeticFolded[cand["CoreAssumption"]], method = cand["Method"],
	 targetBody, implCore, splitBody, proof, witness = None, isVacuous = False, isTrivial = False, equivCheck},

	(* Reject literal False or syntactically identical to body / whole statement *)
	If[ coreA === coreFalse[] || coreA === coreTrue[],
		None,

		targetBody = If[scope === "Local", bodyCore, coreStmt];
		If[ TrueQ[Quiet @ withKernelCaches[definitionallyEqualQ[environment, If[scope === "Local", varContext, <||>], coreA, targetBody]]],
			None,

			(* Reject if coreA contains targetBody as a top-level conjunct *)
			If[ MemberQ[flattenConjunctions[coreA], targetBody],
				None,

				(* Reject if bodyCore is H => C and coreA is literally C or implies C without using H *)
				splitBody = If[scope === "Local", splitPropositionalImplication[environment, varContext, bodyCore], <|"Premises" -> {}, "Consequent" -> coreStmt|>];
				If[ splitBody["Premises"] =!= {},
					With[{directCheck = makeDependentFunctionType[varContext, varIds, coreImplication[coreA, splitBody["Consequent"]]]},
						If[ coreA === splitBody["Consequent"] || ! FailureQ[enhancedProveCore[environment, directCheck, uParams, budgetScaled[0.4]]],
							isTrivial = True
						]
					]
				];
				If[ isTrivial,
					None,

					(* Build implication statement *)
					implCore = If[ scope === "Local",
						makeDependentFunctionType[varContext, varIds, coreImplication[coreA, bodyCore]],
						coreImplication[coreA, coreStmt]
					];

					(* Gate 2: Non-vacuity check *)
					{isVacuous, witness} = checkAssumptionNonVacuity[environment, varContext, varIds, coreA, scope, uParams];
					If[ isVacuous,
						None,

						(* Gate 1: Sufficiency (kernel proof of implication) *)
						proof = enhancedProveCore[environment, implCore, uParams, proofBudget[]];
						If[ FailureQ[proof] && ! includeOpen,
							If[ MatchQ[proof, Failure["TimedOut", _]], Missing["TimedOut"], None ],

							(* Gate 3: Non-triviality against semantic equivalence *)
							If[ ! FailureQ[proof],
								With[
									{
										revImpl = If[ scope === "Local",
											makeDependentFunctionType[varContext, varIds, coreImplication[bodyCore, coreA]],
											coreImplication[coreStmt, coreA]
										]
									},
									equivCheck = ! FailureQ[enhancedProveCore[environment, revImpl, uParams, budgetScaled[0.5]]];
									If[ equivCheck && (! allowEquiv || coreComplexity[coreA] >= coreComplexity[targetBody]),
										isTrivial = True
									]
								]
							];
							If[ isTrivial,
								None,

								Join[
									<|
										"Assumption" -> coreToTypeTheoryTerm[environment, If[scope === "Local", varContext, <||>], coreA],
										"Statement" -> coreToTypeTheoryTerm[environment, <||>, implCore],
										"Proof" -> If[FailureQ[proof], None, proof],
										"Witness" -> witness,
										"Scope" -> scope,
										"Method" -> method,
										"Verified" -> ! FailureQ[proof]
									|>,
									(* an open assumption has the evidence of the instances where it was found, in place of a proof *)
									If[ FailureQ[proof] && KeyExistsQ[Lookup[cand, "Extra", <||>], "Evidence"],
										<|"Evidence" -> cand["Extra"]["Evidence"]|>,
										<||>
									],
									<|
										"CoreAssumption" -> coreA,
										"Complexity" -> coreComplexity[coreA],
										"Extra" -> Lookup[cand, "Extra", <||>]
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

(* the term with each sum and product of two numbers the number it computes to, as the 0 + 1 <= c a domain's bound gives
   read 1 <= c *)
literalArithmeticFolded[term_] := ReplaceRepeated[term, {
	application[application[constantReference[HoldComplete[Plus], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{sum = Construct[naturalLiteral, a + b]}, sum /; True],
	application[application[constantReference[HoldComplete[Times], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{product = Construct[naturalLiteral, a b]}, product /; True]
}]

flattenConjunctions[application[application[constantReference[HoldComplete[And], _], a_], b_]] := Join[flattenConjunctions[a], flattenConjunctions[b]]
flattenConjunctions[other_] := {other}

(* Check non-vacuity: reject if Not[Exists[xs, A]] (or Not[A]) is provable; certify witness if possible *)
checkAssumptionNonVacuity[environment_, varContext_, varIds_List, coreA_, "Local", uParams_List] := Module[{exCore, witProof, refProof},
	If[ varIds === {},
		checkAssumptionNonVacuity[environment, <||>, {}, coreA, "Global", uParams],

		exCore = wrapExistentialsCore[varContext, varIds, coreA];
		If[ exCore === None,
			{False, None},

			witProof = enhancedProveCore[environment, exCore, uParams, budgetScaled[0.8]];
			If[ ! FailureQ[witProof],
				{False, extractWitnessFromProof[environment, exCore, witProof]},

				refProof = enhancedProveCore[environment, coreNegation[environment, exCore], uParams, budgetScaled[0.5]];
				{! FailureQ[refProof], None}
			]
		]
	]
]
checkAssumptionNonVacuity[environment_, _, _, coreA_, "Global", uParams_List] := Module[{refProof},
	refProof = enhancedProveCore[environment, coreNegation[environment, coreA], uParams, budgetScaled[0.6]];
	{! FailureQ[refProof], None}
]

wrapExistentialsCore[context_, {}, body_] := body
wrapExistentialsCore[context_, {id_, rest___}, body_] := Module[{inner, entry = context[id]},
	inner = wrapExistentialsCore[context, {rest}, body];
	If[ inner === None,
		None,
		coreExists[entry["Type"], entry["Name"], abstractFreeVariable[inner, id], {1}]
	]
]


(* Gate 4: Deduplication and Pareto weakness ranking *)
rankAndDeduplicateAssumptions[environment_, varContext_, varIds_List, uParams_List, items_List] := Module[
	{localItems, globalItems, rankedLocal, rankedGlobal},
	localItems = Select[items, #["Scope"] === "Local" &];
	globalItems = Select[items, #["Scope"] =!= "Local" &];
	rankedLocal = paretoRankGroup[environment, varContext, varIds, uParams, localItems, True];
	rankedGlobal = paretoRankGroup[environment, <||>, {}, uParams, globalItems, False];
	KeyDrop[#, {"CoreAssumption", "Complexity", "Extra"}] & /@ Join[rankedLocal, rankedGlobal]
]

paretoRankGroup[environment_, varContext_, varIds_List, uParams_List, items_List, isLocal_] := Module[
	{n = Length[items], impliesMatrix, dedupIndices, dominatedCounts, kept},
	If[ n <= 1,
		items,

		impliesMatrix = Table[
			If[ i === j,
				True,
				With[
					{
						aI = First[Drop[items, i - 1]]["CoreAssumption"],
						aJ = First[Drop[items, j - 1]]["CoreAssumption"]
					},
					With[
						{
							impl = If[ isLocal,
								makeDependentFunctionType[varContext, varIds, coreImplication[aI, aJ]],
								coreImplication[aI, aJ]
							]
						},
						! FailureQ[enhancedProveCore[environment, impl, uParams, budgetScaled[0.8]]]
					]
				]
			],
			{i, n},
			{j, n}
		];
		(* Deduplicate mutually equivalent items, keeping the syntactically simplest *)
		dedupIndices = Fold[
			Function[{chosen, idx},
				With[
					{
						equivIdx = SelectFirst[chosen, Function[c,
							First[Drop[First[Drop[impliesMatrix, idx - 1]], c - 1]] &&
							First[Drop[First[Drop[impliesMatrix, c - 1]], idx - 1]]
						], None]
					},
					If[ equivIdx === None,
						Append[chosen, idx],
						If[ First[Drop[items, idx - 1]]["Complexity"] < First[Drop[items, equivIdx - 1]]["Complexity"],
							Append[DeleteCases[chosen, equivIdx], idx],
							chosen
						]
					]
				]
			],
			{},
			Range[n]
		];
		(* Score each survivor by how many other survivors strictly dominate (are strictly weaker than) it; a tie goes to
		   the earlier candidate, as SortBy would otherwise order tied items by their whole expressions, whose proofs name
		   environment stores by counters that differ from session to session *)
		kept = Function[idx,
			With[
				{
					item = First[Drop[items, idx - 1]],
					domCount = Count[dedupIndices, Function[other,
						other =!= idx &&
						First[Drop[First[Drop[impliesMatrix, idx - 1]], other - 1]] &&
						! First[Drop[First[Drop[impliesMatrix, other - 1]], idx - 1]]
					]]
				},
				{domCount, item["Complexity"], If[item["Witness"] =!= None, 0, 1], idx, item}
			]
		] /@ dedupIndices;
		Last /@ SortBy[kept, Most]
	]
]


(* --- Assumption Engine E1: Symbolic Domain Abduction (Reduce / Resolve + finite-failure tail scan) --- *)
abduceSymbolicDomain[environment_, varContext_, varIds_List, bodyCore_, uParams_List] := Module[
	{domains, wlVars, wlVarMap, wlCond, domCond, reduced, rawWlCandidates = {}, badVals, maxBad, nVar},
	If[ varIds === {},
		{},

		domains = AssociationMap[Function[id, numberDomainExtended[environment, varContext, varContext[id]["Type"]]], varIds];
		If[ ! AllTrue[Values[domains], # =!= None &],
			{},

			wlVars = Table[Subscript[\[FormalX], k], {k, Length[varIds]}];
			wlVarMap = AssociationThread[varIds, wlVars];
			wlCond = corePropToWolfram[environment, varContext, wlVarMap, bodyCore];
			If[ wlCond === $Failed,
				{},

				domCond = And @@ MapThread[Function[{v, d}, If[d === NonNegativeIntegers, v >= 0, True]], {wlVars, Values[domains]}];
				With[{wlDomain = If[MemberQ[Values[domains], Rationals], Reals, Integers]},
					reduced = TimeConstrained[Quiet @ Reduce[domCond && wlCond, wlVars, wlDomain], budgetScaled[2], $Aborted];
					If[ (reduced === $Aborted || MatchQ[reduced, _Reduce] || ! FreeQ[reduced, _C]) && wlDomain === Integers,
						reduced = TimeConstrained[Quiet @ Reduce[domCond && wlCond, wlVars, Reals], budgetScaled[2], $Aborted]
					]
				];
				If[ reduced =!= $Aborted && reduced =!= False && reduced =!= True && ! MatchQ[reduced, _Reduce],
					With[{simplified = TimeConstrained[Quiet @ Simplify[reduced, domCond], budgetScaled[1.5], reduced]},
						rawWlCandidates = Join[
							rawWlCandidates,
							If[simplified =!= reduced && simplified =!= True && simplified =!= False, {simplified}, {}],
							extractRegionsFromReduce[reduced, wlVars, Values[domains]]
						]
					]
				];

				(* Also handle 1-variable non-algebraic/exponential predicates over NonNegativeIntegers (e.g. n^2 <= 2^n) *)
				If[ Length[varIds] === 1 && First[Values[domains]] === NonNegativeIntegers,
					nVar = First[wlVars];
					badVals = Select[Range[0, 20], Function[k, ! TrueQ[Quiet[ReplaceAll[wlCond, nVar -> k]]]]];
					If[ badVals =!= {} && Length[badVals] <= 5,
						maxBad = Max[badVals];
						If[ AllTrue[Range[maxBad + 1, maxBad + 10], Function[k, TrueQ[Quiet[ReplaceAll[wlCond, nVar -> k]]]]],
							rawWlCandidates = Join[rawWlCandidates, {
								And @@ ((nVar != #) & /@ badVals),
								(maxBad + 1) <= nVar
							}]
						]
					]
				];

				(* Convert candidate WL formulas back into core TypeTheory terms *)
				DeleteCases[
					Function[wlFormula,
						With[{coreCand = wolframCondToCore[environment, varContext, AssociationThread[wlVars, varIds], domains, wlFormula]},
							If[ coreCand === $Failed,
								None,
								<|"Scope" -> "Local", "CoreAssumption" -> coreCand, "Method" -> "SymbolicDomain"|>
							]
						]
					] /@ DeleteDuplicates[rawWlCandidates],
					None
				]
			]
		]
	]
]

numberDomainExtended[environment_, context_, type_] := Which[
	naturalNumberTypeQ[environment, context, type], NonNegativeIntegers,
	integerTypeQ[environment, type], Integers,
	rationalTypeQ[environment, type], Rationals,
	True, None
]

(* Extract clean candidate conditions from Reduce output, stripping redundant nonnegativity domain guards *)
extractRegionsFromReduce[reduced_, wlVars_List, domains_List] := Module[{expanded, cleaned, disjuncts, candidates = {}},
	expanded = Quiet[LogicalExpand[congruenceSolutions[reduced]]];
	cleaned = stripDomainGuards[expanded, wlVars, domains];
	If[ cleaned =!= True && cleaned =!= False,
		AppendTo[candidates, cleaned]
	];
	disjuncts = If[MatchQ[cleaned, _Or], List @@ cleaned, {cleaned}];
	Scan[
		Function[branch,
			With[{simp = stripDomainGuards[branch, wlVars, domains]},
				If[ simp =!= True && simp =!= False,
					AppendTo[candidates, simp];
					(* Also try each individual conjunct of a branch (e.g. b <= a from a > 0 && b <= a) *)
					If[ MatchQ[simp, _And],
						Scan[
							Function[conj,
								If[conj =!= True && conj =!= False, AppendTo[candidates, conj]]
							],
							List @@ simp
						]
					];
					(* Also generate clean variants like c != 0 alongside c >= 1 over NonNegativeIntegers *)
					Replace[simp, {
						(v_ >= 1 | 1 <= v_ | v_ > 0 | 0 < v_) /; MemberQ[wlVars, v] :> (AppendTo[candidates, v != 0]; AppendTo[candidates, 1 <= v]),
						(v_ != 0) /; MemberQ[wlVars, v] :> AppendTo[candidates, 1 <= v]
					}]
				]
			]
		],
		disjuncts
	];
	DeleteDuplicates[candidates]
]

(* A solution with a parameter, v == a C[k] + b over the integers, is the congruence Mod[v, a] == Mod[b, a], the condition
   it states with no parameter: 2 Quotient[n, 2] == n holds where n == 2 C[1], that is where Mod[n, 2] == 0. The
   parameter's own conditions, Element[C[k], Integers] and its bounds, go with it; a parameter met in any other way is
   left, and its candidate fails to translate. *)
congruenceSolutions[expression_] := Fold[
	Function[{current, parameter}, With[
		{
			converted = ReplaceAll[current, {
				Equal[v_, right_] /; FreeQ[v, parameter] && parametricLinearQ[right, parameter] :>
					With[{modulus = Abs[Coefficient[right, parameter]], offset = ReplaceAll[right, parameter -> 0]}, Mod[v, modulus] == Mod[offset, modulus]],
				Element[parameter, Integers] -> True,
				condition : (_Inequality | _LessEqual | _Less | _GreaterEqual | _Greater) /; ! FreeQ[condition, parameter] -> True
			}]
		},
		If[FreeQ[converted, parameter], converted, current]
	]],
	expression,
	DeleteDuplicates[Cases[expression, C[_Integer], {0, Infinity}]]
]

(* a C[k] + b with a a nonzero integer and b an integer *)
parametricLinearQ[right_, parameter_] := With[{coefficient = Coefficient[right, parameter]},
	IntegerQ[coefficient] && coefficient =!= 0 && IntegerQ[ReplaceAll[right, parameter -> 0]] && Expand[right - coefficient parameter - ReplaceAll[right, parameter -> 0]] === 0
]

stripDomainGuards[expr_, wlVars_List, domains_List] := stripDomainGuardsStep[expr, Pick[wlVars, domains, NonNegativeIntegers]]

stripDomainGuardsStep[And[parts__], natVars_List] := With[
	{kept = Select[stripDomainGuardsStep[#, natVars] & /@ {parts}, Function[p, p =!= True && ! redundantNatGuardQ[p, natVars]]]},
	Replace[kept, {{} -> True, {one_} :> one, many_ :> And @@ many}]
]
stripDomainGuardsStep[Or[parts__], natVars_List] := Or @@ (stripDomainGuardsStep[#, natVars] & /@ {parts})
stripDomainGuardsStep[Inequality[0, LessEqual, v_, LessEqual, hi_], natVars_List] /; MemberQ[natVars, v] := (v <= hi)
stripDomainGuardsStep[Inequality[0, LessEqual, v_, Less, hi_], natVars_List] /; MemberQ[natVars, v] := (v < hi)
stripDomainGuardsStep[Inequality[lo_, LessEqual, v_, LessEqual, hi_], _] := (lo <= v && v <= hi)
stripDomainGuardsStep[Inequality[lo_, Less, v_, LessEqual, hi_], _] := (lo < v && v <= hi)
stripDomainGuardsStep[Inequality[lo_, LessEqual, v_, Less, hi_], _] := (lo <= v && v < hi)
stripDomainGuardsStep[Inequality[lo_, Less, v_, Less, hi_], _] := (lo < v && v < hi)
stripDomainGuardsStep[other_, natVars_List] := If[redundantNatGuardQ[other, natVars], True, other]

redundantNatGuardQ[v_ >= 0, natVars_List] := MemberQ[natVars, v]
redundantNatGuardQ[0 <= v_, natVars_List] := MemberQ[natVars, v]
redundantNatGuardQ[Element[_, Integers | Reals], _] := True
redundantNatGuardQ[_, _] := False


(* Core proposition -> Wolfram Language expression (extended over N, Z, Q) *)
corePropToWolfram[environment_, context_, varMap_Association, term_] := Replace[term, {
	application[application[application[constantReference[HoldComplete[Equal], _], type_], l_], r_] /; numberDomainExtended[environment, context, type] =!= None :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL == wlR]
		],
	application[application[constantReference[HoldComplete[LessEqual], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL <= wlR]
		],
	application[application[constantReference[HoldComplete[Less], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL < wlR]
		],
	application[application[constantReference[HoldComplete[rel : "integerLessEqual" | "integerLess" | "integerGreaterEqual" | "integerGreater" | "rationalLessEqual" | "rationalLess"], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[rel, {
					"integerLessEqual" | "rationalLessEqual" :> wlL <= wlR,
					"integerLess" | "rationalLess" :> wlL < wlR,
					"integerGreaterEqual" :> wlL >= wlR,
					"integerGreater" :> wlL > wlR
				}]
			]
		],
	application[application[constantReference[HoldComplete[And], _], l_], r_] :>
		With[{wlL = corePropToWolfram[environment, context, varMap, l], wlR = corePropToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL && wlR]
		],
	application[application[constantReference[HoldComplete[Or], _], l_], r_] :>
		With[{wlL = corePropToWolfram[environment, context, varMap, l], wlR = corePropToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL || wlR]
		],
	constantReference[HoldComplete[True], _] :> True,
	constantReference[HoldComplete[False], _] :> False,
	dependentFunctionType[_, premise_, constantReference[HoldComplete[False], _], _] :>
		With[{wlP = corePropToWolfram[environment, context, varMap, premise]},
			If[wlP === $Failed, $Failed, Not[wlP]]
		],
	dependentFunctionType[_, premise_, codomain_, _] /; looseBoundRange[codomain] == 0 :>
		With[{wlP = corePropToWolfram[environment, context, varMap, premise], wlC = corePropToWolfram[environment, context, varMap, codomain]},
			If[wlP === $Failed || wlC === $Failed, $Failed, Implies[wlP, wlC]]
		],
	(* where a search evaluates instances, a predicate named by a function of the language, as PrimeQ, by its name *)
	other_ /; TrueQ[$namedCalls] && namedCallQ[other] :> namedCallOf[environment, context, varMap, other],
	other_ :> With[{reduced = weakHeadNormalForm[environment, context, other]},
		If[reduced =!= other, corePropToWolfram[environment, context, varMap, reduced], $Failed]
	]
}]

coreExprToWolfram[environment_, context_, varMap_Association, term_] := Replace[term, {
	freeVariable[id_] /; KeyExistsQ[varMap, id] :> varMap[id],
	constantReference[name_, _] /; KeyExistsQ[varMap, name] :> varMap[name],
	naturalLiteral[n_Integer] :> n,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], a_] :>
		With[{w = coreExprToWolfram[environment, context, varMap, a]}, If[w === $Failed, $Failed, w + 1]],
	application[application[constantReference[HoldComplete[op : Plus | Times | Power | Subtract], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[op, {Plus :> wlL + wlR, Times :> wlL * wlR, Power :> wlL ^ wlR, Subtract :> Max[wlL - wlR, 0]}]
			]
		],
	application[application[constantReference[HoldComplete[op : "integerAddition" | "integerMultiplication" | "integerSubtraction" | "integerPower" | "rationalAddition" | "rationalMultiplication" | "rationalSubtraction" | "rationalDivision"], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[op, {
					"integerAddition" | "rationalAddition" :> wlL + wlR,
					"integerMultiplication" | "rationalMultiplication" :> wlL * wlR,
					"integerSubtraction" | "rationalSubtraction" :> wlL - wlR,
					"integerPower" :> wlL ^ wlR,
					"rationalDivision" :> wlL / wlR
				}]
			]
		],
	application[constantReference[HoldComplete["integerNegation" | "rationalNegation"], _], a_] :>
		With[{w = coreExprToWolfram[environment, context, varMap, a]}, If[w === $Failed, $Failed, -w]],
	application[constantReference[HoldComplete["integerOfNatural" | "rationalOfInteger"], _], a_] :>
		coreExprToWolfram[environment, context, varMap, a],
	(* the remainder, the quotient and the modular power, of natural numbers or integers, as the libraries define them
	   at a divisor 0: Mod[n, 0] is n, Quotient[n, 0] is 0 *)
	application[application[constantReference[HoldComplete[op : Mod | Quotient | "integerMod" | "integerQuotient"], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[op, {Mod | "integerMod" :> remainderOf[wlL, wlR], Quotient | "integerQuotient" :> quotientOf[wlL, wlR]}]
			]
		],
	application[application[application[constantReference[HoldComplete[PowerMod | "integerPowerMod"], _], a_], n_], m_] :>
		With[{wlA = coreExprToWolfram[environment, context, varMap, a], wlN = coreExprToWolfram[environment, context, varMap, n], wlM = coreExprToWolfram[environment, context, varMap, m]},
			If[MemberQ[{wlA, wlN, wlM}, $Failed], $Failed, powerModOf[wlA, wlN, wlM]]
		],
	(* where a search evaluates instances, a function of the language by its name, and a definition by its value *)
	other_ /; TrueQ[$namedCalls] :> instanceExpression[environment, context, varMap, other],
	_ :> $Failed
}]

(* the libraries' remainder, quotient and modular power, which differ from the Wolfram Language's at a divisor 0 only:
   Mod and the others where the divisor is a number other than 0, and inert where it is a variable, so that an instance
   search's divisor 0, put in after the translation, still gets the libraries' value *)
remainderOf[n_, 0] := n
remainderOf[n_, m_Integer] := Mod[n, m]
quotientOf[_, 0] := 0
quotientOf[n_, m_Integer] := Quotient[n, m]
powerModOf[a_, n_, 0] := a^n
powerModOf[a_Integer, n_Integer, m_Integer] := PowerMod[a, n, m]

(* Named calls, made where instanceSearch sets $namedCalls: a constant named by a function of the Wolfram Language that
   computes on numbers, a built-in of $evaluatedByName or a symbol with definitions of its own, as PureMath's CongruentQ,
   is namedCall[HoldComplete[f]][arguments], which stays as it is until the search puts numbers in and calls f. So a
   search tests a constant by the function it is named by, the conformance the plan asks for, and the kernel decides
   each instance it keeps. The built-ins whose meaning in the libraries differs at an edge, as Mod at a divisor 0, are
   translated by their meaning above instead. *)
$namedCalls = False

$evaluatedByName = HoldComplete /@ Unevaluated[{PrimeQ, EvenQ, OddQ, GCD, LCM, Factorial, Binomial, EulerPhi, PrimePi, Fibonacci, CoprimeQ, SquareFreeQ}]

evaluatedByNameQ[HoldComplete[symbol_Symbol]] := MemberQ[$evaluatedByName, HoldComplete[symbol]] ||
	(Context[Unevaluated[symbol]] =!= "System`" && DownValues[Unevaluated[symbol]] =!= {})
evaluatedByNameQ[_] := False

namedCallQ[term_] := MatchQ[applicationSpine[term], {constantReference[name_HoldComplete, _], {__}} /; evaluatedByNameQ[name]]

namedCallOf[environment_, context_, varMap_, term_] := Replace[applicationSpine[term], {
	{constantReference[name_HoldComplete, _], arguments_List} :> With[{values = Map[Function[argument, coreExprToWolfram[environment, context, varMap, argument]], arguments]},
		If[MemberQ[values, $Failed], $Failed, namedCall[name] @@ values]
	],
	_ -> $Failed
}]

(* a term of a search's instance: a named call, or the value of a definition, one step of reduction at a time *)
instanceExpression[environment_, context_, varMap_, term_] := If[ namedCallQ[term],
	namedCallOf[environment, context, varMap, term],
	With[{reduced = weakHeadNormalForm[environment, context, term]},
		If[reduced =!= term, coreExprToWolfram[environment, context, varMap, reduced], $Failed]
	]
]


(* Wolfram Language condition -> core TypeTheory proposition *)
wolframCondToCore[environment_, context_, revVarMap_Association, domains_Association, cond_] := Module[{primaryDomain},
	primaryDomain = If[ MemberQ[Values[domains], Rationals],
		Rationals,
		If[MemberQ[Values[domains], Integers], Integers, NonNegativeIntegers]
	];
	wlCondToCoreIn[environment, revVarMap, primaryDomain, cond]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, True] := coreTrue[]
wlCondToCoreIn[environment_, revVarMap_, domain_, False] := coreFalse[]
wlCondToCoreIn[environment_, revVarMap_, domain_, Not[p_]] := With[{cp = wlCondToCoreIn[environment, revVarMap, domain, p]},
	If[cp === $Failed, $Failed, coreNegation[environment, cp]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, And[a_, b__]] := With[
	{parts = wlCondToCoreIn[environment, revVarMap, domain, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreConjunction, parts]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, Or[a_, b__]] := With[
	{parts = wlCondToCoreIn[environment, revVarMap, domain, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreDisjunction, parts]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, Equal[a_, b_]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, domain, a], cb = wlExprToCoreIn[environment, revVarMap, domain, b]},
	If[ca === $Failed || cb === $Failed, $Failed, coreEquality[domainTypeCore[domain], ca, cb, {1}]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, Unequal[a_, b_]] := With[
	{eq = wlCondToCoreIn[environment, revVarMap, domain, Equal[a, b]]},
	If[eq === $Failed, $Failed, coreNegation[environment, eq]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, LessEqual[a_, b_]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, domain, a], cb = wlExprToCoreIn[environment, revVarMap, domain, b]},
	If[ca === $Failed || cb === $Failed, $Failed, domainLessEqualCore[domain, ca, cb]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, GreaterEqual[a_, b_]] := wlCondToCoreIn[environment, revVarMap, domain, LessEqual[b, a]]
wlCondToCoreIn[environment_, revVarMap_, domain_, Less[a_, b_]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, domain, a], cb = wlExprToCoreIn[environment, revVarMap, domain, b]},
	If[ca === $Failed || cb === $Failed, $Failed, domainLessCore[domain, ca, cb]]
]
wlCondToCoreIn[environment_, revVarMap_, domain_, Greater[a_, b_]] := wlCondToCoreIn[environment, revVarMap, domain, Less[b, a]]
wlCondToCoreIn[_, _, _, _] := $Failed

domainTypeCore[NonNegativeIntegers] := coreNaturals[]
domainTypeCore[Integers] := coreIntegers[]
domainTypeCore[Rationals] := coreRationals[]

domainLessEqualCore[NonNegativeIntegers, a_, b_] := coreNaturalLessEqual[a, b]
domainLessEqualCore[Integers, a_, b_] := coreIntegerLessEqual[a, b]
domainLessEqualCore[Rationals, a_, b_] := makeApplication[coreConstant[HoldComplete["rationalLessEqual"]], {a, b}]

domainLessCore[NonNegativeIntegers, a_, b_] := coreNaturalLessEqual[coreNaturalPlus[a, naturalLiteral[1]], b]
domainLessCore[Integers, a_, b_] := coreIntegerLess[a, b]
domainLessCore[Rationals, a_, b_] := makeApplication[coreConstant[HoldComplete["rationalLess"]], {a, b}]

wlExprToCoreIn[environment_, revVarMap_Association, domain_, v_] /; KeyExistsQ[revVarMap, v] := Replace[revVarMap[v], {
	id_Integer :> freeVariable[id],
	name_HoldComplete :> coreConstant[name]
}]
wlExprToCoreIn[_, _, NonNegativeIntegers, n_Integer?NonNegative] := naturalLiteral[n]
wlExprToCoreIn[_, _, Integers, n_Integer] := coreIntegerLiteral[n]
wlExprToCoreIn[_, _, Rationals, n_Integer] := Construct[application, coreConstant[HoldComplete["rationalOfInteger"]], coreIntegerLiteral[n]]
wlExprToCoreIn[environment_, revVarMap_, NonNegativeIntegers, Plus[a_, b__]] := Module[{terms, pos, neg},
	terms = {a, b};
	If[ AllTrue[terms, ! MatchQ[#, _Integer?Negative | Times[_Integer?Negative, __]] &],
		With[{parts = wlExprToCoreIn[environment, revVarMap, NonNegativeIntegers, #] & /@ terms},
			If[MemberQ[parts, $Failed], $Failed, Fold[coreNaturalPlus, parts]]
		],
		$Failed
	]
]
wlExprToCoreIn[environment_, revVarMap_, Integers, Plus[a_, b__]] := With[
	{parts = wlExprToCoreIn[environment, revVarMap, Integers, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreIntegerAddition, parts]]
]
wlExprToCoreIn[environment_, revVarMap_, NonNegativeIntegers, Times[a_, b__]] := With[
	{parts = wlExprToCoreIn[environment, revVarMap, NonNegativeIntegers, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreNaturalTimes, parts]]
]
wlExprToCoreIn[environment_, revVarMap_, Integers, Times[-1, x_]] := With[
	{cx = wlExprToCoreIn[environment, revVarMap, Integers, x]},
	If[cx === $Failed, $Failed, coreIntegerNegation[cx]]
]
wlExprToCoreIn[environment_, revVarMap_, Integers, Times[a_, b__]] := With[
	{parts = wlExprToCoreIn[environment, revVarMap, Integers, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreIntegerMultiplication, parts]]
]
wlExprToCoreIn[environment_, revVarMap_, NonNegativeIntegers, Power[a_, k_Integer?NonNegative]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, NonNegativeIntegers, a]},
	If[ca === $Failed, $Failed, coreNaturalPower[ca, naturalLiteral[k]]]
]
(* the remainder by a number, where the environment declares it: Mod of natural numbers, "integerMod" of integers *)
wlExprToCoreIn[environment_, revVarMap_, domain : NonNegativeIntegers | Integers, Mod[a_, m_Integer?Positive]] := With[
	{
		ca = wlExprToCoreIn[environment, revVarMap, domain, a],
		cm = wlExprToCoreIn[environment, revVarMap, domain, m],
		name = If[domain === NonNegativeIntegers, HoldComplete[Mod], HoldComplete["integerMod"]]
	},
	If[ca === $Failed || cm === $Failed || ! constantDeclaredQ[environment, name], $Failed, makeApplication[coreConstant[name], {ca, cm}]]
]
wlExprToCoreIn[_, _, _, _] := $Failed


(* --- Assumption Engine E2: Tactic-Residual & Environment Lemma Abduction --- *)
abduceLemmaResiduals[environment_, varContext_, varIds_List, bodyCore_, uParams_List] := Module[
	{initProof, introduced, data, goal, current, goalHead, matchingLemmas, results = {}},
	initProof = newProofState[environment, makeDependentFunctionType[varContext, varIds, bodyCore], uParams];
	introduced = introduceAll[initProof];
	If[ FailureQ[introduced] || goalsClosedQ[introduced],
		{},

		data = First[introduced];
		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		goalHead = conclusionName[weakHeadNormalForm[environment, current["Context"], current["Type"]]];
		matchingLemmas = Select[
			environmentNames[environment],
			Function[name,
				With[{rec = constantRecord[environment, name]},
					rec["Kind"] === "Theorem" && conclusionName[rec["Type"]] === goalHead
				]
			]
		];
		(* Try applying up to 12 matching theorems within 2s; collect single simpler remaining subgoals *)
		TimeConstrained[
			Scan[
				Function[lemmaName,
					With[{applied = Quiet @ catchKernelFailure[Replace[lemmaName, HoldComplete[sym_] :> TypeTheoryTactic["Apply", sym][introduced]]]},
						If[ MatchQ[applied, _TypeTheoryProof] && ! goalsClosedQ[applied],
							With[{remaining = dischargeEasySubgoals[applied]},
								If[ MatchQ[remaining, _TypeTheoryProof] && Length[First[remaining]["Goals"]] === 1,
									With[{remData = First[remaining]},
										{remGoal = currentGoal[remData, First[remData["Goals"]]]},
										If[ SubsetQ[varIds, mentionedFreeVariables[remGoal["Type"]]] && coreComplexity[remGoal["Type"]] < coreComplexity[bodyCore],
											AppendTo[results, <|"Scope" -> "Local", "CoreAssumption" -> remGoal["Type"], "Method" -> "LemmaResidual", "Extra" -> <|"Lemma" -> nameToKey[lemmaName]|>|>]
										]
									]
								]
							]
						]
					]
				],
				Take[Reverse[matchingLemmas], UpTo[12]]
			],
			budgetScaled[2.0]
		];
		results
	]
]

dischargeEasySubgoals[proof_TypeTheoryProof] := Module[{data = First[proof], currentProof = proof},
	(* Try closing each goal with Assumption or Reflexivity or Decide; keep unsolved ones *)
	Do[
		If[ ! MatchQ[currentProof, _TypeTheoryProof] || goalsClosedQ[currentProof],
			Break[]
		];
		With[
			{
				attempt = SelectFirst[
					{
						Quiet @ catchKernelFailure[TypeTheoryTactic["Assumption"][currentProof]],
						Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][currentProof]],
						Quiet @ catchKernelFailure[TypeTheoryTactic["Decide"][currentProof]]
					},
					Function[r, MatchQ[r, _TypeTheoryProof]],
					Failure["None", <||>]
				]
			},
			If[ MatchQ[attempt, _TypeTheoryProof],
				currentProof = attempt,
				Break[]
			]
		],
		{Length[data["Goals"]]}
	];
	currentProof
]


(* --- Assumption Engine E3: Axiom Diff (e.g. excludedMiddle in Constructive) --- *)
abduceAxiomDiff[environment_, coreStmt_, uParams_List] := Module[{results = {}, emCore, pId, pCtx},
	If[ ! constantDeclaredQ[environment, HoldComplete["excludedMiddle"]] && constantDeclaredQ[environment, HoldComplete[Or]] && constantDeclaredQ[environment, HoldComplete[Not]],
		pId = freshFreeVariable[];
		pCtx = extendContext[<||>, pId, HoldComplete["p"], universeSort[0], "Explicit"];
		emCore = makeDependentFunctionType[pCtx, {pId}, coreDisjunction[freeVariable[pId], coreNegation[environment, freeVariable[pId]]]];
		AppendTo[results, <|
			"Scope" -> "Global",
			"CoreAssumption" -> emCore,
			"Method" -> "AxiomDiff",
			"Extra" -> <|"AxiomName" -> "excludedMiddle"|>
		|>]
	];
	results
]


(* --- Assumption Engine E4: Counterexample-Guided Refinement (CEGAR) --- *)
abduceCounterexampleGuards[environment_, varContext_, varIds_List, bodyCore_, coreStmt_, uParams_List] := Module[
	{negCore, ceProof, ceAssoc, results = {}},
	If[ varIds === {},
		{},

		negCore = coreNegation[environment, coreStmt];
		ceProof = Quiet @ catchKernelFailure[proveFromCore[environment, negCore, uParams, {TypeTheoryTactic["Counterexample"]}]];
		If[ FailureQ[ceProof],
			{},

			ceAssoc = extractCounterexampleFromProof[environment, coreStmt, ceProof];
			If[ ! AssociationQ[ceAssoc],
				{},

				(* For each variable in the counterexample, propose x != val and (if N) val + 1 <= x *)
				KeyValueMap[
					Function[{vName, val},
						With[{id = SelectFirst[varIds, Function[k, nameToKey[varContext[k]["Name"]] === vName], None]},
							If[ id =!= None && IntegerQ[val],
								With[{dom = numberDomainExtended[environment, varContext, varContext[id]["Type"]]},
									If[ dom === NonNegativeIntegers && val >= 0,
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreNegation[environment, coreEquality[coreNaturals[], freeVariable[id], naturalLiteral[val], {1}]],
											"Method" -> "CounterexampleRefinement"
										|>];
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreNaturalLessEqual[naturalLiteral[val + 1], freeVariable[id]],
											"Method" -> "CounterexampleRefinement"
										|>]
									];
									If[ dom === Integers,
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreNegation[environment, coreEquality[coreIntegers[], freeVariable[id], coreIntegerLiteral[val], {1}]],
											"Method" -> "CounterexampleRefinement"
										|>];
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreIntegerLessEqual[coreIntegerLiteral[val + 1], freeVariable[id]],
											"Method" -> "CounterexampleRefinement"
										|>]
									]
								]
							]
						]
					],
					ceAssoc
				];
				results
			]
		]
	]
]


(* --- Assumption Engine E5: Algebraic Property Catalog Abduction --- *)
abduceAlgebraicProperties[environment_, coreStmt_, uParams_List] := Module[
	{mentioned, opAxioms, singletons = {}, pairs = {}, workingSingletons},
	mentioned = DeleteDuplicates[Cases[coreStmt, constantReference[name_, _] :> name, {0, Infinity}]];
	opAxioms = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && ! MemberQ[$standardAxiomNames, name] && ! MatchQ[weakHeadNormalForm[environment, <||>, rec["Type"]], _universeSort]
		]
	]];
	If[ opAxioms === {},
		{},

		singletons = Catenate[algebraicPropertiesForConstant[environment, #] & /@ opAxioms];
		(* Check if any singleton already proves coreStmt; if not, also generate pairs *)
		workingSingletons = Select[singletons, Function[cand,
			! FailureQ[enhancedProveCore[environment, coreImplication[cand["CoreAssumption"], coreStmt], uParams, budgetScaled[0.8]]]
		]];
		If[ workingSingletons =!= {},
			workingSingletons,

			pairs = If[ Length[singletons] >= 2,
				Function[pair,
					<|
						"Scope" -> "Global",
						"CoreAssumption" -> coreConjunction[First[pair]["CoreAssumption"], Last[pair]["CoreAssumption"]],
						"Method" -> "AlgebraicCatalog"
					|>
				] /@ Take[Subsets[singletons, {2}], UpTo[15]],
				{}
			];
			Join[singletons, pairs]
		]
	]
]

algebraicPropertiesForConstant[environment_, name_HoldComplete] := Module[{type = weakHeadNormalForm[environment, <||>, constantRecord[environment, name]["Type"]], fRef = coreConstant[name]},
	Which[
		(* Unary operation f : T -> T *)
		MatchQ[type, dependentFunctionType[_, t_, t_, _] /; looseBoundRange[t] == 0],
			With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[]},
				{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
				{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
				{fx = Construct[application, fRef, freeVariable[x]], fy = Construct[application, fRef, freeVariable[y]]},
				{ffx = Construct[application, fRef, fx]},
				{
					(* Identity: ForAll[x, f[x] == x] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, fx, freeVariable[x], {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Involution: ForAll[x, f[f[x]] == x] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, ffx, freeVariable[x], {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Idempotent: ForAll[x, f[f[x]] == f[x]] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, ffx, fx, {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Injective: ForAll[x, y, f[x] == f[y] => x == y] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[coreEquality[t, fx, fy, {1}], coreEquality[t, freeVariable[x], freeVariable[y], {1}]]], "Method" -> "AlgebraicCatalog"|>
				}
			],

		(* Binary operation f : T -> T -> T *)
		MatchQ[type, dependentFunctionType[_, t_, dependentFunctionType[_, t_, t_, _], _] /; looseBoundRange[t] == 0],
			With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[], z = freshFreeVariable[]},
				{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
				{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
				{ctx3 = extendContext[ctx2, z, HoldComplete["z"], t, "Explicit"]},
				{
					fxy = makeApplication[fRef, {freeVariable[x], freeVariable[y]}],
					fyx = makeApplication[fRef, {freeVariable[y], freeVariable[x]}],
					fxx = makeApplication[fRef, {freeVariable[x], freeVariable[x]}],
					fxyzL = makeApplication[fRef, {makeApplication[fRef, {freeVariable[x], freeVariable[y]}], freeVariable[z]}],
					fxyzR = makeApplication[fRef, {freeVariable[x], makeApplication[fRef, {freeVariable[y], freeVariable[z]}]}]
				},
				{
					(* Commutative *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreEquality[t, fxy, fyx, {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Associative *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx3, {x, y, z}, coreEquality[t, fxyzL, fxyzR, {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Idempotent *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, fxx, freeVariable[x], {1}]], "Method" -> "AlgebraicCatalog"|>
				}
			],

		(* Binary relation R : T -> T -> Prop *)
		MatchQ[type, dependentFunctionType[_, t_, dependentFunctionType[_, t_, universeSort[0], _], _] /; looseBoundRange[t] == 0],
			With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[], z = freshFreeVariable[]},
				{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
				{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
				{ctx3 = extendContext[ctx2, z, HoldComplete["z"], t, "Explicit"]},
				{
					rxx = makeApplication[fRef, {freeVariable[x], freeVariable[x]}],
					rxy = makeApplication[fRef, {freeVariable[x], freeVariable[y]}],
					ryx = makeApplication[fRef, {freeVariable[y], freeVariable[x]}],
					ryz = makeApplication[fRef, {freeVariable[y], freeVariable[z]}],
					rxz = makeApplication[fRef, {freeVariable[x], freeVariable[z]}]
				},
				{
					(* Reflexive *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, rxx], "Method" -> "AlgebraicCatalog"|>,
					(* Symmetric *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[rxy, ryx]], "Method" -> "AlgebraicCatalog"|>,
					(* Transitive *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx3, {x, y, z}, coreImplication[rxy, coreImplication[ryz, rxz]]], "Method" -> "AlgebraicCatalog"|>,
					(* Antisymmetric *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[rxy, coreImplication[ryx, coreEquality[t, freeVariable[x], freeVariable[y], {1}]]]], "Method" -> "AlgebraicCatalog"|>
				}
			],

		True,
			{}
	]
]


(* ::Section:: *)
(*Superfunction 3: TypeTheoryConsequences*)


TypeTheoryConsequences[proposition_, opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findConsequences[HoldComplete[proposition], Automatic, Hold[opts]]

TypeTheoryConsequences[proposition_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findConsequences[HoldComplete[proposition], environment, Hold[opts]]


SetAttributes[findConsequences, HoldFirst]
findConsequences[HoldComplete[proposition_], environmentSpec_, Hold[opts___]] := Module[
	{resolved, environment, coreStmt, uParams, methodOpt, timeBudget, maxItems, includeEquiv, llmEval, progressOpt,
	 negStmt, refProof, rawCandidates = {}, deduped, totalCands, verified = {}, pruned},
	resolved = resolveProposition[proposition, environmentSpec];
	If[ FailureQ[resolved],
		resolved,

		environment = resolved["Environment"];
		coreStmt = resolved["CoreStatement"];
		uParams = resolved["UniverseParameters"];
		methodOpt = OptionValue[TypeTheoryConsequences, {opts}, Method];
		timeBudget = Replace[OptionValue[TypeTheoryConsequences, {opts}, TimeConstraint], Except[_?Positive] -> 15];
		maxItems = Replace[OptionValue[TypeTheoryConsequences, {opts}, MaxItems], Except[_Integer?Positive] -> 8];
		includeEquiv = TrueQ[OptionValue[TypeTheoryConsequences, {opts}, "IncludeEquivalents"]];
		llmEval = OptionValue[TypeTheoryConsequences, {opts}, "LLMEvaluator"];
		progressOpt = OptionValue[TypeTheoryConsequences, {opts}, ProgressReporting];

		withSuperfunctionProgress["TypeTheoryConsequences", progressOpt, timeBudget,
			(* Special case: Inconsistency short-circuit *)
			reportProgress["Checking proposition consistency...", 0.08];
			negStmt = coreNegation[environment, coreStmt];
			refProof = enhancedProveCore[environment, negStmt, uParams, remainingBudget[Min[2.0, timeBudget / 5]]];
			If[ ! FailureQ[refProof],
				{<|
					"Consequence" -> coreToTypeTheoryTerm[environment, <||>, coreFalse[]],
					"Statement" -> coreToTypeTheoryTerm[environment, <||>, coreImplication[coreStmt, coreFalse[]]],
					"Proof" -> refProof,
					"Inconsistent" -> True,
					"Method" -> "InconsistencyShortCircuit",
					"Verified" -> True
				|>},

				(* Gather candidate consequences from heuristic engines *)
				If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
					reportProgress["Generating structural and forward-chaining consequences...", 0.22];
					rawCandidates = Join[
						rawCandidates,
						deriveStructuralConsequences[environment, coreStmt, uParams],
						derivePremiseSpecializations[environment, coreStmt, uParams],
						deriveLemmaForwardConsequences[environment, coreStmt, uParams]
					];
					If[ ! deadlineExceededQ[],
						reportProgress["Running symbolic projection and equational discovery...", 0.38];
						rawCandidates = Join[
							rawCandidates,
							deriveSymbolicProjections[environment, coreStmt, uParams],
							deriveEquationalConsequences[environment, coreStmt, uParams]
						]
					]
				];

				If[ useLLMQ[methodOpt],
					reportProgress["Querying LLMFunction for candidate consequences...", 0.48];
					rawCandidates = Join[rawCandidates, deriveConsequencesViaLLM[environment, coreStmt, uParams, llmEval, remainingBudget[timeBudget]]]
				];

				(* Gates 1-4: Kernel proof, proof-term relevance, non-background novelty, non-triviality *)
				deduped = SortBy[DeleteDuplicatesBy[rawCandidates, #["CoreConsequence"] &], coreComplexity[#["CoreConsequence"]] &];
				totalCands = Length[deduped];
				MapIndexed[
					Function[{cand, idx},
						If[ ! deadlineExceededQ[] || verified === {},
							reportProgress[
								"Verifying consequence candidate " <> IntegerString[First[idx]] <> "/" <> IntegerString[totalCands] <> " in kernel...",
								0.52 + 0.38 * (First[idx] / Max[1, totalCands])
							];
							With[{res = verifyAndFilterConsequence[environment, coreStmt, uParams, cand, includeEquiv]},
								If[ res =!= None,
									AppendTo[verified, res]
								]
							]
						]
					],
					deduped
				];

				(* Gate 5: Subsumption pruning (Hasse frontier) *)
				reportProgress["Pruning subsumed consequences...", 0.95];
				pruned = pruneSubsumedConsequences[environment, uParams, verified];
				Take[pruned, UpTo[maxItems]]
			]
		]
	]
]


(* Gates 1-4 for a single consequence candidate C *)
verifyAndFilterConsequence[environment_, coreP_, uParams_List, cand_Association, includeEquiv_] := Module[
	{coreC = cand["CoreConsequence"], method = cand["Method"], implCore, proof, proofTerm, isRelevant, bgProved, isTrivial},
	If[ coreC === coreTrue[] || coreC === coreFalse[],
		None,

		(* Gate 4a: Syntactic triviality filter *)
		isTrivial = Or[
			TrueQ[Quiet @ withKernelCaches[definitionallyEqualQ[environment, <||>, coreC, coreP]]],
			MatchQ[coreC, application[application[constantReference[HoldComplete[Or], _], p_], _] /; p === coreP],
			MatchQ[coreC, application[application[constantReference[HoldComplete[Or], _], _], p_] /; p === coreP],
			MatchQ[coreC, application[application[constantReference[HoldComplete[And], _], p_], p_] /; p === coreP],
			MatchQ[coreC, dependentFunctionType[_, _, p_, _] /; looseBoundRange[p] == 0 && p === coreP],
			MatchQ[coreC, application[constantReference[HoldComplete[Not], _], application[constantReference[HoldComplete[Not], _], p_]] /; p === coreP]
		];
		If[ isTrivial,
			None,

			(* Gate 3: Non-background novelty (reject if provable without P) *)
			bgProved = ! FailureQ[enhancedProveCore[environment, coreC, uParams, 0.35]];
			If[ bgProved,
				None,

				(* Gate 1: Kernel-checked derivation P => C *)
				implCore = coreImplication[coreP, coreC];
				proof = enhancedProveCore[environment, implCore, uParams, remainingBudget[5.0]];
				If[ FailureQ[proof],
					None,

					(* Gate 2: Exact proof-term relevance — bound variable h : P must occur free in normalized proof body! *)
					proofTerm = Quiet @ catchKernelFailure[betaNormalize[completedProofTerm[proof]]];
					isRelevant = MatchQ[proofTerm, lambdaAbstraction[_, _, body_, _] /; boundVariableOccursQ[body, 0]];
					If[ ! isRelevant,
						None,

						(* Optional equivalence filter *)
						If[ ! includeEquiv && coreComplexity[coreC] >= coreComplexity[coreP] &&
							! FailureQ[enhancedProveCore[environment, coreImplication[coreC, coreP], uParams, 0.35]],
							None,

							<|
								"Consequence" -> coreToTypeTheoryTerm[environment, <||>, coreC],
								"Statement" -> coreToTypeTheoryTerm[environment, <||>, implCore],
								"Proof" -> proof,
								"Inconsistent" -> False,
								"Method" -> method,
								"Verified" -> True,
								"CoreConsequence" -> coreC,
								"Complexity" -> coreComplexity[coreC]
							|>
						]
					]
				]
			]
		]
	]
]


(* Gate 5: Subsumption pruning (Hasse frontier keeping strongest concise consequences) *)
pruneSubsumedConsequences[environment_, uParams_List, items_List] := Module[{n = Length[items], impliesMat, dedup, survivors},
	If[ n <= 1,
		KeyDrop[#, {"CoreConsequence", "Complexity"}] & /@ items,

		impliesMat = Table[
			If[ i === j,
				True,
				With[
					{
						cI = First[Drop[items, i - 1]]["CoreConsequence"],
						cJ = First[Drop[items, j - 1]]["CoreConsequence"]
					},
					! FailureQ[enhancedProveCore[environment, coreImplication[cI, cJ], uParams, 0.35]]
				]
			],
			{i, n},
			{j, n}
		];
		(* Deduplicate mutually equivalent consequences, keeping simplest *)
		dedup = Fold[
			Function[{chosen, idx},
				With[
					{
						eqIdx = SelectFirst[chosen, Function[c,
							First[Drop[First[Drop[impliesMat, idx - 1]], c - 1]] &&
							First[Drop[First[Drop[impliesMat, c - 1]], idx - 1]]
						], None]
					},
					If[ eqIdx === None,
						Append[chosen, idx],
						If[ First[Drop[items, idx - 1]]["Complexity"] < First[Drop[items, eqIdx - 1]]["Complexity"],
							Append[DeleteCases[chosen, eqIdx], idx],
							chosen
						]
					]
				]
			],
			{},
			Range[n]
		];
		(* Drop C_j if some other C_i strictly implies C_j and is not significantly larger *)
		survivors = Select[dedup, Function[j,
			! AnyTrue[dedup, Function[i,
				i =!= j &&
				First[Drop[First[Drop[impliesMat, i - 1]], j - 1]] &&
				! First[Drop[First[Drop[impliesMat, j - 1]], i - 1]] &&
				First[Drop[items, i - 1]]["Complexity"] <= First[Drop[items, j - 1]]["Complexity"] + 4
			]]
		]];
		(* simplest first, a tie to the earlier candidate rather than to the order of the whole items, which name
		   environment stores by session counters *)
		KeyDrop[#, {"CoreConsequence", "Complexity"}] & /@ Map[
			Function[idx, First[Drop[items, idx - 1]]],
			SortBy[survivors, Function[idx, {First[Drop[items, idx - 1]]["Complexity"], idx}]]
		]
	]
]


(* --- Consequence Engine F1: Structural Decomposition & Canonical Specialization --- *)
deriveStructuralConsequences[environment_, coreP_, uParams_List] := Module[{whnf = weakHeadNormalForm[environment, <||>, coreP], results = {}},
	(* Conjunction projections *)
	If[ MatchQ[whnf, application[application[constantReference[HoldComplete[And], _], _], _]],
		results = Join[results, Function[c, <|"CoreConsequence" -> c, "Method" -> "StructuralDecomposition"|>] /@ flattenConjunctions[whnf]]
	];

	(* Equivalence projections *)
	If[ MatchQ[whnf, application[application[constantReference[HoldComplete[Equivalent], _], _], _]],
		With[{a = Last[First[whnf]], b = Last[whnf]},
			results = Join[results, {
				<|"CoreConsequence" -> coreImplication[a, b], "Method" -> "StructuralDecomposition"|>,
				<|"CoreConsequence" -> coreImplication[b, a], "Method" -> "StructuralDecomposition"|>
			}]
		]
	];

	(* Canonical specialization of universal statements over N / Booleans *)
	If[ MatchQ[whnf, dependentFunctionType[_, dom_, _, _] /; ! TrueQ[Quiet @ propositionQ[environment, <||>, dom]]],
		With[{dom = First[Rest[whnf]], cod = First[Drop[whnf, 2]]},
			With[{canonVals = Which[
				dom === coreNaturals[], {naturalLiteral[0], naturalLiteral[1]},
				dom === coreBooleans[], {coreConstant[HoldComplete["false"]], coreConstant[HoldComplete["true"]]},
				integerTypeQ[environment, dom], {coreIntegerLiteral[0], coreIntegerLiteral[1]},
				True, {}
			]},
				(* an instance whose premise is now closed, as Divisible[0, 2], is the premise specialization's, which decides
				   it and drops it (derivePremiseSpecializations) *)
				results = Join[results, Select[
					Function[v, <|"CoreConsequence" -> betaNormalize[instantiateBoundVariable[cod, v]], "Method" -> "CanonicalSpecialization"|>] /@ canonVals,
					Function[candidate, ! closedPremiseQ[candidate["CoreConsequence"]]]
				]]
			];
			(* Diagonal specialization ForAll[x, y, Q[x, y]] -> ForAll[x, Q[x, x]] *)
			If[ MatchQ[cod, dependentFunctionType[_, d2_, _, _] /; d2 === dom],
				With[{xId = freshFreeVariable[]},
					{ctx = extendContext[<||>, xId, HoldComplete["x"], dom, "Explicit"]},
					{diagBody = betaNormalize[instantiateBoundVariable[instantiateBoundVariable[First[Drop[cod, 2]], freeVariable[xId]], freeVariable[xId]]]},
					AppendTo[results, <|"CoreConsequence" -> makeDependentFunctionType[ctx, {xId}, diagBody], "Method" -> "DiagonalSpecialization"|>]
				]
			]
		]
	];

	(* Existential conjunction projections *)
	If[ MatchQ[whnf, application[application[constantReference[HoldComplete[Exists], _], _], lambdaAbstraction[_, _, application[application[constantReference[HoldComplete[And], _], _], _], _]]],
		With[{type = Last[First[whnf]], lam = Last[whnf]},
			{name = First[lam], andBody = First[Drop[lam, 2]]},
			{a = Last[First[andBody]], b = Last[andBody]},
			results = Join[results, {
				<|"CoreConsequence" -> coreExists[type, name, a, Last[First[First[whnf]]]], "Method" -> "StructuralDecomposition"|>,
				<|"CoreConsequence" -> coreExists[type, name, b, Last[First[First[whnf]]]], "Method" -> "StructuralDecomposition"|>
			}]
		]
	];

	results
]


(* --- Consequence Engine F1b: specialization where a premise holds --- *)
(* A universal statement whose first premise the kernel decides at numbers, ForAll[{x, y}, Implies[P[x], C[x, y]]], at
   the two smallest values of the premise's variables where it holds, the other variables kept: ForAll[{y}, C[v, y]].
   Specializing the first variable at 0 and 1 gives an implication whose premise is false there, which the novelty check
   rightly rejects; and a statement whose variables are all the premise's gives closed instances, which compute. The
   values are natural numbers below 9, or integers from -4 to 4, tried by increasing size, twelve tuples of values at most
   decided; the premise is decided by "Decide", so it needs a Decidable instance, as divisibility and the orders have. *)
derivePremiseSpecializations[environment_, coreP_, uParams_List] := Replace[
	universalPremiseShape[environment, <||>, weakHeadNormalForm[environment, <||>, coreP], {}],
	{
		shape_Association :> With[
			{
				premiseVariables = Select[shape["Order"], Function[id, ! FreeQ[shape["Premise"], freeVariable[id]]]],
				context = shape["Context"]
			},
			If[ premiseVariables === {} || Length[premiseVariables] == Length[shape["Order"]] || Length[premiseVariables] > 2 ||
				! AllTrue[premiseVariables, Function[id, naturalNumberTypeQ[environment, context, context[id]["Type"]] || integerTypeQ[environment, context[id]["Type"]]]],
				{},
				With[{kept = Complement[shape["Order"], premiseVariables]},
					Map[
						Function[values, With[{binding = Thread[Map[freeVariable, premiseVariables] -> values]},
							<|
								"CoreConsequence" -> makeDependentFunctionType[KeyDrop[context, premiseVariables], Select[shape["Order"], Function[id, MemberQ[kept, id]]], arithmeticNormalized[ReplaceAll[shape["Rest"], binding]]],
								"Method" -> "PremiseSpecialization"
							|>
						]],
						Take[
							Select[
								Take[valueTuples[environment, context, premiseVariables], UpTo[12]],
								Function[values, ! FailureQ[proveFromCore[environment, ReplaceAll[shape["Premise"], Thread[Map[freeVariable, premiseVariables] -> values]], uParams, {TypeTheoryTactic["Decide"]}]]]
							],
							UpTo[2]
						]
					]
				]
			]
		],
		_ -> {}
	}
]

(* the term with each outermost application of arithmetic whose normal form is smaller in that form, 0 + x as x; a sum
   only reordered stays as it is, 2 + x as the hypothesis's n + x at 2, which its instance matches *)
arithmeticNormalized[term_] := ReplaceAll[term, site_application /; arithmeticApplicationQ[site] && naturalPolynomialQ[Expand[algebraOf[site]]] &&
	LeafCount[coreOfAlgebra[Expand[algebraOf[site]]]] < LeafCount[site] :>
	With[{normal = coreOfAlgebra[Expand[algebraOf[site]]]}, normal /; True]
]

(* the leading data binders of a statement as free variables, its first premise and what follows it, or None *)
universalPremiseShape[environment_, context_, dependentFunctionType[name_, domain_, codomain_, binder_], order_List] := If[
	TrueQ[Quiet[propositionQ[environment, context, domain]]],
	If[ order === {} || looseBoundRange[codomain] > 0, None, <|"Context" -> context, "Order" -> order, "Premise" -> domain, "Rest" -> codomain|>],
	With[{id = freshFreeVariable[]},
		universalPremiseShape[environment, extendContext[context, id, name, domain, binder], weakHeadNormalForm[environment, extendContext[context, id, name, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]]], Append[order, id]]
	]
]
universalPremiseShape[_, _, _, _] := None

(* tuples of small values for the variables, by increasing size: natural numbers below 9, integers from -4 to 4 *)
valueTuples[environment_, context_, ids_List] := With[
	{ranges = Map[Function[id, If[integerTypeQ[environment, context[id]["Type"]], Range[-4, 4], Range[0, 8]]], ids]},
	Map[
		Function[tuple, MapThread[Function[{id, value}, If[integerTypeQ[environment, context[id]["Type"]], coreIntegerLiteral[value], naturalLiteral[value]]], {ids, tuple}]],
		SortBy[Tuples[ranges], Function[tuple, {Total[Abs[tuple]], tuple}]]
	]
]

(* whether the statement, under its binders, has a premise that is a closed application, a proposition about numbers
   alone, as Divisible[0, 2] *)
closedPremiseQ[dependentFunctionType[_, domain_application, codomain_, _]] := looseBoundRange[domain] == 0 && FreeQ[domain, _freeVariable] || closedPremiseQ[codomain]
closedPremiseQ[dependentFunctionType[_, _, codomain_, _]] := closedPremiseQ[codomain]
closedPremiseQ[_] := False

(* --- Consequence Engine F2: Environment Lemma Forward-Chaining & Classical Corollaries --- *)
deriveLemmaForwardConsequences[environment_, coreP_, uParams_List] := Module[{results = {}, conjuncts},
	(* Classical corollaries if coreP is ExcludedMiddle in a constructive environment *)
	If[ excludedMiddleTypeQ[environment, <||>, coreP],
		With[{pId = freshFreeVariable[], qId = freshFreeVariable[]},
			{ctxP = extendContext[<||>, pId, HoldComplete["p"], universeSort[0], "Explicit"]},
			{ctxPQ = extendContext[ctxP, qId, HoldComplete["q"], universeSort[0], "Explicit"]},
			{p = freeVariable[pId], q = freeVariable[qId]},
			results = Join[results, {
				(* Double Negation Elimination: ForAll[p, Not[Not[p]] => p] *)
				<|"CoreConsequence" -> makeDependentFunctionType[ctxP, {pId}, coreImplication[coreNegation[environment, coreNegation[environment, p]], p]], "Method" -> "ClassicalCorollary"|>,
				(* Peirce's Law: ForAll[p, q, ((p => q) => p) => p] *)
				<|"CoreConsequence" -> makeDependentFunctionType[ctxPQ, {pId, qId}, coreImplication[coreImplication[coreImplication[p, q], p], p]], "Method" -> "ClassicalCorollary"|>,
				(* Contraposition: ForAll[p, q, (Not[q] => Not[p]) => (p => q)] *)
				<|"CoreConsequence" -> makeDependentFunctionType[ctxPQ, {pId, qId}, coreImplication[coreImplication[coreNegation[environment, q], coreNegation[environment, p]], coreImplication[p, q]]], "Method" -> "ClassicalCorollary"|>
			}]
		]
	];

	(* Direct forward rules on equations & inequalities *)
	conjuncts = flattenConjunctions[weakHeadNormalForm[environment, <||>, coreP]];

	(* Symmetry of equality a == b -> b == a; successor injectivity a + 1 == b + 1 -> a == b; addition cancellation a + c == b + c -> a == b *)
	Scan[
		Function[c,
			Replace[weakHeadNormalForm[environment, <||>, c], {
				application[application[application[constantReference[HoldComplete[Equal], levels_], type_], l_], r_] :> (
					If[ naturalNumberTypeQ[environment, <||>, type],
						Replace[{l, r}, {
							{application[application[constantReference[HoldComplete[Plus], _], a_], k_], application[application[constantReference[HoldComplete[Plus], _], b_], k_]} :>
								AppendTo[results, <|"CoreConsequence" -> coreEquality[type, a, b, levels], "Method" -> "LemmaForwardChaining"|>],
							{application[application[constantReference[HoldComplete[Plus], _], k_], a_], application[application[constantReference[HoldComplete[Plus], _], k_], b_]} :>
								AppendTo[results, <|"CoreConsequence" -> coreEquality[type, a, b, levels], "Method" -> "LemmaForwardChaining"|>],
							{application[constantReference[HoldComplete["successor"], _], a_], application[constantReference[HoldComplete["successor"], _], b_]} :>
								AppendTo[results, <|"CoreConsequence" -> coreEquality[type, a, b, levels], "Method" -> "LemmaForwardChaining"|>]
						}]
					]
				)
			}]
		],
		conjuncts
	];

	(* Antisymmetry & transitivity across pairs of order conjuncts *)
	If[ Length[conjuncts] >= 2,
		Scan[
			Function[pair,
				With[{c1 = weakHeadNormalForm[environment, <||>, First[pair]], c2 = weakHeadNormalForm[environment, <||>, Last[pair]]},
					Replace[{c1, c2}, {
						{application[application[constantReference[HoldComplete[LessEqual], _], a_], b_], application[application[constantReference[HoldComplete[LessEqual], _], b_], a_]} :>
							AppendTo[results, <|"CoreConsequence" -> coreEquality[coreNaturals[], a, b, {1}], "Method" -> "LemmaForwardChaining"|>],
						{application[application[constantReference[HoldComplete[LessEqual], _], a_], b_], application[application[constantReference[HoldComplete[LessEqual], _], b_], d_]} :>
							AppendTo[results, <|"CoreConsequence" -> coreNaturalLessEqual[a, d], "Method" -> "LemmaForwardChaining"|>],
						{application[application[constantReference[HoldComplete[LessEqual], _], b_], d_], application[application[constantReference[HoldComplete[LessEqual], _], a_], b_]} :>
							AppendTo[results, <|"CoreConsequence" -> coreNaturalLessEqual[a, d], "Method" -> "LemmaForwardChaining"|>]
					}]
				]
			],
			Subsets[conjuncts, {2}]
		]
	];

	results
]


(* --- Consequence Engine F3: Symbolic Projection & Quantifier Elimination --- *)
deriveSymbolicProjections[environment_, coreP_, uParams_List] := Module[
	{mentioned, numConsts, domains, wlVars, varMap, revVarMap, wlCond, domCond, wlDomain, results = {}},
	mentioned = DeleteDuplicates[Cases[coreP, constantReference[name_, _] :> name, {0, Infinity}]];
	numConsts = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && numberDomainExtended[environment, <||>, rec["Type"]] =!= None
		]
	]];
	If[ numConsts === {},
		{},

		domains = AssociationMap[Function[name, numberDomainExtended[environment, <||>, constantRecord[environment, name]["Type"]]], numConsts];
		wlVars = Table[Subscript[\[FormalX], k], {k, Length[numConsts]}];
		varMap = AssociationThread[numConsts, wlVars];
		revVarMap = AssociationThread[wlVars, numConsts];
		wlCond = corePropToWolfram[environment, <||>, varMap, coreP];
		If[ wlCond === $Failed,
			{},

			domCond = And @@ MapThread[Function[{v, d}, If[d === NonNegativeIntegers, v >= 0, True]], {wlVars, Values[domains]}];
			wlDomain = If[MemberQ[Values[domains], Rationals], Reals, Integers];

			(* 1D projections onto each individual variable: tight upper/lower bounds *)
			Scan[
				Function[v,
					With[{others = DeleteCases[wlVars, v]},
						{
							proj = TimeConstrained[
								Quiet @ If[ others === {},
									Reduce[domCond && wlCond, v, wlDomain],
									Resolve[Exists[Evaluate[others], domCond && wlCond], Reals]
								],
								2,
								$Aborted
							]
						},
						If[ proj =!= $Aborted && proj =!= True && proj =!= False,
							results = Join[results, extractBoundProjections[environment, revVarMap, domains, v, proj]]
						]
					]
				],
				wlVars
			];

			(* 2D projections onto pairs when >= 3 variables (discovers transitive bounds like a + 2 <= c) *)
			If[ Length[wlVars] >= 3 && Length[wlVars] <= 5,
				Scan[
					Function[pair,
						With[{others = Complement[wlVars, pair]},
							{
								proj = TimeConstrained[
									Quiet @ Reduce[Resolve[Exists[Evaluate[others], domCond && wlCond], Integers], pair, Integers],
									2,
									$Aborted
								]
							},
							If[ proj =!= $Aborted && proj =!= True && proj =!= False && ! MatchQ[proj, _Reduce | _Resolve],
								With[{cleaned = stripDomainGuards[proj, wlVars, Values[domains]]},
									Scan[
										Function[atom,
											With[{coreC = wolframCondToCore[environment, <||>, revVarMap, domains, atom]},
												If[ coreC =!= $Failed,
													AppendTo[results, <|"CoreConsequence" -> coreC, "Method" -> "SymbolicProjection"|>]
												]
											]
										],
										extractAtomicInequalities[cleaned]
									]
								]
							]
						]
					],
					Subsets[wlVars, {2}]
				]
			];

			results
		]
	]
]

extractBoundProjections[environment_, revVarMap_, domains_, v_, proj_] := Module[{cleaned, atoms, upper, lower, cands = {}},
	cleaned = stripDomainGuards[proj, Keys[revVarMap], Values[domains]];
	atoms = extractAtomicInequalities[cleaned];
	(* Also check exact numeric ceiling/floor bounds for integers/naturals *)
	upper = TimeConstrained[Quiet @ MaxValue[{v, proj}, v], 1, $Aborted];
	lower = TimeConstrained[Quiet @ MinValue[{v, proj}, v], 1, $Aborted];
	If[ NumericQ[upper] && upper < Infinity,
		With[{uInt = Floor[upper]},
			If[IntegerQ[uInt], AppendTo[atoms, v <= uInt]]
		]
	];
	If[ NumericQ[lower] && lower > -Infinity,
		With[{lInt = Ceiling[lower]},
			If[IntegerQ[lInt] && (domains[revVarMap[v]] =!= NonNegativeIntegers || lInt > 0), AppendTo[atoms, lInt <= v]]
		]
	];
	DeleteCases[
		Function[a,
			With[{coreC = wolframCondToCore[environment, <||>, revVarMap, domains, a]},
				If[coreC === $Failed, None, <|"CoreConsequence" -> coreC, "Method" -> "SymbolicProjection"|>]
			]
		] /@ DeleteDuplicates[atoms],
		None
	]
]

extractAtomicInequalities[And[parts__]] := Catenate[extractAtomicInequalities /@ {parts}]
extractAtomicInequalities[Inequality[lo_, LessEqual, v_, LessEqual, hi_]] := {lo <= v, v <= hi}
extractAtomicInequalities[Inequality[lo_, Less, v_, LessEqual, hi_]] := {lo < v, v <= hi}
extractAtomicInequalities[Inequality[lo_, LessEqual, v_, Less, hi_]] := {lo <= v, v < hi}
extractAtomicInequalities[Inequality[lo_, Less, v_, Less, hi_]] := {lo < v, v < hi}
extractAtomicInequalities[atom : (_LessEqual | _Less | _GreaterEqual | _Greater | _Equal | _Unequal)] := {atom}
extractAtomicInequalities[_] := {}


(* --- Consequence Engine F4: Equational & Algebraic Property Discovery --- *)
deriveEquationalConsequences[environment_, coreP_, uParams_List] := Module[
	{mentioned, ops, results = {}},
	mentioned = DeleteDuplicates[Cases[coreP, constantReference[name_, _] :> name, {0, Infinity}]];
	ops = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && ! MemberQ[$standardAxiomNames, name] && ! MatchQ[weakHeadNormalForm[environment, <||>, rec["Type"]], _universeSort]
		]
	]];
	(* Unary functions f : T -> T *)
	Scan[
		Function[name,
			With[{type = weakHeadNormalForm[environment, <||>, constantRecord[environment, name]["Type"]], fRef = coreConstant[name]},
				If[ MatchQ[type, dependentFunctionType[_, t_, t_, _] /; looseBoundRange[t] == 0],
					With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[]},
						{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
						{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
						{
							fx = Construct[application, fRef, freeVariable[x]],
							fy = Construct[application, fRef, freeVariable[y]]
						},
						{ffx = Construct[application, fRef, fx]},
						{fffx = Construct[application, fRef, ffx]},
						results = Join[results, {
							(* Injective: ForAll[x, y, f[x] == f[y] => x == y] *)
							<|"CoreConsequence" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[coreEquality[t, fx, fy, {1}], coreEquality[t, freeVariable[x], freeVariable[y], {1}]]], "Method" -> "EquationalDiscovery"|>,
							(* Surjective: ForAll[y, Exists[x, f[x] == y]] *)
							<|"CoreConsequence" -> makeDependentFunctionType[extendContext[<||>, y, HoldComplete["y"], t, "Explicit"], {y},
								coreExists[t, HoldComplete["x"], abstractFreeVariable[coreEquality[t, fx, freeVariable[y], {1}], x], {1}]
							], "Method" -> "EquationalDiscovery"|>,
							(* f[f[f[x]]] == f[x] *)
							<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, fffx, fx, {1}]], "Method" -> "EquationalDiscovery"|>,
							(* f[f[x]] == f[x] *)
							<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, ffx, fx, {1}]], "Method" -> "EquationalDiscovery"|>
						}]
					]
				]
			]
		],
		ops
	];

	(* Binary operations f : T -> T -> T paired with constants e : T and unary inv : T -> T *)
	With[
		{
			binOps = Select[ops, Function[n, MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, n]["Type"]], dependentFunctionType[_, t_, dependentFunctionType[_, t_, t_, _], _] /; looseBoundRange[t] == 0]]],
			unOps = Select[ops, Function[n, MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, n]["Type"]], dependentFunctionType[_, t_, t_, _] /; looseBoundRange[t] == 0]]],
			consts = Select[ops, Function[n, ! MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, n]["Type"]], _dependentFunctionType | _universeSort]]]
		},
		Scan[
			Function[binName,
				With[{t = First[Rest[weakHeadNormalForm[environment, <||>, constantRecord[environment, binName]["Type"]]]], fRef = coreConstant[binName]},
					{
						sameConsts = Select[consts, Function[c, weakHeadNormalForm[environment, <||>, constantRecord[environment, c]["Type"]] === t]],
						sameUnOps = Select[unOps, Function[u, First[Rest[weakHeadNormalForm[environment, <||>, constantRecord[environment, u]["Type"]]]] === t]],
						x = freshFreeVariable[], y = freshFreeVariable[], a = freshFreeVariable[]
					},
					{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
					{ctx3 = extendContext[extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"], a, HoldComplete["a"], t, "Explicit"]},
					(* Left & right cancellation *)
					results = Join[results, {
						<|"CoreConsequence" -> makeDependentFunctionType[ctx3, {a, x, y}, coreImplication[
							coreEquality[t, makeApplication[fRef, {freeVariable[a], freeVariable[x]}], makeApplication[fRef, {freeVariable[a], freeVariable[y]}], {1}],
							coreEquality[t, freeVariable[x], freeVariable[y], {1}]
						]], "Method" -> "EquationalDiscovery"|>,
						<|"CoreConsequence" -> makeDependentFunctionType[ctx3, {a, x, y}, coreImplication[
							coreEquality[t, makeApplication[fRef, {freeVariable[x], freeVariable[a]}], makeApplication[fRef, {freeVariable[y], freeVariable[a]}], {1}],
							coreEquality[t, freeVariable[x], freeVariable[y], {1}]
						]], "Method" -> "EquationalDiscovery"|>
					}];
					(* Identity and inverse laws *)
					Scan[
						Function[eName,
							With[{eRef = coreConstant[eName]},
								results = Join[results, {
									<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, makeApplication[fRef, {freeVariable[x], eRef}], freeVariable[x], {1}]], "Method" -> "EquationalDiscovery"|>,
									<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, makeApplication[fRef, {eRef, freeVariable[x]}], freeVariable[x], {1}]], "Method" -> "EquationalDiscovery"|>
								}];
								Scan[
									Function[invName,
										With[{invRef = coreConstant[invName]},
											results = Join[results, {
												<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, makeApplication[fRef, {freeVariable[x], Construct[application, invRef, freeVariable[x]]}], eRef, {1}]], "Method" -> "EquationalDiscovery"|>,
												<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, Construct[application, invRef, Construct[application, invRef, freeVariable[x]]], freeVariable[x], {1}]], "Method" -> "EquationalDiscovery"|>,
												<|"CoreConsequence" -> coreEquality[t, Construct[application, invRef, eRef], eRef, {1}], "Method" -> "EquationalDiscovery"|>
											}]
										]
									],
									sameUnOps
								]
							]
						],
						sameConsts
					]
				]
			],
			binOps
		]
	];

	results
]


(* ::Section:: *)
(*Superfunction 4: TypeTheoryTermination*)


(* Form 1: Pointwise termination of an expression under explicit rewrite rules *)
TypeTheoryTermination[expr_, rules_List, opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseRules[HoldComplete[expr], HoldComplete[rules], Automatic, Hold[opts]]]

TypeTheoryTermination[expr_, rules_List, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseRules[HoldComplete[expr], HoldComplete[rules], environment, Hold[opts]]]

(* Form 2: Global termination of an explicit rewrite rule list *)
TypeTheoryTermination[rules : {(_Rule | _RuleDelayed) ..}, opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationGlobalRules[HoldComplete[rules], Automatic, Hold[opts]]]

TypeTheoryTermination[rules : {(_Rule | _RuleDelayed) ..}, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationGlobalRules[HoldComplete[rules], environment, Hold[opts]]]

(* Form 3: Termination of a Wolfram Language symbol (DownValues / While / recursive function) *)
TypeTheoryTermination[symbol_Symbol, opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationSymbol[HoldComplete[symbol], Automatic, Hold[opts]]]

TypeTheoryTermination[symbol_Symbol, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationSymbol[HoldComplete[symbol], environment, Hold[opts]]]

(* Form 4: Pointwise termination of an expression head[args...] under head's DownValues *)
TypeTheoryTermination[expr : head_Symbol[___], opts : OptionsPattern[]] /; statementQ[Unevaluated[expr]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseSymbol[HoldComplete[expr], HoldComplete[head], Automatic, Hold[opts]]]

TypeTheoryTermination[expr : head_Symbol[___], environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[expr]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseSymbol[HoldComplete[expr], HoldComplete[head], environment, Hold[opts]]]

SetAttributes[withTerminationProgress, HoldRest]
withTerminationProgress[Hold[opts___], body_] := With[
	{
		progressOpt = OptionValue[TypeTheoryTermination, {opts}, ProgressReporting],
		timeBudget = Replace[OptionValue[TypeTheoryTermination, {opts}, TimeConstraint], Except[_?Positive] -> 15]
	},
	withSuperfunctionProgress["TypeTheoryTermination", progressOpt, timeBudget, body]
]


(* --- Target 4A: Pointwise Termination / Lasso Detection for Explicit Rule Lists --- *)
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


(* --- Target 4B: Pointwise Termination / Lasso Proof for Symbol DownValues ("Meaning" -> "Rules") --- *)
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


(* --- Target 4C: Global Rewrite Rule System Termination (Polynomial Weight Interpretation M4) --- *)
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


(* --- Target 4D: Termination of a Wolfram Language Symbol (DownValues / While / Recursive / Compiled) --- *)
terminationSymbol[heldSym : HoldComplete[symbol_Symbol], environmentSpec_, Hold[opts___]] := Module[
	{meaningOpt, methodOpt, maxSteps, llmEval, dvs, environment, loopSpec, res},
	reportProgress["Inspecting symbol definitions...", 0.08];
	meaningOpt = OptionValue[TypeTheoryTermination, {opts}, "Meaning"];
	methodOpt = OptionValue[TypeTheoryTermination, {opts}, Method];
	maxSteps = Replace[OptionValue[TypeTheoryTermination, {opts}, "MaxSteps"], Except[_Integer?Positive] -> 100];
	llmEval = OptionValue[TypeTheoryTermination, {opts}, "LLMEvaluator"];
	dvs = definitionStatements[symbol];
	If[ dvs === {},
		Failure["NoDefinitions", <|"MessageTemplate" -> "`1` has no DownValues to analyze.", "MessageParameters" -> {HoldForm[symbol]}|>],

		(* Dispatch by Meaning or automatically inspect the symbol's definition structure *)
		Which[
			meaningOpt === "Rules",
				terminationSymbolAsRules[heldSym, environmentSpec, Hold[opts]],

			meaningOpt === "Function",
				terminationSymbolAsFunction[heldSym, environmentSpec],

			True,
				(* Check if it is a While-loop or integer-recursive function *)
				loopSpec = extractIntegerLoopOrRecursion[heldSym, dvs];
				Which[
					AssociationQ[loopSpec],
						analyzeIntegerLoopOrRecursion[heldSym, loopSpec, methodOpt, maxSteps, llmEval],

					(* Otherwise try direct CIC Function formalization (total by structural recursion) *)
					With[{fnRes = terminationSymbolAsFunction[heldSym, environmentSpec]},
						AssociationQ[fnRes] && fnRes["Status"] === "Terminating"
					],
						terminationSymbolAsFunction[heldSym, environmentSpec],

					(* Fall back to Rules analysis (polynomial weight / lasso / self-embedding divergence) *)
					True,
						terminationSymbolAsRules[heldSym, environmentSpec, Hold[opts]]
				]
		]
	]
]

(* Formalize symbol with "Meaning" -> "Function": if CIC accepts a TypeTheoryDefinition (not an opaque axiom), it is structurally terminating! *)
terminationSymbolAsFunction[heldSym : HoldComplete[symbol_Symbol], environmentSpec_] := Module[{env, decls, extEnv, mainDecl},
	reportProgress["Formalizing function for structural recursion check...", 0.35];
	env = If[environmentSpec === Automatic, TypeTheoryEnvironment["Integers"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[env],
		env,

		decls = Quiet @ catchKernelFailure[TypeTheoryFormalize[symbol, env, "Meaning" -> "Function"]];
		If[ FailureQ[decls] || ! ListQ[decls] || decls === {},
			Failure["NotTotalDefinition", <||>],

			mainDecl = Last[decls];
			If[ ! MatchQ[mainDecl, _TypeTheoryDefinition],
				Failure["FormalizedAsAxiom", <||>],

				withStoreCleanup[
					extEnv = Quiet @ TypeTheoryEnvironment[env, decls];
					If[ FailureQ[extEnv],
						extEnv,

						<|
							"Status" -> "Terminating",
							"Target" -> HoldForm[symbol],
							"Definition" -> mainDecl,
							"Proof" -> TypeTheoryCheck[extEnv],
							"Method" -> "StructuralRecursor",
							"Verified" -> True
						|>
					]
				]
			]
		]
	]
]

(* Analyze symbol as a rewrite rule system ("Meaning" -> "Rules"):
   1. Polynomial weight interpretation (M4)
   2. Concrete lasso detection (M1)
   3. Unbounded self-embedding divergence invariant (M5, e.g. g[x_] := g[x + 1]) *)
(* Strip optional HoldPattern wrapper produced by definitionStatements around LHS *)
unwrapHeldDefinition[HoldComplete[SetDelayed[Verbatim[HoldPattern][lhs_], rhs_]]] := HoldComplete[SetDelayed[lhs, rhs]]
unwrapHeldDefinition[other_] := other

terminationSymbolAsRules[heldSym : HoldComplete[symbol_Symbol], environmentSpec_, Hold[opts___]] := Module[
	{env, dvs, rulesList, weightRes, testExpr, lassoRes, selfEmbedRes},
	env = If[environmentSpec === Automatic, TypeTheoryEnvironment["Prelude"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[env],
		env,

		dvs = unwrapHeldDefinition /@ definitionStatements[symbol];
		rulesList = Cases[dvs, HoldComplete[SetDelayed[lhs_, rhs_]] :> HoldComplete[RuleDelayed[lhs, rhs]]];
		(* The symbol's own attributes reorder or thread its calls outside its rules *)
		weightRes = If[ ! IntersectingQ[Attributes[symbol], {Flat, Orderless, OneIdentity, Listable}] && rightSidesInertQ[{HoldComplete[symbol]}, rulesList],
			certifyRewriteRulesByWeight[env, rulesList, HoldComplete[symbol]],
			None
		];
		If[ AssociationQ[weightRes],
			weightRes,

			(* Try concrete pointwise lasso on first LHS instantiated with 0 (capped to small steps) *)
			testExpr = Replace[First[dvs], HoldComplete[SetDelayed[lhs_, _]] :> instantiatePatternWithZero[HoldComplete[lhs]]];
			lassoRes = Replace[testExpr, HoldComplete[e_] :> terminationPointwiseSymbol[HoldComplete[e], heldSym, env, Hold["MaxSteps" -> 15, opts]]];
			If[ AssociationQ[lassoRes] && lassoRes["Status"] === "NonTerminating",
				Append[lassoRes, "Witness" -> HoldForm @@ testExpr],

				(* Try self-embedding divergence invariant (e.g. g[x_] := g[x + 1] preserves head g[_] forever!) *)
				selfEmbedRes = certifySelfEmbeddingDivergence[env, heldSym, dvs];
				If[ AssociationQ[selfEmbedRes],
					selfEmbedRes,

					<|
						"Status" -> "Undetermined",
						"Target" -> HoldForm[symbol],
						"Proof" -> None,
						"Method" -> "SearchExhausted",
						"Verified" -> False
					|>
				]
			]
		]
	]
]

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


(* --- Target 4E: Integer While Loops & Recursive Functions (Farkas Ranking Functions M3, Divergence M5, Conditional M6) --- *)

(* Extract single-variable or multi-variable While loop or single-argument integer recursion from WL DownValues *)
extractIntegerLoopOrRecursion[HoldComplete[symbol_Symbol], dvs_List] := Module[
	{cleanDvs = unwrapHeldDefinition /@ dvs, integerDefinitions, bases},
	(* One definition on an integer parameter, beside base cases on integer literals, which WL tries first: any other
	   definition takes calls the loop or the recursion does not model *)
	integerDefinitions = Select[cleanDvs, MatchQ[#, HoldComplete[SetDelayed[symbol[Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]]], _]]] &];
	bases = Select[cleanDvs, MatchQ[#, HoldComplete[SetDelayed[symbol[_Integer], _]]] &];
	Which[
		Length[integerDefinitions] =!= 1 || Length[integerDefinitions] + Length[bases] =!= Length[cleanDvs],
			None,

		(* Pattern 1: Single-argument integer While loop:
		   f[n_Integer] := Module[{i = init1, ...}, While[guard, updates]; ret] *)
		MatchQ[First[integerDefinitions], HoldComplete[SetDelayed[_, _Module]]],
			If[bases === {}, parseWhileLoopDefinition[HoldComplete[symbol], First[integerDefinitions]], None],

		(* Pattern 2: Single-argument integer recursion, f[n_Integer] := If[baseTest, baseVal, recBody], or with no base
		   test f[n_Integer] := recBody *)
		True,
			parseIntegerRecursionDefinition[HoldComplete[symbol], First[integerDefinitions], bases]
	]
]

(* The body reaches no code but its own: every symbol in it is an allowed one, an inert one, or a System symbol that
   makes no code from data *)
selfContainedBodyQ[held_HoldComplete, allowed_List] := AllTrue[
	DeleteCases[DeleteDuplicates[Cases[held, s_Symbol :> HoldComplete[s], {0, Infinity}, Heads -> True]], HoldComplete[HoldComplete]],
	Function[symbol, MemberQ[allowed, symbol] || inertSymbolQ[symbol] || systemOperationQ[symbol]]
]

systemOperationQ[HoldComplete[symbol_Symbol]] := Context[Unevaluated[symbol]] === "System`" && ! MemberQ[$codeFromData, HoldComplete[symbol]]

$codeFromData = {
	HoldComplete[ToExpression], HoldComplete[Symbol], HoldComplete[Get], HoldComplete[Import], HoldComplete[ImportString],
	HoldComplete[Uncompress], HoldComplete[BinaryDeserialize], HoldComplete[ReleaseHold], HoldComplete[Activate],
	HoldComplete[Read], HoldComplete[ReadList], HoldComplete[Names], HoldComplete[Evaluate]
}

(* Integer operations that evaluate every argument and stop nothing: a recursive call under them is always made *)
$evaluatingIntegerOperations = {
	HoldComplete[Plus], HoldComplete[Times], HoldComplete[Power], HoldComplete[Subtract], HoldComplete[Minus],
	HoldComplete[Quotient], HoldComplete[Mod], HoldComplete[Max], HoldComplete[Min], HoldComplete[Abs], HoldComplete[List]
}

cleanParamName[HoldComplete[sym_Symbol]] := StringReplace[SymbolName[Unevaluated[sym]], "$" ~~ DigitCharacter ... ~~ EndOfString -> ""]

parseWhileLoopDefinition[HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[_[Verbatim[Pattern][param_Symbol, _]], Module[inits_List, body_]]]] := Module[
	{initMap, whileExpr, guardHeld, loopBodyHeld, updates, varSyms, paramHeld = HoldComplete[param]},
	initMap = Association @ Cases[HoldComplete[inits], HoldPattern[Set[v_Symbol, val_]] :> (HoldComplete[v] -> HoldComplete[val]), {2}];
	whileExpr = Cases[HoldComplete[body], HoldPattern[While[g_, b_]] :> {HoldComplete[g], HoldComplete[b]}, {0, Infinity}];
	(* The loop is the whole computation only when the definition calls neither itself nor code outside it *)
	If[ whileExpr === {} || ! FreeQ[HoldComplete[inits, body], HoldPattern[symbol]] || ! selfContainedBodyQ[HoldComplete[inits, body], Prepend[Keys[initMap], paramHeld]],
		None,

		{guardHeld, loopBodyHeld} = First[whileExpr];
		updates = extractLoopUpdates[loopBodyHeld];
		If[ updates === $Failed || updates === <||>,
			None,

			(* Find the primary loop control variable(s) mentioned in guard *)
			varSyms = Select[Keys[initMap], Function[v, ! FreeQ[guardHeld, First[v]]]];
			If[ Length[varSyms] =!= 1,
				None,

				With[{ctrlVar = First[varSyms]},
					{
						initVal = initMap[ctrlVar],
						stepVal = Lookup[updates, ctrlVar, ctrlVar]
					},
					(* Replace param -> \[FormalN] and ctrlVar -> \[FormalI] cleanly in Wolfram expressions *)
					With[
						{
							wlInit = ReplaceAll[First[initVal], {HoldPattern[param] -> \[FormalN]}],
							wlGuard = ReplaceAll[First[guardHeld], {HoldPattern[param] -> \[FormalN], HoldPattern @@ ctrlVar -> \[FormalI]}],
							wlStep = ReplaceAll[First[stepVal], {HoldPattern[param] -> \[FormalN], HoldPattern @@ ctrlVar -> \[FormalI]}]
						},
						If[ FreeQ[{wlInit, wlGuard, wlStep}, _Set | _CompoundExpression | _While | _Module],
							<|
								"Kind" -> "WhileLoop",
								"ParamName" -> cleanParamName[HoldComplete[param]],
								"StateName" -> StringReplace[nameToKey[ctrlVar], "$" ~~ DigitCharacter ... ~~ EndOfString -> ""],
								"Init" -> wlInit,
								"Guard" -> wlGuard,
								"Step" -> wlStep
							|>,
							None
						]
					]
				]
			]
		]
	]
]
parseWhileLoopDefinition[_, _] := None

extractLoopUpdates[HoldComplete[CompoundExpression[stmts___]]] := Module[{pairs},
	pairs = Catenate[extractSingleUpdate /@ (HoldComplete /@ Unevaluated[{stmts}])];
	If[MemberQ[pairs, $Failed], $Failed, Association[pairs]]
]
extractLoopUpdates[single_HoldComplete] := Module[{pairs = extractSingleUpdate[single]},
	If[MemberQ[pairs, $Failed], $Failed, Association[pairs]]
]

extractSingleUpdate[HoldComplete[Null]] := {}
extractSingleUpdate[HoldComplete[Set[v_Symbol, rhs_]]] := {HoldComplete[v] -> HoldComplete[rhs]}
extractSingleUpdate[HoldComplete[Increment[v_Symbol]]] := {HoldComplete[v] -> HoldComplete[v + 1]}
extractSingleUpdate[HoldComplete[Decrement[v_Symbol]]] := {HoldComplete[v] -> HoldComplete[v - 1]}
extractSingleUpdate[HoldComplete[AddTo[v_Symbol, d_]]] := {HoldComplete[v] -> HoldComplete[v + d]}
extractSingleUpdate[HoldComplete[SubtractFrom[v_Symbol, d_]]] := {HoldComplete[v] -> HoldComplete[v - d]}
extractSingleUpdate[_] := {$Failed}

parseIntegerRecursionDefinition[HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[symbol_[Verbatim[Pattern][param_Symbol, _]], body_]], bases_List] := Module[
	{branches, test, rec, recCalls, baseValues, wlGuard, wlStep},
	branches = Replace[HoldComplete[body], {
		HoldComplete[If[t_, b_, r_]] /; FreeQ[HoldComplete[t, b], HoldPattern[symbol]] :> {HoldComplete[t], HoldComplete[r]},
		HoldComplete[If[t_, r_, b_]] /; FreeQ[HoldComplete[t, b], HoldPattern[symbol]] :> {HoldComplete[Not[t]], HoldComplete[r]},
		other_ :> {HoldComplete[False], other}
	}];
	{test, rec} = branches;
	recCalls = Cases[rec, HoldPattern[symbol[arg_]] :> HoldComplete[arg], {0, Infinity}];
	baseValues = Cases[bases, HoldComplete[SetDelayed[_[k_Integer], value_]] :> {k, HoldComplete[value]}];
	(* One call, which is the only mention of the symbol, base values that do not call it, and no code reached beyond
	   the definition: the recursion is then the computation *)
	If[ Or[
			Length[recCalls] =!= 1,
			Count[rec, HoldPattern[symbol], {0, Infinity}, Heads -> True] =!= 1,
			! selfContainedBodyQ[HoldComplete[body], {HoldComplete[symbol], HoldComplete[param]}],
			! AllTrue[baseValues, FreeQ[Last[#], HoldPattern[symbol]] && selfContainedBodyQ[Last[#], {}] &]
		],
		None,

		wlGuard = And[Not[First[ReplaceAll[test, HoldPattern[param] -> \[FormalI]]]], And @@ Map[\[FormalI] != First[#] &, baseValues]];
		wlStep = First[ReplaceAll[First[recCalls], HoldPattern[param] -> \[FormalI]]];
		<|
			"Kind" -> "IntegerRecursion",
			"ParamName" -> cleanParamName[HoldComplete[param]],
			"StateName" -> cleanParamName[HoldComplete[param]],
			"Init" -> \[FormalN],
			"Guard" -> wlGuard,
			"Step" -> wlStep,
			(* A divergent run makes the call each time only when nothing around it holds or stops evaluation *)
			"CallAlwaysMade" -> AllTrue[
				DeleteCases[DeleteDuplicates[Cases[rec, s_Symbol :> HoldComplete[s], {0, Infinity}, Heads -> True]], HoldComplete[HoldComplete]],
				Function[held, MemberQ[Join[{HoldComplete[symbol], HoldComplete[param]}, $evaluatingIntegerOperations], held] || inertSymbolQ[held]]
			]
		|>
	]
]
parseIntegerRecursionDefinition[_, _, _] := None


(* Analyze extracted integer loop/recursion:
   M3: Unconditional affine Farkas ranking function -> kernel-checked descent & fuel termination proof!
   M5+M6: Empirical probe -> divergence invariant + termination precondition -> kernel-checked conditional or non-termination proof! *)
analyzeIntegerLoopOrRecursion[heldSym : HoldComplete[symbol_Symbol], spec_Association, methodOpt_, maxSteps_Integer, llmEval_] := Module[
	{intsEnv, initExpr = spec["Init"], guardExpr = spec["Guard"], stepExpr = spec["Step"],
	 ranking, descentProof, termSamples, divSamples, witnessN, precondResult, divResult, llmRank},
	reportProgress["Loading Integers environment...", 0.15];
	intsEnv = TypeTheoryEnvironment["Integers"];

	(* Step 1 (M3): Try unconditional affine ranking function mu(n, i) = c0 + c1*n + c2*i *)
	ranking = If[ useHeuristicQ[methodOpt],
		reportProgress["Synthesizing Farkas affine ranking function...", 0.25];
		synthesizeAffineRankingFunction[guardExpr, stepExpr, True],
		None
	];
	If[ AssociationQ[ranking],
		reportProgress["Verifying affine ranking descent in kernel...", 0.55];
		descentProof = proveAffineRankingInKernel[intsEnv, guardExpr, stepExpr, True, ranking["Measure"]];
		If[ ! FailureQ[descentProof],
			<|
				"Status" -> "Terminating",
				"Target" -> HoldForm[symbol],
				"Measure" -> loopDisplay[ranking["Measure"], spec],
				"FuelBound" -> loopDisplay[ReplaceAll[Max[ranking["Measure"], 0] + 1, \[FormalI] -> initExpr], spec],
				"Statement" -> descentProof["Statement"],
				"Proof" -> descentProof,
				"Method" -> "FarkasAffineRankingFunction",
				"Verified" -> True
			|>,
			analyzeConditionalOrDivergentLoop[intsEnv, heldSym, spec, maxSteps, methodOpt, llmEval]
		],

		analyzeConditionalOrDivergentLoop[intsEnv, heldSym, spec, maxSteps, methodOpt, llmEval]
	]
]

analyzeConditionalOrDivergentLoop[intsEnv_, heldSym : HoldComplete[symbol_Symbol], spec_Association, maxSteps_Integer, methodOpt_, llmEval_] := Module[
	{initExpr = spec["Init"], guardExpr = spec["Guard"], stepExpr = spec["Step"],
	 samples, termInputs, divInputs, witnessN, precond, condRanking, condProof, divInv, divProof},

	(* Probe integer inputs -6..6 to classify terminating vs diverging inputs *)
	reportProgress["Analyzing conditional termination and divergence witnesses...", 0.65];
	samples = Table[
		{k, simulateIntegerLoop[initExpr, guardExpr, stepExpr, k, Min[maxSteps, 60]]},
		{k, -6, 6}
	];
	termInputs = First /@ Select[samples, Last[#] === "Terminated" &];
	divInputs = First /@ Select[samples, Last[#] === "Diverged" &];

	If[ divInputs === {},
		(* Try LLM ranking function if enabled *)
		If[ useLLMQ[methodOpt],
			reportProgress["Querying LLMFunction for candidate ranking function...", 0.85];
			With[{llmRes = tryLLMRankingFunction[intsEnv, heldSym, spec, llmEval, remainingBudget[30]]},
				If[ AssociationQ[llmRes],
					llmRes,
					<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>
				]
			],
			<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>
		],

		witnessN = First[SortBy[divInputs, {Abs[#], If[# < 0, 1, 0]} &]];
		divInv = synthesizeDivergenceInvariant[initExpr, guardExpr, stepExpr, witnessN];
		divProof = If[ divInv =!= None && Lookup[spec, "CallAlwaysMade", True],
			proveDivergenceInvariantInKernel[intsEnv, initExpr, guardExpr, stepExpr, witnessN, divInv],
			Failure["NoDivInv", <||>]
		];

		Which[
			(* Purely non-terminating; a witness without a proof is no result, the run it simulates may not be the
			   evaluation's *)
			termInputs === {} && FailureQ[divProof],
				<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>,

			termInputs === {},
				<|
					"Status" -> "NonTerminating",
					"Target" -> HoldForm[symbol],
					"Witness" -> <|spec["ParamName"] -> witnessN|>,
					"DivergenceInvariant" -> loopDisplay[divInv, spec],
					"Statement" -> divProof["Statement"],
					"Proof" -> divProof,
					"Method" -> "DivergenceInvariant",
					"Verified" -> True
				|>,

			True,

			(* Conditionally terminating: synthesize precondition A(n) and ranking function under A(n) *)
			precond = synthesizeTerminationPrecondition[initExpr, guardExpr, stepExpr, termInputs, divInputs];
			condRanking = If[ precond =!= None,
				synthesizeAffineRankingFunction[guardExpr, stepExpr, precond["StateInvariant"]],
				None
			];
			condProof = If[ AssociationQ[condRanking],
				proveAffineRankingInKernel[intsEnv, guardExpr, stepExpr, precond["StateInvariant"], condRanking["Measure"]],
				Failure["NoCondProof", <||>]
			];
			If[ ! FailureQ[condProof],
				(* the divergence outside the precondition is reported only with its proof *)
				If[FailureQ[divProof], KeyDrop[#, {"NonTerminationWitness", "DivergenceInvariant", "NonTerminationProof"}], #] & @ <|
					"Status" -> "ConditionallyTerminating",
					"Target" -> HoldForm[symbol],
					"Precondition" -> precond["Display"],
					"Measure" -> loopDisplay[condRanking["Measure"], spec],
					"TerminationProof" -> condProof,
					"Proof" -> condProof,
					"NonTerminationWitness" -> <|spec["ParamName"] -> witnessN|>,
					"DivergenceInvariant" -> loopDisplay[divInv, spec],
					"NonTerminationProof" -> divProof,
					"Method" -> "ConditionalRankingAndDivergence",
					"Verified" -> True
				|>,

				If[ ! FailureQ[divProof],
					<|
						"Status" -> "NonTerminating",
						"Target" -> HoldForm[symbol],
						"Witness" -> <|spec["ParamName"] -> witnessN|>,
						"DivergenceInvariant" -> loopDisplay[divInv, spec],
						"Proof" -> divProof,
						"Method" -> "DivergenceInvariant",
						"Verified" -> True
					|>,
					<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>
				]
			]
		]
	]
]

simulateIntegerLoop[initExpr_, guardExpr_, stepExpr_, nVal_Integer, maxSteps_Integer] := Module[{iVal, k = 0},
	iVal = Quiet[ReplaceAll[initExpr, \[FormalN] -> nVal]];
	If[ ! IntegerQ[iVal],
		"Unknown",
		While[ k < maxSteps && TrueQ[Quiet[ReplaceAll[guardExpr, {\[FormalN] -> nVal, \[FormalI] -> iVal}]]],
			iVal = Quiet[ReplaceAll[stepExpr, {\[FormalN] -> nVal, \[FormalI] -> iVal}]];
			If[! IntegerQ[iVal], Break[]];
			k = k + 1
		];
		If[k < maxSteps, "Terminated", "Diverged"]
	]
]

(* an expression of a loop's formal variables with the loop's names, its parameter for \[FormalN] and the variable it
   steps for \[FormalI]: of a recursion f[n] -> f[n - 1] both are n, so that its measure reads n *)
loopDisplay[None, _] := None
loopDisplay[expression_, spec_Association] := ReplaceAll[expression, {\[FormalN] -> spec["ParamName"], \[FormalI] -> spec["StateName"]}]

(* Farkas / quantifier-elimination synthesis of an affine ranking function mu(n, i) = c0 + c1*n + c2*i
   satisfying: inv && guard => mu(n, i) >= 0 && mu(n, step(i)) <= mu(n, i) - 1 *)
synthesizeAffineRankingFunction[guardExpr_, stepExpr_, invExpr_] := Module[
	{c0 = \[FormalA], c1 = \[FormalB], c2 = \[FormalC], mu, muNext, cond, resolved, sol, vals, measureExpr},
	mu = c0 + c1 * \[FormalN] + c2 * \[FormalI];
	muNext = ReplaceAll[mu, \[FormalI] -> stepExpr];
	cond = ForAll[{\[FormalN], \[FormalI]}, Implies[invExpr && guardExpr, mu >= 0 && muNext <= mu - 1]];
	resolved = TimeConstrained[Quiet @ Resolve[cond, Reals], 3, $Aborted];
	If[ resolved === $Aborted || resolved === False,
		None,

		sol = TimeConstrained[
			Quiet @ FindInstance[resolved && -10 <= c0 <= 10 && -5 <= c1 <= 5 && -5 <= c2 <= 5, {c0, c1, c2}, Integers],
			2,
			{}
		];
		If[ ! MatchQ[sol, {_List, ___}],
			None,

			measureExpr = Simplify[ReplaceAll[mu, First[sol]]];
			<|
				"Measure" -> measureExpr,
				"MeasureDisplay" -> ReplaceAll[measureExpr, {\[FormalN] -> "n", \[FormalI] -> "i"}]
			|>
		]
	]
]

(* Kernel-prove the descent theorem in TypeTheoryEnvironment["Integers"]:
   ForAll[{Typed[n, Integers], Typed[i, Integers]}, Implies[inv && guard, 0 <= mu[n, i] && mu[n, step[i]] < mu[n, i]]] *)
proveAffineRankingInKernel[intsEnv_, guardExpr_, stepExpr_, invExpr_, measureExpr_] := Module[
	{nId, iId, ctx, symMap, guardCore, invCore, muCore, muNextCore, nonNegCore, decCore, p1, p2},
	nId = freshFreeVariable[];
	iId = freshFreeVariable[];
	ctx = extendContext[extendContext[<||>, nId, HoldComplete["n"], coreIntegers[], "Explicit"], iId, HoldComplete["i"], coreIntegers[], "Explicit"];
	symMap = Association[\[FormalN] -> nId, \[FormalI] -> iId];
	guardCore = wlCondToCoreIn[intsEnv, symMap, Integers, normalizeIntegerGuard[guardExpr]];
	invCore = If[invExpr === True, coreTrue[], wlCondToCoreIn[intsEnv, symMap, Integers, normalizeIntegerGuard[invExpr]]];
	muCore = wlExprToCoreIn[intsEnv, symMap, Integers, Expand[measureExpr]];
	muNextCore = wlExprToCoreIn[intsEnv, symMap, Integers, Expand[ReplaceAll[measureExpr, \[FormalI] -> stepExpr]]];
	If[ MemberQ[{guardCore, invCore, muCore, muNextCore}, $Failed],
		Failure["UntranslatableLoop", <||>],

		nonNegCore = coreIntegerLessEqual[coreIntegerLiteral[0], muCore];
		decCore = coreIntegerLess[muNextCore, muCore];
		(* Prove nonNeg and dec separately, then combine with andIntroduction into one kernel-checked theorem! *)
		With[
			{
				hypWrap = Function[concl,
					If[ invExpr === True,
						makeDependentFunctionType[ctx, {nId, iId}, coreImplication[guardCore, concl]],
						makeDependentFunctionType[ctx, {nId, iId}, coreImplication[invCore, coreImplication[guardCore, concl]]]
					]
				]
			},
			{
				stmt1 = hypWrap[nonNegCore],
				stmt2 = hypWrap[decCore],
				combinedStmt = hypWrap[coreConjunction[nonNegCore, decCore]]
			},
			p1 = proveIntegerImplicationGuard[intsEnv, stmt1];
			p2 = proveIntegerImplicationGuard[intsEnv, stmt2];
			If[ FailureQ[p1] || FailureQ[p2],
				Failure["RankingProofFailed", <||>],

				(* Combine p1 and p2 into a single kernel-checked proof of combinedStmt! *)
				combineTwoImplicationProofs[intsEnv, combinedStmt, p1, p2, nonNegCore, decCore, invExpr =!= True]
			]
		]
	]
]

normalizeIntegerGuard[Not[a_ == b_]] := (a != b)
normalizeIntegerGuard[a_ > b_] := (b < a)
normalizeIntegerGuard[a_ >= b_] := (b <= a)
normalizeIntegerGuard[And[a_, b__]] := And @@ (normalizeIntegerGuard /@ {a, b})
normalizeIntegerGuard[other_] := other

(* Prove ForAll[n, i, (inv =>) guard => ineq] in Integers, unpacking conjunctions in guard/inv and handling != via case-split or direct integer linear arithmetic *)
proveIntegerImplicationGuard[intsEnv_, stmtCore_] := Module[{st, intro, unpacked, closed},
	st = newProofState[intsEnv, stmtCore, {}];
	intro = introduceAll[st];
	unpacked = Quiet @ catchKernelFailure[unpackConjunctionHypotheses[intro]];
	If[FailureQ[unpacked], unpacked = intro];
	closed = Quiet @ catchKernelFailure[proveIntegerLinearInState[unpacked]];
	If[ ! FailureQ[closed] && goalsClosedQ[closed],
		verifyProofInKernel[intsEnv, stmtCore, {}, closed],
		(* Also try if guard is i != 0 and inv is 0 <= i -> in fact 0 <= i && i != 0 implies 1 <= i! *)
		closed = Quiet @ catchKernelFailure[proveIntegerLinearWithDisequality[unpacked]];
		verifyProofInKernel[intsEnv, stmtCore, {}, closed]
	]
]

(* Handle hypotheses containing both integerLessEqual[0, i] and Not[i == 0]: unpack 0 <= i into i == 0 + k, Cases on k : ℕ!
   k = 0 gives i == 0 (contradicting Not[i == 0]); k = m + 1 gives i == m + 1 (so 1 <= i)! *)
proveIntegerLinearWithDisequality[proof_TypeTheoryProof] := Module[
	{d = First[proof], g, ctx, env, neqId, targetVar, leId, unpacked, kId, eqId, splitSt, closed},
	g = First[d["Goals"]];
	ctx = currentGoal[d, g]["Context"];
	env = d["Environment"];
	neqId = SelectFirst[Keys[ctx], Function[id, MatchQ[
		weakHeadNormalForm[env, ctx, ctx[id]["Type"]],
		dependentFunctionType[_, application[application[application[constantReference[HoldComplete[Equal], _], _], freeVariable[_]], _], constantReference[HoldComplete[False], _], _]
	]], None];
	If[ neqId === None,
		Failure["NoDisequality", <||>],

		(* Unpack all integer inequalities first, then Cases on the first slack natural variable k *)
		With[{goalInfo = extractIntegerOrderGoal[env, ctx, currentGoal[d, g]["Type"]]},
			If[ ! MatchQ[goalInfo, {_, _, _}],
				Failure["NotOrderGoal", <||>],

				With[{intIneqIds = Select[Keys[ctx], Function[id, MatchQ[extractIntegerOrderGoal[env, ctx, ctx[id]["Type"]], {_, _, _}]]]},
					If[ intIneqIds === {},
						Failure["NoIntIneq", <||>],

						With[{unpackedPair = unpackOneIntegerIneq[proof, First[intIneqIds], {}]},
							{st1 = First[unpackedPair], sl = Last[unpackedPair]},
							If[ FailureQ[st1] || sl === {},
								Failure["UnpackFailed", <||>],

								kId = First[First[sl]];
								With[{kName = currentGoal[First[st1], First[First[st1]["Goals"]]]["Context"][kId]["Name"]},
									splitSt = Quiet @ catchKernelFailure[Replace[kName, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][st1]]];
									If[ FailureQ[splitSt],
										splitSt,

										(* Branch 1 (k = 0): derive contradiction from eq : i == 0 + 0 and neq : i != 0!
										   Branch 2 (k = m + 1): prove goal by proveIntegerLinearInState! *)
										closeAllGoalsWith[splitSt, Function[cur,
											With[{sub = introduceAll[cur]},
												With[{res1 = Quiet @ catchKernelFailure[proveIntegerLinearInState[sub]]},
													If[ ! FailureQ[res1] && res1["Goals"] === {},
														res1,
														closeDisequalityZeroBranch[sub, neqId]
													]
												]
											]
										]]
									]
								]
							]
						]
					]
				]
			]
		]
	]
]

closeDisequalityZeroBranch[proof_TypeTheoryProof, neqId_Integer] := Module[{d = First[proof], g, ctx, env, eqTarget, eqGoalId, stepSt, closed},
	g = First[d["Goals"]];
	ctx = currentGoal[d, g]["Context"];
	env = d["Environment"];
	eqTarget = Replace[weakHeadNormalForm[env, ctx, ctx[neqId]["Type"]], dependentFunctionType[_, lhs_, _, _] :> lhs, _ :> None];
	If[ eqTarget === None,
		Failure["NoNeqTarget", <||>],

		eqGoalId = freshMetavariableId[];
		stepSt = proofState @ solveGoal[
			d,
			g,
			makeApplication[coreConstant[HoldComplete["falseElimination"]], {currentGoal[d, g]["Type"], Construct[application, freeVariable[neqId], metavariable[eqGoalId]]}],
			{eqGoalId -> <|"Context" -> ctx, "Type" -> eqTarget, "Case" -> None|>}
		];
		closed = Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][stepSt]];
		If[! FailureQ[closed] && goalsClosedQ[closed], closed, Quiet @ catchKernelFailure[TypeTheoryTactic["Ring"][stepSt]]]
	]
]

combineTwoImplicationProofs[env_, combinedStmt_, p1_TypeTheoryProof, p2_TypeTheoryProof, _, _, _] := Module[
	{st, intro, d, g, cur, ctx, ids, goalAnd, leftC, rightC, t1 = completedProofTerm[p1], t2 = completedProofTerm[p2], applied1, applied2, conjTerm, solved},
	st = newProofState[env, combinedStmt, {}];
	intro = introduceAll[st];
	d = First[intro];
	g = First[d["Goals"]];
	cur = currentGoal[d, g];
	ctx = cur["Context"];
	ids = Keys[ctx];
	goalAnd = weakHeadNormalForm[env, ctx, cur["Type"]];
	leftC = Last[First[goalAnd]];
	rightC = Last[goalAnd];
	applied1 = makeApplication[t1, freeVariable /@ ids];
	applied2 = makeApplication[t2, freeVariable /@ ids];
	conjTerm = makeApplication[coreConstant[HoldComplete["andIntroduction"]], {leftC, rightC, applied1, applied2}];
	solved = proofState @ solveGoal[d, g, conjTerm, {}];
	verifyProofInKernel[env, combinedStmt, {}, solved]
]

(* Synthesize a divergence invariant I(n, i) satisfied at init(witnessN), implying guard, and preserved by step *)
synthesizeDivergenceInvariant[initExpr_, guardExpr_, stepExpr_, witnessN_Integer] := Module[{candidates, initVal},
	initVal = Quiet[ReplaceAll[initExpr, \[FormalN] -> witnessN]];
	candidates = {
		\[FormalI] <= -1,
		\[FormalI] <= initVal,
		\[FormalI] >= 1,
		\[FormalI] >= initVal,
		\[FormalI] >= \[FormalN] && \[FormalI] >= 1,
		\[FormalI] <= \[FormalN] && \[FormalI] <= -1
	};
	SelectFirst[
		candidates,
		Function[inv,
			TrueQ[Quiet[ReplaceAll[inv, {\[FormalN] -> witnessN, \[FormalI] -> initVal}]]] &&
			TrueQ[TimeConstrained[Quiet @ Resolve[ForAll[{\[FormalI]}, Implies[ReplaceAll[inv, \[FormalN] -> witnessN], ReplaceAll[guardExpr, \[FormalN] -> witnessN] && ReplaceAll[inv, {\[FormalN] -> witnessN, \[FormalI] -> ReplaceAll[stepExpr, \[FormalN] -> witnessN]}]]], Integers], 1.5, False]]
		],
		None
	]
]

(* Kernel-prove the divergence invariant at witnessN:
   I(init(witnessN)) && ForAll[i : Integers, I(i) => (guard(i) && I(step(i)))]! *)
proveDivergenceInvariantInKernel[intsEnv_, initExpr_, guardExpr_, stepExpr_, witnessN_Integer, invExpr_] := Module[
	{initVal, invInst, guardInst, stepInst, iId, ctx, revMap, invCore, guardCore, invStepCore, initInvCore, pInit, pStep, pGuard, combined},
	initVal = Quiet[ReplaceAll[initExpr, \[FormalN] -> witnessN]];
	invInst = ReplaceAll[invExpr, \[FormalN] -> witnessN];
	guardInst = ReplaceAll[guardExpr, \[FormalN] -> witnessN];
	stepInst = ReplaceAll[stepExpr, \[FormalN] -> witnessN];
	iId = freshFreeVariable[];
	ctx = extendContext[<||>, iId, HoldComplete["i"], coreIntegers[], "Explicit"];
	revMap = Association[\[FormalI] -> iId];
	initInvCore = wlCondToCoreIn[intsEnv, <||>, Integers, normalizeIntegerGuard[ReplaceAll[invInst, \[FormalI] -> initVal]]];
	invCore = wlCondToCoreIn[intsEnv, revMap, Integers, normalizeIntegerGuard[invInst]];
	invStepCore = wlCondToCoreIn[intsEnv, revMap, Integers, normalizeIntegerGuard[ReplaceAll[invInst, \[FormalI] -> stepInst]]];
	guardCore = wlCondToCoreIn[intsEnv, revMap, Integers, normalizeIntegerGuard[guardInst]];
	If[ MemberQ[{initInvCore, invCore, invStepCore, guardCore}, $Failed],
		Failure["UntranslatableDivergence", <||>],

		With[
			{
				stepStmt = makeDependentFunctionType[ctx, {iId}, coreImplication[invCore, invStepCore]],
				guardStmt = makeDependentFunctionType[ctx, {iId}, coreImplication[invCore, guardCore]]
			},
			pInit = enhancedProveCore[intsEnv, initInvCore, {}, 1.5];
			pStep = proveIntegerImplicationGuard[intsEnv, stepStmt];
			pGuard = proveIntegerImplicationGuard[intsEnv, guardStmt];
			(* Even if guard is i != 0 (not an order inequality), prove i <= -1 => i != 0! *)
			If[ FailureQ[pGuard],
				pGuard = proveIntegerOrderImpliesDisequality[intsEnv, guardStmt]
			];
			(* A recursion with no base test has the guard True *)
			If[ FailureQ[pGuard] && guardInst === True,
				pGuard = enhancedProveCore[intsEnv, guardStmt, {}, 1.5]
			];
			If[ FailureQ[pInit] || FailureQ[pStep] || FailureQ[pGuard],
				Failure["DivergenceProofFailed", <||>],

				(* Package into a single kernel-checked theorem: I(init) && (ForAll[i, I(i) => guard(i)] && ForAll[i, I(i) => I(step(i))]) *)
				With[
					{
						rightConj = coreConjunction[guardStmt, stepStmt],
						fullStmt = coreConjunction[initInvCore, coreConjunction[guardStmt, stepStmt]],
						st = newProofState[intsEnv, coreConjunction[initInvCore, coreConjunction[guardStmt, stepStmt]], {}]
					},
					{
						proofTerm = makeApplication[
							coreConstant[HoldComplete["andIntroduction"]],
							{
								initInvCore,
								rightConj,
								completedProofTerm[pInit],
								makeApplication[coreConstant[HoldComplete["andIntroduction"]], {guardStmt, stepStmt, completedProofTerm[pGuard], completedProofTerm[pStep]}]
							}
						]
					},
					verifyProofInKernel[intsEnv, fullStmt, {}, proofState @ solveGoal[First[st], First[First[st]["Goals"]], proofTerm, {}]]
				]
			]
		]
	]
]

(* Prove ForAll[i, i <= -1 => i != 0] or ForAll[i, 1 <= i => i != 0] in Integers *)
proveIntegerOrderImpliesDisequality[intsEnv_, stmtCore_] := Module[{st, intro, rew, d2, g2, ctx2, closedHyp, closed},
	st = newProofState[intsEnv, stmtCore, {}];
	(* Introduce with distinct explicit names so Rewrite ... "At" -> hLe unambiguously targets the order hypothesis! *)
	intro = Quiet @ catchKernelFailure[runTactics[st, {TypeTheoryTactic["Introduce", "iVal", "hOrder", "hEq"]}]];
	If[ FailureQ[intro],
		intro,

		rew = Quiet @ catchKernelFailure[TypeTheoryTactic["Rewrite", "hEq", "At" -> "hOrder"][intro]];
		If[ FailureQ[rew],
			Failure["RewriteAtFailed", <||>],

			d2 = First[rew];
			g2 = First[d2["Goals"]];
			ctx2 = currentGoal[d2, g2]["Context"];
			closedHyp = SelectFirst[Keys[ctx2], Function[id,
				! FailureQ[proveFromCore[intsEnv, coreNegation[intsEnv, ctx2[id]["Type"]], {}, {TypeTheoryTactic["Decide"]}]]
			], None];
			If[ closedHyp === None,
				Failure["NotContradictory", <||>],

				With[{negProof = proveFromCore[intsEnv, coreNegation[intsEnv, ctx2[closedHyp]["Type"]], {}, {TypeTheoryTactic["Decide"]}]},
					closed = proofState @ solveGoal[d2, g2, Construct[application, completedProofTerm[negProof], freeVariable[closedHyp]], {}];
					verifyProofInKernel[intsEnv, stmtCore, {}, closed]
				]
			]
		]
	]
]

(* Synthesize a clean termination precondition A(n) separating terminating inputs from diverging inputs *)
synthesizeTerminationPrecondition[initExpr_, guardExpr_, stepExpr_, termInputs_List, divInputs_List] := Module[{minTerm, maxTerm, candidates},
	minTerm = Min[termInputs];
	maxTerm = Max[termInputs];
	candidates = {
		<|"ParamCond" -> (0 <= \[FormalN]), "StateInvariant" -> (0 <= \[FormalI]), "Display" -> "0 <= n"|>,
		<|"ParamCond" -> (\[FormalN] <= 0), "StateInvariant" -> (\[FormalI] <= 0), "Display" -> "n <= 0"|>,
		<|"ParamCond" -> (1 <= \[FormalN]), "StateInvariant" -> (1 <= \[FormalI]), "Display" -> "1 <= n"|>,
		<|"ParamCond" -> (minTerm <= \[FormalN]), "StateInvariant" -> (minTerm <= \[FormalI]), "Display" -> ToString[minTerm] <> " <= n"|>
	};
	SelectFirst[
		candidates,
		Function[c,
			AllTrue[termInputs, Function[k, TrueQ[Quiet[ReplaceAll[c["ParamCond"], \[FormalN] -> k]]]]] &&
			AllTrue[divInputs, Function[k, ! TrueQ[Quiet[ReplaceAll[c["ParamCond"], \[FormalN] -> k]]]]]
		],
		None
	]
]


(* ::Section:: *)
(*Optional LLMFunction Integration (Strictly Untrusted Candidate Generator)*)


(* Readable Wolfram Language input string for a TypeTheoryTerm (never dumps internal Association guts). *)
termToPromptString[term_TypeTheoryTerm] := With[{expr = Quiet[TypeTheoryExpression[term]]},
	If[ FailureQ[expr] || MatchQ[expr, _TypeTheoryExpression],
		ToString[term, InputForm],
		ToString[expr, InputForm]
	]
]

$standardPromptConstants = {
	HoldComplete[Equal], HoldComplete[Unequal], HoldComplete[Plus], HoldComplete[Times], HoldComplete[Power], HoldComplete[Subtract],
	HoldComplete[LessEqual], HoldComplete[Less], HoldComplete[GreaterEqual], HoldComplete[Greater],
	HoldComplete[And], HoldComplete[Or], HoldComplete[Not], HoldComplete[Implies], HoldComplete[Equivalent],
	HoldComplete[True], HoldComplete[False], HoldComplete[Exists], HoldComplete[NonNegativeIntegers], HoldComplete[Integers],
	HoldComplete[Rationals], HoldComplete[Booleans], HoldComplete[List], HoldComplete[Option], HoldComplete[Expressions],
	HoldComplete["zero"], HoldComplete["successor"], HoldComplete["{}"], HoldComplete["Prepend"],
	HoldComplete["true"], HoldComplete["false"], HoldComplete["none"], HoldComplete["some"],
	HoldComplete[Join], HoldComplete[Length], HoldComplete[Map], HoldComplete[Reverse], HoldComplete[Append]
}

(* Summarize user-declared / non-core constants referenced in coreStmt (and recent user declarations) so the LLM knows what can be unfolded or used. *)
environmentUserContextForPrompt[environment_, coreStmt_] := Module[{libStore, baseNames, allNames, userNames, refNames, names, lines},
	libStore = If[ MatchQ[environment, TypeTheoryEnvironment[_Symbol]],
		First[environment]["Library"],
		None
	];
	baseNames = If[ MatchQ[libStore, _Symbol] && environmentQ[TypeTheoryEnvironment[libStore]] && environmentCount[TypeTheoryEnvironment[libStore]] <= 50000,
		environmentNames[TypeTheoryEnvironment[libStore]],
		{}
	];
	allNames = If[environmentCount[environment] <= 50000, environmentNames[environment], {}];
	userNames = Select[
		Complement[allNames, baseNames],
		Function[n, constantDeclaredQ[environment, n] && ! MemberQ[$standardPromptConstants, n]]
	];
	refNames = Select[
		Cases[coreStmt, constantReference[name_HoldComplete, _] :> name, Infinity],
		Function[n, constantDeclaredQ[environment, n] && ! MemberQ[$standardPromptConstants, n]]
	];
	names = DeleteDuplicates[Join[refNames, Take[userNames, -Min[6, Length[userNames]]]]];
	If[ names === {},
		"",
		lines = Function[n,
			With[{rec = constantRecord[environment, n]},
				With[
					{
						typeTerm = If[ AssociationQ[rec] && Lookup[rec, "Type", None] =!= None,
							termToPromptString[coreToTypeTheoryTerm[environment, <||>, rec["Type"]]],
							"Unknown"
						],
						hint = If[ AssociationQ[rec] && Lookup[rec, "Kind", ""] === "Definition",
							" (definition; unfold with \"RewriteRepeated\"[" <> nameToKey[n] <> "])",
							" (" <> ToLowerCase[Lookup[rec, "Kind", "constant"]] <> ")"
						]
					},
					"- " <> nameToKey[n] <> " : " <> typeTerm <> hint
				]
			]
		] /@ Take[names, UpTo[8]];
		"Relevant constants in environment:\n" <> StringRiffle[lines, "\n"] <> "\n"
	]
]

(* Resolve LLMEvaluator option: Automatic uses Wolfram AI's default model; a String adds prompt guidance. *)
resolveLLMEvaluator[Automatic] := Automatic
resolveLLMEvaluator[guidance_String] := LLMConfiguration[<|"Prompts" -> guidance|>]
resolveLLMEvaluator[eval_] := eval

(* Build an LLMFunction with optional custom LLMEvaluator; returns {} if LLM functionality is unavailable. *)
invokeLLMCandidates[prompt_String, llmEval_, timeLimit_ : 30] := Module[{resolvedEval, fn, raw},
	If[ ! NameQ["System`LLMFunction"],
		{},

		resolvedEval = resolveLLMEvaluator[llmEval];
		fn = Quiet[
			If[ resolvedEval === Automatic,
				LLMFunction[prompt],
				LLMFunction[prompt, LLMEvaluator -> resolvedEval]
			]
		];
		If[ FailureQ[fn] || ! MatchQ[fn, _LLMFunction],
			{},

			raw = CheckAbort[TimeConstrained[Quiet[fn[]], Max[25, timeLimit], $Aborted], $Aborted];
			If[ StringQ[raw],
				parseLLMWolframExpressions[raw],
				{}
			]
		]
	]
]

(* Extract candidate WL expressions (one per line or fenced code block) as HoldComplete expressions without evaluating them! *)
parseLLMWolframExpressions[text_String] := Module[{unwrapped, lines, parsedLines, blockExprs},
	unwrapped = StringReplace[text, {
		"```" ~~ LetterCharacter ... ~~ "\n" -> "\n",
		"```" -> ""
	}];
	lines = Select[
		StringTrim /@ StringSplit[unwrapped, "\n"],
		Function[line, line =!= "" && ! StringStartsQ[line, "#" | "(*" | "//"]]
	];
	parsedLines = DeleteCases[
		Function[line,
			With[
				{
					cleaned = StringTrim @ StringReplace[
						line,
						{
							StartOfString ~~ (DigitCharacter .. ~~ ("." | ")") | "-" | "*") ~~ Whitespace -> "",
							StartOfString ~~ "`" -> "",
							"`" ~~ EndOfString -> "",
							";" ~~ EndOfString -> ""
						}
					]
				},
				Quiet @ Check[ToExpression[cleaned, InputForm, HoldComplete], None]
			]
		] /@ Take[lines, UpTo[12]],
		None | $Failed
	];
	(* Also try parsing fenced blocks or the whole text as a single multi-line WL expression if line parsing missed it *)
	blockExprs = DeleteCases[
		Quiet @ Check[ToExpression[#, InputForm, HoldComplete], None] & /@
			StringCases[text, "```" ~~ LetterCharacter ... ~~ "\n" ~~ Shortest[body__] ~~ "```" :> StringTrim[body]],
		None | $Failed
	];
	DeleteDuplicates[Join[parsedLines, blockExprs]]
]

(* Run an LLM-proposed tactic list safely; if a few easy subgoals remain, try Automatic on them before kernel verification. *)
runLLMTacticCandidate[environment_, coreStmt_, uParams_List, surfaceTerm_, HoldComplete[tactics_List]] := Module[{proof, safety = 0},
	proof = Quiet @ catchKernelFailure[TypeTheoryProof[surfaceTerm, tactics]];
	If[ MatchQ[proof, _TypeTheoryProof] && ! goalsClosedQ[proof],
		While[ MatchQ[proof, _TypeTheoryProof] && ! goalsClosedQ[proof] && safety < 6,
			safety++;
			With[{next = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][proof]]},
				If[ MatchQ[next, _TypeTheoryProof] && Length[First[next]["Goals"]] < Length[First[proof]["Goals"]],
					proof = next,
					Break[]
				]
			]
		]
	];
	verifyProofInKernel[environment, coreStmt, uParams, proof]
]
runLLMTacticCandidate[___] := Failure["InvalidCandidate", <||>]

tryLLMDetermination[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, llmEval_, timeLimit_ : 30] := Module[
	{prompt, exprs, result = None, ctxInfo},
	ctxInfo = environmentUserContextForPrompt[environment, coreStmt];
	prompt = StringJoin[
		"You are assisting a dependent type theory theorem prover (WolframInstitute`TypeTheory`).\n",
		"Proposition: ", termToPromptString[surfaceTerm], "\n",
		ctxInfo,
		"Available tactics (written as Wolfram Language expressions inside a List):\n",
		"- \"Introduce\"[x, y, ...] : introduce universal variables or hypotheses\n",
		"- \"Induction\"[n] : structural induction on NonNegativeIntegers (creates 2 goals: base 0, then successor with k and ih introduced via \"Introduce\"[k, ih]) or List (base {}, then \"Introduce\"[x, rest, ih])\n",
		"- \"Cases\"[x] : case split\n",
		"- \"RewriteRepeated\"[f, g, ...] : unfold definitions or rewrite with hypotheses (automatically closes a goal if both sides become identical!)\n",
		"- \"Rewrite\"[h] : rewrite with equality hypothesis h\n",
		"- \"Reflexivity\", \"Assumption\", \"Decide\", \"Ring\", \"PolynomialReduce\", \"LinearArithmetic\", \"NonlinearArithmetic\", \"SumOfSquares\", \"FindEquationalProof\", \"Witness\", \"Classical\", Automatic\n",
		"Example for recursive natural number proof: {\"Introduce\"[n], \"Induction\"[n], \"RewriteRepeated\"[f], \"Introduce\"[k, ih], \"RewriteRepeated\"[f], \"PolynomialReduce\"}\n",
		"Example for list induction proof: {\"Introduce\"[a, b], \"Induction\"[a], \"RewriteRepeated\"[f, Join], \"Ring\", \"Introduce\"[x, rest, ih], \"RewriteRepeated\"[f, Join, ih], \"Ring\"}\n",
		"Return 3 to 5 candidate Wolfram Language tactic lists, one complete List per line, valid InputForm, no commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	Scan[
		Function[heldExpr,
			If[ result === None && MatchQ[heldExpr, HoldComplete[_List]],
				With[{ver = runLLMTacticCandidate[environment, coreStmt, uParams, surfaceTerm, heldExpr]},
					If[ ! FailureQ[ver],
						result = determineResult[
							"Proved",
							surfaceTerm,
							ver,
							None,
							None,
							None,
							compDecidable,
							"LLMVerified",
							<|"Tactics" -> Replace[heldExpr, HoldComplete[t_] :> HoldForm[t]]|>
						]
					]
				]
			]
		],
		exprs
	];
	result
]

abduceViaLLM[environment_, coreStmt_, varContext_, varIds_List, bodyCore_, uParams_List, llmEval_, timeLimit_ : 30] := Module[
	{prompt, exprs, scope, results = {}, ctxInfo, varSummary},
	ctxInfo = environmentUserContextForPrompt[environment, coreStmt];
	varSummary = StringRiffle[
		KeyValueMap[
			Function[{id, e}, nameToKey[e["Name"]] <> " : " <> termToPromptString[coreToTypeTheoryTerm[environment, <||>, e["Type"]]]],
			varContext
		],
		", "
	];
	prompt = StringJoin[
		"You are proposing sensible, non-vacuous, non-trivial missing assumptions for an unprovable proposition in WolframInstitute`TypeTheory`.\n",
		"Proposition: ", termToPromptString[coreToTypeTheoryTerm[environment, <||>, coreStmt]], "\n",
		ctxInfo,
		If[ varSummary =!= "", "Bound variables in scope: " <> varSummary <> "\n", "" ],
		"Use valid Wolfram Language TypeTheory surface syntax:\n",
		"- Local guard over bound variables (e.g. b <= a, c != 0, 4 <= n)\n",
		"- Or closed global proposition (e.g. ForAll[{Typed[x, NonNegativeIntegers]}, g[g[x]] == x] or ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]])\n",
		"- Connectives: ForAll, Exists, Implies, And, Or, Not, ==, !=, <=, <, NonNegativeIntegers, Integers, TypeUniverse[0]\n",
		"Return 3 to 5 sensible candidate assumptions, one per line, valid InputForm. Never return False, True, or the proposition itself. No commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	scope = contextScope[varContext];
	Scan[
		Function[heldExpr,
			(* Closed global propositions elaborate without local variables; open guards elaborate in varContext *)
			With[{globalElab = Quiet @ catchKernelFailure[elaborateClosedTerm[environment, heldExpr, universeSort[0], uParams]]},
				If[ ! FailureQ[globalElab] && ListQ[globalElab],
					AppendTo[results, <|"Scope" -> "Global", "CoreAssumption" -> First[globalElab], "Method" -> "LLM"|>],

					With[{localElab = Quiet @ catchKernelFailure[elaborateInContext[environment, varContext, scope, heldExpr, universeSort[0]]]},
						If[ ! FailureQ[localElab] && ListQ[localElab],
							AppendTo[results, <|"Scope" -> "Local", "CoreAssumption" -> First[localElab], "Method" -> "LLM"|>]
						]
					]
				]
			]
		],
		exprs
	];
	results
]

deriveConsequencesViaLLM[environment_, coreStmt_, uParams_List, llmEval_, timeLimit_ : 30] := Module[
	{prompt, exprs, results = {}, ctxInfo},
	ctxInfo = environmentUserContextForPrompt[environment, coreStmt];
	prompt = StringJoin[
		"You are proposing sensible, non-trivial mathematical consequences of an assumed proposition in WolframInstitute`TypeTheory`.\n",
		"Assumed proposition: ", termToPromptString[coreToTypeTheoryTerm[environment, <||>, coreStmt]], "\n",
		ctxInfo,
		"Use valid Wolfram Language TypeTheory surface syntax: ForAll[{Typed[x, NonNegativeIntegers]}, ...], Exists[{Typed[x, NonNegativeIntegers]}, ...], Implies[a, b], And[a, b], Or[a, b], Not[a], ==, !=, <=, <, NonNegativeIntegers, Integers, TypeUniverse[0].\n",
		"Return 3 to 5 sensible, provable, non-trivial consequence propositions, one per line, valid InputForm. Avoid True, the proposition itself, or trivial disjunctions. No commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	Scan[
		Function[heldExpr,
			With[{elab = Quiet @ catchKernelFailure[elaborateClosedTerm[environment, heldExpr, universeSort[0], uParams]]},
				If[ ! FailureQ[elab] && ListQ[elab],
					AppendTo[results, <|"CoreConsequence" -> First[elab], "Method" -> "LLM"|>]
				]
			]
		],
		exprs
	];
	results
]

tryLLMRankingFunction[intsEnv_, HoldComplete[symbol_Symbol], spec_Association, llmEval_, timeLimit_ : 30] := Module[{prompt, exprs, result = None},
	prompt = StringJoin[
		"Propose a candidate integer ranking function mu(n, i) (in terms of variables n and i) proving termination of this loop:\n",
		"Init: i = ", ToString[ReplaceAll[spec["Init"], \[FormalN] -> n], InputForm], "\n",
		"Guard: ", ToString[ReplaceAll[spec["Guard"], {\[FormalN] -> n, \[FormalI] -> i}], InputForm], "\n",
		"Step: i = ", ToString[ReplaceAll[spec["Step"], {\[FormalN] -> n, \[FormalI] -> i}], InputForm], "\n",
		"Return 1 to 3 linear integer expressions in n and i (one per line, e.g. n - i + 1). No commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	Scan[
		Function[heldExpr,
			If[ result === None,
				With[{mu = Replace[heldExpr, HoldComplete[e_] :> ReplaceAll[e, {Global`n -> \[FormalN], Global`i -> \[FormalI]}]]},
					With[{proof = proveAffineRankingInKernel[intsEnv, spec["Guard"], spec["Step"], True, mu]},
						If[ ! FailureQ[proof],
							result = <|
								"Status" -> "Terminating",
								"Target" -> HoldForm[symbol],
								"Measure" -> ReplaceAll[mu, {\[FormalN] -> "n", \[FormalI] -> "i"}],
								"Statement" -> proof["Statement"],
								"Proof" -> proof,
								"Method" -> "LLMRankingFunctionVerified",
								"Verified" -> True
							|>
						]
					]
				]
			]
		],
		exprs
	];
	result
]
