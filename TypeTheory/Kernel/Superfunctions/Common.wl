(* ::Package:: *)

(*
The superfunctions' shared ground: their proof states, the core terms they build, the elaboration of a held
proposition, the time budget each step's limit scales with, and the trust gate. Every file of the superfunctions is
UNTRUSTED: it lies outside $trustedSources, and every proof a superfunction returns as verified is checked again by the
kernel's type checker in verifyProofInKernel before it leaves.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[budgetScaled]
PackageScoped[conclusionName]
PackageScoped[contextScope]
PackageScoped[coreBooleans]
PackageScoped[coreComplexity]
PackageScoped[coreConjunction]
PackageScoped[coreConstant]
PackageScoped[coreDisjunction]
PackageScoped[coreEquality]
PackageScoped[coreExists]
PackageScoped[coreFalse]
PackageScoped[coreImplication]
PackageScoped[coreIntegerAddition]
PackageScoped[coreIntegerLess]
PackageScoped[coreIntegerLessEqual]
PackageScoped[coreIntegerLiteral]
PackageScoped[coreIntegerMultiplication]
PackageScoped[coreIntegerNegation]
PackageScoped[coreIntegerOfNatural]
PackageScoped[coreIntegers]
PackageScoped[coreNaturalLess]
PackageScoped[coreNaturalLessEqual]
PackageScoped[coreNaturalPlus]
PackageScoped[coreNaturalPower]
PackageScoped[coreNaturals]
PackageScoped[coreNaturalTimes]
PackageScoped[coreNegation]
PackageScoped[coreRationals]
PackageScoped[coreTrue]
PackageScoped[currentGoal]
PackageScoped[deadlineExceededQ]
PackageScoped[decidableInstanceQ]
PackageScoped[extractCounterexampleFromProof]
PackageScoped[extractWitnessFromProof]
PackageScoped[flattenConjunctions]
PackageScoped[goalsClosedQ]
PackageScoped[integerTypeQ]
PackageScoped[introduceAll]
PackageScoped[mentionedFreeVariables]
PackageScoped[nameToKey]
PackageScoped[naturalNumberTypeQ]
PackageScoped[neededContext]
PackageScoped[newProofState]
PackageScoped[peelLeadingDataBinders]
PackageScoped[pendingAbstraction]
PackageScoped[proofAxiomSummary]
PackageScoped[proofState]
PackageScoped[rationalTypeQ]
PackageScoped[remainingBudget]
PackageScoped[reportProgress]
PackageScoped[resolveEnvironmentArg]
PackageScoped[resolveProposition]
PackageScoped[retryProofBudget]
PackageScoped[runTactics]
PackageScoped[solveGoal]
PackageScoped[splitPropositionalImplication]
PackageScoped[$standardAxiomNames]
PackageScoped[statementQ]
PackageScoped[$superfunctionDeadline]
PackageScoped[$superfunctionScale]
PackageScoped[superfunctionScale]
PackageScoped[useHeuristicQ]
PackageScoped[useLLMQ]
PackageScoped[verifyProofInKernel]
PackageScoped[withSuperfunctionProgress]


(* ::Section:: *)
(*Usage Messages*)


verifyProofInKernel::usage = "verifyProofInKernel[environment, coreStatement, universeParameters, proof] verifies with the trusted kernel that proof is finished and its proof term has type coreStatement in environment."

budgetScaled::usage = "budgetScaled[seconds] gives seconds, a step's time limit at the default budget, scaled by $superfunctionScale."
conclusionName::usage = "conclusionName[type] gives the name of the head constant of the conclusion of type, past its binders, or None."
contextScope::usage = "contextScope[context] gives the names of the entries of context with their free variables and types, name -> {freeVariable[id], type}."
coreBooleans::usage = "coreBooleans[] gives the core type Booleans."
coreComplexity::usage = "coreComplexity[term] gives the number of nodes of the core term term, the measure by which simpler assumptions and consequences come first."
coreConjunction::usage = "coreConjunction[left, right] gives the core proposition And[left, right]."
coreConstant::usage = "coreConstant[name, levels] gives the core reference to the constant name, HoldComplete[...], at the universe levels levels.\n\
coreConstant[name] uses no levels."
coreDisjunction::usage = "coreDisjunction[left, right] gives the core proposition Or[left, right]."
coreEquality::usage = "coreEquality[type, left, right, levels] gives the core equation left == right of type at the universe levels levels.\n\
coreEquality[type, left, right] uses the levels {1}."
coreExists::usage = "coreExists[type, name, body, levels] gives the core proposition Exists of the predicate binding name of type in body.\n\
coreExists[type, name, body] uses the levels {1}."
coreFalse::usage = "coreFalse[] gives the core proposition False."
coreImplication::usage = "coreImplication[premise, conclusion] gives the core implication premise -> conclusion."
coreIntegerAddition::usage = "coreIntegerAddition[left, right] gives left + right of integers."
coreIntegerLess::usage = "coreIntegerLess[left, right] gives left < right of integers."
coreIntegerLessEqual::usage = "coreIntegerLessEqual[left, right] gives left <= right of integers."
coreIntegerLiteral::usage = "coreIntegerLiteral[n] gives the core integer literal n."
coreIntegerMultiplication::usage = "coreIntegerMultiplication[left, right] gives left right of integers."
coreIntegerNegation::usage = "coreIntegerNegation[term] gives the integer -term."
coreIntegerOfNatural::usage = "coreIntegerOfNatural[term] gives the integer of the natural number term."
coreIntegers::usage = "coreIntegers[] gives the core type of integers."
coreNaturalLess::usage = "coreNaturalLess[left, right] gives left < right of natural numbers."
coreNaturalLessEqual::usage = "coreNaturalLessEqual[left, right] gives left <= right of natural numbers."
coreNaturalPlus::usage = "coreNaturalPlus[left, right] gives left + right of natural numbers."
coreNaturalPower::usage = "coreNaturalPower[base, exponent] gives base^exponent of natural numbers."
coreNaturals::usage = "coreNaturals[] gives the core type of natural numbers."
coreNaturalTimes::usage = "coreNaturalTimes[left, right] gives left right of natural numbers."
coreNegation::usage = "coreNegation[environment, statement] gives Not[statement], or statement -> False where environment declares no Not."
coreRationals::usage = "coreRationals[] gives the core type of rationals."
coreTrue::usage = "coreTrue[] gives the core proposition True."
currentGoal::usage = "currentGoal[data, goal] gives <|\"Context\", \"Type\"|> of the goal of the proof state data, its metavariables instantiated."
deadlineExceededQ::usage = "deadlineExceededQ[] gives True if $superfunctionDeadline has passed."
decidableInstanceQ::usage = "decidableInstanceQ[environment, coreStatement, universeParameters] gives True if an instance of Decidable[coreStatement] is found in environment."
extractCounterexampleFromProof::usage = "extractCounterexampleFromProof[environment, universalCore, proof] gives the values, <|name -> value, ...|>, at which the proof of the negation of the universal statement universalCore instantiates it, or None."
extractWitnessFromProof::usage = "extractWitnessFromProof[environment, existentialCore, proof] gives the witnesses, <|name -> value, ...|>, of the proof of the existential statement existentialCore, or None."
flattenConjunctions::usage = "flattenConjunctions[proposition] gives the conjuncts of the nested conjunction proposition, {proposition} for any other."
goalsClosedQ::usage = "goalsClosedQ[proof] gives True if the proof state proof has no goals left, read from its data without building the goals' display."
integerTypeQ::usage = "integerTypeQ[environment, type] gives True if type is the integers of an environment that declares them."
introduceAll::usage = "introduceAll[proof] introduces the leading binders and hypotheses of the first goal of proof, as far as \"Introduce\" goes."
mentionedFreeVariables::usage = "mentionedFreeVariables[term] gives the ids of the free variables in term, sorted."
nameToKey::usage = "nameToKey[HoldComplete[name]] gives the string of the name name, a symbol or a string.\n\
nameToKey[other] gives ToString[other]."
naturalNumberTypeQ::usage = "naturalNumberTypeQ[environment, context, type] gives True if type reduces to the natural numbers."
neededContext::usage = "neededContext[context, term] gives the entries of context that term mentions, with the entries their types and values mention, and so on."
newProofState::usage = "newProofState[environment, statement, universeParameters] gives a proof state with the core statement as its one goal."
peelLeadingDataBinders::usage = "peelLeadingDataBinders[environment, context, term] gives <|\"Context\", \"VariableIds\", \"Body\"|>, the leading binders of term that are no propositions as free variables and the body under them."
pendingAbstraction::usage = "pendingAbstraction[context, ids, body] stands in a partial proof term for the abstraction of body over the free variables ids of context, made once the proof is finished (verifyProofInKernel)."
proofAxiomSummary::usage = "proofAxiomSummary[proof] gives <|\"Axioms\" -> closure, \"Constructive\" -> bool|>, the axioms the proof uses and whether none of them is classical."
proofState::usage = "proofState[data] gives the TypeTheoryProof of the proof state data."
rationalTypeQ::usage = "rationalTypeQ[environment, type] gives True if type is the rationals of an environment that declares them."
remainingBudget::usage = "remainingBudget[fallback] gives fallback seconds bounded by the time left before $superfunctionDeadline, at least 0.2.\n\
remainingBudget[] uses a fallback of 5 seconds."
reportProgress::usage = "reportProgress[text, fraction] sets the text and the fraction the progress display of the running superfunction shows.\n\
reportProgress[text] leaves the fraction Indeterminate."
resolveEnvironmentArg::usage = "resolveEnvironmentArg[environment] gives environment, a TypeTheoryEnvironment.\n\
resolveEnvironmentArg[name] gives the library environment named name.\n\
resolveEnvironmentArg[other] gives a Failure."
resolveProposition::usage = "resolveProposition[statement, environment] elaborates the held statement, a surface proposition or a TypeTheoryTerm, in environment, Automatic for the default, and gives <|\"Environment\", \"CoreStatement\", \"UniverseParameters\", \"SurfaceTerm\"|>, or a Failure where it is no proposition."
retryProofBudget::usage = "retryProofBudget[floor, candidatesLeft] gives the time a candidate's proof gets when it tries again after running out of floor seconds: twice its share of the budget left among candidatesLeft candidates and at least 2 floor, bounded by the deadline; 4 floor without a deadline."
runTactics::usage = "runTactics[state, tactics] applies the tactics to the proof state state in turn, stopping at the first Failure."
solveGoal::usage = "solveGoal[data, goal, term, newGoals] gives the proof state data with goal assigned term and the goals newGoals, a list of id -> <|\"Context\", \"Type\", \"Case\"|>, added in front."
splitPropositionalImplication::usage = "splitPropositionalImplication[environment, context, term] gives <|\"Premises\" -> {p1, ...}, \"Consequent\" -> c|> of the implication p1 -> ... -> c, no premises for any other proposition."
$standardAxiomNames::usage = "$standardAxiomNames is the list of the names of the prelude's standard axioms and ExpressionEvaluate, which the search for models and the abduction of axioms leave out."
statementQ::usage = "statementQ[Unevaluated[expression]] gives True if expression can be a statement: not an Association and free of patterns outside rules."
$superfunctionDeadline::usage = "$superfunctionDeadline is the absolute time at which the running superfunction's time budget ends, Infinity outside one."
$superfunctionScale::usage = "$superfunctionScale is the factor by which a step's time limit, given at the default budget of 15 seconds, scales with the budget of the call: 1 at that budget, 4 without a time limit."
superfunctionScale::usage = "superfunctionScale[timeBudget] gives the scale of a call with the time budget timeBudget: timeBudget / 15, or 4 for Infinity."
useHeuristicQ::usage = "useHeuristicQ[method] gives True if the Method option value method includes the offline heuristics, as Automatic does."
useLLMQ::usage = "useLLMQ[method] gives True if the Method option value method includes \"LLM\"."
withSuperfunctionProgress::usage = "withSuperfunctionProgress[title, progress, timeBudget, body] evaluates body with $superfunctionDeadline set timeBudget seconds ahead, showing a progress display titled title where progress, the ProgressReporting option, asks for one."


(* ::Section:: *)
(*Function Definitions*)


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

(* whether a proof state has no goals left, read from its data: its property "Goals" builds each goal's display, which
   took most of a saturation's rewriting under dozens of hypotheses (2026-12-01) *)
goalsClosedQ[TypeTheoryProof[data_Association]] := data["Goals"] === {}
goalsClosedQ[_] := False

(* Introduce all leading binders of a proof state *)
introduceAll[TypeTheoryProof[data_Association]] := If[ data["Goals"] === {},
	TypeTheoryProof[data],
	proofState[introducedHypotheses[data, First[data["Goals"]], 0]]
]

$standardAxiomNames = HoldComplete /@ {"choice", "propositionalExtensionality", "quotientSoundness", ExpressionEvaluate}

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

flattenConjunctions[application[application[constantReference[HoldComplete[And], _], a_], b_]] := Join[flattenConjunctions[a], flattenConjunctions[b]]
flattenConjunctions[other_] := {other}
