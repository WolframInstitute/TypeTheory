(* ::Package:: *)

(*
FindProof: TypeTheoryFindProof, a proof of a statement that a first-order prover finds and the kernel checks.

The bridge from the prover to a proof has four stages, which the tactic "FindProof" runs (ProofStates.wl):

	introduction   the statement's variables and hypotheses become the context of a goal, an equation
	selection      SInE picks the premises, theorems and axioms of the environment that are equations of the goal's
	               type for all values of their variables, by the constants they share with the goal
	search         the prover gets the goal, the premises and the hypotheses as Wolfram equations: THVMLink's
	               TFindProof where it is installed and loads, else Wolfram's FindEquationalProof
	replay         each step of the prover's ProofObject becomes a core proof (Equational.wl), which the kernel checks

SInE (Hoder and Voronkov, 2011) takes a premise by its rarest constants, those that occur in at most $premiseTolerance
times as many premises as its rarest one: from the constants of the goal, each round takes the premises that the constants
reached so far trigger, and their constants are reached in turn. In a round, a premise triggered by a rarer constant comes
first, by its number of occurrences, as MePo weighs constants by rarity: a goal with Mod and Plus takes the theorems Mod
triggers before the arithmetic laws Plus triggers, which would otherwise fill a bound on the premises. SInE ranks; the
premises it never reaches follow in the order of the environment, so that a small theory gives all of its premises, as a
group's inverse law, whose one rare constant the goal of its identity law lacks.
Selection reads the statement of every constant of the environment: over $premiseScanLimit constants, as in a lazy archive
of a large library, which it would decode whole, only named premises are taken.

A goal that is no equation once introduced takes the first-order route, the one CoqHammer takes, where a prover of TPTP
problems runs in the kernel's process: the goal closed over its context is a formula of TFA (TPTP.wl), and the premises
are those SInE selects among the environment's theorems, axioms and definitions that state first-order formulas. The
prover proves the problem as text and gives its proof in TSTP, each step of which is proved again in the kernel's terms
(Reconstruction.wl, derivationProof); where a step is not, the premises the proof cites are the only theorems from which
lemmaSaturationProof proves the goal again. The prover is THVMLink's TFindProof where its
ATP`$TPTPInProcess says that TPTP text is proved in the kernel's process (clausalProver). TypeTheory never runs THVMLink's
FindProof program, another process: without the in-process prover such a goal fails as before.

THVMLink is no dependency of this paclet. It is looked for on first use, loaded with the context path restored, and
called by its full name; a version before $minimumTHVMLinkVersion can state its axioms wrongly, and Windows has no
library of it yet. Nothing here is trusted: the kernel checks the proof term.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryFindProof]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[$clausalProver]
PackageScoped[$premiseScanLimit]
PackageScoped[$theoremProver]
PackageScoped[clausalProver]
PackageScoped[derivationProof]
PackageScoped[equationalProver]
PackageScoped[firstOrderCandidates]
PackageScoped[firstOrderPremise]
PackageScoped[firstOrderProblem]
PackageScoped[firstOrderProverAnswer]
PackageScoped[findResolvedProof]
PackageScoped[formulaConstants]
PackageScoped[premiseName]
PackageScoped[selectedPremises]
PackageScoped[termConstants]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryFindProof::usage = "TypeTheoryFindProof[statement] gives <|\"Statement\", \"Proof\", \"Prover\", \"Premises\", \"UsedPremises\", \"ProofObject\"|>, \
a proof of statement in the default environment that a first-order prover finds from the hypotheses of statement and from premises it selects among \
the theorems and axioms there, the proof checked by the kernel; or a Failure.\n\
TypeTheoryFindProof[equation, laws] proves a first-order equation from an equation or a list of equations, with ForAll for their variables.\n\
TypeTheoryFindProof[statement, environment] proves statement in environment, a TypeTheoryEnvironment or the name of a library.\n\
Options: Method -> Automatic (TFindProof where THVMLink 0.2.7 or later loads, else FindEquationalProof), \"TFindProof\" or \"FindEquationalProof\"; \
TimeConstraint -> 30, the prover's seconds; \"Premises\" -> Automatic (selected by SInE), All or {name, ...}; \"MaxPremises\" -> 16, the most premises selected.\n\
A statement that is no equation once introduced is proved where THVMLink proves TPTP problems in the kernel's process, as its ATP`$TPTPInProcess says: \
the prover gets it as a TPTP problem, and each step of its TSTP proof is proved again, or else the saturation proves the statement again from the premises the proof cites; \
\"ProofObject\" is then None. \
THVMLink's FindProof program, another process, is never run."

$premiseScanLimit::usage = "$premiseScanLimit is the most constants an environment may have for premises \"Premises\" -> Automatic or All to be selected in it, \
since selecting reads the statement of every constant: a lazy archive of a large library would be decoded whole. Named premises are read alone."

$theoremProver::usage = "$theoremProver is Automatic until TFindProof is first looked for, then THVMLink's TFindProof where it loads and proves an equation \
from itself, or None; a test may set it."
$clausalProver::usage = "$clausalProver is Automatic until the clausal prover is first looked for, then the prover of TPTP problems in the kernel's process, \
or None; a test may set it to a function of the same arguments as TFindProof[\"TPTP\" -> text, specs, TimeConstraint -> seconds]."
clausalProver::usage = "clausalProver[] gives THVMLink's TFindProof where it loads and its ATP`$TPTPInProcess is True, proving TPTP problems in the kernel's process, \
or None; THVMLink's FindProof program, another process, is never used; looked for once."
firstOrderCandidates::usage = "firstOrderCandidates[environment] gives <|HoldComplete[name] -> formula, ...|>, the theorems, axioms and definitions of the environment \
at no universe levels that state first-order formulas, the standard axioms aside, each with its formula; remembered for the last 16 environments."
firstOrderPremise::usage = "firstOrderPremise[environment, HoldComplete[name]] gives the first-order formula name states, a theorem, an axiom or a definition at no universe levels, or None."
firstOrderProverAnswer::usage = "firstOrderProverAnswer[environment, statement, formula, <|name -> formula, ...|>, prover, seconds] gives \
<|\"UsedPremises\" -> {name, ...}, \"Proof\" -> proof|>: the premises that the proof of statement, the first-order formula, by prover cites, which takes the problem \
in TPTP's TFA as text, and the proof of statement that the prover's TSTP proof gives step by step, checked by the kernel, or a Failure; or a string, the reason it gives no proof."
derivationProof::usage = "derivationProof[environment, statement, problem, text] gives the proof of statement that the TSTP proof text of the problem, as firstOrderProblem \
gives it, proves step by step (theoremProof) from the premises the problem names, checked by the kernel; or a Failure that says which step is not proved."
firstOrderProblem::usage = "firstOrderProblem[environment, formula, <|name -> formula, ...|>] gives <|\"Problem\" -> {conjecture, axioms, \"TFA\", words, enumerations}, \
\"AxiomNames\" -> <|name -> axiom, ...|>|>: the arguments of tptpProblem for the first-order formula from the premises name, and the name of each premise's axiom."
formulaConstants::usage = "formulaConstants[formula] gives the names of the symbols a first-order formula applies, each once."
findResolvedProof::usage = "findResolvedProof[resolved, options] searches the proposition given by resolveProposition and records the premises and proof."
equationalProver::usage = "equationalProver[method, seconds] gives the prover <|\"Name\", \"Function\", \"TimeConstraint\"|> that equationalProof calls: TFindProof where \
method is Automatic or \"TFindProof\" and THVMLink loads, FindEquationalProof otherwise or where method is \"FindEquationalProof\"."
premiseName::usage = "premiseName[HoldComplete[name]] gives the name of a premise as TypeTheoryFindProof gives it: a string, or a symbol in HoldForm."
selectedPremises::usage = "selectedPremises[<|name -> constants, ...|>, goalConstants, count] gives at most count of the names, the premises that SInE reaches \
from the constants goalConstants, round by round, then the others in their order. In a round, the premises triggered by a rarer constant \
come first, then those with fewer constants, then the environment's order.\n\
selectedPremises[candidates, goalConstants, count, \"Fill\" -> False] gives only the premises SInE reaches."
termConstants::usage = "termConstants[term] gives the names of the constants the core term mentions, HoldComplete[name], each once."


(* ::Section:: *)
(*Options and Attributes*)


Options[TypeTheoryFindProof] = {
	Method -> Automatic,
	TimeConstraint -> 30,
	"Premises" -> Automatic,
	"MaxPremises" -> 16
}

SetAttributes[TypeTheoryFindProof, HoldAll]


(* ::Section:: *)
(*Function Definitions*)


$minimumTHVMLinkVersion = "0.2.7"
$premiseTolerance = 1.5

$premiseScanLimit = 20000

(* Hold literal equations through the signature check. In the environment form let
   computed options, including Sequence @@ options, evaluate before matching them. *)
TypeTheoryFindProof[statement : (_Equal | _ForAll), laws : (_Equal | _ForAll | {(_Equal | _ForAll) ..}), options___] /; statementQ[Unevaluated[statement]] :=
	findProofFromLaws[HoldComplete[statement], HoldComplete[laws], {options}]

TypeTheoryFindProof[statement_, arguments___] /; statementQ[Unevaluated[statement]] :=
	findWithArguments[HoldComplete[statement], arguments]

findWithArguments::usage = "findWithArguments[held, arguments] dispatches evaluated environments, lists of laws and options for a held statement."
findWithArguments[held_, options : OptionsPattern[]] := catchKernelFailure[foundProof[held, Automatic, {options}]]
findWithArguments[held_, laws : (_Equal | _ForAll | {(_Equal | _ForAll) ..}), options : OptionsPattern[]] :=
	findProofFromLaws[held, HoldComplete[laws], {options}]
findWithArguments[held_, environment : Except[_Rule | _RuleDelayed], options : OptionsPattern[]] :=
	catchKernelFailure[foundProof[held, environment, {options}]]
findWithArguments[__] := Failure["ProofArguments", <|"MessageTemplate" -> "Expected a statement, an optional environment or list of equations, and options."|>]

(* the tactic runs in a Block that keeps its report: the premises, the prover and its ProofObject *)
foundProof[HoldComplete[statement_], environmentSpecification_, options_List] := Replace[
	resolveProposition[statement, environmentSpecification],
	resolved_Association :> findResolvedProof[resolved, options]
]

findResolvedProof[resolved_Association, options_List] := Block[{$equationalReport = <||>},
	With[
		{
			proof = proveFromCore[
				resolved["Environment"],
				resolved["CoreStatement"],
				resolved["UniverseParameters"],
				{findProofTactic[OptionValue[TypeTheoryFindProof, options, "Premises"], options]}
			]
		},
		provenResult[resolved, proof, $equationalReport]
	]
]

findProofTactic[premises_, options_List] := With[
	{tacticOptions = FilterRules[options, {Method, TimeConstraint, "MaxPremises"}]},
	Replace[premises, {
		Automatic :> TypeTheoryTactic @@ Prepend[tacticOptions, "FindProof"],
		All | _List :> TypeTheoryTactic @@ Join[{"FindProof", premises}, tacticOptions],
		_ :> kernelFailure["InvalidPremises", "`1` is not premises: \"Premises\" is Automatic, All or a list of names of theorems and axioms.", {premises}]
	}]
]

provenResult[resolved_Association, proof_TypeTheoryProof, report_Association] := With[
	{premises = Lookup[report, "Premises", {}], constants = termConstants[completedProofTerm[proof]]},
	<|
		"Statement" -> resolved["SurfaceTerm"],
		"Proof" -> proof,
		"Prover" -> Lookup[report, "Prover", None],
		"Premises" -> premiseName /@ premises,
		"UsedPremises" -> premiseName /@ Select[premises, Function[name, MemberQ[constants, name]]],
		"ProofObject" -> Lookup[report, "ProofObject", None]
	|>
]
provenResult[_, Failure[tag_, details_Association], report_Association] := Failure[tag, Join[
	details,
	<|"Prover" -> Lookup[report, "Prover", None], "Premises" -> premiseName /@ Lookup[report, "Premises", {}], "ProofObject" -> Lookup[report, "ProofObject", None]|>
]]
provenResult[_, other_, _] := other

premiseName[HoldComplete[name_String]] := name
premiseName[held_HoldComplete] := HoldForm @@ held


(* ::Subsection:: *)
(*Premise selection*)


selectedPremises[candidates_Association, goalConstants_List, count_Integer] := selectedPremises[candidates, goalConstants, count, "Fill" -> True]

selectedPremises[candidates_Association, goalConstants_List, count_Integer, "Fill" -> fill : True | False] := Module[
	{
		occurrences = Counts[Catenate[Values[candidates]]],
		order = AssociationThread[Keys[candidates], Range[Length[candidates]]],
		triggers,
		selected = {},
		reached = goalConstants,
		frontier = goalConstants,
		round
	},
	triggers = Function[constants, With[{rarest = Min[Lookup[occurrences, constants, Infinity]]},
		Select[constants, Function[constant, occurrences[constant] <= $premiseTolerance rarest]]
	]] /@ candidates;
	While[ frontier =!= {} && Length[selected] < count,
		round = SortBy[
			Keys[Select[KeyDrop[triggers, selected], Function[trigger, IntersectingQ[trigger, frontier]]]],
			Function[name, {Min[Lookup[occurrences, Intersection[triggers[name], frontier]]], Length[candidates[name]], order[name]}]
		];
		selected = Join[selected, round];
		frontier = Complement[DeleteDuplicates[Catenate[Lookup[candidates, round]]], reached];
		reached = Join[reached, frontier]
	];
	Take[If[fill, Join[selected, Select[Keys[candidates], Function[name, ! MemberQ[selected, name]]]], selected], UpTo[count]]
]

termConstants[term_] := DeleteDuplicates[Cases[term, constantReference[name_, _] :> name, {0, Infinity}]]


(* ::Subsection:: *)
(*Provers*)


equationalProver[_, seconds_] /; ! TrueQ[seconds > 0] :=
	kernelFailure["InvalidTimeConstraint", "`1` is not a time constraint: it is a positive number of seconds.", {seconds}]
equationalProver[Automatic, seconds_] := Replace[theoremProver[], {
	None :> wolframProver[seconds],
	prover_ :> thvmProver[prover, seconds]
}]
equationalProver["TFindProof", seconds_] := Replace[theoremProver[], {
	None :> kernelFailure["ProverUnavailable", "The prover TFindProof needs THVMLink `1` or later, installed and loading here.", {$minimumTHVMLinkVersion}],
	prover_ :> thvmProver[prover, seconds]
}]
equationalProver["FindEquationalProof", seconds_] := wolframProver[seconds]
equationalProver[method_, _] :=
	kernelFailure["UnknownMethod", "`1` is not a prover: Method is Automatic, \"TFindProof\" or \"FindEquationalProof\".", {method}]

wolframProver[seconds_] := <|"Name" -> "FindEquationalProof", "Function" -> FindEquationalProof, "TimeConstraint" -> seconds|>

(* TFindProof stops at its own limit and says why; the limit around it is a little later *)
thvmProver[prover_, seconds_] := <|
	"Name" -> "TFindProof",
	"Function" -> Function[{goal, axioms}, prover[goal, axioms, TimeConstraint -> seconds]],
	"TimeConstraint" -> seconds + 5
|>

(* TFindProof, or None where it does not load; looked for once *)
$theoremProver = Automatic

theoremProver[] := If[$theoremProver === Automatic, $theoremProver = loadedTheoremProver[], $theoremProver]

loadedTheoremProver[] := If[
	$OperatingSystem === "Windows" ||
		! AnyTrue[PacletFind["WolframInstitute/THVMLink"], Function[paclet, ! PacletNewerQ[$minimumTHVMLinkVersion, paclet["Version"]]]],
	None,
	If[ Quiet[Block[{$ContextPath = $ContextPath}, Needs["WolframInstitute`THVMLink`"]]] === $Failed,
		None,
		answeringProver[Symbol["WolframInstitute`THVMLink`ATP`TFindProof"]]
	]
]

(* the prover, where it proves an equation from itself *)
answeringProver[prover_Symbol] := Module[{a, b},
	If[Head[Quiet[TimeConstrained[prover[a == b, {a == b}], 10, $Aborted]]] === ProofObject, prover, None]
]


(* ::Subsection:: *)
(*First-order route*)


(* The prover of a TPTP problem given as text, in the kernel's process: THVMLink's TFindProof where its
   ATP`$TPTPInProcess is True, for then TFindProof["TPTP" -> text] proves in the kernel and fails where it cannot,
   running no other program. TypeTheory never runs THVMLink's FindProof program, another process: a THVMLink without
   the symbol has no clausal prover here. The name is asked for first, since Symbol of a name that has no symbol would
   make one. A test sets $clausalProver to a function of the same arguments *)
$clausalProver = Automatic

clausalProver[] := If[$clausalProver === Automatic, $clausalProver = loadedClausalProver[], $clausalProver]

loadedClausalProver[] := If[
	theoremProver[] =!= None && NameQ["WolframInstitute`THVMLink`ATP`$TPTPInProcess"] &&
		TrueQ[Symbol["WolframInstitute`THVMLink`ATP`$TPTPInProcess"]],
	theoremProver[],
	None
]

(* the candidates depend on the environment alone, whose store never changes; the scan translates every constant *)
$firstOrderCandidates = <||>

firstOrderCandidates[environment_] := Lookup[$firstOrderCandidates, Key[environment], With[{candidates = scannedFirstOrderCandidates[environment]},
	$firstOrderCandidates = Append[Take[$firstOrderCandidates, -Min[15, Length[$firstOrderCandidates]]], environment -> candidates];
	candidates
]]

scannedFirstOrderCandidates[environment_] := Association[
	Function[name, Replace[firstOrderPremise[environment, name], {None :> Nothing, formula_ :> name -> formula}]] /@
		DeleteCases[environmentNames[environment], Alternatives @@ $standardAxiomNames]
]

firstOrderPremise[environment_, name_HoldComplete] := If[ constantDeclaredQ[environment, name],
	Replace[constantStatementRecord[environment, name], {
		record_Association /; MemberQ[{"Theorem", "Axiom", "Definition"}, record["Kind"]] && record["UniverseParameters"] === {} :>
			Replace[firstOrderConstant[environment, name], _Failure -> None],
		_ :> None
	}],
	None
]

formulaConstants[formula_] := DeleteDuplicates[Cases[formula, {"Apply" | "Atom", symbol_Association, _List} :> symbol["Name"], {0, Infinity}]]

(* The problem names every constant by a word of tptpNames, the conjecture first, and a definition's axiom by its word
   after definition_, as scripts/export_tptp.wls does; the constructors of its enumerated sorts are named too, for the
   axioms that they exhaust the sort and are distinct. The proof cites axiom names: those of the premises map back to
   them, and the others, the axioms TFA adds for the values of ℕ and those of the enumerated sorts, are no premises *)
firstOrderProblem[environment_, formula_, premises_Association] := With[
	{enumerations = enumeratedSorts[environment, Append[Values[premises], formula]]},
	With[
		{
			words = tptpNames[Join[
				{HoldComplete["conjecture"]},
				Keys[premises],
				DeleteDuplicates[Cases[{Values[premises], formula, Values[enumerations]}, _HoldComplete, {0, Infinity}]]
			]]
		},
		With[{axiomNames = AssociationMap[Function[name, premiseAxiomName[environment, name, words]], Keys[premises]]},
			<|
				"Problem" -> {
					{words[HoldComplete["conjecture"]], formula},
					KeyValueMap[Function[{name, premise}, {axiomNames[name], premise}], premises],
					"TFA",
					words,
					enumerations
				},
				"AxiomNames" -> axiomNames
			|>
		]
	]
]

(* The prover is asked for the TSTP text of its proof too, which proves the statement step by step where every step is
   proved again; the premises it cites remain for the saturation where one is not. TFindProof stops at its own limit;
   the limit around it is a little later *)
firstOrderProverAnswer[environment_, statement_, formula_, premises_Association, prover_, seconds_] := With[
	{problem = firstOrderProblem[environment, formula, premises], index = beginClausalReport[seconds]},
	{response = timeProofReportStage["ClausalSearchSeconds", Quiet[TimeConstrained[
		With[{text = tptpProblem @@ problem["Problem"]},
			recordClausalEvidence[index, "Problem" -> text];
			prover["TPTP" -> text, {"Status", "UsedAxioms", "TPTP"}, TimeConstraint -> seconds]
		],
		seconds + 5, $Aborted
	]]]},
	recordClausalEvidence[index, "Answer" -> response];
	Replace[response,
		{
			answer_Association /; answer["Status"] === "Theorem" && ListQ[answer["UsedAxioms"]] :> Module[{proof},
				recordClausalEvidence[index, "Replay" -> Missing["Incomplete"]];
				proof = timeProofReportStage["ClausalReplaySeconds", derivationProof[environment, statement, problem, Lookup[answer, "TPTP", None]]];
				recordClausalEvidence[index, "Replay" -> If[FailureQ[proof], proof, "Checked"]];
				<|
					"UsedPremises" -> Lookup[AssociationThread[Values[problem["AxiomNames"]], Keys[problem["AxiomNames"]]], answer["UsedAxioms"], Nothing],
					"Proof" -> proof
				|>
			],
			answer_Association :> "the prover answers " <> ToString[Lookup[answer, "Status", Missing["Status"]], InputForm],
			failure_Failure :> "the prover fails with " <> ToString[Lookup[Last[failure], "Tag", First[failure]], InputForm],
			$Aborted :> "the prover runs past its time",
			other_ :> "the prover gives " <> ToString[Short[other], InputForm]
		}
	]
]

premiseAxiomName[environment_, name_HoldComplete, words_Association] :=
	If[constantStatementRecord[environment, name]["Kind"] === "Definition", "definition_" <> words[name], words[name]]

(* The prover's proof proves the statement itself where every step is proved again in the kernel's terms
   (Reconstruction.wl): the axioms of the premises by their proofs, those the problem adds by the tableau alone, the
   negated conjecture by the negated statement. The term is checked here, so that a step proved wrongly leaves the
   saturation to prove the goal instead of failing it; the Failure says which step *)
derivationProof[environment_, statement_, problem_Association, text_String] := catchKernelFailure[With[
	{derivation = Replace[tstpDerivation[text], failure_Failure :> throwFailure[failure]]},
	With[
		{
			result = Replace[
				theoremProof[
					environment,
					derivationTable[tptpSymbolTable @@ problem["Problem"], derivation],
					derivation,
					Association[KeyValueMap[
						Function[{name, axiom}, Replace[premiseProof[environment, name], {None -> Nothing, premise_ :> axiom -> premise}]],
						problem["AxiomNames"]
					]],
					statement
				],
				failure_Failure :> throwFailure[failure]
			]
		},
		Replace[catchKernelFailure[withKernelCaches[checkHasType[environment, <||>, result["Proof"], statement]]], {
			failure_Failure :> kernelFailure["ProofRejected", "The kernel rejects the proof the prover's steps give: `1`", {failure["Message"]}],
			_ :> result["Proof"]
		}]
	]
]]
derivationProof[_, _, _, _] := catchKernelFailure[kernelFailure["NoProofText", "The prover gives no TSTP text of its proof.", {}]]

(* {proposition, proof} of a premise: a theorem or an axiom by its constant, a definition by its equation, which holds by
   reflexivity under its variables since the constant applied unfolds to its value; or None, as for a definition by
   cases *)
premiseProof[environment_, name_HoldComplete] := With[{record = constantRecord[environment, name]},
	Switch[record["Kind"],
		"Theorem" | "Axiom", {record["Type"], constantReference[name, {}]},
		"Definition", definitionPremiseProof[environment, name],
		_, None
	]
]

definitionPremiseProof[environment_, name_HoldComplete] := Replace[firstOrderConstant[environment, name], {
	_Failure -> None,
	formula_ :> Replace[firstOrderProposition[environment, formula], {
		_Failure -> None,
		proposition_ :> Replace[definitionalReflexivity[proposition], {None -> None, proof_ :> {proposition, proof}}]
	}]
}]

definitionalReflexivity[dependentFunctionType[binder_, domain_, body_, binding_]] := Replace[definitionalReflexivity[body], {
	None -> None,
	proof_ :> Construct[lambdaAbstraction, binder, domain, proof, binding]
}]
definitionalReflexivity[application[application[application[constantReference[HoldComplete[Equal], levels_], type_], left_], _]] :=
	makeApplication[constantReference[HoldComplete["equalityReflexivity"], levels], {type, left}]
definitionalReflexivity[application[application[constantReference[HoldComplete[Equivalent], {}], left_], right_]] :=
	makeApplication[constantReference[HoldComplete["equivalentIntroduction"], {}], {left, right, identityProof[left], identityProof[right]}]
definitionalReflexivity[_] := None

identityProof[proposition_] := Construct[lambdaAbstraction, HoldComplete["h"], proposition, boundVariable[0], "Explicit"]
