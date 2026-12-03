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

THVMLink is no dependency of this paclet. It is looked for on first use, loaded with the context path restored, and
called by its full name; a version before $minimumTHVMLinkVersion can state its axioms wrongly, and Windows has no
library of it yet. Nothing here is trusted: the kernel checks the proof term.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryFindProof]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[$premiseScanLimit]
PackageScoped[equationalProver]
PackageScoped[premiseName]
PackageScoped[selectedPremises]
PackageScoped[termConstants]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryFindProof::usage = "TypeTheoryFindProof[statement] gives <|\"Statement\", \"Proof\", \"Prover\", \"Premises\", \"UsedPremises\", \"ProofObject\"|>, \
a proof of statement in the default environment that a first-order prover finds from the hypotheses of statement and from premises it selects among \
the theorems and axioms there, the proof checked by the kernel; or a Failure.\n\
TypeTheoryFindProof[statement, environment] proves statement in environment, a TypeTheoryEnvironment or the name of a library.\n\
Options: Method -> Automatic (TFindProof where THVMLink 0.2.7 or later loads, else FindEquationalProof), \"TFindProof\" or \"FindEquationalProof\"; \
TimeConstraint -> 30, the prover's seconds; \"Premises\" -> Automatic (selected by SInE), All or {name, ...}; \"MaxPremises\" -> 16, the most premises selected."

$premiseScanLimit::usage = "$premiseScanLimit is the most constants an environment may have for premises \"Premises\" -> Automatic or All to be selected in it, \
since selecting reads the statement of every constant: a lazy archive of a large library would be decoded whole. Named premises are read alone."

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

SetAttributes[TypeTheoryFindProof, HoldFirst]


(* ::Section:: *)
(*Function Definitions*)


$minimumTHVMLinkVersion = "0.2.7"
$premiseTolerance = 1.5

$premiseScanLimit = 20000

TypeTheoryFindProof[statement_, options : OptionsPattern[]] /; statementQ[Unevaluated[statement]] :=
	catchKernelFailure[foundProof[HoldComplete[statement], Automatic, {options}]]

TypeTheoryFindProof[statement_, environment : Except[_Rule | _RuleDelayed], options : OptionsPattern[]] /; statementQ[Unevaluated[statement]] :=
	catchKernelFailure[foundProof[HoldComplete[statement], environment, {options}]]

(* the tactic runs in a Block that keeps its report: the premises, the prover and its ProofObject *)
foundProof[HoldComplete[statement_], environmentSpecification_, options_List] := Replace[
	resolveProposition[statement, environmentSpecification],
	resolved_Association :> Block[{$equationalReport = <||>},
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
