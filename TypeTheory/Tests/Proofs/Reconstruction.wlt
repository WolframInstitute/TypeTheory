(* ::Package:: *)

(* Tests for Proofs/Reconstruction.wl: the steps of a prover's refutation proved again from their parents, the
   instances found by unification and the clause by case analysis, in a derivation over ℕ about powers of 2. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

reconstructionPrelude = TypeTheoryEnvironment["Prelude"]

reconstructionNaturals = {HoldComplete[NonNegativeIntegers], {}}

reconstructionWords = WolframInstitute`TypeTheory`PackageScope`tptpNames[WolframInstitute`TypeTheory`PackageScope`environmentNames[reconstructionPrelude]]

reconstructionTable = WolframInstitute`TypeTheory`PackageScope`tptpSymbolTable[
	{"powerPositive", {"ForAll", "X0", reconstructionNaturals, {"Atom",
		<|"Name" -> HoldComplete[Less], "TypeArguments" -> {}, "Domains" -> {reconstructionNaturals, reconstructionNaturals}, "Range" -> "Prop"|>,
		{{"Literal", 0}, {"Apply", <|"Name" -> HoldComplete[Power], "TypeArguments" -> {}, "Domains" -> {reconstructionNaturals, reconstructionNaturals}, "Range" -> reconstructionNaturals|>, {{"Literal", 2}, {"Variable", "X0"}}}}
	}}},
	{},
	"TFA",
	reconstructionWords,
	<||>
]

(* ATP's refutation of shifted with 2^y for g(f(y)) from tv3 on, and steps with variables: a resolution of two axioms
   and an instantiation *)
reconstructionDerivation = WolframInstitute`TypeTheory`PackageScope`tstpDerivation[StringReplace[
	StringRiffle[{
		"tff(sk_Y_type, type, sk_Y: $int).",
		"tff(tv3, plain, (~ $less(pw(2, sk_Y), 0) | $less(sk_Y, 1) | $sum(pw(2, sk_Y), 1) != sk_Y), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), sum([c1:1, h2:1, h3:1], -1)])])).",
		"tff(tv7, plain, ($less(sk_Y, 1) | $sum(pw(2, sk_Y), 1) = sk_Y), inference(theory_normalization, [status(thm)], [tv6])).",
		"tff(tv8, plain, (~ $less(pw(2, sk_Y), 0) | $less(sk_Y, 1) | $less(sk_Y, 1)), inference(resolution, [status(thm)], [tv3, tv7])).",
		"tff(tv9, plain, (~ $less(pw(2, sk_Y), 0) | $less(sk_Y, 1)), inference(factoring, [status(thm)], [tv8])).",
		"tff(tv10, plain, $less(pw(2, sk_Y), 0), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv11, plain, $less(sk_Y, 1), inference(resolution, [status(thm)], [tv9, tv10])).",
		"tff(tv12, plain, ~ $less(sk_Y, 1), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv13, plain, $false, inference(resolution, [status(thm)], [tv11, tv12])).",
		"tff(up, axiom, ! [X: $int] : ($less(X, 1) | $lesseq(2, pw(2, X))), file('powers.p', up)).",
		"tff(grow, axiom, ! [Y: $int] : (~ $lesseq(2, pw(2, Y)) | $less(Y, pw(2, Y))), file('powers.p', grow)).",
		"tff(both, plain, ! [Z: $int] : ($less(Z, 1) | $less(Z, pw(2, Z))), inference(resolution, [status(thm)], [up, grow])).",
		"tff(upY, plain, ($less(sk_Y, 1) | $lesseq(2, pw(2, sk_Y))), inference(instantiation, [status(thm), bind(X, sk_Y)], [up]))."
	}, "\n"],
	"pw(" -> reconstructionWords[HoldComplete[Power]] <> "("
]]

reconstructionStepTable = WolframInstitute`TypeTheory`PackageScope`derivationTable[reconstructionTable, reconstructionDerivation]

reconstructionFormula[name_String] := SelectFirst[reconstructionDerivation, #["Name"] === name &]["Formula"]

reconstructionProposition[name_String] := WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[
	reconstructionPrelude,
	WolframInstitute`TypeTheory`PackageScope`derivationFormula[reconstructionStepTable, reconstructionFormula[name]]
]

(* the Skolem constant, and the parents that are not proved here as hypotheses *)
reconstructionContext = Join[
	<|"firstOrderReadingsk_Y" -> <|"Name" -> HoldComplete["sk_Y"], "Type" -> WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[NonNegativeIntegers], {}], "Binder" -> "Explicit"|>|>,
	Association[Function[name, "reconstruction" <> name -> <|"Name" -> HoldComplete[name], "Type" -> reconstructionProposition[name], "Binder" -> "Explicit"|>] /@ {"tv7", "tv10", "tv12", "up", "grow"}]
]

reconstructionHypothesis[name_String] := {reconstructionFormula[name], WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstruction" <> name]}

reconstructionStep[name_String, parents_List] :=
	WolframInstitute`TypeTheory`PackageScope`derivationStepProof[reconstructionPrelude, reconstructionStepTable, reconstructionFormula[name], parents]

reconstructionProvedQ[step_] := AssociationQ[step] && TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
	WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
		reconstructionPrelude,
		reconstructionContext,
		WolframInstitute`TypeTheory`PackageScope`inferType[reconstructionPrelude, reconstructionContext, step["Proof"]],
		step["Proposition"]
	]
]]


(* the refutation from tv3 on: the lemma by its certificate, then resolution, factoring, resolution and resolution to
   $false, each step from the proofs of its parents, the last a proof of False *)
VerificationTest[
	Module[{lemma, resolved, factored, unit, refutation},
		lemma = WolframInstitute`TypeTheory`PackageScope`certificateLemmaProof[
			reconstructionPrelude,
			reconstructionStepTable,
			reconstructionFormula["tv3"],
			SelectFirst[reconstructionDerivation, #["Name"] === "tv3" &]["Certificate"]
		];
		resolved = reconstructionStep["tv8", {{reconstructionFormula["tv3"], lemma["Proof"]}, reconstructionHypothesis["tv7"]}];
		factored = reconstructionStep["tv9", {{reconstructionFormula["tv8"], resolved["Proof"]}}];
		unit = reconstructionStep["tv11", {{reconstructionFormula["tv9"], factored["Proof"]}, reconstructionHypothesis["tv10"]}];
		refutation = reconstructionStep["tv13", {{reconstructionFormula["tv11"], unit["Proof"]}, reconstructionHypothesis["tv12"]}];
		{
			reconstructionProvedQ /@ {lemma, resolved, factored, unit, refutation},
			refutation["Proposition"]
		}
	],
	{{True, True, True, True, True}, WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[False], {}]},
	TestID -> "Reconstruction-RefutationOfShifted"
]

(* steps with variables: two axioms resolved on 2 <= 2^x, their variables unified with the conclusion's, and an axiom
   instantiated at the Skolem constant; a step from too few parents does not follow *)
VerificationTest[
	{
		reconstructionProvedQ[reconstructionStep["both", {reconstructionHypothesis["up"], reconstructionHypothesis["grow"]}]],
		reconstructionProvedQ[reconstructionStep["upY", {reconstructionHypothesis["up"]}]],
		reconstructionStep["both", {reconstructionHypothesis["up"]}],
		reconstructionStep["tv11", {reconstructionHypothesis["tv10"]}]
	},
	{True, True, None, None},
	TestID -> "Reconstruction-StepsWithVariables"
]
