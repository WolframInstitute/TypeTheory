(* ::Package:: *)

(* Tests for Proofs/Reconstruction.wl: the steps of a prover's refutation proved again from their parents, the
   instances found by unification and the clause by case analysis, in a derivation over ℕ about powers of 2, and a
   whole refutation, of divisibleMultiple, composed from its steps into a proof of False. *)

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
		reconstructionStep["tv13", {reconstructionHypothesis["tv11"]}]
	},
	{True, True, None, None},
	TestID -> "Reconstruction-StepsWithVariables"
]


(* ATP's whole refutation of divisibleMultiple: the conjecture negated and Skolemized, the premises clausified, and
   from them resolutions, factorings, instantiations, a normalization that drops 1 < 0, a trichotomy and five
   arithmetic lemmas; mod, quotient and divisible are functions of the problem here, free variables of the context *)
reconstructionMultipleDerivation = WolframInstitute`TypeTheory`PackageScope`tstpDerivation[StringRiffle[
	{
		"tff(mod_type, type, mod: ($int * $int) > $int).",
		"tff(quotient_type, type, quotient: ($int * $int) > $int).",
		"tff(divisible_type, type, divisible: ($int * $int) > $o).",
		"tff(sk_X0_type, type, sk_X0: $int).",
		"tff(sk_X1_type, type, sk_X1: $int).",
		"tff(sk_X2_type, type, sk_X2: $int).",
		"tff(tv0, conjecture, ! [X0: $int] : ($less(X0, 0) | ! [X1: $int] : ($less(X1, 0) | ! [X2: $int] : ($less(X2, 0) | (~ (divisible(X0, X1)) | divisible($product(X0, X2), X1))))), file('divisibleMultiple.p', divisibleMultiple)).",
		"tff(tv1, negated_conjecture, ~ (! [X0: $int] : ($less(X0, 0) | ! [X1: $int] : ($less(X1, 0) | ! [X2: $int] : ($less(X2, 0) | (~ (divisible(X0, X1)) | divisible($product(X0, X2), X1)))))), inference(negated_conjecture, [status(cth)], [tv0])).",
		"tff(tv2, plain, (~ $less(sk_X0, 0) & (~ $less(sk_X1, 0) & (~ $less(sk_X2, 0) & (divisible(sk_X0, sk_X1) & ~ divisible($product(sk_X0, sk_X2), sk_X1))))), inference(skolemize, [status(esa), new_symbols(skolem, [sk_X0, sk_X1, sk_X2]), bind(X0, sk_X0), bind(X1, sk_X1), bind(X2, sk_X2)], [tv1])).",
		"tff(tv3, plain, ($less(mod(0, 0), 0) | 0 = mod(0, 0) | $less(0, mod(0, 0))), introduced(tautology, [trichotomy])).",
		"tff(tv4, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | ~ $less(0, mod(0, 0))), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h5:1], 1), antisymmetry(a1, h1, c1), equation(e1, [a1:1], 1, $fot(sk_X1), $fot(0)), congruence(g1, h2, h4), congruence(g2, e1, h2), congruence(g3, e1, g1), equation(e2, [g3:1], 1, $fot(sk_X0), $fot(0)), congruence(g4, e2, g2), cut(c2, [h6:1], 1), sum([g4:-1, c2:1], -1)])])).",
		"tff(tv5, plain, ($less(mod(0, 0), 0) | 0 = mod(0, 0) | $less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv3, tv4])).",
		"tff(tv6, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | ~ $less(mod(0, 0), 0)), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h5:1], 1), antisymmetry(a1, h1, c1), equation(e1, [a1:1], 1, $fot(sk_X1), $fot(0)), congruence(g1, h2, h4), congruence(g2, e1, h2), congruence(g3, e1, g1), equation(e2, [g3:1], 1, $fot(sk_X0), $fot(0)), congruence(g4, e2, g2), cut(c2, [h6:1], 1), sum([g4:1, c2:1], -1)])])).",
		"tff(tv7, plain, (0 = mod(0, 0) | $less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | $less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv5, tv6])).",
		"tff(tv8, plain, (0 = mod(0, 0) | $less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1)), inference(factoring, [status(thm)], [tv7])).",
		"tff(tv9, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | 0 != mod(0, 0)), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h5:1], 1), antisymmetry(a1, h1, c1), equation(e1, [a1:1], 1, $fot(sk_X1), $fot(0)), congruence(g1, h2, h4), congruence(g2, e1, h3), congruence(g3, e1, g1), equation(e2, [g3:1], 1, $fot(sk_X0), $fot(0)), congruence(g4, e2, g2), complementary(g4, h6)])])).",
		"tff(tv10, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | $less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv8, tv9])).",
		"tff(tv11, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1)), inference(factoring, [status(thm)], [tv10])).",
		"tff(tv12, axiom, ! [X0: $int] : ($less(X0, 0) | ! [X1: $int] : ($less(X1, 0) | (divisible(X0, X1) <=> mod(X0, X1) = 0))), file('divisibleMultiple.p', definition_divisible)).",
		"tff(tv13, plain, ! [X0: $int, X1: $int] : ($less(X0, 0) | $less(X1, 0) | divisible(X0, X1) | mod(X0, X1) != 0), inference(clausify, [status(thm)], [tv12])).",
		"tff(tv14, plain, ($less($product(sk_X0, sk_X2), 0) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | mod($product(sk_X0, sk_X2), sk_X1) != 0), inference(instantiation, [status(thm), bind(X0, $product(sk_X0, sk_X2)), bind(X1, sk_X1)], [tv13])).",
		"tff(tv15, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | $less($product(sk_X0, sk_X2), 0) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1)), inference(resolution, [status(thm)], [tv11, tv14])).",
		"tff(tv16, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | $less($product(sk_X0, sk_X2), 0) | divisible($product(sk_X0, sk_X2), sk_X1)), inference(factoring, [status(thm)], [tv15])).",
		"tff(tv17, plain, ($less(sk_X0, 0) | $less(sk_X2, 0) | ~ $less($product(sk_X0, sk_X2), 0)), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h3:1], 1), product(p1, h1, h2), sum([c1:1, p1:1], -1)])])).",
		"tff(tv18, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | sk_X0 != $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1)) | ~ $less(sk_X1, 1) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0)), inference(resolution, [status(thm)], [tv16, tv17])).",
		"tff(tv19, axiom, ! [X0: $int] : ($less(X0, 0) | ! [X1: $int] : ($less(X1, 0) | X0 = $sum($product(X1, quotient(X0, X1)), mod(X0, X1)))), file('divisibleMultiple.p', divisionIdentity)).",
		"tff(tv20, plain, ! [X0: $int, X1: $int] : ($less(X0, 0) | $less(X1, 0) | X0 = $sum($product(X1, quotient(X0, X1)), mod(X0, X1))), inference(clausify, [status(thm)], [tv19])).",
		"tff(tv21, plain, ($less(sk_X0, 0) | $less(sk_X1, 0) | sk_X0 = $sum($product(sk_X1, quotient(sk_X0, sk_X1)), mod(sk_X0, sk_X1))), inference(instantiation, [status(thm), bind(X0, sk_X0), bind(X1, sk_X1)], [tv20])).",
		"tff(tv22, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | ~ $less(sk_X1, 1) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | $less(sk_X0, 0) | $less(sk_X1, 0)), inference(resolution, [status(thm)], [tv18, tv21])).",
		"tff(tv23, plain, ($less(sk_X1, 0) | mod(sk_X0, sk_X1) != 0 | ~ $less(sk_X1, 1) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0)), inference(factoring, [status(thm)], [tv22])).",
		"tff(tv24, plain, ! [X0: $int, X1: $int] : ($less(X0, 0) | $less(X1, 0) | ~ divisible(X0, X1) | mod(X0, X1) = 0), inference(clausify, [status(thm)], [tv12])).",
		"tff(tv25, plain, ($less(sk_X0, 0) | $less(sk_X1, 0) | ~ divisible(sk_X0, sk_X1) | mod(sk_X0, sk_X1) = 0), inference(instantiation, [status(thm), bind(X0, sk_X0), bind(X1, sk_X1)], [tv24])).",
		"tff(tv26, plain, ($less(sk_X1, 0) | ~ $less(sk_X1, 1) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | $less(sk_X0, 0) | $less(sk_X1, 0) | ~ divisible(sk_X0, sk_X1)), inference(resolution, [status(thm)], [tv23, tv25])).",
		"tff(tv27, plain, ($less(sk_X1, 0) | ~ $less(sk_X1, 1) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1)), inference(factoring, [status(thm)], [tv26])).",
		"tff(tv28, plain, (mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) = 0 | mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | mod($product(sk_X0, 1), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1)), introduced(tautology, [arithmetic_lemma, certificate([congruence(g1, h1, h3), equation(e1, [h4:1], 1, $fot(mod(sk_X0, sk_X1)), $fot(mod($product(mod(1, sk_X1), mod(sk_X0, sk_X1)), sk_X1))), congruence(g2, h1, e1), equation(e2, [g1:1], 1, $fot(mod($product(sk_X0, sk_X2), sk_X1)), $fot(mod(0, sk_X1))), congruence(g3, e2, h2), equation(e3, [g2:-1], 1, $fot(mod(0, sk_X1)), $fot(0)), congruence(g4, e3, g3), identity(g4)])])).",
		"tff(tv29, plain, (mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | mod($product(sk_X0, 1), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1) | $less($product(sk_X0, sk_X2), 0) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1)), inference(resolution, [status(thm)], [tv28, tv14])).",
		"tff(tv30, plain, (mod(sk_X0, sk_X1) != 0 | mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | mod($product(sk_X0, 1), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0)), inference(resolution, [status(thm)], [tv29, tv17])).",
		"tff(tv31, plain, (mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | mod($product(sk_X0, 1), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | $less(sk_X0, 0) | $less(sk_X1, 0) | ~ divisible(sk_X0, sk_X1)), inference(resolution, [status(thm)], [tv30, tv25])).",
		"tff(tv32, plain, (mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | mod($product(sk_X0, 1), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1)), inference(factoring, [status(thm)], [tv31])).",
		"tff(tv33, axiom, ! [X0: $int] : ($less(X0, 0) | ! [X1: $int] : ($less(X1, 0) | ! [X2: $int] : ($less(X2, 0) | ($less(X2, 1) | mod($product(X0, X1), X2) = mod($product(mod(X0, X2), mod(X1, X2)), X2))))), file('divisibleMultiple.p', remainderMultiplication)).",
		"tff(tv34, plain, ! [X0: $int, X1: $int, X2: $int] : ($less(X0, 0) | $less(X1, 0) | $less(X2, 0) | $less(X2, 1) | mod($product(X0, X1), X2) = mod($product(mod(X0, X2), mod(X1, X2)), X2)), inference(clausify, [status(thm)], [tv33])).",
		"tff(tv35, plain, ($less(sk_X0, 0) | $less(1, 0) | $less(sk_X1, 0) | $less(sk_X1, 1) | mod($product(sk_X0, 1), sk_X1) = mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1)), inference(instantiation, [status(thm), bind(X0, sk_X0), bind(X1, 1), bind(X2, sk_X1)], [tv34])).",
		"tff(tv36, plain, ($less(sk_X0, 0) | $less(sk_X1, 0) | $less(sk_X1, 1) | mod($product(sk_X0, 1), sk_X1) = mod($product(mod(sk_X0, sk_X1), mod(1, sk_X1)), sk_X1)), inference(theory_normalization, [status(thm)], [tv35])).",
		"tff(tv37, plain, (mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1) | $less(sk_X0, 0) | $less(sk_X1, 0) | $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv32, tv36])).",
		"tff(tv38, plain, (mod($product(sk_X0, sk_X2), sk_X1) != mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1) | $less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1) | $less(sk_X1, 1)), inference(factoring, [status(thm)], [tv37])).",
		"tff(tv39, plain, ($less(sk_X0, 0) | $less(sk_X2, 0) | $less(sk_X1, 0) | $less(sk_X1, 1) | mod($product(sk_X0, sk_X2), sk_X1) = mod($product(mod(sk_X0, sk_X1), mod(sk_X2, sk_X1)), sk_X1)), inference(instantiation, [status(thm), bind(X0, sk_X0), bind(X1, sk_X2), bind(X2, sk_X1)], [tv34])).",
		"tff(tv40, plain, ($less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1) | $less(sk_X1, 1) | $less(sk_X0, 0) | $less(sk_X2, 0) | $less(sk_X1, 0) | $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv38, tv39])).",
		"tff(tv41, plain, ($less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1) | $less(sk_X1, 1)), inference(factoring, [status(thm)], [tv40])).",
		"tff(tv42, plain, ~ divisible($product(sk_X0, sk_X2), sk_X1), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv43, plain, ($less(sk_X1, 0) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1) | $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv41, tv42])).",
		"tff(tv44, plain, divisible(sk_X0, sk_X1), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv45, plain, ($less(sk_X1, 0) | $less(sk_X0, 0) | $less(sk_X2, 0) | $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv43, tv44])).",
		"tff(tv46, plain, ~ $less(sk_X2, 0), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv47, plain, ($less(sk_X1, 0) | $less(sk_X0, 0) | $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv45, tv46])).",
		"tff(tv48, plain, ~ $less(sk_X1, 0), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv49, plain, ($less(sk_X0, 0) | $less(sk_X1, 1)), inference(resolution, [status(thm)], [tv47, tv48])).",
		"tff(tv50, plain, ~ $less(sk_X0, 0), inference(clausify, [status(thm)], [tv2])).",
		"tff(tv51, plain, $less(sk_X1, 1), inference(resolution, [status(thm)], [tv49, tv50])).",
		"tff(tv52, plain, ($less(sk_X1, 0) | divisible($product(sk_X0, sk_X2), sk_X1) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1)), inference(resolution, [status(thm)], [tv27, tv51])).",
		"tff(tv53, plain, ($less(sk_X1, 0) | $less(sk_X0, 0) | $less(sk_X2, 0) | ~ divisible(sk_X0, sk_X1)), inference(resolution, [status(thm)], [tv52, tv42])).",
		"tff(tv54, plain, ($less(sk_X1, 0) | $less(sk_X0, 0) | $less(sk_X2, 0)), inference(resolution, [status(thm)], [tv53, tv44])).",
		"tff(tv55, plain, ($less(sk_X1, 0) | $less(sk_X0, 0)), inference(resolution, [status(thm)], [tv54, tv46])).",
		"tff(tv56, plain, $less(sk_X0, 0), inference(resolution, [status(thm)], [tv55, tv48])).",
		"tff(tv57, plain, $false, inference(resolution, [status(thm)], [tv56, tv50]))."
	},
	"\n"
]]

reconstructionMultipleTable = WolframInstitute`TypeTheory`PackageScope`derivationTable[reconstructionTable, reconstructionMultipleDerivation]

reconstructionMultipleFormula[name_String] := SelectFirst[reconstructionMultipleDerivation, #["Name"] === name &]["Formula"]

reconstructionMultipleProposition[name_String] := WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[
	reconstructionPrelude,
	WolframInstitute`TypeTheory`PackageScope`derivationFormula[reconstructionMultipleTable, reconstructionMultipleFormula[name]]
]

(* the steps the calculus does not re-prove one by one: the clauses of the premises and of the Skolemized conjecture *)
reconstructionMultipleLeaves = {"tv13", "tv20", "tv24", "tv34", "tv42", "tv44", "tv46", "tv48", "tv50"}

(* the premises themselves, the three axioms and the Skolemized conjecture, whose clauses the tableau proves *)
reconstructionMultiplePremises = {"tv2", "tv12", "tv19", "tv33"}

(* the axioms alone, from which the theorem follows *)
reconstructionMultipleAxioms = Association[Function[name, name -> WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstruction" <> name]] /@ {"tv12", "tv19", "tv33"}]

(* the Skolem constants, the problem's functions, and the leaves as hypotheses *)
reconstructionMultipleContext = With[
	{naturals = WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[NonNegativeIntegers], {}]},
	With[
		{
			binary = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType[
				HoldComplete["x"],
				naturals,
				WolframInstitute`TypeTheory`PackageScope`dependentFunctionType[HoldComplete["y"], naturals, naturals, "Explicit"],
				"Explicit"
			],
			relation = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType[
				HoldComplete["x"],
				naturals,
				WolframInstitute`TypeTheory`PackageScope`dependentFunctionType[HoldComplete["y"], naturals, WolframInstitute`TypeTheory`PackageScope`universeSort[0], "Explicit"],
				"Explicit"
			]
		},
		Join[
			Association[KeyValueMap[
				Function[{word, type}, "firstOrderReading" <> word -> <|"Name" -> HoldComplete[word], "Type" -> type, "Binder" -> "Explicit"|>],
				<|"sk_X0" -> naturals, "sk_X1" -> naturals, "sk_X2" -> naturals, "mod" -> binary, "quotient" -> binary, "divisible" -> relation|>
			]],
			Association[Function[name, "reconstruction" <> name -> <|"Name" -> HoldComplete[name], "Type" -> reconstructionMultipleProposition[name], "Binder" -> "Explicit"|>] /@
				Join[reconstructionMultipleLeaves, reconstructionMultiplePremises]]
		]
	]
]

reconstructionMultipleRefutation[leaves_List] := WolframInstitute`TypeTheory`PackageScope`refutationProof[
	reconstructionPrelude,
	reconstructionMultipleTable,
	reconstructionMultipleDerivation,
	Association[Function[name, name -> WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstruction" <> name]] /@ leaves]
]

(* the refutation from the leaves, a proof of False that the kernel checks; without the clause ~ $less(sk_X0, 0) the
   chain goes back to the conjecture, which follows from nothing *)
VerificationTest[
	With[{refutation = reconstructionMultipleRefutation[reconstructionMultipleLeaves]},
		{
			refutation["Proposition"],
			TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
				WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
					reconstructionPrelude,
					reconstructionMultipleContext,
					WolframInstitute`TypeTheory`PackageScope`inferType[reconstructionPrelude, reconstructionMultipleContext, refutation["Proof"]],
					refutation["Proposition"]
				]
			]],
			Replace[reconstructionMultipleRefutation[DeleteCases[reconstructionMultipleLeaves, "tv50"]], Failure[tag_, information_] :> {tag, information["MessageParameters"]}]
		}
	],
	{WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[False], {}], True, {"Unproved", {"tv0"}}},
	TestID -> "Reconstruction-RefutationOfDivisibleMultiple"
]

(* the refutation from the premises: each clausification, of an axiom with an equivalence under its quantifiers or of
   the Skolemized conjecture's conjunction, proved by the tableau, and the proof of False the kernel checks; a
   clausification forged to state the division identity's clause from the definition of divisible is refused *)
VerificationTest[
	With[{refutation = reconstructionMultipleRefutation[reconstructionMultiplePremises]},
		{
			refutation["Proposition"],
			TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
				WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
					reconstructionPrelude,
					reconstructionMultipleContext,
					WolframInstitute`TypeTheory`PackageScope`inferType[reconstructionPrelude, reconstructionMultipleContext, refutation["Proof"]],
					refutation["Proposition"]
				]
			]],
			Replace[
				WolframInstitute`TypeTheory`PackageScope`refutationProof[
					reconstructionPrelude,
					reconstructionMultipleTable,
					Replace[reconstructionMultipleDerivation, record_Association /; record["Name"] === "tv13" :> Append[record, "Formula" -> reconstructionMultipleFormula["tv20"]], {1}],
					Association[Function[name, name -> WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstruction" <> name]] /@ reconstructionMultiplePremises]
				],
				Failure[tag_, information_] :> {tag, information["MessageParameters"]}
			]
		}
	],
	{WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[False], {}], True, {"Unproved", {"tv13"}}},
	TestID -> "Reconstruction-RefutationFromPremises"
]

(* the theorem divisibleMultiple from the three axioms, by double negation: the Skolemization eliminated, sk_X0, sk_X1
   and sk_X2 the witnesses of the negated conjecture, so the proof checks where neither the Skolem constants nor the
   Skolemized conjecture are; bindings that rotate the constants are refused *)
VerificationTest[
	With[
		{
			theorem = WolframInstitute`TypeTheory`PackageScope`theoremProof[
				reconstructionPrelude,
				reconstructionMultipleTable,
				reconstructionMultipleDerivation,
				reconstructionMultipleAxioms
			],
			context = KeyDrop[reconstructionMultipleContext, {"firstOrderReadingsk_X0", "firstOrderReadingsk_X1", "firstOrderReadingsk_X2", "reconstructiontv2"}]
		},
		{
			theorem["Proposition"] === reconstructionMultipleProposition["tv0"],
			TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
				WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
					reconstructionPrelude,
					context,
					WolframInstitute`TypeTheory`PackageScope`inferType[reconstructionPrelude, context, theorem["Proof"]],
					theorem["Proposition"]
				]
			]],
			Replace[
				WolframInstitute`TypeTheory`PackageScope`theoremProof[
					reconstructionPrelude,
					reconstructionMultipleTable,
					Replace[
						reconstructionMultipleDerivation,
						record_Association /; record["Name"] === "tv2" :>
							Append[record, "Bindings" -> AssociationThread[Keys[record["Bindings"]], RotateLeft[Values[record["Bindings"]]]]],
						{1}
					],
					reconstructionMultipleAxioms
				],
				Failure[tag_, information_] :> {tag, information["MessageParameters"]}
			]
		}
	],
	{True, True, {"Unproved", {"tv2", "tv1"}}},
	TestID -> "Reconstruction-TheoremOfDivisibleMultiple"
]

(* divisibleMultiple as it would be stated, an implication without guards, from the premises as propositions, the
   division identity without guards too: the tableau bridges each to the formula the prover printed, the premise to its
   axiom and the negated statement to the negated conjecture; a statement the conjecture was not printed from is
   refused *)
reconstructionStatement[formula_] := WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[reconstructionPrelude, formula]

reconstructionArithmetic[name_] := <|"Name" -> HoldComplete[name], "TypeArguments" -> {}, "Domains" -> {reconstructionNaturals, reconstructionNaturals}, "Range" -> reconstructionNaturals|>

reconstructionMultipleStatement[last_] := reconstructionStatement[
	{"ForAll", "a", reconstructionNaturals, {"ForAll", "b", reconstructionNaturals, {"ForAll", "c", reconstructionNaturals, {
		"Implies",
		{"Atom", reconstructionMultipleTable["Functions"]["divisible"], {{"Variable", "a"}, {"Variable", "b"}}},
		{"Atom", reconstructionMultipleTable["Functions"]["divisible"], {{"Apply", reconstructionArithmetic[Times], {{"Variable", "a"}, {"Variable", "c"}}}, {"Variable", last}}}
	}}}}
]

reconstructionIdentity = reconstructionStatement[
	{"ForAll", "x", reconstructionNaturals, {"ForAll", "y", reconstructionNaturals, {
		"Equal",
		reconstructionNaturals,
		{"Variable", "x"},
		{"Apply", reconstructionArithmetic[Plus], {
			{"Apply", reconstructionArithmetic[Times], {{"Variable", "y"}, {"Apply", reconstructionMultipleTable["Functions"]["quotient"], {{"Variable", "x"}, {"Variable", "y"}}}}},
			{"Apply", reconstructionMultipleTable["Functions"]["mod"], {{"Variable", "x"}, {"Variable", "y"}}}
		}}
	}}}
]

reconstructionMultipleStatementPremises = <|
	"definition_divisible" -> {reconstructionMultipleProposition["tv12"], WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstructiontv12"]},
	"divisionIdentity" -> {reconstructionIdentity, WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstructionidentity"]},
	"remainderMultiplication" -> {reconstructionMultipleProposition["tv33"], WolframInstitute`TypeTheory`PackageScope`freeVariable["reconstructiontv33"]}
|>

VerificationTest[
	With[
		{
			theorem = WolframInstitute`TypeTheory`PackageScope`theoremProof[
				reconstructionPrelude,
				reconstructionMultipleTable,
				reconstructionMultipleDerivation,
				reconstructionMultipleStatementPremises,
				reconstructionMultipleStatement["b"]
			],
			context = Append[
				KeyDrop[reconstructionMultipleContext, {"firstOrderReadingsk_X0", "firstOrderReadingsk_X1", "firstOrderReadingsk_X2", "reconstructiontv2", "reconstructiontv19"}],
				"reconstructionidentity" -> <|"Name" -> HoldComplete["identity"], "Type" -> reconstructionIdentity, "Binder" -> "Explicit"|>
			]
		},
		{
			theorem["Proposition"] === reconstructionMultipleStatement["b"],
			TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
				WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
					reconstructionPrelude,
					context,
					WolframInstitute`TypeTheory`PackageScope`inferType[reconstructionPrelude, context, theorem["Proof"]],
					theorem["Proposition"]
				]
			]],
			Replace[
				WolframInstitute`TypeTheory`PackageScope`theoremProof[
					reconstructionPrelude,
					reconstructionMultipleTable,
					reconstructionMultipleDerivation,
					reconstructionMultipleStatementPremises,
					reconstructionMultipleStatement["a"]
				],
				Failure[tag_, information_] :> {tag, information["MessageParameters"]}
			]
		}
	],
	{True, True, {"Unproved", {"tv0"}}},
	TestID -> "Reconstruction-TheoremOfTheStatement"
]
