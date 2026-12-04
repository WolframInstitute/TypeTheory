(* ::Package:: *)

(* Tests for Proofs/TPTP.wl: statements as first-order formulas, definitions as equations, the refusals with their
   reasons, the words of TPTP, and problems printed in TFF, every symbol uninterpreted, and in TFA, the numbers the
   prover's arithmetic. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

tptpPrelude = TypeTheoryEnvironment["Prelude"]

tptpIntegers = TypeTheoryEnvironment["Integers"]

tptpNaturals = {HoldComplete[NonNegativeIntegers], {}}

tptpPlus = <|"Name" -> HoldComplete[Plus], "TypeArguments" -> {}, "Domains" -> {tptpNaturals, tptpNaturals}, "Range" -> tptpNaturals|>

(* the problem of the definition of < on ℤ from the definition of <= and the totality of <= on ℕ *)
tptpLessProblem[encoding_] := WolframInstitute`TypeTheory`PackageScope`tptpProblem[
	{"integerLessDefinition", WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, HoldComplete["integerLess"]]},
	{
		{"definition_integerLessEqual", WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, HoldComplete["integerLessEqual"]]},
		{"lessEqualTotality", WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, HoldComplete["lessEqualTotality"]]}
	},
	encoding,
	WolframInstitute`TypeTheory`PackageScope`tptpNames[WolframInstitute`TypeTheory`PackageScope`environmentNames[tptpIntegers]]
]


VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpPrelude, HoldComplete["additionCommutativity"]],
	{"ForAll", "X0", tptpNaturals, {"ForAll", "X1", tptpNaturals, {"Equal", tptpNaturals,
		{"Apply", tptpPlus, {{"Variable", "X0"}, {"Variable", "X1"}}},
		{"Apply", tptpPlus, {{"Variable", "X1"}, {"Variable", "X0"}}}
	}}},
	TestID -> "TPTP-EquationOfNaturals"
]

(* a quantifier over types, an implication from False to any proposition, a constructor: refused, an Or translated *)
VerificationTest[
	Replace[WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpPrelude, HoldComplete[#]], {failure_Failure :> First[failure], _List -> "Translated"}] & /@
		{"equalitySymmetry", "falseElimination", "true", "lessEqualTotality"},
	{"Untranslatable", "Untranslatable", "Untranslatable", "Translated"},
	TestID -> "TPTP-Refusals"
]

tptpBooleans = {HoldComplete[Booleans], {}}

tptpBoolean[name_String, arity_Integer] := <|"Name" -> HoldComplete[name], "TypeArguments" -> {}, "Domains" -> ConstantArray[tptpBooleans, arity], "Range" -> tptpBooleans|>

tptpBooleanConstant[name_String] := {"Apply", tptpBoolean[name, 0], {}}

(* a definition by cases on a Boolean, "not" and "and" by the recursor of the Booleans on their first argument: an
   equation for each constructor, false before true, the other argument quantified *)
VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpPrelude, HoldComplete[#]] & /@ {"not", "and"},
	{
		{"And",
			{"Equal", tptpBooleans, {"Apply", tptpBoolean["not", 1], {tptpBooleanConstant["false"]}}, tptpBooleanConstant["true"]},
			{"Equal", tptpBooleans, {"Apply", tptpBoolean["not", 1], {tptpBooleanConstant["true"]}}, tptpBooleanConstant["false"]}
		},
		{"And",
			{"ForAll", "X1", tptpBooleans, {"Equal", tptpBooleans, {"Apply", tptpBoolean["and", 2], {tptpBooleanConstant["false"], {"Variable", "X1"}}}, tptpBooleanConstant["false"]}},
			{"ForAll", "X1", tptpBooleans, {"Equal", tptpBooleans, {"Apply", tptpBoolean["and", 2], {tptpBooleanConstant["true"], {"Variable", "X1"}}}, {"Variable", "X1"}}}
		}
	},
	TestID -> "TPTP-DefinitionByCases"
]

tptpPreludeWords = WolframInstitute`TypeTheory`PackageScope`tptpNames[WolframInstitute`TypeTheory`PackageScope`environmentNames[tptpPrelude]]

tptpSomeFalse = {"Exists", "X0", tptpBooleans, {"Equal", tptpBooleans, {"Variable", "X0"}, tptpBooleanConstant["false"]}}

(* an enumerated sort of a problem: its constructors are all its elements and are distinct, both declared where the
   conjecture names one; a problem given no enumerations states neither *)
VerificationTest[
	With[{enumerations = WolframInstitute`TypeTheory`PackageScope`enumeratedSorts[tptpPrelude, {tptpSomeFalse}]},
		{
			Keys[enumerations],
			StringContainsQ[WolframInstitute`TypeTheory`PackageScope`tptpProblem[{"someFalse", tptpSomeFalse}, {}, "TFF", tptpPreludeWords, enumerations], #] & /@ {
				"tff(type_" <> tptpPreludeWords[HoldComplete["true"]] <> ", type,",
				"tff(cases_bool, axiom,\n    ! [X0: bool] : ((X0 = " <> tptpPreludeWords[HoldComplete["false"]] <> ") | (X0 = " <> tptpPreludeWords[HoldComplete["true"]] <> "))).",
				"tff(distinct_bool, axiom,\n    ~ ((" <> tptpPreludeWords[HoldComplete["false"]] <> " = " <> tptpPreludeWords[HoldComplete["true"]] <> ")))."
			},
			StringContainsQ[WolframInstitute`TypeTheory`PackageScope`tptpProblem[{"someFalse", tptpSomeFalse}, {}, "TFF", tptpPreludeWords], "_bool, axiom"]
		}
	],
	{{tptpBooleans}, {True, True, True}, False},
	TestID -> "TPTP-EnumeratedSorts"
]

(* each constant of a library translates or is refused for a reason, and fails no other way *)
VerificationTest[
	Union[Replace[WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, #], {failure_Failure :> First[failure], _ -> "Translated"}] & /@
		WolframInstitute`TypeTheory`PackageScope`environmentNames[tptpIntegers]],
	{"Translated", "Untranslatable"},
	TestID -> "TPTP-EveryConstantOfIntegers"
]

(* definitions as an equivalence with an existential quantifier over ℕ, every symbol declared with its sorts *)
VerificationTest[
	tptpLessProblem["TFF"],
	StringRiffle[{
		"tff(type_int, type,",
		"    int: $tType).",
		"tff(type_nat, type,",
		"    nat: $tType).",
		"tff(type_n_0, type,",
		"    n_0: nat).",
		"tff(type_n_1, type,",
		"    n_1: nat).",
		"tff(type_integerLessEqual, type,",
		"    integerLessEqual: (int * int) > $o).",
		"tff(type_integerOfNatural, type,",
		"    integerOfNatural: nat > int).",
		"tff(type_integerAddition, type,",
		"    integerAddition: (int * int) > int).",
		"tff(type_lessEqual, type,",
		"    lessEqual: (nat * nat) > $o).",
		"tff(type_less, type,",
		"    less: (nat * nat) > $o).",
		"tff(type_integerLess, type,",
		"    integerLess: (int * int) > $o).",
		"tff(definition_integerLessEqual, axiom,",
		"    ! [X0: int] : ! [X1: int] : (integerLessEqual(X0, X1) <=> ? [X2: nat] : (X1 = integerAddition(X0, integerOfNatural(X2))))).",
		"tff(lessEqualTotality, axiom,",
		"    ! [X0: nat] : ! [X1: nat] : (lessEqual(X0, X1) | less(X1, X0))).",
		"tff(integerLessDefinition, conjecture,",
		"    ! [X0: int] : ! [X1: int] : (integerLess(X0, X1) <=> integerLessEqual(integerAddition(X0, integerOfNatural(n_1)), X1)))."
	}, "\n"] <> "\n",
	TestID -> "TPTP-ProblemInTFF"
]

(* ℕ and ℤ as $int: the orders and addition the prover's, ℕ → ℤ the identity, the quantifiers over ℕ guarded *)
VerificationTest[
	tptpLessProblem["TFA"],
	StringRiffle[{
		"tff(definition_integerLessEqual, axiom,",
		"    ! [X0: $int] : ! [X1: $int] : ($lesseq(X0, X1) <=> ? [X2: $int] : ($lesseq(0, X2) & (X1 = $sum(X0, X2))))).",
		"tff(lessEqualTotality, axiom,",
		"    ! [X0: $int] : ($lesseq(0, X0) => ! [X1: $int] : ($lesseq(0, X1) => ($lesseq(X0, X1) | $less(X1, X0))))).",
		"tff(integerLessDefinition, conjecture,",
		"    ! [X0: $int] : ! [X1: $int] : ($less(X0, X1) <=> $lesseq($sum(X0, 1), X1)))."
	}, "\n"] <> "\n",
	TestID -> "TPTP-ProblemInTFA"
]

(* the words of a problem name what it declares: in TFF its sorts and all its symbols; in TFA none of the numbers'
   sorts and operations, which are the prover's own, but an enumerated sort and its constructors *)
VerificationTest[
	With[
		{
			conjecture = {"integerLessDefinition", WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, HoldComplete["integerLess"]]},
			axioms = {{"lessEqualTotality", WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, HoldComplete["lessEqualTotality"]]}},
			words = WolframInstitute`TypeTheory`PackageScope`tptpNames[WolframInstitute`TypeTheory`PackageScope`environmentNames[tptpIntegers]]
		},
		{
			Sort /@ Keys /@ WolframInstitute`TypeTheory`PackageScope`tptpSymbolTable[conjecture, axioms, "TFF", words, <||>],
			WolframInstitute`TypeTheory`PackageScope`tptpSymbolTable[conjecture, axioms, "TFF", words, <||>]["Symbols"]["lessEqual"],
			WolframInstitute`TypeTheory`PackageScope`tptpSymbolTable[conjecture, axioms, "TFA", words, <||>],
			WolframInstitute`TypeTheory`PackageScope`tptpSymbolTable[{"someFalse", tptpSomeFalse}, {}, "TFA", tptpPreludeWords,
				WolframInstitute`TypeTheory`PackageScope`enumeratedSorts[tptpPrelude, {tptpSomeFalse}]]
		}
	],
	{
		<|"Sorts" -> {"int", "nat"}, "Symbols" -> {"integerAddition", "integerLess", "integerLessEqual", "integerOfNatural", "less", "lessEqual"}|>,
		<|"Name" -> HoldComplete[LessEqual], "TypeArguments" -> {}, "Domains" -> {tptpNaturals, tptpNaturals}, "Range" -> "Prop"|>,
		<|"Sorts" -> <||>, "Symbols" -> <||>|>,
		<|
			"Sorts" -> <|"bool" -> tptpBooleans|>,
			"Symbols" -> <|tptpPreludeWords[HoldComplete["false"]] -> tptpBoolean["false", 0], tptpPreludeWords[HoldComplete["true"]] -> tptpBoolean["true", 0]|>
		|>
	},
	TestID -> "TPTP-SymbolTable"
]

tptpPairs = {HoldComplete[CartesianProductType], {tptpNaturals, tptpNaturals}}

(* a formula read back states what it was translated from: a theorem's statement again, up to computation; a
   definition with an existential quantifier, a Boolean and a pair of naturals, whose levels the reader works out, are
   propositions; a symbol the environment does not declare is refused *)
VerificationTest[
	{
		Function[name, WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
			tptpPrelude,
			<||>,
			WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[tptpPrelude, WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpPrelude, name]],
			WolframInstitute`TypeTheory`PackageScope`constantRecord[tptpPrelude, name]["Type"]
		]] /@ {HoldComplete["additionCommutativity"], HoldComplete["lessEqualTotality"]},
		Function[{environment, formula}, Replace[
			WolframInstitute`TypeTheory`PackageScope`inferType[environment, <||>, WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[environment, formula]],
			WolframInstitute`TypeTheory`PackageScope`universeSort[level_] :>
				WolframInstitute`TypeTheory`PackageScope`universeSort[WolframInstitute`TypeTheory`PackageScope`normalizeLevel[level]]
		]] @@@ {
			{tptpIntegers, WolframInstitute`TypeTheory`PackageScope`firstOrderConstant[tptpIntegers, HoldComplete["integerLessEqual"]]},
			{tptpPrelude, tptpSomeFalse},
			{tptpPrelude, {"ForAll", "X0", tptpPairs, {"Equal", tptpPairs, {"Variable", "X0"}, {"Variable", "X0"}}}}
		},
		Head[WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[tptpPrelude,
			{"Atom", <|"Name" -> HoldComplete["noSuchConstant"], "TypeArguments" -> {}, "Domains" -> {}, "Range" -> "Prop"|>, {}}]]
	},
	{
		{True, True},
		ConstantArray[WolframInstitute`TypeTheory`PackageScope`universeSort[0], 3],
		Failure
	},
	TestID -> "TPTP-ReadingBack"
]

tptpComparison[relation_Symbol] :=<|"Name" -> HoldComplete[relation], "TypeArguments" -> {}, "Domains" -> {tptpNaturals, tptpNaturals}, "Range" -> "Prop"|>

(* the prover's comparisons over $int of naturals, read over ℕ with the negative terms moved across: x - 1 <= y as
   x <= y + 1, x y < x (y + 1) as 0 < x, -x = 0 as 0 = x; read back, the first is a proposition *)
VerificationTest[
	With[{x = {"Variable", "X0"}, y = {"Variable", "X1"}},
		{
			WolframInstitute`TypeTheory`PackageScope`naturalComparison["LessEqual", {"Difference", x, {"Integer", 1}}, y],
			WolframInstitute`TypeTheory`PackageScope`naturalComparison["Less", {"Product", x, y}, {"Product", x, {"Sum", y, {"Integer", 1}}}],
			WolframInstitute`TypeTheory`PackageScope`naturalComparison["Equal", {"Negation", x}, {"Integer", 0}],
			Replace[
				WolframInstitute`TypeTheory`PackageScope`inferType[tptpPrelude, <||>, WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[tptpPrelude,
					{"ForAll", "X0", tptpNaturals, {"ForAll", "X1", tptpNaturals,
						WolframInstitute`TypeTheory`PackageScope`naturalComparison["LessEqual", {"Difference", x, {"Integer", 1}}, y]}}]],
				WolframInstitute`TypeTheory`PackageScope`universeSort[level_] :>
					WolframInstitute`TypeTheory`PackageScope`universeSort[WolframInstitute`TypeTheory`PackageScope`normalizeLevel[level]]
			]
		}
	],
	{
		{"Atom", tptpComparison[LessEqual], {{"Variable", "X0"}, {"Apply", tptpPlus, {{"Variable", "X1"}, {"Literal", 1}}}}},
		{"Atom", tptpComparison[Less], {{"Literal", 0}, {"Variable", "X0"}}},
		{"Equal", tptpNaturals, {"Literal", 0}, {"Variable", "X0"}},
		WolframInstitute`TypeTheory`PackageScope`universeSort[0]
	},
	TestID -> "TPTP-NaturalComparison"
]

(* in TFF the numbers up to the largest a problem uses are defined from the ones before *)
VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`tptpProblem[{"two", {"Equal", tptpNaturals, {"Literal", 2}, {"Literal", 2}}}, {}, "TFF", <||>],
	StringRiffle[{
		"tff(type_nat, type,",
		"    nat: $tType).",
		"tff(type_n_0, type,",
		"    n_0: nat).",
		"tff(type_n_1, type,",
		"    n_1: nat).",
		"tff(type_n_2, type,",
		"    n_2: nat).",
		"tff(type_plus, type,",
		"    plus: (nat * nat) > nat).",
		"tff(numeral_2, axiom,",
		"    (n_2 = plus(n_1, n_1))).",
		"tff(two, conjecture,",
		"    (n_2 = n_2))."
	}, "\n"] <> "\n",
	TestID -> "TPTP-Numerals"
]

(* words distinct from each other, from the sorts and from the numbers *)
VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`tptpNames[{HoldComplete[LessEqual], HoldComplete["lessEqual"], HoldComplete["nat"], HoldComplete["n_1"], HoldComplete["a b"], HoldComplete["2x"]}],
	<|HoldComplete[LessEqual] -> "lessEqual", HoldComplete["lessEqual"] -> "lessEqual_2", HoldComplete["nat"] -> "nat_2", HoldComplete["n_1"] -> "n_1_2",
		HoldComplete["a b"] -> "a_b", HoldComplete["2x"] -> "c_2x"|>,
	TestID -> "TPTP-Words"
]

tptpPower = <|"Name" -> HoldComplete[Power], "TypeArguments" -> {}, "Domains" -> {tptpNaturals, tptpNaturals}, "Range" -> tptpNaturals|>

tptpTimes = <|"Name" -> HoldComplete[Times], "TypeArguments" -> {}, "Domains" -> {tptpNaturals, tptpNaturals}, "Range" -> tptpNaturals|>

tptpSubtract = <|"Name" -> HoldComplete[Subtract], "TypeArguments" -> {}, "Domains" -> {tptpNaturals, tptpNaturals}, "Range" -> tptpNaturals|>

(* the words of a problem in TFA about powers of 2, and a derivation in them: two Skolem constants and a Skolem function,
   ATP's lemma of power_monotone with its certificate, the shifted lemma and a square closed over their variables, and
   a clause of an axiom *)
tptpPowerTable = WolframInstitute`TypeTheory`PackageScope`tptpSymbolTable[
	{"powerPositive", {"ForAll", "X0", tptpNaturals, {"Atom", tptpComparison[Less], {{"Literal", 0}, {"Apply", tptpPower, {{"Literal", 2}, {"Variable", "X0"}}}}}}},
	{},
	"TFA",
	tptpPreludeWords,
	<||>
]

tptpLemmaDerivation = WolframInstitute`TypeTheory`PackageScope`tstpDerivation[StringReplace[
	StringRiffle[{
		"tff(sk_X_type, type, sk_X: $int).",
		"tff(sk_Y_type, type, sk_Y: $int).",
		"tff(sk_F_type, type, sk_F: $int > $int).",
		"tff(monotone, plain, (~ $less(pw(2, sk_Y), pw(2, sk_X)) | $less(pw(2, sk_X), 0) | pw(2, sk_Y) != $product(pw(2, sk_X), pw(2, $sum($uminus(sk_X), sk_Y))) | $less(pw(2, $sum($uminus(sk_X), sk_Y)), 1)), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), product(p1, h2, h4), sum([c1:1, h3:1, p1:1], -1)])])).",
		"tff(shifted, plain, ! [X: $int, Y: $int] : (~ $less(X, 0) | $less(Y, 1) | $sum(X, 1) != Y), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), sum([c1:1, h2:1, h3:1], -1)])])).",
		"tff(square, plain, ! [X: $int, Y: $int] : $lesseq($product(2, $product(X, Y)), $sum($product(X, X), $product(Y, Y))), introduced(tautology, [arithmetic_lemma, certificate([square(s1, $fot($difference(X, Y))), sum([s1:1, h1:1], 0)])])).",
		"tff(doubling, axiom, ! [X: $int] : ($less(X, 0) | pw(2, $sum(X, 1)) = $product(2, pw(2, X))), file('powers.p', doubling))."
	}, "\n"],
	"pw(" -> tptpPreludeWords[HoldComplete[Power]] <> "("
]]

tptpRecord[name_String] := SelectFirst[tptpLemmaDerivation, #["Name"] === name &]

(* a derivation's clauses read in the problem's words: the Skolem constants of sort $int as variables of ℕ, the Skolem
   function left unknown; -x + y as an argument of ℕ is Subtract[y, x], x + 1 is Plus[x, 1], and an equation of $int is
   naturalComparison's; a sort, a word and a variable the problem does not have are refused *)
VerificationTest[
	With[
		{table = WolframInstitute`TypeTheory`PackageScope`derivationTable[tptpPowerTable, tptpLemmaDerivation]},
		{
			table["Constants"],
			Last[Last[WolframInstitute`TypeTheory`PackageScope`derivationClause[table, tptpRecord["monotone"]["Formula"]]]],
			WolframInstitute`TypeTheory`PackageScope`derivationClause[table, tptpRecord["doubling"]["Formula"]],
			Replace[WolframInstitute`TypeTheory`PackageScope`derivationFormula[table, #], failure_Failure :> First[failure]] & /@ {
				{"ForAll", {{"Q", "$rat"}}, {"True"}},
				{"Atom", "noSuchWord", {}},
				{"Equal", {"Apply", "sk_F", {{"Integer", 1}}}, {"Integer", 1}},
				{"Equal", {"Variable", "Z"}, {"Integer", 0}}
			}
		}
	],
	{
		<|"sk_X" -> tptpNaturals, "sk_Y" -> tptpNaturals|>,
		{"Atom", tptpComparison[Less], {{"Apply", tptpPower, {{"Literal", 2}, {"Apply", tptpSubtract, {{"Variable", "sk_Y"}, {"Variable", "sk_X"}}}}}, {"Literal", 1}}},
		{
			{{"X", tptpNaturals}},
			{
				{"Atom", tptpComparison[Less], {{"Variable", "X"}, {"Literal", 0}}},
				{"Equal", tptpNaturals,
					{"Apply", tptpPower, {{"Literal", 2}, {"Apply", tptpPlus, {{"Variable", "X"}, {"Literal", 1}}}}},
					{"Apply", tptpTimes, {{"Literal", 2}, {"Apply", tptpPower, {{"Literal", 2}, {"Variable", "X"}}}}}
				}
			}
		},
		{"Unreadable", "Unreadable", "Unreadable", "Unreadable"}
	},
	TestID -> "TPTP-DerivationClause"
]

tptpCoreNaturals = WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[NonNegativeIntegers], {}]

tptpLemmaProvedQ[context_Association, lemma_] := AssociationQ[lemma] && TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
	WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
		tptpPrelude,
		context,
		WolframInstitute`TypeTheory`PackageScope`inferType[tptpPrelude, context, lemma["Proof"]],
		lemma["Proposition"]
	]
]]

tptpLemma[table_Association, name_String] :=
	WolframInstitute`TypeTheory`PackageScope`certificateLemmaProof[tptpPrelude, table, tptpRecord[name]["Formula"], tptpRecord[name]["Certificate"]]

(* a lemma of the derivation proved from its certificate: power_monotone's in the context of its Skolem constants, the
   shifted lemma and the square of x - y closed over their variables; a certificate that does not refute the negations of
   the literals proves nothing; and an axiom's clause read back is a proposition *)
VerificationTest[
	With[
		{
			table = WolframInstitute`TypeTheory`PackageScope`derivationTable[tptpPowerTable, tptpLemmaDerivation],
			skolems = <|
				"firstOrderReadingsk_X" -> <|"Name" -> HoldComplete["sk_X"], "Type" -> tptpCoreNaturals, "Binder" -> "Explicit"|>,
				"firstOrderReadingsk_Y" -> <|"Name" -> HoldComplete["sk_Y"], "Type" -> tptpCoreNaturals, "Binder" -> "Explicit"|>
			|>
		},
		{
			tptpLemmaProvedQ[skolems, tptpLemma[table, "monotone"]],
			tptpLemmaProvedQ[<||>, tptpLemma[table, "shifted"]],
			tptpLemmaProvedQ[<||>, tptpLemma[table, "square"]],
			WolframInstitute`TypeTheory`PackageScope`certificateLemmaProof[tptpPrelude, table, tptpRecord["shifted"]["Formula"], {{"Cut", "c1", {{"h1", 1}}, 1}, {"Sum", {{"c1", 1}, {"h2", 1}}, -1}}],
			Replace[
				WolframInstitute`TypeTheory`PackageScope`inferType[tptpPrelude, <||>, WolframInstitute`TypeTheory`PackageScope`firstOrderProposition[tptpPrelude,
					WolframInstitute`TypeTheory`PackageScope`derivationFormula[table, tptpRecord["doubling"]["Formula"]]]],
				WolframInstitute`TypeTheory`PackageScope`universeSort[level_] :>
					WolframInstitute`TypeTheory`PackageScope`universeSort[WolframInstitute`TypeTheory`PackageScope`normalizeLevel[level]]
			]
		}
	],
	{True, True, True, None, WolframInstitute`TypeTheory`PackageScope`universeSort[0]},
	TestID -> "TPTP-CertificateLemmaProof"
]
