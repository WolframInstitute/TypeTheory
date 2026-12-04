(* ::Package:: *)

(* Tests for Proofs/TSTP.wl: a prover's derivation in the TPTP language read as records, the formulas as trees in the
   problem's words, the sources with their rules, parents, bindings and certificates, declared types, the forms of
   Vampire's fof and cnf, and the refusals. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

(* FindProof's proof of a problem of TFA (ATP's sample), with a line of the prover's outside the SZS markers *)
tstpShifted = "Found a proof.
% SZS status Theorem for src/tests/atp/data/tfa/shifted.p
% SZS output start Proof for src/tests/atp/data/tfa/shifted.p
tff(sk_Y_type, type, sk_Y: $int).
tff(tv0, conjecture, ! [Y: $int] : ($less(Y, 1) | ~ ($less(g(f(Y)), 0))), file('src/tests/atp/data/tfa/shifted.p', g_f_nonnegative)).
tff(tv1, negated_conjecture, ~ (! [Y: $int] : ($less(Y, 1) | ~ ($less(g(f(Y)), 0)))), inference(negated_conjecture, [status(cth)], [tv0])).
tff(tv2, plain, (~ $less(sk_Y, 1) & $less(g(f(sk_Y)), 0)), inference(skolemize, [status(esa), new_symbols(skolem, [sk_Y]), bind(Y, sk_Y)], [tv1])).
tff(tv3, plain, (~ $less(g(f(sk_Y)), 0) | $less(sk_Y, 1) | $sum(g(f(sk_Y)), 1) != sk_Y), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), sum([c1:1, h2:1, h3:1], -1)])])).
tff(tv4, axiom, ! [X: $int] : ($less(X, 0) | g(f($sum(X, 1))) = X), file('src/tests/atp/data/tfa/shifted.p', g_f_shift)).
tff(tv5, plain, ! [X: $int] : ($less(X, 0) | g(f($sum(X, 1))) = X), inference(clausify, [status(thm)], [tv4])).
tff(tv6, plain, ($less($sum(sk_Y, -1), 0) | g(f($sum($sum(sk_Y, -1), 1))) = $sum(sk_Y, -1)), inference(instantiation, [status(thm), bind(X, $sum(sk_Y, -1))], [tv5])).
tff(tv7, plain, ($less(sk_Y, 1) | $sum(g(f(sk_Y)), 1) = sk_Y), inference(theory_normalization, [status(thm)], [tv6])).
tff(tv8, plain, (~ $less(g(f(sk_Y)), 0) | $less(sk_Y, 1) | $less(sk_Y, 1)), inference(resolution, [status(thm)], [tv3, tv7])).
tff(tv9, plain, (~ $less(g(f(sk_Y)), 0) | $less(sk_Y, 1)), inference(factoring, [status(thm)], [tv8])).
tff(tv10, plain, $less(g(f(sk_Y)), 0), inference(clausify, [status(thm)], [tv2])).
tff(tv11, plain, $less(sk_Y, 1), inference(resolution, [status(thm)], [tv9, tv10])).
tff(tv12, plain, ~ $less(sk_Y, 1), inference(clausify, [status(thm)], [tv2])).
tff(tv13, plain, $false, inference(resolution, [status(thm)], [tv11, tv12])).
% SZS output end Proof for src/tests/atp/data/tfa/shifted.p
"

tstpShiftedDerivation = WolframInstitute`TypeTheory`PackageScope`tstpDerivation[tstpShifted]

tstpRecordNamed[name_String] := First[Select[tstpShiftedDerivation, Function[record, record["Name"] === name]]]

tstpSkolem = {"Apply", "sk_Y", {}}

tstpGOfF[term_] := {"Apply", "g", {{"Apply", "f", {term}}}}

VerificationTest[
	Lookup[tstpShiftedDerivation, Key[#], None] & /@ {"Name", "Role", "Rule", "Parents"},
	{
		{"sk_Y_type", "tv0", "tv1", "tv2", "tv3", "tv4", "tv5", "tv6", "tv7", "tv8", "tv9", "tv10", "tv11", "tv12", "tv13"},
		{"type", "conjecture", "negated_conjecture", "plain", "plain", "axiom", "plain", "plain", "plain", "plain", "plain", "plain", "plain", "plain", "plain"},
		{None, "file", "negated_conjecture", "skolemize", "arithmetic_lemma", "file", "clausify", "instantiation", "theory_normalization",
			"resolution", "factoring", "clausify", "resolution", "clausify", "resolution"},
		{None, None, {"tv0"}, {"tv1"}, {}, None, {"tv4"}, {"tv5"}, {"tv6"}, {"tv3", "tv7"}, {"tv8"}, {"tv2"}, {"tv9", "tv10"}, {"tv2"}, {"tv11", "tv12"}}
	},
	TestID -> "TSTP-Records"
]

VerificationTest[
	tstpRecordNamed[#]["Formula"] & /@ {"sk_Y_type", "tv0", "tv3", "tv13"},
	{
		{"Type", "sk_Y", "$int"},
		{"ForAll", {{"Y", "$int"}}, {"Or", {
			{"Atom", "$less", {{"Variable", "Y"}, {"Integer", 1}}},
			{"Not", {"Atom", "$less", {tstpGOfF[{"Variable", "Y"}], {"Integer", 0}}}}
		}}},
		{"Or", {
			{"Not", {"Atom", "$less", {tstpGOfF[tstpSkolem], {"Integer", 0}}}},
			{"Atom", "$less", {tstpSkolem, {"Integer", 1}}},
			{"Not", {"Equal", {"Apply", "$sum", {tstpGOfF[tstpSkolem], {"Integer", 1}}}, tstpSkolem}}
		}},
		{"False"}
	},
	TestID -> "TSTP-Formulas"
]

(* the certificate of the arithmetic lemma, the binding of an instance, the Skolem symbol, the axiom's name and a status *)
VerificationTest[
	{
		Lookup[tstpRecordNamed["tv3"], {"Certificate", "Introduced"}],
		tstpRecordNamed["tv6"]["Bindings"],
		Lookup[tstpRecordNamed["tv2"], {"NewSymbols", "Bindings", "Status"}],
		tstpRecordNamed["tv0"]["Axiom"],
		tstpRecordNamed["tv1"]["Status"]
	},
	{
		{{{"Cut", "c1", {{"h1", 1}}, 1}, {"Sum", {{"c1", 1}, {"h2", 1}, {"h3", 1}}, -1}}, "tautology"},
		<|"X" -> {"Apply", "$sum", {tstpSkolem, {"Integer", -1}}}|>,
		{{"sk_Y"}, <|"Y" -> tstpSkolem|>, "esa"},
		"g_f_nonnegative",
		"cth"
	},
	TestID -> "TSTP-Sources"
]

(* declared types, a product with a term and one of two hypotheses, a rounding *)
VerificationTest[
	Lookup[WolframInstitute`TypeTheory`PackageScope`tstpDerivation["
tff(f_type, type, f: ($int * $int) > $int).
tff(p_type, type, (p: $int > $o)).
tff(nat_type, type, nat: $tType).
tff(l1, plain, ($less(a, 0) | a = b), introduced(tautology, [arithmetic_lemma, certificate([product(q1, h2, $fot(proj1_int_nat(sk_X1))), product(p1, h1, c1), rounding(r1, [h2:1], 2), sum([h1:1, q1:-1, r1:1], -1)])])).
"], Key[#], None] & /@ {"Formula", "Certificate"},
	{
		{
			{"Type", "f", {"Function", {"$int", "$int"}, "$int"}},
			{"Type", "p", {"Function", {"$int"}, "$o"}},
			{"Type", "nat", "$tType"},
			{"Or", {{"Atom", "$less", {{"Apply", "a", {}}, {"Integer", 0}}}, {"Equal", {"Apply", "a", {}}, {"Apply", "b", {}}}}}
		},
		{
			None,
			None,
			None,
			{
				{"Product", "q1", "h2", {"Term", {"Apply", "proj1_int_nat", {{"Apply", "sk_X1", {}}}}}},
				{"Product", "p1", "h1", "c1"},
				{"Rounding", "r1", {{"h2", 1}}, 2},
				{"Sum", {{"h1", 1}, {"q1", -1}, {"r1", 1}}, -1}
			}
		}
	},
	TestID -> "TSTP-TypesAndProducts"
]

(* a square (ATP's lemma of integerSquareNonnegative), the whole certificates identity and complementary, the steps
   antisymmetry and congruence, and ATP's lemma of bound_congruence, whose equation solves sk_X = 0 *)
VerificationTest[
	Lookup[WolframInstitute`TypeTheory`PackageScope`tstpDerivation["
tff(tv4, plain, (~ $less($product(sk_X0, sk_X0), 0) | ~ $less(sk_X0, 0)), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), square(s1, $fot(sk_X0)), sum([c1:1, s1:1], -1)])])).
tff(l2, plain, ($sum(a, b) = $sum(b, a)), introduced(tautology, [arithmetic_lemma, certificate([identity(h1)])])).
tff(l3, plain, ($less(a, b) | ~ $less(a, b)), introduced(tautology, [arithmetic_lemma, certificate([complementary(h1, h2)])])).
tff(l4, plain, (q(a) | ~ $less(a, 0) | $less(a, 1) | a != b | ~ q(b)), introduced(tautology, [arithmetic_lemma, certificate([antisymmetry(e1, h2, h3), congruence(e2, h4, h5), sum([e1:1], 0)])])).
tff(tv3, plain, ($less(sk_X, 0) | ~ $less(sk_X, 1) | ~ p(f(0)) | p(f(sk_X))), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h2:1], 1), antisymmetry(a1, h1, c1), equation(e1, [a1:1], 1, $fot(sk_X), $fot(0)), congruence(g1, e1, h4), complementary(h3, g1)])])).
"], "Certificate"],
	{
		{{"Cut", "c1", {{"h1", 1}}, 1}, {"Square", "s1", {"Apply", "sk_X0", {}}}, {"Sum", {{"c1", 1}, {"s1", 1}}, -1}},
		{{"Identity", "h1"}},
		{{"Complementary", "h1", "h2"}},
		{{"Antisymmetry", "e1", "h2", "h3"}, {"Congruence", "e2", "h4", "h5"}, {"Sum", {{"e1", 1}}, 0}},
		{
			{"Cut", "c1", {{"h2", 1}}, 1},
			{"Antisymmetry", "a1", "h1", "c1"},
			{"Equation", "e1", {{"a1", 1}}, 1, {"Apply", "sk_X", {}}, {"Integer", 0}},
			{"Congruence", "g1", "e1", "h4"},
			{"Complementary", "h3", "g1"}
		}
	},
	TestID -> "TSTP-SquaresAndWholeCertificates"
]

(* fof without types, a quoted name, an implication into an existential, an equivalence, a rational and a decimal, a
   parent that is a theory, cnf with a numbered name and a free variable, a parent that is a formula of the problem;
   comments dropped *)
VerificationTest[
	Lookup[WolframInstitute`TypeTheory`PackageScope`tstpDerivation["
% a comment, and a /* block */ below
fof(f1, axiom, ! [X0, X1] : (p(X0) => ? [X2] : q(X1, X2)), file('/tmp/a b.p', 'ax 1')).
/* fof(f0, axiom, ignored). */
fof(f2, plain, (r <=> ~ s), inference(rectify, [], [f1])).
tff(f3, plain, $less(1/2, 0.25), inference(evaluation, [status(thm)], [f2, theory(arithmetic)])).
cnf(4, negated_conjecture, ~ p(X) | X = c, inference(cnf_transformation, [], [f3])).
tff(f5, axiom, p(a), inference(theory_normalization, [status(thm)], [file('/tmp/a b.p', ax2)])).
"], Key[#], None] & /@ {"Name", "Language", "Formula", "Rule", "Parents", "Axiom", "Theories"},
	{
		{"f1", "f2", "f3", "4", "f5"},
		{"fof", "fof", "tff", "cnf", "tff"},
		{
			{"ForAll", {{"X0", None}, {"X1", None}}, {"Implies",
				{"Atom", "p", {{"Variable", "X0"}}},
				{"Exists", {{"X2", None}}, {"Atom", "q", {{"Variable", "X1"}, {"Variable", "X2"}}}}
			}},
			{"Equivalent", {"Atom", "r", {}}, {"Not", {"Atom", "s", {}}}},
			{"Atom", "$less", {{"Rational", 1/2}, {"Real", 1/4}}},
			{"Or", {{"Not", {"Atom", "p", {{"Variable", "X"}}}}, {"Equal", {"Variable", "X"}, {"Apply", "c", {}}}}},
			{"Atom", "p", {{"Apply", "a", {}}}}
		},
		{"file", "rectify", "evaluation", "cnf_transformation", "theory_normalization"},
		{None, {"f1"}, {"f2"}, {"f3"}, {"ax2"}},
		{"ax 1", None, None, None, None},
		{None, None, {"arithmetic"}, None, None}
	},
	TestID -> "TSTP-VampireForms"
]

(* an annotated formula left open, a character TPTP does not use, an inference inside an inference *)
VerificationTest[
	Replace[WolframInstitute`TypeTheory`PackageScope`tstpDerivation[#], {failure_Failure :> First[failure], _ -> "Read"}] & /@ {
		"tff(a, axiom, (p | q).",
		"tff(a, axiom, p # q).",
		"tff(a, lemma, p, inference(r, [], [inference(s, [], [b])])).",
		"tff(a, axiom, p | q)."
	},
	{"Unreadable", "Unreadable", "Unreadable", "Read"},
	TestID -> "TSTP-Unreadable"
]
