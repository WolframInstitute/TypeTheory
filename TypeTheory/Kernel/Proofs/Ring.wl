(* ::Package:: *)

(*
Ring: proofs of equations of natural numbers that hold in every commutative semiring.

A term of natural numbers is normalized to a polynomial in its atoms, the subterms that are not sums,
products, powers by a literal or literals. The normal form comes with a proof that the term equals
it, built from the prelude's laws of addition and multiplication, as Mathlib's ring builds its proofs:
congruence carries the proofs of the parts to the whole, and a sum or product of normal forms is put
in order step by step, by associativity and commutativity, its like terms combined by distributivity
and the laws of powers. Two terms with the same normal form are equal, by the two proofs. Nothing here
is trusted: the kernel checks the proof, so a mistake makes it fail to check.

	monomial      {c, {{atom, e}, ...}}, a coefficient c >= 1 and the atoms in canonical order, each
	              with an exponent e >= 1
	polynomial    a list of monomials in canonical order, none two with the same atoms; {} is 0
	equation      {left, right, proof}, proof a core term of type left == right

A polynomial's term is the right-nested sum of its monomials' terms, and a monomial's term the
right-nested product c * x^e * ..., without the coefficient when it is 1 and the exponent when it is 1.
An equation whose sides are equal by computation, as 2 + 3 and 5, has a proof by reflexivity, which the
kernel checks where the equation is used.

The same normal forms are built for the integers of TypeTheoryEnvironment["Integers"], from their laws,
with $ring the integers: a coefficient is a nonzero integer, -3 x the product of the negation of the
integer of 3 and x, and like monomials can cancel. Two literals of the same sign add by computation; of
opposite signs they are two pairs, equal by a lemma. A negation is the product with -1, a difference
the sum with the negation, and the integer of a natural number is pushed into the natural number's
sums, products and powers. The exponents are natural numbers.

A polynomial combination proves l == r from hypotheses a1 == b1, ...: Wolfram finds cofactors ci with
d (l - r) = c1 (a1 - b1) + ..., d a positive integer and each ci a polynomial with integer coefficients,
the difference pi - qi of two with natural coefficients. PolynomialReduce finds them when the
hypotheses reduce the goal, and otherwise linear algebra over the rationals finds cofactors of each
degree up to the goal's, d clearing their denominators. Then d l + X == d r + X' holds in every
commutative semiring, with X the sum of the pi bi and qi ai, and X' that of the pi ai and qi bi; the
hypotheses make X' equal to X, taking X from both sides leaves d l == d r, and "multiplicationCancellation"
leaves l == r. Over the integers, with d = 1, l == r + c1 (a1 - b1) + ... and r + c1 (b1 - b1) + ... == r
hold in every commutative ring, and the hypotheses carry the one sum to the other.

Linear arithmetic proves l <= r from hypotheses a1 <= b1, ..., each monomial of the atoms counted as a
variable. "lessEqualTotality" gives l <= r or r < l, and the second is refuted: Wolfram's Minimize
finds the smallest natural multipliers yi of r + 1 <= l and the hypotheses with y1 (a1 - b1) + ... a
positive constant c, small also where the hypotheses hold a large literal. The inequalities, multiplied by "multiplicationMonotonicity" and added by "additionMonotonicity",
give A <= B, where B + c == A holds in every commutative semiring, so B + c <= B, which is
(B + (c - 1)) + 1 <= B + (c - 1) after B <= B + (c - 1), and "lessIrreflexivity" refutes it.

A prover's certificate refutes facts step by step, each fact p >= 0, p > 0 or p = 0 for a polynomial p of the integers
that is the difference of two natural numbers: a <= b states b - a >= 0, a < b, which is a + 1 <= b, states b - a > 0,
and a == b states a - b = 0. A cut with divisor 1 is its combination with one fact > 0 taken as a + 1 <= b, so that it
states the combination minus 1; a product of two inequalities a1 <= b1 and a2 <= b2 is a1 b2 + b1 a2 <= a1 a2 + b1 b2,
by induction on the proof of a2 <= b2; a product with an equation is the equation "equalityCongruence" carries; a square
(p - n)^2 >= 0 is the square of n <= p or of p <= n, which "lessEqualTotality" decides; antisymmetry is
"lessEqualAntisymmetry", the reverse inequality refuted linearly. The last sum is a linear contradiction of the facts, an
equation counted as a <= b or b <= a by its multiplier's sign.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[ringNormalForm]
PackageScoped[ringEquationProof]
PackageScoped[ringCombinationProof]
PackageScoped[ringLinearProof]
PackageScoped[ringContradictionProof]
PackageScoped[ringContradictionCertificate]
PackageScoped[ringCertificateContradiction]
PackageScoped[certificateClauseProof]
PackageScoped[clauseByContradiction]
PackageScoped[clauseProposition]
PackageScoped[literalFact]
PackageScoped[alignedProposition]
PackageScoped[ringEquationInequalities]
PackageScoped[integerRingEquationProof]
PackageScoped[integerRingAvailableQ]
PackageScoped[integerCombinationProof]
PackageScoped[rationalRingEquationProof]
PackageScoped[rationalRingAvailableQ]
PackageScoped[rationalCombinationProof]
PackageScoped[rationalLinearBoundProof]
PackageScoped[rationalLinearContradictionProof]
PackageScoped[rationalLinearAvailableQ]
PackageScoped[rationalLinearCertificate]
PackageScoped[rationalLessEqualTerm]
PackageScoped[typedTransported]


(* ::Section:: *)
(*Usage Messages*)


ringNormalForm::usage = "ringNormalForm[term] gives {polynomial, {term, normal, proof}} for a core term of natural numbers: its normal form as a polynomial in its atoms, \
the term normal of that polynomial, and a proof of term == normal from the laws of the prelude."
ringEquationProof::usage = "ringEquationProof[left, right] gives a proof of left == right for core terms of natural numbers with the same normal form, or None."
ringCombinationProof::usage = "ringCombinationProof[left, right, {{a, b, proof}, ...}] gives a proof of left == right from proofs of equations a == b of natural numbers, \
by a polynomial combination of them that Wolfram's PolynomialReduce finds, or None."
ringLinearProof::usage = "ringLinearProof[left, right, {{a, b, proof}, ...}] gives a proof of left <= right from proofs of inequalities a <= b of natural numbers that \
imply it linearly, or None."
ringContradictionProof::usage = "ringContradictionProof[{{a, b, proof}, ...}] gives a proof of False from proofs of inequalities a <= b of natural numbers that contradict \
each other linearly, or None."
ringContradictionCertificate::usage = "ringContradictionCertificate[{{a, b, proof}, ...}, {m1, ...}] gives the proof of False that the natural multipliers make \
from proofs of inequalities a <= b of natural numbers, where m1 (a1 - b1) + ... is a positive constant, or None: the multipliers of a certificate found elsewhere, \
checked by normalizing, not searched for."
ringCertificateContradiction::usage = "ringCertificateContradiction[facts, steps] gives the proof of False that a prover's arithmetic certificate makes \
from facts of natural numbers, or None where a step does not follow: facts is <|name -> {\"LessEqual\", a, b, proof}, ...|>, with \"Less\" for a proof \
of a < b, \"Equal\" of a == b and \"Unequal\" of a != b, or {\"Holds\", p, proof} and {\"Fails\", p, proof} for a proposition and its negation; steps \
are the certificate's as tstpDerivation reads them, each term a pair {p, n} of natural numbers that stands for p - n, an equation's sides \
{p, n} of natural numbers or {left, right} of another type and a congruence's {left, right}, its equation's sides as printed, each followed by their type, \
and a congruence's then by the proposition its rewritten words read as, or None."
certificateClauseProof::usage = "certificateClauseProof[{l1, l2, ...}, steps] gives a proof of the clause l1 || (l2 || ...), core propositions, \
from a prover's certificate that refutes the negations of its literals h1, h2, ..., or None: a literal that compares or equates natural numbers, \
or negates such a comparison or equation, is a fact of the certificate's arithmetic, and any other a proposition held or failed."
clauseByContradiction::usage = "clauseByContradiction[{l1, l2, ...}, {id1, id2, ...}, refutation] gives a proof of the clause l1 || (l2 || ...) \
from a proof of False whose free variables id1, id2, ... are proofs of the negations of the literals, by double negation."
clauseProposition::usage = "clauseProposition[{l1, l2, ...}] gives the disjunction l1 || (l2 || ...) of core propositions."
alignedProposition::usage = "alignedProposition[proposition, proof, target] gives {aligned, alignedProof}: the proposition with each atom that target \
does not hold replaced by the atom of the same head in target whose arguments of natural numbers have the same normal forms, and a proof of it from \
the proof of the proposition, each argument carried along its ring equation; the proposition and its proof where no atom differs so."
literalFact::usage = "literalFact[literal, proof] gives the fact of ringCertificateContradiction that a proof of the literal, a core proposition, \
gives: {\"Less\", a, b, proof} for a < b of natural numbers, b <= a for not (a < b), {\"Unequal\", a, b, proof} for not (a == b), \
{\"Holds\", p, proof} or {\"Fails\", p, proof} for another proposition or its negation."
integerRingEquationProof::usage = "integerRingEquationProof[left, right] gives a proof of left == right for core terms of the integers of TypeTheoryEnvironment[\"Integers\"] \
with the same normal form, from the integers' laws, or None."
integerRingAvailableQ::usage = "integerRingAvailableQ[environment] gives True if environment declares the integers and the laws their normal forms are built from."
rationalRingEquationProof::usage = "rationalRingEquationProof[left, right] gives a proof of left == right for core terms of the rationals of TypeTheoryEnvironment[\"Rationals\"] \
with the same normal form, from the rationals' laws, or None."
rationalRingAvailableQ::usage = "rationalRingAvailableQ[environment] gives True if environment declares the rationals and the laws their normal forms are built from."
rationalLinearBoundProof::usage = "rationalLinearBoundProof[environment, context, left, right, {{a, b, proof, strict}, ...}] gives a proof of left <= right of rationals from proofs of a <= b, or of a < b where strict is True, that imply it linearly, or None."
rationalLinearContradictionProof::usage = "rationalLinearContradictionProof[environment, context, {{a, b, proof, strict}, ...}] gives a proof of False from proofs of inequalities of rationals a <= b, or a < b where strict is True, that contradict each other linearly, or None."
rationalLinearAvailableQ::usage = "rationalLinearAvailableQ[environment] gives True if environment declares the rationals, their laws and the lemmas linear arithmetic over them uses."
rationalLinearCertificate::usage = "rationalLinearCertificate[environment, context, left, right, {{a, b, proof, strict}, ...}, d, {p1, ...}, c] gives the proof of left <= right of rationals that the multipliers make, with d (right - left) == p1 (b1 - a1) + ... + c, or None where a step does not check or the identity does not hold."
rationalLessEqualTerm::usage = "rationalLessEqualTerm[a, b] gives the core term a <= b of rationals."
typedTransported::usage = "typedTransported[type, a, b, equation, predicate, proof] gives a proof of predicate[b] from a proof of predicate[a] and a proof equation of a == b, for terms of type."
integerCombinationProof::usage = "integerCombinationProof[left, right, {{a, b, proof}, ...}] gives a proof of left == right for core terms of the integers of \
TypeTheoryEnvironment[\"Integers\"] from proofs of equations a == b of integers, by a polynomial combination of them with integer cofactors that Wolfram finds, or None."
rationalCombinationProof::usage = "rationalCombinationProof[left, right, {{a, b, proof}, ...}] gives a proof of left == right for core terms of the rationals of \
TypeTheoryEnvironment[\"Rationals\"] from proofs of equations a == b of rationals, by a polynomial combination of them with integer cofactors that Wolfram finds, or None."
ringEquationInequalities::usage = "ringEquationInequalities[a, b, proof] gives {{a, b, proof1}, {b, a, proof2}}, the inequalities a <= b and b <= a, from a proof of a == b."


(* ::Section:: *)
(*Function Definitions*)


ringEquationProof[left_, right_] := Replace[ringEquation[left, right], equation_List :> Last[equation]]

integerRingEquationProof[left_, right_] := Block[{$ring = $integerRing}, ringEquationProof[left, right]]

rationalRingEquationProof[left_, right_] := Block[{$ring = $rationalRing}, ringEquationProof[left, right]]

rationalRingAvailableQ[environment_] := AllTrue[
	Join[Values[$rationalRing["Laws"]], Values[$rationalRing["Operations"]], $rationalNormalFormConstants],
	Function[name, constantDeclaredQ[environment, name]]
]

integerRingAvailableQ[environment_] := AllTrue[
	Join[Values[$integerRing["Laws"]], Values[$integerRing["Operations"]], $integerNormalFormConstants],
	Function[name, constantDeclaredQ[environment, name]]
]

(* left == right as an equation, or None *)
ringEquation[left_, right_] := With[{leftForm = ringNormalForm[left], rightForm = ringNormalForm[right]},
	If[First[leftForm] === First[rightForm], transitive[Last[leftForm], symmetric[Last[rightForm]]], None]
]


(* ::Subsection:: *)
(*Polynomial combinations*)


ringCombinationProof[left_, right_, hypotheses_List] := Replace[combinationEquation[left, right, hypotheses], equation_List :> Last[equation]]

integerCombinationProof[left_, right_, hypotheses_List] := Block[{$ring = $integerRing},
	Replace[integerCombinationEquation[left, right, hypotheses], equation_List :> Last[equation]]
]

(* the same combination in the rationals, whose ring has the negation the integers' identities need: the cofactors are
   integers there too, as -1 of q c == u v for (-q) c == (-u) v *)
rationalCombinationProof[left_, right_, hypotheses_List] := Block[{$ring = $rationalRing},
	Replace[integerCombinationEquation[left, right, hypotheses], equation_List :> Last[equation]]
]

combinationEquation[left_, right_, hypotheses_List] := Replace[combinationCofactors[left, right, hypotheses], {
	{useful_, cofactors_, variables_, atoms_} :> With[
		{scale = LCM @@ Denominator[Catenate[Function[cofactor, Last /@ CoefficientRules[cofactor, variables]] /@ cofactors]]},
		combination[left, right, scale, MapThread[
			Function[{hypothesis, cofactor}, Prepend[signedParts[scale * cofactor, variables, atoms], hypothesis]],
			{useful, cofactors}
		]]
	],
	None -> None
}]

integerCombinationEquation[left_, right_, hypotheses_List] := Replace[combinationCofactors[left, right, hypotheses], {
	{useful_, cofactors_, variables_, atoms_} /; AllTrue[Catenate[Function[cofactor, Last /@ CoefficientRules[cofactor, variables]] /@ cofactors], IntegerQ] :>
		integerCombination[left, right, useful, Function[cofactor, cofactorTerm[cofactor, variables, atoms]] /@ cofactors],
	_ -> None
}]

(* {hypotheses, cofactors, variables, atoms}: the hypotheses used and their cofactors, as polynomials in the
   variables standing for the atoms, or None where no cofactors are found; a hypothesis whose sides have
   the same normal form says nothing, and is left out *)
combinationCofactors[left_, right_, hypotheses_List] := Module[{forms, atoms, variables, difference, useful, cofactors},
	forms = Function[pair, Function[term, First @ ringNormalForm[term]] /@ pair] /@ Prepend[Function[hypothesis, Most[hypothesis]] /@ hypotheses, {left, right}];
	atoms = DeleteDuplicates @ Catenate[Function[monomial, First /@ Last[monomial]] /@ Catenate[Catenate[forms]]];
	variables = Table[Subscript[\[FormalX], k], {k, Length[atoms]}];
	difference = Function[pair, Expand[Subtract @@ (Function[polynomial, wolframPolynomial[polynomial, AssociationThread[atoms, variables]]] /@ pair)]];
	useful = Select[Transpose[{hypotheses, difference /@ Rest[forms]}], Function[pair, Last[pair] =!= 0]];
	cofactors = foundCofactors[difference[First[forms]], Last /@ useful, variables];
	If[cofactors === None, None, {First /@ useful, cofactors, variables, atoms}]
]

(* the cofactors c with target = c . divisors, from PolynomialReduce, or else from linear algebra for
   cofactors of degree 0, 1, ... up to the target's, at least 2; None if there are none *)
foundCofactors[target_, divisors_List, variables_List] := With[{reduced = Quiet @ PolynomialReduce[target, divisors, variables]},
	If[ Expand[Last[reduced]] === 0,
		First[reduced],
		linearCofactors[target, divisors, variables, 0, Max[2, Total /@ Keys[CoefficientRules[target, variables]]]]
	]
]

(* The search stops where the system would have more than $largestCofactorUnknowns unknowns: a goal among a dozen
   hypotheses has a dozen atoms, and the monomials of degree 3 in 15 of them are 816 for each hypothesis. The monomials
   are made degree by degree, C(n + d, d) of them; the tuples of exponents filtered by their total were (d + 1)^n, and
   4^15 of them filled memory in a fraction of a second (2026-11-30). *)
linearCofactors[_, _, _, degree_Integer, limit_] /; degree > limit := None
linearCofactors[_, {}, _, _, _] := None
linearCofactors[target_, divisors_List, variables_List, degree_Integer, limit_] := Module[{monomials, unknowns, cofactors, solution},
	monomials = monomialsUpTo[variables, degree];
	If[ Length[divisors] * Length[monomials] > $largestCofactorUnknowns,
		None,
		unknowns = Table[\[FormalU][i, j], {i, Length[divisors]}, {j, Length[monomials]}];
		cofactors = unknowns . monomials;
		solution = Quiet @ Solve[Thread[coefficientsIn[Expand[target - cofactors . divisors], variables] == 0], Flatten[unknowns]];
		If[ MatchQ[solution, {{___Rule}, ___}],
			Expand[cofactors /. First[solution] /. \[FormalU][___] -> 0],
			linearCofactors[target, divisors, variables, degree + 1, limit]
		]
	]
]

$largestCofactorUnknowns = 2000

(* the monomials in the variables of total degree at most the degree, 1 among them *)
monomialsUpTo[variables_List, degree_Integer] := Fold[
	Function[{monomials, unused}, Union[monomials, Flatten[Outer[Times, monomials, variables]]]],
	{1},
	Range[degree]
]

(* the coefficients of a polynomial in the variables, unknowns kept in them; with no variables the polynomial is its
   own coefficient, where CoefficientRules would take every symbol in it, the unknowns too, for a variable *)
coefficientsIn[polynomial_, variables_List] := Last /@ coefficientRulesIn[polynomial, variables]

coefficientRulesIn[polynomial_, {}] := {{} -> polynomial}
coefficientRulesIn[polynomial_, variables_List] := CoefficientRules[polynomial, variables]

(* the polynomial as a Wolfram expression in the variables standing for its atoms *)
wolframPolynomial[polynomial_List, variableOf_Association] := Total[Function[monomial,
	First[monomial] * Times @@ (Function[factor, variableOf[First[factor]]^Last[factor]] /@ Last[monomial])
] /@ polynomial]

(* {p, q}: the cofactor's terms of positive coefficient, and its terms of negative coefficient negated,
   as polynomials in the atoms *)
signedParts[cofactor_, variables_List, atoms_List] := With[{rules = CoefficientRules[Expand[cofactor], variables]},
	Function[sign,
		Function[rule, {sign * Last[rule], Select[Transpose[{atoms, First[rule]}], Function[factor, Last[factor] > 0]]}] /@
			Select[rules, Function[rule, sign * Last[rule] > 0]]
	] /@ {1, -1}
]

(* each hypothesis a == b with its parts p and q gives p a == p b and q b == q a; their sums are X' == X *)
combination[left_, right_, scale_Integer, parts_List] := With[
	{
		summands = Catenate @ Replace[parts, {hypothesis_, p_, q_} :> Join[
			If[p === {}, {}, {congruent[Function[hole, times[polynomialTerm[p], hole]], hypothesis]}],
			If[q === {}, {}, {congruent[Function[hole, times[polynomialTerm[q], hole]], symmetric[hypothesis]]}]
		], {1}]
	},
	Replace[
		If[ summands === {},
			ringEquation[scaled[left, scale], scaled[right, scale]],
			cancelled[scaled[left, scale], scaled[right, scale], Fold[Function[{accumulated, summand}, congruentBoth[plus, summand, accumulated]], Last[summands], Reverse[Most[summands]]]]
		],
		{
			None -> None,
			equation_ /; scale == 1 :> equation,
			{_, _, proof_} :> law["multiplicationCancellation", {literal[scale - 1], left, right, proof}, left, right]
		}
	]
]

scaled[term_, 1] := term
scaled[term_, scale_Integer] := times[literal[scale], term]

(* l == r + c1 (a1 - b1) + ... and r + c1 (b1 - b1) + ... == r, both identities of the integers, and in
   between each hypothesis ai == bi in its place in turn *)
integerCombination[left_, right_, {}, {}] := ringEquation[left, right]
integerCombination[left_, right_, hypotheses_List, cofactors_List] := With[
	{
		firsts = Replace[hypotheses, {first_, _, _} :> first, {1}],
		seconds = Replace[hypotheses, {_, second_, _} :> second, {1}]
	},
	Replace[{ringEquation[left, combinationTerm[right, cofactors, seconds, firsts]], ringEquation[combinationTerm[right, cofactors, seconds, seconds], right]}, {
		{opening_List, closing_List} :> chain[
			opening,
			Sequence @@ MapIndexed[
				Function[{hypothesis, position}, With[{k = First[position]},
					congruent[Function[hole, combinationTerm[right, cofactors, seconds, Join[Take[seconds, k - 1], {hole}, Drop[firsts, k]]]], hypothesis]
				]],
				hypotheses
			],
			closing
		],
		_ -> None
	}]
]

(* r + c1 (x1 - b1) + ..., the differences written as sums with the negation *)
combinationTerm[right_, cofactors_List, seconds_List, holes_List] := plus[right, Fold[
	Function[{accumulated, summand}, plus[summand, accumulated]],
	Reverse[MapThread[Function[{cofactor, second, hole}, times[cofactor, plus[hole, ringNegation[second]]]], {cofactors, seconds, holes}]]
]]

(* the negation of the ring: the rationals' in theirs, the integers' otherwise *)
ringNegation[term_] := If[$ring === $rationalRing, rationalNegation[term], negation[term]]

(* a polynomial of Wolfram's in the variables, with integer coefficients, as a term of the atoms *)
cofactorTerm[cofactor_, variables_List, atoms_List] := polynomialTerm[
	Function[rule, {Last[rule], Select[Transpose[{atoms, First[rule]}], Function[factor, Last[factor] > 0]]}] /@ CoefficientRules[Expand[cofactor], variables]
]

(* left == right from left + X == right + X', by the normal forms, and difference, a proof of X' == X *)
cancelled[left_, right_, difference : {primed_, unprimed_, _}] := Replace[ringEquation[plus[left, unprimed], plus[right, primed]], {
	None -> None,
	identity_ :> chain[
		symmetric[additionSubtractionCancellation[left, unprimed]],
		congruent[Function[hole, subtract[hole, unprimed]], transitive[identity, congruent[Function[hole, plus[right, hole]], difference]]],
		additionSubtractionCancellation[right, unprimed]
	]
}]


(* ::Subsection:: *)
(*Linear arithmetic*)


ringLinearProof[left_, right_, inequalities_List] := With[{id = freshFreeVariable[]},
	Replace[ringContradictionProof[Prepend[inequalities, {plus[right, literal[1]], left, freeVariable[id]}]], {
		None -> None,
		contradiction_ :> makeApplication[constantReference[recursorName[HoldComplete[Or]], {}], {
			lessEqual[left, right],
			less[right, left],
			Construct[lambdaAbstraction, HoldComplete["t"], or[lessEqual[left, right], less[right, left]], lessEqual[left, right], "Explicit"],
			Construct[lambdaAbstraction, HoldComplete["h"], lessEqual[left, right], boundVariable[0], "Explicit"],
			Construct[
				lambdaAbstraction,
				HoldComplete["g"],
				less[right, left],
				makeApplication[constantReference[HoldComplete["falseElimination"], {}], {lessEqual[left, right], abstractFreeVariable[contradiction, id]}],
				"Explicit"
			],
			makeApplication[constantReference[HoldComplete["lessEqualTotality"], {}], {left, right}]
		}]
	}]
]

(* every natural number is at least 0, so each monomial m of the inequalities adds 0 <= m *)
ringContradictionProof[given_List] := Module[{inequalities, variables, differences, multipliers},
	inequalities = Join[given, nonnegativity[Function[inequality, Function[term, First @ ringNormalForm[term]] /@ Most[inequality]] /@ given]];
	{variables, differences} = naturalDifferences[inequalities];
	multipliers = contradictionMultipliers[differences, variables];
	If[multipliers === None, None, contradiction[inequalities, multipliers, Expand[multipliers . differences]]]
]

(* {variables, {a1 - b1, ...}}: the inequalities' sides as Wolfram polynomials of their atoms *)
naturalDifferences[inequalities_List] := Module[{forms, atoms, variables},
	forms = Function[inequality, Function[term, First @ ringNormalForm[term]] /@ Most[inequality]] /@ inequalities;
	atoms = DeleteDuplicates @ Catenate[Function[monomial, First /@ Last[monomial]] /@ Catenate[Catenate[forms]]];
	variables = Table[Subscript[\[FormalX], k], {k, Length[atoms]}];
	{variables, Function[pair, Expand[Subtract @@ (Function[polynomial, wolframPolynomial[polynomial, AssociationThread[atoms, variables]]] /@ pair)]] /@ forms}
]

(* given multipliers, as a prover's certificate gives them: the combination must be a positive constant, and the
   kernel checks the proof built from it *)
ringContradictionCertificate[inequalities_List, multipliers_List] /;
	Length[multipliers] === Length[inequalities] && AllTrue[multipliers, Function[multiplier, IntegerQ[multiplier] && multiplier >= 0]] :=
	With[{constant = Expand[multipliers . Last[naturalDifferences[inequalities]]]},
		If[IntegerQ[constant] && constant >= 1, contradiction[inequalities, multipliers, constant], None]
	]
ringContradictionCertificate[_, _] := None

nonnegativity[forms_List] := Function[factors, With[{term = productTerm[factors]},
	{literal[0], term, makeApplication[constantReference[HoldComplete["lessEqualZero"], {}], {term}]}
]] /@ DeleteCases[DeleteDuplicates[Last /@ Catenate[Catenate[forms]]], {}]

(* Natural numbers y with y . differences a positive constant, the smallest in total, or None. The certificate scales
   each inequality by its multiplier, and the kernel unfolds a product of a literal with an atom it cannot reduce, as
   Length[l], one unit of the literal at a time: FindInstance's first instance, which depends on how the constraints are
   written and on the kernel, was about three times a literal bound in the hypotheses, 3 2^63 for the machine's, where 1
   does. The smallest are found by Minimize over the integers; where it gives none in time, FindInstance's instance is
   taken. Divided by their GCD, which divides the constant too, the multipliers are the same for instances that are
   multiples of each other, and the proof term with them. *)
contradictionMultipliers[differences_List, variables_List] := With[{multipliers = Table[\[FormalY][i], {i, Length[differences]}]},
	{rules = coefficientRulesIn[Expand[multipliers . differences], variables]},
	{constraints = And @@ Join[
		Thread[(Last /@ Select[rules, Function[rule, Total[First[rule]] > 0]]) == 0],
		{Total[Last /@ Select[rules, Function[rule, Total[First[rule]] == 0]]] >= 1},
		Thread[multipliers >= 0]
	]},
	Replace[
		Replace[
			TimeConstrained[Quiet @ Minimize[{Total[multipliers], constraints}, multipliers, Integers], 10, $Aborted],
			{
				{_Integer, solution : {__Rule}} :> {solution},
				_ :> TimeConstrained[Quiet @ FindInstance[constraints, multipliers, Integers], 10, $Aborted]
			}
		],
		{
			{solution_List, ___} :> With[{found = ReplaceAll[multipliers, solution]}, found / (GCD @@ found)],
			_ :> None
		}
	]
]

(* the inequalities multiplied and added give A <= B, and B + c == A *)
contradiction[inequalities_List, multipliers_List, constant_Integer] := With[
	{scaled = DeleteCases[MapThread[scaledInequality, {inequalities, multipliers}], None]},
	{sum = Fold[Function[{accumulated, inequality}, addedInequalities[inequality, accumulated]], Last[scaled], Reverse[Most[scaled]]]},
	Replace[sum, {small_, large_, proof_} :> Replace[ringEquation[plus[large, literal[constant]], small], {
		None -> None,
		identity_ :> irreflexivityContradiction[
			large,
			constant,
			transported[small, plus[large, literal[constant]], Last[symmetric[identity]], Function[side, lessEqual[side, large]], proof]
		]
	}]]
]

scaledInequality[_, 0] := None
scaledInequality[inequality_List, 1] := inequality
scaledInequality[{a_, b_, proof_}, multiplier_Integer] :=
	{times[a, literal[multiplier]], times[b, literal[multiplier]], makeApplication[constantReference[HoldComplete["multiplicationMonotonicity"], {}], {a, b, literal[multiplier], proof}]}

addedInequalities[{a_, b_, proof_}, {c_, d_, otherProof_}] :=
	{plus[a, c], plus[b, d], makeApplication[constantReference[HoldComplete["additionMonotonicity"], {}], {a, b, c, d, proof, otherProof}]}

(* False from a proof of B + c <= B, c >= 1: it is (B + (c - 1)) + 1 <= B + (c - 1) after B <= B + (c - 1) *)
irreflexivityContradiction[large_, constant_Integer, proof_] := Construct[
	application,
	makeApplication[constantReference[HoldComplete["lessIrreflexivity"], {}], {plus[large, literal[constant - 1]]}],
	makeApplication[constantReference[HoldComplete["lessEqualTransitivity"], {}], {
		plus[large, literal[constant]],
		large,
		plus[large, literal[constant - 1]],
		proof,
		makeApplication[constantReference[HoldComplete["lessEqualAddition"], {}], {large, literal[constant - 1]}]
	}]
]

(* a <= b and b <= a, each from a <= a carried along a == b *)
ringEquationInequalities[a_, b_, proof_] := {
	{a, b, carriedReflexivity[a, b, proof, Function[side, lessEqual[a, side]]]},
	{b, a, carriedReflexivity[a, b, proof, Function[side, lessEqual[side, a]]]}
}

(* predicate[b] from predicate[a], which is a <= a *)
carriedReflexivity[a_, b_, proof_, predicate_] := transported[a, b, proof, predicate, application[constantReference[HoldComplete["lessEqualReflexivity"], {}], a]]

(* predicate[b] from a proof of predicate[a], for natural numbers a and b and a proof of a == b. The recursor of
   equations takes its motive, the function of y and a proof of a == y that gives predicate[y], as an argument, which
   the proof term shows: the term read back elaborates again. The theorem "equalitySubstitution" takes the predicate as
   an implicit argument, which a term read back leaves out and which no elaboration finds from predicate[b], a term
   with no trace of the function. *)
transported[a_, b_, equation_, predicate_, proof_] := makeApplication[constantReference[recursorName[HoldComplete[Equal]], {0, 1}], {
	$naturals,
	a,
	Construct[
		lambdaAbstraction,
		HoldComplete["y"],
		$naturals,
		Construct[
			lambdaAbstraction,
			HoldComplete["e"],
			makeApplication[constantReference[HoldComplete[Equal], {1}], {$naturals, a, boundVariable[0]}],
			predicate[boundVariable[1]],
			"Explicit"
		],
		"Explicit"
	],
	proof,
	b,
	equation
}]


(* ::Subsection:: *)
(*Certificates*)


(* a prover's certificate, its steps each a fact from earlier ones and its last step the contradiction; a step that does
   not follow, or that the facts cannot state, gives None *)
ringCertificateContradiction[facts_Association, steps : {__List}] := With[
	{derived = Fold[certificateStep, Map[certificateFact, facts], Most[steps]]},
	If[AssociationQ[derived], certificateConclusion[derived, Last[steps]], None]
]
ringCertificateContradiction[_, _] := None

(* a fact {kind, a, b, proof}: "LessEqual" a proof of a <= b, which states p >= 0 for p = b - a; "Less" a proof of a <= b,
   which states p > 0 for p = b - a + 1, so that a < b, which is a + 1 <= b, states b - a > 0; "Equal" a proof of a == b,
   which states p = 0 for p = a - b; "Unequal" a proof of a != b; "Holds" and "Fails" a proof of the proposition a and of
   its negation, with b None *)
certificateFact[{"Less", a_, b_, proof_}] := {"Less", plus[a, literal[1]], b, proof}
certificateFact[fact : {"LessEqual" | "Equal" | "Unequal", _, _, _}] := fact
certificateFact[{kind : "Holds" | "Fails", proposition_, proof_}] := {kind, proposition, None, proof}
certificateFact[_] := None

certificateStep[None, _] := None
certificateStep[derived_Association, step_List] := Replace[stepFact[derived, step], {
	{name_String, fact_List} :> Append[derived, name -> fact],
	_ -> None
}]

(* a cut with divisor 1 is its combination with a fact > 0 taken as p - 1 >= 0 once *)
stepFact[derived_, {"Cut", name_String, items_List, 1}] := Replace[combinationInequalities[derived, items, "Cut"], {
	{inequalities_List, multipliers_List} :> Replace[summedInequality[inequalities, multipliers], {
		{a_, b_, proof_} :> {name, {"LessEqual", a, b, proof}},
		_ -> None
	}],
	_ -> None
}]
stepFact[derived_, {"Product", name_String, first_, second_}] := Replace[
	productFact[certificateFactor[derived, first], certificateFactor[derived, second]],
	fact_List :> {name, fact}
]
stepFact[_, {"Square", name_String, {positive_, negative_}}] := {name, squareFact[positive, negative]}
stepFact[derived_, {"Antisymmetry", name_String, first_String, second_String}] := Replace[
	antisymmetryFact[Lookup[derived, first, None], Lookup[derived, second, None]],
	fact_List :> {name, fact}
]
(* an equation of natural numbers, its sides the positive and negative terms of the prover's left - right, from the
   combination of its items, equations, that PolynomialReduce finds; of another type, the equation its one item states,
   either way round *)
stepFact[derived_, {"Equation", name_String, items_List, {left_, right_}, type_}] /; type === $naturals := Replace[
	certificateEquations[derived, items],
	equations_List :> Replace[ringCombinationProof[left, right, equations], proof : Except[None] :> {name, {"Equal", left, right, proof}}]
]
stepFact[derived_, {"Equation", name_String, {{item_String, _Integer}}, {left_, right_}, type_}] := Replace[
	orientedEquation[Lookup[derived, item, None], left, right, type],
	proof : Except[None] :> {name, {"Holds", typedEquality[type, left, right], None, proof}}
]
(* the item with each occurrence of left replaced by right, left and right the sides of the equation as the prover
   printed them, and its atoms then those of target, the item's words rewritten and read, where they differ by the laws
   of the ring in their arguments *)
stepFact[derived_, {"Congruence", name_String, equation_String, item_String, {left_, right_}, type_, target_}] := Replace[
	{printedEquation[Lookup[derived, equation, None], left, right, type], Lookup[derived, item, None]},
	{
		{proof : Except[None], fact_List} :> Replace[
			rewrittenFact[fact, left, right, type, proof],
			{rewritten_List :> {name, canonicalFact[rewritten, target]}, _ -> None}
		],
		_ -> None
	}
]
stepFact[___] := None

(* {{a, b, proof}, ...} for items that are all equations of natural numbers, else None *)
certificateEquations[derived_, items_List] := Replace[Lookup[derived, First /@ items, None], {
	facts : {{"Equal", _, _, _} ...} :> Replace[facts, {"Equal", a_, b_, proof_} :> {a, b, proof}, {1}],
	_ -> None
}]

(* a proof of left == right of the type from a fact that states it either way round, or None *)
orientedEquation[{"Holds", proposition_, None, proof_}, left_, right_, type_] := Which[
	proposition === typedEquality[type, left, right], proof,
	proposition === typedEquality[type, right, left], makeApplication[constantReference[HoldComplete["equalitySymmetry"], {1}], {type, right, left, proof}],
	True, None
]
orientedEquation[___] := None

typedEquality[type_, a_, b_] := makeApplication[constantReference[HoldComplete[Equal], {1}], {type, a, b}]

(* a proof of left == right, the sides of an equation as the prover printed them, from the fact the certificate has for
   it: of natural numbers an equation whose sides may differ from the printed ones by the laws of the ring *)
printedEquation[{"Equal", a_, b_, proof_}, left_, right_, type_] /; type === $naturals := naturalEquationProof[left, right, {{a, b, proof}}]
printedEquation[fact : {"Holds", __}, left_, right_, type_] := orientedEquation[fact, left, right, type]
printedEquation[___] := None

(* left == right of natural numbers from equations, by their combination; a side Subtract[p, n], the reading of a term
   with negative terms, from the combination that gives the other side plus n == p *)
naturalEquationProof[left_, right_, equations_List] := Which[
	subtractionQ[left] && subtractionQ[right], None,
	subtractionQ[right], cancelledSubtraction[left, right, equations],
	subtractionQ[left], Replace[cancelledSubtraction[right, left, equations], proof : Except[None] :> Last[symmetric[{right, left, proof}]]],
	True, ringCombinationProof[left, right, equations]
]

subtractionQ[term_] := MatchQ[term, application[application[constantReference[HoldComplete[Subtract], _], _], _]]

(* term == Subtract[p, n] from term + n == p: Subtract[term + n, n] is term *)
cancelledSubtraction[term_, application[application[constantReference[HoldComplete[Subtract], _], p_], n_], equations_List] := Replace[
	ringCombinationProof[plus[term, n], p, equations],
	{
		None -> None,
		sum_ :> Last[chain[symmetric[additionSubtractionCancellation[term, n]], congruent[Function[hole, subtract[hole, n]], {plus[term, n], p, sum}]]]
	}
]

(* the fact with left replaced by right in its sides, its proof carried along left == right; a fact keeps its kind,
   and the predicate of the transport is what the fact states with left in place of the hole *)
rewrittenFact[{kind_String, a_, b_, proof_}, left_, right_, type_, equation_] := With[{proposition = factProposition[kind, a, b]},
	If[ proposition === None,
		None,
		{
			kind,
			ReplaceAll[a, left -> right],
			ReplaceAll[b, left -> right],
			typedTransported[type, left, right, equation, Function[side, ReplaceAll[proposition, left -> side]], proof]
		}
	]
]
rewrittenFact[___] := None

(* what the proof of a fact proves: a < b is a + 1 <= b, which the fact's a already holds *)
factProposition["LessEqual" | "Less", a_, b_] := lessEqual[a, b]
factProposition["Equal", a_, b_] := typedEquality[$naturals, a, b]
factProposition["Unequal", a_, b_] := negated[typedEquality[$naturals, a, b]]
factProposition["Holds", proposition_, None] := proposition
factProposition["Fails", proposition_, None] := negated[proposition]
factProposition[___] := None

(* the sides of a fact of the kind that proves the proposition *)
factSides["LessEqual" | "Less", application[application[constantReference[HoldComplete[LessEqual], _], a_], b_]] := {a, b}
factSides["Equal", application[application[application[constantReference[HoldComplete[Equal], _], _], a_], b_]] := {a, b}
factSides["Unequal", application[constantReference[HoldComplete[Not], _], application[application[application[constantReference[HoldComplete[Equal], _], _], a_], b_]]] := {a, b}
factSides["Holds", proposition_] := {proposition, None}
factSides["Fails", application[constantReference[HoldComplete[Not], _], proposition_]] := {proposition, None}
factSides[___] := None

(* The prover rewrites the words of a literal and reads the arguments of its atoms in the ring's normal form: a congruence
   of mod(x, n) = 0 in mod(mod(x, n) + y, n) gives mod(y, n), where the core term rewritten is mod(0 + y, n). The fact
   is carried, one argument of an atom at a time, to the atoms of the target, the literal the rewritten words read as;
   an atom of no counterpart there stays, and so do the fact's sides, whose arithmetic is all a later step uses. *)
canonicalFact[fact_, None] := fact
canonicalFact[{kind_String, a_, b_, proof_}, target_] := Replace[
	alignedProposition[factProposition[kind, a, b], proof, target],
	{canonical_, canonicalProof_} :> Replace[factSides[kind, canonical], {{x_, y_} :> {kind, x, y, canonicalProof}, _ -> {kind, a, b, proof}}]
]

alignedProposition[proposition_, proof_, target_] := Fold[
	Function[{state, pair}, Replace[pair, {position_List, q_, t_, equation_} :> With[{current = First[state]},
		{ReplacePart[current, position -> t], typedTransported[$naturals, q, t, equation, Function[side, ReplacePart[current, position -> side]], Last[state]]}
	]]],
	{proposition, proof},
	canonicalPairs[proposition, {}, Cases[target, application[_, _], {0, Infinity}]]
]

(* {position, q, t, proof} for each argument q of an atom of term not among the atoms whose counterpart t, in the atom of
   one head among them, has q's normal form; a sum, product, power, comparison or connective is gone through *)
canonicalPairs[term_, position_List, atoms_List] := Which[
	MemberQ[atoms, term] || ! MatchQ[term, application[_, _]],
		{},
	MatchQ[spineHead[term], constantReference[HoldComplete[Plus | Times | Power | Not | LessEqual | Less | Equal | Or | And | "successor"], _]],
		Replace[term, application[function_, argument_] :> Join[canonicalPairs[function, Append[position, 1], atoms], canonicalPairs[argument, Append[position, 2], atoms]]],
	True,
		FirstCase[
			Select[atoms, Function[atom, spineHead[atom] === spineHead[term]]],
			atom_ :> With[{pairs = differingTerms[term, atom, position]}, pairs /; pairs =!= None],
			{}
		]
]

spineHead[application[function_, _]] := spineHead[function]
spineHead[head_] := head

(* {position, q, t, proof} for the largest subterms where q and t differ, each two terms of natural numbers of one normal
   form, or None *)
differingTerms[q_, t_, position_List] := Which[
	q === t,
		{},
	True,
		Replace[ringEquation[q, t], {
			{_, _, proof_} :> {{position, q, t, proof}},
			None :> Replace[{q, t}, {
				{application[f_, a_], application[g_, b_]} :> With[
					{parts = {differingTerms[f, g, Append[position, 1]], differingTerms[a, b, Append[position, 2]]}},
					If[MemberQ[parts, None], None, Catenate[parts]]
				],
				_ -> None
			}]
		}]
]

(* a term of the certificate is a pair {p, n} of natural numbers, standing for p - n *)
certificateFactor[derived_, name_String] := Lookup[derived, name, None]
certificateFactor[_, {"Term", {positive_, negative_}}] := {"Term", positive, negative}
certificateFactor[___] := None

(* {x, y} with y - x the polynomial the fact or term states *)
polynomialSides[{"LessEqual", a_, b_, _}] := {a, b}
polynomialSides[{"Less", a_, b_, _}] := {a, plus[b, literal[1]]}
polynomialSides[{"Equal", a_, b_, _}] := {b, a}
polynomialSides[{"Term", positive_, negative_}] := {negative, positive}

(* the inequality whose difference is p, for p >= 0, p > 0 or p = 0; its difference -p, for p = 0; and p - 1, for p > 0 *)
atLeastZero[{"LessEqual", a_, b_, proof_}] := {a, b, proof}
atLeastZero[{"Less", a_, b_, proof_}] := {
	a,
	plus[b, literal[1]],
	makeApplication[constantReference[HoldComplete["lessEqualTransitivity"], {}], {
		a,
		b,
		plus[b, literal[1]],
		proof,
		makeApplication[constantReference[HoldComplete["lessEqualAddition"], {}], {b, literal[1]}]
	}]
}
atLeastZero[{"Equal", a_, b_, proof_}] := Last[ringEquationInequalities[a, b, proof]]
atLeastZero[_] := None

atMostZero[{"Equal", a_, b_, proof_}] := First[ringEquationInequalities[a, b, proof]]
atMostZero[_] := None

atLeastOne[{"Less", a_, b_, proof_}] := {a, b, proof}
atLeastOne[_] := None

(* {inequalities, multipliers}, natural multipliers whose sum of the inequalities' differences is the combination's
   m1 p1 + ...: an equation is a <= b or b <= a by its multiplier's sign, and a fact > 0 is p - 1 >= 0 in a sum, where the
   slack only helps, and once in a cut, which states the combination minus 1 *)
combinationInequalities[derived_Association, items_List, mode : "Sum" | "Cut"] := With[
	{
		unit = If[ mode === "Cut",
			FirstPosition[items, {name_, multiplier_Integer} /; multiplier > 0 && MatchQ[Lookup[derived, name, None], {"Less", ___}], {None}, {1}, Heads -> False],
			{None}
		]
	},
	If[ mode === "Cut" && unit === {None},
		None,
		With[
			{
				pairs = Catenate[MapIndexed[
					Function[{item, position}, combinationPairs[
						Lookup[derived, First[item], None],
						Last[item],
						Which[position === unit, "Unit", mode === "Sum", "Slack", True, "Plain"]
					]],
					items
				]]
			},
			If[MemberQ[pairs, {None, _}], None, Transpose[pairs]]
		]
	]
]

combinationPairs[_, 0, _] := {}
combinationPairs[fact : {"Less", ___}, multiplier_Integer, "Unit"] /; multiplier > 0 := {{atLeastOne[fact], 1}, {atLeastZero[fact], multiplier - 1}}
combinationPairs[fact : {"Less", ___}, multiplier_Integer, "Slack"] /; multiplier > 0 := {{atLeastOne[fact], multiplier}}
combinationPairs[fact : {"LessEqual" | "Less" | "Equal", ___}, multiplier_Integer, _] /; multiplier > 0 := {{atLeastZero[fact], multiplier}}
combinationPairs[fact : {"Equal", ___}, multiplier_Integer, _] /; multiplier < 0 := {{atMostZero[fact], - multiplier}}
combinationPairs[___] := {{None, 0}}

(* the sum of the inequalities, each times its natural multiplier, or None where every multiplier is 0 *)
summedInequality[inequalities_List, multipliers_List] := Replace[DeleteCases[MapThread[scaledInequality, {inequalities, multipliers}], None], {
	{} -> None,
	scaled_ :> Fold[Function[{accumulated, inequality}, addedInequalities[inequality, accumulated]], Last[scaled], Reverse[Most[scaled]]]
}]

(* the product of two facts: with an equation an equation, of two facts > 0 one > 0, of two inequalities one >= 0; a term
   times an inequality has no sign the prover knows *)
productFact[{"Equal", a_, b_, proof_}, other : {"LessEqual" | "Less" | "Equal" | "Term", ___}] := equationProduct[{a, b, proof}, polynomialSides[other]]
productFact[other : {"LessEqual" | "Less" | "Term", ___}, equation : {"Equal", ___}] := productFact[equation, other]
productFact[first : {"Less", ___}, second : {"Less", ___}] := With[{firstSlack = atLeastOne[first], secondSlack = atLeastOne[second]},
	Replace[inequalityProduct[firstSlack, secondSlack], product_List :> Prepend[addedInequalities[addedInequalities[product, firstSlack], secondSlack], "Less"]]
]
productFact[first : {"LessEqual" | "Less", ___}, second : {"LessEqual" | "Less", ___}] :=
	Replace[inequalityProduct[atLeastZero[first], atLeastZero[second]], product_List :> Prepend[product, "LessEqual"]]
productFact[___] := None

(* a y + b x == a x + b y, (a - b) (y - x) = 0, from a == b carried into the two sums *)
equationProduct[equation : {a_, b_, _}, {x_, y_}] := Replace[ringEquation[plus[times[b, y], times[b, x]], plus[times[b, x], times[b, y]]], {
	middle_List :> Prepend[
		chain[
			congruent[Function[hole, plus[times[hole, y], times[b, x]]], equation],
			middle,
			symmetric[congruent[Function[hole, plus[times[hole, x], times[b, y]]], equation]]
		],
		"Equal"
	],
	_ -> None
}]

(* a1 b2 + b1 a2 <= a1 a2 + b1 b2, (b1 - a1) (b2 - a2) >= 0, from a1 <= b1 and a2 <= b2: by induction on the proof of
   a2 <= b2, a1 j + b1 a2 <= a1 a2 + b1 j for each j from a2 up, its step the sum with a1 <= b1 *)
inequalityProduct[{a1_, b1_, firstProof_}, {a2_, b2_, secondProof_}] := Module[{index, order, hypothesis, sides, context, step},
	{index, order, hypothesis} = Table[freshFreeVariable[], 3];
	sides = Function[j, {plus[times[a1, j], times[b1, a2]], plus[times[a1, a2], times[b1, j]]}];
	context = <|
		index -> <|"Name" -> HoldComplete["j"], "Type" -> $naturals, "Binder" -> "Explicit"|>,
		order -> <|"Name" -> HoldComplete["t"], "Type" -> lessEqual[a2, freeVariable[index]], "Binder" -> "Explicit"|>,
		hypothesis -> <|"Name" -> HoldComplete["ih"], "Type" -> lessEqual @@ sides[freeVariable[index]], "Binder" -> "Explicit"|>
	|>;
	step = rewrittenInequality[
		addedInequalities[Append[sides[freeVariable[index]], freeVariable[hypothesis]], {a1, b1, firstProof}],
		Sequence @@ sides[Construct[application, constantReference[HoldComplete["successor"], {}], freeVariable[index]]]
	];
	If[ step === None,
		None,
		Append[sides[b2], makeApplication[constantReference[recursorName[HoldComplete[LessEqual]], {}], {
			a2,
			makeLambda[context, {index, order}, lessEqual @@ sides[freeVariable[index]]],
			Construct[application, constantReference[HoldComplete["lessEqualReflexivity"], {}], First[sides[a2]]],
			makeLambda[context, {index, order, hypothesis}, Last[step]],
			b2,
			secondProof
		}]]
	]
]
inequalityProduct[___] := None

(* left <= right from a <= b, where left and a, and right and b, have one normal form *)
rewrittenInequality[{a_, b_, proof_}, left_, right_] := Replace[{ringEquation[a, left], ringEquation[b, right]}, {
	{{_, _, first_}, {_, _, second_}} :> {
		left,
		right,
		transported[b, right, second, Function[side, lessEqual[left, side]], transported[a, left, first, Function[side, lessEqual[side, b]], proof]]
	},
	_ -> None
}]
rewrittenInequality[___] := None

(* (p - n)^2 >= 0: p p >= 0 where n is 0, and otherwise n p + p n <= n n + p p, the square of n <= p or of p <= n, which
   "lessEqualTotality" decides *)
squareFact[positive_, negative_] /; negative === literal[0] :=
	{"LessEqual", literal[0], times[positive, positive], makeApplication[constantReference[HoldComplete["lessEqualZero"], {}], {times[positive, positive]}]}
squareFact[positive_, negative_] := With[{above = freshFreeVariable[], below = freshFreeVariable[]},
	With[
		{
			sides = {plus[times[negative, positive], times[positive, negative]], plus[times[negative, negative], times[positive, positive]]},
			order = makeApplication[constantReference[HoldComplete["lessEqualTransitivity"], {}], {
				positive,
				plus[positive, literal[1]],
				negative,
				makeApplication[constantReference[HoldComplete["lessEqualAddition"], {}], {positive, literal[1]}],
				freeVariable[below]
			}]
		},
		Replace[
			{
				inequalityProduct[{negative, positive, freeVariable[above]}, {negative, positive, freeVariable[above]}],
				rewrittenInequality[inequalityProduct[{positive, negative, order}, {positive, negative, order}], Sequence @@ sides]
			},
			{
				{{_, _, abovePart_}, {_, _, belowPart_}} :> Join[{"LessEqual"}, sides, {totalityCases[negative, positive, lessEqual @@ sides, {above, abovePart}, {below, belowPart}]}],
				_ -> None
			}
		]
	]
]

(* p = 0 from p >= 0 and -p >= 0: b == a for the first's a <= b, with b <= a refuted linearly by the second *)
antisymmetryFact[first_List, second_List] := Replace[{atLeastZero[first], atLeastZero[second]}, {
	{{a_, b_, proof_}, other_List} :> Replace[inequalityByCertificate[b, a, {other}, {1}], {
		reverse_ /; reverse =!= None :> {"Equal", b, a, makeApplication[constantReference[HoldComplete["lessEqualAntisymmetry"], {}], {b, a, reverse, proof}]}
	}],
	_ -> None
}]
antisymmetryFact[___] := None

(* goal from a <= b or b < a: the proofs of goal from each, which hold free variables for them *)
totalityCases[a_, b_, goal_, {first_Integer, lessEqualCase_}, {second_Integer, lessCase_}] := makeApplication[constantReference[recursorName[HoldComplete[Or]], {}], {
	lessEqual[a, b],
	less[b, a],
	Construct[lambdaAbstraction, HoldComplete["t"], or[lessEqual[a, b], less[b, a]], goal, "Explicit"],
	Construct[lambdaAbstraction, HoldComplete["h"], lessEqual[a, b], abstractFreeVariable[lessEqualCase, first], "Explicit"],
	Construct[lambdaAbstraction, HoldComplete["g"], less[b, a], abstractFreeVariable[lessCase, second], "Explicit"],
	makeApplication[constantReference[HoldComplete["lessEqualTotality"], {}], {a, b}]
}]

(* left <= right from inequalities whose natural multipliers, with 1 for right + 1 <= left, make a contradiction *)
inequalityByCertificate[left_, right_, inequalities_List, multipliers_List] := With[{first = freshFreeVariable[], second = freshFreeVariable[]},
	Replace[ringContradictionCertificate[Prepend[inequalities, {plus[right, literal[1]], left, freeVariable[second]}], Prepend[multipliers, 1]], {
		None -> None,
		contradiction_ :> totalityCases[
			left,
			right,
			lessEqual[left, right],
			{first, freeVariable[first]},
			{second, makeApplication[constantReference[HoldComplete["falseElimination"], {}], {lessEqual[left, right], contradiction}]}
		]
	}]
]

(* the last step: the sum, a linear contradiction; an equation whose sides are one polynomial, refuting its negation; or
   two facts of one atom with opposite signs *)
certificateConclusion[derived_, {"Sum", items_List, _}] := Replace[combinationInequalities[derived, items, "Sum"], {
	{inequalities_List, multipliers_List} :> ringContradictionCertificate[inequalities, multipliers],
	_ -> None
}]
certificateConclusion[derived_, {"Identity", name_String}] := Replace[Lookup[derived, name, None], {
	{"Unequal", a_, b_, refutation_} :> Replace[ringEquation[a, b], {{_, _, equation_} :> application[refutation, equation], _ -> None}],
	_ -> None
}]
certificateConclusion[derived_, {"Complementary", first_String, second_String}] := complementaryContradiction[Lookup[derived, first, None], Lookup[derived, second, None]]
certificateConclusion[___] := None

complementaryContradiction[{"Holds", proposition_, None, proof_}, {"Fails", proposition_, None, refutation_}] := application[refutation, proof]
complementaryContradiction[{"Unequal", a_, b_, refutation_}, {"Equal", c_, d_, proof_}] :=
	Replace[ringCombinationProof[a, b, {{c, d, proof}}], {None -> None, equation_ :> application[refutation, equation]}]
complementaryContradiction[first : {"LessEqual" | "Less", ___}, second : {"LessEqual" | "Less", ___}] :=
	certificateConclusion[<|"first" -> first, "second" -> second|>, {"Sum", {{"first", 1}, {"second", 1}}, 0}]
complementaryContradiction[first : {"Fails" | "Equal" | "Less" | "LessEqual", ___}, second : {"Holds" | "Unequal", ___}] := complementaryContradiction[second, first]
complementaryContradiction[___] := None

(* the clause l1 || (l2 || ...) by double negation: its negation gives the negation of each literal, the facts the
   certificate refutes *)
certificateClauseProof[literals : {__}, steps_List] := With[{ids = Table[freshFreeVariable[], Length[literals]]},
	Replace[
		ringCertificateContradiction[
			AssociationThread[
				Function[k, "h" <> IntegerString[k]] /@ Range[Length[literals]],
				MapThread[negatedLiteralFact, {literals, freeVariable /@ ids}]
			],
			steps
		],
		{None -> None, refutation_ :> clauseByContradiction[literals, ids, refutation]}
	]
]
certificateClauseProof[___] := None

(* the clause l1 || (l2 || ...) from a proof of False whose free variables ids are proofs of the negations of its
   literals, by double negation: the negation of the clause gives the negation of each literal *)
clauseByContradiction[literals : {__}, ids_List, refutation_] := With[{negation = freshFreeVariable[]},
	With[
		{
			context = Join[
				AssociationThread[ids, MapIndexed[
					Function[{literal, position}, <|"Name" -> HoldComplete["h" <> IntegerString[First[position]]], "Type" -> negated[literal], "Binder" -> "Explicit"|>],
					literals
				]],
				<|negation -> <|"Name" -> HoldComplete["n"], "Type" -> negated[clauseProposition[literals]], "Binder" -> "Explicit"|>|>
			]
		},
		makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {
			clauseProposition[literals],
			makeLambda[context, {negation}, makeApplication[
				makeLambda[context, ids, refutation],
				MapIndexed[
					Function[{literal, position}, Construct[
						lambdaAbstraction,
						HoldComplete["p"],
						literal,
						Construct[application, freeVariable[negation], clauseInjection[literals, First[position], boundVariable[0]]],
						"Explicit"
					]],
					literals
				]
			]]
		}]
	]
]

negated[proposition_] := application[constantReference[HoldComplete[Not], {}], proposition]

clauseProposition[{literal_}] := literal
clauseProposition[{first_, rest__}] := or[first, clauseProposition[{rest}]]

(* the clause from a proof of its k-th literal *)
clauseInjection[{_}, 1, proof_] := proof
clauseInjection[{first_, rest__}, 1, proof_] :=
	makeApplication[constantReference[HoldComplete["orIntroductionLeft"], {}], {first, clauseProposition[{rest}], proof}]
clauseInjection[{first_, rest__}, k_Integer, proof_] :=
	makeApplication[constantReference[HoldComplete["orIntroductionRight"], {}], {first, clauseProposition[{rest}], clauseInjection[{rest}, k - 1, proof]}]

(* the fact a proof of the negation of a literal gives: a comparison of natural numbers or its negation, which double
   negation and "lessEqualTotality" turn around, an equation of natural numbers, or a proposition held or failed *)
negatedLiteralFact[application[constantReference[HoldComplete[Not], _], proposition_], hypothesis_] := With[
	{proof = makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {proposition, hypothesis}]},
	Replace[literalSides[proposition], {
		{relation_String, a_, b_} :> {relation, a, b, proof},
		None :> {"Holds", proposition, proof}
	}]
]
negatedLiteralFact[proposition_, hypothesis_] := With[{first = freshFreeVariable[], second = freshFreeVariable[]},
	Replace[literalSides[proposition], {
		{"Less", a_, b_} :> {"LessEqual", b, a, totalityCases[
			b,
			a,
			lessEqual[b, a],
			{first, freeVariable[first]},
			{second, makeApplication[constantReference[HoldComplete["falseElimination"], {}], {lessEqual[b, a], application[hypothesis, freeVariable[second]]}]}
		]},
		{"LessEqual", a_, b_} :> {"Less", b, a, totalityCases[
			a,
			b,
			less[b, a],
			{first, makeApplication[constantReference[HoldComplete["falseElimination"], {}], {less[b, a], application[hypothesis, freeVariable[first]]}]},
			{second, freeVariable[second]}
		]},
		{"Equal", a_, b_} :> {"Unequal", a, b, hypothesis},
		None :> {"Fails", proposition, hypothesis}
	}]
]

(* the fact a proof of a literal gives, for a case analysis that ends where two facts contradict each other *)
literalFact[application[constantReference[HoldComplete[Not], _], proposition_], proof_] := negatedLiteralFact[proposition, proof]
literalFact[proposition_, proof_] := Replace[literalSides[proposition], {
	{relation_String, a_, b_} :> {relation, a, b, proof},
	None :> {"Holds", proposition, proof}
}]

(* {relation, a, b} for a comparison or an equation of natural numbers, else None *)
literalSides[application[application[constantReference[HoldComplete[relation : Less | LessEqual], _], a_], b_]] := {SymbolName[relation], a, b}
literalSides[application[application[application[constantReference[HoldComplete[Equal], _], type_], a_], b_]] /; type === $naturals := {"Equal", a, b}
literalSides[_] := None



(* ::Subsection:: *)
(*Linear arithmetic over the rationals*)


(* Linear arithmetic over the rationals proves l <= r from hypotheses a <= b and a < b of Rationals, each monomial of
   the atoms a variable: Wolfram finds nonnegative rationals y_i and c with r - l == y_1 (b_1 - a_1) + ... + c, scaled
   to natural numbers D >= 1, P_i and C, D (r - l) == P_1 (b_1 - a_1) + ... + C, an identity of commutative rings that
   "Ring" proves. Each b_i - a_i is at least 0 by "rationalDifferenceOfLessEqual", times P_i by
   "rationalLessEqualScaling", summed by "rationalLessEqualSum" with C at least 0, which carried along the identity is
   0 <= D (r - l); "rationalNonnegativeOfScaled" leaves 0 <= r - l, and "rationalLessEqualOfDifference" l <= r. Each
   step's statement is read from the kernel's inference, so the terms are the lemmas' own. False is C <= 0 for a
   combination that is the negative constant -C, or d_j <= c_j for a strict hypothesis c_j < d_j with a positive
   multiplier, against it. *)

rationalLinearBoundProof[environment_, context_, left_, right_, inequalities_List] := Block[{$ring = $rationalRing},
	Replace[rationalDifferences[Join[{{left, right}}, Map[Function[inequality, Take[inequality, 2]], inequalities]]], {
		{variables_, differences_List} :> Replace[boundMultipliers[variables, First[differences], Rest[differences]], {
			{scale_Integer, multipliers_List, constant_Integer} :>
				boundCertificate[environment, context, left, right, inequalities, scale, multipliers, constant],
			_ -> None
		}],
		_ -> None
	}]
]

(* the certificate of given multipliers, which the tests forge *)
rationalLinearCertificate[environment_, context_, left_, right_, inequalities_List, scale_Integer, multipliers_List, constant_Integer] :=
	Block[{$ring = $rationalRing}, boundCertificate[environment, context, left, right, inequalities, scale, multipliers, constant]]

rationalLinearContradictionProof[environment_, context_, inequalities_List] := Block[{$ring = $rationalRing},
	Replace[rationalDifferences[Map[Function[inequality, Take[inequality, 2]], inequalities]], {
		{variables_, differences_List} :> Replace[contradictionMultipliersOf[variables, differences, Map[Last, inequalities]], {
			{scale_Integer, multipliers_List, constant_Integer} :> contradictionCertificate[environment, context, inequalities, scale, multipliers, constant],
			_ -> None
		}],
		_ -> None
	}]
]

(* {variables, {b_1 - a_1, ...}}: the pairs {a, b} as Wolfram polynomials of their atoms *)
rationalDifferences[pairs_List] := Module[{forms, atoms, variables},
	forms = Map[Function[pair, Map[Function[term, First @ ringNormalForm[term]], pair]], pairs];
	atoms = DeleteDuplicates @ Catenate[Map[Function[monomial, First /@ Last[monomial]], Catenate[Catenate[forms]]]];
	variables = Table[Subscript[\[FormalX], k], {k, Length[atoms]}];
	{variables, Map[Function[pair, Expand[Last[pair] - First[pair]]], Map[Function[form, Map[Function[polynomial, wolframPolynomial[polynomial, AssociationThread[atoms, variables]]], form]], forms]]}
]

(* the solutions of constraints with the smallest objective, a linear program whose optimum Minimize gives exactly at a
   vertex, as {solution}; where it gives none in time, FindInstance's instance over the rationals. The smallest
   multipliers keep a certificate's products of literals small, as the naturals' do (contradictionMultipliers). *)
smallestInstance[objective_, constraints_, variables_List] := Replace[
	TimeConstrained[Quiet @ Minimize[{objective, constraints}, variables], 10, $Aborted],
	{
		{value_ /; Element[value, Rationals], solution : {__Rule}} :> {solution},
		_ :> TimeConstrained[Quiet @ FindInstance[constraints, variables, Rationals], 10, $Aborted]
	}
]

(* {D, {P_1, ...}, C} with D target == P . differences + C, or None *)
boundMultipliers[variables_List, target_, differences_List] := With[{ys = Table[\[FormalY][i], {i, Length[differences]}]},
	Replace[
		smallestInstance[
			Total[ys] + \[FormalC],
			And @@ Join[
				Thread[coefficientsIn[Expand[target - ys . differences - \[FormalC]], variables] == 0],
				Thread[ys >= 0],
				{\[FormalC] >= 0}
			],
			Append[ys, \[FormalC]]
		],
		{
			{solution_List, ___} :> scaledMultipliers[ReplaceAll[Append[ys, \[FormalC]], solution]],
			_ -> None
		}
	]
]

(* {D, {P_1, ...}, C} with P . differences + C == 0 and C or a strict one's P_j positive, or None *)
contradictionMultipliersOf[variables_List, differences_List, strict_List] := With[{ys = Table[\[FormalY][i], {i, Length[differences]}]},
	Replace[
		smallestInstance[
			Total[ys] + \[FormalC],
			And @@ Join[
				Thread[coefficientsIn[Expand[ys . differences + \[FormalC]], variables] == 0],
				Thread[ys >= 0],
				{\[FormalC] >= 0, \[FormalC] + Total[Pick[ys, strict]] >= 1}
			],
			Append[ys, \[FormalC]]
		],
		{
			{solution_List, ___} :> scaledMultipliers[ReplaceAll[Append[ys, \[FormalC]], solution]],
			_ -> None
		}
	]
]

scaledMultipliers[values_List] /; AllTrue[values, Function[value, Element[value, Rationals] && value >= 0]] :=
	With[{scale = LCM @@ Map[Denominator, values]}, {scale, Most[scale values], Last[scale values]}]
scaledMultipliers[_] := None

(* False: with C >= 1 and no strict multiplier, the combination is the constant -C, so C <= 0, which computes false;
   else a strict c_j < d_j with P_j >= 1, and d_j <= c_j from the others by the same certificate *)
contradictionCertificate[environment_, context_, inequalities_List, scale_Integer, multipliers_List, constant_Integer] := With[{pairs = Transpose[{inequalities, multipliers}]},
	Replace[SelectFirst[pairs, Function[pair, MatchQ[pair, {{_, _, _, True}, multiplier_ /; multiplier > 0}]], None], {
		chosen : {{c_, d_, proof_, True}, multiplier_} :> With[{others = DeleteCases[pairs, chosen, {1}, 1]},
			Replace[boundCertificate[environment, context, d, c, Map[First, others], multiplier, Map[Last, others], constant], {
				None -> None,
				bound_ :> makeApplication[makeApplication[constantReference[HoldComplete["rationalNotLessEqualOfLess"], {}], {c, d, proof}], {bound}]
			}]
		],
		_ :> Replace[boundCertificate[environment, context, rationalLiteral[constant], rationalLiteral[0], inequalities, 1, multipliers, 0], {
			None -> None,
			bound_ :> makeApplication[
				makeApplication[constantReference[HoldComplete["rationalLessEqualQFalse"], {}], {rationalLiteral[constant], rationalLiteral[0], reflexivityProofOf[$booleanFalse]}],
				{bound}
			]
		}]
	}]
]

$booleanFalse = constantReference[HoldComplete["false"], {}]
(* the Booleans are a Type, so the equation's universe is 1 *)
reflexivityProofOf[term_] := makeApplication[constantReference[HoldComplete["equalityReflexivity"], {1}], {constantReference[HoldComplete[Booleans], {}], term}]

(* left <= right from D (right - left) == P . (b - a) + C *)
boundCertificate[environment_, context_, left_, right_, inequalities_List, scale_Integer, multipliers_List, constant_Integer] := Catch[
	Module[{parts, sum, difference, premise, zeroSide, scaledSide, carried},
		parts = Join[
			DeleteCases[MapThread[Function[{inequality, multiplier}, scaledDifference[environment, context, inequality, multiplier]], {inequalities, multipliers}], None],
			{conclusionSides[environment, context, makeApplication[constantReference[HoldComplete["rationalCastNonnegative"], {}], {naturalLiteral[constant]}]]}
		];
		sum = Fold[Function[{accumulated, part}, summedInequalities[environment, context, accumulated, part]], First[parts], Rest[parts]];
		difference = Last[premiseSides[environment, context, makeApplication[constantReference[HoldComplete["rationalLessEqualOfDifference"], {}], {left, right}]]];
		premise = premiseSides[environment, context, makeApplication[constantReference[HoldComplete["rationalNonnegativeOfScaled"], {}], {difference, naturalLiteral[scale - 1]}]];
		(* the premise's (D - 1) + 1 is a sum of naturals, an atom to the rationals' normal forms: the literal D, which
		   the kernel computes it to, stands in its place *)
		zeroSide = First[premise];
		scaledSide = times[rationalLiteral[scale], difference];
		carried = Replace[sum, {small_, large_, proof_} :> With[
			{
				toZero = Replace[rationalRingEquationProof[small, zeroSide], None :> Throw[None, boundCertificate]],
				toScaled = Replace[rationalRingEquationProof[large, scaledSide], None :> Throw[None, boundCertificate]]
			},
			typedTransported[$ring["Type"], large, scaledSide, toScaled, Function[side, rationalLessEqualTerm[zeroSide, side]],
				typedTransported[$ring["Type"], small, zeroSide, toZero, Function[side, rationalLessEqualTerm[side, large]], proof]
			]
		]];
		makeApplication[constantReference[HoldComplete["rationalLessEqualOfDifference"], {}], {left, right,
			makeApplication[constantReference[HoldComplete["rationalNonnegativeOfScaled"], {}], {difference, naturalLiteral[scale - 1], carried}]
		}]
	],
	boundCertificate
]

(* {0 P, (b - a) P, proof} for an inequality a <= b, or a < b, scaled by P >= 1; None for P == 0 *)
scaledDifference[_, _, _, 0] := None
scaledDifference[environment_, context_, {a_, b_, proof_, strict_}, multiplier_Integer] := With[
	{nonstrict = If[TrueQ[strict], makeApplication[constantReference[HoldComplete["rationalLessEqualOfLess"], {}], {a, b, proof}], proof]},
	Replace[
		{
			conclusionSides[environment, context, makeApplication[constantReference[HoldComplete["rationalDifferenceOfLessEqual"], {}], {a, b, nonstrict}]],
			conclusionSides[environment, context, makeApplication[constantReference[HoldComplete["rationalCastNonnegative"], {}], {naturalLiteral[multiplier]}]]
		},
		{{zero_, difference_, differenceProof_}, {_, factor_, factorProof_}} :> conclusionSides[environment, context,
			makeApplication[constantReference[HoldComplete["rationalLessEqualScaling"], {}], {zero, difference, factor, factorProof, differenceProof}]
		]
	]
]

(* the sum of two inequalities, a + c <= b + d *)
summedInequalities[environment_, context_, {a_, b_, proof_}, {c_, d_, otherProof_}] :=
	conclusionSides[environment, context, makeApplication[constantReference[HoldComplete["rationalLessEqualSum"], {}], {a, b, c, d, proof, otherProof}]]

(* {x, y, proof} for a proof of x <= y, its sides read from its inferred statement *)
conclusionSides[environment_, context_, proof_] := Replace[Quiet[catchKernelFailure[inferType[environment, context, proof]]], {
	application[application[constantReference[HoldComplete["rationalLessEqual"], _], x_], y_] :> {x, y, proof},
	_ :> Throw[None, boundCertificate]
}]

(* {x, y} for the premise x <= y of a lemma applied to all but its proof *)
premiseSides[environment_, context_, partial_] := Replace[Quiet[catchKernelFailure[weakHeadNormalForm[environment, context, inferType[environment, context, partial]]]], {
	dependentFunctionType[_, application[application[constantReference[HoldComplete["rationalLessEqual"], _], x_], y_], _, _] :> {x, y},
	_ :> Throw[None, boundCertificate]
}]

rationalLessEqualTerm[a_, b_] := application[application[constantReference[HoldComplete["rationalLessEqual"], {}], a], b]

(* predicate[b] from a proof of predicate[a], for a and b of the type and a proof of a == b *)
typedTransported[type_, a_, b_, equation_, predicate_, proof_] := makeApplication[constantReference[recursorName[HoldComplete[Equal]], {0, 1}], {
	type,
	a,
	Construct[
		lambdaAbstraction,
		HoldComplete["y"],
		type,
		Construct[
			lambdaAbstraction,
			HoldComplete["e"],
			makeApplication[constantReference[HoldComplete[Equal], {1}], {type, a, boundVariable[0]}],
			predicate[boundVariable[1]],
			"Explicit"
		],
		"Explicit"
	],
	proof,
	b,
	equation
}]

$rationalLinearConstants = HoldComplete /@ Unevaluated[{
	"rationalLessEqual", "rationalLess", "rationalDifferenceOfLessEqual", "rationalLessEqualScaling", "rationalLessEqualSum",
	"rationalLessEqualOfDifference", "rationalNonnegativeOfScaled", "rationalCastNonnegative", "rationalLessEqualOfLess",
	"rationalNotLessEqualOfLess", "rationalLessOfNotLessEqual", "rationalLessEqualQFalse", "rationalLessEqualAntisymmetry",
	"rationalLessEqualReflexivity", "falseElimination"
}]

rationalLinearAvailableQ[environment_] := rationalRingAvailableQ[environment] &&
	AllTrue[Join[$rationalLinearConstants, {recursorName[HoldComplete[Equal]]}], Function[name, constantDeclaredQ[environment, name]]]


(* ::Subsection:: *)
(*Terms*)


$naturals = constantReference[HoldComplete[NonNegativeIntegers], {}]

(* The ring the normal forms are in: the natural numbers, or the integers of
   TypeTheoryEnvironment["Integers"], whose coefficients have signs. Its literals are the coefficients;
   exponents are natural numbers in either. *)
$naturalNumberRing = <|
	"Type" -> $naturals,
	"Operations" -> <|"Plus" -> HoldComplete[Plus], "Times" -> HoldComplete[Times], "Power" -> HoldComplete[Power]|>,
	"Literal" -> naturalLiteral,
	"NormalForm" -> naturalNormalForm,
	"LiteralSum" -> computedLiteralSum,
	"Laws" -> <|
		"additionAssociativity" -> HoldComplete["additionAssociativity"],
		"additionCommutativity" -> HoldComplete["additionCommutativity"],
		"additionZeroLeft" -> HoldComplete["additionZeroLeft"],
		"additionZeroRight" -> HoldComplete["additionZeroRight"],
		"multiplicationAssociativity" -> HoldComplete["multiplicationAssociativity"],
		"multiplicationCommutativity" -> HoldComplete["multiplicationCommutativity"],
		"multiplicationZeroLeft" -> HoldComplete["multiplicationZeroLeft"],
		"multiplicationZeroRight" -> HoldComplete["multiplicationZeroRight"],
		"multiplicationOneLeft" -> HoldComplete["multiplicationOneLeft"],
		"multiplicationDistributivityLeft" -> HoldComplete["multiplicationDistributivityLeft"],
		"multiplicationDistributivityRight" -> HoldComplete["multiplicationDistributivityRight"],
		"powerZero" -> HoldComplete["powerZero"],
		"powerOne" -> HoldComplete["powerOne"],
		"powerSuccessor" -> HoldComplete["powerSuccessor"],
		"powerAddition" -> HoldComplete["powerAddition"]
	|>
|>

$integerRing = <|
	"Type" -> constantReference[HoldComplete[Integers], {}],
	"Operations" -> <|"Plus" -> HoldComplete["integerAddition"], "Times" -> HoldComplete["integerMultiplication"], "Power" -> HoldComplete["integerPower"]|>,
	"Literal" -> integerLiteral,
	"NormalForm" -> integerNormalForm,
	"LiteralSum" -> integerLiteralSum,
	"Laws" -> <|
		"additionAssociativity" -> HoldComplete["integerAdditionAssociativity"],
		"additionCommutativity" -> HoldComplete["integerAdditionCommutativity"],
		"additionZeroLeft" -> HoldComplete["integerAdditionZeroLeft"],
		"additionZeroRight" -> HoldComplete["integerAdditionZero"],
		"multiplicationAssociativity" -> HoldComplete["integerMultiplicationAssociativity"],
		"multiplicationCommutativity" -> HoldComplete["integerMultiplicationCommutativity"],
		"multiplicationZeroLeft" -> HoldComplete["integerMultiplicationZeroLeft"],
		"multiplicationZeroRight" -> HoldComplete["integerMultiplicationZeroRight"],
		"multiplicationOneLeft" -> HoldComplete["integerMultiplicationOneLeft"],
		"multiplicationDistributivityLeft" -> HoldComplete["integerDistributivity"],
		"multiplicationDistributivityRight" -> HoldComplete["integerDistributivityRight"],
		"powerZero" -> HoldComplete["integerPowerZero"],
		"powerOne" -> HoldComplete["integerPowerOne"],
		"powerSuccessor" -> HoldComplete["integerPowerSuccessor"],
		"powerAddition" -> HoldComplete["integerPowerAddition"]
	|>
|>

(* The rationals of TypeTheoryEnvironment["Rationals"], a commutative ring whose coefficients are the integers: a
   coefficient is the rational of an integer literal. A fraction is an atom here, so an equation that holds by the
   arithmetic of fractions, as x / 2 + x / 2 == x, has no proof by these normal forms. *)
$rationalRing = <|
	"Type" -> constantReference[HoldComplete[Rationals], {}],
	"Operations" -> <|"Plus" -> HoldComplete["rationalAddition"], "Times" -> HoldComplete["rationalMultiplication"], "Power" -> HoldComplete["rationalPower"]|>,
	"Literal" -> rationalLiteral,
	"NormalForm" -> rationalNormalForm,
	"LiteralSum" -> rationalLiteralSum,
	"Laws" -> <|
		"additionAssociativity" -> HoldComplete["rationalAdditionAssociativity"],
		"additionCommutativity" -> HoldComplete["rationalAdditionCommutativity"],
		"additionZeroLeft" -> HoldComplete["rationalAdditionZeroLeft"],
		"additionZeroRight" -> HoldComplete["rationalAdditionZero"],
		"multiplicationAssociativity" -> HoldComplete["rationalMultiplicationAssociativity"],
		"multiplicationCommutativity" -> HoldComplete["rationalMultiplicationCommutativity"],
		"multiplicationZeroLeft" -> HoldComplete["rationalMultiplicationZeroLeft"],
		"multiplicationZeroRight" -> HoldComplete["rationalMultiplicationZeroRight"],
		"multiplicationOneLeft" -> HoldComplete["rationalMultiplicationOneLeft"],
		"multiplicationDistributivityLeft" -> HoldComplete["rationalDistributivity"],
		"multiplicationDistributivityRight" -> HoldComplete["rationalDistributivityRight"],
		"powerZero" -> HoldComplete["rationalPowerZero"],
		"powerOne" -> HoldComplete["rationalPowerOne"],
		"powerSuccessor" -> HoldComplete["rationalPowerSuccessor"],
		"powerAddition" -> HoldComplete["rationalPowerAddition"]
	|>
|>

$ring = $naturalNumberRing

(* the constants the rationals' normal forms are built from, beside the ring's laws and operations and the integers' *)
$rationalNormalFormConstants = HoldComplete /@ Unevaluated[{
	Rationals, "rationalOfInteger", "rationalNegation", "rationalSubtraction", "rationalNegationProduct", "rationalOfIntegerAddition",
	"rationalOfIntegerMultiplication", "rationalOfIntegerPower", "integerLiteralDifferenceNonnegative", "integerLiteralDifferenceNegative",
	"equalityReflexivity", "equalitySymmetry", "equalityTransitivity", "equalityCongruence"
}]

(* the constants the integers' normal forms are built from, beside the ring's laws and operations *)
$integerNormalFormConstants = HoldComplete /@ Unevaluated[{
	Integers, "integerOfNatural", "integerNegation", "integerSubtraction", "integerNegationProduct", "integerLiteralDifferenceNonnegative",
	"integerLiteralDifferenceNegative", "integerOfNaturalAddition", "integerOfNaturalMultiplication", "integerOfNaturalPower",
	"equalityReflexivity", "equalitySymmetry", "equalityTransitivity", "equalityCongruence"
}]

literal[n_Integer] := $ring["Literal"][n]
plus[a_, b_] := ringOperation["Plus", a, b]
times[a_, b_] := ringOperation["Times", a, b]
power[a_, b_] := ringOperation["Power", a, b]
ringOperation[name_String, a_, b_] := makeApplication[constantReference[$ring["Operations"][name], {}], {a, b}]
subtract[a_, b_] := application[application[constantReference[HoldComplete[Subtract], {}], a], b]

(* an exponent and a sum of exponents, natural numbers in either ring *)
exponent[n_Integer] := naturalLiteral[n]
exponentSum[a_, b_] := application[application[constantReference[HoldComplete[Plus], {}], a], b]

(* the integers' literals: n is the integer of the natural number n, and -n its negation *)
integerLiteral[n_Integer?NonNegative] := integerOfNatural[naturalLiteral[n]]
integerLiteral[n_Integer] := negation[integerLiteral[-n]]
integerOfNatural[term_] := application[constantReference[HoldComplete["integerOfNatural"], {}], term]
negation[term_] := application[constantReference[HoldComplete["integerNegation"], {}], term]
rationalLiteral[n_Integer] := rationalOfInteger[integerLiteral[n]]
rationalOfInteger[term_] := application[constantReference[HoldComplete["rationalOfInteger"], {}], term]
rationalNegation[term_] := application[constantReference[HoldComplete["rationalNegation"], {}], term]
lessEqual[a_, b_] := application[application[constantReference[HoldComplete[LessEqual], {}], a], b]
less[a_, b_] := application[application[constantReference[HoldComplete[Less], {}], a], b]
or[p_, q_] := application[application[constantReference[HoldComplete[Or], {}], p], q]

factorTerm[{atom_, 1}] := atom
factorTerm[{atom_, k_Integer}] := power[atom, exponent[k]]

productTerm[{factor_}] := factorTerm[factor]
productTerm[{factor_, rest__}] := times[factorTerm[factor], productTerm[{rest}]]

monomialTerm[{coefficient_Integer, {}}] := literal[coefficient]
monomialTerm[{1, factors_List}] := productTerm[factors]
monomialTerm[{coefficient_Integer, factors_List}] := times[literal[coefficient], productTerm[factors]]

polynomialTerm[{}] := literal[0]
polynomialTerm[{monomial_}] := monomialTerm[monomial]
polynomialTerm[{monomial_, rest__}] := plus[monomialTerm[monomial], polynomialTerm[{rest}]]

(* the canonical order of expressions orders the atoms, and the lists of factors of the monomials *)
atomBeforeQ[a_, b_] := Order[a, b] === 1
monomialBeforeQ[{_, factors_}, {_, otherFactors_}] := Order[factors, otherFactors] === 1


(* ::Subsection:: *)
(*Equations*)


reflexivityProof[term_] := makeApplication[constantReference[HoldComplete["equalityReflexivity"], {1}], {$ring["Type"], term}]

reflexivityProofQ[proof_] := MatchQ[proof, application[application[constantReference[HoldComplete["equalityReflexivity"], _], _], _]]

reflexive[term_] := {term, term, reflexivityProof[term]}

(* left and right are equal by computation *)
computed[left_, right_] := {left, right, reflexivityProof[right]}

symmetric[{left_, right_, proof_}] /; reflexivityProofQ[proof] := computed[right, left]
symmetric[{left_, right_, proof_}] := {right, left, makeApplication[constantReference[HoldComplete["equalitySymmetry"], {1}], {$ring["Type"], left, right, proof}]}

(* a step by reflexivity is left out: the kernel checks the computation where the other proof is used *)
transitive[{left_, _, proof_}, {_, right_, otherProof_}] /; reflexivityProofQ[proof] := {left, right, otherProof}
transitive[{left_, _, proof_}, {_, right_, otherProof_}] /; reflexivityProofQ[otherProof] := {left, right, proof}
transitive[{left_, middle_, proof_}, {_, right_, otherProof_}] :=
	{left, right, makeApplication[constantReference[HoldComplete["equalityTransitivity"], {1}], {$ring["Type"], left, middle, right, proof, otherProof}]}

chain[first_, rest___] := Fold[transitive, first, {rest}]

(* context[left] == context[right], for a context of one hole, a function of terms that puts no binder
   around the hole *)
congruent[context_, {left_, right_, proof_}] /; reflexivityProofQ[proof] := computed[context[left], context[right]]
congruent[context_, {left_, right_, proof_}] := {
	context[left],
	context[right],
	makeApplication[
		constantReference[HoldComplete["equalityCongruence"], {1, 1}],
		{$ring["Type"], $ring["Type"], left, right, Construct[lambdaAbstraction, HoldComplete["x"], $ring["Type"], context[boundVariable[0]], "Explicit"], proof}
	]
}

(* operation[a, b] == operation[a', b'] from a == a' and b == b' *)
congruentBoth[operation_, first : {_, firstRight_, _}, second : {secondLeft_, _, _}] :=
	transitive[congruent[Function[hole, operation[hole, secondLeft]], first], congruent[Function[hole, operation[firstRight, hole]], second]]

law[name_, arguments_List, left_, right_] := {left, right, makeApplication[constantReference[HoldComplete[name], {}], arguments]}

(* a law of the ring, by the name of the natural numbers' *)
ringLaw[name_String, arguments_List, left_, right_] := {left, right, makeApplication[constantReference[$ring["Laws"][name], {}], arguments]}

additionAssociativity[a_, b_, c_] := ringLaw["additionAssociativity", {a, b, c}, plus[plus[a, b], c], plus[a, plus[b, c]]]
additionCommutativity[a_, b_] := ringLaw["additionCommutativity", {a, b}, plus[a, b], plus[b, a]]
additionZeroLeft[n_] := ringLaw["additionZeroLeft", {n}, plus[literal[0], n], n]
additionZeroRight[n_] := ringLaw["additionZeroRight", {n}, plus[n, literal[0]], n]
multiplicationAssociativity[a_, b_, c_] := ringLaw["multiplicationAssociativity", {a, b, c}, times[times[a, b], c], times[a, times[b, c]]]
multiplicationCommutativity[a_, b_] := ringLaw["multiplicationCommutativity", {a, b}, times[a, b], times[b, a]]
multiplicationZeroLeft[n_] := ringLaw["multiplicationZeroLeft", {n}, times[literal[0], n], literal[0]]
multiplicationZeroRight[n_] := ringLaw["multiplicationZeroRight", {n}, times[n, literal[0]], literal[0]]
multiplicationOneLeft[n_] := ringLaw["multiplicationOneLeft", {n}, times[literal[1], n], n]
distributivityLeft[a_, b_, c_] := ringLaw["multiplicationDistributivityLeft", {a, b, c}, times[a, plus[b, c]], plus[times[a, b], times[a, c]]]
distributivityRight[a_, b_, c_] := ringLaw["multiplicationDistributivityRight", {a, b, c}, times[plus[a, b], c], plus[times[a, c], times[b, c]]]
powerZero[m_] := ringLaw["powerZero", {m}, power[m, exponent[0]], literal[1]]
powerOne[m_] := ringLaw["powerOne", {m}, power[m, exponent[1]], m]
powerSuccessor[m_, n_] := ringLaw["powerSuccessor", {m, n}, power[m, exponentSum[n, exponent[1]]], times[power[m, n], m]]
powerAddition[m_, a_, b_] := ringLaw["powerAddition", {m, a, b}, power[m, exponentSum[a, b]], times[power[m, a], power[m, b]]]
additionSubtractionCancellation[n_, m_] := law["additionSubtractionCancellation", {n, m}, subtract[plus[n, m], m], n]

(* literal[a] + literal[b] == literal[a + b]: by computation, but for integers of opposite signs, which
   are two pairs equal by a lemma; a negative one first is moved second *)
computedLiteralSum[a_Integer, b_Integer] := computed[plus[literal[a], literal[b]], literal[a + b]]

integerLiteralSum[a_Integer, b_Integer] /; a b >= 0 := computedLiteralSum[a, b]
integerLiteralSum[a_Integer?Negative, b_Integer] := transitive[additionCommutativity[literal[a], literal[b]], integerLiteralSum[b, a]]
integerLiteralSum[a_Integer, b_Integer] /; a + b >= 0 :=
	law["integerLiteralDifferenceNonnegative", {naturalLiteral[-b], naturalLiteral[a + b]}, plus[literal[a], literal[b]], literal[a + b]]
integerLiteralSum[a_Integer, b_Integer] :=
	law["integerLiteralDifferenceNegative", {naturalLiteral[a], naturalLiteral[-a - b]}, plus[literal[a], literal[b]], literal[a + b]]

(* two rational literals of one sign add by computation; of opposite signs their sum is the rational of the integers'
   sum, which the integers' lemma gives, carried under the rational of an integer *)
rationalLiteralSum[a_Integer, b_Integer] /; a b >= 0 := computedLiteralSum[a, b]
rationalLiteralSum[a_Integer, b_Integer] := With[{integerSum = Block[{$ring = $integerRing}, integerLiteralSum[a, b]]},
	transitive[
		symmetric[law["rationalOfIntegerAddition", {integerLiteral[a], integerLiteral[b]}, rationalOfInteger[First[integerSum]], plus[literal[a], literal[b]]]],
		{
			rationalOfInteger[First[integerSum]],
			literal[a + b],
			makeApplication[
				constantReference[HoldComplete["equalityCongruence"], {1, 1}],
				{$integerRing["Type"], $rationalRing["Type"], First[integerSum], integerLiteral[a + b], constantReference[HoldComplete["rationalOfInteger"], {}], Last[integerSum]}
			]
		}
	]
]

(* x op (y op z) == y op (x op z), from associativity and commutativity *)
leftCommutativity[operation_, associativity_, commutativity_, x_, y_, z_] := chain[
	symmetric[associativity[x, y, z]],
	congruent[Function[hole, operation[hole, z]], commutativity[x, y]],
	associativity[y, x, z]
]


(* ::Subsection:: *)
(*Normal forms*)


ringNormalForm[term_] := $ring["NormalForm"][term]

(* a successor is a sum with 1, and "zero" is 0, by computation; Subtract, which stops at 0,
   is no operation of a semiring, so a difference is an atom, and so is a power by a large exponent of
   anything but an atom *)
naturalNormalForm[term_] := Replace[term, {
	naturalLiteral[0] :> {{}, reflexive[term]},
	naturalLiteral[n_Integer] :> {{{n, {}}}, reflexive[term]},
	constantReference[HoldComplete["zero"], _] :> {{}, computed[term, literal[0]]},
	application[constantReference[HoldComplete["successor"], _], argument_] :> With[{sum = ringNormalForm[plus[argument, literal[1]]]},
		{First[sum], Replace[Last[sum], {_, right_, proof_} :> {term, right, proof}]}
	],
	application[application[constantReference[HoldComplete[Plus], {}], a_], b_] :> sumNormalForm[a, b],
	application[application[constantReference[HoldComplete[Times], {}], a_], b_] :> productNormalForm[a, b],
	application[application[constantReference[HoldComplete[Power], {}], naturalLiteral[m_Integer]], naturalLiteral[k_Integer]] /; k <= $largestRingExponent :>
		With[{value = If[k == 0, 1, m^k]}, {If[value == 0, {}, {{value, {}}}], computed[term, literal[value]]}],
	application[application[constantReference[HoldComplete[Power], {}], a_], naturalLiteral[k_Integer]] /; k <= $largestRingExponent :> powerNormalForm[a, k],
	_ :> {{{1, {{term, 1}}}}, reflexive[term]}
}]

(* A term of integers: a literal, the integer of a natural number literal or its negation, is a constant;
   sums, products and powers by literals carry over; a difference is the sum with the negation by
   computation, and a negation the product with -1; the integer of a sum, product, power or successor of
   natural numbers is that of the integers, and any other term is an atom. *)
integerNormalForm[term_] := Replace[term, {
	application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[0]] :> {{}, reflexive[term]},
	application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[n_Integer]] :> {{{n, {}}}, reflexive[term]},
	application[constantReference[HoldComplete["integerNegation"], _], application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[0]]] :>
		{{}, computed[term, literal[0]]},
	application[constantReference[HoldComplete["integerNegation"], _], application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[n_Integer]]] :>
		{{{-n, {}}}, reflexive[term]},
	application[application[constantReference[HoldComplete["integerAddition"], _], a_], b_] :> sumNormalForm[a, b],
	application[application[constantReference[HoldComplete["integerMultiplication"], _], a_], b_] :> productNormalForm[a, b],
	application[application[constantReference[HoldComplete["integerSubtraction"], _], a_], b_] :> With[{sum = sumNormalForm[a, negation[b]]},
		{First[sum], transitive[computed[term, plus[a, negation[b]]], Last[sum]]}
	],
	application[constantReference[HoldComplete["integerNegation"], _], a_] :> With[{product = productNormalForm[literal[-1], a]},
		{First[product], transitive[law["integerNegationProduct", {a}, term, times[literal[-1], a]], Last[product]]}
	],
	application[application[constantReference[HoldComplete["integerPower"], _], a_], naturalLiteral[k_Integer]] /; k <= $largestRingExponent :> powerNormalForm[a, k],
	application[constantReference[HoldComplete["integerOfNatural"], _], n_] :> castNormalForm[term, n],
	_ :> {{{1, {{term, 1}}}}, reflexive[term]}
}]

(* A term of rationals: the rational of an integer literal is a constant; sums, products and powers by literals carry
   over; a difference is the sum with the negation by computation, and a negation the product with -1; the rational of
   a sum, product, negation, difference or power of integers is that of the rationals, and any other term, a fraction
   among them, is an atom. *)
rationalNormalForm[term_] := With[{value = rationalLiteralValue[term]},
	If[ IntegerQ[value],
		{If[value == 0, {}, {{value, {}}}], computed[term, literal[value]]},
		Replace[term, {
			application[application[constantReference[HoldComplete["rationalAddition"], _], a_], b_] :> sumNormalForm[a, b],
			application[application[constantReference[HoldComplete["rationalMultiplication"], _], a_], b_] :> productNormalForm[a, b],
			application[application[constantReference[HoldComplete["rationalSubtraction"], _], a_], b_] :> With[{sum = sumNormalForm[a, rationalNegation[b]]},
				{First[sum], transitive[computed[term, plus[a, rationalNegation[b]]], Last[sum]]}
			],
			application[constantReference[HoldComplete["rationalNegation"], _], a_] :> With[{product = productNormalForm[literal[-1], a]},
				{First[product], transitive[law["rationalNegationProduct", {a}, term, times[literal[-1], a]], Last[product]]}
			],
			application[application[constantReference[HoldComplete["rationalPower"], _], a_], naturalLiteral[k_Integer]] /; k <= $largestRingExponent :> powerNormalForm[a, k],
			application[constantReference[HoldComplete["rationalOfInteger"], _], integer_] :> rationalCastNormalForm[term, integer],
			_ :> {{{1, {{term, 1}}}}, reflexive[term]}
		}]
	]
]

(* the whole number a term of rationals is written as, the rational of an integer literal, or None *)
rationalLiteralValue[term_] := Replace[term, {
	application[constantReference[HoldComplete["rationalOfInteger"], _], application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[n_Integer]]] :> n,
	application[
		constantReference[HoldComplete["rationalOfInteger"], _],
		application[constantReference[HoldComplete["integerNegation"], _], application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[n_Integer]]]
	] :> -n,
	_ :> None
}]

(* the rational term of the integer *)
rationalCastNormalForm[term_, integer_] := Replace[integer, {
	application[application[constantReference[HoldComplete["integerAddition"], _], a_], b_] :>
		castThrough[term, law["rationalOfIntegerAddition", {a, b}, term, plus[rationalOfInteger[a], rationalOfInteger[b]]]],
	application[application[constantReference[HoldComplete["integerMultiplication"], _], a_], b_] :>
		castThrough[term, law["rationalOfIntegerMultiplication", {a, b}, term, times[rationalOfInteger[a], rationalOfInteger[b]]]],
	application[constantReference[HoldComplete["integerNegation"], _], a_] :> castThrough[term, computed[term, rationalNegation[rationalOfInteger[a]]]],
	(* a difference of integers is the sum with the negation by computation; the rational of that sum is not the sum of
	   the rationals by computation, and goes through the law *)
	application[application[constantReference[HoldComplete["integerSubtraction"], _], a_], b_] :>
		castThrough[term, computed[term, rationalOfInteger[makeApplication[constantReference[HoldComplete["integerAddition"], {}], {a, negation[b]}]]]],
	application[application[constantReference[HoldComplete["integerPower"], _], a_], naturalLiteral[k_Integer]] /; k <= $largestRingExponent :>
		castThrough[term, law["rationalOfIntegerPower", {a, naturalLiteral[k]}, term, power[rationalOfInteger[a], naturalLiteral[k]]]],
	_ :> {{{1, {{term, 1}}}}, reflexive[term]}
}]

(* the integer term of the natural number n *)
castNormalForm[term_, n_] := Replace[n, {
	application[application[constantReference[HoldComplete[Plus], _], a_], b_] :> castThrough[term, law["integerOfNaturalAddition", {a, b}, term, plus[integerOfNatural[a], integerOfNatural[b]]]],
	application[application[constantReference[HoldComplete[Times], _], a_], b_] :> castThrough[term, law["integerOfNaturalMultiplication", {a, b}, term, times[integerOfNatural[a], integerOfNatural[b]]]],
	application[application[constantReference[HoldComplete[Power], _], a_], naturalLiteral[k_Integer]] /; k <= $largestRingExponent :>
		castThrough[term, law["integerOfNaturalPower", {a, naturalLiteral[k]}, term, power[integerOfNatural[a], naturalLiteral[k]]]],
	application[constantReference[HoldComplete["successor"], _], a_] :>
		castThrough[term, law["integerOfNaturalAddition", {a, naturalLiteral[1]}, term, plus[integerOfNatural[a], literal[1]]]],
	constantReference[HoldComplete["zero"], _] :> {{}, computed[term, literal[0]]},
	_ :> {{{1, {{term, 1}}}}, reflexive[term]}
}]

(* the normal form of the right side of the equation, which the left side equals *)
castThrough[term_, equation : {_, right_, _}] := With[{form = ringNormalForm[right]},
	{First[form], transitive[equation, Last[form]]}
]

sumNormalForm[a_, b_] := With[{first = ringNormalForm[a], second = ringNormalForm[b]},
	{sum = polynomialSum[First[first], First[second]]},
	{First[sum], transitive[congruentBoth[plus, Last[first], Last[second]], Last[sum]]}
]

productNormalForm[a_, b_] := With[{first = ringNormalForm[a], second = ringNormalForm[b]},
	{product = polynomialProduct[First[first], First[second]]},
	{First[product], transitive[congruentBoth[times, Last[first], Last[second]], Last[product]]}
]

$largestRingExponent = 4096

(* an atom to a power is a monomial; any other power is a product, by at most 32 multiplications *)
powerNormalForm[a_, 0] := {{{1, {}}}, powerZero[a]}
powerNormalForm[a_, k_Integer] := With[{base = ringNormalForm[a]},
	Replace[First[base], {
		{{1, {{atom_, 1}}}} /; k == 1 :> {{{1, {{atom, 1}}}}, transitive[congruent[Function[hole, power[hole, exponent[1]]], Last[base]], powerOne[atom]]},
		{{1, {{atom_, 1}}}} :> {{{1, {{atom, k}}}}, congruent[Function[hole, power[hole, exponent[k]]], Last[base]]},
		_ /; k > 32 :> With[{term = power[a, exponent[k]]}, {{{1, {{term, 1}}}}, reflexive[term]}],
		polynomial_ :> With[{raised = polynomialPower[polynomial, k]},
			{First[raised], transitive[congruent[Function[hole, power[hole, exponent[k]]], Last[base]], Last[raised]]}
		]
	}]
]

(* {polynomial, term[A]^k == term[polynomial]}, by k - 1 multiplications *)
polynomialPower[polynomial_List, 1] := {polynomial, powerOne[polynomialTerm[polynomial]]}
polynomialPower[polynomial_List, k_Integer] := With[{lower = polynomialPower[polynomial, k - 1]},
	{product = polynomialProduct[First[lower], polynomial]},
	{First[product], chain[
		powerSuccessor[polynomialTerm[polynomial], exponent[k - 1]],
		congruent[Function[hole, times[hole, polynomialTerm[polynomial]]], Last[lower]],
		Last[product]
	]}
]


(* ::Subsection:: *)
(*Sums*)


(* {C, term[A] + term[B] == term[C]}: A and B merged as two sorted lists are, the first monomial of either
   taken in turn, like monomials added; a step for each monomial, where inserting one at a time would
   take a step for each pair. Like monomials of the integers can cancel, leaving fewer monomials. *)
polynomialSum[{}, second_List] := {second, additionZeroLeft[polynomialTerm[second]]}
polynomialSum[first_List, {}] := {first, additionZeroRight[polynomialTerm[first]]}
polynomialSum[{monomial_}, second_List] := monomialInsertion[monomial, second]
polynomialSum[first_List, {other_}] := With[{inserted = monomialInsertion[other, first]},
	{First[inserted], transitive[additionCommutativity[polynomialTerm[first], monomialTerm[other]], Last[inserted]]}
]
polynomialSum[first : {monomial_, rest__}, second : {other_, others__}] := Which[
	(* (m + R) + (o + S) == (m + o) + (R + S) *)
	Last[monomial] === Last[other],
		With[{merged = likeMonomialSum[monomial, other], inner = polynomialSum[{rest}, {others}]},
			{joined = joinedMonomials[First[merged], First[inner]]},
			{First[joined], chain[
				additionAssociativity[monomialTerm[monomial], polynomialTerm[{rest}], polynomialTerm[second]],
				congruent[
					Function[hole, plus[monomialTerm[monomial], hole]],
					leftCommutativity[plus, additionAssociativity, additionCommutativity, polynomialTerm[{rest}], monomialTerm[other], polynomialTerm[{others}]]
				],
				symmetric[additionAssociativity[monomialTerm[monomial], monomialTerm[other], plus[polynomialTerm[{rest}], polynomialTerm[{others}]]]],
				congruentBoth[plus, Last[merged], Last[inner]],
				Last[joined]
			]}
		],
	(* (m + R) + B == m + (R + B) *)
	monomialBeforeQ[monomial, other],
		With[{inner = polynomialSum[{rest}, second]},
			{prepended = prependedMonomial[monomial, First[inner]]},
			{First[prepended], chain[
				additionAssociativity[monomialTerm[monomial], polynomialTerm[{rest}], polynomialTerm[second]],
				congruent[Function[hole, plus[monomialTerm[monomial], hole]], Last[inner]],
				Last[prepended]
			]}
		],
	(* A + (o + S) == o + (A + S) *)
	True,
		With[{inner = polynomialSum[first, {others}]},
			{prepended = prependedMonomial[other, First[inner]]},
			{First[prepended], chain[
				leftCommutativity[plus, additionAssociativity, additionCommutativity, polynomialTerm[first], monomialTerm[other], polynomialTerm[{others}]],
				congruent[Function[hole, plus[monomialTerm[other], hole]], Last[inner]],
				Last[prepended]
			]}
		]
]

(* {D, term[m] + term[C] == term[D]} *)
monomialInsertion[monomial_, {}] := {{monomial}, additionZeroRight[monomialTerm[monomial]]}
monomialInsertion[monomial_, {next_, rest___}] := Which[
	Last[monomial] === Last[next],
		With[{merged = likeMonomialSum[monomial, next]},
			If[ {rest} === {},
				merged,
				With[{joined = joinedMonomials[First[merged], {rest}]},
					{First[joined], chain[
						symmetric[additionAssociativity[monomialTerm[monomial], monomialTerm[next], polynomialTerm[{rest}]]],
						congruent[Function[hole, plus[hole, polynomialTerm[{rest}]]], Last[merged]],
						Last[joined]
					]}
				]
			]
		],
	monomialBeforeQ[monomial, next],
		{{monomial, next, rest}, reflexive[plus[monomialTerm[monomial], polynomialTerm[{next, rest}]]]},
	{rest} === {},
		{{next, monomial}, additionCommutativity[monomialTerm[monomial], monomialTerm[next]]},
	True,
		With[{inner = monomialInsertion[monomial, {rest}]},
			{prepended = prependedMonomial[next, First[inner]]},
			{First[prepended], chain[
				leftCommutativity[plus, additionAssociativity, additionCommutativity, monomialTerm[monomial], monomialTerm[next], polynomialTerm[{rest}]],
				congruent[Function[hole, plus[monomialTerm[next], hole]], Last[inner]],
				Last[prepended]
			]}
		]
]

(* {D, term[m] + term[C] == term[D]} for a monomial m before those of C: m alone where C is empty *)
prependedMonomial[monomial_, {}] := {{monomial}, additionZeroRight[monomialTerm[monomial]]}
prependedMonomial[monomial_, polynomial_List] := {Prepend[polynomial, monomial], reflexive[plus[monomialTerm[monomial], polynomialTerm[polynomial]]]}

(* {D, term[L] + term[C] == term[D]} for L no monomial or one before those of C *)
joinedMonomials[{}, polynomial_List] := {polynomial, additionZeroLeft[polynomialTerm[polynomial]]}
joinedMonomials[{monomial_}, polynomial_List] := prependedMonomial[monomial, polynomial]

(* {L, c1 x... + c2 x... == term[L]}, L the monomial (c1 + c2) x..., by distributivity, with the coefficient
   1 shown first; or no monomial, where the coefficients of the integers cancel *)
likeMonomialSum[{first_Integer, {}}, {second_Integer, {}}] := {If[first + second == 0, {}, {{first + second, {}}}], $ring["LiteralSum"][first, second]}
likeMonomialSum[{first_Integer, factors : {__}}, {second_Integer, factors : {__}}] := With[{product = productTerm[factors]},
	{If[first + second == 0, {}, {{first + second, factors}}], chain[
		congruentBoth[plus, coefficientShown[first, product], coefficientShown[second, product]],
		symmetric[distributivityRight[literal[first], literal[second], product]],
		congruent[Function[hole, times[hole, product]], $ring["LiteralSum"][first, second]],
		If[first + second == 0, multiplicationZeroLeft[product], coefficientHidden[first + second, product]]
	]}
]

(* the monomial's term == c * product *)
coefficientShown[1, product_] := symmetric[multiplicationOneLeft[product]]
coefficientShown[coefficient_Integer, product_] := reflexive[times[literal[coefficient], product]]


(* ::Subsection:: *)
(*Products*)


(* {C, term[A] * term[B] == term[C]}, by distributivity *)
polynomialProduct[{}, second_List] := {{}, multiplicationZeroLeft[polynomialTerm[second]]}
polynomialProduct[first_List, {}] := {{}, multiplicationZeroRight[polynomialTerm[first]]}
polynomialProduct[{monomial_}, {other_}] := With[{product = monomialProduct[monomial, other]}, {{First[product]}, Last[product]}]
polynomialProduct[{monomial_}, {other_, rest__}] := With[
	{left = polynomialProduct[{monomial}, {other}], right = polynomialProduct[{monomial}, {rest}]},
	{sum = polynomialSum[First[left], First[right]]},
	{First[sum], chain[
		distributivityLeft[monomialTerm[monomial], monomialTerm[other], polynomialTerm[{rest}]],
		congruentBoth[plus, Last[left], Last[right]],
		Last[sum]
	]}
]
polynomialProduct[{monomial_, rest__}, second_List] := With[
	{left = polynomialProduct[{monomial}, second], right = polynomialProduct[{rest}, second]},
	{sum = polynomialSum[First[left], First[right]]},
	{First[sum], chain[
		distributivityRight[monomialTerm[monomial], polynomialTerm[{rest}], polynomialTerm[second]],
		congruentBoth[plus, Last[left], Last[right]],
		Last[sum]
	]}
]

(* {m, term[m1] * term[m2] == term[m]}: the coefficients multiplied in front, the factors merged *)
monomialProduct[{first_Integer, {}}, {second_Integer, {}}] := {{first second, {}}, computed[times[literal[first], literal[second]], literal[first second]]}
monomialProduct[{1, factors : {__}}, {1, otherFactors : {__}}] := With[{merged = factorProduct[factors, otherFactors]},
	{{1, First[merged]}, Last[merged]}
]
monomialProduct[{first_Integer, factors : {__}}, {second_Integer, {}}] := With[{swapped = monomialProduct[{second, {}}, {first, factors}]},
	{First[swapped], transitive[multiplicationCommutativity[monomialTerm[{first, factors}], literal[second]], Last[swapped]]}
]
monomialProduct[{first_Integer, {}}, {second_Integer, factors : {__}}] := With[{product = productTerm[factors]},
	{{first second, factors}, chain[
		congruent[Function[hole, times[literal[first], hole]], coefficientShown[second, product]],
		symmetric[multiplicationAssociativity[literal[first], literal[second], product]],
		computed[times[times[literal[first], literal[second]], product], times[literal[first second], product]],
		coefficientHidden[first second, product]
	]}
]
monomialProduct[{first_Integer, factors : {__}}, {second_Integer, otherFactors : {__}}] := With[
	{product = productTerm[factors], otherProduct = productTerm[otherFactors], merged = factorProduct[factors, otherFactors]},
	{{first second, First[merged]}, chain[
		congruentBoth[times, coefficientShown[first, product], coefficientShown[second, otherProduct]],
		multiplicationAssociativity[literal[first], product, times[literal[second], otherProduct]],
		congruent[
			Function[hole, times[literal[first], hole]],
			leftCommutativity[times, multiplicationAssociativity, multiplicationCommutativity, product, literal[second], otherProduct]
		],
		symmetric[multiplicationAssociativity[literal[first], literal[second], times[product, otherProduct]]],
		computed[times[times[literal[first], literal[second]], times[product, otherProduct]], times[literal[first second], times[product, otherProduct]]],
		congruent[Function[hole, times[literal[first second], hole]], Last[merged]],
		coefficientHidden[first second, productTerm[First[merged]]]
	]}
]

(* c * product == the monomial's term, the coefficient 1 left out *)
coefficientHidden[1, product_] := multiplicationOneLeft[product]
coefficientHidden[coefficient_Integer, product_] := reflexive[times[literal[coefficient], product]]

(* {F, term[F1] * term[F2] == term[F]} for lists of factors: the factors of F1 inserted into F2 one at a
   time, the last first, the powers of an atom combined *)
factorProduct[{factor_}, second_List] := factorInsertion[factor, second]
factorProduct[{factor_, rest__}, second_List] := With[{inner = factorProduct[{rest}, second]},
	{outer = factorInsertion[factor, First[inner]]},
	{First[outer], chain[
		multiplicationAssociativity[factorTerm[factor], productTerm[{rest}], productTerm[second]],
		congruent[Function[hole, times[factorTerm[factor], hole]], Last[inner]],
		Last[outer]
	]}
]

factorInsertion[factor_, {next_, rest___}] := Which[
	First[factor] === First[next],
		With[{merged = likeFactorProduct[factor, next]},
			If[ {rest} === {},
				{{First[merged]}, Last[merged]},
				{{First[merged], rest}, transitive[
					symmetric[multiplicationAssociativity[factorTerm[factor], factorTerm[next], productTerm[{rest}]]],
					congruent[Function[hole, times[hole, productTerm[{rest}]]], Last[merged]]
				]}
			]
		],
	atomBeforeQ[First[factor], First[next]],
		{{factor, next, rest}, reflexive[times[factorTerm[factor], productTerm[{next, rest}]]]},
	{rest} === {},
		{{next, factor}, multiplicationCommutativity[factorTerm[factor], factorTerm[next]]},
	True,
		With[{inner = factorInsertion[factor, {rest}]},
			{Prepend[First[inner], next], transitive[
				leftCommutativity[times, multiplicationAssociativity, multiplicationCommutativity, factorTerm[factor], factorTerm[next], productTerm[{rest}]],
				congruent[Function[hole, times[factorTerm[next], hole]], Last[inner]]
			]}
		]
]

(* x^a * x^b == x^(a + b), with the exponent 1 shown first *)
likeFactorProduct[{atom_, first_Integer}, {atom_, second_Integer}] := {{atom, first + second}, chain[
	congruentBoth[times, exponentShown[atom, first], exponentShown[atom, second]],
	symmetric[powerAddition[atom, exponent[first], exponent[second]]],
	computed[power[atom, exponentSum[exponent[first], exponent[second]]], power[atom, exponent[first + second]]]
]}

exponentShown[atom_, 1] := symmetric[powerOne[atom]]
exponentShown[atom_, k_Integer] := reflexive[power[atom, exponent[k]]]
