(* ::Package:: *)

(* Tests for Library/Integers.wl: the integers as a quotient of pairs of natural numbers, their operations
   lifted from pairs, the laws of a commutative ring proved by the tactics, the arithmetic notation read as
   the integers' where the types say so, and "Induction" on a class. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

integers = TypeTheoryEnvironment["Integers"]


VerificationTest[
	{
		MatchQ[TypeTheoryCheck[integers], _Success],
		Information[integers, "Axioms"],
		Function[name, MatchQ[integers[name], TypeTheoryTheorem[__]]] /@ {
			"integerAdditionCommutativity", "integerAdditionAssociativity", "integerAdditionZero", "integerAdditionNegation",
			"integerMultiplicationCommutativity", "integerMultiplicationAssociativity", "integerMultiplicationOne", "integerDistributivity",
			"integerSubtractionNegation", "integerOfNaturalAddition", "integerOfNaturalMultiplication", "integerLessEqualReflexivity",
			"integerSquareNonnegative", "integerNonnegativeAddition", "integerNonnegativeScaling", "integerNonnegativeCancellation",
			"integerLessEqualOfDifference", "integerLessEqualOfMultiple", "integerOfNaturalLessEqual"
		}
	},
	{True, {"propositionalExtensionality", "quotientSoundness", "choice", ExpressionEvaluate}, ConstantArray[True, 19]},
	TestID -> "The-integers-and-their-laws-check"
]

VerificationTest[
	{
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Integers], Typed[y, Integers]}, x y + x - y], integers]],
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Integers], Typed[n, NonNegativeIntegers]}, n + x], integers]],
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Integers]}, -x <= 3], integers]],
		TypeTheoryType[TypeTheoryTerm[2 + 3, integers]],
		TypeTheoryType[TypeTheoryTerm[Typed[2 + 3, Integers], integers]]
	},
	{
		TypeTheoryTerm[Integers -> Integers -> Integers, integers],
		TypeTheoryTerm[Integers -> NonNegativeIntegers -> Integers, integers],
		TypeTheoryTerm[Integers -> TypeUniverse[0], integers],
		TypeTheoryTerm[NonNegativeIntegers, integers],
		TypeTheoryTerm[Integers, integers]
	},
	TestID -> "Arithmetic-is-the-integers'-where-the-types-say-so"
]

(* the classes of (2, 5) and (0, 3) are equal by the soundness of quotients, 2 + 3 and 0 + 5 being 5, but
   they are two representatives, not equal by computation *)
VerificationTest[
	{
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["quotientSoundness"["equalityReflexivity"[5]], integers], TypeTheoryTerm[Typed[2 - 5, Integers] == -3, integers]], _Success],
		DefinitionallyEqualQ[TypeTheoryTerm[Typed[2 - 5, Integers], integers], TypeTheoryTerm[Typed[-3, Integers], integers]]
	},
	{True, False},
	TestID -> "Integer-equations-hold-by-the-soundness-of-quotients"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, (x + y) - y == x], integers, {
		TypeTheoryTactic["Introduce", x, y],
		TypeTheoryTactic["Rewrite", "integerSubtractionNegation"],
		TypeTheoryTactic["Rewrite", "integerAdditionAssociativity"],
		TypeTheoryTactic["Rewrite", "integerAdditionNegation"],
		TypeTheoryTactic["Rewrite", "integerAdditionZero"]
	}]["Goals"],
	{},
	TestID -> "The-laws-rewrite-integer-terms"
]

(* a new law, proved the way the library proves its own *)
VerificationTest[
	With[
		{
			proof = TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, x (y z) == y (x z)], integers, {
				TypeTheoryTactic["Introduce", x, y, z],
				TypeTheoryTactic["Induction", x], TypeTheoryTactic["Introduce", p],
				TypeTheoryTactic["Induction", y], TypeTheoryTactic["Introduce", q],
				TypeTheoryTactic["Induction", z], TypeTheoryTactic["Introduce", s],
				TypeTheoryTactic["Apply", "quotientSoundness"],
				TypeTheoryTactic["Ring"]
			}]
		},
		{proof["Goals"], MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[integers, {TypeTheoryTheorem[IntegerLeftCommutativity, proof]}]], _Success]}
	],
	{{}, True},
	TestID -> "Induction-on-classes-proves-laws-of-the-integers"
]

VerificationTest[
	{
		Length[TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x == y, y == x]], integers, {
			TypeTheoryTactic["Introduce", x, y, h], TypeTheoryTactic["Induction", x]
		}]["Goals"]],
		First @ TypeTheoryProof[ForAll[{Typed[x, Integers]}, TypeUniverse[0]], integers, {TypeTheoryTactic["Introduce", x], TypeTheoryTactic["Induction", x]}]
	},
	{1, "QuotientEliminationIntoData"},
	TestID -> "Induction-on-a-class-proves-propositions-only"
]

(* equations of integers are decidable, by the Boolean comparison of the pairs *)
VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[Typed[2 - 5, Integers] == -3], integers]],
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[Typed[2 - 5, Integers] == 3], integers]],
		TypeTheoryProof[Typed[7 * (-3) + 21, Integers] == 0, integers, {TypeTheoryTactic["Decide"]}]["Goals"],
		MatchQ[integers["integerEqualityDecidable"], TypeTheoryDefinition[__]]
	},
	{TypeTheoryTerm["true", integers], TypeTheoryTerm["false", integers], {}, True},
	TestID -> "Equations-of-integers-are-decided-by-computation"
]

(* "Ring" over the integers: induction on each class, the soundness of quotients, "Ring" on the pairs *)
VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, (x - y) (x + y) == x x - y y], integers, {TypeTheoryTactic["Introduce", x, y], TypeTheoryTactic["Ring"]}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[x, Integers]}, x + (-x) == 0], integers, {TypeTheoryTactic["Introduce", x], TypeTheoryTactic["Ring"]}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[n, Naturals]}, 2 (x + n) - n == 2 x + n], integers, {TypeTheoryTactic["Introduce", x, n], TypeTheoryTactic["Ring"]}]["Goals"],
		First @ TypeTheoryProof[ForAll[{Typed[x, Integers]}, x - x == 1], integers, {TypeTheoryTactic["Introduce", x], TypeTheoryTactic["Ring"]}]
	},
	{{}, {}, {}, "NotRingEquation"},
	TestID -> "Ring-proves-the-identities-of-commutative-rings-over-the-integers"
]

(* a hypothesis that mentions an integer variable is not generalized into the goal of its classes *)
VerificationTest[
	TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, (x + y) (x - y) == x x - y y]], integers, {
		TypeTheoryTactic["Introduce", x, y, h],
		TypeTheoryTactic["Ring"]
	}]["Goals"],
	{},
	TestID -> "Ring-over-the-integers-leaves-other-hypotheses-aside"
]

VerificationTest[
	With[
		{
			scaled = TypeTheoryProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, Implies[a == b, a c - 3 == b c - 3]], integers, {
				TypeTheoryTactic["Introduce", a, b, c, h],
				TypeTheoryTactic["PolynomialReduce"]
			}],
			crossed = TypeTheoryProof[
				ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers], Typed[d, Integers]}, Implies[a d == c b, Implies[c == -a, a (b + d) == 0]]],
				integers,
				{TypeTheoryTactic["Introduce", a, b, c, d, h, k], TypeTheoryTactic["PolynomialReduce"]}
			]
		},
		{
			scaled["Goals"],
			crossed["Goals"],
			MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[integers, {TypeTheoryTheorem[ScaledEquation, scaled], TypeTheoryTheorem[CrossedEquation, crossed]}]], _Success],
			First @ TypeTheoryProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, Implies[a == b, a == b + 1]], integers, {
				TypeTheoryTactic["Introduce", a, b, h],
				TypeTheoryTactic["PolynomialReduce"]
			}]
		}
	],
	{{}, {}, True, "NoCombination"},
	TestID -> "PolynomialReduce-combines-equations-of-integers"
]

(* the order: squares and their sums are at least 0, a positive multiple is at least 0 only where the
   integer is, and an inequality of integers of natural numbers is one of the natural numbers *)
VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, 0 <= 3 (x x) + y y], integers, {
			TypeTheoryTactic["Introduce", x, y],
			TypeTheoryTactic["Exact", "integerNonnegativeAddition"["integerNonnegativeScaling"[3, "integerSquareNonnegative"[x]], "integerSquareNonnegative"[y]]]
		}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[0 <= 2 (y - x), x <= y]], integers, {
			TypeTheoryTactic["Introduce", x, y, h],
			TypeTheoryTactic["Exact", "integerLessEqualOfDifference"[x, y, "integerNonnegativeCancellation"[1, y - x, h]]]
		}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, Implies[Typed[m, Integers] <= n, m <= n]], integers, {
			TypeTheoryTactic["Introduce", m, n, h],
			TypeTheoryTactic["Exact", "integerOfNaturalLessEqual"[m, n, h]]
		}]["Goals"]
	},
	{{}, {}, {}},
	TestID -> "Squares-are-at-least-zero-and-give-inequalities"
]

(* x^n of an integer and a natural number is the integers' power, and shows as x^n *)
VerificationTest[
	{
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Integers]}, x^2 + 3 x^3], integers]],
		TypeTheoryType[TypeTheoryTerm[2^3, integers]],
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[Typed[(-2)^3, Integers] == -8], integers]],
		MatchQ[TypeTheoryTerm[Function[{Typed[x, Integers]}, x^2 + 3 x^3], integers], TypeTheoryTerm[Function[{Typed[y_, Integers]}, y_^2 + 3 y_^3], _]]
	},
	{
		TypeTheoryTerm[Integers -> Integers, integers],
		TypeTheoryTerm[NonNegativeIntegers, integers],
		TypeTheoryTerm["true", integers],
		True
	},
	TestID -> "Powers-of-integers"
]

(* "Ring" normalizes integer polynomials with the integers' laws: literals of opposite signs, cancelling
   monomials, powers, the integers of natural numbers and atoms that are no variables, with no induction
   on classes *)
VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[x, Integers]}, 3 x - 5 x + 2 - 7 == -2 x - 5], integers, {TypeTheoryTactic["Introduce", x], TypeTheoryTactic["Ring"]}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers]}, (x - y)^2 == x^2 - 2 x y + y^2], integers, {TypeTheoryTactic["Introduce", x, y], TypeTheoryTactic["Ring"]}]["Goals"],
		TypeTheoryProof[
			ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[x, Integers]}, (a + b)^2 - x == Typed[a^2, Integers] + 2 a b + b^2 - x],
			integers,
			{TypeTheoryTactic["Introduce", a, b, x], TypeTheoryTactic["Ring"]}
		]["Goals"],
		TypeTheoryProof[
			ForAll[{Typed[f, TypeSpecifier[{Integers} -> Integers]], Typed[x, Integers]}, (f[x] + 1)^2 == f[x]^2 + 2 f[x] + 1],
			integers,
			{TypeTheoryTactic["Introduce", f, x], TypeTheoryTactic["Ring"]}
		]["Goals"],
		FreeQ[
			TypeTheoryProof[ForAll[{Typed[x, Integers]}, (x + 1)^5 == x^5 + 5 x^4 + 10 x^3 + 10 x^2 + 5 x + 1], integers, {TypeTheoryTactic["Introduce", x], TypeTheoryTactic["Ring"]}]["Term"],
			QuotientInduction
		]
	},
	{{}, {}, {}, {}, True},
	TestID -> "Ring-normalizes-integer-polynomials-with-the-integers'-laws"
]

(* the order of the integers is decided, as their equality is: "integerLessEqualQ" computes the Boolean of x <= y on
   representing pairs, and the instance "integerLessEqualDecidable" lets "Decide" prove an order of literals, at once
   for a bound of a 64-bit integer, and not a false one *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		{
			TypeTheoryProof[TypeTheoryTerm[Typed[5, Integers] <= Typed[9223372036854775807, Integers], integers], {"Decide"}]["Goals"],
			TypeTheoryProof[TypeTheoryTerm[Typed[-3, Integers] <= Typed[2, Integers], integers], {"Decide"}]["Goals"],
			First /@ {NormalForm[TypeTheoryTerm["integerLessEqualQ"[Typed[-3, Integers], Typed[2, Integers]], integers]], NormalForm[TypeTheoryTerm["integerLessEqualQ"[Typed[3, Integers], Typed[-2, Integers]], integers]]},
			FailureQ[TypeTheoryProof[TypeTheoryTerm[Typed[3, Integers] <= Typed[-2, Integers], integers], {"Decide"}]]
		}
	],
	{{}, {}, {"true", "false"}, True},
	TestID -> "The-order-of-the-integers-is-decided"
]

(* the quotient and the remainder of natural numbers compute on literals as Quotient and Mod, and by a 0 divisor give 0
   and the dividend; their definitions are the role equations, so the registration is checked and trusts nothing *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		{
			First[NormalForm[TypeTheoryTerm[{Quotient[17, 5], Mod[17, 5], Quotient[7, 0], Mod[7, 0], Quotient[0, 5], Quotient[9223372040037250500, 2], Mod[18446744073709551617, 3]}, integers]]],
			TypeTheoryAxiomClosure[TypeTheoryTerm[Quotient[17, 5], integers]],
			FailureQ[TypeTheoryProof[ForAll[{Typed[s, NonNegativeIntegers]}, Quotient[0, s] == 0 && Mod[0, s] == 0], integers, {"Introduce"[s], "Constructor", "Reflexivity", "Reflexivity"}]],
			DefinitionallyEqualQ[TypeTheoryType[TypeTheoryTerm[Quotient, integers]], TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers, integers]]
		}
	],
	{{3, 2, 0, 7, 0, 4611686020018625250, 2}, <||>, False, True},
	TestID -> "Quotient-and-Mod-of-natural-numbers-compute-and-are-checked"
]

(* Quotient and Mod of integers are the Wolfram Language's, rounded down and of the divisor's sign, at every sign of the
   dividend and the divisor; by 0 they give 0 and the dividend. Quotient of natural
   numbers stays the natural numbers' *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"], grid = Flatten[Table[{x, y}, {x, -5, 5}, {y, -3, 3}], 1]},
		{
			TypeTheoryExpression[NormalForm[TypeTheoryTerm[
				Evaluate[Map[Function[xy, {"integerQuotient"[Typed[First[xy], Integers], Typed[Last[xy], Integers]], "integerMod"[Typed[First[xy], Integers], Typed[Last[xy], Integers]]}], grid]],
				integers
			]]] === Map[Function[xy, If[Last[xy] == 0, {0, First[xy]}, {Quotient @@ xy, Mod @@ xy}]], grid],
			DefinitionallyEqualQ[TypeTheoryType[TypeTheoryTerm[Typed[x, Integers] |-> Quotient[x, 2], integers]], TypeTheoryTerm[Integers -> Integers, integers]],
			DefinitionallyEqualQ[TypeTheoryType[TypeTheoryTerm[Typed[n, NonNegativeIntegers] |-> Quotient[n, 2], integers]], TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers, integers]],
			FailureQ[TypeTheoryProof[Quotient[-9223372036854775809, 2] == -4611686018427387905, integers, {"Decide"}]]
		}
	],
	{True, True, True, False},
	TestID -> "Quotient-and-Mod-of-integers-are-the-Wolfram-Languages"
]

(* Quotient and Mod of integers at the machine edges, ±2^63 and ±(2^63 - 1) by ±1, ±2 and large divisors up to 2^64,
   and at 40 pairs of random signs and magnitudes up to 2^64, are the Wolfram Language's *)
VerificationTest[
	With[
		{
			integers = TypeTheoryEnvironment["Integers"],
			grid = Join[
				Tuples[{{0, 1, -1, 2^63 - 1, -(2^63 - 1), 2^63, -2^63}, {1, -1, 2, -2, 2^62 + 3, -(2^62 + 3), 2^63 - 1, -(2^63 - 1), 2^63, -2^63, 2^64 - 1, -(2^64 - 1)}}],
				BlockRandom[
					Table[{RandomChoice[{-1, 1}] RandomInteger[2^RandomInteger[{1, 64}]], RandomChoice[{-1, 1}] (1 + RandomInteger[2^RandomInteger[{0, 64}]])}, 40],
					RandomSeeding -> 20261108
				]
			]
		},
		TypeTheoryExpression[NormalForm[TypeTheoryTerm[
			Evaluate[Map[Function[xy, {"integerQuotient"[Typed[First[xy], Integers], Typed[Last[xy], Integers]], "integerMod"[Typed[First[xy], Integers], Typed[Last[xy], Integers]]}], grid]],
			integers
		]]] === Map[Function[xy, {Quotient @@ xy, Mod @@ xy}], grid]
	],
	True,
	TestID -> "Quotient-and-Mod-of-integers-at-the-machine-edges-and-large-random-values"
]


(* A product of integers uses each factor twice, a class of pairs: (a, b) (c, d) is (a c + b d, a d + b c). The kernel's
   check that a product of 64 literals nested to the left is its literal takes a fraction of a second, where each factor
   once doubled it (scripts/product_chain_timing.wls). *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		Replace[
			ToExpression["{" <> StringJoin[Table["(", {63}], "Typed[1, Integers]", Table[" * " <> ToString[j] <> ")", {j, 2, 64}]] <> ", Typed[" <> ToString[64!] <> ", Integers]}", InputForm, HoldComplete],
			HoldComplete[{product_, literal_}] :> TimeConstrained[DefinitionallyEqualQ[TypeTheoryTerm[product, integers], TypeTheoryTerm[literal, integers]], 30, "slow"]
		]
	],
	True,
	TestID -> "A-product-of-64-integer-literals-is-its-literal-in-a-fraction-of-a-second"
]

(* Table[-2 + k^2, {k, 0, 4}] as a map over its indices. The positive entries on the left
   are represented by pairs with both components nonzero, unlike the literals on the right. *)
VerificationTest[
	{
		TypeTheoryProof[
			Map[Function[{Typed[k, Naturals]}, -2 + k^2], {0, 1, 2, 3, 4}] == {-2, -1, 2, 7, 14},
			integers, {"Decide"}
		]["Goals"],
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[{-2, -2 + 4} == {-2, 3}], integers]]
	},
	{{}, TypeTheoryTerm["false", integers]},
	TestID -> "List-equality-uses-the-decisions-for-integers-even-for-different-representatives"
]
