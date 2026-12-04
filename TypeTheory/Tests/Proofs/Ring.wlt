(* ::Package:: *)

(* Tests for Proofs/Ring.wl: the tactic "Ring" proves equations of natural numbers that hold in every
   commutative semiring, with proofs from the prelude's laws that the kernel checks again when they are
   declared, and refuses the equations that do not. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

(* the variables introduced, then "Ring" *)
SetAttributes[ringProof, HoldFirst]
ringProof[statement_, variables_List] := With[{introduce = TypeTheoryTactic @@ Prepend[variables, "Introduce"]},
	TypeTheoryProof[statement, prelude, {introduce, TypeTheoryTactic["Ring"]}]
]


VerificationTest[
	With[
		{
			square = ringProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, (a + b)^2 == a^2 + 2 a b + b^2], {a, b}],
			cube = ringProof[ForAll[{Typed[x, NonNegativeIntegers]}, (x + 1)^3 == x^3 + 3 x^2 + 3 x + 1], {x}],
			brahmagupta = ringProof[
				ForAll[
					{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
					(a^2 + b^2) (c^2 + d^2) + 2 a b c d == (a c + b d)^2 + (a d)^2 + (b c)^2
				],
				{a, b, c, d}
			]
		},
		{
			square["Goals"],
			cube["Goals"],
			brahmagupta["Goals"],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[Square, square], TypeTheoryTheorem[Cube, cube], TypeTheoryTheorem[Brahmagupta, brahmagupta]}]],
				_Success
			]
		}
	],
	{{}, {}, {}, True},
	TestID -> "Ring-proves-polynomial-identities-that-the-kernel-checks"
]

VerificationTest[
	{
		ringProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, a b + b == b (a + 1)], {a, b}]["Goals"],
		ringProof[ForAll[{Typed[n, NonNegativeIntegers]}, "successor"[n] * 2 == 2 n + 2], {n}]["Goals"],
		TypeTheoryProof[2^10 + 3 * 4 == 1036, prelude, {TypeTheoryTactic["Ring"]}]["Goals"],
		ringProof[ForAll[{Typed[a, NonNegativeIntegers]}, a^0 + 0 a + a 1 == a + 1], {a}]["Goals"]
	},
	{{}, {}, {}, {}},
	TestID -> "Ring-handles-successors-literals-and-the-units"
]

VerificationTest[
	ringProof[
		ForAll[{Typed[l, {NonNegativeIntegers}], Typed[m, {NonNegativeIntegers}]}, (Length[l] + Length[m])^2 == Length[m]^2 + 2 Length[l] Length[m] + Length[l]^2],
		{l, m}
	]["Goals"],
	{},
	TestID -> "Ring-treats-other-terms-as-atoms"
]

VerificationTest[
	First /@ {
		ringProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, (a + b)^2 == a^2 + b^2], {a, b}],
		ringProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, (a - b) + b == a], {a, b}],
		TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers]}, a <= a + 1], prelude, {TypeTheoryTactic["Introduce", a], TypeTheoryTactic["Ring"]}]
	},
	{"NotRingEquation", "NotRingEquation", "EquationExpected"},
	TestID -> "Ring-refuses-what-does-not-hold-in-every-commutative-semiring"
]

VerificationTest[
	With[
		{
			product = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers]}, Implies[y == z, x y + 3 == x z + 3]], prelude, {
				TypeTheoryTactic["Introduce", x, y, z, h],
				TypeTheoryTactic["PolynomialReduce"]
			}],
			system = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x + y == 10, Implies[x == 2 y + 1, x y == 21]]], prelude, {
				TypeTheoryTactic["Introduce", x, y, h, k],
				TypeTheoryTactic["PolynomialReduce"]
			}]
		},
		{
			product["Goals"],
			system["Goals"],
			MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[ProductOfEquals, product], TypeTheoryTheorem[SolvedSystem, system]}]], _Success]
		}
	],
	{{}, {}, True},
	TestID -> "PolynomialReduce-combines-the-hypotheses-into-the-goal"
]

VerificationTest[
	First @ TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x == y, x == y + 1]], prelude, {
		TypeTheoryTactic["Introduce", x, y, h],
		TypeTheoryTactic["PolynomialReduce"]
	}],
	"NoCombination",
	TestID -> "PolynomialReduce-fails-where-no-combination-gives-the-goal"
]

(* in the rationals, from the equations of rationals among the hypotheses, with integer cofactors: -1 for the negations,
   and a product of two hypotheses; a goal no combination gives fails, and the kernel checks each proof *)
VerificationTest[
	With[{rationals = TypeTheoryEnvironment["Rationals"]},
		{
			TypeTheoryProof[ForAll[{Typed[q, Rationals], Typed[c, Rationals], Typed[u, Rationals], Typed[v, Rationals]}, Implies[q c == u v, (-q) c == (-u) v]], rationals, {
				"Introduce"[q, c, u, v, h], "PolynomialReduce"
			}]["Goals"],
			TypeTheoryProof[ForAll[{Typed[x, Rationals], Typed[y, Rationals], Typed[z, Rationals]}, Implies[x == y + 1, Implies[z == 2 y, x z == z y + 2 y]]], rationals, {
				"Introduce"[x, y, z, h, k], "PolynomialReduce"
			}]["Goals"],
			First @ TypeTheoryProof[ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies[x == y, x == y + 1]], rationals, {
				"Introduce"[x, y, h], "PolynomialReduce"
			}]
		}
	],
	{{}, {}, "NoCombination"},
	TestID -> "PolynomialReduce-in-the-rationals-combines-their-equations"
]

(* among many atoms the search for cofactors stays small: the monomials of degree 3 in 13 atoms are made degree by
   degree, 560 of them, where the tuples of exponents filtered by their total were 4^13, 67 million, and filled memory *)
VerificationTest[
	MemoryConstrained[
		First @ TypeTheoryProof[
			ForAll[
				{
					Typed[x1, NonNegativeIntegers], Typed[x2, NonNegativeIntegers], Typed[x3, NonNegativeIntegers], Typed[x4, NonNegativeIntegers], Typed[x5, NonNegativeIntegers],
					Typed[x6, NonNegativeIntegers], Typed[x7, NonNegativeIntegers], Typed[x8, NonNegativeIntegers], Typed[x9, NonNegativeIntegers], Typed[x10, NonNegativeIntegers],
					Typed[x11, NonNegativeIntegers], Typed[x12, NonNegativeIntegers], Typed[x13, NonNegativeIntegers]
				},
				Implies[x1 == x2 x3, Implies[x4 == x5 x6, Implies[x7 == x8 x9, Implies[x10 == x11 x12, x1 x4 x7 == x13 + 1]]]]
			],
			prelude,
			{
				TypeTheoryTactic["Introduce", x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, h1, h2, h3, h4],
				TypeTheoryTactic["PolynomialReduce"]
			}
		],
		10^9,
		"OutOfMemory"
	],
	"NoCombination",
	TestID -> "PolynomialReduce-among-many-atoms-stays-within-memory"
]

(* the term of a finished proof written out and read again checks against the statement: an implicit argument that the
   term read back has lost, and that no elaboration finds, fails here and not where the term is used *)
readBackChecks[proof_] := MatchQ[TypeTheoryCheck[ToExpression[ToString[proof["Term"], InputForm]], proof["Statement"]], _Success]

VerificationTest[
	With[
		{
			bound = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[2 x + 3 y <= 12, Implies[4 <= x, y <= 1]]], prelude, {
				TypeTheoryTactic["Introduce", x, y, h, k],
				TypeTheoryTactic["LinearArithmetic"]
			}],
			equation = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x <= y, Implies[y <= x, x == y]]], prelude, {
				TypeTheoryTactic["Introduce", x, y, h, k],
				TypeTheoryTactic["LinearArithmetic"]
			}],
			contradiction = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x < y, Implies[y < x + 1, False]]], prelude, {
				TypeTheoryTactic["Introduce", x, y, h, k],
				TypeTheoryTactic["LinearArithmetic"]
			}],
			nonnegative = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers]}, Implies[x + 2 y <= z, x <= z]], prelude, {
				TypeTheoryTactic["Introduce", x, y, z, h],
				TypeTheoryTactic["LinearArithmetic"]
			}]
		},
		{
			bound["Goals"],
			equation["Goals"],
			contradiction["Goals"],
			nonnegative["Goals"],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[prelude, {
					TypeTheoryTheorem[Bound, bound],
					TypeTheoryTheorem[EquationFromBounds, equation],
					TypeTheoryTheorem[NoNumberBetween, contradiction],
					TypeTheoryTheorem[DroppedTerm, nonnegative]
				}]],
				_Success
			],
			readBackChecks /@ {bound, equation, contradiction, nonnegative}
		}
	],
	{{}, {}, {}, {}, True, {True, True, True, True}},
	TestID -> "LinearArithmetic-combines-inequalities-with-multipliers-the-kernel-checks"
]

VerificationTest[
	First /@ {
		TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x <= y, y <= x]], prelude, {
			TypeTheoryTactic["Introduce", x, y, h],
			TypeTheoryTactic["LinearArithmetic"]
		}],
		TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers]}, x <= x x + 1], prelude, {TypeTheoryTactic["Introduce", x], TypeTheoryTactic["LinearArithmetic"]}]
	},
	{"NoLinearCombination", "NoLinearCombination"},
	TestID -> "LinearArithmetic-fails-where-the-goal-does-not-follow-linearly"
]

(* In the rationals "Ring" builds the normal forms of rationals from the rationals' own laws: an identity in four
   variables, which by the classes of pairs is one of twelve natural numbers, is proved at once; a term that is no sum
   or product is an atom, as an inverse is; numbers of opposite signs add; the rational of an integer's sum is the sum
   of the rationals. The kernel checks each proof when it is declared. An equation that holds by the arithmetic of
   fractions is left to the classes of pairs, and one that does not hold is refused. *)
VerificationTest[
	Module[{rationals = TypeTheoryEnvironment["Rationals"], prove, proofs},
		prove[statement_, variables_Integer : 4] := TypeTheoryProof[statement, rationals, Append[ConstantArray[TypeTheoryTactic["Introduce"], variables], TypeTheoryTactic["Ring"]]];
		proofs = {
			prove[TypeTheoryTerm[ForAll[{Typed[a, Rationals], Typed[b, Rationals], Typed[c, Rationals], Typed[d, Rationals]}, (a + b) (c + d) == a c + a d + b c + b d], rationals]],
			prove[TypeTheoryTerm[ForAll[{Typed[a, Rationals], Typed[b, Rationals], Typed[c, Rationals], Typed[d, Rationals]}, (a - b)^3 + c - c == a^3 - 3 a^2 b + 3 a b^2 - b^3 + 0 d], rationals]],
			prove[TypeTheoryTerm[ForAll[{Typed[a, Rationals], Typed[b, Rationals], Typed[c, Rationals], Typed[d, Rationals]}, "rationalInverse"[a] + b + 2 c - 5 c == b - 3 c + "rationalInverse"[a] + 0 d], rationals]],
			prove[TypeTheoryTerm[ForAll[{Typed[m, Integers], Typed[n, Integers], Typed[c, Rationals], Typed[d, Rationals]}, "rationalOfInteger"[m n - m] + c == "rationalOfInteger"[m] ("rationalOfInteger"[n] - 1) + c + 0 d], rationals]],
			prove[TypeTheoryTerm[ForAll[{Typed[a, Rationals]}, Typed[1/2, Rationals] a + Typed[1/2, Rationals] a == a], rationals], 1],
			prove[TypeTheoryTerm[ForAll[{Typed[a, Rationals], Typed[b, Rationals], Typed[c, Rationals], Typed[d, Rationals]}, 2 a + b + c + d == 3 a + b + c + d], rationals]]
		};
		{
			Map[Function[proof, If[FailureQ[proof], proof["Tag"], proof["Goals"]]], proofs],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[rationals, MapIndexed[Function[{proof, index}, TypeTheoryTheorem @@ {"ringOfRationals" <> ToString[First[index]], proof}], Take[proofs, 5]]]],
				_Success
			]
		}
	],
	{{{}, {}, {}, {}, {}, "NotRingEquation"}, True},
	TimeConstraint -> 300,
	TestID -> "Ring-proves-equations-of-rationals-from-the-rationals-laws"
]

(* An equation of rationals written with the operations of the rings and variables alone, which the normal forms do not
   prove, is refused at once: the classes of pairs of its four variables, twelve natural numbers, took 2.4 GB to refuse
   it. One with a constant whose definition is a fraction is still left to the classes, which prove it. *)
VerificationTest[
	Module[{rationals = TypeTheoryEnvironment["Rationals"], extended},
		extended = TypeTheoryEnvironment[rationals, {TypeTheoryDefinition["half", Typed[1/2, Rationals]]}];
		{
			MemoryConstrained[
				TypeTheoryProof[
					TypeTheoryTerm[ForAll[{Typed[a, Rationals], Typed[b, Rationals], Typed[c, Rationals], Typed[d, Rationals]}, 2 a + b + c + d == 3 a + b + c + d], rationals],
					rationals,
					Append[ConstantArray[TypeTheoryTactic["Introduce"], 4], TypeTheoryTactic["Ring"]]
				]["Tag"],
				200000000,
				"more than 200 MB"
			],
			TypeTheoryProof[TypeTheoryTerm[ForAll[{Typed[a, Rationals]}, "half" a + "half" a == a], extended], extended, {TypeTheoryTactic["Introduce"], TypeTheoryTactic["Ring"]}]["Goals"],
			TypeTheoryProof[
				TypeTheoryTerm[ForAll[{Typed[a, Rationals]}, Typed[1/2, Rationals] a + Typed[1/3, Rationals] a == a], rationals],
				rationals,
				{TypeTheoryTactic["Introduce"], TypeTheoryTactic["Ring"]}
			]["Tag"]
		}
	],
	{"NotRingEquation", {}, "NotRingEquation"},
	TestID -> "Ring-refuses-an-equation-of-rationals-without-a-fraction-at-once"
]

(* inequalities of natural numbers alone, with no atom for the multipliers to cancel: the multipliers are the unknowns,
   never variables of the polynomial (CoefficientRules with no variables took them for variables, and found nothing) *)
VerificationTest[
	{
		TypeTheoryProof[0 <= Typed[971, NonNegativeIntegers], prelude, {TypeTheoryTactic["LinearArithmetic"]}]["Goals"],
		TypeTheoryProof[Implies[Typed[3, NonNegativeIntegers] <= 2, False], prelude, {TypeTheoryTactic["Introduce", h], TypeTheoryTactic["LinearArithmetic"]}]["Goals"],
		TypeTheoryProof[Typed[3, NonNegativeIntegers] <= 2, prelude, {TypeTheoryTactic["LinearArithmetic"]}]["Tag"]
	},
	{{}, {}, "NoLinearCombination"},
	TestID -> "Linear-arithmetic-decides-inequalities-of-natural-numbers-alone"
]


(* the multipliers are the smallest: with a large literal among the hypotheses and atoms that do not reduce, as the
   length of a list, the certificate scales nothing, where FindInstance's first instance gave multipliers near three
   times the literal, a product the kernel unfolds one unit at a time and gave up on (RecursionLimit) *)
VerificationTest[
	With[
		{
			bounded = TypeTheoryProof[
				ForAll[{Typed[A, TypeUniverse[1]], Typed[m, {A}], Typed[l, {A}]},
					Implies[Length[m] <= Length[l], Implies[Length[l] < 9223372036854775808, Length[m] < 9223372036854775808]]],
				prelude,
				{TypeTheoryTactic["Introduce", A, m, l, h, k], TypeTheoryTactic["LinearArithmetic"]}
			]
		},
		{
			bounded["Goals"],
			FreeQ[bounded["Term"], "multiplicationMonotonicity"],
			MatchQ[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[ShorterListBound, bounded]}], _TypeTheoryEnvironment],
			readBackChecks[bounded]
		}
	],
	{{}, True, True, True},
	TestID -> "LinearArithmetic-takes-the-smallest-multipliers-so-a-large-bound-checks"
]

(* the multipliers of a certificate found elsewhere: from x + 1 <= y and y <= x, 1 and 1 add to the constant 1, and
   the proof of False they make is the kernel's to check; multipliers that leave a variable, or a negative one, give
   none *)
VerificationTest[
	With[
		{
			x = WolframInstitute`TypeTheory`PackageScope`freeVariable[9201],
			y = WolframInstitute`TypeTheory`PackageScope`freeVariable[9202],
			naturalsType = WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[NonNegativeIntegers], {}],
			lessEqualConstant = WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[LessEqual], {}],
			plusConstant = WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Plus], {}]
		},
		With[{successor = WolframInstitute`TypeTheory`PackageScope`makeApplication[plusConstant, {x, WolframInstitute`TypeTheory`PackageScope`naturalLiteral[1]}]},
			With[
				{
					context = <|
						9201 -> <|"Name" -> HoldComplete["x"], "Type" -> naturalsType, "Binder" -> "Explicit"|>,
						9202 -> <|"Name" -> HoldComplete["y"], "Type" -> naturalsType, "Binder" -> "Explicit"|>,
						9203 -> <|"Name" -> HoldComplete["h1"], "Type" -> WolframInstitute`TypeTheory`PackageScope`makeApplication[lessEqualConstant, {successor, y}], "Binder" -> "Explicit"|>,
						9204 -> <|"Name" -> HoldComplete["h2"], "Type" -> WolframInstitute`TypeTheory`PackageScope`makeApplication[lessEqualConstant, {y, x}], "Binder" -> "Explicit"|>
					|>,
					inequalities = {{successor, y, WolframInstitute`TypeTheory`PackageScope`freeVariable[9203]}, {y, x, WolframInstitute`TypeTheory`PackageScope`freeVariable[9204]}}
				},
				{
					WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
						prelude,
						context,
						WolframInstitute`TypeTheory`PackageScope`inferType[prelude, context, WolframInstitute`TypeTheory`PackageScope`ringContradictionCertificate[inequalities, {1, 1}]],
						WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[False], {}]
					]],
					WolframInstitute`TypeTheory`PackageScope`ringContradictionCertificate[inequalities, {1, 0}],
					WolframInstitute`TypeTheory`PackageScope`ringContradictionCertificate[inequalities, {2, 1}],
					WolframInstitute`TypeTheory`PackageScope`ringContradictionCertificate[inequalities, {-1, 1}]
				}
			]
		]
	],
	{True, None, None, None},
	TestID -> "LinearArithmetic-checks-the-multipliers-of-a-given-certificate"
]


(* a prover's certificate: the natural numbers and the facts are free variables v1, v2, ... of a context, and the
   certificate checks where the proof it gives has the type False there *)
certificateNaturals = WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[NonNegativeIntegers], {}]
certificateVariable[k_Integer] := WolframInstitute`TypeTheory`PackageScope`freeVariable[9300 + k]
certificateLiteral[n_Integer] := WolframInstitute`TypeTheory`PackageScope`naturalLiteral[n]
certificateApply[name_HoldComplete, arguments_List] :=
	WolframInstitute`TypeTheory`PackageScope`makeApplication[WolframInstitute`TypeTheory`PackageScope`constantReference[name, {}], arguments]
certificateEquation[a_, b_] := WolframInstitute`TypeTheory`PackageScope`makeApplication[
	WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Equal], {1}],
	{certificateNaturals, a, b}
]
certificateRefutesQ[types_Association, facts_Association, steps_List] := With[
	{
		proof = WolframInstitute`TypeTheory`PackageScope`ringCertificateContradiction[facts, steps],
		context = Association[KeyValueMap[
			Function[{k, type}, 9300 + k -> <|"Name" -> HoldComplete["v" <> IntegerString[k]], "Type" -> type, "Binder" -> "Explicit"|>],
			types
		]]
	},
	proof =!= None && TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
		prelude,
		context,
		WolframInstitute`TypeTheory`PackageScope`inferType[prelude, context, proof],
		WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[False], {}]
	]]]
]

(* ATP's certificates of two lemmas, read from the TSTP text: the shifted lemma, -z > 0 cut to -z - 1 >= 0 and added to
   y - 1 >= 0 and z + 1 - y = 0, and power_monotone's, whose product of B >= 0 and C - 1 >= 0 is the product of two
   inequalities, by induction on the proof of the second *)
VerificationTest[
	With[
		{
			z = certificateVariable[1],
			y = certificateVariable[2],
			a = certificateVariable[11],
			b = certificateVariable[12],
			c = certificateVariable[13],
			certificate = Function[text, First[WolframInstitute`TypeTheory`PackageScope`tstpDerivation[text]]["Certificate"]]
		},
		{
			certificateRefutesQ[
				<|
					1 -> certificateNaturals,
					2 -> certificateNaturals,
					3 -> certificateApply[HoldComplete[Less], {z, certificateLiteral[0]}],
					4 -> certificateApply[HoldComplete[LessEqual], {certificateLiteral[1], y}],
					5 -> certificateEquation[certificateApply[HoldComplete[Plus], {z, certificateLiteral[1]}], y]
				|>,
				<|
					"h1" -> {"Less", z, certificateLiteral[0], certificateVariable[3]},
					"h2" -> {"LessEqual", certificateLiteral[1], y, certificateVariable[4]},
					"h3" -> {"Equal", certificateApply[HoldComplete[Plus], {z, certificateLiteral[1]}], y, certificateVariable[5]}
				|>,
				certificate["tff(tv3, plain, (~ $less(g(f(sk_Y)), 0) | $less(sk_Y, 1) | $sum(g(f(sk_Y)), 1) != sk_Y), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), sum([c1:1, h2:1, h3:1], -1)])]))."]
			],
			certificateRefutesQ[
				<|
					11 -> certificateNaturals,
					12 -> certificateNaturals,
					13 -> certificateNaturals,
					14 -> certificateApply[HoldComplete[Less], {a, b}],
					15 -> certificateApply[HoldComplete[LessEqual], {certificateLiteral[0], b}],
					16 -> certificateEquation[a, certificateApply[HoldComplete[Times], {b, c}]],
					17 -> certificateApply[HoldComplete[LessEqual], {certificateLiteral[1], c}]
				|>,
				<|
					"h1" -> {"Less", a, b, certificateVariable[14]},
					"h2" -> {"LessEqual", certificateLiteral[0], b, certificateVariable[15]},
					"h3" -> {"Equal", a, certificateApply[HoldComplete[Times], {b, c}], certificateVariable[16]},
					"h4" -> {"LessEqual", certificateLiteral[1], c, certificateVariable[17]}
				|>,
				certificate["tff(tv3, plain, (~ $less(pw(2, sk_Y), pw(2, sk_X)) | $less(pw(2, sk_X), 0) | pw(2, sk_Y) != $product(pw(2, sk_X), pw(2, $sum($uminus(sk_X), sk_Y))) | $less(pw(2, $sum($uminus(sk_X), sk_Y)), 1)), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), product(p1, h2, h4), sum([c1:1, h3:1, p1:1], -1)])]))."]
			]
		}
	],
	{True, True},
	TestID -> "Certificate-checks-the-lemmas-of-ATP's-proofs-read-from-TSTP"
]

(* antisymmetry gives b == a from a <= b and b <= a, and its product with t the equation (b - a) t = 0 that refutes
   a t < b t; (x - y)^2 >= 0, the square of y <= x or of x <= y, refutes x^2 + y^2 < 2 x y; and the product of a < b and
   c < d is > 0, which refutes (b - a) (d - c) <= 0 *)
VerificationTest[
	With[
		{
			a = certificateVariable[1],
			b = certificateVariable[2],
			t = certificateVariable[3],
			x = certificateVariable[11],
			y = certificateVariable[12],
			c = certificateVariable[23],
			d = certificateVariable[24],
			times = Function[{p, q}, certificateApply[HoldComplete[Times], {p, q}]],
			plus = Function[{p, q}, certificateApply[HoldComplete[Plus], {p, q}]]
		},
		{
			certificateRefutesQ[
				<|
					1 -> certificateNaturals,
					2 -> certificateNaturals,
					3 -> certificateNaturals,
					4 -> certificateApply[HoldComplete[LessEqual], {a, b}],
					5 -> certificateApply[HoldComplete[LessEqual], {b, a}],
					6 -> certificateApply[HoldComplete[Less], {times[a, t], times[b, t]}]
				|>,
				<|
					"h1" -> {"LessEqual", a, b, certificateVariable[4]},
					"h2" -> {"LessEqual", b, a, certificateVariable[5]},
					"h3" -> {"Less", times[a, t], times[b, t], certificateVariable[6]}
				|>,
				{{"Antisymmetry", "a1", "h1", "h2"}, {"Product", "q1", "a1", {"Term", {t, certificateLiteral[0]}}}, {"Sum", {{"h3", 1}, {"q1", -1}}, 0}}
			],
			certificateRefutesQ[
				<|
					11 -> certificateNaturals,
					12 -> certificateNaturals,
					13 -> certificateApply[HoldComplete[Less], {plus[times[x, x], times[y, y]], times[certificateLiteral[2], times[x, y]]}]
				|>,
				<|"h1" -> {"Less", plus[times[x, x], times[y, y]], times[certificateLiteral[2], times[x, y]], certificateVariable[13]}|>,
				{{"Square", "s1", {x, y}}, {"Sum", {{"s1", 1}, {"h1", 1}}, 0}}
			],
			certificateRefutesQ[
				<|
					1 -> certificateNaturals,
					2 -> certificateNaturals,
					23 -> certificateNaturals,
					24 -> certificateNaturals,
					25 -> certificateApply[HoldComplete[Less], {a, b}],
					26 -> certificateApply[HoldComplete[Less], {c, d}],
					27 -> certificateApply[HoldComplete[LessEqual], {plus[times[b, d], times[a, c]], plus[times[a, d], times[b, c]]}]
				|>,
				<|
					"h1" -> {"Less", a, b, certificateVariable[25]},
					"h2" -> {"Less", c, d, certificateVariable[26]},
					"h3" -> {"LessEqual", plus[times[b, d], times[a, c]], plus[times[a, d], times[b, c]], certificateVariable[27]}
				|>,
				{{"Product", "p1", "h1", "h2"}, {"Sum", {{"p1", 1}, {"h3", 1}}, 0}}
			]
		}
	],
	{True, True, True},
	TestID -> "Certificate-checks-antisymmetry-squares-and-products"
]

(* identity and complementary literals are whole certificates; a sum that leaves a variable, a cut of a fact >= 0, a
   term times an inequality and an identity of two polynomials give none *)
VerificationTest[
	With[
		{
			x = certificateVariable[1],
			y = certificateVariable[2],
			plus = Function[{p, q}, certificateApply[HoldComplete[Plus], {p, q}]],
			order = certificateApply[HoldComplete[LessEqual], {certificateVariable[1], certificateVariable[2]}]
		},
		{
			types = <|
				1 -> certificateNaturals,
				2 -> certificateNaturals,
				3 -> certificateApply[HoldComplete[Not], {certificateEquation[plus[x, y], plus[y, x]]}],
				4 -> order,
				5 -> certificateApply[HoldComplete[Not], {order}],
				6 -> certificateApply[HoldComplete[Less], {x, y}],
				7 -> certificateApply[HoldComplete[LessEqual], {y, x}],
				8 -> certificateApply[HoldComplete[Not], {certificateEquation[plus[x, certificateLiteral[1]], x]}]
			|>,
			facts = <|
				"h1" -> {"Unequal", plus[x, y], plus[y, x], certificateVariable[3]},
				"h2" -> {"Holds", order, certificateVariable[4]},
				"h3" -> {"Fails", order, certificateVariable[5]},
				"h4" -> {"Less", x, y, certificateVariable[6]},
				"h5" -> {"LessEqual", y, x, certificateVariable[7]},
				"h6" -> {"Unequal", plus[x, certificateLiteral[1]], x, certificateVariable[8]}
			|>
		},
		{
			certificateRefutesQ[types, facts, {{"Identity", "h1"}}],
			certificateRefutesQ[types, facts, {{"Complementary", "h3", "h2"}}],
			certificateRefutesQ[types, facts, {{"Complementary", "h4", "h5"}}],
			certificateRefutesQ[types, facts, {{"Sum", {{"h4", 1}, {"h5", 2}}, -1}}],
			certificateRefutesQ[types, facts, {{"Cut", "c1", {{"h5", 1}}, 1}, {"Sum", {{"c1", 1}, {"h4", 1}}, -1}}],
			certificateRefutesQ[types, facts, {{"Product", "p1", "h5", {"Term", {x, certificateLiteral[0]}}}, {"Sum", {{"p1", 1}}, -1}}],
			certificateRefutesQ[types, facts, {{"Identity", "h6"}}]
		}
	],
	{True, True, True, False, False, False, False},
	TestID -> "Certificate-checks-whole-certificates-and-refuses-steps-that-do-not-follow"
]

(* the clause a certificate proves, l1 || (l2 || ...), by double negation from the refutation of the negated literals:
   the shifted lemma ~(z < 0) || y < 1 || z + 1 != y, whose negations are turned around into z < 0, 1 <= y and
   z + 1 == y; two literals of one proposition about the Booleans with opposite signs; and a certificate that does not
   refute the negations, which proves nothing *)
VerificationTest[
	With[
		{
			z = certificateVariable[1],
			y = certificateVariable[2],
			b = certificateVariable[3],
			not = Function[p, certificateApply[HoldComplete[Not], {p}]],
			booleanTrue = WolframInstitute`TypeTheory`PackageScope`makeApplication[
				WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Equal], {1}],
				{
					WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Booleans], {}],
					certificateVariable[3],
					WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete["true"], {}]
				}
			],
			shifted = First[WolframInstitute`TypeTheory`PackageScope`tstpDerivation[
				"tff(tv3, plain, (~ $less(sk_Z, 0) | $less(sk_Y, 1) | $sum(sk_Z, 1) != sk_Y), introduced(tautology, [arithmetic_lemma, certificate([cut(c1, [h1:1], 1), sum([c1:1, h2:1, h3:1], -1)])]))."
			]]["Certificate"]
		},
		{
			context = <|
				9301 -> <|"Name" -> HoldComplete["z"], "Type" -> certificateNaturals, "Binder" -> "Explicit"|>,
				9302 -> <|"Name" -> HoldComplete["y"], "Type" -> certificateNaturals, "Binder" -> "Explicit"|>,
				9303 -> <|"Name" -> HoldComplete["b"], "Type" -> WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Booleans], {}], "Binder" -> "Explicit"|>
			|>,
			shiftedLiterals = {
				not[certificateApply[HoldComplete[Less], {z, certificateLiteral[0]}]],
				certificateApply[HoldComplete[Less], {y, certificateLiteral[1]}],
				not[certificateEquation[certificateApply[HoldComplete[Plus], {z, certificateLiteral[1]}], y]]
			},
			clause = Function[literals, Fold[Function[{rest, literal}, certificateApply[HoldComplete[Or], {literal, rest}]], Last[literals], Reverse[Most[literals]]]]
		},
		{
			provesQ = Function[{literals, steps}, With[{proof = WolframInstitute`TypeTheory`PackageScope`certificateClauseProof[literals, steps]},
				proof =!= None && TrueQ[WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[WolframInstitute`TypeTheory`PackageScope`definitionallyEqualQ[
					prelude,
					context,
					WolframInstitute`TypeTheory`PackageScope`inferType[prelude, context, proof],
					clause[literals]
				]]]
			]]
		},
		{
			provesQ[shiftedLiterals, shifted],
			provesQ[{booleanTrue, not[booleanTrue]}, {{"Complementary", "h1", "h2"}}],
			provesQ[shiftedLiterals, {{"Cut", "c1", {{"h1", 1}}, 1}, {"Sum", {{"c1", 1}, {"h2", 1}}, -1}}]
		}
	],
	{True, True, False},
	TestID -> "Certificate-proves-the-clause-of-its-lemma"
]
