(* ::Package:: *)

(* Tests for Proofs/FindProof.wl: TypeTheoryFindProof and the tactic "FindProof" introduce the statement, select
   premises among the environment's theorems and axioms, replay the prover's proof and give it checked by the kernel.
   The tests fix Method -> "FindEquationalProof" where the premises a proof uses are compared, since TFindProof, where
   it is installed, may find another proof. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

integers = TypeTheoryEnvironment["Integers"]

(* a group by environment axioms: a left identity and left inverses *)
groupAxioms = TypeTheoryEnvironment[{
	TypeTheoryAxiom[G, TypeUniverse[1]],
	TypeTheoryAxiom[op, TypeSpecifier[{G, G} -> G]],
	TypeTheoryAxiom[e, G],
	TypeTheoryAxiom[inv, TypeSpecifier[{G} -> G]],
	TypeTheoryAxiom[associativity, ForAll[{Typed[a, G], Typed[b, G], Typed[c, G]}, op[op[a, b], c] == op[a, op[b, c]]]],
	TypeTheoryAxiom[leftIdentity, ForAll[{Typed[a, G]}, op[e, a] == a]],
	TypeTheoryAxiom[leftInverse, ForAll[{Typed[a, G]}, op[inv[a], a] == e]]
}]


VerificationTest[
	With[
		{
			result = TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], integers,
				Method -> "FindEquationalProof"]
		},
		{
			result["Proof"]["Goals"],
			result["Prover"],
			Sort[result["UsedPremises"]],
			SubsetQ[result["Premises"], result["UsedPremises"]],
			Head[result["ProofObject"]],
			MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[integers, {TypeTheoryTheorem["findProofExchange", result["Proof"]]}]], _Success]
		}
	],
	{{}, "FindEquationalProof", {"integerAdditionAssociativity", "integerAdditionCommutativity"}, True, ProofObject, True},
	TestID -> "FindProof-selects-library-premises"
]

(* FindEquationalProof goes on past the conclusion of this proof to a second one, from the first *)
VerificationTest[
	Map[
		Function[result, result["Proof"]["Goals"]],
		{
			TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, (0 + a) + b == b + a], integers, Method -> "FindEquationalProof"],
			TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, Implies[a == b, a + b == b + b]], integers, Method -> "FindEquationalProof"]
		}
	],
	{{}, {}},
	TestID -> "FindProof-replays-to-the-first-conclusion-and-uses-hypotheses"
]

(* the inverse law's one rare constant, inv, is not in the goal of the identity law: SInE ranks, and a small theory
   gives every premise *)
VerificationTest[
	With[
		{
			rightIdentity = TypeTheoryFindProof[ForAll[{Typed[x, G]}, op[x, e] == x], groupAxioms],
			rightInverse = TypeTheoryFindProof[ForAll[{Typed[x, G]}, op[x, inv[x]] == e], groupAxioms],
			inverseOfInverse = TypeTheoryFindProof[ForAll[{Typed[x, G]}, inv[inv[x]] == x], groupAxioms]
		},
		{
			rightIdentity["Proof"]["Goals"],
			rightInverse["Proof"]["Goals"],
			inverseOfInverse["Proof"]["Goals"],
			Sort[rightIdentity["Premises"]],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[groupAxioms, {
					TypeTheoryTheorem[GroupRightIdentity, rightIdentity["Proof"]],
					TypeTheoryTheorem[GroupRightInverse, rightInverse["Proof"]],
					TypeTheoryTheorem[GroupInverseOfInverse, inverseOfInverse["Proof"]]
				}]],
				_Success
			]
		}
	],
	{{}, {}, {}, Sort[{HoldForm[associativity], HoldForm[leftIdentity], HoldForm[leftInverse]}], True},
	TestID -> "FindProof-proves-from-environment-axioms"
]

(* The expanded summary shows the theorem and its axioms. The short labels still denote the prover's own
   symbols when copied, even where a notebook has assigned a value to a name like f1. *)
VerificationTest[
	Block[{f1 = 7},
		With[{result = TypeTheoryFindProof[ForAll[{Typed[x, G]}, op[x, e] == x], groupAxioms, Method -> "FindEquationalProof"]},
			With[{boxes = ToBoxes[result["ProofObject"], StandardForm]},
				{
					result["Proof"]["Goals"],
					Head[result["ProofObject"]],
					FreeQ[boxes, text_String /; StringContainsQ[text, "TypeTheoryEquational`"]],
					! FreeQ[boxes, "f1"],
					! FreeQ[boxes, "xc1x1"],
					ToExpression[ToBoxes[TypeTheoryEquational`f1, StandardForm], StandardForm] === TypeTheoryEquational`f1,
					ToExpression[ToBoxes[TypeTheoryEquational`xc1x1, StandardForm], StandardForm] === TypeTheoryEquational`xc1x1
				}
			]
		]
	],
	{{}, ProofObject, True, True, True, True, True},
	TestID -> "FindProof-displays-the-provers-symbols-without-their-context-and-preserves-their-identity"
]

VerificationTest[
	With[
		{
			named = TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], integers,
				"Premises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity"}],
			all = TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, a + b == b + a], integers, "Premises" -> All],
			used = TypeTheoryFindProof[ForAll[{Typed[x, G]}, op[x, inv[x]] == e], groupAxioms]
		},
		{
			named["Premises"],
			named["Proof"]["Goals"],
			SubsetQ[all["Premises"], {"integerAdditionCommutativity", "integerAdditionZero", "integerDistributivity"}],
			all["Proof"]["Goals"],
			(* the names a result gives are premises again, a symbol in HoldForm *)
			TypeTheoryFindProof[ForAll[{Typed[x, G]}, op[x, inv[x]] == e], groupAxioms, "Premises" -> used["UsedPremises"]]["Proof"]["Goals"],
			TypeTheoryProof[ForAll[{Typed[x, G]}, op[x, e] == x], groupAxioms, {TypeTheoryTactic["FindProof", {associativity, leftIdentity, leftInverse}]}]["Goals"],
			TypeTheoryProof[ForAll[{Typed[x, G]}, op[x, e] == x], groupAxioms, {TypeTheoryTactic["FindProof", TimeConstraint -> 10]}]["Tactics"]
		}
	],
	{
		{"integerAdditionCommutativity", "integerAdditionAssociativity"},
		{},
		True,
		{},
		{},
		{},
		{TypeTheoryTactic["FindProof", TimeConstraint -> 10]}
	},
	TestID -> "FindProof-takes-named-premises-and-all"
]

(* the equational route's failures, without the clausal prover, which would take the equations it does not prove *)
VerificationTest[
	First /@ Block[{WolframInstitute`TypeTheory`PackageScope`$clausalProver = None}, {
		TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a <= a], integers],
		TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a + 0 == a], integers, "Premises" -> {"integerLessEqual"}],
		TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a + 0 == a], integers, "Premises" -> "integerAdditionZero"],
		TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a + 0 == a], integers, Method -> "Superposition"],
		TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a + 0 == a], integers, TimeConstraint -> -1],
		TypeTheoryProof[ForAll[{Typed[a, Integers]}, a + 0 == a], integers, {TypeTheoryTactic["FindProof", Speed -> 3]}],
		TypeTheoryFindProof[ForAll[{Typed[x, G], Typed[y, G]}, op[x, y] == op[y, x]], groupAxioms, TimeConstraint -> 2]
	}],
	{"EquationExpected", "PremiseExpected", "InvalidPremises", "UnknownMethod", "InvalidTimeConstraint", "UnknownOption", "NoEquationalProof"},
	TestID -> "FindProof-failures-say-why"
]

(* SInE from the goal's constant f: p is triggered by f, its rarest constant; g, which p brings, triggers nothing, since
   r's rarest constant is k; the fill takes q and r after p, in their order *)
VerificationTest[
	With[
		{
			candidates = <|
				HoldComplete["p"] -> {HoldComplete["f"], HoldComplete["g"]},
				HoldComplete["q"] -> {HoldComplete["h"]},
				HoldComplete["r"] -> {HoldComplete["g"], HoldComplete["k"]}
			|>
		},
		{
			WolframInstitute`TypeTheory`PackageScope`selectedPremises[candidates, {HoldComplete["f"]}, 5],
			WolframInstitute`TypeTheory`PackageScope`selectedPremises[candidates, {HoldComplete["f"]}, 2],
			WolframInstitute`TypeTheory`PackageScope`selectedPremises[candidates, {HoldComplete["f"]}, 5, "Fill" -> False]
		}
	],
	{
		{HoldComplete["p"], HoldComplete["q"], HoldComplete["r"]},
		{HoldComplete["p"], HoldComplete["q"]},
		{HoldComplete["p"]}
	},
	TestID -> "FindProof-SInE-ranks-and-fills"
]

(* From a goal with mod and plus, round 1 takes remainderAddition, triggered by mod, which no other premise has, before the
   three laws plus triggers, though they have fewer constants; the laws, whose keys are equal, keep the environment's order *)
VerificationTest[
	With[
		{
			candidates = <|
				HoldComplete["zeroRight"] -> {HoldComplete["plus"]},
				HoldComplete["commutativity"] -> {HoldComplete["plus"]},
				HoldComplete["remainderAddition"] -> {HoldComplete["mod"], HoldComplete["plus"], HoldComplete["times"]},
				HoldComplete["associativity"] -> {HoldComplete["plus"]}
			|>
		},
		{
			WolframInstitute`TypeTheory`PackageScope`selectedPremises[candidates, {HoldComplete["mod"], HoldComplete["plus"]}, 2],
			WolframInstitute`TypeTheory`PackageScope`selectedPremises[candidates, {HoldComplete["mod"], HoldComplete["plus"]}, 4, "Fill" -> False]
		}
	],
	{
		{HoldComplete["remainderAddition"], HoldComplete["zeroRight"]},
		{HoldComplete["remainderAddition"], HoldComplete["zeroRight"], HoldComplete["commutativity"], HoldComplete["associativity"]}
	},
	TestID -> "FindProof-SInE-ranks-by-rarity"
]

(* Selection reads every constant's statement, so over $premiseScanLimit constants, as in a lazy archive of a large
   library, Automatic and All are refused before any is read; named premises still prove. The limit is lowered below
   the integers' constants here *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`PackageScope`$premiseScanLimit = 100},
		{
			Replace[
				TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers"],
				{failure : Failure[tag_, _] :> {tag, StringContainsQ[failure["Message"], "more than the 100"]}, other_ :> other}
			],
			Replace[
				TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers", "Premises" -> All],
				{Failure[tag_, _] :> tag, other_ :> other}
			],
			TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers",
				"Premises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity"}]["Proof"]["Goals"]
		}
	],
	{
		{"TooManyConstants", True},
		"TooManyConstants",
		{}
	},
	TestID -> "FindProof-large-environments-take-named-premises"
]

(* a goal that is no equation goes to the clausal prover as a TPTP problem in TFA, and the saturation proves it again
   from the premises the prover's proof cites; a function stands for THVMLink's prover, answering as it does, and
   records the problems it is given. SInE reaches the two axioms from mortal and socrates, and fills the rest with the
   prelude's theorems. The prover cites an axiom that is no premise too, which is left out *)
syllogism = TypeTheoryEnvironment[{
	TypeTheoryAxiom[Being, TypeUniverse[1]],
	TypeTheoryAxiom[man, TypeSpecifier[{Being} -> TypeUniverse[0]]],
	TypeTheoryAxiom[mortal, TypeSpecifier[{Being} -> TypeUniverse[0]]],
	TypeTheoryAxiom[socrates, Being],
	TypeTheoryAxiom[plato, Being],
	TypeTheoryAxiom[manMortal, ForAll[{Typed[x, Being]}, Implies[man[x], mortal[x]]]],
	TypeTheoryAxiom[manSocrates, man[socrates]],
	TypeTheoryAxiom[manPlato, man[plato]]
}]

VerificationTest[
	Module[{problems = {}},
		With[
			{
				result = Block[
					{
						WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
							AppendTo[problems, Last[problem]];
							<|"Status" -> "Theorem", "UsedAxioms" -> {"manMortal", "manSocrates", "range_being"}|>
						]
					},
					TypeTheoryFindProof[mortal[socrates], syllogism]
				]
			},
			{
				result["Proof"]["Goals"],
				result["Prover"],
				Take[result["Premises"], 2],
				Sort[result["UsedPremises"]],
				result["ProofObject"],
				Length[problems],
				StringContainsQ[First[problems], "tff(conjecture, conjecture,"],
				StringContainsQ[First[problems], "mortal(socrates)"],
				StringContainsQ[First[problems], "tff(manMortal, axiom,"]
			}
		]
	],
	{
		{},
		"TFindProof",
		{HoldForm[manMortal], HoldForm[manSocrates]},
		Sort[{HoldForm[manMortal], HoldForm[manSocrates]}],
		None,
		1,
		True,
		True,
		True
	},
	TestID -> "FindProof-first-order-route-reproves-from-the-cited-premises"
]

(* the prover finds no proof; it proves the goal from a premise the saturation cannot prove it from; the goal is not
   first order; a premise named states no first-order formula; and without the clausal prover, or where the method
   is FindEquationalProof, a goal that is no equation fails as before *)
VerificationTest[
	First /@ Block[
		{
			WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
				<|"Status" -> "GaveUp", "UsedAxioms" -> Failure["TFindProof", <|"Tag" -> "noproof"|>]|>
			]
		},
		{
			TypeTheoryFindProof[mortal[socrates], syllogism],
			Block[
				{
					WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
						<|"Status" -> "Theorem", "UsedAxioms" -> {"manPlato"}|>
					]
				},
				TypeTheoryFindProof[mortal[socrates], syllogism]
			],
			TypeTheoryFindProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], syllogism],
			TypeTheoryFindProof[mortal[socrates], syllogism, "Premises" -> {socrates}],
			TypeTheoryFindProof[mortal[socrates], syllogism, Method -> "FindEquationalProof"],
			Block[{WolframInstitute`TypeTheory`PackageScope`$clausalProver = None}, TypeTheoryFindProof[mortal[socrates], syllogism]]
		}
	],
	{"NoFirstOrderProof", "NoReproof", "NotFirstOrder", "PremiseExpected", "EquationExpected", "EquationExpected"},
	TestID -> "FindProof-first-order-route-failures-say-why"
]

(* an equation that follows from a hypothesis that is no equation, worth[x] == best for every good x: the equational
   route cannot use it, and the first-order route proves the equation from it where the clausal prover runs. The
   equational route fails first in three ways: Wolfram's FindEquationalProof finds no proof from the one equation of
   Being, whose ProofObject the result does not keep; no premise is an equation of Being; and the premises named are no
   equations *)
conditional = TypeTheoryEnvironment[{
	TypeTheoryAxiom[Being, TypeUniverse[1]],
	TypeTheoryAxiom[good, TypeSpecifier[{Being} -> TypeUniverse[0]]],
	TypeTheoryAxiom[worth, TypeSpecifier[{Being} -> Being]],
	TypeTheoryAxiom[best, Being],
	TypeTheoryAxiom[socrates, Being],
	TypeTheoryAxiom[goodWorth, ForAll[{Typed[x, Being]}, Implies[good[x], worth[x] == best]]],
	TypeTheoryAxiom[goodSocrates, good[socrates]]
}]

VerificationTest[
	Module[{problems = {}},
		Block[
			{
				WolframInstitute`TypeTheory`PackageScope`$theoremProver = None,
				WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
					AppendTo[problems, Last[problem]];
					<|"Status" -> "Theorem", "UsedAxioms" -> {"goodWorth", "goodSocrates"}|>
				]
			},
			With[
				{
					timedOut = TypeTheoryFindProof[
						worth[socrates] == best,
						TypeTheoryEnvironment[conditional, {TypeTheoryAxiom[worthIdempotence, ForAll[{Typed[x, Being]}, worth[worth[x]] == worth[x]]]}],
						TimeConstraint -> 2
					],
					noEquation = TypeTheoryFindProof[worth[socrates] == best, conditional],
					named = TypeTheoryFindProof[worth[socrates] == best, conditional, "Premises" -> {goodWorth, goodSocrates}]
				},
				{
					Map[Function[result, result["Proof"]["Goals"]], {timedOut, noEquation, named}],
					Map[Function[result, {result["Prover"], Sort[result["UsedPremises"]], result["ProofObject"]}], {timedOut, noEquation, named}],
					named["Premises"],
					Length[problems],
					StringContainsQ[First[problems], "tff(goodWorth, axiom,"]
				}
			]
		]
	],
	{
		{{}, {}, {}},
		ConstantArray[{"TFindProof", Sort[{HoldForm[goodSocrates], HoldForm[goodWorth]}], None}, 3],
		{HoldForm[goodWorth], HoldForm[goodSocrates]},
		3,
		True
	},
	TestID -> "FindProof-equation-falls-back-to-the-first-order-route"
]

(* after the equational route, the first-order route's failure says what the prover answered; where the goal is no
   first-order formula, as an equation of values of any type, the equational route's failure stands *)
VerificationTest[
	First /@ Block[
		{
			WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
				<|"Status" -> "GaveUp", "UsedAxioms" -> Failure["TFindProof", <|"Tag" -> "noproof"|>]|>
			]
		},
		{
			TypeTheoryFindProof[worth[socrates] == best, conditional],
			TypeTheoryFindProof[ForAll[{Typed[A, TypeUniverse[1]], Typed[a, A], Typed[b, A]}, a == b], conditional]
		}
	],
	{"NoFirstOrderProof", "NoEquationalHypotheses"},
	TestID -> "FindProof-fallback-failures-say-why"
]

(* THVMLink's TFindProof proves TPTP text only where its ATP`$TPTPInProcess is True, in the kernel's process; its
   FindProof program, another process, is never run: without THVMLink, or with the symbol not True, there is no
   clausal prover, and with it True the prover is TFindProof; a symbol stands for it *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`PackageScope`$clausalProver = Automatic, WolframInstitute`TypeTheory`PackageScope`$theoremProver = None},
		{
			WolframInstitute`TypeTheory`PackageScope`clausalProver[],
			Block[
				{
					WolframInstitute`TypeTheory`PackageScope`$clausalProver = Automatic,
					WolframInstitute`TypeTheory`PackageScope`$theoremProver = findProofStandIn,
					WolframInstitute`THVMLink`ATP`$TPTPInProcess = False
				},
				WolframInstitute`TypeTheory`PackageScope`clausalProver[]
			],
			Block[
				{
					WolframInstitute`TypeTheory`PackageScope`$clausalProver = Automatic,
					WolframInstitute`TypeTheory`PackageScope`$theoremProver = findProofStandIn,
					WolframInstitute`THVMLink`ATP`$TPTPInProcess = True
				},
				WolframInstitute`TypeTheory`PackageScope`clausalProver[]
			]
		}
	],
	{None, None, findProofStandIn},
	TestID -> "FindProof-clausal-prover-only-in-process"
]

(* where the prover gives the TSTP text of its proof, the proof proves the goal step by step: divisibleMultiple from
   the definition of Divisible, the division identity and remainderMultiplication, by the refutation that THVMLink's
   prover printed for it (Fixtures/DivisibleMultiple.tstp), with the saturation, which would prove the goal from the
   premises cited otherwise, made to fail. A proof whose conjecture is another statement is not proved so, and the
   saturation is tried; the prover's problem asks for the TSTP text *)
findProofMultipleText = ReadString[FileNameJoin[{"TypeTheory", "Tests", "Proofs", "Fixtures", "DivisibleMultiple.tstp"}]]

findProofNumberTheory = TypeTheoryEnvironment["NumberTheory"]

(* the goal's proof by the prover's proof text alone, the axioms it cites used, and the specifications the prover gets *)
SetAttributes[findProofReplay, HoldFirst]

findProofReplay[goal_, premises_List, used_List, text_String] := Module[{specifications = {}},
	With[
		{
			result = Block[
				{
					WolframInstitute`TypeTheory`PackageScope`$theoremProver = None,
					WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof = Function[Null, Failure["SaturationUnused", <||>]],
					WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
						AppendTo[specifications, specs];
						<|"Status" -> "Theorem", "UsedAxioms" -> used, "TPTP" -> text|>
					]
				},
				TypeTheoryFindProof[goal, findProofNumberTheory, "Premises" -> premises]
			]
		},
		{If[FailureQ[result], result["Tag"], result["Proof"]["Goals"]], specifications}
	]
]

findProofMultiple[text_String] := findProofReplay[
	ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[q, NonNegativeIntegers]}, Implies[Divisible[n, m], Divisible[n q, m]]],
	{Divisible, "divisionIdentity", "remainderMultiplication"},
	{"definition_divisible", "divisionIdentity", "remainderMultiplication"},
	text
]

VerificationTest[
	{
		findProofMultiple[findProofMultipleText],
		First[findProofMultiple[StringReplace[findProofMultipleText, "divisible($product(X0, X2), X1)" -> "divisible($product(X0, X2), X0)"]]]
	},
	{
		{{}, {{"Status", "UsedAxioms", "TPTP"}}},
		"NoReproof"
	},
	TestID -> "FindProof-first-order-route-proves-by-the-prover's-steps"
]

(* The solver gives no certificate for the nonnegativity of the square in tv16. The replay has to prove it.
   Replacing the lower bound by 1 would exclude zero and must fail even with the same arithmetic_lemma label. *)
VerificationTest[
	Module[{text, replay},
		text = ReadString[FileNameJoin[{"TypeTheory", "Tests", "Proofs", "Fixtures", "PrimeDividesSquare.tstp"}]];
		replay = Function[certificate, First[findProofReplay[
			ForAll[{Typed[p, Naturals], Typed[a, Naturals]}, Implies[PrimeQ[p], Implies[Divisible[a a, p], Divisible[a, p]]]],
			{"euclidLemma", Divisible}, {"euclidLemma", "definition_divisible"}, certificate
		]]];
		{replay[text], replay[StringReplace[text, "$product(sk_X1, sk_X1), 0), introduced" -> "$product(sk_X1, sk_X1), 1), introduced"]]}
	],
	{{}, "NoReproof"},
	TestID -> "FindProof-reconstructs-an-uncertified-arithmetic-step-and-rejects-a-false-bound"
]

(* the same over the integers: evenAddition by the proof THVMLink's prover printed for it (Fixtures/EvenAddition.tstp),
   where $int is ℤ at every place an integer symbol of the problem takes, a Skolemization unfolds the definitions of
   EvenQ and integerDivisible, its other parents, at the sum of the Skolem constants, and a normalization follows from
   two parents. A proof whose Skolemization states another sum is not proved so *)
findProofEvenText = ReadString[FileNameJoin[{"TypeTheory", "Tests", "Proofs", "Fixtures", "EvenAddition.tstp"}]]

findProofEven[text_String] := findProofReplay[
	ForAll[{Typed[a, Integers], Typed[b, Integers]}, Implies[EvenQ[a], Implies[EvenQ[b], EvenQ[a + b]]]],
	{EvenQ, WolframInstitute`TypeTheory`PackageScope`integerDivisible, "integerDivisibleAddition"},
	{"definition_evenQ", "definition_integerDivisible", "integerDivisibleAddition"},
	text
]

VerificationTest[
	{
		findProofEven[findProofEvenText],
		First[findProofEven[StringReplace[findProofEvenText, "integerMod($sum(sk_X0, sk_X1), 2)" -> "integerMod($sum(sk_X0, sk_X0), 2)"]]]
	},
	{
		{{}, {{"Status", "UsedAxioms", "TPTP"}}},
		"NoReproof"
	},
	TestID -> "FindProof-first-order-route-proves-over-the-integers"
]

(* a definition with a nested universal under an equivalence (definition_primeQ) in PrimeGcdDichotomy.tstp: the tableau
   defers the inner universal until branching exposes its paired witness; a proof that changes the conjecture is refused *)
findProofPrimeGcdText = ReadString[FileNameJoin[{"TypeTheory", "Tests", "Proofs", "Fixtures", "PrimeGcdDichotomy.tstp"}]]

findProofPrimeGcd[text_String] := findProofReplay[
	ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], GCD[p, a] == 1 || Divisible[a, p]]],
	{PrimeQ, "gcdDividesFirst", "gcdDividesSecond"},
	{"definition_primeQ", "gcdDividesFirst", "gcdDividesSecond", "range_gCD"},
	text
]

VerificationTest[
	{
		findProofPrimeGcd[findProofPrimeGcdText],
		First[findProofPrimeGcd[StringReplace[findProofPrimeGcdText, "divisible(X1,X0)" -> "divisible(X0,X1)"]]]
	},
	{
		{{}, {{"Status", "UsedAxioms", "TPTP"}}},
		"NoReproof"
	},
	TestID -> "FindProof-first-order-route-replays-prime-gcd-dichotomy"
]

(* inlined ground AVATAR split and sat_refutation steps in PrimeDividesCube.tstp replay and kernel-check; a proof that
   alters the conjecture is refused *)
findProofPrimeCubeText = ReadString[FileNameJoin[{"TypeTheory", "Tests", "Proofs", "Fixtures", "PrimeDividesCube.tstp"}]]

findProofPrimeCube[text_String] := findProofReplay[
	ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[Divisible[(a * a) * a, p], Divisible[a, p]]]],
	{Divisible, "integerSquareNonnegative", "integerNonnegativeScaling", "euclidLemma"},
	{"definition_divisible", "integerSquareNonnegative", "integerNonnegativeScaling", "euclidLemma"},
	text
]

VerificationTest[
	{
		findProofPrimeCube[findProofPrimeCubeText],
		First[findProofPrimeCube[StringReplace[findProofPrimeCubeText, "divisible(X1,X0)" -> "divisible(X0,X1)"]]]
	},
	{
		{{}, {{"Status", "UsedAxioms", "TPTP"}}},
		"NoReproof"
	},
	TestID -> "FindProof-first-order-route-replays-prime-divides-cube"
]

(* when the clausal prover runs in-process, goals whose head is not Equal (Divisible), equations with a non-equational
   hypothesis (1 <= m), and equations with a natural numeral >= 2 go directly to the first-order route without calling
   the equational prover first, while pure algebraic equations still try the equational route first *)
VerificationTest[
	Module[{equationalCalls = 0, clausalCalls = 0, run},
		run = Function[goal,
			equationalCalls = 0;
			clausalCalls = 0;
			Block[
				{
					WolframInstitute`TypeTheory`PackageScope`$theoremProver = Function[{eq, axioms, option},
						equationalCalls++;
						FindEquationalProof[eq, axioms]
					],
					WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option},
						clausalCalls++;
						<|"Status" -> "GaveUp", "UsedAxioms" -> Failure["TFindProof", <|"Tag" -> "noproof"|>]|>
					]
				},
				With[{result = goal[]}, {If[FailureQ[result], result["Tag"], result["Proof"]["Goals"]], equationalCalls, clausalCalls}]
			]
		];
		{
			run[Function[Null, TypeTheoryFindProof[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[Divisible[a * a, p], Divisible[a, p]]]], findProofNumberTheory]]],
			run[Function[Null, TypeTheoryFindProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[1 <= m, Mod[a * b, m] == Mod[b * a, m]]], findProofNumberTheory]]],
			run[Function[Null, TypeTheoryFindProof[ForAll[{Typed[n, NonNegativeIntegers]}, 2 Binomial[n + 1, 2] == n (n + 1)], findProofNumberTheory]]],
			run[Function[Null, TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], integers]]]
		}
	],
	{
		{"NoFirstOrderProof", 0, 1},
		{"NoFirstOrderProof", 0, 1},
		{"NoFirstOrderProof", 0, 1},
		{{}, 1, 0}
	},
	TestID -> "FindProof-skips-equational-route-for-predicates-hypotheses-and-numerals"
]

(* The implication is an instance of a theorem about functions. Its
   binder is outside first-order logic and the conclusion is no equation.
   Test each original failure with a different set of available provers. *)
functionBoundEnvironment = Block[{AllValuesBounded, InitialValueBounded, BoundAtZero},
	TypeTheoryEnvironment["Prelude", {
		TypeTheoryDefinition[AllValuesBounded,
			{Typed[f, Naturals -> Naturals], Typed[b, Naturals]} |-> ForAll[{Typed[n, Naturals]}, f[n] <= b]
		],
		TypeTheoryDefinition[InitialValueBounded,
			{Typed[f, Naturals -> Naturals], Typed[b, Naturals]} |-> f[0] <= b
		],
		TypeTheoryTheorem[BoundAtZero,
			ForAll[{Typed[f, Naturals -> Naturals], Typed[b, Naturals]},
				AllValuesBounded[f, b] \[Implies] InitialValueBounded[f, b]],
			{f, b, bounded} |-> bounded[0]
		]
	}]
]

VerificationTest[
	Block[{AllValuesBounded, InitialValueBounded, BoundAtZero, calls = 0},
		And @@ Map[Function[enabled,
			Block[{
				WolframInstitute`TypeTheory`PackageScope`$theoremProver = None,
				WolframInstitute`TypeTheory`PackageScope`$clausalProver = If[enabled,
					Function[{problem, specifications, option}, calls++; <|"Status" -> "GaveUp"|>], None]
			},
				With[{
					fail = If[enabled, "NotFirstOrder", "EquationExpected"],
					search = Function[options, TypeTheoryFindProof[
						ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
						functionBoundEnvironment, Sequence @@ options
					]]
				},
					With[{
						result = search[{"Premises" -> {BoundAtZero}}],
						tactic = TypeTheoryProof[
							ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
							functionBoundEnvironment, {TypeTheoryTactic["FindProof", {BoundAtZero}]}
						],
						afterIntroduction = TypeTheoryProof[
							ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
							functionBoundEnvironment, {TypeTheoryTactic["Introduce"], TypeTheoryTactic["FindProof", {BoundAtZero}]}
						]
					},
						AssociationQ[result] && result["Proof"]["Goals"] === {} &&
						result["Prover"] === None && result["ProofObject"] === None &&
						result["UsedPremises"] === {HoldForm[BoundAtZero]} && tactic["Goals"] === {} &&
						afterIntroduction["Goals"] === {} &&
						With[{proof = result["Proof"]},
							Head[TypeTheoryEnvironment[functionBoundEnvironment, {TypeTheoryTheorem["acceptedBound",
								ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]], proof
							]}]] === TypeTheoryEnvironment &&
							FailureQ[TypeTheoryEnvironment[functionBoundEnvironment, {TypeTheoryTheorem["rejectedConverse",
								ForAll[{Typed[f, Naturals -> Naturals]}, InitialValueBounded[f, 2] \[Implies] AllValuesBounded[f, 2]], proof
							]}]]
						] &&
						AllTrue[{
							search[{}],
							search[{"Premises" -> {}}],
							search[{"Premises" -> {"additionZeroLeft"}}],
							search[{"Premises" -> {BoundAtZero, "absentTheorem"}}],
							search[{"Premises" -> ConstantArray[BoundAtZero, 9]}],
							TypeTheoryFindProof[
								ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 1]],
								functionBoundEnvironment, "Premises" -> {BoundAtZero}
							]
						}, Function[failure, FailureQ[failure] && failure["Tag"] === fail]]
					]
				]
			]
		], {False, True}] && calls === 0
	],
	True,
	TestID -> "Named-theorems-can-specialize-outside-the-prover-languages-within-the-bound"
]

VerificationTest[
	Block[{AllValuesBounded, InitialValueBounded, BoundAtZero,
		WolframInstitute`TypeTheory`PackageScope`$theoremProver = None,
		WolframInstitute`TypeTheory`PackageScope`$clausalProver = None},
		Map[
			Function[option,
				With[{result = TypeTheoryFindProof[
					ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
					functionBoundEnvironment, "Premises" -> {BoundAtZero}, option
				]},
					If[FailureQ[result], result["Tag"], result]
				]
			],
			{TimeConstraint -> 0, Method -> "TFindProof", Method -> "FindEquationalProof"}
		]
	],
	{"InvalidTimeConstraint", "ProverUnavailable", "EquationExpected"},
	TestID -> "Specialization-preserves-invalid-time-and-explicit-method-failures"
]


VerificationTest[
	Block[{a, b, c, f, e, result, object},
		result = TypeTheoryFindProof[f[f[e, e], e] == e, ForAll[a, f[a, e] == a]];
		object = result["ProofObject"];
		{
			result["Prover"], result["Premises"], result["UsedPremises"], result["Proof"]["Goals"],
			TypeTheoryProof[object]["Tactics"] === result["Proof"]["Tactics"],
			TypeTheoryFindProof[f[f[e, e], e] == e, {ForAll[a, f[a, e] == a], b == c}]["UsedPremises"]
		}
	],
	{"FindEquationalProof", {"law1"}, {"law1"}, {}, True, {"law1"}},
	TestID -> "FindProof-accepts-a-law-or-list-of-laws-and-reports-used-hypotheses"
]

VerificationTest[
	Block[{f, x, e, laws},
		laws = {ForAll[x, f[x, e] == x]};
		TypeTheoryFindProof[f[x, e] == x, laws, Method -> "FindEquationalProof"]["Proof"]["Goals"]
	],
	{},
	TestID -> "A-parameter-in-the-goal-can-share-the-name-of-a-local-binder"
]

VerificationTest[
	Block[{f, a, e, visits = 0},
		f[_] := (visits++; e);
		{
			FailureQ[TypeTheoryFindProof[f[e] == e, ForAll[a, f[a] == a]]], visits,
			FailureQ[TypeTheoryFindProof[a == e, a == e, TimeConstraint -> -1]],
			FailureQ[TypeTheoryFindProof[a == e, a == e, Method -> "Unknown"]]
		}
	],
	{True, 0, True, True},
	TestID -> "Explicit-equational-laws-reject-evaluating-heads-and-invalid-options"
]
