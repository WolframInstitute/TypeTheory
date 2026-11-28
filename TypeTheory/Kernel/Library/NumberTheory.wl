(* ::Package:: *)

(*
NumberTheory: the meanings of the Wolfram Language's functions of elementary number theory, each a constant named by
its symbol, over the integers.

A built-in such as Divisible or PowerMod computes by code that no reading of definitions can see, so its meaning is
written here once, as the mathematical definition it computes; every function whose definitions are compositions of
them is then read by TypeTheoryFormalize with nothing written by hand, as PureMath's CongruentQ and FermatPseudoprimeQ
are. The fast algorithm stays the Wolfram Language's: a constant here is what the built-in computes, not how.

	Divisible       Divisible[n, m] of natural numbers, that m divides n: Mod[n, m] == 0, so that 0 divides 0 only;
	                "integerDivisible" of integers, Divisible being overloaded as Mod is; each decidable, so that
	                "Decide" settles a closed instance
	EvenQ, OddQ     of integers, by the remainder by 2
	PrimeQ          of natural numbers: at least 2, with no divisor but 1 and itself
	PowerMod        PowerMod[a, n, m] of natural numbers, Mod[a^n, m], its exponent a natural number;
	                "integerPowerMod" of an integer base and modulus

Nothing here is an axiom: each declaration is a definition, checked by the kernel.
*)


(* ::Section:: *)
(*PackageExported*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[numberTheoryEnvironment]
PackageScoped[$numberTheoryDeclarations]


(* ::Section:: *)
(*Usage Messages*)


numberTheoryEnvironment::usage = "numberTheoryEnvironment[] gives the integers with the meanings of the Wolfram Language's functions of elementary number theory, built and checked the first time it is asked for."
$numberTheoryDeclarations::usage = "$numberTheoryDeclarations is the list of the declarations of TypeTheoryEnvironment[\"NumberTheory\"], in order: definitions, no axioms."


(* ::Section:: *)
(*Function Definitions*)


TypeTheoryEnvironment["NumberTheory"] := numberTheoryEnvironment[]

(* the declarations in order, each theorem proved by its tactics in the environment so far *)
numberTheoryEnvironment[] := numberTheoryEnvironment[] = withoutStoreTracking[
	libraryEnvironment["NumberTheory", integersEnvironment[], withStoreCleanup[Fold[addNumberTheoryDeclaration, integersEnvironment[], $numberTheoryDeclarations]]]
]

SetAttributes[numberTheoryTheorem, HoldAll]

addNumberTheoryDeclaration[failure_Failure, _] := failure
addNumberTheoryDeclaration[environment_, numberTheoryTheorem[name_, statement_, tactics_List]] :=
	TypeTheoryEnvironment[environment, {TypeTheoryTheorem[name, TypeTheoryProof[statement, environment, tactics]]}]
addNumberTheoryDeclaration[environment_, declaration_] := TypeTheoryEnvironment[environment, {declaration}]

$numberTheoryDeclarations = {
	(* m divides n, of natural numbers and of integers, by the remainder: Mod[n, 0] is n, so that 0 divides 0 only *)
	TypeTheoryDefinition[Divisible, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Mod[n, m] == 0],
		NonNegativeIntegers -> NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["integerDivisible", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, "integerMod"[x, y] == "integerOfNatural"[0]],
		Integers -> Integers -> TypeUniverse[0]
	]],
	(* each a decision of the equation it is, which computes on literals *)
	TypeTheoryDefinition["divisibleDecidable", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "naturalNumberEqualityDecidable"[Mod[n, m], 0]],
		ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Decidable[Divisible[n, m]]]
	], "Instance" -> True],
	TypeTheoryDefinition["integerDivisibleDecidable", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, "integerEqualityDecidable"["integerMod"[x, y], "integerOfNatural"[0]]],
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Decidable["integerDivisible"[x, y]]]
	], "Instance" -> True],

	(* the parity of integers *)
	TypeTheoryDefinition[EvenQ, Typed[
		Function[{Typed[x, Integers]}, "integerDivisible"[x, "integerOfNatural"[2]]],
		Integers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition[OddQ, Typed[
		Function[{Typed[x, Integers]}, "integerMod"[x, "integerOfNatural"[2]] == "integerOfNatural"[1]],
		Integers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["evenDecidable", Typed[
		Function[{Typed[x, Integers]}, "integerDivisibleDecidable"[x, "integerOfNatural"[2]]],
		ForAll[{Typed[x, Integers]}, Decidable[EvenQ[x]]]
	], "Instance" -> True],
	TypeTheoryDefinition["oddDecidable", Typed[
		Function[{Typed[x, Integers]}, "integerEqualityDecidable"["integerMod"[x, "integerOfNatural"[2]], "integerOfNatural"[1]]],
		ForAll[{Typed[x, Integers]}, Decidable[OddQ[x]]]
	], "Instance" -> True],

	(* a prime is at least 2, and its only divisors are 1 and itself *)
	TypeTheoryDefinition[PrimeQ, Typed[
		Function[{Typed[p, NonNegativeIntegers]}, 2 <= p && ForAll[{Typed[d, NonNegativeIntegers]}, Implies[Divisible[p, d], d == 1 || d == p]]],
		NonNegativeIntegers -> TypeUniverse[0]
	]],

	(* the remainder of a power, its exponent a natural number: what PowerMod computes, by repeated squaring *)
	TypeTheoryDefinition[PowerMod, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Mod[a^n, m]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerPowerMod", Typed[
		Function[{Typed[x, Integers], Typed[n, NonNegativeIntegers], Typed[y, Integers]}, "integerMod"["integerPower"[x, n], y]],
		Integers -> NonNegativeIntegers -> Integers -> Integers
	]],

	(* Division with remainder. The remainder and the quotient recur on the dividend, the divisor s fixed, and branch on
	   whether the remainder's successor is s: at k + 1 the remainder returns to 0 and the quotient counts one more, or
	   the remainder counts one more and the quotient stays. The step says which, by recursion on that Boolean with the
	   equation of its value, and the division identity and the bound on the remainder follow by induction. *)
	TypeTheoryTheorem["remainderQuotientSuccessor",
		ForAll[{Typed[k, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Or[
			And[Mod[k + 1, s] == 0, And[Quotient[k + 1, s] == Quotient[k, s] + 1, Mod[k, s] + 1 == s]],
			And[Mod[k + 1, s] == Mod[k, s] + 1, And[Quotient[k + 1, s] == Quotient[k, s], Not[Mod[k, s] + 1 == s]]]
		]],
		Function[{Typed[k, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, InductiveRecursor[Booleans][
			Function[{Typed[b, Booleans]}, Implies["equal"["successor"[Mod[k, s]], s] == b, Or[
				And[
					InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], "successor"[Mod[k, s]], 0, b] == 0,
					And[InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], Quotient[k, s], "successor"[Quotient[k, s]], b] == Quotient[k, s] + 1, Mod[k, s] + 1 == s]
				],
				And[
					InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], "successor"[Mod[k, s]], 0, b] == Mod[k, s] + 1,
					And[InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], Quotient[k, s], "successor"[Quotient[k, s]], b] == Quotient[k, s], Not[Mod[k, s] + 1 == s]]
				]
			]]],
			Function[{Typed[e, "equal"["successor"[Mod[k, s]], s] == "false"]},
				"orIntroductionRight"["andIntroduction"["equalityReflexivity"[Mod[k, s] + 1], "andIntroduction"["equalityReflexivity"[Quotient[k, s]], "equalFalse"["successor"[Mod[k, s]], s, e]]]]
			],
			Function[{Typed[e, "equal"["successor"[Mod[k, s]], s] == "true"]},
				"orIntroductionLeft"["andIntroduction"["equalityReflexivity"[0], "andIntroduction"["equalityReflexivity"[Quotient[k, s] + 1], "equalTrue"["successor"[Mod[k, s]], s, e]]]]
			],
			"equal"["successor"[Mod[k, s]], s]
		]["equalityReflexivity"["equal"["successor"[Mod[k, s]], s]]]]
	],
	numberTheoryTheorem["divisionIdentity",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, n == s Quotient[n, s] + Mod[n, s]],
		{
			"Introduce"[n, s], "Induction"[n], "Reflexivity", "Introduce"[k, ih], "Cases"["remainderQuotientSuccessor"[k, s]],
			"Introduce"[h], "Cases"[h], "Introduce"[h1, h23], "Cases"[h23], "Introduce"[h2, h3], "Rewrite"[h1], "Rewrite"[h2], "LinearArithmetic",
			"Introduce"[g], "Cases"[g], "Introduce"[g1, g23], "Cases"[g23], "Introduce"[g2, g3], "Rewrite"[g1], "Rewrite"[g2], "LinearArithmetic"
		}
	],
	(* the remainder is below a divisor other than 0; where its successor is not the divisor, it is still below it *)
	numberTheoryTheorem["remainderLess",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[n, s] < s]],
		{
			"Introduce"[n, s, positive], "Induction"[n], "Change"[0 < s], "LinearArithmetic", "Introduce"[k, ih], "Cases"["remainderQuotientSuccessor"[k, s]],
			"Introduce"[h], "Cases"[h], "Introduce"[h1, h23], "Cases"[h23], "Introduce"[h2, h3], "Rewrite"[h1], "LinearArithmetic",
			"Introduce"[g], "Cases"[g], "Introduce"[g1, g23], "Cases"[g23], "Introduce"[g2, g3], "Rewrite"[g1],
			"Cases"["lessEqualTotality"[s, Mod[k, s] + 1]],
			"Introduce"[c], "Have"[e, Mod[k, s] + 1 == s], "LinearArithmetic", "Exact"[InductiveRecursor[False][Function[{Typed[f, False]}, Mod[k, s] + 1 < s], g3[e]]],
			"Introduce"[c], "Assumption"
		}
	]
}
