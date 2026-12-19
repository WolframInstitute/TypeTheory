(* ::Package:: *)

(*
NumberTheory: the meanings of the Wolfram Language's functions of elementary number theory, each a constant named by
its symbol, over the integers, in the environment of the rationals, so that the functions whose values are fractions have
them.

A built-in such as Divisible or PowerMod computes by code that no reading of definitions can see, so its meaning is
written here once, as the mathematical definition it computes; every function whose definitions are compositions of
them is then read by TypeTheoryFormalize with nothing written by hand, as PureMath's CongruentQ and FermatPseudoprimeQ
are. The fast algorithm stays the Wolfram Language's: a constant here is what the built-in computes, not how.

	Divisible       Divisible[n, m] of natural numbers, that m divides n: Mod[n, m] == 0, so that 0 divides 0 only;
	                "integerDivisible" of integers, Divisible being overloaded as Mod is; each decidable, so that
	                "Decide" settles a closed instance
	EvenQ, OddQ     of integers, by the remainder by 2
	PrimeQ          of natural numbers: at least 2, with no divisor but 1 and itself; decided, "primeDecidable", by the
	                divisors below "squareRootBound"[p], one more than the square root by Newton's iteration, checked
	                by computation, with "boundedForAllDecidable", the decision of ForAll[k, k < m \[Implies] property[k]]
	                for any decidable property; "integerSquareRoot"[n], one less than the bound, is Floor[Sqrt[n]];
	                "integerPrime" of an integer tests its absolute value
	PowerMod      PowerMod[a, n, m] of natural numbers, Mod[a^n, m], its exponent a natural number;
	                "integerPowerMod" of an integer base and modulus
	Units           MultiplicativeOrder[a, m] and ModularInverse[a, m] of an integer a and a natural modulus m, by a
	                bounded search for the first exponent or residue that gives the identity modulo m; Wolfram's for an a
	                coprime to a positive m, and 0 where there is none, where Wolfram's stays unevaluated or fails
	Congruences     ChineseRemainder[{r1, ..., rk}, {m1, ..., mk}] of integer residues and natural moduli, the least
	                natural number x with x == ri mod mi, by "congruenceSolution", the least solution and its period, or
	                "none"; Wolfram's wherever Wolfram's has a value, and 0 at empty lists, lists of different lengths,
	                a modulus 0 or conflicting congruences, where Wolfram's has none
	Binomial        Binomial[n, k] of natural numbers, by Pascal's rule, its rules "binomialZero",
	                "binomialZeroSuccessor" and "binomialPascal" holding by computation; "binomialVanishes" above n,
	                "binomialDiagonal", "binomialOne" and "binomialAbsorption", (k + 1) C(n + 1, k + 1) == (n + 1) C(n, k)
	Factorial       Factorial[n] of a natural number, by its recursion, its rules "factorialZero" and
	                "factorialSuccessor" holding by computation, and "factorialPositive", 1 <= n!
	DivisorSigma    DivisorSigma[k, n] of natural numbers, the sum of d^k over the divisors d of n, by recursion on the
	                candidates 1 <= d <= n; Wolfram's value at a positive n, and 0 at n = 0, "divisorSigmaZero", where
	                Wolfram leaves it unevaluated
	GCD             GCD[a, b] of natural numbers, by Euclid's algorithm with "gcdFuel"[k, a, b], its steps at most k, at
	                k = b + 1, as TypeTheoryFormalize reads the algorithm; "gcdFuelAgree", any two fuels above b give the
	                same value, and the algorithm's equations "gcdZero", GCD[a, 0] == a, and "gcdStep",
	                1 <= b \[Implies] GCD[a, b] == GCD[b, Mod[a, b]]; "gcdDividesFirst" and "gcdDividesSecond", it
	                divides a and b, and "gcdGreatest", every common divisor of a and b divides it; "integerGCD" takes
	                the greatest common divisor of the absolute values
	ExtendedGCD     of two integers, the greatest common divisor and the pair of its Bézout coefficients by Euclid's algorithm
	LCM             LCM[a, b] of natural numbers, Quotient[a b, GCD[a, b]]: Wolfram's value at every pair, 0 where a or b
	                is 0, and at 0, 0 by "quotientZero"
	EulerPhi        EulerPhi[n] of a natural number, the number of 1 <= d <= n with GCD[d, n] == 1, by recursion on the
	                candidates; PrimePi[n], the number of primes p <= n, by recursion on the candidates decided by
	                "primeDecidable"; each Wolfram's value at every natural number, 0 at 0
	Fibonacci       Fibonacci[n] and LucasL[n] of a natural number, "fibonacciFrom"[n, a, b] from (0, 1) and from (2, 1),
	                the term n of the sequence that steps (a, b) to (b, a + b), by recursion on n, in n steps; Wolfram's
	                values at every natural number, with "fibonacciRecurrence" and "lucasRecurrence", F(n + 2) ==
	                F(n + 1) + F(n), by "fibonacciFromAddition", the sequence of a sum of starts is the sum of theirs;
	                Fibonacci[n, x] and LucasL[n, x], Wolfram's at a natural x, are "fibonacciPolynomial" and
	                "lucasPolynomial", second meanings of Fibonacci and LucasL that elaboration chooses by the number of
	                arguments and that show as Fibonacci and LucasL: the sequence that steps (a, b) to (b, x b + a),
	                "fibonacciPolynomialOne", at x = 1 the Fibonacci numbers
	PrimeNu         PrimeNu[n] and PrimeOmega[n] of a natural number, the number of the primes that divide n, distinct
	                and with their multiplicity, counts over the candidates 1 <= d <= n, PrimeOmega's by
	                "exponentOf"[n, p], the number of 1 <= k <= n with p^k dividing n; Wolfram's values at a positive n,
	                and 0 at 0, where Wolfram leaves them unevaluated
	SquareFreeQ     of natural numbers: 1 <= n and PrimeOmega[n] == PrimeNu[n], decided by "squareFreeDecidable";
	                MoebiusMu[n], an integer, 0 where n is not square-free and (-1)^PrimeNu[n] where it is; each
	                Wolfram's value at every natural number
	LiouvilleLambda LiouvilleLambda[n], (-1)^PrimeOmega[n]: Wolfram's at a positive n, and 1 at 0, where Wolfram's
	                stays unevaluated
	integerRoot     "integerRoot"[n, k], Floor[n^(1/k)] at k >= 1, by bisection on the interval from 0 to n + 1, which
	                shows as Floor[Surd[n, k]]
	DigitCount      DigitCount[n, b, d], the digits equal to d by repeated division by b, counting the digit 0 at n = 0;
	                Wolfram's at every natural n, b >= 2 and digit d < b
	JacobiSymbol    JacobiSymbol[a, n] of integers, Kronecker's symbol, which KroneckerSymbol is too: the Jacobi symbol
	                of the odd part of |n| by reciprocity, "jacobiWithin", times (a/2) for each 2 in n and (a/-1) for a
	                negative n; Wolfram's at every pair of integers
	PrimePowerQ     of natural numbers: PrimeNu[n] == 1, a power p^k of a prime with k >= 1, decided by
	                "primePowerDecidable"; Wolfram's value at every natural number, false at 0 and 1
	IntegerExponent IntegerExponent[n, b] of natural numbers, the number of times b divides n, "exponentWithin"[n, b, n]
	                by recursion on a count of steps; Wolfram's at every positive n and b >= 2, and 0 at n = 0, where
	                Wolfram's is Infinity
	IntegerLength   IntegerLength[n, b] of natural numbers, the number of digits of n in the base b,
	                "lengthWithin"[n, b, n] by recursion on a count of steps; Wolfram's at every natural n and b >= 2,
	                0 at 0
	CatalanNumber   CatalanNumber[n] of a natural number, Quotient[Binomial[2 n, n], n + 1]
	Factorial2      n!! of a natural number, "factorial2From"[n, 0, 1, 1], the pair (i!!, (i + 1)!!) stepped n times
	Prime           Prime[n], "nextPrime" n times from 1, the least prime above p, NextPrime[p], by a search among
	                p + 2 candidates, which hold one by Bertrand's postulate; Wolfram's value at a positive n, and 1 at 0,
	                where Wolfram's is unevaluated
	PartitionsP     PartitionsP[n], "partitionsBelow"[n, n], the partitions of m into parts at most k by recursion on k,
	                summed over the number of the parts k; PartitionsQ[n], "distinctPartitionsBelow"[n, n], the
	                partitions of m into distinct parts at most k by recursion on k
	SquaresR        SquaresR[d, n], the number of ordered representations of n by d integer squares, by recursion on d
	CompositeQ      of natural numbers: 2 <= n and not prime, decided by "compositeDecidable"; Wolfram's value at every
	                natural number, false at 0 and 1
	BitLength       BitLength[n] of a natural number, IntegerLength[n, 2]; BitAnd[a, b], BitOr[a, b] and BitXor[a, b] of
	                natural numbers, "bitwiseWithin"[a + b, f, a, b], the bit f of the last binary digits plus twice the
	                same of the quotients by 2, by recursion on a count of steps that stops where a + b is 0
	Subfactorial    Subfactorial[n], the derangements of n things, "subfactorialFrom"[n, 0, 1, 0], the pair
	                (!i, !(i + 1)) stepped n times by !(i + 2) = (i + 1) (!(i + 1) + !i)
	StirlingS2      StirlingS2[n, k] of natural numbers, the partitions of n things into k blocks, by recursion on n of
	                the function of k; BellB[n], the sum of StirlingS2[n, k] over 0 <= k <= n; StirlingS1[n, k], an
	                integer, (-1)^(n + k) "stirlingCycles"[n, k], the permutations of n things with k cycles by the same
	                recursion; each Wolfram's at every natural number
	CarmichaelLambda CarmichaelLambda[n], the exponent of the units modulo n, by Carmichael's theorem the LCM over the
	                prime powers p^e that divide n of "unitExponentOfPrimePower"[p, e], p^(e - 1) (p - 1), and 2^(e - 2)
	                for 2^e with e >= 3; Wolfram's at every natural number, 0 at 0
	DigitSum        DigitSum[n], DigitSum[n, b] and DigitSum[n, b, k], the sum of the digits, of the first k or of the last
	                -k; NumberExpand[n], NumberExpand[n, b] and NumberExpand[n, b, length], the digits times the powers
	                of the base they stand for, of integers and of rationals, whose last term is the rest;
	                NumberCompose[coefficients, units], the sum of their products; each Wolfram's at every base of at
	                least 2
	FactorialPower  FactorialPower[n, k], the falling factorial, and Hyperfactorial[n], 1^1 2^2 ... n^n, of natural
	                numbers; of integers, FactorialPower[x, k, h] with a step, and of rationals, 1 / ((x + h) ... (x +
	                |k| h)) at a negative k; each Wolfram's where Wolfram's is a number
	Abs, Sign       of natural numbers, integers and rationals, Wolfram's at every one; Abs of an integer is an integer,
	                Sign of a rational an integer
	Multinomial     Multinomial[n1, ..., nk] of a sequence of natural numbers or integers, the product of the binomials
	                Binomial[ni + ... + nk, ni]; Wolfram's at every sequence of integers
	PerfectNumberQ  of natural numbers: 1 <= n and DivisorSigma[1, n] == 2 n, decided by "perfectNumberDecidable";
	                FiniteAbelianGroupCount[n], the product of the partitions of the exponents of the primes in n, 0 at 0
	Convergents     Convergents[x], Convergents[x, n] and Convergents[{a1, ..., ak}], by the recurrence of the numerators
	                and the denominators, and NumeratorDenominator[x], both at once; each Wolfram's where Wolfram's
	                is a rational
	ranges          the decisions of the statements TypeTheoryFormalize reads AllTrue, AnyTrue and NoneTrue over
	                Range[l, m] as, ForAll[k, l <= k && k <= m \[Implies] property[k]] and Exists[k, l <= k && k <= m &&
	                property[k]]: instances over the natural numbers, "rangeForAllDecidable" and "rangeExistsDecidable",
	                and over the integers, "integerRangeForAllDecidable" and "integerRangeExistsDecidable", each the
	                decision of property[l + j] for the natural numbers j up to the width of the range, m - l + 1 steps
	                of "boundedForAllDecidable" or "boundedExistsDecidable", carried to the range by "rangeIndex" and
	                "rangeElement", "integerRangeIndex" and "integerRangeElement"; each takes the decision of the
	                property at every k, which the instance search finds under the binder of k

	digits, lists   IntegerDigits[n], IntegerDigits[n, b] and IntegerDigits[n, b, length], FromDigits[digits] and
	                FromDigits[digits, b], the counts of each digit DigitCount[n] and DigitCount[n, b], Divisors[n],
	                DivisorSum[n, f], FactorInteger[n], QuotientRemainder[m, n], PrimitiveRootList[n],
	                IntegerPartitions[n] and IntegerPartitions[n, k], PowersRepresentations[n, k, p],
	                FrobeniusSolve[{a1, ..., ak}, b] and EulerE[n], each by recursion on a count of steps or on a list,
	                and the functions of one value CoprimeQ, MersennePrimeExponentQ, PrimitiveRoot, NumberDigit,
	                IntegerReverse, PolygonalNumber, RamanujanTau, the bitwise BitNot, BitShiftLeft, BitShiftRight,
	                BitGet, BitSet, BitClear and BitFlip, ThueMorse and RudinShapiro; each Wolfram's wherever Wolfram's has a
	                value, a form of another number of arguments or of integers a string constant shown as the function

The theorems the provers use, by tactic scripts:

	division        "divisionIdentity", "remainderLess", "quotientUnique", "remainderUnique"
	laws of Mod     "remainderAddition", "remainderMultiplication", "remainderIdempotent", "remainderBelow", "remainderAddMultiple",
	                and at a divisor 0 "remainderZero", Mod[n, 0] == n, and "quotientZero", Quotient[n, 0] == 0
	primes          "primeCancellation", a prime cancels from a product a unit below it, and "euclidLemma"; for the
	                decision, "divisorsBelowSquareRoot", where p < s s the divisors below s that are 1 or p are all,
	                and "successorSquareAbove", n < (n + 1) (n + 1)
	the bridge      "divisibleOfEqualRemainders" and "equalRemaindersOfDivisible": for natural numbers x, y and
	                1 <= m, Divisible[x - y, m] of the integers exactly where Mod[x, m] == Mod[y, m], the step from
	                a congruence as PureMath writes CongruentQ to remainders; with "integerCases",
	                "integerQuotientOfNegative", "integerOfNaturalInjective" and "integerDivisibleMultiple"
	the order       "integerNonnegativeMultiplication", 0 <= x y where 0 <= x and 0 <= y,
	                "integerDifferenceOfLessEqual", 0 <= y - x where x <= y, "integerLessEqualTotality",
	                x <= y || y < x, of the integers, by which the prover reads Not[x <= y] as y < x, and
	                "integerLessEqualAntisymmetry", x == y where x <= y and y <= x
	no zero divisors "productZero" of natural numbers and "integerProductZero" of integers: x y == 0 only where
	                x == 0 or y == 0
	divisibility    of natural numbers "divisibleSelf", "divisibleMultiple", "divisibleAddition" and
	                "divisibleCancellation", m divides the second of two whose sum and first it divides; of integers
	                "integerDivisibleAddition", a positive m divides the sum of two integers it divides, and
	                "evenAddition", the sum of two even integers is even

Nothing here is an axiom: each declaration is a definition or a theorem, checked by the kernel.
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

(* the declarations in order, each theorem proved by its tactics in the environment so far, from the rationals' *)
numberTheoryEnvironment[] := numberTheoryEnvironment[] = withoutStoreTracking[
	libraryEnvironment["NumberTheory", rationalsEnvironment[], withStoreCleanup[Fold[addNumberTheoryDeclaration, rationalsEnvironment[], $numberTheoryDeclarations]]]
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

	(* The binomial coefficient of natural numbers, by Pascal's rule, a recursion on k first, so that each of its rules
	   holds by computation: C(n, 0) is 1, C(0, k + 1) is 0, and C(m + 1, k + 1) is C(m, k) + C(m, k + 1), the first
	   from the value at k, the second from the recursion on n at k + 1 *)
	TypeTheoryDefinition[Binomial, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[j, NonNegativeIntegers]}, 1],
			Function[{Typed[i, NonNegativeIntegers], Typed[c, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[j, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[m, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, c[m] + r], j]
			]],
			k
		][n]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	numberTheoryTheorem["binomialZero", ForAll[{Typed[n, NonNegativeIntegers]}, Binomial[n, 0] == 1], {"Introduce"[n], "Reflexivity"}],
	numberTheoryTheorem["binomialZeroSuccessor", ForAll[{Typed[k, NonNegativeIntegers]}, Binomial[0, k + 1] == 0], {"Introduce"[k], "Reflexivity"}],
	numberTheoryTheorem["binomialPascal",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Binomial[n + 1, k + 1] == Binomial[n, k] + Binomial[n, k + 1]],
		{"Introduce"[n, k], "Reflexivity"}
	],
	(* C(n, k) is 0 above n: by induction on n for every k, and at k the cases 0, which n < k excludes, and j + 1, by
	   Pascal's rule and the hypothesis at j and j + 1 *)
	numberTheoryTheorem["binomialVanishes",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[n < k, Binomial[n, k] == 0]],
		{
			"Introduce"[n], "Induction"[n],
			"Introduce"[k], "Cases"[k],
			"Introduce"[h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[j, h], "Exact"["binomialZeroSuccessor"[j]],
			"Introduce"[n, ih, k], "Cases"[k],
			"Introduce"[h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[j, h],
			"Have"[h1, n < j], "LinearArithmetic",
			"Have"[h2, n < j + 1], "LinearArithmetic",
			"Rewrite"["binomialPascal"[n, j]], "Rewrite"[ih[j, h1]], "Rewrite"[ih[j + 1, h2]], "Reflexivity"
		}
	],
	numberTheoryTheorem["binomialDiagonal",
		ForAll[{Typed[n, NonNegativeIntegers]}, Binomial[n, n] == 1],
		{
			"Introduce"[n], "Induction"[n], "Reflexivity",
			"Introduce"[n, ih],
			"Have"[h, n < n + 1], "LinearArithmetic",
			"Rewrite"["binomialPascal"[n, n]], "Rewrite"[ih], "Rewrite"["binomialVanishes"[n, n + 1, h]], "Reflexivity"
		}
	],
	numberTheoryTheorem["binomialOne",
		ForAll[{Typed[n, NonNegativeIntegers]}, Binomial[n, 1] == n],
		{
			"Introduce"[n], "Induction"[n], "Reflexivity",
			"Introduce"[n, ih],
			"Have"[pascal, Binomial[n + 1, 1] == Binomial[n, 0] + Binomial[n, 1]], "Exact"["binomialPascal"[n, 0]],
			"Rewrite"[pascal], "Rewrite"[ih], "Rewrite"["binomialZero"[n]], "Ring"
		}
	],
	(* (k + 1) C(n + 1, k + 1) == (n + 1) C(n, k): by induction on n for every k; at k + 1 = j + 2 Pascal's rule twice
	   and the hypothesis at j and j + 1 are the polynomial identities the equation is a combination of *)
	numberTheoryTheorem["binomialAbsorption",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, (k + 1) Binomial[n + 1, k + 1] == (n + 1) Binomial[n, k]],
		{
			"Introduce"[n], "Induction"[n],
			"Introduce"[k], "Cases"[k], "Reflexivity", "Introduce"[j], "Reflexivity",
			"Introduce"[n, ih, k], "Cases"[k],
			"Have"[one, Binomial[n + 2, 1] == n + 2], "Exact"["binomialOne"[n + 2]],
			"Change"[1 Binomial[n + 2, 1] == (n + 2) Binomial[n + 1, 0]], "Rewrite"[one], "Rewrite"["binomialZero"[n + 1]], "Ring",
			"Introduce"[j],
			"Have"[p1, Binomial[n + 2, j + 2] == Binomial[n + 1, j + 1] + Binomial[n + 1, j + 2]], "Exact"["binomialPascal"[n + 1, j + 1]],
			"Have"[p2, Binomial[n + 1, j + 1] == Binomial[n, j] + Binomial[n, j + 1]], "Exact"["binomialPascal"[n, j]],
			"Have"[i1, (j + 2) Binomial[n + 1, j + 2] == (n + 1) Binomial[n, j + 1]], "Exact"[ih[j + 1]],
			"Have"[i2, (j + 1) Binomial[n + 1, j + 1] == (n + 1) Binomial[n, j]], "Exact"[ih[j]],
			"Change"[(j + 2) Binomial[n + 2, j + 2] == (n + 2) Binomial[n + 1, j + 1]],
			"PolynomialReduce"
		}
	],

	(* The factorial of a natural number, by its recursion, so that its rules hold by computation: 0! is 1 and (n + 1)! is
	   (n + 1) n!; it is at least 1, by induction *)
	TypeTheoryDefinition[Factorial, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			1,
			Function[{Typed[j, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, (j + 1) r],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	numberTheoryTheorem["factorialZero", Factorial[0] == 1, {"Reflexivity"}],
	numberTheoryTheorem["factorialSuccessor", ForAll[{Typed[n, NonNegativeIntegers]}, Factorial[n + 1] == (n + 1) Factorial[n]], {"Introduce"[n], "Reflexivity"}],
	numberTheoryTheorem["factorialPositive",
		ForAll[{Typed[n, NonNegativeIntegers]}, 1 <= Factorial[n]],
		{"Introduce"[n], "Induction"[n], "Change"[1 <= 1], "LinearArithmetic", "Introduce"[j, ih], "Rewrite"["factorialSuccessor"[j]], "NonlinearArithmetic"}
	],

	(* The sum of the k-th powers of the divisors of n, by recursion on the candidates 1 <= d <= n: at d + 1 the sum so far
	   gains (d + 1)^k where d + 1 divides n, decided by its remainder. Its value at a positive n is Wolfram's; at 0, where
	   Wolfram leaves DivisorSigma unevaluated, the sum is empty and 0, "divisorSigmaZero" *)
	TypeTheoryDefinition[DivisorSigma, Typed[
		Function[{Typed[k, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + (d + 1)^k, "equal"[Mod[n, d + 1], 0]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	numberTheoryTheorem["divisorSigmaZero", ForAll[{Typed[k, NonNegativeIntegers]}, DivisorSigma[k, 0] == 0], {"Introduce"[k], "Reflexivity"}],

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
	],
	(* The quotient and the remainder are the only ones: where n == s q + r with r below s, q is Quotient[n, s] and r is
	   Mod[n, s]. A quotient other than q, below it or above it, would put the remainder at s or beyond, which takes the
	   product of the order of the quotients with 1 <= s: the cases of the order, the two strict ones absurd. *)
	numberTheoryTheorem["quotientUnique",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[q, NonNegativeIntegers], Typed[r, NonNegativeIntegers]},
			Implies[r < s, Implies[n == s q + r, Quotient[n, s] == q]]
		],
		{
			"Introduce"[n, s, q, r, hr, hn],
			"Have"[positive, 1 <= s], "LinearArithmetic",
			"Have"[identity, n == s Quotient[n, s] + Mod[n, s]], "Exact"["divisionIdentity"[n, s]],
			"Have"[bound, Mod[n, s] < s], "Exact"["remainderLess"[n, s, positive]],
			"Cases"["lessEqualTotality"[Quotient[n, s], q]],
			"Introduce"[c1], "Cases"["lessEqualTotality"[q, Quotient[n, s]]],
			"Introduce"[c2], "LinearArithmetic",
			"Introduce"[c2], "Have"[absurd, Typed[False, TypeUniverse[0]]], "NonlinearArithmetic", "Exact"[InductiveRecursor[False][Function[{Typed[f, False]}, Quotient[n, s] == q], absurd]],
			"Introduce"[c1], "Have"[absurd, Typed[False, TypeUniverse[0]]], "NonlinearArithmetic", "Exact"[InductiveRecursor[False][Function[{Typed[f, False]}, Quotient[n, s] == q], absurd]]
		}
	],
	numberTheoryTheorem["remainderUnique",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[q, NonNegativeIntegers], Typed[r, NonNegativeIntegers]},
			Implies[r < s, Implies[n == s q + r, Mod[n, s] == r]]
		],
		{
			"Introduce"[n, s, q, r, hr, hn],
			"Have"[quotient, Quotient[n, s] == q], "Exact"["quotientUnique"[n, s, q, r, hr, hn]],
			"Have"[identity, n == s Quotient[n, s] + Mod[n, s]], "Exact"["divisionIdentity"[n, s]],
			"Rewrite"[quotient, "At" -> identity],
			"LinearArithmetic"
		}
	],
	(* The remainder of a sum or a product by a divisor other than 0 is that of the sum or the product of the remainders:
	   the division identities of the two and of the remainders' sum or product give the dividend as s q + r, the quotient
	   written out, and the uniqueness of the remainder concludes *)
	numberTheoryTheorem["remainderAddition",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a + b, s] == Mod[Mod[a, s] + Mod[b, s], s]]],
		{
			"Introduce"[a, b, s, positive],
			"Have"[hr, Mod[Mod[a, s] + Mod[b, s], s] < s], "Exact"["remainderLess"[Mod[a, s] + Mod[b, s], s, positive]],
			"Have"[ia, a == s Quotient[a, s] + Mod[a, s]], "Exact"["divisionIdentity"[a, s]],
			"Have"[ib, b == s Quotient[b, s] + Mod[b, s]], "Exact"["divisionIdentity"[b, s]],
			"Have"[ir, Mod[a, s] + Mod[b, s] == s Quotient[Mod[a, s] + Mod[b, s], s] + Mod[Mod[a, s] + Mod[b, s], s]], "Exact"["divisionIdentity"[Mod[a, s] + Mod[b, s], s]],
			"Have"[hn, a + b == s (Quotient[a, s] + Quotient[b, s] + Quotient[Mod[a, s] + Mod[b, s], s]) + Mod[Mod[a, s] + Mod[b, s], s]], "NonlinearArithmetic",
			"Exact"["remainderUnique"[a + b, s, Quotient[a, s] + Quotient[b, s] + Quotient[Mod[a, s] + Mod[b, s], s], Mod[Mod[a, s] + Mod[b, s], s], hr, hn]]
		}
	],
	numberTheoryTheorem["remainderMultiplication",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a b, s] == Mod[Mod[a, s] Mod[b, s], s]]],
		{
			"Introduce"[a, b, s, positive],
			"Have"[hr, Mod[Mod[a, s] Mod[b, s], s] < s], "Exact"["remainderLess"[Mod[a, s] Mod[b, s], s, positive]],
			"Have"[ia, a == s Quotient[a, s] + Mod[a, s]], "Exact"["divisionIdentity"[a, s]],
			"Have"[ib, b == s Quotient[b, s] + Mod[b, s]], "Exact"["divisionIdentity"[b, s]],
			"Have"[ir, Mod[a, s] Mod[b, s] == s Quotient[Mod[a, s] Mod[b, s], s] + Mod[Mod[a, s] Mod[b, s], s]], "Exact"["divisionIdentity"[Mod[a, s] Mod[b, s], s]],
			"Have"[hn, a b == s (s Quotient[a, s] Quotient[b, s] + Quotient[a, s] Mod[b, s] + Mod[a, s] Quotient[b, s] + Quotient[Mod[a, s] Mod[b, s], s]) + Mod[Mod[a, s] Mod[b, s], s]], "PolynomialReduce",
			"Exact"["remainderUnique"[a b, s, s Quotient[a, s] Quotient[b, s] + Quotient[a, s] Mod[b, s] + Mod[a, s] Quotient[b, s] + Quotient[Mod[a, s] Mod[b, s], s], Mod[Mod[a, s] Mod[b, s], s], hr, hn]]
		}
	],
	(* a remainder is its own remainder, by the uniqueness of the remainder with the quotient 0; the provers rewrite with
	   it, as in Mod[a^n a, s] == Mod[Mod[a, s]^n Mod[a, s], s] *)
	numberTheoryTheorem["remainderIdempotent",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[Mod[n, s], s] == Mod[n, s]]],
		{
			"Introduce"[n, s, positive],
			"Have"[hn, Mod[n, s] == s 0 + Mod[n, s]], "LinearArithmetic",
			"Exact"["remainderUnique"[Mod[n, s], s, 0, Mod[n, s], "remainderLess"[n, s, positive], hn]]
		}
	],
	(* a number below the divisor is its own remainder, by the uniqueness of the remainder with the quotient 0 *)
	numberTheoryTheorem["remainderBelow",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[n < s, Mod[n, s] == n]],
		{
			"Introduce"[n, s, h],
			"Have"[hn, n == s 0 + n], "LinearArithmetic",
			"Exact"["remainderUnique"[n, s, 0, n, h, hn]]
		}
	],
	(* by the divisor 0 the remainder is the dividend and the quotient 0, by induction: the remainder counts up and never
	   returns to 0, the quotient never counts *)
	numberTheoryTheorem["remainderZero",
		ForAll[{Typed[n, NonNegativeIntegers]}, Mod[n, 0] == n],
		{"Introduce"[n], "Induction"[n], "Reflexivity", "Introduce"[k, ih], "Change"["successor"[Mod[k, 0]] == "successor"[k]], "Rewrite"[ih]}
	],
	numberTheoryTheorem["quotientZero",
		ForAll[{Typed[n, NonNegativeIntegers]}, Quotient[n, 0] == 0],
		{"Introduce"[n], "Induction"[n], "Reflexivity", "Introduce"[k, ih], "Change"[Quotient[k, 0] == 0], "Exact"[ih]}
	],
	(* a multiple of the divisor added leaves the remainder *)
	numberTheoryTheorem["remainderAddMultiple",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a + s b, s] == Mod[a, s]]],
		{
			"Introduce"[a, b, s, positive],
			"Have"[ia, a == s Quotient[a, s] + Mod[a, s]], "Exact"["divisionIdentity"[a, s]],
			"Have"[hn, a + s b == s (Quotient[a, s] + b) + Mod[a, s]], "PolynomialReduce",
			"Exact"["remainderUnique"[a + s b, s, Quotient[a, s] + b, Mod[a, s], "remainderLess"[a, s, positive], hn]]
		}
	],
	(* Divisibility of natural numbers: every number divides itself, a multiple of a number m divides is one m divides,
	   and m divides the sum of two it divides and the second of two whose sum and first it divides. Each splits m into 0,
	   which divides 0 only (Mod[n, 0] == n), and a successor, where n == m q, the quotient written out, and the uniqueness
	   of the remainder concludes; the second of a sum by the remainder of a multiple of m added *)
	numberTheoryTheorem["divisibleSelf",
		ForAll[{Typed[a, NonNegativeIntegers]}, Divisible[a, a]],
		{
			"Introduce"[a], "Cases"[a],
			"Change"[Mod[0, 0] == 0], "Reflexivity",
			"Introduce"[c], "Change"[Mod[c + 1, c + 1] == 0],
			"Have"[lt, 0 < c + 1], "LinearArithmetic",
			"Have"[e, c + 1 == (c + 1) 1 + 0], "LinearArithmetic",
			"Exact"["remainderUnique"[c + 1, c + 1, 1, 0, lt, e]]
		}
	],
	numberTheoryTheorem["divisibleMultiple",
		ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[q, NonNegativeIntegers]}, Implies[Divisible[n, m], Divisible[n q, m]]],
		{
			"Introduce"[n, m, q], "Cases"[m],
			"Introduce"[h], "Have"[h0, Mod[n, 0] == 0], "Exact"[h], "Rewrite"["remainderZero"[n], "At" -> h0],
			"Change"[Mod[n q, 0] == 0], "Rewrite"["remainderZero"[n q]], "Rewrite"[h0], "NonlinearArithmetic",
			"Introduce"[c, h], "Have"[h0, Mod[n, c + 1] == 0], "Exact"[h],
			"Have"[i, n == (c + 1) Quotient[n, c + 1] + Mod[n, c + 1]], "Exact"["divisionIdentity"[n, c + 1]],
			"Rewrite"[h0, "At" -> i],
			"Have"[e, n q == (c + 1) (Quotient[n, c + 1] q) + 0], "PolynomialReduce",
			"Have"[lt, 0 < c + 1], "LinearArithmetic",
			"Change"[Mod[n q, c + 1] == 0],
			"Exact"["remainderUnique"[n q, c + 1, Quotient[n, c + 1] q, 0, lt, e]]
		}
	],
	numberTheoryTheorem["divisibleAddition",
		ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[Divisible[x, m], Implies[Divisible[y, m], Divisible[x + y, m]]]],
		{
			"Introduce"[x, y, m], "Cases"[m],
			"Introduce"[hx, hy], "Have"[x0, Mod[x, 0] == 0], "Exact"[hx], "Have"[y0, Mod[y, 0] == 0], "Exact"[hy],
			"Rewrite"["remainderZero"[x], "At" -> x0], "Rewrite"["remainderZero"[y], "At" -> y0],
			"Change"[Mod[x + y, 0] == 0], "Rewrite"["remainderZero"[x + y]], "LinearArithmetic",
			"Introduce"[c, hx, hy], "Have"[x0, Mod[x, c + 1] == 0], "Exact"[hx], "Have"[y0, Mod[y, c + 1] == 0], "Exact"[hy],
			"Have"[ix, x == (c + 1) Quotient[x, c + 1] + Mod[x, c + 1]], "Exact"["divisionIdentity"[x, c + 1]],
			"Have"[iy, y == (c + 1) Quotient[y, c + 1] + Mod[y, c + 1]], "Exact"["divisionIdentity"[y, c + 1]],
			"Rewrite"[x0, "At" -> ix], "Rewrite"[y0, "At" -> iy],
			"Have"[e, x + y == (c + 1) (Quotient[x, c + 1] + Quotient[y, c + 1]) + 0], "PolynomialReduce",
			"Have"[lt, 0 < c + 1], "LinearArithmetic",
			"Change"[Mod[x + y, c + 1] == 0],
			"Exact"["remainderUnique"[x + y, c + 1, Quotient[x, c + 1] + Quotient[y, c + 1], 0, lt, e]]
		}
	],
	numberTheoryTheorem["divisibleCancellation",
		ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[Divisible[x + y, m], Implies[Divisible[x, m], Divisible[y, m]]]],
		{
			"Introduce"[x, y, m], "Cases"[m],
			"Introduce"[hs, hx], "Have"[s0, Mod[x + y, 0] == 0], "Exact"[hs], "Have"[x0, Mod[x, 0] == 0], "Exact"[hx],
			"Rewrite"["remainderZero"[x + y], "At" -> s0], "Rewrite"["remainderZero"[x], "At" -> x0],
			"Change"[Mod[y, 0] == 0], "Rewrite"["remainderZero"[y]], "LinearArithmetic",
			"Introduce"[c, hs, hx], "Have"[s0, Mod[x + y, c + 1] == 0], "Exact"[hs], "Have"[x0, Mod[x, c + 1] == 0], "Exact"[hx],
			"Have"[ix, x == (c + 1) Quotient[x, c + 1] + Mod[x, c + 1]], "Exact"["divisionIdentity"[x, c + 1]],
			"Rewrite"[x0, "At" -> ix],
			"Have"[p, 1 <= c + 1], "LinearArithmetic",
			"Have"[m1, Mod[y + (c + 1) Quotient[x, c + 1], c + 1] == Mod[y, c + 1]], "Exact"["remainderAddMultiple"[y, Quotient[x, c + 1], c + 1, p]],
			"Have"[e, y + (c + 1) Quotient[x, c + 1] == x + y], "PolynomialReduce",
			"Rewrite"[e, "At" -> m1],
			"Change"[Mod[y, c + 1] == 0], "Rewrite"[m1, "RightToLeft"], "Exact"[s0]
		}
	],

	(* A statement about every number below a bound is decidable where it is about each number: the decision of
	   ForAll[k, k < m \[Implies] property[k]], by recursion on m, decides property[m] at m + 1 and stops where it
	   fails, and otherwise takes the decision below m; a number below m + 1 is below m or m itself, by the cases of
	   k <= m. The lemmas of the decision are proved where they are used, not declared, since a theorem whose
	   conclusion is an order or a disjunction of variables, as d <= p, would be tried by the provers at every goal of
	   that form. *)
	TypeTheoryDefinition["boundedForAllDecidable", Typed[
		Function[
			{Typed[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], Typed[m, NonNegativeIntegers]},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[j, NonNegativeIntegers]}, Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j, property[k]]]]],
				"decidableTrue"[Function[{Typed[k, NonNegativeIntegers], Typed[h, k < 0]}, Construct["falseElimination", property[k], "successorNotLessEqualZero"[k][h]]]],
				Function[{Typed[j, NonNegativeIntegers], Typed[previous, Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j, property[k]]]]]}, InductiveRecursor[Decidable][
					Function[{Typed[t, Decidable[property[j]]]}, Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j + 1, property[k]]]]],
					Function[{Typed[g, Not[property[j]]]}, "decidableFalse"[
						Function[{Typed[all, ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j + 1, property[k]]]]}, g[all[j, "lessEqualReflexivity"]]]
					]],
					Function[{Typed[g, property[j]]}, InductiveRecursor[Decidable][
						Function[{Typed[t, Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j, property[k]]]]]}, Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j + 1, property[k]]]]],
						Function[{Typed[h, Not[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j, property[k]]]]]}, "decidableFalse"[
							Function[{Typed[all, ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j + 1, property[k]]]]}, h[Function[{Typed[k, NonNegativeIntegers], Typed[below, k < j]}, all[k, "lessEqualStep"[below]]]]]
						]],
						Function[{Typed[h, ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < j, property[k]]]]}, "decidableTrue"[
							Function[{Typed[k, NonNegativeIntegers], Typed[below, k < j + 1]}, InductiveRecursor[Or][
								Function[{Typed[s, Or[k < j, k == j]]}, property[k]],
								Function[{Typed[lower, k < j]}, h[k, lower]],
								Function[{Typed[same, k == j]}, Construct["equalitySubstitution", NonNegativeIntegers, property, j, k, "equalitySymmetry"[same], g]],
								InductiveRecursor[LessEqual][
									Function[{Typed[i, NonNegativeIntegers], Typed[t, k <= i]}, Or[k < i, k == i]],
									"orIntroductionRight"["equalityReflexivity"[k]],
									Function[{Typed[i, NonNegativeIntegers], Typed[t, k <= i], Typed[r, Or[k < i, k == i]]}, "orIntroductionLeft"["lessEqualSuccessor"[t]]],
									"lessEqualPredecessor"[below]
								]
							]]
						]],
						previous
					]],
					decision[j]
				]],
				m
			]
		],
		ForAll[
			{Typed[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], Typed[m, NonNegativeIntegers]},
			Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < m, property[k]]]]
		]
	]],
	(* So is a statement that some number below a bound has the property: by recursion on m, the decision at m + 1
	   finds m where property[m] holds and otherwise takes the decision below m, since a number below m + 1 is below m
	   or m itself *)
	TypeTheoryDefinition["boundedExistsDecidable", Typed[
		Function[
			{Typed[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], Typed[m, NonNegativeIntegers]},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[j, NonNegativeIntegers]}, Decidable[Exists[{Typed[k, NonNegativeIntegers]}, k < j && property[k]]]],
				"decidableFalse"[Function[{Typed[found, Exists[{Typed[k, NonNegativeIntegers]}, k < 0 && property[k]]]}, InductiveRecursor[Exists][
					Function[{Typed[w, Exists[{Typed[k, NonNegativeIntegers]}, k < 0 && property[k]]]}, False],
					Function[{Typed[k, NonNegativeIntegers], Typed[r, k < 0 && property[k]]}, "successorNotLessEqualZero"[k]["andEliminationLeft"[r]]],
					found
				]]],
				Function[{Typed[j, NonNegativeIntegers], Typed[previous, Decidable[Exists[{Typed[k, NonNegativeIntegers]}, k < j && property[k]]]]}, InductiveRecursor[Decidable][
					Function[{Typed[t, Decidable[property[j]]]}, Decidable[Exists[{Typed[k, NonNegativeIntegers]}, k < j + 1 && property[k]]]],
					Function[{Typed[g, Not[property[j]]]}, InductiveRecursor[Decidable][
						Function[{Typed[t, Decidable[Exists[{Typed[k, NonNegativeIntegers]}, k < j && property[k]]]]}, Decidable[Exists[{Typed[k, NonNegativeIntegers]}, k < j + 1 && property[k]]]],
						Function[{Typed[h, Not[Exists[{Typed[k, NonNegativeIntegers]}, k < j && property[k]]]]}, "decidableFalse"[
							Function[{Typed[found, Exists[{Typed[k, NonNegativeIntegers]}, k < j + 1 && property[k]]]}, InductiveRecursor[Exists][
								Function[{Typed[w, Exists[{Typed[k, NonNegativeIntegers]}, k < j + 1 && property[k]]]}, False],
								Function[{Typed[k, NonNegativeIntegers], Typed[r, k < j + 1 && property[k]]}, InductiveRecursor[Or][
									Function[{Typed[s, Or[k < j, k == j]]}, False],
									Function[{Typed[lower, k < j]}, h["existsIntroduction"[k, "andIntroduction"[lower, "andEliminationRight"[r]]]]],
									Function[{Typed[same, k == j]}, g[Construct["equalitySubstitution", NonNegativeIntegers, property, k, j, same, "andEliminationRight"[r]]]],
									InductiveRecursor[LessEqual][
										Function[{Typed[i, NonNegativeIntegers], Typed[t, k <= i]}, Or[k < i, k == i]],
										"orIntroductionRight"["equalityReflexivity"[k]],
										Function[{Typed[i, NonNegativeIntegers], Typed[t, k <= i], Typed[o, Or[k < i, k == i]]}, "orIntroductionLeft"["lessEqualSuccessor"[t]]],
										"lessEqualPredecessor"["andEliminationLeft"[r]]
									]
								]],
								found
							]]
						]],
						Function[{Typed[h, Exists[{Typed[k, NonNegativeIntegers]}, k < j && property[k]]]}, "decidableTrue"[InductiveRecursor[Exists][
							Function[{Typed[w, Exists[{Typed[k, NonNegativeIntegers]}, k < j && property[k]]]}, Exists[{Typed[k, NonNegativeIntegers]}, k < j + 1 && property[k]]],
							Function[{Typed[k, NonNegativeIntegers], Typed[r, k < j && property[k]]}, "existsIntroduction"[k, "andIntroduction"["lessEqualStep"["andEliminationLeft"[r]], "andEliminationRight"[r]]]],
							h
						]]],
						previous
					]],
					Function[{Typed[g, property[j]]}, "decidableTrue"["existsIntroduction"[j, "andIntroduction"["lessEqualReflexivity", g]]]],
					decision[j]
				]],
				m
			]
		],
		ForAll[
			{Typed[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], Typed[m, NonNegativeIntegers]},
			Decidable[Exists[{Typed[k, NonNegativeIntegers]}, k < m && property[k]]]
		]
	]],
	(* The natural numbers k with l <= k <= m are l + j for the j up to the width of the range, Subtract[m, l]: a k in
	   the range is l + j with j at most the width, k and m being l + j and k + i, so that m - l is j + i, and the range
	   is not empty; and where it is not, each l + j with j at most the width is in it. The width is in each conclusion,
	   so that the provers try neither at a goal that is any order. *)
	numberTheoryTheorem["rangeIndex",
		ForAll[{Typed[l, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[l <= k && k <= m,
			l <= m && Exists[{Typed[j, NonNegativeIntegers]}, j <= Subtract[m, l] && k == l + j]
		]],
		{
			"Introduce"[l, m, k, within],
			"Have"[lower, l <= k], "Exact"["andEliminationLeft"[within]],
			"Have"[upper, k <= m], "Exact"["andEliminationRight"[within]],
			"Cases"["lessEqualWitness"[l, k, lower]], "Introduce"[j, below],
			"Cases"["lessEqualWitness"[k, m, upper]], "Introduce"[i, above],
			"Have"[relation, m + 0 == (j + i) + l], "LinearArithmetic",
			"Have"[width, Subtract[m, l] == Subtract[j + i, 0]], "Exact"["subtractionOfRelation"[m, l, j + i, 0, relation]],
			"Have"[bounded, j <= Subtract[m, l]], "Rewrite"[width], "Change"[j <= j + i], "LinearArithmetic",
			"Have"[nonempty, l <= m], "LinearArithmetic",
			"Exact"["andIntroduction"[nonempty, "existsIntroduction"[j, "andIntroduction"[bounded, below]]]]
		}
	],
	numberTheoryTheorem["rangeElement",
		ForAll[{Typed[l, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[j, NonNegativeIntegers]}, Implies[l <= m, Implies[j <= Subtract[m, l],
			l <= l + j && l + j <= m
		]]],
		{
			"Introduce"[l, m, j, nonempty, bounded],
			"Cases"["lessEqualWitness"[l, m, nonempty]], "Introduce"[n, whole],
			"Have"[relation, m + 0 == n + l], "LinearArithmetic",
			"Have"[width, Subtract[m, l] == Subtract[n, 0]], "Exact"["subtractionOfRelation"[m, l, n, 0, relation]],
			"Rewrite"[width, "At" -> bounded],
			"Have"[within, j <= n], "Exact"[bounded],
			"Have"[first, l <= l + j], "LinearArithmetic",
			"Have"[second, l + j <= m], "LinearArithmetic",
			"Exact"["andIntroduction"[first, second]]
		}
	],
	(* The statements over a range that TypeTheoryFormalize reads AllTrue and AnyTrue over Range[l, m] as,
	   ForAll[k, l <= k && k <= m \[Implies] property[k]] and Exists[k, l <= k && k <= m && property[k]], are decidable
	   where the property is of each number: instances, so that Decide computes them, by the decision of l <= m, true of
	   the ForAll and false of the Exists where the range is empty, and otherwise by the decision of property[l + j] for
	   the j up to the width, "boundedForAllDecidable" and "boundedExistsDecidable", in m - l + 1 steps, which
	   "rangeIndex" and "rangeElement" carry to the range. The search finds the decision of the property under the
	   binder of k, so that a property with quantifiers over ranges of its own is decided too. *)
	TypeTheoryDefinition["rangeForAllDecidable", Typed[
		Function[
			{
				TypedImplicit[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[l, NonNegativeIntegers], Typed[m, NonNegativeIntegers],
				Annotation[Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], "InstanceImplicit"]
			},
			InductiveRecursor[Decidable][
				Function[{Typed[t, Decidable[l <= m]]}, Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[l <= k && k <= m, property[k]]]]],
				Function[{Typed[empty, Not[l <= m]]}, "decidableTrue"[
					Function[{Typed[k, NonNegativeIntegers], Typed[within, l <= k && k <= m]}, Construct["falseElimination", property[k], empty["andEliminationLeft"["rangeIndex"[l, m, k, within]]]]]
				]],
				Function[{Typed[nonempty, l <= m]}, InductiveRecursor[Decidable][
					Function[
						{Typed[t, Decidable[ForAll[{Typed[j, NonNegativeIntegers]}, Implies[j < Subtract[m, l] + 1, property[l + j]]]]]},
						Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[l <= k && k <= m, property[k]]]]
					],
					Function[{Typed[h, Not[ForAll[{Typed[j, NonNegativeIntegers]}, Implies[j < Subtract[m, l] + 1, property[l + j]]]]]}, "decidableFalse"[
						Function[{Typed[all, ForAll[{Typed[k, NonNegativeIntegers]}, Implies[l <= k && k <= m, property[k]]]]}, h[
							Function[{Typed[j, NonNegativeIntegers], Typed[below, j < Subtract[m, l] + 1]}, all[l + j, "rangeElement"[l, m, j, nonempty, "lessEqualPredecessor"[below]]]]
						]]
					]],
					Function[{Typed[h, ForAll[{Typed[j, NonNegativeIntegers]}, Implies[j < Subtract[m, l] + 1, property[l + j]]]]}, "decidableTrue"[
						Function[{Typed[k, NonNegativeIntegers], Typed[within, l <= k && k <= m]}, InductiveRecursor[Exists][
							Function[{Typed[w, Exists[{Typed[j, NonNegativeIntegers]}, j <= Subtract[m, l] && k == l + j]]}, property[k]],
							Function[{Typed[j, NonNegativeIntegers], Typed[r, j <= Subtract[m, l] && k == l + j]}, Construct[
								"equalitySubstitution",
								NonNegativeIntegers,
								property,
								l + j,
								k,
								"equalitySymmetry"["andEliminationRight"[r]],
								h[j, "lessEqualSuccessor"["andEliminationLeft"[r]]]
							]],
							"andEliminationRight"["rangeIndex"[l, m, k, within]]
						]]
					]],
					"boundedForAllDecidable"[
						Function[{Typed[j, NonNegativeIntegers]}, property[l + j]],
						Function[{Typed[j, NonNegativeIntegers]}, decision[l + j]],
						Subtract[m, l] + 1
					]
				]],
				"lessEqualDecidable"[l, m]
			]
		],
		ForAll[
			{
				TypedImplicit[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[l, NonNegativeIntegers], Typed[m, NonNegativeIntegers],
				Annotation[Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], "InstanceImplicit"]
			},
			Decidable[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[l <= k && k <= m, property[k]]]]
		]
	], "Instance" -> True],
	(* l <= k && k <= m && property[k] is l <= k && (k <= m && property[k]) *)
	TypeTheoryDefinition["rangeExistsDecidable", Typed[
		Function[
			{
				TypedImplicit[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[l, NonNegativeIntegers], Typed[m, NonNegativeIntegers],
				Annotation[Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], "InstanceImplicit"]
			},
			InductiveRecursor[Decidable][
				Function[{Typed[t, Decidable[l <= m]]}, Decidable[Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]],
				Function[{Typed[empty, Not[l <= m]]}, "decidableFalse"[
					Function[{Typed[found, Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]}, InductiveRecursor[Exists][
						Function[{Typed[w, Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]}, False],
						Function[{Typed[k, NonNegativeIntegers], Typed[r, l <= k && k <= m && property[k]]},
							empty["andEliminationLeft"["rangeIndex"[l, m, k, "andIntroduction"["andEliminationLeft"[r], "andEliminationLeft"["andEliminationRight"[r]]]]]]
						],
						found
					]]
				]],
				Function[{Typed[nonempty, l <= m]}, InductiveRecursor[Decidable][
					Function[
						{Typed[t, Decidable[Exists[{Typed[j, NonNegativeIntegers]}, j < Subtract[m, l] + 1 && property[l + j]]]]},
						Decidable[Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]
					],
					Function[{Typed[h, Not[Exists[{Typed[j, NonNegativeIntegers]}, j < Subtract[m, l] + 1 && property[l + j]]]]}, "decidableFalse"[
						Function[{Typed[found, Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]}, InductiveRecursor[Exists][
							Function[{Typed[w, Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]}, False],
							Function[{Typed[k, NonNegativeIntegers], Typed[r, l <= k && k <= m && property[k]]}, InductiveRecursor[Exists][
								Function[{Typed[w, Exists[{Typed[j, NonNegativeIntegers]}, j <= Subtract[m, l] && k == l + j]]}, False],
								Function[{Typed[j, NonNegativeIntegers], Typed[s, j <= Subtract[m, l] && k == l + j]}, h["existsIntroduction"[j, "andIntroduction"[
									"lessEqualSuccessor"["andEliminationLeft"[s]],
									Construct["equalitySubstitution", NonNegativeIntegers, property, k, l + j, "andEliminationRight"[s], "andEliminationRight"["andEliminationRight"[r]]]
								]]]],
								"andEliminationRight"["rangeIndex"[l, m, k, "andIntroduction"["andEliminationLeft"[r], "andEliminationLeft"["andEliminationRight"[r]]]]]
							]],
							found
						]]
					]],
					Function[{Typed[h, Exists[{Typed[j, NonNegativeIntegers]}, j < Subtract[m, l] + 1 && property[l + j]]]}, "decidableTrue"[InductiveRecursor[Exists][
						Function[{Typed[w, Exists[{Typed[j, NonNegativeIntegers]}, j < Subtract[m, l] + 1 && property[l + j]]]}, Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]],
						Function[{Typed[j, NonNegativeIntegers], Typed[r, j < Subtract[m, l] + 1 && property[l + j]]}, "existsIntroduction"[l + j, "andIntroduction"[
							"andEliminationLeft"["rangeElement"[l, m, j, nonempty, "lessEqualPredecessor"["andEliminationLeft"[r]]]],
							"andIntroduction"["andEliminationRight"["rangeElement"[l, m, j, nonempty, "lessEqualPredecessor"["andEliminationLeft"[r]]]], "andEliminationRight"[r]]
						]]],
						h
					]]],
					"boundedExistsDecidable"[
						Function[{Typed[j, NonNegativeIntegers]}, property[l + j]],
						Function[{Typed[j, NonNegativeIntegers]}, decision[l + j]],
						Subtract[m, l] + 1
					]
				]],
				"lessEqualDecidable"[l, m]
			]
		],
		ForAll[
			{
				TypedImplicit[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[l, NonNegativeIntegers], Typed[m, NonNegativeIntegers],
				Annotation[Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], "InstanceImplicit"]
			},
			Decidable[Exists[{Typed[k, NonNegativeIntegers]}, l <= k && k <= m && property[k]]]
		]
	], "Instance" -> True],
	(* Where p < s s and the divisors below s are 1 and p, so are all the divisors: a divisor d at s or above has its
	   cofactor Quotient[p, d] below s, since s s <= d Quotient[p, d] == p fails, so the cofactor is 1, and d is p, or
	   p, which s <= d <= p excludes, d being at most p since the remainder of p by anything above it is p itself. *)
	numberTheoryTheorem["divisorsBelowSquareRoot",
		ForAll[{Typed[p, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[2 <= p, Implies[p < s s, Implies[
			ForAll[{Typed[d, NonNegativeIntegers]}, Implies[d < s, Implies[Divisible[p, d], d == 1 || d == p]]],
			ForAll[{Typed[d, NonNegativeIntegers]}, Implies[Divisible[p, d], d == 1 || d == p]]
		]]]],
		{
			"Introduce"[p, s, two, square, small, d, divides],
			"Cases"["lessEqualTotality"[s, d]],
			"Introduce"[above],
			"Have"[zero, Mod[p, d] == 0], "Exact"[divides],
			"Have"[identity, p == d Quotient[p, d] + Mod[p, d]], "Exact"["divisionIdentity"[p, d]],
			"Rewrite"[zero, "At" -> identity],
			"Have"[positive, 1 <= p], "LinearArithmetic",
			"Have"[bound, d <= p], "Cases"["lessEqualTotality"[d, p]], "Introduce"[c], "Assumption",
			"Introduce"[c], "Have"[itself, Mod[p, d] == p], "Exact"["remainderBelow"[p, d, c]], "Rewrite"[zero, "At" -> itself], "LinearArithmetic",
			"Cases"["lessEqualTotality"[s, Quotient[p, d]]],
			"Introduce"[large], "Have"[absurd, Typed[False, TypeUniverse[0]]], "NonlinearArithmetic", "Exact"[InductiveRecursor[False][Function[{Typed[f, False]}, d == 1 || d == p], absurd]],
			"Introduce"[below],
			"Cases"["lessEqualTotality"[1, Quotient[p, d]]],
			"Introduce"[nonzero],
			"Have"[product, p == Quotient[p, d] d + 0], "LinearArithmetic",
			"Have"[cofactor, Divisible[p, Quotient[p, d]]], "Exact"["remainderUnique"[p, Quotient[p, d], d, 0, nonzero, product]],
			"Cases"[small[Quotient[p, d], below, cofactor]],
			"Introduce"[one], "Rewrite"[one, "At" -> identity], "Apply"["orIntroductionRight"], "LinearArithmetic",
			"Introduce"[same], "Have"[absurd, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"[InductiveRecursor[False][Function[{Typed[f, False]}, d == 1 || d == p], absurd]],
			"Introduce"[nothing], "Have"[none, Quotient[p, d] == 0], "LinearArithmetic", "Rewrite"[none, "At" -> identity],
			"Have"[absurd, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"[InductiveRecursor[False][Function[{Typed[f, False]}, d == 1 || d == p], absurd]],
			"Introduce"[c], "Exact"[small[d, c, divides]]
		}
	],
	numberTheoryTheorem["successorSquareAbove", ForAll[{Typed[n, NonNegativeIntegers]}, n < (n + 1) (n + 1)], {"Introduce"[n], Automatic}],
	(* Whether a number is prime is decided by its divisors below a bound s with p < s s: 2 <= p first, then the divisors
	   below s by "boundedForAllDecidable", each one 1 or p. The bound is 1 more than the square root, by Newton's
	   iteration from p, x to Quotient[x + Quotient[p, x], 2], down to the first x with x x <= p; the decision checks
	   p < s s by computation and takes p + 1 where it fails, so that it needs no proof of the iteration. The search
	   goes about Sqrt[p] deep. *)
	TypeTheoryDefinition["squareRootBound", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[x, NonNegativeIntegers]}, x + 1],
			Function[{Typed[i, NonNegativeIntegers], Typed[iterate, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[x, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], iterate[Quotient[x + Quotient[n, x], 2]], x + 1, "lessEqual"[x x, n]]
			]],
			n
		][n]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The integer square root of n, the greatest r with r r <= n, which Floor[Sqrt[n]] computes: one less than the
	   bound, since Newton's iterates from n stay at least the root and fall while their square is above n, so that the
	   first whose square is at most n is the root, reached within n steps *)
	TypeTheoryDefinition["integerSquareRoot", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, Subtract["squareRootBound"[n], 1]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["primeDecisionBelow", Typed[
		Function[{Typed[p, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[two, 2 <= p], Typed[square, p < s s]}, InductiveRecursor[Decidable][
			Function[{Typed[t, Decidable[ForAll[{Typed[d, NonNegativeIntegers]}, Implies[d < s, Implies[Divisible[p, d], d == 1 || d == p]]]]]}, Decidable[PrimeQ[p]]],
			Function[{Typed[g, Not[ForAll[{Typed[d, NonNegativeIntegers]}, Implies[d < s, Implies[Divisible[p, d], d == 1 || d == p]]]]]}, "decidableFalse"[
				Function[{Typed[prime, PrimeQ[p]]}, g[Function[{Typed[d, NonNegativeIntegers], Typed[below, d < s]}, "andEliminationRight"[prime][d]]]]
			]],
			Function[{Typed[g, ForAll[{Typed[d, NonNegativeIntegers]}, Implies[d < s, Implies[Divisible[p, d], d == 1 || d == p]]]]}, "decidableTrue"[
				"andIntroduction"[two, "divisorsBelowSquareRoot"[p, s, two, square, g]]
			]],
			"boundedForAllDecidable"[
				Function[{Typed[d, NonNegativeIntegers]}, Implies[Divisible[p, d], d == 1 || d == p]],
				Function[{Typed[d, NonNegativeIntegers]}, Construct[
					"impliesDecidable",
					Divisible[p, d],
					d == 1 || d == p,
					"divisibleDecidable"[p, d],
					Construct["orDecidable", d == 1, d == p, "naturalNumberEqualityDecidable"[d, 1], "naturalNumberEqualityDecidable"[d, p]]
				]],
				s
			]
		]],
		ForAll[{Typed[p, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[two, 2 <= p], Typed[square, p < s s]}, Decidable[PrimeQ[p]]]
	]],
	TypeTheoryDefinition["primeDecidable", Typed[
		Function[{Typed[p, NonNegativeIntegers]}, InductiveRecursor[Decidable][
			Function[{Typed[t, Decidable[2 <= p]]}, Decidable[PrimeQ[p]]],
			Function[{Typed[h, Not[2 <= p]]}, "decidableFalse"[Function[{Typed[prime, PrimeQ[p]]}, h["andEliminationLeft"[prime]]]]],
			Function[{Typed[h, 2 <= p]}, InductiveRecursor[Decidable][
				Function[{Typed[t, Decidable[p + 1 <= "squareRootBound"[p] "squareRootBound"[p]]]}, Decidable[PrimeQ[p]]],
				Function[{Typed[g, Not[p + 1 <= "squareRootBound"[p] "squareRootBound"[p]]]}, "primeDecisionBelow"[p, p + 1, h, "successorSquareAbove"[p]]],
				Function[{Typed[g, p + 1 <= "squareRootBound"[p] "squareRootBound"[p]]}, "primeDecisionBelow"[p, "squareRootBound"[p], h, g]],
				"lessEqualDecidable"[p + 1, "squareRootBound"[p] "squareRootBound"[p]]
			]],
			"lessEqualDecidable"[2, p]
		]],
		ForAll[{Typed[p, NonNegativeIntegers]}, Decidable[PrimeQ[p]]]
	], "Instance" -> True],

	(* The greatest common divisor of natural numbers, by Euclid's algorithm, GCD[a, 0] = a and GCD[a, b] =
	   GCD[b, Mod[a, b]], whose calls lower the second argument and recur on nothing structurally. "gcdFuel"[k, a, b] is
	   the algorithm with at most k steps, a when they run out; b + 1 steps are enough, as each lowers b by at least 1,
	   so GCD[a, b] is "gcdFuel"[b + 1, a, b], the reading TypeTheoryFormalize gives Euclid's algorithm. Any two fuels
	   above b agree, by induction on one of them for every other and every a and b; the algorithm's equations follow,
	   "gcdZero" by computation and "gcdStep" from the fuels b and Mod[a, b] + 1, both above Mod[a, b] *)
	TypeTheoryDefinition["gcdFuel", Typed[
		Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, a],
			Function[{Typed[j, NonNegativeIntegers], Typed[g, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, If[b == 0, a, g[b, Mod[a, b]]]]
			],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[GCD, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "gcdFuel"[b + 1, a, b]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerAbsoluteNatural", Typed[
		Function[{Typed[x, Integers]}, With[{parts = "integerNormalPair"[x]}, parts[[1]] + parts[[2]]]],
		Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerGCD", Typed[
		Function[{Typed[a, Integers], Typed[b, Integers]}, GCD["integerAbsoluteNatural"[a], "integerAbsoluteNatural"[b]]],
		Integers -> Integers -> NonNegativeIntegers
	]],
	(* In Euclid's step the coefficients for [b, a mod b] become [v, u - v floor(a/b)] for [a, b]. *)
	TypeTheoryDefinition["gcdCoefficientsWithin", Typed[
		Function[{Typed[fuel, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> CartesianProductType[Integers, Integers]],
			Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "pair"[1, 0]],
			Function[
				{Typed[j, NonNegativeIntegers], Typed[previous, NonNegativeIntegers -> NonNegativeIntegers -> CartesianProductType[Integers, Integers]]},
				Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, If[b == 0, "pair"[If[a == 0, 0, 1], 0],
					With[{coefficients = previous[b, Mod[a, b]]}, "pair"[
						coefficients[[2]],
						coefficients[[1]] - coefficients[[2]] "integerOfNatural"[Quotient[a, b]]
					]]
				]]
			],
			fuel
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> CartesianProductType[Integers, Integers]
	]],
	TypeTheoryDefinition[ExtendedGCD, Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, With[{a = "integerAbsoluteNatural"[x], b = "integerAbsoluteNatural"[y]},
			With[{coefficients = "gcdCoefficientsWithin"[b + 1, a, b]}, "pair"[
				GCD[a, b],
				"pair"[If[x < 0, -coefficients[[1]], coefficients[[1]]], If[y < 0, -coefficients[[2]], coefficients[[2]]]]
			]]
		]],
		Integers -> Integers -> CartesianProductType[NonNegativeIntegers, CartesianProductType[Integers, Integers]]
	]],
	TypeTheoryDefinition["integerPrime", Typed[
		Function[{Typed[x, Integers]}, PrimeQ["integerAbsoluteNatural"[x]]],
		Integers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["integerPrimeDecidable", Typed[
		Function[{Typed[x, Integers]}, "primeDecidable"["integerAbsoluteNatural"[x]]],
		ForAll[{Typed[x, Integers]}, Decidable["integerPrime"[x]]]
	], "Instance" -> True],
	(* A bounded search tests candidates in order and yields zero when none satisfies the predicate. *)
	TypeTheoryDefinition["firstNaturalFrom", Typed[
		Function[{Typed[test, NonNegativeIntegers -> Booleans], Typed[count, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[k, NonNegativeIntegers]}, 0],
			Function[{Typed[j, NonNegativeIntegers], Typed[search, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[k, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], search[k + 1], k, test[k]]
			]],
			count
		]],
		(NonNegativeIntegers -> Booleans) -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* For a unit modulo a positive m, its order is at most m. Mod[1, m] also covers m = 1. Where no exponent gives 1,
	   at a modulus 0 or a base not coprime to it, where Wolfram leaves MultiplicativeOrder unevaluated, the search
	   gives 0. *)
	TypeTheoryDefinition[MultiplicativeOrder, Typed[
		Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers]}, With[{modulus = "integerOfNatural"[m]},
			"firstNaturalFrom"[Function[{Typed[k, NonNegativeIntegers]}, DecideProposition["integerPowerMod"[a, k, modulus] == "integerMod"["integerOfNatural"[1], modulus]]], m, 1]
		]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The representative of the inverse at a positive modulus lies among the residues 0 through m - 1. Where there is
	   none, where Wolfram's ModularInverse fails, the search gives 0. *)
	TypeTheoryDefinition[ModularInverse, Typed[
		Function[{Typed[a, Integers], Typed[m, NonNegativeIntegers]}, With[{modulus = "integerOfNatural"[m]},
			"firstNaturalFrom"[Function[{Typed[k, NonNegativeIntegers]}, DecideProposition["integerMod"[a "integerOfNatural"[k], modulus] == "integerMod"["integerOfNatural"[1], modulus]]], m, 0]
		]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* Extend the least residue a modulo m by the congruence with residue b modulo n. Their difference must be
	   divisible by gcd(m, n). On that branch, the inverse of m/g modulo n/g gives the least step to add to a. *)
	TypeTheoryDefinition["mergeCongruenceResidue", Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[b, Integers], Typed[n, NonNegativeIntegers]},
			With[{g = GCD[m, n], difference = b - "integerOfNatural"[a]}, If[
				m > 0 && n > 0 && "integerDivisible"[difference, "integerOfNatural"[g]],
				With[{period = Quotient[n, g], reduced = "integerQuotient"[difference, "integerOfNatural"[g]]},
					With[{inverse = ModularInverse["integerOfNatural"[Quotient[m, g]], period]},
						With[{step = "integerMod"[reduced "integerOfNatural"[inverse], "integerOfNatural"[period]]},
							"some"["pair"[a + m "integerNormalPair"[step][[1]], m period]]
						]
					]
				],
				"none"
			]]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> Integers -> NonNegativeIntegers -> OptionType[CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]]
	]],
	(* The least residue and the modulus of the solutions of the congruences x == r mod m, the residues and the moduli
	   paired by position: "none" where the lists differ in length, a modulus is 0 or two congruences conflict. Each
	   residue is merged into the solution of the congruences after it, from the solution of none, 0 modulo 1. *)
	TypeTheoryDefinition["congruenceSolution", Typed[
		With[{residueType = CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]},
			Function[{Typed[residues, {Integers}]}, InductiveRecursor[List][
				Function[{Typed[rest, {Integers}]}, {NonNegativeIntegers} -> OptionType[residueType]],
				Function[{Typed[moduli, {NonNegativeIntegers}]}, InductiveRecursor[List][
					Function[{Typed[others, {NonNegativeIntegers}]}, OptionType[residueType]],
					"some"["pair"[0, 1]],
					Function[{Typed[m, NonNegativeIntegers], Typed[others, {NonNegativeIntegers}], Typed[previous, OptionType[residueType]]}, "none"],
					moduli
				]],
				Function[{Typed[r, Integers], Typed[rest, {Integers}], Typed[solution, {NonNegativeIntegers} -> OptionType[residueType]]},
					Function[{Typed[moduli, {NonNegativeIntegers}]}, InductiveRecursor[List][
						Function[{Typed[others, {NonNegativeIntegers}]}, OptionType[residueType]],
						"none",
						Function[{Typed[m, NonNegativeIntegers], Typed[others, {NonNegativeIntegers}], Typed[previous, OptionType[residueType]]},
							InductiveRecursor[OptionType][
								Function[{Typed[candidate, OptionType[residueType]]}, OptionType[residueType]],
								"none",
								Function[{Typed[residue, residueType]}, "mergeCongruenceResidue"[residue[[1]], residue[[2]], r, m]],
								solution[others]
							]
						],
						moduli
					]]
				],
				residues
			]]
		],
		{Integers} -> {NonNegativeIntegers} -> OptionType[CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]]
	]],
	(* ChineseRemainder[{r1, ..., rk}, {m1, ..., mk}], the least natural number x with x == ri mod mi for each i, Wolfram's
	   wherever Wolfram's has a value, and 0 where Wolfram leaves it unevaluated or refuses it: at empty lists, lists of
	   different lengths, a modulus 0 or conflicting congruences *)
	TypeTheoryDefinition[ChineseRemainder, Typed[
		With[{residueType = CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]},
			Function[{Typed[residues, {Integers}], Typed[moduli, {NonNegativeIntegers}]}, If[Length[residues] == 0, 0, InductiveRecursor[OptionType][
				Function[{Typed[candidate, OptionType[residueType]]}, NonNegativeIntegers],
				0,
				Function[{Typed[residue, residueType]}, residue[[1]]],
				"congruenceSolution"[residues, moduli]
			]]]
		],
		{Integers} -> {NonNegativeIntegers} -> NonNegativeIntegers
	]],
	numberTheoryTheorem["gcdFuelAgree",
		ForAll[{Typed[k, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
			Implies[b < k, Implies[b < m, "gcdFuel"[k, a, b] == "gcdFuel"[m, a, b]]]
		],
		{
			"Introduce"[k], "Induction"[k],
			"Introduce"[m, a, b, h1, h2], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[j, ih, m], "Cases"[m],
			"Introduce"[a, b, h1, h2], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[i, a, b], "Cases"[b],
			"Introduce"[h1, h2], "Reflexivity",
			"Introduce"[c, h1, h2],
			"Have"[p, 1 <= c + 1], "LinearArithmetic",
			"Have"[r, Mod[a, c + 1] < c + 1], "Exact"["remainderLess"[a, c + 1, p]],
			"Have"[rj, Mod[a, c + 1] < j], "LinearArithmetic",
			"Have"[ri, Mod[a, c + 1] < i], "LinearArithmetic",
			"Change"["gcdFuel"[j, c + 1, Mod[a, c + 1]] == "gcdFuel"[i, c + 1, Mod[a, c + 1]]],
			"Exact"[ih[i, c + 1, Mod[a, c + 1], rj, ri]]
		}
	],
	numberTheoryTheorem["gcdZero", ForAll[{Typed[a, NonNegativeIntegers]}, GCD[a, 0] == a], {"Introduce"[a], "Reflexivity"}],
	numberTheoryTheorem["gcdStep",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[1 <= b, GCD[a, b] == GCD[b, Mod[a, b]]]],
		{
			"Introduce"[a, b], "Cases"[b],
			"Introduce"[h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[c, h],
			"Have"[r, Mod[a, c + 1] < c + 1], "Exact"["remainderLess"[a, c + 1, h]],
			"Have"[s, Mod[a, c + 1] < Mod[a, c + 1] + 1], "LinearArithmetic",
			"Change"["gcdFuel"[c + 1, c + 1, Mod[a, c + 1]] == "gcdFuel"[Mod[a, c + 1] + 1, c + 1, Mod[a, c + 1]]],
			"Exact"["gcdFuelAgree"[c + 1, Mod[a, c + 1] + 1, c + 1, Mod[a, c + 1], r, s]]
		}
	],
	(* GCD[a, b] divides a and b, and every common divisor of a and b divides it. Each by induction on the fuel for every
	   a and b, the step at b = c + 1 through the division identity a == (c + 1) Quotient[a, c + 1] + Mod[a, c + 1]: a
	   divisor of c + 1 and of the remainder divides a, and a divisor of a and of c + 1 divides the remainder *)
	numberTheoryTheorem["gcdFuelDivides",
		ForAll[{Typed[k, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
			Implies[b < k, Divisible[a, "gcdFuel"[k, a, b]] && Divisible[b, "gcdFuel"[k, a, b]]]
		],
		{
			"Introduce"[k], "Induction"[k],
			"Introduce"[a, b, h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[j, ih, a, b], "Cases"[b],
			"Introduce"[h], "Have"[z, Divisible[0, a]], "Change"[Mod[0, a] == 0], "Reflexivity",
			"Change"[Divisible[a, a] && Divisible[0, a]], "Exact"["andIntroduction"["divisibleSelf"[a], z]],
			"Introduce"[c, h],
			"Have"[p, 1 <= c + 1], "LinearArithmetic",
			"Have"[r, Mod[a, c + 1] < c + 1], "Exact"["remainderLess"[a, c + 1, p]],
			"Have"[rj, Mod[a, c + 1] < j], "LinearArithmetic",
			"Have"[both, Divisible[c + 1, "gcdFuel"[j, c + 1, Mod[a, c + 1]]] && Divisible[Mod[a, c + 1], "gcdFuel"[j, c + 1, Mod[a, c + 1]]]], "Exact"[ih[c + 1, Mod[a, c + 1], rj]],
			"Have"[dc, Divisible[c + 1, "gcdFuel"[j, c + 1, Mod[a, c + 1]]]], "Exact"["andEliminationLeft"[both]],
			"Have"[dr, Divisible[Mod[a, c + 1], "gcdFuel"[j, c + 1, Mod[a, c + 1]]]], "Exact"["andEliminationRight"[both]],
			"Have"[dq, Divisible[(c + 1) Quotient[a, c + 1], "gcdFuel"[j, c + 1, Mod[a, c + 1]]]], "Exact"["divisibleMultiple"[c + 1, "gcdFuel"[j, c + 1, Mod[a, c + 1]], Quotient[a, c + 1], dc]],
			"Have"[ds, Divisible[(c + 1) Quotient[a, c + 1] + Mod[a, c + 1], "gcdFuel"[j, c + 1, Mod[a, c + 1]]]],
			"Exact"["divisibleAddition"[(c + 1) Quotient[a, c + 1], Mod[a, c + 1], "gcdFuel"[j, c + 1, Mod[a, c + 1]], dq, dr]],
			"Have"[i, a == (c + 1) Quotient[a, c + 1] + Mod[a, c + 1]], "Exact"["divisionIdentity"[a, c + 1]],
			"Rewrite"[i, "RightToLeft", "At" -> ds],
			"Change"[Divisible[a, "gcdFuel"[j, c + 1, Mod[a, c + 1]]] && Divisible[c + 1, "gcdFuel"[j, c + 1, Mod[a, c + 1]]]],
			"Exact"["andIntroduction"[ds, dc]]
		}
	],
	numberTheoryTheorem["gcdFuelGreatest",
		ForAll[{Typed[k, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
			Implies[b < k, Implies[Divisible[a, d], Implies[Divisible[b, d], Divisible["gcdFuel"[k, a, b], d]]]]
		],
		{
			"Introduce"[k], "Induction"[k],
			"Introduce"[a, b, d, h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[j, ih, a, b, d], "Cases"[b],
			"Introduce"[h, ha, hb], "Change"[Divisible[a, d]], "Exact"[ha],
			"Introduce"[c, h, ha, hb],
			"Have"[p, 1 <= c + 1], "LinearArithmetic",
			"Have"[r, Mod[a, c + 1] < c + 1], "Exact"["remainderLess"[a, c + 1, p]],
			"Have"[rj, Mod[a, c + 1] < j], "LinearArithmetic",
			"Have"[dq, Divisible[(c + 1) Quotient[a, c + 1], d]], "Exact"["divisibleMultiple"[c + 1, d, Quotient[a, c + 1], hb]],
			"Have"[i, a == (c + 1) Quotient[a, c + 1] + Mod[a, c + 1]], "Exact"["divisionIdentity"[a, c + 1]],
			"Have"[ds, Divisible[(c + 1) Quotient[a, c + 1] + Mod[a, c + 1], d]], "Rewrite"[i, "RightToLeft"], "Exact"[ha],
			"Have"[dr, Divisible[Mod[a, c + 1], d]], "Exact"["divisibleCancellation"[(c + 1) Quotient[a, c + 1], Mod[a, c + 1], d, ds, dq]],
			"Change"[Divisible["gcdFuel"[j, c + 1, Mod[a, c + 1]], d]],
			"Exact"[ih[c + 1, Mod[a, c + 1], d, rj, hb, dr]]
		}
	],
	numberTheoryTheorem["gcdDividesFirst",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[a, GCD[a, b]]],
		{"Introduce"[a, b], "Have"[lt, b < b + 1], "LinearArithmetic", "Exact"["andEliminationLeft"["gcdFuelDivides"[b + 1, a, b, lt]]]}
	],
	numberTheoryTheorem["gcdDividesSecond",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[b, GCD[a, b]]],
		{"Introduce"[a, b], "Have"[lt, b < b + 1], "LinearArithmetic", "Exact"["andEliminationRight"["gcdFuelDivides"[b + 1, a, b, lt]]]}
	],
	numberTheoryTheorem["gcdGreatest",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
			Implies[Divisible[a, d], Implies[Divisible[b, d], Divisible[GCD[a, b], d]]]
		],
		{"Introduce"[a, b, d, ha, hb], "Have"[lt, b < b + 1], "LinearArithmetic", "Exact"["gcdFuelGreatest"[b + 1, a, b, d, lt, ha, hb]]}
	],
	(* The least common multiple of natural numbers, their product over their greatest common divisor, which divides it:
	   Wolfram's LCM at every pair, 0 where a or b is 0, at 0 and 0 too, as Quotient[n, 0] is 0 ("quotientZero") *)
	TypeTheoryDefinition[LCM, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Quotient[a b, GCD[a, b]]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* Euler's totient and the number of primes, each a count over the candidates 1 <= d <= n, as DivisorSigma is a sum
	   over them: at d + 1 the count so far gains 1 where GCD[d + 1, n] is 1, and where d + 1 is prime, decided by
	   "primeDecidable"; at 0 each counts no candidate and is 0, as Wolfram's EulerPhi[0] and PrimePi[0] are *)
	TypeTheoryDefinition[EulerPhi, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + 1, "equal"[GCD[d + 1, n], 1]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[PrimePi, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], s, s + 1, DecideProposition[PrimeQ[d + 1]]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The Fibonacci and the Lucas numbers, the terms of the sequence that steps a pair (a, b) to (b, a + b) from (0, 1)
	   and from (2, 1): "fibonacciFrom"[n, a, b], by recursion on n of the function of the pair, is a at 0 and at n + 1
	   the term n from (b, a + b), so a closed term computes in n steps. The sequence from a sum of pairs is the sum of
	   their sequences, by induction on n for every pair, which gives each recurrence *)
	TypeTheoryDefinition["fibonacciFrom", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, a],
			Function[{Typed[j, NonNegativeIntegers], Typed[r, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, r[b, a + b]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[Fibonacci, Typed[Function[{Typed[n, NonNegativeIntegers]}, "fibonacciFrom"[n, 0, 1]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition[LucasL, Typed[Function[{Typed[n, NonNegativeIntegers]}, "fibonacciFrom"[n, 2, 1]], NonNegativeIntegers -> NonNegativeIntegers]],
	numberTheoryTheorem["fibonacciFromAddition",
		ForAll[{Typed[n, NonNegativeIntegers]}, ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
			"fibonacciFrom"[n, a + c, b + d] == "fibonacciFrom"[n, a, b] + "fibonacciFrom"[n, c, d]
		]],
		{
			"Introduce"[n], "Induction"[n],
			"Introduce"[a, b, c, d], "Reflexivity",
			"Introduce"[j, ih, a, b, c, d],
			"Change"["fibonacciFrom"[j, b + d, (a + c) + (b + d)] == "fibonacciFrom"[j, b, a + b] + "fibonacciFrom"[j, d, c + d]],
			"Have"[sum, (a + c) + (b + d) == (a + b) + (c + d)], "LinearArithmetic",
			"Rewrite"[sum],
			"Exact"[ih[b, a + b, d, c + d]]
		}
	],
	numberTheoryTheorem["fibonacciRecurrence",
		ForAll[{Typed[n, NonNegativeIntegers]}, Fibonacci[n + 2] == Fibonacci[n + 1] + Fibonacci[n]],
		{
			"Introduce"[n],
			"Change"["fibonacciFrom"[n, 1, 2] == "fibonacciFrom"[n, 1, 1] + "fibonacciFrom"[n, 0, 1]],
			"Exact"["fibonacciFromAddition"[n, 1, 1, 0, 1]]
		}
	],
	numberTheoryTheorem["lucasRecurrence",
		ForAll[{Typed[n, NonNegativeIntegers]}, LucasL[n + 2] == LucasL[n + 1] + LucasL[n]],
		{
			"Introduce"[n],
			"Change"["fibonacciFrom"[n, 3, 4] == "fibonacciFrom"[n, 1, 3] + "fibonacciFrom"[n, 2, 1]],
			"Exact"["fibonacciFromAddition"[n, 1, 3, 2, 1]]
		}
	],
	(* The Fibonacci and the Lucas polynomials at a natural number x, Wolfram's Fibonacci[n, x] and LucasL[n, x]: the
	   terms of the sequence that steps a pair (a, b) to (b, x b + a), from (0, 1) and from (2, x),
	   "fibonacciPolynomialFrom"[n, x, a, b] by recursion on n of the function of the pair, so that a closed term computes
	   in n steps; at x = 2 the Pell and the Pell-Lucas numbers, and at x = 1 the Fibonacci numbers, by induction on n for
	   every pair, as x b + a is a + b there *)
	TypeTheoryDefinition["fibonacciPolynomialFrom", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, a],
			Function[{Typed[j, NonNegativeIntegers], Typed[r, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, r[b, x b + a]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["fibonacciPolynomial", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, "fibonacciPolynomialFrom"[n, x, 0, 1]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["lucasPolynomial", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, "fibonacciPolynomialFrom"[n, x, 2, x]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	numberTheoryTheorem["fibonacciPolynomialFromOne",
		ForAll[{Typed[n, NonNegativeIntegers]}, ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
			"fibonacciPolynomialFrom"[n, 1, a, b] == "fibonacciFrom"[n, a, b]
		]],
		{
			"Introduce"[n], "Induction"[n],
			"Introduce"[a, b], "Reflexivity",
			"Introduce"[j, ih, a, b],
			"Change"["fibonacciPolynomialFrom"[j, 1, b, 1 b + a] == "fibonacciFrom"[j, b, a + b]],
			"Have"[sum, 1 b + a == a + b], "Ring",
			"Rewrite"[sum],
			"Exact"[ih[b, a + b]]
		}
	],
	numberTheoryTheorem["fibonacciPolynomialOne",
		ForAll[{Typed[n, NonNegativeIntegers]}, "fibonacciPolynomial"[n, 1] == Fibonacci[n]],
		{
			"Introduce"[n],
			"Change"["fibonacciPolynomialFrom"[n, 1, 0, 1] == "fibonacciFrom"[n, 0, 1]],
			"Exact"["fibonacciPolynomialFromOne"[n, 0, 1]]
		}
	],
	(* The number of the primes that divide n, distinct and counted with their multiplicity, PrimeNu[n] and
	   PrimeOmega[n], counts over the candidates 1 <= d <= n as PrimePi is: at d + 1 PrimeNu's count gains 1 where d + 1
	   divides n and is prime, and PrimeOmega's gains "exponentOf"[n, d + 1], the number of 1 <= k <= n with (d + 1)^k
	   dividing n, which is the exponent of a prime p in a positive n, below n since p^n > n. Each is Wolfram's value at
	   a positive n, and 0 at 0, where Wolfram leaves them unevaluated *)
	TypeTheoryDefinition["exponentOf", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[k, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], s, s + 1, DecideProposition[Divisible[n, b^(k + 1)]]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[PrimeNu, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
				InductiveRecursor[Booleans][
					Function[{Typed[b, Booleans]}, NonNegativeIntegers],
					s,
					InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], s, s + 1, DecideProposition[PrimeQ[d + 1]]],
					DecideProposition[Divisible[n, d + 1]]
				]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[PrimeOmega, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
				InductiveRecursor[Booleans][
					Function[{Typed[b, Booleans]}, NonNegativeIntegers],
					s,
					InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], s, s + "exponentOf"[n, d + 1], DecideProposition[PrimeQ[d + 1]]],
					DecideProposition[Divisible[n, d + 1]]
				]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* A positive n is square-free exactly where each prime divides it once, where its primes counted with their
	   multiplicity are as many as the distinct ones; decided by the decisions of the order and the equation, which
	   compute on literals. MoebiusMu[n], an integer, is 0 where n is not square-free, as at 0, and (-1)^PrimeNu[n] where
	   it is; each is Wolfram's value at every natural number *)
	TypeTheoryDefinition[SquareFreeQ, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, 1 <= n && PrimeOmega[n] == PrimeNu[n]],
		NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["squareFreeDecidable", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, Construct[
			"andDecidable",
			1 <= n,
			PrimeOmega[n] == PrimeNu[n],
			"lessEqualDecidable"[1, n],
			"naturalNumberEqualityDecidable"[PrimeOmega[n], PrimeNu[n]]
		]],
		ForAll[{Typed[n, NonNegativeIntegers]}, Decidable[SquareFreeQ[n]]]
	], "Instance" -> True],
	(* Whether n is a power p^k of a prime with k >= 1: exactly one prime divides it, so false at 0 and at 1, as
	   Wolfram's PrimePowerQ is, and decided by the equality of natural numbers *)
	TypeTheoryDefinition[PrimePowerQ, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, PrimeNu[n] == 1],
		NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["primePowerDecidable", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "naturalNumberEqualityDecidable"[PrimeNu[n], 1]],
		ForAll[{Typed[n, NonNegativeIntegers]}, Decidable[PrimePowerQ[n]]]
	], "Instance" -> True],
	(* The number of times b divides n: "exponentWithin"[t, b, m], by recursion on t of the function of m, 0 at t = 0, and
	   at t + 1 one more than at Quotient[m, b] where b divides m and 0 where it does not, so that a closed call stops at
	   the first remainder that is not 0; for b >= 2 each step at least halves m, so t = n steps are enough from m = n, and
	   IntegerExponent[n, b] is "exponentWithin"[n, b, n], Wolfram's at every positive n and b >= 2. Its value at n = 0
	   is 0, where Wolfram's is Infinity *)
	TypeTheoryDefinition["exponentWithin", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[m, NonNegativeIntegers]}, 0],
			Function[{Typed[j, NonNegativeIntegers], Typed[within, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[m, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], 0, within[Quotient[m, b]] + 1, "equal"[Mod[m, b], 0]]
			]],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[IntegerExponent, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "exponentWithin"[n, b, n]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The number of digits of n in the base b: "lengthWithin"[t, b, m], by recursion on t of the function of m, 0 at
	   t = 0, and at t + 1 0 where m is 0 and else one more than at Quotient[m, b], so that a closed call stops at the
	   first quotient that is 0; for b >= 2 each step at least halves m, so t = n steps are enough from m = n, and
	   IntegerLength[n, b] is "lengthWithin"[n, b, n], Wolfram's at every natural n and b >= 2, 0 at 0 *)
	TypeTheoryDefinition["lengthWithin", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[m, NonNegativeIntegers]}, 0],
			Function[{Typed[j, NonNegativeIntegers], Typed[within, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[m, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], within[Quotient[m, b]] + 1, 0, "equal"[m, 0]]
			]],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[IntegerLength, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "lengthWithin"[n, b, n]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* Count d among the digits of n in base b >= 2. At 0 Wolfram's digits are {0}. Otherwise each division by b
	   advances to the next digit. IntegerLength supplies exactly the number of steps. *)
	TypeTheoryDefinition[DigitCount, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
			InductiveRecursor[Booleans][
				Function[{Typed[zero, Booleans]}, NonNegativeIntegers],
				InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
					Function[{Typed[m, NonNegativeIntegers]}, 0],
					Function[{Typed[i, NonNegativeIntegers], Typed[count, NonNegativeIntegers -> NonNegativeIntegers]},
						Function[{Typed[m, NonNegativeIntegers]},
							count[Quotient[m, b]] + InductiveRecursor[Booleans][
								Function[{Typed[same, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[Mod[m, b], d]
							]
						]
					],
					IntegerLength[n, b]
				][n],
				InductiveRecursor[Booleans][Function[{Typed[same, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[d, 0]],
				"equal"[n, 0]
			]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* At degree k >= 1, keep an interval [low, high) containing the root, initially [0, n + 1).
	   Its width is at most the ceiling of half its previous width after each step. Once its width is 1, both
	   branches leave its lower endpoint fixed. IntegerLength[n, 2] steps suffice even when n = 0. *)
	TypeTheoryDefinition["integerRoot", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[low, NonNegativeIntegers], Typed[high, NonNegativeIntegers]}, low],
			Function[{Typed[i, NonNegativeIntegers], Typed[bisect, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[low, NonNegativeIntegers], Typed[high, NonNegativeIntegers]},
					Function[{Typed[mid, NonNegativeIntegers]}, InductiveRecursor[Booleans][
						Function[{Typed[below, Booleans]}, NonNegativeIntegers],
						bisect[low, mid], bisect[mid, high], "lessEqual"[mid^k, n]
					]][Quotient[low + high, 2]]
				]
			],
			IntegerLength[n, 2]
		][0, n + 1]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* LiouvilleLambda of a positive n is -1 to the number of its prime factors counted with multiplicity, and 1 at 0,
	   where the built-in leaves LiouvilleLambda[0] unevaluated; the formalizer reads it only where n is positive. *)
	TypeTheoryDefinition[LiouvilleLambda, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "integerPower"["integerNegation"["integerOfNatural"[1]], PrimeOmega[n]]],
		NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition[MoebiusMu, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[Booleans][
			Function[{Typed[b, Booleans]}, Integers],
			"integerOfNatural"[0],
			"integerPower"["integerNegation"["integerOfNatural"[1]], PrimeNu[n]],
			DecideProposition[SquareFreeQ[n]]
		]],
		NonNegativeIntegers -> Integers
	]],
	(* The Jacobi symbol (r/m) of an odd m and a natural r < m: "jacobiWithin"[t, r, m], by recursion on a count of steps
	   t, is 0 at t = 0, and at t + 1 1 or 0 where r is 0, as m is 1 or not; (2/m) (Quotient[r, 2]/m) where r is even,
	   (2/m) being -1 where m is 3 or 5 modulo 8; and (Mod[m, r]/r) where r is odd, by reciprocity, negated where r and m
	   are both 3 modulo 4. Each step lowers r + m, which is below 2 m, so t = 2 m steps are enough. "jacobiSign"[b] is
	   -1 where b holds and 1 where it does not *)
	TypeTheoryDefinition["jacobiSign", Typed[
		Function[{Typed[b, Booleans]}, InductiveRecursor[Booleans][
			Function[{Typed[c, Booleans]}, Integers],
			"integerOfNatural"[1],
			"integerNegation"["integerOfNatural"[1]],
			b
		]],
		Booleans -> Integers
	]],
	TypeTheoryDefinition["jacobiWithin", Typed[
		Function[{Typed[t, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> Integers],
			Function[{Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "integerOfNatural"[0]],
			Function[{Typed[j, NonNegativeIntegers], Typed[within, NonNegativeIntegers -> NonNegativeIntegers -> Integers]},
				Function[{Typed[r, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[Booleans][
					Function[{Typed[c, Booleans]}, Integers],
					InductiveRecursor[Booleans][
						Function[{Typed[c, Booleans]}, Integers],
						"integerMultiplication"["jacobiSign"["equal"[Mod[r, 4] + Mod[m, 4], 6]], within[Mod[m, r], r]],
						"integerMultiplication"["jacobiSign"["or"["equal"[Mod[m, 8], 3], "equal"[Mod[m, 8], 5]]], within[Quotient[r, 2], m]],
						"equal"[Mod[r, 2], 0]
					],
					InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, Integers], "integerOfNatural"[0], "integerOfNatural"[1], "equal"[m, 1]],
					"equal"[r, 0]
				]]
			],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> Integers
	]],
	(* Kronecker's symbol (a/N) of an integer a and a natural N: 1 or 0 at N = 0, as a is 1 or -1 or not, and else
	   (a/2)^e (a/m) of N = 2^e m, m odd, where (a/m) is "jacobiWithin" of the residue of a modulo m, and (a/2)^e,
	   "kroneckerOfTwo"[r, e] of the residue r of a modulo 8, is 1 at e = 0, 0 for an even a, and -1 for an odd e and
	   a = ±3 modulo 8, else 1. JacobiSymbol[a, n] of integers is (a/-1) (a/|n|), (a/-1) -1 where a and n are both
	   negative and else 1: Wolfram's at every pair of integers, Kronecker's symbol, which KroneckerSymbol is too *)
	TypeTheoryDefinition["kroneckerOfTwo", Typed[
		Function[{Typed[r, NonNegativeIntegers], Typed[e, NonNegativeIntegers]}, InductiveRecursor[Booleans][
			Function[{Typed[c, Booleans]}, Integers],
			InductiveRecursor[Booleans][
				Function[{Typed[c, Booleans]}, Integers],
				"jacobiSign"["and"["equal"[Mod[e, 2], 1], "or"["equal"[r, 3], "equal"[r, 5]]]],
				"integerOfNatural"[0],
				"equal"[Mod[r, 2], 0]
			],
			"integerOfNatural"[1],
			"equal"[e, 0]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["kroneckerOfNatural", Typed[
		Function[{Typed[a, Integers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[Booleans][
			Function[{Typed[c, Booleans]}, Integers],
			"integerMultiplication"[
				"kroneckerOfTwo"["integerNormalPair"["integerMod"[a, "integerOfNatural"[8]]][[1]], IntegerExponent[n, 2]],
				"jacobiWithin"[
					2 Quotient[n, 2^IntegerExponent[n, 2]],
					"integerNormalPair"["integerMod"[a, "integerOfNatural"[Quotient[n, 2^IntegerExponent[n, 2]]]]][[1]],
					Quotient[n, 2^IntegerExponent[n, 2]]
				]
			],
			InductiveRecursor[Booleans][
				Function[{Typed[c, Booleans]}, Integers],
				"integerOfNatural"[0],
				"integerOfNatural"[1],
				"equal"["integerNormalPair"[a][[1]] + "integerNormalPair"[a][[2]], 1]
			],
			"equal"[n, 0]
		]],
		Integers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition[JacobiSymbol, Typed[
		Function[{Typed[a, Integers], Typed[n, Integers]}, "integerMultiplication"[
			"jacobiSign"["and"["not"["equal"["integerNormalPair"[n][[2]], 0]], "not"["equal"["integerNormalPair"[a][[2]], 0]]]],
			"kroneckerOfNatural"[a, "integerNormalPair"[n][[1]] + "integerNormalPair"[n][[2]]]
		]],
		Integers -> Integers -> Integers
	]],
	TypeTheoryDefinition[KroneckerSymbol, Typed[
		Function[{Typed[a, Integers], Typed[n, Integers]}, JacobiSymbol[a, n]],
		Integers -> Integers -> Integers
	]],
	(* The Catalan numbers, the central binomial coefficient over n + 1, which divides it *)
	TypeTheoryDefinition[CatalanNumber, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, Quotient[Binomial[2 n, n], n + 1]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The double factorial n!!, the product of the numbers down from n by 2: "factorial2From"[n, i, a, b] steps
	   (i, a, b) to (i + 1, b, (i + 2) a) n times and gives a, so that from (0, 0!!, 1!!) = (0, 1, 1), where
	   (i + 2)!! = (i + 2) i!!, it gives n!!, Wolfram's at every natural number *)
	TypeTheoryDefinition["factorial2From", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[i, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, a],
			Function[{Typed[j, NonNegativeIntegers], Typed[r, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[i, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, r[i + 1, b, (i + 2) a]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[Factorial2, Typed[Function[{Typed[n, NonNegativeIntegers]}, "factorial2From"[n, 0, 1, 1]], NonNegativeIntegers -> NonNegativeIntegers]],
	(* The n-th prime: "primeSearch"[f, k], the first prime from k among f candidates, and k + f where none is;
	   "nextPrime"[p], the least prime above p, the search from p + 1 among p + 2 candidates, which hold one by Bertrand's
	   postulate, a prime between p and 2 p for every p >= 1, and 2 for p = 0; and Prime[n], "nextPrime" n times from 1,
	   Wolfram's at every positive n. A closed search stops at the prime, so it decides as many candidates as it passes.
	   Prime[0] is 1, where Wolfram's is unevaluated *)
	TypeTheoryDefinition["primeSearch", Typed[
		Function[{Typed[f, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[k, NonNegativeIntegers]}, k],
			Function[{Typed[j, NonNegativeIntegers], Typed[search, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[k, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], search[k + 1], k, DecideProposition[PrimeQ[k]]]
			]],
			f
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["nextPrime", Typed[Function[{Typed[p, NonNegativeIntegers]}, "primeSearch"[p + 2, p + 1]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition[NextPrime, Typed[Function[{Typed[n, NonNegativeIntegers]}, "nextPrime"[n]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition[Prime, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			1,
			Function[{Typed[j, NonNegativeIntegers], Typed[q, NonNegativeIntegers]}, "nextPrime"[q]],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The number of the partitions of n: "partitionsBelow"[k, m], the number of the partitions of m into parts at most
	   k, by recursion on k of the function of m, 1 at m = 0 and 0 elsewhere for k = 0, and at k + 1 the sum over the
	   number j <= Quotient[m, k + 1] of the parts k + 1 of the partitions of m - j (k + 1) into parts at most k, by
	   recursion on j, so that no subtraction stops at 0; PartitionsP[n] is "partitionsBelow"[n, n], Wolfram's at every
	   natural number *)
	TypeTheoryDefinition["partitionsBelow", Typed[
		Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[m, 0]]],
			Function[{Typed[i, NonNegativeIntegers], Typed[below, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[m, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
					below[m],
					Function[{Typed[j, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + below[Subtract[m, (j + 1) (i + 1)]]],
					Quotient[m, i + 1]
				]
			]],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[PartitionsP, Typed[Function[{Typed[n, NonNegativeIntegers]}, "partitionsBelow"[n, n]], NonNegativeIntegers -> NonNegativeIntegers]],
	(* Whether n is composite, CompositeQ[n]: at least 2 and not prime, so false at 0 and at 1, as Wolfram's is, and
	   decided by the decisions of the order and of PrimeQ *)
	TypeTheoryDefinition[CompositeQ, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, 2 <= n && Not[PrimeQ[n]]],
		NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["compositeDecidable", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, Construct[
			"andDecidable",
			2 <= n,
			Not[PrimeQ[n]],
			"lessEqualDecidable"[2, n],
			Construct["notDecidable", PrimeQ[n], "primeDecidable"[n]]
		]],
		ForAll[{Typed[n, NonNegativeIntegers]}, Decidable[CompositeQ[n]]]
	], "Instance" -> True],
	(* The number of the binary digits of n, BitLength[n], its IntegerLength in base 2, 0 at 0 as Wolfram's *)
	TypeTheoryDefinition[BitLength, Typed[Function[{Typed[n, NonNegativeIntegers]}, IntegerLength[n, 2]], NonNegativeIntegers -> NonNegativeIntegers]],
	(* The bitwise operations of natural numbers, BitAnd[a, b], BitOr[a, b] and BitXor[a, b]: "bitwiseWithin"[t, f, a, b],
	   by recursion on a count of steps t, is 0 at t = 0 and at t + 1 0 where a + b is 0 and else the bit f of the last
	   binary digits of a and b, plus twice the same of Quotient[a, 2] and Quotient[b, 2], so that a closed call stops at
	   the first pair that is 0; each step halves a and b, so t = a + b steps are enough, and each operation is
	   "bitwiseWithin"[a + b, f, a, b] of its f on the bits 0 and 1: x y, Quotient[x + y + 1, 2] and Mod[x + y, 2];
	   Wolfram's at every pair of natural numbers *)
	TypeTheoryDefinition["bitwiseWithin", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[f, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, 0],
			Function[{Typed[j, NonNegativeIntegers], Typed[within, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[Booleans][
					Function[{Typed[c, Booleans]}, NonNegativeIntegers],
					f[Mod[a, 2], Mod[b, 2]] + 2 within[Quotient[a, 2], Quotient[b, 2]],
					0,
					"equal"[a + b, 0]
				]]
			],
			t
		]],
		NonNegativeIntegers -> (NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers) -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[BitAnd, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "bitwiseWithin"[a + b, Function[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, x y], a, b]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[BitOr, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "bitwiseWithin"[a + b, Function[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Quotient[x + y + 1, 2]], a, b]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[BitXor, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "bitwiseWithin"[a + b, Function[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Mod[x + y, 2]], a, b]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The number of the derangements of n things, Subfactorial[n]: "subfactorialFrom"[n, i, a, b] steps (i, a, b) to
	   (i + 1, b, (i + 1) (a + b)) n times and gives a, so that from (0, !0, !1) = (0, 1, 0), where
	   !(i + 2) = (i + 1) (!(i + 1) + !i), it gives !n, Wolfram's at every natural number *)
	TypeTheoryDefinition["subfactorialFrom", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[i, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, a],
			Function[{Typed[j, NonNegativeIntegers], Typed[r, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[i, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, r[i + 1, b, (i + 1) (a + b)]]
			],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[Subfactorial, Typed[Function[{Typed[n, NonNegativeIntegers]}, "subfactorialFrom"[n, 0, 1, 0]], NonNegativeIntegers -> NonNegativeIntegers]],
	(* The partitions of m into distinct parts at most k, "distinctPartitionsBelow"[k, m], by recursion on k of the
	   function of m: at 0, 1 at m = 0 and 0 elsewhere; at i + 1, those without the part i + 1 and, where i + 1 <= m,
	   those with it, the partitions of m - (i + 1) into distinct parts at most i; PartitionsQ[n] is
	   "distinctPartitionsBelow"[n, n], Wolfram's at every natural number *)
	TypeTheoryDefinition["distinctPartitionsBelow", Typed[
		Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[m, 0]]],
			Function[{Typed[i, NonNegativeIntegers], Typed[below, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[m, NonNegativeIntegers]},
				below[m] + InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], 0, below[Subtract[m, i + 1]], "equal"[Subtract[i + 1, m], 0]]
			]],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[PartitionsQ, Typed[Function[{Typed[n, NonNegativeIntegers]}, "distinctPartitionsBelow"[n, n]], NonNegativeIntegers -> NonNegativeIntegers]],
	(* Each positive candidate for the last coordinate contributes both signs. The zero candidate contributes once. *)
	TypeTheoryDefinition["squaresRepresentationsByDimension", Typed[
		Function[{Typed[d, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[n, 0]]],
			Function[{Typed[j, NonNegativeIntegers], Typed[previous, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[n, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
					previous[n],
					Function[{Typed[k, NonNegativeIntegers], Typed[count, NonNegativeIntegers]}, count + 2 previous[Subtract[n, (k + 1)^2]]],
					"integerSquareRoot"[n]
				]
			]],
			d
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* Wolfram's dimension-zero count is zero. The internal recurrence starts at the empty tuple. *)
	TypeTheoryDefinition[SquaresR, Typed[
		Function[{Typed[d, NonNegativeIntegers], Typed[n, NonNegativeIntegers]},
			InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], "squaresRepresentationsByDimension"[d, n], 0, "equal"[d, 0]]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The Stirling numbers of the second kind, the number of the partitions of n things into k blocks, by recursion on n of
	   the function of k: at n = 0, 1 at k = 0 and 0 elsewhere; at n + 1, 0 at k = 0 and at k + 1, where the thing n + 1 is
	   a block of its own or joins one of k + 1 blocks, S(n, k) + (k + 1) S(n, k + 1); Wolfram's StirlingS2[n, k] at every
	   pair of natural numbers, 0 above n. BellB[n], the number of all the partitions of n things, is the sum of S(n, k)
	   over 0 <= k <= n, by recursion on k, Wolfram's at every natural number *)
	TypeTheoryDefinition[StirlingS2, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[k, 0]]],
			Function[{Typed[j, NonNegativeIntegers], Typed[row, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[k, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
					0,
					Function[{Typed[i, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, row[i] + (i + 1) row[i + 1]],
					k
				]
			]],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[BellB, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			StirlingS2[n, 0],
			Function[{Typed[k, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + StirlingS2[n, k + 1]],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The Stirling numbers of the first kind: the number of the permutations of n things with k cycles,
	   "stirlingCycles"[n, k], by recursion on n of the function of k as StirlingS2: at n = 0, 1 at k = 0 and 0 elsewhere;
	   at n + 1, 0 at k = 0 and at k + 1, where the thing n + 1 is a cycle of its own or follows one of the n others in
	   theirs, c(n, k) + n c(n, k + 1). StirlingS1[n, k], an integer, is (-1)^(n + k) c(n, k), Wolfram's signed number at
	   every pair of natural numbers, 0 above n *)
	TypeTheoryDefinition["stirlingCycles", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], 0, 1, "equal"[k, 0]]],
			Function[{Typed[j, NonNegativeIntegers], Typed[row, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[k, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
					0,
					Function[{Typed[i, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, row[i] + j row[i + 1]],
					k
				]
			]],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[StirlingS1, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "integerMultiplication"[
			"integerPower"["integerNegation"["integerOfNatural"[1]], n + k],
			"integerOfNatural"["stirlingCycles"[n, k]]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> Integers
	]],
	(* Carmichael's function, the exponent of the units modulo n, the least m >= 1 with a^m leaving the remainder of 1 by
	   n for every a prime to n, by Carmichael's theorem the least common multiple over the prime powers p^e that divide
	   n of the exponent modulo p^e: "unitExponentOfPrimePower"[p, e], Euler's totient p^(e - 1) (p - 1) of p^e, and
	   2^(e - 2) for 2^e with e >= 3; CarmichaelLambda[n], the Fold of LCM over the candidates 1 <= d <= n from 1, taking
	   the exponent of each prime d that divides n with e = IntegerExponent[n, d], 1 at 1 and 0 at 0. A closed instance
	   decides a divisibility at each candidate and primality at each divisor, and it is Wolfram's at every natural
	   number *)
	TypeTheoryDefinition["unitExponentOfPrimePower", Typed[
		Function[{Typed[p, NonNegativeIntegers], Typed[e, NonNegativeIntegers]}, InductiveRecursor[Booleans][
			Function[{Typed[b, Booleans]}, NonNegativeIntegers],
			p^Subtract[e, 1] Subtract[p, 1],
			InductiveRecursor[Booleans][Function[{Typed[c, Booleans]}, NonNegativeIntegers], p^Subtract[e, 1] Subtract[p, 1], 2^Subtract[e, 2], DecideProposition[3 <= e]],
			"equal"[p, 2]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[CarmichaelLambda, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[Booleans][
			Function[{Typed[b, Booleans]}, NonNegativeIntegers],
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
				1,
				Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]},
					InductiveRecursor[Booleans][
						Function[{Typed[c, Booleans]}, NonNegativeIntegers],
						s,
						InductiveRecursor[Booleans][
							Function[{Typed[c, Booleans]}, NonNegativeIntegers],
							s,
							LCM[s, "unitExponentOfPrimePower"[d + 1, IntegerExponent[n, d + 1]]],
							DecideProposition[PrimeQ[d + 1]]
						],
						DecideProposition[Divisible[n, d + 1]]
					]
				],
				n
			],
			0,
			"equal"[n, 0]
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* A prime cancels from a product a unit below it, Euclid's lemma without the greatest common divisor: by strong
	   induction on the unit c, as induction on a bound n; c is 1, or the remainder of p by c, below c and not 0 since p
	   is prime, is a smaller unit whose product with b p divides, Mod[p, c] b == p b - Quotient[p, c] (c b) *)
	numberTheoryTheorem["primeCancellation",
		ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
			Implies[PrimeQ[p], Implies[1 <= a, Implies[a < p, Implies[Mod[a b, p] == 0, Mod[b, p] == 0]]]]
		],
		{
			"Introduce"[p, a, b, prime, h1, h3, h4],
			"Have"[strong, ForAll[{Typed[n, NonNegativeIntegers]}, ForAll[{Typed[c, NonNegativeIntegers]}, Implies[1 <= c, Implies[c <= n, Implies[c < p, Implies[Mod[c b, p] == 0, Mod[b, p] == 0]]]]]]],
			"Have"[two, 2 <= p], "Exact"["andEliminationLeft"[prime]],
			"Have"[pr, ForAll[{Typed[d, NonNegativeIntegers]}, Implies[Divisible[p, d], d == 1 || d == p]]], "Exact"["andEliminationRight"[prime]],
			"Have"[ppos, 1 <= p], "LinearArithmetic",
			"Introduce"[n], "Induction"[n],
			"Introduce"[c, c1, c2, c3, c4], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[n, ih, c, c1, c2, c3, c4],
			"Cases"["lessEqualTotality"[c, n]],
			"Introduce"[le], "Exact"[ih[c, c1, le, c3, c4]],
			"Introduce"[gt],
			"Cases"["lessEqualTotality"[c, 1]],
			"Introduce"[le1],
			"Have"[e, c == 1], "LinearArithmetic",
			"Rewrite"[e, "At" -> c4],
			"Have"[e1, 1 b == b], "Ring",
			"Rewrite"[e1, "At" -> c4], "Exact"[c4],
			"Introduce"[gt1],
			"Have"[rl, Mod[p, c] < c], "Exact"["remainderLess"[p, c, c1]],
			"Have"[rpos, 1 <= Mod[p, c]],
			"Cases"["lessEqualTotality"[1, Mod[p, c]]],
			"Introduce"[r], "Exact"[r],
			"Introduce"[r],
			"Have"[z, Mod[p, c] == 0], "LinearArithmetic",
			"Have"[or, c == 1 || c == p], "Exact"[pr[c, z]],
			"Cases"[or],
			"Introduce"[e], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[e], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Have"[ia, p == c Quotient[p, c] + Mod[p, c]], "Exact"["divisionIdentity"[p, c]],
			"Have"[iab, c b == p Quotient[c b, p] + Mod[c b, p]], "Exact"["divisionIdentity"[c b, p]],
			"Rewrite"[c4, "At" -> iab],
			"Have"[eq, Mod[p, c] b + p (Quotient[p, c] Quotient[c b, p]) == p b], "PolynomialReduce",
			"Have"[m1, Mod[Mod[p, c] b + p (Quotient[p, c] Quotient[c b, p]), p] == Mod[Mod[p, c] b, p]], "Exact"["remainderAddMultiple"[Mod[p, c] b, Quotient[p, c] Quotient[c b, p], p, ppos]],
			"Have"[m2, Mod[0 + p b, p] == Mod[0, p]], "Exact"["remainderAddMultiple"[0, b, p, ppos]],
			"Have"[e0, 0 + p b == p b], "Ring",
			"Rewrite"[e0, "At" -> m2],
			"Have"[rb, Mod[Mod[p, c] b, p] == 0],
			"Rewrite"[m1, "RightToLeft"], "Rewrite"[eq], "Exact"[m2],
			"Have"[rn, Mod[p, c] <= n], "LinearArithmetic",
			"Have"[rp, Mod[p, c] < p], "LinearArithmetic",
			"Exact"[ih[Mod[p, c], rpos, rn, rp, rb]],
			"Have"[self, a <= a], "LinearArithmetic",
			"Exact"[strong[a, a, h1, self, h3, h4]]
		}
	],
	(* Euclid's lemma: a prime that divides a product divides a factor; the remainder of a by p is 0 or a unit below p,
	   which cancels from Mod[Mod[a, p] b, p] == 0 *)
	numberTheoryTheorem["euclidLemma",
		ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
			Implies[PrimeQ[p], Implies[Mod[a b, p] == 0, Mod[a, p] == 0 || Mod[b, p] == 0]]
		],
		{
			"Introduce"[p, a, b, prime, h],
			"Have"[two, 2 <= p], "Exact"["andEliminationLeft"[prime]],
			"Have"[ppos, 1 <= p], "LinearArithmetic",
			"Cases"["lessEqualTotality"[1, Mod[a, p]]],
			"Introduce"[c],
			"Have"[mab, Mod[Mod[a, p] b, p] == 0],
			"Rewrite"["remainderMultiplication"[Mod[a, p], b, p, ppos]], "Rewrite"["remainderIdempotent"[a, p, ppos]], "Rewrite"["remainderMultiplication"[a, b, p, ppos], "RightToLeft"], "Exact"[h],
			"Have"[ar, Mod[a, p] < p], "Exact"["remainderLess"[a, p, ppos]],
			"Exact"["orIntroductionRight"["primeCancellation"[p, Mod[a, p], b, prime, c, ar, mab]]],
			"Introduce"[c],
			"Have"[z, Mod[a, p] == 0], "LinearArithmetic",
			"Exact"["orIntroductionLeft"[z]]
		}
	],
	(* The bridge between divisibility of integers and remainders of natural numbers, which a congruence written as
	   PureMath writes CongruentQ, m > 0 && Divisible[a - b, m], needs: for natural numbers x, y and 1 <= m,
	   Divisible[x - y, m] of the integers exactly where Mod[x, m] == Mod[y, m]. On the way: an integer is a natural
	   number or the negation of a successor, by the pair it is the class of; the integers' quotient of a negative
	   number, by computation; the cast of natural numbers is one to one; and a multiple of a positive m is divisible
	   by m, by the two forms of the integer and the uniqueness of the natural numbers' quotient. *)
	numberTheoryTheorem["integerCases",
		ForAll[{Typed[z, Integers]}, Or[Exists[{Typed[j, NonNegativeIntegers]}, z == "integerOfNatural"[j]], Exists[{Typed[j, NonNegativeIntegers]}, z == "integerNegation"["integerOfNatural"[j + 1]]]]],
		{
			"Introduce"[z], "Induction"[z], "Introduce"[p],
			"Cases"["lessEqualTotality"[p[[2]], p[[1]]]],
			"Introduce"[le],
			"Cases"["lessEqualWitness"[p[[2]], p[[1]], le]],
			"Introduce"[j, e],
			"Have"[r, "integerRelation"[p, "pair"[j, 0]]], "Change"[p[[1]] + 0 == j + p[[2]]], "LinearArithmetic",
			"Exact"["orIntroductionLeft"["existsIntroduction"[j, "quotientSoundness"[r]]]],
			"Introduce"[lt],
			"Cases"["lessEqualWitness"[p[[1]] + 1, p[[2]], lt]],
			"Introduce"[j, e],
			"Have"[r, "integerRelation"[p, "pair"[0, j + 1]]], "Change"[p[[1]] + (j + 1) == 0 + p[[2]]], "LinearArithmetic",
			"Exact"["orIntroductionRight"["existsIntroduction"[j, "quotientSoundness"[r]]]]
		}
	],
	(* the integers' order is total, by the cases of y - x: the natural number j, the witness of x <= y, or the negation
	   of j + 1, the witness of y + 1 <= x; the prover reads a hypothesis Not[x <= y] as y < x by it, as it reads
	   Not[m <= n] of natural numbers by the prelude's "lessEqualTotality" *)
	numberTheoryTheorem["integerLessEqualTotality",
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Or[x <= y, y < x]],
		{
			"Introduce"[x, y],
			"Cases"["integerCases"[y - x]],
			"Introduce"[w], "Cases"[w], "Introduce"[j, e],
			"Have"[d, y == x + "integerOfNatural"[j]], "PolynomialReduce",
			"Exact"["orIntroductionLeft"["existsIntroduction"[j, d]]],
			"Introduce"[w], "Cases"[w], "Introduce"[j, e],
			"Have"[c, "integerOfNatural"[j + 1] == "integerOfNatural"[j] + "integerOfNatural"[1]], "Exact"["integerOfNaturalAddition"[j, 1]],
			"Have"[d, x == y + "integerOfNatural"[1] + "integerOfNatural"[j]], "PolynomialReduce",
			"Exact"["orIntroductionRight"["existsIntroduction"[j, d]]]
		}
	],
	numberTheoryTheorem["integerQuotientOfNegative",
		ForAll[{Typed[t, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
			"integerQuotient"["integerNegation"["integerOfNatural"[t + 1]], "integerOfNatural"[k + 1]] == "integerNegation"["integerOfNatural"[Quotient[t, k + 1] + 1]]
		],
		{"Introduce"[t, k], "Reflexivity"}
	],
	numberTheoryTheorem["integerOfNaturalInjective",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies["integerOfNatural"[a] == "integerOfNatural"[b], a == b]],
		{
			"Introduce"[a, b, h],
			"Have"[r, a + 0 == b + 0], "Exact"["integerExact"["pair"[a, 0], "pair"[b, 0], h]],
			"LinearArithmetic"
		}
	],
	(* the integers' antisymmetry by the witnesses of the two orders, y == x + m and x == y + n: m + n is 0, so m is *)
	numberTheoryTheorem["integerLessEqualAntisymmetry",
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, Implies[y <= x, x == y]]],
		{
			"Introduce"[x, y, h1, h2], "Cases"[h1], "Introduce"[m, e1], "Cases"[h2], "Introduce"[n, e2],
			"Have"[c, "integerOfNatural"[m + n] == "integerOfNatural"[m] + "integerOfNatural"[n]], "Exact"["integerOfNaturalAddition"[m, n]],
			"Have"[z, "integerOfNatural"[m + n] == "integerOfNatural"[0]], "PolynomialReduce",
			"Have"[s, m + n == 0], "Exact"["integerOfNaturalInjective"[m + n, 0, z]],
			"Have"[w, "integerOfNatural"[m] == "integerOfNatural"[0]], "Have"[mz, m == 0], "LinearArithmetic", "Rewrite"[mz],
			"PolynomialReduce"
		}
	],
	(* the integers' order as an ordered ring needs: a product of two nonnegative integers is nonnegative, x being the
	   natural number m that 0 <= x says it is, and y - x is nonnegative where x <= y, by the natural number k with
	   y == x + k *)
	numberTheoryTheorem["integerNonnegativeMultiplication",
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[0 <= x, Implies[0 <= y, 0 <= x y]]],
		{
			"Introduce"[x, y, hx, hy], "Cases"[hx], "Introduce"[m, ex], "Rewrite"[ex],
			"Have"[eq, (0 + "integerOfNatural"[m]) y == "integerOfNatural"[m] y], "Ring", "Rewrite"[eq],
			"Exact"["integerNonnegativeScaling"[m, hy]]
		}
	],
	numberTheoryTheorem["integerDifferenceOfLessEqual",
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, 0 <= y - x]],
		{
			"Introduce"[x, y, h], "Cases"[h], "Introduce"[k, e],
			"Have"[d, y - x == 0 + "integerOfNatural"[k]], "Rewrite"[e], "Ring",
			"Exact"["existsIntroduction"[k, d]]
		}
	],
	(* The integers d with l <= d <= m are l + i for the natural numbers i up to the width of the range, the natural part
	   of m - l, "integerNormalPair"[m - l][[1]], which computes: a d in the range is l + i with i at most the width, l + j
	   and m being d plus natural numbers, so that m - l is the natural number i + j, and the range is not empty; and
	   where it is not, each l + i with i at most the width is in it. The width is in each conclusion, so that the
	   provers try neither at a goal that is any order. *)
	numberTheoryTheorem["integerRangeIndex",
		ForAll[{Typed[l, Integers], Typed[m, Integers], Typed[d, Integers]}, Implies[l <= d && d <= m,
			l <= m && Exists[{Typed[i, NonNegativeIntegers]}, i <= "integerNormalPair"[m - l][[1]] && d == l + "integerOfNatural"[i]]
		]],
		{
			"Introduce"[l, m, d, within],
			"Have"[lower, l <= d], "Exact"["andEliminationLeft"[within]],
			"Have"[upper, d <= m], "Exact"["andEliminationRight"[within]],
			"Cases"[lower], "Introduce"[i, below], "Cases"[upper], "Introduce"[j, above],
			"Have"[sum, "integerOfNatural"[i + j] == "integerOfNatural"[i] + "integerOfNatural"[j]], "Exact"["integerOfNaturalAddition"[i, j]],
			"Have"[difference, m - l == "integerOfNatural"[i + j]], "PolynomialReduce",
			"Have"[width, "integerNormalPair"[m - l][[1]] == i + j], "Rewrite"[difference], "Reflexivity",
			"Have"[whole, m == l + "integerOfNatural"[i + j]], "PolynomialReduce",
			"Have"[bounded, i <= "integerNormalPair"[m - l][[1]]], "Rewrite"[width], "LinearArithmetic",
			"Exact"["andIntroduction"["existsIntroduction"[i + j, whole], "existsIntroduction"[i, "andIntroduction"[bounded, below]]]]
		}
	],
	numberTheoryTheorem["integerRangeElement",
		ForAll[{Typed[l, Integers], Typed[m, Integers], Typed[i, NonNegativeIntegers]}, Implies[l <= m, Implies[i <= "integerNormalPair"[m - l][[1]],
			l <= l + "integerOfNatural"[i] && l + "integerOfNatural"[i] <= m
		]]],
		{
			"Introduce"[l, m, i, nonempty, bounded],
			"Cases"[nonempty], "Introduce"[n, whole],
			"Have"[difference, m - l == "integerOfNatural"[n]], "PolynomialReduce",
			"Have"[width, "integerNormalPair"[m - l][[1]] == n], "Rewrite"[difference], "Reflexivity",
			"Rewrite"[width, "At" -> bounded],
			"Cases"["lessEqualWitness"[i, n, bounded]], "Introduce"[k, split],
			"Have"[sum, "integerOfNatural"[i + k] == "integerOfNatural"[i] + "integerOfNatural"[k]], "Exact"["integerOfNaturalAddition"[i, k]],
			"Have"[parts, "integerOfNatural"[n] == "integerOfNatural"[i] + "integerOfNatural"[k]], "Rewrite"[split], "Exact"[sum],
			"Have"[top, m == (l + "integerOfNatural"[i]) + "integerOfNatural"[k]], "PolynomialReduce",
			"Have"[same, l + "integerOfNatural"[i] == l + "integerOfNatural"[i]], "Reflexivity",
			"Exact"["andIntroduction"["existsIntroduction"[i, same], "existsIntroduction"[k, top]]]
		}
	],
	(* The statements over a range of integers that TypeTheoryFormalize reads, ForAll[d, l <= d && d <= m \[Implies]
	   property[d]] and Exists[d, l <= d && d <= m && property[d]], are decidable where the property is at each integer:
	   instances, by the decision of l <= m, true of the ForAll and false of the Exists where the range is empty, and
	   otherwise by the decision over the natural numbers i up to the width of property[l + i], "boundedForAllDecidable"
	   and "boundedExistsDecidable", which "integerRangeIndex" and "integerRangeElement" carry to the integers *)
	TypeTheoryDefinition["integerRangeForAllDecidable", Typed[
		Function[
			{
				TypedImplicit[property, Integers -> TypeUniverse[0]], Typed[l, Integers], Typed[m, Integers],
				Annotation[Typed[decision, ForAll[{Typed[d, Integers]}, Decidable[property[d]]]], "InstanceImplicit"]
			},
			InductiveRecursor[Decidable][
				Function[{Typed[t, Decidable[l <= m]]}, Decidable[ForAll[{Typed[d, Integers]}, Implies[l <= d && d <= m, property[d]]]]],
				Function[{Typed[empty, Not[l <= m]]}, "decidableTrue"[
					Function[{Typed[d, Integers], Typed[within, l <= d && d <= m]}, Construct["falseElimination", property[d], empty["andEliminationLeft"["integerRangeIndex"[l, m, d, within]]]]]
				]],
				Function[{Typed[nonempty, l <= m]}, InductiveRecursor[Decidable][
					Function[
						{Typed[t, Decidable[ForAll[{Typed[i, NonNegativeIntegers]}, Implies[i < "integerNormalPair"[m - l][[1]] + 1, property[l + "integerOfNatural"[i]]]]]]},
						Decidable[ForAll[{Typed[d, Integers]}, Implies[l <= d && d <= m, property[d]]]]
					],
					Function[{Typed[h, Not[ForAll[{Typed[i, NonNegativeIntegers]}, Implies[i < "integerNormalPair"[m - l][[1]] + 1, property[l + "integerOfNatural"[i]]]]]]}, "decidableFalse"[
						Function[{Typed[all, ForAll[{Typed[d, Integers]}, Implies[l <= d && d <= m, property[d]]]]}, h[
							Function[{Typed[i, NonNegativeIntegers], Typed[below, i < "integerNormalPair"[m - l][[1]] + 1]},
								all[l + "integerOfNatural"[i], "integerRangeElement"[l, m, i, nonempty, "lessEqualPredecessor"[below]]]
							]
						]]
					]],
					Function[{Typed[h, ForAll[{Typed[i, NonNegativeIntegers]}, Implies[i < "integerNormalPair"[m - l][[1]] + 1, property[l + "integerOfNatural"[i]]]]]}, "decidableTrue"[
						Function[{Typed[d, Integers], Typed[within, l <= d && d <= m]}, InductiveRecursor[Exists][
							Function[{Typed[w, Exists[{Typed[i, NonNegativeIntegers]}, i <= "integerNormalPair"[m - l][[1]] && d == l + "integerOfNatural"[i]]]}, property[d]],
							Function[{Typed[i, NonNegativeIntegers], Typed[r, i <= "integerNormalPair"[m - l][[1]] && d == l + "integerOfNatural"[i]]}, Construct[
								"equalitySubstitution",
								Integers,
								property,
								l + "integerOfNatural"[i],
								d,
								"equalitySymmetry"["andEliminationRight"[r]],
								h[i, "lessEqualSuccessor"["andEliminationLeft"[r]]]
							]],
							"andEliminationRight"["integerRangeIndex"[l, m, d, within]]
						]]
					]],
					"boundedForAllDecidable"[
						Function[{Typed[i, NonNegativeIntegers]}, property[l + "integerOfNatural"[i]]],
						Function[{Typed[i, NonNegativeIntegers]}, decision[l + "integerOfNatural"[i]]],
						"integerNormalPair"[m - l][[1]] + 1
					]
				]],
				"integerLessEqualDecidable"[l, m]
			]
		],
		ForAll[
			{
				TypedImplicit[property, Integers -> TypeUniverse[0]], Typed[l, Integers], Typed[m, Integers],
				Annotation[Typed[decision, ForAll[{Typed[d, Integers]}, Decidable[property[d]]]], "InstanceImplicit"]
			},
			Decidable[ForAll[{Typed[d, Integers]}, Implies[l <= d && d <= m, property[d]]]]
		]
	], "Instance" -> True],
	TypeTheoryDefinition["integerRangeExistsDecidable", Typed[
		Function[
			{
				TypedImplicit[property, Integers -> TypeUniverse[0]], Typed[l, Integers], Typed[m, Integers],
				Annotation[Typed[decision, ForAll[{Typed[d, Integers]}, Decidable[property[d]]]], "InstanceImplicit"]
			},
			InductiveRecursor[Decidable][
				Function[{Typed[t, Decidable[l <= m]]}, Decidable[Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]],
				Function[{Typed[empty, Not[l <= m]]}, "decidableFalse"[
					Function[{Typed[found, Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]}, InductiveRecursor[Exists][
						Function[{Typed[w, Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]}, False],
						Function[{Typed[d, Integers], Typed[r, l <= d && d <= m && property[d]]},
							empty["andEliminationLeft"["integerRangeIndex"[l, m, d, "andIntroduction"["andEliminationLeft"[r], "andEliminationLeft"["andEliminationRight"[r]]]]]]
						],
						found
					]]
				]],
				Function[{Typed[nonempty, l <= m]}, InductiveRecursor[Decidable][
					Function[
						{Typed[t, Decidable[Exists[{Typed[i, NonNegativeIntegers]}, i < "integerNormalPair"[m - l][[1]] + 1 && property[l + "integerOfNatural"[i]]]]]},
						Decidable[Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]
					],
					Function[{Typed[h, Not[Exists[{Typed[i, NonNegativeIntegers]}, i < "integerNormalPair"[m - l][[1]] + 1 && property[l + "integerOfNatural"[i]]]]]}, "decidableFalse"[
						Function[{Typed[found, Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]}, InductiveRecursor[Exists][
							Function[{Typed[w, Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]}, False],
							Function[{Typed[d, Integers], Typed[r, l <= d && d <= m && property[d]]}, InductiveRecursor[Exists][
								Function[{Typed[w, Exists[{Typed[i, NonNegativeIntegers]}, i <= "integerNormalPair"[m - l][[1]] && d == l + "integerOfNatural"[i]]]}, False],
								Function[{Typed[i, NonNegativeIntegers], Typed[s, i <= "integerNormalPair"[m - l][[1]] && d == l + "integerOfNatural"[i]]}, h["existsIntroduction"[i, "andIntroduction"[
									"lessEqualSuccessor"["andEliminationLeft"[s]],
									Construct["equalitySubstitution", Integers, property, d, l + "integerOfNatural"[i], "andEliminationRight"[s], "andEliminationRight"["andEliminationRight"[r]]]
								]]]],
								"andEliminationRight"["integerRangeIndex"[l, m, d, "andIntroduction"["andEliminationLeft"[r], "andEliminationLeft"["andEliminationRight"[r]]]]]
							]],
							found
						]]
					]],
					Function[{Typed[h, Exists[{Typed[i, NonNegativeIntegers]}, i < "integerNormalPair"[m - l][[1]] + 1 && property[l + "integerOfNatural"[i]]]]}, "decidableTrue"[InductiveRecursor[Exists][
						Function[{Typed[w, Exists[{Typed[i, NonNegativeIntegers]}, i < "integerNormalPair"[m - l][[1]] + 1 && property[l + "integerOfNatural"[i]]]]}, Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]],
						Function[{Typed[i, NonNegativeIntegers], Typed[r, i < "integerNormalPair"[m - l][[1]] + 1 && property[l + "integerOfNatural"[i]]]}, "existsIntroduction"[l + "integerOfNatural"[i], "andIntroduction"[
							"andEliminationLeft"["integerRangeElement"[l, m, i, nonempty, "lessEqualPredecessor"["andEliminationLeft"[r]]]],
							"andIntroduction"["andEliminationRight"["integerRangeElement"[l, m, i, nonempty, "lessEqualPredecessor"["andEliminationLeft"[r]]]], "andEliminationRight"[r]]
						]]],
						h
					]]],
					"boundedExistsDecidable"[
						Function[{Typed[i, NonNegativeIntegers]}, property[l + "integerOfNatural"[i]]],
						Function[{Typed[i, NonNegativeIntegers]}, decision[l + "integerOfNatural"[i]]],
						"integerNormalPair"[m - l][[1]] + 1
					]
				]],
				"integerLessEqualDecidable"[l, m]
			]
		],
		ForAll[
			{
				TypedImplicit[property, Integers -> TypeUniverse[0]], Typed[l, Integers], Typed[m, Integers],
				Annotation[Typed[decision, ForAll[{Typed[d, Integers]}, Decidable[property[d]]]], "InstanceImplicit"]
			},
			Decidable[Exists[{Typed[d, Integers]}, l <= d && d <= m && property[d]]]
		]
	], "Instance" -> True],
	(* no zero divisors: a product of natural numbers is 0 only where a factor is, the product of two successors being one;
	   of integers, by their signs, each case a product of natural numbers cast *)
	numberTheoryTheorem["productZero",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a b == 0, a == 0 || b == 0]],
		{
			"Introduce"[a, b], "Cases"[a],
			"Introduce"[h], "Exact"["orIntroductionLeft"["equalityReflexivity"[0]]],
			"Introduce"[k], "Cases"[b],
			"Introduce"[h], "Exact"["orIntroductionRight"["equalityReflexivity"[0]]],
			"Introduce"[m, h], "Apply"["falseElimination"], "LinearArithmetic"
		}
	],
	numberTheoryTheorem["integerProductZero",
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x y == 0, x == 0 || y == 0]],
		{
			"Introduce"[x, y],
			"Cases"["integerCases"[x]],
			"Introduce"[wx], "Cases"[wx], "Introduce"[a, ex], "Rewrite"[ex],
			"Cases"["integerCases"[y]],
			"Introduce"[wy], "Cases"[wy], "Introduce"[b, ey], "Rewrite"[ey], "Introduce"[h],
			"Have"[hc, "integerOfNatural"[a b] == "integerOfNatural"[0]], "PolynomialReduce",
			"Have"[hn, a b == 0], "Exact"["integerOfNaturalInjective"[a b, 0, hc]],
			"Cases"["productZero"[a, b, hn]],
			"Introduce"[za], "Rewrite"[za], "Exact"["orIntroductionLeft"["equalityReflexivity"["integerOfNatural"[0]]]],
			"Introduce"[zb], "Rewrite"[zb], "Exact"["orIntroductionRight"["equalityReflexivity"["integerOfNatural"[0]]]],
			"Introduce"[wy], "Cases"[wy], "Introduce"[b, ey], "Rewrite"[ey], "Introduce"[h],
			"Have"[hc, "integerOfNatural"[a (b + 1)] == "integerOfNatural"[0]], "PolynomialReduce",
			"Have"[hn, a (b + 1) == 0], "Exact"["integerOfNaturalInjective"[a (b + 1), 0, hc]],
			"Cases"["productZero"[a, b + 1, hn]],
			"Introduce"[za], "Rewrite"[za], "Exact"["orIntroductionLeft"["equalityReflexivity"["integerOfNatural"[0]]]],
			"Introduce"[zb], "Apply"["falseElimination"], "LinearArithmetic",
			"Introduce"[wx], "Cases"[wx], "Introduce"[a, ex], "Rewrite"[ex],
			"Cases"["integerCases"[y]],
			"Introduce"[wy], "Cases"[wy], "Introduce"[b, ey], "Rewrite"[ey], "Introduce"[h],
			"Have"[hc, "integerOfNatural"[(a + 1) b] == "integerOfNatural"[0]], "PolynomialReduce",
			"Have"[hn, (a + 1) b == 0], "Exact"["integerOfNaturalInjective"[(a + 1) b, 0, hc]],
			"Cases"["productZero"[a + 1, b, hn]],
			"Introduce"[za], "Apply"["falseElimination"], "LinearArithmetic",
			"Introduce"[zb], "Rewrite"[zb], "Exact"["orIntroductionRight"["equalityReflexivity"["integerOfNatural"[0]]]],
			"Introduce"[wy], "Cases"[wy], "Introduce"[b, ey], "Rewrite"[ey], "Introduce"[h],
			"Have"[hc, "integerOfNatural"[(a + 1) (b + 1)] == "integerOfNatural"[0]], "PolynomialReduce",
			"Have"[hn, (a + 1) (b + 1) == 0], "Exact"["integerOfNaturalInjective"[(a + 1) (b + 1), 0, hc]],
			"Apply"["falseElimination"], "LinearArithmetic"
		}
	],
	(* the remainder of a multiple is x - m Quotient[x, m] with Quotient[x, m] the multiplier, of either form; the
	   remainder is written with the integers' own subtraction and product, as Mod is defined, since x - m q reads as
	   x + (-m) q *)
	numberTheoryTheorem["integerDivisibleMultiple",
		ForAll[{Typed[k, NonNegativeIntegers], Typed[z, Integers]}, Divisible["integerOfNatural"[k + 1] z, "integerOfNatural"[k + 1]]],
		{
			"Introduce"[k, z],
			"Cases"["integerCases"[z]],
			"Introduce"[w], "Cases"[w], "Introduce"[j, e], "Rewrite"[e],
			"Have"[lt, 0 < k + 1], "LinearArithmetic",
			"Have"[eq, (k + 1) j == (k + 1) j + 0], "Reflexivity",
			"Have"[qn, Quotient[(k + 1) j, k + 1] == j], "Exact"["quotientUnique"[(k + 1) j, k + 1, j, 0, lt, eq]],
			"Have"[qi, "integerQuotient"["integerOfNatural"[k + 1] "integerOfNatural"[j], "integerOfNatural"[k + 1]] == "integerOfNatural"[j]],
			"Rewrite"["integerOfNaturalMultiplication"[k + 1, j], "RightToLeft"], "Rewrite"["integerQuotientOfNatural"[(k + 1) j, k]], "Rewrite"[qn],
			"Change"["integerSubtraction"["integerOfNatural"[k + 1] "integerOfNatural"[j], "integerMultiplication"["integerOfNatural"[k + 1], "integerQuotient"["integerOfNatural"[k + 1] "integerOfNatural"[j], "integerOfNatural"[k + 1]]]] == "integerOfNatural"[0]],
			"Rewrite"[qi], "Ring",
			"Introduce"[w], "Cases"[w], "Introduce"[j, e], "Rewrite"[e],
			"Have"[lt, k < k + 1], "LinearArithmetic",
			"Have"[eq, (k + 1) j + k == (k + 1) j + k], "Reflexivity",
			"Have"[qn, Quotient[(k + 1) j + k, k + 1] == j], "Exact"["quotientUnique"[(k + 1) j + k, k + 1, j, k, lt, eq]],
			"Have"[pm, "integerOfNatural"[k + 1] "integerNegation"["integerOfNatural"[j + 1]] == "integerNegation"["integerOfNatural"[((k + 1) j + k) + 1]]], "Ring",
			"Have"[qi, "integerQuotient"["integerOfNatural"[k + 1] "integerNegation"["integerOfNatural"[j + 1]], "integerOfNatural"[k + 1]] == "integerNegation"["integerOfNatural"[j + 1]]],
			"Rewrite"[pm], "Rewrite"["integerQuotientOfNegative"[(k + 1) j + k, k]], "Rewrite"[qn],
			"Change"["integerSubtraction"["integerOfNatural"[k + 1] "integerNegation"["integerOfNatural"[j + 1]], "integerMultiplication"["integerOfNatural"[k + 1], "integerQuotient"["integerOfNatural"[k + 1] "integerNegation"["integerOfNatural"[j + 1]], "integerOfNatural"[k + 1]]]] == "integerOfNatural"[0]],
			"Rewrite"[qi], "Ring"
		}
	],
	(* a positive m divides a sum of two of its multiples: the remainders 0 make x and y m times their quotients, so x + y
	   is m times the sum of the quotients, a multiple of m ("integerDivisibleMultiple") *)
	numberTheoryTheorem["integerDivisibleAddition",
		ForAll[{Typed[k, NonNegativeIntegers], Typed[x, Integers], Typed[y, Integers]},
			Implies[Divisible[x, "integerOfNatural"[k + 1]], Implies[Divisible[y, "integerOfNatural"[k + 1]], Divisible[x + y, "integerOfNatural"[k + 1]]]]
		],
		{
			"Introduce"[k, x, y, hx, hy],
			"Have"[mx, "integerSubtraction"[x, "integerMultiplication"["integerOfNatural"[k + 1], "integerQuotient"[x, "integerOfNatural"[k + 1]]]] == "integerOfNatural"[0]],
			"Exact"[hx],
			"Have"[my, "integerSubtraction"[y, "integerMultiplication"["integerOfNatural"[k + 1], "integerQuotient"[y, "integerOfNatural"[k + 1]]]] == "integerOfNatural"[0]],
			"Exact"[hy],
			"Have"[sum, x + y == "integerOfNatural"[k + 1] ("integerQuotient"[x, "integerOfNatural"[k + 1]] + "integerQuotient"[y, "integerOfNatural"[k + 1]])],
			"PolynomialReduce",
			"Rewrite"[sum],
			"Exact"["integerDivisibleMultiple"[k, "integerQuotient"[x, "integerOfNatural"[k + 1]] + "integerQuotient"[y, "integerOfNatural"[k + 1]]]]
		}
	],
	(* the sum of two even integers is even: divisibility by 2 *)
	numberTheoryTheorem["evenAddition",
		ForAll[{Typed[a, Integers], Typed[b, Integers]}, Implies[EvenQ[a], Implies[EvenQ[b], EvenQ[a + b]]]],
		{"Introduce"[a, b, ha, hb], "Exact"["integerDivisibleAddition"[1, a, b, ha, hb]]}
	],
	(* equal remainders: x - y is m times the difference of the quotients, by the division identities cast to the
	   integers *)
	numberTheoryTheorem["divisibleOfEqualRemainders",
		ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]},
			Implies[1 <= m, Implies[Mod[x, m] == Mod[y, m], Divisible["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[m]]]]
		],
		{
			"Introduce"[x, y, m, positive, same],
			"Cases"["lessEqualWitness"[1, m, positive]], "Introduce"[k0, e0],
			"Have"[e, m == k0 + 1], "LinearArithmetic",
			"Rewrite"[e], "Rewrite"[e, "At" -> same],
			"Have"[ix0, "integerOfNatural"[x] == "integerOfNatural"[(k0 + 1) Quotient[x, k0 + 1] + Mod[x, k0 + 1]]],
			"Exact"["equalityCongruence"[Function[{Typed[w, NonNegativeIntegers]}, "integerOfNatural"[w]], "divisionIdentity"[x, k0 + 1]]],
			"Have"[iy0, "integerOfNatural"[y] == "integerOfNatural"[(k0 + 1) Quotient[y, k0 + 1] + Mod[y, k0 + 1]]],
			"Exact"["equalityCongruence"[Function[{Typed[w, NonNegativeIntegers]}, "integerOfNatural"[w]], "divisionIdentity"[y, k0 + 1]]],
			"Have"[ix, "integerOfNatural"[x] == "integerOfNatural"[k0 + 1] "integerOfNatural"[Quotient[x, k0 + 1]] + "integerOfNatural"[Mod[x, k0 + 1]]], "Rewrite"[ix0], "Ring",
			"Have"[iy, "integerOfNatural"[y] == "integerOfNatural"[k0 + 1] "integerOfNatural"[Quotient[y, k0 + 1]] + "integerOfNatural"[Mod[y, k0 + 1]]], "Rewrite"[iy0], "Ring",
			"Have"[im, "integerOfNatural"[Mod[x, k0 + 1]] == "integerOfNatural"[Mod[y, k0 + 1]]], "Rewrite"[same],
			"Have"[d, "integerOfNatural"[x] - "integerOfNatural"[y] == "integerOfNatural"[k0 + 1] ("integerOfNatural"[Quotient[x, k0 + 1]] - "integerOfNatural"[Quotient[y, k0 + 1]])],
			"Rewrite"[ix], "Rewrite"[iy], "Rewrite"[im], "Ring",
			"Rewrite"[d],
			"Exact"["integerDivisibleMultiple"[k0, "integerOfNatural"[Quotient[x, k0 + 1]] - "integerOfNatural"[Quotient[y, k0 + 1]]]]
		}
	],
	(* m divides x - y: x - y is m times the integers' quotient, which is a natural number j, so x == y + m j, or the
	   negation of one, so y == x + m (j + 1); a multiple of m added leaves the remainder *)
	numberTheoryTheorem["equalRemaindersOfDivisible",
		ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]},
			Implies[1 <= m, Implies[Divisible["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[m]], Mod[x, m] == Mod[y, m]]]
		],
		{
			"Introduce"[x, y, m, positive, h],
			"Cases"["lessEqualWitness"[1, m, positive]], "Introduce"[k0, e0],
			"Have"[e, m == k0 + 1], "LinearArithmetic",
			"Rewrite"[e], "Rewrite"[e, "At" -> h],
			"Have"[pos, 1 <= k0 + 1], "LinearArithmetic",
			"Have"[hm, "integerSubtraction"["integerOfNatural"[x] - "integerOfNatural"[y], "integerMultiplication"["integerOfNatural"[k0 + 1], "integerQuotient"["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[k0 + 1]]]] == "integerOfNatural"[0]],
			"Exact"[h],
			"Have"[dq, "integerOfNatural"[x] - "integerOfNatural"[y] == "integerOfNatural"[k0 + 1] "integerQuotient"["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[k0 + 1]]], "PolynomialReduce",
			"Cases"["integerCases"["integerQuotient"["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[k0 + 1]]]],
			"Introduce"[w], "Cases"[w], "Introduce"[j, e1], "Rewrite"[e1, "At" -> dq],
			"Have"[ex, "integerOfNatural"[x] == "integerOfNatural"[y + (k0 + 1) j]], "PolynomialReduce",
			"Have"[nx, x == y + (k0 + 1) j], "Exact"["integerOfNaturalInjective"[x, y + (k0 + 1) j, ex]],
			"Rewrite"[nx], "Exact"["remainderAddMultiple"[y, j, k0 + 1, pos]],
			"Introduce"[w], "Cases"[w], "Introduce"[j, e1], "Rewrite"[e1, "At" -> dq],
			"Have"[ey, "integerOfNatural"[y] == "integerOfNatural"[x + (k0 + 1) (j + 1)]], "PolynomialReduce",
			"Have"[ny, y == x + (k0 + 1) (j + 1)], "Exact"["integerOfNaturalInjective"[y, x + (k0 + 1) (j + 1), ey]],
			"Rewrite"[ny], "Exact"["equalitySymmetry"["remainderAddMultiple"[x, j + 1, k0 + 1, pos]]]
		}
	],

	(* Coprimality: CoprimeQ[a, b] of natural numbers, GCD[a, b] == 1, and "integerCoprime" of integers, of their absolute
	   values as Wolfram's; each decided as the equation it is *)
	TypeTheoryDefinition[CoprimeQ, Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, GCD[a, b] == 1],
		NonNegativeIntegers -> NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["coprimeDecidable", Typed[
		Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "naturalNumberEqualityDecidable"[GCD[a, b], 1]],
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Decidable[CoprimeQ[a, b]]]
	], "Instance" -> True],
	TypeTheoryDefinition["integerCoprime", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, CoprimeQ["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]]],
		Integers -> Integers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["integerCoprimeDecidable", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, "coprimeDecidable"["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]]],
		ForAll[{Typed[x, Integers], Typed[y, Integers]}, Decidable["integerCoprime"[x, y]]]
	], "Instance" -> True],

	(* The exponents of the Mersenne primes, the n with 2^n - 1 prime, decided by "primeDecidable" *)
	TypeTheoryDefinition[MersennePrimeExponentQ, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, PrimeQ[Subtract[2^n, 1]]],
		NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["mersennePrimeExponentDecidable", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "primeDecidable"[Subtract[2^n, 1]]],
		ForAll[{Typed[n, NonNegativeIntegers]}, Decidable[MersennePrimeExponentQ[n]]]
	], "Instance" -> True],

	(* The primitive roots modulo n, the units whose order is EulerPhi[n]. "primitiveRootFrom"[n, k], the least from k below
	   n, a search among n - k candidates and 0 where none is, is PrimitiveRoot[n, k], Wolfram's at every k >= 1 where a
	   root is. "oddPrimePowerRoot"[p, e] is the least root g modulo the odd prime p, or g + p where e >= 2 and g^(p - 1)
	   is 1 modulo p^2, a root modulo every power of p. PrimitiveRoot[n] is Wolfram's choice: 1 at 2, 3 at 4, that root at
	   an odd prime power, and at twice one that root or that root plus the odd prime power, whichever is odd; it is 0 at
	   the n that have no primitive root, where Wolfram's stays unevaluated *)
	TypeTheoryDefinition["primitiveRootFrom", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]},
			"firstNaturalFrom"[Function[{Typed[g, NonNegativeIntegers]}, DecideProposition[MultiplicativeOrder["integerOfNatural"[g], n] == EulerPhi[n]]], Subtract[n, k], k]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["oddPrimePowerRoot", Typed[
		Function[{Typed[p, NonNegativeIntegers], Typed[e, NonNegativeIntegers]}, With[{g = "primitiveRootFrom"[p, 1]},
			If[2 <= e && PowerMod[g, Subtract[p, 1], p^2] == 1, g + p, g]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[PrimitiveRoot, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, With[{m = If[Mod[n, 2] == 0, Quotient[n, 2], n]},
			If[n == 2, 1, If[n == 4, 3, If[Mod[n, 4] == 0, 0, If[3 <= m && PrimePowerQ[m],
				With[{p = "firstNaturalFrom"[Function[{Typed[d, NonNegativeIntegers]}, DecideProposition[Divisible[m, d]]], m, 2]},
					With[{g = "oddPrimePowerRoot"[p, IntegerExponent[m, p]]}, If[m == n, g, If[Mod[g, 2] == 1, g, g + m]]]
				],
				0
			]]]]
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The digit of n at the place b^k, NumberDigit[n, k] in base 10 and "numberDigitInBase"[n, k, b] in the base b: the
	   remainder of Quotient[n, b^k] by b, 0 above the leading digit, as Wolfram's *)
	TypeTheoryDefinition[NumberDigit, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Mod[Quotient[n, 10^k], 10]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["numberDigitInBase", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Mod[Quotient[n, b^k], b]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The digits of n read backwards. "digitsReversedFrom"[t, b, m, r] takes t steps from (m, r) to (Quotient[m, b],
	   r b + Mod[m, b]) and gives r, so that from (n, 0) over IntegerLength[n, b] steps it reverses the digits of n in the
	   base b, IntegerReverse[n] in base 10 and "integerReverseInBase"[n, b], and over a given length the last digits of
	   n padded with zeros to that length, "integerReversePadded"[n, b, length]; each Wolfram's at every base of at least 2 *)
	TypeTheoryDefinition["digitsReversedFrom", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[m, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, r],
			Function[{Typed[j, NonNegativeIntegers], Typed[step, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[m, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, step[Quotient[m, b], r b + Mod[m, b]]]
			],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[IntegerReverse, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "digitsReversedFrom"[IntegerLength[n, 10], 10, n, 0]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerReverseInBase", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "digitsReversedFrom"[IntegerLength[n, b], b, n, 0]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerReversePadded", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]}, "digitsReversedFrom"[length, b, n, 0]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The polygonal numbers of integers: PolygonalNumber[n], the triangular number n (n + 1)/2, and
	   "polygonalNumberOfSides"[r, n], ((r - 2) n^2 - (r - 4) n)/2, each an exact quotient, Wolfram's at every integer *)
	TypeTheoryDefinition[PolygonalNumber, Typed[
		Function[{Typed[n, Integers]}, Quotient[n (n + 1), 2]],
		Integers -> Integers
	]],
	TypeTheoryDefinition["polygonalNumberOfSides", Typed[
		Function[{Typed[r, Integers], Typed[n, Integers]}, Quotient[(r - 2) n^2 - (r - 4) n, 2]],
		Integers -> Integers -> Integers
	]],

	(* Ramanujan's tau function, the coefficients of q (1 - q)^24 (1 - q^2)^24 ..., by its expression in divisor sums,
	   756 tau(n) = 65 sigma_11(n) + 691 sigma_5(n) - 174132 Sum[sigma_5(k) sigma_5(n - k), {k, 1, n - 1}], an exact
	   quotient of integers; the term k = 0 of the sum is 0, as sigma_5(0) is, and tau(0) is 0, as Wolfram's *)
	TypeTheoryDefinition[RamanujanTau, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, Quotient[
			"integerOfNatural"[65 DivisorSigma[11, n] + 691 DivisorSigma[5, n]] - "integerOfNatural"[174132 InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
				0,
				Function[{Typed[k, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + DivisorSigma[5, k] DivisorSigma[5, Subtract[n, k]]],
				n
			]],
			"integerOfNatural"[756]
		]],
		NonNegativeIntegers -> Integers
	]],

	(* The other bitwise operations: BitNot[n] of an integer, -1 - n, whose binary digits in two's complement are those
	   of n flipped; of natural numbers, BitShiftLeft[n, k], n 2^k, and BitShiftRight[n, k], Quotient[n, 2^k], and at
	   k = 1 "bitShiftLeftOnce" and "bitShiftRightOnce"; BitGet[n, k], the binary digit of n at 2^k, and BitSet[n, k]
	   and BitClear[n, k], n with that digit 1 and 0; each Wolfram's *)
	TypeTheoryDefinition[BitNot, Typed[Function[{Typed[n, Integers]}, -1 - n], Integers -> Integers]],
	TypeTheoryDefinition[BitShiftLeft, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, n 2^k],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["bitShiftLeftOnce", Typed[Function[{Typed[n, NonNegativeIntegers]}, 2 n], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition[BitShiftRight, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Quotient[n, 2^k]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["bitShiftRightOnce", Typed[Function[{Typed[n, NonNegativeIntegers]}, Quotient[n, 2]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition[BitGet, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Mod[Quotient[n, 2^k], 2]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[BitSet, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, If[BitGet[n, k] == 1, n, n + 2^k]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[BitClear, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, If[BitGet[n, k] == 1, Subtract[n, 2^k], n]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* BitFlip[n, k], n with its bit k flipped: n - 2^k where the bit is 1 and n + 2^k where it is 0, Wolfram's at every
	   natural number and position *)
	TypeTheoryDefinition[BitFlip, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, If[BitGet[n, k] == 1, Subtract[n, 2^k], n + 2^k]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The Thue-Morse sequence, the parity of the number of 1s among the binary digits of n, and the Rudin-Shapiro
	   sequence, 1 or -1 by the parity of the number of the pairs 11 among them, the 1s of BitAnd[n, Quotient[n, 2]];
	   each Wolfram's at every natural number *)
	TypeTheoryDefinition[ThueMorse, Typed[Function[{Typed[n, NonNegativeIntegers]}, Mod[DigitCount[n, 2, 1], 2]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition[RudinShapiro, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, If[Mod[DigitCount[BitAnd[n, Quotient[n, 2]], 2, 1], 2] == 0, 1, -1]],
		NonNegativeIntegers -> Integers
	]],

	(* The k-th prime above n, "nextPrimeByCount"[n, k], "nextPrime" k times from n: Wolfram's NextPrime[n, k] at every
	   k >= 1, and n at k = 0, where Wolfram's stays unevaluated *)
	TypeTheoryDefinition["nextPrimeByCount", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			n,
			Function[{Typed[j, NonNegativeIntegers], Typed[q, NonNegativeIntegers]}, "nextPrime"[q]],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The Bell polynomials of natural numbers, BellB[n, x] being the sum of StirlingS2[n, k] x^k over k <= n, the second
	   meaning of BellB chosen by its two arguments as Fibonacci[n, x] is *)
	TypeTheoryDefinition["bellPolynomial", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[x, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			StirlingS2[n, 0],
			Function[{Typed[k, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + StirlingS2[n, k + 1] x^(k + 1)],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	(* The digits of n in the base b, most significant first: "digitsFrom"[t, b, m, digits] takes t steps from (m, digits)
	   to (Quotient[m, b], digits with Mod[m, b] in front) and gives the digits, so that from (n, {}) over
	   IntegerLength[n, b] steps it gives the digits of a positive n; IntegerDigits[n] in base 10 and
	   "integerDigitsInBase"[n, b] are {0} at 0, as Wolfram's, and over a given length "integerDigitsPadded"[n, b, length]
	   gives the last digits padded with zeros to that length; each Wolfram's at every base of at least 2 *)
	TypeTheoryDefinition["digitsFrom", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> {NonNegativeIntegers} -> {NonNegativeIntegers}],
			Function[{Typed[m, NonNegativeIntegers], Typed[digits, {NonNegativeIntegers}]}, digits],
			Function[{Typed[j, NonNegativeIntegers], Typed[step, NonNegativeIntegers -> {NonNegativeIntegers} -> {NonNegativeIntegers}]},
				Function[{Typed[m, NonNegativeIntegers], Typed[digits, {NonNegativeIntegers}]}, step[Quotient[m, b], Prepend[Mod[m, b]][digits]]]
			],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers} -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["integerDigitsInBase", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, If[n == 0, {0}, "digitsFrom"[IntegerLength[n, b], b, n, Typed[{}, {NonNegativeIntegers}]]]],
		NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition[IntegerDigits, Typed[Function[{Typed[n, NonNegativeIntegers]}, "integerDigitsInBase"[n, 10]], NonNegativeIntegers -> {NonNegativeIntegers}]],
	TypeTheoryDefinition["integerDigitsPadded", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]},
			"digitsFrom"[length, b, n, Typed[{}, {NonNegativeIntegers}]]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],

	(* The number whose digits in the base b are given, most significant first, "fromDigitsInBase"[digits, b], the sum of
	   each digit times b to the number of the digits after it, by a fold from the first digit, and FromDigits[digits] in
	   base 10; Wolfram's at every base, a digit at least the base included *)
	TypeTheoryDefinition["fromDigitsInBase", Typed[
		Function[{Typed[digits, {NonNegativeIntegers}], Typed[b, NonNegativeIntegers]}, InductiveRecursor[List][
			Function[{Typed[l, {NonNegativeIntegers}]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[value, NonNegativeIntegers]}, value],
			Function[{Typed[d, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[continue, NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[value, NonNegativeIntegers]}, continue[value b + d]]
			],
			digits
		][0]],
		{NonNegativeIntegers} -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[FromDigits, Typed[Function[{Typed[digits, {NonNegativeIntegers}]}, "fromDigitsInBase"[digits, 10]], {NonNegativeIntegers} -> NonNegativeIntegers]],

	(* The numbers of each digit of n in the base b, "digitCountsInBase"[n, b], those of 1 through b - 1 and then of 0, as
	   Wolfram's DigitCount[n, b] lists them, and "digitCounts"[n] in base 10 *)
	TypeTheoryDefinition["digitCountsInBase", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}],
			{DigitCount[n, b, 0]},
			Function[{Typed[j, NonNegativeIntegers], Typed[counts, {NonNegativeIntegers}]}, Prepend[DigitCount[n, b, Subtract[b, j + 1]]][counts]],
			Subtract[b, 1]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["digitCounts", Typed[Function[{Typed[n, NonNegativeIntegers]}, "digitCountsInBase"[n, 10]], NonNegativeIntegers -> {NonNegativeIntegers}]],

	(* The divisors of n in increasing order, Divisors[n], each candidate from 1 to n that divides n, {} at 0, where
	   Wolfram's stays unevaluated; DivisorSum[n, f], the sum of f over them, of an f with natural values, and
	   "integerDivisorSum" of one with integer values, as MoebiusMu *)
	TypeTheoryDefinition[Divisors, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}],
			Typed[{}, {NonNegativeIntegers}],
			Function[{Typed[d, NonNegativeIntegers], Typed[divisors, {NonNegativeIntegers}]}, If[Divisible[n, d + 1], Append[divisors, d + 1], divisors]],
			n
		]],
		NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition[DivisorSum, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[f, NonNegativeIntegers -> NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			0,
			Function[{Typed[d, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, If[Divisible[n, d + 1], s + f[d + 1], s]],
			n
		]],
		NonNegativeIntegers -> (NonNegativeIntegers -> NonNegativeIntegers) -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerDivisorSum", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[f, NonNegativeIntegers -> Integers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Integers],
			"integerOfNatural"[0],
			Function[{Typed[d, NonNegativeIntegers], Typed[s, Integers]}, If[Divisible[n, d + 1], s + f[d + 1], s]],
			n
		]],
		NonNegativeIntegers -> (NonNegativeIntegers -> Integers) -> Integers
	]],

	(* The factorization of n into powers of primes, FactorInteger[n], the pairs {p, IntegerExponent[n, p]} of the primes
	   p that divide n in increasing order, and {{n, 1}} at 0 and 1, as Wolfram's *)
	TypeTheoryDefinition[FactorInteger, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, If[n <= 1, {{n, 1}}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, {{NonNegativeIntegers}}],
			Typed[{}, {{NonNegativeIntegers}}],
			Function[{Typed[d, NonNegativeIntegers], Typed[factors, {{NonNegativeIntegers}}]},
				If[Divisible[n, d + 1], If[PrimeQ[d + 1], Append[factors, {d + 1, IntegerExponent[n, d + 1]}], factors], factors]
			],
			n
		]]],
		NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],

	(* The quotient and the remainder together, QuotientRemainder[m, n] of natural numbers and "integerQuotientRemainder"
	   of integers, Wolfram's at every n but 0, where Wolfram's stays unevaluated *)
	TypeTheoryDefinition[QuotientRemainder, Typed[
		Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, {Quotient[m, n], Mod[m, n]}],
		NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["integerQuotientRemainder", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, {Quotient[x, y], Mod[x, y]}],
		Integers -> Integers -> {Integers}
	]],

	(* The primitive roots modulo n in increasing order, PrimitiveRootList[n], the g from 1 below n whose order modulo n is
	   EulerPhi[n], {} where there is none, as Wolfram's *)
	TypeTheoryDefinition[PrimitiveRootList, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}],
			Typed[{}, {NonNegativeIntegers}],
			Function[{Typed[g, NonNegativeIntegers], Typed[roots, {NonNegativeIntegers}]},
				If[g + 1 < n && MultiplicativeOrder["integerOfNatural"[g + 1], n] == EulerPhi[n], Append[roots, g + 1], roots]
			],
			n
		]],
		NonNegativeIntegers -> {NonNegativeIntegers}
	]],

	(* The partitions of n in Wolfram's order, from the largest part down: "partitionsWithin"[t, m, k], the partitions of m
	   into parts at most k, by recursion on t of the function of m and k, {{}} at m = 0, and else for each largest part p
	   from Min[m, k] down to 1 the partitions of m - p into parts at most p with p in front; each step takes at least 1
	   from m, so t = n steps are enough from m = n. IntegerPartitions[n] is "partitionsWithin"[n, n, n], and
	   "integerPartitionsAtMost"[n, k] keeps those of at most k parts, as Wolfram's IntegerPartitions[n, k] *)
	TypeTheoryDefinition["partitionsWithin", Typed[
		Function[{Typed[t, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}],
			Function[{Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, {Typed[{}, {NonNegativeIntegers}]}],
			Function[{Typed[j, NonNegativeIntegers], Typed[within, NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}]},
				Function[{Typed[m, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, With[{largest = If[m <= k, m, k]},
					If[m == 0, {Typed[{}, {NonNegativeIntegers}]}, InductiveRecursor[NonNegativeIntegers][
						Function[{Typed[i, NonNegativeIntegers]}, {{NonNegativeIntegers}}],
						Typed[{}, {{NonNegativeIntegers}}],
						Function[{Typed[i, NonNegativeIntegers], Typed[found, {{NonNegativeIntegers}}]}, With[{part = Subtract[largest, i]},
							Join[found, Map[Function[{Typed[rest, {NonNegativeIntegers}]}, Prepend[part][rest]], within[Subtract[m, part], part]]]
						]],
						largest
					]]
				]]
			],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],
	TypeTheoryDefinition[IntegerPartitions, Typed[Function[{Typed[n, NonNegativeIntegers]}, "partitionsWithin"[n, n, n]], NonNegativeIntegers -> {{NonNegativeIntegers}}]],
	TypeTheoryDefinition["integerPartitionsAtMost", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[List][
			Function[{Typed[l, {{NonNegativeIntegers}}]}, {{NonNegativeIntegers}}],
			Typed[{}, {{NonNegativeIntegers}}],
			Function[{Typed[partition, {NonNegativeIntegers}], Typed[rest, {{NonNegativeIntegers}}], Typed[kept, {{NonNegativeIntegers}}]},
				If[Length[partition] <= k, Prepend[partition][kept], kept]
			],
			IntegerPartitions[n]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],

	(* The representations of n as a sum of k p-th powers of natural numbers in nondecreasing order, in Wolfram's
	   lexicographic order: "powersRepresentationsFrom"[k, p, m, low], by recursion on k of the function of m and low, the
	   least number allowed, {{}} at k = 0 where m is 0 and {} elsewhere, and at k + 1 for each x from low up to m with
	   x^p <= m the representations of m - x^p by k powers from x with x in front; PowersRepresentations[n, k, p] is it
	   from 0, and {} of no powers, as Wolfram's, even of 0 *)
	TypeTheoryDefinition["powersRepresentationsFrom", Typed[
		Function[{Typed[k, NonNegativeIntegers], Typed[p, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}],
			Function[{Typed[m, NonNegativeIntegers], Typed[low, NonNegativeIntegers]}, If[m == 0, {Typed[{}, {NonNegativeIntegers}]}, Typed[{}, {{NonNegativeIntegers}}]]],
			Function[{Typed[j, NonNegativeIntegers], Typed[fewer, NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}]},
				Function[{Typed[m, NonNegativeIntegers], Typed[low, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[i, NonNegativeIntegers]}, {{NonNegativeIntegers}}],
					Typed[{}, {{NonNegativeIntegers}}],
					Function[{Typed[i, NonNegativeIntegers], Typed[found, {{NonNegativeIntegers}}]}, With[{x = low + i},
						If[x^p <= m, Join[found, Map[Function[{Typed[rest, {NonNegativeIntegers}]}, Prepend[x][rest]], fewer[Subtract[m, x^p], x]]], found]
					]],
					Subtract[m + 1, low]
				]]
			],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],
	TypeTheoryDefinition[PowersRepresentations, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers], Typed[p, NonNegativeIntegers]},
			If[k == 0, Typed[{}, {{NonNegativeIntegers}}], "powersRepresentationsFrom"[k, p, n, 0]]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],

	(* The solutions in natural numbers of a1 x1 + ... + ak xk == b in Wolfram's lexicographic order, FrobeniusSolve[{a1,
	   ..., ak}, b], by recursion on the coefficients of the function of b, {{}} at no coefficients where b is 0 and {}
	   elsewhere, and of a first coefficient a for each x from 0 to Quotient[b, a] the solutions of the rest at b - a x
	   with x in front; Wolfram's at every list of positive coefficients *)
	TypeTheoryDefinition[FrobeniusSolve, Typed[
		Function[{Typed[coefficients, {NonNegativeIntegers}], Typed[b, NonNegativeIntegers]}, InductiveRecursor[List][
			Function[{Typed[l, {NonNegativeIntegers}]}, NonNegativeIntegers -> {{NonNegativeIntegers}}],
			Function[{Typed[m, NonNegativeIntegers]}, If[m == 0, {Typed[{}, {NonNegativeIntegers}]}, Typed[{}, {{NonNegativeIntegers}}]]],
			Function[{Typed[a, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[solve, NonNegativeIntegers -> {{NonNegativeIntegers}}]},
				Function[{Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
					Function[{Typed[i, NonNegativeIntegers]}, {{NonNegativeIntegers}}],
					Typed[{}, {{NonNegativeIntegers}}],
					Function[{Typed[x, NonNegativeIntegers], Typed[found, {{NonNegativeIntegers}}]},
						Join[found, Map[Function[{Typed[solution, {NonNegativeIntegers}]}, Prepend[x][solution]], solve[Subtract[m, a x]]]]
					],
					Quotient[m, a] + 1
				]]
			],
			coefficients
		][b]],
		{NonNegativeIntegers} -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],

	(* The Euler numbers by the Seidel-Entringer triangle of natural numbers: "entringerRow"[n], the row n, {1} at 0, and
	   at n + 1 the sums of the first 0, 1, ..., n + 1 entries of the row n reversed, "prefixSums" from 0; the last entry
	   of a row, the sum of the row before, is the zigzag number of n, and EulerE[n] is 0 at an odd n and at n = 2 m the
	   zigzag number of n with the sign (-1)^m, Wolfram's at every natural number *)
	TypeTheoryDefinition["prefixSums", Typed[
		Function[{Typed[l, {NonNegativeIntegers}]}, InductiveRecursor[List][
			Function[{Typed[r, {NonNegativeIntegers}]}, NonNegativeIntegers -> {NonNegativeIntegers}],
			Function[{Typed[sum, NonNegativeIntegers]}, {sum}],
			Function[{Typed[x, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[continue, NonNegativeIntegers -> {NonNegativeIntegers}]},
				Function[{Typed[sum, NonNegativeIntegers]}, Prepend[sum][continue[sum + x]]]
			],
			l
		][0]],
		{NonNegativeIntegers} -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["naturalListTotal", Typed[
		Function[{Typed[l, {NonNegativeIntegers}]}, InductiveRecursor[List][
			Function[{Typed[r, {NonNegativeIntegers}]}, NonNegativeIntegers],
			0,
			Function[{Typed[x, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[total, NonNegativeIntegers]}, x + total],
			l
		]],
		{NonNegativeIntegers} -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["entringerRow", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, {NonNegativeIntegers}],
			{1},
			Function[{Typed[j, NonNegativeIntegers], Typed[row, {NonNegativeIntegers}]}, "prefixSums"[Reverse[row]]],
			n
		]],
		NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition[EulerE, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, With[{zigzag = If[n == 0, 1, "naturalListTotal"["entringerRow"[Subtract[n, 1]]]]},
			If[Mod[n, 2] == 1, 0, If[Mod[n, 4] == 0, "integerOfNatural"[zigzag], -"integerOfNatural"[zigzag]]]
		]],
		NonNegativeIntegers -> Integers
	]],

	(* The sum of the digits of a natural number: DigitSum[n] in base 10 and DigitSum[n, b] in the base b, the total of its
	   digits; DigitSum[n, b, k], the sum of its first k digits, those of Quotient[n, b^(IntegerLength[n, b] - k)], all of
	   them where it has fewer than k and none at k = 0; and DigitSum[n, b, -k], the sum of its last k, those of
	   Mod[n, b^k]; each Wolfram's at every base of at least 2 *)
	TypeTheoryDefinition[DigitSum, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "naturalListTotal"[IntegerDigits[n]]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["digitSumInBase", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "naturalListTotal"["integerDigitsInBase"[n, b]]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["digitSumOfDigits", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[k, Integers]}, If[0 <= k,
			"digitSumInBase"[Quotient[n, b^Subtract[IntegerLength[n, b], "integerAbsoluteNatural"[k]]], b],
			"digitSumInBase"[Mod[n, b^"integerAbsoluteNatural"[k]], b]
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> Integers -> NonNegativeIntegers
	]],

	(* The digits of a natural number times the powers of the base they stand for: NumberExpand[n] in base 10 and
	   NumberExpand[n, b] in the base b, {0} at 0; and as a list of a given length, NumberExpand[n, b, length], whose last
	   term is what the digits from it on are worth and which ends in zeros where it is longer than the digits, as
	   Wolfram's NumberExpand[14379, 10, 3] is {10000, 4000, 379} and NumberExpand[14379, 10, 7] ends in two zeros. With e
	   the number of digits from a term on, "numberExpandFrom"[t, b, n][e] gives t + 1 terms, Mod[n, b^e] - Mod[n, b^(e - 1)]
	   while more follow and Mod[n, b^e] last, the subtraction of natural numbers stopping e at 0 past the last digit; each
	   Wolfram's at every base of at least 2 and every length of at least 1 *)
	TypeTheoryDefinition["numberExpandFrom", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> {NonNegativeIntegers}],
			Function[{Typed[e, NonNegativeIntegers]}, {Mod[n, b^e]}],
			Function[{Typed[j, NonNegativeIntegers], Typed[next, NonNegativeIntegers -> {NonNegativeIntegers}]}, Function[{Typed[e, NonNegativeIntegers]},
				Prepend[Subtract[Mod[n, b^e], Mod[n, b^Subtract[e, 1]]]][next[Subtract[e, 1]]]
			]],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["numberExpandPadded", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]},
			"numberExpandFrom"[Subtract[length, 1], b, n, If[n == 0, 1, IntegerLength[n, b]]]
		],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["numberExpandInBase", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "numberExpandPadded"[n, b, If[n == 0, 1, IntegerLength[n, b]]]],
		NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition[NumberExpand, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "numberExpandInBase"[n, 10]],
		NonNegativeIntegers -> {NonNegativeIntegers}
	]],

	(* The sum of the coefficients times the units, NumberCompose[{c1, ..., ck}, {u1, ..., um}], c1 u1 + ... + ck uk, where
	   fewer coefficients stand for the last units, as if zeros came first: with both lists read backwards,
	   "naturalNumberComposeReversed"[coefficients][units] adds each coefficient times its unit; Wolfram's at every list of
	   coefficients no longer than the units *)
	TypeTheoryDefinition["naturalNumberComposeReversed", Typed[
		Function[{Typed[coefficients, {NonNegativeIntegers}]}, InductiveRecursor[List][
			Function[{Typed[l, {NonNegativeIntegers}]}, {NonNegativeIntegers} -> NonNegativeIntegers],
			Function[{Typed[units, {NonNegativeIntegers}]}, 0],
			Function[{Typed[c, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[next, {NonNegativeIntegers} -> NonNegativeIntegers]},
				Function[{Typed[units, {NonNegativeIntegers}]}, InductiveRecursor[List][
					Function[{Typed[l, {NonNegativeIntegers}]}, NonNegativeIntegers],
					0,
					Function[{Typed[u, NonNegativeIntegers], Typed[others, {NonNegativeIntegers}], Typed[unused, NonNegativeIntegers]}, c u + next[others]],
					units
				]]
			],
			coefficients
		]],
		{NonNegativeIntegers} -> {NonNegativeIntegers} -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[NumberCompose, Typed[
		Function[{Typed[coefficients, {NonNegativeIntegers}], Typed[units, {NonNegativeIntegers}]},
			"naturalNumberComposeReversed"[Reverse[coefficients], Reverse[units]]
		],
		{NonNegativeIntegers} -> {NonNegativeIntegers} -> NonNegativeIntegers
	]],

	(* The falling factorial, FactorialPower[n, k] = n (n - 1) ... (n - k + 1) of natural numbers, 0 where k > n, one of
	   its factors being 0, and 1 at k = 0; the hyperfactorial, Hyperfactorial[n] = 1^1 2^2 ... n^n, 1 at 0; each
	   Wolfram's at every natural number *)
	TypeTheoryDefinition[FactorialPower, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			1,
			Function[{Typed[j, NonNegativeIntegers], Typed[product, NonNegativeIntegers]}, product Subtract[n, j]],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[Hyperfactorial, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			1,
			Function[{Typed[j, NonNegativeIntegers], Typed[product, NonNegativeIntegers]}, (j + 1)^(j + 1) product],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The multinomial coefficient, Multinomial[n1, ..., nk] = (n1 + ... + nk)! / (n1! ... nk!) of a sequence of natural
	   numbers, the product over the counts n of Binomial[n + t, n], t the total of the counts after n, by recursion on
	   their list; Wolfram's at every sequence of natural numbers. Multinomial[] with no argument reads as the function,
	   as every name given no argument does, where Wolfram's is 1, its value at the empty sequence *)
	TypeTheoryDefinition["naturalMultinomialOfList", Typed[
		Function[{Typed[counts, {NonNegativeIntegers}]}, InductiveRecursor[List][
			Function[{Typed[l, {NonNegativeIntegers}]}, NonNegativeIntegers],
			1,
			Function[{Typed[n, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[product, NonNegativeIntegers]},
				Binomial[n + "naturalListTotal"[rest], n] product
			],
			counts
		]],
		{NonNegativeIntegers} -> NonNegativeIntegers
	]],
	TypeTheoryDefinition[Multinomial, Typed[
		Function[{Typed[counts, NonNegativeIntegers...]}, "naturalMultinomialOfList"["listOfSequence"[counts]]],
		NonNegativeIntegers... -> NonNegativeIntegers
	]],

	(* A perfect number is a positive n whose divisors add up to 2 n, decided by the decisions of the order and the
	   equation; Wolfram's PerfectNumberQ at every natural number, false at 0. The number of the abelian groups of order n,
	   FiniteAbelianGroupCount[n], the product over the primes p of the partitions of the exponent of p in n, by recursion
	   on the candidates d + 1 <= n, the primes that do not divide n giving PartitionsP[0] = 1; 0 at 0, Wolfram's at every
	   natural number *)
	TypeTheoryDefinition[PerfectNumberQ, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, 1 <= n && DivisorSigma[1, n] == 2 n],
		NonNegativeIntegers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["perfectNumberDecidable", Typed[
		Function[{Typed[n, NonNegativeIntegers]}, Construct[
			"andDecidable",
			1 <= n,
			DivisorSigma[1, n] == 2 n,
			"lessEqualDecidable"[1, n],
			"naturalNumberEqualityDecidable"[DivisorSigma[1, n], 2 n]
		]],
		ForAll[{Typed[n, NonNegativeIntegers]}, Decidable[PerfectNumberQ[n]]]
	], "Instance" -> True],
	TypeTheoryDefinition[FiniteAbelianGroupCount, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, If[n == 0, 0, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			1,
			Function[{Typed[d, NonNegativeIntegers], Typed[product, NonNegativeIntegers]},
				If[PrimeQ[d + 1], PartitionsP[IntegerExponent[n, d + 1]] product, product]
			],
			n
		]]],
		NonNegativeIntegers -> NonNegativeIntegers
	]],

	(* The harmonic numbers, HarmonicNumber[n], the sum of 1/k for k from 1 to n, and of order r, "harmonicNumberOfOrder"[n,
	   r], of 1/k^r, rationals; Wolfram's at every natural n and r, 0 at n = 0 *)
	TypeTheoryDefinition[HarmonicNumber, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Rationals],
			Typed[0, Rationals],
			Function[{Typed[k, NonNegativeIntegers], Typed[sum, Rationals]}, sum + Typed[1 / (k + 1), Rationals]],
			n
		]],
		NonNegativeIntegers -> Rationals
	]],
	TypeTheoryDefinition["harmonicNumberOfOrder", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Rationals],
			Typed[0, Rationals],
			Function[{Typed[k, NonNegativeIntegers], Typed[sum, Rationals]}, sum + Typed[1 / (k + 1)^r, Rationals]],
			n
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> Rationals
	]],

	(* The Bernoulli numbers with Wolfram's B_1 = -1/2, by the closed form with no B_k in it, so that no value is computed
	   twice: "bernoulliInner"[n, k], the integer sum of (-1)^j Binomial[k, j] j^n over j <= k, 0^0 being 1; BernoulliB[n],
	   the sum of "bernoulliInner"[n, k]/(k + 1) over k <= n; and the Bernoulli polynomials, "bernoulliPolynomial"[n, x],
	   the sum of Binomial[n, k] B_k x^(n - k) over k <= n; Wolfram's at every natural n and rational x *)
	TypeTheoryDefinition["bernoulliInner", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Integers],
			"integerOfNatural"[0^n],
			Function[{Typed[j, NonNegativeIntegers], Typed[sum, Integers]}, With[{term = "integerOfNatural"[Binomial[k, j + 1] (j + 1)^n]},
				If[Mod[j, 2] == 0, sum - term, sum + term]
			]],
			k
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition[BernoulliB, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Rationals],
			Typed["bernoulliInner"[n, 0], Rationals],
			Function[{Typed[k, NonNegativeIntegers], Typed[sum, Rationals]}, sum + Typed["bernoulliInner"[n, k + 1], Rationals] / Typed[k + 2, Rationals]],
			n
		]],
		NonNegativeIntegers -> Rationals
	]],
	TypeTheoryDefinition["bernoulliPolynomial", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[x, Rationals]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Rationals],
			x^n,
			Function[{Typed[k, NonNegativeIntegers], Typed[sum, Rationals]},
				sum + Typed[Binomial[n, k + 1], Rationals] BernoulliB[k + 1] x^Subtract[n, k + 1]
			],
			n
		]],
		NonNegativeIntegers -> Rationals -> Rationals
	]],

	(* The rational of a continued fraction, FromContinuedFraction[{a0, ..., ak}], p/q of the pair (p, q) that the terms
	   give from the last, "continuedFractionPair", (1, 0) at none and (a p + q, p) of a term a in front of (p, q): the
	   projective reading of a0 + 1/(a1 + 1/(... + 1/ak)), equal to Wolfram's wherever Wolfram's is a rational, and 0
	   where it is Infinity or ComplexInfinity, of q = 0, the inverse of 0 being 0 *)
	TypeTheoryDefinition["continuedFractionPair", Typed[
		Function[{Typed[terms, {Integers}]}, InductiveRecursor[List][
			Function[{Typed[l, {Integers}]}, CartesianProductType[Integers, Integers]],
			"pair"[1, 0],
			Function[{Typed[a, Integers], Typed[rest, {Integers}], Typed[pair, CartesianProductType[Integers, Integers]]}, "pair"[a pair[[1]] + pair[[2]], pair[[1]]]],
			terms
		]],
		{Integers} -> CartesianProductType[Integers, Integers]
	]],
	TypeTheoryDefinition[FromContinuedFraction, Typed[
		Function[{Typed[terms, {Integers}]}, With[{pair = "continuedFractionPair"[terms]}, Typed[pair[[1]], Rationals] / Typed[pair[[2]], Rationals]]],
		{Integers} -> Rationals
	]],

	(* The Farey sequence of order n, FareySequence[n], the fractions a/b in [0, 1] with b <= n in lowest terms in
	   increasing order: "fareyFrom"[t, a, b, c, d], from a/b with c/d after it, a/b in front of the rest, and the rest {}
	   at 1, a = b, and else from c/d with (k c - a)/(k d - b) after it, k = Quotient[n + b, d], as Haros found; a step
	   per fraction, so t = n^2 + 1 steps from 0/1 and 1/n are enough; and its k-th, "fareyElement"[n, k], from 1, by
	   recursion on the list; Wolfram's at every positive n and every k from 1 to its length *)
	TypeTheoryDefinition["fareyFrom", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[t, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {Rationals}],
			Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Typed[{}, {Rationals}]],
			Function[{Typed[j, NonNegativeIntegers], Typed[next, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {Rationals}]},
				Function[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]},
					Prepend[Typed[a / b, Rationals]][If[a == b, Typed[{}, {Rationals}], With[{k = Quotient[n + b, d]}, next[c, d, Subtract[k c, a], Subtract[k d, b]]]]]
				]
			],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> {Rationals}
	]],
	TypeTheoryDefinition[FareySequence, Typed[
		Function[{Typed[n, NonNegativeIntegers]}, "fareyFrom"[n, n^2 + 1, 0, 1, 1, n]],
		NonNegativeIntegers -> {Rationals}
	]],
	TypeTheoryDefinition["fareyElement", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]}, NonNegativeIntegers -> Rationals],
			Function[{Typed[place, NonNegativeIntegers]}, Typed[0, Rationals]],
			Function[{Typed[fraction, Rationals], Typed[rest, {Rationals}], Typed[continue, NonNegativeIntegers -> Rationals]},
				Function[{Typed[place, NonNegativeIntegers]}, If[place == k, fraction, continue[place + 1]]]
			],
			FareySequence[n]
		][1]],
		NonNegativeIntegers -> NonNegativeIntegers -> Rationals
	]],

	(* The greedy decomposition of n by units u1 > ... > uk, NumberDecompose[n, {u1, ..., uk}]: the quotient by each unit
	   of what the units before leave, and by the last the rational of the rest, as Wolfram's, of a natural n, and
	   "integerNumberDecompose" of an integer, the decomposition of its absolute value with each coefficient negated
	   where it is negative; Wolfram's at every list of decreasing positive units *)
	TypeTheoryDefinition[NumberDecompose, Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[units, {NonNegativeIntegers}]}, InductiveRecursor[List][
			Function[{Typed[l, {NonNegativeIntegers}]}, NonNegativeIntegers -> {Rationals}],
			Function[{Typed[rest, NonNegativeIntegers]}, Typed[{}, {Rationals}]],
			Function[{Typed[unit, NonNegativeIntegers], Typed[others, {NonNegativeIntegers}], Typed[continue, NonNegativeIntegers -> {Rationals}]},
				Function[{Typed[rest, NonNegativeIntegers]}, If[Length[others] == 0,
					{Typed[rest / unit, Rationals]},
					Prepend[Typed[Quotient[rest, unit], Rationals]][continue[Mod[rest, unit]]]
				]]
			],
			units
		][n]],
		NonNegativeIntegers -> {NonNegativeIntegers} -> {Rationals}
	]],
	TypeTheoryDefinition["integerNumberDecompose", Typed[
		Function[{Typed[x, Integers], Typed[units, {NonNegativeIntegers}]}, If[0 <= x,
			NumberDecompose["integerAbsoluteNatural"[x], units],
			Map[Function[{Typed[coefficient, Rationals]}, -coefficient], NumberDecompose["integerAbsoluteNatural"[x], units]]
		]],
		Integers -> {NonNegativeIntegers} -> {Rationals}
	]],

	(* Rounding a rational. Floor of the class of (a, b), the rational a/(b + 1), is the integers' Quotient[a, b + 1],
	   lifted from pairs: a quotient keeps its value where the dividend and the divisor are multiplied by a positive
	   number, among the natural numbers by the uniqueness of the quotient, of t (j + 1) by (s + 1) (j + 1) and of
	   t (j + 1) + j for a negative dividend, and so among the integers by their cases; related pairs, a (d + 1) ==
	   c (b + 1), then give Quotient[a (d + 1), (b + 1) (d + 1)] and Quotient[c (b + 1), (d + 1) (b + 1)], the same.
	   Ceiling[x] is -Floor[-x], IntegerPart[x] rounds toward 0, FractionalPart[x] is x - IntegerPart[x], and Round[x]
	   is the nearest integer, a half to the even one; each Wolfram's at every rational *)
	numberTheoryTheorem["quotientCancellation",
		ForAll[{Typed[t, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[j, NonNegativeIntegers]}, Quotient[t (j + 1), (s + 1) (j + 1)] == Quotient[t, s + 1]],
		{
			"Introduce"[t, s, j],
			"Have"[positive, 1 <= s + 1], "LinearArithmetic",
			"Have"[identity, t == (s + 1) Quotient[t, s + 1] + Mod[t, s + 1]], "Exact"["divisionIdentity"[t, s + 1]],
			"Have"[bound, Mod[t, s + 1] < s + 1], "Exact"["remainderLess"[t, s + 1, positive]],
			"Have"[below, Mod[t, s + 1] + 1 <= s + 1], "LinearArithmetic",
			"Have"[nonnegative, 0 <= j], "LinearArithmetic",
			"Have"[hr, Mod[t, s + 1] (j + 1) < (s + 1) (j + 1)], "NonlinearArithmetic",
			"Have"[hn, t (j + 1) == (s + 1) (j + 1) Quotient[t, s + 1] + Mod[t, s + 1] (j + 1)], "NonlinearArithmetic",
			"Exact"["quotientUnique"[t (j + 1), (s + 1) (j + 1), Quotient[t, s + 1], Mod[t, s + 1] (j + 1), hr, hn]]
		}
	],
	numberTheoryTheorem["quotientCancellationShifted",
		ForAll[{Typed[t, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[j, NonNegativeIntegers]}, Quotient[t (j + 1) + j, (s + 1) (j + 1)] == Quotient[t, s + 1]],
		{
			"Introduce"[t, s, j],
			"Have"[positive, 1 <= s + 1], "LinearArithmetic",
			"Have"[identity, t == (s + 1) Quotient[t, s + 1] + Mod[t, s + 1]], "Exact"["divisionIdentity"[t, s + 1]],
			"Have"[bound, Mod[t, s + 1] < s + 1], "Exact"["remainderLess"[t, s + 1, positive]],
			"Have"[below, Mod[t, s + 1] + 1 <= s + 1], "LinearArithmetic",
			"Have"[nonnegative, 0 <= j], "LinearArithmetic",
			"Have"[hr, Mod[t, s + 1] (j + 1) + j < (s + 1) (j + 1)], "NonlinearArithmetic",
			"Have"[hn, t (j + 1) + j == (s + 1) (j + 1) Quotient[t, s + 1] + (Mod[t, s + 1] (j + 1) + j)], "NonlinearArithmetic",
			"Exact"["quotientUnique"[t (j + 1) + j, (s + 1) (j + 1), Quotient[t, s + 1], Mod[t, s + 1] (j + 1) + j, hr, hn]]
		}
	],
	numberTheoryTheorem["integerQuotientCancellation",
		ForAll[{Typed[x, Integers], Typed[s, NonNegativeIntegers], Typed[j, NonNegativeIntegers]},
			"integerQuotient"[x "integerOfNatural"[j + 1], "integerOfNatural"[(s + 1) (j + 1)]] == "integerQuotient"[x, "integerOfNatural"[s + 1]]
		],
		{
			"Introduce"[x, s, j],
			"Have"[divisor, (s + 1) (j + 1) == (s j + s + j) + 1], "NonlinearArithmetic",
			"Rewrite"[divisor],
			"Cases"["integerCases"[x]],
			"Introduce"[w], "Cases"[w], "Introduce"[t, e], "Rewrite"[e],
			"Rewrite"["integerOfNaturalMultiplication"[t, j + 1], "RightToLeft"],
			"Rewrite"["integerQuotientOfNatural"[t (j + 1), s j + s + j]],
			"Rewrite"["integerQuotientOfNatural"[t, s]],
			"Rewrite"[divisor, "RightToLeft"],
			"Rewrite"["quotientCancellation"[t, s, j]],
			"Introduce"[w], "Cases"[w], "Introduce"[t, e], "Rewrite"[e],
			"Have"[naturalProduct, (t + 1) (j + 1) == (t (j + 1) + j) + 1], "NonlinearArithmetic",
			"Have"[product, "integerNegation"["integerOfNatural"[t + 1]] "integerOfNatural"[j + 1] == "integerNegation"["integerOfNatural"[(t + 1) (j + 1)]]],
			"Rewrite"["integerOfNaturalMultiplication"[t + 1, j + 1]], "Ring",
			"Rewrite"[product], "Rewrite"[naturalProduct],
			"Rewrite"["integerQuotientOfNegative"[t (j + 1) + j, s j + s + j]],
			"Rewrite"["integerQuotientOfNegative"[t, s]],
			"Rewrite"[divisor, "RightToLeft"],
			"Rewrite"["quotientCancellationShifted"[t, s, j]]
		}
	],
	numberTheoryTheorem["rationalFloorRespects",
		ForAll[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]], Typed[q, CartesianProductType[Integers, NonNegativeIntegers]]},
			Implies["rationalRelation"[p, q], "integerQuotient"[p[[1]], "integerOfNatural"[p[[2]] + 1]] == "integerQuotient"[q[[1]], "integerOfNatural"[q[[2]] + 1]]]
		],
		{
			"Introduce"[p, q, e],
			"Have"[cross, p[[1]] "integerOfNatural"[q[[2]] + 1] == q[[1]] "integerOfNatural"[p[[2]] + 1]], "Exact"[e],
			"Have"[commute, (q[[2]] + 1) (p[[2]] + 1) == (p[[2]] + 1) (q[[2]] + 1)], "NonlinearArithmetic",
			"Rewrite"["integerQuotientCancellation"[p[[1]], p[[2]], q[[2]]], "RightToLeft"],
			"Rewrite"["integerQuotientCancellation"[q[[1]], q[[2]], p[[2]]], "RightToLeft"],
			"Rewrite"[cross],
			"Rewrite"[commute]
		}
	],
	TypeTheoryDefinition[Floor, Typed[
		Function[{Typed[x, Rationals]}, QuotientLift[
			Function[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]]}, "integerQuotient"[p[[1]], "integerOfNatural"[p[[2]] + 1]]],
			"rationalFloorRespects",
			x
		]],
		Rationals -> Integers
	]],
	TypeTheoryDefinition[Ceiling, Typed[Function[{Typed[x, Rationals]}, -Floor[-x]], Rationals -> Integers]],
	TypeTheoryDefinition[IntegerPart, Typed[Function[{Typed[x, Rationals]}, If[x < Typed[0, Rationals], Ceiling[x], Floor[x]]], Rationals -> Integers]],
	TypeTheoryDefinition[FractionalPart, Typed[Function[{Typed[x, Rationals]}, x - Typed[IntegerPart[x], Rationals]], Rationals -> Rationals]],
	TypeTheoryDefinition[Round, Typed[
		Function[{Typed[x, Rationals]}, With[{below = Floor[x]}, With[{excess = x - Typed[below, Rationals]},
			If[excess < Typed[1/2, Rationals], below, If[Typed[1/2, Rationals] < excess, below + 1, If[Mod[below, 2] == 0, below, below + 1]]]
		]]],
		Rationals -> Integers
	]],

	(* The absolute value and the sign, each Wolfram's at every natural number, integer and rational. Abs of a natural
	   number is itself, and of an integer or a rational the number or its negation, of the same type, as Wolfram's
	   Abs[-3] - 5 is -2; Sign is 0 at 0, 1 above it and -1 below it, an integer for a rational, as Wolfram's
	   Sign[-1/2] is -1 *)
	TypeTheoryDefinition[Abs, Typed[Function[{Typed[n, NonNegativeIntegers]}, n], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerAbs", Typed[Function[{Typed[x, Integers]}, If[x < "integerOfNatural"[0], -x, x]], Integers -> Integers]],
	TypeTheoryDefinition["rationalAbs", Typed[Function[{Typed[x, Rationals]}, If[x < Typed[0, Rationals], -x, x]], Rationals -> Rationals]],
	TypeTheoryDefinition[Sign, Typed[Function[{Typed[n, NonNegativeIntegers]}, If[n == 0, 0, 1]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerSign", Typed[
		Function[{Typed[x, Integers]},
			If[x < "integerOfNatural"[0], -"integerOfNatural"[1], If[x == "integerOfNatural"[0], "integerOfNatural"[0], "integerOfNatural"[1]]]
		],
		Integers -> Integers
	]],
	TypeTheoryDefinition["rationalSign", Typed[
		Function[{Typed[x, Rationals]},
			If[x < Typed[0, Rationals], -"integerOfNatural"[1], If[x == Typed[0, Rationals], "integerOfNatural"[0], "integerOfNatural"[1]]]
		],
		Rationals -> Integers
	]],

	(* The numerator and the denominator of a rational in lowest terms, lifted from the pair (a, b) of the rational
	   a/(b + 1): a and b + 1 over g, their greatest common divisor, at least 1 since b + 1 is not 0. Euclid's algorithm
	   keeps its steps where both numbers are multiplied by a positive number, since the quotient does and the remainder
	   is multiplied too, so GCD[a k, b k] is GCD[a, b] k by induction on its fuel; and |x k| is |x| k. Related pairs,
	   a (d + 1) == c (b + 1), then have GCD[|a|, b + 1] (d + 1) == GCD[|c|, d + 1] (b + 1), and the quotients by their
	   greatest common divisors agree, as Floor's do, by multiplying dividend and divisor by d + 1 and by b + 1. Each is
	   Wolfram's at every rational, Denominator a positive natural number *)
	numberTheoryTheorem["remainderCancellation",
		ForAll[{Typed[t, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[j, NonNegativeIntegers]}, Mod[t (j + 1), (s + 1) (j + 1)] == Mod[t, s + 1] (j + 1)],
		{
			"Introduce"[t, s, j],
			"Have"[positive, 1 <= s + 1], "LinearArithmetic",
			"Have"[identity, t == (s + 1) Quotient[t, s + 1] + Mod[t, s + 1]], "Exact"["divisionIdentity"[t, s + 1]],
			"Have"[bound, Mod[t, s + 1] < s + 1], "Exact"["remainderLess"[t, s + 1, positive]],
			"Have"[below, Mod[t, s + 1] + 1 <= s + 1], "LinearArithmetic",
			"Have"[nonnegative, 0 <= j], "LinearArithmetic",
			"Have"[hr, Mod[t, s + 1] (j + 1) < (s + 1) (j + 1)], "NonlinearArithmetic",
			"Have"[hn, t (j + 1) == (s + 1) (j + 1) Quotient[t, s + 1] + Mod[t, s + 1] (j + 1)], "NonlinearArithmetic",
			"Exact"["remainderUnique"[t (j + 1), (s + 1) (j + 1), Quotient[t, s + 1], Mod[t, s + 1] (j + 1), hr, hn]]
		}
	],
	numberTheoryTheorem["gcdFuelHomogeneity",
		ForAll[{Typed[k, NonNegativeIntegers]}, ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[j, NonNegativeIntegers]},
			Implies[b < k, GCD[a (j + 1), b (j + 1)] == GCD[a, b] (j + 1)]
		]],
		{
			"Introduce"[k], "Induction"[k],
			"Introduce"[a, b, j, h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[i, ih, a, b, j], "Cases"[b],
			"Introduce"[h],
			"Change"[GCD[a (j + 1), 0 (j + 1)] == GCD[a, 0] (j + 1)],
			"Have"[zero, 0 (j + 1) == 0], "LinearArithmetic",
			"Rewrite"[zero],
			"Rewrite"["gcdZero"[a (j + 1)]],
			"Rewrite"["gcdZero"[a]],
			"Introduce"[c, h],
			"Change"[GCD[a (j + 1), (c + 1) (j + 1)] == GCD[a, c + 1] (j + 1)],
			"Have"[nonnegative, 0 <= j], "LinearArithmetic",
			"Have"[positive, 1 <= (c + 1) (j + 1)], "NonlinearArithmetic",
			"Have"[positiveDivisor, 1 <= c + 1], "LinearArithmetic",
			"Rewrite"["gcdStep"[a (j + 1), (c + 1) (j + 1), positive]],
			"Rewrite"["remainderCancellation"[a, c, j]],
			"Have"[r, Mod[a, c + 1] < c + 1], "Exact"["remainderLess"[a, c + 1, positiveDivisor]],
			"Have"[ri, Mod[a, c + 1] < i], "LinearArithmetic",
			"Rewrite"[ih[c + 1, Mod[a, c + 1], j, ri]],
			"Rewrite"["gcdStep"[a, c + 1, positiveDivisor]]
		}
	],
	numberTheoryTheorem["gcdHomogeneity",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[j, NonNegativeIntegers]}, GCD[a (j + 1), b (j + 1)] == GCD[a, b] (j + 1)],
		{"Introduce"[a, b, j], "Have"[h, b < b + 1], "LinearArithmetic", "Exact"["gcdFuelHomogeneity"[b + 1, a, b, j, h]]}
	],
	numberTheoryTheorem["gcdPositive",
		ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, 1 <= GCD[a, b + 1]],
		{
			"Introduce"[a, b],
			"Have"[d, Divisible[b + 1, GCD[a, b + 1]]], "Exact"["gcdDividesSecond"[a, b + 1]],
			"Have"[general, ForAll[{Typed[g, NonNegativeIntegers]}, Implies[Divisible[b + 1, g], 1 <= g]]],
			"Introduce"[g], "Cases"[g],
			"Introduce"[hz],
			"Have"[m, Mod[b + 1, 0] == 0], "Exact"[hz],
			"Rewrite"["remainderZero"[b + 1], "At" -> m],
			"Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[c, hc], "Change"[1 <= c + 1], "LinearArithmetic",
			"Exact"[general[GCD[a, b + 1], d]]
		}
	],
	numberTheoryTheorem["integerAbsoluteOfNatural",
		ForAll[{Typed[t, NonNegativeIntegers]}, "integerAbsoluteNatural"["integerOfNatural"[t]] == t],
		{"Introduce"[t], "Change"[t + Subtract[0, t] == t], "Rewrite"["subtractionZeroLeft"[t]], "LinearArithmetic"}
	],
	numberTheoryTheorem["integerAbsoluteOfNegative",
		ForAll[{Typed[t, NonNegativeIntegers]}, "integerAbsoluteNatural"["integerNegation"["integerOfNatural"[t + 1]]] == t + 1],
		{"Introduce"[t], "Change"[Subtract[0, t + 1] + (t + 1) == t + 1], "Rewrite"["subtractionZeroLeft"[t + 1]], "LinearArithmetic"}
	],
	numberTheoryTheorem["integerAbsoluteScaled",
		ForAll[{Typed[x, Integers], Typed[j, NonNegativeIntegers]}, "integerAbsoluteNatural"[x "integerOfNatural"[j + 1]] == "integerAbsoluteNatural"[x] (j + 1)],
		{
			"Introduce"[x, j],
			"Cases"["integerCases"[x]],
			"Introduce"[w], "Cases"[w], "Introduce"[t, e], "Rewrite"[e],
			"Rewrite"["integerOfNaturalMultiplication"[t, j + 1], "RightToLeft"],
			"Rewrite"["integerAbsoluteOfNatural"[t (j + 1)]],
			"Rewrite"["integerAbsoluteOfNatural"[t]],
			"Introduce"[w], "Cases"[w], "Introduce"[t, e], "Rewrite"[e],
			"Have"[naturalProduct, (t + 1) (j + 1) == (t (j + 1) + j) + 1], "NonlinearArithmetic",
			"Have"[product, "integerNegation"["integerOfNatural"[t + 1]] "integerOfNatural"[j + 1] == "integerNegation"["integerOfNatural"[(t + 1) (j + 1)]]],
			"Rewrite"["integerOfNaturalMultiplication"[t + 1, j + 1]], "Ring",
			"Rewrite"[product], "Rewrite"[naturalProduct],
			"Rewrite"["integerAbsoluteOfNegative"[t (j + 1) + j]],
			"Rewrite"["integerAbsoluteOfNegative"[t]],
			"NonlinearArithmetic"
		}
	],
	numberTheoryTheorem["quotientCancellationPositive",
		ForAll[{Typed[t, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[j, NonNegativeIntegers]}, Implies[1 <= m, Quotient[t (j + 1), m (j + 1)] == Quotient[t, m]]],
		{
			"Introduce"[t, m, j, positive],
			"Have"[identity, t == m Quotient[t, m] + Mod[t, m]], "Exact"["divisionIdentity"[t, m]],
			"Have"[bound, Mod[t, m] < m], "Exact"["remainderLess"[t, m, positive]],
			"Have"[below, Mod[t, m] + 1 <= m], "LinearArithmetic",
			"Have"[nonnegative, 0 <= j], "LinearArithmetic",
			"Have"[hr, Mod[t, m] (j + 1) < m (j + 1)], "NonlinearArithmetic",
			"Have"[hn, t (j + 1) == m (j + 1) Quotient[t, m] + Mod[t, m] (j + 1)], "NonlinearArithmetic",
			"Exact"["quotientUnique"[t (j + 1), m (j + 1), Quotient[t, m], Mod[t, m] (j + 1), hr, hn]]
		}
	],
	numberTheoryTheorem["integerQuotientCancellationPositive",
		ForAll[{Typed[x, Integers], Typed[m, NonNegativeIntegers], Typed[j, NonNegativeIntegers]},
			Implies[1 <= m, "integerQuotient"[x "integerOfNatural"[j + 1], "integerOfNatural"[m (j + 1)]] == "integerQuotient"[x, "integerOfNatural"[m]]]
		],
		{
			"Introduce"[x, m], "Cases"[m],
			"Introduce"[j, h], "Have"[f, Typed[False, TypeUniverse[0]]], "LinearArithmetic", "Exact"["falseElimination"[f]],
			"Introduce"[s, j, h],
			"Change"["integerQuotient"[x "integerOfNatural"[j + 1], "integerOfNatural"[(s + 1) (j + 1)]] == "integerQuotient"[x, "integerOfNatural"[s + 1]]],
			"Exact"["integerQuotientCancellation"[x, s, j]]
		}
	],
	numberTheoryTheorem["rationalGcdRespects",
		ForAll[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]], Typed[q, CartesianProductType[Integers, NonNegativeIntegers]]},
			Implies["rationalRelation"[p, q],
				GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1] (q[[2]] + 1) == GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1] (p[[2]] + 1)
			]
		],
		{
			"Introduce"[p, q, e],
			"Have"[cross, p[[1]] "integerOfNatural"[q[[2]] + 1] == q[[1]] "integerOfNatural"[p[[2]] + 1]], "Exact"[e],
			"Have"[absolute, "integerAbsoluteNatural"[p[[1]]] (q[[2]] + 1) == "integerAbsoluteNatural"[q[[1]]] (p[[2]] + 1)],
			"Rewrite"["integerAbsoluteScaled"[p[[1]], q[[2]]], "RightToLeft"],
			"Rewrite"["integerAbsoluteScaled"[q[[1]], p[[2]]], "RightToLeft"],
			"Rewrite"[cross],
			"Have"[commute, (q[[2]] + 1) (p[[2]] + 1) == (p[[2]] + 1) (q[[2]] + 1)], "NonlinearArithmetic",
			"Rewrite"["gcdHomogeneity"["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1, q[[2]]], "RightToLeft"],
			"Rewrite"["gcdHomogeneity"["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1, p[[2]]], "RightToLeft"],
			"Rewrite"[absolute],
			"Rewrite"[commute]
		}
	],
	numberTheoryTheorem["rationalDenominatorRespects",
		ForAll[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]], Typed[q, CartesianProductType[Integers, NonNegativeIntegers]]},
			Implies["rationalRelation"[p, q],
				Quotient[p[[2]] + 1, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]] == Quotient[q[[2]] + 1, GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1]]
			]
		],
		{
			"Introduce"[p, q, e],
			"Have"[gp, 1 <= GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]], "Exact"["gcdPositive"["integerAbsoluteNatural"[p[[1]]], p[[2]]]],
			"Have"[gq, 1 <= GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1]], "Exact"["gcdPositive"["integerAbsoluteNatural"[q[[1]]], q[[2]]]],
			"Have"[g, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1] (q[[2]] + 1) == GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1] (p[[2]] + 1)],
			"Exact"["rationalGcdRespects"[p, q, e]],
			"Have"[commute, (q[[2]] + 1) (p[[2]] + 1) == (p[[2]] + 1) (q[[2]] + 1)], "NonlinearArithmetic",
			"Rewrite"["quotientCancellationPositive"[p[[2]] + 1, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1], q[[2]], gp], "RightToLeft"],
			"Rewrite"["quotientCancellationPositive"[q[[2]] + 1, GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1], p[[2]], gq], "RightToLeft"],
			"Rewrite"[g],
			"Rewrite"[commute]
		}
	],
	numberTheoryTheorem["rationalNumeratorRespects",
		ForAll[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]], Typed[q, CartesianProductType[Integers, NonNegativeIntegers]]},
			Implies["rationalRelation"[p, q],
				"integerQuotient"[p[[1]], "integerOfNatural"[GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]]] ==
					"integerQuotient"[q[[1]], "integerOfNatural"[GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1]]]
			]
		],
		{
			"Introduce"[p, q, e],
			"Have"[cross, p[[1]] "integerOfNatural"[q[[2]] + 1] == q[[1]] "integerOfNatural"[p[[2]] + 1]], "Exact"[e],
			"Have"[gp, 1 <= GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]], "Exact"["gcdPositive"["integerAbsoluteNatural"[p[[1]]], p[[2]]]],
			"Have"[gq, 1 <= GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1]], "Exact"["gcdPositive"["integerAbsoluteNatural"[q[[1]]], q[[2]]]],
			"Have"[g, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1] (q[[2]] + 1) == GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1] (p[[2]] + 1)],
			"Exact"["rationalGcdRespects"[p, q, e]],
			"Rewrite"["integerQuotientCancellationPositive"[p[[1]], GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1], q[[2]], gp], "RightToLeft"],
			"Rewrite"["integerQuotientCancellationPositive"[q[[1]], GCD["integerAbsoluteNatural"[q[[1]]], q[[2]] + 1], p[[2]], gq], "RightToLeft"],
			"Rewrite"[cross],
			"Rewrite"[g]
		}
	],
	TypeTheoryDefinition[Numerator, Typed[
		Function[{Typed[x, Rationals]}, QuotientLift[
			Function[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]]}, "integerQuotient"[p[[1]], "integerOfNatural"[GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]]]],
			"rationalNumeratorRespects",
			x
		]],
		Rationals -> Integers
	]],
	TypeTheoryDefinition[Denominator, Typed[
		Function[{Typed[x, Rationals]}, QuotientLift[
			Function[{Typed[p, CartesianProductType[Integers, NonNegativeIntegers]]}, Quotient[p[[2]] + 1, GCD["integerAbsoluteNatural"[p[[1]]], p[[2]] + 1]]],
			"rationalDenominatorRespects",
			x
		]],
		Rationals -> NonNegativeIntegers
	]],
	(* the numerator and the denominator of a rational together, NumeratorDenominator[x], Wolfram's at every rational *)
	TypeTheoryDefinition[NumeratorDenominator, Typed[
		Function[{Typed[x, Rationals]}, {Numerator[x], "integerOfNatural"[Denominator[x]]}],
		Rationals -> {Integers}
	]],

	(* The continued fraction of a rational, by Euclid's algorithm on the rationals themselves: at most k terms of a
	   rational x >= 0, "continuedFractionTerms"[k, x], are Floor[x] and, where x is not an integer, at most k - 1 of
	   1/(x - Floor[x]); a fraction p/q has at most q terms, so ContinuedFraction[x] takes Denominator[x] + 1, all of
	   them, and ContinuedFraction[x, n] at most n, Wolfram's two forms. A negative rational has the terms of -x negated,
	   as Wolfram's ContinuedFraction[-7/3] is {-2, -3} *)
	TypeTheoryDefinition["continuedFractionTerms", Typed[
		Function[{Typed[count, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Rationals -> {Integers}],
			Function[{Typed[x, Rationals]}, Typed[{}, {Integers}]],
			Function[{Typed[k, NonNegativeIntegers], Typed[next, Rationals -> {Integers}]}, Function[{Typed[x, Rationals]},
				With[{term = Floor[x]}, With[{rest = x - Typed[term, Rationals]},
					Prepend[term][If[rest == Typed[0, Rationals], Typed[{}, {Integers}], next[Typed[1, Rationals] / rest]]]
				]]
			]],
			count
		]],
		NonNegativeIntegers -> Rationals -> {Integers}
	]],
	TypeTheoryDefinition["continuedFractionUpTo", Typed[
		Function[{Typed[x, Rationals], Typed[count, NonNegativeIntegers]}, If[x < Typed[0, Rationals],
			Map[Function[{Typed[term, Integers]}, -term], "continuedFractionTerms"[count, -x]],
			"continuedFractionTerms"[count, x]
		]],
		Rationals -> NonNegativeIntegers -> {Integers}
	]],
	TypeTheoryDefinition[ContinuedFraction, Typed[
		Function[{Typed[x, Rationals]}, "continuedFractionUpTo"[x, Denominator[x] + 1]],
		Rationals -> {Integers}
	]],

	(* The convergents of a continued fraction, by the recurrence p[k] = a[k] p[k - 1] + p[k - 2] of the numerators, and
	   the same of the denominators, from p[-1] = 1, p[-2] = 0, q[-1] = 0 and q[-2] = 1: "convergentsFrom"[terms][p1, p0,
	   q1, q0] gives p/q after each term. Convergents[{a1, ..., an}] of integer or rational terms, Convergents[x] of the
	   terms of ContinuedFraction[x] and Convergents[x, n] of its first n; each Wolfram's at every rational and every list
	   of terms whose denominators are not 0, where Wolfram's has ComplexInfinity and the quotient here is 0, as the
	   inverse of 0 is; Wolfram's Convergents[{}] is {Infinity}, and the list here is empty *)
	TypeTheoryDefinition["convergentsFrom", Typed[
		Function[{Typed[terms, {Rationals}]}, InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]}, Rationals -> Rationals -> Rationals -> Rationals -> {Rationals}],
			Function[{Typed[p1, Rationals], Typed[p0, Rationals], Typed[q1, Rationals], Typed[q0, Rationals]}, Typed[{}, {Rationals}]],
			Function[{Typed[a, Rationals], Typed[rest, {Rationals}], Typed[next, Rationals -> Rationals -> Rationals -> Rationals -> {Rationals}]},
				Function[{Typed[p1, Rationals], Typed[p0, Rationals], Typed[q1, Rationals], Typed[q0, Rationals]},
					With[{p = a p1 + p0, q = a q1 + q0}, Prepend[p / q][next[p, p1, q, q1]]]
				]
			],
			terms
		]],
		{Rationals} -> Rationals -> Rationals -> Rationals -> Rationals -> {Rationals}
	]],
	TypeTheoryDefinition["convergentsOfTerms", Typed[
		Function[{Typed[terms, {Rationals}]}, "convergentsFrom"[terms, Typed[1, Rationals], Typed[0, Rationals], Typed[0, Rationals], Typed[1, Rationals]]],
		{Rationals} -> {Rationals}
	]],
	TypeTheoryDefinition["convergentsOfIntegerTerms", Typed[
		Function[{Typed[terms, {Integers}]}, "convergentsOfTerms"[Map[Function[{Typed[term, Integers]}, Typed[term, Rationals]], terms]]],
		{Integers} -> {Rationals}
	]],
	TypeTheoryDefinition[Convergents, Typed[
		Function[{Typed[x, Rationals]}, "convergentsOfIntegerTerms"[ContinuedFraction[x]]],
		Rationals -> {Rationals}
	]],
	TypeTheoryDefinition["convergentsUpTo", Typed[
		Function[{Typed[x, Rationals], Typed[count, NonNegativeIntegers]}, "convergentsOfIntegerTerms"["continuedFractionUpTo"[x, count]]],
		Rationals -> NonNegativeIntegers -> {Rationals}
	]],

	(* FactorialPower[x, k, h] of a rational x, an integer k and a rational step h: x (x - h) ... (x - (k - 1) h) at k >= 0
	   and 1 / ((x + h) (x + 2 h) ... (x + |k| h)) at k < 0, as Wolfram's FactorialPower[5, -1] is 1/6, from
	   "rationalRisingProduct"[x, k, h, sign], the product of x + sign j h over the natural numbers j < k; FactorialPower[x,
	   k] at h = 1. Wolfram's where the product is not 0, and 0 there, the inverse of 0 being 0, where Wolfram's is
	   ComplexInfinity *)
	TypeTheoryDefinition["rationalRisingProduct", Typed[
		Function[{Typed[x, Rationals], Typed[k, NonNegativeIntegers], Typed[h, Rationals], Typed[sign, Rationals]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Rationals],
			Typed[1, Rationals],
			Function[{Typed[j, NonNegativeIntegers], Typed[product, Rationals]}, product (x + sign Typed["integerOfNatural"[j], Rationals] h)],
			k
		]],
		Rationals -> NonNegativeIntegers -> Rationals -> Rationals -> Rationals
	]],
	TypeTheoryDefinition["rationalFactorialPowerStep", Typed[
		Function[{Typed[x, Rationals], Typed[k, Integers], Typed[h, Rationals]}, If[0 <= k,
			"rationalRisingProduct"[x, "integerAbsoluteNatural"[k], h, -Typed[1, Rationals]],
			Typed[1, Rationals] / "rationalRisingProduct"[x + h, "integerAbsoluteNatural"[k], h, Typed[1, Rationals]]
		]],
		Rationals -> Integers -> Rationals -> Rationals
	]],
	TypeTheoryDefinition["rationalFactorialPower", Typed[
		Function[{Typed[x, Rationals], Typed[k, Integers]}, "rationalFactorialPowerStep"[x, k, Typed[1, Rationals]]],
		Rationals -> Integers -> Rationals
	]],

	(* NumberExpand of a rational, by place values: the term at the place value w is Floor[r / w] w of what the terms
	   before leave, r, and the last term the rest itself, "rationalExpandFrom"[t, b][r, w] giving t + 1 terms. The first
	   place is b^(e - 1), e the number of the digits of the integer part and at least 1, which is the length where none is
	   given, as Wolfram's NumberExpand[123/10] is {10, 23/10} and NumberExpand[1/3, 10, 3] is {0, 3/10, 1/30}; a negative
	   rational has the terms of its absolute value negated; each Wolfram's at every base of at least 2 and every length of
	   at least 1 *)
	TypeTheoryDefinition["rationalExpandFrom", Typed[
		Function[{Typed[t, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[s, NonNegativeIntegers]}, Rationals -> Rationals -> {Rationals}],
			Function[{Typed[r, Rationals], Typed[w, Rationals]}, {r}],
			Function[{Typed[j, NonNegativeIntegers], Typed[next, Rationals -> Rationals -> {Rationals}]}, Function[{Typed[r, Rationals], Typed[w, Rationals]},
				With[{term = Typed[Floor[r / w], Rationals] w}, Prepend[term][next[r - term, w / Typed["integerOfNatural"[b], Rationals]]]]
			]],
			t
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> Rationals -> Rationals -> {Rationals}
	]],
	TypeTheoryDefinition["rationalIntegerDigits", Typed[
		Function[{Typed[x, Rationals], Typed[b, NonNegativeIntegers]}, With[{n = "integerAbsoluteNatural"[Floor[x]]}, If[n == 0, 1, IntegerLength[n, b]]]],
		Rationals -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["rationalNumberExpandPadded", Typed[
		Function[{Typed[x, Rationals], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]},
			With[{magnitude = If[x < Typed[0, Rationals], -x, x]}, With[
				{terms = "rationalExpandFrom"[Subtract[length, 1], b, magnitude, Typed["integerOfNatural"[b^Subtract["rationalIntegerDigits"[magnitude, b], 1]], Rationals]]},
				If[x < Typed[0, Rationals], Map[Function[{Typed[term, Rationals]}, -term], terms], terms]
			]]
		],
		Rationals -> NonNegativeIntegers -> NonNegativeIntegers -> {Rationals}
	]],
	TypeTheoryDefinition["rationalNumberExpandInBase", Typed[
		Function[{Typed[x, Rationals], Typed[b, NonNegativeIntegers]},
			"rationalNumberExpandPadded"[x, b, "rationalIntegerDigits"[If[x < Typed[0, Rationals], -x, x], b]]
		],
		Rationals -> NonNegativeIntegers -> {Rationals}
	]],
	TypeTheoryDefinition["rationalNumberExpand", Typed[
		Function[{Typed[x, Rationals]}, "rationalNumberExpandInBase"[x, 10]],
		Rationals -> {Rationals}
	]],

	(* The greedy decomposition of a rational by rational units, "rationalNumberDecompose"[x, {u1, ..., uk}]: Floor of
	   what the units before leave over each unit, and over the last the rest, as Wolfram's NumberDecompose of a
	   rational, NumberDecompose[22/7, {1, 1/10, 1/100}] being {3, 1, 30/7}; a negative rational has the decomposition of
	   its absolute value negated *)
	TypeTheoryDefinition["rationalNumberDecomposeOfNonNegative", Typed[
		Function[{Typed[x, Rationals], Typed[units, {Rationals}]}, InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]}, Rationals -> {Rationals}],
			Function[{Typed[rest, Rationals]}, Typed[{}, {Rationals}]],
			Function[{Typed[unit, Rationals], Typed[others, {Rationals}], Typed[continue, Rationals -> {Rationals}]},
				Function[{Typed[rest, Rationals]}, If[Length[others] == 0,
					{rest / unit},
					With[{count = Typed[Floor[rest / unit], Rationals]}, Prepend[count][continue[rest - count unit]]]
				]]
			],
			units
		][x]],
		Rationals -> {Rationals} -> {Rationals}
	]],
	TypeTheoryDefinition["rationalNumberDecompose", Typed[
		Function[{Typed[x, Rationals], Typed[units, {Rationals}]}, If[x < Typed[0, Rationals],
			Map[Function[{Typed[coefficient, Rationals]}, -coefficient], "rationalNumberDecomposeOfNonNegative"[-x, units]],
			"rationalNumberDecomposeOfNonNegative"[x, units]
		]],
		Rationals -> {Rationals} -> {Rationals}
	]],

	(* Integer arguments. Wolfram's functions of number theory take every integer. Most give the value at the absolute
	   value, as EulerPhi[-12] is EulerPhi[12] and IntegerDigits[-25] is {2, 5}; the counts PrimePi, PartitionsP,
	   PartitionsQ, SquaresR, RamanujanTau, IntegerPartitions and PowersRepresentations are 0 or {} below 0, and
	   MersennePrimeExponentQ is False there; and some extend by their own rule: Fibonacci[-n] is (-1)^(n + 1) Fibonacci[n]
	   and LucasL[-n] is (-1)^n LucasL[n]; Binomial[n, k] of a negative n is (-1)^k Binomial[k - n - 1, k] for k >= 0,
	   (-1)^(n - k) Binomial[-k - 1, n - k] for k <= n and 0 between; CatalanNumber[-1] is -1 and the others below 0 are
	   0; NextPrime walks the primes and their negatives; FactorInteger of a negative integer starts with {-1, 1}; the
	   bitwise operations read a negative integer -a - 1 in two's complement, the digits of a flipped; and BitShiftLeft
	   and BitShiftRight shift the absolute value and keep the sign. Each is a meaning of the name for integers, Wolfram's
	   at every integer where Wolfram's has a value *)
	TypeTheoryDefinition["integerLCM", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, LCM["integerAbsoluteNatural"[x], "integerAbsoluteNatural"[y]]],
		Integers -> Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerEulerPhi", Typed[Function[{Typed[x, Integers]}, EulerPhi["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerCarmichaelLambda", Typed[Function[{Typed[x, Integers]}, CarmichaelLambda["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerPrimeNu", Typed[Function[{Typed[x, Integers]}, PrimeNu["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerPrimeOmega", Typed[Function[{Typed[x, Integers]}, PrimeOmega["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerMoebiusMu", Typed[Function[{Typed[x, Integers]}, MoebiusMu["integerAbsoluteNatural"[x]]], Integers -> Integers]],
	TypeTheoryDefinition["integerLiouvilleLambda", Typed[Function[{Typed[x, Integers]}, LiouvilleLambda["integerAbsoluteNatural"[x]]], Integers -> Integers]],
	TypeTheoryDefinition["integerThueMorse", Typed[Function[{Typed[x, Integers]}, ThueMorse["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerDivisorSigma", Typed[
		Function[{Typed[k, NonNegativeIntegers], Typed[x, Integers]}, DivisorSigma[k, "integerAbsoluteNatural"[x]]],
		NonNegativeIntegers -> Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerExponentOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, IntegerExponent["integerAbsoluteNatural"[x], b]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerLengthOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, IntegerLength["integerAbsoluteNatural"[x], b]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerDigitCount", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, DigitCount["integerAbsoluteNatural"[x], b, d]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerDigitCounts", Typed[Function[{Typed[x, Integers]}, "digitCounts"["integerAbsoluteNatural"[x]]], Integers -> {NonNegativeIntegers}]],
	TypeTheoryDefinition["integerDigitCountsInBase", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, "digitCountsInBase"["integerAbsoluteNatural"[x], b]],
		Integers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["integerNumberDigit", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, NumberDigit["integerAbsoluteNatural"[x], k]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerNumberDigitInBase", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, "numberDigitInBase"["integerAbsoluteNatural"[x], k, b]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerReverseOfInteger", Typed[Function[{Typed[x, Integers]}, IntegerReverse["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerReverseInBaseOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, "integerReverseInBase"["integerAbsoluteNatural"[x], b]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerReversePaddedOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]}, "integerReversePadded"["integerAbsoluteNatural"[x], b, length]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerDigitsOfInteger", Typed[Function[{Typed[x, Integers]}, IntegerDigits["integerAbsoluteNatural"[x]]], Integers -> {NonNegativeIntegers}]],
	TypeTheoryDefinition["integerDigitsInBaseOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, "integerDigitsInBase"["integerAbsoluteNatural"[x], b]],
		Integers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["integerDigitsPaddedOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]}, "integerDigitsPadded"["integerAbsoluteNatural"[x], b, length]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers -> {NonNegativeIntegers}
	]],
	TypeTheoryDefinition["integerDivisors", Typed[Function[{Typed[x, Integers]}, Divisors["integerAbsoluteNatural"[x]]], Integers -> {NonNegativeIntegers}]],
	TypeTheoryDefinition["integerPrimitiveRootList", Typed[Function[{Typed[x, Integers]}, PrimitiveRootList["integerAbsoluteNatural"[x]]], Integers -> {NonNegativeIntegers}]],
	TypeTheoryDefinition["integerSquareFree", Typed[Function[{Typed[x, Integers]}, SquareFreeQ["integerAbsoluteNatural"[x]]], Integers -> TypeUniverse[0]]],
	TypeTheoryDefinition["integerSquareFreeDecidable", Typed[
		Function[{Typed[x, Integers]}, "squareFreeDecidable"["integerAbsoluteNatural"[x]]],
		ForAll[{Typed[x, Integers]}, Decidable["integerSquareFree"[x]]]
	], "Instance" -> True],
	TypeTheoryDefinition["integerPrimePower", Typed[Function[{Typed[x, Integers]}, PrimePowerQ["integerAbsoluteNatural"[x]]], Integers -> TypeUniverse[0]]],
	TypeTheoryDefinition["integerPrimePowerDecidable", Typed[
		Function[{Typed[x, Integers]}, "primePowerDecidable"["integerAbsoluteNatural"[x]]],
		ForAll[{Typed[x, Integers]}, Decidable["integerPrimePower"[x]]]
	], "Instance" -> True],
	TypeTheoryDefinition["integerComposite", Typed[Function[{Typed[x, Integers]}, CompositeQ["integerAbsoluteNatural"[x]]], Integers -> TypeUniverse[0]]],
	TypeTheoryDefinition["integerCompositeDecidable", Typed[
		Function[{Typed[x, Integers]}, "compositeDecidable"["integerAbsoluteNatural"[x]]],
		ForAll[{Typed[x, Integers]}, Decidable["integerComposite"[x]]]
	], "Instance" -> True],
	(* below 0 the exponent of 0, whose Mersenne number 0 is no prime *)
	TypeTheoryDefinition["integerMersennePrimeExponent", Typed[
		Function[{Typed[x, Integers]}, MersennePrimeExponentQ[If[x < 0, 0, "integerAbsoluteNatural"[x]]]],
		Integers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["integerMersennePrimeExponentDecidable", Typed[
		Function[{Typed[x, Integers]}, "mersennePrimeExponentDecidable"[If[x < 0, 0, "integerAbsoluteNatural"[x]]]],
		ForAll[{Typed[x, Integers]}, Decidable["integerMersennePrimeExponent"[x]]]
	], "Instance" -> True],
	TypeTheoryDefinition["integerPrimePi", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, 0, PrimePi["integerAbsoluteNatural"[x]]]],
		Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerPartitionsP", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, 0, PartitionsP["integerAbsoluteNatural"[x]]]],
		Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerPartitionsQ", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, 0, PartitionsQ["integerAbsoluteNatural"[x]]]],
		Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerSquaresR", Typed[
		Function[{Typed[d, NonNegativeIntegers], Typed[x, Integers]}, If[x < 0, 0, SquaresR[d, "integerAbsoluteNatural"[x]]]],
		NonNegativeIntegers -> Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerRamanujanTau", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, 0, RamanujanTau["integerAbsoluteNatural"[x]]]],
		Integers -> Integers
	]],
	TypeTheoryDefinition["integerPartitionsOfInteger", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, Typed[{}, {{NonNegativeIntegers}}], IntegerPartitions["integerAbsoluteNatural"[x]]]],
		Integers -> {{NonNegativeIntegers}}
	]],
	TypeTheoryDefinition["integerPartitionsAtMostOfInteger", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, If[x < 0, Typed[{}, {{NonNegativeIntegers}}], "integerPartitionsAtMost"["integerAbsoluteNatural"[x], k]]],
		Integers -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],
	TypeTheoryDefinition["integerPowersRepresentations", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers], Typed[p, NonNegativeIntegers]},
			If[x < 0, Typed[{}, {{NonNegativeIntegers}}], PowersRepresentations["integerAbsoluteNatural"[x], k, p]]
		],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers -> {{NonNegativeIntegers}}
	]],
	TypeTheoryDefinition["integerFibonacci", Typed[
		Function[{Typed[x, Integers]}, With[{m = "integerAbsoluteNatural"[x]}, With[{value = "integerOfNatural"[Fibonacci[m]]},
			If[x < 0, If[Mod[m, 2] == 0, -value, value], value]
		]]],
		Integers -> Integers
	]],
	TypeTheoryDefinition["integerLucasL", Typed[
		Function[{Typed[x, Integers]}, With[{m = "integerAbsoluteNatural"[x]}, With[{value = "integerOfNatural"[LucasL[m]]},
			If[x < 0, If[Mod[m, 2] == 1, -value, value], value]
		]]],
		Integers -> Integers
	]],
	TypeTheoryDefinition["integerCatalanNumber", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, If[x == -1, -1, 0], "integerOfNatural"[CatalanNumber["integerAbsoluteNatural"[x]]]]],
		Integers -> Integers
	]],
	TypeTheoryDefinition["integerBinomial", Typed[
		Function[{Typed[n, Integers], Typed[k, Integers]}, With[{m = "integerAbsoluteNatural"[n], j = "integerAbsoluteNatural"[k]}, If[0 <= n,
			If[k < 0, 0, "integerOfNatural"[Binomial[m, j]]],
			If[0 <= k,
				With[{value = "integerOfNatural"[Binomial[Subtract[j + m, 1], j]]}, If[Mod[j, 2] == 0, value, -value]],
				If[k <= n, With[{value = "integerOfNatural"[Binomial[Subtract[j, 1], Subtract[j, m]]]}, If[Mod[Subtract[j, m], 2] == 0, value, -value]], 0]
			]
		]]],
		Integers -> Integers -> Integers
	]],
	(* the greatest prime below m, "primeSearchDown"[f, k] the first prime from k down among f candidates, 2 at least
	   for every m >= 3 *)
	TypeTheoryDefinition["primeSearchDown", Typed[
		Function[{Typed[f, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[k, NonNegativeIntegers]}, k],
			Function[{Typed[j, NonNegativeIntegers], Typed[search, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[k, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], search[Subtract[k, 1]], k, DecideProposition[PrimeQ[k]]]
			]],
			f
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["previousPrime", Typed[Function[{Typed[m, NonNegativeIntegers]}, "primeSearchDown"[m, Subtract[m, 1]]], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerNextPrime", Typed[
		Function[{Typed[x, Integers]}, With[{m = "integerAbsoluteNatural"[x]}, If[0 <= x,
			"integerOfNatural"[NextPrime[m]],
			If[m <= 2, 2, -"integerOfNatural"["previousPrime"[m]]]
		]]],
		Integers -> Integers
	]],
	(* k steps forward, or back to -NextPrime[-x] at each step where k is negative *)
	TypeTheoryDefinition["integerNextPrimeByCount", Typed[
		Function[{Typed[x, Integers], Typed[k, Integers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Integers],
			x,
			Function[{Typed[j, NonNegativeIntegers], Typed[q, Integers]}, If[0 <= k, "integerNextPrime"[q], -"integerNextPrime"[-q]]],
			"integerAbsoluteNatural"[k]
		]],
		Integers -> Integers -> Integers
	]],
	TypeTheoryDefinition["integerFactorization", Typed[
		Function[{Typed[x, Integers]}, With[{factors = Map[
			Function[{Typed[pair, {NonNegativeIntegers}]}, Map[Function[{Typed[e, NonNegativeIntegers]}, "integerOfNatural"[e]], pair]],
			FactorInteger["integerAbsoluteNatural"[x]]
		]}, If[x < 0, If[x == -1, {{-1, 1}}, Prepend[{-1, 1}][factors]], factors]]],
		Integers -> {{Integers}}
	]],
	TypeTheoryDefinition["integerFromDigitsInBase", Typed[
		Function[{Typed[digits, {Integers}], Typed[b, NonNegativeIntegers]}, InductiveRecursor[List][
			Function[{Typed[l, {Integers}]}, Integers -> Integers],
			Function[{Typed[value, Integers]}, value],
			Function[{Typed[d, Integers], Typed[rest, {Integers}], Typed[continue, Integers -> Integers]},
				Function[{Typed[value, Integers]}, continue[value "integerOfNatural"[b] + d]]
			],
			digits
		][0]],
		{Integers} -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["integerFromDigits", Typed[Function[{Typed[digits, {Integers}]}, "integerFromDigitsInBase"[digits, 10]], {Integers} -> Integers]],
	(* a negative x is the complement of a = |x| - 1, of a's binary digits flipped, -a - 1: BitLength[x] is BitLength[a];
	   n && !a is n - BitAnd[n, a], !a && !b is !(a || b), n || !a is !(a - BitAnd[a, n]), !a || !b is !(a && b), n xor !a
	   is !(n xor a), and !a xor !b is a xor b; BitGet of !a is 1 - BitGet of a, and BitSet and BitClear of !a are the
	   complements of BitClear and BitSet of a *)
	TypeTheoryDefinition["integerBitLength", Typed[
		Function[{Typed[x, Integers]}, If[x < 0, BitLength[Subtract["integerAbsoluteNatural"[x], 1]], BitLength["integerAbsoluteNatural"[x]]]],
		Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerBitAnd", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, With[{a = "integerAbsoluteNatural"[x], b = "integerAbsoluteNatural"[y]}, If[0 <= x,
			If[0 <= y, "integerOfNatural"[BitAnd[a, b]], "integerOfNatural"[Subtract[a, BitAnd[a, Subtract[b, 1]]]]],
			If[0 <= y, "integerOfNatural"[Subtract[b, BitAnd[b, Subtract[a, 1]]]], -"integerOfNatural"[BitOr[Subtract[a, 1], Subtract[b, 1]] + 1]]
		]]],
		Integers -> Integers -> Integers
	]],
	TypeTheoryDefinition["integerBitOr", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, With[{a = "integerAbsoluteNatural"[x], b = "integerAbsoluteNatural"[y]}, If[0 <= x,
			If[0 <= y, "integerOfNatural"[BitOr[a, b]], -"integerOfNatural"[Subtract[Subtract[b, 1], BitAnd[Subtract[b, 1], a]] + 1]],
			If[0 <= y, -"integerOfNatural"[Subtract[Subtract[a, 1], BitAnd[Subtract[a, 1], b]] + 1], -"integerOfNatural"[BitAnd[Subtract[a, 1], Subtract[b, 1]] + 1]]
		]]],
		Integers -> Integers -> Integers
	]],
	TypeTheoryDefinition["integerBitXor", Typed[
		Function[{Typed[x, Integers], Typed[y, Integers]}, With[{a = "integerAbsoluteNatural"[x], b = "integerAbsoluteNatural"[y]}, If[0 <= x,
			If[0 <= y, "integerOfNatural"[BitXor[a, b]], -"integerOfNatural"[BitXor[a, Subtract[b, 1]] + 1]],
			If[0 <= y, -"integerOfNatural"[BitXor[Subtract[a, 1], b] + 1], "integerOfNatural"[BitXor[Subtract[a, 1], Subtract[b, 1]]]]
		]]],
		Integers -> Integers -> Integers
	]],
	TypeTheoryDefinition["integerBitGet", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, If[x < 0,
			Subtract[1, BitGet[Subtract["integerAbsoluteNatural"[x], 1], k]],
			BitGet["integerAbsoluteNatural"[x], k]
		]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerBitSet", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, If[x < 0,
			-"integerOfNatural"[BitClear[Subtract["integerAbsoluteNatural"[x], 1], k] + 1],
			"integerOfNatural"[BitSet["integerAbsoluteNatural"[x], k]]
		]],
		Integers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["integerBitClear", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, If[x < 0,
			-"integerOfNatural"[BitSet[Subtract["integerAbsoluteNatural"[x], 1], k] + 1],
			"integerOfNatural"[BitClear["integerAbsoluteNatural"[x], k]]
		]],
		Integers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["integerBitShiftLeft", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, With[{shifted = "integerOfNatural"[BitShiftLeft["integerAbsoluteNatural"[x], k]]}, If[x < 0, -shifted, shifted]]],
		Integers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["integerBitShiftLeftOnce", Typed[Function[{Typed[x, Integers]}, "integerBitShiftLeft"[x, 1]], Integers -> Integers]],
	TypeTheoryDefinition["integerBitShiftRight", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, With[{shifted = "integerOfNatural"[BitShiftRight["integerAbsoluteNatural"[x], k]]}, If[x < 0, -shifted, shifted]]],
		Integers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["integerBitShiftRightOnce", Typed[Function[{Typed[x, Integers]}, "integerBitShiftRight"[x, 1]], Integers -> Integers]],
	TypeTheoryDefinition["integerBitFlip", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, If[x < 0,
			-"integerOfNatural"[BitFlip[Subtract["integerAbsoluteNatural"[x], 1], k] + 1],
			"integerOfNatural"[BitFlip["integerAbsoluteNatural"[x], k]]
		]],
		Integers -> NonNegativeIntegers -> Integers
	]],

	(* DigitSum of an integer, the sum of the digits of its absolute value, as Wolfram's discards the sign; NumberExpand,
	   the terms of the absolute value with the sign of the integer, as Wolfram's NumberExpand[-5, 2] is {-4, 0, -1};
	   NumberCompose of integer coefficients and units, by the same recursion as that of natural numbers *)
	TypeTheoryDefinition["integerDigitSum", Typed[Function[{Typed[x, Integers]}, DigitSum["integerAbsoluteNatural"[x]]], Integers -> NonNegativeIntegers]],
	TypeTheoryDefinition["integerDigitSumInBase", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, "digitSumInBase"["integerAbsoluteNatural"[x], b]],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["integerDigitSumOfDigits", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[k, Integers]}, "digitSumOfDigits"["integerAbsoluteNatural"[x], b, k]],
		Integers -> NonNegativeIntegers -> Integers -> NonNegativeIntegers
	]],
	TypeTheoryDefinition["signedTerms", Typed[
		Function[{Typed[x, Integers], Typed[terms, {NonNegativeIntegers}]},
			Map[Function[{Typed[term, NonNegativeIntegers]}, If[x < 0, -"integerOfNatural"[term], "integerOfNatural"[term]]], terms]
		],
		Integers -> {NonNegativeIntegers} -> {Integers}
	]],
	TypeTheoryDefinition["integerNumberExpand", Typed[
		Function[{Typed[x, Integers]}, "signedTerms"[x, NumberExpand["integerAbsoluteNatural"[x]]]],
		Integers -> {Integers}
	]],
	TypeTheoryDefinition["integerNumberExpandInBase", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers]}, "signedTerms"[x, "numberExpandInBase"["integerAbsoluteNatural"[x], b]]],
		Integers -> NonNegativeIntegers -> {Integers}
	]],
	TypeTheoryDefinition["integerNumberExpandPadded", Typed[
		Function[{Typed[x, Integers], Typed[b, NonNegativeIntegers], Typed[length, NonNegativeIntegers]},
			"signedTerms"[x, "numberExpandPadded"["integerAbsoluteNatural"[x], b, length]]
		],
		Integers -> NonNegativeIntegers -> NonNegativeIntegers -> {Integers}
	]],
	TypeTheoryDefinition["integerNumberComposeReversed", Typed[
		Function[{Typed[coefficients, {Integers}]}, InductiveRecursor[List][
			Function[{Typed[l, {Integers}]}, {Integers} -> Integers],
			Function[{Typed[units, {Integers}]}, "integerOfNatural"[0]],
			Function[{Typed[c, Integers], Typed[rest, {Integers}], Typed[next, {Integers} -> Integers]},
				Function[{Typed[units, {Integers}]}, InductiveRecursor[List][
					Function[{Typed[l, {Integers}]}, Integers],
					"integerOfNatural"[0],
					Function[{Typed[u, Integers], Typed[others, {Integers}], Typed[unused, Integers]}, c u + next[others]],
					units
				]]
			],
			coefficients
		]],
		{Integers} -> {Integers} -> Integers
	]],
	TypeTheoryDefinition["integerNumberCompose", Typed[
		Function[{Typed[coefficients, {Integers}], Typed[units, {Integers}]}, "integerNumberComposeReversed"[Reverse[coefficients], Reverse[units]]],
		{Integers} -> {Integers} -> Integers
	]],

	(* FactorialPower[x, k, h] = x (x - h) ... (x - (k - 1) h) of an integer x, a natural k and an integer step h, and
	   FactorialPower[x, k] at h = 1, as Wolfram's FactorialPower[-3, 2] is 12; the hyperfactorial of a negative integer
	   -n, (-1)^Floor[n/2] Hyperfactorial[n - 1], as Wolfram's is 1, -1, -4 and 108 at -1, -2, -3 and -4; no negative
	   integer is perfect *)
	TypeTheoryDefinition["integerFactorialPowerStep", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers], Typed[h, Integers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, Integers],
			"integerOfNatural"[1],
			Function[{Typed[j, NonNegativeIntegers], Typed[product, Integers]}, product (x - "integerOfNatural"[j] h)],
			k
		]],
		Integers -> NonNegativeIntegers -> Integers -> Integers
	]],
	TypeTheoryDefinition["integerFactorialPower", Typed[
		Function[{Typed[x, Integers], Typed[k, NonNegativeIntegers]}, "integerFactorialPowerStep"[x, k, "integerOfNatural"[1]]],
		Integers -> NonNegativeIntegers -> Integers
	]],
	TypeTheoryDefinition["integerHyperfactorial", Typed[
		Function[{Typed[x, Integers]}, With[{n = "integerAbsoluteNatural"[x]}, If[x < 0,
			If[Mod[Quotient[n, 2], 2] == 0, "integerOfNatural"[Hyperfactorial[Subtract[n, 1]]], -"integerOfNatural"[Hyperfactorial[Subtract[n, 1]]]],
			"integerOfNatural"[Hyperfactorial[n]]
		]]],
		Integers -> Integers
	]],
	TypeTheoryDefinition["integerPerfectNumber", Typed[
		Function[{Typed[x, Integers]}, PerfectNumberQ[If[x < 0, 0, "integerAbsoluteNatural"[x]]]],
		Integers -> TypeUniverse[0]
	]],
	TypeTheoryDefinition["integerPerfectNumberDecidable", Typed[
		Function[{Typed[x, Integers]}, "perfectNumberDecidable"[If[x < 0, 0, "integerAbsoluteNatural"[x]]]],
		ForAll[{Typed[x, Integers]}, Decidable["integerPerfectNumber"[x]]]
	], "Instance" -> True],

	(* Multinomial of a sequence of integers, the same product of binomials by the binomials of integers, which is
	   Wolfram's at every sequence of integers, as Multinomial[-3, 1] is -2 and Multinomial[-1, 2] is 0 *)
	TypeTheoryDefinition["integerMultinomialOfList", Typed[
		Function[{Typed[counts, {Integers}]}, InductiveRecursor[List][
			Function[{Typed[l, {Integers}]}, Integers],
			"integerOfNatural"[1],
			Function[{Typed[n, Integers], Typed[rest, {Integers}], Typed[product, Integers]}, With[
				{total = InductiveRecursor[List][
					Function[{Typed[l, {Integers}]}, Integers],
					"integerOfNatural"[0],
					Function[{Typed[m, Integers], Typed[others, {Integers}], Typed[sum, Integers]}, m + sum],
					rest
				]},
				"integerBinomial"[n + total, n] product
			]],
			counts
		]],
		{Integers} -> Integers
	]],
	TypeTheoryDefinition["integerMultinomial", Typed[
		Function[{Typed[counts, Integers...]}, "integerMultinomialOfList"["listOfSequence"[counts]]],
		Integers... -> Integers
	]]
}
