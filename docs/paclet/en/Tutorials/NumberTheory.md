---
Template: TechNote
Name: NumberTheory
Title: 22. Number Theory in TypeTheory
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/NumberTheory
Keywords: [number theory, Divisible, PrimeQ, GCD, ExtendedGCD, LCM, PowerMod, Binomial, DivisorSigma, EulerPhi, PrimePi, SquaresR, MultiplicativeOrder, ModularInverse, ChineseRemainder, TypeTheoryFormalize, TypeTheoryDetermine, TypeTheoryAssumptions, TypeTheoryFindProof, Euclid's lemma, Mathlib]
RelatedGuides: [TypeTheory, IntegersAndRationals, Proofs]
RelatedTutorials: [TheIntegers, DeterminingFermatsLittleTheorem, AutomatedAnalysisAndDiscovery, MathlibInTypeTheory, RiemannHypothesis, TensorKernels]
---

The library environment `"NumberTheory"` extends the integers and the rationals with the Wolfram Language's functions of elementary number theory: divisibility, primality, greatest common divisors, Bézout coefficients, modular arithmetic, arithmetic functions, combinatorial sequences, quadratic characters, sums of squares, and the sequences of fractions. Every function is a definition that computes inside the kernel, and every theorem in the library is proved from the axioms of the integers alone, with no new axiom added. Ordinary Wolfram Language definitions written with these functions formalize directly through [TypeTheoryFormalize](), and statements about them are proved by tactics, [TypeTheoryDetermine]() and [TypeTheoryFindProof]().

## The NumberTheory Environment

Make `"NumberTheory"` the default environment with [SetTypeTheoryEnvironment](), so every term, declaration and proof below works in it:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

[Information]() summarizes the declarations by kind:

```wl
Information[$TypeTheoryEnvironment, "Kinds"]
```

<!-- => <|"InductiveType" -> 28, "Constructor" -> 42, "Recursor" -> 29, "Definition" -> 444, "Quotient" -> 4, "Theorem" -> 381, "Axiom" -> 4|> -->

Its axioms are identical to those of `"Integers"`; the number-theory library adds no axiom of its own:

```wl
Information[$TypeTheoryEnvironment, "Axioms"] === Information[TypeTheoryEnvironment["Integers"], "Axioms"]
```

<!-- => True -->

The library spans eight families of functions, each defined from first principles over [Naturals](), [Integers]() and [Rationals]():

| Family | Symbols and constants |
| --- | --- |
| Divisibility and primes | [Divisible](), [EvenQ](), [OddQ](), [PrimeQ](), [CompositeQ](), [SquareFreeQ](), [PrimePowerQ](), [MersennePrimeExponentQ](), [PerfectNumberQ](), [Prime](), [NextPrime]() |
| GCD, Bézout and modular arithmetic | [GCD](), [ExtendedGCD](), [LCM](), [CoprimeQ](), [PowerMod](), [MultiplicativeOrder](), [ModularInverse](), [PrimitiveRoot](), [ChineseRemainder]() |
| Arithmetic and digit functions | [DivisorSigma](), [EulerPhi](), [PrimePi](), [PrimeNu](), [PrimeOmega](), [MoebiusMu](), [CarmichaelLambda](), [LiouvilleLambda](), [RamanujanTau](), [IntegerExponent](), [IntegerLength](), [DigitCount](), [DigitSum](), [NumberDigit](), [IntegerReverse]() |
| Combinatorics and sequences | [Binomial](), [Factorial](), [Factorial2](), [FactorialPower](), [Hyperfactorial](), [Multinomial](), [CatalanNumber](), [Subfactorial](), [PartitionsP](), [PartitionsQ](), [StirlingS1](), [StirlingS2](), [BellB](), [EulerE](), [Fibonacci](), [LucasL](), [PolygonalNumber](), [ThueMorse](), [RudinShapiro](), [FiniteAbelianGroupCount]() |
| Bitwise operations | [BitLength](), [BitAnd](), [BitOr](), [BitXor](), [BitNot](), [BitShiftLeft](), [BitShiftRight](), [BitGet](), [BitSet](), [BitClear](), [BitFlip]() |
| Quadratic characters and squares | [JacobiSymbol](), [KroneckerSymbol](), [SquaresR]() |
| Lists of digits, divisors and partitions | [IntegerDigits](), [FromDigits](), [NumberExpand](), [NumberCompose](), [Divisors](), [DivisorSum](), [FactorInteger](), [QuotientRemainder](), [PrimitiveRootList](), [IntegerPartitions](), [PowersRepresentations](), [FrobeniusSolve]() |
| Signs, fractions and rounding | [Abs](), [Sign](), [HarmonicNumber](), [BernoulliB](), [ContinuedFraction](), [FromContinuedFraction](), [FareySequence](), [NumberDecompose](), [Convergents](), [Numerator](), [Denominator](), [NumeratorDenominator](), [Floor](), [Ceiling](), [Round](), [IntegerPart](), [FractionalPart]() |

A function takes the arguments Wolfram's takes. One that Wolfram defines at every integer has a meaning for integers besides the one for natural numbers, which an integer argument takes, with Wolfram's value: at the absolute value, as $\varphi(-12) = \varphi(12)$, or by its own rule, as $F_{-n} = (-1)^{n+1} F_n$, the primes and their negatives for [NextPrime](), and two's complement for the bitwise operations:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{Fibonacci[-5], NextPrime[-5], Binomial[-3, 2], EulerPhi[-12], BitAnd[-3, 5]}]]]
```

<!-- => {5, -3, 6, 4, 5} -->

The functions of digits and the falling factorials take Wolfram's arguments too: the hyperfactorial of $-3$, which is $-4$ by Wolfram's rule for negative integers, $-5$ with its lowest bit flipped in two's complement, the digit sum of $-1234$, $1 + 2 + 3 + 4 = 10$, as Wolfram's discards the sign, the sum $5 + 6 = 11$ of the last two digits of $123456$, the falling factorial $5 \cdot 4 = 20$, the $6$ abelian groups of order $72 = 2^3 \cdot 3^2$, and the multinomial coefficient $\frac{6!}{1!\,2!\,3!} = 60$. A list takes the type of its first element, so the integers come first and the natural numbers after them are read as integers:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{Hyperfactorial[-3], BitFlip[-5, 0], DigitSum[-1234], DigitSum[123456, 10, -2], FactorialPower[5, 2], FiniteAbelianGroupCount[72], Multinomial[1, 2, 3]}]]]
```

<!-- => {-4, -6, 10, 11, 20, 6, 60} -->

[NumberExpand]() writes a number as its digits times the powers of the base they stand for. With a length shorter than the digits, the last term holds the rest, $14379 = 10000 + 4000 + 379$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{NumberExpand[14379], NumberExpand[14379, 10, 3]}]]]
```

<!-- => {{10000, 4000, 300, 70, 9}, {10000, 4000, 379}} -->

In a term, [Divisible]() takes its meaning from its arguments. <code>[$TypeTheoryEnvironment]()[[Divisible]()]</code> gives both definitions in declaration order. To see the definition for natural numbers, use [Typed]() with the full function type. The result type <code>[TypeUniverse]()[0]</code> is the universe of propositions. Divisibility means the remainder is zero.

```wl
$TypeTheoryEnvironment[Typed[Divisible, Naturals -> Naturals -> TypeUniverse[0]]]
```

<!-- => definition Divisible : ℕ → ℕ → Prop := (n ∶ ℕ) (m ∶ ℕ) ↦ Mod[n, m] == 0 -->

A prime natural number is at least $2$ and has only $1$ and itself as divisors:

```wl
$TypeTheoryEnvironment[Typed[PrimeQ, Naturals -> TypeUniverse[0]]]
```

<!-- => definition PrimeQ : ℕ → Prop := (p ∶ ℕ) ↦ 2 ≤ p ∧ ∀_d∶ℕ Divisible[p, d] ⇒ d == 1 ∨ d == p -->

[ExtendedGCD]() takes two integers and returns their greatest common divisor paired with Bézout coefficients $u, v \in \mathbb{Z}$ satisfying $a u + b v = \gcd(a, b)$:

```wl
TypeTheoryType[ExtendedGCD]
```

<!-- => ℤ → ℤ → ℕ × (ℤ × ℤ) -->

[SquaresR]() takes a dimension $d \in \mathbb{N}$ and a natural number $n \in \mathbb{N}$ and counts ordered representations of $n$ as a sum of $d$ integer squares:

```wl
TypeTheoryType[SquaresR]
```

<!-- => ℕ → ℕ → ℕ -->

Key structural theorems are already proved in the environment, including Euclid's lemma, `"euclidLemma"`, that a prime dividing a product divides one of the factors:

```wl
$TypeTheoryEnvironment["euclidLemma"]
```

<!-- => theorem euclidLemma : ∀_p∶ℕ ∀_a∶ℕ ∀_b∶ℕ PrimeQ[p] ⇒ Mod[a b, p] == 0 ⇒ Mod[a, p] == 0 ∨ Mod[b, p] == 0 -->

## Computing and Deciding Closed Statements

Every definition in `"NumberTheory"` computes by kernel reduction. The number of ordered representations of $25$ as a sum of two integer squares is $r_2(25) = 12$ (from $(\pm 5, 0)$, $(0, \pm 5)$ and $(\pm 3, \pm 4)$, $(\pm 4, \pm 3)$):

```wl
NormalForm[TypeTheoryTerm[SquaresR[2, 25]]]
```

<!-- => 12 -->

[MultiplicativeOrder]() and [ModularInverse]() compute in the group of units: the order of $2$ modulo $7$ is $3$, since $2^3 = 8 \equiv 1$, and the inverse of $3$ modulo $7$ is $5$, since $3 \cdot 5 = 15 \equiv 1$:

```wl
NormalForm[TypeTheoryTerm[{MultiplicativeOrder[2, 7], ModularInverse[3, 7]}]]
```

<!-- => {3, 5} -->

[ChineseRemainder]() gives the least natural number that satisfies a list of congruences. For $x \equiv 2 \pmod 3$, $x \equiv 3 \pmod 5$ and $x \equiv 2 \pmod 7$, the solution is $23$:

```wl
NormalForm[TypeTheoryTerm[ChineseRemainder[{2, 3, 2}, {3, 5, 7}]]]
```

<!-- => 23 -->

The moduli need not be coprime: $x \equiv 2 \pmod 4$ and $x \equiv 4 \pmod 6$ agree modulo $\gcd(4, 6) = 2$, and their least solution is $10$. Congruences that conflict, as $x \equiv 2 \pmod 4$ and $x \equiv 3 \pmod 6$, have no solution, where Wolfram's [ChineseRemainder]() stays unevaluated and the library's is $0$:

```wl
NormalForm[TypeTheoryTerm[{ChineseRemainder[{2, 4}, {4, 6}], ChineseRemainder[{2, 3}, {4, 6}]}]]
```

<!-- => {10, 0} -->

[PrimitiveRoot]() makes Wolfram's choice of a generator of the units: $3$ modulo $7$, and modulo $50$ the root $2$ modulo $25$ made odd, $27$. With a second argument it gives the least root from that number on, $3$ modulo $50$:

```wl
NormalForm[TypeTheoryTerm[{PrimitiveRoot[7], PrimitiveRoot[50], PrimitiveRoot[50, 1]}]]
```

<!-- => {3, 27, 3} -->

Sequences that Wolfram computes from digits are definitions too. The binary digits of $11$, $1011$, hold three $1$s, so [ThueMorse]() is $1$ there; [IntegerReverse]() turns the binary digits of $6$, $110$, into $011$; and [BitShiftLeft]() by $3$ multiplies by $2^3$:

```wl
NormalForm[TypeTheoryTerm[{ThueMorse[11], IntegerReverse[6, 2], BitShiftLeft[5, 3]}]]
```

<!-- => {1, 3, 40} -->

[RamanujanTau]() and [RudinShapiro]() take integer values. [RamanujanTau]() is computed from its expression in divisor sums, and $\tau(2) = -24$; the binary digits of $11$ hold one pair $11$, so [RudinShapiro]() is $-1$ there:

```wl
NormalForm[TypeTheoryTerm[{DecideProposition[RamanujanTau[2] == -24], DecideProposition[RudinShapiro[11] == -1]}]]
```

<!-- => {true, true} -->

Functions whose values are lists give lists of natural numbers: the decimal digits of $1230$ and the divisors of $12$:

```wl
NormalForm[TypeTheoryTerm[{IntegerDigits[1230], Divisors[12]}]]
```

<!-- => {{1, 2, 3, 0}, {1, 2, 3, 4, 6, 12}} -->

[FactorInteger]() gives the factorization $360 = 2^3 \cdot 3^2 \cdot 5$ as pairs of a prime and its exponent, a list of lists:

```wl
NormalForm[TypeTheoryTerm[FactorInteger[360]]]
```

<!-- => {{2, 3}, {3, 2}, {5, 1}} -->

They come in Wolfram's order: the partitions of $5$ into at most two parts, the ways to write $25$ as a sum of two squares, $0^2 + 5^2$ and $3^2 + 4^2$, and the ways to make $12$ from $2$s and $3$s:

```wl
NormalForm[TypeTheoryTerm[{IntegerPartitions[5, 2], PowersRepresentations[25, 2, 2], FrobeniusSolve[{2, 3}, 12]}]]
```

<!-- => {{{5}, {4, 1}, {3, 2}}, {{0, 5}, {3, 4}}, {{0, 4}, {3, 2}, {6, 0}}} -->

The Euler numbers take integer values, $E_6 = -61$, and so does [DivisorSum]() of a function with integer values: the sum of [MoebiusMu]() over the divisors of $12$ is $0$:

```wl
NormalForm[TypeTheoryTerm[{DecideProposition[EulerE[6] == -61], DecideProposition[DivisorSum[12, MoebiusMu] == 0]}]]
```

<!-- => {true, true} -->

A perfect number is the sum of its divisors below it: $28 = 1 + 2 + 4 + 7 + 14$ is, and $12$ is not, which [PerfectNumberQ]() decides:

```wl
NormalForm[TypeTheoryTerm[{DecideProposition[PerfectNumberQ[28]], DecideProposition[PerfectNumberQ[12]]}]]
```

<!-- => {true, false} -->

The functions whose values are fractions compute rationals, which [TypeTheoryExpression]() reads from their normal forms: the harmonic number $H_4 = 1 + \frac12 + \frac13 + \frac14 = \frac{25}{12}$, the Bernoulli number $B_6 = \frac{1}{42}$, and the continued fraction $2 + \frac13 = \frac73$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{HarmonicNumber[4], BernoulliB[6], FromContinuedFraction[{2, 3}]}]]]
```

<!-- => {25/12, 1/42, 7/3} -->

The Farey sequence of order $5$ lists the fractions in $[0, 1]$ whose denominators are at most $5$, in increasing order:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[FareySequence[5]]]]
```

<!-- => {0, 1/5, 1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5, 1} -->

A rational rounds to an integer as in the Wolfram Language: [Floor]() and [Ceiling]() to the integers below and above, [IntegerPart]() toward $0$, and [Round]() to the nearest integer, a half to the even one, so that $\frac52$ rounds to $2$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{Floor[-7/3], Ceiling[-7/3], IntegerPart[-7/3], Round[5/2], Round[7/2]}]]]
```

<!-- => {-3, -2, -2, 2, 4} -->

[Abs]() and [Sign]() keep Wolfram's types: the absolute value of an integer is an integer, so $|-3| - 5 = -2$ where a difference of natural numbers would stop at $0$, and the sign of an integer or a rational is the integer $-1$, $0$ or $1$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{Abs[-3] - 5, Sign[-7], Sign[-1/2], Floor[Abs[-5/2]]}]]]
```

<!-- => {-2, -1, -1, 2} -->

A rational has its lowest terms, [Numerator]() and [Denominator](), and its continued fraction, which [FromContinuedFraction]() turns back into it; $\frac{355}{113} = 3 + \cfrac{1}{7 + \cfrac{1}{16}}$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[{{Numerator[-10/4], Denominator[-10/4]}, ContinuedFraction[355/113]}]]]
```

<!-- => {{-5, 2}, {3, 7, 16}} -->

[Convergents]() gives the fractions that the first terms of the continued fraction make, $3$, $3 + \frac17 = \frac{22}{7}$ and $\frac{355}{113}$ itself:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[Convergents[355/113]]]]
```

<!-- => {3, 22/7, 355/113} -->

[NumberExpand]() takes rationals too, by place values from the first digit of the integer part, the last term holding the rest: $\frac13 = 0 + \frac{3}{10} + \frac{1}{30}$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumberExpand[1/3, 10, 3]]]]
```

<!-- => {0, 3/10, 1/30} -->

[NumberDecompose]() takes rational units too, $\frac{22}{7} = 3 \cdot 1 + 1 \cdot \frac{1}{10} + \frac{30}{7} \cdot \frac{1}{100}$:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumberDecompose[22/7, {1, 1/10, 1/100}]]]]
```

<!-- => {3, 1, 30/7} -->

Closed propositions built from decidable predicates and integer equations are proved in a single `"Decide"` step. Here the kernel verifies that [ExtendedGCD]() on $240$ and $46$ returns $\gcd(240, 46) = 2$ with Bézout coefficients $-9$ and $47$ ($240 \cdot (-9) + 46 \cdot 47 = 2$):

```wl
TypeTheoryProof[
	ExtendedGCD[240, 46][[1]] == 2 && ExtendedGCD[240, 46][[2]][[1]] == Typed[-9, Integers] && ExtendedGCD[240, 46][[2]][[2]] == Typed[47, Integers],
	{"Decide"}
]
```

<!-- => Proof complete -->

Primality and divisibility decide the same way; here the kernel verifies that $97$ is prime and that $31 \mid 2^{10} - 1$:

```wl
TypeTheoryProof[PrimeQ[97] && Divisible[2^10 - 1, 31], {"Decide"}]
```

<!-- => Proof complete -->

Universal quantifiers over a finite range $l \le n \le m$ decide by checking every integer in the range inside the kernel. Lagrange's four-square property for $0 \le n \le 8$, $\forall n,\; 0 \le n \le 8 \Rightarrow r_4(n) > 0$:

```wl
TypeTheoryProof[ForAll[{Typed[n, Naturals]}, 0 <= n && n <= 8 \[Implies] SquaresR[4, n] > 0], {"Decide"}]
```

<!-- => Proof complete -->

## Formalizing Wolfram Language Definitions

Functions written in ordinary Wolfram Language over `"NumberTheory"` formalize directly into kernel-checked definitions with [TypeTheoryFormalize](), with no auxiliary axioms.

Start with a test for whether a natural number is a sum of two squares, $r_2(n) > 0$:

```wl
twoSquaresTest[n_Integer?NonNegative] := SquaresR[2, n] > 0
```

[TypeTheoryFormalize]() reads the definition and [SetTypeTheoryEnvironment]() adds it to the default environment:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[twoSquaresTest]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

Inspect the checked definition:

```wl
$TypeTheoryEnvironment[twoSquaresTest]
```

<!-- => definition twoSquaresTest : ℕ → Prop := (n ∶ ℕ) ↦ SquaresR[2, n] > 0 -->

The primorial $n\# = \prod_{p \le n} p$ uses a product over indexed primes:

```wl
primorialProduct[n_Integer?NonNegative] := Times @@ Prime[Range[PrimePi[n]]]
```

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[primorialProduct]]
```

<!-- => TypeTheoryEnvironment summary box: 934 constants -->

Evaluate $11\# = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 = 2310$ inside the kernel:

```wl
NormalForm[TypeTheoryTerm[primorialProduct[11]]]
```

<!-- => 2310 -->

Multi-clause definitions with exhaustive guarded integer clauses and default-argument forwarding also formalize directly. Here `digitalRootBase[n]` forwards to base $10$, while `digitalRootBase[n, b]` computes the digital root in any base $b \ge 2$:

```wl
digitalRootBase[n_Integer?NonNegative] := digitalRootBase[n, 10]
digitalRootBase[0, b_Integer /; b >= 2] := 0
digitalRootBase[n_Integer?Positive, b_Integer /; b >= 2] := 1 + Mod[n - 1, b - 1]
```

By default [TypeTheoryFormalize]() reads the longest arity when shorter rules forward unchanged arguments with literal defaults:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[digitalRootBase]]
```

<!-- => TypeTheoryEnvironment summary box: 935 constants -->

```wl
TypeTheoryType[digitalRootBase]
```

<!-- => ℕ → {b ∶ ℕ /; b ≥ 2} → ℕ -->

Guarded modular arithmetic lets definitions use [MultiplicativeOrder]() when a positive modulus and coprimality are established first. A primitive root test checks $\gcd(g, m) = 1$ and $\operatorname{ord}_m(g) = \varphi(m)$:

```wl
primitiveRootCheck[g_Integer, m_Integer?Positive] := CoprimeQ[g, m] && MultiplicativeOrder[g, m] === EulerPhi[m]
primitiveRootCheck[___] := False
```

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[primitiveRootCheck]]
```

<!-- => TypeTheoryEnvironment summary box: 936 constants -->

Check that $3$ is a primitive root modulo $7$ while $2$ is not:

```wl
TypeTheoryProof[primitiveRootCheck[3, 7] && !primitiveRootCheck[2, 7], {"Decide"}]
```

<!-- => Proof complete -->

All four formalized definitions are pure definitions; the environment's axioms remain unchanged:

```wl
Information[$TypeTheoryEnvironment, "Axioms"] === Information[TypeTheoryEnvironment["Integers"], "Axioms"]
```

<!-- => True -->

## Proving Number-Theory Theorems

### Interactive Proofs

The theorems already in `"NumberTheory"` compose directly in tactic proofs. Prove that a prime $p$ dividing a square $a^2$ divides $a$. [Divisible]() is defined as a zero remainder, so the hypothesis $p \mid a a$ is already what `"euclidLemma"` takes, and the lemma gives $a \bmod p = 0 \lor a \bmod p = 0$. Either branch is the goal, which `"Exact"` closes:

```wl
primeDividesSquareProof = TypeTheoryProof[
	ForAll[{Typed[p, Naturals], Typed[a, Naturals]}, PrimeQ[p] \[Implies] Divisible[a a, p] \[Implies] Divisible[a, p]],
	{
		"Introduce"[p, a, hp, hdiv],
		"Have"[hcases, Mod[a, p] == 0 || Mod[a, p] == 0],
		"Exact"["euclidLemma"[p, a, a, hp, hdiv]],
		"Cases"[hcases],
		"Introduce"[h], "Exact"[h],
		"Introduce"[h], "Exact"[h]
	}
]
```

<!-- => Proof complete -->

Store the checked theorem in the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem["primeDividesSquareTutorial", primeDividesSquareProof]}]["primeDividesSquareTutorial"]
```

<!-- => theorem primeDividesSquareTutorial : ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ Divisible[a a, p] ⇒ Divisible[a, p] -->

### Counterexamples, Missing Hypotheses and Automated Proofs

When a conjecture is uncertain, [TypeTheoryDetermine]() searches for either a counterexample or a kernel-checked proof. Dropping primality from Euclid's lemma fails immediately:

```wl
TypeTheoryDetermine[ForAll[{Typed[n, Naturals], Typed[a, Naturals], Typed[b, Naturals]}, Divisible[a b, n] \[Implies] Divisible[a, n] || Divisible[b, n]]]
```

<!-- => <|"Status" -> "Refuted", ..., "Counterexample" -> <|"n" -> 4, "a" -> 2, "b" -> 2|>, ...|> -->

$4 \mid 2 \cdot 2$ while $4 \nmid 2$. [TypeTheoryAssumptions]() proposes predicates of the environment that rule out the counterexample; `"IncludeOpen" -> True` keeps candidate guards whose proof is not yet found alongside their tested evidence:

```wl
Take[TypeTheoryAssumptions[
	ForAll[{Typed[n, Naturals], Typed[a, Naturals], Typed[b, Naturals]}, Divisible[a b, n] \[Implies] Divisible[a, n] || Divisible[b, n]],
	"IncludeOpen" -> True
], UpTo[2]]
```

<!-- => {<|"Assumption" -> PrimeQ[n], ...|>, ...} -->

For true statements, [TypeTheoryDetermine]() proves them automatically and checks every proof in the kernel. Here `TimeConstraint -> 30` gives the search 30 seconds on each statement:

```wl
TypeTheoryDetermine[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[d, Naturals]}, Divisible[a, d] \[Implies] Divisible[a b, d]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, ...|> -->

```wl
TypeTheoryDetermine[ForAll[{Typed[n, Naturals]}, Mod[n^2 + n, 2] == 0], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, ...|> -->

For an extended automated proof chain reaching Fermat's little theorem through the binomial theorem and the freshman's dream, see [Determining Fermat's Little Theorem](tutorial/DeterminingFermatsLittleTheorem).

### First-Order Automated Theorem Proving

[TypeTheoryFindProof]() selects relevant premises from the environment with SInE, a relevance filter: starting from the goal's constants, it takes the theorems in which one of those constants is among the rarest, then repeats with the constants those theorems bring in. It hands the goal and those premises to a first-order prover and replays the prover's derivation into a kernel-checked proof term.

An equational identity over the integers selects the needed ring laws automatically and returns the checked proof together with the premises it used:

```wl
ringIdentityProof = TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) c == c b + c a]]
```

<!-- => <|"Statement" -> ∀_a∶ℤ ∀_b∶ℤ ∀_c∶ℤ (a + b) c == c b + c a, "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {...}, "UsedPremises" -> {"integerAdditionCommutativity", "integerDistributivity", "integerMultiplicationCommutativity"}, "ProofObject" -> ProofObject[...]|> -->

When [THVMLink](https://www.wolframcloud.com/obj/wolframinstitute/THVMLink) (version 0.2.7 or later, with in-process TPTP proving) is installed, [TypeTheoryFindProof]() translates predicate goals such as [Divisible]() or [PrimeQ](), conditional equations such as $1 \le m \Rightarrow \cdots$, and numeral equations such as $2 \binom{n + 1}{2} = n (n + 1)$ directly into typed first-order arithmetic (TFA), runs the clausal prover in-process, and reconstructs each step of the TSTP derivation (including nested-quantifier definitions and superposition steps) into a proof term checked by the kernel.

## Connecting to Higher Number Theory in Mathlib

`"NumberTheory"` focuses on elementary, computable number theory proved from the integers alone. For theorems beyond it, from quadratic reciprocity and Dirichlet's theorem to elliptic curves, number fields and modular forms, TypeTheory opens the hosted [Mathlib v4.36.0 statement archive](tutorial/MathlibInTypeTheory). The archive holds 626,995 declarations: it keeps the bodies of definitions and stores each theorem's statement as an axiom, so its theorems can be stated and used, but their proofs are not in TypeTheory. Some landmarks among its statements:

| Theorem or construction | Mathlib constant |
| --- | --- |
| Infinitude of primes | `"Nat.exists_infinite_primes"` |
| Bertrand's postulate | `"Nat.exists_prime_lt_and_le_two_mul"` |
| Fermat's little theorem | `"ZMod.pow_card_sub_one_eq_one"` |
| Euler's totient theorem | `"Nat.ModEq.pow_totient"` |
| Wilson's theorem | `"ZMod.wilsons_lemma"` |
| Chinese remainder theorem | `"Nat.chineseRemainder"` |
| Bézout's identity | `"Nat.gcd_eq_gcd_ab"` |
| Fundamental theorem of arithmetic | `"Nat.factorization_prod_pow_eq_self"` |
| Quadratic reciprocity (Legendre and Jacobi) | `"legendreSym.quadratic_reciprocity"`, `"jacobiSym.quadratic_reciprocity"` |
| Fermat's two-squares theorem | `"Nat.Prime.sq_add_sq"` |
| Lagrange's four-squares theorem | `"Nat.sum_four_squares"` |

See [Mathlib in TypeTheory](tutorial/MathlibInTypeTheory) for opening and querying the archive, and [The Riemann Hypothesis in TypeTheory](tutorial/RiemannHypothesis) for the statement of the Riemann Hypothesis, checked by the kernel.

## Restoring the Prelude

Restore the default environment to `"Prelude"` when done:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->
