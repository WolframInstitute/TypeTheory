---
Template: TechNote
Name: DeterminingFermatsLittleTheorem
Title: 12. Determining Fermat's Little Theorem
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/DeterminingFermatsLittleTheorem
Keywords: [Fermat's little theorem, number theory, TypeTheoryDetermine, TypeTheoryAssumptions, TypeTheoryFormalize, CongruentQ, Subtype, PrimeQ, Binomial, Sum, binomial theorem, freshman's dream, Euclid's lemma, counterexample, abduction, automated theorem proving]
RelatedGuides: [TypeTheory, Proofs]
RelatedTutorials: [NumberTheory, AutomatedAnalysisAndDiscovery, Elaboration, TheIntegers]
---

Fermat's little theorem says that for a prime $p$ and every number $a$, $a^p \equiv a \pmod p$: $a^p$ and $a$ leave the same remainder on division by $p$. This tutorial reaches it with [TypeTheoryDetermine]() and [TypeTheoryAssumptions]() rather than by writing a proof. The congruence comes from a Wolfram Language definition. [TypeTheoryDetermine]() refutes a false version of the theorem, and [TypeTheoryAssumptions]() finds its missing hypothesis. The theorem itself is then the last of a chain of statements, each proved by [TypeTheoryDetermine]() from the theorems before it. The kernel checks every proof, and the environment's axioms stay those of the integers.

## The Vocabulary

The library environment `"NumberTheory"` gives the Wolfram Language's functions of elementary number theory their meaning: [Divisible](), [PrimeQ](), [Mod](), [Quotient]() and [Binomial](), each a definition, with the theorems the provers use. Make it the default environment, so that every input below works in it:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

The congruence is written as ordinary Wolfram Language code:

```wl
congruentQ[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]
congruentQ[___] := False
```

[TypeTheoryFormalize]() reads it as a list of declarations, and [SetTypeTheoryEnvironment]() extends the default environment with them:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[congruentQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

The pattern test makes the modulus an element of the subtype of the natural numbers above $0$, $\{m \in \mathbb{N} \mid m > 0\}$, which shows as `{m ∶ ℕ /; m > 0}`. The catch-all adds nothing, as the types leave no other arguments. In the body the modulus stands for the natural number it holds:

```wl
$TypeTheoryEnvironment[congruentQ]
```

<!-- => definition congruentQ : ℤ → ℤ → {m ∶ ℕ /; m > 0} → Prop := (a ∶ ℤ) (b ∶ ℤ) (m ∶ {m ∶ ℕ /; m > 0}) ↦ Divisible[a - b, ↑m〚element〛] -->

Its axioms are the integers':

```wl
Information[$TypeTheoryEnvironment, "Axioms"] === Information[TypeTheoryEnvironment["Integers"], "Axioms"]
```

<!-- => True -->

## A Conjecture, Refuted

Does every modulus behave like a prime? The modulus $n$ ranges over the type `congruentQ` takes, <code>[Subtype]()[n |-> n > 0]</code>, the natural numbers $n$ that come with a proof of $n > 0$. [TypeTheoryDetermine]() searches the statement at small numbers, each instance evaluated by the Wolfram Language, `congruentQ` by the definition above:

```wl
TypeTheoryDetermine[ForAll[{Typed[n, Subtype[n |-> n > 0]], Typed[a, Naturals]}, congruentQ[a^n, a, n]]]
```

<!-- => <|"Status" -> "Refuted", "Statement" -> ∀_n∶{n ∶ ℕ /; n > 0} ∀_a∶ℕ congruentQ[a^n〚element〛, a, n], "Proof" -> Proof complete, "Counterexample" -> <|"n" -> 4, "a" -> 2|>, "Witness" -> None, "Models" -> None, "Axioms" -> <|"quotientSoundness" -> "Proposition"|>, "Constructive" -> False, "ComputationallyDecidable" -> True, "Method" -> "InstanceSearch", "Details" -> <||>|> -->

$2^4 - 2 = 14$, which $4$ does not divide. The search tries the elements of the subtype only, and the counterexample gives the natural number the modulus holds. The kernel decides the instance found false, and the refutation is a theorem, the negation of the statement. The variable $a$ is typed as a natural number. Left to elaboration it would be an integer, the type `congruentQ` takes, and the theorem below would be a different statement.

## The Missing Hypothesis

[TypeTheoryAssumptions]() proposes the predicates of the environment as guards on a variable and keeps those under which no counterexample turns up. Such a guard is rarely proved on the spot, and `"IncludeOpen" -> True` returns it open, with the instances checked in place of a proof:

```wl
TypeTheoryAssumptions[ForAll[{Typed[n, Subtype[n |-> n > 0]], Typed[a, Naturals]}, congruentQ[a^n, a, n]], "IncludeOpen" -> True]
```

<!-- => {<|"Assumption" -> PrimeQ[n〚element〛], "Statement" -> ∀_n∶{n ∶ ℕ /; n > 0} ∀_a∶ℕ PrimeQ[n〚element〛] ⇒ congruentQ[a^n〚element〛, a, n], "Proof" -> None, "Witness" -> None, "Scope" -> "Local", "Method" -> "PredicateGuard", "Verified" -> False, "Evidence" -> <|"Checked" -> 216, "Bound" -> 23|>|>, <|"Assumption" -> a == 0, ...|>} -->

The first guard is [PrimeQ]() of the natural number the modulus holds. The nine primes up to 23 and the 24 values of $a$ from 0 to 23 give 216 checks. The guard remains open. The other proposal, $a = 0$, makes the statement true but says nothing about the modulus.

## The Theorem, Undetermined

With the guard, the search finds no counterexample, and the provers alone find no proof:

```wl
TypeTheoryDetermine[ForAll[{Typed[p, Subtype[p |-> p > 0]], Typed[a, Naturals]}, PrimeQ[p] \[Implies] congruentQ[a^p, a, p]]]
```

<!-- => <|"Status" -> "Undetermined", "Statement" -> ∀_p∶{p ∶ ℕ /; p > 0} ∀_a∶ℕ PrimeQ[p〚element〛] ⇒ congruentQ[a^p〚element〛, a, p], "Proof" -> None, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> None, "Constructive" -> None, "ComputationallyDecidable" -> True, "Method" -> "SearchExhausted", "Details" -> <|"Evidence" -> <|"Checked" -> 616, "Bound" -> 43|>|>|> -->

The search tested the 14 primes through 43 at each of 44 values of $a$. The 616 instances give evidence for the conclusion. A proof for every prime needs an outline.

## The Outline

The usual proof goes through the binomial theorem:
1. A prime $p$ divides $\binom{p}{k}$ for $0 < k < p$.
2. So $(a + 1)^p$ and $a^p + 1$ leave the same remainder, the freshman's dream.
3. Induction on $a$ gives the theorem.

With $b = 1$, the binomial theorem $(a + b)^n = \sum_{k=0}^{n} \binom{n}{k} a^k b^{n-k}$ needs only the partial sums $\sum_{k=0}^{m} \binom{n}{k} a^k$. They are Wolfram Language code too, a [Sum]() of natural numbers:

```wl
binomialSum[n_Integer?NonNegative, a_Integer?NonNegative, m_Integer?NonNegative] := Sum[Binomial[n, k] a^k, {k, 0, m}]
```

[TypeTheoryFormalize]() reads the sum as the recursion on $m$ that adds a term at each $k$, as [Sum]() is defined, and the default environment is extended with it:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[binomialSum]]
```

<!-- => TypeTheoryEnvironment summary box -->

Its value at $0$ is the term at $k = 0$, and at $j + 1$ the sum up to $j$ plus the term at $k = j + 1$; the pattern tests made each argument a natural number:

```wl
$TypeTheoryEnvironment[binomialSum]
```

<!-- => definition binomialSum := (n ∶ ℕ) (a ∶ ℕ) (m ∶ ℕ) ↦ ℕ_rec[(sumNumber ∶ ℕ) ↦ ℕ, Binomial[n, 0] a^0, (sumIndex ∶ ℕ) (partialSum ∶ ℕ) ↦ partialSum + Binomial[n, sumIndex + 1] a^(sumIndex + 1), m] -->

## Each Step, Determined

The first step, that a prime divides $\binom{p}{k + 1}$ for $k + 1 < p$. [TimeConstraint]() `-> 120` gives the search two minutes, eight times the default, as the environment has many theorems to try:

```wl
divides = TypeTheoryDetermine[ForAll[{p, k}, PrimeQ[p] \[Implies] k + 1 < p \[Implies] Mod[Binomial[p, k + 1], p] == 0], TimeConstraint -> 120]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_p∶ℕ ∀_k∶ℕ PrimeQ[p] ⇒ k + 1 < p ⇒ Mod[Binomial[p, k + 1], p] == 0, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> True, "Method" -> "Portfolio", "Details" -> <||>|> -->

The prover found this one by four moves:
1. It splits $p$ into $q + 1$, which [PrimeQ]() allows, since a prime is at least $2$.
2. It takes the library's cancellation of a unit by a prime, `"primeCancellation"`: for a prime $p$, $1 \le a < p$ and $a b \bmod p = 0$ imply $b \bmod p = 0$.
3. Nothing in the target gives the unit $a$, so the prover tries the terms of the goal and finds $k + 1$.
4. The cancellation's last premise, $(k + 1) \binom{q + 1}{k + 1} \bmod (q + 1) = 0$, it proves again from the library's absorption, $(k + 1) \binom{n + 1}{k + 1} = (n + 1) \binom{n}{k}$.

The proof is kept as a theorem of the default environment, which [SetTypeTheoryEnvironment]() extends with it. The theorem, as the environment has it, is:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem["primeDividesBinomial", divides["Proof"]]}]["primeDividesBinomial"]
```

<!-- => theorem primeDividesBinomial : ∀_p∶ℕ ∀_k∶ℕ PrimeQ[p] ⇒ k + 1 < p ⇒ Mod[Binomial[p, k + 1], p] == 0 -->

Every further step takes the same two moves in one input: [TypeTheoryDetermine]() proves the statement from the theorems so far, and the proof extends the default environment as a theorem, for the steps after it. Each search has the two minutes of [TimeConstraint]() `-> 120`, and the input gives the theorem as the environment has it. The rules of the sums hold by computation:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["binomialSumZero", TypeTheoryDetermine[ForAll[{n, a}, binomialSum[n, a, 0] == 1], TimeConstraint -> 120]["Proof"]]
}]["binomialSumZero"]
```

<!-- => theorem binomialSumZero : ∀_n∶ℕ ∀_a∶ℕ binomialSum[n, a, 0] == 1 -->

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["binomialSumSuccessor", TypeTheoryDetermine[ForAll[{n, a, m}, binomialSum[n, a, m + 1] == binomialSum[n, a, m] + Binomial[n, m + 1] a^(m + 1)], TimeConstraint -> 120]["Proof"]]
}]["binomialSumSuccessor"]
```

<!-- => theorem binomialSumSuccessor : ∀_n∶ℕ ∀_a∶ℕ ∀_m∶ℕ binomialSum[n, a, m + 1] == binomialSum[n, a, m] + Binomial[n, m + 1] a^(m + 1) -->

Pascal's rule for the sums follows by induction on $m$, with Pascal's rule for [Binomial](), `"binomialPascal"`, at each step:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["binomialSumPascal", TypeTheoryDetermine[ForAll[{n, a, m}, binomialSum[n + 1, a, m + 1] == binomialSum[n, a, m + 1] + a binomialSum[n, a, m]], TimeConstraint -> 120]["Proof"]]
}]["binomialSumPascal"]
```

<!-- => theorem binomialSumPascal : ∀_n∶ℕ ∀_a∶ℕ ∀_m∶ℕ binomialSum[n + 1, a, m + 1] == binomialSum[n, a, m + 1] + a binomialSum[n, a, m] -->

The binomial theorem follows by induction on $n$, with the rule just proved:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["binomialTheorem", TypeTheoryDetermine[ForAll[{n, a}, (a + 1)^n == binomialSum[n, a, n]], TimeConstraint -> 120]["Proof"]]
}]["binomialTheorem"]
```

<!-- => theorem binomialTheorem : ∀_n∶ℕ ∀_a∶ℕ (a + 1)^n == binomialSum[n, a, n] -->

Below a prime $p$, the partial sums of $(a + 1)^p$ leave the remainder $1$. The proof is by induction on $m$: each term past the first is a multiple of $p$, by the first step:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["binomialSumBelowPrime", TypeTheoryDetermine[ForAll[{p, a, m}, PrimeQ[p] \[Implies] m < p \[Implies] Mod[binomialSum[p, a, m], p] == 1], TimeConstraint -> 120]["Proof"]]
}]["binomialSumBelowPrime"]
```

<!-- => theorem binomialSumBelowPrime : ∀_p∶ℕ ∀_a∶ℕ ∀_m∶ℕ PrimeQ[p] ⇒ m < p ⇒ Mod[binomialSum[p, a, m], p] == 1 -->

Then comes the freshman's dream. The prover splits $p$ into $q + 1$, so that the power by $p$ is a power by a successor, the product $(a + 1)^q (a + 1)$. It then rewrites:
1. the binomial theorem at that power;
2. the last term of the sum by its successor rule;
3. $\binom{q + 1}{q + 1}$ to $1$, by `"binomialDiagonal"`;
4. the sum below the prime to $1$, by the step before;
5. both sides by the remainder of a sum.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["freshmansDream", TypeTheoryDetermine[ForAll[{p, a}, PrimeQ[p] \[Implies] Mod[(a + 1)^p, p] == Mod[a^p + 1, p]], TimeConstraint -> 120]["Proof"]]
}]["freshmansDream"]
```

<!-- => theorem freshmansDream : ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ Mod[(a + 1)^p, p] == Mod[a^p + 1, p] -->

## Fermat's Little Theorem

By induction on $a$: at $a + 1$, the freshman's dream, the remainder of a sum and the induction hypothesis:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["fermatLittleTheorem", TypeTheoryDetermine[ForAll[{p, a}, PrimeQ[p] \[Implies] Mod[a^p, p] == Mod[a, p]], TimeConstraint -> 120]["Proof"]]
}]["fermatLittleTheorem"]
```

<!-- => theorem fermatLittleTheorem : ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ Mod[a^p, p] == Mod[a, p] -->

And in the form of the conjecture, with the congruence read from the Wolfram Language. The prover takes the modulus apart into the natural number it holds and the proof that it is positive. The library's bridge between divisibility of integers and remainders, `"divisibleOfEqualRemainders"`, then takes the theorem just proved:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["fermatLittleTheoremCongruent", TypeTheoryDetermine[ForAll[{Typed[p, Subtype[p |-> p > 0]], Typed[a, Naturals]}, PrimeQ[p] \[Implies] congruentQ[a^p, a, p]], TimeConstraint -> 120]["Proof"]]
}]["fermatLittleTheoremCongruent"]
```

<!-- => theorem fermatLittleTheoremCongruent : ∀_p∶{p ∶ ℕ /; p > 0} ∀_a∶ℕ PrimeQ[p〚element〛] ⇒ congruentQ[a^p〚element〛, a, p] -->

The environment still has the integers' axioms, and nothing more:

```wl
Information[$TypeTheoryEnvironment, "Axioms"] === Information[TypeTheoryEnvironment["Integers"], "Axioms"]
```

<!-- => True -->

[TypeTheoryCheck]() checks every declaration of the environment again, each proof that [TypeTheoryDetermine]() found among them:

```wl
TypeTheoryCheck[$TypeTheoryEnvironment]
```

<!-- => Success["EnvironmentChecked", ...] -->

## What Was Supplied by Hand

The measure of the automation is what a person still writes. Here that is two things:
- **The outline.** The choice of the eight statements, among them the partial sums, which are Wolfram Language code like the congruence.
- **The library's theorems about System symbols.** Each is proved by a tactic script in <code>[TypeTheoryEnvironment]()["NumberTheory"]</code>:
  - division with remainder: `"divisionIdentity"`, `"remainderLess"`, `"quotientUnique"`, `"remainderUnique"`;
  - the laws of [Mod](): `"remainderAddition"`, `"remainderMultiplication"`, `"remainderIdempotent"`, `"remainderBelow"`, `"remainderAddMultiple"`;
  - [Binomial](): `"binomialVanishes"`, `"binomialDiagonal"`, `"binomialOne"`, `"binomialAbsorption"`;
  - primes: `"primeCancellation"` and `"euclidLemma"`;
  - the bridge between the integers' divisibility and the natural numbers' remainders.

The cancellation, Euclid's lemma without the greatest common divisor, is the longest script:

```wl
$TypeTheoryEnvironment["primeCancellation"]
```

<!-- => theorem primeCancellation : ∀_p∶ℕ ∀_a∶ℕ ∀_b∶ℕ PrimeQ[p] ⇒ 1 <= a ⇒ a < p ⇒ Mod[a b, p] == 0 ⇒ Mod[b, p] == 0 -->

The number-theory environment, with the theorems of this tutorial, stays the default until it is set back:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## How the Prover Finds These Proofs

Where the tactics alone fail, [TypeTheoryDetermine]() saturates the goal with the environment's theorems.
- **Forward instances.** A theorem is instantiated at the subterms of the goal its conclusion matches: Pascal's rule at $\binom{q + 1}{k + 1}$, the remainder of a sum at $(x + y) \bmod p$.
- **Backward instances.** A theorem whose conclusion matches the goal is instantiated there. A variable its premises alone mention is solved from an equation among them, or else it takes a term of the goal.
- **Proving and closing.** The premises are proved from the hypotheses by arithmetic, and the goal by rewriting with the instances' equations.

The order of the rewriting matters. Every rule rewrites before the remainder of a sum and of a product, which split whatever they find, and the outermost rule rewrites first. A rule that reduces a term to a value, as $\binom{q + 1}{q + 1} = 1$, rewrites at once. The search for instances follows the same order, so it finds them at the terms the rewriting will produce. Induction, the split of a positive variable and, last, the whole prover again on a hard premise close the rest. The kernel checks the term that comes out.
