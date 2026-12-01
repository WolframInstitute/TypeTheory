---
Template: TechNote
Name: DeterminingFermatsLittleTheorem
Title: 12. Determining Fermat's Little Theorem
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/DeterminingFermatsLittleTheorem
Keywords: [Fermat's little theorem, number theory, TypeTheoryDetermine, TypeTheoryAssumptions, TypeTheoryFormalize, CongruentQ, PrimeQ, Binomial, binomial theorem, freshman's dream, Euclid's lemma, counterexample, abduction, automated theorem proving]
RelatedGuides: [TypeTheory, Proofs]
RelatedTutorials: [AutomatedAnalysisAndDiscovery, Elaboration, TheIntegers]
---

Fermat's little theorem says that for a prime p and every number a, a^p and a leave the same remainder on division by p. This tutorial reaches it with the superfunctions rather than by writing a proof. The congruence comes from a Wolfram Language definition. [TypeTheoryDetermine]() refutes a false version of the theorem, and [TypeTheoryAssumptions]() finds its missing hypothesis. The theorem itself is then the last of a chain of statements, each proved by [TypeTheoryDetermine]() from the theorems before it. The kernel checks every proof, and the environment's axioms stay those of the integers.

## The Vocabulary

<code>[TypeTheoryEnvironment]()["NumberTheory"]</code> gives the Wolfram Language's functions of elementary number theory their meaning: [Divisible](), [PrimeQ](), [Mod](), [Quotient]() and [Binomial](), each a definition, with the theorems the provers use. The congruence is written as Wolfram Language code is, as PureMath writes `CongruentQ`:

```wl
congruentQ[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]
congruentQ[___] := False
```

[TypeTheoryFormalize]() reads it as a definition, and the environment of this tutorial is the number-theory environment with it:

```wl
fermat = TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[congruentQ, "NumberTheory"]]
```

<!-- => TypeTheoryEnvironment summary box: 412 constants -->

The pattern test becomes a condition, and the catch-all makes the predicate false elsewhere. A modulus that is a positive integer is a natural number at least 1:

```wl
fermat[congruentQ]
```

<!-- => definition congruentQ := (a ∶ ℤ) (b ∶ ℤ) (m ∶ ℕ) ↦ m > 0 ∧ Divisible[a - b, m] -->

Its axioms are the integers':

```wl
Information[fermat, "Axioms"] === Information[TypeTheoryEnvironment["Integers"], "Axioms"]
```

<!-- => True -->

## A Conjecture, Refuted

Does every modulus behave like a prime? [TypeTheoryDetermine]() searches the statement at small numbers, each instance evaluated by the Wolfram Language, `congruentQ` by the definition above:

```wl
TypeTheoryDetermine[ForAll[{n, Typed[a, NonNegativeIntegers]}, Implies[1 <= n, congruentQ[a^n, a, n]]], fermat]
```

<!-- => <|"Status" -> "Refuted", "Statement" -> ∀_n∶ℕ ∀_a∶ℕ 1 <= n ⇒ congruentQ[a^n, a, n], "Proof" -> Proof complete, "Counterexample" -> <|"n" -> 4, "a" -> 2|>, "Witness" -> None, "Models" -> None, "Axioms" -> <|"quotientSoundness" -> "Proposition"|>, "Constructive" -> False, "ComputationallyDecidable" -> True, "Method" -> "InstanceSearch", "Details" -> <||>|> -->

2^4 - 2 is 14, which 4 does not divide. The kernel decides the instance found false, and the refutation is a theorem, the negation of the statement. The variable `a` is typed as a natural number. Left to elaboration it would be an integer, the type `congruentQ` takes, and the theorem below would be a different statement.

## The Missing Hypothesis

[TypeTheoryAssumptions]() proposes the predicates of the environment as guards on a variable and keeps those under which no counterexample turns up:

```wl
TypeTheoryAssumptions[ForAll[{n, Typed[a, NonNegativeIntegers]}, Implies[1 <= n, congruentQ[a^n, a, n]]], fermat, "IncludeOpen" -> True]
```

<!-- => {<|"Assumption" -> PrimeQ[n], "Statement" -> ∀_n∶ℕ ∀_a∶ℕ PrimeQ[n] ⇒ 1 <= n ⇒ congruentQ[a^n, a, n], "Proof" -> None, "Witness" -> None, "Scope" -> "Local", "Method" -> "PredicateGuard", "Verified" -> False, "Evidence" -> <|"Checked" -> 576, "Bound" -> 23|>|>, ...} -->

The guard is [PrimeQ](), open: no proof yet, but 576 instances checked.

## The Theorem, Undetermined

With the guard, the search finds no counterexample, and the provers alone find no proof:

```wl
TypeTheoryDetermine[ForAll[{p, Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], congruentQ[a^p, a, p]]], fermat]
```

<!-- => <|"Status" -> "Undetermined", "Statement" -> ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ congruentQ[a^p, a, p], "Proof" -> None, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> None, "Constructive" -> None, "ComputationallyDecidable" -> True, "Method" -> "SearchExhausted", "Details" -> <|"Evidence" -> <|"Checked" -> 1936, "Bound" -> 43|>|>|> -->

That is the honest answer before any lemma exists. The theorem needs an outline.

## The Outline

The usual proof goes through the binomial theorem:
1. A prime p divides `Binomial[p, k]` for 0 < k < p.
2. So (a + 1)^p and a^p + 1 leave the same remainder, the freshman's dream.
3. Induction on a gives the theorem.

With b = 1, the binomial theorem needs only the partial sums of `Binomial[n, k] a^k`. Elaboration does not read [Sum]() yet, so the sums are defined here, by recursion on m:

```wl
fermat = TypeTheoryEnvironment[fermat, {
	TypeTheoryDefinition["binomialSum", Typed[
		{n, a, m} |-> InductiveRecursor[NonNegativeIntegers][NonNegativeIntegers &, Binomial[n, 0] a^0, {j, s} |-> s + Binomial[n, j + 1] a^(j + 1), m],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 413 constants -->

## Each Step, Determined

The first step, that a prime divides `Binomial[p, k + 1]` for k + 1 < p:

```wl
divides = TypeTheoryDetermine[ForAll[{p, k}, Implies[PrimeQ[p], Implies[k + 1 < p, Mod[Binomial[p, k + 1], p] == 0]]], fermat, TimeConstraint -> 120]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_p∶ℕ ∀_k∶ℕ PrimeQ[p] ⇒ k + 1 < p ⇒ Mod[Binomial[p, k + 1], p] == 0, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> True, "Method" -> "Portfolio", "Details" -> <||>|> -->

The prover found this one by four moves:
1. It splits p into q + 1, which [PrimeQ]() allows, since a prime is at least 2.
2. It takes the library's cancellation of a unit by a prime, `"primeCancellation"`: for a prime p, 1 <= a < p and `Mod[a b, p] == 0` imply `Mod[b, p] == 0`.
3. Nothing in the target gives the unit a, so the prover tries the terms of the goal and finds k + 1.
4. The cancellation's last premise, `Mod[(k + 1) Binomial[q + 1, k + 1], q + 1] == 0`, it proves again from the library's absorption, `(k + 1) Binomial[n + 1, k + 1] == (n + 1) Binomial[n, k]`.

The proof is kept as a theorem:

```wl
fermat = TypeTheoryEnvironment[fermat, {TypeTheoryTheorem["primeDividesBinomial", divides["Proof"]]}]
```

<!-- => TypeTheoryEnvironment summary box: 414 constants -->

Every further step is the same two moves, so a helper takes them: it determines the statement in the environment so far and, when [TypeTheoryDetermine]() proves it, keeps the proof as a theorem. It gives the theorem as the environment then has it, which it has only when the statement was proved:

```wl
SetAttributes[determineStep, HoldRest]
determineStep[name_String, statement_] := With[{result = TypeTheoryDetermine[statement, fermat, TimeConstraint -> 120]},
	If[result["Status"] === "Proved", fermat = TypeTheoryEnvironment[fermat, {TypeTheoryTheorem[name, result["Proof"]]}]];
	fermat[name]
]
```

The rules of the sums hold by computation:

```wl
determineStep["binomialSumZero", ForAll[{n, a}, "binomialSum"[n, a, 0] == 1]]
```

<!-- => theorem binomialSumZero : ∀_n∶ℕ ∀_a∶ℕ binomialSum[n, a, 0] == 1 -->

```wl
determineStep["binomialSumSuccessor", ForAll[{n, a, m}, "binomialSum"[n, a, m + 1] == "binomialSum"[n, a, m] + Binomial[n, m + 1] a^(m + 1)]]
```

<!-- => theorem binomialSumSuccessor : ∀_n∶ℕ ∀_a∶ℕ ∀_m∶ℕ binomialSum[n, a, m + 1] == binomialSum[n, a, m] + Binomial[n, m + 1] a^(m + 1) -->

Pascal's rule for the sums follows by induction on m, with Pascal's rule for [Binomial](), `"binomialPascal"`, at each step:

```wl
determineStep["binomialSumPascal", ForAll[{n, a, m}, "binomialSum"[n + 1, a, m + 1] == "binomialSum"[n, a, m + 1] + a "binomialSum"[n, a, m]]]
```

<!-- => theorem binomialSumPascal : ∀_n∶ℕ ∀_a∶ℕ ∀_m∶ℕ binomialSum[n + 1, a, m + 1] == binomialSum[n, a, m + 1] + a binomialSum[n, a, m] -->

The binomial theorem follows by induction on n, with the rule just proved:

```wl
determineStep["binomialTheorem", ForAll[{n, a}, (a + 1)^n == "binomialSum"[n, a, n]]]
```

<!-- => theorem binomialTheorem : ∀_n∶ℕ ∀_a∶ℕ (a + 1)^n == binomialSum[n, a, n] -->

Below a prime p, the partial sums of (a + 1)^p leave the remainder 1. The proof is by induction on m: each term past the first is a multiple of p, by the first step:

```wl
determineStep["binomialSumBelowPrime", ForAll[{p, a, m}, Implies[PrimeQ[p], Implies[m < p, Mod["binomialSum"[p, a, m], p] == 1]]]]
```

<!-- => theorem binomialSumBelowPrime : ∀_p∶ℕ ∀_a∶ℕ ∀_m∶ℕ PrimeQ[p] ⇒ m < p ⇒ Mod[binomialSum[p, a, m], p] == 1 -->

Then comes the freshman's dream. The prover splits p into q + 1, so that the power by p is a power by a successor, the product `(a + 1)^q (a + 1)`. It then rewrites:
1. the binomial theorem at that power;
2. the last term of the sum by its successor rule;
3. `Binomial[q + 1, q + 1]` to 1, by `"binomialDiagonal"`;
4. the sum below the prime to 1, by the step before;
5. both sides by the remainder of a sum.

```wl
determineStep["freshmansDream", ForAll[{p, a}, Implies[PrimeQ[p], Mod[(a + 1)^p, p] == Mod[a^p + 1, p]]]]
```

<!-- => theorem freshmansDream : ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ Mod[(a + 1)^p, p] == Mod[a^p + 1, p] -->

## Fermat's Little Theorem

By induction on a: at a + 1, the freshman's dream, the remainder of a sum and the induction hypothesis:

```wl
determineStep["fermatLittleTheorem", ForAll[{p, a}, Implies[PrimeQ[p], Mod[a^p, p] == Mod[a, p]]]]
```

<!-- => theorem fermatLittleTheorem : ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ Mod[a^p, p] == Mod[a, p] -->

And in the form of the conjecture, with the congruence read from the Wolfram Language. The prover splits the definition's conjunction. A prime is positive, and the library's bridge between divisibility of integers and remainders, `"divisibleOfEqualRemainders"`, takes the theorem just proved:

```wl
determineStep["fermatLittleTheoremCongruent", ForAll[{p, Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], congruentQ[a^p, a, p]]]]
```

<!-- => theorem fermatLittleTheoremCongruent : ∀_p∶ℕ ∀_a∶ℕ PrimeQ[p] ⇒ congruentQ[a^p, a, p] -->

The environment still has the integers' axioms, and nothing more:

```wl
Information[fermat, "Axioms"] === Information[TypeTheoryEnvironment["Integers"], "Axioms"]
```

<!-- => True -->

[TypeTheoryCheck]() checks every declaration of the environment again, each proof that [TypeTheoryDetermine]() found among them:

```wl
TypeTheoryCheck[fermat]
```

<!-- => Success["EnvironmentChecked", ...] -->

## What Was Supplied by Hand

The measure of the superfunctions is what a person still writes. Here that is three things:
- **The outline.** The choice of the eight statements.
- **The partial sums.** A definition by recursion, until elaboration reads [Sum]().
- **The library's theorems about System symbols.** Each is proved by a tactic script in <code>[TypeTheoryEnvironment]()["NumberTheory"]</code>:
  - division with remainder: `"divisionIdentity"`, `"remainderLess"`, `"quotientUnique"`, `"remainderUnique"`;
  - the laws of [Mod](): `"remainderAddition"`, `"remainderMultiplication"`, `"remainderIdempotent"`, `"remainderBelow"`, `"remainderAddMultiple"`;
  - [Binomial](): `"binomialVanishes"`, `"binomialDiagonal"`, `"binomialOne"`, `"binomialAbsorption"`;
  - primes: `"primeCancellation"` and `"euclidLemma"`;
  - the bridge between the integers' divisibility and the natural numbers' remainders.

The cancellation, Euclid's lemma without the greatest common divisor, is the longest script:

```wl
fermat["primeCancellation"]
```

<!-- => theorem primeCancellation : ∀_p∶ℕ ∀_a∶ℕ ∀_b∶ℕ PrimeQ[p] ⇒ 1 <= a ⇒ a < p ⇒ Mod[a b, p] == 0 ⇒ Mod[b, p] == 0 -->

## How the Prover Finds These Proofs

Where the tactics alone fail, [TypeTheoryDetermine]() saturates the goal with the environment's theorems.
- **Forward instances.** A theorem is instantiated at the subterms of the goal its conclusion matches: Pascal's rule at `Binomial[q + 1, k + 1]`, the remainder of a sum at `Mod[x + y, p]`.
- **Backward instances.** A theorem whose conclusion matches the goal is instantiated there. A variable its premises alone mention is solved from an equation among them, or else it takes a term of the goal.
- **Proving and closing.** The premises are proved from the hypotheses by arithmetic, and the goal by rewriting with the instances' equations.

The order of the rewriting matters. Every rule rewrites before the remainder of a sum and of a product, which split whatever they find, and the outermost rule rewrites first. A rule that reduces a term to a value, as `Binomial[q + 1, q + 1] == 1`, rewrites at once. The search for instances follows the same order, so it finds them at the terms the rewriting will produce. Induction, the split of a positive variable and, last, the whole prover again on a hard premise close the rest. The kernel checks the term that comes out.
