---
Template: Symbol
Name: TypeTheoryAssumptions
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryAssumptions
Keywords: [assumptions, abduction, hypotheses, missing assumptions, preconditions, guards, excluded middle, algebraic properties, holes, LLM, LLMFunction]
SeeAlso: [TypeTheoryDetermine, TypeTheoryConsequences, TypeTheoryTermination, TypeTheoryProof, TypeTheoryTheorem, LLMFunction]
RelatedGuides: [TypeTheory]
RelatedTutorials: [AutomatedAnalysisAndDiscovery, DeterminingFermatsLittleTheorem, TypeTheoryIntroduction, ProgramsAndProofs]
---

## Usage

<code>[TypeTheoryAssumptions]()[*proposition*]</code> finds ranked, sensible, non-vacuous and non-trivial assumptions *A* that turn an unprovable *proposition* into a kernel-checked theorem <code>*A* ⇒ *proposition*</code> in the default environment, [$TypeTheoryEnvironment]().

<code>[TypeTheoryAssumptions]()[*proposition*, *env*]</code> searches for assumptions in the [TypeTheoryEnvironment]() *env*, or in the library environment named by *env*, such as `"Constructive"` or `"Integers"`.

<code>[TypeTheoryAssumptions]()[[TypeTheoryTerm]()[*proposition*, *env*]]</code> searches in the term's own environment *env*.

<code>[TypeTheoryAssumptions]()[*openProof*]</code> extracts and packages the assumptions needed to close the open goals of an unfinished [TypeTheoryProof]().

## Details & Options

- [TypeTheoryAssumptions]() has the [HoldFirst]() attribute: *proposition* stays held, patterns such as <code>[TypeTheoryAssumptions]()[_[Association]()]</code> stay unevaluated, and non-propositions give a [Failure]() tagged `"NotAProposition"`.
- If *proposition* is already provable, [TypeTheoryAssumptions]() returns `{}`.
- Each result is an [Association]() with `"Assumption"` (the discovered guard or global hypothesis as a [TypeTheoryTerm]()), `"Statement"` (the full guarded theorem), `"Proof"` (a finished, kernel-checked [TypeTheoryProof]() of `"Statement"`), `"Scope"` (`"Local"`, `"Global"` or `"GoalHole"`), `"Method"`, `"Witness"` (a non-vacuity witness when found), and `"Verified" -> True`.
- Every candidate passes three quality gates before being returned: a kernel-checked proof of the guarded statement, a non-vacuity check rejecting contradictory assumptions such as [False](), and a non-triviality check rejecting assumptions identical to the conclusion (or proving the consequent while ignoring existing premises). Redundant stronger assumptions implied by simpler ones are pruned.
- The offline heuristic portfolio combines symbolic domain abduction ([Reduce](), whose solution with a parameter, as `n == 2 C[1]`, is read as the congruence $n \equiv 0 \pmod 2$), tactic-residual lemma abduction, axiom-diff discovery (for example, excluded middle in `"Constructive"`), counterexample-guided refinement, an algebraic property catalog for opaque operations, the environment's predicates as guards, and comparisons of the statement's own terms as guards.
- A predicate guard applies a predicate such as [PrimeQ]() or [OddQ]() in `TypeTheoryEnvironment["NumberTheory"]` to a natural number or integer variable. The search proposes it when the original statement has a counterexample and none is found under the guard. It ranks candidates by how many tested instances meet both the guard and the premises of the statement. With `"IncludeOpen" -> True`, an unproved candidate carries `"Evidence" -> <|"Checked" -> k, "Bound" -> b|>`. Only those instances count toward *k*. The largest absolute value among their numbers and list entries is *b*. For statements that take lists of integers, `"MaximumLength"` gives the length of the longest list checked. A guard with no such instance is discarded. For a comparison guard too, the bound is taken only over the instances that count.
- A comparison guard is $u < v$, $u \le v$ or $u = 0$ for terms $u$ and $v$ of the statement, its variables and the applications of its arithmetic, as $(a \bmod s) + (b \bmod s) < s$ of $(a + b) \bmod s = (a \bmod s) + (b \bmod s)$, where [Reduce]() solves nothing with a remainder in it. It is a candidate where instances show a counterexample to the statement, none under the guard, and at least three that meet the guard and every premise of the statement. In $p \Rightarrow (q \Rightarrow r)$, only cases satisfying both $p$ and $q$ count. The search omits comparisons of the two sides of the conclusion.
- [TimeConstraint]() bounds the whole search, and each step's own time limit scales with it: a candidate whose proof runs out of its first slice is tried again with the time left over. On a slower machine, a larger [TimeConstraint]() gives every step proportionally more time.
- The following options can be given:

| Option | Default | Description |
| --- | --- | --- |
| [Method]() | [Automatic]() | `"Heuristic"` (offline default), `"LLM"`, or `{"Heuristic", "LLM"}` |
| [TimeConstraint]() | `15` | time budget in seconds |
| [MaxItems]() | `5` | maximum number of ranked assumptions to return |
| `"EquivalentConditions"` | [True]() | whether to allow logically equivalent reformulations that are strictly simpler than the target |
| `"IncludeOpen"` | [False]() | whether to include unverified candidates when no proof was found |
| `"LLMEvaluator"` | [Automatic]() | [Automatic]() for Wolfram AI's default model, an [LLMConfiguration](), or a prompt guidance string |
| [ProgressReporting]() | [Automatic]() | whether to display live stage and candidate-verification progress (`True`, `False`, or [Automatic]() following [$ProgressReporting]()) |

## Basic Examples

Find the missing guards for $n^2 \le 2^n$ on the natural numbers, which fails only at $n = 3$. The proof under $4 \le n$ is by induction and takes longer than its share of the default budget, so [TimeConstraint]() `-> 60` gives the search a minute:

```wl
assumptions = TypeTheoryAssumptions[ForAll[{n}, n^2 <= 2^n], TimeConstraint -> 60]
```

<!-- => {<|"Assumption" -> 4 <= n, "Statement" -> ∀_n∶ℕ 4 <= n ⇒ n^2 <= 2^n, "Proof" -> Proof complete, "Witness" -> <|"n" -> 5|>, "Scope" -> "Local", "Method" -> "SymbolicDomain", "Verified" -> True|>, ..., <|"Assumption" -> ¬(n == 3), "Statement" -> ∀_n∶ℕ ¬(n == 3) ⇒ n^2 <= 2^n, "Proof" -> Proof complete, "Witness" -> <|"n" -> 0|>, "Scope" -> "Local", "Method" -> "SymbolicDomain", "Verified" -> True|>} -->

Each returned proof is accepted as a theorem by the kernel, as the first one is in an extension of the default environment:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[TailBound, First[assumptions]["Proof"]]}][TailBound]
```

<!-- => theorem TailBound : ∀_n∶ℕ 4 <= n ⇒ n^2 <= 2^n -->

---

Discover the guard $b \le a$ that natural-number subtraction needs to cancel:

```wl
TypeTheoryAssumptions[ForAll[{a, b}, Subtract[a, b] + b == a]]
```

<!-- => {<|"Assumption" -> b <= a, "Statement" -> ∀_a∶ℕ ∀_b∶ℕ b <= a ⇒ (a - b) + b == a, "Proof" -> Proof complete, "Witness" -> <|"a" -> 0, "b" -> 0|>, "Scope" -> "Local", "Method" -> "SymbolicDomain", "Verified" -> True|>, ...} -->

---

For the cancellation $a c = b c \Rightarrow a = b$, [TypeTheoryAssumptions]() finds $1 \le c$ and filters out the trivial assumption $a = b$:

```wl
TypeTheoryAssumptions[ForAll[{a, b, c}, a c == b c \[Implies] a == b]]
```

<!-- => {<|"Assumption" -> 1 <= c, "Statement" -> ∀_a∶ℕ ∀_b∶ℕ ∀_c∶ℕ 1 <= c ⇒ a c == b c ⇒ a == b, "Proof" -> Proof complete, "Witness" -> <|"a" -> 1, "b" -> 1, "c" -> 2|>, "Scope" -> "Local", "Method" -> "SymbolicDomain", "Verified" -> True|>, ...} -->

## Scope

### Congruences

Make the number-theory environment the default, so that the calls below need not name it:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

Where [Reduce]() solves the statement with a parameter, here `n == 2 C[1]`, the guard is the congruence that solution states, $n \equiv 0 \pmod 2$, proved from the division identity:

```wl
TypeTheoryAssumptions[ForAll[{n}, 2 Quotient[n, 2] == n]]
```

<!-- => {<|"Assumption" -> Mod[n, 2] == 0, "Statement" -> ∀_n∶ℕ Mod[n, 2] == 0 ⇒ 2 Quotient[n, 2] == n, "Proof" -> Proof complete, "Witness" -> None, "Scope" -> "Local", "Method" -> "SymbolicDomain", ...|>} -->

Where [Reduce]() solves nothing, a comparison of the statement's own terms can repair it: the remainders of $a$ and $b$ add up to the remainder of $a + b$ while their sum stays below the divisor. Each comparison is tried on instances before its proof is searched, and [TimeConstraint]() `-> 60` gives the search a minute, four times the default:

```wl
TypeTheoryAssumptions[ForAll[{a, b, s}, Mod[a + b, s] == Mod[a, s] + Mod[b, s]], TimeConstraint -> 60]
```

<!-- => {<|"Assumption" -> (Mod[a, s] + Mod[b, s]) + 1 <= s, "Statement" -> ∀_a∶ℕ ∀_b∶ℕ ∀_s∶ℕ (Mod[a, s] + Mod[b, s]) + 1 <= s ⇒ Mod[a + b, s] == Mod[a, s] + Mod[b, s], "Proof" -> Proof complete, "Witness" -> None, "Scope" -> "Local", "Method" -> "ComparisonGuard", ...|>} -->

The integers have no zero divisors, the library's `"integerProductZero"`, so the guard of $x y = 0 \Rightarrow x = 0$ is a nonzero factor. Its proof splits on the factors, and [TimeConstraint]() `-> 60` again gives the search a minute:

```wl
TypeTheoryAssumptions[ForAll[{Typed[x, Integers], Typed[y, Integers]}, x y == 0 \[Implies] x == 0], TimeConstraint -> 60]
```

<!-- => {<|"Assumption" -> ¬(y == 0), "Statement" -> ∀_x∶ℤ ∀_y∶ℤ ¬(y == 0) ⇒ x y == 0 ⇒ x == 0, "Proof" -> Proof complete, "Witness" -> <|"x" -> 0, "y" -> 1|>, "Scope" -> "Local", ...|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Missing Axioms

In `"Constructive"`, double-negation elimination lacks the law of excluded middle; [TypeTheoryAssumptions]() discovers it via `"AxiomDiff"`. The second argument names the environment for this one search:

```wl
TypeTheoryAssumptions[ForAll[{Typed[p, TypeUniverse[0]]}, !!p \[Implies] p], "Constructive"]
```

<!-- => {<|"Assumption" -> ∀_p∶Prop p ∨ ¬p, "Statement" -> (∀_p∶Prop p ∨ ¬p) ⇒ ∀_p∶Prop ¬¬p ⇒ p, "Proof" -> Proof complete, "Witness" -> None, "Scope" -> "Global", "Method" -> "AxiomDiff", "Verified" -> True|>} -->

### Algebraic Properties

Extend the default environment with an opaque carrier and binary operation:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[algCarrier, TypeUniverse[1]],
    TypeTheoryAxiom[algOp, algCarrier -> algCarrier -> algCarrier]
}]
```

<!-- => TypeTheoryEnvironment summary box -->

[TypeTheoryAssumptions]() discovers that commutativity and associativity make $(x \cdot y) \cdot z = x \cdot (z \cdot y)$ provable. The proof rewrites by both laws and takes longer than the first share of the default budget, so [TimeConstraint]() `-> 60` gives it a minute, which leaves room on a busy machine too:

```wl
TypeTheoryAssumptions[ForAll[{Typed[x, algCarrier], Typed[y, algCarrier], Typed[z, algCarrier]}, algOp[algOp[x, y], z] == algOp[x, algOp[z, y]]], TimeConstraint -> 60]
```

<!-- => {<|"Assumption" -> (∀_x∶algCarrier ∀_y∶algCarrier algOp[x, y] == algOp[y, x]) ∧ (∀_x∶algCarrier ∀_y∶algCarrier ∀_z∶algCarrier algOp[algOp[x, y], z] == algOp[x, algOp[y, z]]), ..., "Method" -> "AlgebraicCatalog", "Verified" -> True|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Open Proofs

Start a proof and leave one goal open:

```wl
openProof = TypeTheoryProof[ForAll[{n}, n == 0], {"Introduce"[n]}]
```

<!-- => Proof, 1 goal: n ∶ ℕ ⊢ n == 0 -->

[TypeTheoryAssumptions]() extracts the minimal quantified assumption needed to close the remaining goal:

```wl
TypeTheoryAssumptions[openProof]
```

<!-- => {<|"Assumption" -> ∀_n∶ℕ n == 0, "Statement" -> (∀_n∶ℕ n == 0) ⇒ ∀_n∶ℕ n == 0, "Proof" -> Proof complete, "Scope" -> "GoalHole", "Witness" -> None, "Method" -> "OpenGoalAbstraction", "Verified" -> True|>} -->

## Options

### Method and LLMEvaluator

Extend the default environment with two opaque functions on the natural numbers:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[leftInverse, Naturals -> Naturals],
    TypeTheoryAxiom[fnG, Naturals -> Naturals]
}]
```

<!-- => TypeTheoryEnvironment summary box -->

The offline heuristics know properties of a single function, as $g(x) = x$ or $g(g(x)) = x$, but do not relate two of them. `Method -> "LLM"` asks [LLMFunction]() for candidates instead, `"LLMEvaluator"` passes it a prompt with guidance in an [LLMConfiguration](), and [TimeConstraint]() `-> 45` leaves time for the model's answers. The model proposes that `leftInverse` is a left inverse of `fnG`, and the kernel verifies that this makes `fnG` injective:

```wl
#| eval: false
TypeTheoryAssumptions[
    ForAll[{x, y}, fnG[x] == fnG[y] \[Implies] x == y],
    Method -> "LLM",
    "LLMEvaluator" -> LLMConfiguration[<|"Prompts" -> "Suggest an assumption relating leftInverse and fnG (such as leftInverse being a left inverse of fnG) that implies fnG is injective."|>],
    TimeConstraint -> 45
]
```

<!-- => {<|"Assumption" -> ∀_n∶ℕ leftInverse[fnG[n]] == n, "Statement" -> (∀_n∶ℕ leftInverse[fnG[n]] == n) ⇒ ∀_x∶ℕ ∀_y∶ℕ fnG[x] == fnG[y] ⇒ x == y, "Proof" -> Proof complete, "Scope" -> "Global", "Method" -> "LLM", "Witness" -> None, "Verified" -> True|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Properties and Relations

An already provable theorem needs no additional assumptions and returns `{}`:

```wl
TypeTheoryAssumptions[ForAll[{n}, n + 0 == n]]
```

<!-- => {} -->

## Possible Issues

A pattern stays unevaluated:

```wl
TypeTheoryAssumptions[_Association]
```

<!-- => TypeTheoryAssumptions[_Association] -->
