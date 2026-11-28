# Superfunctions as instruments: determining Fermat's little theorem (plan)

The user asked on 2026-11-28 for a plan to show the four superfunctions (`TypeTheoryDetermine`, `TypeTheoryAssumptions`,
`TypeTheoryConsequences`, `TypeTheoryTermination`) as what they are meant to be: instruments in large analysis
pipelines, programmatic explorations, and large proofs done by people and AI together. The demonstration takes a
non-trivial theorem stated with PureMath and System symbols, Fermat's little theorem, and documents its analysis, its
determination, so that the same method carries over to the next theorem. The final result should show as little
low-level machinery as possible: statements in the symbols a mathematician reads, proofs that come from superfunction
calls rather than tactic scripts, and no core terms or string constants in the documentation.

This note is the plan. The work is split between this repository (the superfunctions, owned by the session
"Superfunctions"; elaboration and the libraries, owned by the session "TypeTheory") and PureMath (its number-theory
declarations and the tutorial, owned by the session "PureMath").

## Where things stand (2026-11-28)

**TypeTheory 0.64.3.**
- The libraries have natural-number `Power` with four laws (`"powerZero"`, `"powerSuccessor"`, `"powerOne"`,
  `"powerAddition"`, Library/Prelude.wl), and natural `Mod` and `Quotient` as definitions that compute on literals,
  registered as the remainder and quotient roles (Library/Integers.wl:1067-1089). Their only theorems are
  `"quotientLessEqual"` and `"integerQuotientOfNatural"`; the division identity is a comment, not a theorem.
- Nothing defines divisibility, primes, gcd, factorial or binomial coefficients, and no theorem mentions a prime or a
  congruence.
- Non-structural recursion (Euclid's algorithm, repeated squaring) is written with fuel (Elaboration/CompiledDefinitions.wl:
  a loop out of fuel gives `Failure["OutOfFuel", <||>]`); well-founded recursion does not compute on literals.

**The superfunctions on a statement such as `Mod[a^p, p] == Mod[a, p]` come back empty today.**
- The translations to the Wolfram Language that counterexample search, `Reduce` and witness search use
  (`coreExprToWolfram` in Proofs/Superfunctions.wl, and the `"Counterexample"` tactic's in Proofs/ProofStates.wl) know
  `Plus`, `Times`, `Power` and `Subtract`, not `Mod`, so they fail on any congruence.
- The main prover (`enhancedProveCore`) never applies a theorem of the environment; only the assumption engine's lemma
  step tries `"Apply"`, with up to 12 theorems for 2 s.
- The assumption engines propose guards from `Reduce` regions, counterexamples, the axiom difference and a catalog of
  laws for opaque operations; none proposes a predicate of a variable, such as "p is prime".
- Forward chaining in `TypeTheoryConsequences` knows four fixed lemmas (cancellation of a sum, successor injectivity,
  antisymmetry and transitivity of `<=`), not the theorems of the environment.
- `TypeTheoryTermination` handles one-argument recursions and loops with affine steps; Euclid's algorithm does not match.

**PureMath 0.22.0** (pins TypeTheory 0.64.3; its declarations are per-category `Types.wl` and `Theorems.wl`, built into
the saved environment `PureMathEnvironment.wxf` over `TypeTheoryEnvironment["Integers"]`; PureMath has no TypeTheory
wrapper heads, and a theorem is proved or left with holes, never an axiom).
- Formal number theory: `"NaturalRemainder"`, `"NaturalQuotient"`, `SturmBound`, `SquaresR`, `DivisorSum` and
  modular-form signatures; three theorems proved by `"Decide"` on closed instances, three open with citations.
- PureMath heads that the demonstration can reach: `CongruentQ` (ElementaryNumberTheory.wl, `Divisible[a - b, m]`),
  `FermatPseudoprimeQ` and `CarmichaelNumberQ` (Cryptography.wl), `PrimalityCertificate` (Pratt certificates checked in
  the Wolfram Language only). None is formalized.

## The demonstration: a determination in six stages

The PureMath tutorial walks through these stages with live outputs. Each stage is one or two superfunction calls on
statements written with System and PureMath symbols, run in PureMath's environment `env`. The outputs below are what
the work items aim at, not what happens today: today all four superfunctions come back empty on these statements.

**1. A conjecture, refuted.** The naive statement that every number behaves like a prime:

```wl
TypeTheoryDetermine[ForAll[{n, a}, Implies[1 <= n, CongruentQ[a^n, a, n]]], env]
```

should give `"Refuted"` with the counterexample `<|"n" -> 4, "a" -> 2|>`, kernel-checked: the refutation is a proof of the
negation by the instance, decided by computation.

**2. The missing hypothesis, abduced.**

```wl
TypeTheoryAssumptions[ForAll[{n, a}, Implies[1 <= n, CongruentQ[a^n, a, n]]], env, "IncludeOpen" -> True]
```

proposes `PrimeQ[n]` as the guard. It is not proved yet, so it comes back open with its evidence: no counterexample
among the primes below a bound and every `a` below them. Weaker-looking guards are refuted on the way: `OddQ[n]` at
`n == 9`, squarefree `n` at `n == 6`. The guard comes from the environment's own predicates, which is why the
environment is where a field's vocabulary lives.

**3. The target and its status.** `TypeTheoryDetermine` on the guarded statement gives `"Undetermined"` with the
evidence attached. That is the honest answer before any lemma exists, and the statement becomes the target.

**4. The lemma chain, each lemma determined.** A person or an AI writes the outline as a list of lemmas; a short
pipeline runs each through `TypeTheoryDetermine` in the environment that has the lemmas before it, adds every proved one
to the environment as a theorem, sends an undetermined one to `TypeTheoryAssumptions` (or to the LLM methods), and
reports. The pipeline is a `Fold` over the list, not a new function: the tutorial shows it as the pattern to reuse, and
a function is added only if the pattern keeps repeating. The outline, on natural numbers:

| # | Lemma | Expected route |
|---|---|---|
| 1 | division identity: `1 <= m` implies `n == m Quotient[n, m] + Mod[n, m]` and `Mod[n, m] < m` | induction on `n` |
| 2 | `Mod` respects sums and products: `Mod[a + b, m] == Mod[Mod[a, m] + Mod[b, m], m]`, and for `Times` | lemma 1, `"Ring"` |
| 3 | `CongruentQ` is an equivalence and a congruence for `Plus`, `Times`, `Power` | lemmas 1-2 |
| 4 | Euclid's lemma: `PrimeQ[p]` and `Divisible[a b, p]` imply `Divisible[a, p] || Divisible[b, p]` | the hard step: gcd by fuel, or strong induction; LLM-assisted if the heuristics stop |
| 5 | absorption: `k Binomial[n, k] == n Binomial[n - 1, k - 1]` for `1 <= k` | induction, `"Ring"` |
| 6 | `PrimeQ[p]` and `0 < k < p` imply `Divisible[Binomial[p, k], p]` | lemmas 4-5; `TypeTheoryAssumptions` finds `0 < k < p` |
| 7 | the binomial theorem, `(a + b)^n == Sum[Binomial[n, k] a^k b^(n - k), {k, 0, n}]` | induction with sum lemmas (shift, split, linearity) |
| 8 | the freshman's dream: `PrimeQ[p]` implies `CongruentQ[(a + 1)^p, a^p + 1, p]` | lemmas 6-7 |
| 9 | Fermat's little theorem: `PrimeQ[p]` implies `CongruentQ[a^p, a, p]` | induction on `a` with lemmas 3 and 8 |

Each row of the tutorial records which superfunction closed the lemma, how long it took, and what had to be supplied by
hand (a hint lemma, a script, an LLM call). The measure of the demonstration is how short the hand-supplied column is.

**5. Consequences.**

```wl
TypeTheoryConsequences[FermatLittleTheorem, env]
```

derives, by forward chaining with the environment's lemmas, Fermat's own form (`PrimeQ[p]` and `! Divisible[a, p]`
imply `CongruentQ[a^(p - 1), 1, p]`, through cancellation from lemma 4) and the soundness of the Fermat primality
test (a base `a` with `! CongruentQ[a^n, a, n]` certifies that `n` is composite), the theorem behind PureMath's
`FermatPseudoprimeQ`. Stretch goal: `TypeTheoryDetermine` refutes the converse of the theorem with the Carmichael number
561 (PureMath's `CarmichaelNumberQ`), which needs the bounded quantifier over `a < 561` decided by computation.

**6. Algorithms and termination.** The fast algorithms that make the evidence cheap, `PowerMod` by repeated squaring
and Euclid's `GCD`, are definitions by fuel. `TypeTheoryTermination` certifies that each ends (the exponent halves; the
second argument decreases by lemma 1), and a theorem identifies each with its specification (`PowerMod[a, n, m] ==
Mod[a^n, m]`). A `PrimalityCertificate` (Pratt) then becomes a statement `"Decide"` settles, which turns PureMath's
Wolfram Language check into a kernel check.

## Work items

### Superfunctions (this repository, session "Superfunctions"; all in Proofs/Superfunctions.wl, untrusted)

- **S1. Evaluation by name.** Counterexample, witness and evidence search evaluate a constant named by a System symbol
  (`Mod`, `Quotient`, `PowerMod`, `Divisible`, `PrimeQ`, `GCD`, `Factorial`, `Binomial`, `Sum`) through that symbol,
  and any other decidable constant through the kernel's own evaluation of the closed instance. Search stays untrusted:
  the instance it finds is refuted again by `"Counterexample"` with the values given, which `"Decide"` settles.
- **S2. Evidence.** `"Undetermined"` and open assumptions carry `"Evidence" -> <|"Instances" -> k, "Bound" -> b|>`, the
  instances checked without a counterexample, so that a pipeline can rank conjectures.
- **S3. Predicate guards.** A new assumption engine proposes the environment's predicates of a variable (`PrimeQ[n]`,
  `OddQ[n]`, `Divisible[n, k]`, `1 <= n`) as guards, keeps those that survive the evidence search, and ranks them by
  how few instances they exclude.
- **S4. The environment's lemmas in the prover.** `enhancedProveCore` gains a road that applies and rewrites with the
  environment's theorems, indexed by the head of their conclusion, by bounded backward chaining whose premises go to the
  existing portfolio. This is what lets a lemma, once proved, be used by every later call without being named.
- **S5. Forward chaining from the environment.** `TypeTheoryConsequences` instantiates the environment's implications
  whose premises match the hypothesis, and contrapositives where the conclusion is decidable (stage 5).
- **S6. Termination with lemmas and several arguments.** Measures on one argument of a recursion of several arguments
  (Euclid), decrease proved with the environment's lemmas (`Mod[a, b] < b`, `Quotient[n, 2] < n`).
- **S7. Replayable proofs.** Each proved result carries a `"Script"`, the tactic list that reproduces its proof through
  `TypeTheoryProof[statement, env, script]`, so that a proof found by a pipeline can be written into a declaration file
  (`Theorems.wl`) instead of being searched for again at every build.
- **S8. Every superfunction's step limits scale with `TimeConstraint`**, as `TypeTheoryAssumptions`'s do since 0.64.1, so
  that a long pipeline is governed by its budgets alone.

### Elaboration and libraries (this repository, session "TypeTheory")

- **E1. `Sum` and `Product` with an iterator,** `Sum[f, {k, a, b}]`, elaborated to a recursion over the range with a
  binder, so that the binomial theorem is written as a mathematician writes it (lemma 7).
- **E2. Bounded quantifiers decided by computation,** `ForAll[{d}, Implies[d <= n, P[d]]]` with `P` decidable, for
  definitions such as `PrimeQ` and for the stretch goal (PureMath's request T8 of 2026-10-30).
- **E3. The division identity as a library theorem** next to `Mod` and `Quotient` (Library/Integers.wl), as every user of
  `Mod` needs it. Optional: PureMath can prove it instead (lemma 1).

### PureMath (session "PureMath")

- **P1. Declarations** in `NumberTheory/Types.wl`, each named by its symbol: `Divisible` (through `Mod`), `PrimeQ` (a
  Boolean definition by trial division that computes on literals), `GCD` and `PowerMod` (by fuel, with their
  specifications), `Factorial`, `Binomial` (by Pascal's rule), and `CongruentQ`, `FermatPseudoprimeQ`,
  `CarmichaelNumberQ` as PureMath defines them.
- **P2. The lemma chain and the theorem** in `NumberTheory/Theorems.wl`, with the proofs the pipeline found, written as
  scripts (S7). The theorem's axiom closure is the prelude's three axioms and it has no holes; a lemma not yet proved
  stays a hole with its annotation, never an axiom.
- **P3. The tutorial** "Determining Fermat's Little Theorem", with every main call's output shown, the lemma table with
  its hand-supplied column, and the pipeline pattern.
- **P4. Tests** in `FormalProofs.wlt`: the theorem has no holes and its closure is the prelude's axioms.

## Phases

| Phase | Work | Gate |
|---|---|---|
| 0 | Statement forms and names agreed with PureMath (natural numbers or integers per lemma; `CongruentQ` in the headline) | this note reviewed |
| 1 | S1, S2, S3, with a test environment in TypeTheory's own tests (no PureMath dependency) | stage 1 refutes at `n == 4`; stage 2 proposes `PrimeQ[n]` |
| 2 | P1; lemmas 1-3 and 5 through the pipeline | lemmas 1-3, 5 proved; the hand-supplied column recorded |
| 3 | S4, S7, E1 | lemmas 6-8 proved with fewer hand steps than in phase 2 |
| 4 | Lemma 4 and the theorem, LLM-assisted where needed; P2 | the theorem with no holes, closure the prelude's axioms |
| 5 | S5, S6, E2; consequences and algorithms | stage 5's two consequences proved; `PowerMod` and `GCD` terminate |
| 6 | P3, P4, and a short "Pipelines" section in Tutorials/AutomatedAnalysisAndDiscovery.md with a self-contained example | docs built and read back |

A TypeTheory release follows each of phases 1, 3 and 5, and PureMath repins when it needs one.

## Measures

- The share of the lemmas closed by a superfunction with no hand-supplied step, and the number of hand-written tactic
  lines in all, compared phase to phase.
- The calls to an LLM, and what each supplied.
- The tutorial shows no core term, string constant or tactic script outside the lemma table's hand-supplied column.
- The theorem's axiom closure and holes, read off the environment, not asserted.

## Risks and choices

- **Euclid's lemma is the hard step.** No current engine finds a gcd argument; it may stay a hand-written or
  LLM-assisted proof, which the table then says.
- **Fuel definitions** make `GCD` and `PowerMod` compute, but their theorems hold "for enough fuel"; their
  specifications (stage 6) are what the lemmas use.
- **Literal size.** Evidence search evaluates in the Wolfram Language and asks the kernel only to confirm one instance,
  so large primes cost nothing; the stretch goal's 561 cases need `PowerMod` by fuel inside the kernel.
- **Pipelines multiply budgets.** Each call runs with an explicit `TimeConstraint`, and proved lemmas are kept in the
  environment so that they are never searched again.
- **The LLM methods** are optional and every LLM step is marked; the tutorial first shows what the offline methods do.
- **Ownership.** PureMath's files are the PureMath session's; this session sends it the TypeTheory releases and the
  statement forms, never edits PureMath.
