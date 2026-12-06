# Superfunctions as instruments: determining Fermat's little theorem (plan)

The user asked on 2026-11-28 for a plan to show the four superfunctions (`TypeTheoryDetermine`, `TypeTheoryAssumptions`,
`TypeTheoryConsequences`, `TypeTheoryTermination`) as what they are meant to be: instruments in large analysis
pipelines, programmatic explorations, and large proofs done by people and AI together. The demonstration takes a
non-trivial theorem stated with PureMath and System symbols, Fermat's little theorem, and documents its analysis, its
determination, so that the same method carries over to the next theorem. The final result should show as little
low-level machinery as possible.

Revised the same day after the user's review: hand-written `Types.wl` and `Theorems.wl` in PureMath are the last resort.
The formal content should come from PureMath's own definitions by elaboration, from guidelines for writing PureMath
functions that cost no speed, or both; and the plan should say with scepticism how far that goes.

The work is split between this repository (the superfunctions, the elaborator and the number-theory library, session
"Superfunctions"; releases, session "TypeTheory") and PureMath (session "PureMath").

## The principle: formal content is derived, not written twice

A function of PureMath has an algorithm (the code that runs), a meaning (the mathematical definition) and a domain (its
guards). A proof needs the meaning as a constant of an environment; a search for counterexamples needs the algorithm.
Where a constant comes from, in order of preference:

| Rung | The constant comes from | A person writes | The kernel can prove about it |
|---|---|---|---|
| 1 | the function's own definitions, read by `TypeTheoryFormalize` | nothing | everything: it is a definition |
| 2 | a defining statement: an equation that characterizes the function, kept among its tests | one equation, which is also a test | everything: the equation is its definition |
| 3 | a type, with the function as what computes it (an axiom with `"Implementation"`) | a type, where the patterns do not say it | only what follows from the type |
| 4 | a declaration written by hand in `Types.wl` | the declaration | what the declaration gives |

Rung 4 is for objects with no computation behind them (`ModularFormSpace`). The measure of the plan is how many symbols
of a field sit on each rung, counted by a script and not estimated.

Three more rules follow from the same principle.
- **The meaning of System symbols is TypeTheory's.** `Divisible`, `PrimeQ`, `GCD`, `PowerMod`, `Factorial`, `Binomial`
  are built-ins whose algorithms nobody can read, so their mathematical definitions are written by hand once, in a
  TypeTheory library, each constant named by its symbol. Every paclet's definitions that are compositions of them then
  elaborate with nothing written.
- **Statements are the one hand-written artifact,** and they are written once: a statement is a property test of the
  Wolfram Language function (run on generated arguments with the fast code) and the statement of a theorem (proved, or
  open with the evidence of the test).
- **Proofs are generated.** A proof a pipeline finds is kept as a script in a generated file that is committed and never
  edited by hand, so that a build replays proofs and searches only for what is new.

## What elaboration does today (measured)

`TypeTheoryFormalize[symbol, "Integers"]` of TypeTheory 0.64.3 with KernelCompiler 0.1.8, on the shapes of PureMath's
number-theory definitions and of the definitions this demonstration needs (2026-11-28; `wolframscript -f
scripts/formalize_number_theory.wls` prints it again):

| Definition | Result |
|---|---|
| `f[a_Integer, b_Integer, m_Integer] := Mod[a - b, m] == 0` | definition, typed over the integers |
| `f[d_Integer, n_Integer] := Mod[n, d] == 0` | definition |
| `f[0] = 1; f[n_Integer] /; n > 0 := n f[n - 1]` | definition, by the recursor of the natural numbers |
| `f[n_Integer /; n >= 0] := n; f[n_Integer] := -n` | definition, an `If` |
| `f[a_Integer, b_Integer, m_Integer] := Mod[a - b, m] === 0` | definition, but its arguments lose their types |
| `f[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]; f[___] := False` (PureMath's `CongruentQ`) | axiom |
| the same without the catch-all | axiom |
| `f[a_Integer, b_Integer, m_Integer] := Divisible[a - b, m]` | axiom: `Divisible` has no signature |
| `f[a_Integer, b_Integer, m_Integer] /; m > 0 := Mod[a - b, m] == 0` | axiom: a condition with no other definition |
| `f[a_Integer, b_Integer, m_Integer] := If[m > 0, Mod[a - b, m] == 0, False]` | axiom |
| `f[n_Integer] := n > 1 && Mod[n, 2] == 1` | axiom: a conjunction |
| `f[a_Integer, b_Integer, m_Integer] := g[m, a - b]`, `g` the second row | axiom: a call of a formalized predicate |
| `f[n_Integer?Positive] := 2 n`, `f[n_Integer?NonNegative] := n^2` | axiom: a pattern test |
| `f[n_Integer, a_Integer] := (PowerMod[a, n - 1, n] === 1) /; n > 1` (PureMath's `FermatPseudoprimeQ`) | axiom |
| Pascal's rule, a recursion on `n` whose other argument changes (written two ways) | axiom |
| `f[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Mod[n, #] != 0 &]` | axiom |
| Euclid's algorithm, `f[a_, 0] := a; f[a_, b_] := f[b, Mod[a, b]]` | axiom: the recursion is not structural |
| modular power by repeated squaring | axiom |
| `f[n_Integer] := Sum[k^2, {k, 0, n}]` | axiom |

Five of the 21 definitions tried are read as definitions, one of them untyped. Every axiom is `Expressions -> ... ->
Expressions` with the function as its `"Implementation"`, and the result does not say why the definition was not read.
Neither of PureMath's two functions in this demonstration elaborates as it is written.

For the whole of PureMath, the survey of 2026-11-02 found that 13% of its 3,475 public symbols elaborate as they are and
23% with tables for lists, associations and type tests; the rest need pattern search or call computer algebra
(`Simplify`, `Solve`, `D`).

## How far derivation can go

| Class | Examples | Verdict | What it takes |
|---|---|---|---|
| Compositions of System functions and other functions, with guards | `CongruentQ`, `FermatPseudoprimeQ`, `PrimitiveRootQ`, `AliquotSum` | realistic, rung 1 | the System vocabulary; guards, conjunctions, calls of predicates in the elaborator (E2-E4) |
| Structural recursion on several arguments, sums and tests over a range | `Binomial` by Pascal's rule, trial division, `Sum[f, {k, a, b}]` | realistic, rung 1 | recursion with a changing argument, bounded iteration (E5, E7) |
| Recursion that is not structural | Euclid's algorithm, repeated squaring, Newton's integer square root | realistic for textbook algorithms, each with its lemmas | definition by fuel, the fuel removed by a measure that `TypeTheoryTermination` finds (E6, S6) |
| Loops with assignments, `Module`, memoization | `MillerRabinTest`, sieves | uncertain | the compiled reading has loops, but on machine integers that leave on overflow; a reading on the mathematical integers is new work of unknown size |
| System functions with internal algorithms | `PrimeQ`, `PowerMod`, `FactorInteger`, `DivisorSigma` | never by elaboration | a definition by hand in TypeTheory's library, once per symbol |
| Computer algebra and symbolic objects | most of PureMath by the survey | not realistic | rung 3: a type, the function as implementation, and tested statements left open |

What stays written by hand, then: the System vocabulary in TypeTheory (some dozens of symbols for elementary number
theory), a defining equation for each function whose fast algorithm is not its definition, the statements of theorems
and their outlines, and declarations of opaque objects. What goes away is the retyping of a function's signature and
body in TypeTheory's syntax, which is what `Types.wl` is today.

**Faithfulness is evidence, not proof.** The kernel checks that an elaborated definition is well typed, not that it
means what the code means. That the constant `CongruentQ` is what PureMath's `CongruentQ` computes is tested on
generated arguments (the conformance step below), and holds only on the typed arguments inside the guards: the
function's catch-all on non-integers, its unevaluated returns and edges such as `Mod[a, 0]` are outside the reading. A
proof that code computes its meaning is the compiler-correctness milestone's bridge theorem (the compiled reading
against the mathematical one), not part of this plan. The tutorial says this where it first shows a constant.

**Speed is not traded.** The function that runs is never changed by a reading. The cost is in how definitions are
written (guards in patterns, bodies as expressions), and where a fast algorithm cannot be written that way it stays as
it is and gets a defining equation.

## Guidelines for PureMath functions (proposal)

For the PureMath session and the user to decide; each follows from what the elaborator can read.

1. **The domain is in the patterns.** `f[n_Integer?Positive]`, `f[n_Integer] /; n > 1`, not a test inside the body. A
   guard on a natural-number argument (`?NonNegative`, `?Positive`) gives the argument that type.
2. **A catch-all `f[___] := False` only on predicates,** where it reads as the conjunction of guard and body.
3. **The body is an expression** over System functions that have a meaning in TypeTheory and functions that elaborate,
   where that is as fast as anything else (`CongruentQ`, `PrimitiveRootQ` and `AliquotSum` already are).
4. **Recursion is structural where that costs nothing** (`f[0] = 1; f[n_Integer?Positive] := n f[n - 1]`); the
   memoizing form `f[n_] := f[n] = ...` reads as the same definition.
5. **A fast algorithm that is not the definition keeps its code and gets a defining equation among its tests,**
   `ForAll[{a, n, m}, Implies[n >= 0 && m > 0, PowerMod[a, n, m] == Mod[a^n, m]]]`: the test of the algorithm and the
   definition of the constant in one line, with no type written.
6. **Rules for symbolic arguments are separate rules,** which the typed reading leaves out.

Enforcement by a ratchet, not a wall: the build counts each public symbol's rung with the reason it is no higher (the
ledger), and fails when a symbol of a field under the guidelines drops a rung. A rule that every symbol must elaborate
would fail on most of PureMath on its first day.

## The workflow

**For a symbol,** the four superfunctions are the steps of its formalization:

1. **Read.** `TypeTheoryFormalize` gives a definition, or an axiom with the reason it is not one.
2. **Make total.** A recursion that is not structural is defined by fuel; `TypeTheoryTermination` finds the measure that
   removes the fuel, and the definition gets its unfolding equation, which is what proofs use.
3. **Find the guard.** Where algorithm and meaning are two things, `TypeTheoryAssumptions` on their equation finds the
   domain on which they agree (`m > 0`), the hypothesis of the defining equation.
4. **Conform.** `TypeTheoryDetermine` on "the constant's value is what the function computes" searches generated
   arguments. A counterexample is a bug in the function or in the reading, or a convention at an edge.
5. **First lemmas.** `TypeTheoryConsequences` of the definition gives the lemmas later proofs look up (`CongruentQ` is
   reflexive and symmetric), proved once and kept.

**For a theorem,** the steps are the six stages of the demonstration below: a conjecture is refuted or survives, its
missing hypothesis is found, the surviving statement is the target, an outline of lemmas is determined one by one in a
growing environment, consequences are derived, and the found proofs are locked.

**What is kept:**

| Artifact | Written by | Kept |
|---|---|---|
| Function definitions | PureMath's authors | PureMath's source, unchanged by any reading |
| Statements: tests and theorems | authors, or proposed by a pipeline and kept by an author | with PureMath's tests |
| Ledger: each symbol's rung and the reason | generated | build report; the ratchet reads it |
| Outline of a theorem: statements, what each uses, its status | an author or an LLM writes the statements; the pipeline fills the rest | the tutorial shows it as a table and a graph |
| Proof lock: the scripts of found proofs | generated | committed, never edited by hand |
| Saved environment | generated | paclet asset, as today |

An outline is the unit of collaboration. A person or an LLM proposes lemmas as statements; each comes back proved,
refuted with a counterexample, or undetermined with evidence, all of it kernel-checked or marked as evidence, so a wrong
lemma costs seconds and an agent can iterate unattended. The pipeline over an outline is a `Fold` of
`TypeTheoryDetermine` in the order of the dependencies, shown in the tutorial as a pattern; it becomes a function only
if the pattern keeps repeating.

**Exploration** is the same loop with generated statements: templates over the vocabulary
(`CongruentQ[f[a, n], g[a], n]` under a predicate of `n`) are filtered by the fast functions, and
`TypeTheoryAssumptions` names the guard. `Factorial[n - 1] + 1` divisible by `n` exactly under `PrimeQ[n]` is Wilson's
theorem found that way, and a candidate for the theorem after this one.

## The demonstration: a determination in seven stages

The PureMath tutorial walks through these stages with live outputs, in an environment `env` that has the System
vocabulary and what stage 0 adds. The outputs below are what the work items aim at, not what happens today.

**0. The vocabulary arrives by elaboration.**

```wl
TypeTheoryFormalize[CongruentQ, env]
```

should give, from PureMath's two rules as they are written, the definition `Function[{Typed[a, Integers], Typed[b,
Integers], Typed[m, Integers]}, m > 0 && Divisible[a - b, m]]`; likewise `FermatPseudoprimeQ`. The conformance step
checks both against the functions. No line is added to PureMath's `Types.wl`.

**1. A conjecture, refuted.** The naive statement that every number behaves like a prime:

```wl
TypeTheoryDetermine[ForAll[{n, a}, Implies[1 <= n, CongruentQ[a^n, a, n]]], env]
```

should give `"Refuted"` with the counterexample `<|"n" -> 4, "a" -> 2|>`, kernel-checked: the refutation is a proof of
the negation by the instance, decided by computation.

**2. The missing hypothesis, abduced.** `TypeTheoryAssumptions` on the same statement with `"IncludeOpen" -> True`
proposes `PrimeQ[n]` as the guard, open, with its evidence: no counterexample among the primes below a bound.
Weaker-looking guards are refuted on the way: `OddQ[n]` at `n == 9`, squarefree `n` at `n == 6`.

**3. The target and its status.** `TypeTheoryDetermine` on the guarded statement gives `"Undetermined"` with the
evidence attached, the honest answer before any lemma exists.

**4. The outline, each lemma determined.**

| # | Lemma | Expected route |
|---|---|---|
| 1 | division identity: `1 <= m` implies `n == m Quotient[n, m] + Mod[n, m]` and `Mod[n, m] < m` | induction on `n` |
| 2 | `Mod` respects sums and products | lemma 1, `"Ring"` |
| 3 | `CongruentQ` is an equivalence and a congruence for `Plus`, `Times`, `Power` | lemmas 1-2 |
| 4 | Euclid's lemma: `PrimeQ[p]` and `Divisible[a b, p]` imply `Divisible[a, p] || Divisible[b, p]` | the hard step: `GCD` and Bezout, or strong induction; LLM-assisted if the heuristics stop |
| 5 | absorption: `k Binomial[n, k] == n Binomial[n - 1, k - 1]` for `1 <= k` | induction, `"Ring"` |
| 6 | `PrimeQ[p]` and `0 < k < p` imply `Divisible[Binomial[p, k], p]` | lemmas 4-5; `TypeTheoryAssumptions` finds `0 < k < p` |
| 7 | the binomial theorem, `(a + b)^n == Sum[Binomial[n, k] a^k b^(n - k), {k, 0, n}]` | induction with sum lemmas |
| 8 | the freshman's dream: `PrimeQ[p]` implies `CongruentQ[(a + 1)^p, a^p + 1, p]` | lemmas 6-7 |
| 9 | Fermat's little theorem: `PrimeQ[p]` implies `CongruentQ[a^p, a, p]` | induction on `a` with lemmas 3 and 8 |

Each row of the tutorial records which superfunction closed the lemma, how long it took, and what was supplied by hand
(a hint lemma, a script, an LLM call). The measure of the demonstration is how short that column is.

**5. Consequences.** `TypeTheoryConsequences[FermatLittleTheorem, env]` derives Fermat's own form (`PrimeQ[p]` and
`! Divisible[a, p]` imply `CongruentQ[a^(p - 1), 1, p]`, by cancellation from lemma 4) and the soundness of the Fermat
test: a base with `! CongruentQ[a^n, a, n]` certifies that `n` is composite, the theorem behind `FermatPseudoprimeQ`.
Stretch goal: the converse is refuted at 561, which needs every residue below 561 decided by computation.

**6. Algorithms and termination.** Euclid's algorithm and modular power by repeated squaring, written as plain
recursive definitions in the Wolfram Language, are read by fuel; `TypeTheoryTermination` certifies that each ends, which
removes the fuel, and a theorem identifies each with its meaning (`GCD`, `Mod[a^n, m]`). This is the workflow's second
step shown on its own.

Not in this demonstration: Pratt certificates. An earlier version of this note said they follow from stage 6; they need
Lucas's converse of Fermat's theorem, which needs the order of an element, and belong to a later theorem.

## Work items

No new exported function is planned: `TypeTheoryFormalize` and the four superfunctions grow. No trusted file changes,
except a library environment's name in `$environmentNames` if the vocabulary gets an environment of its own.

### Elaboration (Elaboration/WolframDefinitions.wl, untrusted; session "Superfunctions")

- **E1. The reason for an axiom.** A function that is not read as a definition says why, in the axiom's annotation. The
  ledger and the guidelines' ratchet need it; it is first because it turns the table above into a script.
- **E2. Guards.** Pattern tests (`?Positive`, `?NonNegative`, `?PrimeQ`), a condition on the one rule, and a predicate's
  catch-all `f[___] := False`, read as the conjunction of guard and body; for a function that is no predicate, the body
  with its domain recorded.
- **E3. Propositions in bodies.** `&&`, `||`, `!`, an `If` with propositions as branches, and `===` on numbers typed as
  `==` is.
- **E4. Calls of formalized predicates and of the vocabulary.**
- **E5. Recursion** on a natural number with other arguments that change (Pascal's rule), on the two values before
  (Fibonacci), and the memoizing form.
- **E6. Recursion that is not structural,** by fuel on the mathematical integers, made total by a measure from
  `TypeTheoryTermination`, with its unfolding equation.
- **E7. Bounded iteration:** `Sum` and `Product` with an iterator, `AllTrue` and `AnyTrue` over a `Range` with a pure
  function.
- **E8. Defining equations** (rung 2): a definition read from an equation that characterizes the function. The gain is
  modest: the same information as a declaration by hand, but in the Wolfram Language, without a type, and shared with a
  test. Last in order.

### Library (session "Superfunctions"; the environment's name reviewed by Stephen)

- **L1. The System vocabulary of elementary number theory,** each a definition named by its symbol: first `Divisible`,
  `EvenQ`, `OddQ`, `PrimeQ`, `GCD`, `PowerMod`, `Factorial`, `Binomial`, on the natural numbers and the integers as each
  is used, with decidable instances so that closed instances compute (a quantifier below a bound is decided by a
  library instance, proved by induction on the bound; no kernel change).
- **L2. The division identity** as a theorem next to `Mod` and `Quotient`.

### Superfunctions (Superfunctions/*.wl, untrusted; session "Superfunctions")

- **S1. Evaluation by name, typed.** Counterexample, witness and evidence search evaluate a constant named by a symbol
  that has the function's definitions, System's or a paclet's, through that symbol, by the constant's types (subtraction
  of natural numbers stops at 0) and inside its recorded domain. Search stays untrusted: the instance found is refuted
  again by the kernel.
- **S2. Evidence.** `"Undetermined"` and open assumptions carry the instances checked without a counterexample.
- **S3. Predicate guards.** An assumption engine that proposes the environment's predicates of a variable (`PrimeQ[n]`,
  `OddQ[n]`, `1 <= n`), kept where they survive the evidence search and ranked by how little they exclude.
- **S4. The environment's lemmas in the prover,** by bounded backward chaining and rewriting, indexed by the head of the
  conclusion. With a growing environment this is the step everything else depends on.
- **S5. Forward chaining from the environment's lemmas** in `TypeTheoryConsequences`.
- **S6. Termination with lemmas and several arguments,** and the measure given back in the form E6 takes.
- **S7. Replayable proofs:** each proved result carries the script that reproduces it, which the proof lock stores.
- **S8. Every superfunction's step limits scale with `TimeConstraint`,** as `TypeTheoryAssumptions`'s do since 0.64.1.

### PureMath (session "PureMath")

- **P1. The ledger** in `scripts/formal_environment.wl`: each public symbol of number theory formalized from its
  definitions, its rung and reason reported; the ratchet in the build.
- **P2. The guidelines,** adopted or amended, and the number-theory functions brought to them where the ledger shows a
  cheap gain.
- **P3. Statements** with the tests, the outline of the theorem, and the generated proof lock.
- **P4. The tutorial** "Determining Fermat's Little Theorem", every main call's output shown.
- **P5. Tests:** the theorem has no holes and its closure is the prelude's axioms.

## Phases

| Phase | Work | Gate |
|---|---|---|
| 0 | E1; the ledger's first run on number theory; statement forms and types agreed (which arguments are natural numbers) | the ledger's numbers replace this note's table |
| 1 | E2-E4, L1 (first symbols), S1-S3 | `CongruentQ` and `FermatPseudoprimeQ` elaborate from PureMath's source as written; stages 0-2 run |
| 2 | L2, S4, S7; lemmas 1-3 and 5 through the pipeline | those lemmas proved; the hand-supplied column recorded |
| 3 | E5, E7 | `Binomial`, `Factorial` and sums read from plain definitions; lemmas 6-8 |
| 4 | Lemma 4 and the theorem, LLM-assisted where needed | the theorem with no holes, closure the prelude's axioms |
| 5 | E6, S5, S6 | Euclid's algorithm and modular power read and made total; stage 5's consequences |
| 6 | P2-P4; a "Pipelines" section in Tutorials/AutomatedAnalysisAndDiscovery.md; E8 if it still earns its place | docs built and read back; the ledger's second run |

A TypeTheory release follows each of phases 1, 3 and 5, and PureMath repins when it needs one.

## Measures

- The ledger: the share of number theory's public symbols on each rung, before and after, with the reasons.
- Lines added to PureMath's `Types.wl` for this demonstration: none.
- The share of the lemmas closed with no hand-supplied step, and the hand-written tactic lines in all.
- The calls to an LLM, and what each supplied.
- The theorem's axiom closure and holes, read off the environment.

## Risks and open choices

- **The typed reading against the Wolfram Language's own behaviour.** `_Integer` is one type in the language and two in
  mathematics (`a^n` wants a natural `n`); `Mod[a, 0]` and `Divisible[n, 0]` have conventions in the library and none
  in the language. Guards settle most of it; the conformance step finds the rest, as evidence.
- **Euclid's lemma is the hard step,** and may stay a hand-written or LLM-assisted proof, which the table then says.
- **Premise selection.** S4 with hundreds of lemmas needs an index and budgets, or every call slows down as the
  environment grows.
- **Loops with assignments on mathematical integers** are unplanned beyond E6; functions written that way stay on rung 3
  until that reading exists.
- **A search is not reproducible,** above all with an LLM; the proof lock is what a build replays.
## Decisions (the user, 2026-11-28)

1. The System vocabulary is an environment of its own over `"Integers"`, which adds one name to `$environmentNames`.
2. Lemmas about System symbols alone that every user of `Mod` needs (lemmas 1-3) go into TypeTheory's library as they
   are proved; the rest stay with the theorem in PureMath.
3. The guidelines and the ratchet wait until the elaborator has grown.
4. This session ("Superfunctions") extends the elaborator, E1-E8, as well as the superfunctions.

## Progress

**2026-11-28, phases 0 and 1** (branch worktree-superfunctions-number-theory-plan, on 0.64.3; measured on wl-build4,
Wolfram 15.0.1, KernelCompiler 0.1.8):
- E1-E4 (e9ce6ff, f984209): an axiom says why its definitions are not read; pattern tests, conditions, a catch-all,
  connectives, `===` and tail calls are read, and an integer its conditions require nonnegative is a natural number.
- L1, first part (b597713): `TypeTheoryEnvironment["NumberTheory"]` with `Divisible`, `EvenQ`, `OddQ`, `PrimeQ` and
  `PowerMod`, decidable where needed, no axiom. `scripts/formalize_number_theory.wls`: 15 of 21 definitions read in it,
  11 in `"Integers"`, 5 before. The six left are Pascal's rule (E5), Euclid's algorithm and repeated squaring (E6), trial
  division and a sum (E7).
- Stage 0: PureMath's `CongruentQ` and `FermatPseudoprimeQ`, as PureMath writes them, read as definitions;
  `FermatPseudoprimeQ[341, 2]` is decided.
- S1-S3 (6464832), stages 1-3: the naive conjecture is refuted at `n == 4, a == 2` in 1.0 s, the odd guard at `n == 9`;
  Fermat's theorem is undetermined with 1936 instances checked; `TypeTheoryAssumptions` proposes `PrimeQ[n]`, open, with
  576 instances, in 7.0 s.

Next: L1's second part (`PrimeQ` decidable, `GCD`, `Factorial`, `Binomial`) and L2 (the division identity and the laws
of `Mod`), then S4 (the environment's lemmas in the prover) and S7 on `proof["Tactics"]`, which TypeTheory added in
0.64.x.

**2026-11-28, phase 2, lemmas 1 and 2** (c92ec05, 8801cc8). The first entries of the hand-supplied column:

| Lemma | `TypeTheoryDetermine` alone | Supplied by hand |
|---|---|---|
| division identity, remainder below the divisor | undetermined, 1892 and 1936 instances hold | a proof term for the step of `Mod` and `Quotient` at `k + 1`, and a tactic script each |
| uniqueness of quotient and remainder | not tried | a tactic script each |
| `Mod` of sums and products | undetermined, 1584 instances hold | a tactic script each |

All the scripts share one pattern: the division identity at each `Mod` and `Quotient` subterm, the quotient written out
and checked by arithmetic (`"NonlinearArithmetic"`, `"PolynomialReduce"` for products), and the uniqueness of the
remainder. That pattern is S4's first road: the identities instantiated at the goal's subterms, and the quotient found
by reducing `n - r` by `s` modulo them.

Open: PureMath's `CongruentQ` is over the integers (`"integerDivisible"`), these lemmas over the natural numbers. The
next hand lemma bridges them: for natural numbers `x`, `y` and `0 < m`, `CongruentQ[x, y, m]` exactly where
`Mod[x, m] == Mod[y, m]`.

**2026-11-28, S4: the environment's theorems in the prover.** After `Automatic`, the prover of every superfunction
takes instances of the environment's theorems as hypotheses (`lemmaSaturationProof`, now in Superfunctions/Saturation.wl):
- forward, at the statement's subterms: a theorem is found by the applications of a head other than arithmetic in its
  conclusion that hold all its variables (`"divisionIdentity"` at each `Mod[n, s]`, `"remainderAddition"` at
  `Mod[a + b, s]`), and its premises are proved from the hypotheses by `"LinearArithmetic"`;
- backward, at the target: a theorem whose conclusion matches it (`Mod[n, s] == r` of `"remainderUnique"`) has the
  variable the match leaves solved from an equation among its premises. The quotient of `n == s q + r` comes from writing
  each variable of a remainder as `s Quotient[x, s] + Mod[x, s]` and each remainder of a compound `X` as
  `X - s Quotient[X, s]`, then dividing `n - r` by `s` into a polynomial with natural coefficients. Its premises are
  proved from the hypotheses and the forward instances;
- the statement is closed by the first of: assumption, rewriting with the instances' equations of a lemma's head and
  the hypotheses' equations, `"LinearArithmetic"`, `"PolynomialReduce"`. The proof, `λ x h. P[x, h, instances]`, is
  checked by the kernel.

`TypeTheoryDetermine` in `"NumberTheory"` with `TimeConstraint -> 30` on wl-build4, from the code before powers were
read, a change that touches none of these statements:

| Statement | Proved in | Through |
|---|---|---|
| a congruence respects sums | 1.1 s | forward: `"remainderAddition"` twice, rewriting |
| `Mod[Mod[n, s], s] == Mod[n, s]` | 0.85 s | backward, `q = 0` |
| `Mod[n + s, s] == Mod[n, s]` | 1.3 s | backward, `q = 1 + Quotient[n, s]` |
| `Mod[s n, s] == 0` | 0.78 s | backward, `q = n` |
| `Quotient[n + s, s] == Quotient[n, s] + 1` | 1.2 s | backward through `"quotientUnique"`, `r = Mod[n, s]` |
| `Mod[a + s b, s] == Mod[a, s]` | 1.5 s | backward |
| the remainder of a sum of three | 8.6 s | backward, `q` with three quotients |

With powers read (the current code): `Mod[a^2, s] == Mod[Mod[a, s]^2, s]` in 5.1 s, a congruence respects products in
1.5 s. In the library cut before `"remainderAddition"`, the laws of `Mod` for sums and products, the last row of the
hand-supplied column, are proved in 5.9 s and 7.9 s, with the quotient the hand scripts wrote. The library keeps its
scripts, which build without a search. In that cut a congruence that respects sums is undetermined: it takes the
sum's law and then rewriting, two steps, and S4 makes one.

Next: chains of two steps (an instance's premises by the saturation itself), the bridge lemma above, then `PrimeQ`
decidable and the binomial lemmas. A proof by saturation is a term, not tactics, so S7 replays it by its term.

**2026-11-30, lemma 3 over the natural numbers, by `TypeTheoryDetermine` alone.** S4 now also closes the steps of an
induction:
- The basic closer of the provers' induction ends with the saturation over the goal's context, whose binders come in any
  order, data and hypotheses mixed.
- A power by a successor is the product it is defined as, `a^n a`.
- Induction tries an exponent first.
- Where the first round of instances fails, a second round at the subterms of their conclusions adds equations to
  rewrite with, as the new library theorem `"remainderIdempotent"`, `Mod[Mod[n, s], s] == Mod[n, s]`, at
  `Mod[Mod[a, s], s]`.
- A premise is proved from the forward instances that share a subterm with it, not all of them.
- A statement the saturation failed on fails again at once.
- `TypeTheoryDetermine`'s proof slices scale with `TimeConstraint` (S8 for those two slices).

On the way, `"PolynomialReduce"` filled gigabytes in a fraction of a second on a step's goal with a dozen hypotheses.
It listed the monomials of its cofactors as all tuples of exponents filtered by their total: 4^15 at degree 3 among 15
atoms. Fixed in Proofs/Ring.wl, degree by degree with a cap.

Measured with `TimeConstraint -> 30` on wl-build4:

| Statement | Proved in |
|---|---|
| a congruence respects powers: `Mod[a, s] == Mod[b, s]` implies `Mod[a^n, s] == Mod[b^n, s]` | 6.4 s |
| `Mod[a^n, s] == Mod[Mod[a, s]^n, s]` | 3.4 s |
| a congruence respects sums | 1.1 s |
| `Mod[n + s, s] == Mod[n, s]`, `Quotient[n + s, s] == Quotient[n, s] + 1` | 1.2 s, 1.1 s |
| the remainder of a sum of three | 6.8 s |

With the sums and products of the last progress entry, lemma 3 over the natural numbers is closed: equality of
remainders is an equivalence by the equality's laws, and a congruence for `Plus`, `Times` and `Power`, none of it
supplied by hand. `CongruentQ`'s form waits for the bridge. The bridge comes down to one fact about the integers,
`integerQuotient[m k, m] == k` for every integer `k` and `1 <= m`, through the two forms of an integer, `iN[j]` and
`-iN[j + 1]`. The integers' library has neither that case split nor the quotient of a negative number yet.

**2026-12-01, the bridge, and lemma 3 in `CongruentQ`'s own form.**

The bridge (78ed3ef) is seven theorems in `"NumberTheory"`, each a tactic script, 128 tactic steps in all (38 of them
in `"integerDivisibleMultiple"`):
- `"integerCases"`: an integer is `iN[j]` or `-iN[j + 1]`, by the pair it is the class of and `"lessEqualTotality"`.
- `"integerQuotientOfNegative"`: by `"Reflexivity"`, since the integers' quotient computes on `-iN[t + 1]`.
- `"integerOfNaturalInjective"`: from `"integerExact"`.
- `"integerDivisibleMultiple"`: a multiple of `k + 1` is divisible by it, by the two forms and the uniqueness of the
  quotient.
- `"remainderAddMultiple"`.
- The bridge in both directions: `"divisibleOfEqualRemainders"` and `"equalRemaindersOfDivisible"`.

They are the next entries of the hand-supplied column. One trap on the way: `x - y q` of integers reads as
`x + (-y) q`, while `Mod`'s definition has `x - (y q)`, so a `"Change"` to the unfolded remainder is written with
`"integerSubtraction"` and `"integerMultiplication"` themselves.

S4 then learned what statements in `CongruentQ`'s form need:
- **Conjunctions:** a hypothesis that is a conjunction gives each conjunct, and a target that is one is proved conjunct by
  conjunct. `CongruentQ` unfolds to `m > 0 && Divisible[a - b, m]`.
- **Casts:** `x + z` where integers are expected reads as `iN[x] + iN[z]`. It is folded into `iN[x + z]`, the form the
  natural numbers' theorems are stated in, with the proofs carried along `"integerOfNaturalAddition"`,
  `"integerOfNaturalMultiplication"` and `"integerOfNaturalPower"` by `"equalitySubstitution"`.
- **Hypothesis instances:** a theorem whose premise a hypothesis matches is instantiated there, so `Divisible` of the
  hypothesis gives the equal remainders.
- **Nested premises:** a backward instance's premise about a lemma's head, as `Mod[x + z, m] == Mod[y + z, m]`, is proved
  by the whole prover once more, with nothing nested further. That includes induction, for the powers.
- **Conclusions as written:** a theorem's conclusion is kept as written. It had been stored weak-head normalized, so
  `Divisible[x - y, m]` was stored as the remainder it unfolds to and matched no target.

With the congruence defined as PureMath writes it, `Function[{a, b, m}, m > 0 && Divisible[a - b, m]]`, Determine proves
on wl-build4 with `TimeConstraint -> 45`:

| Statement about `congruent[a, b, m]` | Proved in |
|---|---|
| `m > 0` implies `congruent[x, x, m]` | 0.87 s |
| symmetric | 1.8 s |
| transitive | 2.8 s |
| respects sums: `congruent[x + z, y + z, m]` | 7.0 s |
| respects products | 4.1 s |
| respects powers: `congruent[x^n, y^n, m]` | 7.5 s |

Keeping conclusions as written also made `"equalRemaindersOfDivisible"` a backward instance of every
`Mod[x, m] == Mod[y, m]`. Its premise restates the target in the integers, and the nested prover spent its time
there: the power laws of `Mod` fell to undetermined. So the cheap work comes first:
1. assumption and rewriting with the forward instances alone;
2. the backward premises by tactics;
3. the whole prover on a backward premise only where it is a step down, a premise of the natural numbers for a target
   of the integers;
4. otherwise only in the provers' last strategy, after induction.

The `Mod` statements of the earlier tables keep their times within a second.

Lemma 3 of the outline is closed in the form the tutorial states it, with nothing supplied by hand beyond the library's
theorems. Next: `PrimeQ` decidable, then `Binomial` and sums for lemmas 5-8.

**2026-12-01, Fermat's little theorem by `TypeTheoryDetermine`, step by step.**

The outline runs as a chain: each statement is given to `TypeTheoryDetermine` in the environment of those before it,
and the proof it finds enters that environment as a theorem. No axiom is added anywhere. The vocabulary is
`"NumberTheory"` and one definition, the partial binomial sums `binomialSum[n, a, m]`, the sum of `Binomial[n, k] a^k`
for `k` up to `m`. It is written by hand because `Sum` is not elaborated yet (E7). The binomial theorem with `b = 1`
suffices for Fermat's theorem. Measured with `TimeConstraint -> 120` on wl-build4:

| Step | Statement | Proved in |
|---|---|---|
| | `binomialSum[n, a, 0] == 1`, `binomialSum[n, a, m + 1] == binomialSum[n, a, m] + Binomial[n, m + 1] a^(m + 1)` | 0.4 s, 0.1 s |
| 6 | `PrimeQ[p]` and `k + 1 < p` imply `Mod[Binomial[p, k + 1], p] == 0` | 41 s |
| | Pascal's rule for the sums: `binomialSum[n + 1, a, m + 1] == binomialSum[n, a, m + 1] + a binomialSum[n, a, m]` | 6.3 s |
| 7 | the binomial theorem: `(a + 1)^n == binomialSum[n, a, n]` | 2.8 s |
| | the sums below a prime: `PrimeQ[p]` and `m < p` imply `Mod[binomialSum[p, a, m], p] == 1` | 11 s |
| 8 | the freshman's dream: `PrimeQ[p]` implies `Mod[(a + 1)^p, p] == Mod[a^p + 1, p]` | 12 s |
| 9 | Fermat's little theorem: `PrimeQ[p]` implies `Mod[a^p, p] == Mod[a, p]` | 7.2 s |
| 9 | as PureMath states it: `PrimeQ[p]` implies `congruent[a^p, a, p]`, the congruence as PureMath's `CongruentQ` reads | 1.5 s |

80 s in all (53 s in another run of `scripts/determine_fermat.wls`, which prints this table). The hand-supplied column for this stretch is the library's, theorems about System symbols each by a tactic
script: `"binomialVanishes"`, `"binomialDiagonal"`, `"binomialOne"`, `"binomialAbsorption"` (lemma 5),
`"primeCancellation"` and `"euclidLemma"` (lemma 4), 165 tactic steps, 75 of them for the cancellation. Given
`"binomialVanishes"`, `TypeTheoryDetermine` proves `"binomialDiagonal"` itself in 0.9 s. The library keeps scripts,
which build without a search.

What the saturation needed:
- **The order of rewriting.** The instances apply in this order:
  1. every rule but those that feed on themselves, outermost first;
  2. then the rules that feed on themselves, the remainder of a sum and of a product.

  Reductions apply eagerly after every rewrite, as the hypotheses do: a value (`Binomial[q + 1, q + 1] == 1`), a subterm
  (`Mod[Mod[x, s], s] == Mod[x, s]`) and an arithmetic normal form. So the binomial theorem rewrites `(a + 1)^q (a + 1)`,
  the one form of `(a + 1)^(q + 1)`, before the remainder of a product splits it. Absorption rewrites
  `(k + 1) Binomial[q + 1, k + 1]` before the same law does. The freshman's dream applies at `Mod[(a + 1)^p, p]` before
  the binomial theorem inside it. Pascal's rule never sees the `Binomial[q + 1, q + 1]` the diagonal reduces. The
  simulated rewriting that finds the instances at the target follows the same order, so it finds instances on the terms
  the tactics will produce.
- **Six rounds** of instances at the target as rewriting leaves it; the freshman's dream takes five.
- **An unknown from the goal's terms.** Of the cancellation, `PrimeQ[p]`, `1 <= a`, `a < p` and `Mod[a b, p] == 0`
  imply `Mod[b, p] == 0`, and the match leaves `a` open. Where the prover may nest itself, an unknown that stands in the
  natural numbers' arithmetic, and in no equation that would determine it, takes each sum `x + 1` and each natural
  variable of the target in turn. The candidates' premises are proved in order, and only the first candidate proved is
  kept. For step 6 that candidate is `k + 1`, and the premise `Mod[(k + 1) Binomial[q + 1, k + 1], q + 1] == 0` is proved by
  the whole prover through absorption.
- **The split of a positive variable with nesting on** is the provers' last strategy, so step 6 splits the prime into
  `q + 1` first.
- **Time.** A saturation attempt runs its tactics only where the simulated rewriting closes the equation, premises are
  proved once per statement (`closedStatementProof`), and only an equation is tried as a rewrite. A proof state's goals
  are read from its data: the property `"Goals"` built every goal's display on each check, most of a saturation's time
  under forty hypotheses (18 s to 1.6 s on the freshman's dream). The sums below a prime went from 19 s to 7 s.

Two findings on the way:
- A local definition with a pattern variable, `proofOf[premise_] := prove[premise]`, also replaced the variable of
  the prover passed in, `Function[premise, ...]`. Its premise proofs came back unevaluated, and the kernel refused the
  term as ill-formed.
- `"PolynomialReduce"` proves absorption's step from Pascal's rule twice and the hypothesis at two points, which are
  polynomial identities with cofactors `j + 2` and `n + 1`.

The last row needs nothing new: the theorem in `Mod` form and the bridge `"divisibleOfEqualRemainders"` close it.

Next: `Sum` in elaboration (E7), so that `binomialSum` is read from a Wolfram Language definition, and the tutorial (P4).

**2026-12-01, general capabilities, measured on the library itself.** The tutorial (P4) is
Tutorials/DeterminingFermatsLittleTheorem.md, in 0.66.2. The user asked next for general improvements, not more tuning
for this theorem. The measure is now the library's own theorems: each is given to `TypeTheoryDetermine`, with
`TimeConstraint -> 60`, in the environment of the declarations before it, and counted when proved without its script.
In `"NumberTheory"` that was 11 of 24, and is now 14 of 24 in one run on wl-build4.

| Capability | What it closes |
|---|---|
| A closed premise, as `PrimeQ[7]`, tried by `"Decide"` | a theorem used at numbers, where the premise is decidable |
| A hypothesis and its negation, or a disjunction whose disjuncts the hypotheses each refute (`"Contradiction"`) | Euclid's contrapositive, from Euclid's lemma's disjunction |
| A negated equation that meets the equation proved by arithmetic | `Mod[k, s] + 1 < s` from `Mod[k, s] < s` and `Not[Mod[k, s] + 1 == s]` |
| An order of natural numbers by its totality, the other case refuted | `k <= n` where `Binomial[n, k]` is not 0 |
| A theorem's disjunctive conclusion split into cases, where each case settles the target as polynomials | the division identity's step at `k + 1` (`"remainderQuotientSuccessor"`) |
| A disjunctive target by one of its disjuncts | |
| A number matched as a successor, `k + 1` at `1` with `k == 0`; sums and products of numbers folded | `Binomial[n, 1] == n` by Pascal's rule |
| The split of a positive variable inside an induction's step: it closed every goal of the state at depth 1, the induction's other case among them | `Binomial[n, k] == 0` where `n < k`, by induction on `n` for every `k` |
| `TypeTheoryConsequences` specializes a premise it decides at the smallest values where it holds | the period 2 of a function each even number is a period of |

Two costs to remember:
- **Case analysis on every disjunctive instance** took the time induction needed. The power laws of `Mod` went from 2 s
  to undetermined. Now the cases of a disjunction are tried only where its equations settle the target as polynomials,
  and not in the provers' early saturation.
- **A comparison in one kernel misled.** The variant run second reused the first's caches, so it looked fast.

The same measure on the other libraries, with `TimeConstraint -> 30`, is a first baseline: the integers' 40 of 51 and the rationals' 69 of 135. Most of the rationals' left are orders, `rationalLessEqual...`, and cross-multiplied equations, where the integers' order and the quotient's classes meet.

The 10 left in `"NumberTheory"`: absorption, the uniqueness of the quotient and of the remainder, the cancellation and Euclid's lemma, and
the five theorems of the bridge to the integers. Next for absorption: a split at a recursion site where nothing makes the
variable positive, and a theorem with an arithmetic left side found by its applications of a lemma's head, for the
cofactor search to combine.

**Absorption by `TypeTheoryDetermine`.** With `TimeConstraint -> 60` in the library's environment before it,
`"binomialAbsorption"` is proved in 15 to 25 s. The proof is induction on `n` for every `k`, with a split on `k` in the
step. It needed four general capabilities:
- **A split without positivity.** A natural variable at a recursion site is split also where nothing makes it positive,
  and its case 0 is proved, not refuted.
- **Arithmetic left sides found inside.** A theorem whose left side is arithmetic is also found by its applications of a
  lemma's head, as the induction hypothesis `(k + 1) Binomial[n + 1, k + 1] == ...` at `Binomial[n + 1, j + 1]`.
- **The cofactor search.** Where the target's sides are equal as polynomials given the equations of the hypotheses and
  instances, by a Groebner basis, the saturation attempts it by `"PolynomialReduce"`. Absorption's step is such a
  combination, of Pascal's rule twice and the hypothesis at `j` and `j + 1`, with the cofactors `j + 2` and `n + 1`.
- **One form for sums.** A sum of a term and numbers is the term and one number, `(x + 1) + 1` as `x + 2`, and `k + 1`
  matches `x + 2` with `k == x + 1`.

One bug found on the way: an instance taken at a site under a binder, as Pascal's rule inside the hypothesis
`ForAll[k, ...]`, held a loose bound variable, and the kernel refused every proof built with it. Sites under such binders
are left out now. With `TimeConstraint -> 30` the counts stay 14, 40 and 69, since absorption needs the longer budget.
Euclid's lemma is not proved even with `TimeConstraint -> 300`. Its parts are: the remainder of a factor,
`Mod[a b, p] == 0` implies `Mod[Mod[a, p] b, p] == 0`, proved now by rewriting and the cofactor search; and
`Not[Mod[a, p] == 0]` implies `1 <= Mod[a, p]`, by an order's totality. Their composition through the cancellation, with
`Mod[a, p]` for the unit, is not found yet.

**The arithmetic of the integers and the rationals.** Their operations, `"rationalSubtraction"` and the rest, are named by
strings and are no heads that find lemmas, so that their laws of a ring do not rewrite everything. An equation about
them was found nowhere: the rationals' `(y + z) - (x + z) == y - x` never rewrote the premise
`0 <= (y + z) - (x + z)` of the order's definition by differences. Such an equation now rewrites where it makes the term
smaller and permutes nothing, found at the applications of those operations. With `TimeConstraint -> 30` the rationals'
count goes from 69 to 73 of 135: the order respects addition on both sides and negation, and a negation's sign. The
integers and the number theory stay at 40 and 14. Transitivity of the rationals' order needs
`z - x == (y - x) + (z - y)`, whose right side has a variable its left side lacks.

It now comes by a backward step modulo the ring. A theorem's conclusion `R[c, f[a, b]]`, as the closure of the nonnegative
under addition `0 <= a + b`, meets the target `R[c, T]`, as `0 <= z - x`, where two known `R[c, t]`, as `0 <= y - x` and
`0 <= z - y` from the hypotheses, give `f[t1, t2]` equal to `T` as a polynomial. The bridge `T == f[t1, t2]` is proved by
`"Ring"` and rewrites the target to the instance's conclusion. For that the polynomials read the integers' and the
rationals' ring operations, and the cheap filter of an attempt by rewriting also takes a rewritten target that is an
instance's conclusion. With `TimeConstraint -> 30`: the rationals 78 of 135, from 73; the integers 40 and the number
theory 14 unchanged.

**2026-12-02, soundness, a refactor, and textbook statements.** `TypeTheoryTermination`'s weight method weighed a rule's
written left side, pattern syntax included, so `f[a_Integer] := f[a + 1]` was `"Terminating"`; a named blank is now a
variable, the weights apply only to constructor right sides, and an integer recursion is analyzed only where its
definitions call no other code (released in 0.68.0). `TypeTheoryAssumptions` reads a `Reduce` solution with a parameter as
a congruence and compares the statement's own terms where `Reduce` solves nothing: `Mod[a + b, s] == Mod[a, s] + Mod[b, s]`
gets `Mod[a, s] + Mod[b, s] < s`.

At the user's request `Proofs/Superfunctions.wl` (8,900 lines) became the area `Superfunctions/`, fifteen files by
component, with the 162 helpers that cross files scoped and their usage messages written; thirteen of them were
ProofStates.wl's own private helpers, copied once, now scoped there and shared.

A probe of textbook statements in the finished environments (`Prelude`, `Integers`, `Rationals`, `NumberTheory`) proved
16 of 24 at first. The remainder's theorems assume `1 <= s`, so a statement without that premise needs the divisor split
into 0 and a successor, with `"remainderZero"`, `Mod[n, 0] == n`, for the case 0; a variable the target compares with 0
splits too; and the prover's last strategy unfolds a predicate whose definition is an equation of natural numbers or
integers, `Divisible[n, m]` to `Mod[n, m] == 0`. The integers' order, which finds no lemmas forward, became a relation of
facts: found backward, bridged modulo the ring, with `"integerNonnegativeMultiplication"`. Now 22 of the 24 are proved; the
two left are the transitivity of `Divisible`, which needs a quotient multiplied out, and `Mod[n^2 + n, 2] == 0`, which
needs a sum rewritten as `x + 2 k`. Library benchmark at `TimeConstraint -> 30`: the integers 40 of 51, the rationals 80 of
135, the number theory 17 of 28 (the 14 of 24 before, and three of the four theorems added).

**2026-12-02, later: the remaining textbook statements, sums, and the time a proof is given.** The two textbook
statements left are proved: the remainders the hypotheses know solve a backward theorem's unknown at the target, so
`Divisible` is transitive, and a known remainder of a compound, the induction hypothesis `Mod[k^2 + k, 2] == 0`, reduces
the polynomials the unknown is solved from, so `Mod[n^2 + n, 2] == 0` and `Mod[n^3 + 2 n, 3] == 0` are proved by induction.
No zero divisors joined the library, with the prover cancelling a nonzero factor by cases. A regression found by the
tutorial's own cells: from 0.67.0 the first Fermat step took 35-48 s of the proof portfolio's 48 s share and was then given
up with 70 s left; `TypeTheoryDetermine` now runs the portfolio again with the time left (the old test of the steps had
each step among its environment's axioms, and now proves each from the steps before it only).

E7 is done for sums: `TypeTheoryFormalize` reads `Sum` and `Product` over `{k, 0, m}`, `{k, 1, m}` or `{k, m}` as the
recursion on `m`, and the tutorial's `binomialSum` is now a Wolfram Language `Sum`. `AllTrue` and `AnyTrue` over a `Range`
are still left. A definition by recursion that no theorem is about now gives the prover its equations
`c[x, 0] == z` and `c[x, m + 1] == s[m, c[x, m]]`, as theorems of an extended environment whose proofs are put in place of
their names: the sum of squares, Gauss's formula and Pascal's rule for the binomial sums need no rule stated first, and in
`"Integers"` the definition of `Mod` alone proves that a congruence respects sums. Library benchmark at
`TimeConstraint -> 30`: the integers 40 of 51, the rationals 80 of 135, the number theory 20 of 30.

Then three more, all for 0.71.0. Where the search with a definition's equations fails with time left, the prover
conjectures the lemma a statement about a sum may need from the values of its Wolfram Language function: the polynomial
of degree at most 4 through them, or a lower bound, proved and then a theorem of the search, so that
`4 cubes[n] == (2 triangle[n])^2` is proved with `2 triangle[n] == n^2 + n`, which no one stated. A Wolfram Language
function keeps its equations where theorems are about it, but for those a theorem states already, so that the binomial
theorem follows from Pascal's rule for the sums alone. And no proof search of the four functions keeps a fixed time
limit: `TypeTheoryConsequences` and `TypeTheoryTermination` scale theirs with `TimeConstraint` as the other two do. A probe
of twelve textbook statements about sums read from `Sum` proves ten; left are the geometric series, whose natural
subtraction truncates, and `n <= factorial[n]`, whose step needs the conjectured `1 <= factorial[n]` at a subterm that
only rewriting makes, which the saturation's second round does not take (an attempt at it did not reach the step).

The parity of an integer sum is proved: `"integerDivisibleAddition"` joined the library, a sum of two multiples of
`k + 1` a multiple, and `"evenAddition"` follows from it. Without its script too: the prover's last strategy unfolded a
predicate to the equation its head normal form is, so `EvenQ[x]` became the equation of `"integerMod"` and lost
`"integerDivisible"[x, 2]`, the form the theorems about divisibility are in; a predicate defined by another now unfolds
one definition deep, to it, and only one defined by an equation or an inequality to that.

E7 is done: the compiler lowers `AllTrue` over a `Range` to a loop, and the reading now gives it the definitions with the
quantifier inactive, which it leaves to the evaluator as it leaves `Sum`; `AllTrue[Range[l, m], p]` is the proposition
that every `k` with `l <= k <= m` has `p`, `AnyTrue` that some `k` has it and `NoneTrue` that none has, so trial
division is a definition. And `n <= factorial[n]` is proved, for `factorial` by recursion and as a `Product`: its step
was left by the closers of an induction, whose case writes `factorial[successor[k]]`, which no lemma's pattern `k + 1`
found; a case the closers leave, where it is an order, is now rewritten by the theorems that rewrite at its subterms,
normalized, and closed again, the conjectured `1 <= factorial[k]` and arithmetic doing the rest. Not an equation's: the
saturation rewrites those with its closure, and rewriting them in each failed induction took the seconds in which
absorption's proof is found at `TimeConstraint -> 30`. Eleven of the twelve textbook statements about
sums are proved, in a run at that commit. The one left is the geometric series as written in the natural numbers,
`(x - 1) g[x, n] == x^(n + 1) - 1`, whose subtraction truncates; it is proved without subtraction,
`x g[x, n] + 1 == g[x, n] + x^(n + 1)`, in 3.6 s, and in the integers, `g` read as a sum of integers for `x_Integer`, in
6.9 s.

A closed bounded quantifier is decided, as `trialPrime[7]` from the reading of trial division: a natural number bounded
by a closed term is split into its values, each case decided by its parts (the newest premise first, the decided
instance of the quantifier) and the case past the bound refuted by `"LinearArithmetic"`. `"LinearArithmetic"` works on
the natural numbers only, so an integer range `l <= d <= m` is first written `d == l + k` with the library's
`"integerOfNaturalLessEqual"` bounding `k` by `m - l`. A negated conjunction is refuted by one side, a negated universal
by an instance at the bound's values, which the `"Counterexample"` tactic does not translate where `Mod` is the
integers'. Probes on the Mac: `trialPrime[7]` proved in 1.4 s, `trialPrime[31]` in 8.1 s, `trialPrime[8]` refuted in
0.8 s, a square-free test at 30 proved in 12.7 s, where `TypeTheoryDetermine` gave each up before.

E5 in part: recursion on a natural number as it is commonly written. The recursive case may have a pattern test
`n_Integer?Positive`; one definition with an `If` on whether `n` is 0 is the recursion; a remembering body `f[n] = v` is
read as `v`; and values at `0, ..., c - 1` with a definition from the `c` values before, as Fibonacci, are a recursion on
nested pairs of consecutive values, `fib[n + 2]` definitionally `fib[n + 1] + fib[n]`. `WeakHeadNormalForm` of such a
term is exponential in `n`, each step naming the pair before several times and the reduction sharing nothing, while
`NormalForm` and the check of a decided instance are fast (`fib[40]` in 0.02 s). Left of E5: other arguments that
change (Pascal's rule), and in the prover two-step induction, which `fib[n] <= fib[n + 1]` needs. Next, for TypeTheory's
0.72.0: guards read as subtypes, `m_Integer?Positive` as `{m ∶ ℕ /; m > 0}`, which the prover destructures into a
natural number and the guard as a hypothesis.

Subtypes in the prover, for 0.72.0. TypeTheory reads `m_Integer?Positive` as `m ∶ {m ∶ ℕ /; m > 0}`; the prover
takes such a variable apart after introducing it, `"Cases"` giving the element and the proof of the guard, and reduces
the projections of `"subtype"[x, h]` left in the goal, which `"Cases"` does not. The search of instances runs over the
base type and keeps the tuples that meet the guard, each value built as `"subtype"[n, proof]` with the guard decided by
`"Decide"`, so that the kernel can check the refuting instance; a counterexample gives the element. `TypeTheoryAssumptions`
abduces from the element view of the statement, each subtype variable a natural number with its guard a premise, and
turns the candidates back into statements about the element: `PrimeQ[n〚element〛]` for
`ForAll[{Typed[n, Subtype[n |-> n > 0]], Typed[a, Naturals]}, congruentQ[a^n, a, n]]`, with the evidence of before. The
Fermat tutorial quantifies its congruences over the subtype; Fermat's theorem in the congruent form is proved from
`Mod[a^p, p] == Mod[a, p]` in 18 s on the pod.

The conjectured lemmas before the search. TypeTheory's 0.71.0 suite failed Saturation's `4 cubes[n] == (2 triangle[n])^2` on
the 4 CPUs of wl-build34 slot 1 every time; wl-build4 throttled to 0.4 CPU reproduces it. The search with the equations
ran first and took the whole share (9.8 to over 24 s throttled), the conjectures came after it in what was left, and
the retry repeated both. Measured throttled: triangle's closed form by induction alone 3.1 s, by the whole search 5.2 s
(it tries the environment's theorems first); cubes' closed form fails by induction, which `TypeTheoryDetermine` proves
by another stage in 6.5 s at full speed; the statement with triangle's lemma by induction 11.2 s, by the search 16.2 s.
The wrapper now proves the lemmas first, each by induction in an equal part of half of the time, and searches once with
the equations and the lemmas: Saturation.wlt 14/14 at 0.4 CPU, the Fermat steps included.

Recursion on the values before, the rest of E5. `fib[m]` is `R(m)〚0〛`, a part of the recursor's pair, so
`positionEquations`, which wants the recursor at the head, read no equations, and `fib[n] <= fib[n + 1]`, `fib[n + 1]
<= 2^n` and `fib[n] <= fib[n + 2]` were undetermined. Reduced only at the heads the definition, functions, the recursor
and projections give, `fib[m]`, `fib[m + 1]` and `fib[m + 2]` are `R(m)〚0〛`, `R(m)〚1〛` and `R(m)〚1〛 + R(m)〚0〛`;
the parts mapped back give `fib[m + 2] == fib[m + 1] + fib[m]`, which the kernel checks by computation, with the values
at 0 and 1 (`tupleEquations`, 0.04 s). With them the three statements are proved and the two-step induction the plan
expected is not needed: the step of `fib[n] <= fib[n + 1]` is `fib[m + 1] <= fib[m + 2]`, which the recurrence rewrites.
A recursion on three values before is not so lucky: the step of `trib[n] <= trib[n + 1]` has no `trib[m + 3]`. Where a
definition recurses on `k >= 2` values and the search fails in half of the time, the statement is proved as its
instances at `n, ..., n + w - 1` for `w = 2, ..., k` and taken as the first, by `"andEliminationLeft"`
(`consecutiveInstancesProof`); the tribonacci order is proved in 5.4 s. Each of these statements took 12 s before the
prover began: the search of instances computes `fib` by its Wolfram definitions, exponential in `n`, and went on past
every instance that ran out of its half second for its whole slice. It now stops at the third such instance in a row,
and its `"Bound"` is the largest value it evaluated, as `TypeTheoryDetermine`'s page says, where it was the largest it
would have tried.

Other arguments that change, the end of E5. Pascal's rule calls `b[n - 1, k - 1]`, and the reading of a recursion on
`n` took a call only with the other arguments as they are. Where the successor case calls `f` on `n - 1` with others
changed, the recursion's value at `m` is now a function of the other arguments: `R(0) = λk. base(k)`, `R(m + 1) = λk.
step(m, k, R(m))`, each call `f[n - 1, e]` read as `R(m)(e)` and `f[n, k]` as `R(n)(k)`. The motive is the type
`"Type"` gives, or that of the case at 0 as a function of the other arguments, `ℤ → ℕ` for `If[k == 0, 1, 0]` with
`k_Integer`, so `binomialByPascalGuarded` is `ℕ → ℤ → ℕ`, computes `Binomial` for `n <= 5` and `-1 <= k <= 6`, and is
Pascal's rule by definition. The same reading takes an accumulator, `f[n - 1, 2 a]`, and a nested call, `f[n - 1, f[n - 1,
k] + 1]`. A call in last position has its arguments at a level, `Level[1, n - 1]`, which the recursion did not see:
such a call was not read even with the other arguments as they are. The formalization ledger reads 17 of 21 (`binomialByPascalGuarded` added);
its first call loads the compiler and builds the environment, 48.7 s on the pod, which ran into the first definition's
60 s, so the script now does it before it times anything. Left: `binomialByPascal`, whose case `b[n_, 0]` has a literal
in the other argument, and E6.

Literal arguments, the textbook Pascal's rule. `b[n_, 0] := 1; b[0, k_] := 0; b[n_, k_] := ...` has three definitions
and a literal in each argument, and no reading took it. A definition with 0 at the recursion's position `p` is now a
case at 0, one with a pattern there a case of every `n` (or of `n >= 1` where a condition `successorGuardQ` accepts
says so), and an integer literal `c` at another position `q` the condition that the argument is `c`, its local
renamed to the last definition's (`literalCasesTranslation`). The cases at 0 and the cases of `n >= 1` are each an
`If` chain in their order, `b[0, k] = If[k == 0, 1, 0]` and `b[n + 1, k] = If[k == 0, 1, b[n, k - 1] + b[n, k]]`, read
as the recursion of the item before. `k_` has no head, and an argument the calls change with none is now an integer
where the environment has them, on which Wolfram's arithmetic is the integers': `binomialByPascal` is `ℕ → ℤ → ℕ` and
computes as Wolfram does for `n <= 5` and `-1 <= k <= 6`. The ledger reads 18 of 21; the three left are E6's two and
`sumOfSquares`, whose bound is an integer. Not read yet: a definition with a literal and no recursion, `f[x_, 0] := x;
f[x_, y_] := x + y`, whose case at 0 mentions `x` and so has no type of its own.

Definitions by `If`, in the prover. A definition read from `If[x <= 3, x, 3]` is `If` applied to the decision of
`x <= 3` that elaboration found, `"lessEqualDecidable"[x, 3]`, which does not compute where `x` is a variable: every
statement about `clampAtThree`, `largerOf` or `absoluteValue` was undetermined. `ifSplitProof` (Prover.wl, strategy 1a,
after the portfolio in half of the time left) opens the statement's variables, unfolds an application whose
definition's body is an `If` (`unfoldedOnce`, delta and beta only, so that a recursion's internals stay folded), and
eliminates the first open decision `d` by `InductiveRecursor[Decidable]`: the motive is the statement with `d`
abstracted, and in each minor `d` is `"decidableFalse"[c, h]` or `"decidableTrue"[c, h]`, so each `If` of it is its
branch by computation and the case's statement is the motive's instance up to computation. Each case gets the whole
prover, nested splits three deep. The false case's `Not[x <= 3]` was the next gap: the arithmetic proves
`3 < x \[Implies] 3 <= x` but not `Not[x <= 3] \[Implies] 3 <= x`. `negatedOrdersReversed` replaces each hypothesis
that denies an order by the disjunct of a totality theorem it does not deny, `"lessEqualTotality"`'s `n < m` for
`Not[m <= n]`, and gives the hypothesis back by eliminating the totality's `Or`, the denied side by `False`. Proved:
`clampAtThree[x] <= 3`, `clampAtThree[x] <= x`, `x <= largerOf[x, y]`, `largerOf[x, y] == largerOf[y, x]`, 0.5 to
1.7 s. The integers' order had no totality theorem, and the prover does not find one (`x <= y || y < x` of the
integers was undetermined): `"NumberTheory"` adds `"integerLessEqualTotality"` by the cases of `y - x`
(`"integerCases"`), the witness `j` of `y == x + j` or of `x == y + 1 + j`. The condition of
`absoluteValue[x_Integer] := If[x >= 0, x, -x]` is `"integerGreaterEqual"[x, 0]`, which the reversal unfolds one
definition deep to `0 <= x`. `0 <= absoluteValue[x]` is proved; `absoluteValue[-x] == absoluteValue[x]` is not: its
case `0 <= -x && 0 <= x` needs `-x == x`, the integers' antisymmetry.

Branching without `If`. The exposure unfolds an application whose one-step unfolding holds a closed `If` anywhere,
not only at its head, so `shiftedClamp[x_Integer?NonNegative] := 1 + If[x <= 3, x, 3]` is split too
(`shiftedClamp[x] <= 4`, 0.6 s). Elaboration reads `Which` whose last condition is `True` (the compiler's Core
gives it as nested `If`s with a last condition `True`, read as its branch), `Max` and `Min` (`If[x <= y, y, x]`,
`If[x <= y, x, y]`, more arguments paired from the left) and `Abs` (`If[x >= 0, x, -x]`, which was an axiom of
`$wolframSignatures`) as `If`. Proved: `signOf[x] <= 1` (1.6 s), `x <= Max[x, y]` (0.5 s),
`Min[x, y] <= Max[x, y]` (0.6 s), `0 <= Abs[x]` (1.3 s). Still undetermined: `0 <= signOf[x] x` (the cases need
the sign of a product), `distanceOf[x, y] == distanceOf[y, x]` of `If[x <= y, y - x, x - y]` (the case
`x <= y && y <= x` needs the natural numbers' antisymmetry used backward, to an equation), and the backward use of
antisymmetry in general: the prover does not reduce a goal `a == b` to `a <= b` and `b <= a`.

Equations by antisymmetry, cases by contradiction. `antisymmetryProof` (Prover.wl, strategy 1a2, half of the time left) proves an equation `a == b` under a hypothesis that is an order (`orderQ`, as written or one definition deep) as `a <= b` and `b <= a`, by `"lessEqualAntisymmetry"`, `"integerLessEqualAntisymmetry"` (new in `"NumberTheory"`, after `"integerOfNaturalInjective"`, which its proof uses) or `"rationalLessEqualAntisymmetry"`; the orders' proofs try no antisymmetry again (`$antisymmetryDepth`). The integers' linear arithmetic (`solveUnpackedIntegerLinearGoal`, Arithmetic.wl) gave up on `False`; it now proves `1 <= 0` with the same certificate search and applies `Not[1 <= 0]`, `"decideSoundness"` of the decision elaboration finds (`decidedRefutation`). `refutedCaseProof` tries that refutation on each case of an `If` before the whole prover, the negated orders reversed first. The case traces of `absoluteValue[-x] == absoluteValue[x]` showed each case proved alone and the whole failing: each split halved the time and each level ran the portfolio first, a second each, so the case `-x == x` two splits deep had under a second. The split now comes first (strategy 1) with three quarters of the time. Proved (pod, one run, TimeConstraint 30): `absoluteValue[-x] == absoluteValue[x]` 6.3 s, the same of `Abs` 6.2 s, `absoluteValue[absoluteValue[x]] == absoluteValue[x]` 5.3 s, `distanceOf[x, y] == distanceOf[y, x]` 2.4 s. The traces of `0 <= signOf[x] x` showed two faults of the exposure: an application that holds an If already, `"integerLessEqual"[0, "integerMultiplication"[If[...], x]]`, was unfolded because its unfolding holds that If, to the `Exists` and `QuotientLift` of pairs that the arithmetic does not read (it now stays folded), and `FirstCase` found the innermost If first, `x == 0` inside the Which, so that each branch of the outer If was split again (the outermost is split first now, `SortBy[Position[...], Length]`). Proved: `0 <= signOf[x] x` 1.5 s, `signOf[x] absoluteValue[x] == x` 4.9 s, and `signOf[x] <= 1` in 0.8 s, from 1.6 s.

Literal arguments outside a recursion. Definitions that call none of them (`recurringDefinitionsQ`) are read first as a chain of conditions, after `literalArgumentsAsConditions` rewrites each `Same[{q}, HoldComplete[c]]` of an integer or string `c` into a `Bind` of the argument, the head the last definition but a catch-all gives it, and `Guard[Equal[argument, c]]`, as `literalCase` does inside a recursion, and binds each argument of no name, as `_Integer`, to a private `argumentq`. `addOrKeep[x_, 0] := x; addOrKeep[x_, y_] := x + y` reads `If[y == 0, x, x + y]` and `smallName[1] := "one"; smallName[2] := "two"; smallName[_] := "many"` two Ifs, each an axiom before ("Type", "Pattern"); `conditional[c, True, False]` is `c` now, so that `zeroQ[0] := True; zeroQ[_Integer] := False` is the proposition `argument1 == 0`, not `argument1 == 0 && True`. Definitions with no value for the other arguments, `f[0] := 1; f[1] := 2`, stay an axiom ("Definitions"). `stepOf[0] := 1; stepOf[n_Integer] := 2 n`, a natural recursion whose step ignored the recursion's value, reads `If[n == 0, 1, 2 n]` now. The elaborator fixed the If's type from its first branch, the literal 1 a natural number, and then rejected `2 n` of the integers, so that the reading fell back to the natural numbers; TypeTheory's 29a4d71 (Elaboration.wl, `withWaitingLiterals`) elaborates once more with such literals waiting for the argument that decides their type, and the reading is on the integers.

Integers as bounds, and the benchmark. `scripts/formalize_number_theory.wls` read 18 of its 21 definitions in `"NumberTheory"` after the literal arguments (15 at phase 1), and 19 with `Sum` of an integer bound: `sumOfSquares[n_Integer] := Sum[k^2, {k, 0, n}]` is the recursion at `"integerNormalPair"[n][[1]]`, max(n, 0) as a natural number, under `If[0 <= n, ..., 0]` (from 1 the recursion's value at 0 is empty already), taken only where every variable of the bound is an integer binder (`integerBoundQ`), since `n - 1` of natural numbers stops at 0 and would make the sum at `n == 0` the body at 0. The values agree with Wolfram's from -2 to 4. Left: `gcdByEuclid` and `powerModBySquaring` (E6). `TypeTheoryTermination` is undetermined on both and on Euclid over the natural numbers (`"SearchExhausted"`): its recursions are on one integer, and E6 needs S6 first, a measure of several arguments with the lemma `Mod[a, b] < b`, before a reading by fuel can be faithful.

S6, a decreasing argument. `Superfunctions/RecursionTermination.wl` (`decreasingArgumentTermination`, after the structural reading and before the rules in `terminationSymbol`) takes the clauses in DownValues order: argument patterns an integer literal, `x_` or `x_Integer`, with a test of a short list or none; bodies of arithmetic, comparisons, `If` and `Which` (`$recursionOperations`), calling no other code, no call inside a call or a condition. Each call gets its path: the `If`/`Which` conditions, the clause's tests and condition, and the negation of each earlier clause's match, kept only where every part of it can be stated. For a measure position `m`, the positions it depends on are closed under the names its calls' arguments mention; those are modeled as natural numbers (precondition `Element[x, NonNegativeIntegers]`, or `0 <= x` for `x_Integer`, unless every recursive clause tests the argument `NonNegative` or `Positive`), or as integers where every recursive clause types them `Integer`. The obligations: decrease, `Positive < caller + Negative` for an argument `Positive - Negative` (the probe: `n != 0 \[Implies] n - 1 < n` over the natural numbers is undetermined, `1 <= n` proved in 1.2 s), no truncation `Negative <= Positive`, each divisor `1 <= d`, with the integers `0 <= caller`. A hypothesis is translated only where its reading agrees with Wolfram's on the modeled numbers (no subtraction of natural numbers, `Mod` and `Quotient` by a positive literal, none at all with the integers, whose `Mod` I did not check against Wolfram's floor); with the natural numbers `0 <= t` holds and `t != 0`, `0 < t` are `1 <= t`, the form of `"remainderLess"`. A sample of 0 to 6 (integers -4 to 4) refutes a wrong measure before any proof. On wl-build4: `gcdByEuclid` conditionally (1.3 s, measure `b`, the obligation `1 <= b \[Implies] Mod[a, b] < b`), the natural Euclid terminating (0.5 s), `powerModBySquaring` conditionally (2.3 s, two obligations), halving conditionally (1.2 s); `climbing` stays undetermined and `swapping` a lasso. Not yet: lexicographic measures (Ackermann), sums of arguments, hypotheses that pull further arguments in, `With` and `Module` in bodies. E6 takes the measure and its precondition next: a reading by fuel `measure + 1`.

E6, the reading by fuel. Where no reading translates a symbol's definitions, they call the symbol, and the axiom would
stand for it, `formalizeProgram` tries `fuelDeclarations` (Elaboration/WolframDefinitions.wl): S6's analysis
(`decreasingArgument`, which gives the clauses, the measure's position, the positions it depends on and the mode beside
the result) in the formalization's environment, natural numbers only, within 15 s. The fuel is a symbol of its own
(`Unique`, no DownValues), whose statements are made from the clauses, nothing of them evaluated:
`fuel[0, x1, ..., xn] := v` with `v` the first value of a clause that calls nothing (a branch of its `If` or `Which`),
and `fuel[k_Integer?Positive, x1, ..., xn] := chain`, the clauses in order up to the first that matches every argument,
each under the condition of its literals (`b == 0`), its tests and its condition, every call `f[args]` written
`fuel[k - 1, args]`. Each `xq` is named by the last clause naming its position, `_Integer?NonNegative` at the measured
positions and `_Integer` where every clause gives that head. ToCore lowers the statements, and the existing readers read
them: the natural recursion with "Varying" arguments (`otherNaturalTestQ` lets the recursion's other arguments be tested
`NonNegative` and typed natural numbers). The fuel's value `Function[{k, x1, ..., xn}, recursor[..., k][x1, ..., xn]]` is
inlined at `x_m + 1` and checked, so that the definition is one constant. Faithful because the measure falls by at least 1
at each call and stays a natural number: from `x_m` a chain of calls is at most `x_m` long. The first version refused a
clause that subtracts from a measured argument or a call's value outside the calls' arguments: the reader read every
difference of natural numbers in them, stopping at 0, so `countdown[n_] := If[n - 5 == 0, 0, If[n == 0, 1,
countdown[n - 1]]]` would read 0 at 3 where Wolfram gives 1, as `f[n_Integer?NonNegative] := If[n - 5 == 0, 0, 1]` did
before E6. Differences (below) fixed that, and countdown reads through fuel. On wl-build4:
`gcdByEuclid` 1.1 s, `powerModBySquaring` 1.8 s, `gcdByIf` 0.6 s, `halvingSteps` 0.9 s, each a definition whose values
agree with Wolfram's (16, 16, 9, 6 samples); `trapped` stays an axiom at once. `stepTwo[x_Integer, n_Integer]` read as a
definition too, 1.5 s, but over natural numbers `n`, where Wolfram's takes `n` below 0: a measured argument with the head
`Integer` and no test `NonNegative` or `Positive` is refused now (`integerMeasureQ`); reading it needs the integers'
mode and a fuel of `max(n, 0) + 1`. TypeTheoryTermination formalizes with `$fuelReadings = False`, so that it reports
S6's measure and proofs and not a structural recursion that rests on them. Next: the unfolding equation, `gcd[a, b] == If[b == 0, a, gcd[b, Mod[a, b]]]`,
proved from the fuel's lemma that more fuel gives the same value.

Differences. The reader read `a - b` of natural numbers as the natural numbers' subtraction, which stops at 0: elaboration
takes the meaning of `Subtract` that fits without a coercion first. `translatedCore` now reads `Plus` with a negative
part, and `Subtract`, through `differenceRead`. A difference is left as it is where a variable in it is a binder of the
integers or the rationals, or a number in it is no integer: elaboration takes their subtraction. It is also left as it is
where `a >= b` is known (`knownAtLeastQ`): b is 0, a is a sum with a number at least b in it, or a bound says so.
The bounds come from `$branchConditions`, the conditions that hold where the term is, and from a subtype argument's
condition (`subtypeBounds`). `$branchConditions` holds the If branches around the term, the guard of its definition
and the negated guards of the definitions before it in a chain. `differenceBounds` reads a bound on an integer
difference, as `Not[n - 3 <= 0]` in `Max[n - 3, 0]`. Anywhere else the difference is `"integerSubtraction"[a, b]`,
and the reading fails with "Form" where the environment does not declare it (`$integerDifferences`). On wl-build4
`fiveAway`, `gap` (still ℕ → ℕ → ℕ), `below`, `countdown`, `stepDown` (`n - 2` under `Not[n <= 1]`), `clipped`
and Pascal's rule compute as Wolfram does. `Abs[n - 3]` of a natural `n`, whose If has a natural first branch and an
integer second, is a definition ℕ → ℤ with Wolfram's values: where a later argument fails the type an earlier one
decided, elaboration is done once more with the earlier one waiting (`withWaitingArguments` in `Elaboration.wl`), so
the second branch decides ℤ and the first is coerced to it.

Factorial and GCD (L1, second part). `"NumberTheory"` defines `Factorial` by the recursor of the natural numbers and
`GCD` of natural numbers as E6 reads Euclid's algorithm, through fuel: `"gcdFuel"[k, a, b]` runs at most `k` steps
and `GCD[a, b] := "gcdFuel"[b + 1, a, b]`. The fuel's lemma, `"gcdFuelAgree"`, says that two fuels above `b` give the
same value: induction on one fuel, generalizing the other and both arguments, cases on the other fuel and on `b`, and
`"remainderLess"` to keep `Mod[a, b]` below both fuels at the step. The unfolding equations follow, `"gcdZero"`
by computation and `"gcdStep"`, `1 <= b \[Implies] GCD[a, b] == GCD[b, Mod[a, b]]`, by cases on `b`, the `If`
reducing at a successor, and the lemma at fuels `b` and `Mod[a, b] + 1`. This is the unfolding equation the E6
paragraph left next, written once by hand for `GCD`; deriving it for every fuel reading is the general step. With the
equations, `TypeTheoryDetermine` proves `n <= n!` and the step of the algorithm, and a definition that calls `GCD`,
as `Quotient[a, GCD[a, b]]`, is read as a definition. Its divisibility theorems are inductions on the fuel too, the
strong induction on `b` a textbook takes: `"gcdFuelDivides"` (a conjunction, which the induction needs whole) and
`"gcdFuelGreatest"`, the step at `b = c + 1` through the division identity, with the natural numbers'
`"divisibleMultiple"`, `"divisibleAddition"` and `"divisibleCancellation"`, each splitting the divisor into 0 and a
successor. The library states the conclusions one by one, `"gcdDividesFirst"` and `"gcdDividesSecond"`: the
prover finds a theorem backward by its conclusion as a whole, so `Divisible[a, GCD[a, b]]` was undetermined in 29 s
with the conjunction alone and is proved with its own theorem.

Stage 6 for Euclid's algorithm, by computation. `gcd[a_, 0] := a; gcd[a_, b_] := gcd[b, Mod[a, b]]`, read through fuel,
and `gcdByIf[a_Integer?NonNegative, b_Integer?NonNegative] := If[b == 0, a, gcdByIf[b, Mod[a, b]]]` are each the recursor at `b + 1` with the step of
`"gcdFuel"`, so `gcd[a, b] == GCD[a, b]` is `"Reflexivity"`: the theorem that identifies the algorithm with its
meaning holds by computation, and `TypeTheoryDetermine` proves it in 0.4 s. The prover's lemmas meet the names in a
theorem's conclusion, though, so `Divisible[a, gcd[a, b]]` found no theorem. Synonyms (`librarySynonyms` in
`Superfunctions/Prover.wl`): at the top of a search, each definition of a user symbol that the statement applies is
compared by `definitionallyEqualQ` with the definitions of the same type that the environment's theorems are about,
named by a System symbol or a string (`libraryVocabulary`), and the statement is proved with the first equal one in its
place; the proof is the original's by conversion (`convertedProof`). On wl-build4 `euclidean` finds `GCD` and
`myFactorial[0] = 1; myFactorial[n_Integer?NonNegative] := n myFactorial[n - 1]` finds `Factorial`; `Divisible[a,
euclidean[a, b]]`, the greatest law, the algorithm's step and `Divisible[a b, euclidean[a, b]]` are proved in 0.6 to
0.7 s each. Repeated squaring is no synonym of `PowerMod`: it reads in the integers and computes otherwise, so its
identification needs induction on the fuel, the open part of stage 6.

Covering clauses. A survey of 14 common definitions in `"NumberTheory"` read 8. Three of the six axioms,
`digitSum[0] = 0; digitSum[n_Integer?Positive] := Mod[n, 10] + digitSum[Quotient[n, 10]]`, the binary length and
repeated squaring of natural numbers, had their decreases proved by TypeTheoryTermination, and Pascal's rule in three
clauses too: the fuel's chain stopped at the first clause that matches every argument, and `Positive[n]` after
`n == 0` is a condition. `coveringCases` ends the chain in a case never taken, a value of the chain that does not call,
where the clauses' conditions cover every argument, which `conditionsCoverQ` asks `Resolve` over the integers, only
for linear conditions on natural and integer positions, the names renamed to fresh symbols and checked before anything
evaluates. Each clause keeps its condition, so Pascal's `n - 1` reads under `Positive[n] && Positive[k]`
(`conditionBounds` reads `Positive` now). A position that every clause gives a natural literal or tests
`NonNegative` or `Positive` with the head `Integer` is a natural number of the fuel (`naturalPatternQ`), as
repeated squaring's base, whose condition `NonNegative[a]` left the negative integers to no clause. All four compute
as Wolfram does on wl-build4. The other three axioms: `divisorSum` (a `Sum` whose body is an `If` on `Divisible`,
"Form"), and `triangular` and `catalan`, whose `/` is the rationals' ("Type").

Sums up to a positive argument. `divisorSum[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, 1, n}]` was
"Form" because its bound `n〚"n"〛` was no natural number to `naturalTermQ`, which knew only binders of
`NonNegativeIntegers`; it now takes the part of a binder of a subtype of them as one. `perfectQ[n_Integer?Positive] :=
divisorSum[n] == 2 n` then did not type, passing `n〚"n"〛 ∶ ℕ` where `divisorSum` takes the subtype: among the candidate
values of `formalizeProgramOnce`, `subtypeArgumentsPassed` passes the binder itself where the callee's parameter is of
a subtype, and the definition's check decides whether the subtypes agree, so `callsBelowTwo[n_Integer?Positive] :=
belowTwo[n]` with `belowTwo[n_Integer /; n > 1]` stays "Type". `calledHeads` no longer declares `Part` an axiom for
the part in a summand. `TypeTheoryDetermine` proves 6 and 28 perfect and refutes 12 on wl-build4.

Idioms of counting and rounding. A second survey of 20 common definitions read 3: the forms people write to count and
round were not read. `Boole`, `Floor` and `Ceiling` have no meaning in the environment, and the compiler lowers
`Total[Table[...]]`, `Length[Select[Range[n], p]]` and `Count[Range[n], k_ /; c]` to loops (the "Steps" form of Core).
`idiomsRewritten`, before `ToCore` in both readings and before the analysis of a decreasing argument (also in
`TypeTheoryTermination`), writes each as the form it equals on the integers: `If[c, 1, 0]`, `Quotient[x, y]`,
`Quotient[x + k - 1, k]` for `Ceiling[x/k]` with `k > 0`, `Sum`, and a sum of `If[..., 1, 0]`, a pure function's slot
named by a fresh symbol. The idioms are replaced as written (`HoldPattern[Verbatim[...]]`), since `Count`'s argument
is a pattern itself. The divisor counts by `Boole`, `Select` and `Count`, Euler's totient by `Boole`, halving by
`Floor` and `Ceiling`, sums by `Total[Table[...]]`, and the binary length by `Floor[n/2]`, read through fuel, compute
as Wolfram does: 13 of the 22, the survey with those two forms added, read on wl-build4. Left: `Nest` and `Fold` (recursions the compiler lowers to loops, read since; below), loops in `Module`, `IntegerDigits`,
`PrimeQ` without a `Decidable` instance in a sum, `n/2` under `EvenQ` (exact only by a proof), and a recursion on one
clause `n_Integer?Positive` whose conditions leave 0 to none (`oddPart`, the 2-adic valuation).

Nest and Fold. `rangeQuantifiersInactive` gives the compiler `Nest[f, x, n]` and `Fold[f, x, Range[...]]` inactive
(their rules under `HoldPattern`: `Fold[f_, x_, range_Range]` evaluated folds over the pattern itself), and
`iteration` reads the inactive call as `InductiveRecursor` at the count, of a step of `iterationIndex` and
`iteratedValue`: `f` of the value for `Nest`, `f` of the value and of `k + 1` for `Fold` over `Range[n]` or
`Range[1, n]`, and of `k` with count `n + 1` over `Range[0, n]`. `appliedFunction` reads `f` of one or two variables:
`Function` closed (`Quote`) or of locals (`Interpret`), a pure function with `#1` and `#2`, or a name (`Global`, a
symbol here, as `Times`). The values are natural numbers where the initial value and the step are, and integers
otherwise. On wl-build4 `Nest[Function[x, a x], 1, n]` of an integer `a` is `ℤ → ℕ → ℤ`, and `Nest[2 # + 1 &, 0, n]`,
`Fold[Times, 1, Range[n]]`, `Fold[Function[{acc, k}, acc + k^2], 0, Range[n]]` and `Fold[#1 + #2 &, 0, Range[0, n]]`
compute as Wolfram does; a `Fold` over `Range[2, n]` is "Form".

Deciding primes. `PrimeQ` of `"NumberTheory"` had no `Decidable` instance: `TypeTheoryDetermine` left `PrimeQ[7]`
undetermined (SearchExhausted), and `primeCountByBoole`, `Sum[Boole[PrimeQ[k]], {k, 1, n}]`, was "Type". The
library now has `"boundedForAllDecidable"`, the decision of `ForAll[k, k < m \[Implies] property[k]]` by recursion on
`m` for any property with decisions, which at `m + 1` decides `property[m]` first and stops where it fails; and `"primeDecidable"`, an instance, which decides `2 <= p` and then the divisors below a
bound `s` with `p < s s`. A search up to `p` itself went deeper than the kernel recurses (8000 calls) from
`PrimeQ[7919]` on, a composite `p` too, since the search stops only at its largest proper divisor. The bound is
`"squareRootBound"`, Newton's iteration from `p` down to the first `x` with `x x <= p`, plus 1, its recursion on `p`
taken lazily; the decision checks `p < s s` by computation and takes `p + 1` where it fails, so the iteration needs no
proof. `"divisorsBelowSquareRoot"` gives all the divisors from those below `s`, each 1 or `p`: a divisor `d` at `s`
or above has its cofactor `Quotient[p, d]` below `s` (else `s s <= d Quotient[p, d] == p`, by `"NonlinearArithmetic"`),
so the cofactor is 1, and `d` is `p`, or `p`, which `s <= d <= p` excludes. Its two lemmas, `d <= p` for a divisor `d` of a positive `p` and the cases of
`k < j + 1`, are proved where they are used: as theorems of the environment, whose conclusions are an order and a
disjunction of variables, the provers would try them at every such goal. On wl-build4
`Decide[PrimeQ[7919]]` takes 0.4 s, `PrimeQ[1000003]` 5 s and the composite 1000001 6.4 s; `TypeTheoryDetermine`
proves `PrimeQ[997]` in 0.4 s by Decide, and `primeCount[30]` is 10.

Exact quotients. `n/2` is a rational number, and `collatzStep[n_Integer?Positive] := If[EvenQ[n], n/2, 3 n + 1]`
was "Type". `exactQuotientsRewritten`, the last step of `idiomsRewrittenIn`, writes `x/k` as `Quotient[x, k]` where the
conditions it is under say that `k` divides `x`: `conditionDivisors` reads them from a condition that holds (`EvenQ[x]`,
`Divisible[x, k]`, `Mod[x, k] == 0`, `OddQ[x]` for `x - 1` and `x + 1`, conjunctions) or fails (`OddQ[x]`, `EvenQ[x]`
for `x - 1` and `x + 1`, `Mod[x, k] != 0`, disjunctions), and `exactQuotientsIn` carries them into the branches of
`If` and `Which` and a right side's condition, from a left side's `x_?EvenQ` and condition. A failing `OddQ[x]` says
`x` is even only for an integer (`OddQ[2.5]` is `False`), so `x` must be a polynomial of the left side's `_Integer`
names there; and a divisor is forgotten inside `Function`, `Module`, `With`, `Block`, `Table`, `Sum`, `Product` or
`Do` binding a name of `x`. The analysis of a decreasing argument sees the quotient too, so
`halvingSteps[n_Integer?Positive] := If[EvenQ[n], 1 + halvingSteps[n/2], 1 + halvingSteps[n - 1]]` reads through fuel.
A statement whose quotients change is built as `rewrittenDefinition[lhs, rhs]` and given `SetDelayed` after: a rule
whose right side has `SetDelayed[lhs, new]` renames the pattern names spliced into it, `n_` to `n$_`, and not the
`n` of the body, which broke every definition in a first version; an unchanged statement is returned as it was, and
an atom, a `Rational` a `With` put in a definition, is not taken apart as `head_[arguments___]` matches it.

Loops. `Module[{s = 0}, Do[s += k, {k, n}]; s]` is how much Wolfram Language code sums, and the compiler lowers it
to a loop that updates `s` in place, which the reading has no form for. `idiomRewritten` gives a `Module` of one local
whose body is an initial assignment, a `Do` and a result the `Fold` or `Nest` it computes: `stepValue` writes the
update as the local's value after one step (`s = e`, `s += e`, `s -= e`, `s *= e`, `s++`, `s--`, under `If[c, u]`
as `If[c, step, s]` and `If[c, u, v]`), refusing an update that assigns anything else; `loopValue` makes
`Fold[Function[{s, k}, step], init, Range[bounds]]` of a `Do` over `{k, n}` or `{k, l, m}` with integer polynomial
bounds free of `s` and `k`, and `Nest[Function[s, step], init, n]` of `{n}`; and the result is the result with `s`
written as that value (`substitutedBody`), where it neither assigns nor binds `s` again, since the reading does not
read the `Let` that `With` becomes. The Function is built with an inert head for the reason above. Both sides do
nothing on an empty range and bind `s` and `k` lexically, as the `Module` and the `Do` scope them, so the rewriting is
an equality; the rewritten loop then meets the other idioms in the next round, `k/2` under `EvenQ[k]` becoming
`Quotient[k, 2]`, and the reading of `Fold` and `Nest` as recursions (`iteration`) does the rest.

Recursions on the positive numbers. `oddPart[n_Integer?Positive] := If[OddQ[n], n, oddPart[Quotient[n, 2]]]` and
the 2-adic valuation were axioms ("Recursion") although `TypeTheoryTermination` proved them in 2.5 s: the fuel's chain
needs a last case that is never taken, and `coveringCases` adds it only where the conditions cover every natural
number, which `Positive[n]` does not at 0. Covering less is safe only where no call leaves what the definitions take:
`stepDown[n_Integer?Positive] := If[n == 1, 0, 1 + stepDown[n - 2]]` reaches `stepDown[0]`, unevaluated in Wolfram,
where a catch-all would give a number. So `casesCoverQ` tries the natural numbers first, then the bounds from below
the clauses' patterns set at natural positions (`patternLowerBound`: a literal, 1 for `Positive`, else 0, the least
over the clauses), where `conditionsCoverQ` decides the cover from `x >= b`, and `callsWithinBounds`
(RecursionTermination.wl) proves `b <= argument` at every call under the hypotheses of the decrease, refuted first by
samples (so `stepDown` fails at `n = 2` before any proof) and proved by `TypeTheoryDetermine` within
`$fuelAnalysisTime`. Two equivalences shape the obligations first: hypotheses `b <= x` and `x != b` are `b + 1 <= x`
(`strengthenedHypotheses`), and a conclusion `b <= Quotient[t, k]` of a literal `k >= 1` is `b k <= t`. On wl-build4 at
0.4 CPUs, `1 <= n && n != 1 => 1 <= Quotient[n, 2]` took 37.9 s and `2 <= n => 1 <= Quotient[n, 2]` 10.9 s, against a
budget of about 10 s; `binaryLength`'s obligation becomes `2 <= n => 2 <= n`, a hypothesis, and is dropped. The obligation stays out of `TypeTheoryTermination`'s own result, since a call that leaves the
domain does not stop termination. The value at 0 is then the catch-all's, as a single definition outside its
conditions has its body's value, the design `singleTranslation` states.

Structural termination's proof. `terminationSymbolAsFunction` (Termination.wl) gave as the `"Proof"` of a
`"StructuralRecursor"` result `TypeTheoryCheck` of the whole extended environment, every constant checked again from
its declaration: on wl-build4 at 0.4 CPUs, without the compiled kernel, 31.1 s of the 31.3 s a Fibonacci recursion took
in `"NumberTheory"`, 447 constants. The extension had already checked the new declaration, and the library's constants
prove nothing about the function; the proof is now `definitionChecked`, the kernel's check of the definition's value
against its type, a `Success` whose term is the recursor, and the same call takes 0.22 s.

Loops over several locals. Fibonacci by `Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}, {n}]; a]` and its `While`
twin with a counter were the survey's last loops. `updatedLocalsLoop` (WolframDefinitions.wl) takes a `Module` of two
or more locals, initialized there or by the statements before the loop, and `updatedValues` threads an association,
local to its value in terms of the step's start, through the statements of the body in order: `a = e` and the
updates `stepValue` knows, `{a, b} = {e, f}` of the values before it, and `If` merged part by part. The locals at the
start are parts of a fresh state, `state〚"second"〛〚"first"〛` as the recursion on the values before nests its pairs
(`tupleProjection`), and the step is `"pair"[...]` of the values after; a `While` over a counter, a local that one
statement steps by 1 and nothing else assigns, is the loop over the count its test and initial value give
(`loopCount`, `counterCount`): `k < m` from 0 and `k <= m` from 1 count `m`, `k <= m` from 0 `m + 1`, and `k > 0` or
`k >= 1` from `e` down count `e`, each a natural number without a subtraction. The rewritten term is
`Inactive[localsResult][Function[state, result], Nest[Function[state, step], Inactive[localsTuple][inits], count]]`:
`translatedCore` reads the inactive tuple as nested pairs and the result as its function at the iteration, and
`iteratedType` gives the pairs' type part by part, the greatest set of parts that are natural numbers when the others
are integers (`naturalParts`, a fixed point over `naturalTermQ` with the parts written 0 or -1). `calledHeads` skips
named parts of a symbol at any depth (`namedPartQ`). On wl-build4 at 0.4 CPUs, seven loops read in 0.1 to 0.7 s each,
among them `b = a + b; a = b - a`, three locals, and `If[EvenQ[k], s += k; c++, c--]` with a negative result; their
values agree with Wolfram's at 0, 1, 2, 6, 7 and 12 by `Decide`. A loop that prints and Euclid's `While[y != 0, ...]`
stay: the second needs a measure, the reading by fuel of a recursion, not a count.

Sums of ranges and divisors. A survey of 22 more definitions as number theory is commonly written, in `"NumberTheory"` on wl-build4: 6
read at d95349f, among them memoized recursions, `f[n_] := f[n] = ...`, which read already, `PowerMod`,
`Max` and `Abs`. The idioms of sums came next: `Total[Range[...]]` failed to type (`Range[n]` has type `{ℕ}` where `Total`
of `Expressions` was expected), `Plus @@ Range[...]` and `Times @@ Range[...]` met `Plus` and `Times` as symbols, and
`Divisors` had no meaning. `idiomRewritten` now writes each as the `Sum` or `Product` it equals (`rangeOperation`,
`divisorPowerSum`), the divisors only of a name its pattern tests `Positive` (`$positiveNames`, bound by
`idiomsRewrittenIn`), since `Divisors[0]` stays unevaluated and `Divisors[-6]` gives the divisors of 6. Left: `While`
loops with a condition (digit sums, Euclid, digit reversal; a measure, as the reading by fuel has, not a count),
`IntegerDigits`, `Floor[Sqrt[n]]`, `NestWhileList`, a `Sum` to `n - 1` of a positive `n` (no natural bound without the
test), nested quantifiers over ranges, and exact quotients by `GCD` or factorials, whose divisibility needs a proof.
Collatz's length stays an axiom, rightly: nothing proves it terminates.

Loops with a condition. A `While` whose test is no counter needs a measure, which the fuel reading of a recursion has,
so the loop is turned into a recursion before the compiler lowers it: `conditionalLoopsRead` (WolframDefinitions.wl),
called by `formalize` on the definitions' statements, finds each `Module[{...}, ...; While[test, body]; result]` whose
locals have initial values free of them, and `conditionalLoopValue` writes the recursion
`loop[x1_, ..., xk_, others_] := If[test, loop[steps], result]` from `updatedValues`, the others being the
arguments of the definition that the test, the steps or the result use. A local is tested `NonNegative` where its
initial value and its step are natural (`naturalLocals`, a fixed point over `naturalExpressionQ`, with every natural
argument of the left side, used in the loop or not, since `m = n` takes it), a step `m - e` where a conjunct of the
test says `m >= e` or `m > e - 1` (`guardedNaturalQ`, `boundedBelowQ`). `loopRecursionValue` gives the recursion
to `decreasingArgument`, `fuelStatements` and `fuelDefinitions` with the fuel readings off, as `fuelDeclarations`
does, and the loop is replaced by `Inactive[loopApplied][name, initials]`, which the compiler lowers to a `CallDynamic`
of an `Interpret`; `translatedCore` applies the value, kept in `$loopValues` by the recursion's name, to the initial
values as a redex, so that no name of the locals is captured. `fuelDefinitions` now lowers through `lowerStatements`,
which loads the compiler, since the loop is read before anything else is lowered. On wl-build4 at 0.4 CPUs the digit
sum, Euclid's, the reversed digits, the leading digit and the sum of the negated digits read in 1.6 to 3.0 s each,
their values those of Wolfram at 0, 7, 38 and 1234 (Euclid's at four pairs) by `Decide`; a loop that calls a function
of the user's and one that never ends stay, and the Fibonacci `While` over a counter keeps its `Nest`. With the test
read, the remainder `While[m >= 3, m -= 3]` and the quotient `While[m >= d, m -= d; q++]` by subtraction read in 2.1
and 2.5 s, their values Wolfram's; `While[m > d - 1, m -= d]`, whose bound is no literal, and `While[m > 0, m -= 3]`,
which takes `m` below 0, stay.

Digits. With loops of a condition read, the digits need no constants of their own: `idiomRewritten` writes
`Total[IntegerDigits[e, b]]` and its kin as the `While` loop that takes the digits from the last (`digitIdiom`,
`digitsOf`, `digitLoop`), `e` a natural expression of the names tested `NonNegative` or `Positive` (`$naturalNames`,
bound by `idiomsRewrittenIn` beside `$positiveNames`) and `b` a literal of at least 2. Wolfram's values at 0 differ by
function: the digits of 0 are `{0}`, so `Times @@` gives 0 and `Length` 1, while `IntegerLength[0]` is 0; the product
and the length are an `If` on `e == 0` around the loop. `IntegerExponent[e, b]` is the loop
`While[m > 0 && Mod[m, b] == 0, ...]` of an `e` tested `Positive` alone, since `IntegerExponent[0, b]` is `Infinity`;
the `m > 0` lets the decrease be proved for every natural number. `formalize` rewrites the idioms before it reads the
loops, and lowers the statements without rewriting them again (`lowerRewritten`). On wl-build4 at 0.4 CPUs 13 forms
read in 2.2 to 4.0 s each (`Last` in 0.01 s, as `Mod`), among them Harshad's `Divisible[n, Total[IntegerDigits[n]]]`
and palindromes `IntegerReverse[n] == n`, their values Wolfram's at 0, 7, 38, 1200 and 1221 by `Decide`; the digits of
an `n_Integer` and `IntegerExponent` of a natural number stay.

The integer square root. `Floor[Sqrt[e]]` of a natural expression `e` is Newton's loop (`squareRootLoop`): `x` from
`e`, `y` from `Quotient[e + 1, 2]`, and while `0 < y < x`, `x = y; y = Quotient[x + Quotient[e, x], 2]`. The test
proves the decrease of `x` by itself. Its first form, `y < x` alone, was refused in 0.37 s: the analysis asks that every
divisor of a call is at least 1 under the clause's hypotheses, and the sample `x = 1, y = 0` refutes `1 <= y`, a state
no run reaches, since Newton's iterates stay at least the root, which is at least 1 where `e` is. `0 < y` adds nothing
to Wolfram's test and gives the prover that hypothesis. `IntegerQ[Sqrt[e]]` is the root squared equal to `e`. On
wl-build4 at 0.4 CPUs the root and the square test read in 1.7 and 1.5 s, their values Wolfram's at 0, 1, 2, 3, 4, 15,
16, 17, 99, 100 and 10000 by `Decide` in 0.1 to 0.5 s each; trial division up to the root reads as the proposition
whose bound is the loop, which `Decide` does not take by an instance, as no quantified proposition of a constant is.
Left: `IntegerQ[Sqrt[n - a^2]]` inside a quantifier over `a <= Floor[Sqrt[n]]`, natural only under the bound.

Divisor sums as a library constant. Each reading of `Total[Divisors[n]]`, `Length[Divisors[n]]` or `DivisorSigma[k, n]`
wrote its own `Sum` over `1 <= d <= n`, so two readings of σ were two terms, and a theorem about one said nothing about
the other. `"NumberTheory"` now defines `DivisorSigma : ℕ → ℕ → ℕ`, the recursion on the candidates that adds `(d +
1)^k` where `"equal"[Mod[n, d + 1], 0]`, and the readings call it: `divisorSumByDivisors` reads as `Function[{Typed[n,
Subtype[...n > 0]]}, DivisorSigma[1, n[["n"]]]]`. This is the first step of making the readings compatible with mathlib,
which the user asked for (2026-12-03): a bridge can map one constant onto its counterpart, where it could map no sum
written inline. At 0 the sum is over no divisors and is 0 (`"divisorSigmaZero"`), a value Wolfram does not have, so a
call reads only where `n` is known positive (`positiveExpressionQ`: a name tested `Positive`, or a sum of natural
numbers with a positive one, as `n + 1`); any other `DivisorSigma` is given the compiler inactive and refused with its
reason, and `k` may be any natural expression. On wl-build4 at 0.4 CPUs, `Decide` gave Wolfram's value for 15 library
values (`k <= 2`, `n` in 1, 6, 7, 12, 28) in 1.5 s, six forms read in 0.01 to 0.54 s, their 32 values Wolfram's,
`perfectNumberQ[n_Integer?Positive] := DivisorSigma[1, n] == 2 n` decides 6 and 28 perfect and 12 not, and
`DivisorSigma[1, n]` of an `n_Integer?NonNegative` is an axiom whose annotation says why.

The integer square root as a library constant. `"integerSquareRoot"[n]` is `Subtract["squareRootBound"[n], 1]`: the
prime decision's bound is Newton's iteration from `n` stopped at the first `x` with `x x <= n`, plus 1, and that `x` is
the root, since the iterates stay at least the root and fall while their square is above `n` (checked against
`math.isqrt` up to 20000 before writing it). `formalize` sets `$squareRootConstant` where the environment declares the
constant, and `Floor[Sqrt[e]]` is then `Inactive["integerSquareRoot"][e]`, which a generic rule of `translatedCore`
reads as the call of a library constant named by a string, sowing the name so that `calledDeclaration` checks it is
declared; elsewhere, as in `"Integers"`, where `Quotient` is but the constant is not, the root stays Newton's loop
(`squareRootLoop`), which 0.77.0 releases, so that no environment loses the reading. A Prelude-only environment reads
neither, having no `Quotient`.

The survey's last forms. Of the 22 forms the sums survey left, `NestWhile` and the number and last of the values of
`NestWhileList` are the `While` loops that compute them (`nestWhileLoop`), and quantifiers over ranges inside each other
read (a0a2bca). Five more readings took most of what stayed. A loop that ends only while its value stays positive, as
halving while the value is even, never ends at 0, so its decrease was not proved, rightly: `positiveLocals` finds the
natural locals that start positive and stay so under the test (`guardedPositiveQ`), and the recursion is read again with
`m >= 1` conjoined to its test, which every state of a run meets; `m/k` in the body of a `While` whose test says that
`k` divides `m` is `Quotient[m, k]` there (`stepQuotientsIn`). A predicate by its name in `Select` and `Count` is the
sum of `If[p[k], 1, 0]`, and `CoprimeQ[a, b]` is `GCD[a, b] == 1`, as Wolfram defines it. A bound `n - 1` of a positive
`n` is natural (`naturalBoundQ`, `knownNaturalDifferenceQ`). The exact quotients by `GCD` and by factorials need no
proof of their divisibility: they are functions of the library, read by the factors of the product (`productFactors`,
`factorsRewritten`), `a b / GCD[a, b]` of natural numbers one of which is positive as `LCM[a, b]`, which
`"NumberTheory"` now defines as `Quotient[a b, GCD[a, b]]`, and `n!/(k! (n - k)!)` as `Binomial[n, k]`, which it is at
every pair, since Wolfram's `(n - k)!` is `ComplexInfinity` where `k > n`; the parser holds `a b / c` as `a (b / c)`,
which no pattern of a product over `c` sees. `EulerPhi` and `PrimePi` are counts over the candidates, as `DivisorSigma`
is a sum over them. On wl-build4 at 0.4 CPUs the survey of 32 forms reads 29, where it read 24 before these five: the
binomial coefficient by factorials, the perfect numbers by their proper divisors, the least common multiple by `GCD`,
and the totient and the number of primes by `Select`, the numeric ones with Wolfram's values by `Decide` at 1, 2, 7 and
12 or at three pairs. Left: Collatz's length, rightly; the digital root, `NestWhile[Total[IntegerDigits[#]] &, n, # >=
10 &]`, whose decrease needs the digit sum below every `m >= 10`; and the number of prime factors by trial division,
`While[m > 1, If[Divisible[m, p], m = m/p; c++, p++]]`, whose measure needs `p <= m`, an invariant of the loop.

Quotients that divide everywhere. Beyond the survey, closed forms divide under no condition: `n (n + 1)/2` is an
integer at every integer, though no condition says so. For a polynomial `P` with integer coefficients and a literal
`k`, `P(n + k e)` and `P(n)` are congruent mod `k` for every unit vector `e`, so `k` divides `P` everywhere where it
divides `P` at each tuple of residues `1..k` of its variables: a finite check, with no prover (`polynomialQuotient`,
`residuesDivisibleQ`, at most 4096 tuples). The iterator of a `Sum`, `Product`, `Table` or `Do` that steps by 1 from an
integer is an integer inside it (`scopedIntegers`), and a name a construct binds is not, so the tetrahedral numbers as
`Sum[k (k + 1)/2, {k, n}]` read. `Floor` and `Ceiling` of a quotient read by the factors of the product too
(`quotientParts`), as the parser holds `3 n/4` as `3 (n/4)`. Powers of literals to natural exponents join the check
(`exponentialPolynomialQ`, `naturalPowerQ`): `c^(m + lambda(k))` and `c^m` are congruent mod `k` for every `m >= s`, the
greatest exponent of a prime in `k`, coprime to `k` or not, so an exponent's name is checked from 0 to
`s + lcm(k, lambda(k)) - 1`, as for Jacobsthal's numbers `(2^n - (-1)^n)/3` and the repunits; the exponent must be a
polynomial with natural coefficients of natural numbers, so that it is at least each name it is not constant in, and a
power is one as a whole, so that `2^(2^n)`, whose period the check does not know, is not read for the `2^n` inside it.

OEIS programs. A survey of 39 sequences as OEIS programs define them, each formalized in `"NumberTheory"` with its
values compared with Wolfram's by `Decide` at 2, 3, 6 and 10, read 27 on 2026-12-04, with `Fibonacci` and `LucasL`
defined. Ten of the twelve left were calls of built-ins the library did not define, so it now defines `PrimeNu`,
`PrimeOmega`, `SquareFreeQ`, `MoebiusMu`, `CatalanNumber`, `Factorial2` (by the step of a triple) and `Prime` (a search
that Bertrand's postulate bounds); a call of one that Wolfram leaves unevaluated at 0, `PrimeNu`, `PrimeOmega` and
`Prime`, is given the compiler inactive where its argument is not known positive, as `DivisorSigma` is. The idioms
gained `IntegerExponent` of any expression known positive, `LCM @@ Range[n]` and `GCD @@ Table[...]` as folds, `LCM`
only over a range not empty, since Wolfram's `LCM[]` does not evaluate, and the Catalan quotients. With `Prime` defined,
on wl-build4, the survey reads 37, every value Wolfram's; `PartitionsP`, by the partitions into parts at most `k`, is
the next. The smallest factor by `While[Mod[n, p] != 0, p++]` from 2 for `n >= 2` has nothing that decreases, but `p <=
n` holds on every state of a run, as `p` starts at most `n` and the test fails at `p = n`: the loop's recursion gains a
local `r` that counts down from `n` as `p` counts up, with `r > 2` in its test (`boundedCounters`, `boundedLoop`), so
that `r` is the measure, and the loop's reading takes an argument with a condition (`argumentLowerBounds`). With
`PartitionsP` defined and this search read, on wl-build4, the survey reads all 39, every value Wolfram's.

Survey 4 took 36 classic shapes of number theory and combinatorics, among them digital roots, Harshad numbers, the
Armstrong numbers and the factorions, Pillai's function, Wilson's test, the numbers of Delannoy, Lah and Narayana, the
sums of two squares, the lattice points of a disc, the left factorial and the coprime pairs. The first run read 25, and
its eleven stays named the next readings: a sum inside a sum and over several iterators, `Min` in a bound, a condition
`1 <= k <= n` on `k` that names the `n` before it, a predicate written with `#`, a sum to `n - 1` of a natural `n`, the
root `Floor[Sqrt[n - k^2]]` under `k <= Floor[Sqrt[n]]`, `Min` and `Factorial` of natural numbers natural, so that the
factorials of the digits sum natural numbers, and `IntegerLength` in the body of a loop, which the termination model
refused as a call of other code until the functions of number theory that stop on every integer joined its operations.
With these, on wl-build4, the survey reads 33 of the 36. 31 decide as Wolfram computes them at every argument tried,
each call put into the held `Decide` (the first runs evaluated the call before it, so that they compared each value with
itself); the quadratic residues and the sums of two squares read as bounded existentials, which `Decide` had no decision
for. A decision of a statement over a range now comes from instances of "NumberTheory" whose decision of the property at
each number elaboration finds under the binder: the sums of two squares decide as Wolfram, with every `AllTrue`,
`AnyTrue` and `NoneTrue` over a range of natural numbers tried, and the quadratic residues too, whose range to `p - 1`
makes their variable an integer, by the instances over the integers. Each decides `property[l + j]` for the `j` up to
the width `m - l`, so a range costs as many steps as it has numbers, however far from 0 it lies. Three stay: the happy
numbers, whose `NestWhile` reaches 1 or the cycle through 4 by a bound on the sum of the squares of the digits that the
analysis does not find; Narayana's `Binomial[n, k] Binomial[n, k - 1]/n`, whose quotient by `n` is exact by a theorem
and by no form the idioms see; and the twin primes, whose `PrimeQ[p - 2]` of an integer Wolfram answers as `PrimeQ` of
its absolute value, which waits on the choice about `PrimeQ` of the integers.

Survey 5 took 30 more shapes as people write them: integer logarithms, bits, sums of `MoebiusMu`, primorials,
superfactorials, the subfactorial and the multinomial coefficient among them, each compared with Wolfram at six
arguments, the call put into the held `Decide`. On wl-build4 16 agreed at first, 13 stayed and one, the gap after the
32nd prime, timed out. The library gained `CompositeQ` (at least 2 and not prime, decided), `BitLength` (`IntegerLength[n, 2]`),
`Subfactorial` (the pair `(!i, !(i + 1))` stepped by `!(i + 2) = (i + 1) (!(i + 1) + !i)`) and `PartitionsQ` (the
partitions into distinct parts by recursion on the greatest part). The reading gained the integer logarithm,
`Floor[Log[b, n]]`, `Floor[Log2[n]]` and `Floor[Log10[n]]` of a positive `n`, as `IntegerLength[Quotient[n, b], b]`, one
less than the number of digits with no subtraction, so that Josephus' survivor reads too; `Multinomial` of natural
numbers as a product of binomial coefficients; a sum whose body calls `MoebiusMu` as a sum of integers, Mertens' function
and the sum of `MoebiusMu` over the divisors, where the natural summand failed the type check; and `n!` and `2^n` known
positive, so that `IntegerExponent[n!, 10]`, the trailing zeros of `n!`, is the library's. With these, on lane 1, 30 of
the 31 (the multinomial of three numbers added) agree; `BitXor`, of the Gray code, had no meaning. `BitAnd`, `BitOr` and
`BitXor` of natural numbers are then `"bitwiseWithin"[a + b, f, a, b]`, the bit `f` of the last binary digits plus
twice the same of the quotients by 2, by recursion on a count of steps that stops where `a + b` is 0, and the shifts
read as quotients and products by powers of 2, so the Gray code `BitXor[n, BitShiftRight[n]]` reads.

Survey 6 took 30 more: sums over the divisors, the Jacobi symbol modulo an odd number, the order of 2, emirps, Stirling
numbers of the first kind, perfect powers, Lah numbers, Mersenne primes and the next prime among them. On wl-build4 23
agreed at first. The library gained `NextPrime` ("nextPrime" by its name), `StirlingS1` (an integer, `(-1)^(n + k)`
times the permutations with `k` cycles, by the recursion of `StirlingS2` with the step `row[i] + j row[i + 1]`), and
`JacobiSymbol` and `KroneckerSymbol` of integers, which Wolfram computes alike at every pair, even, zero and negative
moduli too: the Jacobi symbol of the odd part of `|n|` by reciprocity, "jacobiWithin", whose steps lower `r + m`, so
`2 m` of them are enough, times `(a/2)` for each factor 2 of `n`, by the residue of `a` modulo 8, and `(a/-1)` for a
negative `n`. The reading gained `GCD @@` and `LCM @@` of what is taken of each pair of `FactorInteger[n]`, the fold
over the prime divisors from 0 and from 1, so `GCD @@ FactorInteger[n][[All, 2]] > 1` of a perfect power reads; `a - 1`
of an `a` known positive, a power of a positive base, a factorial or a product of such, is the natural numbers'
difference, so `PrimeQ[2^n - 1]` is a call of `PrimeQ` on a natural number; and a product with a factorial `(n + j)!`
over a literal `c` is `Quotient` where `c` divides it at every `n` the left side allows, by the lower bounds of the left
side (`$lowerBounds`): from Kempner's number of `c`, the least `m` with `c` dividing `m!`, on, `c` divides the factorial,
and the values below are computed, so the Lah numbers `(n - 1) n!/2` of a positive `n` and `(n - 1)!/2` of an `n >= 3`
read. With these 29 of the 30 agree. `MultiplicativeOrder[2, 2 n + 1]` stays: Wolfram leaves `MultiplicativeOrder[k, n]`
unevaluated where `k` and `n` share a factor, so a library constant would agree with it only where they are known
coprime, which needs the reading to see why, here that `2 n + 1` is odd.

Survey 7 started with 15 of 30 definitions agreeing on wl-build4. Perrin's recurrence and the bounded differences in
the Eulerian, central trinomial and Goldbach counts already read. The new readings use `Quotient` for the cofactor
of a current divisor, test factorization predicates at the prime divisors and handle the pair $\{1,1\}$ at $n=1$.
Digit counts can be added inside a sum, and a product that deletes one digit uses 1 as the factor at that digit.
The floor of an exact root of literal degree uses bisection. Liouville's function on positive natural numbers uses
the parity of `PrimeOmega`. Wolfram leaves its value at 0 unevaluated, so the reading requires a positive argument.
A predecessor recursion with a positive base $m$ uses the subtype $n \ge m$ and runs for $n-m$ steps.
With these changes, 27 of 30 agree on wl-build4. The recursive Catalan sum needs access to results at all earlier
indices. The necklace count needs an integrality argument for the quotient of the whole sum. The primitive-root
test over the prime factors of $p-1$ still lowers to a compiler form the reading does not handle.

The follow-up recognizes recursive calls to earlier indices in a successor sum or product and reads the
Catalan convolution by retaining previous values. The rotation average for necklaces uses `Quotient`
because Burnside's lemma makes the whole divisor sum divisible by the length. A slot function leaves names
in its body in their enclosing scope, so a lower bound on $p$ establishes that $p-1$ is positive inside the
primitive-root test. The compiler's pure sequential local bindings now read by substitution. A factor
projection helper can return the empty list at 1, which supplies the corresponding quantifier or aggregate
identity. A failure from a nested reading preserves the caller's axiom and records the callee's reason.
All 30 Survey 7 definitions agreed with Wolfram after the recurrence, rotation average and bound fixes.

On the 542-export census at revision `fb58e424d`, the 0.85.1 control checked 14 definitions, and the trial
with these changes checked 19. The 167-export focus cohort went from 13 to 18 checked definitions.
There were 330 axiom fallbacks, 157 other failures, 36 exports without downvalues, and no timeouts in the trial.
