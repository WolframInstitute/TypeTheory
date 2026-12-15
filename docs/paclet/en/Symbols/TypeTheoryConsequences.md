---
Template: Symbol
Name: TypeTheoryConsequences
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryConsequences
Keywords: [consequences, deduction, forward chaining, implications, relevance, inconsistency, projection, involution, left inverse, injectivity, surjectivity, classical logic, LLM, LLMFunction]
SeeAlso: [TypeTheoryDetermine, TypeTheoryAssumptions, TypeTheoryTermination, TypeTheoryProof, TypeTheoryTheorem, LLMFunction]
RelatedGuides: [TypeTheory]
RelatedTutorials: [AutomatedAnalysisAndDiscovery, DeterminingFermatsLittleTheorem, TypeTheoryIntroduction, ProgramsAndProofs]
---

## Usage

<code>[TypeTheoryConsequences]()[*proposition*]</code> discovers ranked, sensible, non-trivial consequences *C* following from *proposition* assumed true in the default environment, [$TypeTheoryEnvironment]().

<code>[TypeTheoryConsequences]()[*proposition*, *env*]</code> searches in the [TypeTheoryEnvironment]() *env*, or in the library environment named by *env*, such as `"Constructive"` or `"Integers"`.

<code>[TypeTheoryConsequences]()[[TypeTheoryTerm]()[*proposition*, *env*]]</code> searches in the term's own environment *env*.

## Details & Options

- [TypeTheoryConsequences]() has the [HoldFirst]() attribute: *proposition* stays held, patterns such as <code>[TypeTheoryConsequences]()[_[Association]()]</code> stay unevaluated, and non-propositions give a [Failure]() tagged `"NotAProposition"`.
- If <code>[Not]()[*proposition*]</code> is provable, [TypeTheoryConsequences]() short-circuits and returns a single entry whose `"Consequence"` is [False](), tagged `"Inconsistent" -> True`, with a kernel-checked refutation proof.
- Each entry is an [Association]() with `"Consequence"` (a [TypeTheoryTerm]()), `"Statement"` (the implication <code>*proposition* ⇒ *consequence*</code>), `"Proof"` (a finished, kernel-checked [TypeTheoryProof]() of `"Statement"`), `"Method"`, `"Inconsistent"`, and `"Verified" -> True`.
- Every candidate passes four quality gates before being returned:
  1. a kernel-checked proof of <code>*proposition* ⇒ *consequence*</code>;
  2. an exact proof-term relevance check verifying that the hypothesis variable for *proposition* occurs free in the normalized proof term;
  3. a non-background novelty check rejecting consequences already provable without *proposition*;
  4. a non-triviality filter rejecting [True](), *proposition* itself, trivial weakenings, and equivalents (unless `"IncludeEquivalents" -> True`).
- Redundant weaker consequences implied by stronger discovered consequences are pruned before ranking.
- The offline heuristic portfolio combines structural elimination, forward-chaining through environment lemmas (such as antisymmetry), symbolic projection via [Reduce](), and equational/algebraic property discovery (such as injectivity, surjectivity, and classical principles).
- Given $g(f(x))=x$ for every $x$, the search uses $g$ to prove that $f$ is injective and $f$ to prove that $g$ is surjective. The two functions can have different domains. The equation can also be given in reverse.
- A universal statement whose premise the kernel decides at numbers is specialized at the two smallest values where the premise holds, the variables the premise does not mention kept universal: from $\forall n, x.\ 2 \mid n \Rightarrow f(n + x) = f(x)$ the consequence $\forall x.\ f(2 + x) = f(x)$, `"Method" -> "PremiseSpecialization"`.
- The following options can be given:

| Option | Default | Description |
| --- | --- | --- |
| [Method]() | [Automatic]() | `"Heuristic"` (offline default), `"LLM"`, or `{"Heuristic", "LLM"}` |
| [TimeConstraint]() | `15` | time budget in seconds |
| [MaxItems]() | `8` | maximum number of ranked consequences to return |
| `"IncludeEquivalents"` | [False]() | whether to keep consequences logically equivalent to *proposition* |
| `"LLMEvaluator"` | [Automatic]() | [Automatic]() for Wolfram AI's default model, an [LLMConfiguration](), or a prompt guidance string |
| [ProgressReporting]() | [Automatic]() | whether to display live stage and candidate-verification progress (`True`, `False`, or [Automatic]() following [$ProgressReporting]()) |

## Basic Examples

Extend the default environment with an opaque unary function on the natural numbers:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom[involFn, Naturals -> Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

From the hypothesis that `involFn` is an involution, $f(f(x)) = x$, [TypeTheoryConsequences]() derives canonical instances, surjectivity, injectivity, and the third-iterate identity, each with a kernel-checked proof:

```wl
consequences = TypeTheoryConsequences[ForAll[{x}, involFn[involFn[x]] == x]]
```

<!-- => {<|"Consequence" -> involFn[involFn[0]] == 0, "Statement" -> (∀_x∶ℕ involFn[involFn[x]] == x) ⇒ involFn[involFn[0]] == 0, "Proof" -> Proof complete, "Inconsistent" -> False, "Method" -> "CanonicalSpecialization", "Verified" -> True|>, ...} -->

Every returned proof can be declared as a theorem, here in an extension of the default environment:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[InvolutionConsequence, First[consequences]["Proof"]]}][InvolutionConsequence]
```

<!-- => theorem InvolutionConsequence : (∀_x∶ℕ involFn[involFn[x]] == x) ⇒ involFn[involFn[0]] == 0 -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Extend the default with two natural-number constants:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom[xCircle, Naturals], TypeTheoryAxiom[yCircle, Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box -->

From the polynomial equation $x^2 + y^2 = 25$, symbolic projection derives the tight bounds $x \le 5$ and $y \le 5$:

```wl
TypeTheoryConsequences[xCircle^2 + yCircle^2 == 25]
```

<!-- => {<|"Consequence" -> xCircle <= 5, "Statement" -> xCircle^2 + yCircle^2 == 25 ⇒ xCircle <= 5, "Proof" -> Proof complete, "Inconsistent" -> False, "Method" -> "SymbolicProjection", "Verified" -> True|>, <|"Consequence" -> yCircle <= 5, "Statement" -> xCircle^2 + yCircle^2 == 25 ⇒ yCircle <= 5, "Proof" -> Proof complete, "Inconsistent" -> False, "Method" -> "SymbolicProjection", "Verified" -> True|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Extend the default environment with two natural-number constants:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom[aOrd, Naturals], TypeTheoryAxiom[bOrd, Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box -->

From the inequalities $a \le b$ and $b \le a$, forward chaining applies antisymmetry to derive $a = b$:

```wl
TypeTheoryConsequences[aOrd <= bOrd && bOrd <= aOrd]
```

<!-- => {<|"Consequence" -> aOrd == bOrd, "Statement" -> aOrd <= bOrd ∧ bOrd <= aOrd ⇒ aOrd == bOrd, "Proof" -> Proof complete, "Inconsistent" -> False, "Method" -> "LemmaForwardChaining", "Verified" -> True|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Scope

### Classical Principles in `"Constructive"`

Assuming the law of excluded middle in `"Constructive"` yields double-negation elimination, Peirce's law, and contraposition. The second argument names the environment for this one search:

```wl
TypeTheoryConsequences[ForAll[{Typed[p, TypeUniverse[0]]}, p || ! p], "Constructive"]
```

<!-- => {<|"Consequence" -> ∀_p∶Prop ¬¬p ⇒ p, ..., "Verified" -> True|>, <|"Consequence" -> ∀_p∶Prop ∀_q∶Prop ((p ⇒ q) ⇒ p) ⇒ p, ..., "Verified" -> True|>, <|"Consequence" -> ∀_p∶Prop ∀_q∶Prop (¬q ⇒ ¬p) ⇒ p ⇒ q, ..., "Verified" -> True|>} -->

### A Left Inverse

Suppose a message can be packed and then restored. What follows about each operation separately?

```wl
SetTypeTheoryEnvironment["Constructive"]
```

<!-- => TypeTheoryEnvironment summary box -->

Declare the two types and the functions between them.

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[WholeMessage, TypeUniverse[1]],
    TypeTheoryAxiom[PackedMessage, TypeUniverse[1]],
    TypeTheoryAxiom[PackMessage, WholeMessage -> PackedMessage],
    TypeTheoryAxiom[RestoreMessage, PackedMessage -> WholeMessage]
}]
```

<!-- => TypeTheoryEnvironment summary box -->

Ask for consequences of restoring every message correctly.

```wl
restorationConsequences = TypeTheoryConsequences[
    ForAll[{Typed[x, WholeMessage]}, RestoreMessage[PackMessage[x]] == x]
]
```

<!-- => {<|"Consequence" -> ∀_"y"∶WholeMessage ∃_"x"∶PackedMessage RestoreMessage["x"] == "y", ..., "Method" -> "EquationalDiscovery", "Verified" -> True|>, <|"Consequence" -> ∀_"x"∶WholeMessage ∀_"y"∶WholeMessage PackMessage["x"] == PackMessage["y"] ⇒ "x" == "y", ..., "Method" -> "EquationalDiscovery", "Verified" -> True|>} -->

Every whole message has a preimage under `RestoreMessage`. Packing it supplies one. Also, if two messages pack to the same value, restoring that value shows that the messages were equal.

```wl
Lookup[restorationConsequences, "Consequence"]
```

<!-- => {∀_"y"∶WholeMessage ∃_"x"∶PackedMessage RestoreMessage["x"] == "y", ∀_"x"∶WholeMessage ∀_"y"∶WholeMessage PackMessage["x"] == PackMessage["y"] ⇒ "x" == "y"} -->

Set the prelude back as the default.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Specialization Where a Premise Holds

Make the number-theory environment the default, extended with an opaque function on the natural numbers:

```wl
SetTypeTheoryEnvironment["NumberTheory"];
SetTypeTheoryEnvironment[{TypeTheoryAxiom[periodicFunction, Naturals -> Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box -->

A function whose every even number is a period has the period $2$. The premise $2 \mid n$ is decided at numbers, and $n = 0$, where it also holds, gives only $f(x) = f(x)$. [TimeConstraint]() `-> 60` gives the search a minute, four times the default, since each specialization is proved by the prover:

```wl
TypeTheoryConsequences[ForAll[{n, x}, Divisible[n, 2] \[Implies] periodicFunction[n + x] == periodicFunction[x]], TimeConstraint -> 60]
```

<!-- => {<|"Consequence" -> ∀_x∶ℕ periodicFunction[2 + x] == periodicFunction[x], ..., "Inconsistent" -> False, "Method" -> "PremiseSpecialization", "Verified" -> True|>, <|"Consequence" -> ∀_x∶ℕ Divisible[x, 2] ⇒ periodicFunction[x + x] == periodicFunction[x], ..., "Inconsistent" -> False, "Method" -> "DiagonalSpecialization", "Verified" -> True|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Inconsistency Short-Circuit

If the assumed proposition is refutable, [TypeTheoryConsequences]() short-circuits to [False]() rather than emitting arbitrary ex-falso consequences:

```wl
TypeTheoryConsequences[ForAll[{n}, n^2 <= 2^n]]
```

<!-- => {<|"Consequence" -> False, "Statement" -> (∀_n∶ℕ n^2 <= 2^n) ⇒ False, "Proof" -> Proof complete, "Inconsistent" -> True, "Method" -> "InconsistencyShortCircuit", "Verified" -> True|>} -->

A predicate defined by a Wolfram Language function can be tested at small numbers. The assertion that every natural number is a square fails at $2$. The search uses the running function to find a candidate and the kernel checks a proof from its formalized definition.

```wl
wholeSquareQ[n_Integer] := n >= 0 && IntegerQ[Sqrt[n]];
squareEnvironment = TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[wholeSquareQ, "NumberTheory"]];
squareConsequences = TypeTheoryConsequences[ForAll[{Typed[n, Naturals]}, wholeSquareQ[n]], squareEnvironment, TimeConstraint -> 30];
First[squareConsequences]["Inconsistent"]
```

<!-- => True -->

## Options

### Method

Extend the default with an opaque unary function on the natural numbers:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom[additiveF, Naturals -> Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box -->

For an additive function, $f(x + y) = f(x) + f(y)$, `Method -> "LLM"` uses [LLMFunction]() with Wolfram AI's default model to propose candidate consequences such as $f(x + x) = f(x) + f(x)$, which are then kernel-checked and verified to genuinely depend on the hypothesis. [TimeConstraint]() `-> 45` leaves time for the model's answers:

```wl
#| eval: false
TypeTheoryConsequences[
    ForAll[{x, y}, additiveF[x + y] == additiveF[x] + additiveF[y]],
    Method -> "LLM",
    TimeConstraint -> 45
]
```

<!-- => {<|"Consequence" -> ∀_x∶ℕ additiveF[x + x] == additiveF[x] + additiveF[x], "Statement" -> (∀_x∶ℕ ∀_y∶ℕ additiveF[x + y] == additiveF[x] + additiveF[y]) ⇒ ∀_x∶ℕ additiveF[x + x] == additiveF[x] + additiveF[x], "Proof" -> Proof complete, "Method" -> "LLM", "Inconsistent" -> False, "Verified" -> True|>} -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Properties and Relations

Extend the default environment with two natural-number constants and derive their consequences:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom[aOrd, Naturals], TypeTheoryAxiom[bOrd, Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

```wl
consequences = TypeTheoryConsequences[aOrd <= bOrd && bOrd <= aOrd]
```

<!-- => {<|"Consequence" -> aOrd == bOrd, "Statement" -> aOrd <= bOrd ∧ bOrd <= aOrd ⇒ aOrd == bOrd, "Proof" -> Proof complete, "Inconsistent" -> False, "Method" -> "LemmaForwardChaining", "Verified" -> True|>} -->

Every consequence's proof passes [TypeTheoryCheck]() against its `"Statement"`:

```wl
TypeTheoryCheck[First[consequences]["Proof"]["Term"], First[consequences]["Statement"]]
```

<!-- => Success["TypeChecked", ...] -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Possible Issues

A pattern stays unevaluated:

```wl
TypeTheoryConsequences[_Association]
```

<!-- => TypeTheoryConsequences[_Association] -->
