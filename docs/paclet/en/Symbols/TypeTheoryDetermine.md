---
Template: Symbol
Name: TypeTheoryDetermine
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryDetermine
Keywords: [determine, decision, theorem proving, proof, refutation, counterexample, independence, finite models, undetermined, automatic, LLM, LLMFunction, verification]
SeeAlso: [TypeTheoryProof, TypeTheoryProofReport, TypeTheoryAssumptions, TypeTheoryConsequences, TypeTheoryTermination, TypeTheoryTactic, TypeTheoryTheorem, DecideProposition, LLMFunction]
RelatedGuides: [TypeTheory]
RelatedTutorials: [AutomatedAnalysisAndDiscovery, DeterminingFermatsLittleTheorem, TypeTheoryIntroduction, ProgramsAndProofs]
---

## Usage

<code>[TypeTheoryDetermine]()[*proposition*]</code> determines whether *proposition* is `"Proved"`, `"Refuted"`, `"Independent"` or `"Undetermined"` in the default environment, [$TypeTheoryEnvironment](), returning an [Association]() with kernel-checked certificates.

<code>[TypeTheoryDetermine]()[*proposition*, *env*]</code> determines *proposition* in the [TypeTheoryEnvironment]() *env*, or in the library environment named by *env*, such as `"Integers"` or `"Constructive"`.

<code>[TypeTheoryDetermine]()[[TypeTheoryTerm]()[*proposition*, *env*]]</code> determines the [TypeTheoryTerm]() *proposition* in its own environment *env*.

## Details & Options

- [TypeTheoryDetermine]() has the [HoldFirst]() attribute: *proposition* is held, so built-in symbols such as [ForAll](), [Equal]() and [Plus]() never evaluate before elaboration. Patterns such as <code>[TypeTheoryDetermine]()[_[Association]()]</code> stay unevaluated, and expressions that are not propositions in <code>[TypeUniverse]()[0]</code> give a [Failure]() tagged `"NotAProposition"`.
- Every proof returned is untrusted until checked by the kernel against the proposition's core type: a `"Proved"` result carries a finished [TypeTheoryProof]() of *proposition*, a `"Refuted"` result carries a finished [TypeTheoryProof]() of <code>[Not]()[*proposition*]</code> (with `"Counterexample"` when found), and an `"Independent"` result carries two finished [TypeTheoryProof]() certificates under `"Models"`, one instantiating the opaque axioms so *proposition* holds (`"TrueModel"`) and one so <code>[Not]()[*proposition*]</code> holds (`"FalseModel"`).
- `"Status"` is one of `"Proved"`, `"Refuted"`, `"Independent"` or `"Undetermined"`.
- `"ComputationallyDecidable"` is [True]() when instance search finds a [Decidable]() instance for the whole *proposition* in the environment. A proof or counterexample can also be found when this field is [False]().
- `"Axioms"` gives [TypeTheoryAxiomClosure]() of a proof or refutation. `"Constructive"` is [True]() if its axioms include none of choice, propositional extensionality, quotient soundness, excluded middle or function extensionality. A constructive proof may use other axioms. Both entries are [None]() when there is no proof or its closure is unavailable.
- When `"Status"` is `"Undetermined"` in an environment without classical axioms (such as `"Constructive"`), `"Details"` reports `"ClassicallyProvable"` and `"RequiredAxioms"` if the proposition is provable in the prelude.
- For a universal proposition over natural numbers, integers or rationals, the search tries small instances. The Wolfram Language evaluates each one. A constant named by a function of the language, as [PrimeQ]() or a function whose definitions [TypeTheoryFormalize]() read, is computed by that function, and any other by its definition. An instance found false is decided again by the kernel, the premises of an implication true and its conclusion false, and the refutation has `"Method" -> "InstanceSearch"`. Where none is found, an `"Undetermined"` result's `"Details"` has `"Evidence" -> <|"Checked" -> k, "Bound" -> b|>`, where *k* counts instances satisfying all the premises and the conclusion, and *b* is the greatest absolute value tested on such an instance. A false premise gives no evidence. If an instance tests false and its refutation cannot be checked, the search omits the evidence. Finite checks do not prove the proposition.
- A rule can give the same result whether a pattern matches the first argument or a later one. For a universally quantified equation on expressions, the search can split a pending Boolean test and prove that both answers give the proposed result. When a test compares a variable to a quoted symbol, the proof can use their equality in the branch where they match. For example, deleting the first copy of `marker` from `f[x, marker]` always leaves `f[x]`. If the rule deletes the first argument, then `x` itself must be `marker`.
- For an equation of quoted expressions or results of one rewrite, the search tries to distinguish the two sides with a Boolean test. For up to eight variables of type [Expressions](), it tries distinct quoted integers starting at zero, repeated ones or zeros, and the empty list. When the equation contains a quoted empty list, the search tries that list first. A checked difference gives a refutation. See the rewrite example in [TypeTheoryProofReport]().
- For [Exists](), instance search can supply witnesses. A candidate is substituted into the original proposition, and both its conditions and the proof of the proposition are checked. If the proof succeeds, `"Witness"` gives the values by variable name. A failed search leaves the question open to the other methods.
- Instance search can combine variables over natural numbers, integers, rationals and lists of these. It tries exact fractions of either sign and orders them by the larger of the denominator and the absolute value of the numerator. It tries lists of up to four entries, starting with the empty list. If even two choices per variable would exceed the sample count, the search starts with zeros and empty lists and varies as few entries of the tuple as possible. When the evidence includes lists, `"MaximumLength"` gives the longest list checked and `"Bound"` gives the largest absolute value among the numbers and the list entries.
- For [IntegerDigits](), [IntegerLength](), [IntegerExponent]() and [DigitSum](), the search samples only bases of at least 2. It skips zero where [Divisors](), [DivisorSigma]() or [IntegerExponent]() has no finite list or integer value, and skips a zero divisor in [QuotientRemainder](). A skipped input contributes no evidence.
- Before splitting a goal into hypotheses and a conclusion, the search can apply a theorem to the whole goal. In an environment with up to 5000 constants it tries at most eight recent theorems about the defined functions that occur in the statement. A direct application gives the name of the theorem in `"UsedPremises"` of `"Details"`.
- Where the tactics alone do not prove *proposition*, the theorems of the environment serve as hypotheses: their instances at the subterms of *proposition*, such as `"divisionIdentity"` at each <code>[Mod]()[*n*, *s*]</code> of `"NumberTheory"`, and at its conclusion, such as `"remainderUnique"`, a variable the conclusion leaves, the quotient $q$ of $n = s q + r$, solved by algebra. They serve in the steps of an induction too. Their premises are proved by arithmetic, a closed premise such as <code>[PrimeQ]()[7]</code> also by computation, and the proof is checked by the kernel like any other.
- An equation of a type that is not a number type, which the instances at its subterms do not prove, is given to a first-order prover, as [TypeTheoryFindProof]() gives it, in a quarter of the time left, in an environment of at most 5000 constants: with the equations of the hypotheses and those of the environment's theorems that share its rarest constants, the prover completes equations that rewrite both ways, as associativity and commutativity, and finds instances at terms the equation does not show. Its proof is replayed step by step and checked by the kernel. The equations of the natural numbers, the integers and the rationals are left to the arithmetic tactics and the theorems' instances.
- A negated proposition is proved by contradiction: a hypothesis meets its negation, every disjunct of a theorem's disjunctive conclusion meets one, or a negated equation meets the equation proved by arithmetic. An order of natural numbers, $x \le y$ or $x < y$, is proved by its two cases, the other one refuted so. A theorem's disjunctive conclusion is also split into its cases, each proved with the disjunct as a hypothesis, as the step of the division identity at $k + 1$.
- A definition that recurses on a natural number and that no theorem of the environment is about, as a sum that [TypeTheoryFormalize]() reads from [Sum](), gives its equations, <code>*c*[*x*, 0] == *z*</code> and <code>*c*[*x*, *m* + 1] == *s*[*m*, *c*[*x*, *m*]]</code>, read off by unfolding the definition and proved by computation: the search has them as theorems, and the proof it finds has their proofs in their place, checked again in the environment. A definition from the *k* values before, as the Fibonacci numbers, gives its values at $0, \ldots, k - 1$ and its recurrence, <code>*c*[*m* + 2] == *c*[*m* + 1] + *c*[*m*]</code>; where the search with them fails in half of the time, the statement of *n* is proved together with its instances at $n + 1, \ldots, n + k - 1$ by induction, whose step then has the recurrence at hand. Where the definition is of one natural number and computed by a Wolfram Language function, the closed form a polynomial of degree at most 4 fits to its values, or else <code>1 <= *c*[*n*]</code>, is conjectured and proved first, by induction, and the search has it as a theorem too.
- A definition the user wrote that is by computation a definition the theorems of the environment are about, of the same type, stands for it: [TypeTheoryDetermine]() proves the proposition with that definition's name in its place and gives the proof of *proposition*, checked by the kernel, since the two are equal by computation. Euclid's algorithm, `f[a_, 0] := a; f[a_, b_] := f[b, Mod[a, b]]`, which [TypeTheoryFormalize]() reads through fuel, is the [GCD]() of `"NumberTheory"`, and a factorial by its recursion is its [Factorial]().
- In a conjunction of at most 24 hypotheses, the search can follow a chain of natural numbers in which each divides the next. Both `Divisible[n, d]` and `Mod[n, d] == 0` say that $d$ divides $n$. The search uses the division identity and the theorem that a divisor of a number divides each of its multiples.
- A natural number is split into its cases $0$ and $q + 1$ where a definition or a power recurses on it, where it is the divisor of [Mod](), [Quotient]() or [Divisible](), whose theorems assume $1 \le s$, or where the target compares it with $0$. A predicate whose definition is an equation or an inequality, as <code>[Divisible]()[*n*, *m*]</code>, which is <code>[Mod]()[*n*, *m*] == 0</code>, is unfolded where the theorems do not meet it as written.
- An [If]() whose condition the proposition leaves open, as <code>[If]()[x <= 3, x, 3]</code> in the definition that [TypeTheoryFormalize]() reads from `If[x <= 3, x, 3]`, computes to neither branch, so the proposition is split into two cases by the decision of the condition. The definition whose body holds the [If](), as its value or inside arithmetic as in `1 + If[x <= 3, x, 3]`, is unfolded first. Each case has the condition or its negation as a hypothesis and the [If]() as the branch it takes, and a case with another such [If]() is split again. A hypothesis that denies an order, $\lnot (a \le b)$ or $\lnot (a < b)$, is used as the reverse order, $b < a$ or $b \le a$, by the totality of the order, $m \le n \lor n < m$, and the arithmetic then uses it: the prelude's `"lessEqualTotality"` for natural numbers, and `"integerLessEqualTotality"` for the integers of `"NumberTheory"`. A case whose hypotheses contradict one another, as $-x < 0$ and $x < 0$ where both [If]()s of `absoluteValue[-x] == absoluteValue[x]` take their second branch, is proved from the contradiction that the arithmetic of the orders finds. An equation under orders is proved as its two orders, $a \le b$ and $b \le a$, by the antisymmetry of the order: the prelude's `"lessEqualAntisymmetry"` for natural numbers, `"integerLessEqualAntisymmetry"` for the integers of `"NumberTheory"` and `"rationalLessEqualAntisymmetry"` for the rationals, so that $-x = x$ where $0 \le -x$ and $0 \le x$.
- A variable of a subtype, as `m` of <code>[Typed]()[m, [Subtype]()[k |-> k > 0]]</code>, which [TypeTheoryFormalize]() reads from `m_Integer?Positive`, is a natural number with its condition as a hypothesis: the proof takes the variable apart into its element and the proof of the condition, and the search of instances tries the elements that meet the condition, a counterexample giving the element.
- A variable bounded by a closed term, a natural number $k$ with $k \le m$ or $k < m$, or an integer $d$ with $l \le d \le m$, as [AllTrue]() and [AnyTrue]() over a [Range]() are read, is split into its values, at most 100: each case is decided by computation and the case past the bound refuted by it. A negated universal statement is proved by a value of the bound at which the statement is false, and an existential premise gives its witness first.
- The integers' order, whose laws are not found forward, so that they do not fire at every inequality, is still a relation of facts: a theorem concluding it is found backward at the target, as $x \le y$ from $0 \le y - x$; a hypothesis $x \le y$ takes the theorems it is a premise of, as $0 \le y - x$; and a target $0 \le t$ meets a theorem $0 \le a b$ where $0 \le t_1$ and $0 \le t_2$ are known and $t_1 t_2$ is $t$ as a polynomial.
- A target that follows from the equations of the hypotheses and the theorems' instances as polynomials, after rewriting or before, is proved by the cofactor search, `"PolynomialReduce"`, as the step of $(k + 1) \binom{n + 1}{k + 1} = (n + 1) \binom{n}{k}$ by Pascal's rule and the induction hypothesis. An equation of the integers' or the rationals' arithmetic that makes a term smaller rewrites, as $(y + z) - (x + z) = y - x$, and a theorem's conclusion is met modulo the ring: $0 \le a + b$ meets $0 \le z - x$ where $0 \le y - x$ and $0 \le z - y$ are known.
- The following options can be given:

| Option | Default | Description |
| --- | --- | --- |
| [Method]() | [Automatic]() | `"Heuristic"` (the offline default), `"LLM"`, or `{"Heuristic", "LLM"}` to fall back to [LLMFunction]() when heuristics return `"Undetermined"` |
| [TimeConstraint]() | `15` | time budget in seconds for search and LLM calls |
| `"MaxModelSize"` | `3` | maximum finite carrier size tried when constructing certified independence models |
| `"LLMEvaluator"` | [Automatic]() | [Automatic]() for Wolfram AI's default model, an [LLMConfiguration](), or a prompt guidance string wrapped in [LLMConfiguration]() |
| [ProgressReporting]() | [Automatic]() | whether to display live stage progress (`True`, `False`, or [Automatic]() following [$ProgressReporting]()) |

- With `Method -> Automatic`, [TypeTheoryDetermine]() runs strictly offline using its symbolic and tactic heuristics and makes no network calls.
- When [Method]() includes `"LLM"`, candidate tactic lists proposed by [LLMFunction]() are executed in [TypeTheoryProof]() and verified by the trusted kernel before `"Status" -> "Proved"` is ever returned.

## Basic Examples

Decide a closed true proposition by computation in the prelude:

```wl
result = TypeTheoryDetermine[2 + 2 == 4]
```

<!-- => <|"Status" -> "Proved", "Statement" -> 2 + 2 == 4, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> True, "Method" -> "Decide", "Details" -> <||>|> -->

The proof it returns is accepted as a theorem by [TypeTheoryTheorem](), in an extension of the default environment:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, result["Proof"]]}][TwoPlusTwo]
```

<!-- => theorem TwoPlusTwo : 2 + 2 == 4 -->

---

Refute a false universal conjecture with an explicit counterexample and a kernel-checked proof of its negation:

```wl
TypeTheoryDetermine[ForAll[{n}, n^2 <= 2^n]]
```

<!-- => <|"Status" -> "Refuted", "Statement" -> ∀_n∶ℕ n^2 <= 2^n, "Proof" -> Proof complete, "Counterexample" -> <|"n" -> 3|>, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> False, "Method" -> "Counterexample", "Details" -> <||>|> -->

---

Prove a universal arithmetic identity by induction. In the prelude, equality of two natural numbers has a decision procedure. The universal statement has no registered decision procedure, so `"ComputationallyDecidable"` is [False]() even though the proof succeeds.

```wl
TypeTheoryDetermine[ForAll[{n}, 0 + n == n]]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ 0 + n == n, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> False, "Method" -> "Portfolio", "Details" -> <||>|> -->

## Scope

### Environments and Terms

Prove a linear inequality over the integers by naming the `"Integers"` environment:

```wl
TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers]}, x <= y \[Implies] x <= y + 1], "Integers"]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_x∶ℤ ∀_y∶ℤ x <= y ⇒ x <= y + 1, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <|"quotientSoundness" -> "Proposition"|>, "Constructive" -> False, "ComputationallyDecidable" -> False, "Method" -> "Portfolio", "Details" -> <||>|> -->

---

A [TypeTheoryTerm]() carries its own environment:

```wl
term = TypeTheoryTerm[ForAll[{Typed[x, Integers]}, x - x == 0], "Integers"]
```

<!-- => ∀_x∶ℤ x - x == 0 -->

[TypeTheoryDetermine]() checks it in the term's environment:

```wl
TypeTheoryDetermine[term]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_x∶ℤ x - x == 0, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <|"quotientSoundness" -> "Proposition"|>, "Constructive" -> False, "ComputationallyDecidable" -> False, "Method" -> "Portfolio", "Details" -> <||>|> -->

### The Environment's Theorems

Make the number-theory environment the default, so that the calls below need not name it:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

The theorem that the remainder of a sum is the remainder of the sum of the remainders proves that a congruence respects sums:

```wl
TypeTheoryDetermine[ForAll[{a, b, c, s}, 1 <= s \[Implies] Mod[a, s] == Mod[b, s] \[Implies] Mod[a + c, s] == Mod[b + c, s]]]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶ℕ ∀_b∶ℕ ∀_c∶ℕ ∀_s∶ℕ 1 <= s ⇒ Mod[a, s] == Mod[b, s] ⇒ Mod[a + c, s] == Mod[b + c, s], "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <|"quotientSoundness" -> "Proposition"|>, "Constructive" -> False, "ComputationallyDecidable" -> False, "Method" -> "Portfolio", "Details" -> <||>|> -->

A zero remainder says that $c$ is a multiple of $b$. If $a$ divides $b$, it also divides that multiple. The two forms of divisibility can occur in the same argument.

```wl
TypeTheoryDetermine[ForAll[{a, b, c}, Mod[c, b] == 0 \[Implies] Divisible[b, a] \[Implies] Mod[c, a] == 0]]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶ℕ ∀_b∶ℕ ∀_c∶ℕ Mod[c, b] == 0 ⇒ Divisible[b, a] ⇒ Mod[c, a] == 0, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> False, "Method" -> "Portfolio", "Details" -> <||>|> -->

The uniqueness of the quotient proves an equation of quotients, with the remainder it needs, <code>[Mod]()[*n*, *s*]</code>, solved from $n + s = s (q + 1) + r$, $q$ the quotient of $n$:

```wl
TypeTheoryDetermine[ForAll[{n, s}, 1 <= s \[Implies] Quotient[n + s, s] == Quotient[n, s] + 1]]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ ∀_s∶ℕ 1 <= s ⇒ Quotient[n + s, s] == Quotient[n, s] + 1, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> False, "Method" -> "Portfolio", "Details" -> <||>|> -->

The integers' order is an ordered ring's: $x z \le y z$ follows from $0 \le y z - x z$, the product $(y - x) z$ of two nonnegative integers, the library's `"integerNonnegativeMultiplication"`. [TimeConstraint]() `-> 30` gives the search 30 seconds, twice the default:

```wl
TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, x <= y && 0 <= z \[Implies] x z <= y z], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_x∶ℤ ∀_y∶ℤ ∀_z∶ℤ x <= y ∧ 0 <= z ⇒ x z <= y z, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

An equation whose proof needs instances at terms it does not show is proved by a first-order prover, as [TypeTheoryFindProof]() proves it. Extend the prelude by a group given by a left identity, left inverses and associativity:

```wl
SetTypeTheoryEnvironment[TypeTheoryEnvironment["Prelude", {
	TypeTheoryAxiom[groupElement, TypeUniverse[1]],
	TypeTheoryAxiom[groupProduct, TypeSpecifier[{groupElement, groupElement} -> groupElement]],
	TypeTheoryAxiom[groupUnit, groupElement],
	TypeTheoryAxiom[groupInverse, TypeSpecifier[{groupElement} -> groupElement]],
	TypeTheoryAxiom[groupAssociativity, ForAll[{Typed[a, groupElement], Typed[b, groupElement], Typed[c, groupElement]}, groupProduct[groupProduct[a, b], c] == groupProduct[a, groupProduct[b, c]]]],
	TypeTheoryAxiom[groupLeftUnit, ForAll[{Typed[a, groupElement]}, groupProduct[groupUnit, a] == a]],
	TypeTheoryAxiom[groupLeftInverse, ForAll[{Typed[a, groupElement]}, groupProduct[groupInverse[a], a] == groupUnit]]
}]]
```

<!-- => TypeTheoryEnvironment summary box -->

The identity is a right identity too, $a \cdot e = a$; the prover's completion finds the instances of the axioms the proof needs, and the kernel checks the proof replayed from it:

```wl
TypeTheoryDetermine[ForAll[{Typed[a, groupElement]}, groupProduct[a, groupUnit] == a]]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶groupElement groupProduct[a, groupUnit] == a, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Contradiction and Cases

Make the number-theory environment the default:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

A negated statement is proved by contradiction. With $a b$ divisible by the prime $p$, Euclid's lemma gives that $p$ divides $a$ or $b$, and each disjunct meets a hypothesis that says it does not. Here too, and in the examples below, [TimeConstraint]() `-> 30` gives the search 30 seconds:

```wl
TypeTheoryDetermine[ForAll[{p, a, b}, PrimeQ[p] \[Implies] Mod[a, p] != 0 \[Implies] Mod[b, p] != 0 \[Implies] Mod[a b, p] != 0], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_p∶ℕ ∀_a∶ℕ ∀_b∶ℕ PrimeQ[p] ⇒ ¬(Mod[a, p] == 0) ⇒ ¬(Mod[b, p] == 0) ⇒ ¬(Mod[a b, p] == 0), "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

An order is proved by its two cases. Where $\binom{n}{k} \ne 0$, the case $n < k$ is refuted: the library's `"binomialVanishes"` makes the binomial $0$ there:

```wl
TypeTheoryDetermine[ForAll[{n, k}, Binomial[n, k] != 0 \[Implies] k <= n], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ ∀_k∶ℕ ¬(Binomial[n, k] == 0) ⇒ k <= n, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

A divisor is split into $0$ and a successor, and divisibility is unfolded to the remainder it is. Divisibility passes to multiples, by the library's `"remainderZero"` at the divisor $0$ and its remainder of a product above it:

```wl
TypeTheoryDetermine[ForAll[{a, b, d}, Divisible[a, d] \[Implies] Divisible[a b, d]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶ℕ ∀_b∶ℕ ∀_d∶ℕ Divisible[a, d] ⇒ Divisible[a b, d], "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Two predicates can compare the same numbers in opposite orders. For a positive integer $n$, <code>[DivisorSigma]()[0, *n*]</code> counts its positive divisors. Define predicates for having more or fewer than two divisors. Use [Positive]() in both definitions because <code>[DivisorSigma]()[0, 0]</code> stays unevaluated in the Wolfram Language.

```wl
manyDivisorsQ[n_Integer?Positive] := DivisorSigma[0, n] > 2;
SetTypeTheoryEnvironment[TypeTheoryFormalize[manyDivisorsQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
fewDivisorsQ[n_Integer?Positive] := DivisorSigma[0, n] < 2;
SetTypeTheoryEnvironment[TypeTheoryFormalize[fewDivisorsQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

Quantify over the positive natural numbers, the domain of both predicates. The predicates cannot both hold. Give each search 30 seconds.

```wl
TypeTheoryDetermine[
    ForAll[{Typed[n, Subtype[Typed[u, Naturals] |-> u > 0]]}, ! (manyDivisorsQ[n] && fewDivisorsQ[n])],
    TimeConstraint -> 30
]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, ...|> -->

If the count differs from two, one predicate must hold. When both weak inequalities hold, antisymmetry would give equality, which the premise rules out.

```wl
TypeTheoryDetermine[
    ForAll[{Typed[n, Subtype[Typed[u, Naturals] |-> u > 0]]},
        DivisorSigma[0, n] != 2 \[Implies] (manyDivisorsQ[n] || fewDivisorsQ[n])],
    TimeConstraint -> 30
]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Definitions by Cases

A number clamped at $3$ and the larger of two numbers, as Wolfram Language code:

```wl
clampAtThree[x_Integer?NonNegative] := If[x <= 3, x, 3];
largerOf[x_Integer?NonNegative, y_Integer?NonNegative] := If[x <= y, y, x]
```

[TypeTheoryFormalize]() reads each [If]() by the decision of its condition, and the default environment is extended with both:

```wl
SetTypeTheoryEnvironment[Join[TypeTheoryFormalize[clampAtThree], TypeTheoryFormalize[largerOf]]]
```

<!-- => TypeTheoryEnvironment summary box -->

The condition $x \le 3$ is open, so the [If]() computes to neither branch, and [TypeTheoryDetermine]() splits the statement into its two cases. Where $x \le 3$, `clampAtThree[x]` is $x$. Where $\lnot (x \le 3)$, it is $3$, and the hypothesis is used as the reverse order $3 < x$, which gives $3 \le x$. [TimeConstraint]() `-> 30` gives the search 30 seconds:

```wl
TypeTheoryDetermine[ForAll[{x}, clampAtThree[x] <= x], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_x∶ℕ clampAtThree[x] <= x, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Each case of the [If]() in `largerOf[x, y]` has the [If]() of `largerOf[y, x]`, whose condition $y \le x$ is still open, so each is split again. In the case $x \le y$ and $y \le x$, both sides are equal because $x = y$:

```wl
TypeTheoryDetermine[ForAll[{x, y}, largerOf[x, y] == largerOf[y, x]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_x∶ℕ ∀_y∶ℕ largerOf[x, y] == largerOf[y, x], "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Definitions by Recursion

The sum of the squares up to $n$, as Wolfram Language code:

```wl
squareSumTo[n_Integer?NonNegative] := Sum[k^2, {k, 0, n}]
```

[TypeTheoryFormalize]() reads the [Sum]() as a recursion on $n$, and the default environment is extended with it:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[squareSumTo]]
```

<!-- => TypeTheoryEnvironment summary box -->

No theorem is about the new definition, so [TypeTheoryDetermine]() reads its equations off it, $s(0) = 0$ and $s(m + 1) = s(m) + (m + 1)^2$, and proves $6 \sum_{k=0}^{n} k^2 = n (n + 1) (2 n + 1)$ by induction with them, within the 30 seconds of [TimeConstraint]() `-> 30`:

```wl
TypeTheoryDetermine[ForAll[{n}, 6 squareSumTo[n] == n (n + 1) (2 n + 1)], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ 6 squareSumTo[n] == n (n + 1) (2 n + 1), "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The sums of the cubes and of the numbers up to $n$:

```wl
cubeSumTo[n_Integer?NonNegative] := Sum[k^3, {k, 0, n}];
triangleSumTo[n_Integer?NonNegative] := Sum[k, {k, 1, n}];
SetTypeTheoryEnvironment[Join[TypeTheoryFormalize[cubeSumTo], TypeTheoryFormalize[triangleSumTo]]]
```

<!-- => TypeTheoryEnvironment summary box -->

The step of the induction of $4 \sum_{k=0}^{n} k^3 = (2 \sum_{k=1}^{n} k)^2$ needs the closed form of the second sum, which no one stated. [TypeTheoryDetermine]() conjectures it from the values of the Wolfram Language function, $2 t(n) = n^2 + n$, proves it, and proves the statement with it, in the 60 seconds of [TimeConstraint]() `-> 60`:

```wl
TypeTheoryDetermine[ForAll[{n}, 4 cubeSumTo[n] == (2 triangleSumTo[n])^2], TimeConstraint -> 60]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ 4 cubeSumTo[n] == (2 triangleSumTo[n])^2, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The Fibonacci numbers, each the sum of the two before:

```wl
fibonacciTerm[0] = 0;
fibonacciTerm[1] = 1;
fibonacciTerm[n_Integer /; n > 1] := fibonacciTerm[n - 1] + fibonacciTerm[n - 2];
SetTypeTheoryEnvironment[TypeTheoryFormalize[fibonacciTerm]]
```

<!-- => TypeTheoryEnvironment summary box -->

[TypeTheoryFormalize]() reads them as a recursion on the pairs of consecutive numbers. [TypeTheoryDetermine]() reads the values $F(0) = 0$ and $F(1) = 1$ and the recurrence $F(m + 2) = F(m + 1) + F(m)$ off the definition, and proves with them that the numbers grow no faster than the powers of 2, $F(n + 1) \le 2^n$:

```wl
TypeTheoryDetermine[ForAll[{n}, fibonacciTerm[n + 1] <= 2^n], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ fibonacciTerm[n + 1] ≤ 2^n, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Euclid's algorithm, as Wolfram Language code:

```wl
gcdByEuclid[a_, 0] := a;
gcdByEuclid[a_, b_] := gcdByEuclid[b, Mod[a, b]];
SetTypeTheoryEnvironment[TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[gcdByEuclid, "NumberTheory"]]]
```

<!-- => TypeTheoryEnvironment summary box -->

[TypeTheoryFormalize]() reads it through fuel, a recursion on a count of steps, which is by computation the [GCD]() of `"NumberTheory"`. No theorem is about `gcdByEuclid`, so [TypeTheoryDetermine]() proves a statement about it with [GCD]() in its place, where the theorems of `"NumberTheory"` apply: here, that it divides $a$:

```wl
TypeTheoryDetermine[ForAll[{Typed[a, Naturals], Typed[b, Naturals]}, Divisible[a, gcdByEuclid[a, b]]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶ℕ ∀_b∶ℕ Divisible[a, gcdByEuclid[a, b]], "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

and that every common divisor of $a$ and $b$ divides it:

```wl
TypeTheoryDetermine[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[d, Naturals]}, Divisible[a, d] && Divisible[b, d] \[Implies] Divisible[gcdByEuclid[a, b], d]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶ℕ ∀_b∶ℕ ∀_d∶ℕ Divisible[a, d] ∧ Divisible[b, d] ⇒ Divisible[gcdByEuclid[a, b], d], "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Bounded Quantifiers

Primality by trial division, as Wolfram Language code, in the integers:

```wl
primeByTrialQ[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]];
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[primeByTrialQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

[TypeTheoryFormalize]() reads [AllTrue]() as a quantifier over the integers $d$ with $2 \le d \le n - 1$. At $n = 7$ the bound is a closed term, and [TypeTheoryDetermine]() proves the statement by the five cases $d = 2, \ldots, 6$, each decided by computing [Mod]():

```wl
TypeTheoryDetermine[primeByTrialQ[7], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> primeByTrialQ[7], "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

At $n = 8$ the case $d = 2$ is a counterexample, and the statement is refuted:

```wl
TypeTheoryDetermine[primeByTrialQ[8], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Refuted", "Statement" -> primeByTrialQ[8], "Proof" -> Proof complete, ..., "Method" -> "NegationPortfolio", ...|> -->

A variable bounded on both sides by closed terms, here $-3 \le d \le 3$, is split the same way:

```wl
TypeTheoryDetermine[ForAll[{Typed[d, Integers]}, -3 <= d && d <= 3 \[Implies] d^2 <= 9], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_{d∶ℤ} (-3 ≤ d ∧ d ≤ 3) ⇒ d^2 ≤ 9, "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

In `TypeTheoryEnvironment["NumberTheory"]`, [PrimeQ]() is a definition whose closed instances are decided by computation: the divisors below $\lfloor \sqrt{p} \rfloor + 1$, here the numbers below $89$, are each $1$ or $p$, so the statement is proved by `"Decide"`:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
TypeTheoryDetermine[PrimeQ[7919], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", "Statement" -> PrimeQ[7919], "Proof" -> Proof complete, ..., "Method" -> "Decide", ...|> -->

To test a claim about Fibonacci numbers, the search computes each Fibonacci number before testing primality. An unevaluated call or a failure supplies no evidence. At $n=5$ the value is $5$, and the kernel verifies the counterexample.

```wl
TypeTheoryDetermine[ForAll[{Typed[n, Naturals]}, n >= 5 \[Implies] ! PrimeQ[Fibonacci[n]]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Refuted", ..., "Proof" -> Proof complete, "Counterexample" -> <|"n" -> 5|>, ...|> -->

The integer result of a formalized function can be tested in the same way. Selecting one item with repetition from $n$ kinds gives $\binom{n+1-1}{1}=n$. The first prime in the range $n\geq 3$ is $3$.

```wl
selectionsWithRepetition[n_Integer?NonNegative, k_Integer?NonNegative] := Binomial[n + k - 1, k];
SetTypeTheoryEnvironment[TypeTheoryFormalize[selectionsWithRepetition]]
```

<!-- => TypeTheoryEnvironment summary box -->

The search returns the smallest counterexample.

```wl
TypeTheoryDetermine[ForAll[{Typed[n, Naturals]}, n >= 3 \[Implies] ! PrimeQ[selectionsWithRepetition[n, 1]]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Refuted", ..., "Proof" -> Proof complete, "Counterexample" -> <|"n" -> 3|>, ...|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Negative Integers

Find a negative integer whose absolute value is prime.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
KeyTake[TypeTheoryDetermine[Exists[{Typed[n, Integers]}, Sign[n] < 0 && PrimeQ[Abs[n]]]], {"Status", "Witness"}]
```

<!-- => <|"Status" -> "Proved", "Witness" -> <|"n" -> -2|>|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### A Rational Counterexample

The inequality $x^2 \ge x$ holds for every integer. Find a rational number for which it fails.

```wl
SetTypeTheoryEnvironment["Rationals"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
KeyTake[TypeTheoryDetermine[ForAll[{Typed[x, Rationals]}, x^2 >= x]], {"Status", "Counterexample"}]
```

<!-- => <|"Status" -> "Refuted", "Counterexample" -> <|"x" -> 1/2|>|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Lists of Integers

The Hamming weight of a word is the number of its nonzero entries. Use a list of integers so entries can have either sign.

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
wordWeight[word : {___Integer}] := Total[Unitize[word]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[wordWeight]]
```

<!-- => TypeTheoryEnvironment summary box -->

The weight is at most the length. Induction on the list proves the bound. The empty list has weight zero. Each new entry adds either zero or one to the weight and one to the length. Allow 30 seconds for the search.

```wl
TypeTheoryDetermine[ForAll[{Typed[word, {Integers}]}, wordWeight[word] <= Length[word]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, ...|> -->

Reversing the word preserves its length. The same bound can be written with the length on the left.

```wl
TypeTheoryDetermine[ForAll[{Typed[word, {Integers}]}, Length[Reverse[word]] >= wordWeight[word]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, ...|> -->

Is the weight always the length? The empty word satisfies the equality. A single zero refutes it.

```wl
weightResult = TypeTheoryDetermine[ForAll[{Typed[word, {Integers}]}, wordWeight[word] == Length[word]], TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Refuted", ..., "Proof" -> Proof complete, "Counterexample" -> <|"word" -> {0}|>, ...|> -->

Use the proof of the negation to declare a theorem.

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[WeightCanDiffer, weightResult["Proof"]]}][WeightCanDiffer]
```

<!-- => theorem WeightCanDiffer : ¬(∀ word ∶ {ℤ}, wordWeight[word] == Length[word]) -->

An existential question asks for a list whose weight differs from its length. The search tries short lists. It substitutes a candidate into the proposition and checks the resulting proof before reporting a witness.

```wl
wordReport = TypeTheoryDetermine[
    Exists[{Typed[word, {Integers}]}, wordWeight[word] != Length[word]],
    TimeConstraint -> 30
]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> <|"word" -> {0}|>, ...|> -->

The proof can be used to declare a theorem with the original statement.

```wl
With[{proof = wordReport["Proof"]},
    TypeTheoryEnvironment[{TypeTheoryTheorem[WeightDiffers,
        Exists[{Typed[word, {Integers}]}, wordWeight[word] != Length[word]], proof]}][WeightDiffers]
]
```

<!-- => theorem WeightDiffers : ∃ word ∶ {ℤ}, ¬(wordWeight[word] == Length[word]) -->

The two variables can have different types. Appending a negative integer to the empty word raises its weight from 0 to 1.

```wl
TypeTheoryDetermine[
    ForAll[{Typed[word, {Integers}], Typed[j, Integers]},
        j < 0 \[Implies] wordWeight[Append[word, j]] == wordWeight[word]],
    TimeConstraint -> 30
]
```

<!-- => <|"Status" -> "Refuted", ..., "Proof" -> Proof complete, "Counterexample" -> <|"word" -> {}, "j" -> -1|>, ...|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### A Rule with Two Possible Matches

The argument $x$ may already be the expression `0`. If it is, the first argument matches. Otherwise the final `0` matches. In both cases the rule returns the expression `1`. The proof checks both branches for an arbitrary $x$.

```wl
marksZero[___, 0, ___] := 1;
SetTypeTheoryEnvironment[TypeTheoryFormalize[marksZero, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

```wl
TypeTheoryDetermine[ForAll[{Typed[x, Expressions]},
    "DownValues[marksZero]"[Construct[Unevaluated[marksZero], x, Unevaluated[0]]] ==
        "some"[Unevaluated[1]]]]["Proof"]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

### Certified Independence

Extend the default environment with an opaque unary function on the natural numbers:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom[opaqueInv, Naturals -> Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

[TypeTheoryDetermine]() finds two concrete instantiations, one where `opaqueInv` is an involution and one where it is not, certifying independence in the kernel:

```wl
TypeTheoryDetermine[ForAll[{x}, opaqueInv[opaqueInv[x]] == x]]
```

<!-- => <|"Status" -> "Independent", "Statement" -> ∀_x∶ℕ opaqueInv[opaqueInv[x]] == x, "Proof" -> None, "Counterexample" -> None, "Witness" -> None, "Models" -> <|"TrueModel" -> <|"Assignment" -> ..., "Proof" -> Proof complete|>, "FalseModel" -> <|"Assignment" -> ..., "Proof" -> Proof complete|>|>, "Axioms" -> None, "Constructive" -> None, "ComputationallyDecidable" -> False, "Method" -> "CertifiedModelIndependence", "Details" -> <|"IndependenceKind" -> "CertifiedModelIndependence", "OpaqueConstants" -> {"opaqueInv"}|>|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Extend the default with an opaque carrier and binary operation:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[magmaCarrier, TypeUniverse[1]],
    TypeTheoryAxiom[magmaOp, magmaCarrier -> magmaCarrier -> magmaCarrier]
}]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

Commutativity is certified independent by a 1-element commutative model and a 2-element non-commutative model:

```wl
TypeTheoryDetermine[ForAll[{Typed[x, magmaCarrier], Typed[y, magmaCarrier]}, magmaOp[x, y] == magmaOp[y, x]]]
```

<!-- => <|"Status" -> "Independent", "Statement" -> ∀_x∶magmaCarrier ∀_y∶magmaCarrier magmaOp[x, y] == magmaOp[y, x], ..., "Method" -> "CertifiedModelIndependence", "Details" -> <|"IndependenceKind" -> "CertifiedModelIndependence", "OpaqueConstants" -> {"magmaCarrier", "magmaOp"}|>|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Constructive vs. Classical Gaps

Double-negation elimination is not provable in `"Constructive"`; [TypeTheoryDetermine]() reports `"Undetermined"` and records the classical axiom gap in `"Details"`:

```wl
TypeTheoryDetermine[ForAll[{Typed[p, TypeUniverse[0]]}, !!p \[Implies] p], "Constructive"]
```

<!-- => <|"Status" -> "Undetermined", "Statement" -> ∀_p∶Prop ¬¬p ⇒ p, "Proof" -> None, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> None, "Constructive" -> None, "ComputationallyDecidable" -> False, "Method" -> "SearchExhausted", "Details" -> <|"ClassicallyProvable" -> True, "RequiredAxioms" -> <|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|>, "ClassicalProof" -> Proof complete|>|> -->

## Options

### Method

Formalize Gauss's triangular numbers as a recursive definition:

```wl
triangular[0] = 0;
triangular[n_Integer] := n + triangular[n - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[triangular]]
```

<!-- => TypeTheoryEnvironment summary box -->

The offline `"Heuristic"` method, the default, reads the equations of the definition off it, $t(0) = 0$ and $t(m + 1) = t(m) + m + 1$, and proves Gauss's formula by induction with them:

```wl
TypeTheoryDetermine[ForAll[{n}, 2 triangular[n] == n (n + 1)], TimeConstraint -> 45]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ 2 triangular[n] == n (n + 1), "Proof" -> Proof complete, ..., "Method" -> "Portfolio", ...|> -->

`Method -> "LLM"` asks the model alone, without the heuristics: it queries [LLMFunction]() with Wolfram AI's default model to propose candidate tactic scripts, runs them in [TypeTheoryProof](), and checks the resulting proof term in the trusted kernel. `Method -> {"Heuristic", "LLM"}` would try the heuristics first and the model only where they fail. [TimeConstraint]() `-> 45` leaves time for the model's answers:

```wl
#| eval: false
gauss = TypeTheoryDetermine[
    ForAll[{n}, 2 triangular[n] == n (n + 1)],
    Method -> "LLM",
    TimeConstraint -> 45
]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_n∶ℕ 2 triangular[n] == n (n + 1), "Proof" -> Proof complete, ..., "Method" -> "LLMVerified", "Details" -> <|"Tactics" -> ...|>|> -->

The kernel accepts the LLM-assisted proof as a theorem:

```wl
#| eval: false
TypeTheoryEnvironment[{TypeTheoryTheorem[GaussFormula, gauss["Proof"]]}][GaussFormula]
```

<!-- => theorem GaussFormula : ∀_n∶ℕ 2 triangular[n] == n (n + 1) -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### LLMEvaluator

Formalize list summation by structural recursion:

```wl
total[{}] = 0;
total[{x_, rest___}] := x + total[{rest}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[total]]
```

<!-- => TypeTheoryEnvironment summary box -->

Offline heuristics return `"Undetermined"` on its additivity over [Join]():

```wl
TypeTheoryDetermine[ForAll[{a, b}, total[Join[a, b]] == total[a] + total[b]]]
```

<!-- => <|"Status" -> "Undetermined", "Statement" -> ∀_a∶{ℕ} ∀_b∶{ℕ} total[Join[a, b]] == total[a] + total[b], "Proof" -> None, ..., "Method" -> "SearchExhausted", "Details" -> <|"Evidence" -> <|"Checked" -> 1936, "Bound" -> 3, "MaximumLength" -> 3|>|>|> -->

Passing prompt guidance in [LLMConfiguration]() while still using Wolfram AI's default model lets [LLMFunction]() propose the exact structural-induction and rewriting script, which the kernel verifies:

```wl
#| eval: false
TypeTheoryDetermine[
    ForAll[{a, b}, total[Join[a, b]] == total[a] + total[b]],
    Method -> {"Heuristic", "LLM"},
    "LLMEvaluator" -> LLMConfiguration[<|"Prompts" -> "To prove statements about total[Join[a, b]], introduce a and b, do Induction on a, use RewriteRepeated[total, Join] then Ring on the base case, then Introduce[x, rest, ih], RewriteRepeated[total, Join, ih], and Ring."|>],
    TimeConstraint -> 45
]
```

<!-- => <|"Status" -> "Proved", "Statement" -> ∀_a∶{ℕ} ∀_b∶{ℕ} total[Join[a, b]] == total[a] + total[b], "Proof" -> Proof complete, ..., "Method" -> "LLMVerified", "Details" -> <|"Tactics" -> ...|>|> -->

Set the prelude back as the default:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Properties and Relations

A closed decidable false statement has `"ComputationallyDecidable" -> True` and `"Status" -> "Refuted"`:

```wl
refuted = TypeTheoryDetermine[2 + 2 == 5]
```

<!-- => <|"Status" -> "Refuted", "Statement" -> 2 + 2 == 5, "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> True, "Method" -> "Decide", "Details" -> <||>|> -->

Its proof checks against the negation of the statement:

```wl
TypeTheoryCheck[refuted["Proof"]["Term"], TypeTheoryTerm[!(2 + 2 == 5)]]
```

<!-- => Success["TypeChecked", ...] -->

## Possible Issues

A non-proposition such as a type fails with `"NotAProposition"`:

```wl
TypeTheoryDetermine[Naturals]
```

<!-- => Failure["NotAProposition", ...] -->

---

Patterns stay unevaluated so they cannot accidentally launch a search:

```wl
TypeTheoryDetermine[_Association]
```

<!-- => TypeTheoryDetermine[_Association] -->
