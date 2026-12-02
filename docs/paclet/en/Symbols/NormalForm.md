---
Template: Symbol
Name: NormalForm
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/NormalForm
Keywords: [normal form, reduction, computation, evaluation, reduce, beta reduction, unfolding, under binders, proof by computation, #reduce]
SeeAlso: [WeakHeadNormalForm, DefinitionallyEqualQ, TypeTheoryExpression, TypeTheoryTerm, TypeTheoryType, TypeTheoryDefinition]
RelatedGuides: [TypeTheory]
RelatedTutorials: [PatternsAndRewriting, RulesAndComputation]
---

## Usage

<code>[NormalForm]()[*term*]</code> reduces the [TypeTheoryTerm]() *term* and every part of it, under its binders too, until nothing can reduce: its normal form.

<code>[NormalForm]()[*term*, "Implementations" -> True]</code> lets the Wolfram Language compute the axioms that have an `"Implementation"`, where the reduction needs their values.

## Details & Options

- [NormalForm]() is [WeakHeadNormalForm]() applied to the term, then to each of its parts: a function's body is reduced with its variable free, and the arguments of an application that is stuck are reduced.
- It applies functions to their arguments, unfolds definitions and local definitions, computes recursors on constructors and natural numbers as literals, and takes the fields of a structure, so a closed term of data reduces to its value. Theorems and axioms never unfold.
- A natural number over a part that does not compute has one normal form, that part and a number: $(k + 1) + 1$, the successor of the successor of $k$ and $k + 2$ all give $k + 2$. A sum with a number is not reduced a successor at a time, so $k + 1000000$ is its own normal form. Where the environment registers no addition, a successor stays a successor.
- A [TypeTheoryTerm]() without an environment is in the default environment, the prelude unless [SetTypeTheoryEnvironment]() set another.
- An expression of the Wolfram Language, of the type [Expressions](), shows bare, without the [Unevaluated]() that quotes it.
- A value whose reading alone does not elaborate again, as a lone string, which on its own names a constant, the empty list, a value of a sum or `"none"`, comes back ascribed its type, <code>[Typed]()[*value*, *type*]</code>, so that the result elaborates to a term of the same type; its reading in the Wolfram Language, [TypeTheoryExpression](), is the same.
- With `"Implementations" -> True` an axiom declared with <code>"Implementation" -> *f*</code> is computed by *f* where it is applied to values: numbers, strings and Booleans, as [TypeTheoryExpression]() reads them. The kernel never runs an implementation, so a term that needs one stops at the axiom; this option takes the closed parts of the term that do, computes them, and lets the kernel go on from the values, a part with a bound variable waiting until the reduction has given the variable its value. What *f* gives is read as a literal of the axiom's result type, or, given as <code>[HoldComplete]()[*term*]</code>, elaborated as that term, so the kernel checks the value it is handed. The result is a value as the Wolfram Language computes it, not a fact the kernel proved: no theorem rests on it.
- Two terms are equal by computation when their normal forms are the same, which [DefinitionallyEqualQ]() decides without computing them in full, and `"Reflexivity"` proves an equation whose two sides are.

## Basic Examples

The body of a function reduces with its variable free:

```wl
NormalForm[TypeTheoryTerm[n |-> n + 0]]
```

<!-- => (n ∶ ℕ) ↦ n -->

---

The factorial, defined by the recursor of the natural numbers:

```wl
factorials = TypeTheoryEnvironment[{TypeTheoryDefinition[FactorialOf, n |-> InductiveRecursor[Naturals][Naturals &, 1, {k, r} |-> (k + 1) r, n]]}]
```

<!-- => TypeTheoryEnvironment summary box: 276 constants -->

The definition unfolds and the recursor computes on the literal, here the factorial of 20:

```wl
NormalForm[TypeTheoryTerm[FactorialOf[20], factorials]]
```

<!-- => 2432902008176640000 -->

---

A rewriting of expressions reduces to the expression it gives, shown bare, here the logarithm of a product split into a sum:

```wl
NormalForm[TypeTheoryTerm[ReplaceRepeated[log[a b c], log[x_ y_] :> log[x] + log[y]]]]
```

<!-- => log[a] + (log[b] + log[c]) -->

## Scope

A local definition unfolds under the binder, and the body keeps its variable:

```wl
NormalForm[TypeTheoryTerm[m |-> With[{pair = Typed[x, Naturals] |-> {x, x}}, pair[m]]]]
```

<!-- => (m ∶ ℕ) ↦ {m, m} -->

---

[Not]() is a definition, which unfolds:

```wl
NormalForm[TypeTheoryTerm[!(1 == 2)]]
```

<!-- => 1 == 2 ⇒ False -->

---

An axiom does not unfold, but its argument reduces, here to 3:

```wl
NormalForm[TypeTheoryTerm[ExpressionEvaluate[1 + 2]]]
```

<!-- => ExpressionEvaluate[3] -->

---

An axiom whose `"Implementation"` names the Wolfram Language function that computes it, here [PrimePi](), added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom["primeCount", Naturals -> Naturals, "Implementation" -> PrimePi]}]
```

<!-- => TypeTheoryEnvironment summary box: 276 constants -->

It stays applied in a normal form, since the kernel never runs it:

```wl
NormalForm[TypeTheoryTerm["primeCount"[6 + 4] + 1]]
```

<!-- => primeCount[10] + 1 -->

With `"Implementations" -> True` the Wolfram Language computes it, and the kernel goes on from its value:

```wl
NormalForm[TypeTheoryTerm["primeCount"[6 + 4] + 1], "Implementations" -> True]
```

<!-- => 5 -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 275 constants -->

---

A sum with a number is a normal form, and successors add to the number:

```wl
NormalForm[TypeTheoryTerm[k |-> k + 1000000]]
```

<!-- => (k ∶ ℕ) ↦ k + 1000000 -->

```wl
NormalForm[TypeTheoryTerm[k |-> "successor"["successor"[k]] + 3]]
```

<!-- => (k ∶ ℕ) ↦ k + 5 -->

The number on the left stays where it is, since addition recurs on its second argument:

```wl
NormalForm[TypeTheoryTerm[k |-> 3 + k]]
```

<!-- => (k ∶ ℕ) ↦ 3 + k -->

## Applications

Under the quantifier, $n + 0$ computes to $n$, since addition recurs on its second argument:

```wl
NormalForm[TypeTheoryTerm[ForAll[{n}, n + 0 == n]]]
```

<!-- => ∀_n∶ℕ n == n -->

So the statement is proved by computation, for every *n*:

```wl
TypeTheoryProof[ForAll[{n}, n + 0 == n], {"Introduce"[n], "Reflexivity"}]
```

<!-- => Proof complete -->

## Properties and Relations

[WeakHeadNormalForm]() reduces only the head, here the list's first constructor, and leaves its elements:

```wl
WeakHeadNormalForm[TypeTheoryTerm[{1 + 1, 2 * 3}]]
```

<!-- => {1 + 1, 2 3} -->

---

Terms with the same normal form are equal by computation:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[{1 + 1, 2 * 3}], TypeTheoryTerm[{2, 6}]]
```

<!-- => True -->

---

A theorem, which does not unfold:

```wl
arithmetic = TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 276 constants -->

Its proof stays a name:

```wl
NormalForm[TypeTheoryTerm[TwoPlusTwo, arithmetic]]
```

<!-- => TwoPlusTwo -->

## Possible Issues

A term with a free variable reduces only as far as it computes: addition recurs on its second argument, here the variable, so $0 + n$ is stuck:

```wl
NormalForm[TypeTheoryTerm[ForAll[{n}, 0 + n == n]]]
```

<!-- => ∀_n∶ℕ 0 + n == n -->

So `"Reflexivity"` does not prove it, and the proof needs `"Induction"`:

```wl
TypeTheoryProof[ForAll[{n}, 0 + n == n], {"Introduce"[n], "Reflexivity"}]
```

<!-- => Failure["NotReflexive", ...] -->

---

[NormalForm]() takes a [TypeTheoryTerm](); an expression on its own evaluates and stays as it is:

```wl
NormalForm[1 + 1]
```

<!-- => NormalForm[2] -->

---

A term that does not type-check gives a [Failure]():

```wl
NormalForm[TypeTheoryTerm[1 + "true"]]
```

<!-- => Failure["TypeMismatch", ...] -->
