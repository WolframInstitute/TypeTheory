---
Template: Symbol
Name: InductiveRecursor
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/InductiveRecursor
Keywords: [recursor, induction, recursion, eliminator, inductive type, motive, minor premise, case analysis, large elimination, iota reduction, nested inductive type]
SeeAlso: [TypeTheoryInductiveType, TypeTheoryTactic, WeakHeadNormalForm, NormalForm, TypeTheoryDefinition, Naturals]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, ProgramsAndProofs]
---

## Usage

<code>[InductiveRecursor]()[*type*]</code> is the recursor of the inductive type *type*, generated when the type is declared.

<code>[InductiveRecursor]()[*type*, *k*]</code> is the recursor on the *k*th container that *type*, or a type declared with it, is nested in.

## Details & Options

- Its arguments are the type's parameters (implicit), a motive, one minor premise per constructor, the indices (implicit) and the term to eliminate. For types declared together, or nested in containers, there is a motive for each type and container, and a minor premise for each of their constructors.
- The motive is a function from the term eliminated to the type of the result, which may depend on the term: a type such as [Naturals]() for a definition by recursion, a proposition for a proof by induction.
- A minor premise takes the constructor's fields and a result for each recursive field: the recursive call, or the induction hypothesis.
- Applied to a constructor, the recursor reduces to its minor premise, and on a literal of the natural numbers to the case of its predecessor; at a variable it does not reduce, so a fact about a definition by recursion at a variable is proved by induction.
- The motive may go into any universe, except for a proposition with more than one constructor, as [Or](), or with a constructor that holds data, as [Exists]() holds its witness: those eliminate only into Prop, so no function computes data from their proofs. [And](), [Equal]() and [False]() eliminate into any universe.
- The recursor is how definitions recurse and how proofs go by induction: the tactics `"Induction"` and `"Cases"` build an application of it.
- The kernel reduces a recursion on a literal *n* one step at a time, *n* steps deep, and near a thousand nested steps it reports that the computation goes deeper than it can recurse, a [Failure]() tagged `"RecursionLimit"`; the arithmetic that [TypeTheoryNaturalNumbers]() registers, [Plus]() and the others, computes on literals with Wolfram integers instead. The kernel does not share results either, so a step that uses the result before it twice, as a Fibonacci step does, computes it twice, and the time grows exponentially with *n*.
- <code>[InductiveRecursor]()[*type*]</code> shows as *type*_rec, and <code>[InductiveRecursor]()[*type*, *k*]</code> as *type*_rec_*k*.
- In [TraditionalForm]() a recursor applied to all its arguments shows as its cases, not as a call of many arguments: the recursor beside the term it recurses on, then a row for the motive and a row for each constructor, labelled by the constructor applied to the variables the case binds for its fields, with the rest of the case beside it, its induction hypotheses and its value. The parameters and the indices, which the motive and the term recursed on determine, are not shown, and arguments past the recursor's own are a last row. A recursor of types declared together, or one applied to fewer arguments, shows as in [StandardForm]().

## Basic Examples

The recursor of the natural numbers:

```wl
TypeTheoryType[InductiveRecursor[Naturals]]
```

<!-- => ∀_m∶ℕ → Sort u m[0] → (∀_n∶ℕ m[n] → m[n + 1]) → ∀_t∶ℕ m[t] -->

---

Recursion: double a natural number, adding 2 for each successor:

```wl
double = TypeTheoryTerm[n |-> InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> r + 2, n]]
```

<!-- => n ↦ ℕ_rec[ℕ &, 0, k r ↦ r + 2, n] -->

Applied to 5, it computes:

```wl
WeakHeadNormalForm[TypeTheoryTerm[double[5]]]
```

<!-- => 10 -->

---

The recursor of the Booleans is a conditional, with the case of `"false"` first; $3 \le 2$ decides to `"false"`:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[Booleans][Naturals &, 10, 20, DecideProposition[3 <= 2]]]]
```

<!-- => 10 -->

## Scope

### Recursion

The factorial of 5, multiplying by $k + 1$ at each successor $k + 1$:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[Naturals][Naturals &, 1, {k, r} |-> r * (k + 1), 5]]]
```

<!-- => 120 -->

---

The sum of a list, with the recursor of [List](), whose minor premise for a list with a first element takes the element, the rest and the sum of the rest:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[List][Naturals &, 0, {x, rest, r} |-> x + r, {1, 2, 3}]]]
```

<!-- => 6 -->

---

The recursor of [CartesianProductType]() applies a function of two arguments to the fields of a pair:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[CartesianProductType][Naturals &, {x, y} |-> x * y, "pair"[6, 7]]]]
```

<!-- => 42 -->

---

A motive into a universe makes a type by cases, here the natural numbers for `"true"`:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[Booleans][TypeUniverse[1] &, Booleans, Naturals, "true"]]]
```

<!-- => ℕ -->

---

A motive that depends on the term makes the type of the result depend on it. Vectors are lists indexed by their length, and the vector of $n$ zeros is by recursion on $n$ with the motive `Vector[Naturals, #] &`: at 0 the result is a vector of length 0, and at $k + 1$ one of length $k + 1$ made of the result at $k$. The type and the function, added to the default environment:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryInductiveType[Vector, ForAll[{Typed[A, TypeUniverse[1]], Typed[n, Naturals]}, TypeUniverse[1]], {
        "empty" -> ForAll[{TypedImplicit[A, TypeUniverse[1]]}, Vector[A, 0]],
        "push" -> ForAll[{TypedImplicit[A, TypeUniverse[1]], TypedImplicit[n, Naturals], Typed[x, A], Typed[rest, Vector[A, n]]}, Vector[A, n + 1]]
    }],
    TypeTheoryDefinition[zeros, n |-> InductiveRecursor[Naturals][Vector[Naturals, #] &, "empty", {k, rest} |-> "push"[0, rest], n]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 283 constants -->

The type of the function says the length of its result:

```wl
TypeTheoryType[zeros]
```

<!-- => ∀_n∶ℕ Vector[ℕ, n] -->

At 3 it computes to a vector of the type `Vector[Naturals, 3]`:

```wl
NormalForm[TypeTheoryTerm[zeros[3]]]
```

<!-- => push[0, push[0, push[0, empty]]] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

### Induction

A proof by induction, written with the recursor: the motive is the statement, the minor premise for 0 proves it at 0, and the one for successors takes the induction hypothesis `ih`:

```wl
TypeTheoryType[n |-> InductiveRecursor[Naturals][
    k |-> 0 + k == k,
    "equalityReflexivity"[0],
    {k, ih} |-> "equalityCongruence"["successor", ih],
    n
]]
```

<!-- => ∀_n∶ℕ 0 + n == n -->

---

Case analysis on a disjunction, with one minor premise for each side:

```wl
TypeTheoryType[{p, q, Typed[h, p || q]} |-> InductiveRecursor[Or][q || p &, "orIntroductionRight"[#] &, "orIntroductionLeft"[#] &, h]]
```

<!-- => ∀_p∶Prop ∀_q∶Prop (p ∨ q) ⇒ (q ∨ p) -->

---

Induction on a proof of an inequality, whose recursor takes a motive of the index `j` as well: from $m \le n$, $m \le n + 1$:

```wl
TypeTheoryType[{m, n, Typed[h, m <= n]} |-> InductiveRecursor[LessEqual][
    {j, t} |-> m <= j + 1,
    "lessEqualStep"["lessEqualReflexivity"],
    {j, t, ih} |-> "lessEqualStep"[ih],
    h
]]
```

<!-- => ∀_m∶ℕ ∀_n∶ℕ m <= n ⇒ m <= n + 1 -->

---

The recursor of [Equal]() substitutes equals: a bound on `m` holds for `n` too:

```wl
TypeTheoryType[{m, n, Typed[e, m == n], Typed[h, m <= 5]} |-> InductiveRecursor[Equal][{x, t} |-> x <= 5, h, e]]
```

<!-- => ∀_m∶ℕ ∀_n∶ℕ m == n ⇒ m <= 5 ⇒ n <= 5 -->

---

[False]() has no constructor, so its recursor has no minor premise, and proves anything:

```wl
TypeTheoryType[h |-> InductiveRecursor[False][2 + 2 == 5 &, h]]
```

<!-- => False ⇒ 2 + 2 == 5 -->

### Nested Types

Rose trees, each with a list of rose trees as its children:

```wl
roses = TypeTheoryEnvironment[{TypeTheoryInductiveType[Rose, TypeUniverse[1], {
    RoseNode -> ForAll[{Typed[label, Naturals], Typed[children, {Rose}]}, Rose]
}]}]
```

<!-- => TypeTheoryEnvironment summary box: 282 constants -->

A tree nested in a list of trees has a recursor on the list as well, with the same motives and minor premises:

```wl
TypeTheoryType[InductiveRecursor[Rose, 1], roses]
```

<!-- => ∀_m1∶Rose → Sort u ∀_m2∶{Rose} → Sort u (∀_label∶ℕ ∀_children∶{Rose} m2[children] → m1[RoseNode[label, children]]) → m2[{}] → (∀_x∶Rose ∀_l∶{Rose} m1[x] → m2[l] → m2[Prepend[l, x]]) → ∀_t∶{Rose} m2[t] -->

## Applications

The sum $1 + 2 + \dots + n$, by recursion, added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[SumTo, n |-> InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> r + (k + 1), n]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

It computes in the kernel:

```wl
WeakHeadNormalForm[TypeTheoryTerm[SumTo[100]]]
```

<!-- => 5050 -->

Gauss's formula, by induction: `"RewriteRepeated"` unfolds `SumTo` at the successor $k + 1$, the recursor's step:

```wl
gauss = TypeTheoryProof[ForAll[{n}, 2 * SumTo[n] == n * (n + 1)], {
    "Introduce"[n],
    "Induction"[n],
    "Reflexivity",
    "Introduce"[k, ih],
    "RewriteRepeated"[SumTo]
}]
```

<!-- => Proof, 1 goal: k ∶ ℕ, ih ∶ 2 SumTo[k] == k (k + 1) ⊢ 2 (SumTo[k] + (k + 1)) == (k + 1) ((k + 1) + 1) -->

The induction hypothesis finishes it, as a polynomial combination:

```wl
TypeTheoryTactic["PolynomialReduce"][gauss]
```

<!-- => Proof complete -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Properties and Relations

`"Induction"` builds the recursor: the proof term of a proof by induction applies it:

```wl
proof = TypeTheoryProof[ForAll[{n}, 0 + n == n], {
    "Introduce"[n],
    "Induction"[n],
    "Reflexivity",
    "Introduce"[k, ih],
    "Exact"["equalityCongruence"["successor", ih]]
}]
```

<!-- => Proof complete -->

Its term:

```wl
proof["Term"]
```

<!-- => (n ∶ ℕ) ↦ ℕ_rec[(n1 ∶ ℕ) ↦ 0 + n1 == n1, equalityReflexivity[0 + 0], (k ∶ ℕ) (ih ∶ 0 + k == k) ↦ equalityCongruence[successor, ih], n] -->

[TraditionalForm]() shows the recursor as its cases: the recursor beside the term it recurses on, a row for the motive, and a row for each constructor, labelled by the constructor applied to the variables of the case:

```wl
TraditionalForm[proof["Term"]]
```

<!-- => (n ∶ ℕ) ↦ over the cases of ℕ_rec n: motive (n1 ∶ ℕ) ↦ 0 + n1 = n1; 0: equalityReflexivity(0 + 0); k + 1: (ih ∶ 0 + k = k) ↦ equalityCongruence(successor, ih) -->

---

Doubling, by recursion:

```wl
double = TypeTheoryTerm[n |-> InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> r + 2, n]]
```

<!-- => n ↦ ℕ_rec[ℕ &, 0, k r ↦ r + 2, n] -->

At a successor of a variable the recursor takes a step, so the equation of the step holds by computation:

```wl
TypeTheoryProof[ForAll[{n}, double[n + 1] == double[n] + 2], {"Introduce"[n], "Reflexivity"}]
```

<!-- => Proof complete -->

---

The recursor of [Or]() has a motive into Prop only, so a proof of a disjunction is taken apart only to prove a proposition:

```wl
TypeTheoryType[InductiveRecursor[Or]]
```

<!-- => ∀_{a ∶ Prop} ∀_{b ∶ Prop} ∀_m∶(a ∨ b) → Prop (∀_p∶a m[orIntroductionLeft[p]]) ⇒ (∀_q∶b m[orIntroductionRight[q]]) ⇒ ∀_t∶a ∨ b m[t] -->

---

The recursor of [And]() has a motive into any universe, `Sort u`, since a conjunction has one constructor whose fields are proofs:

```wl
TypeTheoryType[InductiveRecursor[And]]
```

<!-- => ∀_{a ∶ Prop} ∀_{b ∶ Prop} ∀_m∶(a ∧ b) → Sort u (∀_left∶a ∀_right∶b m[andIntroduction[left, right]]) → ∀_t∶a ∧ b m[t] -->

## Possible Issues

Doubling, by recursion:

```wl
double = TypeTheoryTerm[n |-> InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> r + 2, n]]
```

<!-- => n ↦ ℕ_rec[ℕ &, 0, k r ↦ r + 2, n] -->

At a variable the recursor does not reduce, so `double[n] == n + n` needs a proof by induction, not by computation:

```wl
TypeTheoryProof[ForAll[{n}, double[n] == n + n], {"Introduce"[n], "Reflexivity"}]
```

<!-- => Failure["NotReflexive", ...] -->

On a literal it reduces one successor at a time, and at 1000 that goes deeper than the kernel recurses:

```wl
WeakHeadNormalForm[TypeTheoryTerm[double[1000]]]
```

<!-- => Failure["RecursionLimit", ...] -->

The kernel computes [Plus]() on literals at once:

```wl
WeakHeadNormalForm[TypeTheoryTerm[1000 + 1000]]
```

<!-- => 2000 -->

---

A disjunction eliminates only into Prop, so a function cannot compute a number from a proof of one:

```wl
TypeTheoryType[Typed[h, True || False] |-> InductiveRecursor[Or][Naturals &, 1 &, 2 &, h]]
```

<!-- => Failure["TypeMismatch", ...] -->
