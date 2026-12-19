---
Template: Symbol
Name: Subtype
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Subtype
Keywords: [subtype, property, element, proof, refinement type, dependent pair, structure, proof irrelevance, prelude, classical logic]
SeeAlso: [ChosenWitness, Exists, Nonempty, DependentSum, CartesianProductType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude]
---

## Usage

<code>[Subtype]()[*P*]</code> is the type of the elements $x$ of a type that come with a proof of $P(x)$.

## Details & Options

- [Subtype]() is an inductive type of the prelude, with the one constructor `"subtype"`. The type of the elements is an implicit argument, found from the type of *P*.
- A value `s` of <code>[Subtype]()[*P*]</code> is a structure of two parts: `s["element"]` is the element and `s["proof"]` the proof of its property. `s[[1]]` and `s[[2]]` are the same parts by their indices. The kernel checks the proof against the element: `"subtype"[x, h]` is in <code>[Subtype]()[*P*]</code> only if `h` proves $P(x)$.
- The element also goes by the name of the predicate's variable: for `s` of the type `Subtype[n |-> 2 <= n]`, `s["n"]` is `s["element"]`. Where the subtype is a definition whose predicate is one too, the element shows by that name, as `n["integer"]` for a machine integer `n` of <code>[TypeTheoryEnvironment]()["Machine"]</code>.
- The parts' own names come first: where the predicate's variable is itself called `proof`, `s["proof"]` is the proof, and the element is `s["element"]`.
- A name is how a part is written and shown, and no part of the term: the term is the part by its index. An output shows a named part in the brackets of a part, `s〚element〛`.
- Where the type of the elements is expected, a value `s` of a subtype stands for `s["element"]`, which elaboration writes. Where another type is expected, `s` stands for that element coerced, so a positive natural number `m` gives `Mod[a, m]` of an integer `a`.
- Where a subtype of the natural numbers is expected, a natural-number literal $n$ is `"subtype"[n, "decideSoundness"["equalityReflexivity"["true"]]]`, its proof the decision of $P(n)$. A literal outside the subtype, or any other term of the natural numbers, gets no proof and fails as a type mismatch that names the subtype.
- At a subtype of [Integers]() or [Rationals](), an integer literal can have either sign. A literal fraction with a positive denominator can be used at a subtype of [Rationals](). The kernel checks the condition at the resulting value.
- When the base is a list type, a list of integer literals is read at that type. A list of rationals can also include literal fractions. The predicate must be decidable and compute to true. A list with a variable entry needs a proof supplied by the caller.
- [TypeTheoryFormalize]() reads a condition that bounds an integer argument from below by 1 or more, as `m_Integer?Positive`, as a subtype of the natural numbers, `m ∶ {m ∶ ℕ /; m > 0}`.
- Any two proofs of a proposition are equal, so two values with the same element are equal by computation, whatever proofs they hold.
- A value of a [Subtype]() is data, and its element computes. An element of the proposition <code>[Exists]()[*P*]</code> is a proof, which cannot be taken apart to compute its witness; [ChosenWitness]() chooses one, through a [Subtype]().
- For elements in `Sort u`, <code>[Subtype]()[*P*]</code> is in `Sort (max 1 u)`: it is a type of data even when its elements are proofs.
- [Subtype]() is declared with the prelude's classical declarations, with [ChosenWitness](), so <code>[TypeTheoryEnvironment]()["Constructive"]</code> does not have it.
- <code>[Subtype]()[[Function]()[{[Typed]()[*x*, *A*]}, *p*]]</code> displays as `{x ∶ A /; p}`.

## Basic Examples

The type of [Subtype]():

```wl
TypeTheoryType[Subtype]
```

<!-- => ∀_{α ∶ Sort u} (α → Prop) → Sort (max 1 u) -->

---

The number 4 with a proof that it is at least 2, by computing the decision of $2 \le 4$:

```wl
TypeTheoryType[Typed["subtype"[4, "decideSoundness"["equalityReflexivity"["true"]]], Subtype[n |-> 2 <= n]]]
```

<!-- => {n ∶ ℕ /; 2 <= n} -->

---

The proof of a value is of the property of its element:

```wl
TypeTheoryType[Typed[s, Subtype[n |-> 2 <= n]] |-> s["proof"]]
```

<!-- => ∀_s∶{n∶ℕ /; 2 <= n} 2 <= s〚"element"〛 -->

## Scope

The element computes:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed["subtype"[4, "lessEqualStep"["lessEqualStep"["lessEqualReflexivity"]]], Subtype[n |-> 2 <= n]]["element"]]]
```

<!-- => 4 -->

---

The element is a number, so arithmetic applies to it:

```wl
TypeTheoryType[Typed[s, Subtype[n |-> 2 <= n]] |-> s["element"] + 1]
```

<!-- => {n ∶ ℕ /; 2 <= n} → ℕ -->

---

The element by the name of the predicate's variable, and by its index, is the same term:

```wl
TypeTheoryProof[ForAll[{Typed[s, Subtype[n |-> 2 <= n]]}, s["n"] == s["element"] && s[[1]] == s["element"]], {
    "Introduce"[s], "Constructor", "Reflexivity", "Reflexivity"
}]
```

<!-- => Proof complete -->

---

The property of an element proves others, here that it is at least 1, with `"lessEqualTransitivity"`:

```wl
TypeTheoryProof[ForAll[{Typed[s, Subtype[n |-> 2 <= n]]}, 1 <= s["element"]], {
    "Introduce"[s],
    "Exact"["lessEqualTransitivity"["lessEqualStep"["lessEqualReflexivity"], s["proof"]]]
}]
```

<!-- => Proof complete -->

---

A subtype of types, those that have an element:

```wl
TypeTheoryType[Subtype[Typed[A, TypeUniverse[1]] |-> Nonempty[A]]]
```

<!-- => Type 1 -->

---

A subtype of the proofs of a proposition is still a type of data:

```wl
TypeTheoryType[Subtype[Typed[h, True] |-> True]]
```

<!-- => Type -->

---

An option of an element of a subtype, here the number 3 with the proof that its double is 6:

```wl
TypeTheoryType[Typed["some"["subtype"[3, "equalityReflexivity"[6]]], OptionType[Subtype[n |-> n + n == 6]]]]
```

<!-- => OptionType[{n ∶ ℕ /; n + n == 6}] -->

---

Where a natural number is expected, a value of a subtype of the natural numbers stands for its element:

```wl
NormalForm[TypeTheoryTerm[Typed[s, Subtype[n |-> 2 <= n]] |-> s + 1]]
```

<!-- => (s ∶ {n ∶ ℕ /; 2 <= n}) ↦ s〚element〛 + 1 -->

---

Where the subtype is expected, a natural-number literal is its element, with the proof that deciding the property gives:

```wl
TypeTheoryType[Typed[5, Subtype[n |-> 2 <= n]]]
```

<!-- => {n ∶ ℕ /; 2 <= n} -->

---

A list of integer literals is accepted where a subtype of lists is expected, with the condition decided by computation. The expected type gives both entries the type [Integers](), the positive one too:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

```wl
TypeTheoryTerm[Typed[{1, -2}, Subtype[Typed[v, {Integers}] |-> Length[v] == 2]]]
```

<!-- => {1, -2} ∶ {v ∶ {ℤ} /; Length[v] == 2} -->

A singleton fails the length test:

```wl
TypeTheoryType[Typed[{1}, Subtype[Typed[v, {Integers}] |-> Length[v] == 2]]]
```

<!-- => Failure["TypeMismatch", ...] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A signed integer or a fraction gets its proof by computation in the base type.

```wl
SetTypeTheoryEnvironment["Rationals"]
```

<!-- => TypeTheoryEnvironment summary box: 563 constants -->

```wl
TypeTheoryTerm[Typed[-3, Subtype[Typed[x, Integers] |-> x != 0]]]
```

<!-- => -3 ∶ {x ∶ ℤ /; x != 0} -->

```wl
TypeTheoryTerm[Typed[8/3, Subtype[Typed[q, Rationals] |-> q >= 0]]]
```

<!-- => 8/3 ∶ {q ∶ ℚ /; q >= 0} -->

The sign of the fraction matters. The following input fails the same condition.

```wl
TypeTheoryType[TypeTheoryTerm[Typed[-1/2, Subtype[Typed[q, Rationals] |-> q >= 0]]]]
```

<!-- => Failure["TypeMismatch", ...] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Applications

The even numbers, each made with its half as the witness of its property, added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[EvenNumber, Typed[
    j |-> "subtype"[j + j, "existsIntroduction"[j, "equalityReflexivity"[j + j]]],
    TypeSpecifier[{Naturals} -> Subtype[n |-> Exists[{k}, k + k == n]]]
]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The even number of 3 is 6:

```wl
WeakHeadNormalForm[TypeTheoryTerm[EvenNumber[3]["element"]]]
```

<!-- => 6 -->

It comes with the proof that it is even:

```wl
TypeTheoryType[EvenNumber[3]["proof"]]
```

<!-- => ∃_k∶ℕ k + k == EvenNumber[3]〚"element"〛 -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Properties and Relations

Two elements with the same number are equal, whatever their proofs, here one by steps of the order and one by computation:

```wl
DefinitionallyEqualQ[
    TypeTheoryTerm[Typed["subtype"[4, "lessEqualStep"["lessEqualStep"["lessEqualReflexivity"]]], Subtype[n |-> 2 <= n]]],
    TypeTheoryTerm[Typed["subtype"[4, "decideSoundness"["equalityReflexivity"["true"]]], Subtype[n |-> 2 <= n]]]
]
```

<!-- => True -->

---

A value is its two parts, by computation:

```wl
TypeTheoryProof[ForAll[{Typed[s, Subtype[n |-> 2 <= n]]}, s == "subtype"[s["element"], s["proof"]]], {"Introduce"[s], "Reflexivity"}]
```

<!-- => Proof complete -->

---

A subtype is data, in `Type`:

```wl
TypeTheoryType[Subtype[n |-> 2 <= n]]
```

<!-- => Type -->

The existence of such a number is a proposition, in Prop:

```wl
TypeTheoryType[Exists[n |-> 2 <= n]]
```

<!-- => Prop -->

---

[ChosenWitness]() takes the first field of a [Subtype]() that `"choice"` chooses:

```wl
TypeTheoryEnvironment["Prelude"][ChosenWitness]
```

<!-- => definition ChosenWitness : ∀_{α∶Sort u} ∀_{P∶α → Prop} Exists[P] → α := {α∶Sort u} {P∶α → Prop} (h∶Exists[P]) ↦ choice[Exists_rec[(t∶Exists[P]) ↦ Nonempty[Subtype[P]], (w∶α) (k∶P[w]) ↦ nonempty[subtype[w, k]], h]]〚"element"〛 -->

## Possible Issues

Only a literal gets a proof: a variable of the natural numbers where the subtype is expected is a type mismatch, and no proof of its property is searched for:

```wl
TypeTheoryType[Typed[Typed[n, Naturals] |-> n, Naturals -> Subtype[k |-> 2 <= k]]]
```

<!-- => Failure["TypeMismatch", ...] -->

---

A proof of the property of another number is rejected: the decision of $2 \le 1$ computes to `"false"`:

```wl
TypeTheoryType[Typed["subtype"[1, "decideSoundness"["equalityReflexivity"["true"]]], Subtype[n |-> 2 <= n]]]
```

<!-- => Failure["TypeMismatch", ...] -->

---

A proof of an existential statement eliminates only into propositions, so it does not give an element of a [Subtype](); [ChosenWitness]() chooses one instead:

```wl
TypeTheoryType[Typed[h, Exists[n |-> n + n == 6]] |-> InductiveRecursor[Exists][Subtype[n |-> n + n == 6] &, {w, k} |-> "subtype"[w, k], h]]
```

<!-- => Failure["TypeMismatch", ...] -->

---

The constructive environment does not have [Subtype]():

```wl
TypeTheoryType[Subtype, "Constructive"]
```

<!-- => Failure["ElaborationFailed", ...] -->
