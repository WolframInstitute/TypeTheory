---
Template: Symbol
Name: IsTypeEquivalence
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/IsTypeEquivalence
Keywords: [equivalence, bi-invertible, inverse, HoTT, homotopy type theory, univalence, cubical type theory, contractible fibers]
SeeAlso: [EquivalenceProof, TypeEquivalence, Fiber, IsContractible, InductiveRecursor]
RelatedGuides: [TypeTheory]
RelatedTutorials: [HomotopyTypeTheory, CubicalTypeTheory]
---

## Usage

<code>[IsTypeEquivalence]()[*f*]</code> is the type of proofs that *f* is an equivalence. The environment determines whether a proof gives inverses or contractible fibers.

## Details & Options

- The original spelling [IsEquivalence]() remains the stored key. Both spellings refer to the same declaration.
- In <code>[TypeTheoryEnvironment]()["HomotopyTypeTheory"]</code>, [IsTypeEquivalence]() is an inductive type with the one constructor `"equivalenceProof"`; <code>*e*["leftInverse"]</code>, <code>*e*["retraction"]</code>, <code>*e*["rightInverse"]</code> and <code>*e*["section"]</code> are the left inverse, its path, the right inverse and its path, also <code>*e*[[1]]</code> to <code>*e*[[4]]</code> by their indices.
- This bi-invertible definition is the one under which being an equivalence is a proposition, as univalence requires.
- The types of *f* are implicit: for *f* from `Type u` to `Type v`, <code>[IsTypeEquivalence]()[*f*]</code> is in `Type (max u v)`.
- The axiom `"univalence"` is a statement of this type: that the map `"equalityToEquivalence"` from paths between types to equivalences is an equivalence.
- In <code>[TypeTheoryEnvironment]()["Cubical"]</code>, [IsTypeEquivalence]() is a definition instead: every fiber of the function is contractible, <code>[ForAll]()[{[Typed]()[*y*, *B*]}, "isContractible"["fiber"[*f*, *y*]]]</code>, the type the kernel writes for Glue types.
- The prelude has no [IsTypeEquivalence](); terms that use it name one of the two environments.

## Basic Examples

The type of [IsTypeEquivalence](), in the HoTT environment:

```wl
TypeTheoryType[IsTypeEquivalence, "HomotopyTypeTheory"]
```

<!-- => ∀_{A ∶ Type u} ∀_{B ∶ Type v} (A → B) → Type (max u v) -->

---

A proof that negation is an equivalence, with negation as its inverse on both sides and paths by cases:

```wl
TypeTheoryType[Typed["equivalenceProof"[
    "not",
    b |-> InductiveRecursor[Booleans][t |-> "not"["not"[t]] == t, "equalityReflexivity"["false"], "equalityReflexivity"["true"], b],
    "not",
    b |-> InductiveRecursor[Booleans][t |-> "not"["not"[t]] == t, "equalityReflexivity"["false"], "equalityReflexivity"["true"], b]
], IsTypeEquivalence["not"]], "HomotopyTypeTheory"]
```

<!-- => IsTypeEquivalence[not] -->

---

The univalence axiom in the HoTT environment states that the map from paths between types to equivalences is itself an equivalence.

```wl
TypeTheoryEnvironment["HomotopyTypeTheory"]["univalence"]
```

<!-- => axiom univalence : ∀_A∶Type u ∀_B∶Type u IsTypeEquivalence[(p∶A == B) ↦ equalityToEquivalence[p]] -->

## Scope

Being an equivalence is a type, in the universe of the function's types, for negation that of the Booleans:

```wl
TypeTheoryType[IsTypeEquivalence["not"], "HomotopyTypeTheory"]
```

<!-- => Type -->

---

The third field of a proof is a right inverse. That of univalence takes an equivalence to a path:

```wl
TypeTheoryType["univalence"[Booleans, Booleans][[3]], "HomotopyTypeTheory"]
```

<!-- => TypeEquivalence[𝔹, 𝔹] → 𝔹 == 𝔹 -->

---

The second field of an equivalence is the proof that its function is one:

```wl
TypeTheoryType["negationEquivalence"[[2]], "HomotopyTypeTheory"]
```

<!-- => IsTypeEquivalence[negationEquivalence〚"function"〛] -->

---

In the cubical environment, it unfolds to the contractibility of every fiber, here of negation:

```wl
WeakHeadNormalForm[TypeTheoryTerm[IsTypeEquivalence["not"], "Cubical"]]
```

<!-- => ∀_y∶𝔹 isContractible[fiber[not, y]] -->

---

The cubical proof for negation gives, over `"true"`, the center of its fiber, whose element is `"not"["true"]`:

```wl
WeakHeadNormalForm[TypeTheoryTerm["negationEquivalence"[[2]]["true"][[1]], "Cubical"]]
```

<!-- => 〈!true, negationInvolution[true]〉 ∶ fiber[negationEquivalence〚"first"〛, true] -->

## Properties and Relations

In the HoTT environment, [IsTypeEquivalence]() is an inductive type with `"equivalenceProof"` as its constructor:

```wl
TypeTheoryEnvironment["HomotopyTypeTheory"][IsTypeEquivalence]
```

<!-- => inductive IsTypeEquivalence : ∀_{A ∶ Type u} ∀_{B ∶ Type v} (A → B) → Type (max u v) | equivalenceProof : ∀_{A ∶ Type u} ∀_{B ∶ Type v} ∀_{f ∶ A → B} ∀_leftInverse∶B → A (∀_x∶A leftInverse[f[x]] == x) → ∀_rightInverse∶B → A (∀_y∶B f[rightInverse[y]] == y) → IsTypeEquivalence[f] -->

---

Its recursor takes a function of the four fields:

```wl
TypeTheoryType[InductiveRecursor[IsTypeEquivalence], "HomotopyTypeTheory"]
```

<!-- => ∀_{A ∶ Type u} ∀_{B ∶ Type v} ∀_{f ∶ A → B} ∀_m∶IsTypeEquivalence[f] → Type w (∀_leftInverse∶B → A ∀_retraction∶∀_x∶A leftInverse[f[x]] == x ∀_rightInverse∶B → A ∀_section∶∀_y∶B f[rightInverse[y]] == y m[equivalenceProof[leftInverse, retraction, rightInverse, section]]) → ∀_t∶IsTypeEquivalence[f] m[t] -->

---

In the cubical environment, it is a definition:

```wl
TypeTheoryEnvironment["Cubical"][IsTypeEquivalence]
```

<!-- => definition IsTypeEquivalence : ∀_{A ∶ Type u} ∀_{B ∶ Type u} (A → B) → Type u := {A ∶ Type u} {B ∶ Type u} (f ∶ A → B) ↦ ∀_y∶B isContractible[fiber[f, y]] -->

## Possible Issues

[IsTypeEquivalence]() takes a function, not a type:

```wl
TypeTheoryType[IsTypeEquivalence[Booleans], "HomotopyTypeTheory"]
```

<!-- => Failure["TypeMismatch", ...] -->

---

The prelude has no equivalences:

```wl
TypeTheoryType[IsTypeEquivalence["not"]]
```

<!-- => Failure["TypeMismatch", ...] -->
