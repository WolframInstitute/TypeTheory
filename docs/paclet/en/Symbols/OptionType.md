---
Template: Symbol
Name: OptionType
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/OptionType
Keywords: [option, optional value, maybe, partial function, lookup, default value, prelude, inductive type]
SeeAlso: [DisjointUnionType, CartesianProductType, List, InductiveRecursor, NormalForm]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude]
---

## Usage

<code>[OptionType]()[*α*]</code> is the type of optional values of *α*: none, or some element of *α*.

## Details & Options

- The original spelling [Option]() remains the stored key. Both spellings refer to the same declaration.
- [OptionType]() is an inductive type of the prelude, with the constructors `"none"` and `"some"`.
- Both constructors take *α* implicitly. `"some"[x]` finds it from `x`; `"none"` has nothing to find it from, so it needs the type it is expected to have, as <code>[Typed]()["none", [OptionType]()[[Naturals]()]]</code> gives.
- An [OptionType]()-valued function is a partial function: it gives `"none"` where it has no answer, as a lookup that finds no key, or a subtraction that would go below 0.
- Its recursor, <code>[InductiveRecursor]()[[OptionType]()]</code>, takes the result for `"none"` and a function of the value for `"some"`: a default value, or a map over the value.
- `"some"` is injective and never `"none"`, as the recursor proves. `"Decide"` does not decide equations of options, since the prelude has no instance of [Decidable]() for them.
- For *α* in `Type u`, <code>[OptionType]()[*α*]</code> is in `Type u` too.

## Basic Examples

The type of [OptionType]():

```wl
TypeTheoryType[OptionType]
```

<!-- => Type u → Type u -->

---

Some natural number:

```wl
TypeTheoryType["some"[3]]
```

<!-- => OptionType[ℕ] -->

---

No natural number, which needs its type:

```wl
TypeTheoryType[Typed["none", OptionType[Naturals]]]
```

<!-- => OptionType[ℕ] -->

## Scope

Options nest; [Typed]() gives the type of the inner `"none"`:

```wl
TypeTheoryType[Typed["some"["none"], OptionType[OptionType[Naturals]]]]
```

<!-- => OptionType[OptionType[ℕ]] -->

---

A value with a default, by the recursor: the default for `"none"`, the value itself for `"some"`:

```wl
withDefault = TypeTheoryTerm[{d, o} |-> InductiveRecursor[OptionType][Naturals &, d, x |-> x, o]]
```

<!-- => d o ↦ (Option_rec)[ℕ &, d, x ↦ x, o] -->

The default 0 for no value:

```wl
WeakHeadNormalForm[TypeTheoryTerm[withDefault[0, "none"]]]
```

<!-- => 0 -->

The value 7 for some 7:

```wl
WeakHeadNormalForm[TypeTheoryTerm[withDefault[0, "some"[7]]]]
```

<!-- => 7 -->

---

A function applied to the value, if there is one, here adding 1 to 4:

```wl
NormalForm[TypeTheoryTerm[InductiveRecursor[OptionType][OptionType[Naturals] &, "none", x |-> "some"[x + 1], "some"[4]]]]
```

<!-- => some[5] -->

---

Options of types are in `Type 1`:

```wl
TypeTheoryType[OptionType[TypeUniverse[1]]]
```

<!-- => Type 1 -->

## Applications

The first element of a list, if it has one, defined with the recursor of [List]() and added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[FirstOfList, l |-> InductiveRecursor[List][OptionType[Naturals] &, "none", {x, rest, r} |-> "some"[x], l]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The list of 5 and 7 has the first element 5:

```wl
WeakHeadNormalForm[TypeTheoryTerm[FirstOfList[{5, 7}]]]
```

<!-- => some[5] -->

The empty list has none:

```wl
WeakHeadNormalForm[TypeTheoryTerm[FirstOfList[{}]]]
```

<!-- => none ∶ OptionType[ℕ] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Subtraction that gives none instead of stopping at 0, by cases on the Boolean that decides $n \le m$, added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[CheckedSubtract, {m, n} |-> InductiveRecursor[Booleans][OptionType[Naturals] &, "none", "some"[m - n], DecideProposition[n <= m]]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

7 less 3:

```wl
NormalForm[TypeTheoryTerm[CheckedSubtract[7, 3]]]
```

<!-- => some[4] -->

3 less 7 has no answer:

```wl
NormalForm[TypeTheoryTerm[CheckedSubtract[3, 7]]]
```

<!-- => none ∶ OptionType[ℕ] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The value of a key in a list of pairs, if the key is there, added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[LookupNumber, {key, l} |-> InductiveRecursor[List][
    OptionType[Naturals] &,
    "none",
    {Typed[x, CartesianProductType[Naturals, Naturals]], rest, r} |-> InductiveRecursor[Booleans][OptionType[Naturals] &, r, "some"[x[[2]]], DecideProposition[x[[1]] == key]],
    l
]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The key 2 has the value 20:

```wl
NormalForm[TypeTheoryTerm[LookupNumber[2, {"pair"[1, 10], "pair"[2, 20]}]]]
```

<!-- => some[20] -->

The key 3 is not there:

```wl
NormalForm[TypeTheoryTerm[LookupNumber[3, {"pair"[1, 10], "pair"[2, 20]}]]]
```

<!-- => none ∶ OptionType[ℕ] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Properties and Relations

Every option is `"none"` or a value: `"Cases"` gives a goal for each constructor:

```wl
TypeTheoryProof[ForAll[{Typed[o, OptionType[Naturals]]}, o == "none" || Exists[{x}, o == "some"[x]]], {
    "Introduce"[o],
    "Cases"[o],
    "Exact"["orIntroductionLeft"["equalityReflexivity"["none"]]],
    "Introduce"[x],
    "Exact"["orIntroductionRight"["existsIntroduction"[x, "equalityReflexivity"["some"[x]]]]]
}]
```

<!-- => Proof complete -->

---

`"some"` is injective: equal options have equal values, by congruence with the value and a default:

```wl
TypeTheoryProof[ForAll[{Typed[x, Naturals], Typed[y, Naturals], Typed[h, "some"[x] == "some"[y]]}, x == y], {
    "Introduce"[x, y, h],
    "Exact"["equalityCongruence"[o |-> InductiveRecursor[OptionType][Naturals &, 0, # &, o], h]]
}]
```

<!-- => Proof complete -->

---

`"none"` is no value: the recursor of [Equal]() carries a proof of [True]() along the equation to the proposition that is [True]() at `"none"` and [False]() at a value:

```wl
TypeTheoryProof[ForAll[{x}, !(Typed["none", OptionType[Naturals]] == "some"[x])], {
    "Introduce"[x, h],
    "Exact"[InductiveRecursor[Equal][
        {y, Typed[t, "none" == y]} |-> InductiveRecursor[OptionType][TypeUniverse[0] &, True, False &, y],
        "trueIntroduction",
        h
    ]]
}]
```

<!-- => Proof complete -->

## Possible Issues

[OptionType]() takes a type, and a proposition such as [True]() is not in `Type u`:

```wl
TypeTheoryType[OptionType[True]]
```

<!-- => Failure["TypeMismatch", ...] -->

---

Two `"none"` alone do not say what they are options of:

```wl
TypeTheoryType["none" == "none"]
```

<!-- => Failure["UnsolvedImplicitArgument", ...] -->

---

Subtraction that gives none instead of stopping at 0:

```wl
checked = TypeTheoryEnvironment[{TypeTheoryDefinition[CheckedSubtract, {m, n} |-> InductiveRecursor[Booleans][OptionType[Naturals] &, "none", "some"[m - n], DecideProposition[n <= m]]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

[WeakHeadNormalForm]() computes as far as the constructor; the value inside is the difference of two literals, which the reduction computes as it builds it:

```wl
WeakHeadNormalForm[TypeTheoryTerm[CheckedSubtract[7, 3], checked]]
```

<!-- => some[4] -->

---

`"Decide"` does not decide an equation of options, which the prelude has no decision for; the recursor of [Equal]() proves it, as above:

```wl
TypeTheoryProof[!("none" == "some"[3]), {"Decide"}]
```

<!-- => Failure["NotDecidable", ...] -->
