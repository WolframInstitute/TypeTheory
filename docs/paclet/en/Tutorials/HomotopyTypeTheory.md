---
Template: TechNote
Name: HomotopyTypeTheory
Title: 16. Homotopy Type Theory
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/HomotopyTypeTheory
Keywords: [HoTT, homotopy type theory, univalence, paths, equivalence, circle, higher inductive type, rewrite rules, Martin-Löf, rules]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, Foundations, ThePrelude]
---

<code>[TypeTheoryEnvironment]()["HomotopyTypeTheory"]</code> is homotopy type theory as the HoTT book presents it: an equality is a path, equivalent types are equal by univalence, and the circle is a higher inductive type. It follows other rules than the prelude, given by [TypeTheoryRules](). This tutorial says why, and then goes through the environment.

## The Rules

[SetTypeTheoryEnvironment]() makes the HoTT environment the default, so the terms and declarations below need not name it:

```wl
SetTypeTheoryEnvironment["HomotopyTypeTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 41 constants -->

It follows Martin-Löf type theory, with rewrite rules allowed:

```wl
Information[$TypeTheoryEnvironment, "Rules"]["Name"]
```

<!-- => "MartinLofTypeTheory" -->

Those rules have no Prop:

```wl
Information[$TypeTheoryEnvironment, "Rules"]["Prop"]
```

<!-- => False -->

The prelude's rules have a universe of propositions in which any two proofs of a proposition are equal, and a proposition with one proof, such as an equality, eliminates into any type. Univalence contradicts that. A path maps into an equality in Prop, so carrying an element along a path agrees with carrying it along a proof of that equality, which leaves it where it is; univalence makes carrying along the path of an equivalence apply that equivalence, which may move it. So the HoTT rules refuse an equality in Prop:

```wl
TypeTheoryEnvironment[{TypeTheoryInductiveType[
    StrictEqual,
    ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[x, A], Typed[y, A]}, TypeUniverse[0]],
    {StrictEqualReflexivity -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[x, A]}, StrictEqual[x, x]]}
]}]
```

<!-- => Failure["NoProp", ...] -->

Without Prop, every universe is `Type u`, written <code>[TypeUniverse]()[u + 1]</code>, and a theorem may state any type.

## Propositions as Types

[True](), [False]() and [Not]() are types here: [True]() has the one element `"trueIntroduction"`, [False]() has none, and <code>[Not]()[*a*]</code> is a function into [False](). From [False](), anything follows:

```wl
TypeTheoryType["falseElimination"]
```

<!-- => ∀_{a ∶ Type u} False → a -->

As in the prelude, [True](), [False]() and [Not]() also stand for the Booleans where a Boolean is expected.

## Paths

[Equal]() is the type of paths: $x = y$ has an element for each path from $x$ to $y$, and lives in a universe of types:

```wl
TypeTheoryType[Equal]
```

<!-- => ∀_{A ∶ Type u} A → A → Type u -->

Its recursor is path induction: to prove something of every path from $x$, it is enough to prove it of reflexivity.

```wl
TypeTheoryType[InductiveRecursor[Equal]]
```

<!-- => ∀_{A ∶ Type u} ∀_{x ∶ A} ∀_m∶∀_y∶A x == y → Type v m[x, equalityReflexivity[x]] → ∀_{y ∶ A} ∀_t∶x == y m[y, t] -->

The inverse, concatenation and congruence of paths, `"equalitySymmetry"`, `"equalityTransitivity"` and `"equalityCongruence"`, are definitions by path induction, and so are [HomotopyTransport]() and `"dependentCongruence"`. They compute on reflexivity: carrying an element along reflexivity leaves it as it is.

```wl
WeakHeadNormalForm[TypeTheoryTerm[HomotopyTransport[Typed[b, Booleans] |-> Booleans, "equalityReflexivity"[True], False]]]
```

<!-- => false -->

## Equivalences and Univalence

An equivalence is a function with a left inverse and a right inverse, each with its path: [IsTypeEquivalence]() and [TypeEquivalence](). Negation is one, from the Booleans to themselves:

```wl
TypeTheoryType["negationEquivalence"]
```

<!-- => TypeEquivalence[𝔹, 𝔹] -->

The constructor `"equivalenceProof"` takes both inverses and the two paths. For the identity on the Booleans both paths are reflexivity.

```wl
TypeTheoryType["equivalenceProof"[
    Typed[b, Booleans] |-> b, b |-> "equalityReflexivity"[b],
    b |-> b, b |-> "equalityReflexivity"[b]
]]
```

<!-- => IsTypeEquivalence[(b ∶ 𝔹) ↦ b] -->

A path between types gives an equivalence, `"equalityToEquivalence"`, with the identity for reflexivity. `"univalence"` is the axiom that this map is itself an equivalence:

```wl
$TypeTheoryEnvironment["univalence"]
```

<!-- => axiom univalence : ∀_A∶Type u ∀_B∶Type u IsTypeEquivalence[(p∶A == B) ↦ equalityToEquivalence[p]] -->

Its right inverse, `"equivalenceToEquality"`, gives a path for each equivalence, and `"univalenceComputation"` says that carrying along that path is the equivalence:

```wl
$TypeTheoryEnvironment["univalenceComputation"]
```

<!-- => theorem univalenceComputation : ∀_{A ∶ Type u} ∀_{B ∶ Type u} ∀_e∶TypeEquivalence[A, B] equalityToEquivalence[equivalenceToEquality[e]] == e -->

## The Universe Is Not a Set

Unfold `"isSet"` for the Booleans. It asks for a path between any two paths with the same endpoints.

```wl
WeakHeadNormalForm[TypeTheoryTerm["isSet"[Booleans]]]
```

<!-- => ∀_x∶𝔹 ∀_y∶𝔹 ∀_p∶x == y ∀_q∶x == y p == q -->

A type is a set when any two paths between the same elements are equal, `"isSet"`. Under the prelude's rules every type is one. Here the universe is not:

```wl
$TypeTheoryEnvironment["universeNotSet"]
```

<!-- => theorem universeNotSet : ¬isSet[Type] -->

The proof is the HoTT book's. If any two paths between types were equal, the path that negation gives through univalence would be reflexivity, so carrying `true` along it would give `true`. By `"univalenceComputation"` it gives what negation does, `false`, and a path from `false` to `true` carries the element of [True]() to an element of [False]().

## The Circle

The circle is a higher inductive type: a point `"circleBase"`, a path `"circleLoop"` from it to itself, and an induction principle, `"circleInduction"`. All three are axioms. The HoTT book makes induction compute on the point, which an axiom cannot do, so the rewrite rule `"circleInductionBase"` does it:

```wl
$TypeTheoryEnvironment["circleInductionBase"]
```

<!-- => rewrite circleInductionBase : ∀_P∶𝕊¹ → Type u ∀_b∶P[circleBase] ∀_l∶HomotopyTransport[P, circleLoop, b] == b circleInduction[P, b, l, circleBase] ⟶ b -->

So induction on the base point computes. The motive `Booleans &` is constant, so the path the loop goes to is `"transportConstant"` of the loop:

```wl
WeakHeadNormalForm[TypeTheoryTerm["circleInduction"[Booleans &, True, "transportConstant"["circleLoop", True], "circleBase"]]]
```

<!-- => true -->

On the loop, induction gives its path only up to a path, by the axiom `"circleInductionLoop"`. Its two sides are paths between `"circleInduction"[P, b, l, "circleBase"]` and `b`, so the statement type-checks only because the rewrite rule computes:

```wl
$TypeTheoryEnvironment["circleInductionLoop"]
```

<!-- => axiom circleInductionLoop : ∀_P∶𝕊¹ → Type u ∀_b∶P[circleBase] ∀_l∶HomotopyTransport[P, circleLoop, b] == b (dependentCongruence[(x∶𝕊¹) ↦ circleInduction[P, b, l, x], circleLoop] ∶ HomotopyTransport[P, circleLoop, ((x∶𝕊¹) ↦ circleInduction[P, b, l, x])[circleBase]] == ((x∶𝕊¹) ↦ circleInduction[P, b, l, x])[circleBase]) == l -->

## Rules of Your Own

The rules are a value, and <code>[TypeTheoryEnvironment]()[*rules*]</code> starts an environment with no constants that follows them. These are the rules of the HoTT environment:

```wl
TypeTheoryEnvironment[TypeTheoryRules["MartinLofTypeTheory", "RewriteRules" -> True]] === TypeTheoryEnvironment[Information[$TypeTheoryEnvironment, "Rules"]]
```

<!-- => True -->

Declarations then build a theory of one's own on them, with [TypeTheoryRewriteRule]() for computation that an axiom alone does not have.

## What It Does Not Have Yet

Univalence is an axiom here, so a path it gives does not compute; in cubical type theory it does, and <code>[TypeTheoryEnvironment]()["Cubical"]</code> has it, with the rules of the tutorial *Cubical Type Theory*. Higher inductive types come one at a time, as axioms with rewrite rules, and truncations and quotients are not here yet.

## Theorems

The theorems and the axioms of the HoTT environment are constants named by strings, as `"univalence"` is. These are its theorems, each with its statement:

```wl
Information[$TypeTheoryEnvironment, "Theorems"]
```

<!-- => <|"univalenceComputation" -> ..., "universeNotSet" -> ¬isSet[Type]|> -->

[SetTypeTheoryEnvironment]() makes the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
