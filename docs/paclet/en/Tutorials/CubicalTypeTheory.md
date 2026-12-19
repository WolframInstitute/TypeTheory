---
Template: TechNote
Name: CubicalTypeTheory
Title: 17. Cubical Type Theory
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/CubicalTypeTheory
Keywords: [cubical type theory, interval, path, univalence, Glue type, transport, composition, function extensionality, homotopy type theory, CCHM]
RelatedGuides: [TypeTheory]
RelatedTutorials: [HomotopyTypeTheory, Foundations]
---

In cubical type theory a path is a function from an interval, and univalence, an axiom in homotopy type theory, is a theorem that computes. TypeTheory's cubical rules follow the theory of Cohen, Coquand, Huber and Mörtberg: an interval with the operations of a De Morgan algebra, paths over lines of types, transport and composition, and Glue types. <code>[TypeTheoryEnvironment]()["Cubical"]</code> has them with a small library, and no axiom.

## The Cubical Environment

[SetTypeTheoryEnvironment]() makes the environment, read from the file saved with the paclet the first time it is asked for, the default, so the terms below need not name it:

```wl
SetTypeTheoryEnvironment["Cubical"]
```

<!-- => TypeTheoryEnvironment summary box: 34 constants -->

Its rules are cubical, Martin-Löf type theory with the primitives, and have no Prop, whose proof irrelevance would contradict univalence:

```wl
Information[$TypeTheoryEnvironment, "Rules"]["Name"]
```

<!-- => "CubicalTypeTheory" -->

It has no axioms:

```wl
Information[$TypeTheoryEnvironment, "Axioms"]
```

<!-- => {} -->

## Paths Are Functions of the Interval

A path from $x$ to $y$ is a function of an element of the interval, `Interval`, whose values at 0 and 1 are $x$ and $y$. A constant function is a path:

```wl
TypeTheoryType[Typed[i, Interval] |-> "true"]
```

<!-- => true ≡ true -->

Its type is a path type, `Path[A, x, y]`, between its values at the endpoints. A path that is not a function computes to an endpoint of its type there:

```wl
DefinitionallyEqualQ[
    TypeTheoryTerm[{TypedImplicit[A, TypeUniverse[1]], x, y, Typed[p, Path[A, x, y]]} |-> p[0]],
    TypeTheoryTerm[{TypedImplicit[A, TypeUniverse[1]], x, y, Typed[p, Path[A, x, y]]} |-> x]
]
```

<!-- => True -->

The interval is a De Morgan algebra: [Min](), [Max]() and $1 - i$ are its meet, join and reversal, and two of its elements are equal when their normal forms are. So $\min(i, \max(i, j)) = i$:

```wl
DefinitionallyEqualQ[
    TypeTheoryTerm[{TypedImplicit[A, TypeUniverse[1]], x, Typed[p, Path[A, x, x]], Typed[i, Interval], Typed[j, Interval]} |-> p[Min[i, Max[i, j]]]],
    TypeTheoryTerm[{TypedImplicit[A, TypeUniverse[1]], x, Typed[p, Path[A, x, x]], Typed[i, Interval], Typed[j, Interval]} |-> p[i]]
]
```

<!-- => True -->

The path reversed is the function of `i` that is `p[1 - i]`, `"pathSymmetry"`:

```wl
$TypeTheoryEnvironment["pathSymmetry"]
```

<!-- => definition pathSymmetry : ∀_{A∶Type u} ∀_{x∶A} ∀_{y∶A} x≡y→y≡x := {A∶Type u} {x∶A} {y∶A} (p∶x≡y) (i∶Interval)↦p[~i] -->

Function extensionality is a term: a path between functions is a function of the interval into functions, `"pathFunctionExtensionality"`:

```wl
$TypeTheoryEnvironment["pathFunctionExtensionality"]
```

<!-- => definition pathFunctionExtensionality : ∀_{A∶Type u} ∀_{B∶Type v} ∀_{f∶A→B} ∀_{g∶A→B} (∀_x∶A f[x]≡g[x])→f≡g := {A∶Type u} {B∶Type v} {f∶A→B} {g∶A→B} (h∶∀_x∶A f[x]≡g[x]) (i∶Interval) (x∶A)↦h[x,i] -->

At 0 it is the first function, by computation. The path from `"not"["not"[b]]` to `b` for every Boolean `b`, `"negationInvolution"`, gives a path between functions whose start is the double negation:

```wl
DefinitionallyEqualQ[
    TypeTheoryTerm["pathFunctionExtensionality"[b |-> "negationInvolution"[b]][0]],
    TypeTheoryTerm[b |-> "not"["not"[b]]]
]
```

<!-- => True -->

## Transport and Composition

[CubicalTransport]() carries an element along a line of types, a function of the interval into a universe. It computes by the type: here it carries `"not"` along the constant line of functions of Booleans, and applies it:

```wl
WeakHeadNormalForm[TypeTheoryTerm[CubicalTransport[i |-> TypeSpecifier[{Booleans} -> Booleans], 0, "not"]["true"]]]
```

<!-- => false -->

Its second argument is a face where the line must be constant, and where the transport is the element itself. A path of types need not be constant where `1` holds, everywhere:

```wl
TypeTheoryType[Typed[p, Path[TypeUniverse[1], Booleans, Booleans]] |-> CubicalTransport[p, 1, "true"]]
```

<!-- => Failure["TransportNotConstant", ...] -->

Path induction transports along the path's connection, the function of `i` and `j` that is `p[Min[i, j]]`, `"pathInduction"`:

```wl
$TypeTheoryEnvironment["pathInduction"]
```

<!-- => definition pathInduction : ∀_{A∶Type u} ∀_{x∶A} ∀_P∶∀_y∶A x≡y→Type v P[x,(i∶Interval)↦x]→∀_{y∶A} ∀_p∶x≡y P[y,p] := {A∶Type u} {x∶A} (P∶∀_y∶A x≡y→Type v) (d∶P[x,(i∶Interval)↦x]) {y∶A} (p∶x≡y)↦CubicalTransport[(i∶Interval)↦P[p[i],(j∶Interval)↦p[i∧j]],0,d] -->

[CubicalComposition]() fills an open box: given its base and its sides over faces, it gives the lid. The concatenation of two paths composes along the second, `"pathTransitivity"`:

```wl
$TypeTheoryEnvironment["pathTransitivity"]
```

<!-- => definition pathTransitivity : ∀_{A∶Type u} ∀_{x∶A} ∀_{y∶A} ∀_{z∶A} x≡y→y≡z→x≡z := {A∶Type u} {x∶A} {y∶A} {z∶A} (p∶x≡y) (q∶y≡z) (i∶Interval)↦CubicalComposition[A,(j∶Interval)↦{i == 0->x,i == 1->q[j]},p[i]] -->

A composition is its side at 1 where a face holds:

```wl
WeakHeadNormalForm[TypeTheoryTerm[CubicalComposition[Booleans, j |-> {1 -> "true"}, "true"]]]
```

<!-- => true -->

## Glue Types and Univalence

The fiber of negation over true consists of a Boolean and a path from its negation to true.

```wl
WeakHeadNormalForm[TypeTheoryTerm["fiber"["not", "true"]]]
```

<!-- => Σ_x∶𝔹 !x ≡ true -->

Contractibility asks for a center and a path from the center to each point. Here is that condition for the Booleans themselves.

```wl
WeakHeadNormalForm[TypeTheoryTerm["isContractible"[Booleans]]]
```

<!-- => Σ_c∶𝔹 ∀_z∶𝔹 c ≡ z -->

An equivalence is a function whose fibers are contractible, [TypeEquivalence]():

```wl
$TypeTheoryEnvironment[TypeEquivalence]
```

<!-- => definition TypeEquivalence : Type u → Type u → Type u := (A ∶ Type u) (B ∶ Type u) ↦ Σ_f∶A → B IsTypeEquivalence[f] -->

A [GlueType]() over `B` is, where each face of its system holds, a type glued to `B` along an equivalence. Univalence, `"equivalenceToPath"`, is the line of Glue types over `B` that is `A` at 0, glued along the equivalence `e`, and `B` at 1, glued along the identity:

```wl
$TypeTheoryEnvironment["equivalenceToPath"]
```

<!-- => definition equivalenceToPath : ∀_{A∶Type u} ∀_{B∶Type u} TypeEquivalence[A,B]→A≡B := {A∶Type u} {B∶Type u} (e∶TypeEquivalence[A,B]) (i∶Interval)↦GlueType[B,{i == 0->〈A,e〉,i == 1->〈B,identityEquivalence[B]〉}] -->

Transport along it applies the equivalence. Negation is an equivalence of the Booleans, `"negationEquivalence"`, made from the isomorphism it is with itself by `"isomorphismEquivalence"`:

```wl
transported = TypeTheoryTerm[CubicalTransport["equivalenceToPath"["negationEquivalence"], 0, "true"]]
```

<!-- => CubicalTransport[equivalenceToPath[negationEquivalence], 0, true] -->

It computes to `"false"`:

```wl
WeakHeadNormalForm[transported]
```

<!-- => false -->

In the HoTT environment univalence is an axiom, so the same transport stops at it:

```wl
WeakHeadNormalForm[TypeTheoryTerm[HomotopyTransport[X |-> X, "equivalenceToEquality"["negationEquivalence"], "true"], TypeTheoryEnvironment["HomotopyTypeTheory"]]]
```

<!-- => Equal_rec[(z∶Type) (q∶𝔹 == z)↦((X∶Type)↦X)[z],true,equivalenceToEquality[negationEquivalence]] -->

## What Has No Rule Here

A transport or a composition that no rule covers does not compute, which loses canonicity and never consistency: every rule the kernel has is one of cubical type theory. Composition in a universe has no rule, so transport along a concatenation of two paths of univalence stops. Transport in a Glue type computes where its own face is 0 and no face of the Glue type holds all along the line, as on the paths of univalence. Higher inductive types, such as the circle, are not primitives, and the rules have no Prop.

## Its Constants

The constructors, the operations on paths and the equivalences of the cubical environment are constants named by strings, as `"pathSymmetry"` and `"equivalenceToPath"` are, since a path is a term, not a proof of a proposition:

```wl
Select[Keys[$TypeTheoryEnvironment], StringQ]
```

<!-- => {"dependentPair", "false", "true", "not", "pathSymmetry", "pathTransitivity", ...} -->

[SetTypeTheoryEnvironment]() makes the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
