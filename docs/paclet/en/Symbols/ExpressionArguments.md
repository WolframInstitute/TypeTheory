---
Template: Symbol
Name: ExpressionArguments
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/ExpressionArguments
Keywords: [Wolfram Language, expressions, arguments, sequence, Head, Construct, Apply, Length, Reverse, Map, pattern matching, Match, prelude]
SeeAlso: [Expressions, Atoms, MatchPart, MatchBind, NormalForm]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheWolframLanguage, PatternsAndRewriting]
---

## Usage

<code>[ExpressionArguments]()[*e*]</code> is the sequence of the arguments of the expression *e*, the empty sequence for an atom.

## Details & Options

- The original spelling [Arguments]() remains the stored key. Both spellings refer to the same declaration.
- [ExpressionArguments]() is a definition of the prelude, by the recursor of [Expressions](), which the kernel computes. Its type is `Expressions -> Expressions...`.
- A sequence is spliced where it stands among the arguments of a function or the elements of a list, so <code>[Construct]()[[Head]()[*e*], [ExpressionArguments]()[*e*]]</code> is *e* for an expression that is not an atom, and <code>{[ExpressionArguments]()[*e*]}</code> is the list of the arguments, as `List @@ e` is in the Wolfram Language. <code>[Length]()[{[ExpressionArguments]()[*e*]}]</code> is the number of the arguments, and `Sequence @@ l` makes a list `l` a sequence again.
- [Head](), of the type `Expressions -> Expressions`, gives the head of an expression: the head it was built with, or for an atom [Symbol](), [Integer](), [String]() or the head of another atom.
- The arguments of a curried application `f[1][2]` are those of the last application, `[2]`, and its head is `f[1]`.

## Basic Examples

The arguments of an expression are a sequence of expressions:

```wl
TypeTheoryType[ExpressionArguments]
```

<!-- => Expressions → Expressions... -->

---

The arguments of a quoted sum:

```wl
NormalForm[TypeTheoryTerm[ExpressionArguments[a + b + c]]]
```

<!-- => [a, b, c] -->

---

In a list, the sequence is the list of the arguments, as `List @@ e`:

```wl
TypeTheoryType[{ExpressionArguments[a + b + c]}]
```

<!-- => {Expressions} -->

## Scope

The number of the arguments, as `Length[e]`, is a natural number:

```wl
TypeTheoryType[Length[{ExpressionArguments[a + b + c]}]]
```

<!-- => ℕ -->

It is 3, by computation:

```wl
TypeTheoryProof[Length[{ExpressionArguments[a + b + c]}] == 3, {"Reflexivity"}]
```

<!-- => Proof complete -->

---

A function that reverses the arguments of an expression, as `Reverse[e]` does, by [Construct]() of the head and the reversed list as a sequence:

```wl
TypeTheoryType[e |-> Construct[Head[e], Sequence @@ Reverse[{ExpressionArguments[e]}]]]
```

<!-- => Expressions → Expressions -->

It takes `f[1, 2, 3]` to `f[3, 2, 1]`, by computation:

```wl
TypeTheoryProof[(e |-> Construct[Head[e], Sequence @@ Reverse[{ExpressionArguments[e]}]])[f[1, 2, 3]] == f[3, 2, 1], {"Reflexivity"}]
```

<!-- => Proof complete -->

---

A function of the arguments of an expression maps over their list, here the head of each, as `Head /@ List @@ e`:

```wl
TypeTheoryType[Map[e |-> Head[e], {ExpressionArguments[f[x, 1, "s"]]}]]
```

<!-- => {Expressions} -->

---

The arguments of `f[1][2]` are those of the last application, so it has one argument, by computation:

```wl
TypeTheoryProof[Length[{ExpressionArguments[f[1][2]]}] == 1, {"Reflexivity"}]
```

<!-- => Proof complete -->

## Properties and Relations

[ExpressionArguments]() is a definition by the recursor of [Expressions](), whose second motive, here [Booleans](), is that of the sequences of arguments:

```wl
TypeTheoryEnvironment["Prelude"][ExpressionArguments]
```

<!-- => definition ExpressionArguments : Expressions → Expressions... := (e ∶ Expressions) ↦ (Expressions_rec)[(x ∶ Expressions) ↦ Expressions..., (xs ∶ Expressions...) ↦ 𝔹, (a ∶ Atoms) ↦ [], (h ∶ Expressions) (arguments ∶ Expressions...) (hr ∶ Expressions...) (ar ∶ 𝔹) ↦ arguments, true, (x ∶ Expressions) (rest ∶ Expressions...) (xr ∶ Expressions...) (rr ∶ 𝔹) ↦ rr, e] -->

---

The arguments of [Construct]() of a head and a sequence are that sequence, for every head and every sequence:

```wl
TypeTheoryProof[ForAll[{Typed[h, Expressions], Typed[s, Expressions...]}, ExpressionArguments[Construct[h, s]] == s], {"Introduce"[h, s], "Reflexivity"}]
```

<!-- => Proof complete -->

---

An expression that is not an atom is [Construct]() of its head and its arguments, for every head and every sequence:

```wl
TypeTheoryProof[ForAll[{Typed[h, Expressions], Typed[s, Expressions...]}, Construct[Head[Construct[h, s]], ExpressionArguments[Construct[h, s]]] == Construct[h, s]], {"Introduce"[h, s], "Reflexivity"}]
```

<!-- => Proof complete -->

---

[TypeTheoryFormalize]() with `"Meaning" -> "Rules"` gives the rules of a symbol, its [DownValues](), as a definition that rewrites expressions, and [Last]() takes it from the list of declarations. The rules count the arguments of an expression with [ExpressionArguments]():

```wl
area[w_, h_] := w h;
Last[TypeTheoryFormalize[area, "Meaning" -> "Rules"]]
```

<!-- => definition DownValues[area] : Expressions → OptionType[Expressions] := (expression ∶ Expressions) ↦ MatchFirst[MatchPart[expression, 1, (w ∶ Expressions) ↦ MatchPart[expression, 2, (h ∶ Expressions) ↦ MatchValue[w h]]] /; ¬AtomQ[expression] ∧ DecideProposition[Length[{ExpressionArguments[expression]}] == 2]] -->

---

[ExpressionArguments]() is a definition, which rests on no axiom:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[ExpressionArguments[f[1]]]]
```

<!-- => <||> -->

## Possible Issues

The arguments are a sequence, not a list, so a function of lists does not take them:

```wl
TypeTheoryType[Length[ExpressionArguments[f[1, 2]]]]
```

<!-- => Failure["TypeMismatch", ...] -->

In a list it does:

```wl
TypeTheoryType[Length[{ExpressionArguments[f[1, 2]]}]]
```

<!-- => ℕ -->

---

An atom is not [Construct]() of its head and its arguments, as in the Wolfram Language:

```wl
NormalForm[TypeTheoryTerm[Construct[Head[3], ExpressionArguments[3]]]]
```

<!-- => Integer[] -->

---

`1 + 2` computes to the atom 3 where an expression is expected, which has no arguments; [Unevaluated]() keeps the sum:

```wl
NormalForm[TypeTheoryTerm[ExpressionArguments[1 + 2]]]
```

<!-- => [] ∶ Expressions... -->
