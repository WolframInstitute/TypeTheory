---
Template: TechNote
Name: PatternsAndRewriting
Title: 9. Patterns and Rewriting
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/PatternsAndRewriting
Keywords: [patterns, rules, rewriting, Replace, ReplaceList, ReplaceAll, ReplaceRepeated, Match, sequences, Orderless, Optional, Longest, Wolfram Language]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheWolframLanguage, WolframLanguageTheorems, Elaboration, TypeTheoryIntroduction]
---

In the prelude, a pattern is a function from an expression to its matches, the [MatchResults]() of every way it matches, in the order the Wolfram Language tries them. Rules are such functions, and [Replace](), [ReplaceList](), [ReplaceAll]() and [ReplaceRepeated]() are definitions over them. An atom is data, a symbol by its name, so heads, literals and [SameQ]() compute, and the kernel rewrites as the Wolfram Language does. Every pattern translates but [KeyValuePattern](), and a condition or a pattern test is the one part that only the Wolfram Language evaluates.

## Rules and Replace

The type of [Replace]() shows that it takes an expression and a function that finds matches, and returns an expression.

```wl
TypeTheoryType[Replace]
```

<!-- => Expressions → (Expressions → MatchResults[Expressions]) → Expressions -->

[ReplaceList]() gives the list of every result instead:

```wl
TypeTheoryType[ReplaceList]
```

<!-- => Expressions → (Expressions → MatchResults[Expressions]) → {Expressions} -->

A rewrite is a term like any other, of the type of its result:

```wl
TypeTheoryType[Replace[f[1, 2], f[x_, y_] :> {y, x}]]
```

<!-- => Expressions -->

[Replace]() rewrites an expression by the first rule that matches it, and [NormalForm]() computes the result. `f` names nothing in the environment, so where an expression is expected `f[1, 2]` stands for itself, as a symbol without a value does in the Wolfram Language:

```wl
NormalForm[TypeTheoryTerm[Replace[f[1, 2], f[x_, y_] :> {y, x}]]]
```

<!-- => {2, 1} -->

An expression that no rule matches stays as it is:

```wl
NormalForm[TypeTheoryTerm[Replace[g[1, 2], f[x_, y_] :> {y, x}]]]
```

<!-- => g[1, 2] -->

The rules are a function from an expression to its matches:

```wl
TypeTheoryType[Typed[{f[x_, y_] :> {y, x}, f[x_] :> x}, Expressions -> MatchResults[Expressions]]]
```

<!-- => Expressions → MatchResults[Expressions] -->

[ReplaceList]() gives every result, in order: here every split of the arguments into two sequences, the shortest first:

```wl
NormalForm[TypeTheoryTerm[ReplaceList[f[1, 2, 3], f[x__, y__] :> {{x}, {y}}]]]
```

<!-- => {{{1}, {2, 3}}, {{1, 2}, {3}}} -->

## Patterns, Construct by Construct

Each pattern is translated to matches: a blank by a test of a head, a sequence by every split, alternatives by a [MatchSum](), an [Orderless]() head by every order. A blank with a head, and a literal:

```wl
NormalForm[TypeTheoryTerm[Replace[f[1, "a"], f[x_Integer, y_String] :> {y, x}]]]
```

<!-- => {"a", 1} -->

A name met twice matches the same expression twice:

```wl
NormalForm[TypeTheoryTerm[ReplaceList[f[1, 1, 2], f[x_, x_, y_] :> y]]]
```

<!-- => {2} -->

A sequence takes a run of arguments, each split tried, the shortest first, and [Longest]() the longest first:

```wl
{
    NormalForm[TypeTheoryTerm[ReplaceList[f[1, 2, 3], f[x__, y___] :> {{x}, {y}}]]],
    NormalForm[TypeTheoryTerm[ReplaceList[f[1, 2, 3], f[Longest[x__], y___] :> {{x}, {y}}]]]
}
```

<!-- => {{{{1}, {2, 3}}, {{1, 2}, {3}}, {{1, 2, 3}, {}}}, {{{1, 2, 3}, {}}, {{1, 2}, {3}}, {{1}, {2, 3}}}} -->

[Repeated]() takes a run whose every element matches:

```wl
NormalForm[TypeTheoryTerm[Replace[f[1, 2, a], f[x : Repeated[_Integer], y___] :> {{x}, {y}}]]]
```

<!-- => {{1}, {2, a}} -->

[Alternatives]() are tried in order, and [Except]() matches what its pattern does not:

```wl
{
    NormalForm[TypeTheoryTerm[ReplaceList[f[1, "a", b], f[___, x : (_Integer | _String), ___] :> x]]],
    NormalForm[TypeTheoryTerm[ReplaceList[f[1, "a", b], f[___, x : Except[_Integer], ___] :> x]]]
}
```

<!-- => {{1, "a"}, {"a", b}} -->

An [Optional]() argument is given or left out for its default:

```wl
{
    NormalForm[TypeTheoryTerm[Replace[f[1], f[x_, y_ : 0] :> {x, y}]]],
    NormalForm[TypeTheoryTerm[Replace[f[1, 2], f[x_, y_ : 0] :> {x, y}]]]
}
```

<!-- => {{1, 0}, {1, 2}} -->

[PatternSequence]() matches a run of arguments in turn, and [OrderlessPatternSequence]() in any order:

```wl
{
    NormalForm[TypeTheoryTerm[Replace[f[1, 2, 3], f[PatternSequence[a_, b_], c___] :> {{a, b}, {c}}]]],
    NormalForm[TypeTheoryTerm[Replace[f["a", 1], f[OrderlessPatternSequence[x_Integer, y_String]] :> {x, y}]]]
}
```

<!-- => {{{1, 2}, {3}}, {1, "a"}} -->

The arguments of an [Orderless]() head match in every order, and those of a [Flat]() head in runs wrapped in the head, as [Plus]() has both. [Plus]() is a constant of the environment, the addition of natural numbers, but an argument of [Replace]() is an expression, read as the Wolfram Language writes it, so the sum stays a sum and is not computed:

```wl
NormalForm[TypeTheoryTerm[Replace[a + b + 1, x_ + 1 :> x]]]
```

<!-- => a + b -->

[Verbatim]() matches a pattern as an expression, and [HoldPattern]() matches by the pattern inside it:

```wl
{
    NormalForm[TypeTheoryTerm[Replace[f[_], f[Verbatim[_]] :> "blank"]]],
    NormalForm[TypeTheoryTerm[Replace[f[1], f[Verbatim[_]] :> "blank"]]]
}
```

<!-- => {"blank", f[1]} -->

A condition such as `x_ /; test` or a pattern test such as `x_?test` must give `True`. Comparisons of matched integers and lengths of matched lists compute on the quoted arguments. For example, `v_List /; Length[v] >= 2` counts the arguments of the quoted list. A condition that requires the evaluator compares [ExpressionEvaluate]() of the whole condition with `True` using [SameQ](). For a sequence such as `__?NumericQ`, each member must pass. The kernel alone can reject the empty sequence.

A test can itself be a function defined by patterns. If every matching clause returns `True` and a final blank returns `False`, the test asks whether any of the earlier patterns matches. A test with a prior exception, a missing default, a negated chain of inequalities or a call that requires evaluation can still depend on [ExpressionEvaluate]().

```wl
NormalForm[TypeTheoryTerm[Replace[f[], f[__?NumericQ] :> 1]]]
```

<!-- => f[] -->

With an integer blank, the pattern tests [Positive](), [NonNegative](), [Negative]() and
[NonPositive]() inspect the integer atom. A sequence matches only if each integer passes.
Here zero prevents the second replacement.

```wl
{
    NormalForm[TypeTheoryTerm[Replace[f[2, 3], f[n__Integer?Positive] :> {n}]]],
    NormalForm[TypeTheoryTerm[Replace[f[2, 0], f[n__Integer?Positive] :> {n}]]]
}
```

<!-- => {{2, 3}, f[2, 0]} -->

For a rule read by [TypeTheoryFormalize]() in the `"NumberTheory"` environment, an integer blank also admits [PrimeQ](), [PrimePowerQ](), [EvenQ]() and [OddQ]() without [ExpressionEvaluate](). These tests depend only on the magnitude of the integer.

## ReplaceAll and ReplaceRepeated

[ReplaceAll]() rewrites each part by the first rule that matches it, from the whole expression down, the parts of a part rewritten no further:

```wl
NormalForm[TypeTheoryTerm[ReplaceAll[f[a, g[a]], a -> b]]]
```

<!-- => f[b, g[b]] -->

[ReplaceRepeated]() rewrites again until the expression no longer changes, at most 65536 times, the default of [MaxIterations](), so it is a total function:

```wl
NormalForm[TypeTheoryTerm[ReplaceRepeated[f[f[f[x]]], f[y_] :> y]]]
```

<!-- => x -->

The right side of a rule is quoted: the rules rewrite, and arithmetic in a right side stays as it is written, for the Wolfram Language to evaluate:

```wl
NormalForm[TypeTheoryTerm[ReplaceAll[d[x^3], d[x^n_] :> n x^(n - 1)]]]
```

<!-- => 3 x^(3 - 1) -->

## Expressions Where Expressions Are Expected

Where an expression is expected, a term is evaluated as the Wolfram Language evaluates one: a symbol that names nothing stands for itself, and a constant computes. `1 + 2` is the addition of natural numbers, 3, which the rule matches; [Unevaluated]() keeps it from computing, as it does in the Wolfram Language:

```wl
{
    NormalForm[TypeTheoryTerm[Replace[1 + 2, 3 -> "three"]]],
    NormalForm[TypeTheoryTerm[Replace[Unevaluated[1 + 2], 3 -> "three"]]]
}
```

<!-- => {"three", 1 + 2} -->

## The Rules of a Symbol

The rules of a function, its [DownValues](), are its own match function, read by [TypeTheoryFormalize]() with `"Meaning" -> "Rules"`: the first rule that matches, in the order the Wolfram Language tries them, [MatchFirst]() of the [MatchSum]() of the rules. [SetTypeTheoryEnvironment]() adds the definition to the default:

```wl
swapped[x_, y_] := {y, x};
swapped[x_, y__] := {{y}, x};
SetTypeTheoryEnvironment[TypeTheoryFormalize[swapped, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The reading quotes each symbol by its full name. In a long rule it can bind one copy of a repeated name, then use that binding wherever the name occurs. Applying the function gives the same quoted expressions.

The definition, as the environment holds it:

```wl
$TypeTheoryEnvironment["DownValues[swapped]"]
```

<!-- => definition DownValues[swapped] : Expressions → OptionType[Expressions] := (expression ∶ Expressions) ↦ MatchFirst[MatchSum[...]] -->

The kernel checks the head as well as the arguments. The last expression has the right number of arguments for the first rule but a different head.

```wl
{
    NormalForm[TypeTheoryTerm["DownValues[swapped]"[swapped[1, 2]]]],
    NormalForm[TypeTheoryTerm["DownValues[swapped]"[swapped[1, 2, 3]]]],
    NormalForm[TypeTheoryTerm["DownValues[swapped]"[swapped[1]]]],
    NormalForm[TypeTheoryTerm["DownValues[swapped]"[otherHead[1, 2]]]]
}
```

<!-- => {some[{2, 1}], some[{{2, 3}, 1}], none ∶ OptionType[Expressions], none ∶ OptionType[Expressions]} -->

[SetTypeTheoryEnvironment]() makes the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

A pattern variable bound by a triple blank supplies zero or more arguments. An [Apply]() written on the right side is itself part of the resulting expression. A single step leaves it there.

```wl
attachParts[x_, tail___] := collected[Sequence @@ x, tail];
SetTypeTheoryEnvironment[TypeTheoryFormalize[attachParts, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

The last two arguments become separate arguments of `collected`. Compare the first argument with the unevaluated application of [Sequence]() to the list. [Construct]() builds that application explicitly.

```wl
DefinitionallyEqualQ[
    TypeTheoryTerm["DownValues[attachParts]"[Unevaluated[attachParts[{1, 2}, 3, 4]]]],
    TypeTheoryTerm["some"[Construct[Unevaluated[collected],
        Construct[Unevaluated[Apply], Unevaluated[Sequence], Unevaluated[{1, 2}]],
        Unevaluated[3], Unevaluated[4]]]]
]
```

<!-- => True -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

Rules for a call whose head is itself a call are [SubValues](). If the symbol has no [DownValues](), `"Meaning" -> "Rules"` reads these rules. In `shape[points]["Vertices"]`, the head `shape[points]` supplies the points and the outer call selects the property.

```wl
shape[points_List]["Vertices"] := points;
SetTypeTheoryEnvironment[TypeTheoryFormalize[shape, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

Apply the rule to a quoted property request.

```wl
NormalForm[TypeTheoryTerm["SubValues[shape]"[Unevaluated[shape[{a, b}]["Vertices"]]]]]
```

<!-- => some[{a, b}] -->

A rule attached to an argument can match a call with another head. For example, [UpValues]() stores the rule for the label `unitTag`.

```wl
unitTag /: attach[unitTag, x_] := quantity[x];
SetTypeTheoryEnvironment[TypeTheoryFormalize[unitTag, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

Both the tag and the outer head must match.

```wl
{
    NormalForm[TypeTheoryTerm["UpValues[unitTag]"[Unevaluated[attach[unitTag, 7]]]]],
    NormalForm[TypeTheoryTerm["UpValues[unitTag]"[Unevaluated[detach[unitTag, 7]]]]]
}
```

<!-- => {some[quantity[7]], none ∶ OptionType[Expressions]} -->

A symbol with a value of its own can supply [OwnValues]() instead. For each symbol the reading uses the first nonempty table in the order [DownValues](), [SubValues](), [OwnValues](), [UpValues]().

## Possible Issues

The name `"SubValues[shape]"` is now declared. A second reading in the same environment keeps the failure that explains why the declaration was rejected.

```wl
repeated = TypeTheoryFormalize[shape, "Meaning" -> "Rules"]
```

<!-- => Failure["Unformalizable", ...] -->

```wl
repeated["Cause"]
```

<!-- => Failure["AlreadyDeclared", ...] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

An [Association]() is an atom, so [KeyValuePattern]() does not translate:

```wl
NormalForm[TypeTheoryTerm[Replace[f[1], KeyValuePattern["a" -> x_] :> x]]]
```

<!-- => Failure["ElaborationFailed", ...] -->
