---
Template: TechNote
Name: WolframLanguageTheorems
Title: 10. Wolfram Language Theorems
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/WolframLanguageTheorems
Keywords: [theorems, universal statements, Wolfram Language, expressions, Replace, SameQ, If, Booleans, associations, Lookup, Dimensions, classes, Enclose, Confirm, DownValues, proof by cases]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheWolframLanguage, PatternsAndRewriting, ThePrelude, ProgramsAndProofs]
---

An evaluation checks one input. A theorem says what a piece of Wolfram Language code does for every input: every expression, every Boolean, every key of an association. The prelude holds the Wolfram Language's expressions, Booleans, failures, associations and matches as definitions, so such statements can be written with [ForAll]() and proved, and the kernel checks each proof. Some follow by computation alone, even with unknowns in them; most need an argument, a split into cases or a lemma, which tactics build and the kernel checks again.

## What Computation Decides

A statement about every value can still be decided by computing, where the part that is unknown is never looked at. [Head]() of an application is its head, whatever the head and the arguments are:

```wl
TypeTheoryProof[ForAll[{Typed[h, Expressions], Typed[s, Expressions...]}, Head[Construct[h, s]] == h], {"Introduce"[h, s], "Reflexivity"}]
```

<!-- => Proof complete -->

A rule whose pattern is a head and plain blanks matches by the shape of the expression alone, so [Replace]() computes on any two arguments:

```wl
TypeTheoryProof[ForAll[{Typed[a, Expressions], Typed[b, Expressions]}, Replace[f[a, b], f[x_, y_] :> {y, x}] == {b, a}], {"Introduce"[a, b], "Reflexivity"}]
```

<!-- => Proof complete -->

## Splitting on a Boolean

A test on an unknown expression does not compute: whether `e` is an integer depends on `e`. [If]() takes the Boolean the test gives, as the Wolfram Language writes it, so the statement that a list of rules applies the first one that matches is the one below. [Automatic]() in place of a list of tactics tries a portfolio of them:

```wl
TypeTheoryProof[ForAll[{Typed[e, Expressions]}, Replace[e, {x_Integer :> "integer", y_ :> "other"}] == If[Head[e] === Integer, "integer", "other"]], Automatic]
```

<!-- => Failure["NoProofFound", ...] -->

No tactic of the [Automatic]() portfolio proves it, since every one of them waits for `Head[e] === Integer` to compute. The proof splits on it: [Replace]() is the first result of the matches, and a pattern's test is a [Condition]() on the Boolean, so `"Change"` writes the goal with the test showing, `"Cases"` splits on its two values, and each case computes:

```wl
order = TypeTheoryProof[ForAll[{Typed[e, Expressions]}, Replace[e, {x_Integer :> "integer", y_ :> "other"}] == If[Head[e] === Integer, "integer", "other"]], {
    "Introduce"[e],
    "Change"[InductiveRecursor[OptionType][Typed[o, OptionType[Expressions]] |-> Expressions, e, Typed[r, Expressions] |-> r,
        MatchFirst[MatchSum[Condition[MatchValue["integer"], Head[e] === Integer], MatchValue["other"]]]] == If[Head[e] === Integer, "integer", "other"]],
    "Cases"[Head[e] === Integer],
    "Reflexivity",
    "Reflexivity"
}]
```

<!-- => Proof complete -->

The proof uses no axiom: the cases of a Boolean and computation are all it needs.

```wl
TypeTheoryAxiomClosure[order]
```

<!-- => <||> -->

A Boolean where a proposition is expected, as the condition of [If](), is the proposition that it is true, which the equality of Booleans decides; the display marks it with an arrow, `If[↑(Head[e] === Integer), ...]`.

## Booleans by Cases

A statement about every Boolean is proved by its two cases. De Morgan's law for the Boolean connectives, [Not](), [And]() and [Or](), takes four:

```wl
TypeTheoryProof[ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, Not[a && b] == (!a || !b)],
    {"Introduce"[a, b], "Cases"[a], "Cases"[b], "Reflexivity", "Reflexivity", "Cases"[b], "Reflexivity", "Reflexivity"}]
```

<!-- => Proof complete -->

An [If]() whose branches are the same is its branch, whatever the condition:

```wl
TypeTheoryProof[ForAll[{Typed[c, Booleans], Typed[x, Expressions]}, If[c, x, x] == x], {"Introduce"[c, x], "Cases"[c], "Reflexivity", "Reflexivity"}]
```

<!-- => Proof complete -->

## Failures

A computation that may fail has a value of `A | Failure`, and [Enclose]() and [Confirm]() pass a failure on. `Enclose[Confirm[x]]` is `x` for every such value, a number or a [Failure](), by the cases of the sum:

```wl
TypeTheoryProof[ForAll[{Typed[x, Naturals | Failure]}, Enclose[Confirm[x]] == x], {"Introduce"[x], "Cases"[x], "Introduce"[n], "Reflexivity", "Introduce"[failure], "Reflexivity"}]
```

<!-- => Proof complete -->

## Decisions and SameQ

The prelude proves that a decision that is true proves its proposition, `"decideSoundness"`. The converse, that a proposition proved is decided true, is a theorem of a few lines: a decision is either a proof or a refutation, and a refutation of a proved proposition gives anything. [SetTypeTheoryEnvironment]() adds it to the default environment, where the proofs below use it:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryTheorem["decideCompleteness", ForAll[{TypedImplicit[p, TypeUniverse[0]], Annotation[Typed[d, Decidable[p]], "InstanceImplicit"]}, p \[Implies] DecideProposition[p] == True],
        TypeTheoryProof[ForAll[{TypedImplicit[p, TypeUniverse[0]], Annotation[Typed[d, Decidable[p]], "InstanceImplicit"]}, p \[Implies] DecideProposition[p] == True],
            {"Introduce"[p, d, proof], "Cases"[d], "Introduce"[refuted], "Apply"["falseElimination"], "Exact"[refuted[proof]], "Introduce"[proved], "Reflexivity"}]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

[SameQ]() compares two natural numbers by deciding their equality, so every natural number is the same as itself, by the theorem applied to the reflexivity of equality:

```wl
TypeTheoryProof[ForAll[{Typed[n, Naturals]}, SameQ[n, n] == True], {"Introduce"[n], "Exact"["decideCompleteness"["equalityReflexivity"[n]]]}]
```

<!-- => Proof complete -->

And two natural numbers that are [SameQ]() are equal, by `"decideSoundness"`:

```wl
TypeTheoryProof[ForAll[{Typed[n, Naturals], Typed[m, Naturals]}, SameQ[n, m] == True \[Implies] n == m], {"Introduce"[n, m, same], "Exact"["decideSoundness"[same]]}]
```

<!-- => Proof complete -->

## Associations

An association compares keys by [SameQ]() of the expressions they are, so a key that is a variable is found only once its comparison with itself is known. With that fact as a hypothesis, `"RewriteRepeated"` unfolds [Lookup]() and the insertion, and the lookup of the key gives its value:

```wl
TypeTheoryProof[ForAll[{Typed[k, Naturals], Typed[v, Strings]}, Lookup[<|k -> v|>, k] == "left"[v]], {
    "Introduce"[k, v],
    "Have"[same, SameQ["quote"[k], "quote"[k]] == True],
    "Exact"["decideCompleteness"["equalityReflexivity"[k]]],
    "RewriteRepeated"["associationLookup", "associationInsert", same]
}]
```

<!-- => Proof complete -->

## The Rules of a Symbol

[TypeTheoryFormalize]() with `"Meaning" -> "Rules"` reads the rules of a function, its [DownValues](), as a definition: the first rule that matches, as the Wolfram Language tries them, or none. [SetTypeTheoryEnvironment]() adds the definition to the default:

```wl
paired[x_, y_] := {y, x};
paired[x_] := {x};
SetTypeTheoryEnvironment[TypeTheoryFormalize[paired, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

Which rule applies is then a theorem about every call of that shape. Two arguments take the first rule:

```wl
TypeTheoryProof[ForAll[{Typed[a, Expressions], Typed[b, Expressions]}, "DownValues[paired]"[paired[a, b]] == "some"[{b, a}]], {"Introduce"[a, b], "Reflexivity"}]
```

<!-- => Proof complete -->

and three arguments match no rule, so `paired[a, b, c]` stays as it is:

```wl
TypeTheoryProof[ForAll[{Typed[a, Expressions], Typed[b, Expressions], Typed[c, Expressions]}, "DownValues[paired]"[paired[a, b, c]] == Typed["none", OptionType[Expressions]]], {"Introduce"[a, b, c], "Reflexivity"}]
```

<!-- => Proof complete -->

## Dimensions of Every Expression

The Wolfram Language's [Dimensions]() takes every expression, and so does the prelude's. It is the method of a class, `"Dimensional"[T]`: a type has dimensions by an instance, and [Dimensions]() finds the instance from the type of its argument, as a [Lookup]() finds how to compare keys:

```wl
TypeTheoryType[Dimensions]
```

<!-- => ∀_{T ∶ Type u} ∀_[d ∶ Dimensional[T]] T → {ℕ} -->

The prelude's instances are the expressions, the lists of values that have dimensions, the associations, and the natural numbers, strings and Booleans, which have none; the machine library adds its packed arrays. On an expression, a level counts while every subexpression at it has the head of the whole and the same length. So an expression whose arguments have another head has one dimension, as in the Wolfram Language, where `Dimensions[f[g[1, 2], g[3, 4]]]` is `{2}`:

```wl
NormalForm[TypeTheoryTerm[Dimensions[Typed[f[g[1, 2], g[3, 4]], Expressions]]]]
```

<!-- => {2} -->

while the arguments of the same head give a second:

```wl
NormalForm[TypeTheoryTerm[Dimensions[Typed[f[f[1, 2], f[3, 4]], Expressions]]]]
```

<!-- => {2, 2} -->

A ragged list stops where its elements' lengths differ:

```wl
NormalForm[TypeTheoryTerm[Dimensions[Typed[{{1, 2}, {3}}, Expressions]]]]
```

<!-- => {2} -->

A list of a typed list is dimensioned through its elements' instance:

```wl
NormalForm[TypeTheoryTerm[Dimensions[Typed[{{1, 2}, {3, 4}, {5, 6}}, {{Naturals}}]]]]
```

<!-- => {3, 2} -->

These are computations on one value. For every string the dimensions are none, and for every association they are its length alone, as the Wolfram Language gives them; both follow by computation from the instances:

```wl
TypeTheoryProof[ForAll[{Typed[s, Strings]}, Dimensions[s] == {}], {"Introduce"[s], "Reflexivity"}]
```

<!-- => Proof complete -->

```wl
TypeTheoryProof[ForAll[{Typed[a, Association[Strings, Naturals]]}, Dimensions[a] == {Length[a]}], {"Introduce"[a], "Reflexivity"}]
```

<!-- => Proof complete -->

Every list has at least one dimension, its length, whatever its elements are. Once [Dimensions](), the lists' instance and [Length]() are unfolded, the length of the dimensions is one more than that of the levels the elements share, and linear arithmetic closes the goal:

```wl
TypeTheoryProof[ForAll[{Typed[l, {Expressions}]}, Length[Dimensions[l]] >= 1],
    {"Introduce"[l], "RewriteRepeated"[Dimensions, "listDimensional", Length], "LinearArithmetic"}]
```

<!-- => Proof complete -->

## Vectors and Matrices of Typed Code

[TypeTheoryFormalize]() reads a function that takes its types with it, as [FunctionCompile]() does, as the code the compiler makes of it: a vector is a `"PackedArray"[A, 1]`, a matrix made inside the function by [Partition]() is a `"PackedArray"[A, 2]`, and each operation is a result that may leave, as typed code does. Such code is read in the environment of the machine integers, which [SetTypeTheoryEnvironment]() makes the default:

```wl
SetTypeTheoryEnvironment["Machine"]
```

<!-- => TypeTheoryEnvironment summary box: 531 constants -->

One function reads an entry of the rows a vector is partitioned into, another takes the first two parts of a vector. Each is given with its type as [FunctionCompile]() writes one, `"PackedArray"::["Integer64", 1]` for a vector of machine integers, and their definitions extend the default:

```wl
entryOfRows[data_List, k_Integer, i_Integer, j_Integer] := Partition[data, k][[i, j]];
firstTwo[v_List] := Take[v, 2];
SetTypeTheoryEnvironment[Join[
    TypeTheoryFormalize[Typed[entryOfRows, {"PackedArray"::["Integer64", 1], "Integer64", "Integer64", "Integer64"} -> "Integer64"]],
    TypeTheoryFormalize[Typed[firstTwo, {"PackedArray"::["Integer64", 1]} -> "PackedArray"::["Integer64", 1]]]
]]
```

<!-- => TypeTheoryEnvironment summary box: 533 constants -->

For every vector and every pair of indices, a count below 1 makes `entryOfRows` leave with [Failure]()`["Range", <||>]`, as [Partition]() does, whatever the rest would have done. The statement tests the count by `k[["integer"]]`, the integer the machine integer `k` holds. The proof unfolds the function and rewrites its [Partition]() with the machine library's theorem about a count below 1:

```wl
TypeTheoryProof[ForAll[{Typed[a, "PackedArray"["Integer64", 1]], Typed[k, "Integer64"], Typed[i, "Integer64"], Typed[j, "Integer64"]},
    "integerLessEqualQ"[1, k[["integer"]]] == False \[Implies] entryOfRows[a, k, i, j] == Typed["right"[Failure["Range", <||>]], "Integer64" | Failure]],
    {"Introduce"[a, k, i, j, small], "RewriteRepeated"[entryOfRows, "matrixOfPartitionRange"["Integer64", a, k[["integer"]], small]]}]
```

<!-- => Proof complete -->

Whatever vector `firstTwo` is given, the vector it gives, where it gives one, has two parts: the length of `b[["list"]]`, the list of its parts, is 2:

```wl
TypeTheoryProof[ForAll[{Typed[v, "PackedArray"["Integer64", 1]], Typed[b, "PackedArray"["Integer64", 1]]},
    firstTwo[v] == Typed["left"[b], "PackedArray"["Integer64", 1] | Failure] \[Implies] "integerOfNatural"[Length[b[["list"]]]] == 2],
    {"Introduce"[v, b, given], "Exact"["arrayTakeLength"["Integer64", v, 2, b, "equalityReflexivity"[True], given]]}]
```

<!-- => Proof complete -->

The only way an entry of a matrix leaves is a part that is not there, for every matrix and every pair of indices:

```wl
TypeTheoryProof[ForAll[{Typed[m, "PackedArray"["Integer64", 2]], Typed[i, Integers], Typed[j, Integers], Typed[f, Failure]},
    "matrixPart"[m, i, j] == Typed["right"[f], "Integer64" | Failure] \[Implies] f == Failure["PartRange", <||>]],
    {"Introduce"[m, i, j, f, left], "Exact"["matrixPartLeave"["Integer64", m, i, j, f, left]]}]
```

<!-- => Proof complete -->

[Transpose]() and [Dimensions]() are not typed code, and the machine library has them as mathematics, for arrays of every rank: in [TypeTheoryEnvironment]()`["Machine"]` [Transpose]() stands for its operation, as [Length](), [Partition](), [Take]() and [Total]() do, and a packed array is one more instance of the class [Dimensions]() belongs to, its dimensions its shape. Transpose twice is the identity on every matrix, by the library's theorem, which uses no axiom of its own,

```wl
TypeTheoryProof[ForAll[{Typed[m, "PackedArray"["Integer64", 2]]}, Transpose[Transpose[m]] == m],
    {"Introduce"[m], "Exact"["matrixTransposeTwice"["Integer64", m]]}]
```

<!-- => Proof complete -->

and the dimensions of a transpose, the list `{rows, columns}` as [Dimensions]() gives it, are the dimensions reversed:

```wl
TypeTheoryProof[ForAll[{Typed[m, "PackedArray"["Integer64", 2]]}, Dimensions[Transpose[m]] == Reverse[Dimensions[m]]],
    {"Introduce"[m], "Exact"["matrixDimensionsOfTranspose"["Integer64", m]]}]
```

<!-- => Proof complete -->

An array of a rank above 2 is rectangular too, the matrix of its first two levels over the levels below, and Dimensions and Transpose take every rank. For every rank `n`, an array has `n` dimensions:

```wl
TypeTheoryProof[ForAll[{Typed[n, Naturals], Typed[a, "PackedArray"["Integer64", n]]}, Length[Dimensions[a]] == n],
    {"Introduce"[n, a], "Exact"["arrayDimensionsLength"["Integer64", n, a]]}]
```

<!-- => Proof complete -->

and for every rank of 2 or more, Transpose, which swaps the first two levels as the Wolfram Language's does, is undone by itself:

```wl
TypeTheoryProof[ForAll[{Typed[n, Naturals], Typed[a, "PackedArray"["Integer64", n + 2]]}, Transpose[Transpose[a]] == a],
    {"Introduce"[n, a], "Exact"["arrayTransposeTwice"["Integer64", n, a]]}]
```

<!-- => Proof complete -->

Loops over vectors and matrices are proved the same way, by induction on the rounds of the loop with an invariant: the suite proves that a [While]() summing a vector's parts gives its total for all fuel above its length, and that a matrix-vector product by two loops over `m[[i, j]] v[[j]]` gives the library's product wherever no sum leaves the machine's range. The tutorial Programs and Proofs walks through such a proof for a loop over machine integers.

[SetTypeTheoryEnvironment]() makes the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Where the Tactics Stop

A statement is written inside [TypeTheoryProof](), which holds it. Outside, the Wolfram Language evaluates it first: `e` is a symbol, so its head is [Symbol]() and the test is already `False`:

```wl
Head[e] === Integer
```

<!-- => False -->

A false statement is not proved. [ReplaceAll]() rewrites inside `a` as well, so where `a` is itself `g[c]`, the result is not `f[a, a]`:

```wl
TypeTheoryProof[ForAll[{Typed[a, Expressions]}, ReplaceAll[f[a, g[a]], g[y_] :> y] == f[a, a]], Automatic]
```

<!-- => Failure["NoProofFound", ...] -->

An expression is an atom or an application whose arguments are a sequence of expressions, two types defined together, and `"Cases"` and `"Induction"` do not split such a type yet, so a statement about every expression that needs its two forms is out of their reach for now:

```wl
TypeTheoryProof[ForAll[{Typed[e, Expressions]}, AtomQ[e] == False \[Implies] Construct[Head[e], ExpressionArguments[e]] == e], {"Introduce"[e], "Cases"[e]}]
```

<!-- => Failure["MutualInduction", ...] -->
