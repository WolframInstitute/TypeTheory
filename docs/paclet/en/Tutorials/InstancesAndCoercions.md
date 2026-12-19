---
Template: TechNote
Name: InstancesAndCoercions
Title: 4. Instances and Coercions
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/InstancesAndCoercions
Keywords: [instance, type class, instance-implicit, coercion, Decidable, decide, elaboration]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, ThePrelude, Foundations]
---

A term leaves out more than implicit arguments. An argument in square brackets, `[Decidable p]`, is found among the instances of its class, and a term of the wrong type gets a coercion, `↑x`, in front of it. Elaboration does both. A definition declared with `"Instance" -> True` is an instance of the class its type ends in, and fills an argument of an instance-implicit binder; a definition declared with `"Coercion" -> True` is applied where a term's type is not the one its place expects. Neither is trusted: the kernel checks every term that elaboration builds with them.

## A Class and Its Instances

A class is a type like any other. `Inhabited[α]` holds one element of α, and `Default` takes that element from an instance-implicit argument, a binder written <code>[Annotation]()[[Typed]()[*h*, *class*], "InstanceImplicit"]</code>. [SetTypeTheoryEnvironment]() makes the prelude with the class and two instances the default environment, and gives it, kept here as `inhabited` for the last example of this tutorial:

```wl
inhabited = SetTypeTheoryEnvironment[{
    TypeTheoryInductiveType[Inhabited, ForAll[{Typed[\[Alpha], TypeUniverse[u + 1]]}, TypeUniverse[u + 1]], {
        InhabitedIntroduction -> ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]]}, Inhabited[\[Alpha]]]
    }],
    TypeTheoryDefinition[Default, {TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"]} |-> h[[1]]],
    TypeTheoryDefinition[NaturalsInhabited, Typed[InhabitedIntroduction[0], Inhabited[Naturals]], "Instance" -> True],
    TypeTheoryDefinition[BooleansInhabited, Typed[InhabitedIntroduction["false"], Inhabited[Booleans]], "Instance" -> True]
}]
```

<!-- => TypeTheoryEnvironment summary box: 284 constants -->

`Default` where a natural number is expected finds the instance for the naturals, and computes to its element:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed[Default, Naturals]]]
```

<!-- => 0 -->

Where a Boolean is expected, it finds the other:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed[Default, Booleans]]]
```

<!-- => false -->

An instance shows as one:

```wl
$TypeTheoryEnvironment[NaturalsInhabited]
```

<!-- => instance NaturalsInhabited : Inhabited[ℕ] := InhabitedIntroduction[0] -->

## Instances from Instances

An instance may take instance-implicit arguments of its own, found in turn: a pair is inhabited when both its components' types are, and a list always is. Add the two instances to the default:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryDefinition[ListsInhabited, Typed[
        Function[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]]}, InhabitedIntroduction[{}]],
        ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]]}, Inhabited[{\[Alpha]}]]
    ], "Instance" -> True],
    TypeTheoryDefinition[PairInhabited, Typed[
        Function[
            {TypedImplicit[\[Alpha], TypeUniverse[u + 1]], TypedImplicit[\[Beta], TypeUniverse[v + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"], Annotation[Typed[k, Inhabited[\[Beta]]], "InstanceImplicit"]},
            InhabitedIntroduction["pair"[h[[1]], k[[1]]]]
        ],
        ForAll[
            {TypedImplicit[\[Alpha], TypeUniverse[u + 1]], TypedImplicit[\[Beta], TypeUniverse[v + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"], Annotation[Typed[k, Inhabited[\[Beta]]], "InstanceImplicit"]},
            Inhabited[CartesianProductType[\[Alpha], \[Beta]]]
        ]
    ], "Instance" -> True]
}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

A default pair of a number and a list of Booleans comes from three instances:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed[Default, CartesianProductType[Naturals, {Booleans}]]]]
```

<!-- => (NaturalsInhabited〚"x"〛, ListsInhabited〚"x"〛) ∶ ℕ × {𝔹} -->

The instances are tried the latest declared first, at most 32 deep. Where none applies, elaboration fails:

```wl
TypeTheoryType[Typed[Default, OptionType[Naturals]]]
```

<!-- => Failure["NoInstance", ...] -->

## Local Instances

Inside a function, a variable bound by an instance-implicit binder is an instance itself, found before any of the environment's. `DefaultPair` gets both its components from its argument `h`:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryDefinition[DefaultPair, Function[
        {TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"]},
        "pair"[Typed[Default, \[Alpha]], Typed[Default, \[Alpha]]]
    ]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 287 constants -->

At the naturals it is a pair of zeros:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[Typed[DefaultPair, CartesianProductType[Naturals, Naturals]]], TypeTheoryTerm["pair"[0, 0]]]
```

<!-- => True -->

The sections below start from the prelude, so make it the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Decisions

The prelude's decisions are instances. [DecideProposition]() takes a proposition and finds its decision, a term of <code>[Decidable]()[*p*]</code>, among them; [Less]() and [Unequal]() unfold to propositions that have one:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2 < 3 && 4 != 5]]]
```

<!-- => true -->

The tactic `"Decide"` asks elaboration for the decision of its goal too, so an environment extends it with instances of its own. The prelude decides no [Nonempty]() type:

```wl
TypeTheoryProof[Nonempty[Naturals], {"Decide"}]
```

<!-- => Failure["NotDecidable", ...] -->

An instance deciding that the naturals are nonempty is enough, in an environment that adds it to the prelude for this one proof:

```wl
TypeTheoryProof[Nonempty[Naturals], TypeTheoryEnvironment[{
    TypeTheoryDefinition[NaturalsNonempty, Typed["decidableTrue"["nonempty"[0]], Decidable[Nonempty[Naturals]]], "Instance" -> True]
}], {"Decide"}]
```

<!-- => Proof complete -->

An instance-implicit argument whose type is a function type, as a decision of a property $p$ at every number, `ForAll[{Typed[k, Naturals]}, Decidable[p[k]]]`, is found under its binder: elaboration finds the decision of $p[k]$ for a variable $k$ and makes it a function of $k$. `DecideAt` takes one, added to the default:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryDefinition[DecideAt, Function[
        {Typed[p, Naturals -> TypeUniverse[0]], Annotation[Typed[d, ForAll[{Typed[k, Naturals]}, Decidable[p[k]]]], "InstanceImplicit"], Typed[n, Naturals]},
        Construct[DecideProposition, p[n], d[n]]
    ]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The decision of $k \le 3$ at every $k$ is the order's, and at 2 it is true:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideAt[Function[{Typed[k, Naturals]}, k <= 3], 2]]]
```

<!-- => true -->

So <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> decides a statement about the numbers of a range with [DecideProposition](), by the decision of its property at each number. A property with no decision at a variable has none:

```wl
TypeTheoryType[DecideAt[Function[{Typed[k, Naturals]}, Exists[{Typed[j, Naturals]}, j == k]], 2]]
```

<!-- => Failure["NoInstance", ...] -->

The prelude builds decisions from decisions it finds. Two lists are equal when their entries are, so equality of lists of numbers is decided entry by entry:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[{1, 2, 3} == {1, 2, 3} && {1, 2} != {1, 3} && {1} != {1, 1}]]]
```

<!-- => true -->

A conditional proposition `If[c, p, q]` is decided by the decision of $c$ and those of both branches, since under a binder the condition has no value yet. At 2 the condition $k = 0$ fails, and the second branch, $5 < 2$, is false:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideAt[Function[{Typed[k, Naturals]}, If[k == 0, k <= 3, 5 < k]], 2]]]
```

<!-- => false -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Coercions

A coercion is a function of one explicit argument declared with `"Coercion" -> True`. Here the Booleans become natural numbers, true as 1, and any element becomes its option, in the default environment from now on:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryDefinition[NaturalOfBoolean, b |-> InductiveRecursor[Booleans][Naturals &, 0, 1, b], "Coercion" -> True],
    TypeTheoryDefinition[OptionOf, {TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]]} |-> "some"[x], "Coercion" -> True]
}]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

`"true"` where a natural number is expected becomes `NaturalOfBoolean["true"]`, which computes to 1:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed["true", Naturals]]]
```

<!-- => 1 -->

An argument is coerced the same way:

```wl
WeakHeadNormalForm[TypeTheoryTerm["successor"["true"]]]
```

<!-- => ↑true + 1 -->

Coercions chain, at most three of them: a Boolean where an optional natural number is expected becomes a number, then its option:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed["true", OptionType[Naturals]]]]
```

<!-- => some[↑true] -->

Both types must be known: a coercion is inserted only where no metavariable is left in either. With no coercion that applies, the term's type is a mismatch:

```wl
TypeTheoryType[Typed[{}, Naturals]]
```

<!-- => Failure["TypeMismatch", ...] -->

## The Kernel Checks Them

Instances and coercions are definitions. The kernel checks them as it checks any definition, and every term that elaboration builds with them, so a mistake in finding one can make elaboration fail, never let an ill-typed term through. [TypeTheoryCheck]() checks the default environment, with its coercions, again:

```wl
TypeTheoryCheck[$TypeTheoryEnvironment]
```

<!-- => Success["EnvironmentChecked", ...] -->

An instance whose value does not have its type is refused when it is declared, here in the environment `inhabited` of the first section, which has the class:

```wl
TypeTheoryEnvironment[inhabited, {TypeTheoryDefinition[WrongInstance, Typed[InhabitedIntroduction["true"], Inhabited[Naturals]], "Instance" -> True]}]
```

<!-- => Failure["TypeMismatch", ...] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
