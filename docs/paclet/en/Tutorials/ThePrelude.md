---
Template: TechNote
Name: ThePrelude
Title: 2. The TypeTheory Prelude
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/ThePrelude
Keywords: [prelude, logic, equality, natural numbers, arithmetic, order, theorems, induction, Equivalent, LessEqual, Booleans, decidability, Decidable, quotients, pairs, sums, options, lists, classical logic, axioms, choice, excluded middle, constructive, higher-order logic, Hilbert epsilon, Church]
RelatedGuides: [TypeTheory]
RelatedTutorials: [Foundations, InstancesAndCoercions, TypeTheoryIntroduction, HomotopyTypeTheory]
---

The prelude is the environment of every term, proof and list of declarations that names no other, unless [SetTypeTheoryEnvironment]() makes another the default. It declares the propositions of logic and their proofs, equality, a few functions, the natural numbers with their arithmetic, their order and the theorems about them, the Booleans, decisions of propositions, quotient types, pairs, sums, optional values, and lists with their operations and laws. It is classical: it assumes propositional extensionality, quotient soundness and choice, the three logical axioms, and proves function extensionality and the excluded middle from them. Each theorem is a constant whose type is its statement, so it applies to arguments like a function. This tutorial goes through all of it.

## What the Prelude Declares

The prelude has inductive types, with their constructors and recursors, definitions, theorems and axioms:

```wl
Information[TypeTheoryEnvironment["Prelude"], "Kinds"]
```

<!-- => <|"InductiveType" -> 28, "Constructor" -> 42, "Recursor" -> 29, "Definition" -> 99, "Quotient" -> 4, "Theorem" -> 72, "Axiom" -> 4|> -->

It is read when the paclet loads from a file saved with the paclet, whose declarations the kernel checked when it was saved, under the rules of the calculus of inductive constructions, [TypeTheoryRules](). The prelude declares four axioms.

```wl
Information[TypeTheoryEnvironment["Prelude"], "Axioms"]
```

<!-- => {propositionalExtensionality, quotientSoundness, choice, ExpressionEvaluate} -->

## Propositions

[True]() has one proof, `"trueIntroduction"`, and [False]() none. [Not]() is a definition, which unfolds to an implication into [False]():

```wl
WeakHeadNormalForm[TypeTheoryTerm[!(1 == 2)]]
```

<!-- => 1 == 2 ⇒ False -->

From [False](), `"falseElimination"` proves anything:

```wl
$TypeTheoryEnvironment["falseElimination"]
```

<!-- => theorem falseElimination : ∀_{a∶Prop} False ⇒ a -->

[And]() is proved by `"andIntroduction"` and used by `"andEliminationLeft"` and `"andEliminationRight"`; a proof of a conjunction is a structure, so `h[[1]]` and `h[[2]]` are its two parts. Conjunction is commutative:

```wl
TypeTheoryType[{p, q, Typed[h, p && q]} |-> "andIntroduction"[h[[2]], h[[1]]]]
```

<!-- => ∀_p∶Prop ∀_q∶Prop (p ∧ q) ⇒ (q ∧ p) -->

`a && b && c` is read as `a && (b && c)`:

```wl
TypeTheoryCheck[TypeTheoryTerm["andIntroduction"["trueIntroduction", "andIntroduction"["trueIntroduction", "trueIntroduction"]]], TypeTheoryTerm[True && True && True]]
```

<!-- => Success["TypeChecked", ...] -->

[Or]() is proved by `"orIntroductionLeft"` or `"orIntroductionRight"`, and used by its recursor, one case for each side. Disjunction is commutative too:

```wl
TypeTheoryType[{p, q, Typed[h, p || q]} |-> InductiveRecursor[Or][q || p &, "orIntroductionRight"[#] &, "orIntroductionLeft"[#] &, h]]
```

<!-- => ∀_p∶Prop ∀_q∶Prop (p ∨ q) ⇒ (q ∨ p) -->

[Equivalent](), shown as `⧦`, is proved by `"equivalentIntroduction"` from the two implications, and used by `"equivalentForward"` and `"equivalentBackward"`. It is reflexive, symmetric and transitive:

```wl
$TypeTheoryEnvironment["equivalentTransitivity"]
```

<!-- => theorem equivalentTransitivity : ∀_{a∶Prop} ∀_{b∶Prop} ∀_{c∶Prop} (a ⧦ b) ⇒ (b ⧦ c) ⇒ (a ⧦ c) -->

[Exists]() is proved by `"existsIntroduction"` from a witness and a proof about it:

```wl
TypeTheoryCheck[TypeTheoryTerm["existsIntroduction"[3, "equalityReflexivity"[6]]], TypeTheoryTerm[Exists[{n}, n + n == 6]]]
```

<!-- => Success["TypeChecked", ...] -->

## Equality

[Equal]() is proved by `"equalityReflexivity"`, and computation counts: $2 + 2 = 4$ holds because both sides compute to $4$. `"equalitySymmetry"`, `"equalityTransitivity"`, `"equalityCongruence"` and `"equalitySubstitution"` are its laws; congruence applies a function to both sides:

```wl
$TypeTheoryEnvironment["equalityCongruence"]
```

<!-- => theorem equalityCongruence : ∀_{α∶Sort u} ∀_{β∶Sort v} ∀_{x∶α} ∀_{y∶α} ∀_f∶α → β x == y ⇒ f[x] == f[y] -->

[Unequal](), written `x != y`, unfolds to <code>[Not]()[*x* == *y*]</code>, which unfolds in turn to an implication into [False]():

```wl
WeakHeadNormalForm[TypeTheoryTerm[3 != 4]]
```

<!-- => 3 == 4 ⇒ False -->

## Functions

[Identity]() is the polymorphic identity function, and [Composition]() composes two functions:

```wl
TypeTheoryType[Composition["successor", Identity]]
```

<!-- => ℕ → ℕ -->

Applied to 3, it gives the successor of 3:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[Composition["successor", Identity][3]], TypeTheoryTerm[4]]
```

<!-- => True -->

## Quotients

The prelude has the quotient types, which [TypeTheoryQuotients]() declares: <code>[QuotientType]()[*r*]</code> is the type of the classes of a relation *r*, <code>[QuotientIntroduction]()[*r*, *a*]</code> is the class of *a*, [QuotientLift]() applies a function that respects *r* to a class, and [QuotientInduction]() proves a property of every class. Here is equality of natural numbers, as a relation:

```wl
equalNaturals = TypeTheoryTerm[Typed[{m, n} |-> m == n, Naturals -> Naturals -> TypeUniverse[0]]]
```

<!-- => m n ↦ m == n ∶ ℕ → ℕ → Prop -->

The successor respects it, so it lifts to the classes, and the lift computes on a class:

```wl
WeakHeadNormalForm[TypeTheoryTerm[QuotientLift[
    k |-> k + 1,
    {a, b, Typed[e, a == b]} |-> "equalityCongruence"[k |-> k + 1, e],
    QuotientIntroduction[equalNaturals, 5]
]]]
```

<!-- => 6 -->

That the classes of related elements are equal is an axiom, `"quotientSoundness"`, one of the three below.

## The Natural Numbers

[Naturals](), [NonNegativeIntegers]() by a shorter name and shown as ℕ, is an inductive type with the constructors `"zero"` and `"successor"`. It is registered as the natural numbers, so the literals `0`, `1`, `2`, ... are its elements, and the constructors show as `0` and `n + 1`:

```wl
TypeTheoryTerm["successor"["successor"["zero"]]]
```

<!-- => (0 + 1) + 1 -->

[NaturalNumberPredecessor]() is the number before, shown as `n - 1`; the number before 0 is 0:

```wl
WeakHeadNormalForm[TypeTheoryTerm[NaturalNumberPredecessor[0]]]
```

<!-- => 0 -->

[Plus](), [Times](), [Power]() and [Subtract]() are defined by recursion on their second argument. They compute, and on literals the kernel computes them with Wolfram integers:

```wl
WeakHeadNormalForm[TypeTheoryTerm[3 * 4 + 2^3 - 5]]
```

<!-- => 15 -->

Subtraction stops at 0:

```wl
WeakHeadNormalForm[TypeTheoryTerm[3 - 5]]
```

<!-- => 0 -->

The recursor [InductiveRecursor]() of the natural numbers defines functions by recursion, and proves statements by induction; the `"Induction"` tactic builds it.

## The Laws of Arithmetic

The prelude proves the laws of addition, multiplication, subtraction and powers. Commutativity of addition:

```wl
$TypeTheoryEnvironment["additionCommutativity"]
```

<!-- => theorem additionCommutativity : ∀_m∶ℕ ∀_n∶ℕ m + n == n + m -->

Distributivity:

```wl
$TypeTheoryEnvironment["multiplicationDistributivityLeft"]
```

<!-- => theorem multiplicationDistributivityLeft : ∀_a∶ℕ ∀_b∶ℕ ∀_c∶ℕ a (b + c) == a b + a c -->

Powers add their exponents:

```wl
$TypeTheoryEnvironment["powerAddition"]
```

<!-- => theorem powerAddition : ∀_m∶ℕ ∀_a∶ℕ ∀_b∶ℕ m^(a + b) == m^a m^b -->

The others are `"additionZeroRight"`, `"additionZeroLeft"`, `"additionSuccessorRight"`, `"additionSuccessorLeft"`, `"additionAssociativity"`, `"multiplicationZeroRight"`, `"multiplicationZeroLeft"`, `"multiplicationSuccessorRight"`, `"multiplicationSuccessorLeft"`, `"multiplicationOneRight"`, `"multiplicationOneLeft"`, `"multiplicationCommutativity"`, `"multiplicationDistributivityRight"`, `"multiplicationAssociativity"`, `"subtractionZeroRight"`, `"subtractionZeroLeft"`, `"subtractionSuccessor"`, `"subtractionSelf"`, `"additionSubtractionCancellation"`, `"multiplicationCancellation"`, `"powerZero"`, `"powerSuccessor"` and `"powerOne"`, with `"successorInjectivity"` and `"successorNotZero"`.

A theorem applies like a function. Here $n \cdot 2$ computes to $0 + n + n$, and `"additionZeroLeft"` under `"equalityCongruence"` finishes a proof that doubling is adding:

```wl
doubling = TypeTheoryProof[ForAll[{n}, n * 2 == n + n], {
    "Introduce"[n],
    "Exact"["equalityCongruence"[x |-> x + n, "additionZeroLeft"[n]]]
}]
```

<!-- => Proof complete -->

## Order

[LessEqual](), written `m <= n`, is inductive: `"lessEqualReflexivity"` proves $n \le n$, and `"lessEqualStep"` goes from $n \le m$ to $n \le m + 1$:

```wl
TypeTheoryCheck[TypeTheoryTerm["lessEqualStep"["lessEqualStep"["lessEqualReflexivity"]]], TypeTheoryTerm[2 <= 4]]
```

<!-- => Success["TypeChecked", ...] -->

[Less](), [GreaterEqual]() and [Greater]() are defined from it: $m < n$ is $m + 1 \le n$. So `"lessEqualAddition"` proves strict inequalities too:

```wl
TypeTheoryCheck[TypeTheoryTerm["lessEqualAddition"[4, 2]], TypeTheoryTerm[3 < 6]]
```

<!-- => Success["TypeChecked", ...] -->

The order is reflexive, transitive and antisymmetric, and $n < n$ never holds:

```wl
$TypeTheoryEnvironment["lessEqualAntisymmetry"]
```

<!-- => theorem lessEqualAntisymmetry : ∀_{a ∶ ℕ} ∀_{b ∶ ℕ} a ≤ b ⇒ b ≤ a ⇒ a == b -->

The other theorems are `"lessEqualZero"`, `"lessEqualSuccessor"`, `"lessEqualPredecessor"`, `"lessEqualTransitivity"`, `"lessIrreflexivity"`, `"successorNotLessEqualZero"`, `"predecessorLessEqual"` and `"lessEqualTotality"`, and `"additionMonotonicity"` and `"multiplicationMonotonicity"`, which add and multiply inequalities.

## Booleans

[Booleans]() has two values, `"false"` and `"true"`, and `"not"`, `"and"` and `"or"` compute with them by cases on their first argument. These constants are named by strings, and you rarely write them: where a Boolean is expected, [True](), [False](), [Not](), [And]() and [Or]() stand for them, and so do `!`, `&&` and `||`:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed[True && !False, Booleans]]]
```

<!-- => true -->

A Boolean shows in lower case, and its operations, which tells them apart from the propositions. The arguments decide too: on Booleans, `||` is the operation on Booleans, and on propositions it is the disjunction:

```wl
TypeTheoryType[Typed[b, Booleans] |-> b || False]
```

<!-- => 𝔹 → 𝔹 -->

When nothing decides, a term is ambiguous: here both sides could be propositions, or both Booleans:

```wl
TypeTheoryType[True == False]
```

<!-- => Failure["Ambiguous", ...] -->

[Typed]() says which it is, and the other side follows:

```wl
TypeTheoryType[Typed[True, Booleans] == False]
```

<!-- => Prop -->

A statement about every Boolean is proved by cases, with the recursor of [Booleans]():

```wl
TypeTheoryType[b |-> InductiveRecursor[Booleans][t |-> Not[Not[t]] == t, "equalityReflexivity"[False], "equalityReflexivity"[True], b]]
```

<!-- => ∀_b∶𝔹 !!b == b -->

## Decisions

A decision of a proposition *p*, an element of <code>[Decidable]()[*p*]</code>, is a proof of *p* or a proof of its negation, made with `"decidableTrue"` or `"decidableFalse"`. It is data, so it computes, and <code>[DecideProposition]()[*p*]</code> turns the decision of *p* into a Boolean. [Decidable]() is a class: <code>[DecideProposition]()[*p*]</code> finds the decision among its instances. The prelude's instances decide equations and inequalities of natural numbers with `"naturalNumberEqualityDecidable"` and `"lessEqualDecidable"`, combine decisions with `"notDecidable"`, `"andDecidable"`, `"orDecidable"` and `"impliesDecidable"`, and decide [True](), [False]() and equations of Booleans. The first two are what the Boolean comparisons `"equal"` and `"lessEqual"` give; the kernel computes the comparisons on literals with integers, so deciding literals of any size is one step:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[1 <= 2 && 2 == 2]]]
```

<!-- => true -->

`"decideSoundness"` turns a decision that computes to `"true"` into a proof of the proposition it is checked against, which the kernel checks by computing:

```wl
TypeTheoryType[Typed["decideSoundness"["equalityReflexivity"["true"]], 1 <= 2 && 2 == 2]]
```

<!-- => 1 ≤ 2 ∧ 2 == 2 -->

The tactic `"Decide"` finds the decision of a closed statement and proves it so:

```wl
TypeTheoryProof[3 + 4 == 7 && (5 <= 2 || !(2 == 3)), {"Decide"}]
```

<!-- => Proof complete -->

The tutorial *Instances and Coercions* shows how an environment adds instances of its own.

## Pairs, Sums and Options

<code>[CartesianProductType]()[α, β]</code> is the type of pairs, made with `"pair"`, whose fields are `p[[1]]` and `p[[2]]`; <code>[DisjointUnionType]()[α, β]</code> has the elements of *α* on the left, with `"left"`, and those of *β* on the right, with `"right"`; and <code>[OptionType]()[α]</code> has `"none"` and the values <code>"some"[x]</code>. Each is an inductive type:

```wl
WeakHeadNormalForm[TypeTheoryTerm["pair"[2, 3][[1]]]]
```

<!-- => 2 -->

## List

<code>[List]()[α]</code> is the type of finite lists, built from `{}` by `Prepend[x][l]`, the operator form of [Prepend]() applied; `Prepend[l, x]` is the same list. [Join](), [Length](), [Map](), [Append]() and [Reverse]() are defined on them, each by recursion on its first list, and compute:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[Reverse[Prepend[1][Prepend[2][{}]]]], TypeTheoryTerm[Prepend[2][Prepend[1][{}]]]]
```

<!-- => True -->

Their laws are theorems: `"joinEmptyRight"`, `"joinAssociativity"`, `"lengthJoin"`, `"lengthMap"`, `"mapJoin"`, `"mapComposition"`, `"reverseJoin"`, `"reverseReverse"` and `"lengthReverse"`. Each is proved by recursion on a list, and tactics prove such laws too: `"Induction"` splits a list into the empty list and a list with a first element, and `"RewriteRepeated"` unfolds a definition where its list is one of these, folding the recursive call back, before it rewrites with the induction hypothesis and the laws of arithmetic:

```wl
lengthJoin = TypeTheoryProof[ForAll[{Typed[a, {Naturals}], Typed[b, {Naturals}]}, Length[Join[a, b]] == Length[a] + Length[b]], {
    "Introduce"[a, b],
    "Induction"[a],
    "RewriteRepeated"[Join, Length, "additionZeroLeft"],
    "Introduce"[x, rest, ih],
    "RewriteRepeated"[Join, Length, ih, "additionSuccessorLeft"]
}]
```

<!-- => Proof complete -->

## Classical Logic

Of the four axioms, one describes [ExpressionEvaluate]() and three concern logic. The first logical axiom, `"propositionalExtensionality"`, makes equivalent propositions equal.

```wl
$TypeTheoryEnvironment["propositionalExtensionality"]
```

<!-- => axiom propositionalExtensionality : ∀_{a∶Prop} ∀_{b∶Prop} (a ⧦ b) ⇒ a == b -->

Apply it to proofs of both directions of $\mathrm{True} \Leftrightarrow \mathrm{True} \wedge \mathrm{True}$ to obtain an equality.

```wl
TypeTheoryType["propositionalExtensionality"["equivalentIntroduction"[Typed[h, True] |-> "andIntroduction"[h, h], h |-> "andEliminationLeft"[h]]]]
```

<!-- => True == (True ∧ True) -->

`"quotientSoundness"` makes the classes of related elements equal. From it the prelude proves `"functionExtensionality"`: functions that agree on every argument are equal:

```wl
TypeTheoryType["functionExtensionality"["additionZeroLeft"]]
```

<!-- => ((n∶ℕ) ↦ 0 + n) == ((n∶ℕ) ↦ n) -->

`"choice"` takes a proof that a type has an element, a proof of [Nonempty](), to an element of it. Being an axiom, it does not compute:

```wl
WeakHeadNormalForm[TypeTheoryTerm["choice"["nonempty"[3]]]]
```

<!-- => choice[nonempty[3]] -->

A proof of an existential statement cannot be taken apart to give its witness as data. [ChosenWitness]() chooses one instead, an element of a [Subtype]() that holds a witness and its proof, and `"chosenWitnessProperty"` proves that the witness has the property:

```wl
TypeTheoryType[Typed[h, Exists[n |-> n + n == 6]] |-> "chosenWitnessProperty"[h]]
```

<!-- => ∀_h∶∃_n∶ℕ n + n == 6 ChosenWitness[h] + ChosenWitness[h] == 6 -->

The prelude proves excluded middle from the three logical axioms by Diaconescu’s argument.

```wl
$TypeTheoryEnvironment["excludedMiddle"]
```

<!-- => theorem excludedMiddle : ∀_p∶Prop (p ∨ ¬p) -->

So every proposition is [True]() or [False](), by cases on the excluded middle and propositional extensionality:

```wl
TypeTheoryType[Typed[p, TypeUniverse[0]] |-> InductiveRecursor[Or][
    p == True || p == False &,
    h |-> "orIntroductionLeft"["propositionalExtensionality"["equivalentIntroduction"[k |-> "trueIntroduction", k |-> h]]],
    h |-> "orIntroductionRight"["propositionalExtensionality"["equivalentIntroduction"[h, k |-> "falseElimination"[k]]]],
    "excludedMiddle"[p]
]]
```

<!-- => ∀_p∶Prop (p == True ∨ p == False) -->

`"doubleNegationElimination"` is proved from the excluded middle too.

## Church’s Higher-Order Logic

Can one choose a function $f$ with $f(0)=1$? In Church’s higher-order logic a variable can range over functions, and Hilbert’s $\varepsilon$ selects an element of any inhabited simple type. The following extension of the prelude defines the operator and proves its selection rule.

```wl
SetTypeTheoryEnvironment["HigherOrderLogic"]
```

<!-- => TypeTheoryEnvironment summary box: 284 constants -->

Each simple type denotes an inhabited type in <code>[TypeUniverse]()[1]</code>.

| Simple type | Interpretation | An inhabitant |
| --- | --- | --- |
| Truth values $o$ | <code>[TypeUniverse]()[0]</code>, the type of propositions | [True]() |
| Individuals $\iota$ | [Naturals]() in this example | $0$ |
| Functions $A \to B$ | `A -> B` | A constant function returning an inhabitant of $B$ |

A predicate on individuals has type $\iota \to o$. Quantifiers over predicates and functions are ordinary [ForAll]() and [Exists]() binders. Lambda abstraction, application and equality also use the prelude’s rules. This is an embedding into a larger theory. The kernel still accepts dependent types outside the simple fragment.

The brackets around the [Nonempty]() argument tell the elaborator to find a proof that the type is inhabited. The extension supplies such proofs for the three rows above.

```wl
$TypeTheoryEnvironment["epsilon"]
```

<!-- => definition epsilon : ∀_{A∶Type} ∀_[inhabited∶Nonempty[A]] (A → Prop) → A := {A∶Type} [inhabited∶Nonempty[A]] (P∶A → Prop) ↦ choice[epsilonCandidates[inhabited, P]]〚element〛 -->

Even when no number satisfies the predicate, the operator selects a number. The operator makes no promise about which one.

```wl
TypeTheoryType["epsilon"[Typed[n, Naturals] |-> False]]
```

<!-- => ℕ -->

An empty type is different. The subtype of numbers satisfying [False]() has no inhabitant to supply.

```wl
TypeTheoryType["epsilon"[Typed[x, Subtype[Typed[n, Naturals] |-> False]] |-> True]]
```

<!-- => Failure["NoInstance", ...]: No instance of Nonempty[{n ∶ ℕ /; False}] is found. -->

To define $\varepsilon P$, form the subtype of elements $x$ satisfying $(\exists y.\,P(y)) \Rightarrow P(x)$. By excluded middle, either [ChosenWitness]() supplies a witness of $P$ or any inhabitant qualifies. Applying `"choice"` to this nonempty subtype gives both a selected element and the proof of its property.

```wl
$TypeTheoryEnvironment["epsilonProperty"]
```

<!-- => theorem epsilonProperty : ∀_{A∶Type} ∀_[inhabited∶Nonempty[A]] ∀_P∶A → Prop Exists[P] ⇒ P[epsilon[P]] -->

For $P(f) \equiv f(0)=1$, the constant function $n \mapsto 1$ is a witness by reflexivity. Apply the selection rule to this existence proof. It follows that the selected function sends $0$ to $1$, even though we cannot compute the chosen function.

```wl
TypeTheoryCheck[
	TypeTheoryTerm["epsilonProperty"[Typed[f, Naturals -> Naturals] |-> f[0] == 1,
		"existsIntroduction"[Typed[n, Naturals] |-> 1, "equalityReflexivity"[1]]]],
	TypeTheoryTerm["epsilon"[Typed[f, Naturals -> Naturals] |-> f[0] == 1][0] == 1]
]
```

<!-- => Success["TypeChecked", ...] -->

The selection rule uses exactly the prelude’s three logical axioms.

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["epsilonProperty"]]
```

<!-- => <|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|> -->

Restore the prelude.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## The Constructive Environment

<code>[TypeTheoryEnvironment]()["Constructive"]</code> is the prelude without its axioms and the declarations that need them. Make it the default environment, so that the examples of this section are in it:

```wl
SetTypeTheoryEnvironment["Constructive"]
```

<!-- => TypeTheoryEnvironment summary box: 159 constants -->

It has no axioms:

```wl
Information[$TypeTheoryEnvironment, "Axioms"]
```

<!-- => {} -->

And no excluded middle:

```wl
KeyExistsQ[$TypeTheoryEnvironment, "excludedMiddle"]
```

<!-- => False -->

Whatever is proved in it uses no axiom. Other axioms can be assumed there with [TypeTheoryAxiom](), such as the excluded middle without choice, here added to the default:

```wl
SetTypeTheoryEnvironment[{TypeTheoryAxiom["excludedMiddle", ForAll[{p}, p || !p]]}]
```

<!-- => TypeTheoryEnvironment summary box: 160 constants -->

Its one axiom:

```wl
Information[$TypeTheoryEnvironment, "Axioms"]
```

<!-- => {excludedMiddle} -->

The rest of this tutorial is in the prelude, so make it the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## What the Prelude Does Not Have Yet

The prelude is small. The integers and the rationals are in environments of their own, <code>[TypeTheoryEnvironment]()["Integers"]</code> and <code>[TypeTheoryEnvironment]()["Rationals"]</code>. The kernel has mutual and nested inductive types and quotients, which a large library needs of it, so LeanLink imports Mathlib itself: the tutorial *Mathlib in TypeTheory* works with Mathlib's natural numbers.

## Theorems

Every theorem of the prelude is a constant named by a string, as its constructors are, so no symbol of the paclet stands for it outside a term: `"equalityReflexivity"[2]` proves $2 = 2$, and `TypeTheoryTactic["Rewrite", "additionCommutativity"]` rewrites with a law. These are all of them, each with its statement, in the order the prelude declares them:

```wl
Information[TypeTheoryEnvironment["Prelude"], "Theorems"]
```

<!-- => <|"falseElimination" -> ∀_{a∶Prop} False ⇒ a, "andEliminationLeft" -> ..., ...|>, 72 theorems -->

A theorem is applied as any constant is, its implicit arguments found by elaboration:

```wl
TypeTheoryType["additionCommutativity"[2, 3]]
```

<!-- => 2 + 3 == 3 + 2 -->
