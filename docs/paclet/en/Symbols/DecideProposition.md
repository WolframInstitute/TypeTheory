---
Template: Symbol
Name: DecideProposition
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/DecideProposition
Keywords: [decide, decision, Boolean, computation, instance, prelude, decidable proposition, decideSoundness, if then else]
SeeAlso: [Decidable, TypeTheoryTactic, Booleans, InductiveRecursor, WeakHeadNormalForm, NormalForm]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, InstancesAndCoercions]
---

## Usage

<code>[DecideProposition]()[*p*]</code> gives the Boolean of the decision of the proposition *p*: `"true"` if it decides *p* true, `"false"` if it decides *p* false.

<code>[Construct]()[[DecideProposition](), *p*, *d*]</code> gives the Boolean of the decision *d* of *p*, given explicitly.

## Details & Options

- The proof tactic is still written `"Decide"`. It uses [DecideProposition]() to compute the decision.
- The original spelling [Decide]() remains the stored key. Both spellings refer to the same declaration.
- [DecideProposition]() is a definition of the prelude, by recursion on the decision.
- The decision is an instance-implicit argument: elaboration finds it among the instances of <code>[Decidable]()[*p*]</code>.
- The prelude has instances deciding [Equal]() and [LessEqual]() of natural numbers, [Equal]() of Booleans, [True](), [False](), [Not](), [And]() and [Or](); a definition such as [Less]() or [Unequal](), or one of an environment's own, unfolds to a proposition that has one. A proposition with none, such as one with a quantifier over all the natural numbers, gives a [Failure]() tagged `"NoInstance"`.
- <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> decides that every or some natural number or integer $k$ with $l \le k \le m$ has a property, `ForAll[k, l <= k && k <= m \[Implies] p]` and `Exists[k, l <= k && k <= m && p]`, the readings of [AllTrue]() and [AnyTrue]() over a [Range]() by [TypeTheoryFormalize](), where $p$ has a decision at every $k$: by the decision of $p$ at $l, l + 1, \ldots, m$, in $m - l + 1$ steps however large $l$ is, and at once where the range is empty. Elaboration finds that decision, a term of `ForAll[k, Decidable[p]]`, under the binder of $k$, so a statement over a range inside another's property is decided too.
- The decisions of [Equal]() and [LessEqual]() compare literals in one step of the kernel, so large numbers decide at once.
- With variables, [DecideProposition]() computes where the decision does not depend on them: `DecideProposition[n + 1 == 0]` is `"false"` for every `n`, but `DecideProposition[n <= n + 1]` does not compute until `n` is a number.
- `"decideSoundness"` turns a proof that <code>[DecideProposition]()[*p*]</code> is `"true"` into a proof of *p*, and the tactic `"Decide"` of [TypeTheoryTactic]() proves a statement so.
- The Booleans are named by strings, `"true"` and `"false"`; <code>[InductiveRecursor]()[[Booleans]()]</code> takes a Boolean to one of two values, the value for `"false"` first.

## Basic Examples

The type of [DecideProposition]():

```wl
TypeTheoryType[DecideProposition]
```

<!-- => ∀_p∶Prop ∀_[d∶Decidable[p]] 𝔹 -->

---

$2 = 2$ is decided true:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2 == 2]]]
```

<!-- => true -->

---

$3 \le 2$ is decided false:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[3 <= 2]]]
```

<!-- => false -->

## Scope

The connectives combine decisions, and [Less]() and [Unequal]() unfold to propositions with decisions:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2 < 3 && 4 != 5]]]
```

<!-- => true -->

---

The sides compute before they are compared: $2^{20}$ is 1048576, more than a million:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2^20 <= 10^6]]]
```

<!-- => false -->

---

Literals are compared in one step, however large:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[123456789 <= 987654321]]]
```

<!-- => true -->

---

Equations of Booleans are decided too:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition["true" == "not"["false"]]]]
```

<!-- => true -->

---

A definition of an environment's own unfolds to a proposition with a decision:

```wl
zeros = TypeTheoryEnvironment[TypeTheoryDefinition[IsZero, n |-> n == 0]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

`IsZero[0]` is decided true:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[IsZero[0]], zeros]]
```

<!-- => true -->

---

Under a binder, the decision computes where it does not depend on the variable; a successor is never 0:

```wl
NormalForm[TypeTheoryTerm[n |-> DecideProposition[n + 1 == 0]]]
```

<!-- => (n ∶ ℕ) ↦ false -->

---

A decision given explicitly, by [Construct](), whose arguments after [DecideProposition]() are the proposition and its decision:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Construct[DecideProposition, 3 <= 2, "lessEqualDecidable"[3, 2]]]]
```

<!-- => false -->

---

A statement about every number of a range, or about some number of one, is decided by the decision of its property at each number, in the number theory environment. No square of $1 \le k \le 10$ is 50:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[ForAll[{Typed[k, Naturals]}, 1 <= k && k <= 10 \[Implies] k k != 50]], TypeTheoryEnvironment["NumberTheory"]]]
```

<!-- => true -->

Over the integers too, a range below 0 among them: some $x$ with $-3 \le x \le 3$ has $x^2 = 4$:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[Exists[{Typed[x, Integers]}, -3 <= x && x <= 3 && x x == 4]], TypeTheoryEnvironment["NumberTheory"]]]
```

<!-- => true -->

---

A function of a proposition that has a decision takes the decision as an instance-implicit argument, which <code>[Annotation]()[*binder*, "InstanceImplicit"]</code> marks:

```wl
TypeTheoryType[{p, Annotation[Typed[d, Decidable[p]], "InstanceImplicit"]} |-> DecideProposition[!p]]
```

<!-- => ∀_p∶Prop ∀_[d∶Decidable[p]] 𝔹 -->

## Applications

The larger of two numbers, chosen by the decision of $m \le n$, added to the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[Larger,
    {m, n} |-> InductiveRecursor[Booleans][Naturals &, m, n, DecideProposition[m <= n]]
]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The larger of 3 and 7:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Larger[3, 7]]]
```

<!-- => 7 -->

The larger of 9 and 4:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Larger[9, 4]]]
```

<!-- => 9 -->

$0 \le n$ is decided true for every $n$, so the larger of 0 and $n$ is $n$ by computation:

```wl
TypeTheoryProof[ForAll[{n}, Larger[0, n] == n], {"Introduce"[n], "Reflexivity"}]
```

<!-- => Proof complete -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Properties and Relations

`"decideSoundness"` turns a decision that computes to `"true"` into a proof:

```wl
TypeTheoryType["decideSoundness"]
```

<!-- => ∀_{p∶Prop} ∀_[d∶Decidable[p]] DecideProposition[p] == true ⇒ p -->

---

`DecideProposition[100 <= 1000]` computes to `"true"`, so `"equalityReflexivity"["true"]` proves that it is, and `"decideSoundness"` makes a proof of $100 \le 1000$ of it:

```wl
TypeTheoryType[Typed["decideSoundness"["equalityReflexivity"["true"]], 100 <= 1000]]
```

<!-- => 100 <= 1000 -->

---

The tactic `"Decide"` builds that proof:

```wl
proof = TypeTheoryProof[1 <= 2 && !(2 == 3), {"Decide"}]
```

<!-- => Proof complete -->

The proof term:

```wl
proof["Term"]
```

<!-- => decideSoundness[equalityReflexivity[true]] -->

---

[DecideProposition]() is a definition by the recursor of [Decidable](), and rests on no axiom:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[DecideProposition]]
```

<!-- => <||> -->

## Possible Issues

A proposition with no instance of [Decidable]() has no decision:

```wl
TypeTheoryType[DecideProposition[Nonempty[Naturals]]]
```

<!-- => Failure["NoInstance", ...] -->

---

A statement about every natural number has no decision, since no computation checks them all:

```wl
TypeTheoryType[DecideProposition[ForAll[{Typed[n, Naturals]}, n == n]]]
```

<!-- => Failure["NoInstance", ...] -->

---

A proposition variable has no decision unless an instance-implicit argument gives one:

```wl
TypeTheoryType[p |-> DecideProposition[p]]
```

<!-- => Failure["NoInstance", ...] -->

---

The decision of $n \le n + 1$ depends on $n$, so it does not compute:

```wl
TypeTheoryProof[ForAll[{n}, DecideProposition[n <= n + 1] == "true"], {"Introduce"[n], "Reflexivity"}]
```

<!-- => Failure["NotReflexive", ...] -->

---

A definition by [DecideProposition]() computes only where the decision does:

```wl
larger = TypeTheoryEnvironment[TypeTheoryDefinition[Larger,
    {m, n} |-> InductiveRecursor[Booleans][Naturals &, m, n, DecideProposition[m <= n]]
]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The larger of $n$ and $n + 1$ is $n + 1$, but not by computation:

```wl
TypeTheoryProof[ForAll[{n}, Larger[n, n + 1] == n + 1], larger, {"Introduce"[n], "Reflexivity"}]
```

<!-- => Failure["NotReflexive", ...] -->

---

`"decideSoundness"` proves only what is decided true:

```wl
TypeTheoryType[Typed["decideSoundness"["equalityReflexivity"["true"]], 1000 <= 100]]
```

<!-- => Failure["TypeMismatch", ...] -->
