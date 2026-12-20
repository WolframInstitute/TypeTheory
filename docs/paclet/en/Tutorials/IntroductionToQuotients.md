---
Template: TechNote
Name: IntroductionToQuotients
Title: 28. Introduction to Quotients
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/IntroductionToQuotients
Keywords: [quotients, equivalence relation, equivalence class, representative, well defined, quotientSoundness, quotient induction, definitional equality]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, TheIntegers, TheRationals, Foundations]
---

Put two counters in a left tray and three in a right tray. Move two counters from right to left. The pair of counts has changed from $(2,3)$ to $(4,1)$. If all you care about is how many counters you have, these are two ways to describe the same thing.

A **quotient** lets us say exactly which differences to ignore. We start with pairs, identify pairs that have the same total, and ask which questions about a pair we can still answer. By the end we will prove that the total tells us everything about a class.

## When Do Two Pairs Count as the Same?

The two entries of a pair are natural numbers. [CartesianProductType]() gives the type of all such pairs. Inside a term, `"pair"` constructs a pair and `p[[1]]` and `p[[2]]` take its entries.

```wl
TypeTheoryType["pair"[2, 3]]
```

<!-- => ℕ × ℕ -->

Give the counting function the name `"trayTotal"`. The relation `"sameTotal"` says that two pairs give equal counts. [SetTypeTheoryEnvironment]() makes both definitions available to the following examples.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition["trayTotal",
		Typed[p, CartesianProductType[Naturals, Naturals]] |-> p[[1]] + p[[2]]],
	TypeTheoryDefinition["sameTotal",
		{p, q} |-> "trayTotal"[p] == "trayTotal"[q]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

Look up the relation by its key. Its result is a proposition about two pairs.

```wl
$TypeTheoryEnvironment["sameTotal"]
```

<!-- => definition sameTotal : ℕ × ℕ → ℕ × ℕ → Prop := (p ∶ ℕ × ℕ) (q ∶ ℕ × ℕ) ↦ trayTotal[p] == trayTotal[q] -->

This is an **equivalence relation**. Each pair has the same total as itself. If two totals agree, they agree in either order. If the first total equals the second and the second equals the third, the first equals the third. These are reflexivity, symmetry and transitivity.

## From a Pair to Its Class

[QuotientType]() forms the type of classes. A **representative** is any pair in the class. [QuotientIntroduction]() takes one representative and gives its class.

```wl
TypeTheoryType[QuotientIntroduction["sameTotal", "pair"[2, 3]]]
```

<!-- => QuotientType[sameTotal] -->

For example, the class of $(2,3)$ contains exactly $(0,5)$, $(1,4)$, $(2,3)$, $(3,2)$, $(4,1)$ and $(5,0)$. Does the kernel compute the same expression for the classes of $(2,3)$ and $(4,1)$?

```wl
DefinitionallyEqualQ[
	TypeTheoryTerm[QuotientIntroduction["sameTotal", "pair"[2, 3]]],
	TypeTheoryTerm[QuotientIntroduction["sameTotal", "pair"[4, 1]]]
]
```

<!-- => False -->

The two expressions still contain different representatives. To prove that they are equal, use the prelude's axiom `"quotientSoundness"`. Its premise is the relation on the representatives and its conclusion is equality of their classes.

```wl
$TypeTheoryEnvironment["quotientSoundness"]
```

<!-- => axiom quotientSoundness : ∀_{α∶Sort u} ∀_{r∶α → α → Prop} ∀_{a∶α} ∀_{b∶α} r[a, b] ⇒ QuotientIntroduction[r, a] == QuotientIntroduction[r, b] -->

`"Apply"` reduces the goal to $2+3=4+1$. Both sides compute to 5, so `"Reflexivity"` finishes the proof.

```wl
TypeTheoryProof[
	QuotientIntroduction["sameTotal", "pair"[2, 3]] ==
		QuotientIntroduction["sameTotal", "pair"[4, 1]],
	{"Apply"["quotientSoundness"], "Reflexivity"}
]
```

<!-- => Proof complete -->

The earlier [False]() answered a question about computation. We have just proved equality of those very classes.

## Which Questions Survive?

How many counters are in the left tray? The answer would have to be both 2 and 4 for the same class. Trying to read the left entry will show where the problem enters the type.

[QuotientLift]() takes a function on representatives, a proof that related representatives give equal answers, and a class. In this attempt, *e* proves that the totals agree. The kernel asks for equality of the left entries and rejects *e*.

```wl
TypeTheoryType[QuotientLift[
	Typed[p, CartesianProductType[Naturals, Naturals]] |-> p[[1]],
	{p, q, Typed[e, "sameTotal"[p, q]]} |-> e,
	QuotientIntroduction["sameTotal", "pair"[2, 3]]
]]
```

<!-- => Failure["TypeMismatch", ...] -->

How many counters are there altogether? This time *e* is exactly the proof we need. Lift `"trayTotal"` to a function `"classTotal"` on classes.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition["classTotal", Typed[c, QuotientType["sameTotal"]] |->
		QuotientLift["trayTotal", {p, q, e} |-> e, c]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 281 constants -->

Its argument is a class.

```wl
TypeTheoryType["classTotal"]
```

<!-- => QuotientType[sameTotal] → ℕ -->

A lift computes on a class by applying the original function to the supplied representative. There is no search through the six pairs.

```wl
WeakHeadNormalForm[TypeTheoryTerm[
	"classTotal"[QuotientIntroduction["sameTotal", "pair"[4, 1]]]
]]
```

<!-- => 5 -->

## Does the Total Determine the Class?

Given a number $n$, put all $n$ counters in the left tray. This gives a particular representative $(n,0)$. Counting after this construction returns $n$ by computation.

```wl
TypeTheoryProof[
	ForAll[{Typed[n, Naturals]},
		"classTotal"[QuotientIntroduction["sameTotal", "pair"[n, 0]]] == n],
	{"Introduce"[n], "Reflexivity"}
]
```

<!-- => Proof complete -->

In the other direction, start with an arbitrary class *c*, count its counters and put them all in the left tray. We must prove that this produces the original class.

[QuotientInduction]() lets us prove a proposition about every class by proving it for the class of an arbitrary representative *p*. At that point `"classTotal"` computes. Applying `"quotientSoundness"` leaves the equation $t+0=t$, where $t$ is the total of *p*.

```wl
TypeTheoryProof[
	ForAll[{Typed[c, QuotientType["sameTotal"]]},
		QuotientIntroduction["sameTotal", "pair"["classTotal"[c], 0]] == c],
	{"Apply"[QuotientInduction], "Introduce"[p],
		"Apply"["quotientSoundness"], "Reflexivity"}
]
```

<!-- => Proof complete -->

The two proofs give a one-to-one correspondence between the classes and the natural numbers. We can now pick a representative from a class. We still cannot tell which representative someone originally supplied.

Restore the prelude before leaving the example.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## From Totals to Differences

Keep the same pairs and change what matters. To represent the difference $a-b$, identify $(a,b)$ with $(c,d)$ when $a+d=c+b$. This equation uses only addition of natural numbers, even when the difference is negative.

```wl
TypeTheoryEnvironment["Integers"]["integerRelation"]
```

<!-- => definition integerRelation : ℕ × ℕ → ℕ × ℕ → Prop := (p ∶ ℕ × ℕ) (q ∶ ℕ × ℕ) ↦ p〚"first"〛 + q〚"second"〛 == q〚"first"〛 + p〚"second"〛 -->

The same proof pattern identifies $(2,5)$ and $(0,3)$. Both represent $-3$.

```wl
TypeTheoryProof[
	QuotientIntroduction["integerRelation", "pair"[2, 5]] ==
		QuotientIntroduction["integerRelation", "pair"[0, 3]],
	"Integers", {"Apply"["quotientSoundness"], "Reflexivity"}
]
```

<!-- => Proof complete -->

Try swapping the two trays. For totals this leaves the class unchanged. For differences it sends each integer to its negative. In either case the test for lifting is the same. Whenever two pairs are related, are the swapped pairs still related?
