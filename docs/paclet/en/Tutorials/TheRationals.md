---
Template: TechNote
Name: TheRationals
Title: 7. The Rationals
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/TheRationals
Keywords: [rationals, quotient, quotient type, field, inverse, division, coercion, Ring, Decide, PolynomialReduce]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheIntegers, ThePrelude, InstancesAndCoercions]
---

<code>[TypeTheoryEnvironment]()["Rationals"]</code> is the environment of the integers with the rationals, read from the file saved with the paclet the first time it is asked for. A rational there is a class of pairs of an integer and a natural number: $(a, b)$ stands for $a / (b + 1)$, and $(a, b)$ and $(c, d)$ are the same rational when $a (d + 1) = c (b + 1)$. The denominator $b + 1$ is never 0, so every pair stands for a rational. It is a quotient type over the integers, as the integers are one over the natural numbers. The operations are lifted from pairs, and the laws of a field are proved by TypeTheory's own tactics, then checked by the kernel.

## The Rationals as a Quotient

[SetTypeTheoryEnvironment]() makes the environment, the integers with the rationals, the default, so the terms and proofs below need not name it:

```wl
SetTypeTheoryEnvironment["Rationals"]
```

<!-- => TypeTheoryEnvironment summary box: 563 constants -->

[Rationals]() is the quotient of pairs by a relation, and shows as ℚ:

```wl
$TypeTheoryEnvironment[Rationals]
```

<!-- => definition ℚ : Type := QuotientType[rationalRelation] -->

The relation, an equation of integers:

```wl
$TypeTheoryEnvironment["rationalRelation"]
```

<!-- => definition rationalRelation : ℤ × ℕ → ℤ × ℕ → Prop := (p ∶ ℤ × ℕ) (q ∶ ℤ × ℕ) ↦ p〚"first"〛 ↑(q〚"second"〛 + 1) == q〚"first"〛 ↑(p〚"second"〛 + 1) -->

An integer $x$ is the class of $(x, 0)$, the fraction $x/1$, which shows as $x$, and the function that takes it there is a coercion, inserted where an integer, or a natural number by way of the integers, stands for a rational:

```wl
$TypeTheoryEnvironment["rationalOfInteger"]
```

<!-- => coercion rationalOfInteger : ℤ → ℚ := (x ∶ ℤ) ↦ x -->

## Arithmetic

In this environment `+`, `*`, `-`, `/`, `^`, `x^-1` and the comparisons are the rationals' wherever the types say so, and those of the integers or the natural numbers otherwise:

```wl
TypeTheoryTerm[{Typed[x, Rationals], Typed[n, Naturals]} |-> x / 2 + n <= x^2]
```

<!-- => (x ∶ ℚ) (n ∶ ℕ) ↦ x/2 + n ≤ x^2 -->

Its type; the natural number `n` is coerced to a rational where it is added to one:

```wl
TypeTheoryType[{Typed[x, Rationals], Typed[n, Naturals]} |-> x / 2 + n <= x^2]
```

<!-- => ℚ → ℕ → Prop -->

A fraction of literals is a rational where one is expected:

```wl
TypeTheoryType[Typed[-3/4, Rationals]]
```

<!-- => ℚ -->

## Equations of Rationals

Two pairs of the same ratio are two representatives of one rational. They are not equal by computation:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[Typed[1/2, Rationals]], TypeTheoryTerm[Typed[2/4, Rationals]]]
```

<!-- => False -->

`"rationalEqualityDecidable"` decides equations of rationals by comparing $a (d + 1)$ and $c (b + 1)$, so `"Decide"` proves them:

```wl
TypeTheoryProof[Typed[1/2, Rationals] == 2/4, {"Decide"}]
```

<!-- => Proof complete -->

---

Sums, products and inverses of literals compute, and are decided:

```wl
TypeTheoryProof[Typed[1/2 + 1/3, Rationals] == 5/6, {"Decide"}]
```

<!-- => Proof complete -->

A false equation is decided false:

```wl
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[Typed[1/2, Rationals] == 1/3]]]
```

<!-- => false -->

## The Laws

The laws of a commutative ring are theorems, such as `"rationalDistributivity"`:

```wl
$TypeTheoryEnvironment["rationalDistributivity"]
```

<!-- => theorem rationalDistributivity : ∀_x∶ℚ ∀_y∶ℚ ∀_z∶ℚ x (y + z) == x y + x z -->

`"Ring"` proves identities of rationals: `"Induction"` on each rational gives the class of a pair, `"quotientSoundness"` the relation of two pairs, an equation of integers, which `"Ring"` proves by the integers' normal forms. That equation multiplies each side by the other's denominator, so its degree, and the time `"Ring"` takes, grows with the denominators of the two sides:

```wl
TypeTheoryProof[ForAll[{Typed[x, Rationals]}, (x + 1) (x - 1) == x^2 - 1], {
    "Introduce"[x],
    "Ring"
}]
```

<!-- => Proof complete -->

Fractions of literals are classes of pairs too:

```wl
TypeTheoryProof[ForAll[{Typed[x, Rationals]}, x / 2 + x / 3 == 5 x / 6], {
    "Introduce"[x],
    "Ring"
}]
```

<!-- => Proof complete -->

## The Inverse

`"rationalMultiplicationInverse"` makes the rationals a field:

```wl
$TypeTheoryEnvironment["rationalMultiplicationInverse"]
```

<!-- => theorem rationalMultiplicationInverse : ∀_x∶ℚ (¬x == 0) ⇒ x/x == 1 -->

The inverse computes. For the class of $(a, b)$ it is the class of $(b + 1, |a| - 1)$ with the sign of $a$, found by recursion on the pair of natural numbers of the integer $a$, and the inverse of 0 is 0, `"rationalInverseZero"`:

```wl
TypeTheoryProof[Typed[(2/3)^-1, Rationals] == 3/2, {"Decide"}]
```

<!-- => Proof complete -->

## Order

$x \le y$ means that $y$ is $x$ plus $n / (d + 1)$ for natural numbers $n$ and $d$. A square is at least 0, `"rationalSquareNonnegative"`:

```wl
$TypeTheoryEnvironment["rationalSquareNonnegative"]
```

<!-- => theorem rationalSquareNonnegative : ∀_x∶ℚ 0 ≤ x x -->

The order is total, and transitive and antisymmetric with it:

```wl
$TypeTheoryEnvironment["rationalLessEqualTotality"]
```

<!-- => theorem rationalLessEqualTotality : ∀_x∶ℚ ∀_y∶ℚ (x ≤ y ∨ y ≤ x) -->

Sums keep the order, `"rationalLessEqualAddition"`, and so do products by a rational that is at least 0, `"rationalLessEqualScaling"`. A proof names the law it uses:

```wl
TypeTheoryProof[
	ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, x <= y \[Implies] x + 1 <= y + 1],
	{"Introduce"[x, y, h], "Exact"["rationalLessEqualAddition"[x, y, 1, h]]}
]
```

<!-- => Proof complete -->

Totality gives a proof its two cases:

```wl
TypeTheoryProof[
	ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, !(x <= y) \[Implies] y <= x],
	{"Introduce"[x, y, h], "Cases"["rationalLessEqualTotality"[x, y]], "Introduce"[g], "Exact"["falseElimination"[h[g]]], "Introduce"[g], "Exact"[g]}
]
```

<!-- => Proof complete -->

The order is decided by a Boolean the kernel computes, `"rationalLessEqualQ"`, and the strict order by `"rationalLessQ"`, so `"Decide"` proves an inequality of numbers:

```wl
TypeTheoryProof[Typed[1/3, Rationals] < 1/2, {"Decide"}]
```

<!-- => Proof complete -->

The laws of the order rest on the soundness of quotients and on nothing classical:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["rationalLessEqualTotality"]]
```

<!-- => <|"quotientSoundness" -> "Proposition"|> -->

## Theorems

The theorems of the rationals are constants named by strings. These are those the rationals add to the integers', each with its statement:

```wl
KeyDrop[Information[$TypeTheoryEnvironment, "Theorems"], Keys[Information[TypeTheoryEnvironment["Integers"], "Theorems"]]]
```

<!-- => <|"integerOfDifference" -> ..., ..., "rationalAdditionCommutativity" -> ∀_x∶ℚ ∀_y∶ℚ x + y == y + x, ...|>, 153 theorems -->

Distributivity with a factor $1/2$ halves a sum:

```wl
TypeTheoryType[{x, y} |-> "rationalDistributivity"[1/2, x, y]]
```

<!-- => ∀_x∶ℚ ∀_y∶ℚ 1/2 (x + y) == 1/2 x + 1/2 y -->

[SetTypeTheoryEnvironment]() makes the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
