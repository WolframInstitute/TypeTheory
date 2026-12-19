---
Template: Symbol
Name: TypeTheoryNaturalNumbers
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryNaturalNumbers
Keywords: [natural numbers, literals, addition, multiplication, arithmetic, integers, GMP, trusted, declaration, environment, unary numbers, GCD, decision]
SeeAlso: [TypeTheoryInductiveType, TypeTheoryEnvironment, Naturals, WeakHeadNormalForm, DecideProposition]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, Foundations]
---

## Usage

<code>[TypeTheoryNaturalNumbers]()[*type*, *zero*, *successor*]</code> registers the inductive type *type*, with the constructors *zero* and *successor*, as the natural numbers, so the literals `0`, `1`, `2`, ... are elements of *type*.

<code>[TypeTheoryNaturalNumbers]()[*type*, *zero*, *successor*, &lt;|*role* -> *operation*, ...|&gt;]</code> also registers operations that the kernel computes on literals with integers.

<code>[TypeTheoryNaturalNumbers]()[*type*, *zero*, *successor*, *addition*]</code> registers addition as the only operation.

## Details & Options

- The registration is checked strictly: *type* must be an inductive type in <code>[TypeUniverse]()[1]</code> with no parameters, indices or universe parameters, whose constructors are exactly *zero* and *successor*.
- A literal is its constructor form by computation: `2` is <code>*successor*[*successor*[*zero*]]</code>, in the prelude `"successor"["successor"["zero"]]`.
- An operation is registered for a role, which says what it computes on two literals *m* and *n*, or on one for `"Log2"`:

| role | computes |
| --- | --- |
| `"Addition"` | $m + n$ |
| `"Subtraction"` | $m - n$, or 0 when *n* is larger |
| `"Multiplication"` | $m \cdot n$ |
| `"Power"` | $m^n$, with $0^0 = 1$ |
| `"Quotient"` | <code>[Quotient]()[*m*, *n*]</code>, or 0 when *n* is 0 |
| `"Remainder"` | <code>[Mod]()[*m*, *n*]</code>, or *m* when *n* is 0 |
| `"GCD"` | <code>[GCD]()[*m*, *n*]</code> |
| `"Log2"` | the largest *k* with $2^k \le n$, or 0 when *n* is 0 |
| `"BitAnd"`, `"BitOr"`, `"BitXor"` | <code>[BitAnd]()[*m*, *n*]</code>, <code>[BitOr]()[*m*, *n*]</code>, <code>[BitXor]()[*m*, *n*]</code> |
| `"ShiftLeft"`, `"ShiftRight"` | $m \cdot 2^n$, and <code>[Quotient]()[*m*, 2^*n*]</code> |
| `"Equal"`, `"LessEqual"` | whether $m = n$, and whether $m \le n$, as a Boolean |

- The operations are total: a subtraction and a predecessor stop at 0, a quotient by 0 is 0, and a remainder by 0 is the dividend. An operation of a role must be a definition or an axiom without universe parameters, of type <code>*type* → *type* → *type*</code>, <code>*type* → *type*</code> for `"Log2"`, and <code>*type* → *type* → *B*</code> for `"Equal"` and `"LessEqual"`, where *B* is an inductive type with two constructors without fields, false and then true, as [Booleans]() is.
- An operation whose role has defining equations, addition, multiplication, power, subtraction, equality, order, quotient and remainder, is checked against them by computation for variables when it is registered: an addition must satisfy $t + \mathit{zero} = t$ and $t + \mathit{successor}(s) = \mathit{successor}(t + s)$, and a quotient and a remainder their recursion on the dividend. An operation that fails them is refused, but a quotient or a remainder is accepted and trusted, as one defined by well-founded recursion, which does not meet them by computation, has to be. The kernel trusts that an operation it does not check computes what its role says, and [TypeTheoryAxiomClosure]() names such a registration, `"Registration"`, wherever a term rests on it: an operation that computes something else makes the environment inconsistent. An axiom registered for a role computes on literals though it has no value.
- An operation computes on arguments that compute to literals, and unfolds otherwise. Powers and left shifts by $2^{24}$ or more unfold.
- An environment registers its natural numbers once. A later registration of the same *type*, *zero* and *successor* adds operations. The prelude registers [Naturals]() with [Plus](), [Subtract](), [Times]() and [Power](), and with the Boolean comparisons `"equal"` and `"lessEqual"`, through which `"naturalNumberEqualityDecidable"` and `"lessEqualDecidable"` decide literals in one step; <code>[Information]()[*env*, "NaturalNumbers"]</code> lists the operations of an environment.
- Natural numbers of your own go in an environment built on the empty one, <code>[TypeTheoryEnvironment]()[]</code>.
- In a notebook, the zero of the registered natural numbers shows as `0`, and the successor of *n* as <code>*n* + 1</code>.

## Basic Examples

The prelude registers [Naturals]() as its natural numbers, so literals are natural numbers:

```wl
TypeTheoryType[3]
```

<!-- => ℕ -->

---

Its arithmetic computes on literals with integers, at once even for large numbers:

```wl
WeakHeadNormalForm[TypeTheoryTerm[2^64 - 1]]
```

<!-- => 18446744073709551615 -->

---

Natural numbers of your own, in an environment built on the empty one, <code>[TypeTheoryEnvironment]()[]</code>, since the prelude has its own:

```wl
unary = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor]
}]
```

<!-- => TypeTheoryEnvironment summary box: 4 constants -->

Literals are of the new type:

```wl
TypeTheoryType[3, unary]
```

<!-- => Unary -->

A literal is its constructor form:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[2, unary], TypeTheoryTerm[UnarySuccessor[UnarySuccessor[UnaryZero]]]]
```

<!-- => True -->

The constructors show as numbers:

```wl
TypeTheoryTerm[UnarySuccessor[UnarySuccessor[UnaryZero]], unary]
```

<!-- => (0 + 1) + 1 -->

## Scope

Unary numbers with an addition by their recursor, not yet registered:

```wl
adding = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryDefinition[UnaryAddition, {m, n} |-> InductiveRecursor[Unary][Unary &, m, {k, r} |-> UnarySuccessor[r], n]],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor]
}]
```

<!-- => TypeTheoryEnvironment summary box: 5 constants -->

The addition computes by its recursor, one successor at a time:

```wl
NormalForm[TypeTheoryTerm[UnaryAddition[2, 3], adding]]
```

<!-- => ((2 + 1) + 1) + 1 -->

A later registration adds the addition as an operation, given alone:

```wl
registered = Append[adding, TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor, UnaryAddition]]
```

<!-- => TypeTheoryEnvironment summary box: 5 constants -->

Now it computes on literals at once, with integers:

```wl
WeakHeadNormalForm[TypeTheoryTerm[UnaryAddition[1000000000000000000000000000000, 1000000000000000000000000000000], registered]]
```

<!-- => 2000000000000000000000000000000 -->

---

Several operations at once, by their roles, here addition and multiplication:

```wl
arithmetic = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryDefinition[UnaryAddition, {m, n} |-> InductiveRecursor[Unary][Unary &, m, {k, r} |-> UnarySuccessor[r], n]],
    TypeTheoryDefinition[UnaryMultiplication, {m, n} |-> InductiveRecursor[Unary][Unary &, UnaryZero, {k, r} |-> UnaryAddition[r, m], n]],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor, <|"Addition" -> UnaryAddition, "Multiplication" -> UnaryMultiplication|>]
}]
```

<!-- => TypeTheoryEnvironment summary box: 6 constants -->

A product of two nine-digit numbers:

```wl
WeakHeadNormalForm[TypeTheoryTerm[UnaryMultiplication[123456789, 987654321], arithmetic]]
```

<!-- => 121932631112635269 -->

---

An operation added to the prelude's: the left shift, $m \cdot 2^n$, registered by the alias [Naturals]():

```wl
shifted = TypeTheoryEnvironment[{
    TypeTheoryDefinition[NaturalNumberShiftLeft, {m, n} |-> m * 2^n],
    TypeTheoryNaturalNumbers[Naturals, "zero", "successor", <|"ShiftLeft" -> NaturalNumberShiftLeft|>]
}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The shift computes on literals at once:

```wl
WeakHeadNormalForm[TypeTheoryTerm[NaturalNumberShiftLeft[3, 100], shifted]]
```

<!-- => 3802951800684688204490109616128 -->

---

An axiom registered for a role computes on literals, though it has no value. The greatest common divisor:

```wl
divisors = TypeTheoryEnvironment[{
    TypeTheoryAxiom[NaturalGCD, TypeSpecifier[{Naturals, Naturals} -> Naturals]],
    TypeTheoryNaturalNumbers[Naturals, "zero", "successor", <|"GCD" -> NaturalGCD|>]
}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The greatest common divisor of 1071 and 462:

```wl
WeakHeadNormalForm[TypeTheoryTerm[NaturalGCD[1071, 462], divisors]]
```

<!-- => 21 -->

Reflexivity proves an equation of its values:

```wl
TypeTheoryProof[NaturalGCD[12, 18] == 6, divisors, {"Reflexivity"}]
```

<!-- => Proof complete -->

---

The Boolean comparisons of the prelude compute on literals in one step:

```wl
WeakHeadNormalForm[TypeTheoryTerm["lessEqual"[10^20, 10^19]]]
```

<!-- => false -->

So `"Decide"` proves an inequation of large literals at once:

```wl
TypeTheoryProof[2^100 + 1 != 2^100, {"Decide"}]
```

<!-- => Proof complete -->

## Properties and Relations

The natural numbers of the prelude and their operations:

```wl
Information[TypeTheoryEnvironment["Prelude"], "NaturalNumbers"]
```

<!-- => <|"Type" -> ℤ_≥0, "Zero" -> "zero", "Successor" -> "successor", "Operations" -> <|"Addition" -> Plus, "Subtraction" -> Subtract, "Multiplication" -> Times, "Power" -> Power, "Equal" -> "equal", "LessEqual" -> "lessEqual"|>|> -->

---

The prelude registers them in three declarations, each adding operations:

```wl
Select[Normal[TypeTheoryEnvironment["Prelude"]], MatchQ[_TypeTheoryNaturalNumbers]]
```

<!-- => {TypeTheoryNaturalNumbers[ℤ_≥0, "zero", "successor", Association["Addition" -> Plus]], TypeTheoryNaturalNumbers[ℤ_≥0, "zero", "successor", Association["Subtraction" -> Subtract, "Multiplication" -> Times, "Power" -> Power]], TypeTheoryNaturalNumbers[ℤ_≥0, "zero", "successor", Association["Equal" -> "equal", "LessEqual" -> "lessEqual"]]} -->

---

Subtraction of natural numbers is 0 where the second is larger:

```wl
TypeTheoryProof[3 - 5 == 0, {"Reflexivity"}]
```

<!-- => Proof complete -->

---

And $0^0$ is 1:

```wl
WeakHeadNormalForm[TypeTheoryTerm[0^0]]
```

<!-- => 1 -->

## Possible Issues

A type with two constructors that are not a zero and a successor cannot be registered:

```wl
TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Bit, TypeUniverse[1], {BitZero -> Bit, BitOne -> Bit}],
    TypeTheoryNaturalNumbers[Bit, BitZero, BitOne]
}]
```

<!-- => Failure["InvalidNaturalNumbers", ...] -->

---

The prelude has its natural numbers already, so another type cannot be registered there:

```wl
TypeTheoryEnvironment[{
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor]
}]
```

<!-- => Failure["NaturalNumbersRegistered", ...] -->

---

An operation with defining equations is checked against them when it is registered. A projection is no addition, and is refused:

```wl
TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryDefinition[FirstNumber, {Typed[m, Unary], Typed[n, Unary]} |-> m],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor, <|"Addition" -> FirstNumber|>]
}]
```

<!-- => Failure["InvalidNaturalNumberOperation", ...]: t + successor[s] == successor[t + s] does not hold by computation -->

An operation without defining equations, as the greatest common divisor, the kernel trusts. Register the projection as one:

```wl
trusted = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryDefinition[FirstNumber, {Typed[m, Unary], Typed[n, Unary]} |-> m],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor, <|"GCD" -> FirstNumber|>]
}]
```

<!-- => TypeTheoryEnvironment summary box: 5 constants -->

It computes as the greatest common divisor on literals, though its definition gives its first argument:

```wl
WeakHeadNormalForm[TypeTheoryTerm[FirstNumber[2, 3], trusted]]
```

<!-- => 1 -->

The registration is a trusted assumption, which [TypeTheoryAxiomClosure]() names wherever a term rests on it:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[FirstNumber[2, 3], trusted]]
```

<!-- => <|FirstNumber -> "Registration"|> -->

---

An operation must have the type of its role:

```wl
TypeTheoryEnvironment[{TypeTheoryNaturalNumbers[Naturals, "zero", "successor", <|"Quotient" -> NaturalNumberPredecessor|>]}]
```

<!-- => Failure["InvalidNaturalNumberOperation", ...] -->

---

A role must be one of those in the table:

```wl
TypeTheoryEnvironment[{
    TypeTheoryDefinition[Halve, Typed[n, Naturals] |-> n],
    TypeTheoryNaturalNumbers[Naturals, "zero", "successor", <|"Half" -> Halve|>]
}]
```

<!-- => Failure["InvalidNaturalNumberOperation", ...] -->
