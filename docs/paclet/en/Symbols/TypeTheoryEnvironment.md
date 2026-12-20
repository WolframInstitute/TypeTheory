---
Template: Symbol
Name: TypeTheoryEnvironment
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryEnvironment
Keywords: [environment, declarations, constants, prelude, constructive, classical, kernel, theorem, axiom, definition, inductive type, library environment, integers, rationals, homotopy type theory, cubical, saved environment, compiled kernel, set theory, ZF, ZFC, Grothendieck universe, higher-order logic, Hilbert epsilon]
SeeAlso: [SetTypeTheoryEnvironment, $TypeTheoryEnvironment, TypeTheorySignature, TypeTheoryTheorem, TypeTheoryAxiom, TypeTheoryDefinition, TypeTheoryInductiveType, TypeTheoryRules, TypeTheoryRewriteRule, TypeTheoryTerm, TypeTheoryCheck, TypeTheoryTranslate]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, ThePrelude, TheIntegers, NumberTheory, Wolfram23Universality, ZermeloFraenkelSetTheory]
---

## Usage

<code>[TypeTheoryEnvironment]()[{*declaration1*, *declaration2*, ...}]</code> checks the declarations in turn and gives the default environment, the prelude unless [SetTypeTheoryEnvironment]() set another, extended with their constants.

<code>[TypeTheoryEnvironment]()[*env*, {*declaration1*, ...}]</code> gives the environment *env* extended with the declarations.

<code>[TypeTheoryEnvironment]()["*name*", {*declaration1*, ...}]</code> extends the library environment called *name*.

<code>[TypeTheoryEnvironment]()[]</code> gives the environment with no constants.

<code>[TypeTheoryEnvironment]()["Prelude"]</code> gives the prelude: classical logic, equality, the natural numbers, the Booleans, and the expressions, strings and pattern matching of the Wolfram Language.

<code>[TypeTheoryEnvironment]()["Constructive"]</code> gives the prelude without its axioms, the theorems proved from them and the Wolfram Language's expressions.

<code>[TypeTheoryEnvironment]()["HigherOrderLogic"]</code> extends the prelude with Hilbert’s $\varepsilon$ for Church’s higher-order logic. For a predicate *P* on an inhabited simple type, `"epsilon"[P]` selects an element and `"epsilonProperty"[P]` proves that it satisfies *P* whenever a witness exists. See [The Prelude](tutorial/ThePrelude).

<code>[TypeTheoryEnvironment]()["HomotopyTypeTheory"]</code> gives homotopy type theory: paths, univalence and the circle, under rules without Prop.

<code>[TypeTheoryEnvironment]()["Integers"]</code> gives the prelude with the integers, a quotient of pairs of natural numbers, and the laws of a commutative ring.

<code>[TypeTheoryEnvironment]()["Rationals"]</code> gives the integers with the rationals, a quotient of pairs of an integer and a natural number, and the laws of a field.

<code>[TypeTheoryEnvironment]()["Machine"]</code> gives the integers with the 64-bit integers of the compiler's typed entries, `"Integer64"`, as the compiler and [NumericArray]() name them, or `"MachineInteger"`, a subtype of the integers in $[-2^{63}, 2^{63})$, whose operations give `Failure["IntegerOverflow", <||>]`, the leave of a typed entry, where a result is out of range. It has the arrays typed code computes on, as the compiler's `"PackedArray"::[A, rank]`: the vectors `"PackedArray"[A, 1]`, the lists a machine holds, and the matrices `"PackedArray"[A, 2]`, which keep their columns, with Length, Part, Take, Total, ConstantArray and Partition as typed code computes them.

<code>[TypeTheoryEnvironment]()["MachineReals"]</code> gives the rationals with the machine integers and the 64-bit reals of the compiler's typed entries, `"Real64"` or `"MachineReal"`: the rationals that binary64 represents, whose operations round the exact result and leave where compiled code does. The rounding, the whole number below a rational and the square root are axioms that the Wolfram Language computes, and the specification of the rounding, `"real64ResultNearest"`, is an axiom that is a proposition.

<code>[TypeTheoryEnvironment]()["Cubical"]</code> gives cubical type theory, with paths as functions of an interval and univalence that computes, under rules without Prop.

<code>[TypeTheoryEnvironment]()["Wolfram23"]</code> gives the prelude extended with Alex Smith's chain of emulations and the zero-axiom proof that Wolfram's 2-state, 3-color Turing machine is universal (`"conjecture0Finite"`, `"decodeTM"`, `"wolfram23Universal"`).

<code>[TypeTheoryEnvironment]()["ZFC"]</code> extends the prelude with Aczel’s model of Zermelo-Fraenkel set theory with choice. A set of type `"Set"` is an equivalence class of well-founded trees, with membership [Element](). Every axiom of ZFC is a theorem proved from the prelude’s three logical axioms. The image of `"Set"` under `"liftSet"` forms one Grothendieck universe in `"LargeSet"`. See [Zermelo-Fraenkel Set Theory](tutorial/ZermeloFraenkelSetTheory).

<code>[TypeTheoryEnvironment]()["NumberTheory"]</code> extends the rationals with the Wolfram Language's functions of elementary number theory. Each overload has its own definition. The functions include [Divisible]() of natural numbers and of integers, [EvenQ]() and [OddQ]() of integers, [PrimeQ]() of integers by absolute value, [PowerMod]() with a natural exponent, [Binomial]() and [Factorial]() of natural numbers, and [GCD]() of integers, the greatest common divisor of their absolute values by Euclid's algorithm, [LCM]() of natural numbers, their product over it, which is 0 where either is 0, as Wolfram's, [DivisorSigma]()`[k, n]` of natural numbers, the sum of $d^k$ over the divisors $d$ of $n$, which is 0 at $n = 0$, where Wolfram leaves it unevaluated, [EulerPhi]() and [PrimePi]() of a natural number, the numbers of $1 \le d \le n$ coprime to $n$ and of the primes up to $n$, and [Fibonacci]() and [LucasL]() of a natural number, the terms of the sequence that steps $(a, b)$ to $(b, a + b)$ from $(0, 1)$ and from $(2, 1)$, with their recurrences as theorems, [PrimeNu]() and [PrimeOmega]() of a natural number, the numbers of the primes that divide it, distinct and with their multiplicity, 0 at 0, where Wolfram leaves them unevaluated, [SquareFreeQ]() and [PrimePowerQ]() of natural numbers and [MoebiusMu]() of a natural number, an integer, [JacobiSymbol]() and [KroneckerSymbol]() of integers, Kronecker's symbol, the Jacobi symbol of the odd part of $|n|$ by reciprocity times $(a/2)$ for each factor 2 of $n$ and $(a/-1)$ for a negative $n$, Wolfram's at every pair, [CatalanNumber]() of a natural number, `Quotient[Binomial[2 n, n], n + 1]`, [Factorial2]() of a natural number, and [Prime]() of a positive one, the least prime above the one before it, [NextPrime]() of a natural number, found by a search that Bertrand's postulate bounds, 1 at 0, where Wolfram's is unevaluated, [PartitionsP]() and [PartitionsQ]() of a natural number, the partitions into parts at most $k$, and into distinct parts at most $k$, by recursion on $k$, [CompositeQ]() of natural numbers, at least 2 and not prime, [Subfactorial]() of a natural number, the number of derangements, by $!(n + 2) = (n + 1)\,(!(n + 1) + !n)$, [BitLength]() of a natural number, its number of binary digits, and [BitAnd](), [BitOr]() and [BitXor]() of natural numbers, bit by bit from the last, [StirlingS2]() and [BellB]() of natural numbers, the partitions of $n$ things into $k$ blocks by recursion on $n$ and all the partitions of $n$ things, [StirlingS1]() of natural numbers, an integer, $(-1)^{n + k}$ times the number of the permutations of $n$ things with $k$ cycles, [CarmichaelLambda]() of a natural number, the least $m \ge 1$ with $a^m \equiv 1 \pmod n$ for every $a$ coprime to $n$, 0 at 0, and [IntegerExponent]() of natural numbers, the number of times $b$ divides $n$, Wolfram's at a positive $n$ and $b \ge 2$ and 0 at $n = 0$, where Wolfram's is `Infinity`, and [IntegerLength]() of natural numbers, the number of digits of $n$ in the base $b$, Wolfram's at every $n$ and $b \ge 2$, 0 at 0; [Fibonacci]()`[n, x]` and [LucasL]()`[n, x]` of natural numbers, the Fibonacci and the Lucas polynomials at $x$, are second meanings of [Fibonacci]() and [LucasL](), which elaboration chooses by the number of arguments, the sequence that steps $(a, b)$ to $(b, x b + a)$ from $(0, 1)$ and from $(2, x)$. [ExtendedGCD]()`[a, b]` gives the greatest common divisor of two integers and a pair of Bézout coefficients. [SquaresR]()`[d, n]` counts ordered representations of the natural number $n$ by $d$ integer squares. The count at dimension zero is 0. [MultiplicativeOrder]()`[a, m]` and [ModularInverse]()`[a, m]` of an integer $a$ and a natural modulus $m$ search the positive exponents up to $m$ and the natural residues below $m$: Wolfram's for an $a$ coprime to a positive $m$, and 0 where there is none, where Wolfram's stays unevaluated or fails. [ChineseRemainder]()`[{r1, ..., rk}, {m1, ..., mk}]` of integer residues and natural moduli is the least natural number $x$ with $x \equiv r_i \pmod{m_i}$ for each $i$, Wolfram's wherever Wolfram's has a value, and 0 at empty lists, lists of different lengths, a modulus 0 or conflicting congruences, where Wolfram's has none. A function written with them, such as `CongruentQ[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]`, is then read by [TypeTheoryFormalize]() as a definition, and a closed instance of each is decided by computation. So is a statement that every or some natural number or integer of a range $l \le k \le m$ has a property that is decided at each number, in as many steps as the range has numbers, as [TypeTheoryFormalize]() reads [AllTrue]() and [AnyTrue]() over a [Range]().

<code>[TypeTheoryEnvironment]()[*rules*]</code> gives the environment with no constants that follows the [TypeTheoryRules]() *rules*, and <code>[TypeTheoryEnvironment]()[*rules*, {*declaration1*, ...}]</code> extends it.

<code>[TypeTheoryEnvironment]()[[File]()["*file*.wxf"]]</code> and <code>[TypeTheoryEnvironment]()[[File]()["*file*.tte"]]</code> read an environment that [Export]() saved, without checking its declarations again; `.tte` files load constants and proofs lazily on demand. A `.tte` file is the format [TTE](paclet:WolframInstitute/TypeTheory/ref/format/TTE) of [Import]() and [Export](): <code>[Import]()[*file*, "TTE"]</code> reads it as well.

## Details & Options

- A declaration is one of [TypeTheoryAxiom](), [TypeTheoryDefinition](), [TypeTheoryTheorem](), [TypeTheoryInductiveType](), [TypeTheoryNaturalNumbers](), [TypeTheoryRewriteRule](), [TypeTheoryQuotients]() and [TypeTheoryCubical](). Each is checked by the kernel in the environment the declarations before it made, and the result is a new environment, or a [Failure]() for the first declaration that does not check, with none of them added. A [TypeTheoryProof]() that a [TypeTheoryTheorem]() is given without an environment runs in that environment too.
- A single declaration needs no list: <code>[TypeTheoryEnvironment]()[*declaration*]</code> and <code>[TypeTheoryEnvironment]()[*env*, *declaration*]</code> add one, and so does <code>[Append]()[*env*, *declaration*]</code>.
- The library environments are named by strings: `"Prelude"`, `"Constructive"`, `"HomotopyTypeTheory"`, `"Integers"`, `"Rationals"`, `"Machine"`, `"MachineReals"`, `"Cubical"`, `"Wolfram23"`, `"ZFC"`, `"NumberTheory"` and `"HigherOrderLogic"`, and `"WolframLanguage"` is an old name of the prelude, from when the Wolfram Language's expressions were an environment of their own. Every function that takes an environment takes its name too, as in <code>[TypeTheoryTerm]()[*term*, "Integers"]</code>, <code>[TypeTheoryProof]()[*statement*, "Integers", {...}]</code> and <code>[TypeTheoryType]()[*term*, "HomotopyTypeTheory"]</code>. Any other name gives a [Failure]() tagged `"UnknownEnvironment"` that lists the names.
- The number theory environment also defines [LiouvilleLambda]() of a natural number by the parity of the number of its prime factors counted with multiplicity, Wolfram's at a positive $n$ and 1 at 0, where Wolfram leaves it unevaluated, and [DigitCount]()`[n, b, d]` of natural numbers by counting the digits, the single digit 0 of 0 among them, Wolfram's at every $b \ge 2$ and $d < b$. The floor of a root of a natural number, `Floor[Sqrt[n]]` by Newton's iteration and `Floor[n^(1/k)]` of a degree $k \ge 3$ by bisection, is a definition too, which [TypeTheoryFormalize]() reads those idioms as.
- It also defines [CoprimeQ]() of natural numbers and of integers, [MersennePrimeExponentQ](), [PrimitiveRoot]()`[n]` and `[n, k]`, 0 where Wolfram's stays unevaluated, [NumberDigit](), [IntegerReverse]() in its three forms, [PolygonalNumber]() of integers in its two, [RamanujanTau](), [BitNot](), [BitShiftLeft](), [BitShiftRight](), [BitGet](), [BitSet](), [BitClear](), [ThueMorse](), [RudinShapiro](), [NextPrime]()`[n, k]` and [BellB]()`[n, x]`, each Wolfram's wherever Wolfram's has a value. A form with another number of arguments is a second meaning of the function, chosen by that number, and shows as the function. The functions whose values are lists are definitions too: [IntegerDigits]() in its three forms, [FromDigits]() in its two, the counts of each digit [DigitCount]()`[n]` and `[n, b]`, [Divisors](), [DivisorSum](), [FactorInteger](), [QuotientRemainder]() of natural numbers and of integers, [PrimitiveRootList](), [IntegerPartitions]()`[n]` and `[n, k]`, [PowersRepresentations]() and [FrobeniusSolve](), and the integers [EulerE](). The environment holds the rationals, so the functions whose values are fractions are definitions as well: [HarmonicNumber]()`[n]` and `[n, r]`, [BernoulliB]()`[n]` and the polynomials `[n, x]`, [FromContinuedFraction](), [FareySequence]()`[n]` and `[n, k]`, and [NumberDecompose]() of natural numbers and of integers, and a rational rounds by [Floor](), [Ceiling](), [Round](), [IntegerPart]() and [FractionalPart](), and has its [Numerator](), its [Denominator]() and its [ContinuedFraction](), all its terms or the first *n*, and its [NumberDecompose]() by rational units. Where Wolfram's function takes every integer, so does the environment's: [EulerPhi]()`[-12]` is 4, as at 12, [Fibonacci]()`[-5]` is 5, [NextPrime]()`[-5]` is -3, [Binomial]()`[-3, 2]` is 6 and [BitAnd]()`[-3, 5]` is 5, in two's complement, each a meaning for integers that an integer argument takes, while a natural number keeps the meaning for natural numbers.
- The default environment, [$TypeTheoryEnvironment](), is the environment wherever none is given: declarations without one extend it, and a [TypeTheoryTerm]() or [TypeTheoryProof]() without one is in it. It is the prelude unless [SetTypeTheoryEnvironment]() set another, and <code>[SetTypeTheoryEnvironment]()[{*declaration1*, ...}]</code> extends it and makes the result the default, so that work in one environment names it once. <code>[TypeTheoryEnvironment]()[[TypeTheoryEnvironment]()[], {*declaration1*, ...}]</code> starts from no constants instead.
- Every environment carries the rules it was started with, which say what the kernel allows and computes: the prelude follows the calculus of inductive constructions, the HoTT environment Martin-Löf type theory with rewrite rules, and the cubical environment cubical type theory. Environments made from one follow its rules, and <code>[Information]()[*env*, "Rules"]</code> gives them.
- The prelude is classical: it assumes `"propositionalExtensionality"`, `"quotientSoundness"` and `"choice"`, and proves `"functionExtensionality"` and `"excludedMiddle"` from them. Its fourth axiom, [ExpressionEvaluate](), is the evaluation of the Wolfram Language. The constructive environment has none of these, so other axioms can be declared on it with [TypeTheoryAxiom]().
- An environment never changes: adding declarations gives a new one and leaves the old one as it was.
- An environment holds its lookup argument with [SubValuesHoldAll](). A literal key takes precedence. Otherwise the argument evaluates once to give the key.
- An environment behaves like an [Association]() of its constants. [Keys]() lists their keys in declaration order, [Length]() counts them and [KeyExistsQ]() tests for a key. <code>*env*[*key*]</code> gives the declaration that introduced the constant with that key.
- In `"NumberTheory"`, each definition of an overloaded arithmetic function has a key of the form <code>[Typed]()[*symbol*, *type*]</code>. Looking up the symbol alone gives a list of the declarations in declaration order. The typed key selects one declaration by its full function type, without coercions or defaulting.
- When moving to 0.99.0, rebuild any saved extension that names the old `"NumberTheory"` base. An extension records the hash of its base and loading it against the new definitions gives `"SavedEnvironmentBaseChanged"`. A self-contained file keeps the declarations it was saved with.
- [Normal]() gives all the declarations, the prelude's included, written out exactly, so <code>[TypeTheoryEnvironment]()[[TypeTheoryEnvironment]()[[Information]()[*env*, "Rules"]], [Normal]()[*env*]]</code> rebuilds *env* on the empty environment of its rules.
- <code>[Information]()[*env*, *property*]</code> gives `"Constants"`, `"Kinds"`, `"Theorems"`, `"Axioms"`, `"Holes"`, the open theorems with their holes, `"Annotations"`, the annotation of each constant whose declaration gives one, `"RewriteRules"`, `"NaturalNumbers"`, `"Rules"`, `"Provenance"`, which says whether *env* was read from a file without checking it, and `"Signature"`, the rules, the natural numbers and each record's structural hash, with a theorem read as an axiom of its statement, which [TypeTheorySignature]() gives too. `"Properties"` lists them, and any other property gives a [Failure]().
- An environment is a handle to a store: a symbol whose definitions, its [DownValues](), hold the constants. The handle is small, so terms and proofs carry their environment with them, and a store lasts for the session. A library environment is built once a session, the first time it is asked for.
- <code>[TypeTheoryCheck]()[*env*]</code> checks every declaration of *env* again from scratch.
- <code>[TypeTheoryEnvironment]()[*env*, {*declaration1*, ...}, [Method]() -> "Compiled"]</code> adds the declarations without checking them, inductive types aside, and then checks them all at once with the compiled kernel (see [TypeTheoryCheck]()), which is faster for many declarations, as an imported library has. Where the compiled kernel cannot check them, or one does not check, the declarations are added again with each one checked, so the result is the same as without the option.
- <code>[Export]()["*file*.wxf", *env*]</code> saves *env* in a file that holds each of its terms once, and only the constants beyond the library environment it extends, such as the prelude, which it names. <code>[Export]()["*file*.tte", *env*]</code> (or `"FormatVersion" -> 3`) writes a single-file seekable lazy container whose constants, statements and trailing proof blocks are fetched on demand and verified per block by SHA-256; `"IncludeProofs" -> False` writes a statement-only cut whose stripped theorems become axioms with the same `"Signature"`, and `"Standalone" -> True` writes all constants without a base. A file reads back in a fraction of the time its declarations take to check.
- Reading a file takes its declarations as checked. The option `"Check" -> True` checks every declaration again with [TypeTheoryCheck]() as it reads the file. A file saved by a TypeTheory of another soundness epoch reads only with `"Check" -> True`. The epoch moves only when a release fixes a soundness bug or changes what saved records mean, so a file stays readable across the other releases, and under every engine of the Wolfram Language.
- A file is read without evaluating anything in it, and a file that holds anything but terms and plain data, or whose terms were changed out of order, is refused.
- The library environments are read from files saved with the paclet, so loading the paclet does not check the prelude again.

## Basic Examples

Add a theorem to the prelude, proved by computation:

```wl
arithmetic = TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The declaration of the new constant:

```wl
arithmetic[TwoPlusTwo]
```

<!-- => theorem TwoPlusTwo : 2 + 2 == 4 -->

---

A library environment by its name, here the integers:

```wl
TypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

---

Extend the integers by their name with a theorem, proved by the tactic `"Ring"`. The proof names no environment: it runs in the one the theorem goes into:

```wl
squares = TypeTheoryEnvironment["Integers", {
    TypeTheoryTheorem[SquareOfSum, TypeTheoryProof[
        ForAll[{Typed[x, Integers], Typed[y, Integers]}, (x + y)^2 == x^2 + 2 x y + y^2],
        {"Introduce"[x, y], "Ring"}
    ]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

The theorem it declares:

```wl
squares[SquareOfSum]
```

<!-- => theorem SquareOfSum : ∀_x∶ℤ ∀_y∶ℤ (x + y)^2 == (x^2 + 2 x y) + y^2 -->

---

A declaration that does not check gives a [Failure](), with the reason:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[Wrong, 2 + 2 == 5, "equalityReflexivity"[4]]}]
```

<!-- => Failure["TypeMismatch", ...]: equalityReflexivity[4] has type 4 == 4, but the expected type is 2 + 2 == 5 -->

## Scope

### Declarations

Each declaration is checked in the environment the ones before it made, so a function can recurse on a type declared just before it. Binary trees and the number of their nodes:

```wl
trees = TypeTheoryEnvironment[{
    TypeTheoryInductiveType[BinaryTree, TypeUniverse[1], {
        BinaryLeaf -> BinaryTree,
        BinaryNode -> ForAll[{Typed[left, BinaryTree], Typed[right, BinaryTree]}, BinaryTree]
    }],
    TypeTheoryDefinition[NodeCount, tree |-> InductiveRecursor[BinaryTree][Naturals &, 1, {left, right, l, r} |-> l + r + 1, tree]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 283 constants -->

A node over a leaf and a node of two leaves has five nodes:

```wl
WeakHeadNormalForm[TypeTheoryTerm[NodeCount[BinaryNode[BinaryLeaf, BinaryNode[BinaryLeaf, BinaryLeaf]]], trees]]
```

<!-- => 5 -->

---

A single declaration needs no list. Assume a natural number about which nothing is known:

```wl
mystery = TypeTheoryEnvironment[TypeTheoryAxiom[Mystery, Naturals]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

[Append]() adds one declaration, here a theorem about the axiom that holds by computation:

```wl
Append[mystery, TypeTheoryTheorem[MysteryPlusZero, Mystery + 0 == Mystery, "equalityReflexivity"[Mystery]]]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

---

An environment of only the declarations given, built on the empty environment:

```wl
bits = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
    TypeTheoryInductiveType[Bit, TypeUniverse[1], {BitZero -> Bit, BitOne -> Bit}]
}]
```

<!-- => TypeTheoryEnvironment summary box: 4 constants -->

Its constants are the type, its constructors and its recursor:

```wl
Keys[bits]
```

<!-- => {Bit, BitZero, BitOne, InductiveRecursor[Bit]} -->

---

An environment that follows other rules, Martin-Löf type theory, where a theorem may state a type:

```wl
units = TypeTheoryEnvironment[TypeTheoryRules["MartinLofTypeTheory"], {
    TypeTheoryInductiveType[Unit, TypeUniverse[1], {UnitIntroduction -> Unit}],
    TypeTheoryTheorem[UnitInhabited, Unit, UnitIntroduction]
}]
```

<!-- => TypeTheoryEnvironment summary box: 4 constants -->

The theorem states the type `Unit`:

```wl
units[UnitInhabited]
```

<!-- => theorem UnitInhabited : Unit -->

### Library environments

The constructive environment, the prelude without its axioms and the Wolfram Language's expressions:

```wl
constructive = TypeTheoryEnvironment["Constructive"]
```

<!-- => TypeTheoryEnvironment summary box: 159 constants -->

It has no axioms:

```wl
Information[constructive, "Axioms"]
```

<!-- => {} -->

---

Assume the excluded middle in the constructive environment, extended by its name:

```wl
TypeTheoryEnvironment["Constructive", {
    TypeTheoryAxiom["excludedMiddle", ForAll[{p}, p || !p]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 160 constants -->

---

Homotopy type theory, with univalence and the circle:

```wl
hott = TypeTheoryEnvironment["HomotopyTypeTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 41 constants -->

Its axioms:

```wl
Information[hott, "Axioms"]
```

<!-- => {univalence, Circle, circleBase, circleLoop, circleInduction, circleInductionLoop} -->

---

The rationals, which extend the integers:

```wl
TypeTheoryEnvironment["Rationals"]
```

<!-- => TypeTheoryEnvironment summary box: 563 constants -->

---

Look up absolute value in the number theory environment.

```wl
numbers = TypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

[Abs]() has a definition for natural numbers, one for integers and one for rationals.

```wl
numbers[Abs]
```

<!-- => {definition Abs : ℕ → ℕ := (n ∶ ℕ) ↦ n, definition Abs : ℤ → ℤ := (x ∶ ℤ) ↦ If[x < 0, -x, x], definition Abs : ℚ → ℚ := (x ∶ ℚ) ↦ If[x < 0, -x, x]} -->

Find the three keys in the same order.

```wl
Cases[Keys[numbers], Typed[Abs, _]]
```

<!-- => {Typed[Abs, NonNegativeIntegers -> NonNegativeIntegers], Typed[Abs, Integers -> Integers], Typed[Abs, Rationals -> Rationals]} -->

Use the second key to see how to compute the absolute value of an integer.

```wl
numbers[Typed[Abs, Integers -> Integers]]
```

<!-- => definition Abs : ℤ → ℤ := (x ∶ ℤ) ↦ If[x < 0, -x, x] -->

---

Cubical type theory, in which univalence computes:

```wl
TypeTheoryEnvironment["Cubical"]
```

<!-- => TypeTheoryEnvironment summary box: 34 constants -->

---

The old name `"WolframLanguage"` names the prelude, which has the expressions of the Wolfram Language:

```wl
TypeTheoryEnvironment["WolframLanguage"] === TypeTheoryEnvironment["Prelude"]
```

<!-- => True -->

### Information

The declaration of a constant of the prelude, the natural numbers:

```wl
TypeTheoryEnvironment["Prelude"][Naturals]
```

<!-- => inductive ℕ : Type | zero : ℕ | successor : ℕ → ℕ -->

---

How many constants of each kind the prelude has:

```wl
Information[TypeTheoryEnvironment["Prelude"], "Kinds"]
```

<!-- => <|"InductiveType" -> 28, "Constructor" -> 42, "Recursor" -> 29, "Definition" -> 99, "Quotient" -> 4, "Theorem" -> 72, "Axiom" -> 4|> -->

---

Its theorems, constants named by strings, each with its statement:

```wl
Take[Information[TypeTheoryEnvironment["Prelude"], "Theorems"], 3]
```

<!-- => <|"falseElimination" -> ∀_{a∶Prop} False ⇒ a, "andEliminationLeft" -> ∀_{a∶Prop} ∀_{b∶Prop} (a ∧ b) ⇒ a, "andEliminationRight" -> ∀_{a∶Prop} ∀_{b∶Prop} (a ∧ b) ⇒ b|> -->

---

Its natural numbers, which literals belong to, and the operations the kernel computes on literals:

```wl
Information[TypeTheoryEnvironment["Prelude"], "NaturalNumbers"]
```

<!-- => <|"Type" -> ℤ_≥0, "Zero" -> "zero", "Successor" -> "successor", "Operations" -> <|"Addition" -> Plus, "Subtraction" -> Subtract, "Multiplication" -> Times, "Power" -> Power, "Equal" -> "equal", "LessEqual" -> "lessEqual"|>|> -->

---

The rewrite rules of the HoTT environment, which make induction on the circle compute on its base point:

```wl
Information[TypeTheoryEnvironment["HomotopyTypeTheory"], "RewriteRules"]
```

<!-- => {circleInductionBase} -->

---

The HoTT environment follows other rules than the prelude:

```wl
Information[TypeTheoryEnvironment["HomotopyTypeTheory"], "Rules"]["Name"]
```

<!-- => "MartinLofTypeTheory" -->

---

The signature of an environment reads each theorem as an axiom of its statement, which is how the declarations after it see it. An environment with a theorem and one with an axiom of the same statement:

```wl
withAxiom = TypeTheoryEnvironment[{TypeTheoryAxiom["twoTwo", 2 + 2 == 4]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

```wl
withTheorem = TypeTheoryEnvironment[{TypeTheoryTheorem["twoTwo", 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

They have the same signature, which [TypeTheorySignature]() also gives, so a development too large to check at once can be checked as its signature, and its proofs in environments cut from it in its order, each compared with it:

```wl
Information[withTheorem, "Signature"] === Information[withAxiom, "Signature"]
```

<!-- => True -->

```wl
Keys[Information[withTheorem, "Signature"]]
```

<!-- => {"Rules", "NaturalNumbers", "Records"} -->

### Saved environments

An environment with a theorem:

```wl
arithmetic = TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Save it in a file:

```wl
file = Export[FileNameJoin[{$TemporaryDirectory, "arithmetic.wxf"}], arithmetic]
```

<!-- => File[.../arithmetic.wxf] -->

Read it back:

```wl
saved = TypeTheoryEnvironment[file]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

It has the same declarations:

```wl
Normal[saved] === Normal[arithmetic]
```

<!-- => True -->

The environment read from the file says that it was not checked:

```wl
Information[saved, "Provenance"]["Checked"]
```

<!-- => False -->

## Options

### Method

Rebuild the prelude from its declarations on the empty environment, checked at once by the compiled kernel:

```wl
TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[TypeTheoryEnvironment["Prelude"]], Method -> "Compiled"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A declaration that does not check gives the same [Failure]() as without the option:

```wl
TypeTheoryEnvironment["Integers", {TypeTheoryTheorem[Wrong, 2 + 2 == 5, "equalityReflexivity"[4]]}, Method -> "Compiled"]
```

<!-- => Failure["TypeMismatch", ...] -->

### Check

An environment saved in a file:

```wl
file = Export[FileNameJoin[{$TemporaryDirectory, "checked.wxf"}], TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]]
```

<!-- => File[.../checked.wxf] -->

`"Check" -> True` checks every declaration as it reads the file:

```wl
Information[TypeTheoryEnvironment[file, "Check" -> True], "Provenance"]["Checked"]
```

<!-- => True -->

## Properties and Relations

[HomotopyTransport]() evaluates to a term. Inside an environment lookup the symbol itself identifies the declaration.

```wl
With[{env = TypeTheoryEnvironment["HomotopyTypeTheory"]},
    {Head[HomotopyTransport], Head[env[HomotopyTransport]], KeyExistsQ[env, HomotopyTransport]}
]
```

<!-- => {TypeTheoryTerm, TypeTheoryDefinition, True} -->

---

The same spelling can denote different declarations. In homotopy type theory [TypeEquivalence]() is inductive. In cubical type theory it is defined by a dependent sum.

```wl
{Head[TypeTheoryEnvironment["HomotopyTypeTheory"][TypeEquivalence]],
 Head[TypeTheoryEnvironment["Cubical"][TypeEquivalence]]}
```

<!-- => {TypeTheoryInductiveType, TypeTheoryDefinition} -->

---

Add a theorem to the prelude:

```wl
arithmetic = TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Add an axiom to that environment:

```wl
extended = Append[arithmetic, TypeTheoryAxiom[Origin, Naturals]]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

The new environment has the axiom:

```wl
KeyExistsQ[extended, Origin]
```

<!-- => True -->

Adding a declaration leaves the old environment as it was:

```wl
KeyExistsQ[arithmetic, Origin]
```

<!-- => False -->

---

The integers extend the prelude, so every constant of the prelude is one of theirs:

```wl
SubsetQ[Keys[TypeTheoryEnvironment["Integers"]], Keys[TypeTheoryEnvironment["Prelude"]]]
```

<!-- => True -->

---

A library environment is built once a session, so its name stands for the same environment each time:

```wl
TypeTheoryEnvironment["Integers"] === TypeTheoryEnvironment["Integers"]
```

<!-- => True -->

---

Declarations without an environment extend the default one, here the integers for one computation:

```wl
Block[{$TypeTheoryEnvironment = "Integers"}, TypeTheoryEnvironment[{TypeTheoryDefinition[IntegerSquare, Typed[x, Integers] |-> x x]}]]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

---

[SetTypeTheoryEnvironment]() takes what [TypeTheoryEnvironment]() takes and makes the environment it gives the default, so the calls after it name no environment. Make the integers the default:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

Extend the default with a definition, as [TypeTheoryEnvironment]() does, and make the result the default:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[IntegerSquare, Typed[x, Integers] |-> x x]}]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

The definition is a constant of the default:

```wl
$TypeTheoryEnvironment[IntegerSquare]
```

<!-- => definition IntegerSquare : ℤ → ℤ := (x∶ℤ) ↦ x x -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Add a theorem to the prelude:

```wl
arithmetic = TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

[Normal]() gives the declarations, which rebuild the environment on the empty one:

```wl
Keys[TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[arithmetic]]] === Keys[arithmetic]
```

<!-- => True -->

[TypeTheoryCheck]() checks every declaration again from scratch:

```wl
TypeTheoryCheck[arithmetic]
```

<!-- => Success["EnvironmentChecked", ...] -->

## Possible Issues

A name of no library environment gives a [Failure]() that lists the names:

```wl
TypeTheoryEnvironment["Integer"]
```

<!-- => Failure["UnknownEnvironment", ...]: Integer is not the name of a library environment, which are {Prelude, Constructive, HomotopyTypeTheory, Integers, Rationals, Machine, MachineReals, Cubical, WolframLanguage, Wolfram23, ZFC, NumberTheory, HigherOrderLogic}. -->

---

A constant cannot be declared twice. The prelude proves the excluded middle, so the name is taken there:

```wl
TypeTheoryEnvironment[{TypeTheoryAxiom["excludedMiddle", ForAll[{p}, p || !p]]}]
```

<!-- => Failure["AlreadyDeclared", ...] -->

---

Only declarations extend an environment; a rule is not one:

```wl
TypeTheoryEnvironment[{TwoPlusTwo -> 2 + 2 == 4}]
```

<!-- => Failure["DeclarationExpected", ...] -->

---

A declaration and a literal lookup hold a name. [Keys]() evaluates the names it returns, so a constant is best named by a symbol with no value. The built-in [Red]() has one.

```wl
Keys[TypeTheoryEnvironment[TypeTheoryEnvironment[], {TypeTheoryInductiveType[Paint, TypeUniverse[1], {Red -> Paint}]}]]
```

<!-- => {Paint, RGBColor[1, 0, 0], InductiveRecursor[Paint]} -->

---

The prelude has its natural numbers already, so natural numbers of your own go in an environment built on the empty one:

```wl
TypeTheoryEnvironment[{
    TypeTheoryInductiveType[Unary, TypeUniverse[1], {UnaryZero -> Unary, UnarySuccessor -> ForAll[{Typed[n, Unary]}, Unary]}],
    TypeTheoryNaturalNumbers[Unary, UnaryZero, UnarySuccessor]
}]
```

<!-- => Failure["NaturalNumbersRegistered", ...] -->
