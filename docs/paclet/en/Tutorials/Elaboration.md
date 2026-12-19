---
Template: TechNote
Name: Elaboration
Title: 3. Elaboration
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/Elaboration
Keywords: [elaboration, type inference, implicit arguments, metavariables, universe levels, overloads, holes, compiler types, TypeSpecifier, formalization]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, InstancesAndCoercions, ThePrelude, Foundations, ProgramsAndProofs]
---

A term is written as a Wolfram Language expression: `Function[{Typed[n, Naturals]}, n + 1]` uses the built-in heads [Function](), [Typed]() and [Plus](), held so that none of them evaluates. Elaboration turns that surface term into a core term of the type theory: it resolves each name, fills in the arguments left out, decides the types and universe levels nobody wrote, and chooses between the meanings of overloaded names. The elaborator is not trusted. Everything it produces is checked again by the kernel, so a mistake in elaboration gives a [Failure](), never a false theorem.

## From Surface Term to Core Term

[TypeTheoryType]() elaborates a term and gives its type:

```wl
TypeTheoryType[Typed[n, Naturals] |-> n + 1]
```

<!-- => ℕ → ℕ -->

The type is read back into surface syntax and shown in mathematical notation, so it can be used as a term again.

## Names

A name is a variable that a binder in scope introduces, or a constant that the environment declares. `"equalityReflexivity"` is a constant of the prelude, and its argument 2 gives the type $2 = 2$:

```wl
TypeTheoryType["equalityReflexivity"[2]]
```

<!-- => 2 == 2 -->

A constant may be named by a string as well as by a symbol. The prelude's Booleans are the string-named constants `"true"` and `"false"`:

```wl
TypeTheoryType["true"]
```

<!-- => 𝔹 -->

A name that is neither a variable in scope nor a declared constant is refused:

```wl
TypeTheoryType[undeclaredName]
```

<!-- => Failure["ElaborationFailed", ...]: undeclaredName is not a term of the type theory -->

A string on its own is so the name of a constant, and one that names none is refused rather than taken for a string, as a misspelled name would be. Where a string is expected it is the string, and [FromStringLiteral]()`[s]` is the value of the type expected whose string is *s*, the string where nothing decides, even where *s* names a constant:

```wl
TypeTheoryType[FromStringLiteral["true"]]
```

<!-- => Strings -->

A symbol whose value is a [TypeTheoryTerm]() stands for that term, so terms can be built in steps:

```wl
reflexivity = TypeTheoryTerm["equalityReflexivity"[2]];
TypeTheoryType["equalitySymmetry"[reflexivity]]
```

<!-- => 2 == 2 -->

A term that carries an environment of its own keeps the meaning of that environment's constants where it is used in another: one the other does not declare is refused, not read as a string or a symbol standing for itself.

Code copied from a documentation page holds `PacletSymbol[paclet, name]` where a symbol stood, the paclet often guarded by an `If` that installs it. A term stores the symbol each `PacletSymbol` names instead, without loading or evaluating anything, so the copied code works as written:

```wl
PacletSymbol["WolframInstitute/TypeTheory", "TypeTheoryType"][PacletSymbol["WolframInstitute/TypeTheory", "TypeTheoryTerm"][PacletSymbol["WolframInstitute/TypeTheory", "NaturalNumberPredecessor"][3]]]
```

<!-- => ℕ -->

## Implicit Arguments

[Length]() takes the type of the list's elements as an implicit argument, which nobody writes. Elaboration puts a metavariable in its place, an unknown, and unification solves it from the list:

```wl
TypeTheoryType[Length[{1, 2, 3}]]
```

<!-- => ℕ -->

The elaborated term computes in the kernel:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Length[{1, 2, 3}]]]
```

<!-- => 3 -->

The arguments are elaborated in order, and a natural-number literal makes an implicit type that nothing has decided yet $\mathbb{N}$. Where an argument after it then fails, the term is elaborated once more with the literal waiting for the arguments after it. In [If]()`[n == 0, 1, 2 n]` of an integer $n$, the type is decided by `2 n`, and the function gives integers:

```wl
TypeTheoryType[Typed[n, Integers] |-> If[n == 0, 1, 2 n], "Integers"]
```

<!-- => ℤ → ℤ -->

A literal that nothing after it decides is a natural number, and a term that elaborates in order keeps that elaboration:

```wl
TypeTheoryType[Typed[n, Integers] |-> If[n == 0, 1, 2], "Integers"]
```

<!-- => ℤ → ℕ -->

Any argument that decides such a type waits in the same way where a later argument of that type fails it. In `If[n >= 3, n - 3, -1]` of a natural number $n$, the first branch decides $\mathbb{N}$, which $-1$ fails; elaborated once more, $-1$ decides $\mathbb{Z}$ and $n - 3$ is coerced to it:

```wl
TypeTheoryType[Typed[n, NonNegativeIntegers] |-> If[n >= 3, n - 3, -1], "Integers"]
```

<!-- => ℕ → ℤ -->

An implicit argument can be given all the same, by its name or in its place. Vectors are lists indexed by their length, and `"push"` takes the type of the elements and the length of the rest implicitly. The examples below use them, so add them to the default environment:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryInductiveType[Vector, ForAll[{Typed[A, TypeUniverse[1]], Typed[n, Naturals]}, TypeUniverse[1]], {
        "empty" -> ForAll[{TypedImplicit[A, TypeUniverse[1]]}, Vector[A, 0]],
        "push" -> ForAll[{TypedImplicit[A, TypeUniverse[1]], TypedImplicit[n, Naturals], Typed[x, A], Typed[rest, Vector[A, n]]}, Vector[A, n + 1]]
    }]
}]
```

<!-- => TypeTheoryEnvironment summary box: 282 constants -->

A rule gives the argument of that name, as an option is given: after the arguments in order, which fill the explicit binders:

```wl
TypeTheoryType[TypeTheoryTerm["push"[7, "empty", n -> 0]]]
```

<!-- => Vector[ℕ, 0 + 1] -->

Where the arguments are more than the explicit binders take, they fill every binder in order, the implicit ones too:

```wl
TypeTheoryType[TypeTheoryTerm["push"[Naturals, 0, 7, "empty"]]]
```

<!-- => Vector[ℕ, 0 + 1] -->

What is given is checked like any argument: the empty vector has length 0, not 5:

```wl
TypeTheoryType[TypeTheoryTerm["push"[7, "empty", n -> 5]]]
```

<!-- => Failure["TypeMismatch", ...] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

A rule before an argument in order is an argument in order itself, not a name. The usual reading comes first, so nothing that elaborates without these changes its meaning. A rule that is an argument of its own stays one: for a type constructor whose binder is called `a`, `Boxed[a -> b]` is still the boxes of functions from `a` to `b`. `name :> value` is no type, so it names the argument there, and is the form to write where the two could be confused. A rule where an expression is expected, as in the details of a [Failure](), stays a rule. `Construct[f, a, ...]` gives every argument in order and nothing else, the exact form that `Normal` writes an environment's declarations in.

## Lists, Sequences and Their Types

`List` and `Sequence` are each a type and its elements, as the Wolfram Language writes both with one head. Where a type is expected, as the type of a binder, `{A}` is the type of the lists of `A`, and `Sequence[A, B]` the type of the sequences of an `A` and a `B`; elsewhere `{a, b}` is a list and `Sequence[a, b]` a sequence. In a term on its own, where nothing decides, the elements do, elaborated once: types make the type, so a type that [TypeTheoryType]() gives reads back as itself:

```wl
{TypeTheoryType[{1, 2}], TypeTheoryType[{Naturals}]}
```

<!-- => {{ℕ}, Type} -->

A function of the type theory is curried: `f[a, b]` is `f[a][b]`, each argument filling the next binder. A Wolfram Language function is applied to a sequence instead, `f[a, b]` giving `f` the sequence of `a` and `b`, so a binder of a type `Sequence[...]` takes the arguments that are left as one `Sequence`. One argument that is a sequence already, as the tail of `"sequencePrepend"`, is the sequence itself; it is elaborated once, and its type tells which. Here [Block]() makes the prelude with a function `sum` of a sequence the default for one comparison:

```wl
Block[{$TypeTheoryEnvironment = TypeTheoryEnvironment[{TypeTheoryAxiom[sum, Sequence[Naturals, Naturals] -> Naturals]}]},
    DefinitionallyEqualQ[TypeTheoryTerm[sum[1, 2]], TypeTheoryTerm[sum[Sequence[1, 2]]]]
]
```

<!-- => True -->

A sequence of any number of elements of one type is of the type `A...`, as the pattern `p...` takes any number of expressions, and is written held, `Unevaluated[a, b, ...]`, as the Wolfram Language holds the arguments it passes on, and shown in brackets, `[a, b, ...]`. The last explicit binder of a function, if its type is `A...`, takes the arguments that are left as one sequence, each an `A` or a sequence spliced in, a variable of that type, `Unevaluated[...]`, or `Sequence @@ l` of a list; a binder of that type before others takes one argument, as any binder does, so a recursor's case of type `A...` is no sequence of the arguments after it. The Wolfram Language's own [Construct]() is applied so, `Construct[h, a, b]` building the expression `h[a, b]`:

```wl
{TypeTheoryType[Construct], NormalForm[TypeTheoryTerm[Construct[f, 1, Unevaluated[2, 3]]]]}
```

<!-- => {Expressions → Expressions... → Expressions, f[1, 2, 3]} -->

An expression is written as the Wolfram Language writes it. Where an expression is expected, or no type is, a function applied to an expression where it takes a number is that expression, as the Wolfram Language leaves `Plus[a, 2]` as it is: `a + b c` is an expression, and `1 + 2` is still the natural number 3. As the whole term of a query, a head that names nothing applied to arguments is an expression too. Inside a term, as in the value of a declaration, it is one where it is applied to an expression, as `f[x]` of a variable `x` of expressions, and an error where it is applied to numbers alone, as a misspelled name, or the name being defined, most often is; a lone symbol that names nothing is an error anywhere. `Unevaluated` of one expression, where an expression is expected or the type is still to be decided, is that expression itself, nothing in it elaborated as a term, as the Wolfram Language passes an argument on unevaluated: `Unevaluated[1 + 2]` is the expression `1 + 2`, where `1 + 2` alone is the natural number 3. Among the arguments it is one argument, so `Construct[f, 1 + 2, Unevaluated[1 + 2]]` is `f[3, 1 + 2]`, and where a term of another type is expected it is the term itself; of none or several expressions it is a sequence. It is the only head that quotes; [HoldForm]() is a head as any other. [TypeTheoryType]() and [TypeTheoryProof]() keep an `Unevaluated` they are given, as functions with the attribute [HoldAllComplete]() do:

```wl
TypeTheoryType[Unevaluated[1 + 2]]
```

<!-- => Expressions -->

Where the arguments run out at such a binder, it takes the empty sequence, as `f[x_, rest___]` matches `f[a]`: [Missing]()`["NotAvailable"]` is a missing value with no details.

A bare arrow has one domain, so `{A} -> B` is a function of lists of `A`; a function of several arguments is curried, `A -> B -> C`, of a sequence, `Sequence[A, B] -> C`, of any number of arguments, `A... -> C`, or written as the compiler writes it, `TypeSpecifier[{A, B} -> C]`.

## Binders Without Types

A variable written without a type gets a metavariable for its type, solved by the uses of the variable. Here $x + 0$ makes $x$ a natural number, and the statement is a proposition:

```wl
TypeTheoryType[ForAll[{x}, x + 0 == x]]
```

<!-- => Prop -->

Where nothing decides the type, it is asked for by name:

```wl
TypeTheoryType[ForAll[{a}, a == a]]
```

<!-- => Failure["ElaborationFailed", ...]: The type of the variable a is needed: write Typed[x, type]. -->

A condition [Element]()`[x, A]` of a quantifier gives the type as the Wolfram Language writes a domain, here the integers', whose `<` the statement then uses; `Element[x | y, A]` and `Element[{x, y}, A]` type several variables, and the rest of a condition stays one:

```wl
TypeTheoryType[ForAll[n, n \[Element] Integers, n < 2 n], "Integers"]
```

<!-- => Prop -->

Where the environment declares [Element]() itself, as `"ZFC"` declares the membership of sets, the condition is a statement of that membership.

A variable of a function takes its type from the type expected, where there is one: a function checked against a function type, a function applied to an argument, the motive and the cases of a recursor, whose type gives theirs. The term a recursor eliminates fixes the type of the variable it is, so doubling by recursion writes no type at all:

```wl
TypeTheoryType[n |-> InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> r + 2, n]]
```

<!-- => ℕ → ℕ -->

A pure function of slots, `body &`, takes as many arguments as the type expected takes, and at least as many as the highest slot it uses: `Naturals &` above is the motive that takes a natural number to ℕ, and the case of a successor, of the number and the value before it, can be written `#2 + 2 &`:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[Naturals][Naturals &, 0, #2 + 2 &, 5]]]
```

<!-- => 10 -->

## Universe Levels

A variable whose type is a sort, but whose level nothing decides, gets the level that the declaration allows. A theorem's statement is a proposition where it can be, so `p` here is a proposition:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[SelfImplication, ForAll[{p}, p \[Implies] p], {p, h} |-> h]}][SelfImplication]
```

<!-- => theorem SelfImplication : ∀_p∶Prop p ⇒ p -->

A level still undecided becomes a universe parameter of the declaration, `"u_1"`:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem[SelfEquality, ForAll[{A, Typed[y, A]}, y == y], {A, y} |-> "equalityReflexivity"[y]]}][SelfEquality]
```

<!-- => theorem SelfEquality : ∀_A∶Sort u_1 ∀_y∶A y == y -->

A term on its own has no universe parameters, so an undecided level there is that of Type:

```wl
TypeTheoryType[a |-> Function[Typed[z, a], z]]
```

<!-- => ∀_a∶Type a → a -->

## Overloaded Names

[True](), [False](), [Not](), [And]() and [Or]() are the propositions and also the operations of the Booleans. The type that is expected decides:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Typed[True && False, Booleans]]]
```

<!-- => false -->

Where nothing decides, elaboration says so instead of guessing:

```wl
TypeTheoryType[True && False]
```

<!-- => Failure["Ambiguous", ...]: say which with Typed[True && False, TypeUniverse[0]] or Typed[True && False, Booleans] -->

[Length](), [Lookup](), [Keys](), [Values]() and [KeyExistsQ]() have a meaning for associations beside their own, and the types of the arguments decide; where nothing decides, a name takes its own meaning, of lists or of expressions, as an arithmetic operation takes that of the natural numbers:

```wl
TypeTheoryType[Typed[stock, Association[Strings, Naturals]] |-> Length[stock] + Length[Keys[stock]]]
```

<!-- => Association[Strings, ℕ] → ℕ -->

In <code>[TypeTheoryEnvironment]()["NumberTheory"]</code>, [Fibonacci]() and [LucasL]() are the sequences with one argument and the polynomials with two, and the number of arguments decides. The polynomial $F_5(x) = x^4 + 3 x^2 + 1$ at $x = 2$ is $29$, the fifth Pell number:

```wl
NormalForm[TypeTheoryTerm[{Fibonacci[5], Fibonacci[5, 2]}, "NumberTheory"]]
```

<!-- => {5, 29} -->

A function there that Wolfram defines at every integer, as [Binomial]() or [EulerPhi](), also has a meaning for integers, and the types of the arguments decide again: a variable of [Integers]() takes the meaning for integers. A numeral fits either, and where nothing decides, a name takes the first of its meanings that fits, so a natural numeral takes the meaning for natural numbers and a negative one the meaning for integers. A meaning whose value is coerced to the type expected fits too, as [GCD]() of integers, a natural number, in a sum of integers:

```wl
{TypeTheoryType[Binomial[5, 2], "NumberTheory"], TypeTheoryType[Typed[x, Integers] |-> Binomial[x, 2], "NumberTheory"], TypeTheoryType[Binomial[-3, 2], "NumberTheory"], TypeTheoryType[Typed[x, Integers] |-> x + GCD[x, 4], "NumberTheory"]}
```

<!-- => {ℕ, ℤ → ℤ, ℤ, ℤ → ℤ} -->

Instance arguments, found among the instances of a class, and coercions, inserted where a term has another type than the one expected, are [Instances and Coercions](paclet:WolframInstitute/TypeTheory/tutorial/InstancesAndCoercions).

[TypeTheoryDetermine]() uses the same instance search to ask whether a proposition has a [Decidable]() instance. It keeps the universe parameters of the statement in scope. Equality of natural numbers can be decided for each $n$, while a proof that $0+n=n$ for every $n$ can require induction.

## Sums, Failures and Associations

The Wolfram Language writes a type of values of either kind as the pattern of either, `A | B`, and elaboration reads it as the sum [DisjointUnionType]()`[A, B]`. Where a sum is expected, a term of one side is injected, with `"left"` or `"right"` by its type, as a coercion is put in; a literal whose meaning depends on the type expected, a string or a symbol that names nothing, is a value of the first side that takes it:

```wl
NormalForm[TypeTheoryTerm[Typed[{2, "two"}, {Naturals | Strings}]]]
```

<!-- => {"left"[2] ∶ ℕ | Strings, "right"["two"]} -->

[Enclose]() and [Confirm]() are written with `"confirmBind"`, the bind of `A | Failure`. Each `Confirm[e]` of the body that no binder or inner `Enclose` holds is taken out, in the order the Wolfram Language evaluates them, the head first, then the arguments from the left, and the rest of the body continues with its value:

```wl
DefinitionallyEqualQ[
    TypeTheoryTerm[{Typed[a, Naturals | Failure], Typed[b, Naturals | Failure]} |-> Enclose[Confirm[a] + Confirm[b]]],
    TypeTheoryTerm[{Typed[a, Naturals | Failure], Typed[b, Naturals | Failure]} |->
        "confirmBind"[a, x |-> "confirmBind"[b, y |-> "left"[x + y]]]
    ]
]
```

<!-- => True -->

An association `<|k -> v, ...|>` is its keys put in one after another with `"associationInsert"`, from the empty association, so its types are those of its keys and values. Where an expression is expected, as in the details of a failure, an association, a [Failure]() and a [Missing]() are the expressions they write:

```wl
TypeTheoryType[Failure["NotFound", <|"Key" -> "plums", "Reason" -> Missing["KeyAbsent", "plums"]|>]]
```

<!-- => Failure -->

## The Parts of a Structure

A structure is an inductive type with one constructor, as a pair, a conjunction or a [Subtype](), and a value of it has a part for each field of the constructor. A part is written by the name of its field, which is the name of the field's binder in the constructor's type, or by its index:

```wl
TypeTheoryType[Typed[p, CartesianProductType[Naturals, Booleans]] |-> p["second"]]
```

<!-- => ℕ × 𝔹 → 𝔹 -->

A structure is no function, so where the head of an application is of a structure and its argument a string, elaboration reads the string as the name of a part. `p["second"]`, `p[["second"]]` and `p[[2]]` are one term, the part by its index. A term shows its parts by their names, in the brackets of a part, `h〚right〛`: an output shows a string without its quotes, and `h[right]` would look like an application:

```wl
NormalForm[TypeTheoryTerm[Typed[h, 2 == 2 && 3 == 3] |-> "andIntroduction"[h[[2]], h[[1]]]]]
```

<!-- => (h ∶ 2 == 2 ∧ 3 == 3) ↦ andIntroduction[h〚"right"〛, h〚"left"〛] -->

The names are how a term is written and shown, and no part of it: two environments whose constructors name their fields differently hold the same terms. A field whose binder has no name, as those of a constructor written with arrows, or whose name another field has too, is read and shown by its index. A name no part has is a [Failure]() that lists the names there are:

```wl
TypeTheoryType[Typed[p, CartesianProductType[Naturals, Booleans]] |-> p["third"]]
```

<!-- => Failure["ElaborationFailed", ...] -->

The element of a [Subtype]() has a second name, that of its predicate's variable. A machine integer is an integer in the range of 64 bits, and the range is declared as a predicate of `integer`, so the integer of a machine integer `n` is `n["integer"]`, and its proof is of the range of that integer: A machine real, of `"MachineReals"`, is likewise a rational that binary64 represents, and `x["rational"]` is its value.

```wl
TypeTheoryType[Typed[n, "Integer64"] |-> n["proof"], "Machine"]
```

<!-- => ∀_n∶Integer64 integer64Range[n〚"integer"〛] -->

A field's own name comes first: where a predicate's variable is called as a field is, the name is the field's.

Where its base type is expected, an element of a subtype stands for its element, and elaboration writes the part. With $m$ a positive natural number, `m + 1` is `m〚element〛 + 1`, and where an integer is expected, the natural number of $m$ is cast to one:

```wl
NormalForm[TypeTheoryTerm[Typed[m, Subtype[Typed[k, Naturals] |-> k > 0]] |-> m + 1]]
```

<!-- => (m ∶ {k ∶ ℕ /; 1 <= k}) ↦ m〚element〛 + 1 -->

Where a subtype of the natural numbers is expected, a natural-number literal is the element whose proof is the decision of the condition:

```wl
NormalForm[TypeTheoryTerm[Typed[5, Subtype[Typed[k, Naturals] |-> k > 0]]]]
```

<!-- => subtype[5, decideSoundness[equalityReflexivity[true]]] ∶ {k ∶ ℕ /; k > 0} -->

A literal outside the subtype or a variable of the natural numbers fails. The failure names the expected subtype.

```wl
TypeTheoryType[Typed[0, Subtype[Typed[k, Naturals] |-> k > 0]]]
```

<!-- => Failure["TypeMismatch", ...] -->

A list of integer literals gets its proof the same way. The expected subtype supplies the element type before the list is read, so the entry $1$ is an integer like $-3$, and the proof that the list is nonempty is the decision of its length. The lists of integers come with the integers, and the term is shown as elaborated, since the normal form of an integer is its class of pairs of natural numbers:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

```wl
TypeTheoryTerm[Typed[{1, -3}, Subtype[Typed[v, {Integers}] |-> Length[v] > 0]]]
```

<!-- => {1, -3} ∶ {v ∶ {ℤ} /; Length[v] > 0} -->

The empty list fails the condition, and a list with a variable entry needs its proof written out:

```wl
TypeTheoryType[Typed[{}, Subtype[Typed[v, {Integers}] |-> Length[v] > 0]]]
```

<!-- => Failure["TypeMismatch", ...] -->

Signed integer literals and fractions work at subtypes of the integers and rationals. A fraction is read at the rational base before the condition is checked. For example, $8/3$ is nonnegative.

```wl
SetTypeTheoryEnvironment["Rationals"]
```

<!-- => TypeTheoryEnvironment summary box: 563 constants -->

```wl
TypeTheoryTerm[Typed[8/3, Subtype[Typed[q, Rationals] |-> q >= 0]]]
```

<!-- => 8/3 ∶ {q ∶ ℚ /; q >= 0} -->

A list can have fractions as entries when its element type is [Rationals]().

```wl
TypeTheoryTerm[Typed[{-1/2, 3/2}, Subtype[Typed[v, {Rationals}] |-> Length[v] == 2]]]
```

<!-- => {-1/2, 3/2} ∶ {v ∶ {ℚ} /; Length[v] == 2} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

The same conversions apply in a theorem declaration. A literal can be passed as an integer or as a positive natural number even when all parameters are explicit. [Construct]() supplies the arguments exactly as written. See [TypeTheoryTheorem]() for an example.

## Holes

A proof can leave a part for later with [TypeTheoryHole](). The kernel checks the rest, and the hole is recorded, never taken for a proof:

```wl
later = TypeTheoryEnvironment[{TypeTheoryTheorem[Later, ForAll[{k}, k + 0 == k], TypeTheoryHole["by induction"]]}];
Information[TypeTheoryTerm[Later, later], "Holes"]
```

<!-- => <|Later -> {<|"Hole" -> TypeTheoryHole[Later, 1], "Statement" -> ∀_k∶ℕ k + 0 == k, "Annotation" -> <|"Citation" -> "by induction"|>|>}|> -->

## Formalizing Wolfram Language Definitions

[TypeTheoryFormalize]() applies elaboration to the definitions of a Wolfram Language function. The compiler of the WolframKernel project reads the definitions, their left sides as match programs and their right sides as Core, and each definition that fits a shape the type theory has becomes a term: a single definition, structural recursion on a list or on a natural number, a recursion by an argument that decreases at every call, conditions and [If](), literal arguments as the conditions that the arguments are those values, and the branching that is an [If]() in the type theory, [Which](), [Max](), [Min]() and [Abs](). Elaboration then types the term. The examples here are on the integers, so make them the default environment, the one [TypeTheoryFormalize]() reads a function in when it is given none:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

A function on integers is a definition that computes:

```wl
square[x_Integer] := x^2 + 1;
TypeTheoryFormalize[square]
```

<!-- => {definition square := (x ∶ ℤ) ↦ x^2 + 1} -->

A function of strings is typed the same way, over [Strings](), the type of the strings, each string literal a constant of it:

```wl
greeting[s_] := StringJoin["Hello, ", s];
TypeTheoryType[greeting, TypeTheoryEnvironment[TypeTheoryFormalize[greeting]]]
```

<!-- => Strings → Strings -->

A function whose definitions do not fit, here because [Framed]() has no signature, is an axiom that the Wolfram Language computes and the kernel never runs:

```wl
framed[x_] := Framed[x];
Last[TypeTheoryFormalize[framed]]
```

<!-- => axiom framed : Expressions → Expressions -->

The axiom keeps the reason in its annotation, which [Information]() lists for an environment:

```wl
Information[TypeTheoryEnvironment[TypeTheoryFormalize[framed]], "Annotations"]
```

<!-- => <|framed -> <|"NotRead" -> "Call", "Message" -> "It calls Framed, which has no meaning in the environment."|>|> -->

A predicate is read as a proposition. A condition that bounds an integer argument from below, a pattern test among them, is the argument's type, as a mathematician would write $m \in \mathbb{Z}_{>0}$: the subtype of the natural numbers where it holds, whose natural number the body reads as its part `m[["m"]]`, shown `m〚"m"〛`. Other conditions, and a definition for any arguments after them, are the conjunction of the conditions with its body; `&&` and `||` are the connectives, and `===` of two values is equality:

```wl
congruent[a_Integer, b_Integer, m_Integer?Positive] := Mod[a - b, m] == 0;
congruent[___] := False;
TypeTheoryFormalize[congruent]
```

<!-- => {definition congruent := (a ∶ ℤ) (b ∶ ℤ) (m ∶ {m ∶ ℕ /; m > 0}) ↦ Mod[a - b, m〚"m"〛] == 0} -->

A pattern test `NonNegative` of an integer says that the argument is a natural number:

```wl
squared[n_Integer?NonNegative] := n^2;
TypeTheoryFormalize[squared]
```

<!-- => {definition squared := (n ∶ ℕ) ↦ n^2} -->

Without the test, `n_Integer` is an integer whatever the body does with it, since Wolfram calls the function with any integer. A body that takes it as a natural number, as [Factorial]() of <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> does, Wolfram's factorial of a negative integer being no integer, makes no definition, and the axiom's reason says how to write one: with the pattern test, or with the type given as `"Type"`, which decides the arguments over their heads:

```wl
integerArgumentFactorial[n_Integer] := n!;
Information[TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[integerArgumentFactorial, "NumberTheory"]], "Annotations"]
```

<!-- => <|integerArgumentFactorial -> <|"NotRead" -> "Type", "Message" -> "n is an integer (n_Integer), and the body takes it as a natural number: write n_Integer?NonNegative, or give "Type" -> NonNegativeIntegers -> NonNegativeIntegers."|>|> -->

A condition before the call that bounds $n$ below by a natural number, as $n \ge 0$ does, makes it a natural number there. The call takes its natural part, which is $n$ where the condition holds, an idiom of natural numbers, as `IntegerQ[Sqrt[n]]`, is read there as whether the integer square root squared is $n$, and the function is a definition of the integers:

```wl
squareIntegerQ[n_Integer] := n >= 0 && IntegerQ[Sqrt[n]];
TypeTheoryFormalize[squareIntegerQ, "NumberTheory"]
```

<!-- => {definition squareIntegerQ := (n ∶ ℤ) ↦ (n ≥ 0 ∧ Floor[Sqrt[integerNormalPair[n]〚1〛]]^2 == n)} -->

It decides as Wolfram's does, false at $-4$:

```wl
NormalForm[TypeTheoryTerm[DecideProposition[squareIntegerQ[-4]], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[squareIntegerQ, "NumberTheory"]]]]
```

<!-- => false -->

A type can restrict a list pattern to the element type used in the body. Here [Unitize]() replaces each nonzero integer by 1. The recursion on the list adds those ones.

```wl
nonzeroEntries[entries_List] := Total[Unitize[entries]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[nonzeroEntries, "Type" -> {Integers} -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box -->

Count the nonzero entries even when the first entry is positive.

```wl
NormalForm[TypeTheoryTerm[nonzeroEntries[{3, 0, -2}]]]
```

<!-- => 2 -->

On a list of integers, [MemberQ]() compares each entry to an integer. A pattern in the second argument would require a pattern matcher.

```wl
containsEntry[a_Integer, v : {___Integer}] := MemberQ[v, a];
SetTypeTheoryEnvironment[TypeTheoryFormalize[containsEntry]]
```

<!-- => TypeTheoryEnvironment summary box -->

The sign is part of the value. The empty list contains no entry.

```wl
TypeTheoryProof[containsEntry[-2, {1, -2}] && ! containsEntry[2, {1, -2}] && ! containsEntry[0, {}],
    {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

Count each integer at its last occurrence. The count equals the length of the list exactly when [DuplicateFreeQ]() holds. For a positive modulus, the same count applied to the remainders gives the number of distinct residue classes. For example, $-1$ and $2$ represent the same class modulo 3. Modulo 4 they represent two different classes, even if $-1$ occurs twice.

```wl
classCount[v : {___Integer}, m_Integer?Positive] := Length[Union[Mod[v, m]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[classCount]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
TypeTheoryProof[classCount[{-1, 2}, 3] == 1 && classCount[{-1, 2, -1}, 4] == 2, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

The sum of squared differences remembers the preceding entry. The first entry contributes nothing. This gives zero both for a singleton and for an empty list.

```wl
squaredSteps[v : {___Integer}] := Total[Differences[v]^2];
SetTypeTheoryEnvironment[TypeTheoryFormalize[squaredSteps]]
```

<!-- => TypeTheoryEnvironment summary box -->

The steps from 2 to $-5$ and from $-5$ to $-2$ contribute $49+9$.

```wl
NormalForm[TypeTheoryTerm[squaredSteps[{2, -5, -2}]]]
```

<!-- => 58 -->

A positive power can be summed even when an entry is zero. A pattern with a double blank gives the list a positive length.

```wl
powerTotal[k_Integer?Positive, v : {__Integer}] := Total[v^k];
SetTypeTheoryEnvironment[TypeTheoryFormalize[powerTotal]]
```

<!-- => TypeTheoryEnvironment summary box -->

An odd power preserves the signs of the entries.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[powerTotal[3, {-4, 2, 0}] == -56]]]
```

<!-- => "true" -->

A difference of natural numbers is their subtraction, which stops at 0, only where a condition around it says that it is not negative, as $y - x$ where $x \le y$. Anywhere else it is the integers' difference, as Wolfram computes it, so that $n - 5 = 0$ is false at 3:

```wl
offByFive[n_Integer?NonNegative] := If[n - 5 == 0, 0, 1];
WeakHeadNormalForm[TypeTheoryTerm[offByFive[3], TypeTheoryEnvironment[TypeTheoryFormalize[offByFive]]]]
```

<!-- => 1 -->

A recursion on a natural number is a definition by the recursor of the natural numbers. It may be written as two definitions, `f[0]` and `f[n_]` calling `f` on `n - 1`, or as one whose body is an [If]() on whether $n$ is 0, as here; a body `f[n] = value`, which remembers the value it computes, is read as the value. Values at $0, \ldots, c - 1$ and a definition from the $c$ values before, as the Fibonacci numbers are defined, are the recursion of $c$ consecutive values, kept as pairs. A step that subtracts, as Sylvester's $s(n) = s(n - 1)^2 - s(n - 1) + 1$, makes the results integers, though the value at 0 is a natural number. A call on $n - 1$ that changes the other arguments, as Pascal's rule $\binom{n}{k} = \binom{n - 1}{k - 1} + \binom{n - 1}{k}$ does, makes the value at each $n$ a function of them, and a literal at another argument is a condition of its case, as in Pascal's rule commonly written, `b[n_, 0] := 1` before `b[0, k_] := 0`. The kernel computes the definition, $\sum_{k=1}^{10} k = 55$:

```wl
countdownSum[n_Integer?NonNegative] := countdownSum[n] = If[n == 0, 0, n + countdownSum[n - 1]];
WeakHeadNormalForm[TypeTheoryTerm[countdownSum[10], TypeTheoryEnvironment[TypeTheoryFormalize[countdownSum]]]]
```

<!-- => 55 -->

A [Sum]() over a range of natural numbers is the recursion on its bound that adds the body at each step, as $\sum_{k=0}^{n} k^2$ is defined, and a [Product]() the one that starts from 1 and multiplies; a bound of the integers is the recursion at $\max(n, 0)$, the sum below 0 being empty, as in Wolfram:

```wl
sumOfSquares[n_Integer?NonNegative] := Sum[k^2, {k, 0, n}];
TypeTheoryFormalize[sumOfSquares]
```

<!-- => {definition sumOfSquares := (n ∶ ℕ) ↦ ...} -->

[AllTrue]() of a predicate over a [Range](), which the compiler runs as a loop, is the proposition that every number of the range has it, and [AnyTrue]() that some number has:

```wl
trialDivisionPrimeQ[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]];
TypeTheoryFormalize[trialDivisionPrimeQ]
```

<!-- => {definition trialDivisionPrimeQ := (n ∶ ℤ) ↦ (n > 1 ∧ ∀_{d∶ℤ} (2 ≤ d ∧ d ≤ n - 1) ⇒ Mod[n, d] ≠ 0)} -->

When the step of [Range]() is a fixed nonzero integer, the predicate only concerns values congruent to the starting point modulo the absolute step. For example, `Range[5, 0, -2]` takes the odd values $5,3,1$. Descending reverses the bounds and keeps the same starting point for the congruence.

A quantifier can also range over the prime factors or exponents returned by a helper. If the helper returns an empty list at 1, [AllTrue]() and [NoneTrue]() are true there and [AnyTrue]() is false. This lets a predicate express that 1 has no prime factors.

A quantifier inside the predicate of another is a proposition inside the other's. A number $n$ is a sum of two squares where some $a$ and $b$ with $0 \le a \le b \le n$ have $a^2 + b^2 = n$; both are natural numbers, since their ranges start at natural numbers and the predicates take no differences:

```wl
sumOfTwoSquaresQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], Function[a, AnyTrue[Range[a, n], Function[b, a^2 + b^2 == n]]]];
TypeTheoryFormalize[sumOfTwoSquaresQ]
```

<!-- => {definition sumOfTwoSquaresQ := (n ∶ ℕ) ↦ ∃_{a∶ℕ} (0 ≤ a ∧ a ≤ n ∧ ∃_{b∶ℕ} (a ≤ b ∧ b ≤ n ∧ a^2 + b^2 = n))} -->

The number theory environment decides a statement over a range of natural numbers or of integers by the decision of its property at each number, which elaboration finds under the quantifier's binder, so [DecideProposition]() computes the reading as Wolfram does, 5 and 13 sums of two squares and 7 not:

```wl
With[{environment = TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[sumOfTwoSquaresQ, "NumberTheory"]]},
    Map[Function[n, NormalForm[TypeTheoryTerm[DecideProposition[sumOfTwoSquaresQ[n]], environment]]], {5, 7, 13}]
]
```

<!-- => {true, false, true} -->

A recursion of none of these shapes is read through fuel where an argument decreases at every call, as [TypeTheoryTermination]() proves in the environment. The fuel is a recursion on a natural number, taken at one more than that argument: each call lowers the argument by at least 1, so the fuel never runs out. Euclid's algorithm decreases its second argument, $a \bmod b < b$ where $b \ne 0$, which the number theory environment proves. Both arguments are then natural numbers:

```wl
gcdByRemainders[a_, 0] := a;
gcdByRemainders[a_, b_] := gcdByRemainders[b, Mod[a, b]];
TypeTheoryType[gcdByRemainders, TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[gcdByRemainders, "NumberTheory"]]]
```

<!-- => ℕ → ℕ → ℕ -->

The definitions need not end in one that matches every argument. The sum of the decimal digits has a definition at 0 and one at every positive number, which together cover the natural numbers, as [Resolve]() decides over the integers; the second is read under its condition, and the sum computes as Wolfram's does:

```wl
digitTotal[0] = 0;
digitTotal[n_Integer?Positive] := Mod[n, 10] + digitTotal[Quotient[n, 10]];
NormalForm[TypeTheoryTerm[digitTotal[1234], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[digitTotal, "NumberTheory"]]]]
```

<!-- => 10 -->

The definitions may take only the positive numbers, where every call keeps its argument positive. The 2-adic valuation, the exponent of 2 in $n$, calls itself at $\lfloor n/2 \rfloor$ where $n$ is even, which is at least 1 there, as the environment proves; $2^3$ divides 24 and $2^4$ does not:

```wl
twoAdicValuation[n_Integer?Positive] := If[OddQ[n], 0, 1 + twoAdicValuation[Quotient[n, 2]]];
NormalForm[TypeTheoryTerm[twoAdicValuation[24], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[twoAdicValuation, "NumberTheory"]]]]
```

<!-- => 3 -->

A call can determine the number of arguments of a helper. Here `stepSize` has a trailing integer default. The body of `nextIndex` uses its one-argument form, so the resulting definition adds two.

```wl
stepSize[n_Integer, s_Integer : 2] := n + s;
nextIndex[n_Integer] := stepSize[n];
SetTypeTheoryEnvironment[TypeTheoryFormalize[nextIndex]]
```

<!-- => TypeTheoryEnvironment summary box -->

The index advances by the default step of 2.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[nextIndex[5] == 7]]]
```

<!-- => "true" -->

A condition may stand on an argument, where it is a condition of its definition, and the halves it makes exact are quotients. Stern's diatomic sequence halves its argument, $s(2 m) = s(m)$ and $s(2 m + 1) = s(m) + s(m + 1)$: under `EvenQ[n]`, `n/2` is `Quotient[n, 2]`, and under `OddQ[n]`, `(n - 1)/2` and `(n + 1)/2` are `Quotient[n, 2]` and `Quotient[n, 2] + 1`. The four definitions cover the natural numbers, the parity being the remainder by 2, and each call lowers an $n \ge 2$; $s(11) = s(5) + s(6) = 3 + 2$:

```wl
sternDiatomic[0] = 0;
sternDiatomic[1] = 1;
sternDiatomic[n_Integer /; n >= 2 && EvenQ[n]] := sternDiatomic[n/2];
sternDiatomic[n_Integer /; n >= 2 && OddQ[n]] := sternDiatomic[(n - 1)/2] + sternDiatomic[(n + 1)/2];
NormalForm[TypeTheoryTerm[sternDiatomic[11], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[sternDiatomic, "NumberTheory"]]]]
```

<!-- => 5 -->

A sum may run up to the natural number of a positive argument, as the sum of the divisors $\sum_{d \mid n} d$ does. A function of a positive argument passes the argument itself to a function of the same subtype, as the test of a perfect number, whose divisors sum to $2 n$, passes $n$ to the sum:

```wl
divisorTotal[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, 1, n}];
perfectNumberQ[n_Integer?Positive] := divisorTotal[n] == 2 n;
perfectNumbers = TypeTheoryFormalize[perfectNumberQ, "NumberTheory"]
```

<!-- => {definition divisorTotal := (n ∶ {n ∶ ℕ /; n > 0}) ↦ ..., definition perfectNumberQ := (n ∶ {n ∶ ℕ /; n > 0}) ↦ divisorTotal[n] == 2 n〚"n"〛} -->

The divisors of 28 sum to 56, twice 28:

```wl
NormalForm[TypeTheoryTerm[divisorTotal[28], TypeTheoryEnvironment["NumberTheory", perfectNumbers]]]
```

<!-- => 56 -->

A bound may subtract where it stays Wolfram's: of a positive $n$, $n - 1$ is at least 0, so the natural numbers' subtraction, which stops at 0, gives it, and the sum of the proper divisors, those below $n$, is read too. Those of 28 sum to 28:

```wl
properDivisorTotal[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, n - 1}];
NormalForm[TypeTheoryTerm[properDivisorTotal[28], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[properDivisorTotal, "NumberTheory"]]]]
```

<!-- => 28 -->

There is another way to compute this sum. For $n>0$, the divisors counted by `DivisorSigma[1, n]` include $n$ itself. Subtracting $n$ therefore gives a natural number. Its value at 1 is zero, so an iteration of the sum can stop there. A finite [NestWhileList]() can also stop at the first repetition by testing the entire list with [UnsameQ](). A recursion on the step limit carries the earlier values for this test.

A sum inside another, or over several iterators, `Sum[body, {i, 1, n}, {j, 1, i}]`, is a recursion inside a recursion, the inner bound naming the outer iterator, and [Min]() or [Max]() in a bound, which the compiler leaves to the evaluator with the sum, the [If]() that picks one. The Delannoy number $D(3, 3)$, $\sum_{k=0}^{\min(m, n)} \binom{m}{k} \binom{n}{k} 2^k$, counts the paths from $(0, 0)$ to $(3, 3)$ by steps east, north and northeast:

```wl
delannoyCount[m_Integer?NonNegative, n_Integer?NonNegative] := Sum[Binomial[m, k] Binomial[n, k] 2^k, {k, 0, Min[m, n]}];
NormalForm[TypeTheoryTerm[delannoyCount[3, 3], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[delannoyCount, "NumberTheory"]]]]
```

<!-- => 63 -->

A bound $n - c$ of a natural $n$, where the natural numbers' subtraction would stop at 0, is the sum from $c$ of the body at $k - c$, the same terms, and a sum from a literal above 1 the sum from 0 of the body where $k$ has reached it. The left factorial $!4 = 0! + 1! + 2! + 3!$ is 10:

```wl
leftFactorialSum[n_Integer?NonNegative] := Sum[k!, {k, 0, n - 1}];
NormalForm[TypeTheoryTerm[leftFactorialSum[4], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[leftFactorialSum, "NumberTheory"]]]]
```

<!-- => 10 -->

A count written with [Select](), [Count]() or [Boole]() is read as the sum it equals, the number of the elements of the range with the property, and [Floor]() of a quotient as [Quotient](). The divisors of 12 are 1, 2, 3, 4, 6 and 12:

```wl
divisorCount[n_Integer?Positive] := Length[Select[Range[n], Function[d, Divisible[n, d]]]];
NormalForm[TypeTheoryTerm[divisorCount[12], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[divisorCount, "NumberTheory"]]]]
```

<!-- => 6 -->

A selection can also give the list of matching values. A divisor $d$ of $n$ is unitary when $d$ and $n/d$ are coprime. For $n = 12$ the divisors 2 and 6 fail this test.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
coprimeFactors[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
SetTypeTheoryEnvironment[TypeTheoryFormalize[coprimeFactors]]
```

<!-- => TypeTheoryEnvironment summary box -->

The remaining four divisors are unitary.

```wl
NormalForm[TypeTheoryTerm[coprimeFactors[12]]]
```

<!-- => {1, 3, 4, 12} -->

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

The sums of subsets of the proper divisors of $n$ can be recorded by the bits of a natural number. The initial value 1 records the empty sum. For a divisor $d$, multiplying the old value by $2^d$ shifts each attainable sum up by $d$. [BitOr]() keeps both choices, so each divisor is used at most once. Reduction modulo $2^{n+1}$ discards sums larger than $n$. The final test reads bit $n$.

The bound on an argument also holds in the initializer of a [With](). For positive $n$, the odd part `m = n/2^IntegerExponent[n, 2]` is positive. A test of its prime factors can examine the prime divisors of $n$ other than 2. Such a divisor $p$ occurs once precisely when $p^2$ does not divide $n$. An explicit case for $m=1$ lets the test accept the empty product.

The property may be a function's name, as [PrimeQ]() in `Length[Select[Range[n], PrimeQ]]`, and [CoprimeQ]()`[a, b]` is `GCD[a, b] == 1`, as Wolfram defines it. A count of the primes up to $n$, or of the numbers up to $n$ coprime to $n$, is then a call of the environment's [PrimePi]() or [EulerPhi](), however it is written, and a count of the prime divisors of a positive $n$, as `Count[Divisors[n], _?PrimeQ]`, a call of [PrimeNu](). The sum and the product of the elements of a range with a property, as the primorial `Times @@ Select[Range[n], PrimeQ]`, and a sum or a product over such a selection, or over the divisors of a positive $n$ with a property, are the [Sum]() or the [Product]() over the range of an [If](). What a definition takes of [FactorInteger]()`[n]` is read the same way: the number of its primes, the sum of its exponents, the sum and the product of its primes, as `Times @@ First /@ FactorInteger[n]`, and the greatest and the least prime, each 1 at $n = 1$, as Wolfram's, and with [IntegerExponent]() in the environment any other total, product, greatest or least of a function of the pairs, as `Total[Times @@@ FactorInteger[n]]`, as a sum, a product or a fold over the primes that divide $n$. Euler's totient of 12 counts 1, 5, 7 and 11:

```wl
totientOf[n_Integer?Positive] := Length[Select[Range[n], CoprimeQ[#, n] &]];
NormalForm[TypeTheoryTerm[totientOf[12], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[totientOf, "NumberTheory"]]]]
```

<!-- => 4 -->

A sum over the divisors, `Sum[f[d], {d, Divisors[n]}]` or [DivisorSum](), is the sum over $1 \le d \le n$ where $d$ divides $n$, and a sum of their powers the environment's [DivisorSigma](). The totients of the divisors of 12 add up to 12, as Gauss found for every $n$:

```wl
totientsOfDivisors[n_Integer?Positive] := Sum[EulerPhi[d], {d, Divisors[n]}];
NormalForm[TypeTheoryTerm[totientsOfDivisors[12], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[totientsOfDivisors, "NumberTheory"]]]]
```

<!-- => 12 -->

A quotient of factorials, $n! / (k! \, (n - k)!)$, is the environment's [Binomial](), whose value it is at every pair of natural numbers, the Catalan quotients $\binom{2n}{n} / (n + 1)$ and $(2n)! / (n! \, (n + 1)!)$ are its [CatalanNumber](), and a product over the greatest common divisor, $a b / \gcd(a, b)$, is the environment's [LCM]() where $a$ or $b$ is positive, so that the divisor is; the least common multiple of 4 and 6 is 12:

```wl
lcmOf[a_Integer?Positive, b_Integer?Positive] := a b / GCD[a, b];
NormalForm[TypeTheoryTerm[lcmOf[4, 6], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[lcmOf, "NumberTheory"]]]]
```

<!-- => 12 -->

Under a sum whose iterator $k$ runs up to $n$, a quotient $n!/k!$ is the quotient of natural numbers [Quotient]()`[n!, k!]`, exact since $k!$ divides $n!$ there, and the term of the involutions, $n!/(k! \, (n - 2k)! \, 2^k)$, is `Binomial[n, 2 k]` times the exact quotient $(2k)!/(k! \, 2^k)$. The arrangements of 4 things, the sequences of distinct ones of any length, number 65:

```wl
arrangementCountOf[n_Integer?NonNegative] := Sum[n!/k!, {k, 0, n}];
NormalForm[TypeTheoryTerm[arrangementCountOf[4], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[arrangementCountOf, "NumberTheory"]]]]
```

<!-- => 65 -->

Where a condition says $k \le n$, of an [If]() or of the left side, $n!/k!$ is that quotient too, and a condition of an argument that names an argument before it, as `k_Integer /; 1 <= k <= n` after `n_`, is a condition of the whole definition, as Wolfram tests it with both names bound; a chain of comparisons is the conjunction of its neighbors' comparisons. The Lah number $L(4, 2)$, the ways to split 4 things into 2 lists in order, is 36:

```wl
lahNumberOf[n_Integer?Positive, k_Integer /; 1 <= k <= n] := Binomial[n - 1, k - 1] n!/k!;
NormalForm[TypeTheoryTerm[lahNumberOf[4, 2], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[lahNumberOf, "NumberTheory"]]]]
```

<!-- => 36 -->

So are the sums and products of ranges, [Total]()`[Range[n]]`, `Plus @@ Range[n]` and `Times @@ Range[n]`, read as [Sum]() and [Product](), their greatest common divisor and, where they are not empty, least common multiple, `GCD @@ Range[n]` and `LCM @@ Range[n]`, as the [Fold]() of [GCD]() or [LCM]() over the range, and the divisors of a positive number summed with [Total]() or counted with [Length](), or [DivisorSigma]()`[k, n]`, read as calls of the environment's `DivisorSigma`, the sum of $d^k$ over the divisors $d$ of $n$. The divisors of 12 sum to 28:

```wl
divisorSumOf[n_Integer?Positive] := Total[Divisors[n]];
NormalForm[TypeTheoryTerm[divisorSumOf[12], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[divisorSumOf, "NumberTheory"]]]]
```

<!-- => 28 -->

The iterator of a sum is a natural number from a lower bound of 0 and a positive one from 1, so the same reading applies inside a sum: $\sigma(1) + \cdots + \sigma(10) = 87$:

```wl
divisorSumsUpTo[n_Integer?NonNegative] := Sum[DivisorSigma[1, k], {k, 1, n}];
NormalForm[TypeTheoryTerm[divisorSumsUpTo[10], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[divisorSumsUpTo, "NumberTheory"]]]]
```

<!-- => 87 -->

[Nest]() of a function $n$ times, and [Fold]() of a function over `Range[n]`, are recursions on $n$. The product of $1, \ldots, 5$ folded with [Times]() is $5! = 120$:

```wl
productByFold[n_Integer?NonNegative] := Fold[Times, 1, Range[n]];
NormalForm[TypeTheoryTerm[productByFold[5], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[productByFold, "NumberTheory"]]]]
```

<!-- => 120 -->

The first row of the Bell triangle is `{1}`. Each new row begins with the last entry of the preceding row. [FoldList]() gives the running sums starting at that entry, and [NestList]() keeps all the rows.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
sumRows[n_Integer?Positive] := NestList[Function[row, FoldList[Plus, Last[row], row]], {1}, n - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[sumRows]]
```

<!-- => TypeTheoryEnvironment summary box -->

The length is positive because the initial row is already present. The recursion adds $n-1$ rows.

```wl
NormalForm[TypeTheoryTerm[sumRows[4]]]
```

<!-- => {{1}, {1, 2}, {2, 3, 5}, {5, 7, 10, 15}} -->

A second example starts with 1 and takes the reciprocal of $2\lfloor x\rfloor + 1 - x$ at each step. This denominator stays positive. Indeed, writing $x=k+r$ with $k$ a natural number and $0\leq r < 1$ gives $k+1-r>0$.

```wl
fractionList[n_Integer?Positive] := NestList[1/(2 Floor[#] + 1 - #) &, 1, n - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[fractionList]]
```

<!-- => TypeTheoryEnvironment summary box -->

The first six fractions in this order are $1,1/2,2,1/3,3/2,2/3$. Read their denominators.

```wl
NormalForm[TypeTheoryTerm[Map[Denominator, fractionList[6]]]]
```

<!-- => {1, 2, 1, 3, 2, 3} -->

A rational argument can also be given by the pattern `x_Rational | x_Integer`. In a base $b \ge 2$, the period of its expansion depends only on the part of its denominator coprime to $b$. Consider the update $d \mapsto d/\gcd(d,b)$. Each step leaves $d$ unchanged or divides it by at least 2. Thus [IntegerLength]() in base 2 supplies a bound for [FixedPoint]() in the period calculation. Once a step leaves $d$ unchanged, the remaining steps preserve it.

A pure test in [Count]() contributes 1 when it succeeds and 0 otherwise. Its argument runs through the range. Here the type restricts a positive number to a positive integer, so [Floor]() leaves it unchanged.

```wl
countEven[x_?Positive] := Count[Range[Floor[x]], _?(EvenQ[#] &)];
SetTypeTheoryEnvironment[TypeTheoryFormalize[countEven,
    "Type" -> Subtype[Typed[u, Naturals] |-> u > 0] -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
NormalForm[TypeTheoryTerm[countEven[10]]]
```

<!-- => 5 -->

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

A [Do]() loop that accumulates a local of [Module]() is the [Fold]() it computes, its update `s += k^2` the function $(s, k) \mapsto s + k^2$. The sum of the squares of $1, \ldots, 4$ is 30:

```wl
squareSumByDo[n_Integer?NonNegative] := Module[{s = 0}, Do[s += k^2, {k, n}]; s];
NormalForm[TypeTheoryTerm[squareSumByDo[4], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[squareSumByDo, "NumberTheory"]]]]
```

<!-- => 30 -->

A loop that updates several locals is the recursion of the pair of their values. `{a, b} = {b, a + b}` takes both from the values before it, so the step is $(a, b) \mapsto (b, a + b)$ from $(0, 1)$, and the result `a` is the first of the pair after $n$ steps, the Fibonacci number $F_n$:

```wl
fibonacciByPairs[n_Integer?NonNegative] := Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}, {n}]; a];
NormalForm[TypeTheoryTerm[fibonacciByPairs[10], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[fibonacciByPairs, "NumberTheory"]]]]
```

<!-- => 55 -->

A [While]() whose test is no counter runs until the test fails, which need not happen, so it is read as the recursion on its locals that steps them while the test holds and gives the result after. Where a natural number among the locals decreases at each step, as [TypeTheoryTermination]() proves, that recursion is read through fuel, and the loop is its value at the locals' initial values. The digit sum steps $m$ to $\lfloor m/10 \rfloor$ while $m > 0$; the digits of 2026 add up to 10:

```wl
digitSumByWhileLoop[n_Integer?NonNegative] := Module[{m = n, s = 0}, While[m > 0, s += Mod[m, 10]; m = Quotient[m, 10]]; s];
NormalForm[TypeTheoryTerm[digitSumByWhileLoop[2026], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[digitSumByWhileLoop, "NumberTheory"]]]]
```

<!-- => 10 -->

The digits of a natural number are taken by such a loop, so [IntegerDigits]() summed, multiplied or counted, its first, last, greatest or least digit, the number of a digit in it, [DigitCount](), the sum of the squares of its digits, or of a function at each, as `Total[Factorial /@ IntegerDigits[n]]`, [IntegerReverse]() and the palindromes it finds, [PalindromeQ](), [IntegerLength](), [IntegerExponent]() and the digits read in another base, `FromDigits[IntegerDigits[n, 2]]`, are read as the loops that compute them. 2026 reversed is 6202:

```wl
integerReversed[n_Integer?NonNegative] := IntegerReverse[n];
NormalForm[TypeTheoryTerm[integerReversed[2026], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[integerReversed, "NumberTheory"]]]]
```

<!-- => 6202 -->

A digit base can also be an argument. The single definition of `admissibleRadixQ` gives the reader both its integer type and its lower bound. On this domain the digit sum of a positive number is positive. For example, $12$ is divisible by the sum of its decimal digits, $1+2=3$.

```wl
admissibleRadixQ[b_] := IntegerQ[b] && b >= 2;
digitSumDividesQ[n_Integer?Positive, b_?admissibleRadixQ] := Divisible[n, DigitSum[n, b]];
NormalForm[TypeTheoryTerm[DecideProposition[digitSumDividesQ[12, 10]], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[digitSumDividesQ, "NumberTheory"]]]]
```

<!-- => true -->

The factorials of the digits of 145 add up to 145 itself, $1! + 4! + 5! = 1 + 24 + 120$, one of the four numbers that do:

```wl
digitFactorialTotal[n_Integer?NonNegative] := Total[Factorial /@ IntegerDigits[n]];
NormalForm[TypeTheoryTerm[digitFactorialTotal[145], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[digitFactorialTotal, "NumberTheory"]]]]
```

<!-- => 145 -->

[NestWhile]() applies a function while a test holds, as such a loop steps its local, and the number of the values of [NestWhileList]() counts those steps from 1. Halving 1000 down to 1 passes through 10 values, 1000, 500, 250, 125, 62, 31, 15, 7, 3 and 1:

```wl
halvingCount[n_Integer?Positive] := Length[NestWhileList[Quotient[#, 2] &, n, # > 1 &]];
NormalForm[TypeTheoryTerm[halvingCount[1000], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[halvingCount, "NumberTheory"]]]]
```

<!-- => 10 -->

A loop that would never end at 0, as halving while the value is even, is read where its value starts positive and each step keeps it so: the test says 2 divides $m$, so $m/2$ is at least 1. `n/2^IntegerExponent[n, 2]` is read as this loop too. The odd part of 96 is 3:

```wl
oddPartOf[n_Integer?Positive] := Module[{m = n}, While[EvenQ[m], m = m/2]; m];
NormalForm[TypeTheoryTerm[oddPartOf[96], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[oddPartOf, "NumberTheory"]]]]
```

<!-- => 3 -->

A search that counts up toward an argument it cannot pass is read where a condition bounds the argument below by the start: the smallest factor counts $p$ from 2 while $p$ does not divide $n$, and stops at the latest at $p = n$, since $n \ge 2$. The smallest factor of 91 is 7:

```wl
smallestFactorOf[n_Integer /; n >= 2] := Module[{p = 2}, While[Mod[n, p] != 0, p++]; p];
NormalForm[TypeTheoryTerm[smallestFactorOf[91], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[smallestFactorOf, "NumberTheory"]]]]
```

<!-- => 7 -->

[Floor]()`[Sqrt[n]]`, the integer square root, is read as a call of the integer square root that <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> defines by Newton's iteration, which shows as `Floor[Sqrt[n]]`: from $x = n$, $x$ steps to $\lfloor (x + \lfloor n/x \rfloor)/2 \rfloor$ until $x^2 \le n$. In an environment without it, the iteration is read as a loop. $45^2 = 2025 \le 2026 < 46^2$:

```wl
integerRootOf[n_Integer?NonNegative] := Floor[Sqrt[n]];
NormalForm[TypeTheoryTerm[integerRootOf[2026], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[integerRootOf, "NumberTheory"]]]]
```

<!-- => 45 -->

A positive integer $n$ is practical if every smaller positive integer is a sum of distinct divisors of $n$. Read its prime powers in increasing order of the prime. If the divisors of the product so far represent every sum from 0 to $s$, the next prime $p$ must satisfy $p\le s+1$ to avoid a gap at $s+1$. When it does, adding $p$ times each available sum covers the next interval without gaps. The same argument applies to the remaining powers of $p$. For $20=2^2\cdot5$ that product before 5 is 4, with divisor sum 7. For $10=2\cdot5$ it is 2, with divisor sum 3. The test passes at 20 and fails at 10.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
allDivisorSumsQ[1] := True;
allDivisorSumsQ[n_Integer?Positive] := With[{factors = FactorInteger[n]},
    And @@ MapThread[#1 <= 1 + DivisorSigma[1, #2] &, {First /@ factors, Most[FoldList[Times, 1, Power @@@ factors]]}]
];
allDivisorSumsQ[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[allDivisorSumsQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

The powers of 2 in 20 supply every sum needed before the factor 5. The single factor 2 in 10 leaves a gap at 4.

```wl
{NormalForm[TypeTheoryTerm[DecideProposition[allDivisorSumsQ[20]]]],
 NormalForm[TypeTheoryTerm[DecideProposition[allDivisorSumsQ[10]]]]}
```

<!-- => {true, false} -->

An exact Newton iteration gives the same answer when it stops at two consecutive values less than one apart. For $n>0$ the next value $y=(x+n/x)/2$ satisfies $y^2=n+(x-y)^2$. Thus the stopping test gives $n \le y^2<n+1$, so $y$ and $\sqrt n$ have the same integer part. The separate rule covers zero.

```wl
newtonRoot[0] := 0;
newtonRoot[n_Integer?Positive] := IntegerPart[NestWhile[(# + n/#)/2 &, 2^Quotient[IntegerLength[n, 2] + 1, 2], Abs[#2 - #1] >= 1 &, 2]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[newtonRoot]]
```

<!-- => TypeTheoryEnvironment summary box -->

Compare the value at zero with the values just below and at a square.

```wl
{NormalForm[TypeTheoryTerm[newtonRoot[0]]], NormalForm[TypeTheoryTerm[newtonRoot[15]]], NormalForm[TypeTheoryTerm[newtonRoot[16]]]}
```

<!-- => {0, 3, 4} -->

For an exact root of literal degree $k \ge 3$, [TypeTheoryFormalize]() reads `Floor[n^(1/k)]` on natural numbers as the library's integer root, which shows as `Floor[Surd[n, k]]`. Bisection finds the greatest $r$ with $r^k \le n$. For $n=26$, the integer cube root is 2.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

Extend the environment with the cube-root reading.

```wl
integerCubeRootOf[n_Integer?NonNegative] := Floor[n^(1/3)];
SetTypeTheoryEnvironment[TypeTheoryFormalize[integerCubeRootOf]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

Evaluate the integer cube root in the kernel.

```wl
NormalForm[TypeTheoryTerm[integerCubeRootOf[26]]]
```

<!-- => 2 -->

Restore the prelude.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

In the same environment, [DigitCount]()`[n, b, d]` of a natural number with a literal base and digit can be read inside a sum. [LiouvilleLambda]()`[n]` of a positive natural number is an integer, $(-1)^{\Omega(n)}$, where $\Omega(n)$ counts prime factors with multiplicity. A sum of these values is a sum in $\mathbb{Z}$.

The integer logarithm, [Floor]()`[Log2[n]]` of a positive $n$, or `Floor[Log[b, n]]` in a base $b \ge 2$, is one less than the number of digits of $n$ in that base, which is the number of digits of $\lfloor n/b \rfloor$, so it is read as [IntegerLength]()`[Quotient[n, 2], 2]`, with no subtraction. $2^{10} = 1024 \le 2026 < 2^{11}$:

```wl
integerLogOf[n_Integer?Positive] := Floor[Log2[n]];
NormalForm[TypeTheoryTerm[integerLogOf[2026], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[integerLogOf, "NumberTheory"]]]]
```

<!-- => 10 -->

The differences between consecutive primes from index $m$ through index $n$ are natural numbers. The list is empty when $m=n$. For indices 2 through 5 the primes are 3, 5, 7 and 11.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
primeDifferences[m_Integer?Positive, n_Integer?Positive] /; m <= n := Differences[Prime[Range[m, n]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[primeDifferences]]
```

<!-- => TypeTheoryEnvironment summary box -->

Compute the three gaps.

```wl
NormalForm[TypeTheoryTerm[primeDifferences[2, 5]]]
```

<!-- => {2, 2, 4} -->

For a bound $n$, there are at least two primes through $n$ exactly when $n\geq 3$. This condition gives [Max]() a nonempty list of gaps.

```wl
largestGap[n_Integer?Positive] /; PrimePi[n] >= 2 := Max[Differences[Prime[Range[PrimePi[n]]]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[largestGap]]
```

<!-- => TypeTheoryEnvironment summary box -->

The largest gap through 13 is from 7 to 11.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[largestGap[13] == 4]]]
```

<!-- => "true" -->

A bound of 2 leaves no pair of consecutive primes.

```wl
TypeTheoryType[largestGap[2]]
```

<!-- => Failure["TypeMismatch", ...] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

A product with a factorial over a literal is read as its [Quotient]() where the literal divides it at every argument the left side allows. In the Lah numbers $L(n, 2) = (n - 1)\,n!/2$ of a positive $n$, 2 divides $m!$ from $m = 2$ on, and at $n = 1$ the product is 0; $L(5, 2) = 4 \cdot 120/2$:

```wl
lahPairsOf[n_Integer?Positive] := (n - 1) n!/2;
NormalForm[TypeTheoryTerm[lahPairsOf[5], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[lahPairsOf, "NumberTheory"]]]]
```

<!-- => 240 -->

Whether a number is prime is decided by computation, by its divisors below its square root, so a count of primes written with [Boole]() and [PrimeQ]() is read as well. There are 10 primes up to 30:

```wl
primeCountUpTo[n_Integer?NonNegative] := Sum[Boole[PrimeQ[k]], {k, 1, n}];
NormalForm[TypeTheoryTerm[primeCountUpTo[30], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[primeCountUpTo, "NumberTheory"]]]]
```

<!-- => 10 -->

[MemberQ]() of a list of integers and an integer is read as a disjunction of equalities, since `MemberQ` compares by sameness, which on integers is equality. A sum of two squares is 0, 1 or 2 modulo 4:

```wl
squareSumResidueQ[n_Integer] := MemberQ[{0, 1, 2}, Mod[n, 4]];
TypeTheoryFormalize[squareSumResidueQ, "NumberTheory"]
```

<!-- => {definition squareSumResidueQ := (n ∶ ℤ) ↦ (Mod[n, 4] == 0 ∨ Mod[n, 4] == 1 ∨ Mod[n, 4] == 2)} -->

The kernel decides it as Wolfram's `MemberQ` does, false at $-1$, which is 3 modulo 4:

```wl
NormalForm[TypeTheoryTerm[DecideProposition[squareSumResidueQ[-1]], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[squareSumResidueQ, "NumberTheory"]]]]
```

<!-- => false -->

A quotient $n/2$ is a rational number, but where the conditions it is under say that 2 divides $n$, as [EvenQ]()`[n]` does, it is the integer [Quotient]()`[n, 2]`, and it is read so. The Collatz step takes 6 to 3:

```wl
collatzStep[n_Integer?Positive] := If[EvenQ[n], n/2, 3 n + 1];
NormalForm[TypeTheoryTerm[collatzStep[6], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[collatzStep, "NumberTheory"]]]]
```

<!-- => 3 -->

A polynomial over a number that divides it at every integer is a quotient of integers under no condition, as 6 divides $n (n + 1) (2 n + 1)$. Whether $k$ divides $P(n)$ depends on $n$ modulo $k$ alone, as $P(n + k) \equiv P(n) \pmod{k}$, so the residues $1, \ldots, k$ decide it. The sum of the squares up to 12 is 650:

```wl
squareSumUpTo[n_Integer?NonNegative] := n (n + 1) (2 n + 1)/6;
NormalForm[TypeTheoryTerm[squareSumUpTo[12], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[squareSumUpTo, "NumberTheory"]]]]
```

<!-- => 650 -->

That ends the examples on the integers. Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

A function has a second meaning, its rules, which every definition with a deterministic pattern has, whatever its body: with `"Meaning" -> "Rules"`, [TypeTheoryFormalize]() reads the match program of each rule as a match of the prelude, and the rules as a definition of type `Expressions -> OptionType[Expressions]`, the expression that an expression rewrites to. Nothing is elaborated but the term, and the types are those of expressions, so it is faithful to the Wolfram Language where the first meaning is mathematical. [The Wolfram Language](paclet:WolframInstitute/TypeTheory/tutorial/TheWolframLanguage) tutorial reads the rules of a function:

```wl
reversed[s_] := StringReverse[s];
Last[TypeTheoryFormalize[reversed, "Meaning" -> "Rules"]]
```

<!-- => definition DownValues[reversed] : Expressions → OptionType[Expressions] := (expression ∶ Expressions) ↦ MatchFirst[MatchPart[expression, 1, (s ∶ Expressions) ↦ MatchValue[StringReverse[s]]] /; ¬AtomQ[expression] ∧ DecideProposition[Length[{ExpressionArguments[expression]}] == 1]] -->

A condition on the entire left side can test the bound variables together. In `f[n_Integer, v_List] /; 0 < n <= Length[v] := {n, v}`, the match compares the integer with zero and with the number of entries of the list. Both comparisons compute on the quoted arguments. A match returns the quoted pair. Wrapping the left side in [HoldPattern]() leaves the match unchanged.

A theory stated by axioms is formalized as its axioms. [TypeTheoryFormalize]() of [AxiomaticTheory]()`[theory]` declares the theory's domain, a type; each operator under its own name, a function of the domain or a predicate; and each axiom under its name, its variables, the formal symbols, written `Typed` at the domain. Elaboration checks each axiom as it checks any, and the formal variables are bound variables like any other:

```wl
TypeTheoryFormalize[AxiomaticTheory["MonoidAxioms"]]
```

<!-- => {axiom "Monoid" : Type, axiom CircleTimes : Monoid → Monoid → Monoid, axiom 1̃ : Monoid, axiom "Associativity" : ∀_𝕒∶Monoid ∀_𝕓∶Monoid ∀_𝕔∶Monoid 𝕒 ⊗ (𝕓 ⊗ 𝕔) == (𝕒 ⊗ 𝕓) ⊗ 𝕔, axiom "LeftIdentity" : ∀_𝕒∶Monoid 1̃ ⊗ 𝕒 == 𝕒, axiom "RightIdentity" : ∀_𝕒∶Monoid 𝕒 ⊗ 1̃ == 𝕒} -->

## Typing in the Compiler and in Mathematics

The Wolfram Language has two type systems that share names: the compiler's, which [FunctionCompile]() uses to choose machine code, and the type theory's, in which a type is a mathematical statement of what a term is. Both write a function type with [TypeSpecifier]() or `->`, so the difference is easy to miss: [TypeOf]() gives the compiler's type of an expression, and [TypeTheoryType]() the type theory's type of a term.

The compiler's [TypeOf]() types an expression by how its values are stored. A machine integer is an `Integer64`:

```wl
TypeOf[Typed[1, "MachineInteger"]]
```

<!-- => TypeSpecifier["Integer64"] -->

A function on machine integers has a function type of machine integers:

```wl
TypeOf[Typed[x, "MachineInteger"] |-> x + 1]
```

<!-- => TypeSpecifier[{"Integer64"} -> "Integer64"] -->

The same function in the type theory has a type of integers, the mathematical ones, in the environment of the integers:

```wl
TypeTheoryType[Typed[x, Integers] |-> x + 1, "Integers"]
```

<!-- => ℤ → ℤ -->

A compiled function works on the values its type admits and refuses the others before running:

```wl
increment = FunctionCompile[Typed[x, "MachineInteger"] |-> x + 1];
{increment[2^62], increment[1/2]}
```

<!-- => {4611686018427387905, Failure["ArgumentType", ...]}, with CompiledCodeFunction::argtype -->

The natural numbers of the type theory have no bound: the successor of $2^{63} - 1$ is $2^{63}$, computed by the kernel:

```wl
WeakHeadNormalForm[TypeTheoryTerm[({Typed[x, Naturals]} |-> x + 1)[2^63 - 1]]]
```

<!-- => 9223372036854775808 -->

The compiler's types describe arrays by their element type and rank, the shape of the memory:

```wl
TypeOf[Typed[{1, 2, 3}, "PackedArray"::["MachineInteger", 1]]]
```

<!-- => TypeSpecifier["PackedArray"::["Integer64", 1]] -->

The type theory has types that no compiler type has: a statement is a type, a proposition, whose elements are its proofs:

```wl
TypeTheoryType[ForAll[{Typed[n, Naturals]}, n + 0 == n]]
```

<!-- => Prop -->

| | The compiler | The type theory |
|---|---|---|
| What a type is | how a value is stored: `"Integer64"`, `"Real64"`, `"PackedArray"::["Integer64", 1]` | what a term is: ℤ, ℚ, `{A}`, `Vector[A, n]`, `2 + 2 == 4` |
| Its purpose | choosing machine code and memory layout | stating and checking mathematics |
| Numbers | bounded machine numbers; a compiled function refuses an argument of another type before running | the integers and rationals themselves, without bound |
| Literal arguments | a machine integer must lie in the range of its type | an integer or fraction can need a conversion to the expected number type and a proof of a subtype condition. A theorem statement uses the same conversion as its proof. |
| Lists of numeric literals | a list is stored using the element type the compiler infers or the program specifies | an expected [Subtype]() of lists supplies the element type. Rational lists can include fractions. The kernel checks the proof of the condition by computation. |
| Function types | `TypeSpecifier[{a, b} -> c]`, arguments as a list | `a -> b -> c`, curried, and dependent: `ForAll[{Typed[n, Naturals]}, Vector[A, n]]`, whose result depends on the argument; `Sequence[a, b] -> c` of a sequence, and `a... -> c` of any number of arguments |
| Polymorphism | `ForAllType[a, {a} -> a]`, each use specialized to machine code | `ForAll[{TypedImplicit[a, TypeUniverse[u + 1]]}, a -> a]`, one term for every type, at every universe level |
| Constraints | conditions of `ForAllType` on a type variable | classes and their instances, found with the universe parameters in scope, under a binder too. A decision at each number and a decision for a universal statement are different instances |
| Propositions and proofs | none | a proposition is a type, and a proof is a term of that type |
| Inference | forward, from the types of the arguments and of the built-ins | unification of metavariables: implicit arguments, untyped binders, universe levels |
| A type error | a failure of compilation, or a refused argument | a [Failure]() of elaboration; the kernel accepts nothing it has not checked |
| What runs | machine code | reduction in the kernel, or the Wolfram Language for an axiom with an `"Implementation"` |
| Prime powers | [MapThread]() pairs the primes with products from [FoldList]() | a [Fold]() tests each prime against the product of the preceding prime powers |
| Binomial sums | [Floor]() and [Ceiling]() round a quotient by a partial sum starting with $\binom{n}{0}$ | the initial term is 1 when the alphabet has at least two letters. The denominator is positive. |
| Products over primes | Multiply $n$ by $1+1/p$ for each prime divisor $p$ | each division by $p$ is exact because no earlier step divided by $p$. |
| Counting matches | [Count]() tests each integer in a range against a pure predicate | the bounds must be integers and the test must have types for the other arguments it uses. The sum has a term of 1 for a match and 0 otherwise |
| Divisor pairs | [Select]() tests a divisor and its complementary divisor | both are positive. For two lists of unitary divisors the reader can compare the largest common member to a positive integer literal |
| Common divisors | [Divisors]() lists the divisors of the greatest common divisor | with one argument positive, a sum or product keeps the divisors of that argument which divide the other |
| Factored polynomials | [Factor]() changes the form of a polynomial | on integer arguments its value is unchanged. An explicit type can rule out excluded heads |
| Newton iteration | [NestWhile]() compares consecutive exact values | [IntegerPart]() of the iteration for the positive square root uses the integer square root when the change is less than one |
| Exact integer idioms | the Wolfram Language evaluates exact roots and division by a divisor | a definition by bisection reads `Floor[n^(1/k)]` over natural numbers, and [Quotient]() reads division by a current divisor inside a divisor sum |
| Predecessor recursions with a positive base | the evaluation rules match the literal base and the guarded recursive case | an argument of the subtype $n \ge m$ passes $n-m$ to the recursor when $m$ is the literal base and the step starts at $m+1$ |
| Recursions over earlier values | a sum or product calls the function at each earlier index it uses | the recursor keeps previous values, and the reading checks the indices of the recursive calls against the range |
| Sequential local bindings | a [Module]() can give compiler locals values in order | each expression uses the preceding local values, and the reading checks the resulting term |
| Empty argument lists | `{}` has head [List]() and `f[]` has head `f` | the reader preserves the head in either case. A parameterless definition gives a constant |
| Integer patterns on a larger domain | A predicate can have an integer clause and a final `True` or `False`. | At a rational parameter the denominator must be one for the integer pattern to match. The numerator then supplies the integer. Fractions and inputs outside the guards take the final answer. |
| A guard as a type | An interval or a named predicate restricts an integer pattern. | A supplied [Subtype]() with the same comparisons and tests gives a proof of the guard with each argument. A stricter lower bound on a natural number selects the clause and leaves its guard in place. A nonnegative real test also admits a domain of nonnegative rationals. |
| Integer tests | a predicate tests an argument when the rule is tried | a single test of [IntegerQ]() and a literal lower bound gives a subtype, such as a base $b \ge 2$ for [DigitSum]() |
| Arity | rule matching selects a clause using the length of the argument list | `"Arity" -> n` selects the fixed clauses for $n$ arguments. When several counts are possible, the failure lists the choices under `"FixedArities"`. A direct call can also supply this arity. A single rule with trailing integer defaults takes the full argument list unless a shorter arity is selected. If all its patterns are unrestricted blanks, specify the arity or the type |
| Integer cases | [Switch]() tests cases in order | integer literals are equality tests in nested [If]() expressions, and a final `_` supplies the remaining value |
| Guarded clauses | rule matching takes the first case whose condition holds | the last case may have a guard when the conditions cover the shared domain, as a literal zero case followed by a positive case covers all natural numbers |
| Overflow | a typed entry leaves for the generic code, which computes the exact value | none in ℤ; in [TypeTheoryEnvironment]()`["Machine"]`, the leave is a value, `Failure["IntegerOverflow", <||>]` |
| Arrays | `"PackedArray"::["Integer64", 1]`, memory of a rank and an element type, whose parts are checked as they are read; a matrix, `"PackedArray"::["Integer64", 2]`, made inside a function by `Partition`, rows times columns in one block | lists `{A}` of any length; in [TypeTheoryEnvironment]()`["Machine"]`, `"PackedArray"[A, 1]`, the lists a machine holds, and `"PackedArray"[A, 2]`, its columns and its rows, each as long as the columns; a part that is not there is the value `Failure["PartRange", <||>]` |
| Pattern matching | a match program, compiled to code that tests and binds the parts of the call | a term of the monad of matches, `MatchResults[A]`, whose first result is the rule applied: a function's rules have type `Expressions -> OptionType[Expressions]` |
| Predicates on expressions | a series of patterns gives `True`, with a final `False` | match the structure of the unevaluated argument. This reading accepts only patterns that need no evaluator tests |
| Quoted sequences | [Apply]() with [Sequence]() can supply the arguments of a call | a single rule application builds the [Apply]() expression. A sequence bound in the pattern supplies its matched arguments directly |
| Heads and sequences in rules | the head participates in a match and a test on a sequence applies to each member | the match checks the head and length. A test such as `__?NumericQ` uses [ExpressionEvaluate]() for the members |
| Object properties | [SubValues]() holds rules for expressions like `polygon[v]["Vertices"]` | without [DownValues](), the rules match the property's name and the head `polygon[v]` |
| Rules of a symbol or its surrounding call | a delayed value `a := b` or a rule `a /: f[a, x_] := x` | without [DownValues]() or [SubValues](), the reading uses [OwnValues]() if present, then [UpValues]() otherwise |
| Integer tests in a rewrite | `n__Integer?PrimeQ` tests each integer in a sequence | The `"NumberTheory"` environment decides [PrimeQ](), [PrimePowerQ](), [EvenQ]() and [OddQ]() on the magnitudes of the integer atoms. |
| Integer tests in patterns | `n_Integer?Positive` tests one integer and `n__Integer?(# < 2 &)` tests each member of a sequence | the rules inspect the integer atoms directly for sign tests and comparisons with an integer literal |
| Conditions on rules | a condition such as `0 < n <= Length[v]` tests bound arguments | a match compares integers and list lengths directly, on either side of the rule. If one test in a condition requires evaluation, [ExpressionEvaluate]() takes the whole condition |
| A predicate as a pattern test | `x_?test` runs a named test. | A predicate that returns `True` on specified shapes and `False` otherwise can reuse a structural match when none of its clauses needs the evaluator. |
| Exact products over prime divisors | the factors $1+c/p$ and $1-1/p^k$ can be rational | start with $n$ or $n^k$. For each distinct prime divisor $p$, divide by $p$ or $p^k$ before multiplying by $p+c$ or $p^k-1$ |
| Subset sums of proper divisors | a [Fold]() keeps the sums up to $n$ as a list | bit $s$ records that $s$ is a sum. For each divisor $d$, [BitOr]() combines the old bits with a copy shifted left by $d$ places |
| Selections | [Select]() tests each element in order | a [Fold]() appends each matching natural number. In a divisor predicate, [Quotient]() gives the cofactor |
| Periodic products | [Floor]() gives the fractional part by subtraction | At $r/m$ with $m>0$, the periodic factor is zero for a multiple of $m$ and $(2 \operatorname{Mod}(r,m)-m)/(2m)$ otherwise. The sum accumulates integer numerators. |
| Tables of modular fractions | [PowerMod]() inverts the second argument modulo the first | [CoprimeQ]() on the two arguments gives a subtype depending on the modulus. Each integer numerator is reduced before division. |
| Height of rational coordinates | A scalar is put in a list. For a list, [LCM]() of the denominators clears fractions before the maximum is taken. | Specify a rational or a nonempty list of rationals as the argument. One recursion finds the common denominator, a second compares the scaled coordinates with it. |
| Nonempty lists of rationals | [Min](), [Max](), [Total]() or `Total[Abs[v]]` appears in the value or in a comparison. | Use a [Subtype]() requiring positive length. The pattern must accept every list in that domain. A minimum or maximum starts with the last entry. |
| Complementary binary words | For each shift [Dot]() compares a prefix with the shifted suffix. The two lists of correlations must add to zero. | Each nonempty word uses $0,1$ or $-1,1$. For equal lengths the predicate counts the agreements that give positive products at each shift. |
| Code lengths | [Total]() of inverse powers of an integer base $b \ge 2$ tests the Kraft inequality. | A list of integers gives a sum of rational numbers. A negative length makes the test fail. |
| Membership in a line segment | [RegionMember]() tests whether the middle point lies on the segment joining the endpoints. | Request three lists of rationals. The dimensions must be equal and positive. The comparison uses the three squared distances. |
| Valuation and unit part | [IntegerExponent]() counts factors in the numerator and denominator. [PowerMod]() inverts the remaining numerator. | Request a nonzero rational and a prime for the signed valuation. To invert the unit, use a prime power at least two as the modulus. |
| Modular powers | [Union]() sorts the values of [PowerMod]() and removes duplicates | a positive modulus bounds the candidates. An input giving that residue makes the candidate a member of the result |
| Removing prime powers | `With[{m = n/2^IntegerExponent[n, 2]}, m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && f[First[#]] &]]` | On positive integers, test the remaining prime divisors for multiplicity one and the property `f`. Several distinct literal primes can be removed at once. |
| Range quantifiers with a step | `AnyTrue[Range[5, n, -2], f]` | Some integer between $n$ and $5$ with the same remainder as $5$ modulo $2$ satisfies $f$. |
| Ranges from zero | <code>[Range]()[0, *n* - 1]</code> has length $n$ for natural $n$ | the recursion uses $n$ steps, including zero steps for the empty range |
| Exact quotients | [And]() stops at the first false test and [Or]() at the first true test | earlier tests justify a quotient only in the branch that reaches it |
| Primes through a bound | [PrimePi]() gives the number of primes to list | a selection up to the bound gives the primes. With at least two, a fold can keep the largest gap |
| A repeated argument | `f[x]` calls `f[x, x]` | At a specified unary type, the two-argument function takes the same value in both places. Its patterns must cover the domain. |
| Pairs as keys | [Sort]() puts two positive integers in order before [KeyExistsQ]() tests the pair. | [Min]() and [Max]() give the two components. Comparisons in the order of [Which]() keep the first matching entry or use the final formula. |
| Balanced multipartite graphs | [EdgeCount]() counts edges of a [TuranGraph]() | With both arguments positive, a quotient and remainder give the part sizes. Subtract pairs in the same part from all pairs. |
| Fixed tables | [Part]() uses a position and an association uses a key | A subtype requires a valid position or a stored positive integer key. Comparisons select a literal integer or a list of integers. |
| Tables | [Table]() evaluates a body for successive indices | A recursion on the length uses [Prepend]() to build the indices in order from zero or one. [Map]() applies the body to those indices. A table from zero through $n-1$ is empty for $n=0$. A difference that can be negative uses integer subtraction, even inside a power |
| Repeating digits | [FixedPoint]() repeatedly divides a denominator $d$ by $\gcd(d,b)$ for a base $b \ge 2$ | every strict step at least halves the denominator. Its binary length bounds the iteration before [MultiplicativeOrder]() is used |
| Digit runs | [Split]() groups consecutive equal digits | a recursion tracks whether the open run has even length and whether a previous run ended at odd length |
| Iterated lists | [NestList]() includes its starting value | successive partial sums of rows and successive rational reciprocals are read by recursion on the number of steps |
| Prime gaps | [Differences]() subtracts each prime from the next | A fold appends the gap at each index from $m$ through $n-1$. Increasing order makes the subtraction exact. |
| Guarded calls | A test on a computed integer can guard a later call on that value | When the call returns an integer or a natural number, a proof of positivity lets the next call take the value as a positive natural number. |
| Indexed prime products | the primes are generated by index and multiplied | `Times @@ Prime[Range[PrimePi[n]]]` multiplies the primes up to the natural number $n$, starting at 1 |
| Long division | [NestList]() takes as many steps as there are initial digits and digits in one period. | For a positive divisor $q$ the remainders lie between $0$ and $q-1$. Recursion on $q$ stops at the first zero or repetition and includes that remainder. |
| Finite orbits | [NestWhileList]() tests the list so far for zero at the end or a repeated value | recursion on the finite step limit keeps the earlier values for membership and includes the stopping value |
| Digit iteration | [NestWhileList]() retains earlier values to test for a repetition | for sums of positive powers of digits, 1 is fixed. Two iterates suffice to decide whether 1 occurs before the first repetition |
| Integer powers | a radius can be any nonnegative number | for a natural radius $r$, the upper bound `Floor[r^2]` in a sum is $r^2$ |
| Explicit domain | a blank such as `k_` accepts any argument | a supplied type can restrict `k` to the natural numbers before reading the body. The first clause alone suffices when it accepts the whole chosen domain without a guard |
| Lists of integers | `{___Integer}` matches a list of zero or more integers | the argument has type `{Integers}`. The [Total]() of its [Unitize]() is a recursion on that list. A helper can take the list type from a caller that passes its single argument unchanged |
| Integer vectors | `v_List` with the test `VectorQ[v, IntegerQ]` | the type is `{Integers}`. A common vector test can carry a specified domain to a definition with a default argument. |
| Sums with repetition | [Nest]() adds every entry of an integer vector once at each step | recursion on the number of summands starts with `{0}`. The number of sums can test whether distinct choices with repetition have distinct sums. |
| Ordering integer lists | [SelectFirst]() finds the first position with unequal entries. A longer list comes first if one list extends the other. | Recursion compares the heads and continues on the tails when the heads agree. The empty cases decide the order of prefixes. |
| Progressions | [NoneTrue]() tests all pairs of distinct integers for the start of an arithmetic progression | test each increasing pair by [MemberQ]() on the original list. The length must be at least two. |
| Vectors | [VectorQ]() can test each entry | a specified list of integers suffices when the entry test accepts every integer. [Min]() and [Max]() still need the list to be nonempty |
| Triangular sums | Row $n$ sums the terms in columns $0$ through $n$ of a [Table](), each weighted by a binomial or Stirling number. | One recursion over the integer list produces the rows. A second visits the initial $n+1$ entries for row $n$. The inverse binomial transform uses $(-1)^{n-k}$ in column $k$. |
| Sums in a set | [Outer]() forms every pairwise sum and [Union]() keeps the distinct sums | recursion inserts sums in order. A test for a sum in the original set compares three entries, also modulo a positive integer |
| Distinct entries | [DuplicateFreeQ]() can guard a named list of integers | recursion counts the entries absent from the tail. After [Mod]() by a positive integer the count gives the number of represented residue classes |
| Positions from zero | A list of integers is compared with `Range[0, Length[v] - 1]`. | Recursion on the length builds the list of positions, empty at length zero. The comparison uses equality of lists of integers. |
| Integer lists | [Total]() adds the entries and [MemberQ]() tests for a value | recursion starts with zero or no match on the empty list. A membership test by equality needs a known element type for both the list and the entry. In the number theory environment, `Total[Abs[v]]` takes the absolute value of each entry before adding |
| Nonempty lists | `v : {__Integer}` needs at least one integer | the domain is a [Subtype]() of integer lists with positive length. Its elements have a minimum and maximum |
| Ratios of gamma functions | [Simplify]() can use [Gamma]() at numeric arguments | For positive integer $n$ and a fixed positive integer $b$, a shift of $n/b$ by a positive integer multiple of $n$ gives an exact product. |
| Numeric tests | [NumericQ]() includes approximate numbers | an explicit type can restrict a numeric argument to natural numbers, integers or rationals, or a numeric list to integers |
| Recursion on entries | [DeleteDuplicates]() keeps the first occurrence of each value and [Differences]() subtracts neighbors | count distinct entries by their last occurrences. Sum squared differences using the preceding entry. A power sum uses a positive exponent |
| Heads of arguments | a head, `x_Integer`, tested by the match program on each call; an argument of another head is not matched | the argument's type, `x ∶ ℤ`, which a body that takes natural numbers, as [Factorial]() of <code>[TypeTheoryEnvironment]()["NumberTheory"]</code>, does not take: such a function stays an axiom, unless a pattern test `x_Integer?NonNegative` makes the argument a natural number or `"Type"` gives a type, which decides the arguments over their heads; a condition before a call that bounds the argument below by a natural number, as `n >= 0 && IntegerQ[Sqrt[n]]`, makes it one there, the call taking its natural part |
| Conditions on arguments | a pattern test, `m_Integer?Positive`, run by the match program on each call; an argument that fails it is not matched | a type, `m ∶ {m ∶ ℕ /; m > 0}`, whose elements carry a proof of the condition; a literal gets its proof by deciding the condition, and nothing is tested when the function runs; a condition that names an argument before it, `k_Integer /; k <= n`, is a condition of the whole definition |
| Subtraction | of machine integers, `n - 5` negative where `n < 5` | of the integers; the natural numbers' subtraction stops at 0, so [TypeTheoryFormalize]() reads `n - 5` of a natural number `n` in ℤ, unless a condition where it is written says `n >= 5`, `2^n - 1` in ℕ, as $2^n \ge 1$, and a sum to `n - 5` as the sum from 5 of the body at `k - 5` |
| Loops | `Do`, `While`, `Nest` and `Fold`, lowered to a loop that updates variables in place; `Sum` and `Product`, left to the evaluator | a recursion on a natural number; [TypeTheoryFormalize]() reads `Sum` and `Product` as the recursion on their bound, one inside another as a recursion inside a recursion, `Nest`, `Fold` over a range, and a `Do` loop, or a `While` over a counter, that updates locals of `Module` as one, several locals as the pairs of their values, and a `While` with another test as the recursion on its locals, through fuel where one of them decreases, with the locals that stay positive at least 1 and a local that counts down beside a counter that counts up to an argument its test stops at; the digits of a natural number, `IntegerDigits` summed or counted, `DigitCount`, `IntegerReverse` and `IntegerLength`, and `NestWhile` and the number and last of the values of `NestWhileList`, as such a loop |
| Built-in functions | compiled where the compiler has their types, and otherwise called in the evaluator | definitions of an environment: <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> defines [Divisible](), [PrimeQ](), [GCD](), [ExtendedGCD]() of two integers, [LCM](), [DivisorSigma](), [EulerPhi](), [PrimePi](), [Fibonacci](), [LucasL](), [PrimeNu](), [PrimeOmega](), [SquareFreeQ](), [PrimePowerQ](), [MoebiusMu](), [JacobiSymbol](), [KroneckerSymbol](), [CatalanNumber](), [Factorial2](), [Prime](), [NextPrime](), [PartitionsP](), [PartitionsQ](), [CompositeQ](), [BitLength](), [BitAnd](), [BitOr](), [BitXor](), [Subfactorial](), [StirlingS1](), [StirlingS2](), [BellB](), [CarmichaelLambda](), [IntegerExponent](), [IntegerLength](), [SquaresR](), [LiouvilleLambda](), [DigitCount](), [CoprimeQ](), [MersennePrimeExponentQ](), [NumberDigit](), [IntegerReverse](), [PolygonalNumber](), [RamanujanTau](), [BitNot](), [BitShiftLeft](), [BitShiftRight](), [BitGet](), [BitSet](), [BitClear](), [ThueMorse](), [RudinShapiro](), [EulerE](), [DigitSum](), [FactorialPower](), [Hyperfactorial](), [Multinomial](), [PerfectNumberQ](), [FiniteAbelianGroupCount](), [BitFlip](), the lists [IntegerDigits](), [FromDigits](), [Divisors](), [DivisorSum](), [FactorInteger](), [QuotientRemainder](), [PrimitiveRootList](), [IntegerPartitions](), [PowersRepresentations](), [FrobeniusSolve](), [NumberExpand]() and [NumberCompose]() where Wolfram's has a value, the fractions [HarmonicNumber](), [BernoulliB](), [ContinuedFraction](), [FromContinuedFraction](), [FareySequence](), [NumberDecompose](), [Convergents](), [Numerator](), [Denominator]() and [NumeratorDenominator]() and the rounding [Floor](), [Ceiling](), [Round](), [IntegerPart]() and [FractionalPart](), the bounded searches for [MultiplicativeOrder]() and [ModularInverse]() at positive moduli and coprime arguments, [ChineseRemainder]() where its congruences have a solution, [PrimitiveRoot]() of literals where Wolfram's has a value and [NextPrime]()`[n, k]` at a positive $k$, plus the meanings of `Floor[Sqrt[n]]`, `Floor[n^(1/k)]`, `Fibonacci[n, x]`, `LucasL[n, x]` and `BellB[n, x]`, and those Wolfram defines at every integer at negative arguments too, by their meanings for integers; a reading calls them, and a closed instance computes |

[TypeHint]()`[e, type]` is how the compiler is told the type of an expression, and it evaluates to *e*, so code with type hints runs as it is. Elaboration reads it as *e* of that type where the type is one of the type theory, and as *e* alone where it is only the compiler's, as `"MachineInteger"`, which says how *e* is stored; [TypeTheoryFormalize]() reads it as *e*:

```wl
TypeTheoryType[Typed[x, Naturals] |-> TypeHint[x + 1, "MachineInteger"]]
```

<!-- => ℕ → ℕ -->

Both hold their argument: [TypeOf]() types the expression as the compiler would, and [TypeTheoryType]() elaborates it as a term of the type theory. A [TypeTheoryTerm]() kept in a variable stands for the term it holds:

```wl
TypeTheoryType[reflexivity]
```

<!-- => 2 == 2 -->

The compiler of the WolframKernel project has types of its own, of the same kind as [FunctionCompile]()'s: how values are stored, inferred to choose code. [TypeTheoryFormalize]() reads its match programs and Core, which say what a definition does, and leaves the types to elaboration, which gives the mathematical ones. With `"Meaning" -> "Rules"`, it reads the match programs as matches instead, one instruction of the compiler a constant of the type theory, so that both describe the same matching.

In the environment of the machine integers, [TypeTheoryFormalize]() reads the compiler's typed code instead, and the types are the compiler's: a function of `"Integer64"`, a subtype of the integers, whose value is the result or the leave of the typed entry, where the machine would overflow. The compiler gives `pronic` one typed step for $n + 1$ and one for the product:

```wl
pronic[n_Integer] := n (n + 1);
TypeTheoryFormalize[pronic, "Machine"]
```

<!-- => {definition pronic : Integer64 → (Integer64 | Failure) := (n∶Integer64) ↦ confirmBind[machinePlus[n〚"integer"〛, 1], (t3∶Integer64) ↦ machineTimes[n〚"integer"〛, t3〚"integer"〛]]} -->

A function on machine reals, `x_Real`, is read the same way in <code>[TypeTheoryEnvironment]()["MachineReals"]</code>, the machine integers over the rationals with the 64-bit reals, and `"Machine"` stands for that environment where the typed code computes on reals.

An argument `v_List` says no type the compiler can use, so a function of a vector takes its types with it, as [FunctionCompile]() takes them: <code>[Typed]()[*f*, {*types*} -> *result*]</code>. The vector is a `"PackedArray"[A, 1]` of the environment, a list whose length a machine integer holds, and a part read is a step that may leave:

```wl
lastOf[v_List] := v[[-1]];
TypeTheoryFormalize[Typed[lastOf, {"PackedArray"::["Integer64", 1]} -> "Integer64"], "Machine"]
```

<!-- => {definition lastOf : PackedArray[Integer64, 1] → (Integer64 | Failure) := (v∶PackedArray[Integer64, 1]) ↦ arrayPart[v, -1]} -->

The mathematical meaning of the same definition, in the integers, has no leave:

```wl
TypeTheoryFormalize[pronic, "Integers"]
```

<!-- => {definition pronic := (n ∶ ℤ) ↦ n (n + 1)} -->
