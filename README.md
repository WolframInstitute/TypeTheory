# TypeTheory

A proof engine for the Calculus of Inductive Constructions, written
in the Wolfram Language. Terms are ordinary Wolfram Language expressions built from built-in symbols
(`Function`, `Typed`, `ForAll`, `Implies`, `Equal`, `Plus`, ...). A small trusted kernel checks them,
and tactics build proofs step by step in a notebook.

The kernel checks the terms that elaboration, tactics and automated provers produce.
For whole environments, it can also use a native library compiled from Wolfram Language.
[LeanLink](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink) is an optional bridge
for translating declarations to and from Lean.

See the [changelog](CHANGELOG.md) for released versions and work in progress.

## Loading

Use Wolfram Language 15.0 or later. To install the published paclet and load it, run

```wolfram
PacletInstall[ResourceObject["https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/TypeTheory"]]
Needs["WolframInstitute`TypeTheory`"]
```

To work from a checkout, start a fresh kernel and load the directory containing `PacletInfo.wl`.

```wolfram
PacletDirectoryLoad["path/to/TypeTheory/TypeTheory"]
Needs["WolframInstitute`TypeTheory`"]
```

Reading Wolfram Language definitions with [TypeTheoryFormalize](docs/paclet/en/Symbols/TypeTheoryFormalize.md)
requires a compiler paclet. TypeTheory prefers **Wolfram/Kernel** and falls back to
**Wolfram/KernelCompiler** if only the earlier name is installed. To install the compiler, run

```wolfram
PacletInstall[ResourceObject["https://www.wolframcloud.com/obj/nikm/DeployedResources/Paclet/Wolfram/Kernel"]]
```

## Documentation

The [documentation site](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory) covers
the published paclet. For this checkout, start with the [guide](docs/paclet/en/Guides/TypeTheory.md)
or browse the [tutorials](docs/paclet/en/Tutorials) and [symbol reference](docs/paclet/en/Symbols).

- [Getting started](docs/paclet/en/Tutorials/TypeTheoryIntroduction.md) walks through a first proof.
- [Elaboration](docs/paclet/en/Tutorials/Elaboration.md) shows how typed terms appear in a notebook.
- [Programs and proofs](docs/paclet/en/Tutorials/ProgramsAndProofs.md) develops proofs about programs.
- [Foundations](docs/paclet/en/Tutorials/Foundations.md) compares the rules an environment can follow. [Mathematics Across Foundations](docs/paclet/en/Tutorials/MathematicsAcrossFoundations.md) shows what each set of rules proves.
- [Introduction to Quotients](docs/paclet/en/Tutorials/IntroductionToQuotients.md) builds types whose elements are equivalence classes.
- [Automated analysis and discovery](docs/paclet/en/Tutorials/AutomatedAnalysisAndDiscovery.md) explores what follows from definitions and assumptions.

The [documentation guide](docs/paclet/en/DOC_GUIDE.md) explains how to build the Markdown
pages with [PacletPage](https://www.wolframcloud.com/obj/wolframinstitute/PacletPage)
and check the evaluated notebooks. Run `wolframscript -f build_docs.wls` from the repository root.
For release preparation, `wolframscript -f release.wls --dry-run` builds and checks the site
and paclet archive without publishing them.

## A first session

A term carries the environment its constants come from. Without one, it is in the prelude, an
environment of logic, equality and the natural numbers:

```wolfram
TypeTheoryType[2 + 3]
(* ℕ, that is TypeTheoryTerm[NonNegativeIntegers, prelude] *)

WeakHeadNormalForm[TypeTheoryTerm[2 + 3]]
(* 5 *)
```

Declarations are inert constructors until an environment checks them. `TypeTheoryEnvironment[{...}]`
gives the prelude extended with them, and `Append` extends any environment; neither changes the old one:

```wolfram
arithmetic = TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}];
arithmetic[TwoPlusTwo]
(* theorem TwoPlusTwo : 2 + 2 == 4 *)

TypeTheoryEnvironment[{TypeTheoryTheorem[Wrong, 2 + 2 == 5, "equalityReflexivity"[4]]}]
(* Failure["TypeMismatch", ...]: "equalityReflexivity"[4] has type 4 == 4, but the expected type is 2 + 2 == 5 *)
```

A proof by induction, one tactic at a time:

```wolfram
proof = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, 0 + n == n]];
proof = TypeTheoryTactic["Introduce", n][proof];
proof = TypeTheoryTactic["Induction", n][proof];        (* goals 0 + 0 == 0 and 0 + n == n ⇒ 0 + (n + 1) == n + 1 *)
proof = TypeTheoryTactic["Reflexivity"][proof];         (* 0 + 0 == 0 by computation *)
proof = TypeTheoryTactic["Introduce", k, ih][proof];    (* ih : 0 + k == k *)
proof = TypeTheoryTactic["Exact", "equalityCongruence"["successor", ih]][proof];

proved = TypeTheoryEnvironment[{TypeTheoryTheorem[ZeroLeftIdentity, proof]}];
TypeTheoryCheck[TypeTheoryTerm[ZeroLeftIdentity[7], proved], TypeTheoryTerm[0 + 7 == 7]]
(* Success["TypeChecked", ...] *)
```

In a notebook a proof shows its open goals, each as a list of hypotheses over the goal. A term shows
in mathematical notation, with `∧`, `∨`, `¬`, and the natural numbers as `0` and `n + 1`;
a declaration shows as its keyword, its name and its type.

## The language

| Surface term | Meaning |
| --- | --- |
| `Function[{Typed[x, A], ...}, b]` | a function |
| `ForAll[{Typed[x, A], ...}, B]` | a dependent function type, or a universal statement |
| `Implies[A, B]`, `TypeSpecifier[{A, ...} -> B]`, `A -> B` | a function type whose result does not depend on the argument |
| `TypedImplicit[x, A]` | an implicit binder, filled in by elaboration; `Annotation[Typed[x, A], kind]` with `"StrictImplicit"` or `"InstanceImplicit"` gives the other kinds, an instance-implicit one filled in by an instance |
| `Exists[{Typed[x, A]}, p]` | an existential statement |
| `Typed[e, A]` | `e`, checked against `A` |
| `With[{x = v}, b]` | `b` with `x` standing for `v` |
| `TypeUniverse[level]` | a universe: `TypeUniverse[0]` is Prop, `TypeUniverse[1]` is Type, `TypeUniverse[u + 1]` |
| `f[a, b]` | application, curried, with implicit arguments filled in |
| `Construct[f, a, b]` | application with every argument given, implicit ones included |
| `Subscript[c, level, ...]` | the constant `c` at explicit universe levels |
| `t[[i]]` | field `i` of `t`, whose type is a structure |
| `0`, `1`, `2`, ... | natural number literals |
| `RightTee[{Typed[x, A], ...}, B]` | a goal, read as `ForAll` |

Any other symbol or string is a bound variable or a declared constant. A symbol whose value is a
`TypeTheoryTerm` stands for that term, one whose value is a finished `TypeTheoryProof` stands for its
proof, and one whose value is a declared constant stands for it, as `Naturals = NonNegativeIntegers`
does.

`TypeTheoryTerm` has the `HoldFirst` attribute. It has to: `ForAll[Typed[x, A], B]` on its own evaluates
to `B`, and `n + 0 == n` to `True`. The declaration constructors and `TypeTheoryProof` hold their terms
for the same reason. Names are kept in `HoldComplete` throughout, so a symbol with a value never
evaluates inside a term.

## Environments

| Constructor | Declares |
| --- | --- |
| `TypeTheoryAxiom[name, type]` | an axiom |
| `TypeTheoryDefinition[name, value]` | a definition; `value` may be `Typed[v, type]`; `"Instance" -> True` makes it an instance of its type's class, `"Coercion" -> True` a coercion, and `"Opaque" -> True` a definition checked as any other that never unfolds |
| `TypeTheoryTheorem[name, statement, proof]` | a theorem; `TypeTheoryTheorem[name, proof]` takes the statement of a finished proof |
| `TypeTheoryInductiveType[name, type, {c -> type, ...}]` | an inductive type with its constructors and its recursor `InductiveRecursor[name]`; `{name -> type, ...}` declares mutually inductive types |
| `TypeTheoryNaturalNumbers[type, zero, successor, <\|role -> operation, ...\|>]` | the natural numbers that literals belong to, and the operations computed on literals |
| `TypeTheoryRewriteRule[name, ForAll[binders, lhs -> rhs]]` | a computation rule for an axiom, where the rules allow it |
| `TypeTheoryQuotients[]` | the quotient types; `TypeTheoryQuotients[equality, {type, introduction, lift, induction}]` under other names |
| `TypeTheoryCubical[sum]` | the interval, paths, transport, composition and Glue types of cubical type theory, where the rules are cubical |

`TypeTheoryEnvironment[{declaration, ...}]` adds declarations in turn to the default environment, which is
also the environment of any term or proof that names none: the prelude, until
`SetTypeTheoryEnvironment[env]` makes `env` the default (`SetTypeTheoryEnvironment["Prelude"]` sets it
back, and `Block[{$TypeTheoryEnvironment = env}, ...]` sets it for one computation). `TypeTheoryEnvironment[env, {declaration, ...}]` adds
them to `env`, `Append[env, declaration]` adds one, `TypeTheoryEnvironment[]` is empty,
`TypeTheoryEnvironment["Prelude"]` is the prelude itself, `TypeTheoryEnvironment["Constructive"]` is
the prelude without its axioms, `TypeTheoryEnvironment["HomotopyTypeTheory"]` is homotopy type theory,
`TypeTheoryEnvironment["Cubical"]` is cubical type theory, and
`TypeTheoryEnvironment[rules]` is the empty environment of the given `TypeTheoryRules`. An environment behaves like an association of
its constants. `Keys[env]` lists their keys in declaration order and `env[key]` gives one declaration.
In `numbers = TypeTheoryEnvironment["NumberTheory"]`, `numbers[Abs]` gives all three definitions of
absolute value in declaration order. Each has a typed key, so `numbers[Typed[Abs, Integers -> Integers]]`
gives just the integer definition. `Normal[env]` gives the declarations, the
prelude's included, written out exactly, so `TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[env]]`
rebuilds it.

The [environment reference](docs/paclet/en/Symbols/TypeTheoryEnvironment.md) also covers
`"NumberTheory"`, `"HigherOrderLogic"`, `"Machine"`, `"MachineReals"`, `"Wolfram23"` and `"ZFC"`.
A release bundles checked library environments. A source checkout can build them from their declarations.

Use `Export["proofs.wxf", env]` to save an environment or `Export["proofs.tte", env]` to
load its declarations and proofs on demand. Read it with `TypeTheoryEnvironment[File["proofs.tte"]]`.
Loading a compatible file skips replay. Use `TypeTheoryCheck[env]` to check the declarations again.
The [TTE format notes](docs/notes/Format3.md) describe the blocks and their hashes.

### The integers

`TypeTheoryEnvironment["Integers"]` extends the prelude with integers. An integer is a class
of pairs of natural numbers (a, b) standing for a - b. The
operations are lifted from pairs, and the laws of a commutative ring, `"integerAdditionCommutativity"`
through `"integerDistributivity"`, are proved by the tactics themselves: `"Induction"` on each class,
`"quotientSoundness"`, and `"Ring"` on the pairs. With those laws, `"Ring"` proves any identity of
commutative rings over the integers by normal forms of its own, as it does over the natural numbers;
`"integerEqualityDecidable"` decides their equations, so `"Decide"` proves a closed one. There `+`, `*`,
`-`, `^`, the comparisons and negative literals are the integers' wherever the types say so, and a
natural number coerces to an integer:

```wl
integers = TypeTheoryEnvironment["Integers"];
TypeTheoryType[Function[{Typed[x, Integers], Typed[n, Naturals]}, 2 x - 7 <= x + n], integers]   (* ℤ → ℕ → Prop *)
```

Squares are at least 0, `"integerSquareNonnegative"`, and `"integerLessEqualOfMultiple"` gives `x <= y` from
`(d + 1) (y - x) == s` with `0 <= s`. `"SumOfSquares"` proves an inequality with them: Wolfram finds `d`
and a sum `s` of squares of polynomials, by exact linear algebra on a Gram matrix and, where it has free
entries, a diagonally dominant one from linear inequalities or else `SemidefiniteOptimization`; `"Ring"`
proves the equation:

```wl
TypeTheoryProof[ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, x y + y z + z x <= x^2 + y^2 + z^2], integers, {
    "Introduce"[x, y, z],
    "SumOfSquares"                     (* 2 (x^2 + y^2 + z^2 - x y - y z - z x), a sum of three squares *)
}]
```

### The rationals

`TypeTheoryEnvironment["Rationals"]` is the integers' environment with the rationals: classes of pairs
(a, b) of an integer and a natural number, standing for a / (b + 1), so no denominator is 0. The
operations are lifted from pairs, each respecting the relation by a polynomial combination of it that
`"PolynomialReduce"` finds over the integers, and the laws of a commutative ring, `"rationalAdditionCommutativity"`
through `"rationalDistributivity"`, are proved by `"Induction"` on each class, `"quotientSoundness"`, and
`"Ring"` on the equation of integers it leaves. The inverse computes, by recursion on the pair of natural
numbers of the numerator, and `"rationalMultiplicationInverse"` proves `x x^-1 == 1` for `x` not 0, which makes
the rationals a field; `0^-1` is 0. There `+`, `*`, `-`, `/`, `^`, `x^-1` and the comparisons are the
rationals' wherever the types say so, and an integer or a natural number coerces to a rational. `"Ring"`
proves identities of rationals by their classes, and `"rationalEqualityDecidable"` decides equations, so
`"Decide"` settles one of literals:

```wl
rationals = TypeTheoryEnvironment["Rationals"];
TypeTheoryProof[Typed[1/2 + 1/3, Rationals] == 5/6, rationals, {"Decide"}]      (* Proof complete *)
TypeTheoryProof[ForAll[{Typed[x, Rationals]}, x / 2 + x / 3 == 5 x / 6], rationals, {
    "Introduce"[x],
    "Ring"                             (* by the classes of x and of the fractions *)
}]
```

### Quantities

Under `TypeTheoryRules["CalculusOfInductiveConstructions", "Quantities" -> True]` a binder may carry a
quantity, `Typed[x, A, 0]` or `Typed[x, A, 1]`: the code that runs never uses an erased variable, and uses
an affine one at most once, as in BendTT's affine type theory. The kernel counts the uses of each variable
outside the types, and function types differ by their quantities. The rules only reject more, so they are
as consistent as without quantities:

```wl
affine = TypeTheoryTranslate[TypeTheoryEnvironment["Prelude"], TypeTheoryRules["CalculusOfInductiveConstructions", "Quantities" -> True]]["Environment"];
TypeTheoryEnvironment[affine, {TypeTheoryDefinition[Twice, Function[{TypedImplicit[A, TypeUniverse[1], 0], Typed[f, TypeSpecifier[{A} -> A], 1], Typed[x, A]}, f[f[x]]]]}]
(* Failure["QuantityExceeded", ...]: f has quantity 1, but the code that runs uses it more than once *)
```

### Cubical type theory

`TypeTheoryEnvironment["Cubical"]` follows cubical type theory, after Cohen, Coquand, Huber and Mörtberg: a
path is a function of an interval, function extensionality and path induction are terms, transport and
composition compute by the type, and univalence is a path of Glue types along which transport applies the
equivalence. It has no axiom, so transport along univalence computes:

```wl
cubical = TypeTheoryEnvironment["Cubical"];
WeakHeadNormalForm[TypeTheoryTerm[CubicalTransport["equivalenceToPath"["negationEquivalence"], 0, "true"], cubical]]   (* "false" *)
```

### Instances and coercions

Elaboration fills in instances and coercions. An argument of an instance-implicit
binder, `Annotation[Typed[h, class], "InstanceImplicit"]`, is a variable bound by such a binder, or else
the first definition declared with `"Instance" -> True` whose type unifies with the binder's, the latest
declared first, its own instance arguments found in turn. A term whose type does not unify with the one
expected is passed through a definition declared with `"Coercion" -> True` from the one type to the
other, or a chain of at most three. The kernel checks every term elaboration builds with them:

```wl
coerced = TypeTheoryEnvironment[{
    TypeTheoryDefinition[NaturalOfBoolean, Function[{Typed[b, Booleans]},
        InductiveRecursor[Booleans][Function[{Typed[t, Booleans]}, Naturals], 0, 1, b]], "Coercion" -> True]
}];
WeakHeadNormalForm[TypeTheoryTerm["successor"["true"], coerced]]   (* NaturalOfBoolean["true"] + 1 *)
WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2 < 3 && 4 != 5]]]                    (* "true", by the instances of Decidable *)
```

## The prelude

The [prelude](docs/paclet/en/Tutorials/ThePrelude.md) is the default environment unless
`SetTypeTheoryEnvironment` selects another. Its classical logic assumes propositional
extensionality, quotient soundness and choice. It proves function extensionality and the
excluded middle from these assumptions. `TypeTheoryEnvironment["Constructive"]` leaves out
the axioms and the declarations that depend on them.

The prelude also models [Wolfram Language expressions](docs/paclet/en/Tutorials/TheWolframLanguage.md),
strings, sequences, matches, failures and associations. It treats `ExpressionEvaluate` as an
opaque axiom. Use `Information[env, "Theorems"]` to see the theorems and their statements.

- **Logic:** `True` (`"trueIntroduction"`), `False` (`"falseElimination"`), `Not`, `And` (`"andIntroduction"`,
  `"andEliminationLeft"`, `"andEliminationRight"`), `Or` (`"orIntroductionLeft"`, `"orIntroductionRight"`),
  `Equivalent` (`"equivalentIntroduction"`, `"equivalentForward"`, `"equivalentBackward"`, with reflexivity,
  symmetry and transitivity) and `Exists` (`"existsIntroduction"`).
- **Equality:** `Equal` (`"equalityReflexivity"`, `"equalitySymmetry"`, `"equalityTransitivity"`,
  `"equalityCongruence"`, `"equalitySubstitution"`) and `Unequal`, `x != y`.
- **Functions:** `Identity` and `Composition`.
- **Quotients:** the quotient types, `QuotientType[r]`, with `QuotientIntroduction`,
  `QuotientLift` and `QuotientInduction`, declared by `TypeTheoryQuotients[]`: a lift computes on a
  class, and `"quotientSoundness"` is an axiom.
- **Natural numbers:** `NonNegativeIntegers`, or `Naturals` for short, with `"zero"`, `"successor"` and
  `NaturalNumberPredecessor`, registered so that literals are natural numbers; `Plus`, `Times`, `Power`
  and `Subtract` (which stops at 0), each by recursion on its second argument, and computed
  on literals with integers; `LessEqual`,
  inductive (`"lessEqualReflexivity"`, `"lessEqualStep"`), with `Less`, `GreaterEqual`
  and `Greater`.
- **Theorems about them:** commutativity, associativity and distributivity of addition and
  multiplication, the zero, one and successor laws, cancellation of subtraction and of a positive factor,
  the laws of powers, injectivity of the successor, the order's transitivity, antisymmetry,
  irreflexivity and totality, and sums and multiples of inequalities.
- **Booleans:** `Booleans`, with the constants `"false"` and `"true"`, and `"not"`, `"and"` and `"or"`,
  named by strings, by cases on the first argument. `True`, `False`, `Not`, `And` and
  `Or` stand for them where a Boolean is expected, and they show as `true`, `false`, `!`, `&&` and `||`.
- **Decisions:** `Decidable` (`"decidableFalse"`, `"decidableTrue"`), a class, with `DecideProposition[p]`
  giving the Boolean of the decision of `p`, found among the instances, and `"decideSoundness"` the proof
  from one that computes to `"true"`. The instances
  `"naturalNumberEqualityDecidable"` and `"lessEqualDecidable"` decide `==` and `<=` of natural numbers
  through the Boolean comparisons `"equal"` and `"lessEqual"`, which the kernel computes on literals;
  `"notDecidable"`, `"andDecidable"` and `"orDecidable"` combine decisions, and `"trueDecidable"`,
  `"falseDecidable"` and `"booleanEqualityDecidable"` decide `True`, `False` and equations of Booleans.
- **Pairs, sums, options and lists:** `CartesianProductType` (`"pair"`), `DisjointUnionType` (`"left"`,
  `"right"`), `OptionType` (`"none"`, `"some"`) and lists, `{A}` (`{}`, `Prepend[x][l]`);
  `Join`, `Length`, `Map`, `Append` and `Reverse` on lists,
  and their laws `"joinEmptyRight"`, `"joinAssociativity"`, `"lengthJoin"`, `"lengthMap"`, `"mapJoin"`,
  `"mapComposition"`, `"reverseJoin"`, `"reverseReverse"` and `"lengthReverse"`.
- **Classical logic:** `Nonempty` (`"nonempty"`) and `Subtype` (`"subtype"`); the
  axioms `"propositionalExtensionality"`, `"quotientSoundness"` and `"choice"`; `ChosenWitness` with
  `"chosenWitnessProperty"`; and the theorems `"functionExtensionality"`, proved from the soundness of
  quotients, `"excludedMiddle"`, proved by Diaconescu's argument, and
  `"doubleNegationElimination"`.

The elaborator reads `a - b` as `Subtract[a, b]` and `a && b && c` as `a && (b && c)` for propositions
and `(a && b) && c` for Booleans. `True`, `False`, `Not`, `And` and `Or` are propositions or Booleans, as
the type decides: propositions where a type or `Prop` is expected, Booleans where `Booleans` is, and
otherwise whatever the arguments or the term's use allow. A term nothing decides, such as
`True == False`, is ambiguous and gives a `Failure`, and `Typed[True, Booleans]` says which it is.

## Rules and homotopy type theory

The rules the kernel checks by are a value, `TypeTheoryRules`, which every environment carries:
`"CalculusOfInductiveConstructions"` for the prelude, `"MartinLofTypeTheory"`, which has no Prop, and
`"CubicalTypeTheory"`, Martin-Löf type theory with the primitives of cubical type theory. The setting
`"Quantities"` adds binders of quantity 0 and 1 to any of them.
Without Prop every universe is `Type u`, no two proofs of an equality are made equal, recursors
eliminate into `Type u`, and a theorem may state any type. `TypeTheoryEnvironment[rules]` starts an
environment of given rules, and the setting `"RewriteRules"` allows `TypeTheoryRewriteRule` declarations,
which give an axiom computation rules that weak head normalization and definitional equality use.

`TypeTheoryEnvironment["HomotopyTypeTheory"]` is homotopy type theory as in the HoTT book, on Martin-Löf
rules with rewrite rules: `True`, `False` and `Not` as types; `Equal` as the type of paths, with path
induction as its recursor; `HomotopyTransport` and the operations on paths, which compute on reflexivity;
bi-invertible equivalences and the axiom `"univalence"`, with `"universeNotSet"` proved from it; and the
circle, by axioms, with the rewrite rule `"circleInductionBase"` making induction compute on its base
point. On the prelude's rules the same declarations with an equality in Prop prove False, which is why
the HoTT rules refuse one.

`TypeTheoryTranslate[environment, rules]` moves declarations between rules: it replays them on the
empty environment of `rules`, whose kernel checks each again, and leaves out what does not check with
whatever mentions it. Where the rules lose Prop, Prop becomes `Type` and a universe level `l` becomes
`max(l, 1)`, recursor levels following; where they gain it, theorems become definitions. The
constructive prelude translates to Martin-Löf type theory but for the quotient types, and homotopy type
theory to the calculus of inductive constructions with rewrite rules. Axioms are kept only with
`"Axioms" -> True`, since propositional extensionality, for one, does not hold of types.

## Tactics

`TypeTheoryTactic[name, arguments...][proof]` works on the first goal of a `TypeTheoryProof`:

| Tactic | Effect |
| --- | --- |
| `"Introduce", x, ...` | moves the variables or hypotheses of a universal statement, implication or `Not` into the context |
| `"Exact", term` | solves the goal with a term |
| `"Apply", term` | solves the goal with a term applied to new goals, as many as its conclusion needs |
| `"Reflexivity"` | solves `a == b` when the two sides are equal by computation |
| `"Induction", x` | one goal per constructor of the type of `x`, with induction hypotheses; the indices of an inductive family must be variables, and the hypotheses that depend on `x` are generalized; on a class of a quotient, one goal for the class of an element |
| `"Cases", x` | one goal per constructor of the type of `x`, without induction hypotheses |
| `"Generalize", h, ...` | moves the hypotheses `h, ...`, with those that depend on them, back into the goal |
| `"Constructor"` | applies the first constructor of the goal's inductive type that applies |
| `"Assumption"` | solves the goal with a hypothesis |
| `"Rewrite", h` | rewrites the goal with the equation `h`, left to right, or right to left with `"RightToLeft"`; `"At" -> k` rewrites the hypothesis `k` instead |
| `"Change", statement` | replaces the goal by a statement equal to it by computation |
| `"RewriteRepeated", h, ...` | rewrites with the equations until none applies, as `ReplaceRepeated` does where `"Rewrite"` is `Replace`, unfolds each definition among them where it computes, and closes an equation whose sides are equal by computation |
| `"Decide"` | proves a closed statement by computing its decision, the instance of `Decidable` that elaboration finds: the prelude's decide `==` and `<=` of natural numbers and the connectives |
| `"Ring"` | proves an equation of natural numbers that holds in every commutative semiring, by normal forms with proofs from the prelude's laws |
| `"FindInstance"` | proves an existential statement over the natural numbers with witnesses that Wolfram's `FindInstance` finds |
| `"Witness"` | proves an existential statement over the natural numbers or the integers with values that Wolfram finds, by `FindInstance` or smallest first, or with values given, the instance decided by computation |
| `"Counterexample"` | proves the negation of a universal statement from values at which it fails that Wolfram finds, smallest first, or values given |
| `"PolynomialReduce"` | proves an equation from the equations among the hypotheses, by a polynomial combination whose cofactors Wolfram finds |
| `"LinearArithmetic"` | proves an inequality, an equation or `False` from the inequalities and equations among the hypotheses, by a linear combination whose multipliers Wolfram finds |
| `"FindEquationalProof"` | proves an equation from equations for all values among the hypotheses, by replaying the proof Wolfram's `FindEquationalProof` finds |
| `"SumOfSquares"` | proves an inequality of integers, or of natural numbers, in `TypeTheoryEnvironment["Integers"]` by a sum of squares that Wolfram finds, a positive multiple of the larger side less the smaller |
| `Automatic` | tries a portfolio of the tactics in turn, on the goal as stated and with its variables and hypotheses introduced, until one closes the goal |

`TypeTheoryProof[statement, env, {tactic1, tactic2, ...}]` runs a list of tactics, and
`TypeTheoryProof[statement, env, Automatic]` tries the portfolio. Nothing a tactic does
is trusted: the finished term is checked by the kernel when the theorem is added to an environment.

`"RewriteRepeated"` unfolds a definition by recursion where it computes, and folds
its recursive calls back, so the laws of lists go through with induction and simplification alone:

```wolfram
TypeTheoryProof[ForAll[{Typed[a, {Naturals}], Typed[b, {Naturals}], Typed[c, {Naturals}]}, Join[Join[a, b], c] == Join[a, Join[b, c]]], {
    "Introduce"[a, b, c],
    "Induction"[a],
    "RewriteRepeated"[Join],                (* Join[{}, m] is m *)
    "Introduce"[x, rest, ih],
    "RewriteRepeated"[Join, ih]             (* Join[Prepend[x][l], m] is Prepend[x][Join[l, m]] *)
}]
```

`"FindInstance"`, `"Witness"`, `"Counterexample"`, `"PolynomialReduce"`, `"LinearArithmetic"`, `"FindEquationalProof"`
and `"SumOfSquares"` ask Wolfram for what a proof needs: witnesses, counterexamples, the cofactors or multipliers of a
combination of the hypotheses, a proof by completion from equational hypotheses, or a sum of squares. The kernel checks the proof built from the answer:

```wolfram
TypeTheoryProof[Exists[{Typed[x, Naturals], Typed[y, Naturals]}, And[x^2 + y^2 == 25, 0 < x, x < y]], {
    "FindInstance"                     (* x = 3, y = 4, checked by computing *)
}]
TypeTheoryProof[Not[ForAll[{Typed[n, Naturals]}, n^2 <= 2^n]], {
    "Counterexample"                   (* n = 3, where 9 <= 8 is decided false *)
}]
TypeTheoryProof[ForAll[{Typed[x, Naturals], Typed[y, Naturals]}, Implies[x + y == 10, Implies[x == 2 y + 1, x y == 21]]], {
    "Introduce"[x, y, h, k],
    "PolynomialReduce"                 (* cofactors over thirds, checked by "Ring" *)
}]
```

## How it works

```
TypeTheory/Kernel/
  Terms/CoreTerms.wl           core terms (locally nameless) and universe levels
  Terms/SurfaceSyntax.wl       held syntax trees; reading core terms back, for display or exactly
  Terms/Formatting.wl          notebook display of terms, declarations and proofs
  Checking/Rules.wl            the rules an environment is checked by: TypeTheoryRules
  Checking/TypeChecking.wl     the kernel: inference, reduction, definitional equality, projections
  Checking/InductiveTypes.wl   checking inductive families and generating recursors
  Checking/NaturalNumbers.wl   registering the natural numbers for literals
  Checking/Quotients.wl        the quotient types, and their computation
  Checking/Quantities.wl       binder quantities and the live check of erased and affine variables
  Checking/Cubical.wl          the interval, paths, transport, composition and Glue types
  Checking/Environment.wl      environments as stores of definitions, and kernel failures
  Checking/Declarations.wl     the declaration constructors and environments built from them
  Checking/Queries.wl          TypeTheoryType, TypeTheoryCheck, DefinitionallyEqualQ, WeakHeadNormalForm, environments as associations
  Checking/CompiledKernel.wl   the kernel's checking compiled over hash-consed integer terms, for whole environments
  Elaboration/Elaboration.wl   implicit arguments, instances, coercions, universe levels, unification
  Proofs/ProofStates.wl        proof states and tactics
  Proofs/Ring.wl               polynomial identities, with proofs from the prelude's laws
  Proofs/Equational.wl         the proofs of FindEquationalProof, replayed
  Proofs/SumsOfSquares.wl      sums of squares of polynomials, found from Gram matrices
  Library/Prelude.wl           the prelude
  Library/HomotopyTypeTheory.wl  the homotopy type theory environment
  Library/Integers.wl          the integers, a quotient, with their laws proved by the tactics
  Library/Rationals.wl         the rationals, a quotient over the integers, with their laws and inverse
  Library/Cubical.wl           the cubical environment: paths, equivalences and univalence that computes
```

The trusted part is `CoreTerms.wl`, `TypeChecking.wl`, `InductiveTypes.wl`, `NaturalNumbers.wl`,
`Quotients.wl`, `Quantities.wl`, `Cubical.wl`, `Environment.wl` and the core declaration functions: about
4,000 lines with their comments and usage messages, a thousand of them the cubical rules, which an
environment uses only under cubical rules. Elaboration and tactics produce terms that the kernel checks again with no metavariables
left, so a mistake outside the kernel can make a proof fail but cannot make a false statement a theorem.
Kernel answers are `Failure` objects, never messages.

`CompiledKernel.wl` is the same checking, one function for each of `TypeChecking.wl`'s, compiled with
`FunctionCompile` over terms interned as integers, and trusted as it is. `TypeTheoryCheck` checks a whole
environment with it, and `TypeTheoryEnvironment[env, declarations, Method -> "Compiled"]` a batch of
declarations, where the paclet has a library for the platform (`scripts/compile_kernel.wls` builds it): on
Mathlib cones imported through LeanLink it checks faster than Lean's own kernel replays them, and a whole
`TypeTheoryCheck` takes four to six times Lean's replay, against about sixty-five with `TypeChecking.wl`.

Definitional equality unfolds definitions lazily: of two applications of different
definitions, the one whose definition is higher, defined in terms of the other, unfolds one step, and the
two are compared again, so that two applications of the same definition are compared by their arguments
before either computes. A definition's height is one more than the greatest height of the definitions
its value mentions.

A store can be changed by hand. `TypeTheoryCheck[environment]` replays every declaration from scratch
and compares each stored record with the record that checking it produces, so a forged theorem or
recursor is caught. See [docs/notes/Kernel.md](docs/notes/Kernel.md) for the design decisions, and
[docs/research/TypeTheoryEngine.html](docs/research/TypeTheoryEngine.html) for the full design.

## Tests

```bash
wolframscript -f scripts/run_tests.wls
```

The suite has 309 tests in `TypeTheory/Tests/`, mirroring the kernel layout. They include rejecting
forged declarations: a wrong proof, a negative occurrence, an oversized universe, large elimination
from `Or`, data projected out of a proof, `Type : Type`, a lift of a quotient whose proof is wrong, an
equality that is not the identity type, a definition that copies an affine variable, a recursion on an
affine number, a transport along a line that is not constant on its face, and tampered environment
records; and, on the prelude's rules, the HoTT library proving False with an equality in Prop.

## Not yet

- Deciding the order of the integers and the rationals; normal forms of the rationals' own in `"Ring"`;
  sums of squares with rational coefficients, and inequalities from hypotheses by the Positivstellensatz.
- Induction on mutual or nested types, and on indexed families whose indices are not variables, in the
  tactic.
- Composition in a universe and higher inductive types in the cubical rules, so that transport along a
  concatenation of univalence paths computes; truncations; BendTT's own relaxations, a universe in itself
  and no positivity, which its consistency proof covers and these rules do not.
- Higher-order unification beyond patterns.
- A compiled kernel (`FunctionCompile` over an array encoding of terms).
