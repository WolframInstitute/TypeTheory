---
Template: TechNote
Name: Foundations
Title: 13. Foundations
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/Foundations
Keywords: [foundations, higher-order logic, Hilbert epsilon, ZF, ZFC, Grothendieck universe, extensional type theory, equality reflection, transport, rules, computation, axiom, rewrite rule, definitional equality, propositional equality, Prop, proof irrelevance, impredicative, predicative, uniqueness of identity proofs, axiom K, function extensionality, propositional extensionality, univalence, equivalence, cubical, De Morgan, Cartesian, Glue type, quotient, choice, excluded middle, Martin-Löf, calculus of inductive constructions]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, ThePrelude, ZermeloFraenkelSetTheory, HomotopyTypeTheory, CubicalTypeTheory, Paradoxes, Quantities, CompilerCorrectness, LogicsInsideTypeTheory, MathematicsAcrossFoundations]
---

A type theory has two parts. Its rules say what the kernel allows and what it computes; its declarations say what an environment assumes. [TypeTheoryRules]() holds the rules as a value, and every [TypeTheoryEnvironment]() carries the rules it was started with. This tutorial is a short course in the foundations these choices make: how each kind of constant computes, the two kinds of equality, predicative and impredicative universes, and extensionality and univalence, each in the forms the different rules give it, with the way this paclet has each one: in the rules, as a theorem, or as an axiom.

The table lists the native rules, the library models built on them and a translation between theories. For examples of how these choices affect theorems, see [Mathematics Across Foundations](paclet:WolframInstitute/TypeTheory/tutorial/MathematicsAcrossFoundations).

| Foundation | Universe of propositions | Equality | Univalence | Environments |
| --- | --- | --- | --- | --- |
| `"CalculusOfInductiveConstructions"` | Prop, impredicative, proof-irrelevant | any two proofs equal | contradicts the rules | <code>[TypeTheoryEnvironment]()["Prelude"]</code>, `"Constructive"` and those built on them |
| `"MartinLofTypeTheory"` | none: every universe predicative | two paths may differ | an axiom | <code>[TypeTheoryEnvironment]()["HomotopyTypeTheory"]</code>, with rewrite rules |
| `"CubicalTypeTheory"`, `"Cubical" -> "DeMorgan"` | none | paths are functions of an interval | a theorem that computes | <code>[TypeTheoryEnvironment]()["Cubical"]</code> |
| Church’s higher-order logic ([library embedding](tutorial/ThePrelude)) | Prop as the truth type | Extensional equality of functions and propositions | Outside the simple fragment | <code>[TypeTheoryEnvironment]()["HigherOrderLogic"]</code> defines Hilbert’s $\varepsilon$ on inhabited simple types |
| extensional type theory (worked translation) | Prop in the target prelude | equality reflection in the source, explicit transport in the target | incompatible with reflection for the same equality | the example uses the prelude |
| ZF ([library model](tutorial/ZermeloFraenkelSetTheory)) | Prop for formulas | Sets with the same members are equal | Outside the set language | The ZF axioms hold in the model built by <code>[TypeTheoryEnvironment]()["ZFC"]</code> |
| ZFC ([library model](tutorial/ZermeloFraenkelSetTheory)) | Prop for formulas | The same extensional equality | Outside the set language | The model also validates the axiom of choice |
| Tarski–Grothendieck ([one universe](tutorial/ZermeloFraenkelSetTheory)) | Prop for formulas | The lift preserves and reflects equality | Outside the set language | The ZFC library constructs one Grothendieck universe across two levels. The full Tarski axiom asks that every ambient set belong to some Grothendieck universe |

## Rules and Declarations

The prelude follows the calculus of inductive constructions:

```wl
Information[$TypeTheoryEnvironment, "Rules"]["Name"]
```

<!-- => "CalculusOfInductiveConstructions" -->

Those rules have a universe of propositions, Prop, quotient types, no rewrite rules, no quantities and no cubical type theory:

```wl
TypeTheoryRules["CalculusOfInductiveConstructions"] /@ {"Prop", "Quotients", "RewriteRules", "Quantities", "Cubical"}
```

<!-- => {True, True, False, False, False} -->

Without quotient types, they are the rules of Rocq's kernel. With quantities, a binder may say that the code that runs uses its variable at most once, or never; the tutorial *Erased and Affine Variables* has them.

Martin-Löf type theory has no Prop:

```wl
TypeTheoryRules["MartinLofTypeTheory"]["Prop"]
```

<!-- => False -->

Every setting but one is [True]() or [False](). The setting `"Cubical"` names the cubical type theory the rules have, or is [False]() for none. Cubical type theory has the interval with meet, join and reversal, a De Morgan algebra, and the tutorial *Cubical Type Theory* has it:

```wl
TypeTheoryRules["CubicalTypeTheory"]["Cubical"]
```

<!-- => "DeMorgan" -->

## How Constants Compute

Under any rules, a definition unfolds to its value. Here is the prelude with a definition:

```wl
double = TypeTheoryEnvironment[{TypeTheoryDefinition[Double, n |-> n + n]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

`Double[4]` unfolds and computes:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Double[4], double]]
```

<!-- => 8 -->

A recursor applied to a constructor takes the case for that constructor, here the second case, for `true`:

```wl
WeakHeadNormalForm[TypeTheoryTerm[InductiveRecursor[Booleans][Naturals &, 0, 1, True]]]
```

<!-- => 1 -->

The arithmetic of the natural numbers computes on literals with the Wolfram Language's own integers. [TypeTheoryNaturalNumbers]() registers the operations, which the kernel trusts:

```wl
WeakHeadNormalForm[TypeTheoryTerm[123456789 * 987654321 + 2^64]]
```

<!-- => 18568676704822186885 -->

The quotient types compute too: lifting a function to the classes of a relation and applying the lift to a class gives the function's value. Here the classes are those of the relation that relates any two numbers, and the constant function 7 respects it, by reflexivity, the lift's second argument:

```wl
WeakHeadNormalForm[TypeTheoryTerm[QuotientLift[
    7 &,
    {a, b, e} |-> "equalityReflexivity"[7],
    QuotientIntroduction[True &, 5]
]]]
```

<!-- => 7 -->

An axiom never unfolds: it has no value.

```wl
mystery = TypeTheoryEnvironment[{TypeTheoryAxiom[Mystery, Naturals]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Addition recurses on its second argument, so `Mystery + 0` computes, but `0 + Mystery` stays as it is, waiting for a constructor the axiom never gives. The kernel reduces the addition by its two defining equations, $t + 0 = t$ and $t + (s + 1) = (t + s) + 1$, so a stuck sum stays a sum rather than unfolding into its recursor:

```wl
{WeakHeadNormalForm[TypeTheoryTerm[Mystery + 0, mystery]], WeakHeadNormalForm[TypeTheoryTerm[0 + Mystery, mystery]]}
```

<!-- => {Mystery, 0 + Mystery} -->

A theorem never unfolds either: what it states is all that is used of it.

## Two Kinds of Equality

Two terms are definitionally equal when they compute to the same term. The kernel decides this equality itself, by computing, and a term of one type is a term of every type definitionally equal to it. Within a function, $n + 0$ computes to $n$, but $0 + n$ waits for $n$, so the two functions differ by this equality:

```wl
{
    DefinitionallyEqualQ[TypeTheoryTerm[Typed[n, Naturals] |-> n + 0], TypeTheoryTerm[Typed[n, Naturals] |-> n]],
    DefinitionallyEqualQ[TypeTheoryTerm[Typed[n, Naturals] |-> 0 + n], TypeTheoryTerm[Typed[n, Naturals] |-> n]]
}
```

<!-- => {True, False} -->

The other equality is a proposition, $a = b$, written `a == b`: a type whose elements are proofs. It is an inductive type with one constructor, reflexivity, $\mathrm{refl}_a : a = a$, and its recursor, path induction, says that to prove a statement $P(b, p)$ about every $b$ and every proof $p : a = b$ it is enough to prove $P(a, \mathrm{refl}_a)$. That $0 + n = n$ holds for every $n$ is a theorem of the prelude, proved by induction on $n$, while no computation shows it:

```wl
$TypeTheoryEnvironment["additionZeroLeft"]
```

<!-- => theorem additionZeroLeft : ∀_n∶ℕ 0 + n == n -->

Definitional equality is decided and never proved; propositional equality is proved and never decided. The rules differ in how much they say about the proofs of an equality. Path induction alone does not prove that any two proofs of $a = b$ are equal, the uniqueness of identity proofs. Rules that add it, as the axiom K does, make every type a set, whose elements are equal in at most one way. Martin-Löf type theory leaves it out, and in homotopy type theory the proofs of an equality are paths, two of which may differ.

## Predicative and Impredicative Universes

With Prop, any two proofs of a proposition are equal by computation, so reflexivity proves them equal. This is proof irrelevance, and it gives the uniqueness of identity proofs:

```wl
TypeTheoryCheck[
    TypeTheoryTerm[{p, q} |-> "equalityReflexivity"[p]],
    TypeTheoryTerm[ForAll[{Typed[p, 2 + 2 == 4], Typed[q, 2 + 2 == 4]}, p == q]]
]
```

<!-- => Success["TypeChecked", ...] -->

The HoTT environment follows Martin-Löf type theory:

```wl
hott = TypeTheoryEnvironment["HomotopyTypeTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 41 constants -->

There, two paths from the base point of the circle to itself are not equal by computation:

```wl
TypeTheoryCheck[
    TypeTheoryTerm[{p, q} |-> "equalityReflexivity"[p], hott],
    TypeTheoryTerm[ForAll[{Typed[p, "circleBase" == "circleBase"], Typed[q, "circleBase" == "circleBase"]}, p == q], hott]
]
```

<!-- => Failure["TypeMismatch", ...] -->

Prop is also impredicative: a statement about every proposition is a proposition.

```wl
TypeTheoryType[ForAll[{Typed[p, TypeUniverse[0]]}, p]]
```

<!-- => Prop -->

Without Prop every universe is predicative, and a statement about every type lives in a higher universe:

```wl
TypeTheoryType[ForAll[{Typed[A, TypeUniverse[1]]}, A], hott]
```

<!-- => Type 1 -->

As pure type systems, the two rules differ in one place. Both have a sort $\mathrm{Sort}\,u$ for every level $u$, the axioms $\mathrm{Sort}\,u : \mathrm{Sort}\,(u + 1)$, and products by the rule $(\mathrm{Sort}\,u, \mathrm{Sort}\,v, \mathrm{Sort}\,(\mathrm{imax}\,u\,v))$: a function type is in the larger universe of its domain and its codomain, except that one into Prop is in Prop, as [ImpredicativeMaximum]() says. Without Prop no level is 0, and $\mathrm{imax}$ is $\max$. Neither rule is cumulative: a type in $\mathrm{Type}$ is not one in $\mathrm{Type}\,1$, and $\mathrm{Type}\,1$ does not take the natural numbers:

```wl
TypeTheoryType[Typed[Naturals, TypeUniverse[2]]]
```

<!-- => Failure["TypeMismatch", ...] -->

Proof irrelevance, with an equality in Prop eliminating into any type, is what makes univalence contradict the prelude's rules, as the section *Univalence in Three Forms* shows.

## Extensionality

An extensionality principle says that things that behave alike are equal. None follows from path induction alone: each is an axiom, a theorem of another axiom, or a rule, depending on the type theory.

Function extensionality says that two functions equal at every argument are equal, $(\forall x.\, f(x) = g(x)) \Rightarrow f = g$. The two functions above are equal at every argument by `"additionZeroLeft"`, but not definitionally. Function extensionality makes them equal:

```wl
$TypeTheoryEnvironment["functionExtensionality"]
```

<!-- => theorem functionExtensionality : ∀_{α∶Sort u} ∀_{β∶α → Sort v} ∀_{f∶∀_x∶α β[x]} ∀_{g∶∀_x∶α β[x]} (∀_x∶α f[x] == g[x]) ⇒ f == g -->

The prelude proves it from the soundness of quotients, the axiom that a relation's related elements have equal classes: a function is a class of the quotient of functions by pointwise equality, and the class determines the function. So a theorem that uses it rests on that axiom:

```wl
extensional = TypeTheoryEnvironment[{TypeTheoryTheorem[
    LeftZeroIdentityFunction,
    (Typed[n, Naturals] |-> 0 + n) == (Typed[n, Naturals] |-> n),
    "functionExtensionality"["additionZeroLeft"]
]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[LeftZeroIdentityFunction, extensional]]
```

<!-- => <|"quotientSoundness" -> "Proposition"|> -->

The constructive prelude has no axioms, and so no function extensionality, and neither has the HoTT environment, where it follows from univalence but is not among its declarations:

```wl
{KeyExistsQ[TypeTheoryEnvironment["Constructive"], "functionExtensionality"], KeyExistsQ[hott, "functionExtensionality"]}
```

<!-- => {False, False} -->

In cubical type theory, function extensionality is a term that computes. A path is a function of the interval, so a family of paths $p(x)$ from $f(x)$ to $g(x)$ gives the path $i \mapsto (x \mapsto p(x)(i))$ from $f$ to $g$:

```wl
cubical = TypeTheoryEnvironment["Cubical"]
```

<!-- => TypeTheoryEnvironment summary box: 34 constants -->

```wl
cubical["pathFunctionExtensionality"]
```

<!-- => definition pathFunctionExtensionality : ∀_{A∶Type u} ∀_{B∶Type v} ∀_{f∶A → B} ∀_{g∶A → B} (∀_x∶A f[x] ≡ g[x]) → f ≡ g := {A∶Type u} {B∶Type v} ... ↦ h[x, i] -->

It rests on no axiom:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["pathFunctionExtensionality", cubical]]
```

<!-- => <||> -->

Propositional extensionality says that two propositions each of which implies the other are equal, $(p \Leftrightarrow q) \Rightarrow p = q$. The prelude takes it as an axiom:

```wl
$TypeTheoryEnvironment["propositionalExtensionality"]
```

<!-- => axiom propositionalExtensionality : ∀_{a∶Prop} ∀_{b∶Prop} (a ⧦ b) ⇒ a == b -->

In homotopy type theory it is the case of univalence for propositions, where an equivalence is a pair of implications. With choice and the soundness of quotients, it proves excluded middle in the prelude, as Diaconescu showed, so excluded middle rests on all three axioms there:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["excludedMiddle"]]
```

<!-- => <|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|> -->

Under univalence, excluded middle for every type, $\forall A.\, A + \neg A$, a sum that picks one side, is refuted: a choice of an element of every inhabited type would have to be respected by every path between types, and negation gives the Booleans a path to themselves that moves both of their elements. Excluded middle for propositions alone is consistent with univalence.

Function extensionality gives a proof of equality. Equality reflection lets the kernel use that proof when comparing types, as in the extensional theory in the next section.

## Extensional Type Theory

In extensional type theory, *equality reflection* lets a proof $p$ of $a = b$ establish the definitional equality $a \equiv b$ in the same context $\Gamma$.
$$\frac{\Gamma \vdash p : a = b}{\Gamma \vdash a \equiv b}.$$
The proof $p$ disappears from the conclusion. A type checker given only the term and its proposed type may have to discover which equations to prove. In general that problem is undecidable. A system can still check a derivation that supplies the missing evidence.

Following work by Hofmann and Oury, Winterhalter, Sozeau and Tabareau showed how to translate derivations of the extensional theory they studied into intensional type theory with function extensionality and uniqueness of identity proofs ([Eliminating Reflection from Type Theory](https://popl19.sigplan.org/details/CPP-2019/5/Eliminating-Reflection-from-Type-Theory), 2019).

The prelude has both principles. It derives function extensionality from quotient soundness, and proofs of equality in Prop are proof-irrelevant. The paclet has no equality reflection setting or automatic translator for extensional derivations. We can write the translation of a single conversion by hand using *transport*, which carries a value from one type in a family to another along a proof that their indices are equal.

Define a family of types whose value at zero is the Booleans and whose value at every successor is the natural numbers.

```wl
reflection = TypeTheoryEnvironment[{TypeTheoryDefinition[
    ZeroOrSuccessor,
    Typed[k, Naturals] |-> InductiveRecursor[Naturals][TypeUniverse[1] &, Booleans, {j, r} |-> Naturals, k]
]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Addition computes on its second argument. With $n$ a variable, $0 + n$ does not reduce to $n$, even though `"additionZeroLeft"` proves $0 + n = n$. Reflection would let us return `y` unchanged because the two indices would be definitionally equal. The prelude rejects that term.

```wl
TypeTheoryCheck[
    TypeTheoryTerm[{Typed[n, Naturals], Typed[y, ZeroOrSuccessor[n]]} |-> y, reflection],
    TypeTheoryTerm[ForAll[{Typed[n, Naturals]}, ZeroOrSuccessor[n] -> ZeroOrSuccessor[0 + n]], reflection]
]
```

<!-- => Failure["TypeMismatch", ...] -->

To carry `y` from `ZeroOrSuccessor[n]` to `ZeroOrSuccessor[0 + n]`, we need $n = 0 + n$. Reverse the proof with `"equalitySymmetry"` and use the recursor of [Equal]() with `ZeroOrSuccessor` as the family.

```wl
TypeTheoryCheck[
    TypeTheoryTerm[{Typed[n, Naturals], Typed[y, ZeroOrSuccessor[n]]} |-> InductiveRecursor[Equal][{x, t} |-> ZeroOrSuccessor[x], y, "equalitySymmetry"["additionZeroLeft"[n]]], reflection],
    TypeTheoryTerm[ForAll[{Typed[n, Naturals]}, ZeroOrSuccessor[n] -> ZeroOrSuccessor[0 + n]], reflection]
]
```

<!-- => Success["TypeChecked", ...] -->

The distinction matters for paths. In a univalent universe the identity and negation equivalences of the Booleans give distinct paths from the Booleans to themselves. Transport along those paths can give different results. The translation that assumes uniqueness of identity proofs cannot be applied to that path equality.

## Univalence in Three Forms

An equivalence of types is a function with an inverse up to equality, in a form that makes being an equivalence a proposition. Univalence says that equal types and equivalent types are the same: the map that takes a path $A = B$ to an equivalence, the identity for reflexivity, is itself an equivalence,
$$(A = B) \simeq (A \simeq B).$$
Two types with the same structure are then interchangeable in every statement. The three environments that have it give it in three forms.

### An axiom

In the HoTT environment, an equivalence is bi-invertible, a function with a left inverse and a right inverse:

```wl
hott[IsTypeEquivalence]
```

<!-- => inductive IsTypeEquivalence : ∀_{A∶Type u} ∀_{B∶Type v} (A → B) → Type (max u v) | equivalenceProof : ∀_{A∶Type u} ∀_{B∶Type v} ∀_{f∶A → B} ∀_leftInverse∶B → A (∀_x∶A leftInverse[f[x]] == x) → ∀_rightInverse∶B → A (∀_y∶B f[rightInverse[y]] == y) → IsTypeEquivalence[f] -->

Univalence is an axiom there:

```wl
hott["univalence"]
```

<!-- => axiom univalence : ∀_A∶Type u ∀_B∶Type u IsTypeEquivalence[(p∶A == B) ↦ equalityToEquivalence[p]] -->

An axiom does not compute. Carrying `true` along the path that negation gives, `"equivalenceToEquality"["negationEquivalence"]`, stops at the axiom:

```wl
WeakHeadNormalForm[TypeTheoryTerm[HomotopyTransport[X |-> X, "equivalenceToEquality"["negationEquivalence"], "true"], hott]]
```

<!-- => Equal_rec[(z∶Type) (q∶𝔹 == z)↦((X∶Type)↦X)[z],true,equivalenceToEquality[negationEquivalence]] -->

That it gives `false` is the theorem `"univalenceComputation"`, an equation proved up to a path. With it, the universe has two different paths from the Booleans to themselves, so it is not a set:

```wl
hott["universeNotSet"]
```

<!-- => theorem universeNotSet : ¬isSet[Type] -->

This is why univalence contradicts Prop: under the prelude's rules every type is a set.

### A theorem that computes

In cubical type theory, a path is a function from the interval, and univalence is a theorem whose proof computes. An equivalence there is a function whose fibers are contractible:

```wl
cubical[TypeEquivalence]
```

<!-- => definition TypeEquivalence : Type u → Type u → Type u := (A ∶ Type u) (B ∶ Type u) ↦ Σ_f∶A → B IsTypeEquivalence[f] -->

The two forms of an equivalence, bi-invertible and contractible fibers, are logically equivalent, and each is a proposition, so either serves univalence. `"equivalenceToPath"` turns an equivalence into a line of Glue types, and transport along it applies the equivalence, by computation:

```wl
WeakHeadNormalForm[TypeTheoryTerm[CubicalTransport["equivalenceToPath"["negationEquivalence"], 0, "true"], cubical]]
```

<!-- => false -->

### Two cubical type theories

Cubical type theories differ in their interval. The one this paclet has, of Cohen, Coquand, Huber and Mörtberg, gives the interval meet, join and reversal, $i \wedge j$, $i \vee j$ and $1 - i$, a De Morgan algebra, and makes univalence compute through Glue types. The Cartesian cubical type theory of Angiuli, Brunerie, Coquand, Harper, Hou and Licata gives the interval no operations, only its endpoints and variables, and lets a face set two variables equal, a diagonal $i = j$. In return, transport and composition go between any two points of the interval, not only from 0 to 1, and univalence computes through V types:

| | De Morgan, `"Cubical" -> "DeMorgan"` | Cartesian |
| --- | --- | --- |
| interval | $0$, $1$, variables, $\wedge$, $\vee$, $1 - i$ | $0$, $1$, variables |
| faces | $i = 0$, $i = 1$ and their meets and joins | also diagonals $i = j$ |
| transport and composition | from 0 to 1 | from any $r$ to any $s$ |
| univalence through | Glue types | V types |
| in [TypeTheoryRules]() | yes | not yet |

The setting `"Cubical"` names the interval for this reason, and does not yet take the Cartesian one:

```wl
TypeTheoryRules["CubicalTypeTheory", "Cubical" -> "Cartesian"]
```

<!-- => Failure["InvalidRuleSetting", ...] -->

Neither has Prop, whose proof irrelevance univalence contradicts, and both prove function extensionality as a term.

## Axioms That Compute

The kernel has quotient types built in. Their constructor and lift are constants with no definition, and the kernel adds one computation rule: lifting a function to the quotient and applying it to a class gives the function's value, as the prelude's [QuotientLift]() does above. Rules without quotient types, as Rocq's kernel has, can still have them, with axioms for the constants and a [TypeTheoryRewriteRule]() for the rule, which needs rules that allow rewrite rules.

The axioms of the quotient types, under names of their own:

```wl
quotientDeclarations = {
    TypeTheoryAxiom[Classes, ForAll[{TypedImplicit[A, TypeUniverse[u]], Typed[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]]}, TypeUniverse[u]]],
    TypeTheoryAxiom[ClassOf, ForAll[{TypedImplicit[A, TypeUniverse[u]], Typed[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]], Typed[a, A]}, Classes[r]]],
    TypeTheoryAxiom[ClassLift, ForAll[
        {TypedImplicit[A, TypeUniverse[u]], TypedImplicit[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]], TypedImplicit[B, TypeUniverse[v]],
            Typed[f, TypeSpecifier[{A} -> B]], Typed[h, ForAll[{a, b}, r[a, b] \[Implies] f[a] == f[b]]], Typed[q, Classes[r]]},
        B
    ]],
    TypeTheoryAxiom[ClassSoundness, ForAll[
        {TypedImplicit[A, TypeUniverse[u]], TypedImplicit[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]], TypedImplicit[a, A], TypedImplicit[b, A]},
        r[a, b] \[Implies] ClassOf[r, a] == ClassOf[r, b]
    ]]
};
```

The computation rule:

```wl
liftClass = TypeTheoryRewriteRule[ClassLiftComputes, ForAll[
    {Typed[A, TypeUniverse[u]], Typed[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]], Typed[B, TypeUniverse[v]],
        Typed[f, TypeSpecifier[{A} -> B]], Typed[h, ForAll[{a, b}, r[a, b] \[Implies] f[a] == f[b]]], Typed[a, A]},
    ClassLift[f, h, ClassOf[r, a]] -> f[a]
]];
```

The prelude's rules allow no rewrite rules, so the declarations of the prelude, read back with [Normal](), rebuild it under the same rules with rewrite rules allowed:

```wl
rewriting = TypeTheoryEnvironment[TypeTheoryRules["CalculusOfInductiveConstructions", "RewriteRules" -> True], Normal[TypeTheoryEnvironment["Prelude"]]]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

There the quotient is declared with its rule:

```wl
quotient = TypeTheoryEnvironment[rewriting, Append[quotientDeclarations, liftClass]]
```

<!-- => TypeTheoryEnvironment summary box: 283 constants -->

The rule, as declared:

```wl
quotient[ClassLiftComputes]
```

<!-- => rewrite ClassLiftComputes : ∀_A∶Sort u ∀_r∶A → A → Prop ∀_B∶Sort v ∀_f∶A → B ∀_h∶∀_a∶A ∀_b∶A r[a, b] ⇒ f[a] == f[b] ∀_a∶A ClassLift[f, h, ClassOf[r, a]] ⟶ f[a] -->

Negation respects equality of Booleans, so it lifts to the quotient by equality. The relation:

```wl
same = TypeTheoryTerm[{Typed[a, Booleans], Typed[b, Booleans]} |-> a == b, quotient]
```

<!-- => (a∶𝔹) (b∶𝔹) ↦ a == b -->

And the proof that negation respects it:

```wl
respects = TypeTheoryTerm[{Typed[a, Booleans], Typed[b, Booleans], Typed[e, a == b]} |-> "equalityCongruence"[Not, e], quotient]
```

<!-- => (a∶𝔹) (b∶𝔹) (e∶a == b) ↦ equalityCongruence[Not, e] -->

On a class the lift computes. [Not]() and [True]() stand for the Booleans' negation and truth here, since the types say so:

```wl
WeakHeadNormalForm[TypeTheoryTerm[ClassLift[Not, respects, ClassOf[same, True]], quotient]]
```

<!-- => false -->

The prelude's quotient types compute the same way without a rewrite rule, by the kernel's own rule:

```wl
WeakHeadNormalForm[TypeTheoryTerm[QuotientLift[Not, respects, QuotientIntroduction[same, True]], quotient]]
```

<!-- => false -->

The same axioms on the prelude, with no rule, declare the quotient as well:

```wl
stuck = TypeTheoryEnvironment[quotientDeclarations]
```

<!-- => TypeTheoryEnvironment summary box: 282 constants -->

But the lift is stuck:

```wl
WeakHeadNormalForm[TypeTheoryTerm[ClassLift[Not, respects, ClassOf[same, True]], stuck]]
```

<!-- => ClassLift[not, (a∶𝔹) (b∶𝔹) (e∶a == b) ↦ equalityCongruence[not, e], ClassOf[(a∶𝔹) (b∶𝔹) ↦ a == b, true]] -->

And the prelude's rules refuse the rule:

```wl
TypeTheoryEnvironment[Append[quotientDeclarations, liftClass]]
```

<!-- => Failure["RewriteRulesNotAllowed", ...] -->

## Computation Up to a Path

A computation rule that is an axiom, an equation the kernel does not use by itself, holds only up to a proof: a term that needs it to have its type does not check. Homotopy type theory has both kinds. Induction on the circle computes on its base point by a rewrite rule, and on its loop only up to a path, by the axiom `"circleInductionLoop"`:

```wl
Information[hott, "RewriteRules"]
```

<!-- => {circleInductionBase} -->

The circle is a higher inductive type: a type with a constructor of a path, the loop, beside its constructor of a point. The HoTT environment gives it by axioms and a rewrite rule. Cubical type theories can have such types as primitives, with path constructors that are functions of the interval, and the cubical rules here do not have them yet.

## Rewrite Rules Are Trusted

A rewrite rule is assumed, like an axiom, and the kernel does not check that rules agree with each other. Here two rules for `Flip` overlap: on `BitZero`, the first gives `BitOne`, while the second makes `Flip` the identity:

```wl
flips = TypeTheoryEnvironment[rewriting, {
    TypeTheoryInductiveType[Bit, TypeUniverse[1], {BitZero -> Bit, BitOne -> Bit}],
    TypeTheoryAxiom[Flip, TypeSpecifier[{Bit} -> Bit]],
    TypeTheoryRewriteRule[FlipZero, Flip[BitZero] -> BitOne],
    TypeTheoryRewriteRule[FlipAny, ForAll[{b}, Flip[b] -> b]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

By the first rule, `Flip[BitZero]` computes to `BitOne`:

```wl
WeakHeadNormalForm[TypeTheoryTerm[Flip[BitZero], flips]]
```

<!-- => BitOne -->

By the second, `Flip` is the identity:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[b |-> Flip[b], flips], TypeTheoryTerm[Typed[b, Bit] |-> b, flips]]
```

<!-- => True -->

So the kernel accepts a proof that two different constructors are equal, from which anything follows:

```wl
confused = TypeTheoryEnvironment[flips, {TypeTheoryTheorem[
    Confusion,
    BitOne == BitZero,
    "equalityCongruence"[
        Function[{Typed[g, TypeSpecifier[{Bit} -> Bit]]}, g[BitZero]],
        Typed["equalityReflexivity"[b |-> b], (b |-> Flip[b]) == (b |-> b)]
    ]
]}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

The theorem it declares:

```wl
confused[Confusion]
```

<!-- => theorem Confusion : BitOne == BitZero -->

Rules that do not overlap and always terminate, such as the quotient's and the circle's, keep the theory consistent, as long as the axioms they compute with are consistent.

## Translations Between Rules

[TypeTheoryTranslate]() moves the declarations of an environment to other rules, whose kernel checks each of them again, and leaves out those that do not check, with whatever mentions them. Where the rules lose Prop, Prop becomes Type, the lowest universe of types. The constructive prelude in Martin-Löf type theory:

```wl
martinLof = TypeTheoryTranslate[TypeTheoryEnvironment["Constructive"], TypeTheoryRules["MartinLofTypeTheory"]]
```

<!-- => Success["Translated", ...] -->

All of it checks there but the quotient types, which those rules do not have:

```wl
Keys[martinLof["Failures"]]
```

<!-- => {QuotientType} -->

The laws of arithmetic hold there, proved as in the prelude:

```wl
martinLof["Environment"]["additionCommutativity"]
```

<!-- => theorem additionCommutativity : ∀_m∶ℕ ∀_n∶ℕ m + n == n + m -->

Axioms stay behind unless `"Axioms" -> True` asks for them, since an axiom about propositions need not hold of types. Propositional extensionality, kept, does not check there, as [First]() of its failure, the tag, says; if every type counted as a proposition it would be inconsistent:

```wl
First @ TypeTheoryTranslate[TypeTheoryEnvironment["Prelude"], TypeTheoryRules["MartinLofTypeTheory"], "Axioms" -> True]["Failures"]["propositionalExtensionality"]
```

<!-- => "TypeMismatch" -->

The other way, homotopy type theory, univalence and the circle included by `"Axioms" -> True`, goes to the calculus of inductive constructions with rewrite rules, where its theorems, which state types, become definitions:

```wl
TypeTheoryTranslate[TypeTheoryEnvironment["HomotopyTypeTheory"], TypeTheoryRules["CalculusOfInductiveConstructions", "RewriteRules" -> True], "Axioms" -> True]
```

<!-- => Success["Translated", ...] -->

## What the Rules Leave Out

There are two ways a proof engine can cover a logical or type-theoretic framework. It covers a framework natively when the kernel's own judgments enforce its rules and perform its computation directly, as this kernel does for inductive types, quotients, cubical paths and quantities. An encoding builds the framework inside an environment. It can declare axioms, construct a model or define inductive types for formulas and derivations. In [Zermelo-Fraenkel Set Theory](tutorial/ZermeloFraenkelSetTheory) the axioms of ZFC are theorems about a model constructed in the prelude.

One limit applies to every choice of rules. The calculus of inductive constructions with its universe hierarchy has a fixed proof-theoretic strength, so its own consistency and principles beyond that strength cannot be proved inside it without extra axioms. Whenever a theorem relies on such an axiom, [TypeTheoryAxiomClosure]() lists it explicitly.

The table below lists features that [TypeTheoryRules]() does not provide natively, together with what an encoding gives up compared with rules that had the feature built in:

| Feature | What the kernel lacks | What an encoding gives up |
| --- | --- | --- |
| Coinductive types | Greatest fixed points and guarded corecursion ([Infinite Objects](tutorial/InfiniteObjects)) | Streams and infinite trees must be encoded as functions of naturals or coalgebras; bisimilarity requires an explicit proof instead of coinductive computation |
| Induction-recursion and induction-induction | Simultaneous declaration of a type and a decoding function, or of a type together with a family indexed by it (such as contexts and the types valid in them) | Only standard mutual and nested inductive types are native; codes and their interpretations must be staged in separate declarations or encoded with indices |
| Cumulative universes | Automatic lifting of a type from $\mathrm{Type}\,u$ into $\mathrm{Type}\,(u + 1)$ (see [TypeUniverse]()) | A type in one universe does not inhabit a higher universe by subsumption; the reader must insert explicit lifting wrappers or universe-polymorphic definitions |
| Equality reflection | Using a proof of $a = b$ to make $a$ and $b$ definitionally equal | The example in *Extensional Type Theory* supplies the proof and transports the value explicitly |
| Observational equality | Computing equality by the structure of a type, for example by comparing functions pointwise | In the prelude, function extensionality relies on quotient soundness and propositional extensionality is an axiom. Neither supplies such a computation rule |
| Two-level type theory | Strict outer equality and an inner path equality that can satisfy univalence in the same theory | Separate prelude and HoTT environments provide no rules for relating the two levels |
| Strict propositions without impredicativity | A predicative universe of definitionally proof-irrelevant propositions | The prelude couples proof irrelevance with impredicativity. Under Martin-Löf rules a proposition is a type whose elements are pairwise equal by a path |
| Weaker systems of the lambda cube | Restricting the kernel to a subsystem such as System F, System $F_\omega$ or the pure calculus of constructions | One can encode syntax and derivations as inductive types to enforce the restrictions inside the larger theory |
| Higher inductive types | Constructors of paths, such as the loop of the circle, as primitives with their computation rules | Point constructors and their recursor are axioms with rewrite rules, and computation on a path constructor holds only up to a path, as on the circle's loop |
| The Cartesian cubical interval | An interval with diagonals and no connections, transport and composition between any two points, and V types | Cubical rules have the De Morgan interval alone; a development written for the Cartesian one must be restated with connections and Glue types |
| Modal and directed type theories | Native modal type formers $\Box A$ or asymmetric directed hom-types ([Logics Inside Type Theory](tutorial/LogicsInsideTypeTheory)) | Modalities can be studied as an object logic of formulas, models and derivations, but $\Box A$ is data rather than a type former whose terms compute |
| Full linear logic | Linear binders that must be used exactly once, with linear connectives and exponentials | [Erased and Affine Variables](tutorial/Quantities) provides only the quantities $0$, $1$ (at most once) and $\infty$, so affine variables may still be dropped without being consumed |
| Binders as functions | Higher-order abstract syntax with negative constructor fields such as $(T \to T) \to T$ ([A Compiler and Its Proof](tutorial/CompilerCorrectness)) | Strict positivity forbids negative self-reference, so object-language binders must be encoded explicitly (for example with de Bruijn indices), and the reader must define and prove shifting and substitution |

## Summary

| | The prelude's rules | The same with rewrite rules allowed | Martin-Löf rules, as in the HoTT environment | Cubical rules, as in the cubical environment |
| --- | --- | --- | --- | --- |
| a definition, a recursor on a constructor | computes | computes | computes | computes |
| universes | Prop impredicative, the others predicative | the same | all predicative | all predicative |
| two proofs of an equality | equal by computation | equal by computation | two paths need not be equal | two paths need not be equal |
| an axiom | stuck | computes by its rewrite rules | computes by its rewrite rules, where the rules allow them | stuck |
| a quotient's lift on a class | computes | computes | no quotient types | no quotient types |
| function extensionality | a theorem from the soundness of quotients | the same | follows from univalence | a term that computes |
| propositional extensionality | an axiom | an axiom | the case of univalence for propositions | the case of univalence for propositions |
| univalence | contradicts the rules | contradicts the rules | an axiom | a theorem that computes |
| equality reflection | explicit transport instead | explicit transport instead | incompatible with univalence for paths | incompatible with univalence for paths |
