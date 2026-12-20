---
Template: TechNote
Name: LogicsInsideTypeTheory
Title: 25. Logics Inside Type Theory
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/LogicsInsideTypeTheory
Keywords: [modal logic, Kripke model, system K, soundness, axiom T, countermodel, inductive family, deep embedding, object logic, TypeTheoryProof]
RelatedGuides: [TypeTheory]
RelatedTutorials: [Foundations, CompilerCorrectness, ThePrelude, MathematicsAcrossFoundations]
---

When a logic is not built into [TypeTheoryRules](), it can still be studied inside an environment by deep embedding: its formulas are an inductive type, its semantics is a recursive function, and its proofs are an inductive family indexed by formulas. In this tutorial we encode propositional modal logic, Kripke models, and the Hilbert system $\mathbf{K}$, prove soundness by induction on derivations, show that reflexive models validate $\Box \varphi \to \varphi$, and construct a two-world countermodel proving that $\Box p_0 \to p_0$ is not derivable in $\mathbf{K}$.

## Formulas of Modal Logic

A formula of propositional modal logic is an atomic proposition $p_n$ indexed by $n \in \mathbb{N}$, falsity $\bot$, an implication $\varphi \to \psi$, or a necessity $\Box \varphi$. [SetTypeTheoryEnvironment]() adds the inductive type to the default environment:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryInductiveType[ModalFormula, TypeUniverse[1], {
		ModalAtom -> TypeSpecifier[{Naturals} -> ModalFormula],
		ModalFalsity -> ModalFormula,
		ModalImplies -> TypeSpecifier[{ModalFormula, ModalFormula} -> ModalFormula],
		ModalBox -> TypeSpecifier[{ModalFormula} -> ModalFormula]
	}]
}]
```

<!-- => TypeTheoryEnvironment summary box: 284 constants -->

## Kripke Models and Truth

A Kripke model consists of a type of worlds $W$, an accessibility relation $R : W \to W \to \mathrm{Prop}$, and a valuation $V : \mathbb{N} \to W \to \mathrm{Prop}$ saying which atoms hold at each world. `ModalSatisfies` defines truth of a formula at a world $w \in W$ by recursion on `ModalFormula`: each case of [InductiveRecursor]() receives the constructor's fields followed by the recursive truth functions for its subformulas, and $\Box \varphi$ holds at $w$ when $\varphi$ holds at every world `next` accessible from $w$. `ModalValid` states that a formula holds at every world of every Kripke model:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[ModalSatisfies, {
		TypedImplicit[worlds, TypeUniverse[1]],
		Typed[accessible, TypeSpecifier[{worlds, worlds} -> TypeUniverse[0]]],
		Typed[valuation, TypeSpecifier[{Naturals, worlds} -> TypeUniverse[0]]],
		Typed[formula, ModalFormula]
	} |->
		InductiveRecursor[ModalFormula][
			TypeSpecifier[{worlds} -> TypeUniverse[0]] &,
			n |-> w |-> valuation[n, w],
			w |-> False,
			{left, right, leftTruth, rightTruth} |-> w |-> (leftTruth[w] \[Implies] rightTruth[w]),
			{inner, innerTruth} |-> w |-> ForAll[{Typed[next, worlds]}, accessible[w, next] \[Implies] innerTruth[next]],
			formula
		]
	],
	TypeTheoryDefinition[ModalValid, Typed[formula, ModalFormula] |->
		ForAll[
			{
				Typed[worlds, TypeUniverse[1]],
				Typed[accessible, TypeSpecifier[{worlds, worlds} -> TypeUniverse[0]]],
				Typed[valuation, TypeSpecifier[{Naturals, worlds} -> TypeUniverse[0]]],
				Typed[w, worlds]
			},
			ModalSatisfies[accessible, valuation, formula, w]
		]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

Check the type of `ModalValid`: because `Prop` is impredicative, quantifying over every type of worlds still produces a proposition:

```wl
TypeTheoryType[ModalValid]
```

<!-- => ModalFormula → Prop -->

## Derivations of the System K

The modal system $\mathbf{K}$ is an inductive family `ModalDerivation` indexed by the formula it derives. Its constructors are the three classical propositional Hilbert axioms (weakening, implication distribution, and double negation), the modal distribution axiom $\mathbf{K}$ ($\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$), modus ponens, and necessitation:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryInductiveType[ModalDerivation, TypeSpecifier[{ModalFormula} -> TypeUniverse[1]], {
		AxiomWeakening -> ForAll[{Typed[a, ModalFormula], Typed[b, ModalFormula]}, ModalDerivation[ModalImplies[a, ModalImplies[b, a]]]],
		AxiomDistributeImplication -> ForAll[
			{Typed[a, ModalFormula], Typed[b, ModalFormula], Typed[c, ModalFormula]},
			ModalDerivation[ModalImplies[ModalImplies[a, ModalImplies[b, c]], ModalImplies[ModalImplies[a, b], ModalImplies[a, c]]]]
		],
		AxiomDoubleNegation -> ForAll[
			{Typed[a, ModalFormula]},
			ModalDerivation[ModalImplies[ModalImplies[ModalImplies[a, ModalFalsity], ModalFalsity], a]]
		],
		AxiomDistributionK -> ForAll[
			{Typed[a, ModalFormula], Typed[b, ModalFormula]},
			ModalDerivation[ModalImplies[ModalBox[ModalImplies[a, b]], ModalImplies[ModalBox[a], ModalBox[b]]]]
		],
		RuleModusPonens -> ForAll[
			{Typed[a, ModalFormula], Typed[b, ModalFormula], Typed[firstDerivation, ModalDerivation[ModalImplies[a, b]]], Typed[secondDerivation, ModalDerivation[a]]},
			ModalDerivation[b]
		],
		RuleNecessitation -> ForAll[
			{Typed[a, ModalFormula], Typed[subderivation, ModalDerivation[a]]},
			ModalDerivation[ModalBox[a]]
		]
	}]
}]
```

<!-- => TypeTheoryEnvironment summary box: 294 constants -->

Because derivations are ordinary inductive values, derived rules are functions that build derivation trees. `DeriveModalIdentity` constructs a Hilbert proof of $\varphi \to \varphi$, and `BoxIdentityDerivation` applies necessitation to derive $\Box(p_0 \to p_0)$:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[DeriveModalIdentity, Typed[a, ModalFormula] |->
		RuleModusPonens[
			ModalImplies[a, ModalImplies[a, a]],
			ModalImplies[a, a],
			RuleModusPonens[
				ModalImplies[a, ModalImplies[ModalImplies[a, a], a]],
				ModalImplies[ModalImplies[a, ModalImplies[a, a]], ModalImplies[a, a]],
				AxiomDistributeImplication[a, ModalImplies[a, a], a],
				AxiomWeakening[a, ModalImplies[a, a]]
			],
			AxiomWeakening[a, a]
		]
	],
	TypeTheoryDefinition[BoxIdentityDerivation, RuleNecessitation[ModalImplies[ModalAtom[0], ModalAtom[0]], DeriveModalIdentity[ModalAtom[0]]]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 296 constants -->

Its type records the derived formula:

```wl
TypeTheoryType[BoxIdentityDerivation]
```

<!-- => ModalDerivation[ModalBox[ModalImplies[ModalAtom[0], ModalAtom[0]]]] -->

## Soundness of K

Every formula derivable in $\mathbf{K}$ is valid in every Kripke model. The proof goes by structural induction on the derivation tree, checking each axiom and rule directly (using the prelude's `"doubleNegationElimination"` for classical double negation):

```wl
modalSoundnessProof = TypeTheoryProof[
	ForAll[{Typed[formula, ModalFormula], Typed[derivation, ModalDerivation[formula]]}, ModalValid[formula]],
	{
		"Introduce"[formula, derivation],
		"Induction"[derivation],
		"Introduce"[a, b, worlds, accessible, valuation, w, assumption, otherAssumption], "Exact"[assumption],
		"Introduce"[a, b, c, worlds, accessible, valuation, w, distribution, implication, assumption], "Exact"[distribution[assumption, implication[assumption]]],
		"Introduce"[a, worlds, accessible, valuation, w, doubleNegation], "Exact"["doubleNegationElimination"[ModalSatisfies[accessible, valuation, a, w], doubleNegation]],
		"Introduce"[a, b, worlds, accessible, valuation, w, boxImplication, boxAssumption, next, step], "Exact"[boxImplication[next, step, boxAssumption[next, step]]],
		"Introduce"[a, b, firstDerivation, secondDerivation, firstHypothesis, secondHypothesis, worlds, accessible, valuation, w], "Exact"[firstHypothesis[worlds, accessible, valuation, w, secondHypothesis[worlds, accessible, valuation, w]]],
		"Introduce"[a, subderivation, hypothesis, worlds, accessible, valuation, w, next, step], "Exact"[hypothesis[worlds, accessible, valuation, next]]
	}
]
```

<!-- => Proof complete -->

Store the soundness theorem in the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[ModalSoundness, modalSoundnessProof]}][ModalSoundness]
```

<!-- => theorem ModalSoundness : ∀_formula∶ModalFormula ModalDerivation[formula] ⇒ ModalValid[formula] -->

## Reflexive Models and Unprovability of Axiom T

Axiom $\mathbf{T}$ states $\Box \varphi \to \varphi$: what is necessary is true. In any Kripke model whose accessibility relation is reflexive ($\forall u,\; R(u, u)$), $\Box \varphi \to \varphi$ holds at every world:

```wl
reflexiveAxiomTProof = TypeTheoryProof[
	ForAll[
		{
			Typed[worlds, TypeUniverse[1]],
			Typed[accessible, TypeSpecifier[{worlds, worlds} -> TypeUniverse[0]]],
			Typed[valuation, TypeSpecifier[{Naturals, worlds} -> TypeUniverse[0]]],
			Typed[formula, ModalFormula],
			Typed[w, worlds]
		},
		ForAll[{Typed[u, worlds]}, accessible[u, u]] \[Implies]
			ModalSatisfies[accessible, valuation, ModalImplies[ModalBox[formula], formula], w]
	],
	{
		"Introduce"[worlds, accessible, valuation, formula, w, reflexive, boxHypothesis],
		"Exact"[boxHypothesis[w, reflexive[w]]]
	}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[ReflexiveValidatesAxiomT, reflexiveAxiomTProof]}][ReflexiveValidatesAxiomT]
```

<!-- => theorem ReflexiveValidatesAxiomT : ∀_worlds∶Type ∀_accessible∶worlds → worlds → Prop ∀_valuation∶ℕ → worlds → Prop ∀_formula∶ModalFormula ∀_w∶worlds (∀_u∶worlds accessible[u, u]) ⇒ ModalSatisfies[accessible, valuation, ModalImplies[ModalBox[formula], formula], w] -->

Without reflexivity, however, $\Box p_0 \to p_0$ can fail. Build a two-world model with worlds `OriginWorld` and `TargetWorld`, where `OneStepRelation` relates only `OriginWorld` to `TargetWorld` (so `OriginWorld` is not accessible from itself), and `TargetOnlyValuation` makes $p_0$ true only at `TargetWorld`:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryInductiveType[TwoWorld, TypeUniverse[1], {
		OriginWorld -> TwoWorld,
		TargetWorld -> TwoWorld
	}],
	TypeTheoryDefinition[OneStepRelation, {Typed[u, TwoWorld], Typed[v, TwoWorld]} |->
		InductiveRecursor[TwoWorld][
			TypeSpecifier[{TwoWorld} -> TypeUniverse[0]] &,
			w |-> InductiveRecursor[TwoWorld][TypeUniverse[0] &, False, True, w],
			w |-> False,
			u
		][v]
	],
	TypeTheoryDefinition[TargetOnlyValuation, {Typed[n, Naturals], Typed[w, TwoWorld]} |->
		InductiveRecursor[TwoWorld][TypeUniverse[0] &, False, True, w]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 304 constants -->

At `OriginWorld`, every accessible world is `TargetWorld`, where $p_0$ holds, so $\Box p_0$ is true while $p_0$ itself is false; hence $\Box p_0 \to p_0$ fails there:

```wl
countermodelAxiomTProof = TypeTheoryProof[
	! ModalSatisfies[OneStepRelation, TargetOnlyValuation, ModalImplies[ModalBox[ModalAtom[0]], ModalAtom[0]], OriginWorld],
	{
		"Introduce"[assumption],
		"Apply"[assumption],
		"Introduce"[next],
		"Induction"[next],
		"Introduce"[step], "Exact"[step],
		"Introduce"[step], "Exact"["trueIntroduction"]
	}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[CountermodelRefutesAxiomT, countermodelAxiomTProof]}][CountermodelRefutesAxiomT]
```

<!-- => theorem CountermodelRefutesAxiomT : ¬ModalSatisfies[OneStepRelation, TargetOnlyValuation, ModalImplies[ModalBox[ModalAtom[0]], ModalAtom[0]], OriginWorld] -->

Combining soundness with the countermodel proves that $\Box p_0 \to p_0$ has no derivation in $\mathbf{K}$:

```wl
axiomTNotDerivableProof = TypeTheoryProof[
	ModalDerivation[ModalImplies[ModalBox[ModalAtom[0]], ModalAtom[0]]] \[Implies] False,
	{
		"Introduce"[derivation],
		"Exact"[CountermodelRefutesAxiomT[ModalSoundness[ModalImplies[ModalBox[ModalAtom[0]], ModalAtom[0]], derivation, TwoWorld, OneStepRelation, TargetOnlyValuation, OriginWorld]]]
	}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[AxiomTNotDerivable, axiomTNotDerivableProof]}][AxiomTNotDerivable]
```

<!-- => theorem AxiomTNotDerivable : ModalDerivation[ModalImplies[ModalBox[ModalAtom[0]], ModalAtom[0]]] ⇒ False -->

## What Is Native and What Is Encoded

In this deep embedding, formulas and derivations of $\mathbf{K}$ are inductive data, and Kripke satisfaction is an ordinary function defined by recursion. That lets the kernel prove metatheorems about the object logic, such as soundness and the unprovability of $\Box p_0 \to p_0$, using only the three prelude axioms that `"doubleNegationElimination"` rests on: `"choice"`, `"quotientSoundness"` and `"propositionalExtensionality"`. [TypeTheoryAxiomClosure]() lists them explicitly:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[ModalSoundness]]
```

<!-- => <|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|> -->

What this encoding gives up is modal computation at the level of types. In a native modal type theory, $\Box A$ is a type former of the kernel itself, with modal contexts and box introduction and elimination rules whose terms compute directly. Because [TypeTheoryRules]() has no modal type former, a term of type `ModalDerivation[ModalBox[a]]` is only a syntax tree representing a derivation, not a boxed program that reduces, and every logical step of the object logic must be written out explicitly as constructor applications rather than as functions in the ambient type theory.

Restore the default environment to `"Prelude"`:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
