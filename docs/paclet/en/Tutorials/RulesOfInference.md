---
Template: TechNote
Name: RulesOfInference
Title: 26. Rules of Inference
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/RulesOfInference
Keywords: [rules of inference, modus ponens, modus tollens, modus non excipiens, syllogism, dilemma, De Morgan, replacement rules, quantifiers, intuitionistic, classical, excluded middle, TautologyQ]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, LogicsInsideTypeTheory, RulesAndComputation, Quantities]
---

A rule of inference is a theorem quantified over propositions, `ForAll[{Typed[p, TypeUniverse[0]], ...}, premises \[Implies] conclusion]`, where `TypeUniverse[0]` is the universe of propositions, shown as `Prop`. Using a rule is applying that theorem, first to concrete propositions (substitution) and then to proofs of its premises (detachment). Working in the prelude, this tutorial proves the classical and intuitionistic rules of inference, shows which proofs need the excluded middle and which use no axioms at all, and compares kernel-checked proof terms with Wolfram's truth tables.

## Modus Ponens Is Application

Modus ponens ($P \to Q,\; P \vdash Q$) is not a theorem you need to declare. Because an implication $P \to Q$ is a function from proofs of $P$ to proofs of $Q$, detaching $Q$ is simply applying the function to a proof of $P$. [TypeTheoryProofTree]() displays that application as the implication-elimination step `→E`:

```wl
TypeTheoryProofTree[TypeTheoryTerm[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[implication, p \[Implies] q], premise} |-> implication[premise]]]
```

<!-- => (((p ⇒ q   p) / q →E) / (p ⇒ q) →I) / ((p ⇒ q) ⇒ p ⇒ q) →I -->

Every other rule of inference is stated as a theorem in the prelude and proved by the kernel's propositional and quantifier tactics: `"Intuitionistic"` builds a proof term without axioms, while `"Classical"` splits atoms by the prelude's `"excludedMiddle"`.

## Conditionals and Negation

The conditional and negation rules divide cleanly between intuitionistic rules (modus tollens, hypothetical syllogism, negation introduction, ex contradictione quodlibet, double negation introduction) and classical rules that require the excluded middle (double negation elimination, classical reductio, Peirce's law). [SetTypeTheoryEnvironment]() adds all eight theorems to the default environment:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[ModusTollens, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p \[Implies] q) \[Implies] !q \[Implies] !p],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[HypotheticalSyllogism, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, (p \[Implies] q) \[Implies] (q \[Implies] r) \[Implies] (p \[Implies] r)],
		{"Introduce"[p, q, r], "Intuitionistic"}
	]],
	TypeTheoryTheorem[NegationIntroduction, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p \[Implies] q) \[Implies] (p \[Implies] !q) \[Implies] !p],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[ExContradictioneQuodlibet, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, p \[Implies] !p \[Implies] q],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[DoubleNegationIntroduction, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]]}, p \[Implies] !(!p)],
		{"Introduce"[p], "Intuitionistic"}
	]],
	TypeTheoryTheorem[DoubleNegationElimination, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]]}, !(!p) \[Implies] p],
		{"Introduce"[p], "Classical"}
	]],
	TypeTheoryTheorem[ClassicalReductio, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (!p \[Implies] q) \[Implies] (!p \[Implies] !q) \[Implies] p],
		{"Introduce"[p, q], "Classical"}
	]],
	TypeTheoryTheorem[PeirceLaw, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, ((p \[Implies] q) \[Implies] p) \[Implies] p],
		{"Introduce"[p, q], "Classical"}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

The eight statements as declared:

```wl
Map[$TypeTheoryEnvironment, {
	ModusTollens, HypotheticalSyllogism, NegationIntroduction, ExContradictioneQuodlibet,
	DoubleNegationIntroduction, DoubleNegationElimination, ClassicalReductio, PeirceLaw
}]
```

<!-- => {theorem ModusTollens : ∀_p∶Prop ∀_q∶Prop (p ⇒ q) ⇒ (¬q) ⇒ ¬p, theorem HypotheticalSyllogism : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop (p ⇒ q) ⇒ (q ⇒ r) ⇒ p ⇒ r, theorem NegationIntroduction : ∀_p∶Prop ∀_q∶Prop (p ⇒ q) ⇒ (p ⇒ ¬q) ⇒ ¬p, theorem ExContradictioneQuodlibet : ∀_p∶Prop ∀_q∶Prop p ⇒ (¬p) ⇒ q, theorem DoubleNegationIntroduction : ∀_p∶Prop p ⇒ ¬(¬p), theorem DoubleNegationElimination : ∀_p∶Prop (¬(¬p)) ⇒ p, theorem ClassicalReductio : ∀_p∶Prop ∀_q∶Prop ((¬p) ⇒ q) ⇒ ((¬p) ⇒ ¬q) ⇒ p, theorem PeirceLaw : ∀_p∶Prop ∀_q∶Prop ((p ⇒ q) ⇒ p) ⇒ p} -->

Applying `ModusTollens` to two concrete propositions substitutes them for $p$ and $q$, leaving a function that takes proofs of the premises and detaches the conclusion:

```wl
TypeTheoryType[ModusTollens[2 == 3, 4 == 5]]
```

<!-- => (2 == 3 ⇒ 4 == 5) ⇒ (¬(4 == 5)) ⇒ ¬(2 == 3) -->

## Conjunction and Disjunction

The fourteen rules for conjunction and disjunction all hold intuitionistically. Here `DisjunctionElimination` is case analysis ($P \to R,\; Q \to R,\; P \lor Q \vdash R$; some textbooks use the name for disjunctive syllogism, declared separately here as `DisjunctiveSyllogism`, also called modus tollendo ponens). Because the prelude has no built-in exclusive-or symbol, `StrongModusPonendoTollens` writes exclusive disjunction out explicitly as $(P \lor Q) \land \neg(P \land Q)$:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[Adjunction, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, p \[Implies] q \[Implies] (p && q)],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[SimplificationLeft, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p && q) \[Implies] p],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[SimplificationRight, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p && q) \[Implies] q],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[AdditionLeft, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, p \[Implies] (p || q)],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[AdditionRight, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, q \[Implies] (p || q)],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctionElimination, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, (p \[Implies] r) \[Implies] (q \[Implies] r) \[Implies] (p || q) \[Implies] r],
		{"Introduce"[p, q, r], "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctiveSyllogism, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p || q) \[Implies] !p \[Implies] q],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[ModusPonendoTollens, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, !(p && q) \[Implies] p \[Implies] !q],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[StrongModusPonendoTollens, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, ((p || q) && !(p && q)) \[Implies] p \[Implies] !q],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[ConstructiveDilemma, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]], Typed[s, TypeUniverse[0]]},
			(p \[Implies] r) \[Implies] (q \[Implies] s) \[Implies] (p || q) \[Implies] (r || s)],
		{"Introduce"[p, q, r, s], "Intuitionistic"}
	]],
	TypeTheoryTheorem[DestructiveDilemma, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]], Typed[s, TypeUniverse[0]]},
			(p \[Implies] q) \[Implies] (r \[Implies] s) \[Implies] (!q || !s) \[Implies] (!p || !r)],
		{"Introduce"[p, q, r, s], "Intuitionistic"}
	]],
	TypeTheoryTheorem[ResolutionRule, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, (p || q) \[Implies] (!p || r) \[Implies] (q || r)],
		{"Introduce"[p, q, r], "Intuitionistic"}
	]],
	TypeTheoryTheorem[AbsorptionRule, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p \[Implies] q) \[Implies] (p \[Implies] (p && q))],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctiveSimplification, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]]}, (p || p) \[Implies] p],
		{"Introduce"[p], "Intuitionistic"}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 300 constants -->

The fourteen conjunction and disjunction rules:

```wl
Map[$TypeTheoryEnvironment, {
	Adjunction, SimplificationLeft, SimplificationRight, AdditionLeft, AdditionRight,
	DisjunctionElimination, DisjunctiveSyllogism, ModusPonendoTollens, StrongModusPonendoTollens,
	ConstructiveDilemma, DestructiveDilemma, ResolutionRule, AbsorptionRule, DisjunctiveSimplification
}]
```

<!-- => {theorem Adjunction : ∀_p∶Prop ∀_q∶Prop p ⇒ q ⇒ p ∧ q, theorem SimplificationLeft : ∀_p∶Prop ∀_q∶Prop (p ∧ q) ⇒ p, theorem SimplificationRight : ∀_p∶Prop ∀_q∶Prop (p ∧ q) ⇒ q, theorem AdditionLeft : ∀_p∶Prop ∀_q∶Prop p ⇒ p ∨ q, theorem AdditionRight : ∀_p∶Prop ∀_q∶Prop q ⇒ p ∨ q, theorem DisjunctionElimination : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop (p ⇒ r) ⇒ (q ⇒ r) ⇒ (p ∨ q) ⇒ r, theorem DisjunctiveSyllogism : ∀_p∶Prop ∀_q∶Prop (p ∨ q) ⇒ (¬p) ⇒ q, theorem ModusPonendoTollens : ∀_p∶Prop ∀_q∶Prop (¬(p ∧ q)) ⇒ p ⇒ ¬q, theorem StrongModusPonendoTollens : ∀_p∶Prop ∀_q∶Prop ((p ∨ q) ∧ ¬(p ∧ q)) ⇒ p ⇒ ¬q, theorem ConstructiveDilemma : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop ∀_s∶Prop (p ⇒ r) ⇒ (q ⇒ s) ⇒ (p ∨ q) ⇒ r ∨ s, theorem DestructiveDilemma : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop ∀_s∶Prop (p ⇒ q) ⇒ (r ⇒ s) ⇒ ((¬q) ∨ ¬s) ⇒ (¬p) ∨ ¬r, theorem ResolutionRule : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop (p ∨ q) ⇒ ((¬p) ∨ r) ⇒ q ∨ r, theorem AbsorptionRule : ∀_p∶Prop ∀_q∶Prop (p ⇒ q) ⇒ p ⇒ p ∧ q, theorem DisjunctiveSimplification : ∀_p∶Prop (p ∨ p) ⇒ p} -->

## Biconditionals

The prelude represents biconditionals with [Equivalent](), introduced by `"equivalentIntroduction"` and eliminated by `"equivalentForward"` and `"equivalentBackward"`. Because `"Intuitionistic"` treats [Equivalent]() as an opaque atom rather than taking it apart, the three intuitionistic biconditional rules apply those prelude constants directly with `"Exact"`:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[BiconditionalIntroduction, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p \[Implies] q) \[Implies] (q \[Implies] p) \[Implies] Equivalent[p, q]],
		{"Introduce"[p, q, forward, backward], "Exact"["equivalentIntroduction"[forward, backward]]}
	]],
	TypeTheoryTheorem[BiconditionalModusPonens, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[p, q] \[Implies] p \[Implies] q],
		{"Introduce"[p, q, equivalence, assumption], "Exact"["equivalentForward"[equivalence, assumption]]}
	]],
	TypeTheoryTheorem[BiconditionalModusTollens, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[p, q] \[Implies] !q \[Implies] !p],
		{"Introduce"[p, q, equivalence, negatedConclusion, assumption], "Exact"[negatedConclusion["equivalentForward"[equivalence, assumption]]]}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 303 constants -->

The three biconditional rules:

```wl
Map[$TypeTheoryEnvironment, {BiconditionalIntroduction, BiconditionalModusPonens, BiconditionalModusTollens}]
```

<!-- => {theorem BiconditionalIntroduction : ∀_p∶Prop ∀_q∶Prop (p ⇒ q) ⇒ (q ⇒ p) ⇒ p ⇔ q, theorem BiconditionalModusPonens : ∀_p∶Prop ∀_q∶Prop (p ⇔ q) ⇒ p ⇒ q, theorem BiconditionalModusTollens : ∀_p∶Prop ∀_q∶Prop (p ⇔ q) ⇒ (¬q) ⇒ ¬p} -->

## Rules of Replacement

Each rule of replacement is an [Equivalent]() theorem; applying `"equivalentIntroduction"` splits it into its two implications. Commutativity, associativity, distributivity, exportation, tautology (idempotence of conjunction and disjunction) and both directions of De Morgan's law for disjunction ($\neg(P \lor Q) \leftrightarrow \neg P \land \neg Q$) hold intuitionistically in both directions. Four equivalences need `"Classical"` in one direction: the forward direction of De Morgan's law for conjunction ($\neg(P \land Q) \Rightarrow \neg P \lor \neg Q$), the backward direction of transposition ($(\neg Q \to \neg P) \Rightarrow (P \to Q)$), the forward direction of material implication ($(P \to Q) \Rightarrow \neg P \lor Q$), and the backward direction of double negation ($\neg\neg P \Rightarrow P$):

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[ConjunctionCommutativity, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[p && q, q && p]],
		{"Introduce"[p, q], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctionCommutativity, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[p || q, q || p]],
		{"Introduce"[p, q], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[ConjunctionAssociativity, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, Equivalent[(p && q) && r, p && (q && r)]],
		{"Introduce"[p, q, r], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctionAssociativity, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, Equivalent[(p || q) || r, p || (q || r)]],
		{"Introduce"[p, q, r], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[ConjunctionDistributivity, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, Equivalent[p && (q || r), (p && q) || (p && r)]],
		{"Introduce"[p, q, r], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctionDistributivity, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, Equivalent[p || (q && r), (p || q) && (p || r)]],
		{"Introduce"[p, q, r], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DeMorganDisjunction, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[!(p || q), !p && !q]],
		{"Introduce"[p, q], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DeMorganConjunction, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[!(p && q), !p || !q]],
		{"Introduce"[p, q], "Apply"["equivalentIntroduction"], "Classical", "Intuitionistic"}
	]],
	TypeTheoryTheorem[TranspositionLaw, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[p \[Implies] q, !q \[Implies] !p]],
		{"Introduce"[p, q], "Apply"["equivalentIntroduction"], "Intuitionistic", "Classical"}
	]],
	TypeTheoryTheorem[MaterialImplication, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Equivalent[p \[Implies] q, !p || q]],
		{"Introduce"[p, q], "Apply"["equivalentIntroduction"], "Classical", "Intuitionistic"}
	]],
	TypeTheoryTheorem[ExportationLaw, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]], Typed[r, TypeUniverse[0]]}, Equivalent[(p && q) \[Implies] r, p \[Implies] q \[Implies] r]],
		{"Introduce"[p, q, r], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DoubleNegationEquivalence, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]]}, Equivalent[p, !(!p)]],
		{"Introduce"[p], "Apply"["equivalentIntroduction"], "Intuitionistic", "Classical"}
	]],
	TypeTheoryTheorem[ConjunctionIdempotence, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]]}, Equivalent[p, p && p]],
		{"Introduce"[p], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]],
	TypeTheoryTheorem[DisjunctionIdempotence, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]]}, Equivalent[p, p || p]],
		{"Introduce"[p], "Apply"["equivalentIntroduction"], "Intuitionistic", "Intuitionistic"}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 317 constants -->

The fourteen rules of replacement:

```wl
Map[$TypeTheoryEnvironment, {
	ConjunctionCommutativity, DisjunctionCommutativity, ConjunctionAssociativity, DisjunctionAssociativity,
	ConjunctionDistributivity, DisjunctionDistributivity, DeMorganDisjunction, DeMorganConjunction,
	TranspositionLaw, MaterialImplication, ExportationLaw, DoubleNegationEquivalence,
	ConjunctionIdempotence, DisjunctionIdempotence
}]
```

<!-- => {theorem ConjunctionCommutativity : ∀_p∶Prop ∀_q∶Prop (p ∧ q) ⇔ (q ∧ p), theorem DisjunctionCommutativity : ∀_p∶Prop ∀_q∶Prop (p ∨ q) ⇔ (q ∨ p), theorem ConjunctionAssociativity : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop ((p ∧ q) ∧ r) ⇔ (p ∧ (q ∧ r)), theorem DisjunctionAssociativity : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop ((p ∨ q) ∨ r) ⇔ (p ∨ (q ∨ r)), theorem ConjunctionDistributivity : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop (p ∧ (q ∨ r)) ⇔ ((p ∧ q) ∨ (p ∧ r)), theorem DisjunctionDistributivity : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop (p ∨ (q ∧ r)) ⇔ ((p ∨ q) ∧ (p ∨ r)), theorem DeMorganDisjunction : ∀_p∶Prop ∀_q∶Prop (¬(p ∨ q)) ⇔ ((¬p) ∧ ¬q), theorem DeMorganConjunction : ∀_p∶Prop ∀_q∶Prop (¬(p ∧ q)) ⇔ ((¬p) ∨ ¬q), theorem TranspositionLaw : ∀_p∶Prop ∀_q∶Prop (p ⇒ q) ⇔ ((¬q) ⇒ ¬p), theorem MaterialImplication : ∀_p∶Prop ∀_q∶Prop (p ⇒ q) ⇔ ((¬p) ∨ q), theorem ExportationLaw : ∀_p∶Prop ∀_q∶Prop ∀_r∶Prop ((p ∧ q) ⇒ r) ⇔ (p ⇒ q ⇒ r), theorem DoubleNegationEquivalence : ∀_p∶Prop p ⇔ ¬(¬p), theorem ConjunctionIdempotence : ∀_p∶Prop p ⇔ (p ∧ p), theorem DisjunctionIdempotence : ∀_p∶Prop p ⇔ (p ∨ p)} -->

## Quantifiers over the Natural Numbers

Over [Naturals](), universal generalization is `"Introduce"`, universal instantiation is function application (`universalProof[m]`), existential generalization is `"Witness"` with the instance's term as the witness, and existential instantiation eliminates an [Exists]() hypothesis with `"Cases"`. For negation duality, $\exists x\, \neg P(x) \Rightarrow \neg \forall x\, P(x)$ is intuitionistic, whereas the converse $\neg \forall x\, P(x) \Rightarrow \exists x\, \neg P(x)$ applies `DoubleNegationElimination` twice:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[UniversalInstantiation, TypeTheoryProof[
		ForAll[{Typed[property, Naturals -> TypeUniverse[0]], Typed[m, Naturals]}, ForAll[{Typed[n, Naturals]}, property[n]] \[Implies] property[m]],
		{"Introduce"[property, m, universalProof], "Exact"[universalProof[m]]}
	]],
	TypeTheoryTheorem[ExistentialGeneralization, TypeTheoryProof[
		ForAll[{Typed[property, Naturals -> TypeUniverse[0]], Typed[m, Naturals]}, property[m] \[Implies] Exists[{Typed[n, Naturals]}, property[n]]],
		{"Introduce"[property, m, instanceProof], "Witness"[m], "Exact"[instanceProof]}
	]],
	TypeTheoryTheorem[ExistentialInstantiation, TypeTheoryProof[
		ForAll[{Typed[property, Naturals -> TypeUniverse[0]], Typed[target, TypeUniverse[0]]},
			Exists[{Typed[n, Naturals]}, property[n]] \[Implies] ForAll[{Typed[n, Naturals]}, property[n] \[Implies] target] \[Implies] target],
		{"Introduce"[property, target, existentialProof, step], "Cases"[existentialProof], "Introduce"[n, witnessProof], "Exact"[step[n, witnessProof]]}
	]],
	TypeTheoryTheorem[ExistentialNegationToNotUniversal, TypeTheoryProof[
		ForAll[{Typed[property, Naturals -> TypeUniverse[0]]},
			Exists[{Typed[n, Naturals]}, !property[n]] \[Implies] !ForAll[{Typed[n, Naturals]}, property[n]]],
		{"Introduce"[property, existentialNegation, universalProof], "Cases"[existentialNegation], "Introduce"[n, negatedInstance], "Exact"[negatedInstance[universalProof[n]]]}
	]],
	TypeTheoryTheorem[NotUniversalToExistentialNegation, TypeTheoryProof[
		ForAll[{Typed[property, Naturals -> TypeUniverse[0]]},
			!ForAll[{Typed[n, Naturals]}, property[n]] \[Implies] Exists[{Typed[n, Naturals]}, !property[n]]],
		{
			"Introduce"[property, negatedUniversal],
			"Apply"[DoubleNegationElimination],
			"Introduce"[noCounterexample],
			"Apply"[negatedUniversal],
			"Introduce"[n],
			"Apply"[DoubleNegationElimination],
			"Introduce"[negatedInstance],
			"Apply"[noCounterexample],
			"Witness"[n],
			"Exact"[negatedInstance]
		}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 322 constants -->

The five quantifier rules:

```wl
Map[$TypeTheoryEnvironment, {
	UniversalInstantiation, ExistentialGeneralization, ExistentialInstantiation,
	ExistentialNegationToNotUniversal, NotUniversalToExistentialNegation
}]
```

<!-- => {theorem UniversalInstantiation : ∀_property∶ℕ → Prop ∀_m∶ℕ (∀_n∶ℕ property[n]) ⇒ property[m], theorem ExistentialGeneralization : ∀_property∶ℕ → Prop ∀_m∶ℕ property[m] ⇒ ∃_n∶ℕ property[n], theorem ExistentialInstantiation : ∀_property∶ℕ → Prop ∀_target∶Prop (∃_n∶ℕ property[n]) ⇒ (∀_n∶ℕ property[n] ⇒ target) ⇒ target, theorem ExistentialNegationToNotUniversal : ∀_property∶ℕ → Prop (∃_n∶ℕ ¬property[n]) ⇒ ¬(∀_n∶ℕ property[n]), theorem NotUniversalToExistentialNegation : ∀_property∶ℕ → Prop (¬(∀_n∶ℕ property[n])) ⇒ ∃_n∶ℕ ¬property[n]} -->

On a concrete existential goal with a numeric witness, `"Witness"` supplies the value and closes the remaining arithmetic equality directly:

```wl
TypeTheoryProof[Exists[{Typed[n, Naturals]}, n + n == 6], {"Witness"[3]}]
```

<!-- => Proof complete -->

## Modus Non Excipiens

In defeasible reasoning, Bart Verheij (2000) formulated *modus non excipiens*: a defeasible rule "as a rule, if $P$ then $Q$", the premise $P$, and the third premise that no exception applies together justify $Q$. Modeling the exception by a proposition $E$ writes the defeasible rule as $(P \land \neg E) \to Q$, from which $P$ and $\neg E$ detach $Q$ intuitionistically:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[ModusNonExcipiens, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[e, TypeUniverse[0]], Typed[q, TypeUniverse[0]]},
			((p && !e) \[Implies] q) \[Implies] p \[Implies] !e \[Implies] q],
		{"Introduce"[p, e, q], "Intuitionistic"}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 323 constants -->

```wl
$TypeTheoryEnvironment[ModusNonExcipiens]
```

<!-- => theorem ModusNonExcipiens : ∀_p∶Prop ∀_e∶Prop ∀_q∶Prop ((p ∧ ¬e) ⇒ q) ⇒ p ⇒ (¬e) ⇒ q -->

Ordinary modus ponens alone, $((P \land \neg E) \to Q),\; P \vdash Q$, is not valid without $\neg E$. Refuting the concrete instance $P = \text{True}$, $E = \text{True}$, $Q = \text{False}$ directly with `"Decide"` gives a counterexample:

```wl
TypeTheoryProof[!(((True && !True) \[Implies] False) \[Implies] True \[Implies] False), {"Decide"}]
```

<!-- => Proof complete -->

When an exception $E$ actually holds, the defeasible rule $(P \land \neg E) \to Q$ is vacuously true while $P$ holds and $Q$ fails. Defeasible reasoning therefore requires the explicit third premise $\neg E$ ruling out exceptions before concluding $Q$.

## Structural Rules

Weakening (ignoring an unused hypothesis) and contraction (using a hypothesis twice) are built into how contexts work in the kernel:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[WeakeningRule, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, p \[Implies] q \[Implies] p],
		{"Introduce"[p, q], "Intuitionistic"}
	]],
	TypeTheoryTheorem[ContractionRule, TypeTheoryProof[
		ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, (p \[Implies] p \[Implies] q) \[Implies] p \[Implies] q],
		{"Introduce"[p, q], "Intuitionistic"}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 325 constants -->

```wl
Map[$TypeTheoryEnvironment, {WeakeningRule, ContractionRule}]
```

<!-- => {theorem WeakeningRule : ∀_p∶Prop ∀_q∶Prop p ⇒ q ⇒ p, theorem ContractionRule : ∀_p∶Prop ∀_q∶Prop (p ⇒ p ⇒ q) ⇒ p ⇒ q} -->

In rules with quantities (see [Erased and Affine Variables](tutorial/Quantities)), annotating a binder with quantity $1$ forbids contraction for that variable while still permitting weakening.

## Intuitionistic Versus Classical Rules

[TypeTheoryAxiomClosure]() checks which axioms each theorem rests on. Every classical rule depends on `"excludedMiddle"`, which the prelude derives from `"choice"`, `"quotientSoundness"` and `"propositionalExtensionality"` by Diaconescu's argument (see [The Prelude](tutorial/ThePrelude)):

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[PeirceLaw]]
```

<!-- => <|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|> -->

Filtering all forty-seven rules declared above selects exactly the eight classical rules; the other thirty-nine return `<||>` and rest on no axiom at all:

```wl
Select[{
	ModusTollens, HypotheticalSyllogism, NegationIntroduction, ExContradictioneQuodlibet,
	DoubleNegationIntroduction, DoubleNegationElimination, ClassicalReductio, PeirceLaw,
	Adjunction, SimplificationLeft, SimplificationRight, AdditionLeft, AdditionRight,
	DisjunctionElimination, DisjunctiveSyllogism, ModusPonendoTollens, StrongModusPonendoTollens,
	ConstructiveDilemma, DestructiveDilemma, ResolutionRule, AbsorptionRule, DisjunctiveSimplification,
	BiconditionalIntroduction, BiconditionalModusPonens, BiconditionalModusTollens,
	ConjunctionCommutativity, DisjunctionCommutativity, ConjunctionAssociativity, DisjunctionAssociativity,
	ConjunctionDistributivity, DisjunctionDistributivity, DeMorganDisjunction, DeMorganConjunction,
	TranspositionLaw, MaterialImplication, ExportationLaw, DoubleNegationEquivalence,
	ConjunctionIdempotence, DisjunctionIdempotence,
	UniversalInstantiation, ExistentialGeneralization, ExistentialInstantiation,
	ExistentialNegationToNotUniversal, NotUniversalToExistentialNegation,
	ModusNonExcipiens, WeakeningRule, ContractionRule
}, TypeTheoryAxiomClosure[TypeTheoryTerm[#]] =!= <||> &]
```

<!-- => {DoubleNegationElimination, ClassicalReductio, PeirceLaw, DeMorganConjunction, TranspositionLaw, MaterialImplication, DoubleNegationEquivalence, NotUniversalToExistentialNegation} -->

The table classifies all forty-seven rules accordingly:

| Family | Intuitionistic (`<||>`) | Classical (`"choice"`, `"quotientSoundness"`, `"propositionalExtensionality"`) |
| --- | --- | --- |
| Conditionals and negation | `ModusTollens`, `HypotheticalSyllogism`, `NegationIntroduction`, `ExContradictioneQuodlibet`, `DoubleNegationIntroduction` | `DoubleNegationElimination`, `ClassicalReductio`, `PeirceLaw` |
| Conjunction and disjunction | `Adjunction`, `SimplificationLeft`, `SimplificationRight`, `AdditionLeft`, `AdditionRight`, `DisjunctionElimination`, `DisjunctiveSyllogism`, `ModusPonendoTollens`, `StrongModusPonendoTollens`, `ConstructiveDilemma`, `DestructiveDilemma`, `ResolutionRule`, `AbsorptionRule`, `DisjunctiveSimplification` | (none) |
| Biconditionals | `BiconditionalIntroduction`, `BiconditionalModusPonens`, `BiconditionalModusTollens` | (none) |
| Rules of replacement | `ConjunctionCommutativity`, `DisjunctionCommutativity`, `ConjunctionAssociativity`, `DisjunctionAssociativity`, `ConjunctionDistributivity`, `DisjunctionDistributivity`, `DeMorganDisjunction`, `ExportationLaw`, `ConjunctionIdempotence`, `DisjunctionIdempotence` | `DeMorganConjunction`, `TranspositionLaw`, `MaterialImplication`, `DoubleNegationEquivalence` |
| Quantifiers | `UniversalInstantiation`, `ExistentialGeneralization`, `ExistentialInstantiation`, `ExistentialNegationToNotUniversal` | `NotUniversalToExistentialNegation` |
| Defeasible and structural | `ModusNonExcipiens`, `WeakeningRule`, `ContractionRule` | (none) |

The `"Intuitionistic"` tactic refuses double negation elimination because no intuitionistic proof term exists:

```wl
TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, !(!p) \[Implies] p], {"Introduce"[p], "Intuitionistic"}]
```

<!-- => Failure["NotIntuitionistic", ...] -->

Classicality comes from the prelude's axioms, not from a hidden rule of the kernel. Switching to `TypeTheoryEnvironment["Constructive"]`, which omits `"choice"`, `"quotientSoundness"` and `"propositionalExtensionality"`, causes `"Classical"` itself to fail on double negation elimination:

```wl
SetTypeTheoryEnvironment["Constructive"]
```

<!-- => TypeTheoryEnvironment summary box: 159 constants -->

```wl
TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, !(!p) \[Implies] p], {"Introduce"[p], "Classical"}]
```

<!-- => Failure["ClassicalUnavailable", ...] -->

Restore the classical prelude:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Comparison with Truth Tables

Wolfram's [TautologyQ]() checks propositional tautologies by evaluating Boolean truth assignments. Each of these thirteen rules passes [TautologyQ]():

```wl
TautologyQ /@ {
	((p \[Implies] q) && !q) \[Implies] !p,
	((p \[Implies] q) && (q \[Implies] r)) \[Implies] (p \[Implies] r),
	(p && !p) \[Implies] q,
	!(!p) \[Implies] p,
	((p \[Implies] q) \[Implies] p) \[Implies] p,
	((p || q) && !p) \[Implies] q,
	(!(p && q) && p) \[Implies] !q,
	((p \[Implies] r) && (q \[Implies] s) && (p || q)) \[Implies] (r || s),
	((p || q) && (!p || r)) \[Implies] (q || r),
	Equivalent[!(p || q), !p && !q],
	Equivalent[!(p && q), !p || !q],
	Equivalent[p \[Implies] q, !p || q],
	(((p && !e) \[Implies] q) && p && !e) \[Implies] q
}
```

<!-- => {True, True, True, True, True, True, True, True, True, True, True, True, True} -->

In fact, the fourth entry never even reaches [TautologyQ]() as double negation elimination, because Wolfram's evaluator itself simplifies [Not]() classically:

```wl
!(!p)
```

<!-- => p -->

Because the evaluator automatically applies double negation elimination, `!(!p) \[Implies] p` reduces to `p \[Implies] p` before [TautologyQ]() sees it; that is why the kernel keeps terms held, and why a kernel-checked proof can show dependencies on the excluded middle that a truth table cannot.

## What Is Native and What Is Encoded

Here every rule of inference is a theorem of the kernel's native logic rather than an object-level constructor as in [Logics Inside Type Theory](tutorial/LogicsInsideTypeTheory), where substitution and soundness must be proved by induction over syntax trees. Intuitionistic rules hold natively from function types, inductive connectives and contexts with zero axioms; classical rules rest explicitly on the prelude's three axioms (`"choice"`, `"quotientSoundness"` and `"propositionalExtensionality"`), which `"excludedMiddle"` derives from and [TypeTheoryAxiomClosure]() tracks automatically.

Restore the default environment to `"Prelude"`:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
