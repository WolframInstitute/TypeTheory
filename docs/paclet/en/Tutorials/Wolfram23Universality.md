---
Template: TechNote
Name: Wolfram23Universality
Title: 21. The Universality of Wolfram's (2,3) Turing Machine
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/Wolfram23Universality
Keywords: [Turing machine, universality, Wolfram 2-3 machine, Alex Smith, forward simulation, 2-tag system, cyclic tag system, Cocke-Minsky, Cook, lookahead machine, proof]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, ThePrelude, ProgramsAndProofs, WolframLanguageTheorems]
---

The goal of this formalization is Alex Smith's theorem that Wolfram's 2-state, 3-color Turing machine is universal: for any well-formed binary Turing machine, any valid starting configuration and any finite run of $n$ steps, there exist a starting configuration of Wolfram's (2,3) machine in state A, decoding parameters, a strictly increasing sequence of step times and a final time $T$ such that the run stays on its tape through time $T$, decodes at each scheduled time to the binary machine's corresponding configuration (up to trailing blanks), and exits cleanly to the right at time $T + 1$. Smith's proof reaches the machine through a chain of emulations, six rungs from binary Turing machines down to the (2,3) machine, each a forward simulation between step systems, and a seventh that composes them.

All definitions and theorems of the formalization live in <code>[TypeTheoryEnvironment]()["Wolfram23"]</code>, checked by TypeTheory's kernel. The environment extends the prelude, axioms included; each theorem's [TypeTheoryAxiomClosure]() shows what it rests on, and every theorem shown here rests on the kernel alone.

| Rung | Emulation | Target steps per source step | Status |
|---|---|---|---|
| Framework | Partial step systems, `"forwardSimulation"`, lifting and composition | | Proved |
| 1 | Binary Turing machine to 2-tag system (Cocke and Minsky) | 3 tag rounds per right move, 5 per left move | Proved |
| 2 | 2-tag system to cyclic tag system (Cook) | $k + k$ cyclic tag steps (one full cycle of $2k$ appendants) | Proved |
| Glue (1 and 2) | Binary Turing machine to cyclic tag system (`"machineToCyclicTag"`) | Composition of rungs 1 and 2 over $84S + 1$ symbols | Proved |
| 3 | Cyclic tag system to System 5 | $x_2 + 1$ or $x_2 + 2$ (four rule pops per source step) | Proved |
| 4 | System 5 to System 4 | Existential, for parameter $f$ large enough | Proved |
| 5 | System 4 to System 3 (parity blocks of width $2^w$) | At least 1 | Proved |
| 6 | System 3 to Wolfram's (2,3) machine (Systems 3 to 0 and tape extension) | 1 or 3 | Proved |
| 7 | Composition, decoders, confinement and exit (`"conjecture0Finite"`, `"wolfram23Universal"`) | Composition of rungs 1 to 6 | Proved |

This tutorial covers all seven rungs of the complete proof: the simulation framework, rung 6 (System 3 to Wolfram's (2,3) machine), rung 2 (2-tag systems to cyclic tag systems), rung 1 (binary Turing machines to 2-tag systems), the glue that joins rungs 1 and 2 into `"machineToCyclicTag"`, rung 3 (cyclic tag systems to System 5), rung 4 (System 5 to System 4), rung 5 (System 4 to System 3), and rung 7 (Conjecture 0, the computable configuration decoder `"decodeTM"`, and the headline universality theorem `"wolfram23Universal"`).

Make the environment the default, so that the terms and queries below need not name it:

```wl
SetTypeTheoryEnvironment["Wolfram23"]
```

<!-- => TypeTheoryEnvironment summary box: 1092 constants -->

[Information]() shows the constants it declares on top of the prelude, by kind:

```wl
Information[$TypeTheoryEnvironment, "Kinds"]
```

<!-- => <|"InductiveType" -> 55, "Constructor" -> 111, "Recursor" -> 56, "Definition" -> 317, "Quotient" -> 4, "Theorem" -> 545, "Axiom" -> 4|> -->

## The Framework

Every machine and rewriting system along the ladder is a single partial step function $\mathit{step} : S \to \mathrm{Option}(S)$ on a type $S$ of configurations. A step that succeeds gives `"some"[s']`; a halting state or a head leaving a finite tape gives `"none"`. Iterating $\mathit{step}$ for $n$ steps threads the optional configuration through `"optionBind"`:

```wl
$TypeTheoryEnvironment["steps"]
```

<!-- => definition steps : ∀_{S ∶ Type} (S → OptionType[S]) → ℕ → S → OptionType[S] := {S ∶ Type} (step ∶ S → OptionType[S]) (n ∶ ℕ) (s ∶ S) ↦ ℕ_rec[(k ∶ ℕ) ↦ OptionType[S], some[s], (k ∶ ℕ) (previous ∶ OptionType[S]) ↦ optionBind[previous, step], n] -->

Iteration obeys the additive law `"stepsAdd"`: taking $m + n$ steps is taking $m$ steps and then $n$ more from whatever configuration they reach:

```wl
$TypeTheoryEnvironment["stepsAdd"]
```

<!-- => theorem stepsAdd : ∀_S∶Type ∀_step∶S → OptionType[S] ∀_m∶ℕ ∀_n∶ℕ ∀_s∶S steps[step, m + n, s] == optionBind[steps[step, m, s], (y ∶ S) ↦ steps[step, n, y]] -->

Each rung is stated as a `"forwardSimulation"` along a binary relation $R : S \to T \to \mathrm{Prop}$. Whenever $R(s, t)$ holds and the source system $f$ steps from $s$ to $s_2$, the target system $g$ takes $k \ge 1$ steps from $t$ to some $t_2$ with $R(s_2, t_2)$. Relations are needed for two reasons: Wolfram's (2,3) machine has no periodic orbits, so no time-independent function can follow a cyclic tag system step for step; and for finite runs the remaining step budgets live inside $R$:

```wl
$TypeTheoryEnvironment["forwardSimulation"]
```

<!-- => definition forwardSimulation : ∀_{S ∶ Type} ∀_{T ∶ Type} (S → OptionType[S]) → (T → OptionType[T]) → (S → T → Prop) → Prop := {S ∶ Type} {T ∶ Type} (f ∶ S → OptionType[S]) (g ∶ T → OptionType[T]) (R ∶ S → T → Prop) ↦ ∀_s∶S ∀_t∶T ∀_s2∶S R[s, t] ⇒ f[s] == some[s2] ⇒ ∃_k∶ℕ (1 ≤ k ∧ ∃_t2∶T (steps[g, k, t] == some[t2] ∧ R[s2, t2])) -->

By induction on $n$, `"forwardSimulationSteps"` lifts a single-step simulation to multi-step runs: $n$ steps of $f$ are matched by $j \ge n$ steps of $g$:

```wl
$TypeTheoryEnvironment["forwardSimulationSteps"]
```

<!-- => theorem forwardSimulationSteps : ∀_S∶Type ∀_T∶Type ∀_f∶S → OptionType[S] ∀_g∶T → OptionType[T] ∀_R∶S → T → Prop forwardSimulation[f, g, R] ⇒ ∀_n∶ℕ ∀_s∶S ∀_t∶T ∀_s2∶S R[s, t] ⇒ steps[f, n, s] == some[s2] ⇒ ∃_j∶ℕ (n ≤ j ∧ ∃_t2∶T (steps[g, j, t] == some[t2] ∧ R[s2, t2])) -->

Two simulations compose through `"forwardSimulationCompose"` along the relational composition $\exists t : T.\ R(s, t) \land R_2(t, u)$: a step of $f$ gives $k \ge 1$ steps of $g$, and `"forwardSimulationSteps"` lifts those $k$ steps to $j \ge k \ge 1$ steps of $h$:

```wl
$TypeTheoryEnvironment["forwardSimulationCompose"]
```

<!-- => theorem forwardSimulationCompose : ∀_S∶Type ∀_T∶Type ∀_U∶Type ∀_f∶S → OptionType[S] ∀_g∶T → OptionType[T] ∀_h∶U → OptionType[U] ∀_R∶S → T → Prop ∀_R2∶T → U → Prop forwardSimulation[f, g, R] ⇒ forwardSimulation[g, h, R2] ⇒ forwardSimulation[f, h, (s ∶ S) (u ∶ U) ↦ ∃_t∶T (R[s, t] ∧ R2[t, u])] -->

Two recurring special cases construct simulations in one line. First, a map $\varphi : S \to T$ that commutes with $f$ and $g$ induces a one-step simulation along $d = \varphi(c)$, written `phi` in the theorem:

```wl
$TypeTheoryEnvironment["relabelingSimulation"]
```

<!-- => theorem relabelingSimulation : ∀_S∶Type ∀_T∶Type ∀_f∶S → OptionType[S] ∀_g∶T → OptionType[T] ∀_phi∶S → T (∀_c∶S g[phi[c]] == optionMap[phi, f[c]]) ⇒ forwardSimulation[f, g, (c ∶ S) (d ∶ T) ↦ d == phi[c]] -->

Second, a step function $g$ that agrees with $f$ wherever $f$ is defined (stated as `g[c] == orElse[f[c], g[c]]`, so cases where $f(c)$ is `"none"` reduce to $g(c) = g(c)$) simulates $f$ along equality:

```wl
$TypeTheoryEnvironment["agreementSimulation"]
```

<!-- => theorem agreementSimulation : ∀_S∶Type ∀_f∶S → OptionType[S] ∀_g∶S → OptionType[S] (∀_c∶S g[c] == orElse[f[c], g[c]]) ⇒ forwardSimulation[f, g, (c ∶ S) (d ∶ S) ↦ d == c] -->

## Rung 6: System 3 to Wolfram's (2,3) Machine

Rung 6 sits at the bottom of the ladder. It connects System 3, a 3-state lookahead machine whose state-A and state-B scans leave the tape clean, to Wolfram's 2-state, 3-color Turing machine through two intermediate lookahead machines, Systems 2 and 1, and then bridges the finite-tape lookahead semantics to the standard tape-growing Turing machine.

### The Two Systems

Systems 3, 2, 1 and 0 all share one configuration type, `"LookaheadConfiguration"`: a zipper holding the cells left of the head (nearest first), the head cell, the cells right of the head (nearest first), and the state (`"stateA"`, `"stateB"`, or `"stateC"`), over the three colors `"color0"`, `"color1"`, `"color2"`:

```wl
$TypeTheoryEnvironment["LookaheadConfiguration"]
```

<!-- => inductive LookaheadConfiguration : Type | lookaheadConfiguration : {Color} → Color → {Color} → LookaheadState → LookaheadConfiguration -->

A rule of `"LookaheadRule"` either rewrites the head alone (`"oneCell"`) or inspects and rewrites the head together with its immediate right neighbor (`"twoCells"`). System 0 is Wolfram's (2,3) machine (with `"stateC"` unused): `A0 -> B1R`, `A1 -> A2L`, `A2 -> A1L`, `B0 -> A2L`, `B1 -> B2R`, `B2 -> A0R`. System 3 has rules `A0 -> B2R`, `A1 -> A1L`, `A2 -> A2L`, `B0 -> A2L`, `B1 -> B1R`, `B20 -> A00R`, `B21 -> C21R`, `B22 -> C22R`, `C0 -> A2L`, `C10 -> A00R`, `C11 -> C21R`, `C12 -> C22R`, and `C2 -> B1R`. Under `"lookaheadStep"`, moving past either end of the zipper gives `"none"`.

Take a System 3 configuration in state B reading color 2 with right neighbor 1:

```wl
start3 = TypeTheoryTerm["lookaheadConfiguration"[{"color1"}, "color2", {"color1", "color0"}, "stateB"]]
```

<!-- => lookaheadConfiguration[{color1}, color2, {color1, color0}, stateB] -->

One step of System 3 fires the two-cell rule `B21 -> C21R`, leaving color 2 on the left, moving right onto color 1, and entering state C:

```wl
NormalForm[TypeTheoryTerm["lookaheadStep"["system3", start3]]]
```

<!-- => some[lookaheadConfiguration[{color2, color1}, color1, {color0}, stateC]] -->

Applying the two relabelings `"phi3"` (which swaps colors 1 and 2 on every cell left of the head, and on the head in state A) and `"phi2"` (which turns state C into state B with the head swapped) sends `start3` to a System 0 configuration:

```wl
start0 = NormalForm[TypeTheoryTerm["phi2"["phi3"[start3]]]]
```

<!-- => lookaheadConfiguration[{color2}, color2, {color1, color0}, stateB] -->

From `start0`, System 0 takes three steps (`B2 -> A0R`, `A1 -> A2L`, `A0 -> B1R`):

```wl
NormalForm[TypeTheoryTerm["steps"["lookaheadStep"["system0"], 3, start0]]]
```

<!-- => some[lookaheadConfiguration[{color1, color2}, color2, {color0}, stateB]] -->

That configuration is the exact `"phi2"`-after-`"phi3"` image of System 3's successor:

```wl
NormalForm[TypeTheoryTerm["phi2"["phi3"["lookaheadConfiguration"[{"color2", "color1"}, "color1", {"color0"}, "stateC"]]]]]
```

<!-- => lookaheadConfiguration[{color1, color2}, color2, {color0}, stateB] -->

At the edge of the tape, `"lookaheadStep"` stops with `"none"`:

```wl
NormalForm[TypeTheoryTerm["lookaheadStep"["system0", "lookaheadConfiguration"[{"color2"}, "color0", {}, "stateA"]]]]
```

<!-- => none ∶ OptionType[LookaheadConfiguration] -->

The standard Turing machine step `"turingMachineStep"` instead extends the tape by a blank `"color0"`:

```wl
NormalForm[TypeTheoryTerm["turingMachineStep"["system0", "lookaheadConfiguration"[{"color2"}, "color0", {}, "stateA"]]]]
```

<!-- => some[lookaheadConfiguration[{color1, color2}, color0, {}, stateB]] -->

### The Relation and the Theorem

Composing the two relabelings `"phi3"` (System 3 to System 2) and `"phi2"` (System 2 to System 1) with equality (System 1 to System 0) gives `"system0Simulates3"`:

```wl
$TypeTheoryEnvironment["system0Simulates3"]
```

<!-- => theorem system0Simulates3 : forwardSimulation[lookaheadStep[system3], lookaheadStep[system0], (c ∶ LookaheadConfiguration) (e ∶ LookaheadConfiguration) ↦ ∃_d1∶LookaheadConfiguration ((∃_d2∶LookaheadConfiguration (d2 == phi3[c] ∧ d1 == phi2[d2])) ∧ e == d1)] -->

Composing once more with the bridge from `"lookaheadStep"["system0"]` to `"turingMachineStep"["system0"]` yields `"wolfram23Simulates3"`:

```wl
$TypeTheoryEnvironment["wolfram23Simulates3"]
```

<!-- => theorem wolfram23Simulates3 : forwardSimulation[lookaheadStep[system3], turingMachineStep[system0], (c ∶ LookaheadConfiguration) (g ∶ LookaheadConfiguration) ↦ ∃_e∶LookaheadConfiguration ((∃_d1∶LookaheadConfiguration ((∃_d2∶LookaheadConfiguration (d2 == phi3[c] ∧ d1 == phi2[d2])) ∧ e == d1)) ∧ g == e)] -->

Its axiom closure is empty; the theorem rests on the kernel alone:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["wolfram23Simulates3"]]
```

<!-- => <||> -->

### The Proof

Because `"phi3"` swaps every cell to the left of the head, moving left brings a swapped cell under the head. Proving the two relabeling equations therefore splits the entire zipper (state, head, right half and its first cell, and left half), after which every leaf computes by `"Reflexivity"`. For `"phi3"`:

```wl
$TypeTheoryEnvironment["phi3Step"]
```

<!-- => theorem phi3Step : ∀_c∶LookaheadConfiguration lookaheadStep[system2, phi3[c]] == optionMap[phi3, lookaheadStep[system3, c]] -->

And for `"phi2"`:

```wl
$TypeTheoryEnvironment["phi2Step"]
```

<!-- => theorem phi2Step : ∀_c∶LookaheadConfiguration lookaheadStep[system1, phi2[c]] == optionMap[phi2, lookaheadStep[system2, c]] -->

Between System 1 and System 0, `"system0Steps"[c]` is 3 on `B21` and `B22` and 1 otherwise. Stating agreement via `"orElse"` turns every case where System 1 stops into a reflexivity equation, so a single case tree (also splitting the cell beyond the neighbor in `B21` and `B22`) proves `"system0FollowsSystem1"`:

```wl
$TypeTheoryEnvironment["system0FollowsSystem1"]
```

<!-- => theorem system0FollowsSystem1 : ∀_c∶LookaheadConfiguration steps[lookaheadStep[system0], system0Steps[c], c] == orElse[lookaheadStep[system1, c], steps[lookaheadStep[system0], system0Steps[c], c]] -->

`"Decide"` on each branch proves that the step count is always at least 1:

```wl
$TypeTheoryEnvironment["system0StepsPositive"]
```

<!-- => theorem system0StepsPositive : ∀_c∶LookaheadConfiguration 1 ≤ system0Steps[c] -->

Together they prove `"system0Simulates1"`:

```wl
$TypeTheoryEnvironment["system0Simulates1"]
```

<!-- => theorem system0Simulates1 : forwardSimulation[lookaheadStep[system1], lookaheadStep[system0], (c ∶ LookaheadConfiguration) (d ∶ LookaheadConfiguration) ↦ d == c] -->

One more zipper split proves that the standard machine agrees with `"lookaheadStep"["system0"]` wherever the head stays on the tape:

```wl
$TypeTheoryEnvironment["turingMachineFollowsSystem0"]
```

<!-- => theorem turingMachineFollowsSystem0 : ∀_c∶LookaheadConfiguration turingMachineStep[system0, c] == orElse[lookaheadStep[system0, c], turingMachineStep[system0, c]] -->

The proof term of `"system0Simulates1"` builds the existential witness `"system0Steps"[s]` directly from `"system0StepsPositive"` and `"system0FollowsSystem1"`:

```wl
$TypeTheoryEnvironment["system0Simulates1"]["Term"]
```

<!-- => (s ∶ LookaheadConfiguration) (t ∶ LookaheadConfiguration) (s2 ∶ LookaheadConfiguration) (related ∶ t == s) (stepped ∶ lookaheadStep[system1, s] == some[s2]) ↦ existsIntroduction[system0Steps[s], andIntroduction[system0StepsPositive[s], existsIntroduction[s2, andIntroduction[equalityTransitivity[equalityTransitivity[equalityCongruence[(x ∶ LookaheadConfiguration) ↦ steps[lookaheadStep[system0], system0Steps[s], x], related], system0FollowsSystem1[s]], equalityCongruence[(o ∶ OptionType[LookaheadConfiguration]) ↦ orElse[o, steps[lookaheadStep[system0], system0Steps[s], s]], stepped]], equalityReflexivity[s2]]]]] ∶ forwardSimulation[lookaheadStep[system1], lookaheadStep[system0], (c ∶ LookaheadConfiguration) (d ∶ LookaheadConfiguration) ↦ d == c] -->

And [TypeTheoryProofTree]() draws the derivation of `"system0Simulates3"`: `"phi3Step"` and `"phi2Step"` each pass through `"relabelingSimulation"`, join by `"forwardSimulationCompose"`, and compose with `"system0Simulates1"`:

```wl
TypeTheoryProofTree[$TypeTheoryEnvironment["system0Simulates3"]["Term"]]
```

<!-- => derivation of system0Simulates3 by forwardSimulationCompose from forwardSimulationCompose (of relabelingSimulation[phi3Step] and relabelingSimulation[phi2Step]) and system0Simulates1 -->

## Rung 2: 2-Tag Systems to Cyclic Tag Systems

Rung 2 formalizes Cook's emulation of any 2-tag system over $\{0, \dots, k - 1\}$ by a cyclic tag system with $2k$ appendants.

### The Two Systems

A 2-tag system is polymorphic over its symbol type $S$: `"tagStep"[productions, w]` drops the first two symbols $a$ and $b$ of $w$ and appends $\mathit{productions}(a)$, returning `"none"` when $w$ has fewer than two symbols:

```wl
TypeTheoryType["tagStep"]
```

<!-- => ∀_{S ∶ Type} (S → {S}) → {S} → OptionType[{S}] -->

A cyclic tag configuration holds a bit list `data` and a list of bit-list `appendants`. Each step of `"cyclicTagStep"` removes the first bit $b$ of `data`, appends the first appendant $a$ when $b$ is `"true"` (and nothing when `"false"`), and rotates $a$ to the back of `appendants`. Carrying the rotated appendants inside the configuration eliminates any phase counter:

```wl
$TypeTheoryEnvironment["CyclicTagConfiguration"]
```

<!-- => inductive CyclicTagConfiguration : Type | cyclicTagConfiguration : {𝔹} → {{𝔹}} → CyclicTagConfiguration -->

Take the two-symbol 2-tag system `0 -> {1}`, `1 -> {0, 0}`:

```wl
tagProductions = TypeTheoryTerm[{Typed[i, Naturals]} |-> InductiveRecursor[Naturals][{Typed[q, Naturals]} |-> {Naturals}, {1}, {Typed[j, Naturals], Typed[r, {Naturals}]} |-> {0, 0}, i]]
```

<!-- => (i ∶ ℕ) ↦ ℕ_rec[(q ∶ ℕ) ↦ {ℕ}, {1}, (j ∶ ℕ) (r ∶ {ℕ}) ↦ {0, 0}, i] -->

One step of the 2-tag system on `{0, 1, 1}` deletes 0 and 1 and appends `{1}`:

```wl
NormalForm[TypeTheoryTerm["tagStep"[tagProductions, {0, 1, 1}]]]
```

<!-- => some[{1, 1}] -->

On a standalone cyclic tag configuration with data `{true, false}` and appendants `{{true}, {false, false}}`, two steps append `{true}` under the first bit, nothing under the second, and rotate the appendants back to their starting order:

```wl
NormalForm[TypeTheoryTerm["steps"["cyclicTagStep", 2, "cyclicTagConfiguration"[{"true", "false"}, {{"true"}, {"false", "false"}}]]]]
```

<!-- => some[cyclicTagConfiguration[{true}, {{true}, {false, false}}]] -->

In Cook's construction (`"cookConfiguration"`), each symbol $i < k$ becomes a one-hot block `"oneHot"[k, i]` of $k$ bits, and the $2k$ appendants consist of the $k$ encoded productions followed by $k$ empty appendants. Stepping the encoding of `{0, 1, 1}` for $2 + 2 = 4$ cyclic tag steps gives:

```wl
NormalForm[TypeTheoryTerm["steps"["cyclicTagStep", 4, "cookConfiguration"[2, tagProductions, {0, 1, 1}]]]]
```

<!-- => some[cyclicTagConfiguration[{false, true, false, true}, {{false, true}, {true, false, true, false}, {}, {}}]] -->

That matches the encoding of `{1, 1}` directly:

```wl
NormalForm[TypeTheoryTerm["cookConfiguration"[2, tagProductions, {1, 1}]]]
```

<!-- => cyclicTagConfiguration[{false, true, false, true}, {{false, true}, {true, false, true, false}, {}, {}}] -->

### The Relation and the Theorem

A tag word $w$ over natural numbers relates to a cyclic tag configuration $c$ when `c == "cookConfiguration"[k, productions, w]` and `"allBelow"[k, w]` holds (every symbol $a$ in $w$ satisfies $a + 1 \le k$). Under the hypothesis that every production of a symbol below $k$ stays below $k$, `"cookSimulation"` establishes the forward simulation:

```wl
$TypeTheoryEnvironment["cookSimulation"]
```

<!-- => theorem cookSimulation : ∀_k∶ℕ ∀_productions∶ℕ → {ℕ} (∀_i∶ℕ i + 1 ≤ k ⇒ allBelow[k, productions[i]]) ⇒ forwardSimulation[tagStep[productions], cyclicTagStep, (w ∶ {ℕ}) (c ∶ CyclicTagConfiguration) ↦ (c == cookConfiguration[k, productions, w] ∧ allBelow[k, w])] -->

It uses no axioms:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["cookSimulation"]]
```

<!-- => <||> -->

### The Proof

The workhorse of rung 2 is the block lemma `"cyclicTagBlock"`: stepping a cyclic tag system through a prefix `bits` of the data that matches a prefix `as` of the appendants in length consumes `bits`, appends `"selected"[bits, as]` (the appendants under the `"true"` bits, in order), and rotates `as` behind the remaining appendants $q$:

```wl
$TypeTheoryEnvironment["cyclicTagBlock"]
```

<!-- => theorem cyclicTagBlock : ∀_bits∶{𝔹} ∀_as∶{{𝔹}} ∀_r∶{𝔹} ∀_q∶{{𝔹}} Length[as] == Length[bits] ⇒ steps[cyclicTagStep, Length[bits], cyclicTagConfiguration[Join[bits, r], Join[as, q]]] == some[cyclicTagConfiguration[Join[r, selected[bits, as]], Join[q, as]]] -->

Two selection lemmas evaluate `"selected"` on the two halves of a cycle. A one-hot block at $i < k$ selects $f(i)$ from `"appendantsFrom"[f, k]`:

```wl
$TypeTheoryEnvironment["selectedOneHot"]
```

<!-- => theorem selectedOneHot : ∀_k∶ℕ ∀_i∶ℕ ∀_f∶ℕ → {𝔹} i + 1 ≤ k ⇒ selected[oneHot[k, i], appendantsFrom[f, k]] == f[i] -->

And any block against `"emptyAppendants"[k]` selects nothing:

```wl
$TypeTheoryEnvironment["selectedEmptyAppendants"]
```

<!-- => theorem selectedEmptyAppendants : ∀_k∶ℕ ∀_blocks∶{𝔹} selected[blocks, emptyAppendants[k]] == {} -->

Word encoding distributes over [Join]():

```wl
$TypeTheoryEnvironment["encodeWordJoin"]
```

<!-- => theorem encodeWordJoin : ∀_k∶ℕ ∀_u∶{ℕ} ∀_v∶{ℕ} encodeWord[k, Join[u, v]] == Join[encodeWord[k, u], encodeWord[k, v]] -->

Applying `"cyclicTagBlock"` twice (first $k$ steps on `"oneHot"[k, a]` against the encoded productions, then $k$ steps on `"oneHot"[k, b]` against the empty appendants) proves `"cookStep"`:

```wl
$TypeTheoryEnvironment["cookStep"]
```

<!-- => theorem cookStep : ∀_k∶ℕ ∀_productions∶ℕ → {ℕ} ∀_a∶ℕ ∀_b∶ℕ ∀_rest∶{ℕ} a + 1 ≤ k ⇒ b + 1 ≤ k ⇒ steps[cyclicTagStep, k + k, cookConfiguration[k, productions, Prepend•a•(Prepend•b•rest)]] == some[cookConfiguration[k, productions, Join[rest, productions[a]]]] -->

And `"allBelowJoin"` preserves the symbol bound across [Join]():

```wl
$TypeTheoryEnvironment["allBelowJoin"]
```

<!-- => theorem allBelowJoin : ∀_k∶ℕ ∀_u∶{ℕ} ∀_v∶{ℕ} allBelow[k, u] ⇒ allBelow[k, v] ⇒ allBelow[k, Join[u, v]] -->

To apply `"cyclicTagBlock"` with an explicit step count $n$ (such as $k$), `"cyclicTagBlockSteps"` rewrites $n$ to `Length[blocks]` using the recursor of [Equal](). Here is its proof term:

```wl
$TypeTheoryEnvironment["cyclicTagBlockSteps"]["Term"]
```

<!-- => (n ∶ ℕ) (blocks ∶ {𝔹}) (as ∶ {{𝔹}}) (r ∶ {𝔹}) (q ∶ {{𝔹}}) (blockLength ∶ Length[blocks] == n) (appendantsLength ∶ Length[as] == n) ↦ Equal_rec[ℕ, n, (y ∶ ℕ) (t ∶ n == y) ↦ (steps[cyclicTagStep, y, cyclicTagConfiguration[Join[blocks, r], Join[as, q]]] == some[cyclicTagConfiguration[Join[r, selected[blocks, as]], Join[q, as]]] ⇒ steps[cyclicTagStep, n, cyclicTagConfiguration[Join[blocks, r], Join[as, q]]] == some[cyclicTagConfiguration[Join[r, selected[blocks, as]], Join[q, as]]]), (p ∶ steps[cyclicTagStep, n, cyclicTagConfiguration[Join[blocks, r], Join[as, q]]] == some[cyclicTagConfiguration[Join[r, selected[blocks, as]], Join[q, as]]]) ↦ p, Length[blocks], equalitySymmetry[blockLength], cyclicTagBlock[blocks, as, r, q, equalityTransitivity[appendantsLength, equalitySymmetry[blockLength]]]] ∶ ∀_n∶ℕ ∀_blocks∶{𝔹} ∀_as∶{{𝔹}} ∀_r∶{𝔹} ∀_q∶{{𝔹}} Length[blocks] == n ⇒ Length[as] == n ⇒ steps[cyclicTagStep, n, cyclicTagConfiguration[Join[blocks, r], Join[as, q]]] == some[cyclicTagConfiguration[Join[r, selected[blocks, as]], Join[q, as]]] -->

And its derivation via [TypeTheoryProofTree]():

```wl
TypeTheoryProofTree[$TypeTheoryEnvironment["cyclicTagBlockSteps"]["Term"]]
```

<!-- => derivation of cyclicTagBlockSteps by ∀I and →I from Equal_rec over equalitySymmetry[blockLength] and cyclicTagBlock applied to equalityTransitivity[appendantsLength, equalitySymmetry[blockLength]] -->

## Rung 1: Binary Turing Machines to 2-Tag Systems

Rung 1 formalizes Cocke and Minsky's emulation of any binary Turing machine by a 2-tag system, where one step of the machine takes three rounds of the tag system for a move right and five rounds for a move left.

### The Two Systems

A binary Turing machine configuration (`"BinaryConfiguration"`) carries a natural-number state $q$ (0 halts with `"none"`), a left half-tape `left` (nearest cell first), a head bit `head`, and a right half-tape `right` (nearest cell first). A machine is a transition function $\mathit{tm} : \mathbb{N} \to \mathbb{B} \to \mathrm{MachineTransition}$ giving the next state, written bit, and move direction (`"moveLeft"` or `"moveRight"`). Moving past the end of an empty half-tape reads `"false"`:

```wl
$TypeTheoryEnvironment["BinaryConfiguration"]
```

<!-- => inductive BinaryConfiguration : Type | binaryConfiguration : ℕ → {𝔹} → 𝔹 → {𝔹} → BinaryConfiguration -->

The target is a 2-tag system over the 22-constructor inductive type `"MinskySymbol"`: `"pad"` plus 21 symbol kinds carrying the state $q$, and where needed the scanned bit $h$ and the left-tape parity bit $b$. Using an inductive type of symbols lets `"minskyProductions"[tm]` compute directly on symbolic states and machines. Each half-tape is read as a natural number with its nearest cell least significant (`"tapeValue"`), so a configuration $c = (q, \mathit{left}, \mathit{head}, \mathit{right})$ encodes as `"binaryWord"[c] == "minskyWord"[q, m, 2 n + h]`, where $m = \mathrm{tapeValue}(\mathit{left})$, $n = \mathrm{tapeValue}(\mathit{right})$, and $h = \mathrm{bitValue}(\mathit{head})$: the word $A_q\,\mathrm{pad}\,(\alpha_q\,\mathrm{pad})^m\,B_q\,\mathrm{pad}\,(\beta_q\,\mathrm{pad})^{2n + h}$.

Consider a machine that writes `"true"`, moves right, and halts in state 0:

```wl
tmRight = TypeTheoryTerm[{Typed[q, Naturals], Typed[h, Booleans]} |-> "machineTransition"[0, "true", "moveRight"]]
```

<!-- => (q ∶ ℕ) (h ∶ 𝔹) ↦ machineTransition[0, true, moveRight] -->

Start it in state 1 on a blank tape, its empty half-tapes typed as lists of Booleans, since nothing else says what they hold:

```wl
startBinary = TypeTheoryTerm["binaryConfiguration"[1, Typed[{}, {Booleans}], "false", Typed[{}, {Booleans}]]]
```

<!-- => binaryConfiguration[1, {} ∶ {𝔹}, false, {} ∶ {𝔹}] -->

One step of `"binaryStep"` writes `"true"` onto the left half-tape and enters state 0:

```wl
NormalForm[TypeTheoryTerm["binaryStep"[tmRight, startBinary]]]
```

<!-- => some[binaryConfiguration[0, {true}, false, {}]] -->

The starting word in Cocke and Minsky's 2-tag system has $m = 0$ and $2n + h = 0$:

```wl
NormalForm[TypeTheoryTerm["binaryWord"[startBinary]]]
```

<!-- => {symbolA[1], pad, symbolB[1], pad} -->

Three rounds of `"tagStep"["minskyProductions"[tmRight]]` ($2 + 2 + 2 = 6$ tag steps) advance that word (a move left with a 1 on the left takes five rounds, $3 + 3 + 3 + 2 + 2 = 13$ tag steps):

```wl
NormalForm[TypeTheoryTerm["steps"["tagStep"["minskyProductions"[tmRight]], 6, "binaryWord"[startBinary]]]]
```

<!-- => some[{symbolA[0], pad, symbolAlpha[0], pad, symbolB[0], pad}] -->

The result matches `"binaryWord"` of the next machine configuration:

```wl
NormalForm[TypeTheoryTerm["binaryWord"["binaryConfiguration"[0, {"true"}, "false", Typed[{}, {Booleans}]]]]]
```

<!-- => {symbolA[0], pad, symbolAlpha[0], pad, symbolB[0], pad} -->

### The Relation and the Theorem

A binary configuration $c$ relates to a tag word $w$ by `w == "binaryWord"[c]`. For every binary machine $\mathit{tm}$, `"minskySimulation"` proves that the 2-tag system follows $\mathit{tm}$:

```wl
$TypeTheoryEnvironment["minskySimulation"]
```

<!-- => theorem minskySimulation : ∀_tm∶ℕ → 𝔹 → MachineTransition forwardSimulation[binaryStep[tm], tagStep[minskyProductions[tm]], (c ∶ BinaryConfiguration) (w ∶ {MinskySymbol}) ↦ w == binaryWord[c]] -->

It rests on no axioms:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["minskySimulation"]]
```

<!-- => <||> -->

### The Proof

Rather than stepping symbol by symbol through every transition, the proof abstracts one full pass over a word as `"passOutFrom"[productions, w, read]`, a structural recursion that collects the productions of every other symbol of $w$ (starting from the first when `read` is `"true"`, and from the second when `"false"`). Over repeated pairs, `"passOutAlignedPairs"` (and its shifted twin `"passOutShiftedPairs"`) pulls out repeated productions:

```wl
$TypeTheoryEnvironment["passOutAlignedPairs"]
```

<!-- => theorem passOutAlignedPairs : ∀_S∶Type ∀_productions∶S → {S} ∀_a∶S ∀_b∶S ∀_m∶ℕ ∀_l∶{S} passOutFrom[productions, Join[pairs[a, b, m], l], true] == Join[repeated[productions[a], m], passOutFrom[productions, l, true]] -->

Two round theorems connect `"steps"` to `"passOutFrom"`. On a word of even length $2n$, $n$ tag steps yield `"passOutFrom"[productions, u, "true"]`:

```wl
$TypeTheoryEnvironment["tagRoundEvenWhole"]
```

<!-- => theorem tagRoundEvenWhole : ∀_S∶Type ∀_productions∶S → {S} ∀_n∶ℕ ∀_u∶{S} Length[u] == 2 n ⇒ steps[tagStep[productions], n, u] == some[passOutFrom[productions, u, true]] -->

On an odd word, $a$ followed by a word $l$ of length $2n + 2$, where $\mathit{productions}(a)$ is $c$ followed by $d$, the last symbol of $l$ takes $c$ as its partner, so $n + 2$ tag steps drop $c$ and leave `Join[d, "passOutFrom"[productions, l, "false"]]`:

```wl
$TypeTheoryEnvironment["tagRoundOddHead"]
```

<!-- => theorem tagRoundOddHead : ∀_S∶Type ∀_productions∶S → {S} ∀_n∶ℕ ∀_a∶S ∀_l∶{S} ∀_c∶S ∀_d∶S Length[l] == 2 n + 2 ⇒ productions[a] == Prepend•c•d ⇒ steps[tagStep[productions], n + 2, Prepend•a•l] == some[Join[d, passOutFrom[productions, l, false]]] -->

Each round of Cocke and Minsky's machine step is one theorem. Round 1 rewrites `"minskyWord"[q, m, n]` into `"afterRound1"[q, m, n]`:

```wl
$TypeTheoryEnvironment["minskyRound1"]
```

<!-- => theorem minskyRound1 : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_q∶ℕ ∀_m∶ℕ ∀_n∶ℕ steps[tagStep[minskyProductions[tm]], (m + n) + 2, minskyWord[q, m, n]] == some[afterRound1[q, m, n]] -->

Round 2 halves the right number $2n + h$. The bit $h$ decides whether the word it reads has even or odd length, and over an odd word the last symbol takes the first symbol of the next production as its partner (`"tagRoundOddHead"`), which shifts the reading frame of round 3:

```wl
$TypeTheoryEnvironment["minskyRound2"]
```

<!-- => theorem minskyRound2 : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_q∶ℕ ∀_m∶ℕ ∀_h∶𝔹 ∀_n∶ℕ steps[tagStep[minskyProductions[tm]], (m + n) + 2, afterRound1[q, m, 2 n + bitValue[h]]] == some[afterRound2[q, h, m, n]] -->

In round 3, a right move doubles $m$, adds the written bit, restores the frame with `"padUnless"[h]`, and lands directly on the next configuration's `"minskyWord"`:

```wl
$TypeTheoryEnvironment["minskyRound3Right"]
```

<!-- => theorem minskyRound3Right : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_q∶ℕ ∀_h∶𝔹 ∀_m∶ℕ ∀_n∶ℕ tm[q, h]〚direction〛 == moveRight ⇒ steps[tagStep[minskyProductions[tm]], (m + n) + 2, afterRound2[q, h, m, n]] == some[minskyWord[tm[q, h]〚next〛, 2 m + bitValue[tm[q, h]〚write〛], n]] -->

A left move instead doubles $n$ into $2n$ pairs of $K$ in round 3:

```wl
$TypeTheoryEnvironment["minskyRound3Left"]
```

<!-- => theorem minskyRound3Left : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_q∶ℕ ∀_h∶𝔹 ∀_m∶ℕ ∀_n∶ℕ tm[q, h]〚direction〛 == moveLeft ⇒ steps[tagStep[minskyProductions[tm]], (m + n) + 2, afterRound2[q, h, m, n]] == some[afterRound3[q, h, m, n]] -->

Round 4 halves the left number $2i + b$ by the same parity trick:

```wl
$TypeTheoryEnvironment["minskyRound4"]
```

<!-- => theorem minskyRound4 : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_q∶ℕ ∀_h∶𝔹 ∀_b∶𝔹 ∀_i∶ℕ ∀_n∶ℕ steps[tagStep[minskyProductions[tm]], (i + 2 n) + 2, afterRound3[q, h, 2 i + bitValue[b], n]] == some[afterRound4[q, h, b, i, n]] -->

And round 5 shifts the written bit and $b$ into the right number $2(2n + \mathit{write}) + b$:

```wl
$TypeTheoryEnvironment["minskyRound5"]
```

<!-- => theorem minskyRound5 : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_q∶ℕ ∀_h∶𝔹 ∀_b∶𝔹 ∀_i∶ℕ ∀_n∶ℕ steps[tagStep[minskyProductions[tm]], (i + 2 n) + 2, afterRound4[q, h, b, i, n]] == some[minskyWord[tm[q, h]〚next〛, i, 2 (2 n + bitValue[tm[q, h]〚write〛]) + bitValue[b]]] -->

Chaining those three or five rounds with `"stepsThen"` (after splitting `left` or `right` with `"tapeSplit"`) yields `"minskyStep"`:

```wl
$TypeTheoryEnvironment["minskyStep"]
```

<!-- => theorem minskyStep : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_c∶BinaryConfiguration ∀_c2∶BinaryConfiguration binaryStep[tm, c] == some[c2] ⇒ ∃_s∶ℕ (1 ≤ s ∧ steps[tagStep[minskyProductions[tm]], s, binaryWord[c]] == some[binaryWord[c2]]) -->

The proof term of `"tagRoundEvenWhole"` shows how the general even-round lemma `"tagRoundEven"` specializes to a whole word by appending `{}` via `"joinEmptyRight"`:

```wl
$TypeTheoryEnvironment["tagRoundEvenWhole"]["Term"]
```

<!-- => (S ∶ Type) (productions ∶ S → {S}) (n ∶ ℕ) (u ∶ {S}) (length ∶ Length[u] == 2 n) ↦ equalityTransitivity[equalityCongruence[(x ∶ {S}) ↦ steps[tagStep[productions], n, x], equalitySymmetry[joinEmptyRight[u]]], tagRoundEven[S, productions, n, u, {}, length]] ∶ ∀_S∶Type ∀_productions∶S → {S} ∀_n∶ℕ ∀_u∶{S} Length[u] == 2 n ⇒ steps[tagStep[productions], n, u] == some[passOutFrom[productions, u, true]] -->

Its derivation via [TypeTheoryProofTree]():

```wl
TypeTheoryProofTree[$TypeTheoryEnvironment["tagRoundEvenWhole"]["Term"]]
```

<!-- => derivation of tagRoundEvenWhole by ∀I and →I from equalityTransitivity over equalityCongruence[equalitySymmetry[joinEmptyRight]] and tagRoundEven -->

## Joining Rungs 1 and 2: Binary Machines to Cyclic Tag Systems

Rung 1 produces a 2-tag system over `"MinskySymbol"`, whereas rung 2 expects a 2-tag system over natural numbers below some bound $k$. Joining them numbers the symbols of states $0$ to $S - 1$ into $\{0, \dots, 84S\}$, builds the corresponding numerical 2-tag system `"minskyNumbers"[tm]`, proves that its productions stay below $84S + 1$, and composes with `"cookSimulation"`.

### The Two Systems

The encoding `"minskyEncode"` maps `"pad"` to 0 and each non-pad symbol to $84q + 4\,\mathit{kind} + 2h + b + 1$ (reserving four slots per symbol kind, 84 slots per state $q$). Decoding `"minskyDecode"` maps 0 back to `"pad"` and $m + 1$ through a structural-recursion division `"divideBy"[84, m]` (incrementing a `"QuotientRemainder"` pair one unit at a time with `"carryDigit"`) into an 84-entry table `"minskyTable"[q]`.

For `"symbolJ"[2, "true", "false"]` (state 2, kind offset 76, $h$ true and $b$ false), the code is $84 \cdot 2 + 76 + 2 + 1 = 247$:

```wl
NormalForm[TypeTheoryTerm["minskyEncode"["symbolJ"[2, "true", "false"]]]]
```

<!-- => 247 -->

Division by 84 computes directly in the kernel:

```wl
NormalForm[TypeTheoryTerm["divideBy"[84, 200]]]
```

<!-- => quotientRemainder[2, 32] -->

And `"minskyDecode"` recovers the original symbol from 247:

```wl
NormalForm[TypeTheoryTerm["minskyDecode"[247]]]
```

<!-- => symbolJ[2, true, false] -->

The numerical 2-tag system `"minskyNumbers"[tm]` decodes a number, applies `"minskyProductions"[tm]`, and encodes the output word. Stepping the symbolic tag system once from `"binaryWord"[startBinary]`:

```wl
NormalForm[TypeTheoryTerm["tagStep"["minskyProductions"[tmRight], "binaryWord"[startBinary]]]]
```

<!-- => some[{symbolB[1], pad, symbolP1[1], symbolP0[1]}] -->

Stepping the numerical tag system once from the encoded word gives the same result up to `"minskyEncode"` (93, 0, 101 and 105 are the codes of `"symbolB"[1]`, `"pad"`, `"symbolP1"[1]`, `"symbolP0"[1]`):

```wl
NormalForm[TypeTheoryTerm["tagStep"["minskyNumbers"[tmRight], "minskyEncode" /@ "binaryWord"[startBinary]]]]
```

<!-- => some[{93, 0, 101, 105}] -->

### The Relation and the Theorem

When a machine satisfies `"machineBelow"[tm, S]` (every transition from a state $q < S$ enters a state below $S$), `"machineToCyclicTag"` composes rung 1, the numerical relabeling, and rung 2 into a single forward simulation from `"binaryStep"[tm]` directly to `"cyclicTagStep"` with alphabet size $84S + 1$:

```wl
$TypeTheoryEnvironment["machineToCyclicTag"]
```

<!-- => theorem machineToCyclicTag : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_S∶ℕ machineBelow[tm, S] ⇒ forwardSimulation[binaryStep[tm], cyclicTagStep, (c ∶ BinaryConfiguration) (x ∶ CyclicTagConfiguration) ↦ ∃_v∶{ℕ} ((∃_w∶{MinskySymbol} (w == binaryWord[c] ∧ v == minskyEncode /@ w)) ∧ x == cookConfiguration[84 S + 1, minskyNumbers[tm], v] ∧ allBelow[84 S + 1, v])] -->

Its axiom closure is empty:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["machineToCyclicTag"]]
```

<!-- => <||> -->

### The Proof

Because `"divideBy"[84, 84 q + c]` reduces by `"divideAdd"` to $c$ carries after `"divideBy"[84, 84 q]`, proving `"divideMultiple"` lets every literal offset $c$ compute by `"Reflexivity"`:

```wl
$TypeTheoryEnvironment["divideMultiple"]
```

<!-- => theorem divideMultiple : ∀_q∶ℕ divideBy[84, 84 q] == quotientRemainder[q, 0] -->

That gives `"minskyDecodeEncode"` in 42 uniform cases:

```wl
$TypeTheoryEnvironment["minskyDecodeEncode"]
```

<!-- => theorem minskyDecodeEncode : ∀_s∶MinskySymbol minskyDecode[minskyEncode[s]] == s -->

That inverse law makes `"tagStep"["minskyNumbers"[tm]]` commute with `"minskyEncode"`:

```wl
$TypeTheoryEnvironment["minskyNumbersCommute"]
```

<!-- => theorem minskyNumbersCommute : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_w∶{MinskySymbol} tagStep[minskyNumbers[tm], minskyEncode /@ w] == optionMap[(v ∶ {MinskySymbol}) ↦ minskyEncode /@ v, tagStep[minskyProductions[tm], w]] -->

Applying `"relabelingSimulation"` immediately yields `"minskyNumbersSimulation"`:

```wl
$TypeTheoryEnvironment["minskyNumbersSimulation"]
```

<!-- => theorem minskyNumbersSimulation : ∀_tm∶ℕ → 𝔹 → MachineTransition forwardSimulation[tagStep[minskyProductions[tm]], tagStep[minskyNumbers[tm]], (w ∶ {MinskySymbol}) (v ∶ {ℕ}) ↦ v == minskyEncode /@ w] -->

To satisfy rung 2's hypothesis that every production keeps symbols below $84S + 1$, `"divideSpecification"` proves the division invariant $84q + r = m$ and $r + 1 \le 84$ (by induction, splitting on the decidability instance `"naturalNumberEqualityDecidable"[r + 1, 84]` inside `"carrySpecification"`):

```wl
$TypeTheoryEnvironment["divideSpecification"]
```

<!-- => theorem divideSpecification : ∀_m∶ℕ (84 divideBy[84, m]〚quotient〛 + divideBy[84, m]〚remainder〛 == m ∧ divideBy[84, m]〚remainder〛 + 1 ≤ 84) -->

From that bound, `"decodeBelow"`, `"productionsBelow"` and `"mapEncodeBelow"` combine into `"minskyNumbersBelow"`:

```wl
$TypeTheoryEnvironment["minskyNumbersBelow"]
```

<!-- => theorem minskyNumbersBelow : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_S∶ℕ machineBelow[tm, S] ⇒ ∀_i∶ℕ i + 1 ≤ 84 S + 1 ⇒ allBelow[84 S + 1, minskyNumbers[tm, i]] -->

The proof term of `"minskyNumbersBelow"` is a single three-step pipeline through `"decodeBelow"`, `"productionsBelow"` and `"mapEncodeBelow"`:

```wl
$TypeTheoryEnvironment["minskyNumbersBelow"]["Term"]
```

<!-- => (tm ∶ ℕ → 𝔹 → MachineTransition) (S ∶ ℕ) (machine ∶ machineBelow[tm, S]) (i ∶ ℕ) (bound ∶ i + 1 ≤ 84 S + 1) ↦ mapEncodeBelow[S, minskyProductions[tm, minskyDecode[i]], productionsBelow[tm, S, machine, minskyDecode[i], decodeBelow[S, i, bound]]] ∶ ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_S∶ℕ machineBelow[tm, S] ⇒ ∀_i∶ℕ i + 1 ≤ 84 S + 1 ⇒ allBelow[84 S + 1, minskyNumbers[tm, i]] -->

Finally, [TypeTheoryProofTree]() displays the entire derivation of `"machineToCyclicTag"`: `"minskySimulation"` and `"minskyNumbersSimulation"` compose first, `"minskyNumbersBelow"` feeds `"cookSimulation"`, and a second `"forwardSimulationCompose"` joins the two halves:

```wl
TypeTheoryProofTree[$TypeTheoryEnvironment["machineToCyclicTag"]["Term"]]
```

<!-- => derivation of machineToCyclicTag by ∀I and →I from forwardSimulationCompose over forwardSimulationCompose[minskySimulation, minskyNumbersSimulation] and cookSimulation[minskyNumbersBelow] -->

## Rung 3: Cyclic Tag Systems to System 5

### The Two Systems

Smith's System 5 operates on a pair of a bag of positive integers and a queue of rules (each a finite set of integers). Representing every bag and rule as a strictly increasing `{Naturals}` list lets symmetric difference (`"xorMerge"`) compute structurally with literal equality—no signed integers or permutation equivalence needed. Each step decrements every element of the bag by 1: if the head was 1, it is dropped and the first rule (shifted up by 1) is XOR-merged into the bag; otherwise every rule in the queue is shifted up by 1.

```wl
$TypeTheoryEnvironment["System5Configuration"]
```

<!-- => inductive type System5Configuration : Type with constructor system5Configuration : {ℕ} → {{ℕ}} → System5Configuration -->

Because a finite System 5 rule queue always terminates when its rules run out, rung 3 emulates a *fueled* cyclic tag system (`"FueledCyclicTag"`), which carries a remaining step budget alongside its `"CyclicTagConfiguration"`:

```wl
$TypeTheoryEnvironment["FueledCyclicTag"]
```

<!-- => inductive type FueledCyclicTag : Type with constructor fueledCyclicTag : CyclicTagConfiguration → ℕ → FueledCyclicTag -->

The encoder `"ctsToSystem5"[cfg, budget]` folds the doubling of each bit into the bag and rule queue: every bit 0 becomes a pair $\{x, x + 1\}$ (gap 1), every bit 1 becomes $\{x, x + 2\}$ (gap 2), and each scheduled appendant $a$ in `"cycleAppendants"[cfg[["appendants"]], budget]` becomes a four-rule block `{"shiftUp"[2, r2], r2, {}, {}}` where `r2 = "encodeAppendantSnd"[a, i]`. On Smith's p. 29 example (`0 1` with appendants `1` and `1 0`, budget 2), `"decodeBag"` reads back `0 0 1 1` at $t = 0$, `1 1` at $t = 4$, `1 1 0 0` at $t = 10$, and System 5 halts at $t = 11$. [TypeTheoryTerm]() holds its argument, so [With]() puts each time into the term:

```wl
Table[
	With[{n = t},
		NormalForm[TypeTheoryTerm[
			"optionBind"[
				"steps"["system5Step", n, "ctsToSystem5"["cyclicTagConfiguration"[{"false", "true"}, {{"true"}, {"true", "false"}}], 2]],
				{Typed[s, "System5Configuration"]} |-> "decodeBag"[s[["bag"]]]
			]
		]]
	],
	{t, {0, 4, 10, 11}}
]
```

<!-- => {some[{false, false, true, true}], some[{true, true}], some[{true, true, false, false}], Typed[none, OptionType[{𝔹}]]} -->

### The Relation and the Theorem

The relation `"system5Represents"[fc, s]` asserts that `s[["bag"]]` is `"pairsOf"["doubleWord"[fc[["config"]][["data"]]], starts]` for strictly ascending starts above 0 (`"pairsAsc"`), and that `s[["rules"]]` is the exact `"ruleBlocks"` for the remaining `budget`, shifted to $k + 3$ above an upper bound $k$ on the bag:

```wl
$TypeTheoryEnvironment["system5Represents"]
```

<!-- => definition system5Represents : FueledCyclicTag → System5Configuration → Prop := ... -->

`"system5Simulation"` proves that System 5 forward-simulates any fueled cyclic tag system along `"system5Represents"`:

```wl
$TypeTheoryEnvironment["system5Simulation"]
```

<!-- => theorem system5Simulation : forwardSimulation[fueledCyclicTagStep, system5Step, system5Represents] -->

Its axiom closure is empty:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["system5Simulation"]]
```

<!-- => <||> -->

### The Proof

The algebraic heart of rung 3 is `"xorMergeAppendant"`: XOR-merging a rule block's second rule `r2` with its shifted copy `shiftUp[2, r2]` produces the exact ascending pair encoding `"pairsOf"["doubleWord"[a], "startsOf"[a, i]]`:

```wl
$TypeTheoryEnvironment["xorMergeAppendant"]
```

<!-- => theorem xorMergeAppendant : ∀_a∶{𝔹} ∀_i∶ℕ xorMerge[encodeAppendantSnd[a, i], shiftUp[2, encodeAppendantSnd[a, i]]] == pairsOf[doubleWord[a], startsOf[a, i]] -->

One fueled cyclic tag step consumes four rules of System 5. On a `false` head bit (`"representsStepFalse"`), $x_2 + 1$ steps insert `r1` into the bag and immediately cancel it with `r2` via `"xorMergeCancelTail"`, followed by two empty-rule pops. On a `true` head bit (`"representsStepTrue"`), $x_2 + 2$ steps land `r2` offset by 2 from `r1`, so `"xorMergeAppendant"` appends the encoded doubled appendant cleanly onto the bag:

```wl
{$TypeTheoryEnvironment["representsStepFalse"], $TypeTheoryEnvironment["representsStepTrue"]}
```

<!-- => {theorem representsStepFalse : ..., theorem representsStepTrue : ...} -->

Rung 3 also supplies the interface theorems needed by rungs 4 and 7: `"ctsToSystem5Represents"`, `"representsDecode"` (decoding the bag back to `"doubleWord"[data]` with strict-increase, even-length, and gap-1/2 checks), `"representsRulesEmpty"`, `"representsBagNonEmpty"`, `"representsTerminal"`, and `"bound5Step"` (showing that the maximum entry in a System 5 configuration grows by at most 1 per step):

```wl
{$TypeTheoryEnvironment["representsDecode"], $TypeTheoryEnvironment["representsTerminal"], $TypeTheoryEnvironment["bound5Step"]}
```

<!-- => {theorem representsDecode : ..., theorem representsTerminal : ..., theorem bound5Step : ...} -->

## Rung 4: System 5 to System 4

### The Two Systems

Smith's System 4 moves a head in state `"state4A"`, `"state4B"`, or `"state4C"` across a tape of elements (`"star4"` markers and finite sets `"set4"[s]` of natural numbers, kept strictly increasing). Representing a configuration as a zipper `"System4Configuration"[left, right, state]`—with `left` nearest the head first and the active element at the head of `right`—matches rung 5 directly and keeps all five rules of `"system4Step"` purely structural:

```wl
$TypeTheoryEnvironment["System4Configuration"]
```

<!-- => inductive type System4Configuration : Type with constructor system4Configuration : {System4Element} → {System4Element} → System4State → System4Configuration -->

Because the finite tape of System 4 holds a fixed supply of starred empty pairs determined by the parameter $f$, rung 4 emulates a *fueled* System 5 configuration (`"FueledSystem5"`) carrying its `"System5Configuration"`, elapsed step count $j$, and remaining budget $h$:

```wl
$TypeTheoryEnvironment["FueledSystem5"]
```

<!-- => inductive type FueledSystem5 : Type with constructor fueledSystem5 : System5Configuration → ℕ → ℕ → FueledSystem5 -->

On Smith's p. 34 trace (`{0, 6, 8} {} *` to the left, `{3, 4} * {8} {11, 20}` to the right, in state `B`), step 1 decrements `{3, 4}` to `{2, 3}` (staying in `B` since 0 is absent) and moves right onto `*`, and step 2 drops `*`, returns to `{2, 3}`, and flips to state `A`, each step count put into the term with [With]() as before:

```wl
Table[
	With[{n = t},
		NormalForm[TypeTheoryTerm[
			"steps"["system4Step", n,
				"system4Configuration"[
					{"star4", "set4"[Typed[{}, {Naturals}]], "set4"[{0, 6, 8}]},
					{"set4"[{3, 4}], "star4", "set4"[{8}], "set4"[{11, 20}]},
					"state4B"
				]
			]
		]]
	],
	{t, {0, 1, 2}}
]
```

<!-- => {some[system4Configuration[{star4, set4[{}], set4[{0, 6, 8}]}, {set4[{3, 4}], star4, set4[{8}], set4[{11, 20}]}, state4B]], some[system4Configuration[{set4[{2, 3}], star4, set4[{}], set4[{0, 6, 8}]}, {star4, set4[{8}], set4[{11, 20}]}, state4B]], some[system4Configuration[{star4, set4[{}], set4[{0, 6, 8}]}, {set4[{2, 3}], set4[{8}], set4[{11, 20}]}, state4A]]} -->

The encoder `"system5ToSystem4"[s, f]` maps each positive bag element $e$ to the even position $2(e - 1)$ (`"encodeBag4"`), appends $f$ starred empty pairs, and encodes each rule $r$ into two blocks (`"encRuleSet"[r, f, 0]` and the toggle set `"allInts"[3 f + 1]`). Reading the XOR-parity across the leading sets with `"decodeS4"` recovers the bag (and returns `"none"` if any odd position has odd parity):

```wl
NormalForm[TypeTheoryTerm["decodeS4"["system5ToSystem4"["system5Configuration"[{1, 2}, {{0}}], 4], 6]]]
```

<!-- => some[{1, 2}] -->

### The Relation and the Theorem

The relation `"system4Represents"[f, fs, c]` states that $c$ sits in `"state4A"` at the left end of a tape of the form `sets4[K] ++ starredEmptyPairs[f - 2 j] ++ encBlocks[s.rules, f, 2 j]`, with $2j + 2h < f$, strictly increasing sets in $K$ whose XOR-parity `"parMem"[x, K]` matches `"memNat"[x, "encodeBag4"[s.bag]]` for every $x$ in the valid band $x + 2j + 2 < 2f$, and all bag and rule entries bounded below $f$:

```wl
$TypeTheoryEnvironment["system4Represents"]
```

<!-- => definition system4Represents : ℕ → FueledSystem5 → System4Configuration → Prop := ... -->

`"system4Simulation"` proves that for every $f$, System 4 forward-simulates fueled System 5 along `"system4Represents"[f]`:

```wl
$TypeTheoryEnvironment["system4Simulation"]
```

<!-- => theorem system4Simulation : ∀_f∶ℕ forwardSimulation[fueledSystem5Step, system4Step, system4Represents[f]] -->

Its axiom closure is empty:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["system4Simulation"]]
```

<!-- => <||> -->

### The Proof

System 4's execution is factored into nine zipper run macros—sweep, walk-left, C-phase, D-step (`"system4DStep"`), pre-loop, loop iteration, final pass, and the full pop phase (`"system4PopPhase"`):

```wl
$TypeTheoryEnvironment["system4PopPhase"]
```

<!-- => theorem system4PopPhase : ... -->

When 1 is not in the bag, `"repS4DStep"` executes a single `"system4DStep"` (two zero-free passes, consuming two starred empty pairs and shifting all encoded rule blocks by 2); it does not require `s.rules` to be non-empty, so `"repS4Terminal"` can iterate it once rules run out. When 1 is in the bag and a rule $r$ is popped, `"repS4PStep"` decomposes $f = g_0 + (2j + 3)$ and chains two `"system4PopPhase"` runs: the first absorbs `"encRuleSet"[r, f, 2 j]` and the second cancels the `allInts[3 f + 1]` mask, leaving the XOR-merged bag in the valid parity band:

```wl
{$TypeTheoryEnvironment["repS4DStep"], $TypeTheoryEnvironment["repS4PStep"]}
```

<!-- => {theorem repS4DStep : ..., theorem repS4PStep : ...} -->

Rung 4 also exports the full interface for rungs 5 and 7: `"system5ToSystem4Represents"`, `"system5ToSystem4WellFormed"` (no adjacent stars, ends with a set, and every set element at most $3f + 2$), `"repS4DecodeBand"` and `"repS4TurnStep"` (decoding before and after the 1-step turn into `"state4B"`), and `"repS4Exit"` / `"repS4Terminal"` (budgeted exit to the right in `"state4C"` with $1 \le k$):

```wl
{$TypeTheoryEnvironment["system5ToSystem4WellFormed"], $TypeTheoryEnvironment["repS4DecodeBand"], $TypeTheoryEnvironment["repS4TurnStep"], $TypeTheoryEnvironment["repS4Terminal"]}
```

<!-- => {theorem system5ToSystem4WellFormed : ..., theorem repS4DecodeBand : ..., theorem repS4TurnStep : ..., theorem repS4Terminal : ...} -->

## Rung 5: System 4 to System 3

### The Two Systems

Rung 5 bridges System 4's tape of finite sets and stars down to Smith's System 3, a 3-state, 3-color lookahead machine (`"lookaheadStep"["system3"]`). Each finite set $s$ on the System 4 tape is encoded as a width-$2^w$ bit vector (rendered in colors `"color1"` for `false` and `"color2"` for `true`, with `"color0"` marking stars) whose iterated Rule-60 prefix-XOR parities (`"parAt"[x, i]`) recover `"memNat"[i, s]`. The basis vectors `"rowBits"[2^w, i]` (for $i < 2^w$) are built from the unit vector `{true, false, ..., false}` by Rule-60 steps (`"stepR"`):

```wl
Table[
	With[{j = i}, NormalForm[TypeTheoryTerm["rowBits"[4, j]]]],
	{i, 0, 3}
]
```

<!-- => {{true, false, false, false}, {true, true, false, false}, {true, false, true, false}, {true, true, true, true}} -->

Encoding a set $s$ with `"encSet"[2^w, s]` XORs the basis vectors for $s$ and, if the leading bit is `false`, adds `"rowBits"[2^w, 2^w - 2]` (out of the valid parity range) so that every initial block begins with `true` (`"firstTrueEncSet"`):

```wl
{
	NormalForm[TypeTheoryTerm["encSet"[4, {0, 1}]]],
	Table[With[{k = i}, NormalForm[TypeTheoryTerm["parAt"["encSet"[4, {0, 1}], k]]]], {i, 0, 1}]
}
```

<!-- => {{true, true, true, false}, {true, true}} -->

To track how a System 3 zipper corresponds to a System 4 configuration without index arithmetic, rung 5 introduces `"AbstractConfig"`—a zipper of encoded `"TapeItem"` blocks with a parametric `"LeftEnd"` (zero-padding reserve), a parametric right `"Closing"`, the System 4 state, and a five-constructor `"Focus3"` locating the System 3 head inside the active block—together with fueled System 4 (`"FueledSystem4"`):

```wl
{$TypeTheoryEnvironment["AbstractConfig"], $TypeTheoryEnvironment["FueledSystem4"]}
```

<!-- => {inductive type AbstractConfig : Type with constructor abstractConfig : {TapeItem} → {TapeItem} → LeftEnd → Closing → System4State → Focus3 → AbstractConfig, inductive type FueledSystem4 : Type with constructor fueledSystem4 : System4Configuration → ℕ → FueledSystem4} -->

The Wolfram (2,3) tape decoder `"decodeW23"[N, b, cfg]` scans the non-zero cells from the head up to the first `"color0"` (the leading star), XOR-folds width-$N$ chunks into a single parity vector, extracts the System 4 bag over positions below $b$ (rejecting odd-position parity), and decodes the bag into bits. On a width-8 block encoding $\{0, 2\}$ (the System 4 encoding of bag $\{1, 2\}$, which represents bit `false`):

```wl
NormalForm[TypeTheoryTerm[
	"decodeW23"[8, 4, "phi2"["phi3"["acToSystem3"[
		"abstractConfig"[Typed[{}, {"TapeItem"}], {"itemStar", "itemSet"["encSet"[8, Typed[{}, {Naturals}]], Typed[{}, {Naturals}]]},
			"leftEndZeros"[1, 1], "closingOne", "state4B",
			"focusSetB"["headBool"["encSet"[8, {0, 2}]], "tailList"["encSet"[8, {0, 2}]], {0, 2}]]
	]]]]
]]
```

<!-- => some[{false}] -->

### The Relation and the Theorem

The representation relation `"system3Represents"[w, rc, fs, c3]` asserts the existence of a well-formed `"AbstractConfig"` $a$ with closing `rc` (`"acOk"[w, fs[["budget"]], a]`) projecting to `c3` under `"acToSystem3"` and to `fs[["config"]]` under `"acToSystem4"`. `"system3Simulation"` proves that System 3 forward-simulates fueled System 4 along `"system3Represents"[w, rc]`, and composing with rung 6 (`"system0Simulates3"`) yields `"system0SimulatesSystem4"` directly to Wolfram's (2,3) lookahead machine:

```wl
{$TypeTheoryEnvironment["system3Simulation"], $TypeTheoryEnvironment["system0SimulatesSystem4"]}
```

<!-- => {theorem system3Simulation : ∀_w∶ℕ ∀_rc∶Closing forwardSimulation[fueledSystem4Step, lookaheadStep[system3], system3Represents[w, rc]], theorem system0SimulatesSystem4 : ∀_w∶ℕ ∀_rc∶Closing forwardSimulation[fueledSystem4Step, lookaheadStep[system0], (fs ∶ FueledSystem4) (c0 ∶ LookaheadConfiguration) ↦ ∃_c3∶LookaheadConfiguration (system3Represents[w, rc, fs, c3] ∧ c0 == phi2[phi3[c3]])]} -->

Its axiom closure is empty:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["system0SimulatesSystem4"]]
```

<!-- => <||> -->

### The Proof

Over $\mathrm{GF}(2)$, Rule 60's step function `"stepR"` satisfies the Frobenius identity `"stepRIteratePow2"`: iterating `"stepR"` $2^w$ times equals shifting right by $2^w$ XOR the identity. From that identity, induction on $w$ establishes orthogonality (`"parAtRowBits"`): `"parAt"["rowBits"[2^w, i], k] == DecideProposition[k == i]` for all $i, k < 2^w$:

```wl
{$TypeTheoryEnvironment["stepRIteratePow2"], $TypeTheoryEnvironment["parAtRowBits"]}
```

<!-- => {theorem stepRIteratePow2 : ..., theorem parAtRowBits : ...} -->

Five System 3 run macros (`"sys3WalkLeft"`, `"sys3TurnA"`, `"sys3StarB"`, and full block scans `"sys3ScanBlock"` in states B and C) lift to `"scanRun"`, `"turnRun"`, and all seven focus/state cases of `"acStep"`. Rung 5 also exports the complete interface needed by rung 7: `"rep3Init"` (encoding any well-formed initial System 4 tape with $h + 3 \le 2^w$), `"rep3Exit"` / `"phiExit"` / `"phi2StateNotC"` / `"wolfram23ExitStep"` (exiting cleanly off the right end in state B on `color2` into blank `color0` in state A), and `"rep3Decode"` (showing `"decodeW23"` matches `"decodeS4"` followed by `"decodeBag"` and that `"color0"` occurs on the right tape):

```wl
{$TypeTheoryEnvironment["rep3Init"], $TypeTheoryEnvironment["rep3Exit"], $TypeTheoryEnvironment["wolfram23ExitStep"], $TypeTheoryEnvironment["rep3Decode"]}
```

<!-- => {theorem rep3Init : ..., theorem rep3Exit : ..., theorem wolfram23ExitStep : ..., theorem rep3Decode : ...} -->

## Rung 7: Conjecture 0 and Universality

### Schedules, Confinement, and Conjecture 0

Rung 7 joins rungs 1 through 6 into two headline theorems: Smith's finite-form Conjecture 0 (`"conjecture0Finite"`) for arbitrary cyclic tag systems, and universality (`"wolfram23Universal"`) for arbitrary binary Turing machines.

First, `"forwardSimulationSchedule"` turns any `"forwardSimulation"` over an $n$-step source run into a strictly increasing time schedule $\mathit{times} : \mathbb{N} \to \mathbb{N}$ with $\mathit{times}(0) = 0$ tracking every intermediate step $i \le n$. Second, `"turingMachineConfinement"` lifts runs of `"lookaheadStep"["system0"]` starting outside `"stateC"` to `"turingMachineStep"["system0"]`, proving that the tape size `"configSize"` stays invariant and the head never leaves the initial tape:

```wl
{$TypeTheoryEnvironment["forwardSimulationSchedule"], $TypeTheoryEnvironment["turingMachineConfinement"]}
```

<!-- => {theorem forwardSimulationSchedule : ..., theorem turingMachineConfinement : ...} -->

Combining the schedules of rungs 3, 4, and 5+6 with `"rep3Init"`, `"repS4TurnStep"`, `"rep3Decode"`, `"repS4DecodeBand"`, `"representsDecode"`, `"repS4Terminal"`, `"rep3Exit"`, and `"wolfram23ExitStep"` yields Smith's finite-form Conjecture 0: any finite cyclic tag run ending in nonempty data is emulated by Wolfram's (2,3) machine from a state-A configuration, decodes via `"decodeW23"` to `"doubleWord"[ci[["data"]]]` at every step, stays confined through $T$, and exits cleanly off the right end at $T + 1$:

```wl
$TypeTheoryEnvironment["conjecture0Finite"]
```

<!-- => theorem conjecture0Finite : ∀_cfg∶CyclicTagConfiguration ∀_M∶ℕ ∀_cfgM∶CyclicTagConfiguration steps[cyclicTagStep, M, cfg] == some[cfgM] ⇒ ¬cfgM[[data]] == {} ⇒ ∃_start∶LookaheadConfiguration ∃_w∶ℕ ∃_b∶ℕ ∃_times∶ℕ → ℕ ∃_T∶ℕ ... -->

### The Computable Binary-Machine Decoder

To recover the simulated binary Turing machine configuration from Wolfram's (2,3) tape, rung 7 builds a completely computable decoder `"decodeTM"[S, N, b, cfg]` composing four exact inverse layers:

- `"decodeW23"[N, b, cfg]` extracts the doubled cyclic tag data from the Wolfram (2,3) tape;
- `"undbl"` undoes bit doubling (rejecting odd lengths or mismatched adjacent bits with `"none"`);
- `"decodeTagWord"[84 S + 1, bits]` splits Cook's one-hot blocks of width $84S + 1$ back into symbol indices and maps `"minskyDecode"`;
- `"parseWord"` parses the Minsky word $A_q\,\mathrm{pad}\,(\alpha_q\,\mathrm{pad})^m\,B_q\,\mathrm{pad}\,(\beta_q\,\mathrm{pad})^r$ and `"cfgOfNums"` converts $(q, m, r)$ back into a canonical `"BinaryConfiguration"` with trailing `"false"` blanks stripped (`"canon"`).

Each layer computes directly in the kernel:

```wl
{
	NormalForm[TypeTheoryTerm["undbl"["doubleWord"[{"true", "false", "true"}]]]],
	NormalForm[TypeTheoryTerm["decodeTagWord"[4, "encodeWord"[4, {2, 0, 3}]]]],
	NormalForm[TypeTheoryTerm["parseWord"["binaryWord"["binaryConfiguration"[1, {"true", "false"}, "true", {"false", "true", "false"}]]]]],
	NormalForm[TypeTheoryTerm["cfgOfNums"[1, 1, 5]]]
}
```

<!-- => {some[{true, false, true}], some[{2, 0, 3}], some[minskyParsed[1, 1, 5]], binaryConfiguration[1, {true}, true, {false, true}]} -->

`"decodeTM"` combines the layers into one function:

```wl
$TypeTheoryEnvironment["decodeTM"]
```

<!-- => definition decodeTM : ℕ → ℕ → ℕ → LookaheadConfiguration → OptionType[BinaryConfiguration] := (S ∶ ℕ) (N ∶ ℕ) (b ∶ ℕ) (cfg ∶ LookaheadConfiguration) ↦ optionBind[decodeW23[N, b, cfg], (dw ∶ {𝔹}) ↦ optionBind[undbl[dw], decodeCTS[S]]] -->

### The Universality Theorem

Composing `"machineToCyclicTag"` (rungs 1 and 2) with `"conjecture0Finite"` (rungs 3 through 6) and `"decodeCTSWord"` yields the headline theorem `"wolfram23Universal"`: for any binary Turing machine $\mathit{tm}$ whose states stay below $S$, any starting configuration $c$ with state below $S$, and any finite $n$-step run of $\mathit{tm}$, there exist a state-A starting configuration $\mathit{start}$ of Wolfram's (2,3) machine, decoding parameters $w$ and $b$, a strictly increasing schedule $\mathit{times}$, and a final time $T$ such that at every step $i \le n$, `"decodeTM"[S, "pow2"[w], b, cfgi] == "some"["canon"[ci]]` with `"color0"` present to the right of the head, the tape never grows through time $T$, and at $T + 1$ the machine exits cleanly to the right into state A on a fresh blank cell:

```wl
$TypeTheoryEnvironment["wolfram23Universal"]
```

<!-- => theorem wolfram23Universal : ∀_tm∶ℕ → 𝔹 → MachineTransition ∀_S∶ℕ ∀_c∶BinaryConfiguration ∀_n∶ℕ ∀_c2∶BinaryConfiguration machineBelow[tm, S] ⇒ c[[state]] + 1 ≤ S ⇒ steps[binaryStep[tm], n, c] == some[c2] ⇒ ∃_start∶LookaheadConfiguration ∃_w∶ℕ ∃_b∶ℕ ∃_times∶ℕ → ℕ ∃_T∶ℕ ... -->

Both `"conjecture0Finite"` and `"wolfram23Universal"` rest on the kernel alone, with empty axiom closures:

```wl
{
	TypeTheoryAxiomClosure[TypeTheoryTerm["conjecture0Finite"]],
	TypeTheoryAxiomClosure[TypeTheoryTerm["wolfram23Universal"]]
}
```

<!-- => {<||>, <||>} -->

That completes the formalization. Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Future Directions

The finite universality theorem `"wolfram23Universal"` is complete and checked with zero axioms. A natural extension is the infinite form—a single infinite periodic-background tape that simulates an arbitrary binary Turing machine for all $n$ simultaneously—for which rung 5's `"AbstractConfig"` already keeps its left-end padding (`"LeftEnd"`) and right closing (`"Closing"`) parametric.
