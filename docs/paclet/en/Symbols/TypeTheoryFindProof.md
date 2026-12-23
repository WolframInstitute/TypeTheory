---
Template: Symbol
Name: TypeTheoryFindProof
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryFindProof
Keywords: [automated theorem proving, ATP, first-order prover, hammer, premise selection, SInE, relevance filter, FindEquationalProof, TFindProof, THVMLink, equational reasoning, completion, critical pairs, proof reconstruction, replay, used premises, AxiomaticTheory, notable theorems]
SeeAlso: [TypeTheoryTactic, TypeTheoryProof, TypeTheoryProofReport, TypeTheoryDetermine, TypeTheoryAxiom, TypeTheoryTheorem, TypeTheoryAxiomClosure, TypeTheoryFormalize, FindEquationalProof, ProofObject, AxiomaticTheory]
RelatedGuides: [Proofs, TypeTheory]
---

## Usage

<code>[TypeTheoryFindProof]()[*statement*]</code> finds a proof of *statement* in the default environment, [$TypeTheoryEnvironment](), with a first-order prover: from the hypotheses of *statement* and from theorems and axioms of the environment that it selects, the proof replayed as a proof of the type theory and checked by the kernel.

<code>[TypeTheoryFindProof]()[*statement*, *env*]</code> proves *statement* in the [TypeTheoryEnvironment]() *env*, or in the library environment named by *env*, such as `"Integers"`.

<code>[TypeTheoryFindProof]()[*equation*, *laws*]</code> proves a first-order equation from a law or a list of laws and returns the checked proof and the [ProofObject]().

## Details & Options

- A first-order prover, the kind of program that solves the problems of the TPTP library, searches for proofs from axioms written in first-order logic. [TypeTheoryFindProof]() is the bridge from such a prover to a proof the kernel accepts. It runs four stages:

| Stage | What it does |
| --- | --- |
| introduction | the variables and hypotheses of *statement* become the context of a goal, as `"Introduce"` makes them |
| selection | the premises are chosen among the theorems and axioms of the environment that can serve the goal |
| search | the prover gets the goal, the hypotheses and the premises as Wolfram Language equations, and gives a [ProofObject]() |
| replay | each step of the [ProofObject]() becomes a proof of the type theory, and the kernel checks the whole |

- The prover is untrusted, as every tactic is: the replay builds the proof term of each step again from the hypotheses and premises it cites, and the kernel checks the term. A step the replay cannot read makes the call fail; it never makes a false statement proved.
- The goal is an equation, possibly under variables and hypotheses: <code>[ForAll]()[{*x1*, ...}, *h1* \[Implies] ... \[Implies] *l* == *r*]</code>. The hypotheses and premises it uses are equations of the same type for all values of their variables, <code>[ForAll]()[{[Typed]()[*y1*, *type*], ...}, *l* == *r*]</code>, the unit-equality fragment that provers solve by completion. Premises are theorems and axioms of the environment at no universe levels; the prelude's standard axioms are none.
- Premises are selected by SInE (Hoder and Voronkov, 2011): a premise is triggered by its rarest constants, those that occur in hardly more premises than its rarest one. From the constants of the goal, each round takes the premises that the constants reached so far trigger, and adds their constants. In a round, a premise triggered by a rarer constant comes first, so a goal with `Mod` and `Plus` takes the theorems about `Mod` before the laws of `Plus`. SInE gives the order; the premises it does not reach follow in the order of the environment, up to `"MaxPremises"`, so a small theory gives all of its premises. Selecting reads the statement of every constant, so in an environment of more than 20,000 constants, as a lazy archive of a large library, `"Premises"` -> [Automatic]() and [All]() give `Failure["TooManyConstants", ...]` at once, and the premises are named instead.
- The prover is `TFindProof` of the THVMLink paclet where version 0.2.7 or later is installed and its library loads, and Wolfram's [FindEquationalProof]() otherwise. THVMLink is no dependency of TypeTheory: it is looked for on the first call and loaded then.
- A goal that is no equation, such as a divisibility, a disjunction or an inequality, takes the first-order route where THVMLink's clausal prover runs in the kernel's own process:
  - The goal is closed over its variables and hypotheses and written as a problem of TPTP's typed first-order language with arithmetic (TFA), with ℕ and ℤ as the prover's integers.
  - The premises are selected the same way among the theorems, axioms and definitions that state first-order formulas.
  - The prover gives its proof as TSTP text. Replay takes formulas apart for clausification, checks arithmetic certificates and proves resolution steps from their parents. For an arithmetic lemma without a certificate, replay tries to derive a contradiction from the negation of the lemma alone. This can establish that a natural number product is nonnegative. The kernel checks the resulting proof of the goal.
  - To inspect a clausal search, use [TypeTheoryProofReport]() with `"Search" -> "FindProof"` and `"IncludeProverEvidence" -> True`. The report retains the TPTP problem, the solver's answer and the replay outcome.
  - Where a step is not proved, the premises the prover cites are the only theorems from which the saturation of [TypeTheoryDetermine]() proves the goal again, and the kernel checks that proof.
  - An equation that the equational route does not prove takes the first-order route next, which also reads the hypotheses and premises that are no equations, as `h : PrimeQ[p]` or <code>[ForAll]()[{*x*}, *p*[*x*] \[Implies] *f*[*x*] == *c*]</code>. Each route's prover gets the [TimeConstraint]().
  - Without the clausal prover in the kernel's process, such a goal fails as before. TypeTheory never runs THVMLink's FindProof program, another process.
- With [Method]() `->` [Automatic]() and one to eight named theorems, a goal outside the prover's language can still be an instance of a theorem. For a goal and theorems without universe parameters, [TypeTheoryFindProof]() tries to apply the theorems directly, for at most two seconds in total or the shorter [TimeConstraint](). The kernel checks the resulting proof term. If none applies, the original [Failure]() stands.
- The result is an [Association]():

| Key | Value |
| --- | --- |
| `"Statement"` | *statement*, a [TypeTheoryTerm]() |
| `"Proof"` | the finished [TypeTheoryProof](), checked by the kernel |
| `"Prover"` | `"TFindProof"` or `"FindEquationalProof"`, or [None]() where no search was needed |
| `"Premises"` | the selected premises in order, or the names supplied for a direct application |
| `"UsedPremises"` | the premises the checked proof term cites |
| `"ProofObject"` | the prover's [ProofObject](), or [None]() for a first-order proof or a direct application |

- A premise named by a string is the string, and one named by a symbol is the symbol in [HoldForm](); either is a premise again in `"Premises"`.
- The tactic <code>[TypeTheoryTactic]()["FindProof"]</code> runs the same stages on a goal of a [TypeTheoryProof](): <code>[TypeTheoryTactic]()["FindProof"[{*name*, ...}]]</code> takes the premises named, and <code>[TypeTheoryTactic]()["FindProof"[[All]()]]</code> every one; [Method](), [TimeConstraint]() and `"MaxPremises"` follow as options.
- [TypeTheoryFindProof]() has the [HoldAll]() attribute. It reads a statement and literal laws as written and evaluates the environment and options.
- With explicit laws the prover is [FindEquationalProof](). Use [ForAll]() to bind variables in a law. Use uninterpreted symbols with a fixed number of arguments for operations. Parameters such as `e` have the same meaning in the goal and in every law.
- The proof quantifies over a type, the operations and the parameters. The laws become hypotheses named `"law1"`, `"law2"` and so on in the order supplied. In this form `"Premises"` lists their local names and `"UsedPremises"` lists those used by the proof. [TimeConstraint]() bounds the search. An unsupported equation or unsuccessful search gives a [Failure]() tagged `"EquationalProof"`.
- A failure says why, tagged `"EquationExpected"` where the goal is no equation, `"NoEquationalHypotheses"` where no hypothesis and no premise can serve, `"PremiseExpected"` for a premise that is no equation of the goal's type, `"ProverUnavailable"` where `Method -> "TFindProof"` and THVMLink does not load, and `"NoEquationalProof"` where the prover finds no proof in the time or the replay fails, with the prover's reason. On the first-order route the tags are:
  - `"NotFirstOrder"` where the goal quantifies over types, propositions or functions.
  - `"NoFirstOrderProof"` where the clausal prover finds no proof, with its status.
  - `"NoReproof"` where neither the prover's steps nor the saturation from the premises it cites prove the goal again; the message names the step that is not proved.
  - After the equational route, an equation fails with the first-order route's tag, or with the equational route's where the goal quantifies over types, propositions or functions.
- When selecting premises from an environment, a failure keeps `"Prover"`, `"Premises"` and `"ProofObject"`.
- The following options can be given:

| Option | Default | Description |
| --- | --- | --- |
| [Method]() | [Automatic]() | `"TFindProof"` or `"FindEquationalProof"`; [Automatic]() takes `"TFindProof"` where it loads |
| [TimeConstraint]() | `30` | seconds the prover may search, on each route |
| `"Premises"` | [Automatic]() | the premises: [Automatic]() selects them, [All]() takes every one, and a list names them |
| `"MaxPremises"` | `16` | the most premises selected |

## Basic Examples

If `e` is a right identity, applying the operation twice with `e` on the right takes `e` back to itself.

```wl
result = TypeTheoryFindProof[f[f[e, e], e] == e, ForAll[a, f[a, e] == a]]
```

<!-- => <|"Statement" -> ∀ U f e, (∀ a, f[a, e] == a) ⇒ f[f[e, e], e] == e, "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {"law1"}, "UsedPremises" -> {"law1"}, "ProofObject" -> ProofObject[...]|> -->

The first rewrite uses the law at `f[e, e]`, leaving `f[e, e] == e`. The second uses it at `e` and closes the goal.

```wl
result["Proof"]["Tactics"]
```

<!-- => {TypeTheoryTactic["Introduce"["U", f, e, "law1"]], TypeTheoryTactic["Rewrite"["law1"[f[e, e]]]], TypeTheoryTactic["Rewrite"["law1"[e]]]} -->

The law is a hypothesis of the statement, so the environment acquires no new axiom.

```wl
result["Proof"]["Statement"]
```

<!-- => ∀ U f e, (∀ a, f[a, e] == a) ⇒ f[f[e, e], e] == e -->

---

Supply several laws and see which ones the proof uses.

```wl
TypeTheoryFindProof[f[f[e, e], e] == e, {ForAll[a, f[a, e] == a], b == c}]["UsedPremises"]
```

<!-- => {"law1"} -->

---

In the integers, an exchange of terms that needs both the associativity and the commutativity of addition:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

```wl
findProofExchange = TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)]]
```

<!-- => <|"Statement" -> ∀_a∶ℤ ∀_b∶ℤ ∀_c∶ℤ (a + b) + c == b + (a + c), "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity", "integerAdditionZero", "integerDistributivity", "integerAdditionZeroLeft", "integerDistributivityRight", "integerMultiplicationCommutativity", "integerMultiplicationAssociativity", "integerMultiplicationOne", "integerMultiplicationZeroLeft", "integerMultiplicationZeroRight", "integerMultiplicationOneLeft", "integerAdditionNegation", "integerSubtractionNegation", "integerNegationProduct", "integerPowerZero"}, "UsedPremises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity"}, "ProofObject" -> ProofObject[...]|> -->

Of the 16 premises selected, the proof cites two:

```wl
findProofExchange["UsedPremises"]
```

<!-- => {"integerAdditionCommutativity", "integerAdditionAssociativity"} -->

The proof is a theorem of the environment:

```wl
TypeTheoryEnvironment[{TypeTheoryTheorem["additionExchange", findProofExchange["Proof"]]}]["additionExchange"]
```

<!-- => theorem additionExchange : ∀_a∶ℤ ∀_b∶ℤ ∀_c∶ℤ (a + b) + c == b + (a + c) -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A theory of your own: a group, given by a left identity and left inverses, as axioms of the environment:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[G, TypeUniverse[1]],
    TypeTheoryAxiom[mul, TypeSpecifier[{G, G} -> G]],
    TypeTheoryAxiom[one, G],
    TypeTheoryAxiom[inv, TypeSpecifier[{G} -> G]],
    TypeTheoryAxiom[mulAssociativity, ForAll[{Typed[x, G], Typed[y, G], Typed[z, G]}, mul[mul[x, y], z] == mul[x, mul[y, z]]]],
    TypeTheoryAxiom[oneLeft, ForAll[{Typed[x, G]}, mul[one, x] == x]],
    TypeTheoryAxiom[invLeft, ForAll[{Typed[x, G]}, mul[inv[x], x] == one]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

The identity is also a right identity, which the prover derives from all three axioms. Expand the [ProofObject]() to see the equation and axioms in the prover's notation. In this example `f1`, `f2` and `f3` stand for `mul`, `x` and `one`, respectively.

```wl
TypeTheoryFindProof[ForAll[{Typed[x, G]}, mul[x, one] == x]]
```

<!-- => <|"Statement" -> ∀_x∶G mul[x, one] == x, "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {oneLeft, mulAssociativity, invLeft}, "UsedPremises" -> {oneLeft, mulAssociativity, invLeft}, "ProofObject" -> ProofObject[...]|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Scope

The premises can be named; the statement is proved from them alone:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers",
    "Premises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity"}]
```

<!-- => <|"Statement" -> ∀_a∶ℤ ∀_b∶ℤ ∀_c∶ℤ (a + b) + c == b + (a + c), "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity"}, "UsedPremises" -> {"integerAdditionCommutativity", "integerAdditionAssociativity"}, "ProofObject" -> ProofObject[...]|> -->

---

A hypothesis of the statement that is an equation serves as a premise:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, a == b \[Implies] a + b == b + b], "Integers"]["UsedPremises"]
```

<!-- => {"integerAdditionCommutativity"} -->

---

The tactic `"FindProof"` runs the same stages on a goal of a proof:

```wl
TypeTheoryProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, (0 + a) + b == b + a], "Integers", {TypeTheoryTactic["FindProof"]}]
```

<!-- => Proof complete -->

With the premises named:

```wl
TypeTheoryProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, (0 + a) + b == b + a], "Integers",
    {TypeTheoryTactic["FindProof"[{"integerAdditionZeroLeft", "integerAdditionCommutativity"}]]}]
```

<!-- => Proof complete -->

---

The prover's proof is a [ProofObject](), whose graph shows the axioms, critical pairs and substitutions the replay turned into the kernel's proof term:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers"]["ProofObject"]["ProofGraph"]
```

<!-- => a Graph of the proof's steps -->

## Options

### Premises

`"Premises" -> All` gives the prover every equation of the integers' type among the theorems:

```wl
Length[TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, a + b == b + a], "Integers", "Premises" -> All]["Premises"]]
```

<!-- => 18 -->

---

If every value of a function on the natural numbers is at most $b$, its first value is at most $b$. Prove this once for every bound.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryDefinition[AllValuesBounded,
        {Typed[f, Naturals -> Naturals], Typed[b, Naturals]} |-> ForAll[{Typed[n, Naturals]}, f[n] <= b]
    ],
    TypeTheoryDefinition[InitialValueBounded,
        {Typed[f, Naturals -> Naturals], Typed[b, Naturals]} |-> f[0] <= b
    ],
    TypeTheoryTheorem[BoundAtZero,
        ForAll[{Typed[f, Naturals -> Naturals], Typed[b, Naturals]},
            AllValuesBounded[f, b] \[Implies] InitialValueBounded[f, b]],
        {f, b, bounded} |-> bounded[0]
    ]
}]
```

<!-- => TypeTheoryEnvironment summary box: 281 constants -->

The new goal quantifies over functions, so the first-order prover cannot express it. Name the theorem to apply it directly with $b=2$. The result shows which theorem the proof uses.

```wl
TypeTheoryFindProof[ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
    "Premises" -> {BoundAtZero}]
```

<!-- => <|"Statement" -> ∀_f∶ℕ→ℕ AllValuesBounded[f, 2] ⇒ InitialValueBounded[f, 2], "Proof" -> Proof complete, "Prover" -> None, "Premises" -> {BoundAtZero}, "UsedPremises" -> {BoundAtZero}, "ProofObject" -> None|> -->

Give the same premise to the tactic in a proof.

```wl
TypeTheoryProof[ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
    {TypeTheoryTactic["FindProof"[{BoundAtZero}]]}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

### MaxPremises

`"MaxPremises"` bounds the selection, which keeps the premises SInE ranks first:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, (a + b) + c == b + (a + c)], "Integers", "MaxPremises" -> 4]["Premises"]
```

<!-- => {"integerAdditionCommutativity", "integerAdditionAssociativity", "integerAdditionZero", "integerDistributivity"} -->

### Method

`Method -> "FindEquationalProof"` uses Wolfram's prover where THVMLink is installed too:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, a + b == b + a], "Integers", Method -> "FindEquationalProof"]["Prover"]
```

<!-- => "FindEquationalProof" -->

### TimeConstraint

[TimeConstraint]() bounds the prover's search. A group need not be commutative, so no proof is found:

```wl
TypeTheoryFindProof[ForAll[{Typed[x, G], Typed[y, G]}, mul[x, y] == mul[y, x]],
    TypeTheoryEnvironment[{
        TypeTheoryAxiom[G, TypeUniverse[1]],
        TypeTheoryAxiom[mul, TypeSpecifier[{G, G} -> G]],
        TypeTheoryAxiom[one, G],
        TypeTheoryAxiom[inv, TypeSpecifier[{G} -> G]],
        TypeTheoryAxiom[mulAssociativity, ForAll[{Typed[x, G], Typed[y, G], Typed[z, G]}, mul[mul[x, y], z] == mul[x, mul[y, z]]]],
        TypeTheoryAxiom[oneLeft, ForAll[{Typed[x, G]}, mul[one, x] == x]],
        TypeTheoryAxiom[invLeft, ForAll[{Typed[x, G]}, mul[inv[x], x] == one]]
    }],
    TimeConstraint -> 5]
```

<!-- => Failure["NoEquationalProof", ...]: No proof of the goal x ∶ G, y ∶ G ⊢ mul[x, y] == mul[y, x] is found to replay: FindEquationalProof finds no proof in 5 seconds. -->

## Applications

Build a theory law by law: each law proved is a theorem, and a premise of the next. A group by its left laws:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[G, TypeUniverse[1]],
    TypeTheoryAxiom[mul, TypeSpecifier[{G, G} -> G]],
    TypeTheoryAxiom[one, G],
    TypeTheoryAxiom[inv, TypeSpecifier[{G} -> G]],
    TypeTheoryAxiom[mulAssociativity, ForAll[{Typed[x, G], Typed[y, G], Typed[z, G]}, mul[mul[x, y], z] == mul[x, mul[y, z]]]],
    TypeTheoryAxiom[oneLeft, ForAll[{Typed[x, G]}, mul[one, x] == x]],
    TypeTheoryAxiom[invLeft, ForAll[{Typed[x, G]}, mul[inv[x], x] == one]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

The right identity, as a theorem:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[mulOneRight, TypeTheoryFindProof[ForAll[{Typed[x, G]}, mul[x, one] == x]]["Proof"]]}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

The inverse of a product, from the axioms and the new theorem:

```wl
TypeTheoryFindProof[ForAll[{Typed[x, G], Typed[y, G]}, inv[mul[x, y]] == mul[inv[y], inv[x]]]]["UsedPremises"]
```

<!-- => {invLeft, mulAssociativity, oneLeft, mulOneRight} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Prove the notable theorems of a theory of [AxiomaticTheory]() from its axioms, which [TypeTheoryFormalize]() declares. The groups give the identity and the inverses on the right:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

The inverse of a product, which [AxiomaticTheory]() lists among the notable theorems of the groups as `"InverseOfComposite"`:

```wl
TypeTheoryFindProof[ForAll[{\[FormalA], \[FormalB]}, OverBar[\[FormalA] \[CircleTimes] \[FormalB]] == OverBar[\[FormalB]] \[CircleTimes] OverBar[\[FormalA]]]]
```

<!-- => <|"Statement" -> ∀ 𝕒∶Group ∀ 𝕓∶Group (𝕒 ⊗ 𝕓)‾ == 𝕓̄ ⊗ 𝕒̄, "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {"RightInverse", "Associativity", "RightIdentity"}, "UsedPremises" -> {"RightInverse", "Associativity", "RightIdentity"}, "ProofObject" -> ProofObject[...]|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

## Properties & Relations

The axioms a proved theorem rests on, which [TypeTheoryAxiomClosure]() gives, are the axioms of its premises: the group's right identity rests on the three laws and the constants they state:

```wl
SetTypeTheoryEnvironment[{
    TypeTheoryAxiom[G, TypeUniverse[1]],
    TypeTheoryAxiom[mul, TypeSpecifier[{G, G} -> G]],
    TypeTheoryAxiom[one, G],
    TypeTheoryAxiom[inv, TypeSpecifier[{G} -> G]],
    TypeTheoryAxiom[mulAssociativity, ForAll[{Typed[x, G], Typed[y, G], Typed[z, G]}, mul[mul[x, y], z] == mul[x, mul[y, z]]]],
    TypeTheoryAxiom[oneLeft, ForAll[{Typed[x, G]}, mul[one, x] == x]],
    TypeTheoryAxiom[invLeft, ForAll[{Typed[x, G]}, mul[inv[x], x] == one]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[mulOneRight, TypeTheoryFindProof[ForAll[{Typed[x, G]}, mul[x, one] == x]]["Proof"]]}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[mulOneRight]]
```

<!-- => <|G -> "Signature", mul -> "Signature", one -> "Signature", inv -> "Signature", mulAssociativity -> "Proposition", invLeft -> "Proposition", oneLeft -> "Proposition"|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

[FindEquationalProof]() gives a [ProofObject](). Pass it to [TypeTheoryProof]() to check the proof without repeating the search.

```wl
certificate = FindEquationalProof[f[g[x], y] == f[y, g[x]], ForAll[{u, v}, f[u, v] == f[v, u]]]
```

<!-- => ProofObject[...] -->

```wl
TypeTheoryProof[certificate]
```

<!-- => Proof complete -->

---

The tactic `"FindEquationalProof"` uses the hypotheses of the goal alone; `"FindProof"` selects premises from the environment too, and introduces the goal first.

## Possible Issues

Where THVMLink has no clausal prover in the kernel's process, the goal must be an equation once its variables and hypotheses are introduced:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a <= a + a a], "Integers"]
```

<!-- => Failure["EquationExpected", ...]: The goal a ∶ ℤ ⊢ a ≤ a + a a is not an equation. -->

---

On the equational route, a premise named must be an equation of the goal's type for all values of its variables; where the clausal prover runs, the first-order route takes the premises named next:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers]}, a + 0 == a], "Integers", "Premises" -> {"integerLessEqualTotality"}]
```

<!-- => Failure["PremiseExpected", ...] -->

---

A proof needs every premise it uses: named premises that leave one out give none:

```wl
TypeTheoryFindProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, (0 + a) + b == b + a], "Integers", "Premises" -> {"integerAdditionCommutativity"}]
```

<!-- => Failure["NoEquationalProof", ...]: ... FindEquationalProof finds no proof: The proposition could not be reduced to True. -->
