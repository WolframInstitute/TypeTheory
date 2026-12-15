---
Template: Symbol
Name: TypeTheoryProofReport
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryProofReport
Keywords: [proof search, report, retry, counterexample, witness, timing]
SeeAlso: [TypeTheoryDetermine, TypeTheoryFindProof, TypeTheoryAssumptions, TypeTheoryProof]
RelatedGuides: [Proofs]
RelatedTutorials: [DeterminingFermatsLittleTheorem]
---

## Usage

<code>[TypeTheoryProofReport]()[*statement*]</code> searches for evidence about *statement* in the default environment and returns an [Association]() that can be used to retry the search.

<code>[TypeTheoryProofReport]()[*statement*, *environment*]</code> searches in *environment*.

<code>[TypeTheoryProofReport]()[*report*, *options*]</code> retries the statement in *report*, with the given options overriding those of the previous search.

<code>[TypeTheoryProofReport]()[*report*, *revisedStatement*, *options*]</code> searches the revised [TypeTheoryTerm]() in the environment of *report*.

## Details & Options

- The report includes the typed `"Statement"`, `"Environment"`, `"Status"`, `"Search"` and `"SearchOptions"`, along with the evidence returned by the search.
- The default uses [TypeTheoryDetermine](), whose evidence can include a proof or refutation, a counterexample, witnesses, or checked models. With `"Search" -> "FindProof"`, the report includes the premises selected and used, and a failed search includes its [Failure]() under `"Failure"`.
- When [TypeTheoryDetermine]() applies a theorem directly, `"Details"` gives the name of the theorem in `"UsedPremises"`. With `"Search" -> "FindProof"`, the report has `"UsedPremises"` at the top level.
- With either search, `"Axioms"` gives [TypeTheoryAxiomClosure]() of the proof. An empty association means the proof uses no axioms. `"Constructive"` is [True]() if the closure contains none of the classical principles listed by [TypeTheoryDetermine](). Both entries are [None]() when there is no proof or its closure is unavailable.
- A retry starts a fresh search with the given budget. To add a condition on a bound variable, pass the full revised [TypeTheoryTerm](), such as the `"Statement"` from a candidate returned by [TypeTheoryAssumptions]().
- With `"DetailedTimings" -> True`, the report includes total elapsed time and timings for completed stages, including elaboration, solver calls, replay and final checking where applicable.
- With `"IncludeProverEvidence" -> True`, `"ProverEvidence"` lists the clausal searches in order. Each entry gives the solver's `"TimeConstraint"`, the exact TPTP input under `"Problem"` once generated, the raw `"Answer"` including any TSTP proof text, and `"Replay"`.
- `"Replay"` is `"Checked"` when the kernel accepted the reconstructed derivation, a [Failure]() when reconstruction failed, or [None]() when replay was skipped. An interrupted solver call or replay leaves `Missing["Incomplete"]` for that stage.
- The solver can answer `"Theorem"` even when replay fails. The search can still prove the goal independently from the cited premises. Read the report's `"Status"` for the overall result. Each retry collects its own evidence.

| Option | Default | Effect |
|---|---|---|
| <code>"Search"</code> | <code>"Determine"</code> | the search to use, `"Determine"` or `"FindProof"` |
| <code>"DetailedTimings"</code> | <code>False</code> | include elapsed seconds by stage |
| <code>"IncludeProverEvidence"</code> | <code>False</code> | retain the inputs, answers and replay outcomes of clausal searches |
| <code>[TimeConstraint]()</code> | <code>Automatic</code> | seconds for the Determine search or for the solver in FindProof, with the selected search's default used for <code>Automatic</code> |
| <code>[Method]()</code> | <code>Automatic</code> | the selected search's method |
| <code>[ProgressReporting]()</code> | <code>Automatic</code> | progress display for Determine |
| <code>"Premises"</code> | <code>Automatic</code> | premise selection for FindProof |
| <code>"MaxPremises"</code> | <code>16</code> | maximum automatically selected premises for FindProof |

## Basic Examples

Find a counterexample to the claim that every natural number is smaller than its double.

```wl
doublingReport = TypeTheoryProofReport[ForAll[{Typed[n, Naturals]}, n < 2 n]];
doublingReport["Counterexample"]
```

<!-- => <|"n" -> 0|> -->

Retry with the hypothesis that the number is positive. Give the new search up to 30 seconds.

```wl
positiveDoubling = TypeTheoryTerm[ForAll[{Typed[n, Naturals]}, 0 < n \[Implies] n < 2 n], doublingReport["Environment"]];
TypeTheoryProofReport[doublingReport, positiveDoubling, TimeConstraint -> 30]["Status"]
```

<!-- => "Proved" -->

---

Find checked integer coefficients of a Bézout identity.

```wl
bezoutReport = TypeTheoryProofReport[Exists[{Typed[x, Integers], Typed[y, Integers]}, 35 x + 64 y == 1], "Integers"];
35 bezoutReport["Witness"]["x"] + 64 bezoutReport["Witness"]["y"]
```

<!-- => 1 -->

## Scope

### Axioms Used by a Proof

Ask [TypeTheoryFindProof]() to prove reflexivity. The empty association shows that
the proof uses no axioms.

```wl
KeyTake[
	TypeTheoryProofReport[ForAll[{Typed[n, Naturals]}, n == n], "Search" -> "FindProof", Method -> "FindEquationalProof"],
	{"Status", "Axioms", "Constructive"}
]
```

<!-- => <|"Status" -> "Proved", "Axioms" -> <||>, "Constructive" -> True|> -->

### Integer Witnesses

The coefficients $30$, $42$ and $-70$ have greatest common divisor $2$. Scale the Bézout identity to reach $-14$ and check the returned witnesses in the original equation.

```wl
linearReport = TypeTheoryProofReport[
	Exists[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, 30 x + 42 y + 20 == 70 z + 6],
	"Integers"
];
With[{values = linearReport["Witness"]}, 30 values["x"] + 42 values["y"] + 20 == 70 values["z"] + 6]
```

<!-- => True -->

### Rational Witnesses

An integer cannot solve $2x=-1$. Search the rationals for a solution.

```wl
SetTypeTheoryEnvironment["Rationals"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
KeyTake[TypeTheoryProofReport[Exists[{Typed[x, Rationals]}, 2 x == -1]], {"Status", "Witness"}]
```

<!-- => <|"Status" -> "Proved", "Witness" -> <|"x" -> -1/2|>|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### A Witness from a Search

Find a negative integer divisible by 2 exactly once. Use the number theory environment and give the search 30 seconds.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
valuationReport = TypeTheoryProofReport[
    Exists[{Typed[n, Integers]}, n < 0 && IntegerExponent[n, 2] == 1],
    TimeConstraint -> 30
]
```

<!-- => <|"Status" -> "Proved", ..., "Proof" -> Proof complete, "Counterexample" -> None, "Witness" -> <|"n" -> -2|>, ...|> -->

The report reads the witness from the proof. With several variables, it gives one value for each. The search limits the total number of tuples it tries. Check the exponent of 2 in the reported integer with the Wolfram Language.

```wl
IntegerExponent[valuationReport["Witness"]["n"], 2]
```

<!-- => 1 -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Counterexamples to a Rewrite

The rule for `firstOfTwo` returns the first argument. Check the claim that it always returns the second. The two arguments range over quoted expressions.

```wl
firstOfTwo[x_, y_] := x;
SetTypeTheoryEnvironment[TypeTheoryFormalize[firstOfTwo, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The search can distinguish the results by testing each with [SameQ](). A difference proves that the two results cannot be equal.

```wl
TypeTheoryProofReport[ForAll[{Typed[x, Expressions], Typed[y, Expressions]},
    "DownValues[firstOfTwo]"[Construct[Unevaluated[firstOfTwo], x, y]] == "some"[y]]]
```

<!-- => <|"Status" -> "Refuted", ..., "Proof" -> Proof complete, "Counterexample" -> <|"x" -> 0, "y" -> 1|>, ..., "Axioms" -> <||>, ..., "Method" -> "InstanceSearch", ...|> -->

At $x=0$ and $y=1$ the result contains the expression $0$. The proof refutes the original universal statement. A claim that no rule matched can also fail when the result contains an expression.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

An integer always takes the default rule here. A list takes the first rule, so even the empty list refutes the claim that the rule always returns zero.

```wl
listOrDefault[v_List] := 7;
listOrDefault[_] := 0;
SetTypeTheoryEnvironment[TypeTheoryFormalize[listOrDefault, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

```wl
TypeTheoryProofReport[ForAll[{Typed[x, Expressions]},
    "DownValues[listOrDefault]"[Construct[Unevaluated[listOrDefault], x]] == "some"[Unevaluated[0]]],
    TimeConstraint -> 30]
```

<!-- => <|"Status" -> "Refuted", ..., "Proof" -> Proof complete, "Counterexample" -> <|"x" -> {}|>, ..., "Axioms" -> <||>, ..., "Method" -> "InstanceSearch", ...|> -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

### Conditional Simplification

Check that subtracting and then adding back a natural number preserves the original value when subtraction cannot truncate.

```wl
TypeTheoryProofReport[ForAll[{Typed[a, Naturals], Typed[b, Naturals]},
	b <= a \[Implies] Subtract[a, b] + b == a
]]["Status"]
```

<!-- => "Proved" -->
