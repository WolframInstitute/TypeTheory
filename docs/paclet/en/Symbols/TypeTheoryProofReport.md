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
- A retry starts a fresh search with the given budget. To add a condition on a bound variable, pass the full revised [TypeTheoryTerm](), such as the `"Statement"` from a candidate returned by [TypeTheoryAssumptions]().
- With `"DetailedTimings" -> True`, the report includes total elapsed time and timings for completed stages, including elaboration, solver calls, replay and final checking where applicable.

| Option | Default | Effect |
|---|---|---|
| <code>"Search"</code> | <code>"Determine"</code> | the search to use, `"Determine"` or `"FindProof"` |
| <code>"DetailedTimings"</code> | <code>False</code> | include elapsed seconds by stage |
| <code>[TimeConstraint]()</code> | <code>Automatic</code> | seconds for the Determine search or for the solver in FindProof, with the selected search's default used for <code>Automatic</code> |
| <code>[Method]()</code> | <code>Automatic</code> | the selected search's method |
| <code>[ProgressReporting]()</code> | <code>Automatic</code> | progress display for Determine |
| <code>"Premises"</code> | <code>Automatic</code> | premise selection for FindProof |
| <code>"MaxPremises"</code> | <code>16</code> | maximum automatically selected premises for FindProof |

## Basic Examples

Find a counterexample to the claim that every natural number is smaller than its double.

```wl
report = TypeTheoryProofReport[ForAll[{Typed[n, NonNegativeIntegers]}, n < 2 n]];
report["Counterexample"]
```

<!-- => <|"n" -> 0|> -->

Retry with the hypothesis that the number is positive.

```wl
revised = TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[0 < n, n < 2 n]], report["Environment"]];
TypeTheoryProofReport[report, revised, TimeConstraint -> 30]["Status"]
```

<!-- => "Proved" -->

---

Find checked integer coefficients of a Bézout identity.

```wl
report = TypeTheoryProofReport[Exists[{Typed[x, Integers], Typed[y, Integers]}, 35 x + 64 y == 1], "Integers"];
35 report["Witness"]["x"] + 64 report["Witness"]["y"]
```

<!-- => 1 -->

## Scope

### Conditional Simplification

Check that subtracting and then adding back a natural number preserves the original value when subtraction cannot truncate.

```wl
TypeTheoryProofReport[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]},
	Implies[b <= a, Subtract[a, b] + b == a]
]]["Status"]
```

<!-- => "Proved" -->
