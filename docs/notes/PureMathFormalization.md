# Reading PureMath definitions

The [number theory survey](SuperfunctionsInNumberTheory.md) exercises selected ways of writing a function.
[The export census](../../scripts/formalize_pure_math.wls) takes the public symbols of a PureMath checkout and
reads their actual DownValues. It works across fields and uses the same base environment for every symbol.

## Reproduce the census

Run in a fresh kernel from the TypeTheory checkout with Wolfram/KernelCompiler installed or
`KERNELCOMPILER_DIR` set to its paclet directory. Pass the PureMath directory containing `PacletInfo.wl`
and a new file for the results.

```sh
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath results.jsonl
```

The optional third argument is a JSON array of fully qualified names, for example
`` ["WolframInstitute`PureMath`CongruentQ", "WolframInstitute`PureMath`HarshadNumberQ"] ``.
Use the same names, package revisions, compiler and limits for a paired comparison. Each line records one
target, its number of DownValues, the outcome, any diagnostic and elapsed wall time. The runner checks the
selected paclet locations, builds `"NumberTheory"` and checks a local arithmetic definition as a positive
control. It never modifies the checkout or requires a specific revision or set of exports.

For each target `f`, the runner calls `TypeTheoryFormalize[f, base]` with the default meaning and arity.
It counts a definition only if the target itself is a `TypeTheoryDefinition` and the kernel accepts the
whole list of declarations over `base`. A successful reading of a helper alone earns no credit. The
`AuxiliaryAxioms` count includes every axiom in the list. Zero means no new axioms beyond those of the
base. `AxiomDetails` gives the names of those axioms and the diagnostic for each helper that did not
translate. A definition can still cover a restricted domain or just one arity. Agreement with the running
Wolfram Language function and proofs of mathematical properties require separate checks.

An `Axiom` row records an opaque implementation and why the body could not be read. A `Failure` means the
reader did not produce even that fallback. When a failure reports several possible argument counts,
`FixedArities` gives the counts that the `"Arity"` option can select. A count selects clauses, and
checking a definition at that count is a separate measurement. Names with no DownValues have their own
category. For those names the ledger counts OwnValues, SubValues and UpValues separately. A symbol can, for example, have property
accessors of the form `object[x][property]` without having a definition for `object[x]`. Each attempt
has 30 seconds and 2.5 GB. The runner records time and memory limits separately and exits unsuccessfully
on rejected definitions, missing targets or unrecognized results. It closes the file after every name.

### One step of evaluation

Append `--rules` to run a separate census with `"Meaning" -> "Rules"`. Use a different output file.

```sh
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath rewrites.jsonl --rules
```

In this mode `TypeTheoryFormalize` itself checks the declarations in the kernel. A `RuleDefinition` is the
named function `"DownValues[f]"` from an expression to an optional expression. If only property calls
such as `SphericalPolygon[points]["Vertices"]` have rules, the function is named `"SubValues[f]"`.
`RuleSource` identifies the table and `Rules` gives its length. With both tables present, the reading
uses `DownValues`. The function performs one rewrite by the first matching rule. The right side is quoted. A rule can check even when its right side uses a
function with no mathematical reading in the environment. The `EvaluatorTests` flag records whether the
term mentions `ExpressionEvaluate`, as it can for a condition or pattern test. Report these results
independently of mathematical definitions and of checked proofs.

### Comparing argument counts

For a symbol with several forms, choose the argument counts to read independently. For example, save
the following as `counts.json`.

```json
{
  "WolframInstitute`PureMath`DigitalRoot": [1, 2],
  "WolframInstitute`PureMath`HarshadNumberQ": [1, 2]
}
```

```sh
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath forms.jsonl counts.json --arities
```

The runner passes each count to `"Arity"` in a fresh reading of the same symbol. The ledger contains one
row per name and count. A fixed form can check even when the automatic reading cannot choose a type.
Keep the count of accepted forms separate from the count of public symbols. Use the same input file
on both sides of a comparison.

### Checking concrete calls

A reading can type-check and still disagree with the running function. The `--examples` mode takes a
JSON object whose keys are fully qualified public names and whose values are lists of argument tuples.
Each argument is an integer or a list of integers. For example, save the following as `examples.json`.

```json
{
  "WolframInstitute`PureMath`CongruentQ": [[-5, 1, 3], [2, 3, 2]],
  "WolframInstitute`PureMath`LahNumber": [[5, 2]],
  "WolframInstitute`PureMath`MotzkinNumber": [[4]]
}
```

```sh
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath proofs.jsonl examples.json --examples
```

Only this mode calls the selected functions. Choose examples suitable for direct evaluation. Each row
starts from the original base and asks for the arity of that call. A definition with an auxiliary axiom
is skipped. The script runs the function, then tries to prove the predicate or its negation, or equality
with the computed integer, rational or list of integers. A `Checked` row requires a closed proof accepted
as a new theorem by the kernel. A proof failure can also mean the argument is outside the formalized
domain, or that the selected tactic did not decide the goal. The process exits unsuccessfully if any
example is unchecked. Each row has 30 seconds and 2.5 GB including reading, evaluation and proof checking.

A proof in this ledger covers one concrete call. Establishing agreement on every input would require
a separate argument. An explicit arity can succeed where the automatic reading cannot, so
these rows do not change the export census.

### Sharing helpers in a statement

For a statement about several functions, extend one environment in sequence. Reading each from the
original base can declare the same helper twice. For example, `AbundantQ` and `DeficientQ` both call
`AliquotSum`. Run the following in a fresh kernel after loading the two local paclets.

```wl
base = TypeTheoryEnvironment["NumberTheory"];
extend::usage = "extend[environment, function] extends the environment when all the declarations are definitions."
extend[environment_TypeTheoryEnvironment, function_Symbol] := With[
	{declarations = TypeTheoryFormalize[function, environment]},
	If[MatchQ[declarations, {__TypeTheoryDefinition}],
		TypeTheoryEnvironment[environment, declarations],
		Failure["Reading", <|"Function" -> HoldComplete[function], "Declarations" -> declarations|>]
	]
]
extend[failure_Failure, _] := failure
numbers = Fold[extend, base, {AbundantQ, DeficientQ}];
```

Here the second reading can use `AliquotSum` from the first. The example deliberately stops on any
new axiom. Its diagnostic includes the original declarations and their annotations. On success a
single statement can use both functions.

```wl
result = TypeTheoryDetermine[
	ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]}, AbundantQ[n] || DeficientQ[n]],
	numbers, TimeConstraint -> 30
];
KeyTake[result, {"Status", "Counterexample"}]
```

A positive integer need not be abundant or deficient. The proper divisors of 6 sum to 6. Check a
reported refutation by extending `numbers` with `TypeTheoryTheorem["refutation", result["Proof"]]`.
The per-symbol census always starts afresh so that its result is independent of export order.

## Baseline on 2026-12-12

TypeTheory `812b02c1` (the development tree), PureMath `9087ba5cc` (0.23.0), Wolfram 15.0.1 for Linux x86-64,
KernelCompiler 0.1.8 and the compiled checker gave 876 constants in the base. The 4,189 runtime names matched
the public symbols declared in the sources. For the breakdown a symbol declared in two fields belongs to
the first source path in alphabetical order. This assigns `CupProduct`, `FreeProduct` and `MonodromyGroup`
to Algebra. Five names sit outside the field directories.

| Field | Public | Checked definitions | Of these, no added axioms | Opaque axioms | Failures | No DownValues |
|---|---:|---:|---:|---:|---:|---:|
| Algebra | 627 | 3 | 0 | 345 | 250 | 29 |
| Analysis | 487 | 9 | 0 | 262 | 207 | 9 |
| Applied mathematics | 279 | 3 | 3 | 145 | 125 | 6 |
| Differential equations | 100 | 2 | 0 | 69 | 28 | 1 |
| Discrete mathematics | 228 | 9 | 6 | 109 | 103 | 7 |
| Foundations | 564 | 4 | 0 | 336 | 188 | 36 |
| Geometry | 809 | 8 | 4 | 471 | 272 | 58 |
| Number theory | 554 | 30 | 26 | 336 | 154 | 34 |
| Probability and statistics | 260 | 3 | 0 | 164 | 80 | 13 |
| Topology | 276 | 3 | 0 | 140 | 131 | 2 |
| Shared | 5 | 0 | 0 | 0 | 3 | 2 |
| **All** | **4,189** | **74** | **39** | **2,377** | **1,541** | **197** |

No attempt hit either limit. The largest group of opaque axioms was pattern matching (1,689), including
478 cases that stopped on a nested length test. All 1,541 failures had tag `Unformalizable`. For 956 the
reader could not assign a single arity, and for 585 it found no compiler definition for the target even
though the symbol has DownValues. These are first diagnostics. Resolving a pattern can reveal another
obstacle in the body, so measure each change again on the same names.

## Comparison with the 0.92.0 kernel

The same 4,189 public names and limits were measured with 924 constants in the base. This run used
a development checkout before the version bump. Its kernel and tests are identical to the ones in
`v0.92.0` (`6fb913e7`). The earlier baseline's kernel and tests match `v0.91.0` (`b6d9feb0`).

| Scope | Public | Checked definitions | Of these, no added axioms | Opaque axioms | Failures | No DownValues |
|---|---:|---:|---:|---:|---:|---:|
| Number theory | 554 | 34 | 29 | 373 | 113 | 34 |
| All fields | 4,189 | 93 | 42 | 2,748 | 1,151 | 197 |

All 74 previous definitions still checked. Of the 19 additional definitions, three needed no new
axioms. The number of auxiliary axioms increased for one retained definition,
`CompositionAlgebraDerivations`, from two to three. A helper can become a definition whose own
dependencies include several opaque functions. This is why the comparison tracks auxiliary axioms
as well as the target's classification. Neither run hit a time or memory limit.
