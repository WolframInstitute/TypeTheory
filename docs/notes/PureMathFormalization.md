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
base. A definition can still cover a restricted domain or just one arity. Agreement with the running
Wolfram Language function and proofs of mathematical properties require separate checks.

An `Axiom` row records an opaque implementation and why the body could not be read. A `Failure` means the
reader did not produce even that fallback. Names with no DownValues have their own category. Each attempt
has 30 seconds and 2.5 GB. The runner records time and memory limits separately and exits unsuccessfully
on rejected definitions, missing targets or unrecognized results. It closes the file after every name.

### One step of evaluation

Append `--rules` to run a separate census with `"Meaning" -> "Rules"`. Use a different output file.

```sh
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath rewrites.jsonl --rules
```

In this mode `TypeTheoryFormalize` itself checks the declarations in the kernel. A `RuleDefinition` is the
named function `"DownValues[f]"` from an expression to an optional expression. It implements one rewrite
by the first matching rule. The right side is quoted. A rule can check even when its right side uses a
function with no mathematical reading in the environment. The `EvaluatorTests` flag records whether the
term mentions `ExpressionEvaluate`, as it can for a condition or pattern test. Report these results
independently of mathematical definitions and of checked proofs.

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
