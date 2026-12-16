# Reading PureMath definitions

The [number theory survey](SuperfunctionsInNumberTheory.md) exercises selected ways of writing a function.
[The export census](../../scripts/formalize_pure_math.wls) takes the public symbols of a PureMath checkout and
reads their actual DownValues. It works across fields and uses the same base environment for every symbol.

## Reproduce the census

Run in a fresh kernel from the TypeTheory checkout with Wolfram/Kernel installed, or Wolfram/KernelCompiler as the
paclet was named before, or `KERNELCOMPILER_DIR` set to the paclet's directory. The runs recorded below used
Wolfram/KernelCompiler. Pass the PureMath directory containing `PacletInfo.wl`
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

In this mode `TypeTheoryFormalize` itself checks the declarations in the kernel. A `RuleDefinition`
maps an expression to an optional expression. For a symbol `f`, the first nonempty table in the
following order determines the name and input of this function.

| Name | Example input |
| --- | --- |
| `"DownValues[f]"` | `f[x]` |
| `"SubValues[f]"` | `f[x]["Vertices"]` |
| `"OwnValues[f]"` | `f` |
| `"UpValues[f]"` | `g[f, x]` |

`RuleSource` identifies the table and `Rules` gives its length. The function performs one rewrite
by the first matching rule. The right side stays quoted, even when it uses a function with no
mathematical reading in the environment. The `EvaluatorTests` flag records whether the term mentions
`ExpressionEvaluate`, as it can for a condition or pattern test. Some upvalues control formatting
only. Report the rule readings independently of mathematical definitions and checked proofs.

A guard such as `0 < n <= Length[items]` on `n_Integer, items_List` can be decided on the quoted inputs.
This also works for Boolean combinations of individual comparisons. A negated chain of inequalities
keeps the evaluator test. If a conjunct requires evaluation, the
reader keeps the original condition together so that the evaluator can short-circuit it in order.

A predicate such as the test on the argument of `BijectiveQ` recognizes a pattern, here a mapping
with two lists. A table of `True` answers with a final `False` can therefore give a match with no
evaluator test. The step still returns a quoted expression. For `BijectiveQ` the result is a conjunction
of two further predicates, so the step proves what the rule returns without deciding bijectivity.

A guard such as `n_Integer?Positive` checks the sign of the quoted integer directly, as do
`NonNegative`, `Negative` and `NonPositive`. The same tests apply to every member of an integer
sequence. A general `x_?Positive` can evaluate its argument and still needs an evaluator test.
In the `"NumberTheory"` environment, `PrimeQ`, `PrimePowerQ`, `EvenQ` and `OddQ` on an integer blank
use the corresponding decisions on natural numbers. The absolute value of a negative integer atom
is one more than its stored index. In the prelude these tests still use the evaluator.
A rule with both kinds of test still has `EvaluatorTests` set to true.

### Checking one-step results

Use `--rule-examples` with a trusted Wolfram Language list of inputs and expected results.
Each row gives a label, the symbol whose rules to use, and an arrow from the input to a singleton
list containing the result. An empty list after the arrow requests a check that no rule matched.
Thus `-> {{}}` expects the value `{}`, while `-> {}` expects no match.

```wl
{
	{"domain", {MapDomain}, MapDomain[Mapping[f, source, target]] -> {source}},
	{"wrongHead", {MapDomain}, MapCodomain[Mapping[f, source, target]] -> {}}
}
```

[The sample file](../../scripts/pure_math_rewrites.wl) also tests property calls, including a
derivative whose result still contains `D`. The inputs and the expected expressions stay held.

```bash
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath matches.jsonl scripts/pure_math_rewrites.wl --rule-examples
```

For the first example, the runner proves that the matching function returns
`"some"[Unevaluated[source]]`. For the second, it proves that the same function returns
`Typed["none", Option[Expressions]]`. It admits the exact equality as a theorem in each case.
A reading that needs an auxiliary axiom or a call to `ExpressionEvaluate` stops before the
comparison. A checked row establishes one rewrite. It makes no claim about evaluating the result.

If computation fails to match the proposed result, the runner looks for a proof that the result
is wrong. It records `RewriteMismatch` only after a theorem of the negation checks. When neither
direction closes, the original failure remains visible.

The sample also exercises the other two tables. The value of `Continuum` rewrites to `Beth[1]`.
The rule attached to `EmptySet` rewrites `Union[set, EmptySet]` to `Union[set]`. The latter
call stays quoted even if the evaluator could simplify it further.

### A rule on arbitrary expressions

The rule for `MapDomain` selects the source of a mapping. To check this for all mappings,
give each of the three arguments the type `Expressions`. The two heads stay quoted.
`Construct` builds the inner mapping and the outer call without running either function.

With both packages loaded, inspect the rule before extending the environment.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
mapRules = TypeTheoryFormalize[MapDomain, "Meaning" -> "Rules"]
FreeQ[mapRules, ExpressionEvaluate | _TypeTheoryAxiom]
```

For this rule the check gives `True`. Ask for a proof about the three arbitrary arguments.

```wl
SetTypeTheoryEnvironment[mapRules]
TypeTheoryProofReport[
    ForAll[{Typed[map, Expressions], Typed[source, Expressions], Typed[target, Expressions]},
        "DownValues[MapDomain]"[
            Construct[Unevaluated[MapDomain], Construct[Unevaluated[Mapping], map, source, target]]
        ] == "some"[source]
    ],
    TimeConstraint -> 12, ProgressReporting -> False
]
SetTypeTheoryEnvironment["Prelude"]
```

The report gives `"Proved"` with an empty axiom closure. The kernel accepts the proof for this
statement and rejects the same proof with `"some"[target]` on the right. Omitting the target
argument altogether gives a different theorem. In that case the rule returns
`Typed["none", Option[Expressions]]` for every map and source.

The same check fits on one row of the input to `--rule-examples`. Quantify the arrow
itself and give each variable the type `Expressions`.

```wl
{
	{"allMapDomains", {MapDomain},
		ForAll[{Typed[map, Expressions], Typed[source, Expressions], Typed[target, Expressions]},
			MapDomain[Mapping[map, source, target]] -> {source}]},
	{"missingMapTarget", {MapDomain},
		ForAll[{Typed[map, Expressions], Typed[source, Expressions]},
			MapDomain[Mapping[map, source]] -> {}]}
}
```

The runner quotes the fixed parts of both sides, leaving only the bound variables free.
It calls `TypeTheoryProofReport` with 12 seconds for the search, then checks the exact
theorem in the environment containing the rule. A checked refutation counts as
`RewriteMismatch`. An unfinished search gives `Open`. If any clause in the table
uses `ExpressionEvaluate`, the runner records `EvaluatorTests` and skips the claim.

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

Like `--statements`, this mode calls the selected functions. Choose examples suitable for direct evaluation. Each row
starts from the original base and asks for the arity of that call. A definition with an auxiliary axiom
is skipped. The script runs the function, then tries to prove the predicate or its negation, or equality
with the computed integer or rational number. It also checks lists of those numbers and lists of
such lists, including tables with rows of different lengths. For lists the runner first tries
reflexivity. If two equal entries compute to different representatives of an integer or rational
number, the decision for list equality can still prove the original equation.

A `Checked` row requires a closed proof accepted as a new theorem by the kernel. A proof failure
can also mean the argument is outside the formalized domain, or that the selected tactic did not
decide the goal. The process exits unsuccessfully if any example is unchecked. Each row has 30
seconds and 2.5 GB including reading, evaluation and proof checking.

A proof in this ledger covers one concrete call. Establishing agreement on every input would require
a separate argument. An explicit arity can succeed where the automatic reading cannot, so
these rows do not change the export census.

### Checking statements

Use `--statements` to test claims about several definitions together. Supply a trusted Wolfram
Language file containing one list. Each entry gives a distinct label, the functions to read in order
and the exact proposition to check. For example, save the following as `queries.wl`.

```wl
{
	{"perfect", {AbundantQ, DeficientQ}, ! AbundantQ[6] && ! DeficientQ[6]},
	{"weight", {HammingWeight}, ForAll[{Typed[word, {Integers}]}, HammingWeight[word] == Length[word]]},
	{"sum", {Typed[SummatoryDivisor, Naturals -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals]},
		SummatoryDivisor[0, 6] == 14}
}
```

```bash
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath claims.jsonl queries.wl --statements
```

The runner reads the input under `HoldComplete`, so the last proposition still mentions
`SummatoryDivisor` when the proof search begins. That reading restricts the exponent to the natural
numbers. Enter function names as they resolve after both packages load, with an explicit context if
necessary. The runner checks them against the public names of the supplied package. Choose functions
suitable for direct evaluation, since the search can evaluate instances.

When all direct calls to a requested function have the same number of arguments, the runner first
tries that `"Arity"`. For example, `AkaikeInformationCriterion[-5, 2]` asks for the two-argument
definition. A successful selection appears in `SelectedArities` under the full name of the function.
A bare name or conflicting call lengths leave the choice to `Automatic`. The same fallback applies
if the selected reading cannot give definitions alone. This matters for variable-length patterns.

Each row starts with a fresh `NumberTheory` environment. A reading that adds an axiom stops the row
before proof search. Shared definitions such as `AliquotSum` are added once. A request for a specific
type must come before any reading that declares the same name as a helper.

Compare `Status` with `Kind`. The first records the result of `TypeTheoryProofReport`. The runner then
asks the kernel to accept a theorem of the supplied proposition for `Proved` or its negation for
`Refuted`. Only a successful check gives `Kind` equal to `"Checked"`. In the weight example
the word `{0}` has weight 0 and length 1, so a checked refutation is the expected result.
The `ProofAxioms` field comes from the checked proof's axiom closure. An empty list means no axioms, while a JSON null means no closure was available. For example, an integer comparison can use quotient soundness even when the functions in the statement introduced no axioms.
The ledger keeps the requested functions, their types if supplied, the held proposition,
the method and any reported witness or counterexample. The proof search has 30 seconds.
The entire row has 75 seconds and 2.5 GB. The process exits unsuccessfully if any row is unchecked.

A ready-to-run set of questions is in [pure_math_statements.wl](../../scripts/pure_math_statements.wl).
Its comments and blank lines are part of the input file. The runner parses the file as one held
expression. Run it from the TypeTheory repository root with a fresh output file.

```bash
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath statements.jsonl scripts/pure_math_statements.wl --statements
```

Look for `"Kind": "Checked"` in every row. Each question in this file specifies a fourth field,
`"Proved"` or `"Refuted"`. The search sees only the proposition. The runner compares the requested
direction with the result once the kernel has accepted the proof. A mismatch gives `ContraryProof`
and a nonzero exit code. The row retains the actual `Status` and any counterexample. With only three
fields a checked proof in either direction counts as `Checked`.

For two boundary cases the requests give an explicit domain. The integer predicate `PerfectSquareQ`
returns `False` on $9/4$ because its integer pattern misses that fraction. The same call appears in
both directions to exercise the expected status. Likewise `AlmostPrimeQ[1, 2]` reaches the final
`False` clause. The automatic readings restrict the arguments, so record these as explicit-domain
checks separately from the statements collected without type requests.

In `refuteDichotomy`,
for instance, the two predicates share a sum of proper divisors. At 6 the sum equals the number
itself, so 6 is neither abundant nor deficient.

In `refuteDistinctSummands`, the set $\{1,2\}$ contains $1+1$. The sumset examples
check repeated summands, sorted output and duplicates. In `refuteSmallIrregular`,
the only even index from $2$ through $5-3$ is $2$, and the numerator of $B_2$ is $1$.
The table examples compare stored entries. A proof about a stored value checks the
lookup in that table. It supplies no independent derivation of the stored value.

The vector examples restrict the two distribution predicates to nonempty lists of integers.
A probability vector has total 1 and no negative entry. A quasidistribution need only have
total 1. The vector `{-1, 2}` shows why the converse fails. The statement about the sum of
absolute values has the same counterexample. Both claims quantify over the specified domain.

In `signWitness`, the integer −2 has prime absolute value and is a square modulo 3.
The sequence examples compare entire lists, including rational entries and the nested rows of
the Bell triangle. Their proofs use the decision of list equality at the relevant element type.

### Checking statements from a test suite

[The collector](../../scripts/collect_pure_math_statements.wls) takes examples from a trusted checkout.
Here the last argument selects one file. Omit it to collect examples from the whole `Tests` tree.
Use new files for both outputs.

```bash
wolframscript -f scripts/collect_pure_math_statements.wls /path/to/PureMath/PureMath claims.wl Tests/NumberTheory/ElementaryNumberTheory.wlt
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath claims.jsonl claims.wl --statements
```

The collector loads the paclet and reads each test under hold. It skips setup code, custom
comparisons and tests with additional options. A direct call with an expected value gives an
equation. For a predicate with an expected value of `False`, the claim is its negation. Each of
these statements requests `"Proved"`.

The collector also pairs lists of calls or a map over literal inputs with the expected list.
For `Select[Range[n], predicate]` it assumes a Boolean predicate and records whether each number
appears in the expected result, for $1 \le n \le 30$. This checks the predicate on each input.
A program that leaves a predicate unevaluated can omit an element even though its negation has
no proof.

Arguments can be integers, fractions or flat lists of them. A retained call has at most twelve
integer parts of absolute value at most fifty, counting both parts of each fraction. Larger inputs
can leave a group only partly represented. The identifier preserves the source path, test identifier
and original position within a group. Count the resulting claims separately from whole source
tests. The runner reads the current definitions, so use the same checkout in both commands.

The `--ranges` switch selects a separate set of tests. It collects calls such as
`Primorial /@ Range[0, 13]` and `Table[NarayanaNumber[4, k], {k, 1, 4}]` with a literal
list of expected results. Each range contains at most thirty terms. Its bounds and any
step must be integer literals. The collector substitutes an index only where it fills
a whole argument, so an input like `k + 1` is excluded. It keeps the original position
in the expected list even when the size limit excludes other calls.

```bash
wolframscript -f scripts/collect_pure_math_statements.wls /path/to/PureMath/PureMath ranges.wl --ranges
wolframscript -f scripts/formalize_pure_math.wls /path/to/PureMath/PureMath ranges.jsonl ranges.wl --statements
```

### A proof about all positive inputs

[The smoothness example](../../scripts/prove_pure_math_smoothness.wls) takes the two definitions from the
supplied PureMath package. It proves that `PowerSmoothNumberQ[n, b]` implies `SmoothNumberQ[n, b]` for
all positive integers $n$ and $b$.

```bash
wolframscript -f scripts/prove_pure_math_smoothness.wls /path/to/PureMath/PureMath
```

For each prime $p$ dividing $n$, the largest power of $p$ dividing $n$ has exponent at least one.
Consequently a bound on that power also bounds $p$. At $n = 1$ there are no prime divisors, and the
proof handles the special branches in the two definitions. The first input of `PowerSmoothNumberQ`
carries a proof of positivity. The call of `SmoothNumberQ` uses its natural number value, written
`n["element"]`.

The script gives the kernel eleven intermediate proof terms and a general theorem. It prints
the axioms on which the theorem depends. Before supplying a proof for the bound 2, the script asks
`TypeTheoryDetermine` to specialize the general theorem. The report must name that theorem in
`"Details"` under `"UsedPremises"`. The script checks the statement at 2 again with an explicit
proof and proves the converse false.
In fact 4 is smooth at 2, but the power of 2 dividing 4 is 4. A final check requires rejection of the
forward proof for the reverse implication. Count this as a supplied proof separately from the results
of `--statements`, which uses automatic search.

### Probability vectors and total variation

[The probability example](../../scripts/prove_pure_math_mass.wls) reads `ProbabilityVectorQ`
and `TotalVariationNorm` on nonempty lists of rationals. A probability vector has no
negative coordinates and has sum one. Taking absolute values preserves each coordinate,
so the total variation norm is one.

```bash
wolframscript -f scripts/prove_pure_math_mass.wls /path/to/PureMath/PureMath
```

The script supplies a proof by list induction. Its three reductions also take empty
lists, since the tail of a singleton is empty. The proof first shows that a nonnegative
minimum makes both the head and the minimum of the tail nonnegative. It then replaces
the absolute value of the head and applies the induction hypothesis to the tail.
The kernel checks the result on the two original functions.

The script calls `TypeTheoryProofReport` on the converse. A one-coordinate vector
such as `{-1}` has total variation norm one and fails the probability test. The script
checks the proof of the negation separately and verifies that the forward proof cannot
prove the converse. The output shows the proof dependencies in each direction.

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

## Comparison with the 0.92.0 and 0.92.1 kernels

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

A third run used the kernel of `v0.92.1` (`05a520e4`). The classifications, diagnostics and
auxiliary axiom counts matched 0.92.0 for all 4,189 names. No export reached a time or memory limit.

The statement checks show a difference. Both kernels decided `HarshadNumberQ[12, 10]` and
`AlmostPrimeQ[6, 2]`. In 0.92.0, admitting the proof as a theorem with the original statement
gave a type mismatch. In 0.92.1, the theorem statement converts the literal arguments as the proof
does. Both theorems checked and neither used an axiom.

## A control with 932 constants in NumberTheory

The development kernel at `fdbe58cd` includes decisions for list equality and conditional
propositions. For all 4,189 names on PureMath `9087ba5cc` the classifications and auxiliary
axiom counts matched 0.92.1. No export reached the time or memory limit.

On that PureMath checkout, the test collector gives 783 claims about 313 symbols. They come from 479
source tests in 101 files. Of these tests, 453 have all their cases represented and 26 have
only some. A checked claim requires a reading of the requested symbols without new axioms,
a proof in the expected direction and a fresh theorem declaration with the original statement.

The same kernel checked 107 claims across 31 symbols. For 26 of the fully represented tests,
every claim checked. In 493 cases a declaration needed an axiom and in 179 cases the reading
failed. Four statements had argument types outside the domains read. The kernel admitted no proof
in the opposite direction.

The 107 proofs split into 65 by decision and 42 by the proof portfolio. Of those proofs,
56 had no axioms and 51 used just the soundness of quotients. The proof's axiom closure and
the number of new axioms in a reading answer different questions. A proof about rational
numbers can use the rule for quotients even when every function it mentions has a definition.

The control used Wolfram Language 15.0.1, KernelCompiler 0.1.8 and the compiled kernel checker.
It allowed 30 seconds for proof search and 75 seconds for the whole reading and check of each
statement. It used the statement runner at `3af66427`, with the direction checked from each
admission. The current collector writes the expected direction into the input file.
