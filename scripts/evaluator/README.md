# A checked pass of the v2 evaluator

What is the arity of `pick[Sequence[a,b]]` when its downvalues see it? That depends on the attributes of the head. This example connects one step of argument preparation to the existing translation of pattern rules.

From the TypeTheory repository root, with Wolfram/Kernel available for reading downvalues, run

```sh
wolframscript -f scripts/evaluator/check_v2.wls /path/to/kernel/library/SystemLibrary/Core/Evaluator.wl
```

The check requires the file from kernel commit `6cfe7982e04cee2c6569aac2dc000958a2e92cc3`. It verifies the complete file digest before reading the two helper definitions on lines 143 and 349–358. It runs those definitions in the host Wolfram kernel with two representative attribute masks. It never loads the entire evaluator.

## Run just the model

```wl
PacletDirectoryLoad[Directory[]]
Needs["WolframInstitute`TypeTheory`"]
env = Get["scripts/evaluator/SequenceSplicing.wl"];
First[NormalForm[TypeTheoryTerm[
    "spliceSequences"["false", "false",
        {1, Construct["sequenceHead", 2, 3], Construct["sequenceHead"], 4}], env]]]
```

The result is a list of four quoted integers in order. Change the first flag to `"true"` for `SequenceHold` or the second to `"true"` for `HoldAllComplete`. In either case both applications of `Sequence` survive, including the empty one. An expression whose head is the symbol `Sequence` is distinct from the type theory's variadic sequence of arguments.

## What is proved

The model reuses the prelude's `Expressions`, `Head`, `Arguments`, equality, list operations and ordered match combinators. `argumentChoice` models the two rules of the source's `Replace`. Its first alternative can succeed with an empty list. `MatchFirst` then selects that empty list and skips the singleton fallback. A map followed by concatenation models the implementation.

The kernel checks five theorems in the environment. `argumentChoiceCorrect` covers both guard values. Two preservation theorems cover the two hold flags independently. `spliceDirectSequence` describes a direct sequence of arbitrary length followed by any tail. `spliceSequencesCorrect` proves by induction that, for every input and suffix, appending the suffix to the output agrees with a separate list recursion starting from that suffix. The recursion copies the parts of a direct sequence without rescanning them.

The script also translates real downvalues with `TypeTheoryFormalize[pick, "Meaning" -> "Rules"]` and rechecks three proofs. For arbitrary expression arguments, `pick[x_] := x` and `pick[x_, y_] := y` give the following one-step results.

| Argument before the pass | Attributes | Result of lookup |
|---|---|---|
| `Sequence[a,b]` | Neither | `some[b]` |
| `Sequence[a,b]` | `SequenceHold` | `some[Sequence[a,b]]` |
| `Sequence[]` | Neither | `none` |

The model declarations and the three proofs have empty axiom closures. In particular, they do not assume the opaque `ExpressionEvaluate` operation.

## Relation to the source

The call at line 10285 takes the output of `evaluatorEvalArgs` and feeds this pass into `evaluatorSpliceArgs`. The inputs here are already at that boundary. The downvalue examples isolate the effect of this pass when intervening steps leave the arguments alone.

The translation of the helper is manual. A separate differential test compares 13 held inputs under four combinations of the two flags, covering nested and empty sequences, a symbol with the same spelling in another context, compound heads and a side effect. Agreement on those inputs is evidence for the translation. The universal proofs concern the formal model. Argument evaluation, subsequent `Splice` and `Flat` processing, rule scheduling, repeated evaluation and termination remain outside these proofs.
