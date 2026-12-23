# Argument preparation in the v2 evaluator

What is the arity of `pick[Sequence[a,b]]` when its downvalues see it? That depends on the attributes of the head. This example models the steps that prepare the arguments of a call, proves properties of them, and connects them to the existing translation of pattern rules.

| File | Passes of the source |
|---|---|
| `SequenceSplicing.wl` | `evaluatorSpliceSequences` |
| `ArgumentEvaluation.wl` | `evaluatorEvalArgs`, which runs before it |
| `CallPreparation.wl` | `evaluatorSpliceArgs` and `evaluatorFlattenArgs`, which run after it, `evaluatorStripUnevalArg` and `evaluatorRestoreUnevalArg` |
| `ListableThreading.wl` | `evaluatorListableThreadQ` and `evaluatorThreadListable`, which run on the prepared arguments |

From the TypeTheory repository root, with Wolfram/Kernel available for reading downvalues, run

```sh
wolframscript -f scripts/evaluator/check_v2.wls /path/to/kernel/library/SystemLibrary/Core/Evaluator.wl
```

For short jobs, append one group number to that command. Group `0` runs the rule proofs and the single-pass splice checks. Groups `1` through `4` each cover eight consecutive attribute masks, starting at zero. Group `5` compares the passes of `CallPreparation.wl` and all the passes together. Group `6` compares the threading of `ListableThreading.wl`. Each group loads the model and checks the axiom closures.

The check requires the file from kernel commit `6cfe7982e04cee2c6569aac2dc000958a2e92cc3`. It verifies the complete file digest before reading the selected definitions. The host kernel interprets the pure bodies of the two typed bit helpers with the native unchecked wrapper removed. Five distinct bits stand for the stage-0 masks. The script runs the source's held-list helpers, argument evaluation and splicing definitions. It never loads the entire evaluator.

## Run just the model

```wl
PacletDirectoryLoad[Directory[]]
Needs["WolframInstitute`TypeTheory`"]
env = Get["scripts/evaluator/ArgumentEvaluation.wl"];
First[NormalForm[TypeTheoryTerm[
    "prepareArguments"[Typed[x, Expressions] |-> x,
        "false", "true", "false", "false", "false",
        {Construct["evaluateHead", 1, 2]}], env]]]
```

The first parameter represents the evaluator used for nested calls. Here it returns its input. The next five arguments represent `HoldAllComplete`, `HoldAll`, `HoldFirst`, `HoldRest` and `SequenceHold` in that order. The result is a list of the two quoted integers. Despite `HoldAll`, a directly written `Evaluate[1,2]` becomes a sequence and the splicing pass inserts its two elements. With `SequenceHold` the result contains the sequence expression as a single argument. With `HoldAllComplete` it contains the original `Evaluate` expression.

To start at the splice step instead, use the same environment or load just `SequenceSplicing.wl`.

```wl
First[NormalForm[TypeTheoryTerm[
    "spliceSequences"["false", "false",
        {1, Construct["sequenceHead", 2, 3], Construct["sequenceHead"], 4}], env]]]
```

The result is a list of four quoted integers in order. Change the first flag to `"true"` for `SequenceHold` or the second to `"true"` for `HoldAllComplete`. In either case both applications of `Sequence` survive, including the empty one. An expression whose head is the symbol `Sequence` is distinct from the type theory's variadic sequence of arguments.

## What is proved

`ArgumentEvaluation.wl` separates the first position from the rest. The model tests for a direct `Evaluate` or `Unevaluated` before applying an ordinary hold. A complete hold bypasses the entire map. The five theorems about this phase quantify over an arbitrary pure nested evaluator.

- `completeHoldPreservesPreparation` covers both passes, every input list and every setting of the other flags.
- `evaluateOverridesOrdinaryHold` handles a single argument under either value of the positional hold.
- `writtenUnevaluatedIsMarked` preserves an arbitrary sequence of parts under the internal marker.
- `emptyEvaluateDisappears` shows how an empty application vanishes after splicing.
- `evaluatePairSplicesOnce` shows that under `HoldAll` with splicing enabled, two arguments give exactly the two nested results.

The model reuses the prelude's `Expressions`, `Head`, `ExpressionArguments`, equality, list operations and ordered match combinators. `argumentChoice` models the two rules of the source's `Replace`. Its first alternative can succeed with an empty list. `MatchFirst` then selects that empty list and skips the singleton fallback. A map followed by concatenation models the implementation.

The kernel checks five more theorems about splicing. `argumentChoiceCorrect` covers both guard values. Two preservation theorems cover the two hold flags independently. `spliceDirectSequence` describes a direct sequence of arbitrary length followed by any tail. `spliceSequencesCorrect` proves by induction that, for every input and suffix, appending the suffix to the output agrees with a separate list recursion starting from that suffix. The recursion copies the parts of a direct sequence without rescanning them.

The script also translates real downvalues with `TypeTheoryFormalize[pick, "Meaning" -> "Rules"]` and rechecks three proofs. For arbitrary expression arguments, `pick[x_] := x` and `pick[x_, y_] := y` give the following one-step results.

| Argument before the pass | Attributes | Result of lookup |
|---|---|---|
| `Sequence[a,b]` | Neither | `some[b]` |
| `Sequence[a,b]` | `SequenceHold` | `some[Sequence[a,b]]` |
| `Sequence[]` | Neither | `none` |

The model declarations and the three proofs have empty axiom closures. In particular, they do not assume the opaque `ExpressionEvaluate` operation.

### After sequence splicing

`CallPreparation.wl` adds the remaining passes and composes all of them, in the source's order, as `prepareCall`. The pattern test of `Splice[list, pattern]` on the head is a parameter, an arbitrary pure function.

- `writtenUnevaluatedIsRestored` and `writtenUnevaluatedIsStripped` follow a written `Unevaluated` through its private marker. Where the call stays, the argument is exactly what was written. Where a rule reads it, `Unevaluated[e]` is `e`.
- `restoredHasNoMarker` shows that a restored argument never has the marker as its head. `unmarkedIsStripped` and `unmarkedIsRestored` show that other arguments pass unchanged.
- `spliceArgumentsCorrect` shows that the source's early return, where no argument is a `Splice`, changes no result. `spliceIntoList` and `spliceWherePatternMatches` describe one `Splice` with any number of elements.
- `nestedCallIsFlattened` shows that a nested call of the head gives way to its flattened arguments, at any depth.
- `flattenArgumentsIdempotent` shows that flattening twice is flattening once, for every argument list, with written `Unevaluated` arguments included. `preparedCallIsFlat` applies it to the result of all the passes. Both assume that the head is not the private marker. The proof is by induction on expressions and on their sequences of arguments, `InductiveRecursor[Expressions, 1]`.

### Threading over lists

`ListableThreading.wl` models one step of a `Listable` head on arguments that contain lists. The answer is the list of calls, or none, and `threadMismatchQ` tells whether there is none because the lengths differ. Whether an argument resists threading depends on the attributes of the heads inside it, so that test is a parameter, an arbitrary pure function.

- `threadedCallCount` and `threadedCallElement` describe the threaded call for any number of arguments: it has as many calls as the first list has elements, and the call at each position has the element there of every list. An argument that is no list is repeated in every call.
- `equalLengthsThread` and `unequalLengthsStay` show that this call is the answer exactly when all the lists have one length.
- `oneListIsMapped` shows that threading over a single list is `Map`.
- `keptFollowThreadedList` shows where `Plus` and `Times` put the arguments that resist: after the threaded list, in their order.
- `holdAllCompleteStopsThreading` and `withoutListableNoThreading` cover the attributes.

## Relation to the source

In the pinned source the call at line 10285 nests `evaluatorEvalArgs` inside `evaluatorSpliceSequences` before `evaluatorSpliceArgs`. The downvalue examples isolate the effect of splicing when intervening steps leave the arguments alone.

The translation is manual. The universal proofs concern the formal model. A separate differential test compares 13 held inputs under four combinations of the two splice flags, including nested and empty sequences, a symbol with the same spelling in another context, a compound head and a side effect. For the two-pass check, a wrapper around a quoted input represents the result of a nested evaluation. The test compares seven lists at both boundaries under all 32 combinations of the five flags. An explicit counter checks that the host never ran the quoted increments.

Group `5` makes 132 more comparisons: 18 of the marker, 40 of `Splice`, 50 of `Flat`, including heads with the attributes `Flat`, `Orderless` and `OneIdentity`, and 24 of all the passes together. The comparison replaces one function of the source, `evaluatorEvalHeldAtomQ`. Its `AtomQ[Unevaluated[e]]` relies on the evaluator that runs it. Wolfram 15.0.1 splices a `Splice` whose pattern matches `AtomQ` there, so the pass stops at `f[Splice[{a, b}, _], c]`. This comes from running the source on another evaluator: the v2 kernel itself (build 59b7b204a8) gives `False` for the test and `f[a, b, c]` for the call. The replacement tests the held expression without evaluating it.

Group `6` makes 192 comparisons, of the answer and of the test for unequal lengths on 24 argument lists with four settings of head and attributes. It also checks that every kind of answer occurs and that a call pairing the wrong elements is told apart.

The model follows the source where the source differs from Wolfram 15.0.1. There, a head with both `Flat` and `HoldAllComplete` is not flattened, while the source, the v2 kernel (build 59b7b204a8) and `prepareCall` flatten it. A `Listable` head keeps `Unevaluated` on the elements of a threaded `Unevaluated[{a, b}]` there, while the source, the v2 kernel and `threadStep` drop it. It also threads past the invalid array `SparseArray[a]` there, while the source, the v2 kernel and `threadStep` do not. For `ByteArray[a]` this pass gives no call either, but the v2 kernel threads the list at a later stage, outside this model, so its result agrees with Wolfram 15.0.1.

This establishes properties of argument preparation for a supplied pure function. It leaves out the implementation of recursive evaluation, effects and ordering of nested calls, depth limits, packed arrays in `Splice`, threading over associations, the sorting of `Orderless` arguments, rule scheduling, repeated evaluation and termination.
