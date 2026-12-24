# Argument preparation in the v2 evaluator

What is the arity of `pick[Sequence[a,b]]` when its downvalues see it? That depends on the attributes of the head. This example models the steps that prepare the arguments of a call, proves properties of them, and connects them to the existing translation of pattern rules.

| File | Passes of the source |
|---|---|
| `ExpressionEquality.wl` | the comparisons of argument lists with `=!=` |
| `SequenceSplicing.wl` | `evaluatorSpliceSequences` |
| `ArgumentEvaluation.wl` | `evaluatorEvalArgs`, which runs before it |
| `CallPreparation.wl` | `evaluatorSpliceArgs` and `evaluatorFlattenArgs`, which run after it, `evaluatorPrepareArgs`, which puts the three in order, `evaluatorStripUnevalArg` and `evaluatorRestoreUnevalArg` |
| `ListableThreading.wl` | `evaluatorListableThreadQ` and `evaluatorThreadListable`, which run on the prepared arguments |

From the TypeTheory repository root, with Wolfram/Kernel available for reading downvalues, run

```sh
wolframscript -f scripts/evaluator/check_v2.wls /path/to/kernel/library/SystemLibrary/Core/Evaluator.wl
```

For short jobs, append one group number to that command. Group `0` runs the rule proofs and the splice checks. Groups `1` through `4` each cover eight consecutive attribute masks, starting at zero. Group `5` compares the passes of `CallPreparation.wl` and all the passes together. Group `6` compares the threading of `ListableThreading.wl`. Each group loads the model and checks the axiom closures.

`check_source.wls` proves theorems about the source's own definitions, not about the model. It takes the same path.

```sh
wolframscript -f scripts/evaluator/check_source.wls /path/to/kernel/library/SystemLibrary/Core/Evaluator.wl
```

The check requires the file from kernel commit `9e874d074008db4c69098f9521714837080f0f1a`. It verifies the complete file digest and then reads the selected definitions by name. The host kernel interprets the pure bodies of the two typed bit helpers with the native unchecked wrapper removed. Five distinct bits stand for the stage-0 masks. The script runs the source's held-list helpers, argument evaluation and splicing definitions. It never loads the entire evaluator.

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
- `evaluatePairSplices` shows that with splicing enabled, two arguments under `Evaluate` give the two nested results, spliced.

The model reuses the prelude's `Expressions`, `Head`, `ExpressionArguments`, equality, list operations and ordered match combinators. `argumentChoice` models the two rules of the source's `Replace`. Its first alternative can succeed with an empty list. `MatchFirst` then selects that empty list and skips the singleton fallback. A map followed by concatenation models the implementation.

The kernel checks more theorems about splicing. `argumentChoiceCorrect` covers both guard values. Two preservation theorems cover the two hold flags independently. The source splices the parts of a `Sequence` again before it inserts them, and the model does the same by recursion on the expression. `sequencePartsCorrect` shows that this recursion is the splicing of the list of parts, and `spliceDirectSequence` states the source's equation for a direct sequence of any length followed by any tail. `spliceSequencesIdempotent` shows that one pass is enough: splicing the result again changes nothing, for every argument list and every setting of the two flags.

`ExpressionEquality.wl` proves that `SameQ[x, x]` is `"true"` for every expression `x`. The source asks whether a pass changed the arguments, and this is what makes the answer no where nothing changed.

The script also translates real downvalues with `TypeTheoryFormalize[pick, "Meaning" -> "Rules"]` and rechecks three proofs. For arbitrary atoms `a` and `b`, `pick[x_] := x` and `pick[x_, y_] := y` give the following one-step results.

| Argument before the pass | Attributes | Result of lookup |
|---|---|---|
| `Sequence[a,b]` | Neither | `some[b]` |
| `Sequence[a,b]` | `SequenceHold` | `some[Sequence[a,b]]` |
| `Sequence[]` | Neither | `none` |

The first row is false for arbitrary expressions: an `a` that is itself a `Sequence` is spliced too, and the call then has another number of arguments.

The model declarations and the three proofs have empty axiom closures. In particular, they do not assume the opaque `ExpressionEvaluate` operation.

### After sequence splicing

`CallPreparation.wl` adds the remaining passes and composes all of them, in the source's order, as `prepareCall`. Its result has three parts, as in the source: the arguments, whether the call is to be evaluated again, and whether holds keep arguments that moved. The pattern test of `Splice[list, pattern]` on the head is a parameter, an arbitrary pure function.

- `writtenUnevaluatedIsRestored` and `writtenUnevaluatedIsStripped` follow a written `Unevaluated` through its private marker. Where the call stays, the argument is exactly what was written. Where a rule reads it, `Unevaluated[e]` is `e`.
- `restoredHasNoMarker` shows that a restored argument never has the marker as its head. `unmarkedIsStripped` and `unmarkedIsRestored` show that other arguments pass unchanged.
- `spliceArgumentsCorrect` shows that the source's early return, where no argument is a `Splice`, changes no result. `spliceIntoList` and `spliceWherePatternMatches` describe one `Splice` with any number of elements.
- `nestedCallIsFlattened` shows that a nested call of the head gives way to its arguments, spliced and then flattened, at any depth. The model splices and flattens in one recursion. `flattenSequenceCorrect` shows that this is the source's splicing followed by its flattening.
- `flattenArgumentsIdempotent` shows that flattening twice is flattening once, for every argument list, with written `Unevaluated` arguments and nested sequences included. It assumes that the head is not the private marker. The proof is by induction on expressions and on their sequences of arguments, `InductiveRecursor[Expressions, 1]`.
- `holdAllCompleteKeepsCall` shows that under `HoldAllComplete` the arguments stay as they were written, of a `Flat` head too, and that nothing asks for another evaluation.
- `withoutHoldsOnePass` shows that without holds the call is never evaluated again because of its arguments.
- `preparedCallIsFlat` covers every setting of the attributes: if the call is not to be evaluated again, flattening its arguments changes nothing. It has the same assumption about the head.

### Threading over lists

`ListableThreading.wl` models one step of a `Listable` head on arguments that contain lists. The answer is the list of calls, or none, and `threadMismatchQ` tells whether there is none because the lengths differ. Whether an argument resists threading depends on the attributes of the heads inside it, so that test is a parameter, an arbitrary pure function.

- `threadedCallCount` and `threadedCallElement` describe the threaded call for any number of arguments: it has as many calls as the first list has elements, and the call at each position has the element there of every list. An argument that is no list is repeated in every call.
- `equalLengthsThread` and `unequalLengthsStay` show that this call is the answer exactly when all the lists have one length.
- `oneListIsMapped` shows that threading over a single list is `Map`.
- `keptFollowThreadedList` shows where `Plus` and `Times` put the arguments that resist: after the threaded list, in their order.
- `holdAllCompleteStopsThreading` and `withoutListableNoThreading` cover the attributes.

### About the source itself

`check_source.wls` reads the bodies of `evaluatorEvalBitSetQ` and `evaluatorEvalHeldPosQ` from the pinned file, translates them with `TypeTheoryFormalize` in the `"NumberTheory"` environment and proves three theorems about the results. No body is written by hand. The axiom closure of each is `"quotientSoundness"`, which the integers of that environment rest on.

- `sourceBitSet` shows that the test of a bit is `BitAnd[bits, mask] != 0`.
- `sourceFirstHeld` shows that the first argument is held exactly by the bits of `HoldAll`, `HoldAllComplete` and `HoldFirst`.
- `sourceLaterHeld` shows that a later argument is held exactly by the bits of `HoldAll`, `HoldAllComplete` and `HoldRest`.

The source works with machine integers and the theorems with integers. `BitAnd` and `BitOr` of machine integers are machine integers, so the two agree here.

## Relation to the source

In the pinned source `evaluatorPrepareArgs` splices sequences, then `Splice`, then flattens, and the evaluation loop calls it at line 12811. The downvalue examples isolate the effect of splicing when intervening steps leave the arguments alone.

The translation of the passes is manual. Apart from the three theorems of `check_source.wls`, the universal proofs concern the formal model and do not certify the source; the comparisons below test the two against each other. One compares 14 held inputs under four combinations of the two splice flags, including nested and empty sequences, a symbol with the same spelling in another context, a compound head and a side effect. For the check of evaluation followed by splicing, a wrapper around a quoted input represents the result of a nested evaluation. The test compares seven lists at both boundaries under all 32 combinations of the five flags, 448 comparisons. An explicit counter checks that the host never ran the quoted increments.

Group `5` makes 246 more comparisons, of the marker, of `Splice`, of `Flat`, including heads with the attributes `Flat`, `Orderless` and `OneIdentity`, and of all the passes together. The comparison replaces one function of the source, `evaluatorEvalHeldAtomQ`. Its `AtomQ[Unevaluated[e]]` relies on the evaluator that runs it. Wolfram 15.0.1 splices a `Splice` whose pattern matches `AtomQ` there, so the pass stops at `f[Splice[{a, b}, _], c]`. This comes from running the source on another evaluator: the v2 kernel itself (build 59b7b204a8) gives `False` for the test and `f[a, b, c]` for the call. The replacement tests the held expression without evaluating it.

Group `6` makes 192 comparisons, of the answer and of the test for unequal lengths on 24 argument lists with four settings of head and attributes. It also checks that every kind of answer occurs and that a call pairing the wrong elements is told apart.

The model follows the source where the source differs from Wolfram 15.0.1. A `Listable` head keeps `Unevaluated` on the elements of a threaded `Unevaluated[{a, b}]` there, while the source, the v2 kernel (build 59b7b204a8) and `threadStep` drop it. It also threads past the invalid array `SparseArray[a]` there, while the source, the v2 kernel and `threadStep` do not. For `ByteArray[a]` this pass gives no call either, but the v2 kernel threads the list at a later stage, outside this model, so its result agrees with Wolfram 15.0.1.

This establishes properties of argument preparation for a supplied pure function. It leaves out the implementation of recursive evaluation, effects and ordering of nested calls, depth limits, packed arrays in `Splice`, threading over associations, the sorting of `Orderless` arguments, rule scheduling, repeated evaluation and termination.
