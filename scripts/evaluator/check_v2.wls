(* ::Package:: *)

(* From the repository root, run wolframscript -f scripts/evaluator/check_v2.wls path/to/Evaluator.wl.
   A differential test of argument preparation from the pinned evaluator, evaluated by the host kernel.
   This does not load the evaluator, start its loop or evaluate any of the quoted examples. *)

If[! MemberQ[{2, 3}, Length[$ScriptCommandLine]], Print["Expected the evaluator path and optionally a group from 0 to 4"]; Exit[2]]
source = First[Rest[$ScriptCommandLine]]
group = If[Length[$ScriptCommandLine] === 2, "All", Last[$ScriptCommandLine]]
If[! MemberQ[{"All", "0", "1", "2", "3", "4"}, group], Print["Invalid group"]; Exit[2]]
If[! FileExistsQ[source] || FileHash[source, "SHA256", "HexString"] =!= "8d9664a7da73ddb7391b6ba4e249374ec6c06d872021510536a72a7d5ff238a3",
	Print["Expected Evaluator.wl from 6cfe7982e04cee2c6569aac2dc000958a2e92cc3"]; Exit[2]]

PacletDirectoryLoad[Directory[]]
If[DirectoryQ["KernelCompiler"], PacletDirectoryLoad[FileNameJoin[{Directory[], "KernelCompiler"}]]]
Needs["WolframInstitute`TypeTheory`"]

check::usage = "check[label, result] stops the check unless result is True."
check[label_, result_] := If[! TrueQ[result], Print["FAIL ", label, " ", Short[result, 4]]; Exit[1]]

environment = Get[FileNameJoin[{DirectoryName[$InputFileName], "ArgumentEvaluation.wl"}]]
If[Head[environment] =!= TypeTheoryEnvironment, Print["Failed to load model ", InputForm[Short[environment, 10]]]; Exit[1]]
names = Complement[Keys[environment], Keys[TypeTheoryEnvironment["Prelude"]]]
check["theorems", ContainsAll[names, {"argumentChoiceCorrect", "sequenceHoldPreservesArguments", "holdAllCompletePreservesArguments",
	"spliceDirectSequence", "spliceSequencesCorrect", "completeHoldPreservesPreparation", "evaluateOverridesOrdinaryHold",
	"writtenUnevaluatedIsMarked", "emptyEvaluateDisappears", "evaluatePairSplicesOnce"}]]
Do[check[name, TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, environment}] === <||>], {name, names}]
Print[Length[names], " model declarations with empty axiom closures"]

If[MemberQ[{"All", "0"}, group],
	(* Read a real pair of downvalues. Prove what their translation does for arbitrary a and b. *)
	proofs = Block[{pick},
		pick[x_] := x;
		pick[x_, y_] := y;
		With[{rules = TypeTheoryEnvironment[environment, TypeTheoryFormalize[pick, "Meaning" -> "Rules"]]},
			check["translated downvalues", Head[rules] === TypeTheoryEnvironment];
			{
				TypeTheoryProof[ForAll[{Typed[a, Expressions], Typed[b, Expressions]},
					"DownValues[pick]"["prepareSequenceCall"["false", "false", Unevaluated[pick], {Construct["sequenceHead", a, b]}]] == "some"[b]],
					rules, {"Introduce"[a, b], "Reflexivity"}],
				TypeTheoryProof[ForAll[{Typed[a, Expressions], Typed[b, Expressions]},
					"DownValues[pick]"["prepareSequenceCall"["true", "false", Unevaluated[pick], {Construct["sequenceHead", a, b]}]] ==
						"some"[Construct["sequenceHead", a, b]]],
					rules, {"Introduce"[a, b], "Reflexivity"}],
				TypeTheoryProof["DownValues[pick]"["prepareSequenceCall"["false", "false", Unevaluated[pick], {Construct["sequenceHead"]}]] ==
					Typed["none", OptionType[Expressions]], rules, {"Reflexivity"}]
			}
		]
	];
	Do[
		check["rule proof", Head[proof] === TypeTheoryProof && proof["Goals"] === {} && TypeTheoryAxiomClosure[proof] === <||> &&
			MatchQ[TypeTheoryCheck[proof["Term"], proof["Statement"]], _Success]],
		{proof, proofs}
	];
	Print["Three rule proofs rechecked without axioms"]
]

(* Represent the five stage-0 masks by distinct bits. Read the actual bodies of the two typed helpers. *)
evaluatorBitSequenceHold::usage = "evaluatorBitSequenceHold[] represents SequenceHold by bit zero."
evaluatorBitHoldAllComplete::usage = "evaluatorBitHoldAllComplete[] represents HoldAllComplete by bit one."
evaluatorEvalBitSetQ::usage = "evaluatorEvalBitSetQ[bits, mask] tests whether any masked bit is set."
evaluatorBitSequenceHold[] := 1
evaluatorBitHoldAllComplete[] := 2
evaluatorBitHoldAll::usage = "evaluatorBitHoldAll[] represents HoldAll by bit two."
evaluatorBitHoldFirst::usage = "evaluatorBitHoldFirst[] represents HoldFirst by bit three."
evaluatorBitHoldRest::usage = "evaluatorBitHoldRest[] represents HoldRest by bit four."
evaluatorBitHoldAll[] := 4
evaluatorBitHoldFirst[] := 8
evaluatorBitHoldRest[] := 16
lines = StringSplit[ReadString[source], "\n", All]
sourceFunction::usage = "sourceFunction[range] extracts a pure function from a pinned typed declaration for host interpretation."
sourceFunction[range_List] := With[{held = ToExpression[StringRiffle[Take[lines, range], "\n"], InputForm, HoldComplete]},
	First[Cases[held /. Native`UncheckedBlock[body_] :> body, _Function, Infinity]]
]
evaluatorEvalHeldPosQ::usage = "evaluatorEvalHeldPosQ tests the hold attributes at a positive argument index."
evaluatorEvalBitSetQ = sourceFunction[{22, 27}]
evaluatorEvalHeldPosQ = sourceFunction[{30, 40}]
check["typed helpers", evaluatorEvalBitSetQ[3, 1] && evaluatorEvalHeldPosQ[8, 1, 4, 2, 8, 16] && ! evaluatorEvalHeldPosQ[8, 2, 4, 2, 8, 16]]
ToExpression[StringRiffle[Take[lines, {143, 143}], "\n"]]
ToExpression[StringRiffle[Take[lines, {349, 358}], "\n"]]
check["source definitions", Length[DownValues[evaluatorEvalHeldArgs]] === 1 && Length[DownValues[evaluatorSpliceSequences]] === 1]

quoteHeld::usage = "quoteHeld[arg] translates one held tree of symbols and natural numbers without evaluating it."
quoteHeld[HoldComplete[n_Integer]] /; n >= 0 := "atom"["naturalAtom"[n]]
quoteHeld[HoldComplete[s_Symbol]] := "atom"["symbolAtom"[Context[Unevaluated[s]] <> SymbolName[Unevaluated[s]]]]
quoteHeld[HoldComplete[h_[xs___]]] :=
	"Construct"[quoteHeld[HoldComplete[h]], "sequenceOfList"[Typed[Map[quoteHeld, List @@ Map[HoldComplete, HoldComplete[xs]]], {Expressions}]]]

visits = 0
examples = {
	HoldComplete[], HoldComplete[1, 2], HoldComplete[Sequence], HoldComplete[Sequence[]], HoldComplete[Sequence[1]],
	HoldComplete[1, Sequence[2, 3], 4], HoldComplete[Sequence[1, 2], Sequence[], Sequence[3, 4]],
	HoldComplete[Sequence[Sequence[1, 2], 3]], HoldComplete[f[Sequence[1, 2]]], HoldComplete[HoldComplete[Sequence[1, 2]]],
	HoldComplete[other`Sequence[1, 2]], HoldComplete[Sequence[visits++, 2]], HoldComplete[f[1][Sequence[2]]]
}
If[MemberQ[{"All", "0"}, group],
	Do[
		With[{inputs = List @@ Map[HoldComplete, example]},
			With[{args = Map[quoteHeld, inputs], expected = Map[quoteHeld, evaluatorSpliceSequences[bits, inputs]],
				hold = If[BitAnd[bits, 1] == 1, "true", "false"], complete = If[BitAnd[bits, 2] == 2, "true", "false"]},
				check[{example, bits}, DefinitionallyEqualQ[
					TypeTheoryTerm["spliceSequences"[hold, complete, Typed[args, {Expressions}]], environment],
					TypeTheoryTerm[Typed[expected, {Expressions}], environment]]]
			]
		],
		{example, examples}, {bits, 0, 3}
	];
	check["held input", visits === 0];
	check["a second splice is observable", DefinitionallyEqualQ[
		TypeTheoryTerm["spliceSequences"["false", "false", {Construct["sequenceHead", Construct["sequenceHead", 1, 2]]}], environment],
		TypeTheoryTerm[Typed[{1, 2}, {Expressions}], environment]] === False];
	Print[4 Length[examples], " v2 comparisons passed. Nested sequences remain nested after one pass and side effects stayed held."]
]

If[group === "0", Exit[0]]

(* Record each nested call as a wrapper around its unevaluated input. *)
evaluatorEvalNested::usage = "evaluatorEvalNested[held, depth, limit] tags a nested call for comparison."
evaluatorEvalNested[HoldComplete[x_], _Integer, _Integer] := HoldComplete[nestedResult[x]]
ToExpression[First[Take[lines, {146, 146}]]]
ToExpression[First[Take[lines, {159, 159}]]]
ToExpression[StringRiffle[Take[lines, {320, 346}], "\n"]]
check["argument source", Length[DownValues[evaluatorEvalArgs]] === 1]
flag::usage = "flag[bits, mask] gives the type theory Boolean at the given bit."
flag[bits_, mask_] := If[BitAnd[bits, mask] == 0, "false", "true"]
calls = {
	HoldComplete[], HoldComplete[a, b, c], HoldComplete[Evaluate[], Evaluate[a], Evaluate[a, b, c]],
	HoldComplete[Unevaluated[], Unevaluated[a], Unevaluated[a, b]], HoldComplete[Evaluate[Sequence[a, b]], Unevaluated[Sequence[c]]],
	HoldComplete[Sequence[a, b], f[Evaluate[c]], other`Evaluate[d]], HoldComplete[visits++, Evaluate[visits++], Unevaluated[visits++]]
}
masks = If[group === "All", Range[0, 31], With[{start = 8 (FromDigits[group] - 1)}, Range[start, start + 7]]]
Do[
	If[example === HoldComplete[], Print["Testing mask ", bits, " at ", Round[SessionTime[]], " s"]];
	With[{inputs = List @@ Map[HoldComplete, example]},
		With[{args = Map[quoteHeld, inputs], evaluated = evaluatorEvalArgs[bits, inputs, 0, 100],
			keep = flag[bits, 1], complete = flag[bits, 2], all = flag[bits, 4], first = flag[bits, 8], rest = flag[bits, 16]},
			With[{mid = Map[quoteHeld, evaluated], result = Map[quoteHeld, evaluatorSpliceSequences[bits, evaluated]],
				head = quoteHeld[HoldComplete[nestedResult]]},
				check[{"argument evaluation", example, bits}, DefinitionallyEqualQ[
					TypeTheoryTerm["evaluateArguments"[Typed[item, Expressions] |-> Construct[head, item],
						complete, all, first, rest, Typed[args, {Expressions}]], environment],
					TypeTheoryTerm[Typed[mid, {Expressions}], environment]]];
				check[{"argument preparation", example, bits}, DefinitionallyEqualQ[
					TypeTheoryTerm["prepareArguments"[Typed[item, Expressions] |-> Construct[head, item],
						complete, all, first, rest, keep, Typed[args, {Expressions}]], environment],
					TypeTheoryTerm[Typed[result, {Expressions}], environment]]]
			]
		]
	],
	{bits, masks}, {example, calls}
]
check["held effects", visits === 0]
Print[2 Length[masks] Length[calls], " comparisons passed before and after splicing for masks ", masks]
Exit[0]
