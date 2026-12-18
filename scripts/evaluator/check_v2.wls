(* ::Package:: *)

(* From the repository root, run wolframscript -f scripts/evaluator/check_v2.wls path/to/Evaluator.wl.
   A differential test of two definitions from the pinned evaluator, evaluated by the host kernel.
   This does not load the evaluator, start its loop or evaluate any of the quoted examples. *)

If[Length[$ScriptCommandLine] =!= 2, Print["Expected the path to SystemLibrary/Core/Evaluator.wl"]; Exit[2]]
source = Last[$ScriptCommandLine]
If[! FileExistsQ[source] || FileHash[source, "SHA256", "HexString"] =!= "8d9664a7da73ddb7391b6ba4e249374ec6c06d872021510536a72a7d5ff238a3",
	Print["Expected Evaluator.wl from 6cfe7982e04cee2c6569aac2dc000958a2e92cc3"]; Exit[2]]

PacletDirectoryLoad[Directory[]]
If[DirectoryQ["KernelCompiler"], PacletDirectoryLoad[FileNameJoin[{Directory[], "KernelCompiler"}]]]
Needs["WolframInstitute`TypeTheory`"]

check::usage = "check[label, result] stops the check unless result is True."
check[label_, result_] := If[! TrueQ[result], Print["FAIL ", label, " ", Short[result, 4]]; Exit[1]]

environment = Get[FileNameJoin[{DirectoryName[$InputFileName], "SequenceSplicing.wl"}]]
check["model", Head[environment] === TypeTheoryEnvironment]
names = Complement[Keys[environment], Keys[TypeTheoryEnvironment["Prelude"]]]
check["theorems", ContainsAll[names, {"argumentChoiceCorrect", "sequenceHoldPreservesArguments", "holdAllCompletePreservesArguments",
	"spliceDirectSequence", "spliceSequencesCorrect"}]]
Do[check[name, TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, environment}] === <||>], {name, names}]
Print[Length[names], " model declarations with empty axiom closures"]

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
				Typed["none", Option[Expressions]], rules, {"Reflexivity"}]
		}
	]
]
Do[
	check["rule proof", Head[proof] === TypeTheoryProof && proof["Goals"] === {} && TypeTheoryAxiomClosure[proof] === <||> &&
		MatchQ[TypeTheoryCheck[proof["Term"], proof["Statement"]], _Success]],
	{proof, proofs}
]
Print["Three rule proofs rechecked without axioms"]

(* Only the two attribute bits matter here. Model the stage-0 masks by distinct bits. *)
evaluatorBitSequenceHold::usage = "evaluatorBitSequenceHold[] represents SequenceHold by bit zero."
evaluatorBitHoldAllComplete::usage = "evaluatorBitHoldAllComplete[] represents HoldAllComplete by bit one."
evaluatorEvalBitSetQ::usage = "evaluatorEvalBitSetQ[bits, mask] tests whether any masked bit is set."
evaluatorBitSequenceHold[] := 1
evaluatorBitHoldAllComplete[] := 2
evaluatorEvalBitSetQ[bits_Integer, mask_Integer] := BitAnd[bits, mask] != 0
lines = StringSplit[ReadString[source], "\n", All]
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
]
check["held input", visits === 0]
check["a second splice is observable", DefinitionallyEqualQ[
	TypeTheoryTerm["spliceSequences"["false", "false", {Construct["sequenceHead", Construct["sequenceHead", 1, 2]]}], environment],
	TypeTheoryTerm[Typed[{1, 2}, {Expressions}], environment]] === False]
Print[4 Length[examples], " v2 comparisons passed. Nested sequences remain nested after one pass and side effects stayed held."]
Exit[0]
