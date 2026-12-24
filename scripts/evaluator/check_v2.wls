(* ::Package:: *)

(* From the repository root, run wolframscript -f scripts/evaluator/check_v2.wls path/to/Evaluator.wl.
   A differential test of argument preparation from the pinned evaluator, evaluated by the host kernel.
   This does not load the evaluator, start its loop or evaluate any of the quoted examples. *)

If[! MemberQ[{2, 3}, Length[$ScriptCommandLine]], Print["Expected the evaluator path and optionally a group from 0 to 6"]; Exit[2]]
source = First[Rest[$ScriptCommandLine]]
group = If[Length[$ScriptCommandLine] === 2, "All", Last[$ScriptCommandLine]]
If[! MemberQ[{"All", "0", "1", "2", "3", "4", "5", "6"}, group], Print["Invalid group"]; Exit[2]]
If[! FileExistsQ[source] || FileHash[source, "SHA256", "HexString"] =!= "e26b37b58551eca9860d53eac69cb56cefeaa4317e794ea246dcd825525ae61e",
	Print["Expected Evaluator.wl from 9e874d074008db4c69098f9521714837080f0f1a"]; Exit[2]]

PacletDirectoryLoad[Directory[]]
If[DirectoryQ["KernelCompiler"], PacletDirectoryLoad[FileNameJoin[{Directory[], "KernelCompiler"}]]]
Needs["WolframInstitute`TypeTheory`"]

check::usage = "check[label, result] stops the check unless result is True."
check[label_, result_] := If[! TrueQ[result], Print["FAIL ", label, " ", StringTake[ToString[result, InputForm], UpTo[4000]]]; Exit[1]]

environment = Get[FileNameJoin[{DirectoryName[$InputFileName], Switch[group, "All" | "6", "ListableThreading.wl", "5", "CallPreparation.wl", _, "ArgumentEvaluation.wl"]}]]
If[Head[environment] =!= TypeTheoryEnvironment, Print["Failed to load model ", InputForm[Short[environment, 10]]]; Exit[1]]
names = Complement[Keys[environment], Keys[TypeTheoryEnvironment["Prelude"]]]
check["theorems", ContainsAll[names, {"sameExpressionSelf", "listDoesNotDifferFromItself", "argumentChoiceCorrect", "sequenceHoldPreservesArguments",
	"holdAllCompletePreservesArguments", "sequencePartsCorrect", "spliceDirectSequence", "spliceSequencesIdempotent", "completeHoldPreservesPreparation", "evaluateOverridesOrdinaryHold",
	"writtenUnevaluatedIsMarked", "emptyEvaluateDisappears", "evaluatePairSplices"}]]
If[MemberQ[{"All", "5", "6"}, group],
	check["later theorems", ContainsAll[names, {"writtenUnevaluatedIsRestored", "writtenUnevaluatedIsStripped", "unmarkedIsStripped", "unmarkedIsRestored",
		"restoredHasNoMarker", "holdAllCompletePreservesSplice", "spliceIntoList", "spliceWherePatternMatches", "noSpliceIsUnchanged",
		"spliceArgumentsCorrect", "withoutFlatUnchanged", "holdAllCompletePreservesFlat", "flattenEachJoin", "flattenSequenceCorrect", "nestedCallIsFlattened", "leavesStayFlat",
		"writtenStaysFlat", "argumentStaysFlat", "flattenArgumentsIdempotent", "holdAllCompleteKeepsCall",
		"withoutHoldsOnePass", "preparedCallIsFlat"}]]
]
If[MemberQ[{"All", "6"}, group],
	check["threading theorems", ContainsAll[names, {"tabulateLength", "tabulateElement", "tabulateList", "listCallArguments", "equalLengthsThread",
		"unequalLengthsStay", "threadedCallCount", "threadedCallElement", "oneListIsMapped", "listedSequence", "keptFollowThreadedList", "holdAllCompleteStopsThreading", "withoutListableNoThreading"}]]
]
Do[check[name, TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, environment}] === <||>], {name, names}]
Print[Length[names], " model declarations with empty axiom closures"]

If[MemberQ[{"All", "0"}, group],
	(* Read a real pair of downvalues. Prove what their translation does for
	   arbitrary atoms a and b. For expressions it is false: one that is a Sequence itself is spliced too. *)
	proofs = Block[{pick},
		pick[x_] := x;
		pick[x_, y_] := y;
		With[{rules = TypeTheoryEnvironment[environment, TypeTheoryFormalize[pick, "Meaning" -> "Rules"]]},
			check["translated downvalues", Head[rules] === TypeTheoryEnvironment];
			{
				TypeTheoryProof[ForAll[{Typed[a, Atoms], Typed[b, Atoms]},
					"DownValues[pick]"["prepareSequenceCall"["false", "false", Unevaluated[pick], {Construct["sequenceHead", "atom"[a], "atom"[b]]}]] == "some"["atom"[b]]],
					rules, {"Introduce"[a, b], "Reflexivity"}],
				TypeTheoryProof[ForAll[{Typed[a, Atoms], Typed[b, Atoms]},
					"DownValues[pick]"["prepareSequenceCall"["true", "false", Unevaluated[pick], {Construct["sequenceHead", "atom"[a], "atom"[b]]}]] ==
						"some"[Construct["sequenceHead", "atom"[a], "atom"[b]]]],
					rules, {"Introduce"[a, b], "Reflexivity"}],
				TypeTheoryProof["DownValues[pick]"["prepareSequenceCall"["false", "false", Unevaluated[pick], {Construct["sequenceHead"]}]] ==
					Typed["none", OptionType[Expressions]], rules, {"Reflexivity"}]
			}
		]
	];
	Do[
		check["rule proof", (Head[proof] === TypeTheoryProof && proof["Goals"] === {} && TypeTheoryAxiomClosure[proof] === <||> &&
			MatchQ[TypeTheoryCheck[proof["Term"], proof["Statement"]], _Success]) || proof],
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
sourceText::usage = "sourceText[name] is the text of the definitions of name in the source, from the first to the last, without its usage message."
starts = Flatten[Position[lines, line_String /; StringStartsQ[line, "evaluator" | "(*" | "FunctionDeclaration["], {1}, Heads -> False]]
chunk::usage = "chunk[k] is the text of the lines from k to the next one that starts a definition or a comment."
chunk[k_Integer] := StringRiffle[Take[lines, {k, First[Select[starts, # > k &], Length[lines] + 1] - 1}], "\n"]
sourceText[name_String] := Replace[Select[starts, StringStartsQ[lines[[#]], name <> "["] &], {
	{} :> (Print["No definition of ", name]; Exit[1]),
	found_List :> Map[chunk, found]
}]
readSource::usage = "readSource[names] evaluates the definitions of the named functions as the source writes them."
readSource[names_List] := Scan[ToExpression, Catenate[Map[sourceText, names]]]
sourceFunction::usage = "sourceFunction[name] extracts a pure function from a typed declaration of the source for host interpretation."
sourceFunction[name_String] := With[{found = Select[starts, StringStartsQ[lines[[#]], "FunctionDeclaration["] && StringTrim[lines[[# + 1]]] === name <> "," &]},
	check[{"typed declaration", name}, Length[found] === 1];
	With[{held = ToExpression[chunk[First[found]], InputForm, HoldComplete]},
		First[Cases[held /. Native`UncheckedBlock[body_] :> body, _Function, Infinity]]
	]
]
evaluatorEvalHeldPosQ::usage = "evaluatorEvalHeldPosQ tests the hold attributes at a positive argument index."
evaluatorEvalBitSetQ = sourceFunction["evaluatorEvalBitSetQ"]
evaluatorEvalHeldPosQ = sourceFunction["evaluatorEvalHeldPosQ"]
check["typed helpers", evaluatorEvalBitSetQ[3, 1] && evaluatorEvalHeldPosQ[8, 1, 4, 2, 8, 16] && ! evaluatorEvalHeldPosQ[8, 2, 4, 2, 8, 16]]
readSource[{"evaluatorEvalHeldArgs", "evaluatorSpliceSequences"}]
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
	HoldComplete[Sequence[Sequence[1, 2], 3]], HoldComplete[Sequence[1, Sequence[Sequence[], f[Sequence[2]], Sequence[3, Sequence[4]]]], 5], HoldComplete[f[Sequence[1, 2]]], HoldComplete[HoldComplete[Sequence[1, 2]]],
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
	check["the comparison can fail", DefinitionallyEqualQ[
		TypeTheoryTerm["spliceSequences"["false", "false", {Construct["sequenceHead", Construct["sequenceHead", 1, 2]]}], environment],
		TypeTheoryTerm[Typed[{Construct["sequenceHead", 1, 2]}, {Expressions}], environment]] === False];
	Print[4 Length[examples], " v2 comparisons passed. Nested sequences are spliced in one pass and side effects stayed held."]
]

If[group === "0", Exit[0]]

(* Record each nested call as a wrapper around its unevaluated input. *)
evaluatorEvalNested::usage = "evaluatorEvalNested[held, depth, limit] tags a nested call for comparison."
evaluatorEvalNested[HoldComplete[x_], _Integer, _Integer] := HoldComplete[nestedResult[x]]
readSource[{"evaluatorEvalHeldJoin", "evaluatorEvalArgs"}]
check["argument source", Length[DownValues[evaluatorEvalArgs]] === 1]
flag::usage = "flag[bits, mask] gives the type theory Boolean at the given bit."
flag[bits_, mask_] := If[BitAnd[bits, mask] == 0, "false", "true"]
calls = {
	HoldComplete[], HoldComplete[a, b, c], HoldComplete[Evaluate[], Evaluate[a], Evaluate[a, b, c]],
	HoldComplete[Unevaluated[], Unevaluated[a], Unevaluated[a, b]], HoldComplete[Evaluate[Sequence[a, b]], Unevaluated[Sequence[c]]],
	HoldComplete[Sequence[a, b], f[Evaluate[c]], other`Evaluate[d]], HoldComplete[visits++, Evaluate[visits++], Unevaluated[visits++]]
}

If[MemberQ[{"All", "5"}, group],
	evaluatorBitFlat::usage = "evaluatorBitFlat[] represents Flat by bit five.";
	evaluatorBitFlat[] := 32;
	evaluatorMatchPatternQ::usage = "evaluatorMatchPatternQ[head, pattern, depth, limit] is the pattern test of Splice, here by the host.";
	evaluatorMatchPatternQ[head_HoldComplete, HoldComplete[pattern_], _, _] := MatchQ[head, HoldComplete[pattern]];
	(* The one function not taken from the source. Its AtomQ[Unevaluated[e]] lets the host splice a Splice[list, pattern]
	   whose pattern matches AtomQ, so the pass stops at f[Splice[{a, b}, _]]. The depth of a held expression asks the same
	   question and evaluates nothing. *)
	evaluatorEvalHeldAtomQ::usage = "evaluatorEvalHeldAtomQ[held] is whether a held expression is an atom.";
	evaluatorEvalHeldAtomQ[held_HoldComplete] := Length[held] === 1 && Depth[held] === 2;
	readSource[{"evaluatorStripUnevalArg", "evaluatorRestoreUnevalArg", "evaluatorSpliceArgs", "evaluatorFlattenUnevalArgs", "evaluatorFlattenArgs",
		"evaluatorHeldPlaces", "evaluatorPrepareArgs"}];
	check["later source definitions", Map[Length, {DownValues[evaluatorStripUnevalArg], DownValues[evaluatorRestoreUnevalArg], DownValues[evaluatorSpliceArgs],
		DownValues[evaluatorFlattenUnevalArgs], DownValues[evaluatorFlattenArgs], DownValues[evaluatorHeldPlaces], DownValues[evaluatorPrepareArgs]}] ===
			{3, 2, 1, 1, 2, 1, 1}];
	quoteAll::usage = "quoteAll[args] is the quoted list of a list of held arguments.";
	quoteAll[args_List] := Typed[Evaluate[Map[quoteHeld, args]], {Expressions}];
	compared = 0;
	same::usage = "same[label, model, expected] checks that a held term of the model computes to the quoted result of the source.";
	same[label_, HoldComplete[model_], HoldComplete[expected_]] := (
		compared++;
		check[label, DefinitionallyEqualQ[TypeTheoryTerm[model, environment], TypeTheoryTerm[expected, environment]]]
	);

	Do[
		With[{item = quoteHeld[arg], stripped = quoteHeld[evaluatorStripUnevalArg[arg]], restored = quoteHeld[evaluatorRestoreUnevalArg[arg]]},
			same[{"strip", arg}, HoldComplete["stripArgument"[item]], HoldComplete[stripped]];
			same[{"restore", arg}, HoldComplete["restoreArgument"[item]], HoldComplete[restored]]
		],
		{arg, {
			HoldComplete[evaluatorUnevalMark[]], HoldComplete[evaluatorUnevalMark[a]], HoldComplete[evaluatorUnevalMark[a, b, c]],
			HoldComplete[evaluatorUnevalMark[evaluatorUnevalMark[a]]], HoldComplete[evaluatorUnevalMark[visits++]], HoldComplete[a],
			HoldComplete[f[evaluatorUnevalMark[a]]], HoldComplete[Unevaluated[a]], HoldComplete[evaluatorUnevalMark]
		}}
	];

	Print["Markers compared at ", Round[SessionTime[]], " s"];

	Do[
		With[{inputs = List @@ Map[HoldComplete, example]},
			With[{args = quoteAll[inputs], expected = quoteAll[evaluatorSpliceArgs[head, bits, inputs, 0, 100]], quoted = quoteHeld[head],
				blank = quoteHeld[HoldComplete[_]], complete = flag[bits, 2]},
				same[{"Splice", head, bits, example},
					HoldComplete["spliceArguments"[Typed[pattern, Expressions] |-> "or"[SameQ[pattern, blank], SameQ[pattern, quoted]], complete, quoted, args]],
					HoldComplete[expected]]
			]
		],
		{head, {HoldComplete[List], HoldComplete[f]}}, {bits, {0, 2}},
		{example, {
			HoldComplete[], HoldComplete[a, f[Splice[{b}]]], HoldComplete[Splice[{}], Splice[{a, b}], c], HoldComplete[Splice[{a, b}, _], c],
			HoldComplete[Splice[{a, b}, f], Splice[{c}, List]], HoldComplete[Splice[], Splice[a], Splice[{a}, _, b], Splice], HoldComplete[Splice[f[a], _]],
			HoldComplete[Splice[{Splice[{a}], Sequence[b, c]}, _]], HoldComplete[Splice[{visits++, evaluatorUnevalMark[a]}, _]], HoldComplete[evaluatorUnevalMark[Splice[{a}]]]
		}}
	];

	Print["Splice compared at ", Round[SessionTime[]], " s"];

	Do[
		SetAttributes[f, attributes];
		With[{inputs = List @@ Map[HoldComplete, example]},
			With[{args = quoteAll[inputs], expected = quoteAll[evaluatorFlattenArgs[HoldComplete[f], bits, inputs]], quoted = quoteHeld[HoldComplete[f]],
				flat = flag[bits, 32], keep = flag[bits, 1], complete = flag[bits, 2]},
				same[{"Flat", attributes, bits, example}, HoldComplete["flattenArguments"[keep, complete, flat, quoted, args]], HoldComplete[expected]]
			]
		];
		ClearAttributes[f, attributes],
		{setting, {{{}, 0}, {{}, 32}, {{Flat}, 32}, {{Flat, Orderless}, 32}, {{Flat, Orderless, OneIdentity}, 32}, {{Flat, SequenceHold}, 33}, {{Flat, HoldAllComplete}, 34}}},
		{attributes, {First[setting]}}, {bits, {Last[setting]}},
		{example, {
			HoldComplete[], HoldComplete[a, f, g[f[a, b]]], HoldComplete[f[b, a], c], HoldComplete[f[f[c], f[], f[b, f[a]]], a], HoldComplete[f[a][b], g[a]],
			HoldComplete[evaluatorUnevalMark[f[b, f[a, c]]], c], HoldComplete[evaluatorUnevalMark[], evaluatorUnevalMark[a], evaluatorUnevalMark[f[a], b]],
			HoldComplete[f[evaluatorUnevalMark[f[b, a]], evaluatorUnevalMark[c]]], HoldComplete[evaluatorUnevalMark[f[evaluatorUnevalMark[f[a]], g[f[b]]]]],
			HoldComplete[f[visits++, evaluatorUnevalMark[f[visits++]]]],
			HoldComplete[Sequence[f[a]], f[Sequence[a, f[Sequence[b, Sequence[]]]], c]], HoldComplete[f[Sequence[evaluatorUnevalMark[f[a]], g[f[b]]]], evaluatorUnevalMark[f[Sequence[a]]]]
		}}
	];

	Print["Flat compared at ", Round[SessionTime[]], " s"];

	answers = {};

	Do[
		With[{inputs = List @@ Map[HoldComplete, example]},
			With[{
				args = quoteAll[inputs], quoted = quoteHeld[HoldComplete[f]], blank = quoteHeld[HoldComplete[_]], head = quoteHeld[HoldComplete[nestedResult]],
				answer = evaluatorPrepareArgs[HoldComplete[f], bits, evaluatorEvalArgs[bits, inputs, 0, 100], 0, 100],
				keep = flag[bits, 1], complete = flag[bits, 2], all = flag[bits, 4], first = flag[bits, 8], rest = flag[bits, 16], flat = flag[bits, 32]
			},
				check[{"source answer", bits, example}, MatchQ[answer, {{___HoldComplete}, True | False, True | False}]];
				AppendTo[answers, Rest[answer]];
				With[{expected = quoteAll[First[answer]], again = If[answer[[2]], "true", "false"], moved = If[answer[[3]], "true", "false"]},
				same[{"all passes", bits, example},
					HoldComplete["prepareCall"[Typed[item, Expressions] |-> Construct[head, item], Typed[pattern, Expressions] |-> "or"[SameQ[pattern, blank], SameQ[pattern, quoted]],
						complete, all, first, rest, keep, flat, quoted, args]],
					HoldComplete["prepared"[expected, again, moved]]]
				]
			]
		],
		{bits, {0, 4, 8, 16, 32, 34, 35, 36, 37, 38, 40, 41, 48}},
		{example, {
			HoldComplete[f[a, b], Unevaluated[f[a, f[b]]], c], HoldComplete[Sequence[f[a], Splice[{b, c}, _]], Evaluate[a, f[b]]],
			HoldComplete[Splice[{Unevaluated[f[a]], f[b]}, f], Unevaluated[a, b], f[Sequence[a, b]]],
			HoldComplete[a, f[b]], HoldComplete[Sequence[a, b]], HoldComplete[c, f[Splice[{Evaluate[a], b}, _]]], HoldComplete[f[a, b], c], HoldComplete[a, b]
		}}
	];
	check["held input of the later passes", visits === 0];
	check["every kind of answer occurs", Sort[DeleteDuplicates[answers]] === Sort[{{False, False}, {True, False}, {False, True}, {True, True}}]];
	Print[compared, " comparisons of the marker, Splice, Flat and all passes together passed"]
]

If[group === "5", Exit[0]]

If[MemberQ[{"All", "6"}, group],
	evaluatorBitListable::usage = "evaluatorBitListable[] represents Listable by bit six.";
	evaluatorBitListable[] := 64;
	evaluatorBitNonThreadable::usage = "evaluatorBitNonThreadable[] represents NonThreadable by bit seven.";
	evaluatorBitNonThreadable[] := 128;
	(* the attributes of the heads inside the arguments: resisting is NonThreadable and spreading is Listable *)
	evaluatorHeadAttrBits::usage = "evaluatorHeadAttrBits[head] gives the attribute bits of a head of these examples.";
	evaluatorHeadAttrBits[HoldComplete[resisting]] := 128;
	evaluatorHeadAttrBits[HoldComplete[spreading]] := 64;
	evaluatorHeadAttrBits[_HoldComplete] := 0;
	evaluatorEvalHeldAtomQ[held_HoldComplete] := Length[held] === 1 && Depth[held] === 2;
	readSource[{"evaluatorEvalHeldJoin", "evaluatorEvalHeldCall", "evaluatorStripUnevalArg", "evaluatorNonThreadableQ", "evaluatorListableThreadQ",
		"evaluatorListElementAt", "evaluatorThreadListable"}];
	check["threading source definitions", Map[Length, {DownValues[evaluatorEvalHeldCall], DownValues[evaluatorStripUnevalArg], DownValues[evaluatorNonThreadableQ],
		DownValues[evaluatorListableThreadQ], DownValues[evaluatorListElementAt], DownValues[evaluatorThreadListable]}] === {1, 3, 1, 1, 2, 1}];
	quoteOutcome::usage = "quoteOutcome[result] is the optional quoted call of the first part of the source's answer.";
	quoteOutcome[None] := Typed["none", OptionType[Expressions]];
	quoteOutcome[call_HoldComplete] := With[{quoted = quoteHeld[call]}, "some"[quoted]];
	outcomes = {};
	Do[
		With[{inputs = List @@ Map[HoldComplete, example]},
			With[{
				answer = Quiet[If[evaluatorListableThreadQ[bits, inputs], evaluatorThreadListable[head, inputs], {None, False}], Thread::tdlen],
				(* at most two arguments of an example resist, and the filler is none of them *)
				resisting = PadRight[Map[quoteHeld, Select[Map[evaluatorStripUnevalArg, inputs], evaluatorNonThreadableQ]], 2, quoteHeld[HoldComplete[filler]]],
				args = Typed[Evaluate[Map[quoteHeld, inputs]], {Expressions}], quoted = quoteHeld[head],
				listable = flag[bits, 64], complete = flag[bits, 2], additive = If[head === HoldComplete[Plus], "true", "false"]
			},
				check[{"source answer", head, bits, example}, MatchQ[answer, {None, True | False} | {_HoldComplete, False}]];
				With[{one = First[resisting], two = Last[resisting], outcome = quoteOutcome[First[answer]], differ = If[Last[answer], "true", "false"]},
					check[{"threading", head, bits, example}, DefinitionallyEqualQ[
						TypeTheoryTerm["threadStep"[Typed[candidate, Expressions] |-> "or"[SameQ[candidate, one], SameQ[candidate, two]], listable, complete, additive, quoted, args], environment],
						TypeTheoryTerm[outcome, environment]]];
					check[{"mismatch", head, bits, example}, DefinitionallyEqualQ[
						TypeTheoryTerm["threadMismatchQ"[Typed[candidate, Expressions] |-> "or"[SameQ[candidate, one], SameQ[candidate, two]], listable, complete, additive, args], environment],
						TypeTheoryTerm[differ, environment]]]
				];
				AppendTo[outcomes, {Head[First[answer]], Last[answer]}]
			]
		],
		{setting, {{HoldComplete[f], 64}, {HoldComplete[Plus], 64}, {HoldComplete[f], 0}, {HoldComplete[f], 66}}},
		{head, {First[setting]}}, {bits, {Last[setting]}},
		{example, {
			HoldComplete[], HoldComplete[a, b], HoldComplete[List, a], HoldComplete[{a, b}], HoldComplete[{}, a], HoldComplete[{}, {}],
			HoldComplete[a, {b, c}, 3], HoldComplete[{a, b}, {c, d}], HoldComplete[{{a, b}, c}, {d, {e}}], HoldComplete[{a, b}, {c}], HoldComplete[{}, {a}, b],
			HoldComplete[evaluatorUnevalMark[{a, b}], c], HoldComplete[evaluatorUnevalMark[a, b], {c, d}], HoldComplete[{evaluatorUnevalMark[a], b}, c],
			HoldComplete[SparseArray[a], {b}], HoldComplete[Threaded[{a}], {b}], HoldComplete[{visits++, a}, visits++],
			HoldComplete[resisting[a], {b, c}], HoldComplete[resisting[a], {b, c}, d], HoldComplete[{a, b}, resisting[c], {d, e}, spreading[1, resisting[2]]],
			HoldComplete[resisting[a], {b, c}, {d}], HoldComplete[resisting[a], b, c], HoldComplete[spreading[a], {b}], HoldComplete[other[resisting[a]], {b, c}]
		}}
	];
	check["every kind of outcome occurs", Sort[DeleteDuplicates[outcomes]] === Sort[{{HoldComplete, False}, {Symbol, False}, {Symbol, True}}]];
	check["held input of threading", visits === 0];
	(* the comparison can fail: a model that pairs the wrong elements is told apart *)
	With[{args = Typed[Evaluate[Map[quoteHeld, {HoldComplete[{a, b}], HoldComplete[{c, d}]}]], {Expressions}],
		crossed = quoteHeld[HoldComplete[{f[a, d], f[b, c]}]], quoted = quoteHeld[HoldComplete[f]]},
		check["crossed elements are told apart", DefinitionallyEqualQ[
			TypeTheoryTerm["threadStep"[Typed[candidate, Expressions] |-> "false", "true", "false", "false", quoted, args], environment],
			TypeTheoryTerm["some"[crossed], environment]] === False]
	];
	Print[2 Length[outcomes], " comparisons of Listable threading passed, with outcomes ", Counts[outcomes]]
]

If[group === "6", Exit[0]]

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
