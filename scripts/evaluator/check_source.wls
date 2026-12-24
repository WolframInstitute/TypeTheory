(* ::Package:: *)

(* From the repository root, run wolframscript -f scripts/evaluator/check_source.wls path/to/Evaluator.wl.
   Theorems about the evaluator's own text. The two typed helpers that decide whether an argument is held are read
   from the pinned source, translated by TypeTheoryFormalize and proved to do what the attributes say. Nothing is
   transcribed by hand: only the types of the parameters become integer patterns, and the wrapper that turns off the
   overflow checks is removed. BitAnd and BitOr of machine integers are machine integers, so the integers' meaning is
   the machine's. *)

If[Length[$ScriptCommandLine] =!= 2, Print["Expected the evaluator path"]; Exit[2]]
source = Last[$ScriptCommandLine]
If[! FileExistsQ[source] || FileHash[source, "SHA256", "HexString"] =!= "e26b37b58551eca9860d53eac69cb56cefeaa4317e794ea246dcd825525ae61e",
	Print["Expected Evaluator.wl from 9e874d074008db4c69098f9521714837080f0f1a"]; Exit[2]]

PacletDirectoryLoad[Directory[]]
If[DirectoryQ["KernelCompiler"], PacletDirectoryLoad[FileNameJoin[{Directory[], "KernelCompiler"}]]]
Needs["WolframInstitute`TypeTheory`"]

check::usage = "check[label, result] stops the check unless result is True."
check[label_, result_] := If[! TrueQ[result], Print["FAIL ", label, " ", StringTake[ToString[result, InputForm], UpTo[1500]]]; Exit[1]]

lines = StringSplit[ReadString[source], "\n", All]
starts = Flatten[Position[lines, line_String /; StringStartsQ[line, "evaluator" | "(*" | "FunctionDeclaration["], {1}, Heads -> False]]
typedBody::usage = "typedBody[name] gives HoldComplete[{parameters}, body] of the typed declaration of name in the source."
typedBody[name_String] := With[{found = Select[starts, StringStartsQ[lines[[#]], "FunctionDeclaration["] && StringTrim[lines[[# + 1]]] === name <> "," &]},
	check[{"typed declaration", name}, Length[found] === 1];
	With[{text = StringRiffle[Take[lines, {First[found], First[Select[starts, # > First[found] &], Length[lines] + 1] - 1}], "\n"]},
		First[Cases[ToExpression[text, InputForm, HoldComplete], HoldPattern[Function[parameters_, Native`UncheckedBlock[body_]]] :> HoldComplete[parameters, body], Infinity]]
	]
]

evaluatorEvalBitSetQ[bits_Integer, mask_Integer] := None
evaluatorEvalHeldPosQ[bits_Integer, i_Integer, bAll_Integer, bAllComp_Integer, bFirst_Integer, bRest_Integer] := None
withBody::usage = "withBody[definitions, source] puts the body read from the source in the place of the body of the one definition."
withBody[{left_ :> _}, HoldComplete[_, body_]] := {left :> body}
DownValues[evaluatorEvalBitSetQ] = withBody[DownValues[evaluatorEvalBitSetQ], typedBody["evaluatorEvalBitSetQ"]];
DownValues[evaluatorEvalHeldPosQ] = withBody[DownValues[evaluatorEvalHeldPosQ], typedBody["evaluatorEvalHeldPosQ"]];
check["parameters", {First[typedBody["evaluatorEvalBitSetQ"]], First[typedBody["evaluatorEvalHeldPosQ"]]} === {{bits, mask}, {bits, i, bAll, bAllComp, bFirst, bRest}}]

environment = TypeTheoryEnvironment["NumberTheory"]
Do[
	With[{declarations = TypeTheoryFormalize @@ Append[helper, environment]},
		check[{"read as a definition", helper}, MatchQ[declarations, {_TypeTheoryDefinition}]];
		environment = TypeTheoryEnvironment[environment, declarations];
		check[{"declared", helper}, Head[environment] === TypeTheoryEnvironment || environment]
	],
	{helper, {Hold[evaluatorEvalBitSetQ], Hold[evaluatorEvalHeldPosQ]}}
]
Print["Two typed helpers read from the source, ", Round[SessionTime[]], " s"]

prove::usage = "prove[name, statement, tactics] proves the statement about the source and adds it to the environment."
SetAttributes[prove, HoldRest]
prove[name_String, statement_, tactics_] := With[{proof = TypeTheoryProof[statement, environment, tactics]},
	check[{name, "proof"}, Head[proof] === TypeTheoryProof && proof["Goals"] === {} || proof];
	environment = TypeTheoryEnvironment[environment, {TypeTheoryTheorem[name, proof]}];
	check[{name, "declared"}, Head[environment] === TypeTheoryEnvironment || environment];
	Print["proved ", name, ", axioms ", Keys[TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, environment}]], ", ", Round[SessionTime[]], " s"]
]

(* The bit test is what its name says. *)
prove["sourceBitSet",
	ForAll[{Typed[bits, Integers], Typed[mask, Integers]}, Equivalent[evaluatorEvalBitSetQ[bits, mask], BitAnd[bits, mask] != 0]],
	{"Introduce"[bits, mask], "Exact"["equivalentReflexivity"[BitAnd[bits, mask] != 0]]}
]
(* The first argument is held by HoldAll, HoldAllComplete or HoldFirst, and never because of HoldRest. *)
prove["sourceFirstHeld",
	ForAll[{Typed[bits, Integers], Typed[all, Integers], Typed[complete, Integers], Typed[first, Integers], Typed[rest, Integers]},
		Equivalent[evaluatorEvalHeldPosQ[bits, 1, all, complete, first, rest], BitAnd[bits, BitOr[all, complete]] != 0 || BitAnd[bits, first] != 0]],
	{
		"Introduce"[bits, all, complete, first, rest],
		"Change"[Equivalent[
			BitAnd[bits, BitOr[all, complete]] != 0 || ((Typed[1, Integers] == 1 && BitAnd[bits, first] != 0) || (Typed[1, Integers] > 1 && BitAnd[bits, rest] != 0)),
			BitAnd[bits, BitOr[all, complete]] != 0 || BitAnd[bits, first] != 0]],
		"Have"[same, Typed[1, Integers] == 1], "Reflexivity",
		"Have"[distinct, Not[Typed[1, Integers] > 1]], "Decide",
		"Constructor", "Intuitionistic", "Intuitionistic"
	}
]
(* Each later argument is held by HoldAll, HoldAllComplete or HoldRest, and never because of HoldFirst. *)
prove["sourceLaterHeld",
	ForAll[{Typed[bits, Integers], Typed[i, Integers], Typed[all, Integers], Typed[complete, Integers], Typed[first, Integers], Typed[rest, Integers]},
		Implies[i > 1, Equivalent[evaluatorEvalHeldPosQ[bits, i, all, complete, first, rest], BitAnd[bits, BitOr[all, complete]] != 0 || BitAnd[bits, rest] != 0]]],
	{
		"Introduce"[bits, i, all, complete, first, rest, later],
		"Change"[Equivalent[
			BitAnd[bits, BitOr[all, complete]] != 0 || ((i == 1 && BitAnd[bits, first] != 0) || (i > 1 && BitAnd[bits, rest] != 0)),
			BitAnd[bits, BitOr[all, complete]] != 0 || BitAnd[bits, rest] != 0]],
		"Have"[irreflexive, Not[Typed[1, Integers] > 1]], "Decide",
		"Have"[distinct, Not[i == 1]], "Introduce"[same], "Rewrite"[same, "At" -> later], "Exact"[irreflexive[later]],
		"Constructor", "Intuitionistic", "Intuitionistic"
	}
]
Print["Theorems about the source checked"]
