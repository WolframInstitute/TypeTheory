#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Measure the public Wolfram Language definitions of a PureMath checkout.

       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath output.jsonl [names.json] [--rules]

   The first argument is the directory containing PacletInfo.wl. The optional JSON file is a list of fully
   qualified public names, for repeating a comparison on exactly the same symbols. Each symbol starts from the
   same NumberTheory environment, without importing any hand declarations. The kernel checks the entire list
   returned for a definition. Keep separate the definitions which also brought in axioms, the opaque fallback
   axioms, and the symbols with no DownValues. Each reading has 30 seconds and 2.5 GB. A timeout is a measurement
   limit, never a failed translation. With --rules, measure the one-step expression rewrites independently.
   The paclet Wolfram/KernelCompiler must be installed or its directory given by KERNELCOMPILER_DIR. *)

given = Rest[$ScriptCommandLine]
rules = Last[given, None] === "--rules"
arguments = If[rules, Most[given], given]
If[! MemberQ[{2, 3}, Length[arguments]],
	Print["Expected a PureMath paclet directory, a new output file, an optional JSON list of names and optionally --rules."];
	Exit[1]
]
{pureMathDirectory, ledger} = Map[ExpandFileName, Take[arguments, 2]]
If[FileExistsQ[ledger] || ! FileExistsQ[FileNameJoin[{pureMathDirectory, "PacletInfo.wl"}]],
	Print["Check the paclet path and choose a new output file."];
	Exit[1]
]

$ProgressReporting = False
Replace[Environment["KERNELCOMPILER_DIR"], directory_String /; DirectoryQ[directory] :> PacletDirectoryLoad[directory]]
theoryDirectory = FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]
PacletDirectoryLoad[theoryDirectory]
PacletDirectoryLoad[pureMathDirectory]
Needs["WolframInstitute`PureMath`"]
Block[{$ContextPath = $ContextPath}, Needs["WolframInstitute`TypeTheory`"]]
$ContextPath = Prepend[DeleteCases[$ContextPath, "WolframInstitute`TypeTheory`"], "WolframInstitute`TypeTheory`"]

(* Names omits a context on the path. Keep it off the path also when two packages share a short name. *)
publicNames = Block[{$ContextPath = {"System`"}},
	Select[Names["WolframInstitute`PureMath`*"], StringCount[#, "`"] === 2 &]
]
selectedNames = If[Length[arguments] === 3, Import[Last[arguments], "RawJSON"], publicNames]
If[! MatchQ[selectedNames, {__String}] || ! DuplicateFreeQ[selectedNames] || ! SubsetQ[publicNames, selectedNames],
	Print["Expected distinct public names from the loaded package. Public name count ", Length[publicNames], "."];
	If[ListQ[selectedNames], Print["Missing ", Take[Complement[selectedNames, publicNames], UpTo[10]]]];
	Exit[1]
]
If[PacletObject["WolframInstitute/PureMath"]["Location"] =!= pureMathDirectory ||
	PacletObject["WolframInstitute/TypeTheory"]["Location"] =!= theoryDirectory,
	Print["A different paclet was selected. Check the paclet paths."];
	Exit[1]
]

base = TypeTheoryEnvironment["NumberTheory"]
(* Check the compiler and kernel without requiring any particular public name in the checkout. *)
If[Head[base] =!= TypeTheoryEnvironment || ! TrueQ[Block[{twice},
	twice[n_Integer?NonNegative] := n + n;
	With[{declarations = TypeTheoryFormalize[twice, base]},
		MatchQ[declarations, {TypeTheoryDefinition[twice, _]}] &&
			Head[TypeTheoryEnvironment[base, declarations]] === TypeTheoryEnvironment
	]
]],
	Print["Building the base or checking a local arithmetic definition failed."];
	Exit[1]
]
Print[{$Version, PacletObject["WolframInstitute/PureMath"]["Version"], PacletObject["WolframInstitute/TypeTheory"]["Version"],
	PacletObject["Wolfram/KernelCompiler"]["Version"], WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ[]}]
Print[Length[selectedNames], " of ", Length[publicNames], " public names, ", Length[base], " constants."]
If[rules, Print["Measuring one-step rewrites of expressions."]]

outcome::usage = "outcome[kind, tag, reason] records the reading and its diagnostic."
outcome[kind_String, tag_String : "", reason_String : ""] := <|"Kind" -> kind, "Tag" -> tag, "Reason" -> StringTake[reason, UpTo[600]]|>

failureOutcome::usage = "failureOutcome[kind, failure] records the failure of a reading or a kernel check."
failureOutcome[kind_String, failure_Failure] := outcome[kind, ToString[First[failure]], Replace[failure["Message"], Except[_String] -> ""]]

(* Only the target counts, even when one of the symbols that it calls was successfully defined. *)
classifyReading::usage = "classifyReading[declarations, name] checks a definition of the held name and counts the axioms it brings in."
classifyReading[declarations_List, held_HoldComplete] := Replace[
	SelectFirst[declarations, MatchQ[#, (TypeTheoryDefinition | TypeTheoryAxiom)[name_, ___] /; HoldComplete[name] === held] &],
	{
		_TypeTheoryDefinition :> Replace[TypeTheoryEnvironment[base, declarations], {
			_TypeTheoryEnvironment :> Append[outcome["Definition"], "AuxiliaryAxioms" -> Count[declarations, _TypeTheoryAxiom]],
			failure_Failure :> failureOutcome["DefinitionRejected", failure],
			_ :> outcome["Unexpected"]
		}],
		TypeTheoryAxiom[___, "Annotation" -> record_Association, ___] :>
			outcome["Axiom", Lookup[record, "NotRead", ""], Lookup[record, "Message", ""]],
		_TypeTheoryAxiom :> outcome["Axiom"],
		_ :> outcome["NoTargetDeclaration"]
	}
]
classifyReading[failure_Failure, _] := failureOutcome["Failure", failure]
classifyReading[_, _] := outcome["Unexpected"]

(* rulesDeclarations checks the entire list in the kernel before returning it. Record the named rewrite
   separately, including whether there are tests that ask the evaluator for their truth values. *)
classifyRules::usage = "classifyRules[declarations, name] checks for the one-step rewrite of the public function name."
classifyRules[declarations_List, name_String] := With[{target = "DownValues[" <> Last[StringSplit[name, "`"]] <> "]"},
	If[ MatchQ[declarations, {___, TypeTheoryDefinition[target, _]}],
		Join[outcome["RuleDefinition"], <|
			"EvaluatorTests" -> ! FreeQ[declarations, ExpressionEvaluate],
			"AuxiliaryAxioms" -> Count[declarations, _TypeTheoryAxiom]
		|>],
		outcome["NoTargetDeclaration"]
	]
]
classifyRules[failure_Failure, _] := failureOutcome["Failure", failure]
classifyRules[_, _] := outcome["Unexpected"]

(* The public names can have values of their own. Introduce the symbol only under a holding head. *)
readSymbol::usage = "readSymbol[name] reads the DownValues of a public name in the base environment."
readSymbol[name_String] := Replace[ToExpression[name, InputForm, HoldComplete], held : HoldComplete[symbol_Symbol] :>
	With[{count = Length[DownValues[symbol]]}, Append[
		Which[
			count === 0, outcome["NoDownValues"],
			rules, classifyRules[TypeTheoryFormalize[symbol, base, "Meaning" -> "Rules"], name],
			True, classifyReading[TypeTheoryFormalize[symbol, base], held]
		],
		"DownValues" -> count
	]]
]

(* Release the temporary stores on every outcome, including a guard interrupting the reading. *)
measureSymbol::usage = "measureSymbol[name] writes one bounded measurement to the ledger."
measureSymbol[name_String] := With[
	{measurement = AbsoluteTiming[WolframInstitute`TypeTheory`PackageScope`withStoreCleanup[
		TimeConstrained[MemoryConstrained[Quiet[readSymbol[name]], 2500000000, outcome["MemoryCapped"]], 30, outcome["TimedOut"]]
	]]},
	(* Write the JSON bytes directly. A text stream with the kernel's default encoding may replace
	   a Unicode type in a diagnostic by a Wolfram Language escape, which is invalid JSON. *)
	With[{stream = OpenAppend[ledger, BinaryFormat -> True], record = Join[<|"Name" -> name|>, Last[measurement], <|"Seconds" -> First[measurement]|>]},
		BinaryWrite[stream, Append[Normal[ExportByteArray[record, "RawJSON", "Compact" -> True]], 10], "Byte"];
		Close[stream];
		record["Kind"]
	]
]

kinds = Map[measureSymbol, selectedNames]
Print[Counts[kinds]]
Exit[If[FreeQ[kinds, "DefinitionRejected" | "Unexpected" | "NoTargetDeclaration"], 0, 2]]
