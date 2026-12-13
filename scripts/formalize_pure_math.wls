#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Measure the public Wolfram Language definitions of a PureMath checkout.

       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath output.jsonl [names.json] [--rules]
       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath forms.jsonl counts.json --arities
       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath proofs.jsonl examples.json --examples

   The first argument is the directory containing PacletInfo.wl. The optional JSON file is a list of fully
   qualified public names, for repeating a comparison on exactly the same symbols. Each symbol starts from the
   same NumberTheory environment, without importing any hand declarations. The kernel checks the entire list
   returned for a definition. Keep separate the definitions which also brought in axioms, the opaque fallback
   axioms, and the symbols with no DownValues. Each reading has 30 seconds and 2.5 GB. A timeout is a measurement
   limit, never a failed translation. With --rules, measure the one-step expression rewrites independently.
   With --arities, pass an object mapping public names to the argument counts to read independently.
   With --examples, pass an object mapping public names to lists of argument tuples. Only this mode calls the
   functions. It tries to prove each value on the specified arguments, never using a new axiom.
   The paclet Wolfram/KernelCompiler must be installed or its directory given by KERNELCOMPILER_DIR. *)

given = Rest[$ScriptCommandLine]
rules = Last[given, None] === "--rules"
examples = Last[given, None] === "--examples"
arities = Last[given, None] === "--arities"
arguments = If[rules || examples || arities, Most[given], given]
If[! MemberQ[{2, 3}, Length[arguments]] || ((examples || arities) && Length[arguments] =!= 3),
	Print["Expected a PureMath paclet directory and a new output file, followed by [names.json] [--rules], counts.json --arities or examples.json --examples."];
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
selection = If[Length[arguments] === 3, Import[Last[arguments], "RawJSON"], publicNames]
If[examples && ! (AssociationQ[selection] && AllTrue[Values[selection], MatchQ[{{(_Integer | {___Integer}) ...} ..}]]),
	Print["Expected an object mapping public names to nonempty lists of argument lists. Arguments must be integers or lists of integers."];
	Exit[1]
]
If[arities && ! (AssociationQ[selection] && AllTrue[Values[selection], Function[counts,
	MatchQ[counts, {(_Integer?NonNegative) ..}] && DuplicateFreeQ[counts]
]]),
	Print["Expected an object mapping public names to nonempty lists of distinct nonnegative argument counts."];
	Exit[1]
]
selectedNames = If[examples || arities, Keys[selection], selection]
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
If[arities, Print["Reading ", Total[Length /@ Values[selection]], " forms at the specified argument counts."]]
If[examples, Print["Checking proofs of ", Total[Length /@ Values[selection]], " concrete calls against their Wolfram Language values."]]

outcome::usage = "outcome[kind, tag, reason] records the reading and its diagnostic."
outcome[kind_String, tag_String : "", reason_String : ""] := <|"Kind" -> kind, "Tag" -> tag, "Reason" -> StringTake[reason, UpTo[600]]|>

failureOutcome::usage = "failureOutcome[kind, failure] records the failure of a reading or a kernel check."
failureOutcome[kind_String, failure_Failure] := Join[
	outcome[kind, ToString[First[failure]], Replace[failure["Message"], Except[_String] -> ""]],
	KeyTake[Last[failure], "FixedArities"]
]

(* Keep the original reading of every opaque helper. A short name alone can refer to
   unrelated definitions in two fields. Neither a symbol nor its implementation is evaluated. *)
dependencyName::usage = "dependencyName[name] gives a constant's full name while keeping a symbol held."
dependencyName[HoldComplete[symbol_Symbol]] := Context[Unevaluated[symbol]] <> SymbolName[Unevaluated[symbol]]
dependencyName[HoldComplete[name_String]] := name
dependencyName[other_] := ToString[other, InputForm]

axiomDetails::usage = "axiomDetails[declarations] lists the axioms a reading adds and the reasons where supplied."
axiomDetails[declarations_List] := Cases[declarations, axiom : TypeTheoryAxiom[name_, ___] :> With[
	{note = Replace[axiom, {TypeTheoryAxiom[___, "Annotation" -> record_Association, ___] :> record, _ -> <||>}]},
	<|
		"Name" -> dependencyName[HoldComplete[name]],
		"Tag" -> Lookup[note, "NotRead", ""],
		"Reason" -> StringTake[Lookup[note, "Message", ""], UpTo[600]]
	|>
]]

(* Only the target counts, even when one of the symbols that it calls was successfully defined. *)
classifyReading::usage = "classifyReading[declarations, name] checks a definition of the held name and counts the axioms it brings in."
classifyReading[declarations_List, held_HoldComplete] := Replace[
	SelectFirst[declarations, MatchQ[#, (TypeTheoryDefinition | TypeTheoryAxiom)[name_, ___] /; HoldComplete[name] === held] &],
	{
		_TypeTheoryDefinition :> Replace[TypeTheoryEnvironment[base, declarations], {
			_TypeTheoryEnvironment :> With[{details = axiomDetails[declarations]},
				Join[outcome["Definition"], <|"AuxiliaryAxioms" -> Length[details], "AxiomDetails" -> details|>]
			],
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
classifyRules::usage = "classifyRules[declarations, name, source] checks the named rewrite for the chosen value table."
classifyRules[declarations_List, name_String, source_String] := With[{target = source <> "[" <> Last[StringSplit[name, "`"]] <> "]"},
	If[ MatchQ[declarations, {___, TypeTheoryDefinition[target, _]}],
		Join[outcome["RuleDefinition"], <|
			"EvaluatorTests" -> ! FreeQ[declarations, ExpressionEvaluate],
			"AuxiliaryAxioms" -> Count[declarations, _TypeTheoryAxiom]
		|>],
		outcome["NoTargetDeclaration"]
	]
]
classifyRules[failure_Failure, _, _] := failureOutcome["Failure", failure]
classifyRules[_, _, _] := outcome["Unexpected"]

(* The public names can have values of their own. Introduce the symbol only under a holding head. *)
readSymbol::usage = "readSymbol[name, arity] reads a public name at the given arity in the base environment and records the value table used by a rewrite."
readSymbol[name_String, arity_] := Replace[ToExpression[name, InputForm, HoldComplete], held : HoldComplete[symbol_Symbol] :>
	With[{count = Length[DownValues[symbol]]}, Append[
		Which[
			rules && (count > 0 || SubValues[symbol] =!= {}), With[{source = If[count > 0, "DownValues", "SubValues"]},
				Join[
					classifyRules[TypeTheoryFormalize[symbol, base, "Meaning" -> "Rules"], name, source],
					<|"RuleSource" -> source, "Rules" -> If[count > 0, count, Length[SubValues[symbol]]]|>
				]
			],
			count === 0, Join[outcome["NoDownValues"], <|
				"OwnValues" -> Length[OwnValues[symbol]],
				"SubValues" -> Length[SubValues[symbol]],
				"UpValues" -> Length[UpValues[symbol]]
			|>],
			True, classifyReading[TypeTheoryFormalize[symbol, base, "Arity" -> arity], held]
		],
		"DownValues" -> count
	]]
]

(* A closed example of a predicate must prove the correct polarity. Values must agree by
   computation. Check the resulting proof again by admitting it as a theorem in the same environment. *)
checkedExample::usage = "checkedExample[proof, environment] tests a closed proof by adding a theorem to the environment."
checkedExample[proof_TypeTheoryProof, environment_] := If[ proof["Goals"] === {},
	Replace[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["sampleCheck", proof]}], {
		_TypeTheoryEnvironment :> outcome["Checked"],
		failure_Failure :> failureOutcome["ProofRejected", failure],
		_ :> outcome["Unexpected"]
	}],
	outcome["OpenGoals"]
]
checkedExample[failure_Failure, _] := failureOutcome["ProofFailed", failure]
checkedExample[_, _] := outcome["Unexpected"]

proveExample::usage = "proveExample[name, arguments, environment] compares one concrete call with its value in the running package."
proveExample[HoldComplete[symbol_Symbol], arguments_List, environment_] := Replace[arguments, {values___} :> With[
	{answer = symbol[values]},
	Append[Which[
		answer === True, checkedExample[TypeTheoryProof[symbol[values], environment, {"Decide"}], environment],
		answer === False, checkedExample[TypeTheoryProof[! symbol[values], environment, {"Decide"}], environment],
		MatchQ[answer, _Integer | _Rational], checkedExample[TypeTheoryProof[symbol[values] == answer, environment, {"Decide"}], environment],
		MatchQ[answer, {___Integer}], checkedExample[TypeTheoryProof[symbol[values] == answer, environment, {"Reflexivity"}], environment],
		True, outcome["UnsupportedResult"]
	], "Value" -> StringTake[ToString[answer, InputForm], UpTo[300]]]
]]

(* Read the very arity being used. Keep the symbol held until its definition and all helpers check.
   Refuse an opaque implementation even if it would return the expected value at these arguments. *)
readExample::usage = "readExample[name, arguments] checks one fixed-arity definition and proves a concrete example using it."
readExample[name_String, arguments_List] := Replace[ToExpression[name, InputForm, HoldComplete], held : HoldComplete[symbol_Symbol] :>
	With[{declarations = TypeTheoryFormalize[symbol, base, "Arity" -> Length[arguments]]},
		Which[
			! MatchQ[declarations, {___, TypeTheoryDefinition[symbol, _]}], classifyReading[declarations, held],
			! FreeQ[declarations, _TypeTheoryAxiom], With[{details = axiomDetails[declarations]},
				Join[outcome["AuxiliaryAxioms"], <|"Count" -> Length[details], "AxiomDetails" -> details|>]
			],
			True, Replace[TypeTheoryEnvironment[base, declarations], {
				environment_TypeTheoryEnvironment :> proveExample[held, arguments, environment],
				failure_Failure :> failureOutcome["DefinitionRejected", failure],
				_ :> outcome["Unexpected"]
			}]
		]
	]
]

(* Release the temporary stores on every outcome, including a guard interrupting the reading. *)
measureSymbol::usage = "measureSymbol[name] writes one bounded reading to the ledger. A second argument specifies an argument count or the arguments of a concrete example."
measureSymbol[name_String, inputs_ : Automatic] := With[
	{measurement = AbsoluteTiming[WolframInstitute`TypeTheory`PackageScope`withStoreCleanup[
		TimeConstrained[MemoryConstrained[
			Quiet[If[examples, readExample[name, inputs], readSymbol[name, inputs]]],
			2500000000, outcome["MemoryCapped"]
		], 30, outcome["TimedOut"]]
	]]},
	(* Write the JSON bytes directly. A text stream with the kernel's default encoding may replace
	   a Unicode type in a diagnostic by a Wolfram Language escape, which is invalid JSON. *)
	With[{stream = OpenAppend[ledger, BinaryFormat -> True], record = Join[
		<|"Name" -> name|>,
		Which[
			examples, <|"Arguments" -> inputs, "Arity" -> Length[inputs]|>,
			arities, <|"Arity" -> inputs|>,
			True, <||>
		],
		Last[measurement], <|"Seconds" -> First[measurement]|>
	]},
		BinaryWrite[stream, Append[Normal[ExportByteArray[record, "RawJSON", "Compact" -> True]], 10], "Byte"];
		Close[stream];
		record["Kind"]
	]
]

kinds = If[examples || arities,
	Catenate[KeyValueMap[Function[{name, cases}, Map[Function[inputs, measureSymbol[name, inputs]], cases]], selection]],
	Map[measureSymbol, selectedNames]
]
Print[Counts[kinds]]
passed = If[examples, AllTrue[kinds, # === "Checked" &], FreeQ[kinds, "DefinitionRejected" | "Unexpected" | "NoTargetDeclaration"]]
Exit[If[passed, 0, 2]]
