#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Measure the public Wolfram Language definitions of a PureMath checkout.

       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath output.jsonl [names.json] [--rules]
       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath forms.jsonl counts.json --arities
       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath proofs.jsonl examples.json --examples
       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath claims.jsonl queries.wl --statements
       wolframscript -f scripts/formalize_pure_math.wls path/to/PureMath matches.jsonl matches.wl --rule-examples

   The first argument is the directory containing PacletInfo.wl. The optional JSON file is a list of fully
   qualified public names, for repeating a comparison on exactly the same symbols. Each symbol starts from the
   same NumberTheory environment, without importing any hand declarations. The kernel checks the entire list
   returned for a definition. Keep separate the definitions which also brought in axioms, the opaque fallback
   axioms, and the symbols with no DownValues. Each reading has 30 seconds and 2.5 GB. A timeout is a measurement
   limit, never a failed translation. With --rules, measure the one-step expression rewrites independently.
   With --arities, pass an object mapping public names to the argument counts to read independently.
   With --examples, pass an object mapping public names to lists of argument tuples. It tries to
   prove each value on the specified arguments. With --statements, supply a trusted Wolfram Language list of
   {identifier, {functions}, statement} triples. A fourth field "Proved" or "Refuted" requires that direction.
   Each search has 30 seconds and each complete attempt 75 seconds.
   Both modes can call the package functions. Neither permits the reading to introduce an axiom.
   With --rule-examples each triple is {identifier, {symbol}, input -> {output}} for a one-step rewrite
   or {identifier, {symbol}, input -> {}} for no match. To check a rule for every expression x, write
   ForAll[{Typed[x, Expressions]}, input -> {output}] in the third position. List each bound variable once.
   Only rules without evaluator tests or new axioms qualify. A refutation is a mismatch in this mode.
   The paclet Wolfram/Kernel, or Wolfram/KernelCompiler as it was named before, must be installed or its directory
   given by KERNELCOMPILER_DIR. *)

given = Rest[$ScriptCommandLine]
rules = Last[given, None] === "--rules"
examples = Last[given, None] === "--examples"
arities = Last[given, None] === "--arities"
ruleExamples = Last[given, None] === "--rule-examples"
statements = Last[given, None] === "--statements" || ruleExamples
arguments = If[rules || examples || arities || statements, Most[given], given]
If[! MemberQ[{2, 3}, Length[arguments]] || ((examples || arities || statements) && Length[arguments] =!= 3),
	Print["Expected a PureMath paclet directory and a new output file, followed by [names.json] [--rules], counts.json --arities, examples.json --examples, queries.wl --statements or matches.wl --rule-examples."];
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

(* Read the specification under HoldComplete. In particular a closed predicate
   must reach the prover as written, even when it would evaluate immediately. *)
statementName::usage = "statementName[request] gives the fully qualified public name in a held request."

statementName[HoldComplete[Typed[symbol_Symbol, _]]] := statementName[HoldComplete[symbol]]
statementName[HoldComplete[symbol_Symbol]] := Context[Unevaluated[symbol]] <> SymbolName[Unevaluated[symbol]]

statementEntry::usage = "statementEntry[held] reads a held triple and an optional expected direction, without evaluating the claim."

statementEntry[HoldComplete[{id_String, {requests : (_Symbol | Typed[_Symbol, _]) ..}, statement_}]] /; StringQ[Unevaluated[id]] := With[
	{functions = Cases[HoldComplete[requests], request_ :> HoldComplete[request], {1}]},
	<|"Id" -> id, "Functions" -> Map[statementName, functions], "Requests" -> functions, "Statement" -> HoldComplete[statement]|>
]
statementEntry[HoldComplete[{id_, functions_, statement_, expected : "Proved" | "Refuted"}]] /; ! ruleExamples :=
	Replace[statementEntry[HoldComplete[{id, functions, statement}]], entry_Association :> Append[entry, "ExpectedStatus" -> expected]]
statementEntry[_] := None

statementEntries::usage = "statementEntries[file] reads named statements with their required functions held."

statementEntries[file_String] := With[{source = Quiet[Import[file, "Text"]]},
	{held = If[StringQ[source], Quiet[ToExpression["(" <> source <> "\n)", InputForm, HoldComplete]], $Failed]},
	With[{entries = If[MatchQ[held, HoldComplete[{__List}]], Cases[held, row_ :> statementEntry[HoldComplete[row]], {2}], {}]},
		If[ entries === {} || ! AllTrue[entries, AssociationQ],
			Print["Expected {identifier, {functions}, statement} entries with one or more symbols or typed symbols. Only --statements accepts a fourth field of \"Proved\" or \"Refuted\"."];
			Exit[1]
		];
		If[ ! DuplicateFreeQ[Lookup[entries, "Id"]] || MemberQ[Lookup[entries, "Id"], ""] || ! AllTrue[Lookup[entries, "Functions"], DuplicateFreeQ],
			Print["Use distinct nonempty identifiers and request each function once per statement."];
			Exit[1]
		];
		entries
	]
]

selection = Which[
	statements, statementEntries[Last[arguments]],
	Length[arguments] === 3, Import[Last[arguments], "RawJSON"],
	True, publicNames
]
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
selectedNames = Which[
	statements, DeleteDuplicates[Catenate[Lookup[selection, "Functions"]]],
	examples || arities, Keys[selection],
	True, selection
]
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
(* the check above has loaded the compiler, from the paclet whose name and version are printed *)
compilerPaclet = WolframInstitute`TypeTheory`PackageScope`kernelCompilerPaclet[]
Print[{$Version, PacletObject["WolframInstitute/PureMath"]["Version"], PacletObject["WolframInstitute/TypeTheory"]["Version"],
	PacletObject[compilerPaclet]["Version"], WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ[]}]
Print["The compiler is read from the paclet ", compilerPaclet, "."]
Print[Length[selectedNames], " of ", Length[publicNames], " public names, ", Length[base], " constants."]
If[rules, Print["Measuring one-step rewrites of expressions."]]
If[arities, Print["Reading ", Total[Length /@ Values[selection]], " forms at the specified argument counts."]]
If[examples, Print["Checking proofs of ", Total[Length /@ Values[selection]], " concrete calls against their Wolfram Language values."]]
If[statements, Print["Checking ", Length[selection], If[ruleExamples, " one-step rewrites.", " statements against shared definitions."]]]

outcome::usage = "outcome[kind, tag, reason] records the reading and its diagnostic."
outcome[kind_String, tag_String : "", reason_String : ""] := <|"Kind" -> kind, "Tag" -> tag, "Reason" -> StringTake[reason, UpTo[600]]|>

failureOutcome::usage = "failureOutcome[kind, failure] records the failure of a reading or a kernel check."
failureOutcome[kind_String, failure_Failure] := Join[
	outcome[kind, ToString[First[failure]], Replace[failure["Message"], Except[_String] -> ""]],
	KeyTake[Last[failure], "FixedArities"],
	Replace[Lookup[Last[failure], "Cause", None], {cause_Failure :> <|"Cause" -> ToString[First[cause]]|>, _ -> <||>}]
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
		If[! rules && count > 0,
			classifyReading[TypeTheoryFormalize[symbol, base, "Arity" -> arity], held],
			With[{tables = <|
				"DownValues" -> count, "SubValues" -> Length[SubValues[symbol]],
				"OwnValues" -> Length[OwnValues[symbol]], "UpValues" -> Length[UpValues[symbol]]
			|>}, {nonempty = Select[tables, Positive]},
				If[rules && Length[nonempty] > 0,
					With[{source = First[Keys[nonempty]]}, Join[
						classifyRules[TypeTheoryFormalize[symbol, base, "Meaning" -> "Rules"], name, source],
						<|"RuleSource" -> source, "Rules" -> tables[source]|>
					]],
					Join[outcome["NoDownValues"], KeyDrop[tables, "DownValues"]]
				]
			]
		],
		"DownValues" -> count
	]]
]

(* A closed example of a predicate must prove the correct polarity. Values must agree by
   computation. Check the resulting proof again by admitting it as a theorem in the same environment. *)
checkedExample::usage = "checkedExample[proof, environment, statement] checks the proof of the specified statement as a theorem."
checkedExample[proof_TypeTheoryProof, environment_, HoldComplete[statement_]] := If[ proof["Goals"] === {},
	Replace[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["sampleCheck", statement, proof]}], {
		_TypeTheoryEnvironment :> outcome["Checked"],
		failure_Failure :> failureOutcome["ProofRejected", failure],
		_ :> outcome["Unexpected"]
	}],
	outcome["OpenGoals"]
]
checkedExample[failure_Failure, _, _] := failureOutcome["ProofFailed", failure]
checkedExample[_, _, _] := outcome["Unexpected"]

proveValue::usage = "proveValue[statement, environment, tactic] proves a concrete value or predicate with the given tactic."

proveValue[held : HoldComplete[statement_], environment_, tactic_String] :=
	checkedExample[TypeTheoryProof[statement, environment, {tactic}], environment, held]

(* A list can compute to the same entries with different representatives
   of a quotient. Check equality of those entries by the decision for lists
   when reflexivity alone cannot prove the original equation. *)
proveListValue::usage = "proveListValue[statement, environment] checks a computed list by reflexivity or by deciding its equality."

proveListValue[statement_HoldComplete, environment_] := Replace[
	proveValue[statement, environment, "Reflexivity"], {
		result_Association /; result["Kind"] === "ProofFailed" && result["Tag"] === "NotReflexive" :>
			proveValue[statement, environment, "Decide"]
	}
]

proveExample::usage = "proveExample[name, arguments, environment] compares one concrete call with its value in the running package."
proveExample[HoldComplete[symbol_Symbol], arguments_List, environment_] := Replace[arguments, {values___} :> With[
	{answer = symbol[values]},
	Append[Which[
		answer === True, proveValue[HoldComplete[symbol[values]], environment, "Decide"],
		answer === False, proveValue[HoldComplete[! symbol[values]], environment, "Decide"],
		MatchQ[answer, _Integer | _Rational], proveValue[HoldComplete[symbol[values] == answer], environment, "Decide"],
		MatchQ[answer, {(_Integer | _Rational) ...} | {{(_Integer | _Rational) ...} ...}],
			proveListValue[HoldComplete[symbol[values] == answer], environment],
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

(* Inspect calls under HoldComplete. A bare name, or calls at different arities,
   do not select a definition. A failed selection can still have an ordinary
   reading, for instance when a pattern accepts any number of arguments. *)
statementArity::usage = "statementArity[request, statement] gives the number of arguments in a direct call if all such calls agree."

statementArity[HoldComplete[Typed[symbol_Symbol, _]], statement_] := statementArity[HoldComplete[symbol], statement]
statementArity[HoldComplete[symbol_Symbol], statement_HoldComplete] := With[
	{calls = Cases[statement, HoldPattern[symbol[arguments___]] :> Length[HoldComplete[arguments]], {1, Infinity}, Heads -> True]},
	If[Length[calls] === Count[statement, Verbatim[symbol], {1, Infinity}, Heads -> True],
		Replace[DeleteDuplicates[calls], {{count_Integer} :> count, _ -> Automatic}],
		Automatic
	]
]

statementReading::usage = "statementReading[request, statement, environment] gives the declarations and the arity, if selected by the calls in the statement."

statementReading[request : HoldComplete[function_], statement_, environment_] := With[
	{arity = statementArity[request, statement]},
	{fixed = If[IntegerQ[arity], TypeTheoryFormalize[function, environment, "Arity" -> arity], None]},
	If[MatchQ[fixed, {__TypeTheoryDefinition}], {fixed, arity}, {TypeTheoryFormalize[function, environment], Automatic}]
]

(* Share helpers only within one statement. Keep the requested type explicit when
   it matters and never silently use an earlier helper at a different type. *)
extendReading::usage = "extendReading[state, request, statement] adds the requested definition and its helpers if the kernel accepts them without new axioms."

extendReading[state_Association, request_HoldComplete, statement_] := With[
	{name = statementName[request], environment = state["Environment"]},
	Which[
		MemberQ[state["Names"], name], If[ MatchQ[request, HoldComplete[_Symbol]],
			state,
			Throw[Append[outcome["AlreadyDeclared", "", "Put a typed request before the functions that use it."], "Function" -> name], extendReading]
		],
		True, With[{reading = statementReading[request, statement, environment]},
			{declarations = First[reading], arity = Last[reading]},
			{names = Cases[declarations, TypeTheoryDefinition[symbol_, ___] :> dependencyName[HoldComplete[symbol]]]},
			Which[
				FailureQ[declarations], Throw[Append[failureOutcome["ReadingFailed", declarations], "Function" -> name], extendReading],
				! ListQ[declarations], Throw[outcome["Unexpected"], extendReading],
				! FreeQ[declarations, _TypeTheoryAxiom], Throw[Join[outcome["Axioms"],
					<|"Function" -> name, "AxiomDetails" -> axiomDetails[declarations]|>], extendReading],
				! MemberQ[names, name], Throw[Append[outcome["NoTargetDeclaration"], "Function" -> name], extendReading],
				True, Replace[TypeTheoryEnvironment[environment, declarations], {
					next_TypeTheoryEnvironment :> <|
						"Environment" -> next, "Names" -> Join[state["Names"], names],
						"SelectedArities" -> If[IntegerQ[arity], Append[state["SelectedArities"], name -> arity], state["SelectedArities"]]
					|>,
					failure_Failure :> Throw[failureOutcome["DefinitionRejected", failure], extendReading],
					_ :> Throw[outcome["Unexpected"], extendReading]
				}]
			]
		]
	]
]

(* A witness can be a term without a JSON encoding. Keep integers and lists
   of integers as data, and give any other term in input form. *)
reportedValue::usage = "reportedValue[result] gives a JSON value for a counterexample or witness."

reportedValue[None] := Null
reportedValue[values_Association] := Map[reportedValue, values]
reportedValue[values_List] := Map[reportedValue, values]
reportedValue[value : (_Integer | _String | True | False)] := value
reportedValue[value_] := ToString[value, InputForm]

(* The search status and the independent check are separate. Check the original
   proposition or its negation explicitly, including the direction of a refutation. *)
statementOutcome::usage = "statementOutcome[report, statement, environment] checks a returned proof against the requested statement in the same environment."

statementOutcome[report_Association, held : HoldComplete[statement_], environment_] := With[
	{status = Lookup[report, "Status", "Unknown"], proof = Lookup[report, "Proof", None]},
	Join[
		Which[
			status === "Proved", checkedExample[proof, environment, held],
			status === "Refuted", checkedExample[proof, environment, HoldComplete[! statement]],
			FailureQ[Lookup[report, "Failure", None]], failureOutcome["SearchFailed", report["Failure"]],
			True, outcome["Open"]
		],
		<|"Status" -> status, "Method" -> Lookup[report, "Method", ""],
			"Counterexample" -> reportedValue[Lookup[report, "Counterexample", None]],
			"Witness" -> reportedValue[Lookup[report, "Witness", None]],
			"ProofAxioms" -> Replace[Lookup[report, "Axioms", None], {names_Association :> reportedValue[Keys[names]], _ -> Null}],
			"Evidence" -> Lookup[Lookup[report, "Details", <||>], "Evidence", Null],
			"Constructive" -> Replace[Lookup[report, "Constructive", None], None -> Null]|>
	]
]
statementOutcome[failure_Failure, _, _] := failureOutcome["SearchFailed", failure]
statementOutcome[_, _, _] := outcome["Unexpected"]

(* A one-step rewrite compares quoted expressions. A singleton list
   specifies a match, and {} means that no left side should match. In
   a universal example only the bound variables stand for expressions.
   Construct each surrounding call without evaluating its head or parts. *)
rewriteArgument::usage = "rewriteArgument[expression, variables] quotes a held expression, leaving the listed variables free in the constructed term."

rewriteArgument[HoldComplete[head_[arguments___]], variables : {__}] := With[
	{parts = Cases[HoldComplete[head, arguments], part_ :> HoldComplete[part]]},
	Replace[Apply[Join, Map[Function[part, rewriteArgument[part, variables]], parts]],
		HoldComplete[pieces__] :> HoldComplete[Construct[pieces]]]
]
rewriteArgument[held : HoldComplete[value_], variables_List] := If[MemberQ[variables, held], held, HoldComplete[Unevaluated[value]]]

rewriteResult::usage = "rewriteResult[expected, variables] gives the matching function's expected result for a one-step example."

rewriteResult[HoldComplete[{}], _] := HoldComplete[Typed["none", OptionType[Expressions]]]
rewriteResult[HoldComplete[{value_}], variables_] := Replace[rewriteArgument[HoldComplete[value], variables],
	HoldComplete[result_] :> HoldComplete["some"[result]]]

(* A refutation can settle a question in the statement survey. A
   rewrite example promises a particular result, so a refutation is a
   mismatch even when the proof of the negation checks. *)
rewriteReport::usage = "rewriteReport[statement, environment] tests a proposed rewrite and reports a checked refutation as a mismatch."

rewriteReport[held : HoldComplete[statement_], environment_] := Replace[
	statementOutcome[TypeTheoryProofReport[statement, environment, TimeConstraint -> 12, ProgressReporting -> False], held, environment], {
		row : KeyValuePattern[{"Kind" -> "Checked", "Status" -> "Refuted"}] :>
			Join[row, outcome["RewriteMismatch", "Result", "The checked proof rules out the expected one-step result."]]
	}
]

(* A concrete match normally closes by computation. A failed
   conversion alone says nothing about the negation. *)
concreteRewrite::usage = "concreteRewrite[statement, environment] compares a fixed result by computation and looks for a proof if that fails."

concreteRewrite[statement_HoldComplete, environment_] := Replace[proveValue[statement, environment, "Reflexivity"], {
	failure : KeyValuePattern[{"Kind" -> "ProofFailed", "Tag" -> "NotReflexive"}] :>
		Replace[rewriteReport[statement, environment], {
			row : KeyValuePattern["Kind" -> ("Checked" | "RewriteMismatch")] :> row,
			_ -> failure
		}]
}]

proveRewrite::usage = "proveRewrite[name, binders, input, result, environment] checks a one-step rewrite at fixed inputs or for all quoted arguments."

proveRewrite[name_String, binders : HoldComplete[parameters___], input_, result_, environment_] := With[
	{variables = Cases[binders, Typed[variable_Symbol, Expressions] :> HoldComplete[variable]]},
	If[ ! DuplicateFreeQ[variables],
		outcome["BadRewriteExample"],
		Replace[{rewriteArgument[input, variables], rewriteResult[result, variables]}, {
			{HoldComplete[expression_], HoldComplete[expected_]} :> If[ variables === {},
				concreteRewrite[HoldComplete[name[expression] == expected], environment],
				rewriteReport[HoldComplete[ForAll[{parameters}, name[expression] == expected]], environment]
			]
		}]
	]
]

readRewrite::usage = "readRewrite[functions, rule] checks a held expression against a structural rewrite and its expected result, optionally for all values of expression variables."

readRewrite[functions_, rule : HoldComplete[Rule[_, {} | {_}]]] := readRewrite[functions, HoldComplete[], rule]
readRewrite[functions_, HoldComplete[ForAll[{parameters : Typed[_Symbol, Expressions] ..}, rule : Rule[_, {} | {_}]]]] :=
	readRewrite[functions, HoldComplete[parameters], HoldComplete[rule]]

readRewrite[{HoldComplete[symbol_Symbol]}, binders_HoldComplete, HoldComplete[Rule[input_, result : {} | {_}]]] := Replace[
	TypeTheoryFormalize[symbol, base, "Meaning" -> "Rules"], {
		declarations : {___, TypeTheoryDefinition[name_String, _]} :> Join[
			Which[
				! FreeQ[declarations, _TypeTheoryAxiom], outcome["AuxiliaryAxioms"],
				! FreeQ[declarations, ExpressionEvaluate], outcome["EvaluatorTests"],
				True, Replace[TypeTheoryEnvironment[base, declarations], {
					environment_TypeTheoryEnvironment :> proveRewrite[name, binders, HoldComplete[input], HoldComplete[result], environment],
					failure_Failure :> failureOutcome["DefinitionRejected", failure],
					_ -> outcome["Unexpected"]
				}]
			],
			<|"Rewrite" -> name, "ExpectedMatch" -> (HoldComplete[result] =!= HoldComplete[{}])|>,
			If[Length[binders] === 0, <||>, <|"ExpressionVariables" -> Length[binders]|>]
		],
		failure_Failure :> failureOutcome["Failure", failure],
		_ -> outcome["NoTargetDeclaration"]
	}
]
readRewrite[_, _] := outcome["BadRewriteExample"]
readRewrite[_, _, _] := outcome["BadRewriteExample"]

readStatement::usage = "readStatement[requests, statement] reads the required functions in order and asks for a checked proof or refutation."

readStatement[functions_List, held : HoldComplete[statement_]] := Catch[
	With[{reading = Fold[
		Function[{state, request}, extendReading[state, request, held]],
		<|"Environment" -> base, "Names" -> {}, "SelectedArities" -> <||>|>, functions
	]},
		{environment = reading["Environment"]},
		Join[statementOutcome[
			TypeTheoryProofReport[statement, environment, TimeConstraint -> 30, ProgressReporting -> False],
			held, environment
		], KeyTake[reading, {"SelectedArities"}], <|"Declarations" -> reading["Names"]|>]
	],
	extendReading
]

(* Release temporary stores on every outcome, including an interrupted attempt. *)
measure::usage = "measure[description, reading, seconds] writes a bounded reading to the ledger and gives its outcome."
SetAttributes[measure, HoldRest]

measure[description_Association, reading_, seconds_Integer] := With[
	{measurement = AbsoluteTiming[WolframInstitute`TypeTheory`PackageScope`withStoreCleanup[
		TimeConstrained[MemoryConstrained[Quiet[reading], 2500000000, outcome["MemoryCapped"]], seconds, outcome["TimedOut"]]
	]]},
	(* A text stream with the kernel's default encoding may replace Unicode in a diagnostic
	   by a Wolfram Language escape, which is invalid JSON. Write the JSON bytes directly. *)
	With[{record = Join[description, Last[measurement], <|"Seconds" -> First[measurement]|>]},
		{bytes = ExportByteArray[record, "RawJSON", "Compact" -> True]},
		If[Head[bytes] =!= ByteArray, Print["Cannot encode the result for ", description]; Exit[3]];
		With[{stream = OpenAppend[ledger, BinaryFormat -> True]},
			BinaryWrite[stream, Append[Normal[bytes], 10], "Byte"];
			Close[stream]
		];
		record["Kind"]
	]
]

measureSymbol::usage = "measureSymbol[name] writes one bounded reading to the ledger. A second argument specifies an argument count or the arguments of a concrete example."

measureSymbol[name_String, inputs_ : Automatic] := measure[
	Join[<|"Name" -> name|>, Which[
		examples, <|"Arguments" -> inputs, "Arity" -> Length[inputs]|>,
		arities, <|"Arity" -> inputs|>,
		True, <||>
	]],
	If[examples, readExample[name, inputs], readSymbol[name, inputs]],
	30
]

(* The expected direction never reaches proof search. Only a theorem
   accepted at the exact statement or its negation can contradict it.
   Keep the actual status, counterexample and dependencies in the row. *)
checkedDirection::usage = "checkedDirection[record, expected] flags a checked theorem in the opposite direction to the one requested."

checkedDirection[record_Association, expected_] := If[
	StringQ[expected] && record["Kind"] === "Checked" && record["Status"] =!= expected,
	Join[record, outcome["ContraryProof", "Direction", "The checked proof gives the opposite answer to the expected status."]],
	record
]

kinds = Which[
	statements, Map[Function[entry, measure[
		Join[KeyTake[entry, {"Id", "Functions", "ExpectedStatus"}], <|
			"Requests" -> Map[Function[held, ToString[held, InputForm]], entry["Requests"]],
			"Statement" -> ToString[entry["Statement"], InputForm]
		|>],
		If[ruleExamples, readRewrite[entry["Requests"], entry["Statement"]],
			checkedDirection[readStatement[entry["Requests"], entry["Statement"]], Lookup[entry, "ExpectedStatus", None]]
		],
		75
	]], selection],
	examples || arities, Catenate[KeyValueMap[Function[{name, cases}, Map[Function[inputs, measureSymbol[name, inputs]], cases]], selection]],
	True, Map[measureSymbol, selectedNames]
]
Print[Counts[kinds]]
passed = If[examples || statements, AllTrue[kinds, # === "Checked" &], FreeQ[kinds, "DefinitionRejected" | "Unexpected" | "NoTargetDeclaration"]]
Exit[If[passed, 0, 2]]
