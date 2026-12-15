#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Collect small arithmetic claims from the tests of a trusted PureMath checkout.

       wolframscript -f scripts/collect_pure_math_statements.wls path/to/PureMath claims.wl [Tests/subdirectory] [--ranges]

   Every generated statement requests a proof, even when it asserts that a predicate is false.
   With --ranges collect only calls mapped or tabulated over short integer ranges.
   Supply the directory with PacletInfo.wl. The optional selector names a file or directory
   inside Tests, relative to the paclet directory. The output is input for --statements in
   formalize_pure_math.wls. Loading the package runs its initialization. Read the tests under
   hold, without running their setup, their function calls or their comparisons. *)

given = Rest[$ScriptCommandLine]
ranges = Last[given, None] === "--ranges"
arguments = If[ranges, Most[given], given]
If[! MemberQ[{2, 3}, Length[arguments]],
	Print["Expected a PureMath paclet directory, a new output file and optionally a directory or file under Tests."];
	Exit[1]
]
{directory, destination} = Map[ExpandFileName, Take[arguments, 2]]
If[FileExistsQ[destination], Print["The output already exists."]; Exit[1]]
tests = FileNameJoin[{directory, "Tests"}]
source = If[Length[arguments] === 2, tests, ExpandFileName[FileNameJoin[{directory, Last[arguments]}]]]
If[! FileExistsQ[source] || Take[FileNameSplit[source], UpTo[Length[FileNameSplit[tests]]]] =!= FileNameSplit[tests],
	Print["Select the Tests directory or a file or directory under it."];
	Exit[1]
]
files = Which[
	DirectoryQ[source], Sort[FileNames["*.wlt", source, Infinity]],
	FileExtension[source] === "wlt", {source},
	True, {}
]
If[files === {}, Print["No test files found."]; Exit[1]]

If[! FileExistsQ[FileNameJoin[{directory, "PacletInfo.wl"}]], Print["Expected a PureMath paclet directory."]; Exit[1]]
PacletDirectoryLoad[directory]
Needs["WolframInstitute`PureMath`"]
publicNames = Block[{$ContextPath = {"System`"}},
	AssociationMap[True &, Select[Names["WolframInstitute`PureMath`*"], StringCount[#, "`"] === 2 &]]
]

If[Length[publicNames] === 0, Print["Cannot load the public PureMath symbols."]; Exit[1]]

heldParts::usage = "heldParts[held] separates the arguments or list members of a held expression without evaluating them."
heldParts[held_HoldComplete] := Cases[held, item_ :> HoldComplete[item], {1}]

(* Accept only integers, literal fractions with a positive denominator and
   flat lists of these. In particular a compound with head Integer is no literal. *)
numberParts::usage = "numberParts[held] gives the integers in a literal number, or None."

numberParts[HoldComplete[n_Integer]] /; IntegerQ[Unevaluated[n]] := {n}
numberParts[HoldComplete[Power[d_Integer, -1]]] /; IntegerQ[Unevaluated[d]] && d > 0 := {1, d}
numberParts[HoldComplete[Verbatim[Times][n_Integer, Power[d_Integer, -1]]]] /;
	IntegerQ[Unevaluated[n]] && IntegerQ[Unevaluated[d]] && d > 0 := {n, d}
numberParts[_] := None

literalParts::usage = "literalParts[held] gives the integers in a literal number or list of numbers, or None."
literalParts[HoldComplete[{values___}]] := With[{parts = Map[numberParts, heldParts[HoldComplete[values]]]},
	If[AllTrue[parts, ListQ], Catenate[parts], None]
]
literalParts[held_] := numberParts[held]

literalCallQ::usage = "literalCallQ[held] tests for a direct call of a public name with literal arguments."
literalCallQ[HoldComplete[name_Symbol[inputs___]]] :=
	AtomQ[Unevaluated[name]] && KeyExistsQ[publicNames, Context[Unevaluated[name]] <> SymbolName[Unevaluated[name]]] &&
	AllTrue[heldParts[HoldComplete[inputs]], Function[input, ListQ[literalParts[input]]]]
literalCallQ[_] := False

(* Keep the original positions when a group has large and small calls. Check the
   shape of the whole group before applying the size limit to its members. *)
pairedValues::usage = "pairedValues[calls, values] pairs a list of calls with its expected results, or gives an empty list."
pairedValues[calls_List, values_List] := If[
	calls =!= {} && Length[calls] === Length[values] && AllTrue[calls, literalCallQ] &&
	AllTrue[values, Function[value, MatchQ[value, HoldComplete[True | False]] || ListQ[literalParts[value]]]],
	Transpose[{calls, values}],
	{}
]

(* The bounds must be literals before they can be used in arithmetic.
   Check the number of terms before constructing even a descending range. *)
boundedRange::usage = "boundedRange[held] gives at most thirty integer indices for a literal Range or Table iterator."

boundedRange[HoldComplete[n_Integer]] := boundedRange[HoldComplete[1, n, 1]]
boundedRange[HoldComplete[first_Integer, last_Integer]] := boundedRange[HoldComplete[first, last, 1]]
boundedRange[HoldComplete[first_Integer, last_Integer, step_Integer]] /;
	IntegerQ[Unevaluated[first]] && IntegerQ[Unevaluated[last]] && IntegerQ[Unevaluated[step]] &&
	step != 0 && 0 <= Quotient[last - first, step] < 30 := Range[first, last, step]
boundedRange[_] := {}

(* Substitute only for a whole argument. Do not evaluate the call, the
   iterator or any expression of the index in a test. *)
rangeCases::usage = "rangeCases[actual, expected] pairs calls on a literal range with the expected list."

rangeCases[HoldComplete[Map[name_Symbol, Range[bounds__]]], HoldComplete[{values___}]] :=
	pairedValues[Map[Function[i, HoldComplete[name[i]]], boundedRange[HoldComplete[bounds]]], heldParts[HoldComplete[values]]]
rangeCases[HoldComplete[Table[name_Symbol[inputs___], {index_Symbol, bounds__}]], HoldComplete[{values___}]] /;
	AtomQ[Unevaluated[index]] && Context[Unevaluated[index]] === $Context &&
	MemberQ[heldParts[HoldComplete[inputs]], HoldComplete[index]] && HoldComplete[name] =!= HoldComplete[index] :=
	pairedValues[Map[
		Function[i, Replace[HoldComplete[name[inputs]], HoldPattern[index] :> i, {2}]],
		boundedRange[HoldComplete[bounds]]
	], heldParts[HoldComplete[values]]]
rangeCases[_, _] := {}

testCases::usage = "testCases[actual, expected] collects the individual claims in a literal test."

testCases[HoldComplete[{calls___}], HoldComplete[{values___}]] :=
	pairedValues[heldParts[HoldComplete[calls]], heldParts[HoldComplete[values]]]
testCases[HoldComplete[Map[name_Symbol, {items___}]], HoldComplete[{values___}]] :=
	pairedValues[Replace[heldParts[HoldComplete[items]], HoldComplete[item_] :> HoldComplete[name[item]], {1}], heldParts[HoldComplete[values]]]
testCases[HoldComplete[Select[Range[n_Integer], name_Symbol]], selected : HoldComplete[{items___Integer}]] /;
	IntegerQ[Unevaluated[n]] && 1 <= n <= 30 && ListQ[literalParts[selected]] && Intersection[{items}, Range[n]] === {items} :=
	pairedValues[
		Map[Function[i, HoldComplete[name[i]]], Range[n]],
		Map[Function[i, If[MemberQ[{items}, i], HoldComplete[True], HoldComplete[False]]], Range[n]]
	]
testCases[actual_, expected_] := pairedValues[{actual}, {expected}]

sourceClaim::usage = "sourceClaim[id, call, result] gives a held statement for a call with at most twelve integer parts of magnitude at most fifty."
sourceClaim[id_, call : HoldComplete[name_Symbol[inputs___]], expected_] := With[
	{parts = Catenate[Map[literalParts, heldParts[HoldComplete[inputs]]]]},
	If[Length[parts] <= 12 && AllTrue[parts, Function[part, Abs[part] <= 50]],
		Replace[expected, {
			HoldComplete[True] :> HoldComplete[{id, {name}, name[inputs], "Proved"}],
			HoldComplete[False] :> HoldComplete[{id, {name}, ! name[inputs], "Proved"}],
			HoldComplete[value_] :> HoldComplete[{id, {name}, name[inputs] == value, "Proved"}]
		}],
		Nothing
	]
]

(* Exclude setup code and tests with other options, messages, custom comparisons
   or a surrounding scope. A trailing semicolon is harmless. *)
testClaims::usage = "testClaims[group, held] gives the statements of one top-level test and retains its identifier."

testClaims[group_, HoldComplete[CompoundExpression[test_, Null]]] := testClaims[group, HoldComplete[test]]
testClaims[group_, HoldComplete[VerificationTest[actual_, expected_, Rule[TestID, label_String]]]] /; StringQ[Unevaluated[label]] := With[
	{cases = If[ranges, rangeCases, testCases][HoldComplete[actual], HoldComplete[expected]],
		id = group <> "#" <> label,
		single = ! ranges && ! MatchQ[HoldComplete[actual], HoldComplete[_List | _Map | _Select]]},
	MapIndexed[Function[{pair, index}, sourceClaim[
		If[single, id, id <> "/" <> ToString[First[index]]], First[pair], Last[pair]
	]], cases]
]
testClaims[_, _] := {}

fileClaims::usage = "fileClaims[path] reads the claims in one test file and uses the path under Tests in their identifiers."

fileClaims[path_] := With[
	{group = FileNameJoin[Drop[FileNameSplit[path], Length[FileNameSplit[tests]]]],
	 expressions = ReadList[path, Hold[Expression]]},
	If[! ListQ[expressions], Print["Cannot read ", path]; Exit[1]];
	Catenate[Map[Function[expression, testClaims[StringDrop[group, -4], Apply[HoldComplete, expression]]], expressions]]
]

claims = Catenate[Map[fileClaims, files]]
If[claims === {}, Print["No supported examples found."]; Exit[1]]
identifiers = Replace[claims, HoldComplete[{id_String, _, _, "Proved"}] :> id, {1}]
If[! DuplicateFreeQ[identifiers], Print["Repeated example identifiers ", Keys[Select[Counts[identifiers], GreaterThan[1]]]]; Exit[1]]

(* Preserve contexts in the generated file, even if a symbol of another
   package shares a short name with PureMath. *)
claimText::usage = "claimText[held] writes the enclosed entry in input form with fully qualified function names."
claimText[held_HoldComplete] := Block[{$ContextPath = {"System`"}},
	StringDrop[StringDrop[ToString[held, InputForm, PageWidth -> Infinity], StringLength["HoldComplete["]], -1]
]

stream = OpenWrite[destination, CharacterEncoding -> "UTF8"]
If[Head[stream] =!= OutputStream, Print["Cannot write ", destination]; Exit[1]]
WriteString[stream, "{\n\t", StringRiffle[Map[claimText, claims], ",\n\t"], "\n}\n"]
Close[stream]
Print[Length[claims], " statements from ", Length[files], " test files inspected."]
