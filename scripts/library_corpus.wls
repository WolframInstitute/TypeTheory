#!/usr/bin/env wolframscript
(* ::Package:: *)

(* The library's theorems as a corpus for a first-order prover: each theorem of "Integers", "Rationals" and
   "NumberTheory", given to TypeTheoryDetermine in the environment of the declarations before it, with TimeConstraint 30
   and 3 GB, and for each its statement, the status and time of the search, and what its proof in the library uses: the
   earlier declarations it cites and the tactics of its script by their names and counts. The theorems that
   TypeTheoryDetermine does not prove alone are those a prover has to find the cited premises for. One JSON line per
   theorem goes to the file given:

       wolframscript -f scripts/library_corpus.wls [file]

   The file is benchmarks/superfunctions/library-corpus.jsonl by default. A run took 25 to 40 minutes on one CPU of
   the pod at 0.4 of its time, by the pod's load, and a theorem whose search takes close to the 30 s can change its
   status between runs: 4 of 284 did between two runs at the same code. It needs the paclet Wolfram/Kernel, or
   Wolfram/KernelCompiler as it was named before, installed or in the directory KERNELCOMPILER_DIR names. *)

Replace[Environment["KERNELCOMPILER_DIR"], directory_String /; DirectoryQ[directory] :> PacletDirectoryLoad[directory]]

PacletDirectoryLoad[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]]

Needs["WolframInstitute`TypeTheory`"]

$ProgressReporting = False

corpusFile = Replace[Rest[$ScriptCommandLine], {
	{file_String, ___} :> file,
	_ :> FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "benchmarks", "superfunctions", "library-corpus.jsonl"}]
}]

libraryPrivate[library_String, name_String] := ToExpression["WolframInstitute`TypeTheory`Library`" <> library <> "`Private`" <> name]

(* each library: the environment it extends, its declarations in order, the head of its theorems proved by scripts, and
   the function that adds a declaration to an environment *)
libraries = {
	<|
		"Name" -> "Integers",
		"Base" -> TypeTheoryEnvironment["Prelude"],
		"Declarations" -> libraryPrivate["Integers", "$integerDeclarations"],
		"Theorem" -> libraryPrivate["Integers", "integerTheorem"],
		"Add" -> libraryPrivate["Integers", "addIntegerDeclaration"]
	|>,
	<|
		"Name" -> "Rationals",
		"Base" -> TypeTheoryEnvironment["Integers"],
		"Declarations" -> libraryPrivate["Rationals", "$rationalDeclarations"],
		"Theorem" -> libraryPrivate["Rationals", "rationalTheorem"],
		"Add" -> libraryPrivate["Rationals", "addRationalDeclaration"]
	|>,
	<|
		"Name" -> "NumberTheory",
		"Base" -> TypeTheoryEnvironment["Integers"],
		"Declarations" -> WolframInstitute`TypeTheory`PackageScope`$numberTheoryDeclarations,
		"Theorem" -> libraryPrivate["NumberTheory", "numberTheoryTheorem"],
		"Add" -> libraryPrivate["NumberTheory", "addNumberTheoryDeclaration"]
	|>
}

(* the names of earlier declarations that a held proof mentions *)
citedNames[held_HoldComplete, known_List] := Select[DeleteDuplicates[Cases[held, name_String /; MemberQ[known, name], {0, Infinity}, Heads -> True]], StringQ]

(* the tactics of a held script, each name with the number of its steps *)
tacticCounts[HoldComplete[tactics_List]] := Counts[Cases[HoldComplete[tactics], (name_String)[___] | name_String :> name, {2}, Heads -> False]]
tacticCounts[_] := <||>

(* the number of the steps of a held script *)
scriptLength[HoldComplete[tactics_List]] := Length[Unevaluated[tactics]]
scriptLength[_] := 0

(* the statement as text, without the paclet's contexts *)
statementText[statement_HoldComplete] := StringReplace[
	StringTake[ToString[statement, InputForm], {14, -2}],
	RegularExpression["WolframInstitute`TypeTheory`(\\w+`)*"] -> ""
]

(* a theorem's line: Determine's status and time in the environment before it, and its proof's citations and tactics *)
corpusLine[library_String, environment_, name_String, statement_HoldComplete, proof_HoldComplete, kind_String, known_List] := With[
	{
		timed = AbsoluteTiming[MemoryConstrained[
			Replace[statement, HoldComplete[proposition_] :> TypeTheoryDetermine[proposition, environment, TimeConstraint -> 30, ProgressReporting -> False]],
			3*^9,
			"OutOfMemory"
		]]
	},
	<|
		"Library" -> library,
		"Name" -> name,
		"Status" -> Replace[Last[timed], {result_Association :> result["Status"], other_ :> ToString[other]}],
		"Seconds" -> N[Round[10 First[timed]] / 10],
		"Statement" -> statementText[statement],
		"Proof" -> kind,
		"Cited" -> citedNames[proof, known],
		"Tactics" -> If[kind === "Script", tacticCounts[proof], <||>],
		"Steps" -> If[kind === "Script", scriptLength[proof], 0]
	|>
]

(* the lines of a library's theorems, each in the environment of the declarations before it *)
libraryLines[library_Association] := Module[{environment = library["Base"], known = {}, lines = {}, theorem = library["Theorem"]},
	Scan[
		Function[declaration,
			Replace[Unevaluated[declaration], {
				(head : theorem | TypeTheoryTheorem)[name_String, statement_, proof_] :> With[
					{line = corpusLine[library["Name"], environment, name, HoldComplete[statement], HoldComplete[proof], If[head === theorem, "Script", "Term"], known]},
					Print["  ", name, ": ", line["Seconds"], " s, ", line["Status"]];
					AppendTo[lines, line]
				],
				_ :> Null
			}];
			Replace[Unevaluated[declaration], (theorem | TypeTheoryTheorem)[name_String, ___] :> AppendTo[known, name]];
			environment = library["Add"][environment, declaration]
		],
		library["Declarations"]
	];
	Print[library["Name"], ": proved ", Count[lines, KeyValuePattern["Status" -> "Proved"]], " of ", Length[lines]];
	lines
]

With[{lines = Catenate[Map[libraryLines, libraries]]},
	Quiet[CreateDirectory[DirectoryName[corpusFile]]];
	Export[corpusFile, StringRiffle[Map[Function[line, ExportString[line, "RawJSON", "Compact" -> True]], lines], "\n"] <> "\n", "Text"];
	Print[Length[lines], " theorems written to ", corpusFile]
]
