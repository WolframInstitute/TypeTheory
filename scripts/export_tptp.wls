#!/usr/bin/env wolframscript
(* ::Package:: *)

(* The library theorems as TPTP problems, the benchmark of first-order provers that docs/notes/FirstOrderProofSearch.md
   describes. Each theorem a library declares beyond the libraries it builds on becomes four problems,

       DIRECTORY/{tff,tfa}/{oracle,realistic}/NAME.p

   whose conjecture is its statement as a first-order formula (Proofs/TPTP.wl). In "oracle" the axioms are the theorems
   and axioms its proof term cites, with the definitions of the constants these and the conjecture apply; in "realistic"
   they are every theorem, axiom and definition declared before it, the Prelude's included. A premise that is not first
   order is left out. "tff" leaves every sort and symbol uninterpreted, "tfa" makes ℕ and ℤ $int and ℚ $rat with the
   prover's arithmetic. Every conjecture is a theorem: the kernel checked its proof. DIRECTORY/manifest.json lists every
   theorem with its library, its problem, its premises, the cited premises left out and why, or why its statement is not
   translated; DIRECTORY/README.md describes the encodings.

       wolframscript -f scripts/export_tptp.wls DIRECTORY [library ...]

   The libraries are Integers, Rationals and NumberTheory by default. A run takes about a minute within 2 GB. *)

PacletDirectoryLoad[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]]

Needs["WolframInstitute`TypeTheory`"]

(* in the scope of the paclet, for its first-order translation; the names defined here are none of its own *)
Begin["WolframInstitute`TypeTheory`PackageScope`"]

{directory, libraries} = Replace[Rest[$ScriptCommandLine], {
	{output_String} :> {ExpandFileName[output], {"Integers", "Rationals", "NumberTheory"}},
	{output_String, chosen__String} :> {ExpandFileName[output], {chosen}},
	_ :> (Print["wolframscript -f scripts/export_tptp.wls DIRECTORY [library ...]"]; Exit[1])
}]

environments = AssociationMap[TypeTheoryEnvironment, libraries]

preludeNames = AssociationThread[environmentNames[TypeTheoryEnvironment["Prelude"]] -> True]

libraryNames = environmentNames /@ environments

(* every constant translated once, in the first library that declares it *)
records = Fold[
	Function[{known, library}, Join[known, AssociationMap[constantRecord[environments[library], #] &, Select[libraryNames[library], ! KeyExistsQ[known, #] &]]]],
	<||>,
	libraries
]

translations = Fold[
	Function[{known, library}, Join[known, AssociationMap[firstOrderConstant[environments[library], #] &, Select[libraryNames[library], ! KeyExistsQ[known, #] &]]]],
	<||>,
	libraries
]

words = tptpNames[Keys[records]]

premiseQ[name_] := MemberQ[{"Theorem", "Axiom", "Definition"}, records[name]["Kind"]] && ! FailureQ[translations[name]]

axiomName[name_] := If[records[name]["Kind"] === "Definition", "definition_" <> words[name], words[name]]

constantString[HoldComplete[name_String]] := name
constantString[HoldComplete[name_]] := ToString[Unevaluated[name], InputForm]

(* a failure's message as plain text, its parameters in InputForm *)
reason[failure_Failure] := With[{parameters = parameterString /@ failure["MessageParameters"], template = Replace[failure["MessageTemplate"], text_String :> StringTemplate[text]]},
	StringJoin[Replace[First[template], TemplateSlot[index_Integer] :> Extract[parameters, index], {1}]]
]

parameterString[HoldForm[parameter_]] := ToString[Unevaluated[parameter], InputForm]
parameterString[parameter_String] := parameter
parameterString[parameter_] := ToString[parameter, InputForm]

(* the constants a first-order formula applies *)
formulaConstants[formula_] := DeleteDuplicates[Cases[formula, {"Apply" | "Atom", symbol_Association, _List} :> symbol["Name"], Infinity]]

equationalQ[{"ForAll", _, _, body_}] := equationalQ[body]
equationalQ[formula_] := MatchQ[formula, {"Equal", __}]

version = PacletObject[File[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]]]["Version"]

commit = StringTrim[RunProcess[{"git", "-C", ParentDirectory[DirectoryName[$InputFileName]], "rev-parse", "--short", "HEAD"}, "StandardOutput"]]

header[name_, library_, variant_, encoding_, count_] := StringRiffle[{
	"% File     : " <> words[name] <> ".p",
	"% Problem  : " <> constantString[name] <> " of TypeTheory's " <> library <> " library, " <> variant <> " premises, " <> encoding,
	"% Source   : WolframInstitute/TypeTheory " <> version <> " (" <> commit <> "), scripts/export_tptp.wls",
	"% Status   : Theorem",
	"% Premises : " <> IntegerString[count] <> If[variant === "oracle", ", the theorems its proof cites and the definitions they apply", ", every theorem, axiom and definition before it"],
	""
}, "\n"] <> "\n"

writeProblem[name_, library_, variant_, encoding_, axioms_] := With[
	{file = FileNameJoin[{directory, ToLowerCase[encoding], variant, words[name] <> ".p"}]},
	Export[
		file,
		header[name, library, variant, encoding, Length[axioms]] <>
			tptpProblem[{words[name], translations[name]}, axioms, encoding, words, enumeratedSorts[environments[library], Append[Last /@ axioms, translations[name]]]],
		"Text"
	]
]

(* the theorems of each library beyond the Prelude and the libraries before it, each with the names declared before it *)
exported = Fold[
	Function[{chosen, library}, Join[chosen, Map[
		{library, #} &,
		Select[libraryNames[library], ! KeyExistsQ[preludeNames, #] && records[#]["Kind"] === "Theorem" && FreeQ[chosen, #] &]
	]]],
	{},
	libraries
]

Scan[CreateDirectory[FileNameJoin[{directory, Sequence @@ #}], CreateIntermediateDirectories -> True] &, Tuples[{{"tff", "tfa"}, {"oracle", "realistic"}}]]

entry[{library_, name_}] := With[
	{
		earlier = TakeWhile[libraryNames[library], # =!= name &],
		cited = AssociationThread[termConstants[records[name]["Value"]] -> True]
	},
	If[ FailureQ[translations[name]],
		<|"Name" -> constantString[name], "Library" -> library, "Translated" -> False, "Reason" -> reason[translations[name]]|>,
		With[
			{
				citedPremises = Select[earlier, KeyExistsQ[cited, #] && MemberQ[{"Theorem", "Axiom"}, records[#]["Kind"]] &]
			},
			With[
				{
					applied = AssociationThread[Join[
						formulaConstants[translations[name]],
						Catenate[formulaConstants[translations[#]] & /@ Select[citedPremises, premiseQ]],
						Select[earlier, KeyExistsQ[cited, #] && records[#]["Kind"] === "Definition" &]
					] -> True]
				},
				With[
					{
						oracle = Select[earlier, premiseQ[#] && (MemberQ[citedPremises, #] || (records[#]["Kind"] === "Definition" && KeyExistsQ[applied, #])) &],
						realistic = Select[earlier, premiseQ]
					},
					Scan[
						Function[encoding,
							writeProblem[name, library, "oracle", encoding, {axiomName[#], translations[#]} & /@ oracle];
							writeProblem[name, library, "realistic", encoding, {axiomName[#], translations[#]} & /@ realistic]
						],
						{"TFF", "TFA"}
					];
					<|
						"Name" -> constantString[name],
						"Library" -> library,
						"Translated" -> True,
						"Problem" -> words[name] <> ".p",
						"Equational" -> equationalQ[translations[name]],
						"OraclePremises" -> (axiomName /@ oracle),
						"CitedLeftOut" -> (<|"Name" -> constantString[#], "Reason" -> reason[translations[#]]|> & /@ Select[citedPremises, ! premiseQ[#] &]),
						"DefinitionsLeftOut" -> (<|"Name" -> constantString[#], "Reason" -> reason[translations[#]]|> & /@
							Select[earlier, records[#]["Kind"] === "Definition" && KeyExistsQ[applied, #] && FailureQ[translations[#]] &]),
						"CitesTheorems" -> (citedPremises =!= {}),
						"RealisticPremises" -> Length[realistic]
					|>
				]
			]
		]
	]
]

{seconds, manifest} = AbsoluteTiming[entry /@ exported]

counts = <|
	"Theorems" -> Length[manifest],
	"Translated" -> Count[manifest, KeyValuePattern["Translated" -> True]],
	"Equational" -> Count[manifest, KeyValuePattern["Equational" -> True]],
	"ByLibrary" -> Counts[Lookup[manifest, "Library"]],
	"TranslatedByLibrary" -> Counts[Lookup[Select[manifest, #["Translated"] &], "Library"]]
|>

Export[
	FileNameJoin[{directory, "manifest.json"}],
	<|
		"Source" -> "WolframInstitute/TypeTheory " <> version <> " (" <> commit <> "), scripts/export_tptp.wls",
		"Libraries" -> libraries,
		"Counts" -> counts,
		"Theorems" -> manifest
	|>,
	"RawJSON"
]

Export[FileNameJoin[{directory, "README.md"}], StringRiffle[{
	"# TypeTheory library theorems as TPTP problems",
	"",
	"WolframInstitute/TypeTheory " <> version <> " (" <> commit <> "), made by `scripts/export_tptp.wls` from the libraries " <> StringRiffle[libraries, ", "] <> ".",
	"Every conjecture is a theorem: TypeTheory's kernel checked its proof. A theorem whose statement is not first order",
	"(it quantifies over types, propositions or functions, or applies a constant to a proof) has no problem; `manifest.json`",
	"gives the reason.",
	"",
	"- `oracle/`: the axioms are the theorems and axioms the proof term cites, and the definitions of the constants these",
	"  and the conjecture apply. Cited premises that are not first order are left out (`CitedLeftOut` in the manifest), as",
	"  are definitions by recursion or on the quotient constructions of ℤ and ℚ (`DefinitionsLeftOut`);",
	"  a theorem whose proof cites no theorem (`CitesTheorems: false`) was proved by computation or by tactics that",
	"  unfold definitions, and its oracle problem may lack what the proof used.",
	"- `realistic/`: every theorem, axiom and definition declared before it, the Prelude's included, that is first order.",
	"",
	"- `tff/`: TF0 with every sort and symbol uninterpreted. ℕ is `nat`, ℤ `int`, ℚ `rat`, the Booleans `bool`, pairs",
	"  `prod_A_B` with `proj0_A_B` and `proj1_A_B`. The number n is the constant `n_n`, and a problem states",
	"  `n_k = plus(n_k-1, n_1)` for every number up to the largest it uses (if at most 64).",
	"- `tfa/`: TFF with arithmetic. ℕ and ℤ are `$int`, ℚ is `$rat`. Addition, multiplication, negation, subtraction of",
	"  ℤ and ℚ, the orders and the inclusions ℕ → ℤ → ℚ are `$sum`, `$product`, `$uminus`, `$difference`, `$less`, `$lesseq`,",
	"  the identity and `$to_rat`. A quantifier over ℕ is guarded by `$lesseq(0, X)`, and a symbol whose values are",
	"  natural numbers has the axiom `range_f` that they are at least 0. Truncated subtraction of ℕ, `mod`, `quotient`,",
	"  `power` and the inverse of ℚ stay uninterpreted, since their values at 0 or below 0 are not TPTP's.",
	"",
	"In both, a sort that is an enumerated type, whose constructors take no arguments, has the axioms that they are all",
	"its elements and are distinct: `cases_bool`, `! [X0: bool] : ((X0 = false_2) | (X0 = true_2))`, and `distinct_bool`.",
	"A proof by cases on such an element is first order with them; induction is left out.",
	"",
	"A definition becomes the equation `definition_f`, `f(X0, ...) = value`, or an equivalence for a predicate, where its",
	"value is first order, or one equation for each constructor where it is by cases on an argument of an enumerated type,",
	"as `not`; definitions by recursion or on the quotient constructions of ℤ and ℚ are left out, and the theorems about",
	"them carry their meaning.",
	""
}, "\n"], "Text"]

Print[counts]
Print["problems written in ", Round[seconds, 0.1], " s to ", directory]

End[]
