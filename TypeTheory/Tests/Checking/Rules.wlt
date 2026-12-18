(* ::Package:: *)

(* Tests for Checking/Rules.wl and the rules environments carry: named rules and their settings, empty
   environments of given rules, universes and theorems without Prop, and replay under the same rules. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

martinLof = TypeTheoryRules["MartinLofTypeTheory"]

withoutProp = TypeTheoryEnvironment[martinLof]

unit = TypeTheoryEnvironment[martinLof, {TypeTheoryInductiveType[Unit, TypeUniverse[1], {UnitIntroduction -> Unit}]}]


VerificationTest[
	{TypeTheoryRules["CalculusOfInductiveConstructions"]["Prop"], martinLof["Prop"], TypeTheoryRules["MartinLofTypeTheory", "RewriteRules" -> True]},
	{True, False, TypeTheoryRules[<|"Name" -> "MartinLofTypeTheory", "Prop" -> False, "RewriteRules" -> True, "Quotients" -> False, "Quantities" -> False, "Cubical" -> False|>]},
	TestID -> "Named-rules-and-their-settings"
]

VerificationTest[
	{
		Information[prelude, "Rules"] === TypeTheoryRules["CalculusOfInductiveConstructions"],
		Information[TypeTheoryEnvironment[], "Rules"] === Information[prelude, "Rules"],
		Information[unit, "Rules"] === martinLof,
		TypeTheoryEnvironment[martinLof] === withoutProp
	},
	{True, True, True, True},
	TestID -> "An-environment-carries-its-rules-and-passes-them-on"
]

VerificationTest[
	First /@ {
		TypeTheoryEnvironment[withoutProp, {TypeTheoryAxiom[Proposition, TypeUniverse[0]]}],
		TypeTheoryEnvironment[withoutProp, {TypeTheoryAxiom[AnySort, TypeUniverse[u]]}]
	},
	{"NoProp", "NoProp"},
	TestID -> "Without-Prop-no-universe-may-be-Prop"
]

VerificationTest[
	{
		Keys[TypeTheoryEnvironment[withoutProp, {TypeTheoryAxiom[AnyType, TypeUniverse[u + 1]]}]],
		MatchQ[TypeTheoryType[TypeTheoryTerm[InductiveRecursor[Unit], unit]], TypeTheoryTerm[ForAll[{Typed[_, Unit -> TypeUniverse[_Symbol + 1]]}, _], _]]
	},
	{{AnyType}, True},
	TestID -> "Without-Prop-a-recursor-eliminates-into-Type-u"
]

VerificationTest[
	{
		Keys[TypeTheoryEnvironment[unit, {TypeTheoryTheorem[UnitInhabited, Unit, UnitIntroduction]}]],
		First @ TypeTheoryEnvironment[TypeTheoryEnvironment[], {
			TypeTheoryInductiveType[Unit, TypeUniverse[1], {UnitIntroduction -> Unit}],
			TypeTheoryTheorem[UnitInhabited, Unit, UnitIntroduction]
		}]
	},
	{{Unit, UnitIntroduction, InductiveRecursor[Unit], UnitInhabited}, "PropositionExpected"},
	TestID -> "Without-Prop-a-theorem-may-state-any-type"
]

VerificationTest[
	{MatchQ[TypeTheoryCheck[unit], _Success], Information[TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[unit]], "Rules"] === martinLof},
	{True, False},
	TestID -> "Replay-uses-the-rules-of-the-environment"
]

(* "Cubical" names the cubical type theory, and True, its value in rules written before it was a choice, reads as
   "DeMorgan", also from saved data, which is read held and then taken out: the data is written here as it was then, with
   TypeTheoryRules blocked *)
VerificationTest[
	{
		TypeTheoryRules["CubicalTypeTheory"]["Cubical"],
		TypeTheoryRules["MartinLofTypeTheory", "Cubical" -> True] === TypeTheoryRules["MartinLofTypeTheory", "Cubical" -> "DeMorgan"],
		TypeTheoryRules[<|"Name" -> "CubicalTypeTheory", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> True|>] ===
			TypeTheoryRules["CubicalTypeTheory"],
		First[BinaryDeserialize[
			Block[{TypeTheoryRules}, BinarySerialize[<|"Rules" -> TypeTheoryRules[<|"Name" -> "CubicalTypeTheory", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> True|>]|>]],
			HoldComplete
		]]["Rules"] === TypeTheoryRules["CubicalTypeTheory"],
		First[TypeTheoryRules["CubicalTypeTheory", "Cubical" -> "Cartesian"]],
		First[TypeTheoryRules["CubicalTypeTheory", "Prop" -> "DeMorgan"]],
		WolframInstitute`TypeTheory`PackageScope`rulesQ[TypeTheoryRules[<|"Name" -> "Mixed", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> "Cartesian"|>]],
		Information[TypeTheoryEnvironment["Cubical"], "Rules"]["Cubical"]
	},
	{"DeMorgan", True, True, True, "InvalidRuleSetting", "InvalidRuleSetting", False, "DeMorgan"},
	TestID -> "Cubical-names-its-interval-and-True-reads-as-DeMorgan"
]

(* the content hash writes "Cubical" -> "DeMorgan" as True, so that environments saved before keep their hashes: this is
   the hash an empty environment of these rules had then *)
VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`environmentContentHash[WolframInstitute`TypeTheory`PackageScope`emptyEnvironmentOf[TypeTheoryRules["CubicalTypeTheory"]]],
	"6592ddb651375ed23a0e51c71c2f0246c6f2324ba3cda9efe3f43d63e84ab052",
	TestID -> "Cubical-content-hashes-as-before-the-setting-was-a-choice"
]

(* rules give their settings both ways, and their names as "Properties" *)
