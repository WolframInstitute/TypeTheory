(* ::Package:: *)

(*
The rules of a type theory, as a value. Every environment carries the rules it was started with, and
the kernel checks each declaration and term by the rules of its environment. The declarations of an
environment are its assumptions, axioms included; the rules are what the kernel allows and computes.

	TypeTheoryRules[<|"Name" -> name, "Prop" -> True | False, "RewriteRules" -> True | False, "Quotients" -> True | False, "Quantities" -> True | False,
		"Cubical" -> False | "DeMorgan"|>]

	"Prop"            TypeUniverse[0] is a universe of propositions: impredicative, with proof irrelevance,
	                  K-like reduction and elimination of subsingletons into any universe. Without it every
	                  universe is TypeUniverse[level] with level at least 1, and a theorem's statement may
	                  be any type.
	"RewriteRules"    TypeTheoryRewriteRule declarations may add computation rules to an axiom.
	"Quotients"       TypeTheoryQuotients[] may declare the quotient types, whose lift
	                  computes on a class; they need Prop.
	"Quantities"      a binder may have a quantity, 0 or 1, which bounds how many times the code that runs
	                  uses its variable, as in BendTT's affine type theory (Quantities.wl). The rules only
	                  reject more terms, so they are consistent whenever the same rules without it are.
	"Cubical"         which cubical type theory TypeTheoryCubical may declare: False, none, or "DeMorgan", the
	                  interval with meet, join and reversal of Cohen, Coquand, Huber and Mörtberg, with paths
	                  over it, transport, composition and Glue types, in which univalence computes
	                  (Cubical.wl). Cubical rules exclude Prop, whose proof irrelevance contradicts
	                  univalence, and quantities. The setting was a Boolean, and True, in rules written
	                  then, stands for "DeMorgan", so saved environments read as they did.

"CalculusOfInductiveConstructions" is the rules of the prelude, quotients
included; without "Quotients" they are those of Rocq's kernel.
"MartinLofTypeTheory" has no Prop, as Martin-Löf's intensional type theory, and so no rule that would
make any two equalities equal: univalence is consistent with it. Neither has quantities.
"CubicalTypeTheory" is Martin-Löf type theory with the primitives of cubical type theory.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryRules]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[rulesQ]
PackageScoped[$namedRules]
PackageScoped[rulesSetting]
PackageScoped[$defaultRules]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryRules::usage = "TypeTheoryRules[name] gives the rules of the named type theory: \"CalculusOfInductiveConstructions\", the rules of the prelude, \
\"MartinLofTypeTheory\", with no universe of propositions, or \"CubicalTypeTheory\", Martin-Löf type theory with the interval, paths and Glue types of cubical type theory.\n\
TypeTheoryRules[name, setting -> value, ...] gives those rules with some settings changed.\n\
TypeTheoryRules[<|\"Name\" -> name, \"Prop\" -> p, \"RewriteRules\" -> r, \"Quotients\" -> q, \"Quantities\" -> a|>] is the rules with the given settings: p says whether \
TypeUniverse[0] is an impredicative universe of propositions with proof irrelevance, r whether rewrite rules may be declared, q whether quotient types \
may be, with their computation, and a whether a binder may have a quantity, 0 or 1, that bounds how many times the code that runs uses its variable; \
\"Cubical\" -> c says which cubical type theory TypeTheoryCubical may declare: False, none, or \"DeMorgan\", the interval with meet, join and reversal and the Glue types of Cohen, Coquand, Huber and Mörtberg.\n\
TypeTheoryEnvironment[rules] gives an environment with no constants that follows rules; Information[environment, \"Rules\"] gives an environment's."

rulesQ::usage = "rulesQ[expr] gives True if expr is a valid TypeTheoryRules value."
rulesSetting::usage = "rulesSetting[environment, setting] gives the value of setting in the rules of environment."
$defaultRules::usage = "$defaultRules is the rules of TypeTheoryEnvironment[] and of the prelude."
$cubicalSettings::usage = "$cubicalSettings is the values the setting \"Cubical\" of rules may have."
settingValueQ::usage = "settingValueQ[setting, value] gives True if the setting of rules may have the value."
settingChangeQ::usage = "settingChangeQ[setting -> value] gives True if a change of rules may give the setting the value."


(* ::Section:: *)
(*Function Definitions*)


$ruleSettings = {"Prop", "RewriteRules", "Quotients", "Quantities", "Cubical"}

(* the values of "Cubical": no cubical type theory, or the one Cubical.wl declares *)
$cubicalSettings = {False, "DeMorgan"}

settingValueQ["Cubical", value_] := MemberQ[$cubicalSettings, value]
settingValueQ[_String, value_] := BooleanQ[value]

(* a change may give "Cubical" the value True, which rules written before the setting became a choice have *)
settingChangeQ[setting_String -> value_] := settingValueQ[setting, value] || setting === "Cubical" && value === True
settingChangeQ[_] := False

$namedRules = <|
	"CalculusOfInductiveConstructions" -> <|"Name" -> "CalculusOfInductiveConstructions", "Prop" -> True, "RewriteRules" -> False, "Quotients" -> True, "Quantities" -> False, "Cubical" -> False|>,
	"MartinLofTypeTheory" -> <|"Name" -> "MartinLofTypeTheory", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> False|>,
	"CubicalTypeTheory" -> <|"Name" -> "CubicalTypeTheory", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> "DeMorgan"|>
|>

rulesQ[TypeTheoryRules[settings_Association]] := And[
	StringQ[settings["Name"]],
	Sort[Keys[settings]] === Sort[Prepend[$ruleSettings, "Name"]],
	AllTrue[$ruleSettings, Function[setting, settingValueQ[setting, settings[setting]]]]
]
rulesQ[_] := False

(* "Cubical" -> True, from rules written before the setting became a choice, is "DeMorgan", in its place *)
TypeTheoryRules[settings_Association] /; Lookup[settings, "Cubical"] === True := TypeTheoryRules[Join[settings, <|"Cubical" -> "DeMorgan"|>]]

TypeTheoryRules[name_String] /; KeyExistsQ[$namedRules, name] := TypeTheoryRules[$namedRules[name]]
TypeTheoryRules[name_String, changes__Rule] /; KeyExistsQ[$namedRules, name] := TypeTheoryRules[TypeTheoryRules[name], changes]
TypeTheoryRules[rules_TypeTheoryRules?rulesQ, changes__Rule] /; SubsetQ[$ruleSettings, Keys[{changes}]] && AllTrue[{changes}, settingChangeQ] :=
	TypeTheoryRules[Join[First[rules], Association[{changes}]]]

(* a name of no rules, a setting the rules do not have, or a value the setting cannot have is a Failure *)
TypeTheoryRules[name_String, ___Rule] /; ! KeyExistsQ[$namedRules, name] := Failure["UnknownRules", <|
	"MessageTemplate" -> messageTemplate["`1` is not the name of rules, which are `2`."],
	"MessageParameters" -> {name, Keys[$namedRules]}
|>]
TypeTheoryRules[rules_TypeTheoryRules?rulesQ, changes__Rule] := Failure["InvalidRuleSetting", <|
	"MessageTemplate" -> messageTemplate["The settings `1` are not settings of rules, each one of `2` with the value True or False, and for \"Cubical\" one of `3`."],
	"MessageParameters" -> {{changes}, $ruleSettings, $cubicalSettings}
|>]

(* the value of a setting of rules, which the kernel reads *)
(rules : TypeTheoryRules[settings_Association])[setting_String] /; rulesQ[rules] := Lookup[settings, setting, Missing["NotAvailable", setting]]

$defaultRules = TypeTheoryRules["CalculusOfInductiveConstructions"]

rulesSetting[environment_, setting_String] := First[environmentRules[environment]][setting]


