(* ::Package:: *)

(*
The rules of a type theory, as a value. Every environment carries the rules it was started with, and
the kernel checks each declaration and term by the rules of its environment. The declarations of an
environment are its assumptions, axioms included; the rules are what the kernel allows and computes.

	TypeTheoryRules[<|"Name" -> name, "Prop" -> True | False, "RewriteRules" -> True | False, "Quotients" -> True | False, "Quantities" -> True | False,
		"Cubical" -> True | False|>]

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
	"Cubical"         TypeTheoryCubical may declare the interval, paths over it, transport, composition and
	                  Glue types of cubical type theory, in which univalence computes (Cubical.wl); they
	                  exclude Prop, whose proof irrelevance contradicts univalence, and quantities.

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
\"Cubical\" -> c says whether TypeTheoryCubical may declare the primitives of cubical type theory.\n\
TypeTheoryEnvironment[rules] gives an environment with no constants that follows rules; Information[environment, \"Rules\"] gives an environment's."

rulesQ::usage = "rulesQ[expr] gives True if expr is a valid TypeTheoryRules value."
rulesSetting::usage = "rulesSetting[environment, setting] gives the value of setting in the rules of environment."
$defaultRules::usage = "$defaultRules is the rules of TypeTheoryEnvironment[] and of the prelude."


(* ::Section:: *)
(*Function Definitions*)


$ruleSettings = {"Prop", "RewriteRules", "Quotients", "Quantities", "Cubical"}

$namedRules = <|
	"CalculusOfInductiveConstructions" -> <|"Name" -> "CalculusOfInductiveConstructions", "Prop" -> True, "RewriteRules" -> False, "Quotients" -> True, "Quantities" -> False, "Cubical" -> False|>,
	"MartinLofTypeTheory" -> <|"Name" -> "MartinLofTypeTheory", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> False|>,
	"CubicalTypeTheory" -> <|"Name" -> "CubicalTypeTheory", "Prop" -> False, "RewriteRules" -> False, "Quotients" -> False, "Quantities" -> False, "Cubical" -> True|>
|>

rulesQ[TypeTheoryRules[settings_Association]] := And[
	StringQ[settings["Name"]],
	Sort[Keys[settings]] === Sort[Prepend[$ruleSettings, "Name"]],
	AllTrue[Lookup[settings, $ruleSettings], BooleanQ]
]
rulesQ[_] := False

TypeTheoryRules[name_String] /; KeyExistsQ[$namedRules, name] := TypeTheoryRules[$namedRules[name]]
TypeTheoryRules[name_String, changes__Rule] /; KeyExistsQ[$namedRules, name] := TypeTheoryRules[TypeTheoryRules[name], changes]
TypeTheoryRules[rules_TypeTheoryRules?rulesQ, changes__Rule] /; SubsetQ[$ruleSettings, Keys[{changes}]] && AllTrue[Values[{changes}], BooleanQ] :=
	TypeTheoryRules[Join[First[rules], Association[{changes}]]]

(* a name of no rules, a setting the rules do not have, or a value that is no Boolean is a Failure *)
TypeTheoryRules[name_String, ___Rule] /; ! KeyExistsQ[$namedRules, name] := Failure["UnknownRules", <|
	"MessageTemplate" -> messageTemplate["`1` is not the name of rules, which are `2`."],
	"MessageParameters" -> {name, Keys[$namedRules]}
|>]
TypeTheoryRules[rules_TypeTheoryRules?rulesQ, changes__Rule] := Failure["InvalidRuleSetting", <|
	"MessageTemplate" -> messageTemplate["The settings `1` are not settings of rules, each one of `2` with the value True or False."],
	"MessageParameters" -> {{changes}, $ruleSettings}
|>]

(* the settings of rules, which rules[setting] and Information[rules, setting] give alike, and "Properties" their names *)
(rules : TypeTheoryRules[settings_Association])["Properties"] /; rulesQ[rules] := Keys[settings]
(rules : TypeTheoryRules[settings_Association])[setting_String] /; rulesQ[rules] := Lookup[settings, setting, Missing["NotAvailable", setting]]
TypeTheoryRules /: Information[rules : TypeTheoryRules[settings_Association], property_String] /; rulesQ[rules] && (property === "Properties" || KeyExistsQ[settings, property]) := rules[property]

$defaultRules = TypeTheoryRules["CalculusOfInductiveConstructions"]

rulesSetting[environment_, setting_String] := First[environmentRules[environment]][setting]


TypeTheoryRules /: MakeBoxes[rules : TypeTheoryRules[settings_Association], format : StandardForm | TraditionalForm] /; rulesQ[rules] :=
	BoxForm`ArrangeSummaryBox[
		TypeTheoryRules,
		rules,
		None,
		{BoxForm`SummaryItem[{"Name: ", settings["Name"]}]},
		{
			BoxForm`SummaryItem[{"Prop: ", settings["Prop"]}],
			BoxForm`SummaryItem[{"Rewrite rules: ", settings["RewriteRules"]}],
			BoxForm`SummaryItem[{"Quotients: ", settings["Quotients"]}],
			BoxForm`SummaryItem[{"Quantities: ", settings["Quantities"]}],
			BoxForm`SummaryItem[{"Cubical: ", settings["Cubical"]}]
		},
		format,
		"Interpretable" -> Automatic
	]
