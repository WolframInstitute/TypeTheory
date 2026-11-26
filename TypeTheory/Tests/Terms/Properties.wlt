(* ::Package:: *)

(* Tests for Terms/Properties.wl: what object[property] and Information[object, property] give of a term, a
   declaration, a derivation and rules, alike both ways. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

VerificationTest[
	With[
		{
			objects = {
				TypeTheoryTerm[2 + 3, prelude],
				prelude["additionZeroRight"],
				prelude["equalityCongruence"],
				prelude[NonNegativeIntegers],
				TypeTheoryAxiom["assumed", 1 + 1 == 2],
				TypeTheoryProofTree[TypeTheoryTerm["equalityReflexivity"[4], prelude]]
			}
		},
		Function[object, {
			object["Properties"] === Information[object, "Properties"],
			! MemberQ[object["Properties"], "Properties"],
			AllTrue[object["Properties"], Function[property, object[property] === Information[object, property]]]
		}] /@ objects
	],
	ConstantArray[{True, True, True}, 6],
	TestID -> "Terms-declarations-and-derivations-give-their-properties-both-ways"
]

VerificationTest[
	With[{rules = Information[prelude, "Rules"]},
		{
			rules["Properties"] === Information[rules, "Properties"] === Keys[First[rules]],
			AllTrue[rules["Properties"], Function[setting, rules[setting] === Information[rules, setting]]],
			rules["Prop"]
		}
	],
	{True, True, True},
	TestID -> "Rules-give-their-settings-both-ways"
]
