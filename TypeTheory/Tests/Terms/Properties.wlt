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

(* TypeTheorySignature gives what Information[env, "Signature"] gives, and a constant's hash in it by its name, held, a
   string or a symbol; a theorem's hash is that of an axiom of its statement, and a name not declared is a failure *)
VerificationTest[
	With[
		{
			withTheorem = Append[prelude, TypeTheoryTheorem[signatureClaim, 2 + 2 == 4, "equalityReflexivity"[4]]],
			withAxiom = Append[prelude, TypeTheoryAxiom[signatureClaim, 2 + 2 == 4]]
		},
		{
			TypeTheorySignature[withTheorem] === Information[withTheorem, "Signature"],
			TypeTheorySignature[withTheorem, signatureClaim] === TypeTheorySignature[withTheorem]["Records"][HoldComplete[signatureClaim]],
			TypeTheorySignature[withTheorem, signatureClaim] === TypeTheorySignature[withAxiom, signatureClaim],
			Block[{signatureClaim = 5}, TypeTheorySignature[withTheorem, signatureClaim]] === TypeTheorySignature[withTheorem, signatureClaim],
			TypeTheorySignature[prelude, "equalityReflexivity"] === TypeTheorySignature[prelude]["Records"][HoldComplete["equalityReflexivity"]],
			MatchQ[TypeTheorySignature[prelude, "equalityReflexivity"], {_Integer, _Integer, _Integer, _Integer}],
			MatchQ[TypeTheorySignature[prelude, signatureUndeclared], Failure["UnknownConstant", _]]
		}
	],
	{True, True, True, True, True, True, True},
	TestID -> "TypeTheorySignature-gives-the-signature-and-a-constants-hash-by-name"
]
