(* ::Package:: *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

higherOrderLogic = TypeTheoryEnvironment["HigherOrderLogic"]


VerificationTest[
	{
		MatchQ[TypeTheoryCheck[higherOrderLogic], _Success],
		Information[higherOrderLogic, "Axioms"] === Information[TypeTheoryEnvironment["Prelude"], "Axioms"],
		FreeQ[Keys[TypeTheoryEnvironment["Prelude"]], "epsilon" | "epsilonProperty"],
		Block[{$TypeTheoryEnvironment = "HigherOrderLogic"},
			TypeTheoryType["epsilon"[Typed[n, Naturals] |-> False]] === TypeTheoryTerm[NonNegativeIntegers, higherOrderLogic]
		]
	},
	{True, True, True, True},
	TestID -> "Higher-order-logic-is-an-extension-of-the-prelude-with-no-new-axioms"
]

VerificationTest[
	{
		Sort[Keys[TypeTheoryAxiomClosure[TypeTheoryTerm["epsilon", higherOrderLogic]]]],
		Sort[Keys[TypeTheoryAxiomClosure[TypeTheoryTerm["epsilonProperty", higherOrderLogic]]]]
	},
	{
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"}
	},
	TestID -> "Hilbert-selection-uses-only-the-three-logical-axioms-of-the-prelude"
]

VerificationTest[
	Block[{$TypeTheoryEnvironment = higherOrderLogic},
		{
			DefinitionallyEqualQ[TypeTheoryType["epsilon"[Typed[p, TypeUniverse[0]] |-> p]], TypeTheoryTerm[TypeUniverse[0]]],
			DefinitionallyEqualQ[
				TypeTheoryType["epsilon"[Typed[p, Naturals -> TypeUniverse[0]] |-> p[0]]],
				TypeTheoryTerm[Naturals -> TypeUniverse[0]]
			],
			MatchQ[TypeTheoryCheck[
				TypeTheoryTerm["epsilonProperty"[Typed[f, Naturals -> Naturals] |-> f[0] == 1,
					"existsIntroduction"[Typed[n, Naturals] |-> 1, "equalityReflexivity"[1]]]],
				TypeTheoryTerm["epsilon"[Typed[f, Naturals -> Naturals] |-> f[0] == 1][0] == 1]
			], _Success]
		}
	],
	{True, True, True},
	TestID -> "Selection-at-the-truth-predicate-and-function-types"
]

VerificationTest[
	Block[{$TypeTheoryEnvironment = higherOrderLogic},
		{
			MatchQ[TypeTheoryType["epsilon"[Typed[x, Subtype[Typed[n, Naturals] |-> False]] |-> True]], Failure["NoInstance", _]],
			MatchQ[
				TypeTheoryType["epsilon"[Typed[f, Naturals -> Subtype[Typed[n, Naturals] |-> False]] |-> True]],
				Failure["NoInstance", _]
			],
			MatchQ[TypeTheoryType[Function[{Typed[A, TypeUniverse[1]]}, "epsilon"[Typed[x, A] |-> True]]], Failure["NoInstance", _]],
			FailureQ[TypeTheoryType[Construct["epsilon", Subtype[Typed[n, Naturals] |-> False], "nonempty"[0], x |-> True]]],
			FailureQ[TypeTheoryEnvironment[TypeTheoryTheorem[
				"forgedSelection", False, "epsilonProperty"[Typed[n, Naturals] |-> False]
			]]]
		}
	],
	{True, True, True, True, True},
	TestID -> "Selection-requires-an-inhabited-type-and-its-property-requires-a-witness"
]
