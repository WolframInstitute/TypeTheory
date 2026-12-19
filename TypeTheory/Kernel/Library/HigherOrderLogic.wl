(* ::Package:: *)

(* Church's simple types are inhabited types in TypeUniverse[1]. The truth type is TypeUniverse[0],
   individuals may be natural numbers, and an arrow is an ordinary function type. The surrounding
   environment still has all of the prelude. Only the choice of fragment restricts the types. *)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[higherOrderLogicEnvironment]
PackageScoped[$higherOrderLogicDeclarations]


(* ::Section:: *)
(*Usage Messages*)


higherOrderLogicEnvironment::usage = "higherOrderLogicEnvironment[] gives the prelude extended with Hilbert's epsilon on inhabited simple types."
$higherOrderLogicDeclarations::usage = "$higherOrderLogicDeclarations gives the instances of Nonempty, the definition of Hilbert's epsilon and its selection theorem."


(* ::Section:: *)
(*Function Definitions*)


TypeTheoryEnvironment["HigherOrderLogic"] := higherOrderLogicEnvironment[]

higherOrderLogicEnvironment[] := higherOrderLogicEnvironment[] = withoutStoreTracking[
	libraryEnvironment["HigherOrderLogic", preludeEnvironment[], TypeTheoryEnvironment[preludeEnvironment[], $higherOrderLogicDeclarations]]
]

$higherOrderLogicDeclarations = {
	TypeTheoryDefinition["naturalsNonempty", "nonempty"[0], "Instance" -> True],
	TypeTheoryDefinition["propositionsNonempty", "nonempty"[Typed[True, TypeUniverse[0]]], "Instance" -> True],
	TypeTheoryDefinition[
		"functionNonempty",
		Function[
			{TypedImplicit[A, TypeUniverse[1]], TypedImplicit[B, TypeUniverse[1]], Annotation[Typed[inhabited, Nonempty[B]], "InstanceImplicit"]},
			"nonempty"[Function[{Typed[x, A]}, "choice"[inhabited]]]
		],
		"Instance" -> True
	],

	(* A candidate is required to satisfy P only if some element does. Both cases of excluded
	   middle prove a proposition, so no elimination of a disjunction into data is needed. *)
	TypeTheoryTheorem[
		"epsilonCandidates",
		ForAll[
			{TypedImplicit[A, TypeUniverse[1]], Typed[inhabited, Nonempty[A]], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]]},
			Nonempty[Subtype[Function[{Typed[x, A]}, Implies[Exists[P], P[x]]]]]
		],
		Function[
			{TypedImplicit[A, TypeUniverse[1]], Typed[inhabited, Nonempty[A]], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]]},
			With[{qualifies = Function[{Typed[x, A]}, Implies[Exists[P], P[x]]]},
				InductiveRecursor[Or][
					Function[{Typed[t, Or[Exists[P], Not[Exists[P]]]]}, Nonempty[Subtype[qualifies]]],
					Function[{Typed[found, Exists[P]]},
						"nonempty"[Construct["subtype", A, qualifies, ChosenWitness[found],
							Function[{Typed[h, Exists[P]]}, "chosenWitnessProperty"[found]]
						]]
					],
					Function[{Typed[absent, Not[Exists[P]]]},
						"nonempty"[Construct["subtype", A, qualifies, "choice"[inhabited],
							Function[{Typed[h, Exists[P]]}, "falseElimination"[absent[h]]]
						]]
					],
					"excludedMiddle"[Exists[P]]
				]
			]
		]
	],
	TypeTheoryDefinition[
		"epsilon",
		Function[
			{TypedImplicit[A, TypeUniverse[1]], Annotation[Typed[inhabited, Nonempty[A]], "InstanceImplicit"], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]]},
			"choice"["epsilonCandidates"[inhabited, P]][[1]]
		]
	],
	TypeTheoryTheorem[
		"epsilonProperty",
		ForAll[
			{TypedImplicit[A, TypeUniverse[1]], Annotation[Typed[inhabited, Nonempty[A]], "InstanceImplicit"], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]]},
			Implies[Exists[P], P["epsilon"[P]]]
		],
		Function[
			{TypedImplicit[A, TypeUniverse[1]], Annotation[Typed[inhabited, Nonempty[A]], "InstanceImplicit"], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]]},
			"choice"["epsilonCandidates"[inhabited, P]][[2]]
		]
	]
}
