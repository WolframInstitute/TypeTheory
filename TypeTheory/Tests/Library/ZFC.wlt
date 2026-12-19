(* ::Package:: *)

(* Tests for Library/ZFC.wl: Aczel's model of ZFC, its axioms proved from the prelude's axioms alone, its
   computation on classes, and a forged proof still rejected. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

zfc = TypeTheoryEnvironment["ZFC"]


VerificationTest[
	{Information[zfc, "Axioms"] === Information[TypeTheoryEnvironment["Prelude"], "Axioms"], MatchQ[TypeTheoryCheck[zfc], _Success]},
	{True, True},
	TestID -> "The-ZFC-environment-declares-no-axiom-of-its-own"
]

VerificationTest[
	Map[
		Function[name, Sort[Keys[TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, zfc}]]]],
		{"extensionality", "elementOfPair", "elementOfUnion", "elementOfPower", "elementOfSeparation", "emptySetEmpty", "regularity", "replacement", "infinity", "choiceAxiom"}
	],
	{
		{"propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"},
		{"choice", "propositionalExtensionality", "quotientSoundness"}
	},
	TestID -> "The-axioms-of-ZFC-rest-on-the-prelude's-axioms-alone"
]

(* membership of classes of pre-sets computes: the class of x is a member of the class of "preSet"[α, f] when x is
   equivalent to some f[i], by the computation of the two lifts, with no proof *)
VerificationTest[
	DefinitionallyEqualQ[
		TypeTheoryTerm[
			Function[{Typed[\[Alpha], TypeUniverse[1]], Typed[f, TypeSpecifier[{\[Alpha]} -> "PreSet"]], Typed[x, "PreSet"]},
				Element["setOfPreSet"[x], "setOfPreSet"["preSet"[\[Alpha], f]]]
			],
			zfc
		],
		TypeTheoryTerm[
			Function[{Typed[\[Alpha], TypeUniverse[1]], Typed[f, TypeSpecifier[{\[Alpha]} -> "PreSet"]], Typed[x, "PreSet"]},
				Exists[{Typed[i, \[Alpha]]}, "preSetEquivalent"[x, f[i]]]
			],
			zfc
		]
	],
	True,
	TestID -> "Membership-of-classes-computes-to-membership-of-pre-sets"
]

VerificationTest[
	MatchQ[
		TypeTheoryCheck[
			TypeTheoryTerm["classElementFunction", zfc],
			TypeTheoryTerm[
				Function[{Typed[B, "Class"], Typed[z, "Set"]}, "classElement"["setClass"[z], B]] == Function[{Typed[B, "Class"], Typed[z, "Set"]}, B[z]],
				zfc
			]
		],
		_Success
	],
	True,
	TestID -> "\"classElementFunction\"-carries-membership-of-classes-to-sets"
]

(* a forged extensionality: the theorem's statement with a proof of another statement, and an empty set
   claimed to have a member, are rejected *)
VerificationTest[
	{
		FailureQ[TypeTheoryEnvironment[zfc, {TypeTheoryTheorem[
			"forgedExtensionality",
			ForAll[{Typed[a, "Set"], Typed[b, "Set"]}, a == b],
			Function[{Typed[a, "Set"], Typed[b, "Set"]}, "extensionality"[a, b]]
		]}]],
		FailureQ[TypeTheoryEnvironment[zfc, {TypeTheoryTheorem[
			"forgedMember",
			Element["emptySet", "emptySet"],
			"emptySetEmpty"["emptySet"]
		]}]]
	},
	{True, True},
	TestID -> "Forged-proofs-about-sets-are-rejected"
]

(* Both the branching types and the quotient are at fixed successive levels. In particular
   the small quotient can index a large set, but cannot index an ordinary set. *)
VerificationTest[
	{
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["Set", zfc], TypeTheoryTerm[TypeUniverse[2], zfc]], _Success],
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["LargeSet", zfc], TypeTheoryTerm[TypeUniverse[3], zfc]], _Success],
		FailureQ[TypeTheoryEnvironment[zfc, {TypeTheoryDefinition[
			"forgedSmallUniverse", Typed["setRange"["Set", Function[{Typed[x, "Set"]}, x]], "Set"]
		]}]]
	},
	{True, True, True},
	TestID -> "Set-and-LargeSet-live-at-different-fixed-levels"
]

VerificationTest[
	{
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["liftSetInjective", zfc], TypeTheoryTerm[
			ForAll[{Typed[a, "Set"], Typed[b, "Set"]}, Implies["liftSet"[a] == "liftSet"[b], a == b]], zfc
		]], _Success],
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["liftSetMembership", zfc], TypeTheoryTerm[
			ForAll[{Typed[a, "Set"], Typed[b, "Set"]}, Equivalent[Element[a, b], "largeElement"["liftSet"[a], "liftSet"[b]]]], zfc
		]], _Success],
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["grothendieckUniverseImage", zfc], TypeTheoryTerm[
			ForAll[{Typed[c, "LargeSet"]}, Equivalent["largeElement"[c, "grothendieckUniverse"], Exists[{Typed[a, "Set"]}, c == "liftSet"[a]]]], zfc
		]], _Success]
	},
	{True, True, True},
	TestID -> "The-universe-is-the-image-of-a-faithful-membership-embedding"
]

(* The power set must include every large subset. Replacement requires a unique value in
   the universe on the given domain and imposes no condition elsewhere. *)
VerificationTest[
	{
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["grothendieckUniversePower", zfc], TypeTheoryTerm[
			ForAll[{Typed[a, "LargeSet"]}, Implies[
				"largeElement"[a, "grothendieckUniverse"],
				Exists[{Typed[y, "LargeSet"]}, And["largeElement"[y, "grothendieckUniverse"], ForAll[{Typed[c, "LargeSet"]}, Equivalent[
					"largeElement"[c, y], ForAll[{Typed[z, "LargeSet"]}, Implies["largeElement"[z, c], "largeElement"[z, a]]]
				]]]]
			]], zfc
		]], _Success],
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["grothendieckUniverseReplacement", zfc], TypeTheoryTerm[
			ForAll[{Typed[a, "LargeSet"], Typed[\[Psi], TypeSpecifier[{"LargeSet", "LargeSet"} -> TypeUniverse[0]]]}, Implies[
				"largeElement"[a, "grothendieckUniverse"],
				Implies[
					ForAll[{Typed[b, "LargeSet"]}, Implies["largeElement"[b, a], Exists[{Typed[z, "LargeSet"]}, And[
						"largeElement"[z, "grothendieckUniverse"], ForAll[{Typed[c, "LargeSet"]}, Equivalent[\[Psi][c, b], c == z]]
					]]]],
					Exists[{Typed[y, "LargeSet"]}, And["largeElement"[y, "grothendieckUniverse"], ForAll[{Typed[c, "LargeSet"]}, Equivalent[
						"largeElement"[c, y], Exists[{Typed[b, "LargeSet"]}, And["largeElement"[b, a], \[Psi][c, b]]]
					]]]]
				]
			]], zfc
		]], _Success]
	},
	{True, True},
	TestID -> "Power-and-replacement-quantify-over-the-ambient-model"
]

VerificationTest[
	Sort[Keys[TypeTheoryAxiomClosure[TypeTheoryTerm["grothendieckUniverse", zfc]]]],
	{"choice"},
	TestID -> "Building-the-universe-chooses-representatives"
]

VerificationTest[
	AllTrue[
		{"grothendieckUniverseImage", "grothendieckUniverseTransitive", "grothendieckUniversePair",
			"grothendieckUniverseUnion", "grothendieckUniversePower", "grothendieckUniverseReplacement"},
		Function[name, Sort[Keys[TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, zfc}]]] === {"choice", "propositionalExtensionality", "quotientSoundness"}]
	],
	True,
	TestID -> "The-universe-and-all-its-closure-theorems-use-only-the-prelude"
]

VerificationTest[
	FailureQ[TypeTheoryEnvironment[zfc, {TypeTheoryTheorem[
		"forgedUniversalSet",
		ForAll[{Typed[c, "LargeSet"]}, "largeElement"[c, "grothendieckUniverse"]],
		Function[{Typed[c, "LargeSet"]}, "grothendieckUniverseImage"[c][[2]]]
	]}]],
	True,
	TestID -> "The-image-equivalence-does-not-give-every-large-set-a-small-preimage"
]
