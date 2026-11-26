(* ::Package:: *)

(* Tests for Proofs/ProofTrees.wl: the natural-deduction derivation of a proof, TypeTheoryProofTree, and its parts. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

(* the rules of a derivation, every node's, in order *)
rules[tree_] := Cases[tree, TypeTheoryProofTree[rule_String, __] :> rule, {0, Infinity}]

VerificationTest[
	With[
		{
			k = TypeTheoryProofTree[TypeTheoryTerm[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[x, a], Typed[y, b]}, x], prelude]],
			swap = Information[TypeTheoryTerm[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[h, And[a, b]]}, "andIntroduction"["andEliminationRight"[h], "andEliminationLeft"[h]]], prelude], "ProofTree"]
		},
		{
			k[[1]], k[[2]] === TypeTheoryTerm[Implies[a, Implies[b, a]], prelude], rules[k],
			swap[[1]], swap[[2]] === TypeTheoryTerm[Implies[And[a, b], And[b, a]], prelude], rules[swap]
		}
	],
	{
		"ImpliesIntro", True, {"Assumption", "ImpliesIntro", "ImpliesIntro"},
		"ImpliesIntro", True, {"Assumption", "AndElim", "Assumption", "AndElim", "AndIntro", "ImpliesIntro"}
	},
	TestID -> "A-proof-of-propositional-logic-gives-its-natural-deduction-tree"
]

VerificationTest[
	With[
		{
			peirce = Information[
				TypeTheoryTerm[
					Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[f, Implies[Implies[a, b], a]]},
						InductiveRecursor[Or][
							Function[{Typed[t, Or[a, Not[a]]]}, a],
							Function[{Typed[x, a]}, x],
							Function[{Typed[n, Not[a]]}, f[Function[{Typed[y, a]}, "falseElimination"[n[y]]]]],
							"excludedMiddle"[a]
						]
					],
					prelude
				],
				"ProofTree"
			]
		},
		{
			rules[peirce],
			MemberQ[Cases[peirce, TypeTheoryProofTree["Assumption", claim_, {}] :> claim, {0, Infinity}], TypeTheoryTerm[Or[a, Not[a]], prelude]],
			MatchQ[ToBoxes[peirce], InterpretationBox[_, _TypeTheoryProofTree]] && ! FreeQ[First[ToBoxes[peirce]], FractionBox] && ! FreeQ[First[ToBoxes[peirce]], StyleBox["\[Or]E", ___]],
			(* the bars of its inferences, which the front end must not break over lines as fractions *)
			Union[Cases[First[ToBoxes[peirce]], FractionBox[_, _, options___] :> {options}, Infinity]]
		}
	],
	{
		{"Assumption", "Assumption", "Assumption", "Assumption", "Assumption", "ImpliesElim", "FalseElim", "ImpliesIntro", "ImpliesElim", "OrElim", "ImpliesIntro"},
		True,
		True,
		{{MultilineFunction -> None}}
	},
	TestID -> "Peirce's-law-by-excluded-middle-has-an-open-assumption-and-shows-drawn"
]

VerificationTest[
	{
		Information[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, n], prelude], "ProofTree"],
		Replace[Information[TypeTheoryTerm["equalityReflexivity"[2], prelude], "ProofTree"], TypeTheoryProofTree[rule_, claim_, premises_] :> {rule, claim === TypeTheoryTerm[2 == 2, prelude], premises}],
		MemberQ[Information[TypeTheoryTerm[2, prelude], "Properties"], "ProofTree"]
	},
	{Missing["Untranslatable"], {"equalityReflexivity", True, {}}, True},
	TestID -> "A-term-that-is-no-proof-has-no-proof-tree"
]

VerificationTest[
	With[
		{
			induction = TypeTheoryProofTree[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude,
				{"Introduce"[n], "Induction"[n], "Reflexivity", "Introduce"[k, ih], "Exact"["equalityCongruence"["successor", ih]]}]],
			instance = TypeTheoryProofTree[TypeTheoryTerm[Function[{Typed[h, ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]]}, h[2]], prelude]]
		},
		{
			Replace[induction, TypeTheoryProofTree[rule_, _, {TypeTheoryProofTree[inner_, _, premises_]}] :> {rule, inner, Length[premises]}],
			Counts[rules[induction]],
			rules[instance]
		}
	],
	{
		{"ForAllIntro", "Induction", 2},
		<|"equalityReflexivity" -> 1, "Assumption" -> 1, "equalityCongruence" -> 1, "ImpliesIntro" -> 1, "ForAllIntro" -> 2, "Induction" -> 1|>,
		{"Assumption", "ForAllElim", "ImpliesIntro"}
	},
	TestID -> "A-proof-by-induction-has-a-proof-tree"
]

VerificationTest[
	With[{tree = TypeTheoryProofTree[TypeTheoryTerm["equalityReflexivity"[4], prelude]]},
		{tree["Properties"], tree["Rule"], Head[tree["Claim"]], tree["Premises"]}
	],
	{{"Rule", "Claim", "Premises"}, "equalityReflexivity", TypeTheoryTerm, {}},
	TestID -> "A-derivation-gives-its-rule-claim-and-premises"
]
