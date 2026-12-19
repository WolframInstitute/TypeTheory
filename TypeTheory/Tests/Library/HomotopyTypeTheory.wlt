(* ::Package:: *)

(* Tests for Library/HomotopyTypeTheory.wl: the HoTT environment, its computation, univalence refuting
   the uniqueness of paths, and the same library proving False on the rules of the prelude. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

hott = TypeTheoryEnvironment["HomotopyTypeTheory"]

univalent = Select[Symbol["WolframInstitute`TypeTheory`PackageScope`$univalentDeclarations"], ! MatchQ[#, _TypeTheoryTheorem] &]

strictEqual = TypeTheoryInductiveType[
	StrictEqual,
	ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[x, A], Typed[y, A]}, TypeUniverse[0]],
	{StrictEqualReflexivity -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[x, A]}, StrictEqual[x, x]]}
]


VerificationTest[
	{Information[hott, "Rules"]["Name"], Information[hott, "Axioms"], Information[hott, "RewriteRules"], MatchQ[TypeTheoryCheck[hott], _Success]},
	{"MartinLofTypeTheory", {"univalence", Circle, "circleBase", "circleLoop", "circleInduction", "circleInductionLoop"}, {"circleInductionBase"}, True},
	TestID -> "The-HoTT-environment-and-its-assumptions"
]

VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[HomotopyTransport[Function[{Typed[b, Booleans]}, Booleans], "equalityReflexivity"["true"], "false"], hott]],
		WeakHeadNormalForm[TypeTheoryTerm["circleInduction"[Function[{Typed[x, Circle]}, Booleans], "true", "transportConstant"["circleLoop", "true"], "circleBase"], hott]]
	},
	{TypeTheoryTerm["false", hott], TypeTheoryTerm["true", hott]},
	TestID -> "Transport-computes-on-reflexivity-and-the-circle-on-its-base"
]

VerificationTest[
	{
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["universeNotSet", hott], TypeTheoryTerm[Not["isSet"[TypeUniverse[1]]], hott]], _Success],
		TypeTheoryType[TypeTheoryTerm[Typed[True, Booleans], hott]],
		TypeTheoryType[TypeTheoryTerm["trueIntroduction", hott]]
	},
	{True, TypeTheoryTerm[Booleans, hott], TypeTheoryTerm[True, hott]},
	TestID -> "\"univalence\"-shows-the-universe-is-not-a-set"
]

VerificationTest[
	First @ TypeTheoryEnvironment[hott, {strictEqual}],
	"NoProp",
	TestID -> "The-HoTT-rules-have-no-strict-equality-in-Prop"
]

(* On the rules of the prelude, a Prop-valued equality, whose proofs are all equal, eliminates into types,
   and paths map into it; transport along its proofs is then the identity, while univalence makes
   transport along the path of negation be negation. *)
VerificationTest[
	With[
		{
			contradiction = TypeTheoryEnvironment[TypeTheoryEnvironment[], Join[univalent, {
				strictEqual,
				TypeTheoryDefinition[UnivalenceContradiction, Typed[
					With[
						{
							negationPath = "equivalenceToEquality"["negationEquivalence"],
							toStrict = Function[{Typed[C, TypeUniverse[1]], Typed[q, Booleans == C]},
								InductiveRecursor[Equal][Function[{Typed[D, TypeUniverse[1]], Typed[r, Booleans == D]}, StrictEqual[Booleans, D]], StrictEqualReflexivity[Booleans], q]
							],
							cast = Function[{Typed[C, TypeUniverse[1]], Typed[e, StrictEqual[Booleans, C]], Typed[b, Booleans]},
								InductiveRecursor[StrictEqual][Function[{Typed[D, TypeUniverse[1]], Typed[k, StrictEqual[Booleans, D]]}, D], b, e]
							],
							onTrue = Function[{Typed[e, TypeEquivalence[Booleans, Booleans]]}, e[[1]]["true"]]
						},
						With[
							{
								agree = InductiveRecursor[Equal][
									Function[{Typed[C, TypeUniverse[1]], Typed[q, Booleans == C]}, ForAll[{Typed[b, Booleans]}, "equalityToEquivalence"[q][[1]][b] == cast[C, toStrict[C, q], b]]],
									Function[{Typed[b, Booleans]}, "equalityReflexivity"[b]],
									negationPath
								],
								viaUnivalence = "equalityCongruence"[onTrue, "univalence"[Booleans, Booleans][[4]]["negationEquivalence"]]
							},
							HomotopyTransport[
								Function[{Typed[b, Booleans]}, InductiveRecursor[Booleans][Function[{Typed[t, Booleans]}, TypeUniverse[1]], True, False, b]],
								"equalityTransitivity"["equalitySymmetry"[viaUnivalence], agree["true"]],
								"trueIntroduction"
							]
						]
					],
					False
				]]
			}]]
		},
		{Information[contradiction, "Rules"]["Name"], TypeTheoryType[TypeTheoryTerm[UnivalenceContradiction, contradiction]] === TypeTheoryTerm[False, contradiction]}
	],
	{"CalculusOfInductiveConstructions", True},
	TestID -> "On-the-rules-of-the-prelude-the-same-axioms-prove-False"
]

(* without Prop a motive goes into Type u, which is Sort (u + 1), so the tactics that eliminate into the goal pass
   the level below the goal's; a rewrite and an induction both finish, and their proofs declare *)
VerificationTest[
	With[
		{
			rewritten = TypeTheoryProof[ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, Implies[a == b, "not"[a] == "not"[b]]], hott, {
				TypeTheoryTactic["Introduce", a, b, h],
				TypeTheoryTactic["Rewrite", h]
			}],
			inducted = TypeTheoryProof[ForAll[{Typed[b, Booleans]}, "not"["not"[b]] == b], hott, {
				TypeTheoryTactic["Introduce", b],
				TypeTheoryTactic["Induction", b],
				TypeTheoryTactic["Reflexivity"],
				TypeTheoryTactic["Reflexivity"]
			}]
		},
		{
			rewritten["Goals"],
			inducted["Goals"],
			Length[TypeTheoryEnvironment[hott, {TypeTheoryTheorem[NegationRespectsPaths, rewritten], TypeTheoryTheorem[NegationTwiceByInduction, inducted]}]] - Length[hott]
		}
	],
	{{}, {}, 2},
	TestID -> "Rewrite-and-induction-eliminate-into-Type-without-Prop"
]
