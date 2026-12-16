#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Every probability vector has total variation norm one. The
   two functions come from the supplied package. The proof uses induction
   on a list of rational numbers. Search for a counterexample to the
   converse separately.

       wolframscript -f scripts/prove_pure_math_mass.wls path/to/PureMath

   Give the directory containing PacletInfo.wl. Wolfram/Kernel, or
   Wolfram/KernelCompiler as it was named before, must be installed or its directory given by KERNELCOMPILER_DIR. *)

arguments = Rest[$ScriptCommandLine]
If[Length[arguments] =!= 1 || ! FileExistsQ[FileNameJoin[{First[arguments], "PacletInfo.wl"}]],
	Print["Expected the directory of the PureMath paclet."];
	Exit[1]
]

pureMathDirectory = ExpandFileName[First[arguments]]
theoryDirectory = FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]
Replace[Environment["KERNELCOMPILER_DIR"], directory_String /; DirectoryQ[directory] :> PacletDirectoryLoad[directory]]
PacletDirectoryLoad[theoryDirectory]
PacletDirectoryLoad[pureMathDirectory]
Needs["WolframInstitute`PureMath`"]
Block[{$ContextPath = $ContextPath}, Needs["WolframInstitute`TypeTheory`"]]
$ContextPath = Prepend[DeleteCases[$ContextPath, "WolframInstitute`TypeTheory`"], "WolframInstitute`TypeTheory`"]
If[ PacletObject["WolframInstitute/PureMath"]["Location"] =!= pureMathDirectory ||
	PacletObject["WolframInstitute/TypeTheory"]["Location"] =!= theoryDirectory,
	Print["A different paclet was selected. Check the paclet paths."];
	Exit[1]
]

(* Read the two functions on their common domain. Require definitions
   for both before attempting any proof. *)
numberTheory = TypeTheoryEnvironment["NumberTheory"]
probability = TypeTheoryFormalize[ProbabilityVectorQ, numberTheory,
	"Type" -> Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]]
norm = TypeTheoryFormalize[TotalVariationNorm, numberTheory,
	"Type" -> Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> Rationals]
If[! MatchQ[probability, {_TypeTheoryDefinition}] || ! MatchQ[norm, {_TypeTheoryDefinition}],
	Print["Both functions must have definitions without auxiliary axioms. ", InputForm[{probability, norm}]];
	Exit[2]
]
Print["Read ProbabilityVectorQ and TotalVariationNorm without adding axioms."]

(* The reductions in the two readings work on all lists. Extract
   them at the base type so that induction can reach the empty tail. *)
smallest = TypeTheoryDefinition["leastCoordinate",
	Function[{Typed[v, {Rationals}]}, InductiveRecursor[List][
		Function[{Typed[l, {Rationals}]}, Rationals], 0,
		Function[{Typed[x, Rationals], Typed[tail, {Rationals}], Typed[best, Rationals]},
			If[Length[tail] == 0, x, If[x < best, x, best]]
		], v
	]]
]
sum = TypeTheoryDefinition["coordinateSum",
	Function[{Typed[v, {Rationals}]}, InductiveRecursor[List][
		Function[{Typed[l, {Rationals}]}, Rationals], Typed[0, Rationals],
		Function[{Typed[x, Rationals], Typed[tail, {Rationals}], Typed[previous, Rationals]}, x + previous], v
	]]
]
variation = TypeTheoryDefinition["sumOfAbsoluteValues",
	Function[{Typed[v, {Rationals}]}, InductiveRecursor[List][
		Function[{Typed[l, {Rationals}]}, Rationals], Typed[0, Rationals],
		Function[{Typed[x, Rationals], Typed[tail, {Rationals}], Typed[previous, Rationals]}, Abs[x] + previous], v
	]]
]

(* In the branch where x is negative, the premise that x is nonnegative
   gives a contradiction. In the other branch Abs[x] reduces to x. *)
absoluteValue = TypeTheoryTheorem["absoluteAtNonnegative",
	ForAll[{Typed[x, Rationals], Typed[choice, Decidable[x < 0]]},
		Implies[0 <= x, Construct[If, Rationals, x < 0, choice, -x, x] == x]],
	Function[{Typed[x, Rationals], Typed[choice, Decidable[x < 0]], Typed[h, 0 <= x]},
		InductiveRecursor[Decidable][
			Function[{Typed[d, Decidable[x < 0]]}, Construct[If, Rationals, x < 0, d, -x, x] == x],
			Function[{Typed[no, ! (x < 0)]}, "equalityReflexivity"[x]],
			Function[{Typed[lt, x < 0]}, "falseElimination"["rationalNotLessEqualOfLess"[x, 0, lt, h]]],
			choice
		]
	]
]

reverseOrder = TypeTheoryTheorem["reverseOfNotLess",
	ForAll[{Typed[x, Rationals], Typed[y, Rationals]}, Implies[! (x < y), y <= x]],
	Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[h, ! (x < y)]},
		InductiveRecursor[Decidable][
			Function[{Typed[d, Decidable[y <= x]]}, y <= x],
			Function[{Typed[no, ! (y <= x)]}, "falseElimination"[h["rationalLessOfNotLessEqual"[x, y, no]]]],
			Function[{Typed[yes, y <= x]}, yes],
			"rationalLessEqualDecidable"[y, x]
		]
	]
]

(* When the smaller coordinate is nonnegative, so is the larger one. *)
smaller = TypeTheoryTheorem["bothNonnegative",
	ForAll[{Typed[x, Rationals], Typed[y, Rationals], Typed[choice, Decidable[x < y]]},
		Implies[0 <= Construct[If, Rationals, x < y, choice, x, y], 0 <= x && 0 <= y]],
	Function[{Typed[x, Rationals], Typed[y, Rationals], Typed[choice, Decidable[x < y]]},
		InductiveRecursor[Decidable][
			Function[{Typed[d, Decidable[x < y]]}, Implies[0 <= Construct[If, Rationals, x < y, d, x, y], 0 <= x && 0 <= y]],
			Function[{Typed[no, ! (x < y)], Typed[h, 0 <= y]},
				"andIntroduction"["rationalLessEqualTransitivity"[0, y, x, h, "reverseOfNotLess"[x, y, no]], h]
			],
			Function[{Typed[lt, x < y], Typed[h, 0 <= x]},
				"andIntroduction"[h, "rationalLessEqualTransitivity"[0, x, y, h, "rationalLessEqualOfLess"[x, y, lt]]]
			],
			choice
		]
	]
]

(* Split on the tail. The minimum of the empty tail is zero by convention. *)
parts = TypeTheoryTheorem["nonnegativeHeadAndTail",
	ForAll[{Typed[x, Rationals], Typed[v, {Rationals}]},
		Implies[0 <= "leastCoordinate"[Prepend[x][v]], 0 <= x && 0 <= "leastCoordinate"[v]]],
	Function[{Typed[x, Rationals], Typed[v, {Rationals}]},
		InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]},
				Implies[0 <= "leastCoordinate"[Prepend[x][l]], 0 <= x && 0 <= "leastCoordinate"[l]]],
			Function[{Typed[h, 0 <= x]}, "andIntroduction"[h, "rationalLessEqualReflexivity"[0]]],
			Function[{Typed[y, Rationals], Typed[tail, {Rationals}],
				Typed[unused, Implies[0 <= "leastCoordinate"[Prepend[x][tail]], 0 <= x && 0 <= "leastCoordinate"[tail]]]},
				With[{least = "leastCoordinate"[Prepend[y][tail]]},
					"bothNonnegative"[x, least, "rationalLessDecidable"[x, least]]]
			], v
		]
	]
]

(* Replace the absolute value of the head, then use the induction
   hypothesis for the sum on the tail. *)
mass = TypeTheoryTheorem["nonnegativeMass",
	ForAll[{Typed[v, {Rationals}]},
		Implies[0 <= "leastCoordinate"[v], "sumOfAbsoluteValues"[v] == "coordinateSum"[v]]],
	Function[{Typed[v, {Rationals}]},
		InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]},
				Implies[0 <= "leastCoordinate"[l], "sumOfAbsoluteValues"[l] == "coordinateSum"[l]]],
			Function[{Typed[h, 0 <= Typed[0, Rationals]]}, "equalityReflexivity"[Typed[0, Rationals]]],
			Function[{Typed[x, Rationals], Typed[tail, {Rationals}],
				Typed[previous, Implies[0 <= "leastCoordinate"[tail], "sumOfAbsoluteValues"[tail] == "coordinateSum"[tail]]],
				Typed[h, 0 <= "leastCoordinate"[Prepend[x][tail]]]},
				With[{bounds = "nonnegativeHeadAndTail"[x, tail, h]},
					"equalityTransitivity"[
						"equalityCongruence"[Typed[z, Rationals] |-> z + "sumOfAbsoluteValues"[tail],
							"absoluteAtNonnegative"[x, "rationalLessDecidable"[x, 0], "andEliminationLeft"[bounds]]],
						"equalityCongruence"[Typed[z, Rationals] |-> x + z, previous["andEliminationRight"[bounds]]]
					]
				]
			], v
		]
	]
]

theory = TypeTheoryEnvironment[numberTheory, Join[probability, norm,
	{smallest, sum, variation, absoluteValue, reverseOrder, smaller, parts, mass}]]
If[Head[theory] =!= TypeTheoryEnvironment, Print[InputForm[theory]]; Exit[2]]
Print["Checked the three list reductions and five lemmas."]

(* Keep the original calls in both statements. The minimum, sum and
   sum of absolute values must agree by computation with the readings. *)
goal = HoldComplete[ForAll[{Typed[v, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0]]},
	Implies[ProbabilityVectorQ[v], TotalVariationNorm[v] == 1]]]
converse = HoldComplete[ForAll[{Typed[v, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0]]},
	Implies[TotalVariationNorm[v] == 1, ProbabilityVectorQ[v]]]]

forward = Replace[goal, HoldComplete[claim_] :> TypeTheoryProof[claim, theory, {
	TypeTheoryTactic["Introduce", v, positive],
	TypeTheoryTactic["Exact", "equalityTransitivity"[
		"nonnegativeMass"[v["element"], "andEliminationLeft"[positive]], "andEliminationRight"[positive]]]
}]]
If[! MatchQ[forward, _TypeTheoryProof] || forward["Goals"] =!= {}, Print[InputForm[forward]]; Exit[2]]

(* Admit the exact theorem, then try the proof on the wrong conclusions. *)
admission::usage = "admission[statement, proof] checks a theorem on a held statement in the environment with the two definitions and the lemmas."
admission[HoldComplete[statement_], proof_] :=
	TypeTheoryEnvironment[theory, {TypeTheoryTheorem["checkedStatement", statement, proof]}]

negation::usage = "negation[statement] negates a held statement."
negation[HoldComplete[statement_]] := HoldComplete[! statement]

allowedClosures = {<||>, <|"quotientSoundness" -> "Proposition"|>}
dependencies = TypeTheoryAxiomClosure[forward]
If[! MemberQ[allowedClosures, dependencies], Print["Unexpected dependencies. ", dependencies]; Exit[2]]
If[Head[admission[goal, forward]] =!= TypeTheoryEnvironment ||
	! FailureQ[admission[negation[goal], forward]] || ! FailureQ[admission[converse, forward]],
	Print["The forward proof failed its direction check."]; Exit[2]
]
Print["Checked unit total variation for every probability vector. Axioms used ", dependencies]

(* Search in the environment before adding the result just proved. *)
report = Replace[converse, HoldComplete[statement_] :>
	TypeTheoryProofReport[statement, theory, TimeConstraint -> 30, ProgressReporting -> False]]
If[! AssociationQ[report] || report["Status"] =!= "Refuted" || ! MemberQ[allowedClosures, report["Axioms"]] ||
	Head[admission[negation[converse], report["Proof"]]] =!= TypeTheoryEnvironment ||
	! FailureQ[admission[converse, report["Proof"]]],
	Print["Could not check the counterexample. ", InputForm[report]]; Exit[2]
]
Print["Refuted the converse. ", KeyTake[report, {"Method", "Counterexample", "Axioms"}]]
Exit[0]
