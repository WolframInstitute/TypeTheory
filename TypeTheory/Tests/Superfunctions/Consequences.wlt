(* ::Package:: *)

(* Tests for Superfunctions/Consequences.wl: TypeTheoryConsequences. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]
constructive = TypeTheoryEnvironment["Constructive"]

(* Helper verifying that a returned proof is accepted as a real TypeTheoryTheorem by the trusted kernel *)
theoremAcceptedQ[env_, proof_TypeTheoryProof] :=
	! FailureQ[TypeTheoryEnvironment[env, {TypeTheoryTheorem["checkedSuperfunctionTheorem", proof]}]]
theoremAcceptedQ[___] := False


VerificationTest[
	With[{res = TypeTheoryConsequences[ForAll[{Typed[n, NonNegativeIntegers]}, n^2 <= 2^n], prelude]},
		{
			Length[res],
			First[res]["Consequence"],
			First[res]["Inconsistent"],
			theoremAcceptedQ[prelude, First[res]["Proof"]]
		}
	],
	{1, TypeTheoryTerm[False, prelude], True, True},
	TestID -> "Consequences-short-circuits-to-False-on-inconsistent-proposition"
]

(* The test of a square is a definition over the integers. Applying it to the natural number 2
   refutes the universal hypothesis. The result must be a proof of the negation in this environment. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{squareQ, numbers = TypeTheoryEnvironment["NumberTheory"], read, result},
			squareQ[n_Integer] := n >= 0 && IntegerQ[Sqrt[n]];
			read = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[squareQ, numbers]];
			result = TypeTheoryConsequences[ForAll[{Typed[n, Naturals]}, squareQ[n]], read, ProgressReporting -> False, TimeConstraint -> 30];
			Length[result] === 1 && TrueQ[First[result]["Inconsistent"]] &&
				First[result]["Consequence"] === TypeTheoryTerm[False, read] && theoremAcceptedQ[read, First[result]["Proof"]]
		]
	],
	True,
	TestID -> "A-checked-numeric-instance-can-refute-a-hypothesis-about-a-named-function"
]

(* A counterexample reported by the running code is not a proof about a different definition. *)
VerificationTest[
	Module[{disagree, read, result},
		disagree[_Integer] := False;
		read = TypeTheoryEnvironment[prelude, {TypeTheoryDefinition[disagree, Function[{Typed[n, Naturals]}, 0 <= n]]}];
		result = TypeTheoryConsequences[ForAll[{Typed[n, Naturals]}, disagree[n]], read, ProgressReporting -> False, TimeConstraint -> 5];
		{
			Head[read], disagree[0], theoremAcceptedQ[read, TypeTheoryProof[disagree[0], read, {"Decide"}]],
			ListQ[result] && NoneTrue[result, TrueQ[#["Inconsistent"]] &]
		}
	],
	{TypeTheoryEnvironment, False, True, True},
	TestID -> "A-numeric-disagreement-alone-cannot-make-a-hypothesis-inconsistent"
]

VerificationTest[
	With[{envF = TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[involFn, NonNegativeIntegers -> NonNegativeIntegers]}]},
		With[{res = TypeTheoryConsequences[ForAll[{Typed[x, NonNegativeIntegers]}, involFn[involFn[x]] == x], envF, TimeConstraint -> 30]},
			{
				Length[res] >= 3,
				AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[envF, item["Proof"]]]],
				AnyTrue[Lookup[res, "Consequence"], Function[c, DefinitionallyEqualQ[c, TypeTheoryTerm[ForAll[{Typed[y, NonNegativeIntegers]}, Exists[{Typed[x, NonNegativeIntegers]}, involFn[x] == y]], envF]]]],
				AnyTrue[Lookup[res, "Consequence"], Function[c, DefinitionallyEqualQ[c, TypeTheoryTerm[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[involFn[x] == involFn[y], x == y]], envF]]]],
				AnyTrue[Lookup[res, "Consequence"], Function[c, DefinitionallyEqualQ[c, TypeTheoryTerm[ForAll[{Typed[x, NonNegativeIntegers]}, involFn[involFn[involFn[x]]] == involFn[x]], envF]]]]
			}
		]
	],
	{True, True, True, True, True},
	TestID -> "Consequences-derives-injectivity-and-surjectivity-from-involution"
]

VerificationTest[
	With[
		{
			envXY = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[xCircle, NonNegativeIntegers],
				TypeTheoryAxiom[yCircle, NonNegativeIntegers]
			}]
		},
		With[{res = TypeTheoryConsequences[xCircle^2 + yCircle^2 == 25, envXY]},
			{
				Length[res] >= 2,
				AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[envXY, item["Proof"]]]],
				MemberQ[Lookup[res, "Consequence"], TypeTheoryTerm[xCircle <= 5, envXY]],
				MemberQ[Lookup[res, "Consequence"], TypeTheoryTerm[yCircle <= 5, envXY]]
			}
		]
	],
	{True, True, True, True},
	TestID -> "Consequences-projects-tight-bounds-from-circle-equation"
]

VerificationTest[
	With[{res = TypeTheoryConsequences[ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]], constructive]},
		{
			Length[res] >= 3,
			AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[constructive, item["Proof"]]]],
			AnyTrue[Lookup[res, "Consequence"], Function[c, DefinitionallyEqualQ[c, TypeTheoryTerm[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[Not[Not[p]], p]], constructive]]]],
			AnyTrue[Lookup[res, "Consequence"], Function[c, DefinitionallyEqualQ[c, TypeTheoryTerm[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Implies[Implies[p, q], p], p]], constructive]]]],
			AnyTrue[Lookup[res, "Consequence"], Function[c, DefinitionallyEqualQ[c, TypeTheoryTerm[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Implies[Not[q], Not[p]], Implies[p, q]]], constructive]]]]
		}
	],
	{True, True, True, True, True},
	TestID -> "Consequences-derives-classical-principles-from-excluded-middle-in-Constructive"
]

VerificationTest[
	With[
		{
			envAB = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[aOrd, NonNegativeIntegers],
				TypeTheoryAxiom[bOrd, NonNegativeIntegers]
			}]
		},
		With[{res = TypeTheoryConsequences[And[aOrd <= bOrd, bOrd <= aOrd], envAB]},
			{
				MemberQ[Lookup[res, "Consequence"], TypeTheoryTerm[aOrd == bOrd, envAB]],
				AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[envAB, item["Proof"]]]]
			}
		]
	],
	{True, True},
	TestID -> "Consequences-forward-chains-antisymmetry-to-equality"
]

(* a universal statement with a decidable premise, specialized where the premise holds: of an even period, the period 2,
   the period 0 dropped as trivial *)
VerificationTest[
	With[{consequences = TypeTheoryConsequences[
		ForAll[{n, x}, Implies[Divisible[n, 2], periodicFunction[n + x] == periodicFunction[x]]],
		TypeTheoryEnvironment["NumberTheory", {TypeTheoryAxiom[periodicFunction, NonNegativeIntegers -> NonNegativeIntegers]}],
		TimeConstraint -> 60,
		ProgressReporting -> False
	]},
		Map[
			Function[item, Replace[item["Consequence"], TypeTheoryTerm[term_, ___] :> HoldForm[term]]],
			Select[consequences, Function[item, item["Method"] === "PremiseSpecialization"]]
		]
	],
	{HoldForm[ForAll[{Typed[x, NonNegativeIntegers]}, periodicFunction[2 + x] == periodicFunction[x]]]},
	TestID -> "Consequences-specializes-a-decidable-premise-where-it-holds"
]

(* A left inverse between two different types gives two consequences.
   Injectivity belongs to the inner function and surjectivity to the
   outer one. A proof must establish exactly its own direction. *)
VerificationTest[
	Block[{sourceType, targetType, encode, decode},
		With[{environment = TypeTheoryEnvironment["Constructive", {
			TypeTheoryAxiom[sourceType, TypeUniverse[1]],
			TypeTheoryAxiom[targetType, TypeUniverse[1]],
			TypeTheoryAxiom[encode, sourceType -> targetType],
			TypeTheoryAxiom[decode, targetType -> sourceType]
		}]},
			AllTrue[{
				HoldComplete[ForAll[{Typed[x, sourceType]}, decode[encode[x]] == x]],
				HoldComplete[ForAll[{Typed[x, sourceType]}, x == decode[encode[x]]]]
			}, Function[held, Replace[held, HoldComplete[law_] :>
				With[{items = TypeTheoryConsequences[
					law, environment,
					ProgressReporting -> False, TimeConstraint -> 12
				]},
					ListQ[items] && AllTrue[items, Function[item, TrueQ[item["Verified"]]]] &&
					AnyTrue[items, Function[item, With[{proof = item["Proof"]},
						Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["encodingInjective",
							law \[Implies]
								ForAll[{Typed[x, sourceType], Typed[y, sourceType]}, encode[x] == encode[y] \[Implies] x == y],
							proof
						]}]] === TypeTheoryEnvironment
					]]] &&
					AnyTrue[items, Function[item, With[{proof = item["Proof"]},
						Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["decodingSurjective",
							law \[Implies]
								ForAll[{Typed[x, sourceType]}, Exists[{Typed[y, targetType]}, decode[y] == x]],
							proof
						]}]] === TypeTheoryEnvironment &&
						FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["encodingSurjective",
							law \[Implies]
								ForAll[{Typed[y, targetType]}, Exists[{Typed[x, sourceType]}, encode[x] == y]],
							proof
						]}]]
					]]]
				]
			]]]
		]
	],
	True,
	TestID -> "A-left-inverse-makes-the-encoding-injective-and-the-decoding-surjective"
]
