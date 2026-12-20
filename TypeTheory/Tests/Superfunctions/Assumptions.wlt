(* ::Package:: *)

(* Tests for Superfunctions/Assumptions.wl: TypeTheoryAssumptions. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]
constructive = TypeTheoryEnvironment["Constructive"]

(* Helper verifying that a returned proof is accepted as a real TypeTheoryTheorem by the trusted kernel *)
theoremAcceptedQ[env_, proof_TypeTheoryProof] :=
	! FailureQ[TypeTheoryEnvironment[env, {TypeTheoryTheorem["checkedSuperfunctionTheorem", proof]}]]
theoremAcceptedQ[___] := False

(* whether one of the assumptions found reads as term, whichever environment handle it carries: an assumption over the
   statement's variables (1 <= c) is open, so DefinitionallyEqualQ cannot compare it, and the handle is not the point *)
SetAttributes[assumptionReadsQ, HoldRest]
assumptionReadsQ[res_List, term_] := MemberQ[Map[heldSurfaceTerm, Lookup[res, "Assumption"]], HoldComplete[term]]

heldSurfaceTerm[TypeTheoryTerm[term_, ___]] := HoldComplete[term]
heldSurfaceTerm[_] := None


(* a congruence of the number-theory environment, written as PureMath's CongruentQ reads *)
congruences = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]
}]


VerificationTest[
	TypeTheoryAssumptions[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude],
	{},
	TestID -> "Assumptions-returns-empty-list-for-already-provable-theorem"
]

VerificationTest[
	(* the proofs of both guards take 2-4 s each on a slow machine, more than the default 15 s leaves them after the
	   other candidates *)
	With[{res = TypeTheoryAssumptions[ForAll[{Typed[n, NonNegativeIntegers]}, n^2 <= 2^n], prelude, TimeConstraint -> 60]},
		{
			Length[res] >= 2,
			AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[prelude, item["Proof"]] && AssociationQ[item["Witness"]]]],
			assumptionReadsQ[res, 4 <= n],
			assumptionReadsQ[res, Not[n == 3]],
			AnyTrue[Lookup[res, "Statement"], Function[s, DefinitionallyEqualQ[s, TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[4 <= n, n^2 <= 2^n]], prelude]]]],
			AnyTrue[Lookup[res, "Statement"], Function[s, DefinitionallyEqualQ[s, TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[Not[n == 3], n^2 <= 2^n]], prelude]]]]
		}
	],
	{True, True, True, True, True, True},
	TestID -> "Assumptions-finds-exact-and-tail-guards-for-n-squared-leq-2-to-n"
]

(* a proof search that runs out of its time says so, as the retry above needs: the time limit's abort could come back
   as a plain abort, tagged "Aborted" *)
VerificationTest[
	With[{resolved = WolframInstitute`TypeTheory`PackageScope`resolveProposition[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[4 <= n, n^2 <= 2^n]], prelude]},
		With[{result = WolframInstitute`TypeTheory`PackageScope`enhancedProveCore[resolved["Environment"], resolved["CoreStatement"], resolved["UniverseParameters"], 0.2]},
			{FailureQ[result], First[result]}
		]
	],
	{True, "TimedOut"},
	TestID -> "Assumptions-proof-search-out-of-time-is-tagged-timed-out"
]

VerificationTest[
	With[{res = TypeTheoryAssumptions[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Subtract[a, b] + b == a], prelude]},
		{
			Length[res] >= 1,
			AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[prelude, item["Proof"]]]],
			assumptionReadsQ[res, b <= a],
			AnyTrue[Lookup[res, "Statement"], Function[s, DefinitionallyEqualQ[s, TypeTheoryTerm[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[b <= a, Subtract[a, b] + b == a]], prelude]]]]
		}
	],
	{True, True, True, True},
	TestID -> "Assumptions-finds-b-leq-a-for-natural-subtraction-cancellation"
]

VerificationTest[
	(* which candidates verify within the default 15 s depends on the machine's load: twice on a busy Mac neither guard
	   came back *)
	With[{res = TypeTheoryAssumptions[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, Implies[a * c == b * c, a == b]], prelude, TimeConstraint -> 60]},
		{
			Length[res] >= 1,
			AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[prelude, item["Proof"]]]],
			assumptionReadsQ[res, 1 <= c] ||
				assumptionReadsQ[res, Not[c == 0]],
			AnyTrue[Lookup[res, "Statement"], Function[s,
				DefinitionallyEqualQ[s, TypeTheoryTerm[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, Implies[1 <= c, Implies[a * c == b * c, a == b]]], prelude]] ||
				DefinitionallyEqualQ[s, TypeTheoryTerm[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, Implies[Not[c == 0], Implies[a * c == b * c, a == b]]], prelude]]
			]],
			! assumptionReadsQ[res, a == b]
		}
	],
	{True, True, True, True, True},
	TestID -> "Assumptions-finds-nonzero-factor-and-filters-trivial-conclusion-for-cancellation"
]

VerificationTest[
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		With[{res = TypeTheoryAssumptions[ForAll[{Typed[n, NonNegativeIntegers]}, 2 Quotient[n, 2] == n], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]},
			{
				assumptionReadsQ[res, Mod[n, 2] == 0],
				AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[numberTheory, item["Proof"]]]]
			}
		]
	],
	{True, True},
	TestID -> "Assumptions-reads-a-solution-with-a-parameter-as-a-congruence"
]

VerificationTest[
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		With[{res = TypeTheoryAssumptions[ForAll[{Typed[a, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Mod[a, s] == a], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]},
			{
				assumptionReadsQ[res, a + 1 <= s],
				MemberQ[Lookup[res, "Method"], "ComparisonGuard"],
				AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[numberTheory, item["Proof"]]]]
			}
		]
	],
	{True, True, True},
	TestID -> "Assumptions-compares-the-statements-terms-where-Reduce-solves-nothing"
]

VerificationTest[
	With[{res = TypeTheoryAssumptions[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[Not[Not[p]], p]], constructive]},
		{
			Length[res] >= 1,
			First[res]["Method"],
			DefinitionallyEqualQ[First[res]["Assumption"], TypeTheoryTerm[ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]], constructive]],
			theoremAcceptedQ[constructive, First[res]["Proof"]]
		}
	],
	{True, "AxiomDiff", True, True},
	TestID -> "Assumptions-discovers-excluded-middle-for-DNE-in-Constructive"
]

VerificationTest[
	With[
		{
			envOp = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[algCarrier, TypeUniverse[1]],
				TypeTheoryAxiom[algOp, algCarrier -> algCarrier -> algCarrier]
			}]
		},
		(* at half a processor the default 15 s found nothing: the catalog's checks need the larger budget's longer steps *)
		With[{res = TypeTheoryAssumptions[ForAll[{Typed[x, algCarrier], Typed[y, algCarrier], Typed[z, algCarrier]}, algOp[algOp[x, y], z] == algOp[x, algOp[z, y]]], envOp, TimeConstraint -> 60]},
			{
				Length[res] >= 1,
				First[res]["Method"],
				DefinitionallyEqualQ[
					First[res]["Assumption"],
					TypeTheoryTerm[
						And[
							ForAll[{Typed[x, algCarrier], Typed[y, algCarrier]}, algOp[x, y] == algOp[y, x]],
							ForAll[{Typed[x, algCarrier], Typed[y, algCarrier], Typed[z, algCarrier]}, algOp[algOp[x, y], z] == algOp[x, algOp[y, z]]]
						],
						envOp
					]
				],
				theoremAcceptedQ[envOp, First[res]["Proof"]]
			}
		]
	],
	{True, "AlgebraicCatalog", True, True},
	TestID -> "Assumptions-discovers-associativity-and-commutativity-from-algebraic-catalog"
]

VerificationTest[
	Module[{openProof, res},
		openProof = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == 0], prelude, {"Introduce"[n]}];
		res = TypeTheoryAssumptions[openProof];
		{Length[res], First[res]["Scope"], TrueQ[First[res]["Verified"]]}
	],
	{1, "GoalHole", True},
	TestID -> "Assumptions-extracts-hole-closing-assumptions-from-open-TypeTheoryProof"
]

(* A prime greater than 3 is coprime to 6. Only primes above 3 count toward this
   hypothesis about integers, so the two smaller primes are absent from its evidence. *)
VerificationTest[
	With[{found = TypeTheoryAssumptions[
		ForAll[{Typed[p, Integers]}, Implies[3 < p, CoprimeQ[p, 6]]],
		congruences, "IncludeOpen" -> True, TimeConstraint -> 30, ProgressReporting -> False
	]},
		With[{guards = Select[found, Function[item, item["Method"] === "PredicateGuard"]]},
			Length[guards] === 1 && (assumptionReadsQ[guards, WolframInstitute`TypeTheory`PackageScope`integerPrime[p]] || assumptionReadsQ[guards, PrimeQ[p]]) &&
				With[{evidence = First[guards]["Evidence"]},
					First[guards]["Verified"] === False && evidence["Checked"] > 0 &&
						evidence["Checked"] === PrimePi[evidence["Bound"]] - 2
				]
		]
	],
	True,
	TestID -> "Predicate-guards-of-integers-can-use-primality-on-the-stated-domain"
]

(* A later premise can rule out a comparison that would otherwise make every instance true.
   Neither the modulus nor the base can be zero. The nine primes up to 23 have 23 positive
   bases each, so their guard has at most 207 examples, even if the search exhausts its sample. *)
VerificationTest[
	With[{found = TypeTheoryAssumptions[ForAll[{Typed[n, Naturals], Typed[a, Naturals]},
		Implies[n >= 1, Implies[a >= 1, "congruent"[a^n, a, n]]]
	], congruences, "IncludeOpen" -> True, TimeConstraint -> 60, ProgressReporting -> False]},
		With[{guards = Select[found, Function[item, item["Method"] === "PredicateGuard"]]},
			assumptionReadsQ[guards, PrimeQ[n]] && ! assumptionReadsQ[found, a == 0] && ! assumptionReadsQ[found, n == 0] &&
				AllTrue[guards, Function[item, 0 < Lookup[item, "Evidence", <||>]["Checked"] <= 207]]
		]
	],
	True,
	TestID -> "Neither-comparison-nor-predicate-guards-count-cases-excluded-by-a-later-premise"
]

(* The missing hypothesis of the naive conjecture is the environment's PrimeQ, open with its evidence.
   The search takes n and a from 0 to 23. At most the 9 prime moduli times 24 bases count. *)
VerificationTest[
	With[{found = TypeTheoryAssumptions[ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[1 <= n, "congruent"[a^n, a, n]]], congruences, "IncludeOpen" -> True, ProgressReporting -> False]},
		With[{guards = Select[found, Function[item, item["Method"] === "PredicateGuard"]]},
			{
				Map[Function[item, Replace[item["Assumption"], TypeTheoryTerm[term_, ___] :> HoldForm[term]]], guards],
				AllTrue[guards, Function[item, ! TrueQ[item["Verified"]] && 100 < Lookup[item, "Evidence", <||>]["Checked"] <= 216]]
			}
		]
	],
	{{HoldForm[PrimeQ[n]]}, True},
	TestID -> "Assumptions-proposes-PrimeQ-as-the-guard-of-the-naive-Fermat-conjecture"
]

VerificationTest[
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		With[{res = TypeTheoryAssumptions[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x y == 0, x == 0]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]},
			{
				assumptionReadsQ[res, Not[y == "integerOfNatural"[0]]],
				AllTrue[res, Function[item, TrueQ[item["Verified"]] && theoremAcceptedQ[numberTheory, item["Proof"]]]]
			}
		]
	],
	{True, True},
	TestID -> "Assumptions-finds-a-nonzero-factor-of-the-integers"
]

