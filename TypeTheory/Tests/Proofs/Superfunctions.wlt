(* ::Package:: *)

(* Tests for Proofs/Superfunctions.wl: TypeTheoryDetermine, TypeTheoryAssumptions,
   TypeTheoryConsequences, and TypeTheoryTermination. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]
constructive = TypeTheoryEnvironment["Constructive"]
integers = TypeTheoryEnvironment["Integers"]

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


(* ::Section:: *)
(*Trust Boundary and Input Guards*)


VerificationTest[
	FreeQ[WolframInstitute`TypeTheory`PackageScope`$trustedSources, s_String /; StringContainsQ[s, "Superfunctions"]],
	True,
	TestID -> "Superfunctions-is-outside-the-kernel-trust-boundary"
]

VerificationTest[
	{
		MatchQ[TypeTheoryDetermine[_Association], _TypeTheoryDetermine],
		MatchQ[TypeTheoryAssumptions[_Association], _TypeTheoryAssumptions],
		MatchQ[TypeTheoryConsequences[_Association], _TypeTheoryConsequences],
		FailureQ[TypeTheoryDetermine[NonNegativeIntegers, prelude]],
		TypeTheoryDetermine[NonNegativeIntegers, prelude]["Tag"]
	},
	{True, True, True, True, "NotAProposition"},
	TestID -> "Pattern-inputs-stay-unevaluated-and-non-propositions-fail"
]

VerificationTest[
	Block[{n = 99},
		With[{r = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]},
			{r["Status"], theoremAcceptedQ[prelude, r["Proof"]]}
		]
	],
	{"Proved", True},
	TestID -> "Surface-propositions-stay-held-when-symbols-have-values"
]


(* ::Section:: *)
(*TypeTheoryDetermine*)


VerificationTest[
	With[
		{
			rTrue = TypeTheoryDetermine[2 + 2 == 4, prelude],
			rFalse = TypeTheoryDetermine[2 + 2 == 5, prelude]
		},
		{
			rTrue["Status"], rTrue["ComputationallyDecidable"], rTrue["Method"], theoremAcceptedQ[prelude, rTrue["Proof"]],
			rFalse["Status"], rFalse["ComputationallyDecidable"], rFalse["Method"], theoremAcceptedQ[prelude, rFalse["Proof"]]
		}
	],
	{"Proved", True, "Decide", True, "Refuted", True, "Decide", True},
	TestID -> "Determine-decides-closed-decidable-propositions-with-kernel-proofs"
]

VerificationTest[
	With[{r = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, n^2 <= 2^n], prelude]},
		{r["Status"], r["Counterexample"], r["Method"], theoremAcceptedQ[prelude, r["Proof"]]}
	],
	{"Refuted", <|"n" -> 3|>, "Counterexample", True},
	TestID -> "Determine-refutes-false-universal-conjecture-with-counterexample"
]

VerificationTest[
	With[
		{
			rInd = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude],
			rInt = TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, x <= y + 1]], integers]
		},
		{
			rInd["Status"], theoremAcceptedQ[prelude, rInd["Proof"]],
			rInt["Status"], theoremAcceptedQ[integers, rInt["Proof"]]
		}
	],
	{"Proved", True, "Proved", True},
	TestID -> "Determine-proves-inductive-natural-and-integer-linear-theorems"
]

VerificationTest[
	With[{r = TypeTheoryDetermine[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[Not[Not[p]], p]], constructive]},
		{
			r["Status"],
			r["Details"]["ClassicallyProvable"],
			Length[r["Details"]["RequiredAxioms"]] > 0,
			theoremAcceptedQ[prelude, r["Details"]["ClassicalProof"]]
		}
	],
	{"Undetermined", True, True, True},
	TestID -> "Determine-reports-Undetermined-and-classical-axiom-gap-in-Constructive"
]

VerificationTest[
	With[{envF = TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[opaqueInv, NonNegativeIntegers -> NonNegativeIntegers]}]},
		With[{r = TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers]}, opaqueInv[opaqueInv[x]] == x], envF]},
			{
				r["Status"],
				r["Method"],
				theoremAcceptedQ[envF, r["Models"]["TrueModel"]["Proof"]],
				theoremAcceptedQ[envF, r["Models"]["FalseModel"]["Proof"]]
			}
		]
	],
	{"Independent", "CertifiedModelIndependence", True, True},
	TestID -> "Determine-certifies-independence-via-kernel-checked-models-for-opaque-function"
]

VerificationTest[
	With[
		{
			envMagma = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[magmaCarrier, TypeUniverse[1]],
				TypeTheoryAxiom[magmaOp, magmaCarrier -> magmaCarrier -> magmaCarrier]
			}]
		},
		With[{r = TypeTheoryDetermine[ForAll[{Typed[x, magmaCarrier], Typed[y, magmaCarrier]}, magmaOp[x, y] == magmaOp[y, x]], envMagma]},
			{
				r["Status"],
				r["Method"],
				theoremAcceptedQ[envMagma, r["Models"]["TrueModel"]["Proof"]],
				theoremAcceptedQ[envMagma, r["Models"]["FalseModel"]["Proof"]]
			}
		]
	],
	{"Independent", "CertifiedModelIndependence", True, True},
	TestID -> "Determine-certifies-independence-over-opaque-carrier-via-finite-models"
]

VerificationTest[
	With[{term = TypeTheoryTerm[2 + 3 == 5, prelude]},
		TypeTheoryDetermine[term]["Status"]
	],
	"Proved",
	TestID -> "Determine-accepts-a-TypeTheoryTerm-in-its-own-environment"
]


(* ::Section:: *)
(*TypeTheoryAssumptions*)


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

(* a candidate whose proof runs out of its first 2.5 s retries with twice its share of the time left, at least 5 s,
   bounded by the deadline, and 10 s without a deadline; with a fixed 2.5 s, 4 <= n above was lost on a kernel where
   its proof takes 2.9 s *)
VerificationTest[
	With[
		{
			retryAt = Function[{secondsLeft, candidatesLeft},
				Block[{WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`$superfunctionDeadline = AbsoluteTime[] + secondsLeft},
					WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`retryProofBudget[2.5, candidatesLeft]
				]
			]
		},
		{
			9 < retryAt[10, 2] <= 10,
			retryAt[10, 20],
			retryAt[-1, 3],
			retryAt[Infinity, 3]
		}
	],
	{True, 5., 0.2, 10.},
	TestID -> "Assumptions-retry-proof-budget-scales-with-the-time-left"
]

(* every step's time limit scales with the budget: unchanged at the default 15 s, four times at 60 s, and four times
   without a time limit, so that no step runs unbounded *)
VerificationTest[
	{
		WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`superfunctionScale /@ {15, 60, 5, Infinity},
		Block[{WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`$superfunctionScale = 4},
			WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`budgetScaled[2.5]
		],
		WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`budgetScaled[2.5]
	},
	{{1, 4, 1/3, 4}, 10., 2.5},
	TestID -> "Assumptions-step-time-limits-scale-with-the-budget"
]

(* a proof search that runs out of its time says so, as the retry above needs: the time limit's abort could come back
   as a plain abort, tagged "Aborted" *)
VerificationTest[
	With[{resolved = WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`resolveProposition[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[4 <= n, n^2 <= 2^n]], prelude]},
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


(* ::Section:: *)
(*TypeTheoryConsequences*)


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


(* ::Section:: *)
(*TypeTheoryTermination*)


VerificationTest[
	With[{r = TypeTheoryTermination[rwA[rwB[0]], {rwA[rwB[x_]] :> rwB[rwA[x]]}]},
		{r["Status"], r["Steps"], TrueQ[r["Verified"]], MatchQ[r["Proof"], _TypeTheoryProof]}
	],
	{"Terminating", 1, True, True},
	TestID -> "Termination-certifies-pointwise-rewrite-termination"
]

VerificationTest[
	With[{r = TypeTheoryTermination[{rwA[rwB[x_]] :> rwB[rwA[x]]}]},
		{r["Status"], r["Method"], TrueQ[r["Verified"]], MatchQ[r["Proof"], _TypeTheoryProof]}
	],
	{"Terminating", "PolynomialWeightInterpretation", True, True},
	TestID -> "Termination-certifies-global-TRS-termination-via-polynomial-weights"
]

VerificationTest[
	Module[{lassoFn, r},
		lassoFn[x_] := lassoFn[x];
		r = TypeTheoryTermination[lassoFn[0]];
		{r["Status"], r["Method"], r["Cycle"]["Period"], TrueQ[r["Verified"]], MatchQ[r["Proof"], _TypeTheoryProof]}
	],
	{"NonTerminating", "LassoCycleInduction", 1, True, True},
	TestID -> "Termination-certifies-pointwise-lasso-cycle-non-termination"
]

VerificationTest[
	Module[{growFn, r},
		growFn[x_] := growFn[x + 1];
		r = TypeTheoryTermination[growFn, "Meaning" -> "Rules"];
		{r["Status"], r["Method"], TrueQ[r["Verified"]], MatchQ[r["Proof"], _TypeTheoryProof]}
	],
	{"NonTerminating", "SelfEmbeddingDivergenceInvariant", True, True},
	TestID -> "Termination-certifies-unbounded-self-embedding-divergence"
]

VerificationTest[
	Module[{growInteger, applyLoop, constructor, peel, successor, r},
		growInteger[a_Integer] := growInteger[a + 1];
		applyLoop[constructor[x_]] := applyLoop[Apply[constructor, {x}]];
		peel[successor[x_]] := peel[x];
		r = TypeTheoryTermination[growInteger, ProgressReporting -> False];
		{
			r["Status"],
			r["Method"],
			theoremAcceptedQ[integers, r["Proof"]],
			TypeTheoryTermination[applyLoop, ProgressReporting -> False]["Status"],
			TypeTheoryTermination[{constructor[successor[x_]] :> constructor[Apply[successor, {x}]]}, ProgressReporting -> False]["Status"],
			TypeTheoryTermination[peel, ProgressReporting -> False]["Method"]
		}
	],
	{"NonTerminating", "DivergenceInvariant", True, "Undetermined", "Undetermined", "PolynomialWeightInterpretation"},
	TestID -> "Termination-weighs-no-pattern-syntax-and-no-right-side-that-evaluates"
]

VerificationTest[
	Module[{literalBase, baseCalls, loopThenRecursion, r},
		literalBase[0] := 0;
		literalBase[n_Integer] := literalBase[n - 1];
		baseCalls[n_Integer] := If[n <= 0, baseCalls[5], baseCalls[n - 1]];
		loopThenRecursion[n_Integer] := Module[{i = n}, While[i > 0, i--]; loopThenRecursion[n]];
		r = TypeTheoryTermination[literalBase, ProgressReporting -> False];
		{
			r["Status"],
			r["Precondition"],
			theoremAcceptedQ[integers, r["TerminationProof"]],
			theoremAcceptedQ[integers, r["NonTerminationProof"]],
			TypeTheoryTermination[baseCalls, ProgressReporting -> False]["Status"],
			TypeTheoryTermination[loopThenRecursion, ProgressReporting -> False]["Status"]
		}
	],
	{"ConditionallyTerminating", "0 <= n", True, True, "Undetermined", "Undetermined"},
	TestID -> "Termination-models-literal-base-cases-and-refuses-calls-outside-the-recursion"
]

VerificationTest[
	Module[{sumLoop, r},
		sumLoop[n_Integer] := Module[{i = n, s = 0}, While[i > 0, s += i; i--]; s];
		r = TypeTheoryTermination[sumLoop];
		{r["Status"], r["Method"], r["Measure"], TrueQ[r["Verified"]], theoremAcceptedQ[integers, r["Proof"]]}
	],
	{"Terminating", "FarkasAffineRankingFunction", "i", True, True},
	TestID -> "Termination-certifies-While-loop-via-Farkas-affine-ranking-function"
]

VerificationTest[
	Module[{factFn, r},
		factFn[n_Integer] := If[n == 0, 1, n * factFn[n - 1]];
		r = TypeTheoryTermination[factFn];
		{
			r["Status"],
			r["Precondition"],
			r["NonTerminationWitness"],
			TrueQ[r["Verified"]],
			theoremAcceptedQ[integers, r["TerminationProof"]],
			theoremAcceptedQ[integers, r["NonTerminationProof"]]
		}
	],
	{"ConditionallyTerminating", "0 <= n", <|"n" -> -1|>, True, True, True},
	TestID -> "Termination-certifies-conditional-termination-and-divergence-witness-for-factorial"
]

VerificationTest[
	Module[{doubleInt, r},
		doubleInt[n_Integer] := 2 * n;
		r = TypeTheoryTermination[doubleInt, "Meaning" -> "Function"];
		{r["Status"], r["Method"], TrueQ[r["Verified"]]}
	],
	{"Terminating", "StructuralRecursor", True},
	TestID -> "Termination-certifies-total-formalized-function-by-structural-recursion"
]

VerificationTest[
	{
		TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, ProgressReporting -> False]["Status"],
		TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, ProgressReporting -> True]["Status"],
		Length[TypeTheoryAssumptions[ForAll[{Typed[n, NonNegativeIntegers]}, n^2 <= 2^n], prelude, ProgressReporting -> False]] >= 1,
		First[TypeTheoryConsequences[ForAll[{Typed[n, NonNegativeIntegers]}, n^2 <= 2^n], prelude, ProgressReporting -> False]]["Inconsistent"],
		TypeTheoryTermination[rwA[rwB[0]], {rwA[rwB[x_]] :> rwB[rwA[x]]}, ProgressReporting -> False]["Status"]
	},
	{"Proved", "Proved", True, True, "Terminating"},
	TestID -> "ProgressReporting-option-works-across-all-four-superfunctions"
]


(* ::Section:: *)
(*Number Theory: Instances Evaluated by Name*)


(* a congruence of the number-theory environment, written as PureMath's CongruentQ reads *)
congruences = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]
}]

(* the naive conjecture that every modulus behaves as a prime is refuted at its smallest counterexample, by an instance
   the search finds false and the kernel decides, premise by premise; the refutation is a theorem *)
VerificationTest[
	With[{result = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[1 <= n, "congruent"[a^n, a, n]]], congruences, ProgressReporting -> False]},
		{result["Status"], result["Counterexample"], result["Method"], theoremAcceptedQ[congruences, result["Proof"]]}
	],
	{"Refuted", <|"n" -> 4, "a" -> 2|>, "InstanceSearch", True},
	TestID -> "Determine-refutes-the-naive-Fermat-conjecture-at-4-by-instance-search"
]

(* a guard too weak is refuted too: the odd moduli fail at 9 *)
VerificationTest[
	TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[n >= 3 && OddQ[n], "congruent"[a^n, a, n]]], congruences, ProgressReporting -> False]["Counterexample"],
	<|"n" -> 9, "a" -> 2|>,
	TestID -> "Determine-refutes-the-odd-guard-at-9"
]

(* Fermat's little theorem, out of the heuristics' reach, is undetermined with the evidence of the instances it holds on,
   PrimeQ evaluated by its name *)
VerificationTest[
	With[{result = TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], "congruent"[a^p, a, p]]], congruences, ProgressReporting -> False]},
		{result["Status"], Lookup[Lookup[result["Details"], "Evidence", <||>], "Checked", 0] > 100}
	],
	{"Undetermined", True},
	TestID -> "Determine-leaves-Fermat's-theorem-undetermined-with-evidence"
]

(* the missing hypothesis of the naive conjecture is the environment's PrimeQ, open with its evidence *)
VerificationTest[
	With[{found = TypeTheoryAssumptions[ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[1 <= n, "congruent"[a^n, a, n]]], congruences, "IncludeOpen" -> True, ProgressReporting -> False]},
		With[{guards = Select[found, Function[item, item["Method"] === "PredicateGuard"]]},
			{
				Map[Function[item, Replace[item["Assumption"], TypeTheoryTerm[term_, ___] :> HoldForm[term]]], guards],
				AllTrue[guards, Function[item, ! TrueQ[item["Verified"]] && Lookup[item, "Evidence", <||>]["Checked"] > 100]]
			}
		]
	],
	{{HoldForm[PrimeQ[n]]}, True},
	TestID -> "Assumptions-proposes-PrimeQ-as-the-guard-of-the-naive-Fermat-conjecture"
]

(* a predicate named by a function of the language stays a named call on a variable, so that PrimeQ of a symbol, which
   the language takes as False, is never evaluated; a search calls it on numbers only *)
VerificationTest[
	With[{x = Subscript[\[FormalX], 1]},
		Block[{WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`$namedCalls = True},
			With[{translated = WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`corePropToWolfram[
				congruences,
				<||>,
				<|"x" -> x|>,
				WolframInstitute`TypeTheory`PackageScope`application[
					WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[PrimeQ], {}],
					WolframInstitute`TypeTheory`PackageScope`freeVariable["x"]
				]
			]},
				{
					MatchQ[translated, WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`namedCall[HoldComplete[PrimeQ]][x]],
					WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`instanceTruth[translated, {x}, {7}],
					WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`instanceTruth[translated, {x}, {9}]
				}
			]
		]
	],
	{True, True, False},
	TestID -> "A-named-call-stays-inert-on-a-variable-and-computes-on-numbers"
]

(* the libraries' remainder at a divisor 0 is the dividend, also where the search puts the 0 in after translating: the
   bound on the remainder fails at s == 0 *)
VerificationTest[
	KeyTake[TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Mod[n, s] < s], congruences, ProgressReporting -> False], {"Status", "Counterexample"}],
	<|"Status" -> "Refuted", "Counterexample" -> <|"n" -> 0, "s" -> 0|>|>,
	TestID -> "Determine-refutes-the-remainder-bound-at-a-divisor-0"
]


(* ::Section:: *)
(*Number Theory: the Environment's Theorems*)


(* the prover takes instances of the environment's theorems at the statement's subterms as hypotheses: the remainder of
   a sum, Mod[a + c, s] == Mod[Mod[a, s] + Mod[c, s], s] of "remainderAddition", proves that a congruence respects sums,
   and the proof is a theorem of the environment; the integers' environment, without those theorems, proves nothing *)
VerificationTest[
	{
		With[
			{result = TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a + c, s] == Mod[b + c, s]]]], congruences, ProgressReporting -> False]},
			{result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}
		],
		TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a + c, s] == Mod[b + c, s]]]], TypeTheoryEnvironment["Integers"], ProgressReporting -> False]["Status"]
	},
	{{"Proved", True}, "Undetermined"},
	TestID -> "Determine-proves-that-a-congruence-respects-sums-from-the-environment's-theorems"
]

(* backward: the conclusion Mod[n, s] == r of "remainderUnique" matches the target, and the quotient q, which no subterm
   shows, is solved from its premise n == s q + r: Quotient[n, s] + 1 for Mod[n + s, s], b + Quotient[a, s] for
   Mod[a + s b, s]; of "quotientUnique" the remainder Mod[n, s] *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[n + s, s] == Mod[n, s]]], congruences, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a + s b, s] == Mod[a, s]]], congruences, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Quotient[n + s, s] == Quotient[n, s] + 1]], congruences, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 3],
	TestID -> "Determine-proves-remainders-and-quotients-by-uniqueness-with-the-quotient-solved"
]

(* induction with the environment's theorems: in the step of the exponent, a^(n + 1) is a^n a, and the remainder of
   products with the induction hypothesis closes it; the power law also rewrites by "remainderIdempotent" at
   Mod[Mod[a, s], s], which only an instance's right side shows; TimeConstraint scales the proof's slice *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a^n, s] == Mod[b^n, s]]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a^n, s] == Mod[Mod[a, s]^n, s]]], congruences, TimeConstraint -> 45, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 2],
	TestID -> "Determine-proves-the-power-laws-of-Mod-by-induction-with-the-environment's-theorems"
]

(* the congruence as PureMath writes CongruentQ, m > 0 && Divisible[a - b, m], is an equivalence and respects sums,
   products and powers: its conjunctions split, the casts of x + z folded into one, "equalRemaindersOfDivisible" at the
   hypothesis and "divisibleOfEqualRemainders" backward at the target, whose premise of remainders the prover proves
   again, by induction for the power *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[y, x, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], Implies["congruent"[y, z, m], "congruent"[x, z, m]]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[x + z, y + z, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[x z, y z, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[x^n, y^n, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 5],
	TestID -> "Determine-proves-that-CongruentQ-is-a-congruence"
]

(* Fermat's little theorem as an outline of statements, each proved by Determine from those before it, which the
   environment assumes: Pascal's rule for the partial sums of (a + 1)^n, the binomial theorem, the sums below a prime,
   the freshman's dream and Fermat's little theorem; the library has the Binomial identities and the cancellation of a
   unit by a prime, by which a prime divides C(p, k + 1). The freshman's dream splits the prime into q + 1, and the
   binomial theorem rewrites (a + 1)^q (a + 1), the one form of (a + 1)^(q + 1), before the remainder of a product
   splits it; Binomial[q + 1, q + 1] == 1 reduces before Pascal's rule expands it. *)
fermatVocabulary = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["binomialSum", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			Binomial[n, 0] a^0,
			Function[{Typed[j, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + Binomial[n, j + 1] a^(j + 1)],
			m
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]]
}]

fermatSteps = TypeTheoryEnvironment[fermatVocabulary, {
	TypeTheoryTheorem["binomialSumSuccessor", TypeTheoryProof[
		ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "binomialSum"[n, a, m + 1] == "binomialSum"[n, a, m] + Binomial[n, m + 1] a^(m + 1)],
		fermatVocabulary,
		{"Introduce"[n, a, m], "Reflexivity"}
	]],
	TypeTheoryAxiom["binomialSumPascal", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "binomialSum"[n + 1, a, m + 1] == "binomialSum"[n, a, m + 1] + a "binomialSum"[n, a, m]]],
	TypeTheoryAxiom["binomialTheorem", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, (a + 1)^n == "binomialSum"[n, a, n]]],
	TypeTheoryAxiom["primeDividesBinomial", ForAll[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[k + 1 < p, Mod[Binomial[p, k + 1], p] == 0]]]],
	TypeTheoryAxiom["binomialSumBelowPrime", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[m < p, Mod["binomialSum"[p, a, m], p] == 1]]]],
	TypeTheoryAxiom["freshmansDream", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[(a + 1)^p, p] == Mod[a^p + 1, p]]]]
}]

VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[fermatSteps, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[k + 1 < p, Mod[Binomial[p, k + 1], p] == 0]]], fermatSteps, TimeConstraint -> 120, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[m < p, Mod["binomialSum"[p, a, m], p] == 1]]], fermatSteps, TimeConstraint -> 120, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[(a + 1)^p, p] == Mod[a^p + 1, p]]], fermatSteps, TimeConstraint -> 120, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[a^p, p] == Mod[a, p]]], fermatSteps, TimeConstraint -> 120, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 4],
	TestID -> "Determine-proves-each-step-of-Fermat's-little-theorem-from-those-before"
]

(* by contradiction: a negated target is a hypothesis with False as the target, and an instance's conclusion meets the
   negation of a hypothesis, or its disjuncts each do, as Euclid's lemma's against Not[Mod[a, p] == 0] and
   Not[Mod[b, p] == 0]; an order by its totality, the other case refuted so, as k <= n where Binomial[n, k] is not 0, since
   n < k makes it 0 by "binomialVanishes" *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[TypeTheoryEnvironment["NumberTheory"], result["Proof"]]}],
		{
			TypeTheoryDetermine[
				ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[Not[Mod[a, p] == 0], Implies[Not[Mod[b, p] == 0], Not[Mod[a b, p] == 0]]]]],
				"NumberTheory",
				TimeConstraint -> 30,
				ProgressReporting -> False
			],
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[Not[Binomial[n, k] == 0], k <= n]], "NumberTheory", TimeConstraint -> 30, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 2],
	TestID -> "Determine-proves-by-contradiction-and-by-the-totality-of-an-order"
]

(* induction for every value of another variable, with a split in its step: choose[n, k], Pascal's rule by recursion on
   k first, is 0 above n, by induction on n for every k, at k the cases 0 and j + 1 and the hypothesis at j and j + 1;
   and choose[n, 1] == n, where Pascal's rule choose[n + 1, k + 1] matches choose[n + 1, 1] with k == 0 *)
chooseDefined = TypeTheoryEnvironment["Integers", {
	TypeTheoryDefinition["choose", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[j, NonNegativeIntegers]}, 1],
			Function[{Typed[i, NonNegativeIntegers], Typed[c, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[j, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[m, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, c[m] + r], j]
			]],
			k
		][n]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]]
}]
chooseRules = TypeTheoryEnvironment[chooseDefined, {
	TypeTheoryTheorem["chooseZero", TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, "choose"[n, 0] == 1], chooseDefined, {"Introduce"[n], "Reflexivity"}]],
	TypeTheoryTheorem["chooseZeroSuccessor", TypeTheoryProof[ForAll[{Typed[k, NonNegativeIntegers]}, "choose"[0, k + 1] == 0], chooseDefined, {"Introduce"[k], "Reflexivity"}]],
	TypeTheoryTheorem["choosePascal", TypeTheoryProof[
		ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "choose"[n + 1, k + 1] == "choose"[n, k] + "choose"[n, k + 1]],
		chooseDefined,
		{"Introduce"[n, k], "Reflexivity"}
	]]
}]

VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[chooseRules, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[n < k, "choose"[n, k] == 0]], chooseRules, TimeConstraint -> 60, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, "choose"[n, 1] == n], chooseRules, TimeConstraint -> 60, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 2],
	TestID -> "Determine-proves-by-induction-for-every-k-with-a-split-and-matches-a-number-as-a-successor"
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
