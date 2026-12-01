(* ::Package:: *)

(* Tests for Superfunctions/Common.wl: the superfunctions' shared ground: the trust boundary, held inputs, the time budget and progress reporting. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

(* Helper verifying that a returned proof is accepted as a real TypeTheoryTheorem by the trusted kernel *)
theoremAcceptedQ[env_, proof_TypeTheoryProof] :=
	! FailureQ[TypeTheoryEnvironment[env, {TypeTheoryTheorem["checkedSuperfunctionTheorem", proof]}]]
theoremAcceptedQ[___] := False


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

(* a candidate whose proof runs out of its first 2.5 s retries with twice its share of the time left, at least 5 s,
   bounded by the deadline, and 10 s without a deadline; with a fixed 2.5 s, 4 <= n above was lost on a kernel where
   its proof takes 2.9 s *)
VerificationTest[
	With[
		{
			retryAt = Function[{secondsLeft, candidatesLeft},
				Block[{WolframInstitute`TypeTheory`PackageScope`$superfunctionDeadline = AbsoluteTime[] + secondsLeft},
					WolframInstitute`TypeTheory`PackageScope`retryProofBudget[2.5, candidatesLeft]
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
		WolframInstitute`TypeTheory`PackageScope`superfunctionScale /@ {15, 60, 5, Infinity},
		Block[{WolframInstitute`TypeTheory`PackageScope`$superfunctionScale = 4},
			WolframInstitute`TypeTheory`PackageScope`budgetScaled[2.5]
		],
		WolframInstitute`TypeTheory`PackageScope`budgetScaled[2.5]
	},
	{{1, 4, 1/3, 4}, 10., 2.5},
	TestID -> "Assumptions-step-time-limits-scale-with-the-budget"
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

VerificationTest[
	(* the superfunctions build their proof states with ProofStates.wl's helpers, which record the tactics applied, and
	   keep no copies of their own *)
	{
		KeyExistsQ[First[WolframInstitute`TypeTheory`PackageScope`newProofState[prelude, WolframInstitute`TypeTheory`PackageScope`coreConstant[HoldComplete[True]], {}]], "Tactics"],
		ListQ[TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, ProgressReporting -> False]["Proof"]["Tactics"]]
	},
	{True, True},
	TestID -> "Superfunctions-share-the-proof-states-of-ProofStates"
]
