(* ::Package:: *)

(* Tests for Superfunctions/Termination.wl: TypeTheoryTermination. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

integers = TypeTheoryEnvironment["Integers"]

(* Helper verifying that a returned proof is accepted as a real TypeTheoryTheorem by the trusted kernel *)
theoremAcceptedQ[env_, proof_TypeTheoryProof] :=
	! FailureQ[TypeTheoryEnvironment[env, {TypeTheoryTheorem["checkedSuperfunctionTheorem", proof]}]]
theoremAcceptedQ[___] := False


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
