(* Input to formalize_pure_math.wls with --statements. The identifier of
   each false claim begins with "refute". Every row needs a checked proof
   of the statement or its negation. *)

{
	(* The three definitions use the same sum of proper divisors. *)
	{"perfectSix", {AbundantQ, DeficientQ, AliquotSum},
		AliquotSum[6] == 6 && ! AbundantQ[6] && ! DeficientQ[6]},
	{"incompatible", {AbundantQ, DeficientQ},
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			! (AbundantQ[n] && DeficientQ[n])]},
	{"refuteDichotomy", {AbundantQ, DeficientQ},
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			AbundantQ[n] || DeficientQ[n]]},
	{"abundantWitness", {AbundantQ},
		Exists[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]}, AbundantQ[n]]},

	(* A natural exponent is sufficient for the sum of divisor counts. *)
	{"divisorCounts", {Typed[SummatoryDivisor, Naturals -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals]},
		SummatoryDivisor[0, 6] == 14},
	{"signedResidue", {QuadraticResidueQ},
		QuadraticResidueQ[-1, 5] && ! QuadraticResidueQ[-1, 3]},
	{"refuteCongruence", {CongruentQ}, CongruentQ[2, 3, 2]},
	{"refutePrimeTest", {FermatPrimeQ, PierpontPrimeQ},
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			PierpontPrimeQ[n] \[Implies] FermatPrimeQ[n]]},
	{"squareWitness", {PerfectSquareQ},
		Exists[{Typed[n, Naturals]}, PerfectSquareQ[n] && n == 4]},
	{"digitSum", {HarshadNumberQ}, HarshadNumberQ[12, 10] && ! HarshadNumberQ[13, 10]},
	{"factorCount", {AlmostPrimeQ}, AlmostPrimeQ[6, 2] && ! AlmostPrimeQ[8, 2]},

	(* An arbitrary integer word can contain zeroes. *)
	{"weightBound", {HammingWeight},
		ForAll[{Typed[word, {Integers}]}, HammingWeight[word] <= Length[word]]},
	{"refuteFullWeight", {HammingWeight},
		ForAll[{Typed[word, {Integers}]}, HammingWeight[word] == Length[word]]},
	{"planes", {GrassmannianDimension}, GrassmannianDimension[2, 5] == 6},
	{"triangles", {NarayanaNumber, EulerianNumber},
		NarayanaNumber[4, 2] == EulerianNumber[3, 1] + 2},
	{"refuteCompositeCounts", {MultisetCoefficient},
		ForAll[{Typed[n, Naturals]}, n >= 3 \[Implies] ! PrimeQ[MultisetCoefficient[n, 1]]]},

	(* Unevaluated supplies the expression whose structure is tested. *)
	{"complex", {AbstractSimplicialComplexQ},
		AbstractSimplicialComplexQ[Unevaluated[AbstractSimplicialComplex[{{1, 2}}]]]},
	{"refuteEmptyConstructor", {DualNumberQ}, DualNumberQ[Unevaluated[DualNumber[]]]},

	(* Restrict numeric input to exact integers, keeping the condition for a
	   nonempty sample when taking its infimum and supremum. *)
	{"extrema", {
		Typed[Infimum, Subtype[Function[{Typed[v, {Integers}]}, Length[v] > 0]] -> Integers],
		Typed[Supremum, Subtype[Function[{Typed[v, {Integers}]}, Length[v] > 0]] -> Integers]},
		Infimum[{-4, -2, -5}] == -5 && Supremum[{-4, -2, -5}] == -2},
	{"distinct", {Typed[CountingMeasure, {Integers} -> Naturals]},
		CountingMeasure[{5, 2, 2, 4}] == 3},
	{"variation", {Typed[QuadraticVariation, {Integers} -> Naturals]},
		QuadraticVariation[{}] == 0 && QuadraticVariation[{-4, -2, -5}] == 13},
	{"signedPolynomial", {Typed[KallenLambda, Integers -> Integers -> Integers -> Integers]},
		KallenLambda[-2, 3, -4] == 49},

	(* Restrict numeric vectors to nonempty integer lists. A signed vector
	   can sum to one even when it contains a negative entry. *)
	{"vectorImplies", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			ProbabilityVectorQ[v] \[Implies] QuasiDistributionQ[v]]},
	{"refuteVectorConverse", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			QuasiDistributionQ[v] \[Implies] ProbabilityVectorQ[v]]},
	{"signedWitness", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		Exists[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			QuasiDistributionQ[v] && ! ProbabilityVectorQ[v]]},
	{"probabilityWitness", {Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		Exists[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]}, ProbabilityVectorQ[v]]},
	{"quasiCounterexample", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		! ProbabilityVectorQ[{-1, 2}] && QuasiDistributionQ[{-1, 2}]},

	(* A point mass takes the value one precisely on lists containing its point. *)
	{"diracPositive", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		Exists[{Typed[x, Integers], Typed[v, {Integers}]}, DiracMeasure[x, v] > 0]},
	{"diracBound", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		ForAll[{Typed[x, Integers], Typed[v, {Integers}]}, DiracMeasure[x, v] <= 1]},
	{"refuteDiracStrict", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		ForAll[{Typed[x, Integers], Typed[v, {Integers}]}, DiracMeasure[x, v] < 1]},
	{"diracEmpty", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		ForAll[{Typed[x, Integers]}, DiracMeasure[x, {}] == 0]},
	{"refuteDiracValue", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		DiracMeasure[-2, {1, -2}] == 0},

	{"absoluteMass", {Typed[TotalVariationNorm, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> Integers]},
		TotalVariationNorm[{-1, 2}] == 3 && TotalVariationNorm[{-4}] - 5 == -1},
	{"refuteUnitMass", {
		Typed[TotalVariationNorm, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> Integers],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			QuasiDistributionQ[v] \[Implies] TotalVariationNorm[v] == 1]},
	{"signWitness", {QuadraticResidueQ},
		Exists[{Typed[n, Integers]}, Sign[n] < 0 && PrimeQ[Abs[n]] && QuadraticResidueQ[n, 3]]},
	(* The two-argument definition is selected from the calls in the statement. *)
	{"informationPenalty", {Typed[AkaikeInformationCriterion,
		Integers -> Subtype[Typed[u, Naturals] |-> u > 0] -> Integers]},
		AkaikeInformationCriterion[-5, 2] == 14 && AkaikeInformationCriterion[0, 1] == 2},
	{"smoothCount", {Typed[SmoothNumberCount,
		Subtype[Typed[y, Naturals] |-> y > 0] -> Subtype[Typed[b, Naturals] |-> b > 0] -> Naturals]},
		SmoothNumberCount[10, 3] == 7 && SmoothNumberCount[6, 2] == 3},
	{"twiceUnitary", {BiunitaryDivisors},
		BiunitaryDivisors[12] == {1, 3, 4, 12}},
	{"bellRows", {BellTriangle}, BellTriangle[3] == {{1}, {1, 2}, {2, 3, 5}}},
	{"rationalRows", {BernoulliNumberSequence}, BernoulliNumberSequence[4] == Typed[{1, -1/2, 1/6, 0, -1/30}, {Rationals}]},
	{"rationalWalk", {CalkinWilfSequence}, CalkinWilfSequence[5] == Typed[{1, 1/2, 2, 1/3, 3/2}, {Rationals}]},

	(* Compare the stored values and check both possible outcomes, including the sign of a sequence entry. *)
	{"sameSecondEntry", {SchurNumber, TakeuchiNumber}, SchurNumber[2] == TakeuchiNumber[2]},
	{"refuteSameThirdEntry", {SchurNumber, TakeuchiNumber}, SchurNumber[3] == TakeuchiNumber[3]},
	{"fiveStates", {BusyBeaverNumber}, BusyBeaverNumber[5] == 47176870},
	{"signedEntry", {BarkerSequence}, BarkerSequence[3] == Typed[{1, 1, -1}, {Integers}]},
	{"refutePositiveSteps", {BarkerSequence}, BarkerSequence[3] == Typed[{1, 1, 1}, {Integers}]},

	(* The summands may coincide. The pair 1, 1 sums to 2. *)
	{"pairedSums", {Typed[Sumset, {Integers} -> {Integers}]},
		Sumset[{3, -1, 2, 3}] == Typed[{-2, 1, 2, 4, 5, 6}, {Integers}]},
	{"emptySumset", {Typed[Sumset, {Integers} -> {Integers}]}, Sumset[{}] == Typed[{}, {Integers}]},
	{"refuteDistinctSummands", {Typed[SumFreeQ, {Integers} -> TypeUniverse[0]]}, SumFreeQ[{1, 2}]},
	{"sumFreeAndSums", {Typed[SumFreeQ, {Integers} -> TypeUniverse[0]], Typed[Sumset, {Integers} -> {Integers}]},
		SumFreeQ[{-1, 2}] && Sumset[{-1, 2}] == Typed[{-2, 1, 4}, {Integers}]},

	(* At 5 the sole index is 2. The numerator of the second Bernoulli number is 1. *)
	{"refuteSmallIrregular", {IrregularPrimeQ}, IrregularPrimeQ[5]}
}
