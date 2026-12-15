(* Input to formalize_pure_math.wls with --statements. The fourth field
   gives the expected direction. The runner compares it with the result
   only after the kernel accepts the proof. *)

{
	(* The three definitions use the same sum of proper divisors. *)
	{"perfectSix", {AbundantQ, DeficientQ, AliquotSum},
		AliquotSum[6] == 6 && ! AbundantQ[6] && ! DeficientQ[6], "Proved"},
	{"incompatible", {AbundantQ, DeficientQ},
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			! (AbundantQ[n] && DeficientQ[n])], "Proved"},
	{"refuteDichotomy", {AbundantQ, DeficientQ},
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			AbundantQ[n] || DeficientQ[n]], "Refuted"},
	{"abundantWitness", {AbundantQ},
		Exists[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]}, AbundantQ[n]], "Proved"},

	(* A natural exponent is sufficient for the sum of divisor counts. *)
	{"divisorCounts", {Typed[SummatoryDivisor, Naturals -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals]},
		SummatoryDivisor[0, 6] == 14, "Proved"},
	{"signedResidue", {QuadraticResidueQ},
		QuadraticResidueQ[-1, 5] && ! QuadraticResidueQ[-1, 3], "Proved"},
	{"refuteCongruence", {CongruentQ}, CongruentQ[2, 3, 2], "Refuted"},
	{"refutePrimeTest", {FermatPrimeQ, PierpontPrimeQ},
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			PierpontPrimeQ[n] \[Implies] FermatPrimeQ[n]], "Refuted"},
	{"squareWitness", {PerfectSquareQ},
		Exists[{Typed[n, Naturals]}, PerfectSquareQ[n] && n == 4], "Proved"},
	{"digitSum", {HarshadNumberQ}, HarshadNumberQ[12, 10] && ! HarshadNumberQ[13, 10], "Proved"},
	{"factorCount", {AlmostPrimeQ}, AlmostPrimeQ[6, 2] && ! AlmostPrimeQ[8, 2], "Proved"},
	(* The final False clause applies outside the integer patterns and guards. *)
	{"fractionalSquare", {Typed[PerfectSquareQ, Rationals -> TypeUniverse[0]]},
		! PerfectSquareQ[9/4], "Proved"},
	{"outsideFactorDomain", {Typed[AlmostPrimeQ, Naturals -> Naturals -> TypeUniverse[0]]},
		! AlmostPrimeQ[1, 2], "Proved"},
	{"refuteRationalSquare", {Typed[PerfectSquareQ, Rationals -> TypeUniverse[0]]},
		PerfectSquareQ[9/4], "Refuted"},

	(* An arbitrary integer word can contain zeroes. *)
	{"weightBound", {HammingWeight},
		ForAll[{Typed[word, {Integers}]}, HammingWeight[word] <= Length[word]], "Proved"},
	{"refuteFullWeight", {HammingWeight},
		ForAll[{Typed[word, {Integers}]}, HammingWeight[word] == Length[word]], "Refuted"},
	{"planes", {GrassmannianDimension}, GrassmannianDimension[2, 5] == 6, "Proved"},
	{"triangles", {NarayanaNumber, EulerianNumber},
		NarayanaNumber[4, 2] == EulerianNumber[3, 1] + 2, "Proved"},
	{"refuteCompositeCounts", {MultisetCoefficient},
		ForAll[{Typed[n, Naturals]}, n >= 3 \[Implies] ! PrimeQ[MultisetCoefficient[n, 1]]], "Refuted"},

	(* Unevaluated supplies the expression whose structure is tested. *)
	{"complex", {AbstractSimplicialComplexQ},
		AbstractSimplicialComplexQ[Unevaluated[AbstractSimplicialComplex[{{1, 2}}]]], "Proved"},
	{"refuteEmptyConstructor", {DualNumberQ}, DualNumberQ[Unevaluated[DualNumber[]]], "Refuted"},

	(* Restrict numeric input to exact integers, keeping the condition for a
	   nonempty sample when taking its infimum and supremum. *)
	{"extrema", {
		Typed[Infimum, Subtype[Function[{Typed[v, {Integers}]}, Length[v] > 0]] -> Integers],
		Typed[Supremum, Subtype[Function[{Typed[v, {Integers}]}, Length[v] > 0]] -> Integers]},
		Infimum[{-4, -2, -5}] == -5 && Supremum[{-4, -2, -5}] == -2, "Proved"},
	{"distinct", {Typed[CountingMeasure, {Integers} -> Naturals]},
		CountingMeasure[{5, 2, 2, 4}] == 3, "Proved"},
	{"variation", {Typed[QuadraticVariation, {Integers} -> Naturals]},
		QuadraticVariation[{}] == 0 && QuadraticVariation[{-4, -2, -5}] == 13, "Proved"},
	{"signedPolynomial", {Typed[KallenLambda, Integers -> Integers -> Integers -> Integers]},
		KallenLambda[-2, 3, -4] == 49, "Proved"},

	(* Restrict numeric vectors to nonempty integer lists. A signed vector
	   can sum to one even when it contains a negative entry. *)
	{"vectorImplies", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			ProbabilityVectorQ[v] \[Implies] QuasiDistributionQ[v]], "Proved"},
	{"refuteVectorConverse", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			QuasiDistributionQ[v] \[Implies] ProbabilityVectorQ[v]], "Refuted"},
	{"signedWitness", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		Exists[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			QuasiDistributionQ[v] && ! ProbabilityVectorQ[v]], "Proved"},
	{"probabilityWitness", {Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		Exists[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]}, ProbabilityVectorQ[v]], "Proved"},
	{"quasiCounterexample", {
		Typed[ProbabilityVectorQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		! ProbabilityVectorQ[{-1, 2}] && QuasiDistributionQ[{-1, 2}], "Proved"},

	(* A point mass takes the value one precisely on lists containing its point. *)
	{"diracPositive", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		Exists[{Typed[x, Integers], Typed[v, {Integers}]}, DiracMeasure[x, v] > 0], "Proved"},
	{"diracBound", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		ForAll[{Typed[x, Integers], Typed[v, {Integers}]}, DiracMeasure[x, v] <= 1], "Proved"},
	{"refuteDiracStrict", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		ForAll[{Typed[x, Integers], Typed[v, {Integers}]}, DiracMeasure[x, v] < 1], "Refuted"},
	{"diracEmpty", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		ForAll[{Typed[x, Integers]}, DiracMeasure[x, {}] == 0], "Proved"},
	{"refuteDiracValue", {Typed[DiracMeasure, Integers -> {Integers} -> Naturals]},
		DiracMeasure[-2, {1, -2}] == 0, "Refuted"},

	{"absoluteMass", {Typed[TotalVariationNorm, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> Integers]},
		TotalVariationNorm[{-1, 2}] == 3 && TotalVariationNorm[{-4}] - 5 == -1, "Proved"},
	{"refuteUnitMass", {
		Typed[TotalVariationNorm, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> Integers],
		Typed[QuasiDistributionQ, Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[y, {Integers}] |-> Length[y] > 0]]},
			QuasiDistributionQ[v] \[Implies] TotalVariationNorm[v] == 1], "Refuted"},
	{"signWitness", {QuadraticResidueQ},
		Exists[{Typed[n, Integers]}, Sign[n] < 0 && PrimeQ[Abs[n]] && QuadraticResidueQ[n, 3]], "Proved"},
	(* The two-argument definition is selected from the calls in the statement. *)
	{"informationPenalty", {Typed[AkaikeInformationCriterion,
		Integers -> Subtype[Typed[u, Naturals] |-> u > 0] -> Integers]},
		AkaikeInformationCriterion[-5, 2] == 14 && AkaikeInformationCriterion[0, 1] == 2, "Proved"},
	{"smoothCount", {Typed[SmoothNumberCount,
		Subtype[Typed[y, Naturals] |-> y > 0] -> Subtype[Typed[b, Naturals] |-> b > 0] -> Naturals]},
		SmoothNumberCount[10, 3] == 7 && SmoothNumberCount[6, 2] == 3, "Proved"},
	{"twiceUnitary", {BiunitaryDivisors},
		BiunitaryDivisors[12] == {1, 3, 4, 12}, "Proved"},
	{"bellRows", {BellTriangle}, BellTriangle[3] == {{1}, {1, 2}, {2, 3, 5}}, "Proved"},
	{"rationalRows", {BernoulliNumberSequence}, BernoulliNumberSequence[4] == Typed[{1, -1/2, 1/6, 0, -1/30}, {Rationals}], "Proved"},
	{"rationalWalk", {CalkinWilfSequence}, CalkinWilfSequence[5] == Typed[{1, 1/2, 2, 1/3, 3/2}, {Rationals}], "Proved"},

	(* Compare the stored values and check both possible outcomes, including the sign of a sequence entry. *)
	{"sameSecondEntry", {SchurNumber, TakeuchiNumber}, SchurNumber[2] == TakeuchiNumber[2], "Proved"},
	{"refuteSameThirdEntry", {SchurNumber, TakeuchiNumber}, SchurNumber[3] == TakeuchiNumber[3], "Refuted"},
	{"fiveStates", {BusyBeaverNumber}, BusyBeaverNumber[5] == 47176870, "Proved"},
	{"signedEntry", {BarkerSequence}, BarkerSequence[3] == Typed[{1, 1, -1}, {Integers}], "Proved"},
	{"refutePositiveSteps", {BarkerSequence}, BarkerSequence[3] == Typed[{1, 1, 1}, {Integers}], "Refuted"},

	(* The summands may coincide. The pair 1, 1 sums to 2. *)
	{"pairedSums", {Typed[Sumset, {Integers} -> {Integers}]},
		Sumset[{3, -1, 2, 3}] == Typed[{-2, 1, 2, 4, 5, 6}, {Integers}], "Proved"},
	{"emptySumset", {Typed[Sumset, {Integers} -> {Integers}]}, Sumset[{}] == Typed[{}, {Integers}], "Proved"},
	{"refuteDistinctSummands", {Typed[SumFreeQ, {Integers} -> TypeUniverse[0]]}, SumFreeQ[{1, 2}], "Refuted"},
	{"sumFreeAndSums", {Typed[SumFreeQ, {Integers} -> TypeUniverse[0]], Typed[Sumset, {Integers} -> {Integers}]},
		SumFreeQ[{-1, 2}] && Sumset[{-1, 2}] == Typed[{-2, 1, 4}, {Integers}], "Proved"},

	(* Integer vector tests and arithmetic progressions with the default length three. *)
	{"sumFreeVector", {SumFreeQ}, SumFreeQ[{-1, 2}], "Proved"},
	{"modularSum", {SumFreeQ}, SumFreeQ[{1, 3}, 5], "Refuted"},
	{"noDistinctTriple", {Typed[ArithmeticProgressionFreeQ, {Integers} -> TypeUniverse[0]]},
		ArithmeticProgressionFreeQ[{1, 1, 1}], "Proved"},
	{"increasingTriple", {Typed[ArithmeticProgressionFreeQ, {Integers} -> TypeUniverse[0]]},
		ArithmeticProgressionFreeQ[{4, -2, 1}], "Refuted"},

	(* A partial binomial sum starts at one, even at radius zero. *)
	{"packingRadiusZero", {HammingBound}, HammingBound[4, 2, 3] == 81, "Proved"},
	{"binaryPacking", {HammingBound}, HammingBound[7, 3] == 16, "Proved"},
	{"roundedUp", {GilbertVarshamovBound}, GilbertVarshamovBound[4, 4, 3] == 1, "Refuted"},
	{"coveringWholeSpace", {GilbertVarshamovBound}, GilbertVarshamovBound[2, 10, 3] == 1, "Proved"},
	{"twoPrimeDivisors", {SturmBound}, SturmBound[4, 6] == 4, "Proved"},
	{"emptyPrimeProduct", {SturmBound}, SturmBound[12] == 0, "Refuted"},

	(* Sums over multisets of the distinct entries. *)
	{"twoSummands", {SidonSetQ}, SidonSetQ[{1, 1, 2}], "Proved"},
	{"collision", {SidonSetQ}, SidonSetQ[{0, 1, 2}, 3], "Refuted"},
	{"iteratedSums", {Typed[Sumset, {Integers} -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> {Integers}]},
		Sumset[{-1, 2}, 3] == Typed[{-3, 0, 3, 6}, {Integers}], "Proved"},

	(* The formula has a value only on the indicated interval. *)
	{"knownInterval", {Typed[HappyEndingNumber, Subtype[Function[{Typed[u, Naturals]}, u >= 3 && u <= 6]] -> Naturals]},
		HappyEndingNumber[3] == 3 && HappyEndingNumber[6] == 17, "Proved"},

	(* A proper extension precedes the sequence it extends. *)
	{"longerFirst", {KleeneBrouwerOrder}, KleeneBrouwerOrder[{0, 1}, {0}] == 1, "Proved"},
	{"firstDifference", {KleeneBrouwerOrder}, KleeneBrouwerOrder[{1}, {0, 5}] == 1, "Refuted"},

	(* At 5 the sole index is 2. The numerator of the second Bernoulli number is 1. *)
	{"refuteSmallIrregular", {IrregularPrimeQ}, IrregularPrimeQ[5], "Refuted"},

	(* A whole-number argument contributes zero, including at a nontrivial common factor. *)
	{"negativeMultiplier", {DedekindSum}, DedekindSum[-3, 7] == 1/14, "Proved"},
	{"compositePeriod", {DedekindSum}, DedekindSum[4, 6] == 1/18, "Refuted"},

	(* A positive argument gives an integer shift between the two Gamma arguments. *)
	{"gammaProduct", {Typed[MyrheimMeyerOrderingFraction, Subtype[Typed[u, Naturals] |-> u > 0] -> Rationals]},
		MyrheimMeyerOrderingFraction[3] == 8/35, "Proved"},
	{"gammaWrongValue", {Typed[MyrheimMeyerOrderingFraction, Subtype[Typed[u, Naturals] |-> u > 0] -> Rationals]},
		MyrheimMeyerOrderingFraction[4] == 1/5, "Refuted"},

	(* There are no edges inside a part. *)
	{"twoBalancedParts", {ExtremalEdgeCount}, ExtremalEdgeCount[5, 3] == 6, "Proved"},
	{"excessParts", {ExtremalEdgeCount}, ExtremalEdgeCount[3, 5] == 4, "Refuted"},

	(* A scalar and a list call different clauses of the same symbol. *)
	{"heightOfZero", {Typed[NaiveHeight, Rationals -> Integers]}, NaiveHeight[0] == 1, "Proved"},
	{"heightOfCoordinates", {Typed[NaiveHeight, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> Integers]},
		NaiveHeight[{3/2, 5/3}] == 10, "Proved"},
	{"scaleIsACoordinate", {Typed[NaiveHeight, Rationals -> Integers]}, NaiveHeight[-1/5] == 1, "Refuted"},

	(* A signed distribution can have mass one and total variation greater than one. *)
	{"positiveMass", {Typed[ProbabilityVectorQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ProbabilityVectorQ[{1/3, 2/3}], "Proved"},
	{"negativeMass", {Typed[ProbabilityVectorQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ProbabilityVectorQ[{-1/2, 3/2}], "Refuted"},
	{"signedTotal", {Typed[QuasiDistributionQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]],
		Typed[TotalVariationNorm, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> Rationals]},
		QuasiDistributionQ[{-1/2, 3/2}] && TotalVariationNorm[{-1/2, 3/2}] == 2, "Proved"},
	{"probabilityGivesMass",
		{Typed[ProbabilityVectorQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]],
			Typed[QuasiDistributionQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0]]},
			ProbabilityVectorQ[v] \[Implies] QuasiDistributionQ[v]], "Proved"},
	{"massAllowsNegatives",
		{Typed[ProbabilityVectorQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]],
			Typed[QuasiDistributionQ, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]]},
		ForAll[{Typed[v, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0]]},
			QuasiDistributionQ[v] \[Implies] ProbabilityVectorQ[v]], "Refuted"},
	{"fractionalVariation", {Typed[TotalVariationNorm, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> Rationals]},
		Exists[{Typed[v, Subtype[Typed[u, {Rationals}] |-> Length[u] > 0]]}, TotalVariationNorm[v] == 1/2], "Proved"},

	(* Each positive shift contributes equally many agreements and disagreements. *)
	{"oppositeWords", {GolayComplementaryPairQ}, GolayComplementaryPairQ[{0, 0}, {0, 1}], "Proved"},
	{"identicalWords", {GolayComplementaryPairQ}, GolayComplementaryPairQ[{1, -1}, {1, -1}], "Refuted"},

	{"completeCode", {KraftInequalityQ}, KraftInequalityQ[{1, 2, 2}], "Proved"},
	{"negativeCodeLength", {KraftInequalityQ}, KraftInequalityQ[{2, -1}], "Refuted"},
	{"overfullCode", {KraftInequalityQ}, KraftInequalityQ[{1, 1, 1}], "Refuted"},

	{"pointOnSegment", {Typed[BetweenQ, {Rationals} -> {Rationals} -> {Rationals} -> TypeUniverse[0]]},
		BetweenQ[{1/2, 0}, {1, 1/2}, {3/2, 1}], "Proved"},
	{"outsideSegment", {Typed[BetweenQ, {Rationals} -> {Rationals} -> {Rationals} -> TypeUniverse[0]]},
		BetweenQ[{0}, {2}, {1}], "Refuted"},

	{"denominatorValuation", {Typed[PadicValuation, Subtype[Typed[r, Rationals] |-> r != 0] ->
		Subtype[Typed[p, Naturals] |-> PrimeQ[p]] -> Integers]},
		PadicValuation[2/9, 3] == -2, "Proved"},
	{"unitWithNumerator", {Typed[NormResidueSymbol, Subtype[Typed[r, Rationals] |-> r != 0] ->
		Subtype[Typed[m, Naturals] |-> m >= 2 && PrimePowerQ[m]] -> Naturals]},
		NormResidueSymbol[6, 9] == 5, "Proved"},
	{"unitWithDenominator", {Typed[NormResidueSymbol, Subtype[Typed[r, Rationals] |-> r != 0] ->
		Subtype[Typed[m, Naturals] |-> m >= 2 && PrimePowerQ[m]] -> Naturals]},
		NormResidueSymbol[1/2, 8] == 2, "Refuted"}
}
