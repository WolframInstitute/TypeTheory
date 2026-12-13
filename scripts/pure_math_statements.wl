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
		KallenLambda[-2, 3, -4] == 49}
}
