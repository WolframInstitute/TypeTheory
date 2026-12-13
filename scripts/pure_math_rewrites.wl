(* Input to formalize_pure_math.wls with --rule-examples. The input
   and one-step output are quoted for the kernel, including the calls
   to Mean, D and Equal that would otherwise evaluate. The empty list
   after the arrow means that no rule should match the input. *)
{
	{"AffineVariety", {AffineVariety},
		AffineVariety[{x + y}, {x, y}]["Polynomials"] -> {{x + y}}},
	{"Blowup", {Blowup},
		Blowup[AffineVariety[{x}, {x}], PolynomialIdeal[{x}, {x}]]["Variety"] -> {AffineVariety[{x}, {x}]}},
	{"CochainComplex", {CochainComplex},
		CochainComplex[{{{1, 2}}}]["CoboundaryMatrices"] -> {{{{1, 2}}}}},
	{"EquationalClass", {EquationalClass},
		EquationalClass[{a == a}]["Identities"] -> {{a == a}}},
	{"Estimator", {Estimator},
		Estimator[sample, target]["Distribution"] -> {sample}},
	{"GaltonWatsonProcess", {GaltonWatsonProcess},
		GaltonWatsonProcess[offspring]["MeanOffspring"] -> {Mean[offspring]}},
	{"HyperbolicReflection", {HyperbolicReflection},
		HyperbolicReflection[Circle[{0, 1}]][{3, 5}] -> {HyperbolicReflection[Circle[{0, 1}, 1]][{3, 5}]}},
	{"Hyperfunction", {Hyperfunction},
		Hyperfunction[{f[z], g[z]}, z]["Derivative"] -> {Hyperfunction[{D[f[z], z], D[g[z], z]}, z]}},
	{"HypothesisTest", {HypothesisTest},
		HypothesisTest[a, b, c]["NullDistribution"] -> {a}},
	{"PolynomialIdeal", {PolynomialIdeal},
		PolynomialIdeal[{x^2}, {x}]["Generators"] -> {{x^2}}},
	{"PriorDistribution", {PriorDistribution},
		PriorDistribution[dist]["Distribution"] -> {dist}},
	{"ProjectiveVariety", {ProjectiveVariety},
		ProjectiveVariety[{x y}, {x, y}]["Polynomials"] -> {{x y}}},
	{"RationalMap", {RationalMap},
		RationalMap[source, target, {k}]["Source"] -> {source}},
	{"SimplicialMap", {SimplicialMap},
		SimplicialMap[{{1, 2}}, dom, cod]["VertexMap"] -> {{{1, 2}}}},
	{"SphericalPolygon", {SphericalPolygon},
		SphericalPolygon[{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}]["Vertices"] -> {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}}},
	{"SphericalTriangle", {SphericalTriangle},
		SphericalTriangle[{u, v, w}]["Vertices"] -> {{u, v, w}}},

	{"continuum", {Continuum}, Continuum -> {Beth[1]}},
	{"emptyIntersection", {EmptySet}, Intersection[set, EmptySet] -> {EmptySet}},
	{"emptyUnion", {EmptySet}, Union[set, EmptySet] -> {Union[set]}},

	{"mapDomain", {MapDomain}, MapDomain[Mapping[f, source, target]] -> {source}},
	{"mapCodomain", {MapCodomain}, MapCodomain[Mapping[f, source, target]] -> {target}},
	{"differentHead", {MapDomain}, MapCodomain[Mapping[f, source, target]] -> {}},
	{"tooFewArguments", {MapDomain}, MapDomain[Mapping[f, source]] -> {}},
	{"differentProperty", {SphericalTriangle}, SphericalTriangle[{u, v, w}]["Other"] -> {}}
}
