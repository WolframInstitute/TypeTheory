(* ::Package:: *)

(*
The saturation's closing: the instances' equations as rewrites in order of priority, simulated on the terms
before any tactic runs, the rewriting closure round by round, contradictions, and the polynomial algebra of natural
number terms with which the cofactor search and the ring bridge compare them.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[algebraOf]
PackageScoped[arithmeticApplicationQ]
PackageScoped[arithmeticSiteQ]
PackageScoped[atomicConclusionQ]
PackageScoped[closedEquationQ]
PackageScoped[coreAtom]
PackageScoped[coreOfAlgebra]
PackageScoped[disjunctionQ]
PackageScoped[firstClosedState]
PackageScoped[$knownRemainders]
PackageScoped[naturalPolynomialQ]
PackageScoped[negatedProposition]
PackageScoped[refutedDisjunctionQ]
PackageScoped[remainderFacts]
PackageScoped[remaindersExpanded]
PackageScoped[rewritePriority]
PackageScoped[rewritesQ]
PackageScoped[rewritingClosure]
PackageScoped[rewrittenBy]
PackageScoped[saturatedFinish]
PackageScoped[simulatedClosableQ]
PackageScoped[simulatedRewrite]
PackageScoped[targetDrivenInstances]
PackageScoped[usableConclusionQ]


(* ::Section:: *)
(*Usage Messages*)


algebraOf::usage = "algebraOf[term] gives the core number term as a polynomial, the terms other than sums, products, powers by a number and numbers as coreAtom[term]."
arithmeticApplicationQ::usage = "arithmeticApplicationQ[term] gives True if term applies Plus, Times or Power of natural numbers."
arithmeticSiteQ::usage = "arithmeticSiteQ[term] gives True if term applies an operation of arithmetic where an equation of arithmetic is found: the natural numbers', or the integers' or the rationals' named by strings."
atomicConclusionQ::usage = "atomicConclusionQ[conclusion] gives True if conclusion is no disjunction, conjunction, negation or implication."
closedEquationQ::usage = "closedEquationQ[proposition] gives True if proposition is an equation without free variables."
coreAtom::usage = "coreAtom[term] stands for the core term term as an atom of a polynomial (algebraOf)."
coreOfAlgebra::usage = "coreOfAlgebra[polynomial] gives the polynomial of algebraOf as a core term of natural numbers."
disjunctionQ::usage = "disjunctionQ[conclusion] gives True if conclusion is a disjunction."
firstClosedState::usage = "firstClosedState[thunks] gives the first proof state without goals that the thunks give, each called only when those before give none, or a Failure."
$knownRemainders::usage = "$knownRemainders is the list of {x, d, v} for the equations Mod[x, d] == v, v a number, that the algebra may use."
naturalPolynomialQ::usage = "naturalPolynomialQ[polynomial] gives True if the coefficients of polynomial are natural numbers."
negatedProposition::usage = "negatedProposition[environment, context, type] gives X of a proposition Not[X] or X -> False, as written or unfolded, or None."
refutedDisjunctionQ::usage = "refutedDisjunctionQ[disjunction, refuted] gives True if each disjunct of disjunction, through nested disjunctions, is among the propositions refuted."
remainderFacts::usage = "remainderFacts[terms] gives {x, d, v} for each equation Mod[x, d] == v among the terms, v a number."
remaindersExpanded::usage = "remaindersExpanded[polynomial] gives polynomial with each remainder and quotient written by the division identity and $knownRemainders, until nothing changes."
rewritePriority::usage = "rewritePriority[instance] gives when instance rewrites: 0 never, 1 first, the outermost first, 3 after those, 2 eagerly after every rewrite."
rewritesQ::usage = "rewritesQ[instance] gives True if instance rewrites, by its theorem's left side as written."
rewritingClosure::usage = "rewritingClosure[environment, instances, prove, rounds] gives instances with, round by round up to rounds, the proved instances of equations to rewrite with at the subterms of the last round's conclusions."
rewrittenBy::usage = "rewrittenBy[state, names] gives state with its first goal rewritten by each equation named, a hypothesis or a theorem, in order, where its left side is in the goal and the rewrite succeeds."
saturatedFinish::usage = "saturatedFinish[environment, statement, universeParameters, dataCount, premiseCount, conclusions, priorities, finishers] closes the statement strengthened by the instances' conclusions, after its binders are introduced, by the first of the finishers that closes it, or gives a Failure."
simulatedClosableQ::usage = "simulatedClosableQ[target, premises, instances] gives True if rewriting by the instances leaves target an equation with sides equal as written or as polynomials, or target is an instance's conclusion."
simulatedRewrite::usage = "simulatedRewrite[term, premises, instances] gives term with the equations of the premises and the instances applied as rules, in the order the tactics rewrite, until nothing changes."
targetDrivenInstances::usage = "targetDrivenInstances[environment, target, premises, instances, prove, telescope, ids, universeParameters] gives instances with the proved instances at the subterms of target as rewriting by them and the premises would leave it."
usableConclusionQ::usage = "usableConclusionQ[conclusion, target] gives True if the saturation takes an instance with conclusion: an atomic one, or a disjunction where target is False."


(* ::Section:: *)
(*Function Definitions*)


(* a term of natural numbers as a polynomial, the terms other than sums, products, powers by a number and numbers as
   atoms coreAtom[term] *)
algebraOf[term_] := Replace[term, {
	naturalLiteral[k_Integer] :> k,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], a_] :> algebraOf[a] + 1,
	application[application[constantReference[HoldComplete[Plus], _], l_], r_] :> algebraOf[l] + algebraOf[r],
	application[application[constantReference[HoldComplete[Times], _], l_], r_] :> algebraOf[l] algebraOf[r],
	application[application[constantReference[HoldComplete[Power], _], l_], naturalLiteral[k_Integer]] :> algebraOf[l]^k,
	(* the integers' and the rationals' ring operations and casts, named by strings: a cast of a value is the value *)
	application[application[constantReference[HoldComplete["integerAddition" | "rationalAddition"], _], l_], r_] :> algebraOf[l] + algebraOf[r],
	application[application[constantReference[HoldComplete["integerSubtraction" | "rationalSubtraction"], _], l_], r_] :> algebraOf[l] - algebraOf[r],
	application[application[constantReference[HoldComplete["integerMultiplication" | "rationalMultiplication"], _], l_], r_] :> algebraOf[l] algebraOf[r],
	application[constantReference[HoldComplete["integerNegation" | "rationalNegation"], _], a_] :> -algebraOf[a],
	application[constantReference[HoldComplete["integerOfNatural" | "rationalOfInteger"], _], a_] :> algebraOf[a],
	application[application[constantReference[HoldComplete["integerPower" | "rationalPower"], _], l_], naturalLiteral[k_Integer]] :> algebraOf[l]^k,
	(* a term that computes to a number, as Mod[0, p], is the number *)
	other_ :> Replace[computedNumber[other], None -> coreAtom[other]]
}]

(* the number a term other than arithmetic computes to in the environment a saturation works in, or None *)
computedNumber[_freeVariable] := None
computedNumber[term_] := If[ $triggerEnvironment === None,
	None,
	Replace[Quiet[catchKernelFailure[weakHeadNormalForm[$triggerEnvironment, <||>, term]]], {
		naturalLiteral[k_Integer] :> k,
		constantReference[HoldComplete["zero"], _] :> 0,
		_ -> None
	}]
]

(* the polynomial with each variable of a remainder or a quotient and each remainder of a compound written by the
   division identity, until nothing changes *)
remaindersExpanded[polynomial_] := compoundRemaindersReduced[FixedPoint[Function[current, Expand[ReplaceAll[current, remainderRules[current]]]], polynomial, 8]]

(* A known remainder of a compound, Mod[k^2 + k, 2] == 0 of an induction hypothesis, rewrites the compound wherever the
   polynomial holds it as a polynomial and not as written: the polynomial reduced by the relation k^2 + k ==
   2 Quotient[k^2 + k, 2], its atoms first, so that (k + 1)^2 + (k + 1), k^2 + 3 k + 2, is 2 Quotient[k^2 + k, 2] + 2 k + 2,
   divisible by 2. A polynomial the relation does not reduce stays as it is. *)
compoundRemaindersReduced[polynomial_] := Fold[
	Function[{current, known}, Replace[known, {
		{x_, d_, value_} /; ! MatchQ[algebraOf[x], _coreAtom | _Integer] :> With[
			{
				relation = Expand[algebraOf[x] - algebraOf[d] coreAtom[quotientTerm[x, d]] - algebraOf[value]],
				atoms = Variables[algebraOf[x]]
			},
			Replace[
				Quiet[PolynomialReduce[current, {relation}, Join[atoms, Complement[Variables[current], atoms]]]],
				{{{_}, reduced_} /; reduced =!= current :> Expand[reduced], _ -> current}
			]
		],
		_ -> current
	}]],
	polynomial,
	$knownRemainders
]

remainderRules[polynomial_] := Join[
	(* first the remainders known, as Mod[s[n], p] == 1 of an induction hypothesis and Mod[Binomial[p, k], p] == 0: the
	   remainder is its value, and the term is d Quotient[X, d] plus it *)
	Catenate[Replace[
		$knownRemainders,
		{x_, d_, value_} :> {
			coreAtom[remainderTerm[x, d]] -> algebraOf[value],
			coreAtom[x] -> algebraOf[d] coreAtom[quotientTerm[x, d]] + algebraOf[value]
		},
		{1}
	]],
	Cases[
		polynomial,
		coreAtom[term : application[application[constantReference[HoldComplete[Mod], _], x : Except[_freeVariable]], d_]] :>(coreAtom[term] -> algebraOf[x] - algebraOf[d] coreAtom[quotientTerm[x, d]]),
		{0, Infinity}
	],
	DeleteDuplicatesBy[
		Cases[
			polynomial,
			coreAtom[application[application[constantReference[HoldComplete[Mod | Quotient], _], x_freeVariable], d_]] :> (coreAtom[x] -> algebraOf[d] coreAtom[quotientTerm[x, d]] + coreAtom[remainderTerm[x, d]]),
			{0, Infinity}
		],
		First
	]
]

(* {X, d, v} for each equation Mod[X, d] == v with v a number among the terms, the remainders the algebra may use *)
$knownRemainders = {}

remainderFacts[terms_List] := DeleteDuplicates[Cases[
	terms,
	application[application[application[constantReference[HoldComplete[Equal], _], _], application[application[constantReference[HoldComplete[Mod], _], x_], d_]], value : (_naturalLiteral | constantReference[HoldComplete["zero"], _])] :> {x, d, value}
]]

quotientTerm[x_, d_] := makeApplication[coreConstant[HoldComplete[Quotient]], {x, d}]

remainderTerm[x_, d_] := makeApplication[coreConstant[HoldComplete[Mod]], {x, d}]

(* a polynomial with natural numbers as its coefficients *)
naturalPolynomialQ[polynomial_] := Denominator[polynomial] === 1 && PolynomialQ[polynomial, Variables[polynomial]] && AllTrue[
	Values[CoefficientRules[polynomial, Variables[polynomial]]],
	Function[coefficient, IntegerQ[coefficient] && coefficient >= 0]
]

(* the polynomial as a term of natural numbers *)
coreOfAlgebra[polynomial_] := Replace[polynomial, {
	k_Integer :> naturalLiteral[k],
	coreAtom[term_] :> term,
	(* a sum with its number last, as x + 1, the natural numbers' one form of a successor *)
	sum_Plus :> With[{parts = Join[Select[List @@ sum, Function[part, ! IntegerQ[part]]], Select[List @@ sum, IntegerQ]]},
		Fold[Function[{total, part}, coreNaturalPlus[total, coreOfAlgebra[part]]], coreOfAlgebra[First[parts]], Rest[parts]]
	],
	product_Times :> Fold[Function[{total, part}, coreNaturalTimes[total, coreOfAlgebra[part]]], coreOfAlgebra[First[product]], Rest[product]],
	Power[base_, k_Integer] :> Fold[Function[{total, unused}, coreNaturalTimes[total, coreOfAlgebra[base]]], coreOfAlgebra[base], Range[k - 1]]
}]

(* The strengthened statement after its binders are introduced, by the first of the finishers that closes it, each tried
   only when those before it fail: "Assumption", where a backward instance is the target; "Rewrite", rewriting and
   reflexivity; "LinearArithmetic"; "PolynomialReduce". The rewriting takes the instances' equations whose left side is
   the application of a lemma's head, as Mod[a + b, s] == ..., then the hypotheses' equations, each where it applies; an
   instance as the division identity a + b == s Quotient[a + b, s] + Mod[a + b, s] would rewrite a sum everywhere, and
   only arithmetic uses it. *)
saturatedFinish[environment_, statement_, universeParameters_, dataCount_Integer, premiseCount_Integer, conclusions_List, rewritePriorities_List, finishers_List] := With[
	{names = Table[Symbol["WolframInstitute`TypeTheory`Proofs`Superfunctions`Private`saturated" <> IntegerString[k]], {k, dataCount + premiseCount + Length[conclusions]}]},
	With[
		{
			introduced = Quiet[catchKernelFailure[(TypeTheoryTactic @@ Prepend[names, "Introduce"])[newProofState[environment, statement, universeParameters]]]],
			(* the instances that rewrite in turn, those of priority 1 first, the larger left side before the smaller, as the
			   rules of the simulated rewriting apply outermost first: the binomial theorem at (a + 1)^q (a + 1) before
			   the one at its (a + 1)^q; and those that rewrite eagerly with the hypotheses (rewritePriority) *)
			(* in the order found, and in the other for "RewriteReversed", each class reversed on its own, the larger left
			   side still first, where two rewrite the same subterm, as a definition's successor rule and a Pascal rule *)
			instanceRewrites = Function[ordered, With[
				{
					first = ordered[Pick[Take[names, -Length[conclusions]], rewritePriorities, 1]],
					sizes = ordered[Pick[Map[Function[conclusion, Replace[conclusion, {application[application[application[_, _], left_], _] :> LeafCount[left], _ -> 0}]], conclusions], rewritePriorities, 1]]
				},
				Join[Extract[first, List /@ Ordering[-sizes]], ordered[Pick[Take[names, -Length[conclusions]], rewritePriorities, 3]]]
			]],
			hypothesisRewrites = Join[Take[names, {dataCount + 1, dataCount + premiseCount}], Pick[Take[names, -Length[conclusions]], rewritePriorities, 2]]
		},
		If[ ! MatchQ[introduced, _TypeTheoryProof],
			Failure["NoIntroduction", <||>],
			Replace[
				firstClosedState[Map[
					Function[finisher, Replace[finisher, {
						(* each instance's equation in turn, the hypotheses' equations first and after each, so that an
						   induction hypothesis rewrites its side before an instance unfolds it; what is left by
						   reflexivity or arithmetic, and a rewrite that leaves both sides the same closes the goal itself *)
						(* "RewriteReversed", the instances in the other order, where two rewrite the same subterm, as a
						   definition's successor rule and a Pascal rule; the pass again while it changes the goal, four
						   times at most, since a rewrite late in a pass makes the subterm of one earlier *)
						(* "RewritePolynomialReduce", the pass in order and then the cofactor search among the closers, where
						   the rewritten target follows from the equations as polynomials *)
						rewrite : "Rewrite" | "RewriteReversed" | "RewritePolynomialReduce" :> Function[Replace[
							FixedPoint[
								Function[current, Fold[
									Function[{state, name}, rewrittenBy[rewrittenBy[state, {name}], hypothesisRewrites]],
									current,
									instanceRewrites[If[rewrite === "RewriteReversed", Reverse, Identity]]
								]],
								rewrittenBy[introduced, hypothesisRewrites],
								4,
								SameTest -> Function[{before, after}, before === after || goalsClosedQ[after]]
							],
							state_TypeTheoryProof /; ! goalsClosedQ[state] :> firstClosedState[Map[
								Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][state]]]]],
								If[rewrite === "RewritePolynomialReduce", {"Assumption", "Reflexivity", "Ring", "PolynomialReduce"}, {"Assumption", "Reflexivity", "Ring"}]
							]]
						]],
						(* a hypothesis and its negation, or a disjunction each of whose disjuncts the hypotheses refute *)
						"Contradiction" :> Function[Quiet[catchKernelFailure[closeAllGoalsWith[introduced, contradictionStep]]]],
						tactic_String :> Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduced]]]]
					}]],
					finishers
				]],
				state_TypeTheoryProof :> verifyProofInKernel[environment, statement, universeParameters, state]
			]
		]
	]
]

(* the instances with, round by round up to the rounds given, the proved instances of equations to rewrite with at
   the subterms of the last round's conclusions, eight at most in each round *)
rewritingClosure[environment_, instances_List, prove_, rounds_Integer] := Last[Nest[
	Function[pair, With[
		{
			(* at the subterms of each conclusion, a rule that feeds on itself not at its own conclusion's: the
			   remainder of a sum at the Mod[a^p + 1, p] another theorem gives, not at the one it gives *)
			next = provedInstances[
				Take[
					DeleteDuplicatesBy[
						Catenate[Map[
							Function[source, Select[
								lemmaInstances[environment, {source["Conclusion"]}],
								Function[instance, rewritesQ[instance] && ! (TrueQ[instance["SelfFeeding"]] && instance["Lemma"] === source["Lemma"]) &&
									! MemberQ[Map[Function[known, known["Conclusion"]], Last[pair]], instance["Conclusion"]]]
							]],
							First[pair]
						]],
						Function[instance, instance["Conclusion"]]
					],
					UpTo[8]
				],
				prove
			]
		},
		{next, Join[Last[pair], next]}
	]],
	{instances, instances},
	rounds
]]

(* The instances with those at the subterms of the target as rewriting would leave it, in two rounds: the instances'
   and the hypotheses' equations applied to it as rules, a cheap picture of the rewrites to come, show the Mod[1, p] that
   Binomial[p, 0] a^0 becomes, where "remainderBelow" applies, eight at most each round; and then the
   arithmetic left with a simpler normal form, as the 0 Mod[a^k, p] of a remainder of a product whose first factor is 0,
   an equation of its own proved by "Ring" *)
targetDrivenInstances[environment_, target_, premises_List, instances_List, prove_, telescope_Association, ids_List, universeParameters_] := Module[
	{all = instances, fresh = {None}, rounds = 0},
	(* round by round while a round finds something, six at most: an instance shows the subterm of the next, as the
	   remainder of a sum shows a remainder of a product, which shows Mod[Binomial[p, k], p]; a chain of a theorem, a
	   definition's step, a value, a normal form and a law of remainders takes five *)
	While[ rounds < 6 && fresh =!= {},
		With[{rewritten = simulatedRewrite[target, premises, all]},
			(* their premises proved before eight are taken, so that the instances whose premises fail, as the bound of
			   a remainder that does not hold, take no place; a rule that feeds on itself not at its own conclusion's
			   right side *)
			fresh = Select[
				Join[
					Take[
						provedInstances[
							Take[
								Select[
									lemmaInstances[environment, {rewritten}],
									Function[instance, rewritesQ[instance] && ! MemberQ[Map[Function[known, known["Conclusion"]], all], instance["Conclusion"]] && ! ownOutputQ[instance, all]]
								],
								UpTo[24]
							],
							prove
						],
						UpTo[8]
					],
					normalizationInstances[environment, telescope, ids, universeParameters, rewritten]
				],
				Function[instance, ! MemberQ[Map[Function[known, known["Conclusion"]], all], instance["Conclusion"]]]
			];
			all = Join[all, fresh]
		];
		rounds = rounds + 1
	];
	all
]

(* whether an instance of a rule that feeds on itself is at the right side of an instance of the same rule, the
   remainder of a sum at the Mod[Mod[a, s] + Mod[b, s], s] the remainder of a sum gives *)
ownOutputQ[instance_Association, known_List] := TrueQ[instance["SelfFeeding"]] && With[
	{site = Replace[instance["Conclusion"], {application[application[application[_, _], left_], _] :> left, _ -> None}]},
	site =!= None && AnyTrue[known, Function[other, other["Lemma"] === instance["Lemma"] && ! FreeQ[
		Replace[other["Conclusion"], {application[application[application[_, _], _], right_] :> right, _ -> None}],
		site
	]]]
]

(* whether rewriting by the instances, in their order or the other, leaves an equation with equal sides, or sides equal
   as polynomials, which Ring closes; or the target is an instance's conclusion *)
simulatedClosableQ[target_, premises_List, instances_List] := MemberQ[Map[Function[instance, instance["Conclusion"]], instances], target] || AnyTrue[
	{instances, Reverse[instances]},
	(* the rewritten target closed as an equation, or an instance's conclusion itself, as the 0 <= (y - x) + (z - y) the
	   bridge z - x == (y - x) + (z - y) makes of 0 <= z - x *)
	Function[ordered, With[{rewritten = simulatedRewrite[target, premises, ordered]},
		closedEquationQ[rewritten] || MemberQ[Map[Function[instance, instance["Conclusion"]], instances], rewritten]
	]]
]

closedEquationQ[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_]] :=
	left === right || TrueQ[Expand[algebraOf[left] - algebraOf[right]] === 0]

closedEquationQ[_] := False

(* the term with the instances' equations applied as rules until nothing changes, eight times at most, as the tactics
   rewrite (saturatedFinish): those of priority 1 first, then those of priorities 1 and 3, and after each step the
   hypotheses' and the eager instances' until nothing changes (rewritePriority) *)
simulatedRewrite[term_, premises_List, instances_List] := With[
	{
		premiseRules = Cases[premises, application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] :> (left -> right)],
		rulesOf = Function[priorities, Cases[
			Select[instances, Function[instance, MemberQ[priorities, rewritePriority[instance]]]],
			instance_ :> Replace[instance["Conclusion"], application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] :> (left -> right)]
		]]
	},
	With[{eager = With[{rules = Join[premiseRules, rulesOf[{2}]]}, Function[current, FixedPoint[Function[step, ReplaceAll[step, rules]], current, 8]]]},
		Fold[
			Function[{current, rules}, FixedPoint[Function[step, eager[ReplaceAll[step, rules]]], current, 8]],
			eager[term],
			{rulesOf[{1}], rulesOf[{1, 3}]}
		]
	]
]

(* An equation X == N for each outermost application of arithmetic X of the term whose normal form N as a polynomial
   with natural coefficients is smaller, proved by "Ring" over the statement's variables and hypotheses: an instance
   with its proof, which rewrites; six at most *)
normalizationInstances[environment_, telescope_Association, ids_List, universeParameters_, term_] := With[
	{candidates = DeleteDuplicates[Cases[term, site_application /; arithmeticApplicationQ[site] && looseBoundRange[site] == 0 && simplerNormalFormQ[site], {0, Infinity}]]},
	DeleteCases[
		Map[
			Function[site, With[
				{
					equation = coreEquality[coreNaturals[], site, coreOfAlgebra[Expand[algebraOf[site]]]],
					order = Join[ids, telescope["HypothesisIds"]]
				},
				With[{closed = makeDependentFunctionType[telescope["Context"], order, equation]},
					Replace[
						(* by Ring, or by computation where the term computes to its normal form, as 1 + Mod[0, p] to 1 *)
						firstClosedState[Map[
							Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduceAll[newProofState[environment, closed, universeParameters]]]]]]],
							{"Ring", "Reflexivity"}
						]],
						{
							state_TypeTheoryProof /; goalsClosedQ[state] :> Replace[verifyProofInKernel[environment, closed, universeParameters, state], {
								verified_TypeTheoryProof :> <|
									"Lemma" -> None, "Proof" -> completedProofTerm[verified], "Slots" -> {}, "Premises" -> {}, "PremiseProofs" -> {},
									"Conclusion" -> equation, "Rewrites" -> True, "SelfFeeding" -> False
								|>,
								_ -> None
							}],
							_ -> None
						}
					]
				]
			]],
			Take[Select[candidates, Function[site, ! AnyTrue[candidates, Function[other, other =!= site && ! FreeQ[other, site]]]]], UpTo[6]]
		],
		None
	]
]

arithmeticApplicationQ[site_] := MatchQ[First[applicationSpine[site]], constantReference[HoldComplete[Plus | Times | Power], _]]

(* an application of arithmetic where an equation of arithmetic is found: the natural numbers', or an operation of the
   integers or the rationals *)
arithmeticSiteQ[site_] := MatchQ[First[applicationSpine[site]], constantReference[head_, _] /; MemberQ[$arithmeticHeads, head] || numericOperationHeadQ[head]]

(* whether the term's normal form as a polynomial with natural coefficients is smaller than it, or the same sum with its
   number last, 1 + Mod[a, p] as Mod[a, p] + 1 *)
simplerNormalFormQ[site_] := With[{polynomial = Expand[algebraOf[site]]},
	naturalPolynomialQ[polynomial] && With[{normal = coreOfAlgebra[polynomial]},
		LeafCount[normal] < LeafCount[site] || MatchQ[site, application[application[constantReference[HoldComplete[Plus], _], _naturalLiteral], _]] && normal =!= site
	]
]

(* the state rewritten by each of the equations named where it applies, in turn; an equation whose left side is no
   subterm of the goal is not tried, a rewrite that would find nothing, which took most of a saturation's time *)
rewrittenBy[state_TypeTheoryProof, names_List] := Fold[
	Function[{current, name}, If[ goalsClosedQ[current] || ! leftSideInGoalQ[current, name],
		current,
		Replace[Quiet[catchKernelFailure[TypeTheoryTactic["Rewrite", name][current]]], Except[_TypeTheoryProof] -> current]
	]],
	state,
	names
]

(* whether the left side of the equation the hypothesis named is a subterm of the first goal; True for an equation under
   binders, which the rewrite instantiates, and where it cannot tell; False for a hypothesis that is no equation, as
   the parts of PrimeQ[p], whose failing rewrites took most of an attempt under such hypotheses (2026-12-01) *)
leftSideInGoalQ[state_TypeTheoryProof, name_] := With[{data = First[state]},
	With[{current = currentGoal[data, First[data["Goals"]]]},
		Replace[
			SelectFirst[Values[current["Context"]], Function[entry, entry["Name"] === HoldComplete[name]], None],
			{
				entry_Association :> Replace[weakHeadNormalForm[data["Environment"], current["Context"], entry["Type"]], {
					application[application[application[constantReference[HoldComplete[Equal], _], _], left_], _] :> ! FreeQ[current["Type"], left],
					dependentFunctionType[_, _, codomain_, _] :> quantifiedEquationQ[codomain],
					_ -> False
				}],
				None -> True
			}
		]
	]
]

(* whether a statement under binders, as written, ends in an equation *)
quantifiedEquationQ[dependentFunctionType[_, _, codomain_, _]] := quantifiedEquationQ[codomain]
quantifiedEquationQ[application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]] := True
quantifiedEquationQ[_] := False

(* The first goal of a proof state closed by a contradiction among its hypotheses, or split by cases on a disjunction
   among them each of whose disjuncts the hypotheses refute; the state, or a Failure. A hypothesis Not[X] and a hypothesis
   X prove any goal, by "falseElimination"; a disjunction is split with "Cases", whose goals the next steps close. *)
contradictionStep[proof_TypeTheoryProof] := With[{introduced = introduceAll[proof]},
	With[{data = First[introduced]},
		If[ data["Goals"] === {},
			introduced,
			With[{current = currentGoal[data, First[data["Goals"]]]},
				With[
					{
						negated = Association[KeyValueMap[Function[{id, entry}, Replace[negatedProposition[data["Environment"], current["Context"], entry["Type"]], {None -> Nothing, x_ :> (naturalNormalized[x] -> id)}]], current["Context"]]],
						positive = KeyValueMap[Function[{id, entry}, id -> naturalNormalized[entry["Type"]]], current["Context"]]
					},
					Replace[
						SelectFirst[positive, Function[rule, KeyExistsQ[negated, Last[rule]]], None],
						{
							(id_ -> type_) :> proofState @ solveGoal[data, First[data["Goals"]], makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], makeApplication[freeVariable[negated[type]], {freeVariable[id]}]}], {}],
							None :> Replace[
								SelectFirst[positive, Function[rule, disjunctionQ[Last[rule]] && refutedDisjunctionQ[Last[rule], Keys[negated]]], None],
								{
									(id_ -> _) :> Replace[current["Context"][id]["Name"], HoldComplete[name_] :> TypeTheoryTactic["Cases", name][introduced]],
									(* a negated equation the other hypotheses prove by arithmetic: Not[m + 1 == s] where
									   m < s and s <= m + 1 *)
									None :> Replace[
										FirstCase[
											Normal[negated],
											(equation : application[application[application[constantReference[HoldComplete[Equal], _], _], _], _] -> id_) :>
												With[{fact = contextFactProof[data["Environment"], current["Context"], equation, data["UniverseParameters"]]},
													{id, fact} /; ! FailureQ[fact]
												],
											None
										],
										{
											{id_, fact_} :> proofState @ solveGoal[data, First[data["Goals"]], makeApplication[coreConstant[HoldComplete["falseElimination"]], {
												current["Type"],
												makeApplication[freeVariable[id], {makeApplication[fact, Map[freeVariable, Keys[current["Context"]]]]}]
											}], {}],
											None -> Failure["NoContradiction", <||>]
										}
									]
								}
							]
						}
					]
				]
			]
		]
	]
]

(* X of a proposition Not[X] or X -> False, as written or after unfolding, or None *)
negatedProposition[environment_, context_, type_] := Replace[type, {
	application[constantReference[HoldComplete[Not], _], x_] :> x,
	dependentFunctionType[_, x_, constantReference[HoldComplete[False], _], _] :> x,
	_ :> Replace[Quiet[catchKernelFailure[weakHeadNormalForm[environment, context, type]]], {
		dependentFunctionType[_, x_, constantReference[HoldComplete[False], _], _] :> x,
		_ -> None
	}]
}]

(* whether each disjunct, through nested disjunctions, is among the refuted propositions *)
refutedDisjunctionQ[application[application[constantReference[HoldComplete[Or], _], left_], right_], refuted_List] :=
	refutedDisjunctionQ[left, refuted] && refutedDisjunctionQ[right, refuted]

refutedDisjunctionQ[disjunct_, refuted_List] := MemberQ[refuted, disjunct]

(* the first proof state without goals that the thunks give, each called only when those before it give none *)
firstClosedState[thunks_List] := Catch[
	Scan[Function[thunk, With[{state = thunk[]}, If[ MatchQ[state, _TypeTheoryProof] && goalsClosedQ[state], Throw[state, firstClosedState]]]], thunks];
	Failure["NoSaturatedProof", <||>],
	firstClosedState
]

(* whether an instance rewrites, by its theorem's left side as written (lemmaShape) *)
rewritesQ[instance_Association] := TrueQ[Lookup[instance, "Rewrites", False]]

(* When an instance rewrites: 0 never; 1 first, the outermost first; 3 after those; 2 eagerly, after every rewrite, as
   the hypotheses' equations (saturatedFinish, simulatedRewrite). After the rest come the laws that feed on themselves,
   as the remainder of a sum and of a product, which split whatever they find: a theorem about a product or a power,
   x^q x, the one form of x^(q + 1), or (k + 1) Binomial[n + 1, k + 1], rewrites it whole before the remainder of a
   product around it splits it; and the outermost first, a theorem about Mod[f[x], m] before one about f[x] inside it.
   Eager is an instance that reduces: its left side to a smaller term with no head that finds
   lemmas, a value as Binomial[q + 1, q + 1] == 1, which Pascal's rule would otherwise expand first; to a subterm of it,
   as Mod[Mod[x, s], s] == Mod[x, s], which keeps the remainder of a sum from nesting remainders without end; and an
   arithmetic normal form (normalizationInstances) (2026-12-01). *)
rewritePriority[instance_Association] := Replace[instance["Conclusion"], {
	_ /; ! rewritesQ[instance] :> 0,
	_ /; instance["Lemma"] === None :> 2,
	application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] /; LeafCount[right] < LeafCount[left] &&
		(FreeQ[right, site_application /; triggerHeadQ[First[applicationSpine[site]]]] || ! FreeQ[left, right]) :> 2,
	_ /; TrueQ[instance["SelfFeeding"]] :> 3,
	_ :> 1
}]

(* a conclusion that arithmetic or rewriting can use: no disjunction, conjunction, negation or implication *)
atomicConclusionQ[conclusion_] := ! MatchQ[conclusion, _dependentFunctionType] && ! MatchQ[First[applicationSpine[conclusion]], constantReference[HoldComplete[Or | And | Not], _]]

(* a conclusion the saturation takes: an atomic one, or a disjunction where the target is False, the statement a
   contradiction, whose disjuncts the hypotheses may each refute, as Euclid's lemma's Mod[a, p] == 0 || Mod[b, p] == 0
   against Not[Mod[a, p] == 0] and Not[Mod[b, p] == 0] ("Contradiction" in saturatedFinish) *)
usableConclusionQ[conclusion_, target_] := atomicConclusionQ[conclusion] || MatchQ[target, constantReference[HoldComplete[False], _]] && disjunctionQ[conclusion]

disjunctionQ[conclusion_] := MatchQ[conclusion, application[application[constantReference[HoldComplete[Or], _], _], _]]
