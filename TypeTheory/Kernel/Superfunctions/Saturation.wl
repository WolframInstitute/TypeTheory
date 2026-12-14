(* ::Package:: *)

(*
The saturation: a statement proved by its hypotheses, arithmetic and instances of the environment's theorems taken
as hypotheses, forward at its subterms and backward at its target, with the case splits of disjunctions and an order's
totality, conjunctions and casts. The instances come from Lemmas.wl and the rewriting from Rewriting.wl; the kernel
checks each proof.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[contextFactProof]
PackageScoped[lemmaSaturationInState]
PackageScoped[lemmaSaturationProof]
PackageScoped[positiveCasesInState]
PackageScoped[provedInstances]
PackageScoped[$saturationDepth]
PackageScoped[$saturationNesting]
PackageScoped[triggerSites]


(* ::Section:: *)
(*Usage Messages*)


contextFactProof::usage = "contextFactProof[environment, context, target, universeParameters] gives a closed term proving target from the hypotheses of context and arithmetic alone, or a Failure."
lemmaSaturationInState::usage = "lemmaSaturationInState[proof] closes the first goal of proof by lemmaSaturationProof over its context, or gives a Failure."
lemmaSaturationProof::usage = "lemmaSaturationProof[environment, coreStatement, universeParameters] proves coreStatement by its hypotheses, arithmetic and instances of the environment's theorems, splitting conjunctions, disjunctions and an order's cases, remembered per statement, or gives a Failure.\n\
lemmaSaturationProof[environment, coreStatement, universeParameters, premises] takes only the theorems and propositional axioms named in premises, as $saturationPremises does."
positiveCasesInState::usage = "positiveCasesInState[proof] splits a natural variable of the first goal of proof into 0 and q + 1, where a definition or a power recurses on it, where it divides, or where the goal compares it with 0, and closes the cases, or gives a Failure."
provedInstances::usage = "provedInstances[instances, prove] gives the instances whose premises all prove, each with \"PremiseProofs\", prove being a function of a premise that gives its proof or a Failure; an enumerated theorem's instances stop at the first proved."
$saturationDepth::usage = "$saturationDepth is how deep the saturation is nested in the premises of another, 0 at the top."
$saturationNesting::usage = "$saturationNesting is True where a backward instance's premise may be proved by the whole prover once more, as in the provers' last strategy."
triggerSites::usage = "triggerSites[term] gives the applications of heads that find lemmas among the subterms of term, none under a binder that uses its variable."


(* ::Section:: *)
(*Function Definitions*)


(* The environment's theorems as hypotheses. A statement ForAll[{x...}, Implies[h..., target]], its data binders and its
   hypotheses in any order, as a goal's context has them, is proved where its target follows by arithmetic, or by
   rewriting, from its hypotheses and from instances of the environment's theorems, found two ways. Forward, a theorem
   is found by the applications in its conclusion that hold all its variables and have a head that is no arithmetic,
   Mod[n, s] of "divisionIdentity" or Mod[a + b, s] of "remainderAddition", matched against the statement's subterms;
   its premises are proved from the hypotheses by arithmetic. Backward, a theorem whose conclusion matches the target,
   as Mod[n, s] == r of "remainderUnique", has its other variable solved from an equation among its premises, as the
   quotient q of n == s q + r (equationSolution); its premises are proved by arithmetic from the hypotheses and the
   forward instances that share a subterm with them, the forward instances taking the backward premises' subterms too.
   Where that fails, a second round of forward instances at the subterms of the first round's conclusions, equations to
   rewrite with only, as Mod[Mod[a, s], s] == Mod[a, s], is tried by rewriting. The target, the hypotheses and the
   theorems are in the natural numbers' one form (naturalNormalized). The proof is λ x h. P[x, h, instances], P a proof of the
   statement with the instances as hypotheses, checked by the kernel.
   A statement it fails on fails again at once: the provers try it on the statement and again on each goal they make of
   it, and a store never changes; the last 64 failures are kept, by the statement with its binders' names left out
   and the premises it was given. *)
$saturationFailures = <||>

lemmaSaturationProof[environment_, coreStatement_, universeParameters_List] := With[{key = {environment, universeParameters, $saturationDepth, TrueQ[$saturationNesting], TrueQ[$saturationLocalLemmas], $saturationPremises, namelessBinders[coreStatement]}},
	If[ KeyExistsQ[$saturationFailures, key],
		$saturationFailures[key],
		With[{result = Block[{$triggerEnvironment = environment}, Replace[
			conjunctionSaturationProof[environment, coreStatement, universeParameters],
			_Failure :> firstSuccess[{
				Function[totalitySaturationProof[environment, coreStatement, universeParameters]],
				Function[disjunctTargetProof[environment, coreStatement, universeParameters]],
				Function[disjunctionCasesProof[environment, coreStatement, universeParameters]]
			}]
		]]},
			If[ FailureQ[result], $saturationFailures = Append[Take[$saturationFailures, -Min[63, Length[$saturationFailures]]], key -> result]];
			result
		]
	]
]

(* The saturation with only the theorems named, as a proof another prover found cites them: the proof again in the
   kernel's terms, from the instances of those theorems that the statement's subterms and target find *)
lemmaSaturationProof[environment_, coreStatement_, universeParameters_List, premises_List] := Block[{$saturationPremises = premises},
	lemmaSaturationProof[environment, coreStatement, universeParameters]
]

(* the instances of the closed theorems named where the saturation is given its premises, each its own instance *)
listedClosedInstances[environment_] := Map[
	Function[lemma, instanceOf[lemma, <||>]],
	Select[environmentLemmas[environment], Function[lemma, TrueQ[Lookup[lemma, "Listed", False]] && lemma["Variables"] === {}]]
]

(* By cases on a theorem's disjunctive conclusion, where the saturation alone fails: an instance at the statement's
   subterms whose conclusion is D1 || D2, its premises proved, and the statement with each disjunct as a further
   hypothesis proved by the saturation, a conjunct of it a hypothesis of its own: the step of the division identity at
   k + 1, where the remainder of k + 1 is 0 and the quotient one more, or the remainder one more and the quotient the same
   ("remainderQuotientSuccessor"). The proof applies the recursor of Or to the instance. Not nested: the cases are not
   split again. A Failure where no case analysis proves the statement. *)
(* Not in the provers' early saturation, without local lemmas ($saturationLocalLemmas), where the cases of every
   disjunctive instance took the time induction needed: the power laws of Mod went from 2 s to undetermined
   (2026-12-01); an induction's steps and the later strategies have them. *)
$disjunctionCases = False

disjunctionCasesProof[_, _, _List] /; TrueQ[$disjunctionCases] || ! TrueQ[$saturationLocalLemmas] := Failure["NoCases", <||>]
disjunctionCasesProof[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	With[
		{
			ids = Select[telescope["Order"], Function[id, ! MemberQ[telescope["HypothesisIds"], id]]],
			premises = Map[naturalNormalized, telescope["Premises"]],
			target = naturalNormalized[telescope["Target"]]
		},
		If[ MatchQ[target, constantReference[HoldComplete[False], _]],
			Failure["ContradictionTarget", <||>],
			With[
				{instances = Take[
					provedInstances[
						Take[
							Select[
								(* at the statement's subterms, and the theorems a hypothesis is a premise of, as x == 0 || y == 0
								   of x y == 0 *)
								Join[lemmaInstances[environment, Join[{target}, premises]], hypothesisInstances[environment, premises], factoredHypothesisInstances[environment, premises]],
								Function[instance, disjunctionQ[instance["Conclusion"]] && casesRelevantQ[instance["Conclusion"], target, premises]]
							],
							UpTo[4]
						],
						Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic", "PolynomialReduce"}]]
					],
					UpTo[2]
				]},
				firstSuccess[Map[Function[instance, Function[casesOfInstance[environment, coreStatement, universeParameters, telescope, ids, instance]]], instances]]
			]
		]
	]
]

(* Whether the cases of a disjunction can settle an equation: with the equations of each disjunct and of the hypotheses,
   the target's sides are equal as polynomials, its difference in the ideal of theirs, as for the division identity at
   k + 1, where Mod[k + 1, s] == 0, Quotient[k + 1, s] == Quotient[k, s] + 1 and Mod[k, s] + 1 == s with the induction
   hypothesis make k + 1 == s Quotient[k + 1, s] + Mod[k + 1, s] an identity. A target that is no equation, an order or
   False, is not judged. The cases of a disjunction that cannot settle it, as at a remainder the target has but its sides
   do not need, took the time induction needed (2026-12-01). *)
casesRelevantQ[disjunction_, target : application[application[application[constantReference[HoldComplete[Equal], _], _], _], _], premises_List] :=
	AllTrue[disjunctsOf[disjunction], Function[disjunct,
		polynomialConsequenceQ[target, Join[premises, conjunctsOfProposition[disjunct]]] || refutedByPremiseQ[disjunct, premises]
	]]

(* whether a premise is the negation of the proposition, Not[y == 0] of the disjunct y == 0, whose case is a
   contradiction *)
refutedByPremiseQ[proposition_, premises_List] := MemberQ[premises,
	application[constantReference[HoldComplete[Not], _], proposition] | dependentFunctionType[_, proposition, constantReference[HoldComplete[False], _], _]
]

casesRelevantQ[_, _, _List] := True

(* whether the sides of an equation are equal as polynomials given the equations among the propositions, the difference in
   the ideal of theirs, the terms other than arithmetic atoms (algebraOf); twelve equations at most *)
polynomialConsequenceQ[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_], propositions_List] := With[
	{relations = Take[DeleteCases[Map[equationPolynomial, Select[propositions, equationQ]], 0], UpTo[12]], difference = Expand[algebraOf[left] - algebraOf[right]]},
	difference === 0 || relations =!= {} && With[{basis = Quiet[TimeConstrained[GroebnerBasis[relations, Variables[Join[relations, {difference}]]], 2, $Aborted]]},
		ListQ[basis] && TrueQ[Expand[Last[Quiet[PolynomialReduce[difference, basis, Variables[Join[basis, {difference}]]]]]] === 0]
	]
]

polynomialConsequenceQ[_, _List] := False

disjunctsOf[application[application[constantReference[HoldComplete[Or], _], left_], right_]] := Join[disjunctsOf[left], disjunctsOf[right]]
disjunctsOf[disjunct_] := {disjunct}

conjunctsOfProposition[application[application[constantReference[HoldComplete[And], _], left_], right_]] := Join[conjunctsOfProposition[left], conjunctsOfProposition[right]]
conjunctsOfProposition[conjunct_] := {conjunct}

equationQ[proposition_] := MatchQ[proposition, application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]]

equationPolynomial[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_]] := Expand[algebraOf[left] - algebraOf[right]]

(* the statement by the two cases of the instance's disjunction, each proved by the saturation with the disjunct as a
   further hypothesis *)
casesOfInstance[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, instance_Association] := Replace[instance["Conclusion"], {
	disjunction : application[application[constantReference[HoldComplete[Or], _], left_], right_] :> With[
		{
			context = telescope["Context"],
			locals = Join[Map[freeVariable, ids], Map[freeVariable, telescope["HypothesisIds"]]],
			caseStatement = Function[disjunct, makeDependentFunctionType[
				telescope["Context"],
				ids,
				Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], coreImplication[disjunct, telescope["Target"]], Reverse[telescope["Premises"]]]
			]]
		},
		With[{cases = Block[{$disjunctionCases = True}, Map[Function[disjunct, lemmaSaturationProof[environment, caseStatement[disjunct], universeParameters]], {left, right}]]},
			If[ AnyTrue[cases, FailureQ],
				Failure["CaseNotProved", <||>],
				With[{hypothesis = freshFreeVariable[], state = newProofState[environment, coreStatement, universeParameters]},
					With[
						{caseFunctions = MapThread[
							Function[{disjunct, proof}, makeLambda[
								extendContext[context, hypothesis, HoldComplete["h"], disjunct, "Explicit"],
								{hypothesis},
								makeApplication[completedProofTerm[proof], Append[locals, freeVariable[hypothesis]]]
							]],
							{{left, right}, cases}
						]},
						verifyProofInKernel[
							environment,
							coreStatement,
							universeParameters,
							proofState @ solveGoal[First[state], First[First[state]["Goals"]],
								makeLambda[context, telescope["Order"], makeApplication[coreConstant[recursorName[HoldComplete[Or]], {}], {
									left,
									right,
									Construct[lambdaAbstraction, HoldComplete["t"], disjunction, liftBoundVariables[telescope["Target"], 1, 0], "Explicit"],
									First[caseFunctions],
									Last[caseFunctions],
									instanceTerm[instance, locals, {}]
								}]],
								{}
							]
						]
					]
				]
			]
		]
	],
	_ :> Failure["NoDisjunction", <||>]
}]

(* A disjunctive target by one of its disjuncts, where the saturation alone fails: the statement with each disjunct as the
   target, the left first, proved by the saturation, and the disjunction by "orIntroductionLeft" or "orIntroductionRight";
   a Failure where neither disjunct is proved *)
disjunctTargetProof[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	Replace[telescope["Target"], {
		application[application[constantReference[HoldComplete[Or], _], left_], right_] :> With[
			{
				ids = Select[telescope["Order"], Function[id, ! MemberQ[telescope["HypothesisIds"], id]]],
				context = telescope["Context"]
			},
			With[{locals = Join[Map[freeVariable, ids], Map[freeVariable, telescope["HypothesisIds"]]]},
				(* each disjunct alone, and then the cases of excluded middle on the left *)
				Replace[firstSuccess[Map[
					Function[choice, Function[With[
						{term = FirstCase[
							Transpose[{telescope["Premises"], telescope["HypothesisIds"]}],
							{premise_, id_} /; premise === First[choice] :> freeVariable[id],
							Replace[lemmaSaturationProof[
								environment,
								makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], First[choice], Reverse[telescope["Premises"]]]],
								universeParameters
							], proof_TypeTheoryProof :> makeApplication[completedProofTerm[proof], locals]]
						]},
						If[ FailureQ[term],
							term,
							With[{state = newProofState[environment, coreStatement, universeParameters]},
								verifyProofInKernel[
									environment,
									coreStatement,
									universeParameters,
									proofState @ solveGoal[First[state], First[First[state]["Goals"]],
										makeLambda[context, telescope["Order"], makeApplication[coreConstant[Last[choice]], {left, right, term}]],
										{}
									]
								]
							]
						]
					]]],
					{{left, HoldComplete["orIntroductionLeft"]}, {right, HoldComplete["orIntroductionRight"]}}
				]], _Failure :> excludedMiddleCases[environment, coreStatement, universeParameters, telescope, ids, locals, left, right]]
			]
		],
		_ :> Failure["NoDisjunctiveTarget", <||>]
	}]
]

(* D1 || D2 by the cases of "excludedMiddle"[D1]: D1 gives the left, and with Not[D1] a further hypothesis the saturation
   proves D2, the right, as Mod[b, p] == 0 where p does not divide a, the unit whose product with b it divides; where the
   environment has excluded middle, as the prelude's choice gives it. A Failure where the other case is not proved. *)
excludedMiddleCases[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, locals_List, left_, right_] := If[
	! constantDeclaredQ[environment, HoldComplete["excludedMiddle"]],
	Failure["NoExcludedMiddle", <||>],
	With[
		{
			context = telescope["Context"],
			negated = makeApplication[coreConstant[HoldComplete[Not]], {left}],
			disjunction = makeApplication[coreConstant[HoldComplete[Or]], {left, right}]
		},
		With[{other = lemmaSaturationProof[
			environment,
			makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], coreImplication[negated, right], Reverse[telescope["Premises"]]]],
			universeParameters
		]},
			If[ FailureQ[other],
				other,
				With[{hypothesis = freshFreeVariable[], state = newProofState[environment, coreStatement, universeParameters]},
					verifyProofInKernel[
						environment,
						coreStatement,
						universeParameters,
						proofState @ solveGoal[First[state], First[First[state]["Goals"]],
							makeLambda[context, telescope["Order"], makeApplication[coreConstant[recursorName[HoldComplete[Or]], {}], {
								left,
								negated,
								Construct[lambdaAbstraction, HoldComplete["t"], makeApplication[coreConstant[HoldComplete[Or]], {left, negated}], liftBoundVariables[disjunction, 1, 0], "Explicit"],
								makeLambda[extendContext[context, hypothesis, HoldComplete["h"], left, "Explicit"], {hypothesis},
									makeApplication[coreConstant[HoldComplete["orIntroductionLeft"]], {left, right, freeVariable[hypothesis]}]
								],
								makeLambda[extendContext[context, hypothesis, HoldComplete["h"], negated, "Explicit"], {hypothesis},
									makeApplication[coreConstant[HoldComplete["orIntroductionRight"]], {left, right, makeApplication[completedProofTerm[other], Append[locals, freeVariable[hypothesis]]]}]
								],
								makeApplication[coreConstant[HoldComplete["excludedMiddle"]], {left}]
							}]],
							{}
						]
					]
				]
			]
		]
	]
]

(* An order of natural numbers by its totality, where the saturation alone fails: of x <= y the cases x <= y, the target,
   and y < x, refuted by the saturation with it as a hypothesis and False as the target, where a theorem's instance
   contradicts a hypothesis ("Contradiction"): k <= n where Binomial[n, k] is not 0, since n < k makes it 0. Of x < y the
   cases y <= x, refuted, and x < y. The proof applies the recursor of Or to "lessEqualTotality"; a Failure where the
   target is no such order or the other case is not refuted. *)
totalitySaturationProof[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	Replace[telescope["Target"], {
		application[application[constantReference[HoldComplete[LessEqual], _], x_], y_] :> orderCasesProof[environment, coreStatement, universeParameters, telescope, {x, y}, "Left"],
		application[application[constantReference[HoldComplete[Less], _], x_], y_] :> orderCasesProof[environment, coreStatement, universeParameters, telescope, {y, x}, "Right"],
		_ :> Failure["NoOrderTarget", <||>]
	}]
]

(* the target as the case of "lessEqualTotality"[a, b], Or[a <= b, b < a], on the side given, and the other side refuted *)
orderCasesProof[environment_, coreStatement_, universeParameters_List, telescope_Association, {a_, b_}, side_String] := With[
	{
		context = telescope["Context"],
		order = telescope["Order"],
		target = telescope["Target"],
		totality = makeApplication[coreConstant[HoldComplete["lessEqualTotality"]], {a, b}]
	},
	Replace[Quiet[catchKernelFailure[weakHeadNormalForm[environment, context, inferType[environment, context, totality]]]], {
		orType : application[application[constantReference[HoldComplete[Or], _], left_], right_] :> With[
			{other = If[side === "Left", right, left]},
			With[{refutation = lemmaSaturationProof[environment, makeDependentFunctionType[context, order, coreImplication[other, coreFalse[]]], universeParameters]},
				If[ FailureQ[refutation],
					refutation,
					With[
						{
							hypothesis = freshFreeVariable[],
							refuting = makeApplication[completedProofTerm[refutation], Map[freeVariable, order]],
							state = newProofState[environment, coreStatement, universeParameters]
						},
						With[
							{
								identity = makeLambda[extendContext[context, hypothesis, HoldComplete["h"], If[side === "Left", left, right], "Explicit"], {hypothesis}, freeVariable[hypothesis]],
								absurd = makeLambda[
									extendContext[context, hypothesis, HoldComplete["h"], other, "Explicit"],
									{hypothesis},
									makeApplication[coreConstant[HoldComplete["falseElimination"]], {target, makeApplication[refuting, {freeVariable[hypothesis]}]}]
								]
							},
							verifyProofInKernel[
								environment,
								coreStatement,
								universeParameters,
								proofState @ solveGoal[First[state], First[First[state]["Goals"]],
									makeLambda[context, order, makeApplication[coreConstant[recursorName[HoldComplete[Or]], {}], {
										left,
										right,
										Construct[lambdaAbstraction, HoldComplete["t"], orType, liftBoundVariables[target, 1, 0], "Explicit"],
										If[side === "Left", identity, absurd],
										If[side === "Left", absurd, identity],
										totality
									}]],
									{}
								]
							]
						]
					]
				]
			]
		],
		_ :> Failure["NoTotality", <||>]
	}]
]

namelessBinders[term_] := ReplaceRepeated[term, dependentFunctionType[Except[None], domain_, codomain_, binder_] :> dependentFunctionType[None, domain, codomain, binder]]

(* Conjunctions and casts, as a congruence written as PureMath writes CongruentQ, m > 0 && Divisible[a - b, m], unfolds
   to with natural numbers for a and b. A hypothesis that is a conjunction gives each conjunct as a hypothesis of its
   own, by "andEliminationLeft" and "andEliminationRight"; a target that is one is proved conjunct by conjunct and joined
   by "andIntroduction"; a conjunct is proved by the hypotheses or by the environment's theorems. In each, an operation
   of the integers on casts of natural numbers, as x + z written where integers are expected, which reads as
   "integerOfNatural"[x] + "integerOfNatural"[z], is the cast of the natural numbers' operation, "integerOfNatural"[x + z],
   the form the theorems about natural numbers are stated in; the proofs go along "integerOfNaturalAddition",
   "integerOfNaturalMultiplication" and "integerOfNaturalPower" by "equalitySubstitution". A statement with neither is
   the saturation's as it stands. *)
conjunctionSaturationProof[environment_, coreStatement_, universeParameters_List] := Module[{telescope, ids, split, folded},
	telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}];
	ids = Select[telescope["Order"], Function[id, ! MemberQ[telescope["HypothesisIds"], id]]];
	(* a conjunction stays a hypothesis beside its conjuncts, PrimeQ[p] for a theorem whose premise it is *)
	split = Catenate[MapThread[
		Function[{id, premise}, With[{parts = conjunctsOf[environment, telescope["Context"], premise, freeVariable[id]]},
			If[Length[parts] > 1, Prepend[parts, {premise, freeVariable[id]}], parts]
		]],
		{telescope["HypothesisIds"], telescope["Premises"]}
	]];
	Replace[If[TrueQ[$conjunctTacticsOnly], None,
		Quiet[catchKernelFailure[projectedFactsProof[environment, coreStatement, universeParameters, telescope, split]]]
	], Except[_TypeTheoryProof] :> (
		folded = Map[
			Function[pair, With[{casts = castsFolded[First[pair], {}]}, {casts["Term"], foldedHypothesisProof[telescope["Context"], casts["Steps"], Last[pair]]}]],
			split
		];
		If[ Length[split] == Length[telescope["Premises"]] && folded === split && castsFolded[telescope["Target"], {}]["Steps"] === {} &&
				! conjunctionQ[weakHeadNormalForm[environment, telescope["Context"], telescope["Target"]]],
			If[TrueQ[$conjunctTacticsOnly], Failure["NoConjunctions", <||>], saturationProofOf[environment, coreStatement, universeParameters]],
			With[{proof = conjunctTargetProof[environment, telescope["Context"], ids, Map[First, folded], telescope["Target"], universeParameters]},
				If[ FailureQ[proof],
					proof,
					With[{state = newProofState[environment, coreStatement, universeParameters]},
						verifyProofInKernel[
							environment,
							coreStatement,
							universeParameters,
							proofState @ solveGoal[First[state], First[First[state]["Goals"]],
								makeLambda[telescope["Context"], telescope["Order"], makeApplication[proof, Join[Map[freeVariable, ids], Map[Last, folded]]]],
								{}
							]
						]
					]
				]
			]
		]
	)]
]

conjunctionQ[application[application[constantReference[HoldComplete[And], _], _], _]] := True
conjunctionQ[_] := False

(* the conjuncts of a hypothesis, each with its proof from the hypothesis's proof: {{conjunct, proof}, ...} *)
conjunctsOf[environment_, context_, term_, proof_] := Replace[weakHeadNormalForm[environment, context, term], {
	application[application[constantReference[HoldComplete[And], _], left_], right_] :> Join[
		conjunctsOf[environment, context, left, makeApplication[coreConstant[HoldComplete["andEliminationLeft"]], {left, right, proof}]],
		conjunctsOf[environment, context, right, makeApplication[coreConstant[HoldComplete["andEliminationRight"]], {left, right, proof}]]
	],
	_ :> {{term, proof}}
}]

(* a closed term proving ForAll[{x...}, Implies[c..., target]], the target a conjunction or a conjunct, or a Failure *)
conjunctTargetProof[environment_, context_, ids_, conjuncts_List, target_, universeParameters_] := Replace[weakHeadNormalForm[environment, context, target], {
	application[application[constantReference[HoldComplete[And], _], left_], right_] :> With[
		{
			leftProof = conjunctTargetProof[environment, context, ids, conjuncts, left, universeParameters],
			rightProof = conjunctTargetProof[environment, context, ids, conjuncts, right, universeParameters]
		},
		If[ FailureQ[leftProof] || FailureQ[rightProof],
			Failure["NoConjunctProof", <||>],
			closedImplicationProof[context, ids, conjuncts, Function[locals,
				makeApplication[coreConstant[HoldComplete["andIntroduction"]], {left, right, makeApplication[leftProof, locals], makeApplication[rightProof, locals]}]
			]]
		]
	],
	_ :> With[{casts = castsFolded[target, {}]},
		Replace[conjunctProof[environment, context, ids, conjuncts, casts["Term"], universeParameters], {
			proof_ /; FailureQ[proof] || casts["Steps"] === {} :> proof,
			proof_ :> closedImplicationProof[context, ids, conjuncts, Function[locals, foldedTargetProof[context, casts["Steps"], makeApplication[proof, locals]]]]
		}]
	]
}]

(* a closed term proving ForAll[{x...}, Implies[c..., target]] for a target that is no conjunction: by the hypotheses,
   or by the environment's theorems *)
conjunctProof[environment_, context_, ids_, conjuncts_List, target_, universeParameters_] := Replace[
	premiseProof[environment, context, ids, conjuncts, <||>, target, universeParameters, {"Assumption", "LinearArithmetic"}],
	{
		proof_Association :> proof["Term"],
		(* a cheap fact, as the bound 1 <= p of a prime, wants the tactics alone *)
		failure_Failure /; TrueQ[$conjunctTacticsOnly] :> failure,
		(* the saturation itself, not split again: a conjunction stays among the hypotheses beside its conjuncts; and the
		   cases of a theorem's disjunctive conclusion, now that the conjuncts are hypotheses of their own, as x == 0 ||
		   y - z == 0 of x y == x z *)
		_Failure :> With[{statement = makeDependentFunctionType[context, ids, Fold[Function[{rest, premise}, coreImplication[premise, rest]], target, Reverse[conjuncts]]]},
			With[{saturated = firstSuccess[{
				Function[saturationProofOf[environment, statement, universeParameters]],
				Function[disjunctionCasesProof[environment, statement, universeParameters]]
			}]},
				If[FailureQ[saturated], saturated, completedProofTerm[saturated]]
			]
		]
	}
]

$conjunctTacticsOnly = False

(* λ x h. body[{x..., h...}], over the variables and new hypotheses of the conjuncts' types *)
closedImplicationProof[context_, ids_, conjuncts_List, body_] := With[{hypothesisIds = Table[freshFreeVariable[], Length[conjuncts]]},
	makeLambda[
		Fold[Function[{current, pair}, extendContext[current, First[pair], HoldComplete["h"], Last[pair], "Explicit"]], context, Transpose[{hypothesisIds, conjuncts}]],
		Join[ids, hypothesisIds],
		body[Join[Map[freeVariable, ids], Map[freeVariable, hypothesisIds]]]
	]
]

(* The term with each operation of the integers on casts folded into the cast of the natural numbers' operation, one at
   a time, innermost first: <|"Term" -> the folded term, "Steps" -> {<|"Before", "Site", "Folded", "Equation"|>, ...}|>,
   the equation a proof of Folded == Site *)
castsFolded[term_, steps_List] := With[{site = FirstCase[term, $castSitePattern, None, {0, Infinity}]},
	If[ site === None || Length[steps] >= 16,
		<|"Term" -> term, "Steps" -> steps|>,
		With[{fold = foldedCast[site]},
			castsFolded[ReplaceAll[term, site -> First[fold]], Append[steps, <|"Before" -> term, "Site" -> site, "Folded" -> First[fold], "Equation" -> Last[fold]|>]]
		]
	]
]

$castSitePattern = Alternatives[
	application[application[constantReference[HoldComplete["integerAddition" | "integerMultiplication"], _], application[constantReference[HoldComplete["integerOfNatural"], _], _]], application[constantReference[HoldComplete["integerOfNatural"], _], _]],
	application[application[constantReference[HoldComplete["integerPower"], _], application[constantReference[HoldComplete["integerOfNatural"], _], _]], _]
]

(* {the cast of the natural numbers' operation, a proof that it equals the site} *)
foldedCast[site_] := Replace[site, {
	application[application[constantReference[HoldComplete["integerAddition"], _], application[cast_, a_]], application[_, b_]] :>
		{Construct[application, cast, coreNaturalPlus[a, b]], makeApplication[coreConstant[HoldComplete["integerOfNaturalAddition"]], {a, b}]},
	application[application[constantReference[HoldComplete["integerMultiplication"], _], application[cast_, a_]], application[_, b_]] :>
		{Construct[application, cast, coreNaturalTimes[a, b]], makeApplication[coreConstant[HoldComplete["integerOfNaturalMultiplication"]], {a, b}]},
	application[application[constantReference[HoldComplete["integerPower"], _], application[cast_, a_]], n_] :>
		{Construct[application, cast, coreNaturalPower[a, n]], makeApplication[coreConstant[HoldComplete["integerOfNaturalPower"]], {a, n}]}
}]

(* the proof of a target from the proof of its folded form, each step back by "equalitySubstitution" *)
foldedTargetProof[context_, steps_List, proof_] := Fold[
	Function[{current, step}, makeApplication[coreConstant[HoldComplete["equalitySubstitution"], {1}], {coreIntegers[], castMotive[context, step], step["Folded"], step["Site"], step["Equation"], current}]],
	proof,
	Reverse[steps]
]

(* the proof of a hypothesis's folded form from the hypothesis's proof *)
foldedHypothesisProof[context_, steps_List, proof_] := Fold[
	Function[{current, step}, makeApplication[coreConstant[HoldComplete["equalitySubstitution"], {1}], {
		coreIntegers[],
		castMotive[context, step],
		step["Site"],
		step["Folded"],
		makeApplication[coreConstant[HoldComplete["equalitySymmetry"], {1}], {coreIntegers[], step["Folded"], step["Site"], step["Equation"]}],
		current
	}]],
	proof,
	steps
]

(* λ w. the term before the step with w for each copy of the site *)
castMotive[context_, step_Association] := With[{id = freshFreeVariable[]},
	makeLambda[extendContext[context, id, HoldComplete["w"], coreIntegers[], "Explicit"], {id}, ReplaceAll[step["Before"], step["Site"] -> freeVariable[id]]]
]

saturationProofOf[environment_, coreStatement_, universeParameters_List] := With[{telescope = saturationTelescope[environment, <||>, coreStatement, {}, {}]},
	Block[{$localLemmas = localLemmas[environment, telescope["Context"], telescope["HypothesisIds"], Map[naturalNormalized, telescope["Premises"]]]},
		saturationProofOf[environment, coreStatement, universeParameters, telescope]
	]
]

saturationProofOf[environment_, coreStatement_, universeParameters_List, telescope_Association] := Module[
	{ids, hypothesisIds, premises, target, backward, first, firstProved},
	hypothesisIds = telescope["HypothesisIds"];
	ids = Select[telescope["Order"], Function[id, ! MemberQ[hypothesisIds, id]]];
	premises = Map[naturalNormalized, telescope["Premises"]];
	target = naturalNormalized[telescope["Target"]];
	(* an unknown a goal's term stands for only where the premises may nest the whole prover: elsewhere the hard premise
	   of each candidate, by the cofactor search, took most of an induction's steps (2026-12-01) *)
	(* the remainders the hypotheses know, Mod[b, a] == 0, solve a backward unknown too: the quotient of c by a is
	   Quotient[b, a] Quotient[c, b] where Mod[b, a] == 0 and Mod[c, b] == 0 *)
	backward = Take[
		Block[{$knownRemainders = remainderFacts[premises]},
			backwardInstances[environment, target, If[TrueQ[$saturationNesting] && $saturationDepth == 0, goalCandidates[environment, telescope["Context"], target, premises], {}]]
		],
		UpTo[4]
	];
	first = DeleteDuplicatesBy[
		Join[
			(* the closed theorems named where the saturation is given its premises, which no subterm finds *)
			Select[listedClosedInstances[environment], Function[instance, usableConclusionQ[instance["Conclusion"], target]]],
			Take[
				Select[
					lemmaInstances[environment, Join[{target}, premises, Catenate[Map[Function[instance, instance["Premises"]], backward]]]],
					Function[instance, usableConclusionQ[instance["Conclusion"], target]]
				],
				UpTo[16]
			],
			(* the theorems a hypothesis is a premise of, last, so that rewriting with them comes after the rest; those that
			   conclude False after the others, whose premise the hypotheses must refute *)
			Take[
				SortBy[
					Select[hypothesisInstances[environment, premises], Function[instance, usableConclusionQ[instance["Conclusion"], target]]],
					Function[instance, MatchQ[instance["Conclusion"], constantReference[HoldComplete[False], _]]]
				],
				UpTo[4]
			]
		],
		Function[instance, instance["Conclusion"]]
	];
	firstProved = provedInstances[first, Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]]];
	(* the forward instances alone, by assumption and rewriting, before the backward premises cost anything: a backward
	   theorem may restate the target, as "equalRemaindersOfDivisible" does Mod[x, m] == Mod[y, m] by Divisible *)
	With[
		{
			prove = Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]],
			(* with the equations to rewrite with at the subterms of the instances' conclusions, round by round, as
			   Pascal's rule at the Binomial[n + 1, k + 1] of an unfolded sum and then Binomial[n, 0] == 1 at what Pascal's
			   rule gives, after them *)
			closure = If[ firstProved === {},
				{},
				rewritingClosure[environment, firstProved, Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]], 2]
			]
		},
		(* each tried only where those before fail, the cheap first; the instances at the target as rewriting would
		   leave it computed once, for the two steps that take them *)
		Module[{drivenCache = None, drivenOnce},
		drivenOnce[] := If[ drivenCache === None,
			drivenCache = targetDrivenInstances[environment, target, premises, closure, prove, telescope, ids, universeParameters];
			drivenCache,
			drivenCache
		];
		firstSuccess[{
			(* the hypotheses' equations alone by the cofactor search, where the target follows from them as polynomials,
			   as x == y from y - x == 0 of the rationals *)
			Function[If[ polynomialConsequenceQ[target, premises] && ! closedEquationQ[target],
				saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, {}, {}, {"LinearArithmetic", "PolynomialReduce"}],
				Failure["NotAPolynomialConsequence", <||>]
			]],
			(* the forward instances alone, by assumption and rewriting *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, closure, {}, {"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}]
			]],
			(* the backward instances, their premises by tactics *)
			Function[backwardSaturationProof[environment, coreStatement, universeParameters, telescope, ids, premises, target, backward, firstProved, False]],
			(* a theorem's conclusion R[c, f[a, b]] at the target R[c, T], a and b the arguments of two known R[c, t], where
			   f[t1, t2] and T are equal as polynomials: 0 <= (y - x) + (z - y) of the closure of the nonnegative under
			   addition at 0 <= z - x, the bridge z - x == (y - x) + (z - y) by "Ring" *)
			Function[ringBridgeAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, closure, prove]],
			(* the instances at the target as rewriting would leave it: they cost a search *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				With[{driven = drivenOnce[]},
					If[ driven === closure,
						Failure["NoSaturatedProof", <||>],
						saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, driven, {}, {"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}]
					]
				]
			]],
			(* The equations of the instances combined by the cofactor search, where the target's sides are equal as
			   polynomials given them: absorption's step, (j + 2) Binomial[n + 2, j + 2] == (n + 2) Binomial[n + 1, j + 1]
			   from Pascal's rule twice and the induction hypothesis at j and j + 1, with the cofactors j + 2 and n + 1 *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				With[{driven = drivenOnce[]},
					With[{equations = Join[premises, Map[Function[instance, instance["Conclusion"]], driven]]},
						Which[
							polynomialConsequenceQ[target, equations],
								saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, driven, {}, {"LinearArithmetic", "PolynomialReduce"}],
							(* or the target as rewriting leaves it, the remainders inside it reduced: Mod[Mod[a, p] b, p] as
							   Mod[Mod[a, p] Mod[b, p], p], which the remainder of a product a b equals *)
							polynomialConsequenceQ[simulatedRewrite[target, premises, driven], equations],
								saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, driven, {}, {"RewritePolynomialReduce"}],
							True,
								Failure["NotAPolynomialConsequence", <||>]
						]
					]
				]
			]],
			(* The backward instances at the target as the definitions unfold it, the rules that feed on themselves left
			   out: Mod[s[n] + Binomial[p, n + 1] a^n a, p] == 1 by the uniqueness of the remainder, its quotient solved
			   with the remainders known, Mod[s[n], p] == 1 of the induction hypothesis and Mod[Binomial[p, n + 1], p] == 0,
			   and the division identities its premises need *)
			Function[If[ closure === {},
				Failure["NoForwardInstances", <||>],
				unfoldedBackwardAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, drivenOnce[], prove]
			]],
			(* The backward premises by the whole prover: a backward theorem that restates the target would spend the time
			   a cheaper one does not need. Early, the whole prover takes only a premise of the natural numbers for a target
			   of the integers, as Mod[x + z, m] == Mod[y + z, m] for Divisible[x + z - (y + z), m], a step down; the
			   provers' last strategy takes any. *)
			Function[If[ $saturationDepth > 0 || backward === {} || ! (TrueQ[$saturationNesting] || integerTermQ[target]),
				Failure["NoNesting", <||>],
				backwardSaturationProof[environment, coreStatement, universeParameters, telescope, ids, premises, target, backward, firstProved, True]
			]]
		}]
		]
	]
]

(* The theorems with a conclusion R[c, f[v1, v2]], f an operation of arithmetic and v1, v2 two of its variables, met at
   the target R[c, T] modulo the ring: v1 and v2 bound to the arguments t1, t2 of known propositions R[c, t] among the
   hypotheses and instances, where f[t1, t2] is T as a polynomial and not as written. The bridge T == f[t1, t2] is proved
   by "Ring" and rewrites the target to the instance's conclusion, whose premises the facts prove. Sixteen pairs at most
   for each theorem; a Failure where none closes. *)
ringBridgeAttempt[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, premises_List, target_, closure_List, prove_] := Replace[target, {
	application[application[relation : constantReference[_, _], fixed_], argument_] /; triggerHeadQ[relation] || integerOrderHeadQ[relation] :> With[
		{facts = Join[premises, Map[Function[instance, instance["Conclusion"]], closure]]},
		With[{known = DeleteDuplicates[Cases[facts, application[application[relation, fixed], t_] :> t]]},
			If[ Length[known] < 2,
				Failure["NoKnownTerms", <||>],
				firstSuccess[Catenate[Map[
					Function[lemma, Replace[lemma["Conclusion"], {
						application[application[relation, lemmaFixed_], application[application[operation_, freeVariable[v1_]], freeVariable[v2_]]] /;
							v1 =!= v2 && MemberQ[lemma["Variables"], v1] && MemberQ[lemma["Variables"], v2] && arithmeticSiteQ[application[application[operation, freeVariable[v1]], freeVariable[v2]]] :>
							With[{binding = coreMatch[lemmaFixed, fixed, lemma["Variables"], <||>]},
								If[ binding === None,
									{},
									Map[
										Function[pair, Function[ringBridgeCase[environment, coreStatement, universeParameters, telescope, ids, premises, target, closure, prove, lemma, binding, v1, v2, operation, argument, pair]]],
										Take[Select[Tuples[known, 2], Function[pair, ringEqualQ[makeApplication[operation, pair], argument]]], UpTo[16]]
									]
								]
							],
						_ -> {}
					}]],
					environmentLemmas[environment]
				]]]
			]
		]
	],
	_ :> Failure["NoRelationTarget", <||>]
}]

(* whether two terms differ as written but agree as polynomials *)
ringEqualQ[left_, right_] := left =!= right && TrueQ[Expand[algebraOf[left] - algebraOf[right]] === 0]

ringBridgeCase[environment_, coreStatement_, universeParameters_List, telescope_Association, ids_List, premises_List, target_, closure_List, prove_, lemma_, binding_, v1_, v2_, operation_, argument_, pair_List] := With[
	{
		combined = makeApplication[operation, pair],
		order = Join[ids, telescope["HypothesisIds"]]
	},
	With[{equation = coreEquality[Quiet[catchKernelFailure[inferType[environment, telescope["Context"], argument]]], argument, combined]},
		With[{closed = makeDependentFunctionType[telescope["Context"], order, equation]},
			Replace[
				firstClosedState[{Function[Quiet[catchKernelFailure[TypeTheoryTactic["Ring"][introduceAll[newProofState[environment, closed, universeParameters]]]]]]}],
				{
					state_TypeTheoryProof /; goalsClosedQ[state] :> With[{verified = verifyProofInKernel[environment, closed, universeParameters, state]},
						If[ FailureQ[verified],
							verified,
							With[
								{
									bridge = <|
										"Lemma" -> None, "Proof" -> completedProofTerm[verified], "Slots" -> {}, "Premises" -> {}, "PremiseProofs" -> {},
										"Conclusion" -> equation, "Rewrites" -> True, "SelfFeeding" -> False
									|>,
									(* its premises from the hypotheses and the instances that share a subterm with them, as
									   0 <= y - x of x <= y *)
									backward = provedInstances[
										{instanceOf[lemma, Join[binding, <|v1 -> First[pair], v2 -> Last[pair]|>]]},
										Function[premise, premiseProof[environment, telescope["Context"], ids, premises, relevantConclusions[closure, premise], premise, universeParameters, {"Assumption", "LinearArithmetic"}]]
									]
								},
								If[ backward === {},
									Failure["PremisesNotProved", <||>],
									saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, Append[closure, bridge], backward, {"Assumption", "Rewrite"}]
								]
							]
						]
					],
					_ :> Failure["NoRingBridge", <||>]
				}
			]
		]
	]
]

(* The backward instances at the target unfolded by the instances whose rules do not feed on themselves, with the
   remainders the hypotheses and instances know for the quotients, the division identities at the subterms of their
   premises, and their premises proved from those; the statement then by rewriting, the backward instances last in
   the order and first in the reverse *)
unfoldedBackwardAttempt[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, driven_List, prove_] := With[
	{unfolded = simulatedRewrite[target, premises, Select[driven, Function[instance, ! TrueQ[instance["SelfFeeding"]]]]]},
	If[ unfolded === target,
		Failure["NothingUnfolded", <||>],
		Block[{$knownRemainders = remainderFacts[Join[premises, Map[Function[instance, instance["Conclusion"]], driven]]]},
			With[{backward = Take[backwardInstances[environment, unfolded], UpTo[4]]},
				If[ backward === {},
					Failure["NoBackwardInstances", <||>],
					With[{facts = Join[driven, provedInstances[
						Take[Select[lemmaInstances[environment, Catenate[Map[Function[instance, instance["Premises"]], backward]]], Function[instance, atomicConclusionQ[instance["Conclusion"]]]], UpTo[12]],
						prove
					]]},
						With[{proved = provedInstances[backward, Function[premise,
							premiseProof[environment, telescope["Context"], ids, premises, relevantConclusions[facts, premise], premise, universeParameters, {"Assumption", "LinearArithmetic", "PolynomialReduce"}]
						]]},
							If[ proved === {},
								Failure["NoBackwardInstances", <||>],
								saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, facts, proved, {"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}]
							]
						]
					]
				]
			]
		]
	]
]

(* the first result of the thunks that is no Failure, each called only when those before it fail *)
firstSuccess[thunks_List] := Catch[
	Scan[Function[thunk, With[{result = thunk[]}, If[ ! FailureQ[result], Throw[result, firstSuccess]]]], thunks];
	Failure["NoSaturatedProof", <||>],
	firstSuccess
]

(* the backward instances' premises proved, then the statement by every finisher, and a second round of rewriting *)
backwardSaturationProof[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, backward_, firstProved_, nested_] := Module[
	{backwardProved, attempt},
	backwardProved = provedInstances[backward, Function[premise, Replace[
		premiseProof[environment, telescope["Context"], ids, premises, relevantConclusions[firstProved, premise], premise, universeParameters, {"Assumption", "LinearArithmetic", "PolynomialReduce"}],
		(* a premise about a lemma's head, as Mod[x + z, m] == Mod[y + z, m], or of the integers' order, as 0 <= y z - x z,
		   by the whole prover, once *)
		_Failure /; nested && (triggerSites[premise] =!= {} || integerOrderHeadQ[First[applicationSpine[premise]]]) && (TrueQ[$saturationNesting] || integerTermQ[target] && ! integerTermQ[premise]) :>
			nestedPremiseProof[environment, telescope["Context"], ids, premises, premise, universeParameters]
	]]];
	If[ firstProved === {} && backwardProved === {} || MatchQ[weakHeadNormalForm[environment, telescope["Context"], target], dependentFunctionType[_, domain_, _, _] /; ! TrueQ[Quiet[propositionQ[environment, telescope["Context"], domain]]]],
		Failure["NoLemmaInstances", <||>],
		attempt = saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, firstProved, backwardProved, {"Assumption", "Rewrite", "LinearArithmetic", "PolynomialReduce", "Contradiction"}];
		If[ ! FailureQ[attempt],
			attempt,
			With[
				{
					second = provedInstances[
						Take[
							Select[
								lemmaInstances[environment, Map[Function[instance, instance["Conclusion"]], Join[firstProved, backwardProved]]],
								Function[instance, rewritesQ[instance] && ! MemberQ[Map[Function[known, known["Conclusion"]], firstProved], instance["Conclusion"]]]
							],
							UpTo[8]
						],
						Function[premise, premiseProof[environment, telescope["Context"], ids, premises, <||>, premise, universeParameters, {"Assumption", "LinearArithmetic"}]]
					]
				},
				If[ second === {},
					attempt,
					saturationAttempt[environment, coreStatement, universeParameters, telescope, ids, premises, target, Join[firstProved, second], backwardProved, {"Rewrite"}]
				]
			]
		]
	]
]

(* The statement proved with the instances as further hypotheses, by the finishers given, and the proof of the
   statement itself, checked by the kernel, or a Failure *)
(* An attempt by assumption and rewriting alone is made only where the rewriting, as rules on the terms, in either order,
   leaves sides equal or equal as polynomials, or the target is a conclusion: a failing attempt's tactics, its
   introductions and rewrites under dozens of hypotheses, took most of a saturation's time (2026-12-01) *)
saturationAttempt[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, forwardProved_, backwardProved_, finishers_List] /;
	SubsetQ[{"Assumption", "Rewrite", "RewriteReversed", "Contradiction"}, finishers] && ! simulatedClosableQ[target, premises, Join[forwardProved, backwardProved]] &&
		! contradictionVisibleQ[environment, telescope["Context"], Join[premises, Map[Function[instance, instance["Conclusion"]], Join[forwardProved, backwardProved]]]] := Failure["NotClosedByRewriting", <||>]

(* whether a proposition and its negation are among the hypotheses, or a disjunction whose disjuncts they each refute,
   which "Contradiction" closes *)
contradictionVisibleQ[environment_, context_, hypotheses_List] := With[
	{refuted = DeleteCases[Map[Function[hypothesis, Replace[negatedProposition[environment, context, hypothesis], x : Except[None] :> naturalNormalized[x]]], hypotheses], None]},
	refuted =!= {} && AnyTrue[hypotheses, Function[hypothesis, MemberQ[refuted, hypothesis] || disjunctionQ[hypothesis] && refutedDisjunctionQ[hypothesis, refuted]]]
]

saturationAttempt[environment_, coreStatement_, universeParameters_, telescope_, ids_, premises_, target_, forwardProved_, backwardProved_, finishers_List] := With[
	{context = telescope["Context"], conclusions = Map[Function[instance, instance["Conclusion"]], Join[forwardProved, backwardProved]]},
	With[
		{inner = saturatedFinish[
			environment,
			makeDependentFunctionType[context, ids, Fold[Function[{rest, premise}, coreImplication[premise, rest]], target, Reverse[Join[premises, conclusions]]]],
			universeParameters,
			Length[ids],
			Length[premises],
			conclusions,
			Map[rewritePriority, Join[forwardProved, backwardProved]],
			finishers
		]},
		If[ FailureQ[inner],
			inner,
			With[
				{
					locals = Join[Map[freeVariable, ids], Map[freeVariable, telescope["HypothesisIds"]]],
					state = newProofState[environment, coreStatement, universeParameters]
				},
				With[{forwardTerms = Map[Function[instance, instanceTerm[instance, locals, {}]], forwardProved]},
					verifyProofInKernel[
						environment,
						coreStatement,
						universeParameters,
						proofState @ solveGoal[First[state], First[First[state]["Goals"]],
							makeLambda[
								context,
								telescope["Order"],
								makeApplication[completedProofTerm[inner], Join[locals, forwardTerms, Map[Function[instance, instanceTerm[instance, locals, forwardTerms]], backwardProved]]]
							],
							{}
						]
					]
				]
			]
		]
	]
]

(* The binders of a statement, in their order, data and hypotheses, up to its target: a hypothesis on which the rest
   depends ends them *)
saturationTelescope[environment_, context_, term_, order_List, premises_List] := Replace[weakHeadNormalForm[environment, context, term], {
	dependentFunctionType[_, domain_, codomain_, _] /; TrueQ[Quiet[propositionQ[environment, context, domain]]] && looseBoundRange[codomain] == 0 :> With[{id = freshFreeVariable[]},
		saturationTelescope[environment, extendContext[context, id, HoldComplete["h"], domain, "Explicit"], codomain, Append[order, id], Append[premises, id -> domain]]
	],
	dependentFunctionType[name_, domain_, codomain_, binder_] /; ! TrueQ[Quiet[propositionQ[environment, context, domain]]] :> With[{id = freshFreeVariable[]},
		saturationTelescope[environment, extendContext[context, id, name, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]], Append[order, id], premises]
	],
	_ :> <|"Context" -> context, "Order" -> order, "HypothesisIds" -> Keys[premises], "Premises" -> Values[premises], "Target" -> term|>
}]

(* A closed term proving ForAll[context, target], the context's hypotheses among its binders, by the hypotheses and
   arithmetic alone, conjunctions such as PrimeQ[p] split; or a Failure *)
contextFactProof[environment_, context_, target_, universeParameters_] := With[{closed = makeDependentFunctionType[context, Keys[context], target]},
	Replace[
		firstClosedState[Map[
			Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduceAll[newProofState[environment, closed, universeParameters]]]]]]],
			{"Assumption", "LinearArithmetic"}
		]],
		{
			state_TypeTheoryProof :> Replace[verifyProofInKernel[environment, closed, universeParameters, state], verified_TypeTheoryProof :> completedProofTerm[verified]],
			_Failure :> Replace[
				Quiet[catchKernelFailure[Block[{$triggerEnvironment = environment, $conjunctTacticsOnly = True}, conjunctionSaturationProof[environment, closed, universeParameters]]]],
				verified_TypeTheoryProof :> completedProofTerm[verified]
			]
		}
	]
]

(* the first goal closed by False from its hypotheses, as PrimeQ[0], which is 2 <= 0 and more: a proof state or a Failure *)
contradictionInState[proof_TypeTheoryProof] := With[{data = First[introduceAll[proof]]},
	If[ data["Goals"] === {},
		proofState[data],
		With[{goal = First[data["Goals"]]},
			With[{current = currentGoal[data, goal]},
				With[{falsity = contextFactProof[data["Environment"], current["Context"], coreFalse[], data["UniverseParameters"]]},
					If[ FailureQ[falsity],
						falsity,
						proofState @ solveGoal[data, goal, makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], makeApplication[falsity, Map[freeVariable, Keys[current["Context"]]]]}], {}]
					]
				]
			]
		]
	]
]

(* The first goal split on a natural variable of it that its hypotheses make at least 1, as the prime p of 0^p: 0
   contradicts them, and the goal at q + 1 is closed by the basic tactics, where a power by q + 1 computes; a proof state
   or a Failure. Not nested: the goal at q + 1 is not split again. *)
$positiveCasesDepth = 0

positiveCasesInState[proof_TypeTheoryProof] := If[ $positiveCasesDepth > 0,
	Failure["NestedCases", <||>],
	With[{introduced = introduceAll[proof]},
		With[{data = First[introduced]},
			If[ data["Goals"] === {},
				introduced,
				With[{current = currentGoal[data, First[data["Goals"]]]},
					(* in the environment's terms, where a definition named by a string, as "choose", is a site too *)
					(* the variables the hypotheses make positive first, whose case 0 they refute; then the others, whose
					   case 0 is proved too, as k of (k + 1) Binomial[n + 1, k + 1] *)
					With[{candidates = Block[{$triggerEnvironment = data["Environment"]}, With[
						{
							sites = Select[Keys[current["Context"]], Function[id,
								naturalNumberTypeQ[data["Environment"], current["Context"], current["Context"][id]["Type"]] && positiveCaseSiteQ[current["Type"], id]
							]],
							zeroSites = Select[Keys[current["Context"]], Function[id,
								naturalNumberTypeQ[data["Environment"], current["Context"], current["Context"][id]["Type"]] &&
									(divisorSiteQ[current["Type"], id] || zeroComparedQ[current["Type"], id]) && ! positiveCaseSiteQ[current["Type"], id]
							]]
						},
						With[{positiveQ = Function[id,
							! FailureQ[contextFactProof[data["Environment"], current["Context"], coreNaturalLessEqual[Construct[naturalLiteral, 1], freeVariable[id]], data["UniverseParameters"]]]
						]},
							(* a divisor or a variable compared with 0 splits only where the hypotheses leave it possibly 0:
							   where they make it positive, the theorems that assume 1 <= s apply as it is *)
							With[{positive = Select[sites, positiveQ]},
								Join[positive, Complement[sites, positive], Select[zeroSites, Function[id, ! positiveQ[id]]]]
							]
						]
					]]},
						(* the first goal alone is split and its cases closed, the goals after it kept as they are: in an
						   induction they are its other case, which the closers here, splitting nothing, would fail on *)
						With[{single = proofState[Join[data, <|"Goals" -> {First[data["Goals"]]}|>]], others = Rest[data["Goals"]]},
							Catch[
								Scan[
									Function[id, With[
										{cased = Quiet[catchKernelFailure[Replace[current["Context"][id]["Name"], HoldComplete[name_] :> TypeTheoryTactic["Cases", name][single]]]]},
										With[{closed = If[FailureQ[cased], cased, Block[{$positiveCasesDepth = 1}, closeAllGoalsWith[cased, Function[state,
											Replace[Quiet[catchKernelFailure[contradictionInState[state]]], _Failure :> Quiet[catchKernelFailure[closeGoalBasic[introduceAll[state]]]]]
										]]]]},
											If[ MatchQ[closed, _TypeTheoryProof] && goalsClosedQ[closed], Throw[proofState[Join[First[closed], <|"Goals" -> others|>]], positiveCasesInState]]
										]
									]],
									Take[candidates, UpTo[2]]
								];
								Failure["NoPositiveCases", <||>],
								positiveCasesInState
							]
						]
					]
				]
			]
		]
	]
]

(* whether the variable stands where a split at q + 1 computes: an exponent, as of 0^p, or an argument of a definition
   other than the remainder, quotient and divisibility, as n of Binomial[n, k] *)
positiveCaseSiteQ[term_, id_Integer] := exponentVariableQ[term, id] || ! FreeQ[
	term,
	site_application /; triggerHeadQ[First[applicationSpine[site]]] && ! MatchQ[First[applicationSpine[site]], constantReference[HoldComplete[Mod | Quotient | Divisible | PowerMod | "integerMod" | "integerQuotient" | "integerDivisible" | "integerPowerMod"], _]] &&
		MemberQ[Last[applicationSpine[site]], freeVariable[id]]
]

(* whether the variable is the divisor of a remainder, a quotient or a divisibility of natural numbers, where the
   theorems about them assume 1 <= s: Divisible[n, n] and Mod[a b, s] == Mod[Mod[a, s] Mod[b, s], s] hold at 0 by
   "remainderZero" and at q + 1 by the theorems *)
divisorSiteQ[term_, id_Integer] := ! FreeQ[term, application[application[constantReference[HoldComplete[Mod | Quotient | Divisible], _], _], freeVariable[id]]]

(* whether the term compares the variable with 0, as the disjunct a == 0 of a b == 0 => a == 0 || b == 0, whose case 0
   is that disjunct *)
zeroComparedQ[term_, id_Integer] := ! FreeQ[term, application[application[application[constantReference[HoldComplete[Equal], _], _], freeVariable[id]], naturalLiteral[0]]]

(* the first goal closed by the environment's theorems over its context, a proof state, or a Failure *)
lemmaSaturationInState[proof_TypeTheoryProof] := With[{data = First[proof]},
	If[ data["Goals"] === {},
		proof,
		With[{goal = First[data["Goals"]]},
			With[{current = currentGoal[data, goal]},
				With[{ids = Keys[current["Context"]]},
					With[{saturated = lemmaSaturationProof[data["Environment"], makeDependentFunctionType[current["Context"], ids, current["Type"]], data["UniverseParameters"]]},
						If[ FailureQ[saturated],
							saturated,
							proofState @ solveGoal[data, goal, makeApplication[completedProofTerm[saturated], Map[freeVariable, ids]], {}]
						]
					]
				]
			]
		]
	]
]

(* the instance's proof: the theorem at its arguments and, at its premises' places, their proofs at the locals and the
   proofs of the forward instances each used *)
(* an equation with a proof of its own, over the statement's variables and hypotheses, applied to them *)
instanceTerm[instance_Association, locals_List, _List] /; KeyExistsQ[instance, "Proof"] := makeApplication[instance["Proof"], locals]
instanceTerm[instance_Association, locals_List, forwardTerms_List] := makeApplication[
	(* a theorem of the environment by its name, a hypothesis by its free variable *)
	Replace[instance["Lemma"], name_HoldComplete :> coreConstant[name]],
	Fold[
		Function[{terms, slot}, Append[terms, Replace[slot, {
			{"Data", term_} :> term,
			{"Premise", k_Integer} :> With[{proof = Extract[instance["PremiseProofs"], k]},
				makeApplication[proof["Term"], Join[locals, Map[Function[index, Extract[forwardTerms, index]], proof["Forward"]]]]
			]
		}]]],
		{},
		instance["Slots"]
	]
]

(* the instances with the proofs of their premises, those with a premise not proved left out: each instance's premises
   in their order, none after the first that fails, as the hard Mod[a b, p] == 0 of a cancellation whose 1 <= a fails
   for the candidate; each distinct premise proved once. Of the instances whose unknown a goal's term stands for
   (backwardInstance), only the first proved of each theorem is kept and none tried after it: the k + 1 of a
   cancellation, before the q whose premise the whole prover would take its time to fail on. *)
(* proofOf is a Function, not a definition with a pattern: a pattern variable would be replaced inside the prover passed
   in as well, Function[premise, ...], whose own variable then names a term and whose body never evaluates *)
provedInstances[instances_List, prove_] := Module[{proofs = <||>, proofOf, settled = {}},
	proofOf = Function[asked, If[ KeyExistsQ[proofs, asked],
		proofs[asked],
		With[{proof = prove[asked]}, proofs[asked] = proof; proof]
	]];
	Select[
		Map[
			Function[instance, If[ TrueQ[instance["Enumerated"]] && MemberQ[settled, instance["Lemma"]],
				Append[instance, "PremiseProofs" -> {Failure["Settled", <||>]}],
				With[
					{proved = Append[instance, "PremiseProofs" -> Catch[
						Map[Function[premise, With[{proof = proofOf[premise]}, If[FailureQ[proof], Throw[{proof}, provedInstances], proof]]], instance["Premises"]],
						provedInstances
					]]},
					If[ TrueQ[instance["Enumerated"]] && ! MemberQ[proved["PremiseProofs"], _Failure], settled = Append[settled, instance["Lemma"]]];
					proved
				]
			]],
			instances
		],
		Function[instance, ! MemberQ[instance["PremiseProofs"], _Failure]]
	]
]

(* The instances of the theorems with a premise about a lemma's head that a hypothesis matches, as
   "equalRemaindersOfDivisible" at a hypothesis Divisible[x - y, m], each variable bound by the match *)
(* The instances of a theorem whose premise is a product equal to 0, as "integerProductZero"'s x y == 0, at a hypothesis
   of the integers whose sides differ by a product: x y == x z is x (y - z) == 0, x^2 == 0 is x x == 0 and x^2 == y^2 is
   (x - y) (x + y) == 0, the factors Wolfram's FactorList finds. The premise follows from the hypothesis by
   "PolynomialReduce"; the case split on the conclusion then cancels a factor. *)
factoredHypothesisInstances[environment_, hypotheses_List] := With[{lemmas = Select[environmentLemmas[environment], productZeroLemmaQ]},
	If[ lemmas === {},
		{},
		Catenate[Map[
			Function[hypothesis, Replace[hypothesis, {
				application[application[application[constantReference[HoldComplete[Equal], _], constantReference[HoldComplete[Integers], _]], left_], right_] :>
					With[{factors = productFactors[Expand[algebraOf[left] - algebraOf[right]]]},
						If[ factors === None,
							{},
							Map[
								Function[lemma, Replace[First[lemma["Premises"]], {
									application[application[application[_, _], application[application[_, freeVariable[v1_]], freeVariable[v2_]]], _] :>
										instanceOf[lemma, <|v1 -> integerCoreOfAlgebra[First[factors]], v2 -> integerCoreOfAlgebra[Last[factors]]|>]
								}]],
								lemmas
							]
						]
					],
				_ -> {}
			}]],
			hypotheses
		]]
	]
]

(* a theorem of one premise a b == 0 of the integers, its two variables the factors *)
productZeroLemmaQ[lemma_Association] := MatchQ[lemma["Premises"], {
	application[application[application[constantReference[HoldComplete[Equal], _], constantReference[HoldComplete[Integers], _]],
		application[application[constantReference[HoldComplete["integerMultiplication"], _], freeVariable[v1_]], freeVariable[v2_]]],
		application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[0]]
	] /; v1 =!= v2 && Sort[{v1, v2}] === Sort[lemma["Variables"]]
}]

(* {a, b} with a b the polynomial, a its first factor that is no number, or None where it has fewer than two *)
productFactors[0] := None
productFactors[polynomial_] := With[{factors = FactorList[polynomial]},
	With[
		{
			constant = Times @@ Map[Function[factor, First[factor]^Last[factor]], Select[factors, Function[factor, NumericQ[First[factor]]]]],
			others = Catenate[Map[Function[factor, ConstantArray[First[factor], Last[factor]]], Select[factors, Function[factor, ! NumericQ[First[factor]]]]]]
		},
		If[Length[others] < 2, None, {First[others], constant Times @@ Rest[others]}]
	]
]

(* a polynomial of algebraOf as a term of the integers *)
integerCoreOfAlgebra[polynomial_] := Replace[polynomial, {
	k_Integer :> coreIntegerLiteral[k],
	coreAtom[term_] :> term,
	(* the parts as a list: the rest of Times[-1, z] would evaluate to z *)
	sum_Plus :> With[{parts = List @@ sum}, Fold[Function[{total, part}, coreIntegerAddition[total, integerCoreOfAlgebra[part]]], integerCoreOfAlgebra[First[parts]], Rest[parts]]],
	product_Times :> With[{parts = List @@ product}, Fold[Function[{total, part}, coreIntegerMultiplication[total, integerCoreOfAlgebra[part]]], integerCoreOfAlgebra[First[parts]], Rest[parts]]],
	Power[base_, k_Integer?Positive] :> Fold[Function[{total, unused}, coreIntegerMultiplication[total, integerCoreOfAlgebra[base]]], integerCoreOfAlgebra[base], Range[k - 1]]
}]

(* whether a proposition is an equation with an operation on a side, as x y == 0 of the integers' "integerProductZero",
   which finds the theorems it is a premise of though it has no subterm of a lemma's head; an equation of two variables,
   which every equation would match, never *)
operationEquationQ[application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_]] :=
	MatchQ[left, _application] || MatchQ[right, _application]
operationEquationQ[_] := False

hypothesisInstances[environment_, hypotheses_List] := DeleteCases[
	Catenate[Map[
		Function[lemma, Catenate[Map[
			Function[premise, If[ triggerSites[premise] === {} && ! integerOrderHeadQ[First[applicationSpine[premise]]] && ! operationEquationQ[premise],
				{},
				Map[Function[hypothesis, instanceOf[lemma, completeBinding[coreMatch[premise, hypothesis, lemma["Variables"], <||>], lemma["Variables"]]]], hypotheses]
			]],
			lemma["Premises"]
		]]],
		environmentLemmas[environment]
	]],
	None
]

(* whether the term has a constant of the integers' library, "integerOfNatural" and the rest *)
integerTermQ[term_] := ! FreeQ[term, constantReference[HoldComplete[name_String /; StringStartsQ[name, "integer"]], _]]

completeBinding[None, _] := None
completeBinding[binding_Association, variables_List] := If[SubsetQ[Keys[binding], variables], binding, None]

(* A premise proved by enhancedProveCore, its induction and saturation among the rest, with nothing nested further:
   <|"Term" -> its term, "Forward" -> {}|>, the term applied to the locals, or a Failure. Only the provers' last
   strategy nests ($saturationNesting), after induction and the rest have had their time. *)
$saturationDepth = 0

$saturationNesting = False

nestedPremiseProof[environment_, context_, ids_, premises_, premise_, universeParameters_] := With[
	{statement = makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], premise, Reverse[premises]]]},
	Block[{$saturationDepth = 1},
		Replace[enhancedProveCore[environment, statement, universeParameters, budgetScaled[5]], {
			proof_TypeTheoryProof :> <|"Term" -> completedProofTerm[proof], "Forward" -> {}|>,
			failure_ :> failure
		}]
	]
]

(* the conclusions of the instances that share a subterm of a lemma's head with the term, by their positions, and those
   that are the term itself, as 0 <= y - x of the integers, whose order has no such subterm *)
relevantConclusions[instances_List, term_] := With[{sites = triggerSites[term]},
	Association[Select[
		MapIndexed[Function[{instance, position}, First[position] -> instance["Conclusion"]], instances],
		Function[rule, Last[rule] === term || Intersection[triggerSites[Last[rule]], sites] =!= {}]
	]]
]

(* the applications of heads that find lemmas among the subterms *)
(* the applications of heads that find lemmas among the subterms, none under a binder that uses its variable: an instance
   there, as Pascal's rule at the Binomial[n + 1, k + 1] of a hypothesis ForAll[k, ...], would hold a loose bound
   variable, and the kernel refuses the proof built with it *)
triggerSites[term_] := DeleteDuplicates[Cases[term, site_application /; triggerHeadQ[First[applicationSpine[site]]] && looseBoundRange[site] == 0, {0, Infinity}]]

(* A proof of ForAll[{x...}, Implies[h..., c..., premise]], the c the conclusions of the forward instances given by
   their positions, by the first of the tactics that proves it, each tried only when those before it fail:
   <|"Term" -> its term, "Forward" -> the positions|>, the term applied to the locals and those instances' proofs
   later, or a Failure *)
(* a closed premise, as PrimeQ[7] of a theorem used at 7, also by computation, "Decide" *)
premiseProof[environment_, context_, ids_, premises_, forward_Association, premise_, universeParameters_, tactics_List] := With[
	{
		statement = makeDependentFunctionType[context, ids, Fold[Function[{rest, hypothesis}, coreImplication[hypothesis, rest]], premise, Reverse[Join[premises, Values[forward]]]]],
		closedTactics = If[FreeQ[premise, _freeVariable] && ! MemberQ[tactics, "Decide"], Append[tactics, "Decide"], tactics]
	},
	Replace[closedStatementProof[environment, statement, universeParameters, closedTactics], term : Except[_Failure] :> <|"Term" -> term, "Forward" -> Keys[forward]|>]
]

(* The proof term of a closed statement by the first of the tactics that proves it, or a Failure, remembered by the
   statement with its binders' names left out: the same premise comes back at each instance, round and step of a
   saturation, and its proofs took most of one once the rewriting was cheap (2026-12-01); the last 4000 are kept *)
$closedStatementProofs = <||>

closedStatementProof[environment_, statement_, universeParameters_, tactics_List] := With[{key = {environment, universeParameters, tactics, namelessBinders[statement]}},
	Lookup[$closedStatementProofs, Key[key], With[
		{result = With[{introduced = introduceAll[newProofState[environment, statement, universeParameters]]},
			Replace[
				firstClosedState[Map[Function[tactic, Function[Quiet[catchKernelFailure[TypeTheoryTactic[tactic][introduced]]]]], tactics]],
				state_TypeTheoryProof :> With[{verified = verifyProofInKernel[environment, statement, universeParameters, state]},
					If[FailureQ[verified], verified, completedProofTerm[verified]]
				]
			]
		]},
		$closedStatementProofs = Append[If[Length[$closedStatementProofs] > 4000, <||>, $closedStatementProofs], key -> result];
		result
	]]
]
