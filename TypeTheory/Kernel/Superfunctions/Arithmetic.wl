(* ::Package:: *)

(*
The prover's specialized arithmetic tactics: the subtraction of natural numbers, the cancellation of a nonzero
factor, linear arithmetic over the integers, conjunctions among the hypotheses, and witnesses of existential goals
built from equations.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[extractIntegerOrderGoal]
PackageScoped[proveEquationalWithConjunctionsInState]
PackageScoped[proveIntegerLinearInState]
PackageScoped[proveMultiplicationCancellationInState]
PackageScoped[proveNaturalSubtractionInState]
PackageScoped[tryAlgebraicWitnessProof]
PackageScoped[trySpecializedSingleGoal]
PackageScoped[unpackConjunctionHypotheses]
PackageScoped[unpackOneIntegerIneq]


(* ::Section:: *)
(*Usage Messages*)


extractIntegerOrderGoal::usage = "extractIntegerOrderGoal[environment, context, type] gives {a, b, strict} where type is an inequality of integers equivalent to a <= b, \"Contradiction\" where it is False, None otherwise."
proveEquationalWithConjunctionsInState::usage = "proveEquationalWithConjunctionsInState[proof] splits the conjunctions among the hypotheses, then tries Automatic, FindEquationalProof and LinearArithmetic, or gives a Failure."
proveIntegerLinearInState::usage = "proveIntegerLinearInState[proof] proves an order goal of integers by linear arithmetic over the integer inequalities among the hypotheses, or gives a Failure."
proveMultiplicationCancellationInState::usage = "proveMultiplicationCancellationInState[proof] proves a == b of natural numbers from a c == b c and c != 0 or 1 <= c among the hypotheses, or gives a Failure."
proveNaturalSubtractionInState::usage = "proveNaturalSubtractionInState[proof] eliminates a natural number subtraction a - b of the goal given b <= a among the hypotheses, or gives a Failure."
tryAlgebraicWitnessProof::usage = "tryAlgebraicWitnessProof[proof] proves an existential goal by a witness built from the equations among the hypotheses, as x = f[y] where f[f[x]] == x, or gives a Failure."
trySpecializedSingleGoal::usage = "trySpecializedSingleGoal[proof] introduces the binders of the first goal of proof and tries the specialized arithmetic tactics on it, or gives a Failure."
unpackConjunctionHypotheses::usage = "unpackConjunctionHypotheses[proof] splits each hypothesis And[a, b] of the first goal of proof into two."
unpackOneIntegerIneq::usage = "unpackOneIntegerIneq[proof, hypothesisId, slacks] replaces the integer inequality a <= b of the hypothesis by b == a + k for a new natural number k, and gives {proof, slacks} with {k, equation, a, b} added to slacks."


(* ::Section:: *)
(*Function Definitions*)


(* Strategy 3: Introduce all variables/hypotheses and run specialized single-goal tactics *)
trySpecializedSingleGoal[state_TypeTheoryProof] := Module[{introduced},
	introduced = introduceAll[state];
	If[ FailureQ[introduced] || goalsClosedQ[introduced],
		introduced,
		closeAllGoalsWith[introduced, closeGoalBasic]
	]
]

(* Helper: unpack conjunction hypotheses And[A, B] in context into separate hypotheses *)
unpackConjunctionHypotheses[proof_TypeTheoryProof] := Module[{data, goal, current, env, andEntry, id, lhs, rhs, name1, name2, p1, p2, p3},
	data = First[proof];
	If[ data["Goals"] === {},
		proof,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		(* the first conjunction not split yet: one whose sides are both hypotheses already is passed over, so that a
		   conjunction inside another, as b of a && (b && c), is split too *)
		andEntry = With[{existing = Lookup[Values[current["Context"]], "Type"]},
			SelectFirst[
				Keys[current["Context"]],
				Function[k, Replace[weakHeadNormalForm[env, current["Context"], current["Context"][k]["Type"]], {
					application[application[constantReference[HoldComplete[And], _], left_], right_] :> ! (MemberQ[existing, left] && MemberQ[existing, right]),
					_ -> False
				}]],
				None
			]
		];
		If[ andEntry === None || ! constantDeclaredQ[env, HoldComplete["andEliminationLeft"]],
			proof,

			With[{andType = weakHeadNormalForm[env, current["Context"], current["Context"][andEntry]["Type"]]},
				{leftType = Last[First[andType]], rightType = Last[andType]},
				(* Avoid infinite unpacking if both conjuncts already exist in context *)
				With[{existingTypes = Lookup[Values[current["Context"]], "Type"]},
					If[ MemberQ[existingTypes, leftType] && MemberQ[existingTypes, rightType],
						proof,

						With[{id1 = freshFreeVariable[], id2 = freshFreeVariable[], newGoal = freshMetavariableId[], hTerm = freeVariable[andEntry]},
							{
								pLeft = makeApplication[coreConstant[HoldComplete["andEliminationLeft"]], {leftType, rightType, hTerm}],
								pRight = makeApplication[coreConstant[HoldComplete["andEliminationRight"]], {leftType, rightType, hTerm}]
							},
							{
								ctx1 = extendContext[current["Context"], id1, makeHeldName["hLeft", id1], leftType, "Explicit"]
							},
							{
								ctx2 = extendContext[ctx1, id2, makeHeldName["hRight", id2], rightType, "Explicit"]
							},
							{
								solved = solveGoal[
									data,
									goal,
									makeApplication[pendingAbstraction[ctx2, {id1, id2}, metavariable[newGoal]], {pLeft, pRight}],
									{newGoal -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
								]
							},
							unpackConjunctionHypotheses[proofState[solved]]
						]
					]
				]
			]
		]
	]
]

(* Specialized tactic A: Unpack conjunction hypotheses, then run Automatic / FindEquationalProof / LinearArithmetic *)
proveEquationalWithConjunctionsInState[proof_TypeTheoryProof] := Module[{unpacked, attempt},
	unpacked = Quiet @ catchKernelFailure[unpackConjunctionHypotheses[proof]];
	If[ FailureQ[unpacked] || unpacked === proof,
		Failure["NoConjunctions", <||>],

		attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][unpacked]];
		If[ ! FailureQ[attempt] && goalsClosedQ[attempt],
			attempt,
			Failure["NotClosedAfterUnpack", <||>]
		]
	]
]

(* Specialized tactic B: Natural number Subtract[a, b] elimination using b <= a *)
proveNaturalSubtractionInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, subTerms, subTerm, aTerm, bTerm, leHypId, kId, eqId, newGoalId, leType, existsType, eqType, witnessProof, subProof},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	If[ ! AllTrue[HoldComplete /@ {Subtract, LessEqual, Exists, "additionSubtractionCancellation", "additionCommutativity", "existsIntroduction"}, Function[c, constantDeclaredQ[env, c]]],
		Failure["Unavailable", <||>],

		subTerms = Cases[current["Type"], application[application[constantReference[HoldComplete[Subtract], _], a_], b_] :> {a, b}, {0, Infinity}];
		If[ subTerms === {},
			Failure["NoSubtraction", <||>],

			{aTerm, bTerm} = First[subTerms];
			leType = coreNaturalLessEqual[bTerm, aTerm];
			leHypId = SelectFirst[Keys[current["Context"]], Function[id, withKernelCaches[definitionallyEqualQ[env, current["Context"], current["Context"][id]["Type"], leType]]], None];
			If[ leHypId === None,
				Failure["NoOrderHypothesis", <||>],

				(* Build proof of Exists[{Typed[k, NonNegativeIntegers]}, a == k + b] from h : b <= a by LessEqual recursor *)
				witnessProof = buildLessEqualAdditionWitness[env, current["Context"], bTerm, aTerm, freeVariable[leHypId]];
				If[ FailureQ[witnessProof],
					witnessProof,

					kId = freshFreeVariable[];
					eqId = freshFreeVariable[];
					newGoalId = freshMetavariableId[];
					With[
						{
							kName = makeHeldName["kSub", kId],
							eqName = makeHeldName["hSubEq", eqId]
						},
						{
							eqBody = coreEquality[coreNaturals[], aTerm, coreNaturalPlus[freeVariable[kId], bTerm], {1}],
							ctx1 = extendContext[current["Context"], kId, kName, coreNaturals[], "Explicit"]
						},
						{
							ctx2 = extendContext[ctx1, eqId, eqName, eqBody, "Explicit"],
							existsPred = makeLambda[ctx1, {kId}, eqBody],
							motive = Construct[lambdaAbstraction, HoldComplete["w"], coreExists[coreNaturals[], kName, abstractFreeVariable[eqBody, kId]], liftBoundVariables[current["Type"], 1, 0], "Explicit"]
						},
						{
							minor = pendingAbstraction[ctx2, {kId, eqId}, metavariable[newGoalId]]
						},
						{
							elimTerm = makeApplication[
								coreConstant[recursorName[HoldComplete[Exists]], {1}],
								{coreNaturals[], existsPred, motive, minor, witnessProof}
							]
						},
						{
							stepState = proofState @ solveGoal[
								data,
								goal,
								elimTerm,
								{newGoalId -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
							]
						},
						(* Rewrite a -> k + b, then Subtract[k + b, b] -> k; stop as soon as Goals === {}. *)
						subProof = Quiet @ catchKernelFailure[
							With[{s1 = Replace[eqName, HoldComplete[sym_] :> TypeTheoryTactic["Rewrite", sym][stepState]]},
								If[ FailureQ[s1] || s1["Goals"] === {},
									s1,
									With[{s2 = TypeTheoryTactic["Rewrite", "additionSubtractionCancellation"][s1]},
										If[ FailureQ[s2] || s2["Goals"] === {},
											s2,
											TypeTheoryTactic[Automatic][s2]
										]
									]
								]
							]
						];
						If[ ! FailureQ[subProof] && goalsClosedQ[subProof],
							subProof,
							Failure["SubtractionEliminationFailed", <||>]
						]
					]
				]
			]
		]
	]
]

(* Prove Exists[{Typed[k, NonNegativeIntegers]}, a == k + b] from leProof : b <= a using InductiveRecursor[LessEqual] *)
buildLessEqualAdditionWitness[env_, context_, bTerm_, aTerm_, leProof_] := Module[
	{nId, kId, wId, hId, pId, motive, baseCase, stepCase, recTerm, existsType},
	nId = freshFreeVariable[];
	kId = freshFreeVariable[];
	wId = freshFreeVariable[];
	hId = freshFreeVariable[];
	pId = freshFreeVariable[];
	With[{eqFn = Function[{rhs, kVar}, coreEquality[coreNaturals[], rhs, coreNaturalPlus[kVar, bTerm], {1}]]},
		existsType = Function[rhs,
			With[{tmpId = freshFreeVariable[]},
				With[{tmpCtx = extendContext[context, tmpId, HoldComplete["k"], coreNaturals[], "Explicit"]},
					coreExists[coreNaturals[], HoldComplete["k"], abstractFreeVariable[eqFn[rhs, freeVariable[tmpId]], tmpId], {1}]
				]
			]
		];
		(* Base case: Exists[k, b == k + b], witness 0, proof 0 + b == b by equalitySymmetry[additionZeroLeft[b]] *)
		If[ ! constantDeclaredQ[env, HoldComplete["additionZeroLeft"]] || ! constantDeclaredQ[env, HoldComplete["additionSuccessorLeft"]],
			Failure["MissingPreludeLemmas", <||>],

			With[
				{
					ctxN = extendContext[context, nId, HoldComplete["n"], coreNaturals[], "Explicit"],
					ctxK = extendContext[context, kId, HoldComplete["k"], coreNaturals[], "Explicit"]
				},
				{
					motiveBody = existsType[freeVariable[nId]],
					basePred = makeLambda[ctxK, {kId}, eqFn[bTerm, freeVariable[kId]]],
					baseEqProof = makeApplication[
						coreConstant[HoldComplete["equalitySymmetry"], {1}],
						{coreNaturals[], coreNaturalPlus[naturalLiteral[0], bTerm], bTerm, makeApplication[coreConstant[HoldComplete["additionZeroLeft"]], {bTerm}]}
					]
				},
				{
					baseCase = makeApplication[
						coreConstant[HoldComplete["existsIntroduction"], {1}],
						{coreNaturals[], basePred, naturalLiteral[0], baseEqProof}
					],
					ctxM = extendContext[context, nId, HoldComplete["m"], coreNaturals[], "Explicit"]
				},
				{
					ctxML = extendContext[ctxM, hId, HoldComplete["hle"], coreNaturalLessEqual[bTerm, freeVariable[nId]], "Explicit"]
				},
				{
					ctxMIH = extendContext[ctxML, pId, HoldComplete["ih"], existsType[freeVariable[nId]], "Explicit"]
				},
				{
					ctxStepK = extendContext[ctxMIH, wId, HoldComplete["w"], coreNaturals[], "Explicit"]
				},
				{
					succN = Construct[application, coreConstant[HoldComplete["successor"]], freeVariable[nId]],
					succW = Construct[application, coreConstant[HoldComplete["successor"]], freeVariable[wId]]
				},
				{
					ctxStepEq = extendContext[ctxStepK, kId, HoldComplete["heq"], eqFn[freeVariable[nId], freeVariable[wId]], "Explicit"],
					succPred = makeLambda[ctxStepK, {wId}, eqFn[succN, freeVariable[wId]]],
					innerPred = makeLambda[ctxStepK, {wId}, eqFn[freeVariable[nId], freeVariable[wId]]]
				},
				{
					(* m + 1 == (w + b) + 1 == (w + 1) + b *)
					congStep = makeApplication[
						coreConstant[HoldComplete["equalityCongruence"], {1, 1}],
						{coreNaturals[], coreNaturals[], freeVariable[nId], coreNaturalPlus[freeVariable[wId], bTerm], coreConstant[HoldComplete["successor"]], freeVariable[kId]}
					],
					succLeftSym = makeApplication[
						coreConstant[HoldComplete["equalitySymmetry"], {1}],
						{
							coreNaturals[],
							coreNaturalPlus[succW, bTerm],
							Construct[application, coreConstant[HoldComplete["successor"]], coreNaturalPlus[freeVariable[wId], bTerm]],
							makeApplication[coreConstant[HoldComplete["additionSuccessorLeft"]], {freeVariable[wId], bTerm}]
						}
					]
				},
				{
					stepEqProof = makeApplication[
						coreConstant[HoldComplete["equalityTransitivity"], {1}],
						{
							coreNaturals[],
							succN,
							Construct[application, coreConstant[HoldComplete["successor"]], coreNaturalPlus[freeVariable[wId], bTerm]],
							coreNaturalPlus[succW, bTerm],
							congStep,
							succLeftSym
						}
					]
				},
				{
					stepWitness = makeApplication[
						coreConstant[HoldComplete["existsIntroduction"], {1}],
						{coreNaturals[], succPred, succW, stepEqProof}
					],
					existsMotive = Construct[lambdaAbstraction, HoldComplete["ex"], existsType[freeVariable[nId]], liftBoundVariables[existsType[succN], 1, 0], "Explicit"]
				},
				{
					stepBody = makeApplication[
						coreConstant[recursorName[HoldComplete[Exists]], {1}],
						{coreNaturals[], innerPred, existsMotive, makeLambda[ctxStepEq, {wId, kId}, stepWitness], freeVariable[pId]}
					]
				},
				{
					motiveFinal = makeLambda[ctxML, {nId, hId}, existsType[freeVariable[nId]]],
					stepFinal = makeLambda[ctxMIH, {nId, hId, pId}, stepBody]
				},
				recTerm = makeApplication[
					coreConstant[recursorName[HoldComplete[LessEqual]], {}],
					{bTerm, motiveFinal, baseCase, stepFinal, aTerm, leProof}
				];
				recTerm
			]
		]
	]
]

(* Specialized tactic C: Multiplication cancellation over NonNegativeIntegers (c != 0 or 1 <= c and a * c == b * c |- a == b) *)
(* the conjunctions among the hypotheses split first, as a b == a c && Not[a == 0] *)
proveMultiplicationCancellationInState[proof_TypeTheoryProof] /; ! TrueQ[$conjunctionsUnpacked] := With[
	{unpacked = Quiet[catchKernelFailure[unpackConjunctionHypotheses[proof]]]},
	Block[{$conjunctionsUnpacked = True}, proveMultiplicationCancellationInState[If[MatchQ[unpacked, _TypeTheoryProof], unpacked, proof]]]
]
proveMultiplicationCancellationInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, eqType, aTerm, bTerm, mulHyp, cVarId, cName, splitState, closed},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	If[ ! constantDeclaredQ[env, HoldComplete["multiplicationCancellation"]],
		Failure["Unavailable", <||>],

		eqType = weakHeadNormalForm[env, current["Context"], current["Type"]];
		If[ ! MatchQ[eqType, application[application[application[constantReference[HoldComplete[Equal], _], type_], _], _] /; naturalNumberTypeQ[env, current["Context"], type]],
			Failure["NotNaturalEquation", <||>],

			{aTerm, bTerm} = {Last[First[eqType]], Last[eqType]};
			(* Find an equation hypothesis of the form a * c == b * c or c * a == c * b *)
			mulHyp = SelectFirst[
				Keys[current["Context"]],
				Function[id, MatchQ[
					weakHeadNormalForm[env, current["Context"], current["Context"][id]["Type"]],
					application[application[application[constantReference[HoldComplete[Equal], _], type_],
						application[application[constantReference[HoldComplete[Times], _], _], _]],
						application[application[constantReference[HoldComplete[Times], _], _], _]] /; naturalNumberTypeQ[env, current["Context"], type]
				]],
				None
			];
			If[ mulHyp === None,
				Failure["NoProductEquation", <||>],

				With[{hType = weakHeadNormalForm[env, current["Context"], current["Context"][mulHyp]["Type"]]},
					{lhs = Last[First[hType]], rhs = Last[hType]},
					{l1 = Last[First[lhs]], l2 = Last[lhs], r1 = Last[First[rhs]], r2 = Last[rhs]},
					cVarId = Which[
						l2 === r2 && MatchQ[l2, freeVariable[_]], First[l2],
						l1 === r1 && MatchQ[l1, freeVariable[_]], First[l1],
						True, None
					];
					If[ cVarId === None || ! KeyExistsQ[current["Context"], cVarId],
						Failure["NoCommonFactorVariable", <||>],

						cName = current["Context"][cVarId]["Name"];
						splitState = Quiet @ catchKernelFailure[Replace[cName, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][proof]]];
						If[ FailureQ[splitState],
							splitState,

							closed = closeAllGoalsWith[splitState, Function[cur,
								With[{auto = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][cur]]},
									If[ ! FailureQ[auto],
										auto,
										With[{intro = introduceAll[cur]},
											With[{contra = Quiet @ catchKernelFailure[closeContradictoryDisequalityInState[intro]]},
												If[ ! FailureQ[contra],
													contra,
													applyMultiplicationCancellationStep[intro]
												]
											]
										]
									]
								]
							]];
							If[! FailureQ[closed] && goalsClosedQ[closed], closed, Failure["CancellationFailed", <||>]]
						]
					]
				]
			]
		]
	]
]

$conjunctionsUnpacked = False

applyMultiplicationCancellationStep[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, eqType, aTerm, bTerm, mulHypId, kTerm, prodEq, commProof},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	eqType = weakHeadNormalForm[env, current["Context"], current["Type"]];
	If[ ! MatchQ[eqType, application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]],
		Failure["NotEquation", <||>],

		{aTerm, bTerm} = {Last[First[eqType]], Last[eqType]};
		mulHypId = SelectFirst[
			Keys[current["Context"]],
			Function[id, MatchQ[
				weakHeadNormalForm[env, current["Context"], current["Context"][id]["Type"]],
				application[application[application[constantReference[HoldComplete[Equal], _], _],
					application[application[constantReference[HoldComplete[Times], _], _], _]],
					application[application[constantReference[HoldComplete[Times], _], _], _]]
			]],
			None
		];
		If[ mulHypId === None,
			Failure["NoMulHyp", <||>],

			With[{hType = weakHeadNormalForm[env, current["Context"], current["Context"][mulHypId]["Type"]]},
				{lhs = Last[First[hType]], rhs = Last[hType]},
				{l1 = Last[First[lhs]], l2 = Last[lhs], r1 = Last[First[rhs]], r2 = Last[rhs]},
				kTerm = Replace[{l1, l2, r1, r2}, {
					{a_, application[constantReference[HoldComplete["successor"], _], k_], b_, application[constantReference[HoldComplete["successor"], _], k_]} :> k,
					{application[constantReference[HoldComplete["successor"], _], k_], a_, application[constantReference[HoldComplete["successor"], _], k_], b_} :> k,
					_ :> None
				}];
				If[ kTerm === None,
					Failure["NotSuccessorFactor", <||>],

					(* Build proof of (k + 1) * a == (k + 1) * b via PolynomialReduce / Ring from mulHypId *)
					prodEq = coreEquality[
						coreNaturals[],
						coreNaturalTimes[Construct[application, coreConstant[HoldComplete["successor"]], kTerm], aTerm],
						coreNaturalTimes[Construct[application, coreConstant[HoldComplete["successor"]], kTerm], bTerm],
						{1}
					];
					With[{eqGoalId = freshMetavariableId[]},
						{
							stepState = proofState @ solveGoal[
								data,
								goal,
								makeApplication[coreConstant[HoldComplete["multiplicationCancellation"]], {kTerm, aTerm, bTerm, metavariable[eqGoalId]}],
								{eqGoalId -> <|"Context" -> current["Context"], "Type" -> prodEq, "Case" -> None|>}
							]
						},
						Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][stepState]]
					]
				]
			]
		]
	]
]

(* Specialized tactic D: Kernel-checked linear arithmetic over Integers (in TypeTheoryEnvironment["Integers"]) *)
proveIntegerLinearInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, goalType, goalSides, isStrict, ineqHyps},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	If[ ! constantDeclaredQ[env, HoldComplete["integerLessEqual"]] || ! constantDeclaredQ[env, HoldComplete["integerAddition"]],
		Failure["IntegersUnavailable", <||>],

		goalType = current["Type"];
		goalSides = extractIntegerOrderGoal[env, current["Context"], goalType];
		If[ goalSides === None,
			Failure["NotIntegerInequality", <||>],

			(* Unpack every integerLessEqual / integerLess hypothesis via Exists elimination, then prove goal *)
			unpackIntegerInequalitiesAndSolve[proof, goalSides]
		]
	]
]

extractIntegerOrderGoal[env_, context_, type_] := Replace[type, {
	application[application[constantReference[HoldComplete["integerLessEqual"], _], a_], b_] :> {a, b, False},
	application[application[constantReference[HoldComplete["integerLess"], _], a_], b_] :> {coreIntegerAddition[a, coreIntegerLiteral[1]], b, True},
	application[application[constantReference[HoldComplete["integerGreaterEqual"], _], a_], b_] :> {b, a, False},
	application[application[constantReference[HoldComplete["integerGreater"], _], a_], b_] :> {coreIntegerAddition[b, coreIntegerLiteral[1]], a, True},
	constantReference[HoldComplete[False], _] :> "Contradiction",
	_ :> None
}]

unpackIntegerInequalitiesAndSolve[proof_TypeTheoryProof, goalInfo_] := Module[
	{data, goal, current, env, intIneqIds, unpackedState, slackIds},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	intIneqIds = Select[Keys[current["Context"]], Function[id,
		MatchQ[extractIntegerOrderGoal[env, current["Context"], current["Context"][id]["Type"]], {_, _, _}]
	]];
	(* Unpack each integer inequality hypothesis into (k_i : NonNegativeIntegers, eq_i : b == a + k_i) *)
	{unpackedState, slackIds} = Fold[
		Function[{acc, id},
			With[{st = First[acc], slacks = Last[acc]},
				If[ FailureQ[st],
					acc,
					unpackOneIntegerIneq[st, id, slacks]
				]
			]
		],
		{proof, {}},
		intIneqIds
	];
	If[ FailureQ[unpackedState],
		unpackedState,
		solveUnpackedIntegerLinearGoal[unpackedState, slackIds, goalInfo]
	]
]

unpackOneIntegerIneq[proof_TypeTheoryProof, hypId_Integer, slacks_List] := Module[
	{data, goal, current, env, sides, aTerm, bTerm, kId, eqId, newGoalId, eqBody, ctx1, ctx2, existsPred, existsType, motive, minor, elimTerm},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	sides = extractIntegerOrderGoal[env, current["Context"], current["Context"][hypId]["Type"]];
	If[ ! MatchQ[sides, {_, _, _}],
		{proof, slacks},

		{aTerm, bTerm} = Take[sides, 2];
		kId = freshFreeVariable[];
		eqId = freshFreeVariable[];
		newGoalId = freshMetavariableId[];
		ctx1 = extendContext[current["Context"], kId, makeHeldName["kInt", kId], coreNaturals[], "Explicit"];
		eqBody = coreEquality[coreIntegers[], bTerm, coreIntegerAddition[aTerm, coreIntegerOfNatural[freeVariable[kId]]], {1}];
		ctx2 = extendContext[ctx1, eqId, makeHeldName["hIntEq", eqId], eqBody, "Explicit"];
		existsPred = makeLambda[ctx1, {kId}, eqBody];
		existsType = makeApplication[coreConstant[HoldComplete[Exists], {1}], {coreNaturals[], existsPred}];
		motive = Construct[lambdaAbstraction, HoldComplete["w"], existsType, liftBoundVariables[current["Type"], 1, 0], "Explicit"];
		minor = pendingAbstraction[ctx2, {kId, eqId}, metavariable[newGoalId]];
		elimTerm = makeApplication[
			coreConstant[recursorName[HoldComplete[Exists]], {1}],
			{coreNaturals[], existsPred, motive, minor, freeVariable[hypId]}
		];
		{
			proofState @ solveGoal[
				data,
				goal,
				elimTerm,
				{newGoalId -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
			],
			Append[slacks, {kId, eqId, aTerm, bTerm}]
		}
	]
]

(* False from the integer inequalities: 1 <= 0 follows from them linearly, as -x < 0 and x < 0 give 0 == 2 + k1 + k2,
   and Not[1 <= 0] is the decision of the closed order computed, by "decideSoundness" *)
solveUnpackedIntegerLinearGoal[proof_TypeTheoryProof, slacks_List, "Contradiction"] := With[
	{data = First[proof], order = coreIntegerLessEqual[coreIntegerLiteral[1], coreIntegerLiteral[0]], orderId = freshMetavariableId[]},
	With[{goal = First[data["Goals"]], refutation = decidedRefutation[data["Environment"], order]},
		If[ refutation === None,
			Failure["IntegerContradictionUndecided", <||>],
			solveUnpackedIntegerLinearGoal[
				proofState @ solveGoal[data, goal, makeApplication[refutation, {metavariable[orderId]}], {
					orderId -> <|"Context" -> currentGoal[data, goal]["Context"], "Type" -> order, "Case" -> None|>
				}],
				slacks,
				{coreIntegerLiteral[1], coreIntegerLiteral[0], False}
			]
		]
	]
]

(* the proof of Not[statement] for a closed statement whose decision computes to false, by "decideSoundness" of the
   decision of the negation that elaboration finds, or None *)
decidedRefutation[environment_, statement_] := With[{negation = coreNegation[environment, statement]},
	With[{decision = Quiet[catchKernelFailure[findInstance[environment, <||>, makeApplication[coreConstant[HoldComplete[Decidable]], {negation}]]]]},
		If[ decision === None || FailureQ[decision] || ! constantDeclaredQ[environment, HoldComplete["decideSoundness"]],
			None,
			makeApplication[coreConstant[HoldComplete["decideSoundness"]], {
				negation,
				decision,
				makeApplication[coreConstant[HoldComplete["equalityReflexivity"], {1}], {coreConstant[HoldComplete[Booleans]], coreConstant[HoldComplete["true"]]}]
			}]
		]
	]
]
solveUnpackedIntegerLinearGoal[proof_TypeTheoryProof, slacks_List, {goalA_, goalB_, _}] := Module[
	{data, goal, current, env, allEqHyps, goalDiffPoly, hypDiffPolys, atoms, wlVars, atomRules, goalWl, hypWls, multVars, cConst, expr, coeffs, sol, multVals, constVal, witnessNatTerm, eqGoalId, eqBody, existsPred, stepState, closed},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];

	(* Collect integer equation hypotheses (both original and unpacked) *)
	allEqHyps = KeyValueMap[
		Function[{id, entry}, Replace[weakHeadNormalForm[env, current["Context"], entry["Type"]], {
			application[application[application[constantReference[HoldComplete[Equal], _], type_], l_], r_] /; integerTypeQ[env, type] :> {id, l, r},
			_ :> Nothing
		}]],
		current["Context"]
	];
	(* Express goalB - goalA and each slack (b_i - a_i == k_i) as linear polynomials in atoms *)
	goalDiffPoly = integerLinearPoly[goalB] - integerLinearPoly[goalA];
	hypDiffPolys = Function[entry, integerLinearPoly[Last[entry]] - integerLinearPoly[First[Rest[entry]]]] /@ allEqHyps;
	(* Also track slack variables k_i *)
	atoms = DeleteDuplicates[Cases[{goalDiffPoly, hypDiffPolys, Function[s, integerAtom[coreIntegerOfNatural[freeVariable[First[s]]]]] /@ slacks}, integerAtom[atom_] :> atom, {0, Infinity}]];
	wlVars = Table[Subscript[\[FormalV], j], {j, Length[atoms]}];
	atomRules = Thread[(integerAtom /@ atoms) -> wlVars];
	goalWl = Expand[ReplaceAll[goalDiffPoly, atomRules]];
	hypWls = Expand[ReplaceAll[#, atomRules]] & /@ hypDiffPolys;

	(* Find nonnegative integer coefficients m_j for slack variables k_j, unrestricted integer coefficients for eq hypotheses, and constant c >= 0 such that
	   goalB - goalA == c + Sum[m_j * k_j] + Sum[r_i * (eqLhs_i - eqRhs_i)] identically in all atoms. *)
	With[
		{
			slackWlVars = Function[s, ReplaceAll[integerAtom[coreIntegerOfNatural[freeVariable[First[s]]]], atomRules]] /@ slacks,
			mVars = Table[Subscript[\[FormalM], j], {j, Length[slacks]}],
			rVars = Table[Subscript[\[FormalR], i], {i, Length[allEqHyps]}]
		},
		cConst = \[FormalC];
		expr = Expand[goalWl - cConst - Total[MapThread[Times, {mVars, slackWlVars}]] - Total[MapThread[Times, {rVars, hypWls}]]];
		coeffs = If[ wlVars === {},
			{expr == 0},
			Thread[Values[CoefficientRules[expr, wlVars]] == 0]
		];
		sol = TimeConstrained[
			Quiet @ FindInstance[
				And @@ Join[coeffs, {cConst >= 0}, Thread[mVars >= 0]],
				Join[{cConst}, mVars, rVars],
				Integers
			],
			3,
			{}
		];
		If[ ! MatchQ[sol, {_List, ___}],
			Failure["NoIntegerLinearCertificate", <||>],

			With[{inst = First[sol]},
				constVal = ReplaceAll[cConst, inst];
				multVals = ReplaceAll[mVars, inst];
				If[ ! IntegerQ[constVal] || constVal < 0 || ! AllTrue[multVals, IntegerQ[#] && # >= 0 &],
					Failure["InvalidIntegerLinearCertificate", <||>],

					witnessNatTerm = buildNaturalLinearCombination[constVal, MapThread[{#1, freeVariable[First[#2]]} &, {multVals, slacks}]];
					eqGoalId = freshMetavariableId[];
					With[{kTmp = freshFreeVariable[]},
						{ctxTmp = extendContext[current["Context"], kTmp, HoldComplete["k"], coreNaturals[], "Explicit"]},
						{
							existsPred = makeLambda[ctxTmp, {kTmp}, coreEquality[coreIntegers[], goalB, coreIntegerAddition[goalA, coreIntegerOfNatural[freeVariable[kTmp]]], {1}]],
							eqBody = coreEquality[coreIntegers[], goalB, coreIntegerAddition[goalA, coreIntegerOfNatural[witnessNatTerm]], {1}]
						},
						stepState = proofState @ solveGoal[
							data,
							goal,
							makeApplication[coreConstant[HoldComplete["existsIntroduction"], {1}], {coreNaturals[], existsPred, witnessNatTerm, metavariable[eqGoalId]}],
							{eqGoalId -> <|"Context" -> current["Context"], "Type" -> eqBody, "Case" -> None|>}
						];
						(* Prove goalB == goalA + integerOfNatural[witnessNatTerm] by rewriting integerOfNatural over +/* then PolynomialReduce / Ring *)
						closed = Quiet @ catchKernelFailure[closeIntegerWitnessEquation[stepState]];
						If[ ! FailureQ[closed] && goalsClosedQ[closed],
							closed,
							Failure["IntegerWitnessEquationFailed", <||>]
						]
					]
				]
			]
		]
	]
]

closeIntegerWitnessEquation[state_TypeTheoryProof] := Module[{rewritten, attempt},
	attempt = Quiet @ catchKernelFailure[TypeTheoryTactic["Ring"][state]];
	If[! FailureQ[attempt] && goalsClosedQ[attempt], attempt,
		attempt = Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][state]];
		If[! FailureQ[attempt] && goalsClosedQ[attempt], attempt,
			rewritten = Quiet @ catchKernelFailure[
				TypeTheoryTactic["RewriteRepeated", "integerOfNaturalAddition", "integerOfNaturalMultiplication"][state]
			];
			If[ FailureQ[rewritten],
				rewritten = state
			];
			If[ goalsClosedQ[rewritten],
				rewritten,
				attempt = Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][rewritten]];
				If[! FailureQ[attempt] && goalsClosedQ[attempt], attempt,
					Quiet @ catchKernelFailure[TypeTheoryTactic["Ring"][rewritten]]
				]
			]
		]
	]
]

buildNaturalLinearCombination[constVal_Integer, terms_List] := Module[{parts},
	parts = DeleteCases[
		Prepend[
			Function[pair, Replace[pair, {
				{0, _} :> Nothing,
				{1, var_} :> var,
				{c_Integer, var_} :> coreNaturalTimes[naturalLiteral[c], var]
			}]] /@ terms,
			If[constVal === 0, Nothing, naturalLiteral[constVal]]
		],
		Nothing
	];
	If[parts === {}, naturalLiteral[0], Fold[coreNaturalPlus, parts]]
]

integerLinearPoly[term_] := Replace[term, {
	application[application[constantReference[HoldComplete["integerAddition"], _], a_], b_] :> integerLinearPoly[a] + integerLinearPoly[b],
	application[application[constantReference[HoldComplete["integerSubtraction"], _], a_], b_] :> integerLinearPoly[a] - integerLinearPoly[b],
	application[application[constantReference[HoldComplete["integerMultiplication"], _], a_], b_] :> integerLinearPoly[a] * integerLinearPoly[b],
	application[constantReference[HoldComplete["integerNegation"], _], a_] :> -integerLinearPoly[a],
	application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[n_Integer]] :> n,
	application[constantReference[HoldComplete["integerOfNatural"], _], constantReference[HoldComplete["zero"], _]] :> 0,
	application[constantReference[HoldComplete["integerOfNatural"], _], application[constantReference[HoldComplete["successor"], _], a_]] :>
		integerLinearPoly[coreIntegerOfNatural[a]] + 1,
	other_ :> integerAtom[other]
}]

(* Strategy 4: Existential witness proof over algebraic/equational premises (e.g. f[f[x]] == x => Exists[x, f[x] == y]) *)
tryAlgebraicWitnessProof[state_TypeTheoryProof] := Module[
	{introduced, data, goal, current, env, target, type, pred, candidateTerms, tryTerm},
	introduced = introduceAll[state];
	data = First[introduced];
	If[ data["Goals"] === {},
		introduced,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		target = weakHeadNormalForm[env, current["Context"], current["Type"]];
		If[ ! MatchQ[target, application[application[constantReference[HoldComplete[Exists], _], _], _]] || ! constantDeclaredQ[env, HoldComplete["existsIntroduction"]],
			Failure["NotExistential", <||>],

			type = Last[First[target]];
			pred = Last[target];
			(* Candidate witnesses: context variables of type, and unary applications f[v] where f : type -> type *)
			candidateTerms = buildAlgebraicWitnessCandidates[env, current["Context"], type];
			tryTerm = SelectFirst[
				candidateTerms,
				Function[witness,
					With[{newGoal = freshMetavariableId[], instBody = betaNormalize[Construct[application, pred, witness]]},
						{
							step = proofState @ solveGoal[
								data,
								goal,
								makeApplication[coreConstant[HoldComplete["existsIntroduction"], Last[First[First[target]]]], {type, pred, witness, metavariable[newGoal]}],
								{newGoal -> <|"Context" -> current["Context"], "Type" -> instBody, "Case" -> None|>}
							]
						},
						With[{closed = Quiet @ catchKernelFailure[closeGoalBasic[step]]},
							! FailureQ[closed] && goalsClosedQ[closed]
						]
					]
				],
				None
			];
			If[ tryTerm === None,
				Failure["NoAlgebraicWitness", <||>],

				With[{newGoal = freshMetavariableId[], instBody = betaNormalize[Construct[application, pred, tryTerm]]},
					closeGoalBasic[
						proofState @ solveGoal[
							data,
							goal,
							makeApplication[coreConstant[HoldComplete["existsIntroduction"], Last[First[First[target]]]], {type, pred, tryTerm, metavariable[newGoal]}],
							{newGoal -> <|"Context" -> current["Context"], "Type" -> instBody, "Case" -> None|>}
						]
					]
				]
			]
		]
	]
]

buildAlgebraicWitnessCandidates[env_, context_, targetType_] := Module[{varsOfType, unaryFns, apps},
	varsOfType = Select[Keys[context], Function[id, withKernelCaches[definitionallyEqualQ[env, context, context[id]["Type"], targetType]]]];
	(* the unary functions on the type, none from a large environment (smallEnvironmentQ) *)
	unaryFns = Select[
		If[smallEnvironmentQ[env], environmentNames[env], {}],
		Function[name,
			With[{rec = constantRecord[env, name]},
				MatchQ[rec["Kind"], "Axiom" | "Definition"] &&
				MatchQ[rec["Type"], dependentFunctionType[_, dom_, cod_, _] /; looseBoundRange[cod] == 0 &&
					withKernelCaches[definitionallyEqualQ[env, context, dom, targetType]] &&
					withKernelCaches[definitionallyEqualQ[env, context, cod, targetType]]]
			]
		]
	];
	apps = Flatten @ Outer[
		Function[{fn, id}, Construct[application, coreConstant[fn], freeVariable[id]]],
		Take[unaryFns, Min[Length[unaryFns], 6]],
		varsOfType
	];
	Join[freeVariable /@ varsOfType, apps]
]
