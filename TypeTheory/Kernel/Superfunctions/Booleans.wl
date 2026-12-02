(* ::Package:: *)

(*
The prover's propositional strategies: case splits on Boolean variables, the decision of a closed implication by
its parts, and classical reasoning where excluded middle is a hypothesis.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[decideByParts]
PackageScoped[excludedMiddleTypeQ]
PackageScoped[proveFromExcludedMiddleInState]
PackageScoped[tryBooleanProof]
PackageScoped[tryNegatedBooleanUniversalProof]


(* ::Section:: *)
(*Usage Messages*)


decideByParts::usage = "decideByParts[proof] closes the first goal of proof by computation where it has no decision as a whole: its premises introduced, a closed one that \"Decide\" refutes, or else the conclusion decided; or gives a Failure."
excludedMiddleTypeQ::usage ="excludedMiddleTypeQ[environment, context, type] gives True if type is the law of excluded middle, ForAll p, p || Not[p]."
proveFromExcludedMiddleInState::usage = "proveFromExcludedMiddleInState[proof] proves a classical propositional goal where excluded middle is a hypothesis, splitting on each atom, or gives a Failure."
tryBooleanProof::usage = "tryBooleanProof[proof] splits each goal of proof on its Boolean variables, depth first, and closes the cases by Reflexivity, Decide or Automatic, or gives a Failure."
tryNegatedBooleanUniversalProof::usage = "tryNegatedBooleanUniversalProof[environment, coreStatement, universeParameters] proves a negated universal statement over Booleans by a counterexample among their values, or gives a Failure."


(* ::Section:: *)
(*Function Definitions*)


(* Refute a negated Boolean universal Not[ForAll[{b1 : Booleans, ...}, body]] directly inside enhancedProveCore *)
tryNegatedBooleanUniversalProof[environment_, coreStmt_, uParams_List] := Replace[weakHeadNormalForm[environment, <||>, coreStmt], {
	dependentFunctionType[_, universal_, constantReference[HoldComplete[False], _], _] :>
		tryBooleanCounterexample[environment, universal, coreStmt, uParams],
	_ :> Failure["NotNegatedUniversal", <||>]
}]

(* Strategy 2: Depth-first case-split of all Boolean variables in each goal, closing leaves with Reflexivity/Decide/Automatic *)
tryBooleanProof[state_TypeTheoryProof] := Module[{introduced, data, goal, current, boolIds},
	introduced = introduceAll[state];
	data = First[introduced];
	If[ data["Goals"] === {},
		introduced,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		boolIds = Select[Keys[current["Context"]], Function[id,
			weakHeadNormalForm[data["Environment"], current["Context"], current["Context"][id]["Type"]] === coreBooleans[]
		]];
		If[ boolIds === {} || Length[boolIds] > 3,
			Failure["NoBooleanVariables", <||>],
			splitAndCloseBooleansDF[introduced, 32]
		]
	]
]

splitAndCloseBooleansDF[proof_TypeTheoryProof, 0] := Failure["BooleanSplitLimit", <||>]
splitAndCloseBooleansDF[proof_TypeTheoryProof, fuel_Integer] := If[ goalsClosedQ[proof],
	proof,
	Module[{d = First[proof], g, ctx, boolId, next},
		g = First[d["Goals"]];
		ctx = currentGoal[d, g]["Context"];
		boolId = SelectFirst[Keys[ctx], Function[id, weakHeadNormalForm[d["Environment"], ctx, ctx[id]["Type"]] === coreBooleans[]], None];
		If[ boolId =!= None,
			With[{nm = ctx[boolId]["Name"]},
				next = Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][proof]]];
				If[FailureQ[next], next, splitAndCloseBooleansDF[next, fuel - 1]]
			],
			next = Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][proof]];
			If[ FailureQ[next],
				next = Quiet @ catchKernelFailure[TypeTheoryTactic["Decide"][proof]]
			];
			If[ FailureQ[next],
				next = Quiet @ catchKernelFailure[decideByParts[proof]]
			];
			If[ FailureQ[next],
				next = Quiet @ catchKernelFailure[closeGoalBasic[proof]]
			];
			If[FailureQ[next], next, splitAndCloseBooleansDF[next, fuel - 1]]
		]
	]
]

(* The first goal decided by its parts, where an implication has no Decidable instance: its premises introduced, a
   closed one that "Decide" refutes closes the goal by "falseElimination", as the not[true] == true of a Boolean case;
   else the conclusion decided. The latest premise is tried first: in a case of a bounded variable it is what the case
   decides, as Mod[30, 4] == 0 of Not[Mod[30, k^2] == 0] at 2, where the bounds before it hold. A proof state, or a
   Failure. *)
decideByParts[proof_TypeTheoryProof] := With[{introduced = introduceAll[proof]},
	With[{data = First[introduced]},
		If[ data["Goals"] === {},
			introduced,
			With[{current = currentGoal[data, First[data["Goals"]]]},
				Replace[
					FirstCase[
						Reverse[Normal[current["Context"]]],
						(id_ -> entry_) /; FreeQ[entry["Type"], _freeVariable] && TrueQ[Quiet[propositionQ[data["Environment"], current["Context"], entry["Type"]]]] :>
							With[{refutation = proveFromCore[data["Environment"], coreNegation[data["Environment"], entry["Type"]], data["UniverseParameters"], {TypeTheoryTactic["Decide"]}]},
								{id, refutation} /; ! FailureQ[refutation]
							],
						None
					],
					{
						{id_, refutation_} :> proofState @ solveGoal[data, First[data["Goals"]], makeApplication[coreConstant[HoldComplete["falseElimination"]], {
							current["Type"],
							makeApplication[completedProofTerm[refutation], {freeVariable[id]}]
						}], {}],
						None :> TypeTheoryTactic["Decide"][introduced]
					}
				]
			]
		]
	]
]

(* Specialized tactic E: Prove classical propositional goals in Constructive when excludedMiddle is a local hypothesis *)
proveFromExcludedMiddleInState[proof_TypeTheoryProof] := Module[
	{data, goal, current, env, emHypId, atoms, splitState},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	emHypId = SelectFirst[
		Keys[current["Context"]],
		Function[id, excludedMiddleTypeQ[env, current["Context"], current["Context"][id]["Type"]]],
		None
	];
	If[ emHypId === None,
		Failure["NoExcludedMiddleHypothesis", <||>],

		(* Collect propositional free variables occurring in goal or hypotheses *)
		atoms = Select[
			Keys[current["Context"]],
			Function[id, id =!= emHypId && weakHeadNormalForm[env, current["Context"], current["Context"][id]["Type"]] === universeSort[0]]
		];
		If[ atoms === {},
			Failure["NoPropAtoms", <||>],

			splitState = Fold[
				Function[{st, atomId},
					If[ FailureQ[st] || goalsClosedQ[st],
						st,
						splitAllOpenGoalsOnAtom[st, emHypId, freeVariable[atomId]]
					]
				],
				proof,
				Take[atoms, Min[Length[atoms], 3]]
			];
			closeAllGoalsWith[splitState, Function[cur, Quiet @ catchKernelFailure[TypeTheoryTactic["Intuitionistic"][cur]]]]
		]
	]
]

(* Split each currently open goal at most once on atomTerm (closing with Intuitionistic first when possible) *)
splitAllOpenGoalsOnAtom[proof_TypeTheoryProof, emHypId_Integer, atomTerm_] := Module[{cur = proof, nGoals, step},
	nGoals = Length[First[proof]["Goals"]];
	Do[
		If[ FailureQ[cur] || goalsClosedQ[cur],
			Break[]
		];
		With[{intu = Quiet @ catchKernelFailure[TypeTheoryTactic["Intuitionistic"][cur]]},
			If[ ! FailureQ[intu],
				cur = intu,
				With[{d = First[cur]},
					{g = First[d["Goals"]]},
					{ctx = currentGoal[d, g]["Context"]},
					{existing = Lookup[Values[ctx], "Type"]},
					If[ MemberQ[existing, atomTerm] || MemberQ[existing, coreNegation[d["Environment"], atomTerm]],
						(* Already split on this atom in this goal; stop looping *)
						Break[],
						cur = splitByExcludedMiddleHypothesis[cur, emHypId, atomTerm]
					]
				]
			]
		],
		{step, nGoals}
	];
	cur
]

excludedMiddleTypeQ[env_, context_, type_] := MatchQ[
	weakHeadNormalForm[env, context, type],
	dependentFunctionType[_, universeSort[0],
		application[application[constantReference[HoldComplete[Or], _], boundVariable[0]],
			application[constantReference[HoldComplete[Not], _], boundVariable[0]] |
			dependentFunctionType[_, boundVariable[0], constantReference[HoldComplete[False], _], _]
		], _]
]

splitByExcludedMiddleHypothesis[proof_TypeTheoryProof, emHypId_Integer, atomTerm_] := Module[
	{data, goal, current, env, emApplied, orType, leftType, rightType, idL, idR, goalL, goalR, ctxL, ctxR, motive, elimTerm},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	emApplied = Construct[application, freeVariable[emHypId], atomTerm];
	orType = weakHeadNormalForm[env, current["Context"], inferType[env, current["Context"], emApplied]];
	If[ ! MatchQ[orType, application[application[constantReference[HoldComplete[Or], _], _], _]],
		Failure["NotOr", <||>],

		leftType = Last[First[orType]];
		rightType = Last[orType];
		idL = freshFreeVariable[];
		idR = freshFreeVariable[];
		goalL = freshMetavariableId[];
		goalR = freshMetavariableId[];
		ctxL = extendContext[current["Context"], idL, makeHeldName["hPos", idL], leftType, "Explicit"];
		ctxR = extendContext[current["Context"], idR, makeHeldName["hNeg", idR], rightType, "Explicit"];
		motive = Construct[lambdaAbstraction, HoldComplete["disj"], orType, liftBoundVariables[current["Type"], 1, 0], "Explicit"];
		elimTerm = makeApplication[
			coreConstant[recursorName[HoldComplete[Or]], {}],
			{leftType, rightType, motive, pendingAbstraction[ctxL, {idL}, metavariable[goalL]], pendingAbstraction[ctxR, {idR}, metavariable[goalR]], emApplied}
		];
		proofState @ solveGoal[
			data,
			goal,
			elimTerm,
			{
				goalL -> <|"Context" -> ctxL, "Type" -> current["Type"], "Case" -> None|>,
				goalR -> <|"Context" -> ctxR, "Type" -> current["Type"], "Case" -> None|>
			}
		]
	]
]
