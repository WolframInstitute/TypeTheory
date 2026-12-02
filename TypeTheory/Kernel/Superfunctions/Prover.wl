(* ::Package:: *)

(*
enhancedProveCore, the untrusted prover every superfunction calls: Automatic, then the saturation by the
environment's theorems, Boolean case splits, the specialized arithmetic tactics, witnesses, induction on a natural
number and a split into positive cases, each strategy within its share of the time limit. What it proves is checked by
the kernel.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[closeAllGoalsWith]
PackageScoped[closeContradictoryDisequalityInState]
PackageScoped[closeGoalBasic]
PackageScoped[enhancedProveCore]
PackageScoped[exponentVariableQ]
PackageScoped[makeHeldName]
PackageScoped[proveFromCore]


(* ::Section:: *)
(*Usage Messages*)


enhancedProveCore::usage = "enhancedProveCore[environment, coreStatement, universeParameters, timeLimit] attempts to build a kernel-checked TypeTheoryProof of coreStatement using Automatic plus untrusted induction, cancellation, subtraction, integer linear arithmetic and Boolean case-splitting heuristics."

closeAllGoalsWith::usage = "closeAllGoalsWith[proof, tactic] applies tactic, a function of proof states, until no goal is left, at most 40 times, giving a Failure where a step fails or changes nothing."
closeContradictoryDisequalityInState::usage = "closeContradictoryDisequalityInState[proof] closes the first goal of proof where a hypothesis Not[P] has P provable by Reflexivity, Decide or LinearArithmetic, as 0 != 0, or gives a Failure."
closeGoalBasic::usage = "closeGoalBasic[proof] closes the first goal of proof by Automatic, a contradictory disequality, the easy implications among the hypotheses, or the specialized tactics, or gives a Failure."
exponentVariableQ::usage = "exponentVariableQ[term, id] gives True if the free variable id is an exponent of a power in term."
makeHeldName::usage = "makeHeldName[prefix, id] gives HoldComplete[name], name the string prefix followed by the integer id."
proveFromCore::usage = "proveFromCore[environment, coreStatement, universeParameters, tactics] gives the proof state of coreStatement after the tactics, or a Failure."


(* ::Section:: *)
(*Function Definitions*)


(* Start a proof directly from a core statement *)
proveFromCore[environment_, coreStatement_, universeParameters_List, tactics_List] := Module[{state, finished},
	state = newProofState[environment, coreStatement, universeParameters];
	finished = Quiet @ catchKernelFailure[runTactics[state, tactics]];
	verifyProofInKernel[environment, coreStatement, universeParameters, finished]
]

makeHeldName[prefix_String, id_Integer] := With[{s = prefix <> IntegerString[id]}, HoldComplete[s]]

(* Run tacticFn on remaining open goals, stopping immediately if a step makes no progress *)
closeAllGoalsWith[state_TypeTheoryProof, tacticFn_] := Module[{cur = state, next, step = 0},
	While[ ! FailureQ[cur] && ! goalsClosedQ[cur] && step < 40,
		next = tacticFn[cur];
		If[ FailureQ[next] || next === cur,
			cur = If[FailureQ[next], next, Failure["NoProgress", <||>]];
			Break[],
			cur = next
		];
		step = step + 1
	];
	cur
]

closeGoalBasic[proof_TypeTheoryProof] := Module[{prepared, attempt},
	attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][proof]];
	If[ ! FailureQ[attempt],
		attempt,

		attempt = Quiet @ catchKernelFailure[closeContradictoryDisequalityInState[proof]];
		If[ ! FailureQ[attempt],
			attempt,

			prepared = Quiet @ catchKernelFailure[applyEasyImplicationHypotheses[proof]];
			If[ MatchQ[prepared, _TypeTheoryProof] && prepared =!= proof,
				attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][prepared]];
				If[ ! FailureQ[attempt],
					attempt,
					trySpecializedBasicTactics[prepared]
				],
				trySpecializedBasicTactics[proof]
			]
		]
	]
]

(* Unfold Power[base, successor[exp]] -> Power[base, exp] * base inside goal (definitionally equal in Prelude) *)
unfoldPowerSuccessorInGoal[proof_TypeTheoryProof] := Module[{d = First[proof], g, cur, env, newType, newG},
	If[ d["Goals"] === {},
		proof,

		g = First[d["Goals"]];
		cur = currentGoal[d, g];
		env = d["Environment"];
		newType = ReplaceAll[
			cur["Type"],
			application[application[constantReference[HoldComplete[Power], _], base_], application[constantReference[HoldComplete["successor"], _], exp_]] :>
				With[{rew = coreNaturalTimes[coreNaturalPower[base, exp], base]}, rew /; True]
		];
		If[ newType === cur["Type"],
			proof,

			newG = freshMetavariableId[];
			proofState @ solveGoal[
				d,
				g,
				metavariable[newG],
				{newG -> <|"Context" -> cur["Context"], "Type" -> newType, "Case" -> None|>}
			]
		]
	]
]

(* Prove natural inequality a <= b by contradiction via lessEqualTotality (handles x^2 + y^2 == 25 |- x <= 5 via NonlinearArithmetic) *)
proveNaturalBoundByContradictionInState[proof_TypeTheoryProof] := Module[{d = First[proof], g, cur, env, aTerm, bTerm, totApplied, orType, idL, idR, gL, gR, ctxL, ctxR, motive, elimTerm, splitSt, closed},
	g = First[d["Goals"]];
	cur = currentGoal[d, g];
	env = d["Environment"];
	If[ ! constantDeclaredQ[env, HoldComplete["lessEqualTotality"]] || ! constantDeclaredQ[env, HoldComplete["falseElimination"]],
		Failure["Unavailable", <||>],

		Replace[weakHeadNormalForm[env, cur["Context"], cur["Type"]], {
			application[application[constantReference[HoldComplete[LessEqual], _], a_], b_] :> (
				aTerm = a;
				bTerm = b;
				totApplied = makeApplication[coreConstant[HoldComplete["lessEqualTotality"]], {aTerm, bTerm}];
				orType = weakHeadNormalForm[env, cur["Context"], inferType[env, cur["Context"], totApplied]];
				If[ ! MatchQ[orType, application[application[constantReference[HoldComplete[Or], _], _], _]],
					Failure["NotTotalityOr", <||>],

					With[{leftType = Last[First[orType]], rightType = Last[orType]},
						idL = freshFreeVariable[];
						idR = freshFreeVariable[];
						gR = freshMetavariableId[];
						ctxL = extendContext[cur["Context"], idL, makeHeldName["hLe", idL], leftType, "Explicit"];
						ctxR = extendContext[cur["Context"], idR, makeHeldName["hGt", idR], rightType, "Explicit"];
						motive = Construct[lambdaAbstraction, HoldComplete["tot"], orType, liftBoundVariables[cur["Type"], 1, 0], "Explicit"];
						elimTerm = makeApplication[
							coreConstant[recursorName[HoldComplete[Or]], {}],
							{
								leftType,
								rightType,
								motive,
								makeLambda[ctxL, {idL}, freeVariable[idL]],
								pendingAbstraction[ctxR, {idR}, makeApplication[coreConstant[HoldComplete["falseElimination"]], {cur["Type"], metavariable[gR]}]],
								totApplied
							}
						];
						splitSt = proofState @ solveGoal[d, g, elimTerm, {gR -> <|"Context" -> ctxR, "Type" -> coreFalse[], "Case" -> None|>}];
						closed = Quiet @ catchKernelFailure[TypeTheoryTactic["NonlinearArithmetic"][splitSt]];
						If[! FailureQ[closed] && goalsClosedQ[closed], closed, Failure["ContradictionFailed", <||>]]
					]
				]
			),
			_ :> Failure["NotNaturalLessEqual", <||>]
		}]
	]
]

trySpecializedBasicTactics[proof_TypeTheoryProof] := Module[{attempt, powUnfolded},
	powUnfolded = unfoldPowerSuccessorInGoal[proof];
	If[ powUnfolded =!= proof,
		attempt = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][powUnfolded]];
		If[! FailureQ[attempt], attempt, trySpecializedBasicTacticsInner[powUnfolded]],
		trySpecializedBasicTacticsInner[proof]
	]
]

trySpecializedBasicTacticsInner[proof_TypeTheoryProof] := Module[{attempt},
	attempt = Quiet @ catchKernelFailure[proveIntegerLinearInState[proof]];
	If[ ! FailureQ[attempt],
		attempt,

		attempt = Quiet @ catchKernelFailure[proveNaturalBoundByContradictionInState[proof]];
		If[ ! FailureQ[attempt],
			attempt,

			attempt = Quiet @ catchKernelFailure[proveNaturalSubtractionInState[proof]];
			If[ ! FailureQ[attempt],
				attempt,

				attempt = Quiet @ catchKernelFailure[proveMultiplicationCancellationInState[proof]];
				If[ ! FailureQ[attempt],
					attempt,

					attempt = Quiet @ catchKernelFailure[proveEquationalWithConjunctionsInState[proof]];
					If[ ! FailureQ[attempt],
						attempt,

						attempt = Quiet @ catchKernelFailure[proveFromExcludedMiddleInState[proof]];
						If[ ! FailureQ[attempt],
							attempt,

							(* the environment's theorems over the goal's context, as an induction step's
							   Mod[a^n a, s] == Mod[b^n b, s] by the remainder of products and the hypothesis; else a
							   split of a variable the hypotheses make positive, as the prime p of an induction's 0^p *)
							Replace[
								Quiet @ catchKernelFailure[lemmaSaturationInState[introduceAll[proof]]],
								_Failure :> Quiet @ catchKernelFailure[positiveCasesInState[proof]]
							]
						]
					]
				]
			]
		]
	]
]

(* Close any goal when context contains h : Not[P] where P is provable by Reflexivity, Decide, or LinearArithmetic (e.g. 0 != 0) *)
closeContradictoryDisequalityInState[proof_TypeTheoryProof] := Module[{data, goal, current, env, ctx, negId, hit},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	env = data["Environment"];
	ctx = current["Context"];
	If[ ! constantDeclaredQ[env, HoldComplete["falseElimination"]],
		Failure["Unavailable", <||>],

		hit = SelectFirst[
			Keys[ctx],
			Function[id,
				Replace[weakHeadNormalForm[env, ctx, ctx[id]["Type"]], {
					dependentFunctionType[_, inner_, constantReference[HoldComplete[False], _], _] :>
						With[{sub = proofSubgoalInContext[env, data["UniverseParameters"], ctx, inner]},
							! FailureQ[sub]
						],
					_ :> False
				}]
			],
			None
		];
		If[ hit === None,
			Failure["NoContradictoryNegation", <||>],

			With[{inner = First[Rest[weakHeadNormalForm[env, ctx, ctx[hit]["Type"]]]]},
				{pInner = proofSubgoalInContext[env, data["UniverseParameters"], ctx, inner]},
				{falseTerm = Construct[application, freeVariable[hit], pInner]},
				{elimTerm = makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], falseTerm}]},
				proofState @ solveGoal[data, goal, elimTerm, {}]
			]
		]
	]
]

(* Prove a small proposition 'target' in local context 'ctx' using Reflexivity, Decide, or LinearArithmetic; returns core proof term or Failure *)
proofSubgoalInContext[env_, uParams_List, ctx_Association, target_] := Module[{root, st, res},
	root = freshMetavariableId[];
	st = proofState[<|
		"Environment" -> env,
		"Statement" -> target,
		"UniverseParameters" -> uParams,
		"Root" -> root,
		"Goals" -> {root},
		"Metavariables" -> <|root -> <|"Context" -> ctx, "Type" -> target, "Case" -> None|>|>,
		"Assignments" -> <||>
	|>];
	res = SelectFirst[
		{
			Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][st]],
			Quiet @ catchKernelFailure[TypeTheoryTactic["Decide"][st]],
			Quiet @ catchKernelFailure[TypeTheoryTactic["LinearArithmetic"][st]]
		},
		Function[r, MatchQ[r, _TypeTheoryProof] && goalsClosedQ[r]],
		Failure["NotClosed", <||>]
	];
	If[ FailureQ[res],
		res,
		instantiateProofTerm[First[res], metavariable[root]]
	]
]

(* Specialize implication hypotheses ih : H => C in context when H is immediately provable (e.g. 4 <= k + 4 in shifted induction) *)
applyEasyImplicationHypotheses[proof_TypeTheoryProof] := Module[{data, goal, current, env, ctx, existingTypes, hit},
	data = First[proof];
	If[ data["Goals"] === {},
		proof,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		ctx = current["Context"];
		existingTypes = Lookup[Values[ctx], "Type"];
		hit = SelectFirst[
			Keys[ctx],
			Function[id,
				Replace[weakHeadNormalForm[env, ctx, ctx[id]["Type"]], {
					dependentFunctionType[_, premise_, conclusion_, _] /;
						looseBoundRange[conclusion] == 0 &&
						conclusion =!= coreFalse[] &&
						! MemberQ[existingTypes, conclusion] &&
						TrueQ[Quiet @ propositionQ[env, ctx, premise]] :>
							! FailureQ[proofSubgoalInContext[env, data["UniverseParameters"], ctx, premise]],
					_ :> False
				}]
			],
			None
		];
		If[ hit === None,
			proof,

			With[{hType = weakHeadNormalForm[env, ctx, ctx[hit]["Type"]]},
				{premise = First[Rest[hType]], conclusion = First[Drop[hType, 2]]},
				{pPrem = proofSubgoalInContext[env, data["UniverseParameters"], ctx, premise]},
				{
					cId = freshFreeVariable[],
					newGoal = freshMetavariableId[],
					conclProof = Construct[application, freeVariable[hit], pPrem]
				},
				{ctx2 = extendContext[ctx, cId, makeHeldName["hMP", cId], conclusion, "Explicit"]},
				{
					stepState = proofState @ solveGoal[
						data,
						goal,
						Construct[application, pendingAbstraction[ctx2, {cId}, metavariable[newGoal]], conclProof],
						{newGoal -> <|"Context" -> ctx2, "Type" -> current["Type"], "Case" -> None|>}
					]
				},
				applyEasyImplicationHypotheses[stepState]
			]
		]
	]
]

(* Main enhanced prover: tries Automatic first, then specialized untrusted tactics, always kernel-verified. Running out of
   timeLimit gives Failure["TimedOut", ...] however the time limit's abort arrives: code inside the search can catch it
   and abort again, and that plain abort passes TimeConstrained to the CheckAbort here (4 <= n => n^2 <= 2^n, 2026-11-26),
   so an abort that comes once the time is up counts as the time limit's. *)
(* The statement with its predicates unfolded: a predicate of a definition whose body is an equation or an inequality of
   natural numbers or integers, as Divisible[n, m] whose body is Mod[n, m] == 0, is its body in the hypotheses and the
   target, so that the theorems about the remainder meet it. The two statements are equal by computation. The
   rationals' order, whose body is an equation of Booleans, stays as written: their theorems are about it. *)
predicatesUnfolded[environment_, term_] := Replace[term, {
	dependentFunctionType[name_, domain_, codomain_, binder_] :>
		Construct[dependentFunctionType, name, predicatesUnfolded[environment, domain], predicatesUnfolded[environment, codomain], binder],
	application[application[connective : constantReference[HoldComplete[And | Or], _], left_], right_] :>
		makeApplication[connective, {predicatesUnfolded[environment, left], predicatesUnfolded[environment, right]}],
	atom_application /; MatchQ[First[applicationSpine[atom]], constantReference[name_, _] /; ! MemberQ[$arithmeticHeads, name]] :> With[
		{once = Quiet[catchKernelFailure[unfoldedOnce[environment, atom]]]},
		If[ otherPredicateQ[environment, once, First[applicationSpine[atom]]],
			(* a predicate defined by another, as EvenQ[x] by "integerDivisible"[x, 2], is that one, whose theorems are
			   about it *)
			once,
			Replace[
				Quiet[catchKernelFailure[weakHeadNormalForm[environment, <||>, atom]]],
				{
					body : application[application[application[constantReference[HoldComplete[Equal], _], constantReference[HoldComplete[NonNegativeIntegers | Integers], _]], _], _] :> body,
					body : application[application[constantReference[HoldComplete[LessEqual | Less | "integerLessEqual" | "integerLess"], _], _], _] :> body,
					_ :> atom
				}
			]
		]
	]
}]

(* the application with its head's definition unfolded and applied, one definition deep *)
unfoldedOnce[environment_, atom_] := With[{head = First[applicationSpine[atom]]},
	FixedPoint[Function[term, If[ MatchQ[First[applicationSpine[term]], head | _lambdaAbstraction], reduceHead[environment, <||>, term], term]], atom, 8]
]

(* whether a term applies a definition other than head, one that is no arithmetic *)
otherPredicateQ[environment_, term_, head_] := MatchQ[term, _application] && With[{other = First[applicationSpine[term]]},
	other =!= head && MatchQ[other, constantReference[name_, _] /; ! MemberQ[$arithmeticHeads, name] && MatchQ[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], record_Association /; record["Kind"] === "Definition"]]
]

(* the proof of the statement whose term proves another statement equal to it by computation *)
convertedProof[environment_, coreStatement_, universeParameters_List, proof_TypeTheoryProof] := With[{state = First[newProofState[environment, coreStatement, universeParameters]]},
	verifyProofInKernel[environment, coreStatement, universeParameters, proofState @ solveGoal[state, First[state["Goals"]], completedProofTerm[proof], {}]]
]

(* True inside the prover's run on a statement with its predicates unfolded, which unfolds nothing again *)
$predicatesUnfolded = False

(* The search runs where the equations by which the statement's definitions recurse are theorems, so that the tactics
   and the saturation alike rewrite with them, as with squares[n + 1] == squares[n] + (n + 1)^2 of a definition by Sum;
   the proof found has their proofs in place of their names and is checked again in the environment, which does not
   declare them. Read once for the whole search, its nested searches included. *)
$definitionEquationsRead = False

enhancedProveCore[environment_, coreStatement_, universeParameters_List, timeLimit_ : 5] /; ! $definitionEquationsRead := Block[{$definitionEquationsRead = True},
	With[{equations = definitionEquationTheorems[environment, coreStatement]},
		With[{extended = If[ equations === {}, None, Quiet[TypeTheoryEnvironment[environment, Map[Function[equation, equation["Declaration"]], equations]]]]},
			If[ ! environmentQ[extended],
				enhancedProveCore[environment, coreStatement, universeParameters, timeLimit],
				With[{started = AbsoluteTime[]},
					Replace[enhancedProveCore[extended, coreStatement, universeParameters, timeLimit], {
						proof_TypeTheoryProof :> equationsInlinedProof[environment, coreStatement, universeParameters, proof, equations],
						failure_ :> conjecturedLemmasProof[environment, extended, coreStatement, universeParameters, equations, timeLimit - (AbsoluteTime[] - started), failure]
					}]
				]
			]
		]
	]
]

(* Where the search with a definition's equations fails with time left, the lemmas conjectured from its values,
   d c[n] == P[n] or 1 <= c[n], each proved in a share of that time with the equations, and the search again with the
   proved ones as theorems; the proof found has their proofs, with the equations' proofs in them, in place of their
   names. The failure where no lemma is proved or no time is left. *)
conjecturedLemmasProof[environment_, extended_, coreStatement_, universeParameters_List, equations_List, timeLeft_, failure_] := If[ timeLeft < 1,
	failure,
	With[{deadline = AbsoluteTime[] + timeLeft},
		With[{strengthened = Replace[
			conjecturedTheorems[
				extended,
				coreStatement,
				Function[conjectured, enhancedProveCore[extended, conjectured, {}, Min[timeLeft / 4, budgetScaled[2]]]],
				Function[term, ReplaceAll[term, Map[Function[equation, constantReference[equation["Name"], _] -> equation["Term"]], equations]]]
			],
			{
				{} -> None,
				lemmas_List :> {Quiet[TypeTheoryEnvironment[extended, Map[Function[lemma, lemma["Declaration"]], lemmas]]], lemmas}
			}
		]},
			If[ ! MatchQ[strengthened, {_?environmentQ, _List}] || deadline - AbsoluteTime[] < 1,
				failure,
				Replace[enhancedProveCore[First[strengthened], coreStatement, universeParameters, deadline - AbsoluteTime[]], {
					proof_TypeTheoryProof :> equationsInlinedProof[environment, coreStatement, universeParameters, proof, Join[equations, Last[strengthened]]],
					_ :> failure
				}]
			]
		]
	]
]

(* the proof with each equation's proof term in place of its name, checked in the environment *)
equationsInlinedProof[environment_, coreStatement_, universeParameters_List, proof_TypeTheoryProof, equations_List] := With[
	{
		term = ReplaceAll[completedProofTerm[proof], Map[Function[equation, constantReference[equation["Name"], _] -> equation["Term"]], equations]],
		state = First[newProofState[environment, coreStatement, universeParameters]]
	},
	verifyProofInKernel[environment, coreStatement, universeParameters, proofState @ solveGoal[state, First[state["Goals"]], term, {}]]
]
enhancedProveCore[environment_, coreStatement_, universeParameters_List, timeLimit_ : 5] := With[{started = AbsoluteTime[]}, CheckAbort[
	TimeConstrained[
		Module[{state, result},
			state = newProofState[environment, coreStatement, universeParameters];

			(* 1. Standard portfolio *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][state]]];
			If[! FailureQ[result], result,

			(* 1b. Instances of the environment's theorems at the statement's subterms as further hypotheses; it fails at
			   once where no theorem's conclusion applies a head of the statement *)
			result = Quiet @ catchKernelFailure[Block[{$saturationLocalLemmas = False}, lemmaSaturationProof[environment, coreStatement, universeParameters]]];
			If[! FailureQ[result], result,

			(* 2. Boolean domain universal/existential decision and Boolean counterexample *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryBooleanProof[state]]];
			If[! FailureQ[result], result,

			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryNegatedBooleanUniversalProof[environment, coreStatement, universeParameters]]];
			If[! FailureQ[result], result,

			(* 3. Specialized single-goal strategies after introducing binders *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[trySpecializedSingleGoal[state]]];
			If[! FailureQ[result], result,

			(* 4. Existential witness over algebraic/equational premises (e.g. Surjective from involution) *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryAlgebraicWitnessProof[state]]];
			If[! FailureQ[result], result,

			(* 5. Induction and shifted-induction / finite-case unrolling on NonNegativeIntegers *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryNaturalInductionProof[state]]];
			If[! FailureQ[result], result,

			(* 5b. A split of a variable the hypotheses make positive into q + 1, where a definition or a power by it
			   computes one step: x^p at p = q + 1 is x^q x *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[positiveCasesInState[state]]];
			If[! FailureQ[result], result,

			(* 6. The environment's theorems again, a backward instance's premise about a lemma's head proved by this
			   prover once more, as CongruentQ's Mod[x^n, m] == Mod[y^n, m] by induction *)
			result = If[ $saturationDepth == 0, Quiet @ catchKernelFailure[Block[{$saturationNesting = True}, lemmaSaturationProof[environment, coreStatement, universeParameters]]], Failure["Nested", <||>]];
			If[! FailureQ[result], result,

			(* 6b. The split of a positive variable with the theorems nested so, the last resort: after the split a
			   backward theorem's unknown may take a term of the goal, and its premise the whole prover *)
			result = If[ $saturationDepth == 0,
				verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[Block[{$saturationNesting = True}, positiveCasesInState[state]]]],
				Failure["Nested", <||>]
			];
			If[! FailureQ[result], result,

			(* 7. The statement with its predicates unfolded, as Divisible[n, m] to Mod[n, m] == 0, where nothing above
			   proved it as written: the whole prover once more, with the time left, at the top only *)
			result = With[{unfolded = If[ $saturationDepth == 0 && ! TrueQ[$predicatesUnfolded], predicatesUnfolded[environment, coreStatement], coreStatement]},
				If[ unfolded === coreStatement,
					Failure["NoPredicateToUnfold", <||>],
					Replace[
						Block[{$predicatesUnfolded = True}, enhancedProveCore[environment, unfolded, universeParameters, Max[0.5, timeLimit - (AbsoluteTime[] - started)]]],
						proof_TypeTheoryProof :> convertedProof[environment, coreStatement, universeParameters, proof]
					]
				]
			];
			If[! FailureQ[result], result,

			Failure["NoProofFound", <|
				"MessageTemplate" -> "No kernel-verified proof was found for `1`.",
				"MessageParameters" -> {coreToTypeTheoryTerm[environment, <||>, coreStatement]}
			|>]
			]]]]]]]]]]]
		],
		timeLimit,
		proofTimedOut[timeLimit]
	],
	If[ AbsoluteTime[] - started >= 0.95 * timeLimit,
		proofTimedOut[timeLimit],
		Failure["Aborted", <|"MessageTemplate" -> "Proof search aborted.", "MessageParameters" -> {}|>]
	]
]]

proofTimedOut[timeLimit_] := Failure["TimedOut", <|"MessageTemplate" -> "Proof search timed out after `1` seconds.", "MessageParameters" -> {timeLimit}|>]

(* Strategy 5: 1-step induction and bounded case-unrolling + shifted induction on NonNegativeIntegers *)
tryNaturalInductionProof[state_TypeTheoryProof] := Module[
	{introduced, data, goal, current, env, natVars, attempt, shiftCount},
	introduced = introduceAll[state];
	data = First[introduced];
	If[ data["Goals"] === {},
		introduced,

		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		env = data["Environment"];
		natVars = Select[Keys[current["Context"]], Function[id, naturalNumberTypeQ[env, current["Context"], current["Context"][id]["Type"]]]];
		(* a variable no hypothesis is about first, as a of PrimeQ[p] => Mod[a^p, p] == Mod[a, p] rather than p, and an
		   exponent first among them: a^n unfolds at the successor of n, and induction on the base of a power rarely helps *)
		natVars = With[
			{
				free = Select[natVars, Function[id, FreeQ[Values[KeyDrop[Map[Function[entry, entry["Type"]], current["Context"]], natVars]], freeVariable[id]]]],
				(* first of all a variable where a theorem that rewrites has a successor, the variable a definition recurses
				   on, as m of s[n, m] with a rule s[n, m + 1] == ... *)
				recursive = With[{scores = AssociationMap[Function[id, recursionScore[env, current["Type"], id]], natVars]},
					SortBy[Select[natVars, Function[id, scores[id] > 0]], Function[id, -scores[id]]]
				]
			},
			DeleteDuplicates[Join[
				recursive,
				Select[free, Function[id, exponentVariableQ[current["Type"], id]]],
				Select[free, Function[id, ! exponentVariableQ[current["Type"], id]]],
				Complement[natVars, free]
			]]
		];
		If[ natVars === {},
			Failure["NoNaturalVariables", <||>],

			(* 5a. Standard 1-step induction on each natural variable, and then with the other variables and the
			   hypotheses generalized, an induction hypothesis for all of them, as for Binomial[n, k] == 0 where n < k,
			   whose step at k needs the hypothesis at k - 1 *)
			attempt = Catch[
				Scan[
					Function[pair, With[{res = runInductionOnVar[introduced, First[pair], Last[pair]]},
						If[ ! FailureQ[res] && goalsClosedQ[res], Throw[res, runInductionOnVar]]
					]],
					Join[Map[Function[id, {id, False}], Take[natVars, UpTo[3]]], Map[Function[id, {id, True}], Take[natVars, UpTo[2]]]]
				];
				None,
				runInductionOnVar
			];
			If[ attempt =!= None,
				attempt,

				(* 5b. Bounded case-unrolling + induction (handles 4 <= n => n^2 <= 2^n and n != 3 => n^2 <= 2^n) *)
				shiftCount = detectNaturalCaseShift[env, current["Context"], First[natVars]];
				If[ shiftCount > 0 && shiftCount <= 8,
					runUnrolledNaturalInduction[introduced, First[natVars], shiftCount],
					Failure["InductionFailed", <||>]
				]
			]
		]
	]
]

(* how many of the environment's theorems that rewrite have x + 1 where the variable is an argument of the term: the
   bound m of s[p, a, m] scores the successor rule s[n, a, m + 1] == ... and a Pascal rule for the sums, p only the
   latter's s[n + 1, a, m + 1] *)
recursionScore[environment_, term_, id_Integer] := With[
	{positions = Catenate[Map[
		Function[lemma, DeleteDuplicates[Catenate[Map[
			Function[pattern, With[{spine = applicationSpine[pattern]},
				Catenate[MapIndexed[
					Function[{argument, index}, If[MatchQ[argument, application[application[constantReference[HoldComplete[Plus], _], _], naturalLiteral[1]]], {{First[spine], First[index]}}, {}]],
					Last[spine]
				]]
			]],
			lemma["Patterns"]
		]]]],
		Select[Block[{$triggerEnvironment = environment}, environmentLemmas[environment]], Function[lemma, TrueQ[lemma["Rewrites"]]]]
	]]},
	Count[positions, position_ /; ! FreeQ[term, site_application /; With[{spine = applicationSpine[site]},
		First[spine] === First[position] && Length[Last[spine]] >= Last[position] && Extract[Last[spine], Last[position]] === freeVariable[id]
	]]]
]

(* whether the variable is an exponent of a power in the term *)
exponentVariableQ[term_, id_Integer] := ! FreeQ[term, application[application[constantReference[HoldComplete[Power | "integerPower" | "rationalPower"], _], _], freeVariable[id]]]

runInductionOnVar[proof_TypeTheoryProof, varId_Integer] := runInductionOnVar[proof, varId, False]
runInductionOnVar[proof_TypeTheoryProof, varId_Integer, generalized_] := Module[{data, goal, current, varName, indState, base},
	data = First[proof];
	goal = First[data["Goals"]];
	current = currentGoal[data, goal];
	varName = current["Context"][varId]["Name"];
	(* the other entries of the context moved back into the goal first, where generalized *)
	base = If[ TrueQ[generalized] && Length[current["Context"]] > 1,
		Quiet @ catchKernelFailure[(TypeTheoryTactic @@ Prepend[
			Map[Function[entry, Replace[entry["Name"], HoldComplete[symbol_] :> symbol]], Values[KeyDrop[current["Context"], varId]]],
			"Generalize"
		])[proof]],
		proof
	];
	indState = If[ FailureQ[base], base, Quiet @ catchKernelFailure[Replace[varName, HoldComplete[sym_] :> TypeTheoryTactic["Induction", sym][base]]]];
	If[ FailureQ[indState],
		indState,

		closeAllGoalsWith[indState, Function[cur,
			With[{sub = introduceAll[cur]},
				Replace[closeGoalBasic[sub], failure_Failure :> Replace[lemmaRewrittenState[sub], {
					(* a case whose goal the environment's theorems rewrite, as the step of n <= fact[n] by the rule
					   fact[k + 1] == (k + 1) fact[k], after which the order theorems at its subterms, as 1 <= fact[k],
					   and arithmetic close it *)
					rewritten_TypeTheoryProof :> Replace[Quiet[catchKernelFailure[closeGoalBasic[rewritten]]], _Failure -> failure],
					_ -> failure
				}]]
			]
		]]
	]
]

(* the first goal, an order, rewritten once by each theorem that rewrites at its subterms, in the order the saturation
   rewrites; a Failure where none rewrites it or the goal is no order. An equation is left to the saturation, which
   rewrites with its closure; an order, whose closers need the order theorems at the rewritten subterms, is not, and
   rewriting the equations' cases took the time of a proof found late, as of (k + 1) C(n + 1, k + 1) == (n + 1) C(n, k) *)
lemmaRewrittenState[state_TypeTheoryProof] := With[{data = First[state]},
	With[{environment = data["Environment"], current = currentGoal[data, First[data["Goals"]]]},
		If[ ! MatchQ[weakHeadNormalForm[environment, current["Context"], current["Type"]], application[application[constantReference[HoldComplete[LessEqual | Less], _], _], _]],
			Failure["NoOrder", <||>],
			lemmaRewrittenOrder[state, environment, current]
		]
	]
]

lemmaRewrittenOrder[state_TypeTheoryProof, environment_, current_Association] := With[
	(* the theorems' names; an instance of a hypothesis has none *)
	{names = DeleteDuplicates[Cases[
		Map[Function[instance, instance["Lemma"]], SortBy[
			Select[
				(* with a successor written k + 1, as the theorems' patterns write it *)
				Block[{$triggerEnvironment = environment}, lemmaInstances[environment, {naturalNormalized[current["Type"]]}]],
				Function[instance, rewritesQ[instance] && rewritePriority[instance] > 0]
			],
			rewritePriority
		]],
		HoldComplete[name_] :> name
	]]},
	Replace[rewrittenBy[state, names], unchanged_ /; unchanged === state :> Failure["NotRewritten", <||>]]
]

(* Detect if context has a bound like k <= n or n != k suggesting k or k+1 case splits before induction *)
detectNaturalCaseShift[env_, context_, varId_Integer] := Module[{shifts},
	shifts = KeyValueMap[
		Function[{id, entry}, Replace[weakHeadNormalForm[env, context, entry["Type"]], {
			application[application[constantReference[HoldComplete[LessEqual], _], naturalLiteral[k_Integer]], freeVariable[v_]] /; v === varId && k >= 1 && k <= 8 :> k,
			dependentFunctionType[_, application[application[application[constantReference[HoldComplete[Equal], _], _], freeVariable[v_]], naturalLiteral[k_Integer]], constantReference[HoldComplete[False], _], _] /; v === varId && k >= 0 && k <= 7 :> k + 1,
			dependentFunctionType[_, application[application[application[constantReference[HoldComplete[Equal], _], _], naturalLiteral[k_Integer]], freeVariable[v_]], constantReference[HoldComplete[False], _], _] /; v === varId && k >= 0 && k <= 7 :> k + 1,
			_ :> 0
		}]],
		context
	];
	Max[Prepend[shifts, 0]]
]

(* Unroll 'shift' Cases steps on varId, closing finite branches 0..shift-1, then run Induction on the remainder *)
runUnrolledNaturalInduction[proof_TypeTheoryProof, varId_Integer, shift_Integer] := Module[{currentState, currentVarId},
	currentState = proof;
	currentVarId = varId;
	Do[
		If[ FailureQ[currentState] || goalsClosedQ[currentState],
			Break[]
		];
		With[{d = First[currentState]},
			{g = First[d["Goals"]]},
			{ctx = currentGoal[d, g]["Context"]},
			If[ ! KeyExistsQ[ctx, currentVarId],
				currentState = Failure["VarLost", <||>];
				Break[]
			];
			With[{nm = ctx[currentVarId]["Name"]},
				currentState = Quiet @ catchKernelFailure[Replace[nm, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][currentState]]];
				If[ FailureQ[currentState],
					Break[]
				];
				(* First subgoal is the 0 case — close it immediately *)
				currentState = Quiet @ catchKernelFailure[closeGoalBasic[introduceAll[currentState]]];
				If[ FailureQ[currentState] || goalsClosedQ[currentState],
					Break[]
				];
				(* Second subgoal starts with ForAll[{Typed[k, NonNegativeIntegers]}, ...] — introduce k and track its id *)
				currentState = Quiet @ catchKernelFailure[TypeTheoryTactic["Introduce"][currentState]];
				If[ FailureQ[currentState],
					Break[]
				];
				With[{d2 = First[currentState]},
					{ctx2 = currentGoal[d2, First[d2["Goals"]]]["Context"]},
					currentVarId = Last[Keys[ctx2]];
					currentState = introduceAll[currentState]
				]
			]
		],
		{step, shift}
	];
	If[ FailureQ[currentState],
		currentState,
		If[ goalsClosedQ[currentState],
			currentState,
			(* Now run induction on the shifted variable. *)
			runInductionOnVar[currentState, currentVarId]
		]
	]
]
