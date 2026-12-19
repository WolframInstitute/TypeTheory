(* ::Package:: *)

(*
enhancedProveCore, the untrusted prover every superfunction calls: Automatic, then the saturation by the
environment's theorems, a first-order prover's proof of an equation, Boolean case splits, the specialized arithmetic
tactics, witnesses, induction on a natural number and a split into positive cases, each strategy within its share of
the time limit. What it proves is checked by the kernel.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[closeAllGoalsWith]
PackageScoped[closeContradictoryDisequalityInState]
PackageScoped[closeGoalBasic]
PackageScoped[enhancedProveCore]
PackageScoped[exponentVariableQ]
PackageScoped[makeHeldName]
PackageScoped[projectedFactsProof]
PackageScoped[proveFromCore]


(* ::Section:: *)
(*Usage Messages*)


enhancedProveCore::usage = "enhancedProveCore[environment, coreStatement, universeParameters, timeLimit] attempts to build a kernel-checked TypeTheoryProof of coreStatement using Automatic plus the saturation by the environment's theorems, a first-order prover's proof of an equation (the tactic \"FindProof\"), and untrusted induction, cancellation, subtraction, integer linear arithmetic and Boolean case-splitting heuristics."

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
convertedProof[environment_, coreStatement_, universeParameters_List, proof_TypeTheoryProof] := termProof[environment, coreStatement, universeParameters, completedProofTerm[proof]]

(* the proof of the statement by the proof term, checked by the kernel *)
termProof[environment_, coreStatement_, universeParameters_List, term_] := With[{state = First[newProofState[environment, coreStatement, universeParameters]]},
	verifyProofInKernel[environment, coreStatement, universeParameters, proofState @ solveGoal[state, First[state["Goals"]], term, {}]]
]

(* Synonyms. A definition the user wrote, a Wolfram Language function TypeTheoryFormalize read, may be by computation a
   definition of the environment's vocabulary, which its theorems are about: Euclid's algorithm read through fuel is
   "NumberTheory"'s GCD, each the recursion of "gcdFuel" at b + 1, and so is Divisible[a, euclidean[a, b]] the
   Divisible[a, GCD[a, b]] of "gcdDividesFirst". The rules that put the vocabulary's name in place of each such
   definition the statement applies; the two statements are equal by computation, so a proof of one is the other's. *)
librarySynonyms[environment_, coreStatement_] := Map[
	Function[name, constantReference[name, {}] -> constantReference[librarySynonym[environment, name], {}]],
	Select[
		DeleteDuplicates[Cases[coreStatement, constantReference[name_HoldComplete, {}] :> name, {0, Infinity}]],
		Function[name, userSymbolQ[name] && environmentDefinitionQ[environment, name] && librarySynonym[environment, name] =!= None]
	]
]

(* the definition of the vocabulary of the same type that the definition is equal to by computation, or None; remembered
   for each environment and name, each comparison given two seconds *)
$librarySynonyms = <||>

librarySynonym[environment_, name_HoldComplete] := Lookup[$librarySynonyms, Key[{environment, name}], With[
	{synonym = With[{type = constantTypeOf[environment, name]},
		SelectFirst[
			libraryVocabulary[environment],
			Function[other, type =!= None && constantTypeOf[environment, other] === type && TrueQ[Quiet[TimeConstrained[
				withKernelCaches[definitionallyEqualQ[environment, <||>, constantReference[name, {}], constantReference[other, {}]]],
				2,
				False
			]]]],
			None
		]
	]},
	$librarySynonyms = Append[If[Length[$librarySynonyms] > 2000, <||>, $librarySynonyms], {environment, name} -> synonym];
	synonym
]]

(* a constant's type with its binders unnamed, or None *)
constantTypeOf[environment_, name_HoldComplete] := Replace[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], {
	record_Association :> unnamedBinders[record["Type"]],
	_ -> None
}]

(* The vocabulary: the definitions the environment's theorems are about, named by a System symbol or a string, no
   arithmetic, as Divisible, GCD and Factorial in "NumberTheory"; remembered for each environment, and of all its
   theorems, also where a saturation is given its premises *)
$libraryVocabularies = <||>

libraryVocabulary[environment_] := Lookup[$libraryVocabularies, Key[environment], With[
	{names = Select[
		DeleteDuplicates[Cases[
			Map[Function[lemma, {lemma["Premises"], lemma["Conclusion"]}], Block[{$triggerEnvironment = environment, $localLemmas = {}, $saturationPremises = All}, environmentLemmas[environment]]],
			constantReference[name_HoldComplete, {}] :> name,
			{0, Infinity}
		]],
		Function[name, ! userSymbolQ[name] && ! MemberQ[$arithmeticHeads, name] && environmentDefinitionQ[environment, name]]
	]},
	$libraryVocabularies = Append[Take[$libraryVocabularies, -Min[15, Length[$libraryVocabularies]]], environment -> names];
	names
]]

(* A match may wait for a Boolean test although both answers give the
   same result. Follow the arguments on which the recursors compute,
   stopping at the first Boolean. Replace only this occurrence. The
   surrounding applications and all the other arguments stay intact. *)
waitingMatch::usage = "waitingMatch[environment, context, term, id, depth] gives a Boolean test and the match with its value abstracted, or None."

waitingMatch[_, _, _, _, 0] := None
waitingMatch[environment_, context_, term_, id_, depth_] := Replace[
	applicationSpine[weakHeadNormalForm[environment, context, term]],
	{
		{head : constantReference[name : HoldComplete[InductiveRecursor[_]], _], arguments_List} :> With[
			{record = constantStatementRecord[environment, name]},
			{index = 1 + Total[Lookup[record, {"NumberOfParameters", "NumberOfMotives", "NumberOfMinors", "NumberOfIndices"}]]},
			If[Length[arguments] < index,
				None,
				With[{major = Extract[arguments, index]},
					Replace[If[name === recursorName[HoldComplete[Booleans]],
						{major, freeVariable[id]},
						waitingMatch[environment, context, major, id, depth - 1]
					], {test_, body_} :> {test, makeApplication[head, ReplacePart[arguments, index -> body]]}]
				]
			]
		],
		_ -> None
	}
]

(* The test of a quoted symbol compares natural character codes. Turn
   a successful comparison into equality of the codes, then of their
   strings, atoms and expressions. All five proofs are local to the
   term. The environment gains no declarations. *)
symbolComparisonProof::usage = "symbolComparisonProof[environment] proves that an expression testing equal to a quoted symbol is that symbol."

symbolComparisonProof[environment_] := First[elaborateClosedTerm[environment, HoldComplete[
	With[{bothTests = Typed[
		Function[{Typed[a, Booleans], Typed[b, Booleans]},
			InductiveRecursor[Booleans][
				Typed[c, Booleans] |-> Implies["and"[c, b] == "true", c == "true" && b == "true"],
				Typed[e, "false" == "true"] |-> "falseElimination"["falseNotTrue"[e]],
				Typed[e, b == "true"] |-> "andIntroduction"["equalityReflexivity"["true"], e],
				a
			]
		],
		ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, Implies["and"[a, b] == "true", a == "true" && b == "true"]]
	]},

	With[{sameCodes = Typed[
		Function[{Typed[l, {Naturals}]},
			InductiveRecursor[List][
				Typed[v, {Naturals}] |-> ForAll[{Typed[w, {Naturals}]}, Implies["naturalListSameQ"[v, w] == "true", v == w]],
				Typed[r, {Naturals}] |-> InductiveRecursor[List][
					Typed[w, {Naturals}] |-> Implies["naturalListSameQ"[Typed[{}, {Naturals}], w] == "true", Typed[{}, {Naturals}] == w],
					Typed[e, "true" == "true"] |-> "equalityReflexivity"[Typed[{}, {Naturals}]],
					Function[{Typed[y, Naturals], Typed[ys, {Naturals}],
						Typed[ignored, Implies["naturalListSameQ"[Typed[{}, {Naturals}], ys] == "true", Typed[{}, {Naturals}] == ys]],
						Typed[e, "false" == "true"]}, "falseElimination"["falseNotTrue"[e]]],
					r
				],
				Function[{Typed[x, Naturals], Typed[xs, {Naturals}],
					Typed[previous, ForAll[{Typed[ys, {Naturals}]}, Implies["naturalListSameQ"[xs, ys] == "true", xs == ys]]],
					Typed[r, {Naturals}]},
					InductiveRecursor[List][
						Typed[w, {Naturals}] |-> Implies["naturalListSameQ"[Prepend[x][xs], w] == "true", Prepend[x][xs] == w],
						Typed[e, "false" == "true"] |-> "falseElimination"["falseNotTrue"[e]],
						Function[{Typed[y, Naturals], Typed[ys, {Naturals}],
							Typed[ignored, Implies["naturalListSameQ"[Prepend[x][xs], ys] == "true", Prepend[x][xs] == ys]],
							Typed[e, "and"[DecideProposition[x == y], "naturalListSameQ"[xs, ys]] == "true"]},
							With[{both = bothTests[DecideProposition[x == y], "naturalListSameQ"[xs, ys], e]},
								"equalityTransitivity"[
									"equalityCongruence"[Typed[z, Naturals] |-> Prepend[z][xs], "decideSoundness"["andEliminationLeft"[both]]],
									"equalityCongruence"[Typed[zs, {Naturals}] |-> Prepend[y][zs], previous[ys, "andEliminationRight"[both]]]
								]
							]
						],
						r
					]
				],
				l
			]
		],
		ForAll[{Typed[l, {Naturals}], Typed[r, {Naturals}]}, Implies["naturalListSameQ"[l, r] == "true", l == r]]
	]},

	With[{sameStrings = Typed[
		Function[{Typed[s, Strings], Typed[t, Strings]},
			InductiveRecursor[Strings][
				Typed[a, Strings] |-> Implies["stringSameQ"[a, t] == "true", a == t],
				Typed[xs, {Naturals}] |-> InductiveRecursor[Strings][
					Typed[b, Strings] |-> Implies["stringSameQ"["string"[xs], b] == "true", "string"[xs] == b],
					Function[{Typed[ys, {Naturals}], Typed[e, "naturalListSameQ"[xs, ys] == "true"]},
						"equalityCongruence"["string", sameCodes[xs, ys, e]]],
					t
				],
				s
			]
		],
		ForAll[{Typed[s, Strings], Typed[t, Strings]}, Implies["stringSameQ"[s, t] == "true", s == t]]
	]},

	With[{symbolAtomsEqual = Typed[
		Function[{Typed[x, Atoms], Typed[name, Strings]},
			InductiveRecursor[Atoms][
				Typed[y, Atoms] |-> Implies["atomSameQ"[y, "symbolAtom"[name]] == "true", y == "symbolAtom"[name]],
				Function[{Typed[other, Strings], Typed[e, "stringSameQ"[other, name] == "true"]},
					"equalityCongruence"["symbolAtom", sameStrings[other, name, e]]],
				Function[{Typed[n, Naturals], Typed[e, "false" == "true"]}, "falseElimination"["falseNotTrue"[e]]],
				Function[{Typed[n, Naturals], Typed[e, "false" == "true"]}, "falseElimination"["falseNotTrue"[e]]],
				Function[{Typed[t, Strings], Typed[e, "false" == "true"]}, "falseElimination"["falseNotTrue"[e]]],
				Function[{Typed[h, Strings], Typed[t, Strings], Typed[e, "false" == "true"]}, "falseElimination"["falseNotTrue"[e]]],
				x
			]
		],
		ForAll[{Typed[x, Atoms], Typed[name, Strings]},
			Implies["atomSameQ"[x, "symbolAtom"[name]] == "true", x == "symbolAtom"[name]]]
	]},

	Typed[
		Function[{Typed[x, Expressions], Typed[name, Strings]},
			InductiveRecursor[Expressions][
				Typed[y, Expressions] |-> Implies[SameQ[y, "atom"["symbolAtom"[name]]] == "true", y == "atom"["symbolAtom"[name]]],
				Typed[items, Expressions...] |-> True,
				Function[{Typed[a, Atoms], Typed[e, "atomSameQ"[a, "symbolAtom"[name]] == "true"]},
					"equalityCongruence"["atom", symbolAtomsEqual[a, name, e]]],
				Function[{Typed[h, Expressions], Typed[items, Expressions...],
					Typed[hr, Implies[SameQ[h, "atom"["symbolAtom"[name]]] == "true", h == "atom"["symbolAtom"[name]]]],
					Typed[ir, True], Typed[e, "false" == "true"]}, "falseElimination"["falseNotTrue"[e]]],
				"trueIntroduction",
				Function[{Typed[h, Expressions], Typed[items, Expressions...],
					Typed[hr, Implies[SameQ[h, "atom"["symbolAtom"[name]]] == "true", h == "atom"["symbolAtom"[name]]]],
					Typed[ir, True]}, "trueIntroduction"],
				x
			]
		],
		ForAll[{Typed[x, Expressions], Typed[name, Strings]}, Implies[SameQ[x, "atom"["symbolAtom"[name]]] == "true", x == "atom"["symbolAtom"[name]]]]
	]
	]]]]
], None, {}]]

(* If x tests equal to a symbol, an earlier rule may have kept a
   different copy of the symbol. In that branch substitute x for the
   symbol in the proposed answer. The other branch needs only
   reflexivity. Both equations are checked against the actual rule. *)
symbolMatchProof::usage = "symbolMatchProof[environment, statement, parameters, opened, id, type, right, test, body] uses the equality witnessed by a successful test against a quoted symbol."

symbolMatchProof[environment_, statement_, parameters_, opened_, id_, type_, right_, test_, body_] := Replace[test, {
	application[application[constantReference[HoldComplete[SameQ], {}], variable_freeVariable],
		other : application[constantReference[HoldComplete["atom"], {}],
			application[constantReference[HoldComplete["symbolAtom"], {}], label_]]] /;
				! FreeQ[right, variable] && FreeQ[label, _freeVariable] :> With[
		{context = opened["Context"], given = freshFreeVariable[], bool = coreBooleans[],
			expr = coreConstant[HoldComplete[Expressions]], yes = coreConstant[HoldComplete["true"]], no = coreConstant[HoldComplete["false"]]},
		{motive = makeLambda[extendContext[context, id, HoldComplete["answer"], bool, "Explicit"], {id},
			coreImplication[coreEquality[bool, test, freeVariable[id]], coreEquality[type, body, right]]],
		negativeCase = makeLambda[extendContext[context, given, HoldComplete["no"], coreEquality[bool, test, no], "Explicit"], {given},
			makeApplication[coreConstant[HoldComplete["equalityReflexivity"], {1}], {type, right}]],
		reversed = makeApplication[coreConstant[HoldComplete["equalitySymmetry"], {1}], {
			expr, variable, other, makeApplication[symbolComparisonProof[environment], {variable, label, freeVariable[given]}]
		}]},
		{positiveCase = makeLambda[extendContext[context, given, HoldComplete["yes"], coreEquality[bool, test, yes], "Explicit"], {given},
			makeApplication[coreConstant[HoldComplete["equalityCongruence"], {1, 1}], {
				expr, type, other, variable, makeLambda[context, {First[variable]}, right], reversed
			}]
		]},
		termProof[environment, statement, parameters, makeLambda[context, opened["VariableIds"],
			makeApplication[coreConstant[recursorName[HoldComplete[Booleans]], {0}], {
				motive, negativeCase, positiveCase, test, makeApplication[coreConstant[HoldComplete["equalityReflexivity"], {1}], {bool, test}]
			}]
		]]
	],
	_ -> None
}]

(* For an equation m[b] == r use the motive t |-> m[t] == r.
   When the true branch computes to r, try reflexivity for both.
   Otherwise the test may give an equality for the true branch. *)
constantMatchProof::usage = "constantMatchProof[environment, statement, parameters] tries to prove an equation on expressions by cases on a test in its left side."

constantMatchProof[environment_, statement_, parameters_List] := With[
	{opened = peelLeadingDataBinders[environment, <||>, statement], id = freshFreeVariable[]},
	{context = opened["Context"]},
	Replace[applicationSpine[opened["Body"]], {
		{constantReference[HoldComplete[Equal], {1}], {type_, left_, right_}} :>
			Replace[waitingMatch[environment, context, left, id, 12], {test_, body_} :> With[
				{motive = makeLambda[extendContext[context, id, HoldComplete["answer"], coreBooleans[], "Explicit"],
					{id}, coreEquality[type, body, right]],
				proof = makeApplication[coreConstant[HoldComplete["equalityReflexivity"], {1}], {type, right}]},
				If[withKernelCaches[definitionallyEqualQ[environment, context, body /. freeVariable[id] -> coreConstant[HoldComplete["true"]], right]],
					termProof[environment, statement, parameters, makeLambda[context, opened["VariableIds"],
						makeApplication[coreConstant[recursorName[HoldComplete[Booleans]], {0}], {motive, proof, proof, test}]
					]],
					symbolMatchProof[environment, statement, parameters, opened, id, type, right, test, body]
				]
			]],
		_ -> None
	}]
]

ifSplitProof::usage = "ifSplitProof[environment, statement, parameters, seconds] tries a proof by cases on a test or the decision of an open condition."

ifSplitProof[environment_, statement_, parameters_List, seconds_] /; MatchQ[expressionBinders[statement, 0], _Integer?Positive] := With[
	{proof = TimeConstrained[Quiet[catchKernelFailure[withKernelCaches[constantMatchProof[environment, statement, parameters]]]],
		Min[5, seconds], None]},
	proof /; MatchQ[proof, _TypeTheoryProof]
]

(* The statement split on the decision of an If whose condition it leaves open, as clampAtThree[x] <= 3 is where
   clampAtThree[x] := If[x <= 3, x, 3]. Each If[c, a, b] of the decision d that elaboration found for c is b where Not[c]
   holds and a where c does, and the whole prover proves each case, the first in half of the time. An application of a
   definition whose body is an If is unfolded first, so that the split meets its If; a case with another open condition
   is split again, three deep at most. The proof, checked by the kernel, is
   λ x ... InductiveRecursor[Decidable][c, λ t. S[t], λ h. case[x, ..., h], λ h. case[x, ..., h], d], where S[d] is the
   statement past its variables. *)
ifSplitProof[environment_, coreStatement_, universeParameters_List, timeLimit_] := With[
	{
		split = If[ $ifSplitDepth < 3 && constantDeclaredQ[environment, HoldComplete[Decidable]] && TrueQ[rulesSetting[environment, "Prop"]], openCondition[environment, coreStatement], None ],
		deadline = AbsoluteTime[] + timeLimit
	},
	If[ split === None,
		Failure["NoOpenCondition", <||>],
		With[{falseMinor = conditionCaseMinor[environment, split, HoldComplete["decidableFalse"], coreNegation[environment, split["Condition"]], universeParameters, timeLimit / 2]},
			If[ FailureQ[falseMinor],
				falseMinor,
				With[{trueMinor = conditionCaseMinor[environment, split, HoldComplete["decidableTrue"], split["Condition"], universeParameters, Max[deadline - AbsoluteTime[], 0.5]]},
					If[ FailureQ[trueMinor],
						trueMinor,
						termProof[environment, coreStatement, universeParameters, makeLambda[split["Context"], split["Variables"], makeApplication[
							recursorInto[environment, HoldComplete[Decidable], split["Context"], split["Body"]],
							{split["Condition"], decisionMotive[environment, split], falseMinor, trueMinor, split["Decision"]}
						]]]
					]
				]
			]
		]
	]
]

(* the depth of the splits on a condition the prover is in *)
$ifSplitDepth = 0

(* The statement opened at its variables, up to its first hypothesis, with each application of a definition whose body is
   an If unfolded, and its first If whose decision does not compute: <|"Context", "Variables", "Body", "Condition",
   "Decision"|>, or None where it has no such If *)
openCondition[environment_, statement_] := With[{opened = bindersOpened[statement, Function[{context, domain}, dataTypeQ[environment, context, domain]]]},
	With[{body = ifsExposed[environment, opened["Remainder"]]},
		Replace[
			(* the outermost such If, so that a branch without another If, as -1 of Which[x < 0, -1, x == 0, 0, True, 1],
			   is a case split no further *)
			Replace[
				SortBy[Position[body, term_application /; openIfQ[environment, opened["Context"], term], {0, Infinity}, Heads -> False], Length],
				{{position_, ___} :> Take[ifParts[Extract[body, position]], 2], {} -> None}
			],
			{condition_, decision_} :> <|"Context" -> opened["Context"], "Variables" -> opened["Variables"], "Body" -> body, "Condition" -> condition, "Decision" -> decision|>
		]
	]
]

(* the statement opened at its leading binders while test[context, domain] holds of the next: <|"Context", "Variables",
   "Remainder"|>. Its names are its own, since the pattern variables of a rule rewrite the parameters of a Function test
   that has the same names. *)
bindersOpened[statement_, test_] := Module[{openedContext = <||>, openedIds = {}, openedType = statement},
	While[MatchQ[openedType, dependentFunctionType[_, openedDomain_, _, _] /; test[openedContext, openedDomain]],
		Replace[openedType, dependentFunctionType[openedName_, openedDomain_, openedCodomain_, openedBinder_] :> With[{openedId = freshFreeVariable[]},
			openedContext = extendContext[openedContext, openedId, openedName, openedDomain, openedBinder];
			openedIds = Append[openedIds, openedId];
			openedType = instantiateBoundVariable[openedCodomain, freeVariable[openedId]]
		]]
	];
	<|"Context" -> openedContext, "Variables" -> openedIds, "Remainder" -> openedType|>
]

(* whether type is a type of data, no proposition *)
dataTypeQ[environment_, context_, type_] := MatchQ[Quiet[catchKernelFailure[sortLevel[environment, context, type]]], level : Except[_Failure] /; ! levelEquivalentQ[level, 0]]

(* term with each application of a definition whose body is an If, as clampAtThree[x], unfolded to that If. The heads of
   terms hold their arguments, so a replacement is evaluated as the rule matches, not where it is put. *)
ifsExposed[environment_, term_] := ReplaceAll[term, atom_application :> With[{exposed = exposedIf[environment, atom]}, exposed /; exposed =!= None]]

(* what an application of a definition unfolds to, one definition deep, where that has an If outside its binders, as
   1 + If[x <= 3, x, 3], or None; an If under a binder, in a recursion's step, is not the statement's to split. An
   application that holds an If already, as 0 <= If[x < 0, -1, 1] x, is left as it is: its unfolding has that If too,
   and would turn the integers' order and product into the pairs they are defined by, which the arithmetic does not read. *)
exposedIf[environment_, atom_] := If[
	looseBoundRange[atom] == 0 && FreeQ[atom, term_application /; ifParts[term] =!= None] && MatchQ[First[applicationSpine[atom]], constantReference[name_, _] /; name =!= HoldComplete[If] && ! MemberQ[$arithmeticHeads, name]],
	With[{once = Quiet[catchKernelFailure[unfoldedOnce[environment, atom]]]},
		If[ MemberQ[{once}, term_application /; ifParts[term] =!= None && looseBoundRange[term] == 0, {1, Infinity}], once, None ]
	],
	None
]

(* {condition, decision, a, b} of If[condition, a, b] by its decision, or None for a term that is no If *)
ifParts[application[application[application[application[application[constantReference[HoldComplete[If], _], _], condition_], decision_], a_], b_]] := {condition, decision, a, b}
ifParts[_] := None

(* whether term is an If whose decision is no decision computed, of a condition the statement leaves open *)
openIfQ[environment_, context_, term_] := Replace[ifParts[term], {
	{_, decision_, _, _} :> looseBoundRange[term] == 0 && ! decidedQ[Quiet[catchKernelFailure[weakHeadNormalForm[environment, context, decision]]]],
	None -> False
}]

decidedQ[decision_] := MatchQ[decision, _application] && MatchQ[First[applicationSpine[decision]], constantReference[HoldComplete["decidableFalse" | "decidableTrue"], _]]

(* term with each If whose decision is "decidableFalse"[c, h] or "decidableTrue"[c, h] computed to its branch *)
ifsComputed[term_] := ReplaceRepeated[term, atom_application :> With[{branch = decidedBranch[atom]}, branch /; branch =!= None]]

decidedBranch[term_] := Replace[ifParts[term], {
	{_, decision_, a_, _} /; MatchQ[decision, _application] && MatchQ[First[applicationSpine[decision]], constantReference[HoldComplete["decidableTrue"], _]] :> a,
	{_, decision_, _, b_} /; MatchQ[decision, _application] && MatchQ[First[applicationSpine[decision]], constantReference[HoldComplete["decidableFalse"], _]] :> b,
	_ -> None
}]

(* The minor premise of the decision's recursor for the constructor of a decision by the proof h of the hypothesis,
   Not[c] or c: λ h. p[x, ..., h], p the prover's proof of the case, the statement with the decision that constructor's
   and each If of it computed to its branch; a Failure where the prover finds none in the time *)
conditionCaseMinor[environment_, split_Association, constructor_HoldComplete, hypothesis_, universeParameters_List, timeLimit_] := With[
	{id = freshFreeVariable[]},
	With[
		{
			context = extendContext[split["Context"], id, HoldComplete["condition"], hypothesis, "Explicit"],
			case = ifsComputed[ReplaceAll[split["Body"], split["Decision"] -> makeApplication[coreConstant[constructor], {split["Condition"], freeVariable[id]}]]]
		},
		Replace[
			With[{caseStatement = makeDependentFunctionType[context, Append[split["Variables"], id], case]},
				Replace[
					Quiet[catchKernelFailure[refutedCaseProof[environment, caseStatement, universeParameters]]],
					_Failure :> Block[{$ifSplitDepth = $ifSplitDepth + 1}, enhancedProveCore[environment, caseStatement, universeParameters, timeLimit]]
				]
			],
			{
				proof_TypeTheoryProof :> makeLambda[context, {id}, makeApplication[completedProofTerm[proof], Map[freeVariable, Append[split["Variables"], id]]]],
				failure_ :> failure
			}
		]
	]
]

(* A case whose hypotheses contradict one another, as -x < 0 and x < 0 where both Ifs of absoluteValue[-x] ==
   absoluteValue[x] take their second branch, by False from them: the arithmetic of the integers or of the natural
   numbers derives it, a hypothesis that denies an order read as the reverse order. Tried before the whole prover, so that
   a case that cannot occur takes no share of the time; a Failure where the hypotheses do not contradict. *)
refutedCaseProof[environment_, coreStatement_, universeParameters_List] := With[
	{reversed = Replace[Quiet[catchKernelFailure[negatedOrdersReversed[environment, coreStatement]]], _Failure -> None]},
	With[{opened = bindersOpened[If[ reversed === None, coreStatement, reversed["Statement"] ], Function[{context, domain}, True]]},
		With[{refutation = hypothesesRefutation[environment, makeDependentFunctionType[opened["Context"], opened["Variables"], coreFalse[]], universeParameters]},
			If[ ! MatchQ[refutation, _TypeTheoryProof],
				Failure["NoContradiction", <||>],
				With[
					{term = makeLambda[opened["Context"], opened["Variables"], makeApplication[coreConstant[HoldComplete["falseElimination"]], {
						opened["Remainder"],
						makeApplication[completedProofTerm[refutation], Map[freeVariable, opened["Variables"]]]
					}]]},
					termProof[environment, coreStatement, universeParameters, If[ reversed === None, term, reversed["Proof"][term] ]]
				]
			]
		]
	]
]

(* the proof of a statement whose conclusion is False by the linear arithmetic of the integers' orders or of the natural
   numbers' among its hypotheses, checked by the kernel, or a Failure *)
hypothesesRefutation[environment_, falseStatement_, universeParameters_List] := With[
	{state = introduceAll[newProofState[environment, falseStatement, universeParameters]]},
	verifyProofInKernel[environment, falseStatement, universeParameters, Replace[
		Quiet[catchKernelFailure[proveIntegerLinearInState[state]]],
		_Failure :> Quiet[catchKernelFailure[TypeTheoryTactic["LinearArithmetic"][state]]]
	]]
]

(* λ t. S[t], the statement past its variables with the decision a variable t of Decidable[c] *)
decisionMotive[environment_, split_Association] := With[{id = freshFreeVariable[]},
	makeLambda[
		extendContext[split["Context"], id, HoldComplete["decision"], makeApplication[coreConstant[HoldComplete[Decidable]], {split["Condition"]}], "Explicit"],
		{id},
		ReplaceAll[split["Body"], split["Decision"] -> freeVariable[id]]
	]
]

(* the recursor of an inductive type with no universe parameters, Decidable, Or or False, into the sort of the type *)
recursorInto[environment_, inductive_HoldComplete, context_, type_] := With[{name = recursorName[inductive]},
	coreConstant[name, If[ TrueQ[constantRecord[environment, name]["EliminationUniverse"]], {sortLevel[environment, context, type]}, {} ]]
]

(* The statement with each hypothesis that denies an order, Not[a <= b] or Not[a < b], as the reverse order, b < a or
   b <= a, which the arithmetic uses: the reverse is the disjunct that the hypothesis does not deny of a theorem of the
   order's totality the environment declares, "lessEqualTotality" of the natural numbers, m <= n || n < m.
   <|"Statement", "Proof" -> the function from a proof term of it to one of the statement|>, or None where no hypothesis
   is so. *)
negatedOrdersReversed[environment_, statement_] := With[{opened = bindersOpened[statement, Function[{context, domain}, True]]},
	With[
		{
			reversals = Association[MapIndexed[
				Function[{id, position}, id -> If[
					FreeQ[{Map[Function[later, opened["Context"][later]["Type"]], Drop[opened["Variables"], First[position]]], opened["Remainder"]}, freeVariable[id]],
					orderReversal[environment, opened["Context"], id],
					None
				]],
				opened["Variables"]
			]]
		},
		If[ AllTrue[Values[reversals], MatchQ[None]],
			None,
			<|
				"Statement" -> makeDependentFunctionType[
					Association[KeyValueMap[Function[{id, entry}, id -> Replace[reversals[id], {None -> entry, reversal_ :> Append[entry, "Type" -> reversal["Type"]]}]], opened["Context"]]],
					opened["Variables"],
					opened["Remainder"]
				],
				"Proof" -> Function[term, makeLambda[opened["Context"], opened["Variables"], makeApplication[
					term,
					Map[Function[id, Replace[reversals[id], {None :> freeVariable[id], reversal_ :> reversal["Proof"]}]], opened["Variables"]]
				]]]
			|>
		]
	]
]

(* <|"Type" -> the reverse order, "Proof" -> its proof from the hypothesis id|> where the hypothesis id of the context
   denies an order that a disjunct of a totality theorem is, as written or one definition deep, as x >= 0 of the
   integers is 0 <= x, or None. The proof eliminates the totality's instance: the disjunct denied gives False with the
   hypothesis, the other is the reverse order. *)
orderReversal[environment_, context_, id_] := Replace[context[id]["Type"], {
	application[constantReference[HoldComplete[Not], _], written_application] :> FirstCase[
		Tuples[{
			Select[$totalityTheorems, Function[name, constantDeclaredQ[environment, name]]],
			DeleteDuplicates[{written, Quiet[catchKernelFailure[unfoldedOnce[environment, written]]]}]
		}],
		{name_, denied : application[application[_, left_], right_]} :> With[
			{
				instance = SelectFirst[
					Map[Function[arguments, {arguments, totalityInstance[environment, name, arguments]}], {{left, right}, {right, left}}],
					Function[candidate, MatchQ[Last[candidate], {denied, _} | {_, denied}]],
					None
				]
			},
			reversalProof[environment, context, id, makeApplication[coreConstant[name], First[instance]], Last[instance], denied] /; instance =!= None
		],
		None
	],
	_ -> None
}]

(* the theorems of the totality of an order, ForAll[{m, n}, m <= n || n < m], of the natural numbers and of the integers *)
$totalityTheorems = {HoldComplete["lessEqualTotality"], HoldComplete["integerLessEqualTotality"]}

(* {left, right} of the disjunction a totality theorem states of the arguments, or None *)
totalityInstance[environment_, name_HoldComplete, {first_, second_}] := Replace[
	constantRecord[environment, name]["Type"],
	{
		dependentFunctionType[_, _, dependentFunctionType[_, _, body_, _], _] :> Replace[
			instantiateBoundVariable[instantiateBoundVariable[body, second], first],
			{application[application[constantReference[HoldComplete[Or], _], left_], right_] :> {left, right}, _ -> None}
		],
		_ -> None
	}
]

(* <|"Type", "Proof"|> of the disjunct of the totality other than the one denied, by the elimination of the totality's
   proof: the minor of the disjunct denied is False by the hypothesis, eliminated; the other is the disjunct itself *)
reversalProof[environment_, context_, id_, totality_, {left_, right_}, denied_] := With[
	{
		reverse = If[ left === denied, right, left ],
		disjunction = makeApplication[coreConstant[HoldComplete[Or]], {left, right}],
		branch = freshFreeVariable[],
		falsity = freshFreeVariable[]
	},
	With[
		{
			minor = Function[disjunct, With[{branchContext = extendContext[context, branch, HoldComplete["disjunct"], disjunct, "Explicit"]},
				makeLambda[branchContext, {branch}, If[
					disjunct === denied,
					makeApplication[recursorInto[environment, HoldComplete[False], context, reverse], {
						makeLambda[extendContext[branchContext, falsity, HoldComplete["falsity"], coreFalse[], "Explicit"], {falsity}, reverse],
						makeApplication[freeVariable[id], {freeVariable[branch]}]
					}],
					freeVariable[branch]
				]]
			]]
		},
		<|
			"Type" -> reverse,
			"Proof" -> makeApplication[recursorInto[environment, HoldComplete[Or], context, reverse], {
				left,
				right,
				With[{whole = freshFreeVariable[]}, makeLambda[extendContext[context, whole, HoldComplete["disjunction"], disjunction, "Explicit"], {whole}, reverse]],
				minor[left],
				minor[right],
				totality
			}]
		|>
	]
]

(* An equation a == b under orders, as the cases of an If give, proved as the two orders a <= b and b <= a by a
   theorem of the order's antisymmetry the environment declares, x <= y \[Implies] y <= x \[Implies] x == y of the
   natural numbers, the integers or the rationals: the arithmetic proves orders of the integers that follow from the
   hypotheses, -x <= x where 0 <= -x and 0 <= x, but not the equation. Each order has the whole prover in half of the
   time; the orders' own proofs try no antisymmetry again. Each side is arithmetic, as the arithmetic decides orders of
   such terms: that Mod[Binomial[p, k + 1], p] is at most 0 is the equation Mod[Binomial[p, k + 1], p] == 0 again,
   whose two orders took 12 s of the 48 s slice of that step of Fermat's little theorem at TimeConstraint -> 120 on
   wl-build4, and the theorems that prove it ran out. A Failure where the statement is no such equation or an order is
   not proved. *)
antisymmetryProof[environment_, coreStatement_, universeParameters_List, timeLimit_] := With[
	{
		opened = bindersOpened[coreStatement, Function[{context, domain}, True]],
		deadline = AbsoluteTime[] + timeLimit
	},
	With[
		{
			instance = If[ $antisymmetryDepth == 0 && AnyTrue[Values[opened["Context"]], Function[entry, orderQ[environment, entry["Type"]]]],
				Replace[opened["Remainder"], {
					equation : application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] /; arithmeticSideQ[left] && arithmeticSideQ[right] :> SelectFirst[
						Map[
							Function[name, Prepend[Replace[antisymmetryInstance[environment, name, {left, right}], None -> {None, None, None}], name]],
							Select[$antisymmetryTheorems, Function[name, constantDeclaredQ[environment, name]]]
						],
						Function[candidate, Last[candidate] === equation],
						None
					],
					_ -> None
				}],
				None
			]
		},
		If[ instance === None,
			Failure["NoOrderedEquation", <||>],
			With[{orders = Map[Function[order, makeDependentFunctionType[opened["Context"], opened["Variables"], order]], Take[instance, {2, 3}]]},
				With[{one = Block[{$antisymmetryDepth = 1}, enhancedProveCore[environment, First[orders], universeParameters, timeLimit / 2]]},
					If[ ! MatchQ[one, _TypeTheoryProof],
						Failure["OrderNotProved", <||>],
						With[{other = Block[{$antisymmetryDepth = 1}, enhancedProveCore[environment, Last[orders], universeParameters, Max[deadline - AbsoluteTime[], 0.5]]]},
							If[ ! MatchQ[other, _TypeTheoryProof],
								Failure["OrderNotProved", <||>],
								termProof[environment, coreStatement, universeParameters, makeLambda[opened["Context"], opened["Variables"], makeApplication[
									coreConstant[First[instance]],
									Join[
										Extract[opened["Remainder"], {{1, 2}, {2}}],
										Map[Function[proof, makeApplication[completedProofTerm[proof], Map[freeVariable, opened["Variables"]]]], {one, other}]
									]
								]]]
							]
						]
					]
				]
			]
		]
	]
]

(* whether a term's constants are all arithmetic, the operations of the natural numbers, the integers and the
   rationals and their literals and casts *)
arithmeticSideQ[term_] := AllTrue[
	Cases[term, constantReference[name_, _] :> name, {0, Infinity}],
	Function[name, MatchQ[name, HoldComplete[Plus | Times | Power | Subtract | Minus]] || numericOperationHeadQ[name]]
]

(* whether type is an order of numbers, as written or one definition deep, as x >= 0 of the integers is 0 <= x *)
orderQ[environment_, type_] := AnyTrue[
	DeleteDuplicates[{type, Quiet[catchKernelFailure[unfoldedOnce[environment, type]]]}],
	Function[form, MatchQ[form, application[application[constantReference[HoldComplete[LessEqual | Less | "integerLessEqual" | "integerLess" | "rationalLessEqual" | "rationalLess"], _], _], _]]]
]

(* 1 inside the proof of an order for an equation, which tries no antisymmetry again *)
$antisymmetryDepth = 0

(* the theorems of the antisymmetry of an order, ForAll[{x, y}, Implies[x <= y, Implies[y <= x, x == y]]], of the
   natural numbers, the integers and the rationals *)
$antisymmetryTheorems = {HoldComplete["lessEqualAntisymmetry"], HoldComplete["integerLessEqualAntisymmetry"], HoldComplete["rationalLessEqualAntisymmetry"]}

(* {a <= b, b <= a, a == b} that an antisymmetry theorem states of the arguments {a, b}, or None *)
antisymmetryInstance[environment_, name_HoldComplete, {first_, second_}] := Replace[
	constantRecord[environment, name]["Type"],
	{
		dependentFunctionType[_, _, dependentFunctionType[_, _, body_, _], _] :> Replace[
			instantiateBoundVariable[instantiateBoundVariable[body, second], first],
			{dependentFunctionType[_, one_, dependentFunctionType[_, other_, conclusion_, _], _] /; looseBoundRange[other] == 0 && looseBoundRange[conclusion] == 0 :> {one, other, conclusion}, _ -> None}
		],
		_ -> None
	}
]

(* A path of zero remainders gives a divisibility proof without case
   splits on the divisors. Only the natural number operations have
   these names. Keep the expressions themselves as the vertices. *)
divisibilityEndpoints::usage = "divisibilityEndpoints[statement] gives the dividend and divisor of a divisibility or a zero remainder, or None."

divisibilityEndpoints[application[application[constantReference[HoldComplete[Divisible], {}], n_], d_]] := {n, d}
divisibilityEndpoints[application[application[application[constantReference[HoldComplete[Equal], _], _],
	application[application[constantReference[HoldComplete[Mod], {}], n_], d_]], naturalLiteral[0]]] := {n, d}
divisibilityEndpoints[_] := None

(* If x is divisible by y, the division identity reads x = y q + 0,
   with q the quotient of x by y. If y is divisible by d so is y q.
   Transport the equality Mod[y q, d] = 0 along x = y q. *)
divisibilityStep::usage = "divisibilityStep[context, x, y, d, first, second] joins proofs that y divides x and d divides y."

divisibilityStep[context_, x_, y_, d_, first_, second_] := With[
	{
		zero = Construct[naturalLiteral, 0],
		quotient = makeApplication[coreConstant[HoldComplete[Quotient]], {x, y}],
		remainder = makeApplication[coreConstant[HoldComplete[Mod]], {x, y}],
		id = freshFreeVariable[]
	},
	{
		multiple = coreNaturalTimes[y, quotient],
		reduce = makeLambda[extendContext[context, id, HoldComplete["value"], coreNaturals[], "Explicit"], {id},
			makeApplication[coreConstant[HoldComplete[Mod]], {freeVariable[id], d}]]
	},
	{expanded = makeApplication[coreConstant[HoldComplete["equalityTransitivity"], {1}], {
		coreNaturals[], x, coreNaturalPlus[multiple, remainder], multiple,
		makeApplication[coreConstant[HoldComplete["divisionIdentity"]], {x, y}],
		makeApplication[coreConstant[HoldComplete["equalityCongruence"], {1, 1}], {
			coreNaturals[], coreNaturals[], remainder, zero, makeApplication[coreConstant[HoldComplete[Plus]], {multiple}], first
		}]
	}]},
	makeApplication[coreConstant[HoldComplete["equalityTransitivity"], {1}], {
		coreNaturals[],
		makeApplication[coreConstant[HoldComplete[Mod]], {x, d}],
		makeApplication[coreConstant[HoldComplete[Mod]], {multiple, d}],
		zero,
		makeApplication[coreConstant[HoldComplete["equalityCongruence"], {1, 1}], {
			coreNaturals[], coreNaturals[], x, multiple, reduce, expanded
		}],
		makeApplication[coreConstant[HoldComplete["divisibleMultiple"]], {y, d, quotient, second}]
	}]
]

(* Starting at the divisor, keep one proof per dividend. Each pass
   either reaches a new dividend or ends the search, even on a cycle. *)
divisibilityPath::usage = "divisibilityPath[context, parts, endpoints] joins the hypotheses along a path to the required dividend, or gives None."

divisibilityPath[context_, parts_List, {target_, divisor_}] := Module[
	{known = <||>, changed = True, edges},
	edges = Cases[Map[Function[part, {divisibilityEndpoints[First[part]], Last[part]}], parts], {_List, _}];
	While[changed && ! KeyExistsQ[known, target],
		changed = False;
		Scan[Function[edge, With[{x = First[First[edge]], y = Last[First[edge]]},
			If[! KeyExistsQ[known, x] && (y === divisor || KeyExistsQ[known, y]),
				known[x] = If[y === divisor, Last[edge], divisibilityStep[context, x, y, divisor, Last[edge], known[y]]];
				changed = True
			]
		]], edges]
	];
	Lookup[known, target, None]
]
divisibilityPath[_, _, None] := None

(* Try a direct proof from the conjuncts before generating instances
   of the environment's other theorems. *)
projectedFactsProof::usage = "projectedFactsProof[environment, statement, parameters, telescope, parts] tries an order argument or a chain of natural divisibilities from the hypotheses."

projectedFactsProof[environment_, statement_, parameters_List, telescope_, parts_List] := With[
	{context = telescope["Context"], order = telescope["Order"]},
	Replace[Replace[telescope["Target"], {
		target : application[application[constantReference[HoldComplete[Or], _], left_], right_] /; parts =!= {} :>
			alternativesByOrder[environment, context, parts, target, left, right],
		constantReference[HoldComplete[False], _] /; Length[parts] >= 2 && Length[parts] <= 24 :>
			contradictoryParts[environment, context, Select[order, Function[id, ! MemberQ[telescope["HypothesisIds"], id]]], parts, parameters],
		goal_ /; $saturationPremises === All && 2 <= Length[parts] <= 24 :>
			divisibilityPath[context, parts, divisibilityEndpoints[goal]],
		_ -> None
	}], {
		None -> Failure["NoProjectedFact", <||>],
		term_ :> termProof[environment, statement, parameters, makeLambda[context, order, term]]
	}]
]

(* Keep the operands intact. A user definition may hide a comparison, and
   the order written with > is the reverse of the one with <. *)
comparisonSides::usage = "comparisonSides[environment, atom] gives the canonical head and sides of an order written directly or one definition deep."

comparisonSides[environment_, atom_] := Replace[writtenComparison[atom], None /; MatchQ[atom, _application] :>
	writtenComparison[Quiet[catchKernelFailure[unfoldedOnce[environment, atom]]]]
]

writtenComparison::usage = "writtenComparison[atom] gives the two sides from smaller to larger, or None."

writtenComparison[application[application[constantReference[head : HoldComplete[Less | LessEqual | "integerLess" | "integerLessEqual"], _], x_], y_]] :=
	{head, x, y}
writtenComparison[application[application[constantReference[HoldComplete[Greater], _], x_], y_]] := {HoldComplete[Less], y, x}
writtenComparison[application[application[constantReference[HoldComplete[GreaterEqual], _], x_], y_]] := {HoldComplete[LessEqual], y, x}
writtenComparison[application[application[constantReference[HoldComplete["integerGreater"], _], x_], y_]] := {HoldComplete["integerLess"], y, x}
writtenComparison[application[application[constantReference[HoldComplete["integerGreaterEqual"], _], x_], y_]] := {HoldComplete["integerLessEqual"], y, x}
writtenComparison[_] := None

(* Projecting a conjunction can expose both a proposition and its negation.
   Otherwise compare the two orders x < y and y < x or y <= x by arithmetic.
   Do not ask arithmetic to expand any other premise. *)
contradictoryParts::usage = "contradictoryParts[environment, context, variables, parts, parameters] gives a proof of False from the parts of a conjunction."

contradictoryParts[environment_, context_, variables_List, parts_List, parameters_] := Replace[
	FirstCase[parts, {application[constantReference[HoldComplete[Not], _], denied_], denial_} /; MemberQ[parts, {denied, _}] :>
		makeApplication[denial, {Last[FirstCase[parts, {denied, _}]]}], None],
	None :> With[
		{orders = Map[Function[pair, {comparisonSides[environment, First[pair]], Last[pair]}], parts]},
		FirstCase[orders,
			{{strict : HoldComplete[Less | "integerLess"], a_, b_}, first_} :> With[
				{weak = If[strict === HoldComplete[Less], HoldComplete[LessEqual], HoldComplete["integerLessEqual"]]},
				{reverse = FirstCase[orders, {{strict | weak, b, a}, _}, None]},
				opposedOrderTerm[environment, context, variables, parameters, {strict, a, b, first}, reverse] /; reverse =!= None
			],
			None
		]
	]
]

opposedOrderTerm::usage = "opposedOrderTerm[environment, context, variables, parameters, first, second] applies the linear refutation of two opposing orders to their proofs."

opposedOrderTerm[environment_, context_, variables_, parameters_, {head_, a_, b_, first_}, {{other_, _, _}, second_}] := With[
	{one = makeApplication[coreConstant[head], {a, b}], two = makeApplication[coreConstant[other], {b, a}]},
	{goal = makeDependentFunctionType[context, variables, coreImplication[one, coreImplication[two, coreFalse[]]]]},
	Replace[hypothesesRefutation[environment, goal, parameters], {
		proof_TypeTheoryProof :> makeApplication[completedProofTerm[proof], Join[Map[freeVariable, variables], {first, second}]],
		_ -> None
	}]
]

(* If x and y differ, x < y or y < x. Apply totality twice. In the case
   x <= y and y <= x, antisymmetry contradicts the named disequality. *)
alternativesByOrder::usage = "alternativesByOrder[environment, context, parts, target, left, right] proves a disjunction of opposite strict orders from a disequality."

alternativesByOrder[environment_, context_, parts_, target_, left_, right_] := Replace[
	{comparisonSides[environment, left], comparisonSides[environment, right]}, {
		{{strict : HoldComplete[Less | "integerLess"], a_, b_}, {other_, b_, a_}} /; strict === other :> With[
			{total = If[strict === HoldComplete[Less], HoldComplete["lessEqualTotality"], HoldComplete["integerLessEqualTotality"]],
			 anti = If[strict === HoldComplete[Less], HoldComplete["lessEqualAntisymmetry"], HoldComplete["integerLessEqualAntisymmetry"]]},
			If[constantDeclaredQ[environment, total] && constantDeclaredQ[environment, anti],
				With[{equation = Last[antisymmetryInstance[environment, anti, {a, b}], None],
					  reverse = Last[antisymmetryInstance[environment, anti, {b, a}], None]},
					FirstCase[Replace[parts, {
						{comparison : application[application[application[constantReference[HoldComplete[Unequal], _], _], _], _], proof_} :>
							{unfoldedOnce[environment, comparison], proof}
					}, {1}],
						{application[constantReference[HoldComplete[Not], _], denied : (equation | reverse)], denial_} :>
							eliminateOrder[environment, context, target, total, {a, b},
								Function[forward, eliminateOrder[environment, context, target, total, {b, a},
									Function[backward, With[
										{equality = makeApplication[coreConstant[anti], If[denied === equation,
											{a, b, forward, backward}, {b, a, backward, forward}]]},
										makeApplication[coreConstant[HoldComplete["falseElimination"]], {target, makeApplication[denial, {equality}]}]
									]],
									Function[smaller, makeApplication[coreConstant[HoldComplete["orIntroductionLeft"]], {left, right, smaller}]]
								]],
								Function[larger, makeApplication[coreConstant[HoldComplete["orIntroductionRight"]], {left, right, larger}]]
							],
						None
					]
				], None
			]
		],
		_ -> None
	}
]

eliminateOrder::usage = "eliminateOrder[environment, context, target, theorem, arguments, onWeak, onStrict] builds the proof of target by the two cases of totality."

eliminateOrder[environment_, context_, target_, theorem_, arguments_, onWeak_, onStrict_] := Replace[
	totalityInstance[environment, theorem, arguments], {
		{weak_, strict_} :> With[
			{whole = freshFreeVariable[], disjunction = makeApplication[coreConstant[HoldComplete[Or]], {weak, strict}],
			 minor = Function[{proposition, body}, With[{id = freshFreeVariable[]},
				makeLambda[extendContext[context, id, HoldComplete["case"], proposition, "Explicit"], {id}, body[freeVariable[id]]]
			 ]]},
			makeApplication[recursorInto[environment, HoldComplete[Or], context, target], {
				weak, strict, makeLambda[extendContext[context, whole, HoldComplete["order"], disjunction, "Explicit"], {whole}, target],
				minor[weak, onWeak], minor[strict, onStrict], makeApplication[coreConstant[theorem], arguments]
			}]
		],
		_ -> None
	}
]

(* True inside the prover's run on a statement with its predicates unfolded, which unfolds nothing again *)
$predicatesUnfolded = False

(* The search runs where the equations by which the statement's definitions recurse are theorems, so that the tactics
   and the saturation alike rewrite with them, as with squares[n + 1] == squares[n] + (n + 1)^2 of a definition by Sum;
   the proof found has their proofs in place of their names and is checked again in the environment, which does not
   declare them. Read once for the whole search, its nested searches included. *)
$definitionEquationsRead = False

enhancedProveCore[environment_, coreStatement_, universeParameters_List, timeLimit_ : 5] /; ! $definitionEquationsRead := With[
	(* first the statement with the vocabulary's names in place of the user's definitions equal to them by computation,
	   whose search enters here again and finds no synonym *)
	{synonyms = Quiet[catchKernelFailure[librarySynonyms[environment, coreStatement]]]},
	If[ ListQ[synonyms] && synonyms =!= {},
		Replace[
			enhancedProveCore[environment, ReplaceAll[coreStatement, synonyms], universeParameters, timeLimit],
			proof_TypeTheoryProof :> convertedProof[environment, coreStatement, universeParameters, proof]
		],
		Block[{$definitionEquationsRead = True},
			With[{equations = definitionEquationTheorems[environment, coreStatement]},
				With[{extended = If[ equations === {}, None, Quiet[TypeTheoryEnvironment[environment, Map[Function[equation, equation["Declaration"]], equations]]]]},
					If[ ! environmentQ[extended],
						enhancedProveCore[environment, coreStatement, universeParameters, timeLimit],
						lemmasFirstProof[environment, extended, coreStatement, universeParameters, equations, AbsoluteTime[] + timeLimit]
					]
				]
			]
		]
	]
]

(* A statement with a hypothesis that denies an order is proved with the reverse order in its place, which the arithmetic
   uses, Not[x <= 3] as 3 < x, a case of an If among them; the proof of the statement gives the reverse order by the
   order's totality *)
enhancedProveCore[environment_, coreStatement_, universeParameters_List, timeLimit_ : 5] /; $definitionEquationsRead := With[
	{reversed = Replace[Quiet[catchKernelFailure[negatedOrdersReversed[environment, coreStatement]]], _Failure -> None]},
	Replace[
		enhancedProveCore[environment, reversed["Statement"], universeParameters, timeLimit],
		proof_TypeTheoryProof :> termProof[environment, coreStatement, universeParameters, reversed["Proof"][completedProofTerm[proof]]]
	] /; reversed =!= None
]

(* The lemmas a definition's values suggest, d c[n] == P[n] or 1 <= c[n], each proved with the definition's equations in
   an equal part of half of the time, and then the search in the environment with the equations and the proved lemmas as
   theorems, in the time left; the proof found has their proofs, the equations' proofs in them, in place of their names.
   The lemmas come first, so that the time goes to them and to one search with them, not to a search without them that
   fails first: on 4 CPUs the search with the equations alone took the whole share of 4 cubes[n] == (2 triangle[n])^2,
   which the closed form of triangle[n] proves, and left the lemma no time. *)
lemmasFirstProof[environment_, extended_, coreStatement_, universeParameters_List, equations_List, deadline_] := With[
	{lemmas = With[{conjectures = statementConjectures[extended, coreStatement]},
		If[ conjectures === {},
			{},
			conjecturedTheorems[
				extended,
				conjectures,
				Function[conjectured, conjectureProof[extended, conjectured, Min[(deadline - AbsoluteTime[]) / (2 Length[conjectures]), budgetScaled[2]]]],
				Function[term, ReplaceAll[term, Map[Function[equation, constantReference[equation["Name"], _] -> equation["Term"]], equations]]]
			]
		]
	]},
	With[
		{
			strengthened = If[ lemmas === {}, extended, Quiet[TypeTheoryEnvironment[extended, Map[Function[lemma, lemma["Declaration"]], lemmas]]] ],
			(* the most values before that a definition of the statement recurses on, 1 for none *)
			order = Max[1, Lookup[equations, "Order", 1]]
		},
		With[{searched = If[ environmentQ[strengthened], strengthened, extended ]},
			Replace[
				(* the search in half of the time where a definition recurses on several values before, the statement's
				   consecutive instances in the rest *)
				Replace[enhancedProveCore[searched, coreStatement, universeParameters, Max[If[ order > 1, (deadline - AbsoluteTime[]) / 2, deadline - AbsoluteTime[] ], 0.5]], {
					failure : Except[_TypeTheoryProof] /; order > 1 && universeParameters === {} :>
						Replace[consecutiveInstancesProof[searched, coreStatement, universeParameters, order, deadline], _Failure :> failure]
				}],
				{
					proof_TypeTheoryProof :> equationsInlinedProof[environment, coreStatement, universeParameters, proof, If[ environmentQ[strengthened], Join[equations, lemmas], equations ]],
					failure_ :> failure
				}
			]
		]
	]
]

(* Where a definition the statement applies recurses on the k values before, as the Fibonacci numbers on two: the
   statement of its first natural number n strengthened to its instances at n, ..., n + w - 1, for w = 2, ..., k in turn,
   each in an equal part of the time left, and proved so by induction on n; the statement is the first of the instances.
   The step of tribonacci[n] <= tribonacci[n + 1] needs tribonacci[m + 3], which the instance at m + 2 has and the one at
   m + 1 has not. A Failure where no width proves it. *)
consecutiveInstancesProof[environment_, coreStatement_, universeParameters_List, order_Integer, deadline_] := With[
	{opened = naturalOpened[environment, coreStatement]},
	If[ opened === None || ! constantDeclaredQ[environment, HoldComplete["andEliminationLeft"]],
		Failure["NoConsecutiveInstances", <||>],
		firstClosedState[Map[
			Function[width, Function[consecutiveInstancesOfWidth[environment, coreStatement, universeParameters, opened, width, Max[(deadline - AbsoluteTime[]) / (order + 1 - width), 0.5]]]],
			Range[2, order]
		]]
	]
]

(* the statement as its instances at n, ..., n + width - 1, proved in the time, and the statement by the first of them,
   λ x ... n. "andEliminationLeft"[R[n], R[n + 1] ∧ ..., s[x, ..., n]], checked by the kernel *)
consecutiveInstancesOfWidth[environment_, coreStatement_, universeParameters_List, opened_Association, width_Integer, timeLimit_] := With[
	{
		instances = Table[
			ReplaceAll[opened["Remainder"], freeVariable[opened["Variable"]] -> If[ offset === 0, freeVariable[opened["Variable"]], coreNaturalPlus[freeVariable[opened["Variable"]], naturalLiteral[offset]] ]],
			{offset, 0, width - 1}
		],
		conjunctionOf = Function[parts, Fold[Function[{right, left}, coreConjunction[left, right]], Reverse[parts]]]
	},
	Replace[
		enhancedProveCore[environment, makeDependentFunctionType[opened["Context"], opened["Variables"], conjunctionOf[instances]], universeParameters, timeLimit],
		{
			proof_TypeTheoryProof :> Quiet[catchKernelFailure[restatedProof[
				environment,
				coreStatement,
				makeLambda[opened["Context"], opened["Variables"], makeApplication[
					coreConstant[HoldComplete["andEliminationLeft"]],
					{First[instances], conjunctionOf[Rest[instances]], makeApplication[completedProofTerm[proof], Map[freeVariable, opened["Variables"]]]}
				]]
			]]],
			failure_ :> failure
		}
	]
]

(* the statement opened up to its first variable of the natural numbers, n: <|"Context", "Variables" -> the variables
   up to n, "Variable" -> n, "Remainder" -> the statement after n|>, or None where it has none *)
naturalOpened[environment_, statement_] := Module[{context = <||>, ids = {}, type = statement, found = None},
	While[found === None && MatchQ[type, _dependentFunctionType],
		Replace[type, dependentFunctionType[name_, domain_, codomain_, binder_] :> With[{id = freshFreeVariable[]},
			context = extendContext[context, id, name, domain, binder];
			ids = Append[ids, id];
			If[ naturalNumberTypeQ[environment, context, domain], found = id ];
			type = instantiateBoundVariable[codomain, freeVariable[id]]
		]]
	];
	If[ found === None, None, <|"Context" -> context, "Variables" -> ids, "Variable" -> found, "Remainder" -> type|> ]
]

(* A conjecture about a definition by recursion, of every natural number n, by induction on n with the definition's
   equations, as such a lemma is proved; a Failure where induction does not prove it in the time. The whole search would
   try the environment's theorems first, which took 2 triangle[n] == n^2 + n longer on a slow machine than induction. *)
conjectureProof[environment_, conjectured_, timeLimit_] := TimeConstrained[
	verifyProofInKernel[environment, conjectured, {}, Quiet @ catchKernelFailure[tryInductionProof[newProofState[environment, conjectured, {}]]]],
	timeLimit,
	Failure["TimedOut", <||>]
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

			(* 1. The cases of an If whose condition the statement leaves open, as clampAtThree[x] <= 3 has where
			   clampAtThree[x] := If[x <= 3, x, 3]: 3 <= 3 where 3 < x, x <= 3 where x <= 3. It comes first, in three
			   quarters of the time, since nothing else computes such an If, the portfolio neither, which took a second of each
			   case's share two splits deep, as absoluteValue[-x] == absoluteValue[x] has them; each case has the whole prover.
			   It fails at once where the statement has no such If. *)
			result = Quiet @ catchKernelFailure[ifSplitProof[environment, coreStatement, universeParameters, Max[0.5, 3 (timeLimit - (AbsoluteTime[] - started)) / 4]]];
			If[! FailureQ[result], result,

			(* 1a. Standard portfolio *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][state]]];
			If[! FailureQ[result], result,

			(* 1a2. An equation under orders as its two orders, by the order's antisymmetry, as a case of an If has -x == x
			   where 0 <= -x and 0 <= x; in half of the time left, as the cases of an If need it two splits deep, and at once a
			   Failure where the statement is no equation of an ordered type under a hypothesis that is an order *)
			result = Quiet @ catchKernelFailure[antisymmetryProof[environment, coreStatement, universeParameters, Max[0.5, (timeLimit - (AbsoluteTime[] - started)) / 2]]];
			If[! FailureQ[result], result,

			(* 1b. Instances of the environment's theorems at the statement's subterms as further hypotheses; it fails at
			   once where no theorem's conclusion applies a head of the statement *)
			result = Quiet @ catchKernelFailure[Block[{$saturationLocalLemmas = False}, lemmaSaturationProof[environment, coreStatement, universeParameters]]];
			If[! FailureQ[result], result,

			(* 1c. A first-order prover's proof of an equation from the hypotheses' equations and the environment's that SInE
			   selects for it, replayed step by step and checked (the tactic "FindProof"), in a quarter of the time left: the
			   prover completes unoriented equations, as associativity and commutativity, and finds instances at terms the
			   goal does not show, which the saturation's patterns cannot. Where THVMLink's clausal prover runs
			   (clausalProver), an equation the equational route does not prove goes to it next, with the hypotheses that are
			   no equations, each route given the time constraint, so each has an eighth. Only for an equation of a type that
			   is no number type (firstOrderEquationQ) *)
			result = If[ firstOrderEquationQ[environment, coreStatement],
				verifyProofInKernel[environment, coreStatement, universeParameters,
					Quiet @ catchKernelFailure[TypeTheoryTactic["FindProof", TimeConstraint -> Max[0.5, (timeLimit - (AbsoluteTime[] - started)) / If[clausalProver[] === None, 4, 8]]][state]]
				],
				Failure["NoFirstOrderEquation", <||>]
			];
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

			(* 4b. Variables bounded by closed terms split into their values, as AllTrue over a Range reads *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[boundedCasesProof[state]]];
			If[! FailureQ[result], result,

			(* 5. Induction on a list or on natural numbers *)
			result = verifyProofInKernel[environment, coreStatement, universeParameters, Quiet @ catchKernelFailure[tryInductionProof[state]]];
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
			]]]]]]]]]]]]]]]
		],
		timeLimit,
		proofTimedOut[timeLimit]
	],
	If[ AbsoluteTime[] - started >= 0.95 * timeLimit,
		proofTimedOut[timeLimit],
		Failure["Aborted", <|"MessageTemplate" -> "Proof search aborted.", "MessageParameters" -> {}|>]
	]
]]

(* whether the first-order prover may prove a statement: its conclusion, under its variables and hypotheses, is an
   equation of a type that is no number type, in an environment of at most 5000 constants. The equations of the natural
   numbers, the integers and the rationals are the arithmetic tactics' and the saturation's, and the tactic reads every
   theorem of the environment for its premises, at every call, which the searches make many times: on "NumberTheory" the
   reading alone took the time of the strategies after it *)
firstOrderEquationQ[environment_, coreStatement_] := smallEnvironmentQ[environment] && MatchQ[
	statementConclusion[coreStatement],
	application[application[application[constantReference[HoldComplete[Equal], _], type_], _], _] /; ! MemberQ[{coreNaturals[], coreIntegers[], coreRationals[]}, type]
]

(* the conclusion of a statement under its variables and hypotheses *)
statementConclusion[dependentFunctionType[_, _, codomain_, _]] := statementConclusion[codomain]
statementConclusion[term_] := term

proofTimedOut[timeLimit_] := Failure["TimedOut", <|"MessageTemplate" -> "Proof search timed out after `1` seconds.", "MessageParameters" -> {timeLimit}|>]

(* A count on a list may stay put or increase by one at the head. Induct
   on that list and split the step on the same decision the function uses.
   Other goals, or a failure of this induction, keep the natural-number search. *)
tryInductionProof::usage = "tryInductionProof[state] tries induction on a list for a bound by its length, and on natural numbers."

tryInductionProof[state_TypeTheoryProof] := With[{introduced = introduceAll[state]},
	{data = First[introduced]},
	If[ data["Goals"] === {},
		introduced,
		With[{current = currentGoal[data, First[data["Goals"]]]},
			With[{attempt = Quiet[catchKernelFailure[listBoundProof[introduced, current]]]},
				If[MatchQ[attempt, _TypeTheoryProof] && goalsClosedQ[attempt], attempt, tryNaturalInductionProof[introduced, current]]
			]
		]
	]
]

listBoundProof::usage = "listBoundProof[state, goal] tries induction where a list length bounds a natural number."

listBoundProof[state_, goal_] := Replace[goal["Type"], {
	application[application[constantReference[HoldComplete[LessEqual], _], _], bound_] |
	application[application[constantReference[HoldComplete[GreaterEqual], _], bound_], _] :>
		Replace[bound, {
			application[application[constantReference[HoldComplete[Length], _], _], freeVariable[id_]] :>
				inductOnList[state, goal["Context"][id]["Name"]],
			application[application[constantReference[HoldComplete[Length], _], _],
					application[application[constantReference[HoldComplete[Reverse], _], _], freeVariable[id_]]] :>
				inductOnList[TypeTheoryTactic["Rewrite", "lengthReverse"][state], goal["Context"][id]["Name"]],
			_ -> None
		}],
	_ -> None
}]

inductOnList::usage = "inductOnList[state, name] tries the empty list and the induction step on the named list."

inductOnList[state_TypeTheoryProof, HoldComplete[symbol_]] := Catch[
	Replace[TypeTheoryTactic["Induction", symbol][state], proof_TypeTheoryProof :> closeAllGoalsWith[proof, listBoundCase]],
	listBoundProof
]
inductOnList[_, _] := None

listBoundCase::usage = "listBoundCase[proof] tries the empty or nonempty case of a bound on a list."

listBoundCase[proof_TypeTheoryProof] := With[{data = First[introduceAll[proof]]},
	{goal = First[data["Goals"]], env = data["Environment"]},
	{current = currentGoal[data, goal]},
	{context = current["Context"], target = current["Type"]},
	{term = listBoundTerm[env, context, weakHeadNormalForm[env, context, target]]},
	checkHasType[env, context, term, target];
	proofState[solveGoal[data, goal, term, {}]]
]

listBoundTerm::usage = "listBoundTerm[environment, context, target] proves the zero bound or takes a step from the bound on the tail."

listBoundTerm[env_, context_, application[application[constantReference[HoldComplete[LessEqual], _], left_], right_]] := With[
	{reduced = FixedPoint[Function[term, If[ifParts[term] === None, reduceHead[env, context, term], term]], left, 16]},
	{ordering = coreConstant[HoldComplete[LessEqual]], parts = ifParts[reduced]},
	Which[
		reduced === naturalLiteral[0], makeApplication[coreConstant[HoldComplete["lessEqualZero"]], {right}],
		parts === None, listStepBound[env, context, reduced],
		True, Replace[parts, {condition_, decision_, yes_, no_} :> With[
			{body = makeApplication[ordering, {reduced, right}], id = freshFreeVariable[]},
			{split = <|"Context" -> context, "Body" -> body, "Condition" -> condition, "Decision" -> decision|>},
			makeApplication[recursorInto[env, HoldComplete[Decidable], context, body], {
				condition, decisionMotive[env, split],
				makeLambda[extendContext[context, id, HoldComplete["notTaken"], coreNegation[env, condition], "Explicit"],
					{id}, listStepBound[env, context, no]],
				makeLambda[extendContext[context, id, HoldComplete["taken"], condition, "Explicit"],
					{id}, listStepBound[env, context, yes]],
				decision
			}]
		]]
	]
]
listBoundTerm[___] := Throw[Failure["NoListCase", <||>], listBoundProof]

listStepBound::usage = "listStepBound[environment, context, value] extends the inductive bound by a step or by monotonicity of successor."

listStepBound[env_, context_, value_] := With[
	{id = If[context === <||>, Throw[Failure["NoListHypothesis", <||>], listBoundProof], Last[Keys[context]]]},
	Replace[weakHeadNormalForm[env, context, context[id]["Type"]], {
		application[application[constantReference[HoldComplete[LessEqual], _], count_], length_] :>
			With[{lemma = withKernelCaches[Which[
				definitionallyEqualQ[env, context, value, count], HoldComplete["lessEqualStep"],
				definitionallyEqualQ[env, context, value, makeApplication[coreConstant[HoldComplete["successor"]], {count}]], HoldComplete["lessEqualSuccessor"],
				True, Throw[Failure["NoListStep", <||>], listBoundProof]
			]]},
				makeApplication[coreConstant[lemma], {count, length, freeVariable[id]}]
			],
		_ :> Throw[Failure["NoListHypothesis", <||>], listBoundProof]
	}]
]

(* Induction and bounded case unrolling on the natural numbers. *)
tryNaturalInductionProof::usage = "tryNaturalInductionProof[introduced, current] tries the natural variables of the introduced goal, with the most promising first."

tryNaturalInductionProof[introduced_TypeTheoryProof, current_] := Module[
	{env = First[introduced]["Environment"], natVars, attempt, shiftCount},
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
				(* With only the induction variable in the context, there is nothing
				   to generalize. A second attempt would repeat the first proof search. *)
				Join[
					Map[Function[id, {id, False}], Take[natVars, UpTo[3]]],
					If[Length[current["Context"]] > 1, Map[Function[id, {id, True}], Take[natVars, UpTo[2]]], {}]
				]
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
runUnrolledNaturalInduction[proof_TypeTheoryProof, varId_Integer, shift_Integer] := naturalCasesUnrolled[proof, varId, shift, basicCase, runInductionOnVar]

basicCase[state_TypeTheoryProof] := closeGoalBasic[introduceAll[state]]

(* the cases 0, ..., shift - 1 of the variable varId, each closed by closer, and then finish[state, variable] on the case
   left, the variable there being varId less shift; a Failure where a case is not closed *)
naturalCasesUnrolled[proof_TypeTheoryProof, varId_Integer, shift_Integer, closer_, finish_] := Module[{currentState, currentVarId},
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
				currentState = Quiet @ catchKernelFailure[closer[currentState]];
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
			finish[currentState, currentVarId]
		]
	]
]

(* Strategy 4b: variables bounded by closed terms, as AllTrue over a Range reads, split into their values. A natural
   variable k with k <= m takes the cases 0, ..., m, each closed by computation, and k = m + 1 + j contradicts the
   bound; an integer variable d with l <= d and d <= m is l + k first, k a natural number, and k <= m - l by the order
   of the integers. The conjunctions of the goal are split first, and a side with no variable, as 7 > 1, is closed by
   the basic closers. It fails at once where no variable is bounded so: where the statement, the definition its head
   unfolds to, as trialPrime[7] to 7 > 1 && ..., and that of the proposition a negation denies have no order. *)
boundedCasesProof[state_TypeTheoryProof] := If[ boundCandidateQ[First[state]["Environment"], First[state]["Statement"]],
	closeAllGoalsWith[state, boundedCasesStep],
	Failure["NoBoundedVariable", <||>]
]

boundCandidateQ[environment_, statement_] := With[{reduced = weakHeadNormalForm[environment, <||>, statement]},
	! FreeQ[
		{statement, reduced, Replace[reduced, {dependentFunctionType[_, premise_, _, _] :> weakHeadNormalForm[environment, <||>, premise], _ -> None}]},
		constantReference[HoldComplete[LessEqual | Less | "integerLessEqual" | "integerLess"], _]
	]
]

(* the first goal: a conjunction split; the negation of a conjunction by a side refuted, of a universal statement by a
   counterexample; a goal with a bounded variable by its cases; a goal with no variable and no quantifier, as 7 > 1, by
   the basic closers; a Failure otherwise *)
boundedCasesStep[state_TypeTheoryProof] := With[{data = First[state]},
	{current = currentGoal[data, First[data["Goals"]]], environment = data["Environment"]},
	{reduced = weakHeadNormalForm[environment, current["Context"], current["Type"]]},
	{denied = Replace[reduced, {dependentFunctionType[_, premise_, constantReference[HoldComplete[False], _], _] :> weakHeadNormalForm[environment, current["Context"], premise], _ -> None}]},
	Which[
		conjunctionQ[reduced],
			Quiet[catchKernelFailure[TypeTheoryTactic["Constructor"][state]]],
		conjunctionQ[denied],
			refutedConjunction[state],
		MatchQ[denied, _dependentFunctionType],
			Replace[boundedCounterexample[state, denied], _Failure :> Quiet[catchKernelFailure[TypeTheoryTactic["Counterexample"][state]]]],
		True,
			Replace[boundedVariableCases[boundIntroduced[state]], _Failure /; closedGoalQ[current] :> closeGoalBasic[state]]
	]
]

conjunctionQ[term_] := MatchQ[term, application[application[constantReference[HoldComplete[And], _], _], _]]

(* the negation of a closed universal statement whose variable is bounded, as Not[ForAll[{d}, Implies[2 <= d && d <= 7,
   Mod[8, d] != 0]]]: refuted at the first value of the variable, from the bound on, whose instance computation refutes,
   its premise decided true and its conclusion false *)
boundedCounterexample[state_TypeTheoryProof, universal_dependentFunctionType] := With[{data = First[state]},
	{current = currentGoal[data, First[data["Goals"]]], environment = data["Environment"], parameters = data["UniverseParameters"]},
	Replace[
		If[FreeQ[universal, _freeVariable | _metavariable], FirstCase[boundValues[environment, universal, parameters], value_ :> With[
			{refutation = negatedInstanceTerm[environment, instantiateUniversalCore[environment, universal, {value}], parameters]},
			{value, refutation} /; ! FailureQ[refutation]
		], None], None],
		{
			{value_, refutation_} :> With[{id = freshFreeVariable[]},
				proofState @ solveGoal[data, First[data["Goals"]], makeLambda[
					extendContext[<||>, id, HoldComplete["h"], universal, "Explicit"],
					{id},
					Construct[application, refutation, makeApplication[freeVariable[id], {value}]]
				], {}]
			],
			None -> Failure["NoBoundedCounterexample", <||>]
		}
	]
]

(* the core values of the variable of a closed universal statement that its bound allows, from 0 for a natural number
   and from the lower bound for an integer; {} where it has no bound *)
boundValues[environment_, universal_, parameters_List] := With[{probe = boundIntroduced[newProofState[environment, universal, parameters]]},
	With[{context = currentGoal[First[probe], First[First[probe]["Goals"]]]["Context"]},
		Replace[firstBound[probe], {
			bound_Association /; bound["Variable"] =!= First[Keys[context]] -> {},
			bound_Association /; KeyExistsQ[bound, "Order"] :> Map[naturalLiteral, Range[0, bound["Count"] - 1]],
			bound_Association :> Map[coreIntegerLiteral, Range[bound["Lower"], bound["Lower"] + bound["Count"] - 1]],
			None -> {}
		}]
	]
]

(* whether the goal has no variable and no quantifier as written, as 7 > 1, though the order unfolds to one *)
closedGoalQ[current_Association] := current["Context"] === <||> && FreeQ[current["Type"], _dependentFunctionType | _lambdaAbstraction]

(* the negation of p && q: the goal False from a refutation of q applied to the side, or else of p *)
refutedConjunction[state_TypeTheoryProof] := Replace[Quiet[catchKernelFailure[TypeTheoryTactic["Introduce"][state]]], {
	introduced_TypeTheoryProof :> With[{data = First[introduced]},
		{context = currentGoal[data, First[data["Goals"]]]["Context"]},
		{hypothesis = Last[Keys[context]]},
		{conjunction = weakHeadNormalForm[data["Environment"], context, context[hypothesis]["Type"]]},
		Replace[
			sideRefuted[introduced, hypothesis, Last[First[conjunction]], Last[conjunction], "andEliminationRight"],
			_Failure :> sideRefuted[introduced, hypothesis, Last[First[conjunction]], Last[conjunction], "andEliminationLeft"]
		]
	],
	failure_ :> failure
}]

sideRefuted[state_TypeTheoryProof, hypothesis_Integer, left_, right_, eliminator_String] := With[{data = First[state], refutation = freshMetavariableId[]},
	{current = currentGoal[data, First[data["Goals"]]]},
	firstGoalAlone[
		proofState @ solveGoal[
			data,
			First[data["Goals"]],
			Construct[application, metavariable[refutation], makeApplication[coreConstant[HoldComplete[eliminator]], {left, right, freeVariable[hypothesis]}]],
			{refutation -> <|
				"Context" -> current["Context"],
				"Type" -> coreNegation[data["Environment"], If[eliminator === "andEliminationRight", right, left]],
				"Case" -> None
			|>}
		],
		Function[focused, closeAllGoalsWith[focused, boundedCasesStep]]
	]
]

(* the first goal with its leading binders introduced one at a time, the conjunctions among the hypotheses split and the
   witness of an existential premise taken, until a variable is bounded: what the bound is about stays in the goal, as
   Mod[7, d] != 0, for computation to decide *)
boundIntroduced[state_TypeTheoryProof] := Last[Cases[
	NestWhileList[
		Function[current, Replace[
			Quiet[catchKernelFailure[If[existentialPremiseQ[current], witnessTaken[current], TypeTheoryTactic["Introduce"][current]]]],
			introduced_TypeTheoryProof :> unpackConjunctionHypotheses[introduced]
		]],
		state,
		Function[current, MatchQ[current, _TypeTheoryProof] && firstBound[current] === None],
		1,
		8
	],
	_TypeTheoryProof
]]

(* whether the first goal is an implication from an existential statement, as the negation of perfectSquare[8] is, and
   not from an order of integers, which unfolds to one *)
existentialPremiseQ[state_TypeTheoryProof] := With[{data = First[state]},
	{current = currentGoal[data, First[data["Goals"]]]},
	Replace[weakHeadNormalForm[data["Environment"], current["Context"], current["Type"]], {
		dependentFunctionType[_, premise_, _, _] :> And[
			! MatchQ[First[applicationSpine[premise]], constantReference[HoldComplete["integerLessEqual" | "integerLess" | "integerGreaterEqual" | "integerGreater"], _]],
			MatchQ[weakHeadNormalForm[data["Environment"], current["Context"], premise], application[application[constantReference[HoldComplete[Exists], _], _], _]]
		],
		_ -> False
	}]
]

(* the existential premise introduced and split into its witness and the proposition about it, both in the goal *)
witnessTaken[state_TypeTheoryProof] := Replace[makeHeldName["hWitness", freshFreeVariable[]], HoldComplete[name_] :> TypeTheoryTactic["Cases", name][TypeTheoryTactic["Introduce", name][state]]]

(* the bound of a variable of the first goal, natural or integer, as naturalBound and integerBound give it, or None *)
firstBound[state_TypeTheoryProof] := With[{data = First[state]},
	{context = currentGoal[data, First[data["Goals"]]]["Context"]},
	Replace[naturalBound[data["Environment"], context], None :> integerBound[data["Environment"], context]]
]

boundedVariableCases[state_TypeTheoryProof] := Replace[firstBound[state], {
	bound_Association /; KeyExistsQ[bound, "Order"] :> naturalCasesUnrolled[literalBoundState[state, bound], bound["Variable"], bound["Count"], decidedCase, boundContradiction],
	bound_Association :> integerBoundedCases[state, bound],
	None -> Failure["NoBoundedVariable", <||>]
}]

(* a case of a bounded variable, closed: decided by computation, a closed premise refuted or the conclusion decided, else
   by the basic closers *)
decidedCase[state_TypeTheoryProof] := Replace[Quiet[catchKernelFailure[decideByParts[state]]], _Failure :> basicCase[state]]

(* the case past the bound: its goal from False, whose proof the basic closers find from the hypothesis k + m + 1 <= m *)
boundContradiction[state_TypeTheoryProof, _] := With[{data = First[state], falseGoal = freshMetavariableId[]},
	{current = currentGoal[data, First[data["Goals"]]]},
	closeGoalBasic[proofState @ solveGoal[
		data,
		First[data["Goals"]],
		makeApplication[coreConstant[HoldComplete["falseElimination"]], {current["Type"], metavariable[falseGoal]}],
		{falseGoal -> <|"Context" -> current["Context"], "Type" -> coreFalse[], "Case" -> None|>}
	]]
]

$boundedCasesLimit = 100

(* <|"Variable", "Hypothesis", "Order", "Bound", "Value", "Count"|> of the first hypothesis k <= m or k < m of a natural
   variable k, m closed with Value its value: k takes Count values, from 0, at most $boundedCasesLimit; "Order" is the
   hypothesis applied to all but m. None where there is none. *)
naturalBound[environment_, context_] := SelectFirst[
	KeyValueMap[Function[{id, entry}, naturalBoundOf[environment, context, id, weakHeadNormalForm[environment, context, entry["Type"]]]], context],
	AssociationQ,
	None
]

naturalBoundOf[environment_, context_, id_, order : application[application[constantReference[HoldComplete[LessEqual], _], left_], bound_]] := With[
	{
		value = closedNumberValue[environment, context, bound],
		variable = Replace[left, {
			freeVariable[v_] :> {v, 1},
			application[constantReference[HoldComplete["successor"], _], freeVariable[v_]] :> {v, 0},
			application[application[constantReference[HoldComplete[Plus], _], freeVariable[v_]], naturalLiteral[1]] :> {v, 0},
			_ -> None
		}]
	},
	If[ IntegerQ[value] && ListQ[variable] && KeyExistsQ[context, First[variable]] && naturalNumberTypeQ[environment, context, context[First[variable]]["Type"]] &&
		1 <= value + Last[variable] <= $boundedCasesLimit,
		<|"Variable" -> First[variable], "Hypothesis" -> id, "Order" -> First[order], "Bound" -> bound, "Value" -> value, "Count" -> value + Last[variable]|>,
		None
	]
]
naturalBoundOf[_, _, _, _] := None

(* the value of a closed term of natural numbers or integers, by the Wolfram Language; None where it has a variable or
   no integer value *)
closedNumberValue[environment_, context_, term_] := If[ FreeQ[term, _freeVariable | _metavariable],
	Replace[Quiet[coreExprToWolfram[environment, context, <||>, term]], {value_Integer :> value, _ -> None}],
	None
]

(* the state with the bound's hypothesis also as an inequality with the literal of its value, as k <= 6 of k <= 7 - 1,
   the same by computation, which the contradiction after the cases reads *)
literalBoundState[state_TypeTheoryProof, bound_Association] := If[ MatchQ[bound["Bound"], naturalLiteral[_]],
	state,
	With[{data = First[state], id = freshFreeVariable[], goal = freshMetavariableId[]},
		{current = currentGoal[data, First[data["Goals"]]]},
		{context = extendContext[current["Context"], id, makeHeldName["hBound", id], Construct[application, bound["Order"], naturalLiteral[bound["Value"]]], "Explicit"]},
		proofState @ solveGoal[
			data,
			First[data["Goals"]],
			makeApplication[pendingAbstraction[context, {id}, metavariable[goal]], {freeVariable[bound["Hypothesis"]]}],
			{goal -> <|"Context" -> context, "Type" -> current["Type"], "Case" -> None|>}
		]
	]
]

(* <|"Variable", "Hypothesis", "Lower", "Count"|> of the first integer variable d with hypotheses l <= d or l < d, the
   "Hypothesis", and d <= m or d < m, l and m closed, d taking Count values from Lower, the value of l, on, at most
   $boundedCasesLimit; None where there is none *)
integerBound[environment_, context_] := With[
	{
		lowers = Catenate[KeyValueMap[Function[{id, entry}, Replace[entry["Type"], {
			application[application[constantReference[HoldComplete["integerLessEqual"], _], lower_], freeVariable[v_]] :> {{v, id, closedNumberValue[environment, context, lower]}},
			application[application[constantReference[HoldComplete["integerLess"], _], lower_], freeVariable[v_]] :> {{v, id, shiftedValue[closedNumberValue[environment, context, lower], 1]}},
			_ -> {}
		}]], context]],
		uppers = Catenate[Map[Function[entry, Replace[entry["Type"], {
			application[application[constantReference[HoldComplete["integerLessEqual"], _], freeVariable[v_]], upper_] :> {{v, closedNumberValue[environment, context, upper]}},
			application[application[constantReference[HoldComplete["integerLess"], _], freeVariable[v_]], upper_] :> {{v, shiftedValue[closedNumberValue[environment, context, upper], -1]}},
			_ -> {}
		}]], Values[context]]]
	},
	SelectFirst[
		Catenate[Map[
			Function[lower, Map[
				Function[upper, <|"Variable" -> First[lower], "Hypothesis" -> First[Rest[lower]], "Lower" -> Last[lower], "Count" -> Last[upper] - Last[lower] + 1|>],
				Select[uppers, Function[upper, First[upper] === First[lower] && IntegerQ[Last[upper]] && IntegerQ[Last[lower]]]]
			]],
			Select[lowers, Function[lower, KeyExistsQ[context, First[lower]] && integerTypeQ[environment, context[First[lower]]["Type"]]]]
		]],
		Function[bound, 1 <= bound["Count"] <= $boundedCasesLimit],
		None
	]
]

shiftedValue[value_Integer, shift_Integer] := value + shift
shiftedValue[_, _] := None

(* d with l <= d is l + k, k a natural number: the goal rewritten so, k <= Count - 1 proved by the order of the
   integers from d <= m, and the cases of k *)
integerBoundedCases[state_TypeTheoryProof, bound_Association] := Replace[unpackOneIntegerIneq[state, bound["Hypothesis"], {}], {
	{unpacked_TypeTheoryProof, {{natural_Integer, equation_Integer, _, _}}} :> With[
		{rewritten = Replace[
			Quiet[catchKernelFailure[Replace[contextName[unpacked, equation], HoldComplete[name_] :> TypeTheoryTactic["Rewrite", name][unpacked]]]],
			_Failure -> unpacked
		]},
		Replace[firstGoalAlone[naturalBoundState[rewritten, natural, bound["Count"] - 1], proveIntegerLinearInState], {
			bounded_TypeTheoryProof :> naturalCasesUnrolled[bounded, natural, bound["Count"], decidedCase, boundContradiction],
			failure_ :> failure
		}]
	],
	_ -> Failure["NotUnpacked", <||>]
}]

(* HoldComplete[name] of the hypothesis id of the first goal; a tactic, which holds its arguments, takes the name injected *)
contextName[state_TypeTheoryProof, id_Integer] := currentGoal[First[state], First[First[state]["Goals"]]]["Context"][id]["Name"]

(* the state with a first goal ofNatural[k] <= ofNatural[c] of the integers, and then the goal with the hypothesis
   k <= c of natural numbers that "integerOfNaturalLessEqual" gives from it *)
naturalBoundState[state_TypeTheoryProof, natural_Integer, bound_Integer] := With[
	{data = First[state], id = freshFreeVariable[], goal = freshMetavariableId[], integerGoal = freshMetavariableId[]},
	{current = currentGoal[data, First[data["Goals"]]]},
	{context = extendContext[current["Context"], id, makeHeldName["hBound", id], coreNaturalLessEqual[freeVariable[natural], naturalLiteral[bound]], "Explicit"]},
	proofState @ solveGoal[
		data,
		First[data["Goals"]],
		makeApplication[
			pendingAbstraction[context, {id}, metavariable[goal]],
			{makeApplication[coreConstant[HoldComplete["integerOfNaturalLessEqual"]], {freeVariable[natural], naturalLiteral[bound], metavariable[integerGoal]}]}
		],
		{
			integerGoal -> <|
				"Context" -> current["Context"],
				"Type" -> coreIntegerLessEqual[coreIntegerOfNatural[freeVariable[natural]], coreIntegerOfNatural[naturalLiteral[bound]]],
				"Case" -> None
			|>,
			goal -> <|"Context" -> context, "Type" -> current["Type"], "Case" -> None|>
		}
	]
]

(* closer applied to the state with its first goal alone, the other goals put back after it is closed; for a closer
   that closes every goal or fails *)
firstGoalAlone[state_TypeTheoryProof, closer_] := With[{data = First[state]},
	Replace[Quiet[catchKernelFailure[closer[proofState[Append[data, "Goals" -> Take[data["Goals"], 1]]]]]], {
		closed_TypeTheoryProof /; goalsClosedQ[closed] :> proofState[Append[First[closed], "Goals" -> Rest[data["Goals"]]]],
		failure_Failure :> failure,
		_ -> Failure["NotClosed", <||>]
	}]
]
