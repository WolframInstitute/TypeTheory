(* ::Package:: *)

(*
Termination of integer loops and recursions: the loop or recursion of a definition on one integer extracted, an
affine ranking function synthesized by Farkas' lemma and proved in "Integers", or a termination precondition with a
proved divergence outside it.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[analyzeIntegerLoopOrRecursion]
PackageScoped[extractIntegerLoopOrRecursion]
PackageScoped[proveAffineRankingInKernel]


(* ::Section:: *)
(*Usage Messages*)


analyzeIntegerLoopOrRecursion::usage = "analyzeIntegerLoopOrRecursion[HoldComplete[f], spec, method, maxSteps, llmEvaluator] gives the termination result of the loop or recursion spec: an affine ranking function, conditional termination, or divergence, each proved in \"Integers\"."
extractIntegerLoopOrRecursion::usage = "extractIntegerLoopOrRecursion[HoldComplete[f], definitions] gives <|\"Kind\", \"ParamName\", \"StateName\", \"Init\", \"Guard\", \"Step\", ...|> of a definition of f on one integer, a While loop or a recursion with base cases on literals, that calls no code beyond it, or None."
proveAffineRankingInKernel::usage = "proveAffineRankingInKernel[integers, guard, step, invariant, measure] gives a kernel proof that under invariant and guard the measure is at least 0 and decreases by step, or a Failure."


(* ::Section:: *)
(*Function Definitions*)


(* ::Subsection:: *)
(*Integer While Loops & Recursive Functions*)



(* Extract single-variable or multi-variable While loop or single-argument integer recursion from WL DownValues *)
extractIntegerLoopOrRecursion[HoldComplete[symbol_Symbol], dvs_List] := Module[
	{cleanDvs = unwrapHeldDefinition /@ dvs, integerDefinitions, bases},
	(* One definition on an integer parameter, beside base cases on integer literals, which WL tries first: any other
	   definition takes calls the loop or the recursion does not model *)
	integerDefinitions = Select[cleanDvs, MatchQ[#, HoldComplete[SetDelayed[symbol[Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]]], _]]] &];
	bases = Select[cleanDvs, MatchQ[#, HoldComplete[SetDelayed[symbol[_Integer], _]]] &];
	Which[
		Length[integerDefinitions] =!= 1 || Length[integerDefinitions] + Length[bases] =!= Length[cleanDvs],
			None,

		(* Pattern 1: Single-argument integer While loop:
		   f[n_Integer] := Module[{i = init1, ...}, While[guard, updates]; ret] *)
		MatchQ[First[integerDefinitions], HoldComplete[SetDelayed[_, _Module]]],
			If[bases === {}, parseWhileLoopDefinition[HoldComplete[symbol], First[integerDefinitions]], None],

		(* Pattern 2: Single-argument integer recursion, f[n_Integer] := If[baseTest, baseVal, recBody], or with no base
		   test f[n_Integer] := recBody *)
		True,
			parseIntegerRecursionDefinition[HoldComplete[symbol], First[integerDefinitions], bases]
	]
]

(* The body reaches no code but its own: every symbol in it is an allowed one, an inert one, or a System symbol that
   makes no code from data *)
selfContainedBodyQ[held_HoldComplete, allowed_List] := AllTrue[
	DeleteCases[DeleteDuplicates[Cases[held, s_Symbol :> HoldComplete[s], {0, Infinity}, Heads -> True]], HoldComplete[HoldComplete]],
	Function[symbol, MemberQ[allowed, symbol] || inertSymbolQ[symbol] || systemOperationQ[symbol]]
]

systemOperationQ[HoldComplete[symbol_Symbol]] := Context[Unevaluated[symbol]] === "System`" && ! MemberQ[$codeFromData, HoldComplete[symbol]]

$codeFromData = {
	HoldComplete[ToExpression], HoldComplete[Symbol], HoldComplete[Get], HoldComplete[Import], HoldComplete[ImportString],
	HoldComplete[Uncompress], HoldComplete[BinaryDeserialize], HoldComplete[ReleaseHold], HoldComplete[Activate],
	HoldComplete[Read], HoldComplete[ReadList], HoldComplete[Names], HoldComplete[Evaluate]
}

(* Integer operations that evaluate every argument and stop nothing: a recursive call under them is always made *)
$evaluatingIntegerOperations = {
	HoldComplete[Plus], HoldComplete[Times], HoldComplete[Power], HoldComplete[Subtract], HoldComplete[Minus],
	HoldComplete[Quotient], HoldComplete[Mod], HoldComplete[Max], HoldComplete[Min], HoldComplete[Abs], HoldComplete[List]
}

cleanParamName[HoldComplete[sym_Symbol]] := StringReplace[SymbolName[Unevaluated[sym]], "$" ~~ DigitCharacter ... ~~ EndOfString -> ""]

parseWhileLoopDefinition[HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[_[Verbatim[Pattern][param_Symbol, _]], Module[inits_List, body_]]]] := Module[
	{initMap, whileExpr, guardHeld, loopBodyHeld, updates, varSyms, paramHeld = HoldComplete[param]},
	initMap = Association @ Cases[HoldComplete[inits], HoldPattern[Set[v_Symbol, val_]] :> (HoldComplete[v] -> HoldComplete[val]), {2}];
	whileExpr = Cases[HoldComplete[body], HoldPattern[While[g_, b_]] :> {HoldComplete[g], HoldComplete[b]}, {0, Infinity}];
	(* The loop is the whole computation only when the definition calls neither itself nor code outside it *)
	If[ whileExpr === {} || ! FreeQ[HoldComplete[inits, body], HoldPattern[symbol]] || ! selfContainedBodyQ[HoldComplete[inits, body], Prepend[Keys[initMap], paramHeld]],
		None,

		{guardHeld, loopBodyHeld} = First[whileExpr];
		updates = extractLoopUpdates[loopBodyHeld];
		If[ updates === $Failed || updates === <||>,
			None,

			(* Find the primary loop control variable(s) mentioned in guard *)
			varSyms = Select[Keys[initMap], Function[v, ! FreeQ[guardHeld, First[v]]]];
			If[ Length[varSyms] =!= 1,
				None,

				With[{ctrlVar = First[varSyms]},
					{
						initVal = initMap[ctrlVar],
						stepVal = Lookup[updates, ctrlVar, ctrlVar]
					},
					(* Replace param -> \[FormalN] and ctrlVar -> \[FormalI] cleanly in Wolfram expressions *)
					With[
						{
							wlInit = ReplaceAll[First[initVal], {HoldPattern[param] -> \[FormalN]}],
							wlGuard = ReplaceAll[First[guardHeld], {HoldPattern[param] -> \[FormalN], HoldPattern @@ ctrlVar -> \[FormalI]}],
							wlStep = ReplaceAll[First[stepVal], {HoldPattern[param] -> \[FormalN], HoldPattern @@ ctrlVar -> \[FormalI]}]
						},
						If[ FreeQ[{wlInit, wlGuard, wlStep}, _Set | _CompoundExpression | _While | _Module],
							<|
								"Kind" -> "WhileLoop",
								"ParamName" -> cleanParamName[HoldComplete[param]],
								"StateName" -> StringReplace[nameToKey[ctrlVar], "$" ~~ DigitCharacter ... ~~ EndOfString -> ""],
								"Init" -> wlInit,
								"Guard" -> wlGuard,
								"Step" -> wlStep
							|>,
							None
						]
					]
				]
			]
		]
	]
]

parseWhileLoopDefinition[_, _] := None

extractLoopUpdates[HoldComplete[CompoundExpression[stmts___]]] := Module[{pairs},
	pairs = Catenate[extractSingleUpdate /@ (HoldComplete /@ Unevaluated[{stmts}])];
	If[MemberQ[pairs, $Failed], $Failed, Association[pairs]]
]

extractLoopUpdates[single_HoldComplete] := Module[{pairs = extractSingleUpdate[single]},
	If[MemberQ[pairs, $Failed], $Failed, Association[pairs]]
]

extractSingleUpdate[HoldComplete[Null]] := {}
extractSingleUpdate[HoldComplete[Set[v_Symbol, rhs_]]] := {HoldComplete[v] -> HoldComplete[rhs]}
extractSingleUpdate[HoldComplete[Increment[v_Symbol]]] := {HoldComplete[v] -> HoldComplete[v + 1]}
extractSingleUpdate[HoldComplete[Decrement[v_Symbol]]] := {HoldComplete[v] -> HoldComplete[v - 1]}
extractSingleUpdate[HoldComplete[AddTo[v_Symbol, d_]]] := {HoldComplete[v] -> HoldComplete[v + d]}
extractSingleUpdate[HoldComplete[SubtractFrom[v_Symbol, d_]]] := {HoldComplete[v] -> HoldComplete[v - d]}
extractSingleUpdate[_] := {$Failed}

parseIntegerRecursionDefinition[HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[symbol_[Verbatim[Pattern][param_Symbol, _]], body_]], bases_List] := Module[
	{branches, test, rec, recCalls, baseValues, wlGuard, wlStep},
	branches = Replace[HoldComplete[body], {
		HoldComplete[If[t_, b_, r_]] /; FreeQ[HoldComplete[t, b], HoldPattern[symbol]] :> {HoldComplete[t], HoldComplete[r]},
		HoldComplete[If[t_, r_, b_]] /; FreeQ[HoldComplete[t, b], HoldPattern[symbol]] :> {HoldComplete[Not[t]], HoldComplete[r]},
		other_ :> {HoldComplete[False], other}
	}];
	{test, rec} = branches;
	recCalls = Cases[rec, HoldPattern[symbol[arg_]] :> HoldComplete[arg], {0, Infinity}];
	baseValues = Cases[bases, HoldComplete[SetDelayed[_[k_Integer], value_]] :> {k, HoldComplete[value]}];
	(* One call, which is the only mention of the symbol, base values that do not call it, and no code reached beyond
	   the definition: the recursion is then the computation *)
	If[ Or[
			Length[recCalls] =!= 1,
			Count[rec, HoldPattern[symbol], {0, Infinity}, Heads -> True] =!= 1,
			! selfContainedBodyQ[HoldComplete[body], {HoldComplete[symbol], HoldComplete[param]}],
			! AllTrue[baseValues, FreeQ[Last[#], HoldPattern[symbol]] && selfContainedBodyQ[Last[#], {}] &]
		],
		None,

		wlGuard = And[Not[First[ReplaceAll[test, HoldPattern[param] -> \[FormalI]]]], And @@ Map[\[FormalI] != First[#] &, baseValues]];
		wlStep = First[ReplaceAll[First[recCalls], HoldPattern[param] -> \[FormalI]]];
		<|
			"Kind" -> "IntegerRecursion",
			"ParamName" -> cleanParamName[HoldComplete[param]],
			"StateName" -> cleanParamName[HoldComplete[param]],
			"Init" -> \[FormalN],
			"Guard" -> wlGuard,
			"Step" -> wlStep,
			(* A divergent run makes the call each time only when nothing around it holds or stops evaluation *)
			"CallAlwaysMade" -> AllTrue[
				DeleteCases[DeleteDuplicates[Cases[rec, s_Symbol :> HoldComplete[s], {0, Infinity}, Heads -> True]], HoldComplete[HoldComplete]],
				Function[held, MemberQ[Join[{HoldComplete[symbol], HoldComplete[param]}, $evaluatingIntegerOperations], held] || inertSymbolQ[held]]
			]
		|>
	]
]

parseIntegerRecursionDefinition[_, _, _] := None

(* Analyze extracted integer loop/recursion:
   M3: Unconditional affine Farkas ranking function -> kernel-checked descent & fuel termination proof.
   M5+M6: Empirical probe -> divergence invariant + termination precondition -> kernel-checked conditional or non-termination proof. *)
analyzeIntegerLoopOrRecursion[heldSym : HoldComplete[symbol_Symbol], spec_Association, methodOpt_, maxSteps_Integer, llmEval_] := Module[
	{intsEnv, initExpr = spec["Init"], guardExpr = spec["Guard"], stepExpr = spec["Step"],
	 ranking, descentProof, termSamples, divSamples, witnessN, precondResult, divResult, llmRank},
	reportProgress["Loading Integers environment...", 0.15];
	intsEnv = TypeTheoryEnvironment["Integers"];

	(* Step 1 (M3): Try unconditional affine ranking function mu(n, i) = c0 + c1*n + c2*i *)
	ranking = If[ useHeuristicQ[methodOpt],
		reportProgress["Synthesizing Farkas affine ranking function...", 0.25];
		synthesizeAffineRankingFunction[guardExpr, stepExpr, True],
		None
	];
	If[ AssociationQ[ranking],
		reportProgress["Verifying affine ranking descent in kernel...", 0.55];
		descentProof = proveAffineRankingInKernel[intsEnv, guardExpr, stepExpr, True, ranking["Measure"]];
		If[ ! FailureQ[descentProof],
			<|
				"Status" -> "Terminating",
				"Target" -> HoldForm[symbol],
				"Measure" -> loopDisplay[ranking["Measure"], spec],
				"FuelBound" -> loopDisplay[ReplaceAll[Max[ranking["Measure"], 0] + 1, \[FormalI] -> initExpr], spec],
				"Statement" -> descentProof["Statement"],
				"Proof" -> descentProof,
				"Method" -> "FarkasAffineRankingFunction",
				"Verified" -> True
			|>,
			analyzeConditionalOrDivergentLoop[intsEnv, heldSym, spec, maxSteps, methodOpt, llmEval]
		],

		analyzeConditionalOrDivergentLoop[intsEnv, heldSym, spec, maxSteps, methodOpt, llmEval]
	]
]

analyzeConditionalOrDivergentLoop[intsEnv_, heldSym : HoldComplete[symbol_Symbol], spec_Association, maxSteps_Integer, methodOpt_, llmEval_] := Module[
	{initExpr = spec["Init"], guardExpr = spec["Guard"], stepExpr = spec["Step"],
	 samples, termInputs, divInputs, witnessN, precond, condRanking, condProof, divInv, divProof},

	(* Probe integer inputs -6..6 to classify terminating vs diverging inputs *)
	reportProgress["Analyzing conditional termination and divergence witnesses...", 0.65];
	samples = Table[
		{k, simulateIntegerLoop[initExpr, guardExpr, stepExpr, k, Min[maxSteps, 60]]},
		{k, -6, 6}
	];
	termInputs = First /@ Select[samples, Last[#] === "Terminated" &];
	divInputs = First /@ Select[samples, Last[#] === "Diverged" &];

	If[ divInputs === {},
		(* Try LLM ranking function if enabled *)
		If[ useLLMQ[methodOpt],
			reportProgress["Querying LLMFunction for candidate ranking function...", 0.85];
			With[{llmRes = tryLLMRankingFunction[intsEnv, heldSym, spec, llmEval, remainingBudget[30]]},
				If[ AssociationQ[llmRes],
					llmRes,
					<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>
				]
			],
			<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>
		],

		witnessN = First[SortBy[divInputs, {Abs[#], If[# < 0, 1, 0]} &]];
		divInv = synthesizeDivergenceInvariant[initExpr, guardExpr, stepExpr, witnessN];
		divProof = If[ divInv =!= None && Lookup[spec, "CallAlwaysMade", True],
			proveDivergenceInvariantInKernel[intsEnv, initExpr, guardExpr, stepExpr, witnessN, divInv],
			Failure["NoDivInv", <||>]
		];

		Which[
			(* Purely non-terminating; a witness without a proof is no result, the run it simulates may not be the
			   evaluation's *)
			termInputs === {} && FailureQ[divProof],
				<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>,

			termInputs === {},
				<|
					"Status" -> "NonTerminating",
					"Target" -> HoldForm[symbol],
					"Witness" -> <|spec["ParamName"] -> witnessN|>,
					"DivergenceInvariant" -> loopDisplay[divInv, spec],
					"Statement" -> divProof["Statement"],
					"Proof" -> divProof,
					"Method" -> "DivergenceInvariant",
					"Verified" -> True
				|>,

			True,

			(* Conditionally terminating: synthesize precondition A(n) and ranking function under A(n) *)
			precond = synthesizeTerminationPrecondition[initExpr, guardExpr, stepExpr, termInputs, divInputs];
			condRanking = If[ precond =!= None,
				synthesizeAffineRankingFunction[guardExpr, stepExpr, precond["StateInvariant"]],
				None
			];
			condProof = If[ AssociationQ[condRanking],
				proveAffineRankingInKernel[intsEnv, guardExpr, stepExpr, precond["StateInvariant"], condRanking["Measure"]],
				Failure["NoCondProof", <||>]
			];
			If[ ! FailureQ[condProof],
				(* the divergence outside the precondition is reported only with its proof *)
				If[FailureQ[divProof], KeyDrop[#, {"NonTerminationWitness", "DivergenceInvariant", "NonTerminationProof"}], #] & @ <|
					"Status" -> "ConditionallyTerminating",
					"Target" -> HoldForm[symbol],
					"Precondition" -> precond["Display"],
					"Measure" -> loopDisplay[condRanking["Measure"], spec],
					"TerminationProof" -> condProof,
					"Proof" -> condProof,
					"NonTerminationWitness" -> <|spec["ParamName"] -> witnessN|>,
					"DivergenceInvariant" -> loopDisplay[divInv, spec],
					"NonTerminationProof" -> divProof,
					"Method" -> "ConditionalRankingAndDivergence",
					"Verified" -> True
				|>,

				If[ ! FailureQ[divProof],
					<|
						"Status" -> "NonTerminating",
						"Target" -> HoldForm[symbol],
						"Witness" -> <|spec["ParamName"] -> witnessN|>,
						"DivergenceInvariant" -> loopDisplay[divInv, spec],
						"Proof" -> divProof,
						"Method" -> "DivergenceInvariant",
						"Verified" -> True
					|>,
					<|"Status" -> "Undetermined", "Target" -> HoldForm[symbol], "Proof" -> None, "Method" -> "SearchExhausted", "Verified" -> False|>
				]
			]
		]
	]
]

simulateIntegerLoop[initExpr_, guardExpr_, stepExpr_, nVal_Integer, maxSteps_Integer] := Module[{iVal, k = 0},
	iVal = Quiet[ReplaceAll[initExpr, \[FormalN] -> nVal]];
	If[ ! IntegerQ[iVal],
		"Unknown",
		While[ k < maxSteps && TrueQ[Quiet[ReplaceAll[guardExpr, {\[FormalN] -> nVal, \[FormalI] -> iVal}]]],
			iVal = Quiet[ReplaceAll[stepExpr, {\[FormalN] -> nVal, \[FormalI] -> iVal}]];
			If[! IntegerQ[iVal], Break[]];
			k = k + 1
		];
		If[k < maxSteps, "Terminated", "Diverged"]
	]
]

(* an expression of a loop's formal variables with the loop's names, its parameter for \[FormalN] and the variable it
   steps for \[FormalI]: of a recursion f[n] -> f[n - 1] both are n, so that its measure reads n *)
loopDisplay[None, _] := None
loopDisplay[expression_, spec_Association] := ReplaceAll[expression, {\[FormalN] -> spec["ParamName"], \[FormalI] -> spec["StateName"]}]

(* Farkas / quantifier-elimination synthesis of an affine ranking function mu(n, i) = c0 + c1*n + c2*i
   satisfying: inv && guard => mu(n, i) >= 0 && mu(n, step(i)) <= mu(n, i) - 1 *)
synthesizeAffineRankingFunction[guardExpr_, stepExpr_, invExpr_] := Module[
	{c0 = \[FormalA], c1 = \[FormalB], c2 = \[FormalC], mu, muNext, cond, resolved, sol, vals, measureExpr},
	mu = c0 + c1 * \[FormalN] + c2 * \[FormalI];
	muNext = ReplaceAll[mu, \[FormalI] -> stepExpr];
	cond = ForAll[{\[FormalN], \[FormalI]}, Implies[invExpr && guardExpr, mu >= 0 && muNext <= mu - 1]];
	resolved = TimeConstrained[Quiet @ Resolve[cond, Reals], 3, $Aborted];
	If[ resolved === $Aborted || resolved === False,
		None,

		sol = TimeConstrained[
			Quiet @ FindInstance[resolved && -10 <= c0 <= 10 && -5 <= c1 <= 5 && -5 <= c2 <= 5, {c0, c1, c2}, Integers],
			2,
			{}
		];
		If[ ! MatchQ[sol, {_List, ___}],
			None,

			measureExpr = Simplify[ReplaceAll[mu, First[sol]]];
			<|
				"Measure" -> measureExpr,
				"MeasureDisplay" -> ReplaceAll[measureExpr, {\[FormalN] -> "n", \[FormalI] -> "i"}]
			|>
		]
	]
]

(* Kernel-prove the descent theorem in TypeTheoryEnvironment["Integers"]:
   ForAll[{Typed[n, Integers], Typed[i, Integers]}, Implies[inv && guard, 0 <= mu[n, i] && mu[n, step[i]] < mu[n, i]]] *)
proveAffineRankingInKernel[intsEnv_, guardExpr_, stepExpr_, invExpr_, measureExpr_] := Module[
	{nId, iId, ctx, symMap, guardCore, invCore, muCore, muNextCore, nonNegCore, decCore, p1, p2},
	nId = freshFreeVariable[];
	iId = freshFreeVariable[];
	ctx = extendContext[extendContext[<||>, nId, HoldComplete["n"], coreIntegers[], "Explicit"], iId, HoldComplete["i"], coreIntegers[], "Explicit"];
	symMap = Association[\[FormalN] -> nId, \[FormalI] -> iId];
	guardCore = wlCondToCoreIn[intsEnv, symMap, Integers, normalizeIntegerGuard[guardExpr]];
	invCore = If[invExpr === True, coreTrue[], wlCondToCoreIn[intsEnv, symMap, Integers, normalizeIntegerGuard[invExpr]]];
	muCore = wlExprToCoreIn[intsEnv, symMap, Integers, Expand[measureExpr]];
	muNextCore = wlExprToCoreIn[intsEnv, symMap, Integers, Expand[ReplaceAll[measureExpr, \[FormalI] -> stepExpr]]];
	If[ MemberQ[{guardCore, invCore, muCore, muNextCore}, $Failed],
		Failure["UntranslatableLoop", <||>],

		nonNegCore = coreIntegerLessEqual[coreIntegerLiteral[0], muCore];
		decCore = coreIntegerLess[muNextCore, muCore];
		(* Prove nonNeg and dec separately, then combine with andIntroduction into one kernel-checked theorem. *)
		With[
			{
				hypWrap = Function[concl,
					If[ invExpr === True,
						makeDependentFunctionType[ctx, {nId, iId}, coreImplication[guardCore, concl]],
						makeDependentFunctionType[ctx, {nId, iId}, coreImplication[invCore, coreImplication[guardCore, concl]]]
					]
				]
			},
			{
				stmt1 = hypWrap[nonNegCore],
				stmt2 = hypWrap[decCore],
				combinedStmt = hypWrap[coreConjunction[nonNegCore, decCore]]
			},
			p1 = proveIntegerImplicationGuard[intsEnv, stmt1];
			p2 = proveIntegerImplicationGuard[intsEnv, stmt2];
			If[ FailureQ[p1] || FailureQ[p2],
				Failure["RankingProofFailed", <||>],

				(* Combine p1 and p2 into a single kernel-checked proof of combinedStmt. *)
				combineTwoImplicationProofs[intsEnv, combinedStmt, p1, p2, nonNegCore, decCore, invExpr =!= True]
			]
		]
	]
]

normalizeIntegerGuard[Not[a_ == b_]] := (a != b)
normalizeIntegerGuard[a_ > b_] := (b < a)
normalizeIntegerGuard[a_ >= b_] := (b <= a)
normalizeIntegerGuard[And[a_, b__]] := And @@ (normalizeIntegerGuard /@ {a, b})
normalizeIntegerGuard[other_] := other

(* Prove ForAll[n, i, (inv =>) guard => ineq] in Integers, unpacking conjunctions in guard/inv and handling != via case-split or direct integer linear arithmetic *)
proveIntegerImplicationGuard[intsEnv_, stmtCore_] := Module[{st, intro, unpacked, closed},
	st = newProofState[intsEnv, stmtCore, {}];
	intro = introduceAll[st];
	unpacked = Quiet @ catchKernelFailure[unpackConjunctionHypotheses[intro]];
	If[FailureQ[unpacked], unpacked = intro];
	closed = Quiet @ catchKernelFailure[proveIntegerLinearInState[unpacked]];
	If[ ! FailureQ[closed] && goalsClosedQ[closed],
		verifyProofInKernel[intsEnv, stmtCore, {}, closed],
		(* Also try if guard is i != 0 and inv is 0 <= i -> in fact 0 <= i && i != 0 implies 1 <= i. *)
		closed = Quiet @ catchKernelFailure[proveIntegerLinearWithDisequality[unpacked]];
		verifyProofInKernel[intsEnv, stmtCore, {}, closed]
	]
]

(* Handle hypotheses containing both integerLessEqual[0, i] and Not[i == 0]: unpack 0 <= i into i == 0 + k, Cases on k : ℕ.
   k = 0 gives i == 0 (contradicting Not[i == 0]); k = m + 1 gives i == m + 1 (so 1 <= i). *)
proveIntegerLinearWithDisequality[proof_TypeTheoryProof] := Module[
	{d = First[proof], g, ctx, env, neqId, targetVar, leId, unpacked, kId, eqId, splitSt, closed},
	g = First[d["Goals"]];
	ctx = currentGoal[d, g]["Context"];
	env = d["Environment"];
	neqId = SelectFirst[Keys[ctx], Function[id, MatchQ[
		weakHeadNormalForm[env, ctx, ctx[id]["Type"]],
		dependentFunctionType[_, application[application[application[constantReference[HoldComplete[Equal], _], _], freeVariable[_]], _], constantReference[HoldComplete[False], _], _]
	]], None];
	If[ neqId === None,
		Failure["NoDisequality", <||>],

		(* Unpack all integer inequalities first, then Cases on the first slack natural variable k *)
		With[{goalInfo = extractIntegerOrderGoal[env, ctx, currentGoal[d, g]["Type"]]},
			If[ ! MatchQ[goalInfo, {_, _, _}],
				Failure["NotOrderGoal", <||>],

				With[{intIneqIds = Select[Keys[ctx], Function[id, MatchQ[extractIntegerOrderGoal[env, ctx, ctx[id]["Type"]], {_, _, _}]]]},
					If[ intIneqIds === {},
						Failure["NoIntIneq", <||>],

						With[{unpackedPair = unpackOneIntegerIneq[proof, First[intIneqIds], {}]},
							{st1 = First[unpackedPair], sl = Last[unpackedPair]},
							If[ FailureQ[st1] || sl === {},
								Failure["UnpackFailed", <||>],

								kId = First[First[sl]];
								With[{kName = currentGoal[First[st1], First[First[st1]["Goals"]]]["Context"][kId]["Name"]},
									splitSt = Quiet @ catchKernelFailure[Replace[kName, HoldComplete[sym_] :> TypeTheoryTactic["Cases", sym][st1]]];
									If[ FailureQ[splitSt],
										splitSt,

										(* Branch 1 (k = 0): derive contradiction from eq : i == 0 + 0 and neq : i != 0.
										   Branch 2 (k = m + 1): prove goal by proveIntegerLinearInState. *)
										closeAllGoalsWith[splitSt, Function[cur,
											With[{sub = introduceAll[cur]},
												With[{res1 = Quiet @ catchKernelFailure[proveIntegerLinearInState[sub]]},
													If[ ! FailureQ[res1] && res1["Goals"] === {},
														res1,
														closeDisequalityZeroBranch[sub, neqId]
													]
												]
											]
										]]
									]
								]
							]
						]
					]
				]
			]
		]
	]
]

closeDisequalityZeroBranch[proof_TypeTheoryProof, neqId_Integer] := Module[{d = First[proof], g, ctx, env, eqTarget, eqGoalId, stepSt, closed},
	g = First[d["Goals"]];
	ctx = currentGoal[d, g]["Context"];
	env = d["Environment"];
	eqTarget = Replace[weakHeadNormalForm[env, ctx, ctx[neqId]["Type"]], dependentFunctionType[_, lhs_, _, _] :> lhs, _ :> None];
	If[ eqTarget === None,
		Failure["NoNeqTarget", <||>],

		eqGoalId = freshMetavariableId[];
		stepSt = proofState @ solveGoal[
			d,
			g,
			makeApplication[coreConstant[HoldComplete["falseElimination"]], {currentGoal[d, g]["Type"], Construct[application, freeVariable[neqId], metavariable[eqGoalId]]}],
			{eqGoalId -> <|"Context" -> ctx, "Type" -> eqTarget, "Case" -> None|>}
		];
		closed = Quiet @ catchKernelFailure[TypeTheoryTactic["PolynomialReduce"][stepSt]];
		If[! FailureQ[closed] && goalsClosedQ[closed], closed, Quiet @ catchKernelFailure[TypeTheoryTactic["Ring"][stepSt]]]
	]
]

combineTwoImplicationProofs[env_, combinedStmt_, p1_TypeTheoryProof, p2_TypeTheoryProof, _, _, _] := Module[
	{st, intro, d, g, cur, ctx, ids, goalAnd, leftC, rightC, t1 = completedProofTerm[p1], t2 = completedProofTerm[p2], applied1, applied2, conjTerm, solved},
	st = newProofState[env, combinedStmt, {}];
	intro = introduceAll[st];
	d = First[intro];
	g = First[d["Goals"]];
	cur = currentGoal[d, g];
	ctx = cur["Context"];
	ids = Keys[ctx];
	goalAnd = weakHeadNormalForm[env, ctx, cur["Type"]];
	leftC = Last[First[goalAnd]];
	rightC = Last[goalAnd];
	applied1 = makeApplication[t1, freeVariable /@ ids];
	applied2 = makeApplication[t2, freeVariable /@ ids];
	conjTerm = makeApplication[coreConstant[HoldComplete["andIntroduction"]], {leftC, rightC, applied1, applied2}];
	solved = proofState @ solveGoal[d, g, conjTerm, {}];
	verifyProofInKernel[env, combinedStmt, {}, solved]
]

(* Synthesize a divergence invariant I(n, i) satisfied at init(witnessN), implying guard, and preserved by step *)
synthesizeDivergenceInvariant[initExpr_, guardExpr_, stepExpr_, witnessN_Integer] := Module[{candidates, initVal},
	initVal = Quiet[ReplaceAll[initExpr, \[FormalN] -> witnessN]];
	candidates = {
		\[FormalI] <= -1,
		\[FormalI] <= initVal,
		\[FormalI] >= 1,
		\[FormalI] >= initVal,
		\[FormalI] >= \[FormalN] && \[FormalI] >= 1,
		\[FormalI] <= \[FormalN] && \[FormalI] <= -1
	};
	SelectFirst[
		candidates,
		Function[inv,
			TrueQ[Quiet[ReplaceAll[inv, {\[FormalN] -> witnessN, \[FormalI] -> initVal}]]] &&
			TrueQ[TimeConstrained[Quiet @ Resolve[ForAll[{\[FormalI]}, Implies[ReplaceAll[inv, \[FormalN] -> witnessN], ReplaceAll[guardExpr, \[FormalN] -> witnessN] && ReplaceAll[inv, {\[FormalN] -> witnessN, \[FormalI] -> ReplaceAll[stepExpr, \[FormalN] -> witnessN]}]]], Integers], 1.5, False]]
		],
		None
	]
]

(* Kernel-prove the divergence invariant at witnessN:
   I(init(witnessN)) && ForAll[i : Integers, I(i) => (guard(i) && I(step(i)))]. *)
proveDivergenceInvariantInKernel[intsEnv_, initExpr_, guardExpr_, stepExpr_, witnessN_Integer, invExpr_] := Module[
	{initVal, invInst, guardInst, stepInst, iId, ctx, revMap, invCore, guardCore, invStepCore, initInvCore, pInit, pStep, pGuard, combined},
	initVal = Quiet[ReplaceAll[initExpr, \[FormalN] -> witnessN]];
	invInst = ReplaceAll[invExpr, \[FormalN] -> witnessN];
	guardInst = ReplaceAll[guardExpr, \[FormalN] -> witnessN];
	stepInst = ReplaceAll[stepExpr, \[FormalN] -> witnessN];
	iId = freshFreeVariable[];
	ctx = extendContext[<||>, iId, HoldComplete["i"], coreIntegers[], "Explicit"];
	revMap = Association[\[FormalI] -> iId];
	initInvCore = wlCondToCoreIn[intsEnv, <||>, Integers, normalizeIntegerGuard[ReplaceAll[invInst, \[FormalI] -> initVal]]];
	invCore = wlCondToCoreIn[intsEnv, revMap, Integers, normalizeIntegerGuard[invInst]];
	invStepCore = wlCondToCoreIn[intsEnv, revMap, Integers, normalizeIntegerGuard[ReplaceAll[invInst, \[FormalI] -> stepInst]]];
	guardCore = wlCondToCoreIn[intsEnv, revMap, Integers, normalizeIntegerGuard[guardInst]];
	If[ MemberQ[{initInvCore, invCore, invStepCore, guardCore}, $Failed],
		Failure["UntranslatableDivergence", <||>],

		With[
			{
				stepStmt = makeDependentFunctionType[ctx, {iId}, coreImplication[invCore, invStepCore]],
				guardStmt = makeDependentFunctionType[ctx, {iId}, coreImplication[invCore, guardCore]]
			},
			pInit = enhancedProveCore[intsEnv, initInvCore, {}, budgetScaled[1.5]];
			pStep = proveIntegerImplicationGuard[intsEnv, stepStmt];
			pGuard = proveIntegerImplicationGuard[intsEnv, guardStmt];
			(* Even if guard is i != 0 (not an order inequality), prove i <= -1 => i != 0. *)
			If[ FailureQ[pGuard],
				pGuard = proveIntegerOrderImpliesDisequality[intsEnv, guardStmt]
			];
			(* A recursion with no base test has the guard True *)
			If[ FailureQ[pGuard] && guardInst === True,
				pGuard = enhancedProveCore[intsEnv, guardStmt, {}, budgetScaled[1.5]]
			];
			If[ FailureQ[pInit] || FailureQ[pStep] || FailureQ[pGuard],
				Failure["DivergenceProofFailed", <||>],

				(* Package into a single kernel-checked theorem: I(init) && (ForAll[i, I(i) => guard(i)] && ForAll[i, I(i) => I(step(i))]) *)
				With[
					{
						rightConj = coreConjunction[guardStmt, stepStmt],
						fullStmt = coreConjunction[initInvCore, coreConjunction[guardStmt, stepStmt]],
						st = newProofState[intsEnv, coreConjunction[initInvCore, coreConjunction[guardStmt, stepStmt]], {}]
					},
					{
						proofTerm = makeApplication[
							coreConstant[HoldComplete["andIntroduction"]],
							{
								initInvCore,
								rightConj,
								completedProofTerm[pInit],
								makeApplication[coreConstant[HoldComplete["andIntroduction"]], {guardStmt, stepStmt, completedProofTerm[pGuard], completedProofTerm[pStep]}]
							}
						]
					},
					verifyProofInKernel[intsEnv, fullStmt, {}, proofState @ solveGoal[First[st], First[First[st]["Goals"]], proofTerm, {}]]
				]
			]
		]
	]
]

(* Prove ForAll[i, i <= -1 => i != 0] or ForAll[i, 1 <= i => i != 0] in Integers *)
proveIntegerOrderImpliesDisequality[intsEnv_, stmtCore_] := Module[{st, intro, rew, d2, g2, ctx2, closedHyp, closed},
	st = newProofState[intsEnv, stmtCore, {}];
	(* Introduce with distinct explicit names so Rewrite ... "At" -> hLe unambiguously targets the order hypothesis. *)
	intro = Quiet @ catchKernelFailure[runTactics[st, {TypeTheoryTactic["Introduce", "iVal", "hOrder", "hEq"]}]];
	If[ FailureQ[intro],
		intro,

		rew = Quiet @ catchKernelFailure[TypeTheoryTactic["Rewrite", "hEq", "At" -> "hOrder"][intro]];
		If[ FailureQ[rew],
			Failure["RewriteAtFailed", <||>],

			d2 = First[rew];
			g2 = First[d2["Goals"]];
			ctx2 = currentGoal[d2, g2]["Context"];
			closedHyp = SelectFirst[Keys[ctx2], Function[id,
				! FailureQ[proveFromCore[intsEnv, coreNegation[intsEnv, ctx2[id]["Type"]], {}, {TypeTheoryTactic["Decide"]}]]
			], None];
			If[ closedHyp === None,
				Failure["NotContradictory", <||>],

				With[{negProof = proveFromCore[intsEnv, coreNegation[intsEnv, ctx2[closedHyp]["Type"]], {}, {TypeTheoryTactic["Decide"]}]},
					closed = proofState @ solveGoal[d2, g2, Construct[application, completedProofTerm[negProof], freeVariable[closedHyp]], {}];
					verifyProofInKernel[intsEnv, stmtCore, {}, closed]
				]
			]
		]
	]
]

(* Synthesize a clean termination precondition A(n) separating terminating inputs from diverging inputs *)
synthesizeTerminationPrecondition[initExpr_, guardExpr_, stepExpr_, termInputs_List, divInputs_List] := Module[{minTerm, maxTerm, candidates},
	minTerm = Min[termInputs];
	maxTerm = Max[termInputs];
	candidates = {
		<|"ParamCond" -> (0 <= \[FormalN]), "StateInvariant" -> (0 <= \[FormalI]), "Display" -> "0 <= n"|>,
		<|"ParamCond" -> (\[FormalN] <= 0), "StateInvariant" -> (\[FormalI] <= 0), "Display" -> "n <= 0"|>,
		<|"ParamCond" -> (1 <= \[FormalN]), "StateInvariant" -> (1 <= \[FormalI]), "Display" -> "1 <= n"|>,
		<|"ParamCond" -> (minTerm <= \[FormalN]), "StateInvariant" -> (minTerm <= \[FormalI]), "Display" -> ToString[minTerm] <> " <= n"|>
	};
	SelectFirst[
		candidates,
		Function[c,
			AllTrue[termInputs, Function[k, TrueQ[Quiet[ReplaceAll[c["ParamCond"], \[FormalN] -> k]]]]] &&
			AllTrue[divInputs, Function[k, ! TrueQ[Quiet[ReplaceAll[c["ParamCond"], \[FormalN] -> k]]]]]
		],
		None
	]
]
