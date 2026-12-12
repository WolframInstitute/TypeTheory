(* ::Package:: *)

(*
TypeTheoryAssumptions: the assumptions that turn a statement into a theorem, ranked: domain guards from Reduce,
residuals of tactics, missing axioms, refinements by counterexamples, algebraic properties of opaque operations, the
environment's predicates and comparisons of the statement's own terms, each proved sufficient by the kernel, or open
with the evidence of its instances.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryAssumptions]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryAssumptions::usage = "TypeTheoryAssumptions[proposition] finds ranked, sensible, non-vacuous, non-trivial assumptions that make proposition a kernel-checked theorem in the default environment.\n\
TypeTheoryAssumptions[proposition, environment] searches in environment.\n\
TypeTheoryAssumptions[openProof] extracts and simplifies sensible assumptions filling the open goals of an unfinished TypeTheoryProof.\n\
Returns a list of Associations <|\"Assumption\" -> term, \"Statement\" -> implication, \"Proof\" -> proof, ...|>.\n\
Options: Method -> Automatic, TimeConstraint -> 15, MaxItems -> 5, \"EquivalentConditions\" -> True, \"IncludeOpen\" -> False, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."


(* ::Section:: *)
(*Options and Attributes*)


Options[TypeTheoryAssumptions] = {
	Method -> Automatic,
	TimeConstraint -> 15,
	MaxItems -> 5,
	"EquivalentConditions" -> True,
	"IncludeOpen" -> False,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

SetAttributes[TypeTheoryAssumptions, HoldFirst]


(* ::Section:: *)
(*Function Definitions*)


(* Open TypeTheoryProof input (literal or held in a symbol): extract & simplify open goals as hole-filling assumptions *)
SetAttributes[openProofExpressionQ, HoldFirst]

openProofExpressionQ[_TypeTheoryProof] := True
openProofExpressionQ[symbol_Symbol] := MatchQ[symbol, _TypeTheoryProof] /; ValueQ[symbol]
openProofExpressionQ[_] := False

TypeTheoryAssumptions[openProof_, opts : OptionsPattern[]] /; openProofExpressionQ[openProof] :=
	catchKernelFailure @ assumptionsFromOpenProof[openProof, Hold[opts]]

TypeTheoryAssumptions[proposition_, opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findAssumptions[HoldComplete[proposition], Automatic, Hold[opts]]

TypeTheoryAssumptions[proposition_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findAssumptions[HoldComplete[proposition], environment, Hold[opts]]

assumptionsFromOpenProof[TypeTheoryProof[data_Association], Hold[opts___]] := Module[
	{environment = data["Environment"], uParams = data["UniverseParameters"], goals = data["Goals"], maxItems},
	maxItems = Replace[OptionValue[TypeTheoryAssumptions, {opts}, MaxItems], Except[_Integer?Positive] -> 5];
	If[ goals === {},
		{},

		Take[
			Function[goalId,
				With[{current = currentGoal[data, goalId]},
					{needed = neededContext[current["Context"], current["Type"]]},
					{abstracted = makeDependentFunctionType[needed, Keys[needed], current["Type"]]},
					{
						(* Verify that abstracted closes this goal when applied to the needed local variables *)
						hId = freshFreeVariable[],
						implicationCore = coreImplication[abstracted, makeDependentFunctionType[needed, Keys[needed], current["Type"]]]
					},
					{
						proof = proveFromCore[environment, implicationCore, uParams, {TypeTheoryTactic["Introduce"], TypeTheoryTactic["Assumption"]}]
					},
					<|
						"Assumption" -> coreToTypeTheoryTerm[environment, <||>, abstracted],
						"Statement" -> coreToTypeTheoryTerm[environment, <||>, implicationCore],
						"Proof" -> proof,
						"Scope" -> "GoalHole",
						"Witness" -> None,
						"Method" -> "OpenGoalAbstraction",
						"Verified" -> ! FailureQ[proof]
					|>
				]
			] /@ goals,
			UpTo[maxItems]
		]
	]
]

SetAttributes[findAssumptions, HoldFirst]

findAssumptions[HoldComplete[proposition_], environmentSpec_, Hold[opts___]] := Module[
	{resolved, environment, coreStmt, uParams, methodOpt, timeBudget, maxItems, allowEquiv, includeOpen, llmEval, progressOpt,
	 alreadyProved, unpacked, varContext, varIds, bodyCore, view, rawCandidates = {},deduped, totalCands, verified = {}, timedOut = {}, ranked},
	resolved = resolveProposition[proposition, environmentSpec];
	If[ FailureQ[resolved],
		resolved,

		environment = resolved["Environment"];
		coreStmt = resolved["CoreStatement"];
		uParams = resolved["UniverseParameters"];
		methodOpt = OptionValue[TypeTheoryAssumptions, {opts}, Method];
		timeBudget = Replace[OptionValue[TypeTheoryAssumptions, {opts}, TimeConstraint], Except[_?Positive] -> 15];
		maxItems = Replace[OptionValue[TypeTheoryAssumptions, {opts}, MaxItems], Except[_Integer?Positive] -> 5];
		allowEquiv = TrueQ[OptionValue[TypeTheoryAssumptions, {opts}, "EquivalentConditions"]];
		includeOpen = TrueQ[OptionValue[TypeTheoryAssumptions, {opts}, "IncludeOpen"]];
		llmEval = OptionValue[TypeTheoryAssumptions, {opts}, "LLMEvaluator"];
		progressOpt = OptionValue[TypeTheoryAssumptions, {opts}, ProgressReporting];

		Block[{$superfunctionScale = superfunctionScale[timeBudget]}, withSuperfunctionProgress["TypeTheoryAssumptions", progressOpt, timeBudget,
			(* If already provable, no extra assumptions are needed *)
			reportProgress["Checking whether proposition is already provable...", 0.08];
			alreadyProved = enhancedProveCore[environment, coreStmt, uParams, remainingBudget[budgetScaled[1.5]]];
			If[ ! FailureQ[alreadyProved],
				{},

				unpacked = peelLeadingDataBinders[environment, <||>, coreStmt];
				varContext = unpacked["Context"];
				varIds = unpacked["VariableIds"];
				bodyCore = unpacked["Body"];
				(* the candidates over variables of subtypes come from the statement over their elements, its guards as
				   premises, PrimeQ[n] of n ∶ {n ∶ ℕ /; n > 0}, and are about the elements again, PrimeQ[n〚element〛] *)
				view = elementView[environment, varContext, varIds, bodyCore];

				If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
					reportProgress["Running symbolic domain abduction...", 0.18];
					rawCandidates = Join[rawCandidates, abduceSymbolicDomain[environment, view["Context"], varIds, view["Body"], uParams]];
					If[ ! deadlineExceededQ[],
						reportProgress["Running tactic-residual and axiom-diff abduction...", 0.30];
						rawCandidates = Join[
							rawCandidates,
							abduceLemmaResiduals[environment, view["Context"], varIds, view["Body"], uParams],
							abduceAxiomDiff[environment, coreStmt, uParams]
						]
					];
					If[ ! deadlineExceededQ[],
						reportProgress["Running counterexample refinement and algebraic catalog...", 0.42];
						rawCandidates = Join[
							rawCandidates,
							abduceCounterexampleGuards[environment, view["Context"], varIds, view["Body"], coreStmt, uParams],
							abduceAlgebraicProperties[environment, coreStmt, uParams],
							abducePredicateGuards[environment, view["Context"], varIds, view["Body"], coreStmt, uParams],
							abduceComparisonGuards[environment, view["Context"], varIds, view["Body"]]
						]
					]
				];
				rawCandidates = If[ view["Subtypes"] === {},
					rawCandidates,
					Map[Function[candidate, If[ AssociationQ[candidate] && KeyExistsQ[candidate, "CoreAssumption"], Append[candidate, "CoreAssumption" -> elementsRestored[candidate["CoreAssumption"], view["Subtypes"]]], candidate]], rawCandidates]
				];

				If[ useLLMQ[methodOpt],
					reportProgress["Querying LLMFunction for candidate assumptions...", 0.50];
					rawCandidates = Join[rawCandidates, abduceViaLLM[environment, coreStmt, varContext, varIds, bodyCore, uParams, llmEval, remainingBudget[timeBudget]]]
				];

				(* Gate 1-3: Kernel proof, non-vacuity, non-triviality with progress & deadline guard *)
				deduped = SortBy[
					counterexampleFiltered[environment, varContext, varIds, bodyCore, deduplicateRawAssumptionCandidates[rawCandidates]],
					coreComplexity[#["CoreAssumption"]] &
				];
				totalCands = Length[deduped];
				MapIndexed[
					Function[{cand, idx},
						If[ ! deadlineExceededQ[] || verified === {},
							reportProgress[
								"Verifying assumption candidate " <> IntegerString[First[idx]] <> "/" <> IntegerString[totalCands] <> " in kernel...",
								0.55 + 0.35 * (First[idx] / Max[1, totalCands])
							];
							With[{res = verifyAndFilterAssumption[environment, coreStmt, varContext, varIds, bodyCore, uParams, cand, allowEquiv, includeOpen, Function[budgetScaled[2.5]]]},
								Which[
									AssociationQ[res], AppendTo[verified, res],
									MatchQ[res, Missing["TimedOut"]], AppendTo[timedOut, cand]
								]
							]
						]
					],
					deduped
				];

				(* Second pass: a candidate whose sufficiency proof ran out of time tries again with what is left of the budget;
				   where none is verified, the first two, the simplest, try again past the deadline too, as the first pass
				   goes on while none is: 1 <= c of a c == b c => a == b took 3 s of a 2.5 s share *)
				MapIndexed[
					Function[{cand, idx},
						With[{left = Length[timedOut] - First[idx] + 1, late = deadlineExceededQ[] && verified === {} && First[idx] <= 2},
							If[ late || (! deadlineExceededQ[] && retryProofBudget[budgetScaled[2.5], left] > budgetScaled[2.5]),
								reportProgress[
									"Retrying assumption candidate " <> IntegerString[First[idx]] <> "/" <> IntegerString[Length[timedOut]] <> " with more time...",
									0.90 + 0.05 * (First[idx] / Max[1, Length[timedOut]])
								];
								With[{res = verifyAndFilterAssumption[environment, coreStmt, varContext, varIds, bodyCore, uParams, cand, allowEquiv, includeOpen, Function[If[late, budgetScaled[6], retryProofBudget[budgetScaled[2.5], left]]]]},
									If[ AssociationQ[res],
										AppendTo[verified, res]
									]
								]
							]
						]
					],
					timedOut
				];

				(* Gate 4: Deduplication & Pareto weakness ranking *)
				reportProgress["Pruning and ranking verified assumptions...", 0.95];
				ranked = rankAndDeduplicateAssumptions[environment, varContext, varIds, uParams, verified];
				Take[ranked, UpTo[maxItems]]
			]
		]]
	]
]

(* the candidates once each, 0 + 1 <= c the same as 1 <= c *)
deduplicateRawAssumptionCandidates[candidates_List] := DeleteDuplicatesBy[candidates, Function[c, {c["Scope"], literalArithmeticFolded[c["CoreAssumption"]]}]]

(* The candidates without those an instance refutes: an assumption true at a counterexample of the statement cannot make
   it a theorem, as 0 <= c or 1 <= a of a c == b c => a == b at a = 1, b = 0, c = 0, and its proof would only take its
   time. The instances are about 400 tuples of the smallest values of natural numbers or integers, evaluated by the
   Wolfram Language; where the statement or a candidate does not translate, or no instance refutes the statement, the
   candidates are kept. *)
counterexampleFiltered[environment_, varContext_, varIds_List, bodyCore_, candidates_List] := With[
	{domains = Map[Function[id, numberDomainExtended[environment, varContext, varContext[id]["Type"]]], varIds]},
	If[ varIds === {} || Length[varIds] > 4 || ! SubsetQ[{NonNegativeIntegers, Integers}, domains],
		candidates,
		With[{variables = Table[Subscript[\[FormalX], k], {k, Length[varIds]}]},
			{varMap = AssociationThread[varIds, variables]},
			{body = Block[{$namedCalls = True}, corePropToWolfram[environment, varContext, varMap, bodyCore]]},
			{counterexamples = If[ body === $Failed, {}, Take[Select[instanceTuples[domains, 400], Function[tuple, instanceTruth[body, variables, tuple] === False]], UpTo[20]]]},
			Select[candidates, Function[candidate, Or[
				candidate["Scope"] =!= "Local",
				With[{guard = Block[{$namedCalls = True}, corePropToWolfram[environment, varContext, varMap, candidate["CoreAssumption"]]]},
					guard === $Failed || NoneTrue[counterexamples, Function[tuple, TrueQ[instanceTruth[guard, variables, tuple]]]]
				]
			]]]
		]
	]
]

(* Gates 1, 2, 3 for a single assumption candidate: the verified item, None when a gate rejects it, or
   Missing["TimedOut"] when its sufficiency proof ran out of time. proofBudget[] is that proof's time, reckoned when
   the proof starts. *)
verifyAndFilterAssumption[environment_, coreStmt_, varContext_, varIds_List, bodyCore_, uParams_List, cand_Association, allowEquiv_, includeOpen_, proofBudget_] := Module[
	{scope = cand["Scope"], coreA = literalArithmeticFolded[cand["CoreAssumption"]], method = cand["Method"],
	 targetBody, implCore, splitBody, proof, witness = None, isVacuous = False, isTrivial = False, equivCheck},

	(* Reject literal False or syntactically identical to body / whole statement *)
	If[ coreA === coreFalse[] || coreA === coreTrue[],
		None,

		targetBody = If[scope === "Local", bodyCore, coreStmt];
		If[ TrueQ[Quiet @ withKernelCaches[definitionallyEqualQ[environment, If[scope === "Local", varContext, <||>], coreA, targetBody]]],
			None,

			(* Reject if coreA contains targetBody as a top-level conjunct *)
			If[ MemberQ[flattenConjunctions[coreA], targetBody],
				None,

				(* Reject if bodyCore is H => C and coreA is literally C or implies C without using H *)
				splitBody = If[scope === "Local", splitPropositionalImplication[environment, varContext, bodyCore], <|"Premises" -> {}, "Consequent" -> coreStmt|>];
				If[ splitBody["Premises"] =!= {},
					With[{directCheck = makeDependentFunctionType[varContext, varIds, coreImplication[coreA, splitBody["Consequent"]]]},
						If[ coreA === splitBody["Consequent"] || ! FailureQ[enhancedProveCore[environment, directCheck, uParams, budgetScaled[0.4]]],
							isTrivial = True
						]
					]
				];
				If[ isTrivial,
					None,

					(* Build implication statement *)
					implCore = If[ scope === "Local",
						makeDependentFunctionType[varContext, varIds, coreImplication[coreA, bodyCore]],
						coreImplication[coreA, coreStmt]
					];

					(* Gate 2: Non-vacuity check *)
					{isVacuous, witness} = checkAssumptionNonVacuity[environment, varContext, varIds, coreA, scope, uParams];
					If[ isVacuous,
						None,

						(* Gate 1: Sufficiency (kernel proof of implication) *)
						proof = enhancedProveCore[environment, implCore, uParams, proofBudget[]];
						If[ FailureQ[proof] && ! includeOpen,
							If[ MatchQ[proof, Failure["TimedOut", _]], Missing["TimedOut"], None ],

							(* Gate 3: Non-triviality against semantic equivalence *)
							If[ ! FailureQ[proof],
								With[
									{
										revImpl = If[ scope === "Local",
											makeDependentFunctionType[varContext, varIds, coreImplication[bodyCore, coreA]],
											coreImplication[coreStmt, coreA]
										]
									},
									equivCheck = ! FailureQ[enhancedProveCore[environment, revImpl, uParams, budgetScaled[0.5]]];
									If[ equivCheck && (! allowEquiv || coreComplexity[coreA] >= coreComplexity[targetBody]),
										isTrivial = True
									]
								]
							];
							If[ isTrivial,
								None,

								Join[
									<|
										"Assumption" -> coreToTypeTheoryTerm[environment, If[scope === "Local", varContext, <||>], coreA],
										"Statement" -> coreToTypeTheoryTerm[environment, <||>, implCore],
										"Proof" -> If[FailureQ[proof], None, proof],
										"Witness" -> witness,
										"Scope" -> scope,
										"Method" -> method,
										"Verified" -> ! FailureQ[proof]
									|>,
									(* an open assumption has the evidence of the instances where it was found, in place of a proof *)
									If[ FailureQ[proof] && KeyExistsQ[Lookup[cand, "Extra", <||>], "Evidence"],
										<|"Evidence" -> cand["Extra"]["Evidence"]|>,
										<||>
									],
									<|
										"CoreAssumption" -> coreA,
										"Complexity" -> coreComplexity[coreA],
										"Extra" -> Lookup[cand, "Extra", <||>]
									|>
								]
							]
						]
					]
				]
			]
		]
	]
]

(* the term with each sum and product of two numbers the number it computes to, as the 0 + 1 <= c a domain's bound gives
   read 1 <= c *)
literalArithmeticFolded[term_] := ReplaceRepeated[term, {
	application[application[constantReference[HoldComplete[Plus], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{sum = Construct[naturalLiteral, a + b]}, sum /; True],
	application[application[constantReference[HoldComplete[Times], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{product = Construct[naturalLiteral, a b]}, product /; True]
}]

(* Check non-vacuity: reject if Not[Exists[xs, A]] (or Not[A]) is provable; certify witness if possible *)
checkAssumptionNonVacuity[environment_, varContext_, varIds_List, coreA_, "Local", uParams_List] := Module[{exCore, witProof, refProof},
	If[ varIds === {},
		checkAssumptionNonVacuity[environment, <||>, {}, coreA, "Global", uParams],

		exCore = wrapExistentialsCore[varContext, varIds, coreA];
		If[ exCore === None,
			{False, None},

			witProof = enhancedProveCore[environment, exCore, uParams, budgetScaled[0.8]];
			If[ ! FailureQ[witProof],
				{False, extractWitnessFromProof[environment, exCore, witProof]},

				refProof = enhancedProveCore[environment, coreNegation[environment, exCore], uParams, budgetScaled[0.5]];
				{! FailureQ[refProof], None}
			]
		]
	]
]

checkAssumptionNonVacuity[environment_, _, _, coreA_, "Global", uParams_List] := Module[{refProof},
	refProof = enhancedProveCore[environment, coreNegation[environment, coreA], uParams, budgetScaled[0.6]];
	{! FailureQ[refProof], None}
]

wrapExistentialsCore[context_, {}, body_] := body
wrapExistentialsCore[context_, {id_, rest___}, body_] := Module[{inner, entry = context[id]},
	inner = wrapExistentialsCore[context, {rest}, body];
	If[ inner === None,
		None,
		coreExists[entry["Type"], entry["Name"], abstractFreeVariable[inner, id], {1}]
	]
]

(* Gate 4: Deduplication and Pareto weakness ranking *)
rankAndDeduplicateAssumptions[environment_, varContext_, varIds_List, uParams_List, items_List] := Module[
	{localItems, globalItems, rankedLocal, rankedGlobal},
	localItems = Select[items, #["Scope"] === "Local" &];
	globalItems = Select[items, #["Scope"] =!= "Local" &];
	rankedLocal = paretoRankGroup[environment, varContext, varIds, uParams, localItems, True];
	rankedGlobal = paretoRankGroup[environment, <||>, {}, uParams, globalItems, False];
	KeyDrop[#, {"CoreAssumption", "Complexity", "Extra"}] & /@ Join[rankedLocal, rankedGlobal]
]

paretoRankGroup[environment_, varContext_, varIds_List, uParams_List, items_List, isLocal_] := Module[
	{n = Length[items], impliesMatrix, dedupIndices, dominatedCounts, kept},
	If[ n <= 1,
		items,

		impliesMatrix = Table[
			If[ i === j,
				True,
				With[
					{
						aI = First[Drop[items, i - 1]]["CoreAssumption"],
						aJ = First[Drop[items, j - 1]]["CoreAssumption"]
					},
					With[
						{
							impl = If[ isLocal,
								makeDependentFunctionType[varContext, varIds, coreImplication[aI, aJ]],
								coreImplication[aI, aJ]
							]
						},
						! FailureQ[enhancedProveCore[environment, impl, uParams, budgetScaled[0.8]]]
					]
				]
			],
			{i, n},
			{j, n}
		];
		(* Deduplicate mutually equivalent items, keeping the syntactically simplest *)
		dedupIndices = Fold[
			Function[{chosen, idx},
				With[
					{
						equivIdx = SelectFirst[chosen, Function[c,
							First[Drop[First[Drop[impliesMatrix, idx - 1]], c - 1]] &&
							First[Drop[First[Drop[impliesMatrix, c - 1]], idx - 1]]
						], None]
					},
					If[ equivIdx === None,
						Append[chosen, idx],
						If[ First[Drop[items, idx - 1]]["Complexity"] < First[Drop[items, equivIdx - 1]]["Complexity"],
							Append[DeleteCases[chosen, equivIdx], idx],
							chosen
						]
					]
				]
			],
			{},
			Range[n]
		];
		(* Score each survivor by how many other survivors strictly dominate (are strictly weaker than) it; a tie goes to
		   the earlier candidate, as SortBy would otherwise order tied items by their whole expressions, whose proofs name
		   environment stores by counters that differ from session to session *)
		kept = Function[idx,
			With[
				{
					item = First[Drop[items, idx - 1]],
					domCount = Count[dedupIndices, Function[other,
						other =!= idx &&
						First[Drop[First[Drop[impliesMatrix, idx - 1]], other - 1]] &&
						! First[Drop[First[Drop[impliesMatrix, other - 1]], idx - 1]]
					]]
				},
				{domCount, item["Complexity"], If[item["Witness"] =!= None, 0, 1], idx, item}
			]
		] /@ dedupIndices;
		Last /@ SortBy[kept, Most]
	]
]

(* ::Subsection:: *)
(*Symbolic Domain Abduction*)
abduceSymbolicDomain[environment_, varContext_, varIds_List, bodyCore_, uParams_List] := Module[
	{domains, wlVars, wlVarMap, wlCond, domCond, reduced, rawWlCandidates = {}, badVals, maxBad, nVar},
	If[ varIds === {},
		{},

		domains = AssociationMap[Function[id, numberDomainExtended[environment, varContext, varContext[id]["Type"]]], varIds];
		If[ ! AllTrue[Values[domains], # =!= None &],
			{},

			wlVars = Table[Subscript[\[FormalX], k], {k, Length[varIds]}];
			wlVarMap = AssociationThread[varIds, wlVars];
			wlCond = corePropToWolfram[environment, varContext, wlVarMap, bodyCore];
			If[ wlCond === $Failed,
				{},

				domCond = And @@ MapThread[Function[{v, d}, If[d === NonNegativeIntegers, v >= 0, True]], {wlVars, Values[domains]}];
				With[{wlDomain = If[MemberQ[Values[domains], Rationals], Reals, Integers]},
					reduced = TimeConstrained[Quiet @ Reduce[domCond && wlCond, wlVars, wlDomain], budgetScaled[2], $Aborted];
					If[ (reduced === $Aborted || MatchQ[reduced, _Reduce] || ! FreeQ[reduced, _C]) && wlDomain === Integers,
						reduced = TimeConstrained[Quiet @ Reduce[domCond && wlCond, wlVars, Reals], budgetScaled[2], $Aborted]
					]
				];
				If[ reduced =!= $Aborted && reduced =!= False && reduced =!= True && ! MatchQ[reduced, _Reduce],
					With[{simplified = TimeConstrained[Quiet @ Simplify[reduced, domCond], budgetScaled[1.5], reduced]},
						rawWlCandidates = Join[
							rawWlCandidates,
							If[simplified =!= reduced && simplified =!= True && simplified =!= False, {simplified}, {}],
							extractRegionsFromReduce[reduced, wlVars, Values[domains]]
						]
					]
				];

				(* Also handle 1-variable non-algebraic/exponential predicates over NonNegativeIntegers (e.g. n^2 <= 2^n) *)
				If[ Length[varIds] === 1 && First[Values[domains]] === NonNegativeIntegers,
					nVar = First[wlVars];
					badVals = Select[Range[0, 20], Function[k, ! TrueQ[Quiet[ReplaceAll[wlCond, nVar -> k]]]]];
					If[ badVals =!= {} && Length[badVals] <= 5,
						maxBad = Max[badVals];
						If[ AllTrue[Range[maxBad + 1, maxBad + 10], Function[k, TrueQ[Quiet[ReplaceAll[wlCond, nVar -> k]]]]],
							rawWlCandidates = Join[rawWlCandidates, {
								And @@ ((nVar != #) & /@ badVals),
								(maxBad + 1) <= nVar
							}]
						]
					]
				];

				(* Convert candidate WL formulas back into core TypeTheory terms *)
				DeleteCases[
					Function[wlFormula,
						With[{coreCand = wolframCondToCore[environment, varContext, AssociationThread[wlVars, varIds], domains, wlFormula]},
							If[ coreCand === $Failed,
								None,
								<|"Scope" -> "Local", "CoreAssumption" -> coreCand, "Method" -> "SymbolicDomain"|>
							]
						]
					] /@ DeleteDuplicates[rawWlCandidates],
					None
				]
			]
		]
	]
]

(* Extract clean candidate conditions from Reduce output, stripping redundant nonnegativity domain guards *)
extractRegionsFromReduce[reduced_, wlVars_List, domains_List] := Module[{expanded, cleaned, disjuncts, candidates = {}},
	expanded = Quiet[LogicalExpand[congruenceSolutions[reduced]]];
	cleaned = stripDomainGuards[expanded, wlVars, domains];
	If[ cleaned =!= True && cleaned =!= False,
		AppendTo[candidates, cleaned]
	];
	disjuncts = If[MatchQ[cleaned, _Or], List @@ cleaned, {cleaned}];
	Scan[
		Function[branch,
			With[{simp = stripDomainGuards[branch, wlVars, domains]},
				If[ simp =!= True && simp =!= False,
					AppendTo[candidates, simp];
					(* Also try each individual conjunct of a branch (e.g. b <= a from a > 0 && b <= a) *)
					If[ MatchQ[simp, _And],
						Scan[
							Function[conj,
								If[conj =!= True && conj =!= False, AppendTo[candidates, conj]]
							],
							List @@ simp
						]
					];
					(* Also generate clean variants like c != 0 alongside c >= 1 over NonNegativeIntegers *)
					Replace[simp, {
						(v_ >= 1 | 1 <= v_ | v_ > 0 | 0 < v_) /; MemberQ[wlVars, v] :> (AppendTo[candidates, v != 0]; AppendTo[candidates, 1 <= v]),
						(v_ != 0) /; MemberQ[wlVars, v] :> AppendTo[candidates, 1 <= v]
					}]
				]
			]
		],
		disjuncts
	];
	DeleteDuplicates[candidates]
]

(* A solution with a parameter, v == a C[k] + b over the integers, is the congruence Mod[v, a] == Mod[b, a], the condition
   it states with no parameter: 2 Quotient[n, 2] == n holds where n == 2 C[1], that is where Mod[n, 2] == 0. The
   parameter's own conditions, Element[C[k], Integers] and its bounds, go with it; a parameter met in any other way is
   left, and its candidate fails to translate. *)
congruenceSolutions[expression_] := Fold[
	Function[{current, parameter}, With[
		{
			converted = ReplaceAll[current, {
				Equal[v_, right_] /; FreeQ[v, parameter] && parametricLinearQ[right, parameter] :>
					With[{modulus = Abs[Coefficient[right, parameter]], offset = ReplaceAll[right, parameter -> 0]}, Mod[v, modulus] == Mod[offset, modulus]],
				Element[parameter, Integers] -> True,
				condition : (_Inequality | _LessEqual | _Less | _GreaterEqual | _Greater) /; ! FreeQ[condition, parameter] -> True
			}]
		},
		If[FreeQ[converted, parameter], converted, current]
	]],
	expression,
	DeleteDuplicates[Cases[expression, C[_Integer], {0, Infinity}]]
]

(* a C[k] + b with a a nonzero integer and b an integer *)
parametricLinearQ[right_, parameter_] := With[{coefficient = Coefficient[right, parameter]},
	IntegerQ[coefficient] && coefficient =!= 0 && IntegerQ[ReplaceAll[right, parameter -> 0]] && Expand[right - coefficient parameter - ReplaceAll[right, parameter -> 0]] === 0
]

(* ::Subsection:: *)
(*Tactic-Residual & Environment Lemma Abduction*)
abduceLemmaResiduals[environment_, varContext_, varIds_List, bodyCore_, uParams_List] := Module[
	{initProof, introduced, data, goal, current, goalHead, matchingLemmas, results = {}},
	initProof = newProofState[environment, makeDependentFunctionType[varContext, varIds, bodyCore], uParams];
	introduced = introduceAll[initProof];
	If[ FailureQ[introduced] || goalsClosedQ[introduced],
		{},

		data = First[introduced];
		goal = First[data["Goals"]];
		current = currentGoal[data, goal];
		goalHead = conclusionName[weakHeadNormalForm[environment, current["Context"], current["Type"]]];
		(* the theorems whose conclusion has the goal's head, none from a large environment (smallEnvironmentQ) *)
		matchingLemmas = Select[
			If[smallEnvironmentQ[environment], environmentNames[environment], {}],
			Function[name,
				With[{rec = constantRecord[environment, name]},
					rec["Kind"] === "Theorem" && conclusionName[rec["Type"]] === goalHead
				]
			]
		];
		(* Try applying up to 12 matching theorems within 2s; collect single simpler remaining subgoals *)
		TimeConstrained[
			Scan[
				Function[lemmaName,
					With[{applied = Quiet @ catchKernelFailure[Replace[lemmaName, HoldComplete[sym_] :> TypeTheoryTactic["Apply", sym][introduced]]]},
						If[ MatchQ[applied, _TypeTheoryProof] && ! goalsClosedQ[applied],
							With[{remaining = dischargeEasySubgoals[applied]},
								If[ MatchQ[remaining, _TypeTheoryProof] && Length[First[remaining]["Goals"]] === 1,
									With[{remData = First[remaining]},
										{remGoal = currentGoal[remData, First[remData["Goals"]]]},
										If[ SubsetQ[varIds, mentionedFreeVariables[remGoal["Type"]]] && coreComplexity[remGoal["Type"]] < coreComplexity[bodyCore],
											AppendTo[results, <|"Scope" -> "Local", "CoreAssumption" -> remGoal["Type"], "Method" -> "LemmaResidual", "Extra" -> <|"Lemma" -> nameToKey[lemmaName]|>|>]
										]
									]
								]
							]
						]
					]
				],
				Take[Reverse[matchingLemmas], UpTo[12]]
			],
			budgetScaled[2.0]
		];
		results
	]
]

dischargeEasySubgoals[proof_TypeTheoryProof] := Module[{data = First[proof], currentProof = proof},
	(* Try closing each goal with Assumption or Reflexivity or Decide; keep unsolved ones *)
	Do[
		If[ ! MatchQ[currentProof, _TypeTheoryProof] || goalsClosedQ[currentProof],
			Break[]
		];
		With[
			{
				attempt = SelectFirst[
					{
						Quiet @ catchKernelFailure[TypeTheoryTactic["Assumption"][currentProof]],
						Quiet @ catchKernelFailure[TypeTheoryTactic["Reflexivity"][currentProof]],
						Quiet @ catchKernelFailure[TypeTheoryTactic["Decide"][currentProof]]
					},
					Function[r, MatchQ[r, _TypeTheoryProof]],
					Failure["None", <||>]
				]
			},
			If[ MatchQ[attempt, _TypeTheoryProof],
				currentProof = attempt,
				Break[]
			]
		],
		{Length[data["Goals"]]}
	];
	currentProof
]

(* ::Subsection:: *)
(*Axiom Diff*)
abduceAxiomDiff[environment_, coreStmt_, uParams_List] := Module[{results = {}, emCore, pId, pCtx},
	If[ ! constantDeclaredQ[environment, HoldComplete["excludedMiddle"]] && constantDeclaredQ[environment, HoldComplete[Or]] && constantDeclaredQ[environment, HoldComplete[Not]],
		pId = freshFreeVariable[];
		pCtx = extendContext[<||>, pId, HoldComplete["p"], universeSort[0], "Explicit"];
		emCore = makeDependentFunctionType[pCtx, {pId}, coreDisjunction[freeVariable[pId], coreNegation[environment, freeVariable[pId]]]];
		AppendTo[results, <|
			"Scope" -> "Global",
			"CoreAssumption" -> emCore,
			"Method" -> "AxiomDiff",
			"Extra" -> <|"AxiomName" -> "excludedMiddle"|>
		|>]
	];
	results
]

(* ::Subsection:: *)
(*Counterexample-Guided Refinement*)
abduceCounterexampleGuards[environment_, varContext_, varIds_List, bodyCore_, coreStmt_, uParams_List] := Module[
	{negCore, ceProof, ceAssoc, results = {}},
	If[ varIds === {},
		{},

		negCore = coreNegation[environment, coreStmt];
		ceProof = Quiet @ catchKernelFailure[proveFromCore[environment, negCore, uParams, {TypeTheoryTactic["Counterexample"]}]];
		If[ FailureQ[ceProof],
			{},

			ceAssoc = extractCounterexampleFromProof[environment, coreStmt, ceProof];
			If[ ! AssociationQ[ceAssoc],
				{},

				(* For each variable in the counterexample, propose x != val and (if N) val + 1 <= x *)
				KeyValueMap[
					Function[{vName, val},
						With[{id = SelectFirst[varIds, Function[k, nameToKey[varContext[k]["Name"]] === vName], None]},
							If[ id =!= None && IntegerQ[val],
								With[{dom = numberDomainExtended[environment, varContext, varContext[id]["Type"]]},
									If[ dom === NonNegativeIntegers && val >= 0,
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreNegation[environment, coreEquality[coreNaturals[], freeVariable[id], naturalLiteral[val], {1}]],
											"Method" -> "CounterexampleRefinement"
										|>];
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreNaturalLessEqual[naturalLiteral[val + 1], freeVariable[id]],
											"Method" -> "CounterexampleRefinement"
										|>]
									];
									If[ dom === Integers,
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreNegation[environment, coreEquality[coreIntegers[], freeVariable[id], coreIntegerLiteral[val], {1}]],
											"Method" -> "CounterexampleRefinement"
										|>];
										AppendTo[results, <|
											"Scope" -> "Local",
											"CoreAssumption" -> coreIntegerLessEqual[coreIntegerLiteral[val + 1], freeVariable[id]],
											"Method" -> "CounterexampleRefinement"
										|>]
									]
								]
							]
						]
					],
					ceAssoc
				];
				results
			]
		]
	]
]

(* ::Subsection:: *)
(*Algebraic Property Catalog Abduction*)
abduceAlgebraicProperties[environment_, coreStmt_, uParams_List] := Module[
	{mentioned, opAxioms, singletons = {}, pairs = {}, workingSingletons},
	mentioned = DeleteDuplicates[Cases[coreStmt, constantReference[name_, _] :> name, {0, Infinity}]];
	opAxioms = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && ! MemberQ[$standardAxiomNames, name] && ! MatchQ[weakHeadNormalForm[environment, <||>, rec["Type"]], _universeSort]
		]
	]];
	If[ opAxioms === {},
		{},

		singletons = Catenate[algebraicPropertiesForConstant[environment, #] & /@ opAxioms];
		(* Check if any singleton already proves coreStmt; if not, also generate pairs *)
		workingSingletons = Select[singletons, Function[cand,
			! FailureQ[enhancedProveCore[environment, coreImplication[cand["CoreAssumption"], coreStmt], uParams, budgetScaled[0.8]]]
		]];
		If[ workingSingletons =!= {},
			workingSingletons,

			pairs = If[ Length[singletons] >= 2,
				Function[pair,
					<|
						"Scope" -> "Global",
						"CoreAssumption" -> coreConjunction[First[pair]["CoreAssumption"], Last[pair]["CoreAssumption"]],
						"Method" -> "AlgebraicCatalog"
					|>
				] /@ Take[Subsets[singletons, {2}], UpTo[15]],
				{}
			];
			Join[singletons, pairs]
		]
	]
]

algebraicPropertiesForConstant[environment_, name_HoldComplete] := Module[{type = weakHeadNormalForm[environment, <||>, constantRecord[environment, name]["Type"]], fRef = coreConstant[name]},
	Which[
		(* Unary operation f : T -> T *)
		MatchQ[type, dependentFunctionType[_, t_, t_, _] /; looseBoundRange[t] == 0],
			With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[]},
				{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
				{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
				{fx = Construct[application, fRef, freeVariable[x]], fy = Construct[application, fRef, freeVariable[y]]},
				{ffx = Construct[application, fRef, fx]},
				{
					(* Identity: ForAll[x, f[x] == x] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, fx, freeVariable[x], {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Involution: ForAll[x, f[f[x]] == x] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, ffx, freeVariable[x], {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Idempotent: ForAll[x, f[f[x]] == f[x]] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, ffx, fx, {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Injective: ForAll[x, y, f[x] == f[y] => x == y] *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[coreEquality[t, fx, fy, {1}], coreEquality[t, freeVariable[x], freeVariable[y], {1}]]], "Method" -> "AlgebraicCatalog"|>
				}
			],

		(* Binary operation f : T -> T -> T *)
		MatchQ[type, dependentFunctionType[_, t_, dependentFunctionType[_, t_, t_, _], _] /; looseBoundRange[t] == 0],
			With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[], z = freshFreeVariable[]},
				{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
				{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
				{ctx3 = extendContext[ctx2, z, HoldComplete["z"], t, "Explicit"]},
				{
					fxy = makeApplication[fRef, {freeVariable[x], freeVariable[y]}],
					fyx = makeApplication[fRef, {freeVariable[y], freeVariable[x]}],
					fxx = makeApplication[fRef, {freeVariable[x], freeVariable[x]}],
					fxyzL = makeApplication[fRef, {makeApplication[fRef, {freeVariable[x], freeVariable[y]}], freeVariable[z]}],
					fxyzR = makeApplication[fRef, {freeVariable[x], makeApplication[fRef, {freeVariable[y], freeVariable[z]}]}]
				},
				{
					(* Commutative *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreEquality[t, fxy, fyx, {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Associative *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx3, {x, y, z}, coreEquality[t, fxyzL, fxyzR, {1}]], "Method" -> "AlgebraicCatalog"|>,
					(* Idempotent *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, fxx, freeVariable[x], {1}]], "Method" -> "AlgebraicCatalog"|>
				}
			],

		(* Binary relation R : T -> T -> Prop *)
		MatchQ[type, dependentFunctionType[_, t_, dependentFunctionType[_, t_, universeSort[0], _], _] /; looseBoundRange[t] == 0],
			With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[], z = freshFreeVariable[]},
				{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
				{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
				{ctx3 = extendContext[ctx2, z, HoldComplete["z"], t, "Explicit"]},
				{
					rxx = makeApplication[fRef, {freeVariable[x], freeVariable[x]}],
					rxy = makeApplication[fRef, {freeVariable[x], freeVariable[y]}],
					ryx = makeApplication[fRef, {freeVariable[y], freeVariable[x]}],
					ryz = makeApplication[fRef, {freeVariable[y], freeVariable[z]}],
					rxz = makeApplication[fRef, {freeVariable[x], freeVariable[z]}]
				},
				{
					(* Reflexive *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx1, {x}, rxx], "Method" -> "AlgebraicCatalog"|>,
					(* Symmetric *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[rxy, ryx]], "Method" -> "AlgebraicCatalog"|>,
					(* Transitive *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx3, {x, y, z}, coreImplication[rxy, coreImplication[ryz, rxz]]], "Method" -> "AlgebraicCatalog"|>,
					(* Antisymmetric *)
					<|"Scope" -> "Global", "CoreAssumption" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[rxy, coreImplication[ryx, coreEquality[t, freeVariable[x], freeVariable[y], {1}]]]], "Method" -> "AlgebraicCatalog"|>
				}
			],

		True,
			{}
	]
]

(* ::Subsection:: *)
(*Predicate guards*)



(* The environment's predicates as guards: each predicate of one natural number or one integer that the environment names
   by a symbol, as PrimeQ or OddQ, applied to each variable of its type, is a candidate where the statement has a
   counterexample and the search finds none under the guard. The weakest come first, those the most instances meet;
   each carries its evidence, which an open assumption returns, as its proof is usually out of the heuristics' reach. *)
abducePredicateGuards[environment_, varContext_, varIds_List, bodyCore_, coreStmt_, uParams_List] := If[
	varIds === {} || Length[varIds] > 4 || instanceSearch[environment, coreStmt, 400, remainingBudget[budgetScaled[1]]]["Counterexamples"] === {},
	{},
	SortBy[
		Select[
			Catenate[Map[
				Function[id, Map[
					Function[guard, predicateGuardCandidate[environment, varContext, varIds, bodyCore, guard]],
					predicateGuards[environment, numberDomainExtended[environment, varContext, varContext[id]["Type"]], freeVariable[id]]
				]],
				varIds
			]],
			AssociationQ
		],
		Function[candidate, -candidate["Extra"]["Evidence"]["Checked"]]
	]
]

(* the guards of a variable: the predicates of its domain applied to it, and for a natural number those of the
   integers, applied to it as an integer *)
predicateGuards[environment_, NonNegativeIntegers, variable_] := Join[
	Map[Function[predicate, Construct[application, coreConstant[predicate], variable]], environmentPredicates[environment, NonNegativeIntegers]],
	Map[Function[predicate, Construct[application, coreConstant[predicate], coreIntegerOfNatural[variable]]], environmentPredicates[environment, Integers]]
]

predicateGuards[environment_, Integers, variable_] :=
	Map[Function[predicate, Construct[application, coreConstant[predicate], variable]], environmentPredicates[environment, Integers]]

predicateGuards[_, _, _] := {}

(* A proposed hypothesis is evidence only where both it and the premises already in the statement hold.
   Keep a negation as the conclusion, even in a library that writes it as an implication of False. Do not
   unfold a predicate to look for more premises: its own definition may well be an implication. *)
guardedConclusion::usage = "guardedConclusion[statement, guards] gives the conclusion and guards with the statement's premises added."
guardedConclusion[dependentFunctionType[_, premise_, conclusion_, _], guards_List] /;
	conclusion =!= coreFalse[] && looseBoundRange[conclusion] === 0 :=
	guardedConclusion[conclusion, Append[guards, premise]]
guardedConclusion[statement_, guards_List] := {statement, guards}

(* the guard where the search finds no counterexample under it, with the instances it found true; None otherwise *)
predicateGuardCandidate[environment_, varContext_, varIds_, bodyCore_, guard_] := With[
	{search = If[ deadlineExceededQ[],
		<|"Counterexamples" -> {}, "Checked" -> 0|>,
		With[{parts = guardedConclusion[bodyCore, {guard}]},
			instanceSearch[environment, varContext, varIds, First[parts], Last[parts], 600, remainingBudget[budgetScaled[1]]]
		]
	]},
	If[ search["Counterexamples"] === {} && search["Checked"] > 0,
		<|"Scope" -> "Local", "CoreAssumption" -> guard, "Method" -> "PredicateGuard", "Extra" -> <|"Evidence" -> KeyTake[search, {"Checked", "Bound"}]|>|>,
		None
	]
]

(* the predicates of a domain, NonNegativeIntegers or Integers, that the environment names by symbols: constants of type
   domain -> Prop, in the order they were declared; none from an environment of more than 5000 constants *)
environmentPredicates[environment_, domain : NonNegativeIntegers | Integers] := If[ ! smallEnvironmentQ[environment],
	{},
	Select[
		Cases[environmentNames[environment], HoldComplete[_Symbol]],
		Function[name, MatchQ[
			Quiet[catchKernelFailure[constantStatementRecord[environment, name]["Type"]]],
			dependentFunctionType[_, constantReference[HoldComplete[domain], {}], universeSort[0], _]
		]]
	]
]

environmentPredicates[_, _] := {}

(* ::Subsection:: *)
(*Comparison guards*)



(* Comparisons of the statement's own terms as guards, u < v, u <= v and u == 0 for terms u and v of its natural numbers
   or its integers, as Mod[a, s] + Mod[b, s] < s of Mod[a + b, s] == Mod[a, s] + Mod[b, s], where Reduce solves nothing
   with a remainder in it. A guard is a candidate where the instances show a counterexample to the statement, none under
   the guard, and at least three that meet it; the weakest come first, those the most instances meet, and four at most
   go on to their proofs. *)
abduceComparisonGuards[environment_, varContext_, varIds_List, bodyCore_] := Module[
	{domains, domain, variables, varMap, body, terms, values, tuples, truths, premiseTruths, sides, guards},
	domains = Map[Function[id, numberDomainExtended[environment, varContext, varContext[id]["Type"]]], varIds];
	If[ varIds === {} || Length[varIds] > 4 || Length[DeleteDuplicates[domains]] =!= 1 || ! MemberQ[{NonNegativeIntegers, Integers}, First[domains]] || deadlineExceededQ[],
		{},
		domain = First[domains];
		variables = Table[Subscript[\[FormalX], k], {k, Length[varIds]}];
		varMap = AssociationThread[varIds, variables];
		body = Block[{$namedCalls = True}, corePropToWolfram[environment, varContext, varMap, bodyCore]];
		terms = comparisonTerms[domain, varIds, bodyCore];
		tuples = instanceTuples[domains, 400];
		If[ body === $Failed || Length[terms] < 2,
			{},
			truths = Map[Function[tuple, instanceTruth[body, variables, tuple]], tuples];
			(* an instance meets a guard only where it meets the statement's premises too: a guard that contradicts them
			   makes the statement hold vacuously *)
			premiseTruths = With[{premise = Replace[body, {Implies[premise_, _] :> premise, _ -> True}]},
				Map[Function[tuple, instanceTruth[premise, variables, tuple]], tuples]
			];
			(* and no guard compares the two sides of the conclusion, a strengthening of it *)
			sides = conclusionSides[bodyCore];
			(* each term's value at each instance, the instances where every term has one *)
			values = Map[
				Function[term, With[{wolfram = coreExprToWolfram[environment, varContext, varMap, term]},
					Map[Function[tuple, Quiet[ReplaceAll[wolfram, Thread[variables -> tuple]]]], tuples]
				]],
				terms
			];
			If[ ! MemberQ[truths, False],
				{},
				guards = Join[
					Catenate[Map[
						Function[pair, {{Less, First[pair], "Term" -> Last[pair]}, {LessEqual, First[pair], "Term" -> Last[pair]}}],
						Select[Tuples[Range[Length[terms]], 2], Function[pair, First[pair] =!= Last[pair] && ! SubsetQ[sides, Map[Function[index, Extract[terms, index]], pair]]]]
					]],
					Map[Function[index, {Equal, index, "Number" -> 0}], Range[Length[terms]]]
				];
				Take[
					SortBy[
						DeleteCases[Map[Function[guard, comparisonGuardCandidate[environment, domain, terms, values, truths, premiseTruths, guard, Max[Abs[Flatten[tuples]]]]], guards], None],
						Function[candidate, -candidate["Extra"]["Evidence"]["Checked"]]
					],
					UpTo[4]
				]
			]
		]
	]
]

(* the guard as a candidate where no instance meeting it is a counterexample and at least three meet it, None otherwise *)
comparisonGuardCandidate[environment_, domain_, terms_List, values_List, truths_List, premiseTruths_List, {relation_, first_Integer, second_Rule}, bound_] := With[
	{
		met = MapThread[
			Function[{left, right, premise}, IntegerQ[left] && IntegerQ[right] && TrueQ[relation[left, right]] && TrueQ[premise]],
			{Extract[values, first], Replace[second, {("Term" -> index_) :> Extract[values, index], ("Number" -> number_) :> ConstantArray[number, Length[truths]]}], premiseTruths}
		]
	},
	If[ Count[met, True] >= 3 && ! MemberQ[Pick[truths, met], Except[True]],
		With[
			{
				left = Extract[terms, first],
				right = Replace[second, {("Term" -> index_) :> Extract[terms, index], ("Number" -> number_) :> wlExprToCoreIn[environment, <||>, domain, number]}]
			},
			<|
				"Scope" -> "Local",
				"CoreAssumption" -> Replace[relation, {
					Less :> domainLessCore[domain, left, right],
					LessEqual :> domainLessEqualCore[domain, left, right],
					Equal :> coreEquality[domainTypeCore[domain], left, right, {1}]
				}],
				"Method" -> "ComparisonGuard",
				"Extra" -> <|"Evidence" -> <|"Checked" -> Count[met, True], "Bound" -> bound|>|>
			|>
		],
		None
	]
]

(* the two sides of the relation a statement concludes, past its premises; none where it concludes no relation *)
conclusionSides[dependentFunctionType[_, _, codomain_, _]] /; looseBoundRange[codomain] == 0 := conclusionSides[codomain]
conclusionSides[application[application[relation_, left_], right_]] := {left, right}
conclusionSides[_] := {}

(* the statement's terms of its domain, its variables and the applications of its arithmetic with them, the smallest
   first, ten at most *)
comparisonTerms[domain_, varIds_List, bodyCore_] := Take[
	SortBy[
		DeleteDuplicates[Cases[bodyCore, term : (_freeVariable | _application) /; comparisonTermQ[domain, varIds, term], {0, Infinity}]],
		LeafCount
	],
	UpTo[10]
]

comparisonTermQ[_, varIds_List, freeVariable[id_]] := MemberQ[varIds, id]
comparisonTermQ[domain_, varIds_List, term_application] := With[{spine = applicationSpine[term]},
	MatchQ[First[spine], constantReference[head_, _] /; Lookup[comparisonOperations[domain], Key[head], 0] === Length[Last[spine]]] &&
		AllTrue[Last[spine], Function[argument, comparisonTermQ[domain, varIds, argument] || comparisonLiteralQ[argument]]]
]

comparisonTermQ[_, _, _] := False

comparisonLiteralQ[naturalLiteral[_Integer]] := True
comparisonLiteralQ[application[constantReference[HoldComplete["integerOfNatural"], _], naturalLiteral[_Integer]]] := True
comparisonLiteralQ[_] := False

(* the operations of a domain with their arities *)
comparisonOperations[NonNegativeIntegers] := <|
	HoldComplete[Plus] -> 2, HoldComplete[Times] -> 2, HoldComplete[Power] -> 2, HoldComplete[Subtract] -> 2,
	HoldComplete[Mod] -> 2, HoldComplete[Quotient] -> 2
|>

comparisonOperations[Integers] := <|
	HoldComplete["integerAddition"] -> 2, HoldComplete["integerMultiplication"] -> 2, HoldComplete["integerSubtraction"] -> 2,
	HoldComplete["integerPower"] -> 2, HoldComplete["integerNegation"] -> 1, HoldComplete["integerMod"] -> 2, HoldComplete["integerQuotient"] -> 2
|>
