(* ::Package:: *)

(*
TypeTheoryConsequences: the consequences of a hypothesis that genuinely use it, found by structural
decomposition, specialization, forward chaining with the environment's theorems, symbolic projection and equational
discovery, each proved by the kernel, with an inconsistent hypothesis reported at once.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryConsequences]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryConsequences::usage = "TypeTheoryConsequences[proposition] discovers ranked, sensible, non-trivial consequences of proposition in the default environment, each kernel-checked and verified to genuinely use proposition in its proof term.\n\
TypeTheoryConsequences[proposition, environment] searches in environment.\n\
If Not[proposition] is provable, short-circuits and returns False tagged with \"Inconsistent\" -> True.\n\
Returns a list of Associations <|\"Consequence\" -> term, \"Statement\" -> implication, \"Proof\" -> proof, ...|>.\n\
Options: Method -> Automatic, TimeConstraint -> 15, MaxItems -> 8, \"IncludeEquivalents\" -> False, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."


(* ::Section:: *)
(*Options and Attributes*)


Options[TypeTheoryConsequences] = {
	Method -> Automatic,
	TimeConstraint -> 15,
	MaxItems -> 8,
	"IncludeEquivalents" -> False,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

SetAttributes[TypeTheoryConsequences, HoldFirst]


(* ::Section:: *)
(*Function Definitions*)


TypeTheoryConsequences[proposition_, opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findConsequences[HoldComplete[proposition], Automatic, Hold[opts]]

TypeTheoryConsequences[proposition_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[proposition]] :=
	catchKernelFailure @ findConsequences[HoldComplete[proposition], environment, Hold[opts]]

SetAttributes[findConsequences, HoldFirst]

findConsequences[HoldComplete[proposition_], environmentSpec_, Hold[opts___]] := Module[
	{resolved, environment, coreStmt, uParams, methodOpt, timeBudget, maxItems, includeEquiv, llmEval, progressOpt,
	 negStmt, refProof, rawCandidates = {}, deduped, totalCands, verified = {}, pruned},
	resolved = resolveProposition[proposition, environmentSpec];
	If[ FailureQ[resolved],
		resolved,

		environment = resolved["Environment"];
		coreStmt = resolved["CoreStatement"];
		uParams = resolved["UniverseParameters"];
		methodOpt = OptionValue[TypeTheoryConsequences, {opts}, Method];
		timeBudget = Replace[OptionValue[TypeTheoryConsequences, {opts}, TimeConstraint], Except[_?Positive] -> 15];
		maxItems = Replace[OptionValue[TypeTheoryConsequences, {opts}, MaxItems], Except[_Integer?Positive] -> 8];
		includeEquiv = TrueQ[OptionValue[TypeTheoryConsequences, {opts}, "IncludeEquivalents"]];
		llmEval = OptionValue[TypeTheoryConsequences, {opts}, "LLMEvaluator"];
		progressOpt = OptionValue[TypeTheoryConsequences, {opts}, ProgressReporting];

		Block[{$superfunctionScale = superfunctionScale[timeBudget]}, withSuperfunctionProgress["TypeTheoryConsequences", progressOpt, timeBudget,
			(* Special case: Inconsistency short-circuit *)
			reportProgress["Checking proposition consistency...", 0.08];
			negStmt = coreNegation[environment, coreStmt];
			refProof = enhancedProveCore[environment, negStmt, uParams, remainingBudget[Min[budgetScaled[2], timeBudget / 5]]];
			(* A named predicate can compute on numbers even when the proof strategies above do not
			   unfold it. Search as in TypeTheoryDetermine. Only a checked proof of the negation can
			   establish inconsistency. Bound both the evaluation and the proof of the instance. *)
			If[ FailureQ[refProof] && useHeuristicQ[methodOpt] && MatchQ[coreStmt, _dependentFunctionType] && ! deadlineExceededQ[],
				With[{limit = remainingBudget[Min[budgetScaled[3], timeBudget / 4]]},
					refProof = Replace[TimeConstrained[
						tryNumericCounterexample[environment, coreStmt, negStmt, uParams, limit]["Proof"],
						limit, None
					], Except[_TypeTheoryProof] :> refProof]
				]
			];
			If[ ! FailureQ[refProof],
				{<|
					"Consequence" -> coreToTypeTheoryTerm[environment, <||>, coreFalse[]],
					"Statement" -> coreToTypeTheoryTerm[environment, <||>, coreImplication[coreStmt, coreFalse[]]],
					"Proof" -> refProof,
					"Inconsistent" -> True,
					"Method" -> "InconsistencyShortCircuit",
					"Verified" -> True
				|>},

				(* Gather candidate consequences from heuristic engines *)
				If[ useHeuristicQ[methodOpt] && ! deadlineExceededQ[],
					reportProgress["Generating structural and forward-chaining consequences...", 0.22];
					rawCandidates = Join[
						rawCandidates,
						deriveStructuralConsequences[environment, coreStmt, uParams],
						derivePremiseSpecializations[environment, coreStmt, uParams],
						deriveLemmaForwardConsequences[environment, coreStmt, uParams]
					];
					If[ ! deadlineExceededQ[],
						reportProgress["Running symbolic projection and equational discovery...", 0.38];
						rawCandidates = Join[
							rawCandidates,
							deriveSymbolicProjections[environment, coreStmt, uParams],
							deriveEquationalConsequences[environment, coreStmt, uParams]
						]
					]
				];

				If[ useLLMQ[methodOpt],
					reportProgress["Querying LLMFunction for candidate consequences...", 0.48];
					rawCandidates = Join[rawCandidates, deriveConsequencesViaLLM[environment, coreStmt, uParams, llmEval, remainingBudget[timeBudget]]]
				];

				(* Gates 1-4: Kernel proof, proof-term relevance, non-background novelty, non-triviality *)
				deduped = SortBy[DeleteDuplicatesBy[rawCandidates, #["CoreConsequence"] &],
					Function[item, {If[KeyExistsQ[item, "DirectStep"], 0, 1], coreComplexity[item["CoreConsequence"]]}]];
				totalCands = Length[deduped];
				MapIndexed[
					Function[{cand, idx},
						If[ ! deadlineExceededQ[] || verified === {},
							reportProgress[
								"Verifying consequence candidate " <> IntegerString[First[idx]] <> "/" <> IntegerString[totalCands] <> " in kernel...",
								0.52 + 0.38 * (First[idx] / Max[1, totalCands])
							];
							With[{res = verifyAndFilterConsequence[environment, coreStmt, uParams, cand, includeEquiv]},
								If[ res =!= None,
									AppendTo[verified, res]
								]
							]
						]
					],
					deduped
				];

				(* Gate 5: Subsumption pruning (Hasse frontier) *)
				reportProgress["Pruning subsumed consequences...", 0.95];
				pruned = pruneSubsumedConsequences[environment, uParams, SortBy[verified, #["Complexity"] &]];
				Take[pruned, UpTo[maxItems]]
			]
		]]
	]
]

(* A left inverse sends equal outputs back to equal inputs. It also
   supplies a preimage of every value in its codomain, even when the
   functions have different domains. Keep both consequences subject
   to the same novelty, relevance and kernel checks as every other. *)
inverseConsequences::usage = "inverseConsequences[environment, premise] gives injectivity and surjectivity candidates from a left inverse."

inverseConsequences[environment_, dependentFunctionType[_, domain_,
	application[application[application[constantReference[HoldComplete[Equal], {1}], domain_], left_], right_], _]] :=
	Replace[{left, right}, {
		{composition_application, boundVariable[0]} :> inverseCandidates[environment, domain, composition, False],
		{boundVariable[0], composition_application} :> inverseCandidates[environment, domain, composition, True],
		_ -> {}
	}]
inverseConsequences[_, _] := {}

inverseCandidates::usage = "inverseCandidates[environment, domain, composition, reversed] makes the two candidates and the proofs for either orientation of an inverse law."

inverseCandidates[environment_, domain_, application[outer : constantReference[name : HoldComplete[retract_], {}],
		application[inner : constantReference[HoldComplete[embed_], {}], boundVariable[0]]], reversed_] :=
	Replace[weakHeadNormalForm[environment, <||>, constantRecord[environment, name]["Type"]], {
		dependentFunctionType[_, image_, target_, _] /; target === domain :> With[
			{x = freshFreeVariable[], y = freshFreeVariable[]},
			{first = extendContext[<||>, x, HoldComplete["x"], domain, "Explicit"]},
			{both = extendContext[first, y, HoldComplete["y"], domain, "Explicit"]},
			{
				<|
					"CoreConsequence" -> makeDependentFunctionType[both, {x, y}, coreImplication[
						coreEquality[image, Construct[application, inner, freeVariable[x]], Construct[application, inner, freeVariable[y]]],
						coreEquality[domain, freeVariable[x], freeVariable[y]]
					]],
					"DirectStep" -> If[ reversed,
						TypeTheoryTactic["Exact", Function[{inverse, a, b, same},
							"equalityTransitivity"[inverse[a], "equalityTransitivity"[
								"equalityCongruence"[retract, same], "equalitySymmetry"[inverse[b]]]]
						]],
						TypeTheoryTactic["Exact", Function[{inverse, a, b, same},
							"equalityTransitivity"["equalitySymmetry"[inverse[a]],
								"equalityTransitivity"["equalityCongruence"[retract, same], inverse[b]]]
						]]
					],
					"Method" -> "EquationalDiscovery"
				|>,
				<|
					"CoreConsequence" -> makeDependentFunctionType[extendContext[<||>, y, HoldComplete["y"], domain, "Explicit"], {y},
						coreExists[image, HoldComplete["x"],
							abstractFreeVariable[coreEquality[domain, Construct[application, outer, freeVariable[x]], freeVariable[y]], x]
						]
					],
					"DirectStep" -> If[ reversed,
						TypeTheoryTactic["Exact", Function[{inverse, a}, "existsIntroduction"[embed[a], "equalitySymmetry"[inverse[a]]]]],
						TypeTheoryTactic["Exact", Function[{inverse, a}, "existsIntroduction"[embed[a], inverse[a]]]]
					],
					"Method" -> "EquationalDiscovery"
				|>
			}
		],
		_ -> {}
	}]
inverseCandidates[_, _, _, _] := {}

consequenceProof::usage = "consequenceProof[environment, implication, parameters, candidate] tries the candidate's direct derivation before general proof search."

consequenceProof[environment_, implication_, parameters_List, candidate_] := With[
	{step = Lookup[candidate, "DirectStep", None]},
	Replace[If[Head[step] === TypeTheoryTactic,
		TimeConstrained[proveFromCore[environment, implication, parameters, {step}], remainingBudget[budgetScaled[1]], None],
		None
	], Except[_TypeTheoryProof] :> enhancedProveCore[environment, implication, parameters, remainingBudget[budgetScaled[5]]]]
]

(* Gates 1-4 for a single consequence candidate C *)
verifyAndFilterConsequence[environment_, coreP_, uParams_List, cand_Association, includeEquiv_] := Module[
	{coreC = cand["CoreConsequence"], method = cand["Method"], implCore, proof, proofTerm, isRelevant, bgProved, isTrivial},
	If[ coreC === coreTrue[] || coreC === coreFalse[],
		None,

		(* Gate 4a: Syntactic triviality filter *)
		isTrivial = Or[
			TrueQ[Quiet @ withKernelCaches[definitionallyEqualQ[environment, <||>, coreC, coreP]]],
			MatchQ[coreC, application[application[constantReference[HoldComplete[Or], _], p_], _] /; p === coreP],
			MatchQ[coreC, application[application[constantReference[HoldComplete[Or], _], _], p_] /; p === coreP],
			MatchQ[coreC, application[application[constantReference[HoldComplete[And], _], p_], p_] /; p === coreP],
			MatchQ[coreC, dependentFunctionType[_, _, p_, _] /; looseBoundRange[p] == 0 && p === coreP],
			MatchQ[coreC, application[constantReference[HoldComplete[Not], _], application[constantReference[HoldComplete[Not], _], p_]] /; p === coreP]
		];
		If[ isTrivial,
			None,

			(* Gate 3: Non-background novelty (reject if provable without P) *)
			bgProved = ! FailureQ[enhancedProveCore[environment, coreC, uParams, budgetScaled[0.35]]];
			If[ bgProved,
				None,

				(* Gate 1: Kernel-checked derivation P => C *)
				implCore = coreImplication[coreP, coreC];
				proof = consequenceProof[environment, implCore, uParams, cand];
				If[ FailureQ[proof],
					None,

					(* Gate 2: Exact proof-term relevance — bound variable h : P must occur free in normalized proof body. *)
					proofTerm = Quiet @ catchKernelFailure[betaNormalize[completedProofTerm[proof]]];
					isRelevant = MatchQ[proofTerm, lambdaAbstraction[_, _, body_, _] /; boundVariableOccursQ[body, 0]];
					If[ ! isRelevant,
						None,

						(* Optional equivalence filter *)
						If[ ! includeEquiv && coreComplexity[coreC] >= coreComplexity[coreP] &&
							! FailureQ[enhancedProveCore[environment, coreImplication[coreC, coreP], uParams, 0.35]],
							None,

							<|
								"Consequence" -> coreToTypeTheoryTerm[environment, <||>, coreC],
								"Statement" -> coreToTypeTheoryTerm[environment, <||>, implCore],
								"Proof" -> proof,
								"Inconsistent" -> False,
								"Method" -> method,
								"Verified" -> True,
								"CoreConsequence" -> coreC,
								"Complexity" -> coreComplexity[coreC]
							|>
						]
					]
				]
			]
		]
	]
]

(* Gate 5: Subsumption pruning (Hasse frontier keeping strongest concise consequences) *)
pruneSubsumedConsequences[environment_, uParams_List, items_List] := Module[{n = Length[items], impliesMat, dedup, survivors},
	If[ n <= 1,
		KeyDrop[#, {"CoreConsequence", "Complexity"}] & /@ items,

		impliesMat = Table[
			If[ i === j,
				True,
				With[
					{
						cI = First[Drop[items, i - 1]]["CoreConsequence"],
						cJ = First[Drop[items, j - 1]]["CoreConsequence"]
					},
					! FailureQ[enhancedProveCore[environment, coreImplication[cI, cJ], uParams, 0.35]]
				]
			],
			{i, n},
			{j, n}
		];
		(* Deduplicate mutually equivalent consequences, keeping simplest *)
		dedup = Fold[
			Function[{chosen, idx},
				With[
					{
						eqIdx = SelectFirst[chosen, Function[c,
							First[Drop[First[Drop[impliesMat, idx - 1]], c - 1]] &&
							First[Drop[First[Drop[impliesMat, c - 1]], idx - 1]]
						], None]
					},
					If[ eqIdx === None,
						Append[chosen, idx],
						If[ First[Drop[items, idx - 1]]["Complexity"] < First[Drop[items, eqIdx - 1]]["Complexity"],
							Append[DeleteCases[chosen, eqIdx], idx],
							chosen
						]
					]
				]
			],
			{},
			Range[n]
		];
		(* Drop C_j if some other C_i strictly implies C_j and is not significantly larger *)
		survivors = Select[dedup, Function[j,
			! AnyTrue[dedup, Function[i,
				i =!= j &&
				First[Drop[First[Drop[impliesMat, i - 1]], j - 1]] &&
				! First[Drop[First[Drop[impliesMat, j - 1]], i - 1]] &&
				First[Drop[items, i - 1]]["Complexity"] <= First[Drop[items, j - 1]]["Complexity"] + 4
			]]
		]];
		(* simplest first, a tie to the earlier candidate rather than to the order of the whole items, which name
		   environment stores by session counters *)
		KeyDrop[#, {"CoreConsequence", "Complexity"}] & /@ Map[
			Function[idx, First[Drop[items, idx - 1]]],
			SortBy[survivors, Function[idx, {First[Drop[items, idx - 1]]["Complexity"], idx}]]
		]
	]
]

(* ::Subsection:: *)
(*Structural Decomposition & Canonical Specialization*)
deriveStructuralConsequences[environment_, coreP_, uParams_List] := Module[{whnf = weakHeadNormalForm[environment, <||>, coreP], results = {}},
	(* Conjunction projections *)
	If[ MatchQ[whnf, application[application[constantReference[HoldComplete[And], _], _], _]],
		results = Join[results, Function[c, <|"CoreConsequence" -> c, "Method" -> "StructuralDecomposition"|>] /@ flattenConjunctions[whnf]]
	];

	(* Equivalence projections *)
	If[ MatchQ[whnf, application[application[constantReference[HoldComplete[Equivalent], _], _], _]],
		With[{a = Last[First[whnf]], b = Last[whnf]},
			results = Join[results, {
				<|"CoreConsequence" -> coreImplication[a, b], "Method" -> "StructuralDecomposition"|>,
				<|"CoreConsequence" -> coreImplication[b, a], "Method" -> "StructuralDecomposition"|>
			}]
		]
	];

	(* Canonical specialization of universal statements over N / Booleans *)
	If[ MatchQ[whnf, dependentFunctionType[_, dom_, _, _] /; ! TrueQ[Quiet @ propositionQ[environment, <||>, dom]]],
		With[{dom = First[Rest[whnf]], cod = First[Drop[whnf, 2]]},
			With[{canonVals = Which[
				dom === coreNaturals[], {naturalLiteral[0], naturalLiteral[1]},
				dom === coreBooleans[], {coreConstant[HoldComplete["false"]], coreConstant[HoldComplete["true"]]},
				integerTypeQ[environment, dom], {coreIntegerLiteral[0], coreIntegerLiteral[1]},
				True, {}
			]},
				(* an instance whose premise is now closed, as Divisible[0, 2], is the premise specialization's, which decides
				   it and drops it (derivePremiseSpecializations) *)
				results = Join[results, inverseConsequences[environment, whnf], Select[
					Function[v, <|"CoreConsequence" -> betaNormalize[instantiateBoundVariable[cod, v]], "Method" -> "CanonicalSpecialization"|>] /@ canonVals,
					Function[candidate, ! closedPremiseQ[candidate["CoreConsequence"]]]
				]]
			];
			(* Diagonal specialization ForAll[x, y, Q[x, y]] -> ForAll[x, Q[x, x]] *)
			If[ MatchQ[cod, dependentFunctionType[_, d2_, _, _] /; d2 === dom],
				With[{xId = freshFreeVariable[]},
					{ctx = extendContext[<||>, xId, HoldComplete["x"], dom, "Explicit"]},
					{diagBody = betaNormalize[instantiateBoundVariable[instantiateBoundVariable[First[Drop[cod, 2]], freeVariable[xId]], freeVariable[xId]]]},
					AppendTo[results, <|"CoreConsequence" -> makeDependentFunctionType[ctx, {xId}, diagBody], "Method" -> "DiagonalSpecialization"|>]
				]
			]
		]
	];

	(* Existential conjunction projections *)
	If[ MatchQ[whnf, application[application[constantReference[HoldComplete[Exists], _], _], lambdaAbstraction[_, _, application[application[constantReference[HoldComplete[And], _], _], _], _]]],
		With[{type = Last[First[whnf]], lam = Last[whnf]},
			{name = First[lam], andBody = First[Drop[lam, 2]]},
			{a = Last[First[andBody]], b = Last[andBody]},
			results = Join[results, {
				<|"CoreConsequence" -> coreExists[type, name, a, Last[First[First[whnf]]]], "Method" -> "StructuralDecomposition"|>,
				<|"CoreConsequence" -> coreExists[type, name, b, Last[First[First[whnf]]]], "Method" -> "StructuralDecomposition"|>
			}]
		]
	];

	results
]

(* ::Subsection:: *)
(*Specialization where a premise holds*)


(* A universal statement whose first premise the kernel decides at numbers, ForAll[{x, y}, Implies[P[x], C[x, y]]], at
   the two smallest values of the premise's variables where it holds, the other variables kept: ForAll[{y}, C[v, y]].
   Specializing the first variable at 0 and 1 gives an implication whose premise is false there, which the novelty check
   rightly rejects; and a statement whose variables are all the premise's gives closed instances, which compute. The
   values are natural numbers below 9, or integers from -4 to 4, tried by increasing size, twelve tuples of values at most
   decided; the premise is decided by "Decide", so it needs a Decidable instance, as divisibility and the orders have. *)
derivePremiseSpecializations[environment_, coreP_, uParams_List] := Replace[
	universalPremiseShape[environment, <||>, weakHeadNormalForm[environment, <||>, coreP], {}],
	{
		shape_Association :> With[
			{
				premiseVariables = Select[shape["Order"], Function[id, ! FreeQ[shape["Premise"], freeVariable[id]]]],
				context = shape["Context"]
			},
			If[ premiseVariables === {} || Length[premiseVariables] == Length[shape["Order"]] || Length[premiseVariables] > 2 ||
				! AllTrue[premiseVariables, Function[id, naturalNumberTypeQ[environment, context, context[id]["Type"]] || integerTypeQ[environment, context[id]["Type"]]]],
				{},
				With[{kept = Complement[shape["Order"], premiseVariables]},
					Map[
						Function[values, With[{binding = Thread[Map[freeVariable, premiseVariables] -> values]},
							<|
								"CoreConsequence" -> makeDependentFunctionType[KeyDrop[context, premiseVariables], Select[shape["Order"], Function[id, MemberQ[kept, id]]], arithmeticNormalized[ReplaceAll[shape["Rest"], binding]]],
								"Method" -> "PremiseSpecialization"
							|>
						]],
						Take[
							Select[
								Take[valueTuples[environment, context, premiseVariables], UpTo[12]],
								Function[values, ! FailureQ[proveFromCore[environment, ReplaceAll[shape["Premise"], Thread[Map[freeVariable, premiseVariables] -> values]], uParams, {TypeTheoryTactic["Decide"]}]]]
							],
							UpTo[2]
						]
					]
				]
			]
		],
		_ -> {}
	}
]

(* the term with each outermost application of arithmetic whose normal form is smaller in that form, 0 + x as x; a sum
   only reordered stays as it is, 2 + x as the hypothesis's n + x at 2, which its instance matches *)
arithmeticNormalized[term_] := ReplaceAll[term, site_application /; arithmeticApplicationQ[site] && naturalPolynomialQ[Expand[algebraOf[site]]] &&
	LeafCount[coreOfAlgebra[Expand[algebraOf[site]]]] < LeafCount[site] :>
	With[{normal = coreOfAlgebra[Expand[algebraOf[site]]]}, normal /; True]
]

(* the leading data binders of a statement as free variables, its first premise and what follows it, or None *)
universalPremiseShape[environment_, context_, dependentFunctionType[name_, domain_, codomain_, binder_], order_List] := If[
	TrueQ[Quiet[propositionQ[environment, context, domain]]],
	If[ order === {} || looseBoundRange[codomain] > 0, None, <|"Context" -> context, "Order" -> order, "Premise" -> domain, "Rest" -> codomain|>],
	With[{id = freshFreeVariable[]},
		universalPremiseShape[environment, extendContext[context, id, name, domain, binder], weakHeadNormalForm[environment, extendContext[context, id, name, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]]], Append[order, id]]
	]
]

universalPremiseShape[_, _, _, _] := None

(* tuples of small values for the variables, by increasing size: natural numbers below 9, integers from -4 to 4 *)
valueTuples[environment_, context_, ids_List] := With[
	{ranges = Map[Function[id, If[integerTypeQ[environment, context[id]["Type"]], Range[-4, 4], Range[0, 8]]], ids]},
	Map[
		Function[tuple, MapThread[Function[{id, value}, If[integerTypeQ[environment, context[id]["Type"]], coreIntegerLiteral[value], naturalLiteral[value]]], {ids, tuple}]],
		SortBy[Tuples[ranges], Function[tuple, {Total[Abs[tuple]], tuple}]]
	]
]

(* whether the statement, under its binders, has a premise that is a closed application, a proposition about numbers
   alone, as Divisible[0, 2] *)
closedPremiseQ[dependentFunctionType[_, domain_application, codomain_, _]] := looseBoundRange[domain] == 0 && FreeQ[domain, _freeVariable] || closedPremiseQ[codomain]
closedPremiseQ[dependentFunctionType[_, _, codomain_, _]] := closedPremiseQ[codomain]
closedPremiseQ[_] := False

(* ::Subsection:: *)
(*Environment Lemma Forward-Chaining & Classical Corollaries*)
deriveLemmaForwardConsequences[environment_, coreP_, uParams_List] := Module[{results = {}, conjuncts},
	(* Classical corollaries if coreP is ExcludedMiddle in a constructive environment *)
	If[ excludedMiddleTypeQ[environment, <||>, coreP],
		With[{pId = freshFreeVariable[], qId = freshFreeVariable[]},
			{ctxP = extendContext[<||>, pId, HoldComplete["p"], universeSort[0], "Explicit"]},
			{ctxPQ = extendContext[ctxP, qId, HoldComplete["q"], universeSort[0], "Explicit"]},
			{p = freeVariable[pId], q = freeVariable[qId]},
			results = Join[results, {
				(* Double Negation Elimination: ForAll[p, Not[Not[p]] => p] *)
				<|"CoreConsequence" -> makeDependentFunctionType[ctxP, {pId}, coreImplication[coreNegation[environment, coreNegation[environment, p]], p]], "Method" -> "ClassicalCorollary"|>,
				(* Peirce's Law: ForAll[p, q, ((p => q) => p) => p] *)
				<|"CoreConsequence" -> makeDependentFunctionType[ctxPQ, {pId, qId}, coreImplication[coreImplication[coreImplication[p, q], p], p]], "Method" -> "ClassicalCorollary"|>,
				(* Contraposition: ForAll[p, q, (Not[q] => Not[p]) => (p => q)] *)
				<|"CoreConsequence" -> makeDependentFunctionType[ctxPQ, {pId, qId}, coreImplication[coreImplication[coreNegation[environment, q], coreNegation[environment, p]], coreImplication[p, q]]], "Method" -> "ClassicalCorollary"|>
			}]
		]
	];

	(* Direct forward rules on equations & inequalities *)
	conjuncts = flattenConjunctions[weakHeadNormalForm[environment, <||>, coreP]];

	(* Symmetry of equality a == b -> b == a; successor injectivity a + 1 == b + 1 -> a == b; addition cancellation a + c == b + c -> a == b *)
	Scan[
		Function[c,
			Replace[weakHeadNormalForm[environment, <||>, c], {
				application[application[application[constantReference[HoldComplete[Equal], levels_], type_], l_], r_] :> (
					If[ naturalNumberTypeQ[environment, <||>, type],
						Replace[{l, r}, {
							{application[application[constantReference[HoldComplete[Plus], _], a_], k_], application[application[constantReference[HoldComplete[Plus], _], b_], k_]} :>
								AppendTo[results, <|"CoreConsequence" -> coreEquality[type, a, b, levels], "Method" -> "LemmaForwardChaining"|>],
							{application[application[constantReference[HoldComplete[Plus], _], k_], a_], application[application[constantReference[HoldComplete[Plus], _], k_], b_]} :>
								AppendTo[results, <|"CoreConsequence" -> coreEquality[type, a, b, levels], "Method" -> "LemmaForwardChaining"|>],
							{application[constantReference[HoldComplete["successor"], _], a_], application[constantReference[HoldComplete["successor"], _], b_]} :>
								AppendTo[results, <|"CoreConsequence" -> coreEquality[type, a, b, levels], "Method" -> "LemmaForwardChaining"|>]
						}]
					]
				)
			}]
		],
		conjuncts
	];

	(* Antisymmetry & transitivity across pairs of order conjuncts *)
	If[ Length[conjuncts] >= 2,
		Scan[
			Function[pair,
				With[{c1 = weakHeadNormalForm[environment, <||>, First[pair]], c2 = weakHeadNormalForm[environment, <||>, Last[pair]]},
					Replace[{c1, c2}, {
						{application[application[constantReference[HoldComplete[LessEqual], _], a_], b_], application[application[constantReference[HoldComplete[LessEqual], _], b_], a_]} :>
							AppendTo[results, <|"CoreConsequence" -> coreEquality[coreNaturals[], a, b, {1}], "Method" -> "LemmaForwardChaining"|>],
						{application[application[constantReference[HoldComplete[LessEqual], _], a_], b_], application[application[constantReference[HoldComplete[LessEqual], _], b_], d_]} :>
							AppendTo[results, <|"CoreConsequence" -> coreNaturalLessEqual[a, d], "Method" -> "LemmaForwardChaining"|>],
						{application[application[constantReference[HoldComplete[LessEqual], _], b_], d_], application[application[constantReference[HoldComplete[LessEqual], _], a_], b_]} :>
							AppendTo[results, <|"CoreConsequence" -> coreNaturalLessEqual[a, d], "Method" -> "LemmaForwardChaining"|>]
					}]
				]
			],
			Subsets[conjuncts, {2}]
		]
	];

	results
]

(* ::Subsection:: *)
(*Symbolic Projection & Quantifier Elimination*)
deriveSymbolicProjections[environment_, coreP_, uParams_List] := Module[
	{mentioned, numConsts, domains, wlVars, varMap, revVarMap, wlCond, domCond, wlDomain, results = {}},
	mentioned = DeleteDuplicates[Cases[coreP, constantReference[name_, _] :> name, {0, Infinity}]];
	numConsts = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && numberDomainExtended[environment, <||>, rec["Type"]] =!= None
		]
	]];
	If[ numConsts === {},
		{},

		domains = AssociationMap[Function[name, numberDomainExtended[environment, <||>, constantRecord[environment, name]["Type"]]], numConsts];
		wlVars = Table[Subscript[\[FormalX], k], {k, Length[numConsts]}];
		varMap = AssociationThread[numConsts, wlVars];
		revVarMap = AssociationThread[wlVars, numConsts];
		wlCond = corePropToWolfram[environment, <||>, varMap, coreP];
		If[ wlCond === $Failed,
			{},

			domCond = And @@ MapThread[Function[{v, d}, If[d === NonNegativeIntegers, v >= 0, True]], {wlVars, Values[domains]}];
			wlDomain = If[MemberQ[Values[domains], Rationals], Reals, Integers];

			(* 1D projections onto each individual variable: tight upper/lower bounds *)
			Scan[
				Function[v,
					With[{others = DeleteCases[wlVars, v]},
						{
							proj = TimeConstrained[
								Quiet @ If[ others === {},
									Reduce[domCond && wlCond, v, wlDomain],
									Resolve[Exists[Evaluate[others], domCond && wlCond], Reals]
								],
								2,
								$Aborted
							]
						},
						If[ proj =!= $Aborted && proj =!= True && proj =!= False,
							results = Join[results, extractBoundProjections[environment, revVarMap, domains, v, proj]]
						]
					]
				],
				wlVars
			];

			(* 2D projections onto pairs when >= 3 variables (discovers transitive bounds like a + 2 <= c) *)
			If[ Length[wlVars] >= 3 && Length[wlVars] <= 5,
				Scan[
					Function[pair,
						With[{others = Complement[wlVars, pair]},
							{
								proj = TimeConstrained[
									Quiet @ Reduce[Resolve[Exists[Evaluate[others], domCond && wlCond], Integers], pair, Integers],
									2,
									$Aborted
								]
							},
							If[ proj =!= $Aborted && proj =!= True && proj =!= False && ! MatchQ[proj, _Reduce | _Resolve],
								With[{cleaned = stripDomainGuards[proj, wlVars, Values[domains]]},
									Scan[
										Function[atom,
											With[{coreC = wolframCondToCore[environment, <||>, revVarMap, domains, atom]},
												If[ coreC =!= $Failed,
													AppendTo[results, <|"CoreConsequence" -> coreC, "Method" -> "SymbolicProjection"|>]
												]
											]
										],
										extractAtomicInequalities[cleaned]
									]
								]
							]
						]
					],
					Subsets[wlVars, {2}]
				]
			];

			results
		]
	]
]

extractBoundProjections[environment_, revVarMap_, domains_, v_, proj_] := Module[{cleaned, atoms, upper, lower, cands = {}},
	cleaned = stripDomainGuards[proj, Keys[revVarMap], Values[domains]];
	atoms = extractAtomicInequalities[cleaned];
	(* Also check exact numeric ceiling/floor bounds for integers/naturals *)
	upper = TimeConstrained[Quiet @ MaxValue[{v, proj}, v], 1, $Aborted];
	lower = TimeConstrained[Quiet @ MinValue[{v, proj}, v], 1, $Aborted];
	If[ NumericQ[upper] && upper < Infinity,
		With[{uInt = Floor[upper]},
			If[IntegerQ[uInt], AppendTo[atoms, v <= uInt]]
		]
	];
	If[ NumericQ[lower] && lower > -Infinity,
		With[{lInt = Ceiling[lower]},
			If[IntegerQ[lInt] && (domains[revVarMap[v]] =!= NonNegativeIntegers || lInt > 0), AppendTo[atoms, lInt <= v]]
		]
	];
	DeleteCases[
		Function[a,
			With[{coreC = wolframCondToCore[environment, <||>, revVarMap, domains, a]},
				If[coreC === $Failed, None, <|"CoreConsequence" -> coreC, "Method" -> "SymbolicProjection"|>]
			]
		] /@ DeleteDuplicates[atoms],
		None
	]
]

extractAtomicInequalities[And[parts__]] := Catenate[extractAtomicInequalities /@ {parts}]
extractAtomicInequalities[Inequality[lo_, LessEqual, v_, LessEqual, hi_]] := {lo <= v, v <= hi}
extractAtomicInequalities[Inequality[lo_, Less, v_, LessEqual, hi_]] := {lo < v, v <= hi}
extractAtomicInequalities[Inequality[lo_, LessEqual, v_, Less, hi_]] := {lo <= v, v < hi}
extractAtomicInequalities[Inequality[lo_, Less, v_, Less, hi_]] := {lo < v, v < hi}
extractAtomicInequalities[atom : (_LessEqual | _Less | _GreaterEqual | _Greater | _Equal | _Unequal)] := {atom}
extractAtomicInequalities[_] := {}

(* ::Subsection:: *)
(*Equational & Algebraic Property Discovery*)
deriveEquationalConsequences[environment_, coreP_, uParams_List] := Module[
	{mentioned, ops, results = {}},
	mentioned = DeleteDuplicates[Cases[coreP, constantReference[name_, _] :> name, {0, Infinity}]];
	ops = Select[mentioned, Function[name,
		With[{rec = constantRecord[environment, name]},
			rec["Kind"] === "Axiom" && ! MemberQ[$standardAxiomNames, name] && ! MatchQ[weakHeadNormalForm[environment, <||>, rec["Type"]], _universeSort]
		]
	]];
	(* Unary functions f : T -> T *)
	Scan[
		Function[name,
			With[{type = weakHeadNormalForm[environment, <||>, constantRecord[environment, name]["Type"]], fRef = coreConstant[name]},
				If[ MatchQ[type, dependentFunctionType[_, t_, t_, _] /; looseBoundRange[t] == 0],
					With[{t = First[Rest[type]], x = freshFreeVariable[], y = freshFreeVariable[]},
						{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
						{ctx2 = extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"]},
						{
							fx = Construct[application, fRef, freeVariable[x]],
							fy = Construct[application, fRef, freeVariable[y]]
						},
						{ffx = Construct[application, fRef, fx]},
						{fffx = Construct[application, fRef, ffx]},
						results = Join[results, {
							(* Injective: ForAll[x, y, f[x] == f[y] => x == y] *)
							<|"CoreConsequence" -> makeDependentFunctionType[ctx2, {x, y}, coreImplication[coreEquality[t, fx, fy, {1}], coreEquality[t, freeVariable[x], freeVariable[y], {1}]]], "Method" -> "EquationalDiscovery"|>,
							(* Surjective: ForAll[y, Exists[x, f[x] == y]] *)
							<|"CoreConsequence" -> makeDependentFunctionType[extendContext[<||>, y, HoldComplete["y"], t, "Explicit"], {y},
								coreExists[t, HoldComplete["x"], abstractFreeVariable[coreEquality[t, fx, freeVariable[y], {1}], x], {1}]
							], "Method" -> "EquationalDiscovery"|>,
							(* f[f[f[x]]] == f[x] *)
							<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, fffx, fx, {1}]], "Method" -> "EquationalDiscovery"|>,
							(* f[f[x]] == f[x] *)
							<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, ffx, fx, {1}]], "Method" -> "EquationalDiscovery"|>
						}]
					]
				]
			]
		],
		ops
	];

	(* Binary operations f : T -> T -> T paired with constants e : T and unary inv : T -> T *)
	With[
		{
			binOps = Select[ops, Function[n, MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, n]["Type"]], dependentFunctionType[_, t_, dependentFunctionType[_, t_, t_, _], _] /; looseBoundRange[t] == 0]]],
			unOps = Select[ops, Function[n, MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, n]["Type"]], dependentFunctionType[_, t_, t_, _] /; looseBoundRange[t] == 0]]],
			consts = Select[ops, Function[n, ! MatchQ[weakHeadNormalForm[environment, <||>, constantRecord[environment, n]["Type"]], _dependentFunctionType | _universeSort]]]
		},
		Scan[
			Function[binName,
				With[{t = First[Rest[weakHeadNormalForm[environment, <||>, constantRecord[environment, binName]["Type"]]]], fRef = coreConstant[binName]},
					{
						sameConsts = Select[consts, Function[c, weakHeadNormalForm[environment, <||>, constantRecord[environment, c]["Type"]] === t]],
						sameUnOps = Select[unOps, Function[u, First[Rest[weakHeadNormalForm[environment, <||>, constantRecord[environment, u]["Type"]]]] === t]],
						x = freshFreeVariable[], y = freshFreeVariable[], a = freshFreeVariable[]
					},
					{ctx1 = extendContext[<||>, x, HoldComplete["x"], t, "Explicit"]},
					{ctx3 = extendContext[extendContext[ctx1, y, HoldComplete["y"], t, "Explicit"], a, HoldComplete["a"], t, "Explicit"]},
					(* Left & right cancellation *)
					results = Join[results, {
						<|"CoreConsequence" -> makeDependentFunctionType[ctx3, {a, x, y}, coreImplication[
							coreEquality[t, makeApplication[fRef, {freeVariable[a], freeVariable[x]}], makeApplication[fRef, {freeVariable[a], freeVariable[y]}], {1}],
							coreEquality[t, freeVariable[x], freeVariable[y], {1}]
						]], "Method" -> "EquationalDiscovery"|>,
						<|"CoreConsequence" -> makeDependentFunctionType[ctx3, {a, x, y}, coreImplication[
							coreEquality[t, makeApplication[fRef, {freeVariable[x], freeVariable[a]}], makeApplication[fRef, {freeVariable[y], freeVariable[a]}], {1}],
							coreEquality[t, freeVariable[x], freeVariable[y], {1}]
						]], "Method" -> "EquationalDiscovery"|>
					}];
					(* Identity and inverse laws *)
					Scan[
						Function[eName,
							With[{eRef = coreConstant[eName]},
								results = Join[results, {
									<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, makeApplication[fRef, {freeVariable[x], eRef}], freeVariable[x], {1}]], "Method" -> "EquationalDiscovery"|>,
									<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, makeApplication[fRef, {eRef, freeVariable[x]}], freeVariable[x], {1}]], "Method" -> "EquationalDiscovery"|>
								}];
								Scan[
									Function[invName,
										With[{invRef = coreConstant[invName]},
											results = Join[results, {
												<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, makeApplication[fRef, {freeVariable[x], Construct[application, invRef, freeVariable[x]]}], eRef, {1}]], "Method" -> "EquationalDiscovery"|>,
												<|"CoreConsequence" -> makeDependentFunctionType[ctx1, {x}, coreEquality[t, Construct[application, invRef, Construct[application, invRef, freeVariable[x]]], freeVariable[x], {1}]], "Method" -> "EquationalDiscovery"|>,
												<|"CoreConsequence" -> coreEquality[t, Construct[application, invRef, eRef], eRef, {1}], "Method" -> "EquationalDiscovery"|>
											}]
										]
									],
									sameUnOps
								]
							]
						],
						sameConsts
					]
				]
			],
			binOps
		]
	];

	results
]
