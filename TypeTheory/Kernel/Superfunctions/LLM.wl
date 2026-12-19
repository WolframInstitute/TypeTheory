(* ::Package:: *)

(*
Optional LLMFunction assistance, strictly an untrusted generator of candidates: tactics, assumptions, consequences and
ranking functions an LLM proposes, each checked as the heuristics' candidates are. Used only with Method -> "LLM".
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[abduceViaLLM]
PackageScoped[deriveConsequencesViaLLM]
PackageScoped[tryLLMDetermination]
PackageScoped[tryLLMRankingFunction]


(* ::Section:: *)
(*Usage Messages*)


abduceViaLLM::usage = "abduceViaLLM[environment, coreStatement, varContext, varIds, bodyCore, universeParameters, llmEvaluator, timeLimit] gives candidate assumptions an LLM proposes, to be verified as the others are."
deriveConsequencesViaLLM::usage = "deriveConsequencesViaLLM[environment, coreStatement, universeParameters, llmEvaluator, timeLimit] gives candidate consequences an LLM proposes, to be verified as the others are."
tryLLMDetermination::usage = "tryLLMDetermination[environment, coreStatement, negatedStatement, universeParameters, surfaceTerm, decidable, llmEvaluator, timeLimit] gives a determination from tactics an LLM proposes, each checked by the kernel, or None."
tryLLMRankingFunction::usage = "tryLLMRankingFunction[integers, HoldComplete[f], spec, llmEvaluator, timeLimit] gives the termination result of a ranking function an LLM proposes for the loop spec, proved in the kernel, or None."


(* ::Section:: *)
(*Function Definitions*)


(* Readable Wolfram Language input string for a TypeTheoryTerm (never dumps internal Association guts). *)
termToPromptString[term_TypeTheoryTerm] := With[{expr = Quiet[TypeTheoryExpression[term]]},
	If[ FailureQ[expr] || MatchQ[expr, _TypeTheoryExpression],
		ToString[term, InputForm],
		ToString[expr, InputForm]
	]
]

$standardPromptConstants = {
	HoldComplete[Equal], HoldComplete[Unequal], HoldComplete[Plus], HoldComplete[Times], HoldComplete[Power], HoldComplete[Subtract],
	HoldComplete[LessEqual], HoldComplete[Less], HoldComplete[GreaterEqual], HoldComplete[Greater],
	HoldComplete[And], HoldComplete[Or], HoldComplete[Not], HoldComplete[Implies], HoldComplete[Equivalent],
	HoldComplete[True], HoldComplete[False], HoldComplete[Exists], HoldComplete[NonNegativeIntegers], HoldComplete[Integers],
	HoldComplete[Rationals], HoldComplete[Booleans], HoldComplete[List], HoldComplete[OptionType], HoldComplete[Expressions],
	HoldComplete["zero"], HoldComplete["successor"], HoldComplete["{}"], HoldComplete["Prepend"],
	HoldComplete["true"], HoldComplete["false"], HoldComplete["none"], HoldComplete["some"],
	HoldComplete[Join], HoldComplete[Length], HoldComplete[Map], HoldComplete[Reverse], HoldComplete[Append]
}

(* Summarize user-declared / non-core constants referenced in coreStmt (and recent user declarations) so the LLM knows what can be unfolded or used. *)
environmentUserContextForPrompt[environment_, coreStmt_] := Module[{libStore, baseNames, allNames, userNames, refNames, names, lines},
	libStore = If[ MatchQ[environment, TypeTheoryEnvironment[_Symbol]],
		First[environment]["Library"],
		None
	];
	baseNames = If[ MatchQ[libStore, _Symbol] && environmentQ[TypeTheoryEnvironment[libStore]] && environmentCount[TypeTheoryEnvironment[libStore]] <= 50000,
		environmentNames[TypeTheoryEnvironment[libStore]],
		{}
	];
	allNames = If[environmentCount[environment] <= 50000, environmentNames[environment], {}];
	userNames = Select[
		Complement[allNames, baseNames],
		Function[n, constantDeclaredQ[environment, n] && ! MemberQ[$standardPromptConstants, n]]
	];
	refNames = Select[
		Cases[coreStmt, constantReference[name_HoldComplete, _] :> name, Infinity],
		Function[n, constantDeclaredQ[environment, n] && ! MemberQ[$standardPromptConstants, n]]
	];
	names = DeleteDuplicates[Join[refNames, Take[userNames, -Min[6, Length[userNames]]]]];
	If[ names === {},
		"",
		lines = Function[n,
			With[{rec = constantRecord[environment, n]},
				With[
					{
						typeTerm = If[ AssociationQ[rec] && Lookup[rec, "Type", None] =!= None,
							termToPromptString[coreToTypeTheoryTerm[environment, <||>, rec["Type"]]],
							"Unknown"
						],
						hint = If[ AssociationQ[rec] && Lookup[rec, "Kind", ""] === "Definition",
							" (definition; unfold with \"RewriteRepeated\"[" <> nameToKey[n] <> "])",
							" (" <> ToLowerCase[Lookup[rec, "Kind", "constant"]] <> ")"
						]
					},
					"- " <> nameToKey[n] <> " : " <> typeTerm <> hint
				]
			]
		] /@ Take[names, UpTo[8]];
		"Relevant constants in environment:\n" <> StringRiffle[lines, "\n"] <> "\n"
	]
]

(* Resolve LLMEvaluator option: Automatic uses Wolfram AI's default model; a String adds prompt guidance. *)
resolveLLMEvaluator[Automatic] := Automatic
resolveLLMEvaluator[guidance_String] := LLMConfiguration[<|"Prompts" -> guidance|>]
resolveLLMEvaluator[eval_] := eval

(* Build an LLMFunction with optional custom LLMEvaluator; returns {} if LLM functionality is unavailable. *)
invokeLLMCandidates[prompt_String, llmEval_, timeLimit_ : 30] := Module[{resolvedEval, fn, raw},
	If[ ! NameQ["System`LLMFunction"],
		{},

		resolvedEval = resolveLLMEvaluator[llmEval];
		fn = Quiet[
			If[ resolvedEval === Automatic,
				LLMFunction[prompt],
				LLMFunction[prompt, LLMEvaluator -> resolvedEval]
			]
		];
		If[ FailureQ[fn] || ! MatchQ[fn, _LLMFunction],
			{},

			raw = CheckAbort[TimeConstrained[Quiet[fn[]], Max[25, timeLimit], $Aborted], $Aborted];
			If[ StringQ[raw],
				parseLLMWolframExpressions[raw],
				{}
			]
		]
	]
]

(* Extract candidate WL expressions (one per line or fenced code block) as HoldComplete expressions without evaluating them. *)
parseLLMWolframExpressions[text_String] := Module[{unwrapped, lines, parsedLines, blockExprs},
	unwrapped = StringReplace[text, {
		"```" ~~ LetterCharacter ... ~~ "\n" -> "\n",
		"```" -> ""
	}];
	lines = Select[
		StringTrim /@ StringSplit[unwrapped, "\n"],
		Function[line, line =!= "" && ! StringStartsQ[line, "#" | "(*" | "//"]]
	];
	parsedLines = DeleteCases[
		Function[line,
			With[
				{
					cleaned = StringTrim @ StringReplace[
						line,
						{
							StartOfString ~~ (DigitCharacter .. ~~ ("." | ")") | "-" | "*") ~~ Whitespace -> "",
							StartOfString ~~ "`" -> "",
							"`" ~~ EndOfString -> "",
							";" ~~ EndOfString -> ""
						}
					]
				},
				Quiet @ Check[ToExpression[cleaned, InputForm, HoldComplete], None]
			]
		] /@ Take[lines, UpTo[12]],
		None | $Failed
	];
	(* Also try parsing fenced blocks or the whole text as a single multi-line WL expression if line parsing missed it *)
	blockExprs = DeleteCases[
		Quiet @ Check[ToExpression[#, InputForm, HoldComplete], None] & /@
			StringCases[text, "```" ~~ LetterCharacter ... ~~ "\n" ~~ Shortest[body__] ~~ "```" :> StringTrim[body]],
		None | $Failed
	];
	DeleteDuplicates[Join[parsedLines, blockExprs]]
]

(* Run an LLM-proposed tactic list safely; if a few easy subgoals remain, try Automatic on them before kernel verification. *)
runLLMTacticCandidate[environment_, coreStmt_, uParams_List, surfaceTerm_, HoldComplete[tactics_List]] := Module[{proof, safety = 0},
	proof = Quiet @ catchKernelFailure[TypeTheoryProof[surfaceTerm, tactics]];
	If[ MatchQ[proof, _TypeTheoryProof] && ! goalsClosedQ[proof],
		While[ MatchQ[proof, _TypeTheoryProof] && ! goalsClosedQ[proof] && safety < 6,
			safety++;
			With[{next = Quiet @ catchKernelFailure[TypeTheoryTactic[Automatic][proof]]},
				If[ MatchQ[next, _TypeTheoryProof] && Length[First[next]["Goals"]] < Length[First[proof]["Goals"]],
					proof = next,
					Break[]
				]
			]
		]
	];
	verifyProofInKernel[environment, coreStmt, uParams, proof]
]

runLLMTacticCandidate[___] := Failure["InvalidCandidate", <||>]

tryLLMDetermination[environment_, coreStmt_, negStmt_, uParams_List, surfaceTerm_, compDecidable_, llmEval_, timeLimit_ : 30] := Module[
	{prompt, exprs, result = None, ctxInfo},
	ctxInfo = environmentUserContextForPrompt[environment, coreStmt];
	prompt = StringJoin[
		"You are assisting a dependent type theory theorem prover (WolframInstitute`TypeTheory`).\n",
		"Proposition: ", termToPromptString[surfaceTerm], "\n",
		ctxInfo,
		"Available tactics (written as Wolfram Language expressions inside a List):\n",
		"- \"Introduce\"[x, y, ...] : introduce universal variables or hypotheses\n",
		"- \"Induction\"[n] : structural induction on NonNegativeIntegers (creates 2 goals: base 0, then successor with k and ih introduced via \"Introduce\"[k, ih]) or List (base {}, then \"Introduce\"[x, rest, ih])\n",
		"- \"Cases\"[x] : case split\n",
		"- \"RewriteRepeated\"[f, g, ...] : unfold definitions or rewrite with hypotheses (automatically closes a goal if both sides become identical!)\n",
		"- \"Rewrite\"[h] : rewrite with equality hypothesis h\n",
		"- \"Reflexivity\", \"Assumption\", \"Decide\", \"Ring\", \"PolynomialReduce\", \"LinearArithmetic\", \"NonlinearArithmetic\", \"SumOfSquares\", \"FindEquationalProof\", \"Witness\", \"Classical\", Automatic\n",
		"Example for recursive natural number proof: {\"Introduce\"[n], \"Induction\"[n], \"RewriteRepeated\"[f], \"Introduce\"[k, ih], \"RewriteRepeated\"[f], \"PolynomialReduce\"}\n",
		"Example for list induction proof: {\"Introduce\"[a, b], \"Induction\"[a], \"RewriteRepeated\"[f, Join], \"Ring\", \"Introduce\"[x, rest, ih], \"RewriteRepeated\"[f, Join, ih], \"Ring\"}\n",
		"Return 3 to 5 candidate Wolfram Language tactic lists, one complete List per line, valid InputForm, no commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	Scan[
		Function[heldExpr,
			If[ result === None && MatchQ[heldExpr, HoldComplete[_List]],
				With[{ver = runLLMTacticCandidate[environment, coreStmt, uParams, surfaceTerm, heldExpr]},
					If[ ! FailureQ[ver],
						result = determineResult[
							"Proved",
							surfaceTerm,
							ver,
							None,
							None,
							None,
							compDecidable,
							"LLMVerified",
							<|"Tactics" -> Replace[heldExpr, HoldComplete[t_] :> HoldForm[t]]|>
						]
					]
				]
			]
		],
		exprs
	];
	result
]

abduceViaLLM[environment_, coreStmt_, varContext_, varIds_List, bodyCore_, uParams_List, llmEval_, timeLimit_ : 30] := Module[
	{prompt, exprs, scope, results = {}, ctxInfo, varSummary},
	ctxInfo = environmentUserContextForPrompt[environment, coreStmt];
	varSummary = StringRiffle[
		KeyValueMap[
			Function[{id, e}, nameToKey[e["Name"]] <> " : " <> termToPromptString[coreToTypeTheoryTerm[environment, <||>, e["Type"]]]],
			varContext
		],
		", "
	];
	prompt = StringJoin[
		"You are proposing sensible, non-vacuous, non-trivial missing assumptions for an unprovable proposition in WolframInstitute`TypeTheory`.\n",
		"Proposition: ", termToPromptString[coreToTypeTheoryTerm[environment, <||>, coreStmt]], "\n",
		ctxInfo,
		If[ varSummary =!= "", "Bound variables in scope: " <> varSummary <> "\n", "" ],
		"Use valid Wolfram Language TypeTheory surface syntax:\n",
		"- Local guard over bound variables (e.g. b <= a, c != 0, 4 <= n)\n",
		"- Or closed global proposition (e.g. ForAll[{Typed[x, NonNegativeIntegers]}, g[g[x]] == x] or ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]])\n",
		"- Connectives: ForAll, Exists, Implies, And, Or, Not, ==, !=, <=, <, NonNegativeIntegers, Integers, TypeUniverse[0]\n",
		"Return 3 to 5 sensible candidate assumptions, one per line, valid InputForm. Never return False, True, or the proposition itself. No commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	scope = contextScope[varContext];
	Scan[
		Function[heldExpr,
			(* Closed global propositions elaborate without local variables; open guards elaborate in varContext *)
			With[{globalElab = Quiet @ catchKernelFailure[elaborateClosedTerm[environment, heldExpr, universeSort[0], uParams]]},
				If[ ! FailureQ[globalElab] && ListQ[globalElab],
					AppendTo[results, <|"Scope" -> "Global", "CoreAssumption" -> First[globalElab], "Method" -> "LLM"|>],

					With[{localElab = Quiet @ catchKernelFailure[elaborateInContext[environment, varContext, scope, heldExpr, universeSort[0]]]},
						If[ ! FailureQ[localElab] && ListQ[localElab],
							AppendTo[results, <|"Scope" -> "Local", "CoreAssumption" -> First[localElab], "Method" -> "LLM"|>]
						]
					]
				]
			]
		],
		exprs
	];
	results
]

deriveConsequencesViaLLM[environment_, coreStmt_, uParams_List, llmEval_, timeLimit_ : 30] := Module[
	{prompt, exprs, results = {}, ctxInfo},
	ctxInfo = environmentUserContextForPrompt[environment, coreStmt];
	prompt = StringJoin[
		"You are proposing sensible, non-trivial mathematical consequences of an assumed proposition in WolframInstitute`TypeTheory`.\n",
		"Assumed proposition: ", termToPromptString[coreToTypeTheoryTerm[environment, <||>, coreStmt]], "\n",
		ctxInfo,
		"Use valid Wolfram Language TypeTheory surface syntax: ForAll[{Typed[x, NonNegativeIntegers]}, ...], Exists[{Typed[x, NonNegativeIntegers]}, ...], Implies[a, b], And[a, b], Or[a, b], Not[a], ==, !=, <=, <, NonNegativeIntegers, Integers, TypeUniverse[0].\n",
		"Return 3 to 5 sensible, provable, non-trivial consequence propositions, one per line, valid InputForm. Avoid True, the proposition itself, or trivial disjunctions. No commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	Scan[
		Function[heldExpr,
			With[{elab = Quiet @ catchKernelFailure[elaborateClosedTerm[environment, heldExpr, universeSort[0], uParams]]},
				If[ ! FailureQ[elab] && ListQ[elab],
					AppendTo[results, <|"CoreConsequence" -> First[elab], "Method" -> "LLM"|>]
				]
			]
		],
		exprs
	];
	results
]

tryLLMRankingFunction[intsEnv_, HoldComplete[symbol_Symbol], spec_Association, llmEval_, timeLimit_ : 30] := Module[{prompt, exprs, result = None},
	prompt = StringJoin[
		"Propose a candidate integer ranking function mu(n, i) (in terms of variables n and i) proving termination of this loop:\n",
		"Init: i = ", ToString[ReplaceAll[spec["Init"], \[FormalN] -> n], InputForm], "\n",
		"Guard: ", ToString[ReplaceAll[spec["Guard"], {\[FormalN] -> n, \[FormalI] -> i}], InputForm], "\n",
		"Step: i = ", ToString[ReplaceAll[spec["Step"], {\[FormalN] -> n, \[FormalI] -> i}], InputForm], "\n",
		"Return 1 to 3 linear integer expressions in n and i (one per line, e.g. n - i + 1). No commentary or numbering."
	];
	exprs = invokeLLMCandidates[prompt, llmEval, timeLimit];
	Scan[
		Function[heldExpr,
			If[ result === None,
				With[{mu = Replace[heldExpr, HoldComplete[e_] :> ReplaceAll[e, {Global`n -> \[FormalN], Global`i -> \[FormalI]}]]},
					With[{proof = proveAffineRankingInKernel[intsEnv, spec["Guard"], spec["Step"], True, mu]},
						If[ ! FailureQ[proof],
							result = <|
								"Status" -> "Terminating",
								"Target" -> HoldForm[symbol],
								"Measure" -> ReplaceAll[mu, {\[FormalN] -> "n", \[FormalI] -> "i"}],
								"Statement" -> proof["Statement"],
								"Proof" -> proof,
								"Method" -> "LLMRankingFunctionVerified",
								"Verified" -> True
							|>
						]
					]
				]
			]
		],
		exprs
	];
	result
]
