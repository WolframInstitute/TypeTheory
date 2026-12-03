(* ::Package:: *)

(*
TypeTheoryTermination: the termination of a Wolfram Language function, an expression under rules, or a system of
rewrite rules, dispatched to RewriteTermination.wl and LoopTermination.wl, each certificate checked by the kernel.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryTermination]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[unwrapHeldDefinition]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryTermination::usage = "TypeTheoryTermination[symbol] analyzes termination of a Wolfram Language function or rewrite symbol (formalized via TypeTheoryFormalize) and returns an Association with \"Status\" -> \"Terminating\" | \"NonTerminating\" | \"ConditionallyTerminating\" | \"Undetermined\" and kernel-checked certificates.\n\
TypeTheoryTermination[symbol, environment] analyzes symbol in environment.\n\
TypeTheoryTermination[expression, rules] checks pointwise termination or non-termination (lasso cycle) of expression under rules.\n\
TypeTheoryTermination[rules] checks global termination of a list of rewrite rules via polynomial weight interpretations or divergence witnesses.\n\
Options: Method -> Automatic, \"Meaning\" -> Automatic, \"MaxSteps\" -> 100, TimeConstraint -> 15, \"LLMEvaluator\" -> Automatic, ProgressReporting -> Automatic."

unwrapHeldDefinition::usage = "unwrapHeldDefinition[HoldComplete[SetDelayed[HoldPattern[lhs], rhs]]] gives HoldComplete[SetDelayed[lhs, rhs]].\n\
unwrapHeldDefinition[definition] gives other definitions unchanged."


(* ::Section:: *)
(*Options and Attributes*)


Options[TypeTheoryTermination] = {
	Method -> Automatic,
	"Meaning" -> Automatic,
	"MaxSteps" -> 100,
	TimeConstraint -> 15,
	"LLMEvaluator" -> Automatic,
	ProgressReporting -> Automatic
}

SetAttributes[TypeTheoryTermination, HoldAllComplete]


(* ::Section:: *)
(*Function Definitions*)


(* Form 1: Pointwise termination of an expression under explicit rewrite rules *)
TypeTheoryTermination[expr_, rules_List, opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseRules[HoldComplete[expr], HoldComplete[rules], Automatic, Hold[opts]]]

TypeTheoryTermination[expr_, rules_List, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseRules[HoldComplete[expr], HoldComplete[rules], environment, Hold[opts]]]

(* Form 2: Global termination of an explicit rewrite rule list *)
TypeTheoryTermination[rules : {(_Rule | _RuleDelayed) ..}, opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationGlobalRules[HoldComplete[rules], Automatic, Hold[opts]]]

TypeTheoryTermination[rules : {(_Rule | _RuleDelayed) ..}, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationGlobalRules[HoldComplete[rules], environment, Hold[opts]]]

(* Form 3: Termination of a Wolfram Language symbol (DownValues / While / recursive function) *)
TypeTheoryTermination[symbol_Symbol, opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationSymbol[HoldComplete[symbol], Automatic, Hold[opts]]]

TypeTheoryTermination[symbol_Symbol, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationSymbol[HoldComplete[symbol], environment, Hold[opts]]]

(* Form 4: Pointwise termination of an expression head[args...] under head's DownValues *)
TypeTheoryTermination[expr : head_Symbol[___], opts : OptionsPattern[]] /; statementQ[Unevaluated[expr]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseSymbol[HoldComplete[expr], HoldComplete[head], Automatic, Hold[opts]]]

TypeTheoryTermination[expr : head_Symbol[___], environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /; statementQ[Unevaluated[expr]] :=
	catchKernelFailure @ withTerminationProgress[Hold[opts], terminationPointwiseSymbol[HoldComplete[expr], HoldComplete[head], environment, Hold[opts]]]

SetAttributes[withTerminationProgress, HoldRest]

withTerminationProgress[Hold[opts___], body_] := With[
	{
		progressOpt = OptionValue[TypeTheoryTermination, {opts}, ProgressReporting],
		timeBudget = Replace[OptionValue[TypeTheoryTermination, {opts}, TimeConstraint], Except[_?Positive] -> 15]
	},
	Block[{$superfunctionScale = superfunctionScale[timeBudget]}, withSuperfunctionProgress["TypeTheoryTermination", progressOpt, timeBudget, body]]
]

(* ::Subsection:: *)
(*Termination of a Wolfram Language Symbol*)
terminationSymbol[heldSym : HoldComplete[symbol_Symbol], environmentSpec_, Hold[opts___]] := Module[
	{meaningOpt, methodOpt, maxSteps, llmEval, dvs, environment, loopSpec, res},
	reportProgress["Inspecting symbol definitions...", 0.08];
	meaningOpt = OptionValue[TypeTheoryTermination, {opts}, "Meaning"];
	methodOpt = OptionValue[TypeTheoryTermination, {opts}, Method];
	maxSteps = Replace[OptionValue[TypeTheoryTermination, {opts}, "MaxSteps"], Except[_Integer?Positive] -> 100];
	llmEval = OptionValue[TypeTheoryTermination, {opts}, "LLMEvaluator"];
	dvs = definitionStatements[symbol];
	If[ dvs === {},
		Failure["NoDefinitions", <|"MessageTemplate" -> "`1` has no DownValues to analyze.", "MessageParameters" -> {HoldForm[symbol]}|>],

		(* Dispatch by Meaning or automatically inspect the symbol's definition structure *)
		Which[
			meaningOpt === "Rules",
				terminationSymbolAsRules[heldSym, environmentSpec, Hold[opts]],

			meaningOpt === "Function",
				terminationSymbolAsFunction[heldSym, environmentSpec],

			True,
				(* Check if it is a While-loop or integer-recursive function *)
				loopSpec = extractIntegerLoopOrRecursion[heldSym, dvs];
				If[ AssociationQ[loopSpec],
					analyzeIntegerLoopOrRecursion[heldSym, loopSpec, methodOpt, maxSteps, llmEval],

					(* Otherwise a CIC Function formalization, total by structural recursion; then an argument every call
					   decreases (RecursionTermination.wl); then the Rules analysis, polynomial weight, lasso and
					   self-embedding divergence *)
					Replace[terminationSymbolAsFunction[heldSym, environmentSpec], {
						result_Association /; result["Status"] === "Terminating" :> result,
						_ :> Replace[
							decreasingArgumentTermination[heldSym, idiomsRewritten[dvs], environmentSpec],
							None :> terminationSymbolAsRules[heldSym, environmentSpec, Hold[opts]]
						]
					}]
				]
		]
	]
]

(* Formalize symbol with "Meaning" -> "Function": if CIC accepts a TypeTheoryDefinition (not an opaque axiom), it is structurally terminating.
   The reading through fuel is off: it rests on the analysis of the decreasing argument, which follows with its measure and proofs.
   The proof is the definition's value checked again against the constant's type, the one declaration whose recursor
   makes the function total; checking the whole environment again took 31.1 s of 31.3 for a Fibonacci recursion in
   "NumberTheory", 447 constants, on wl-build4. *)
terminationSymbolAsFunction[heldSym : HoldComplete[symbol_Symbol], environmentSpec_] := Module[{env, decls, extEnv, mainDecl},
	reportProgress["Formalizing function for structural recursion check...", 0.35];
	env = If[environmentSpec === Automatic, TypeTheoryEnvironment["Integers"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[env],
		env,

		decls = Block[{$fuelReadings = False}, Quiet @ catchKernelFailure[TypeTheoryFormalize[symbol, env, "Meaning" -> "Function"]]];
		If[ FailureQ[decls] || ! ListQ[decls] || decls === {},
			Failure["NotTotalDefinition", <||>],

			mainDecl = Last[decls];
			If[ ! MatchQ[mainDecl, _TypeTheoryDefinition],
				Failure["FormalizedAsAxiom", <||>],

				withStoreCleanup[
					extEnv = Quiet @ TypeTheoryEnvironment[env, decls];
					If[ FailureQ[extEnv],
						extEnv,

						<|
							"Status" -> "Terminating",
							"Target" -> HoldForm[symbol],
							"Definition" -> mainDecl,
							"Proof" -> definitionChecked[mainDecl, extEnv],
							"Method" -> "StructuralRecursor",
							"Verified" -> True
						|>
					]
				]
			]
		]
	]
]

(* the Success of the kernel's check of a definition's value against its type in environment, or its Failure *)
definitionChecked[definition_TypeTheoryDefinition, environment_] := Replace[definition, {
	TypeTheoryDefinition[_, Typed[value_, type_], ___] :> TypeTheoryCheck[TypeTheoryTerm[value, environment], TypeTheoryTerm[type, environment]],
	TypeTheoryDefinition[name_, value_, ___] :> TypeTheoryCheck[TypeTheoryTerm[value, environment], TypeTheoryType[TypeTheoryTerm[name, environment]]]
}]

(* Strip optional HoldPattern wrapper produced by definitionStatements around LHS *)
unwrapHeldDefinition[HoldComplete[SetDelayed[Verbatim[HoldPattern][lhs_], rhs_]]] := HoldComplete[SetDelayed[lhs, rhs]]
unwrapHeldDefinition[other_] := other

(* Analyze symbol as a rewrite rule system ("Meaning" -> "Rules"):
   1. Polynomial weight interpretation (M4)
   2. Concrete lasso detection (M1)
   3. Unbounded self-embedding divergence invariant (M5, e.g. g[x_] := g[x + 1]) *)
terminationSymbolAsRules[heldSym : HoldComplete[symbol_Symbol], environmentSpec_, Hold[opts___]] := Module[
	{env, dvs, rulesList, weightRes, testExpr, lassoRes, selfEmbedRes},
	env = If[environmentSpec === Automatic, TypeTheoryEnvironment["Prelude"], resolveEnvironmentArg[environmentSpec]];
	If[ FailureQ[env],
		env,

		dvs = unwrapHeldDefinition /@ definitionStatements[symbol];
		rulesList = Cases[dvs, HoldComplete[SetDelayed[lhs_, rhs_]] :> HoldComplete[RuleDelayed[lhs, rhs]]];
		(* The symbol's own attributes reorder or thread its calls outside its rules *)
		weightRes = If[ ! IntersectingQ[Attributes[symbol], {Flat, Orderless, OneIdentity, Listable}] && rightSidesInertQ[{HoldComplete[symbol]}, rulesList],
			certifyRewriteRulesByWeight[env, rulesList, HoldComplete[symbol]],
			None
		];
		If[ AssociationQ[weightRes],
			weightRes,

			(* Try concrete pointwise lasso on first LHS instantiated with 0 (capped to small steps) *)
			testExpr = Replace[First[dvs], HoldComplete[SetDelayed[lhs_, _]] :> instantiatePatternWithZero[HoldComplete[lhs]]];
			lassoRes = Replace[testExpr, HoldComplete[e_] :> terminationPointwiseSymbol[HoldComplete[e], heldSym, env, Hold["MaxSteps" -> 15, opts]]];
			If[ AssociationQ[lassoRes] && lassoRes["Status"] === "NonTerminating",
				Append[lassoRes, "Witness" -> HoldForm @@ testExpr],

				(* Try self-embedding divergence invariant (e.g. g[x_] := g[x + 1] preserves head g[_] forever) *)
				selfEmbedRes = certifySelfEmbeddingDivergence[env, heldSym, dvs];
				If[ AssociationQ[selfEmbedRes],
					selfEmbedRes,

					<|
						"Status" -> "Undetermined",
						"Target" -> HoldForm[symbol],
						"Proof" -> None,
						"Method" -> "SearchExhausted",
						"Verified" -> False
					|>
				]
			]
		]
	]
]
