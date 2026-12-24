(* ::Package:: *)

(* The caller supplies one nested evaluation as a pure function. Depth and side effects of
   nested evaluation are outside this model. The marker is a private symbol in the source.
   It is represented by a fixed symbol atom in this copy of the evaluator. *)

Needs["WolframInstitute`TypeTheory`"]

With[{base = Get[FileNameJoin[{DirectoryName[$InputFileName], "SequenceSplicing.wl"}]]},
TypeTheoryEnvironment[base, {
	TypeTheoryDefinition["evaluateHead", "atom"["symbolAtom"["System`Evaluate"]]],
	TypeTheoryDefinition["unevaluatedHead", "atom"["symbolAtom"["System`Unevaluated"]]],
	TypeTheoryDefinition["writtenMarker", "atom"["symbolAtom"["Global`evaluatorUnevalMark"]]],
	TypeTheoryDefinition["hasDirectHead", {Typed[item, Expressions], Typed[head, Expressions]} |->
		"and"["not"[AtomQ[item]], SameQ[Head[item], head]]
	],

	(* Evaluate[e] returns the nested result directly. Zero or several arguments give a Sequence. *)
	TypeTheoryDefinition["evaluateParts", {Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[parts, {Expressions}]} |->
		InductiveRecursor[List][
			Typed[items, {Expressions}] |-> Expressions,
			Construct["sequenceHead"],
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[ignored, Expressions]} |->
				InductiveRecursor[List][
					Typed[tail, {Expressions}] |-> Expressions,
					nested[item],
					{Typed[second, Expressions], Typed[others, {Expressions}], Typed[unused, Expressions]} |->
						Construct["sequenceHead", nested[item], nested[second], Unevaluated @@ Map[nested, others]],
					rest
				],
			parts
		]
	],
	TypeTheoryDefinition["evaluateArgument",
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[item, Expressions]} |->
			If["hasDirectHead"[item, "evaluateHead"], "evaluateParts"[nested, {ExpressionArguments[item]}],
				If["hasDirectHead"[item, "unevaluatedHead"], Construct["writtenMarker", ExpressionArguments[item]],
					If[held, item, nested[item]]]]
	],
	(* The first and the remaining positions are the only two classes of positive indices. *)
	TypeTheoryDefinition["evaluateArguments", {
		Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[complete, Booleans], Typed[all, Booleans],
		Typed[first, Booleans], Typed[rest, Booleans], Typed[items, {Expressions}]
	} |-> If[complete, items,
		InductiveRecursor[List][
			Typed[arguments, {Expressions}] |-> {Expressions},
			Typed[{}, {Expressions}],
			{Typed[item, Expressions], Typed[tail, {Expressions}], Typed[unused, {Expressions}]} |->
				Prepend["evaluateArgument"[nested, "or"[all, first], item]][Map["evaluateArgument"[nested, "or"[all, rest]], tail]],
			items
		]
	]],
	TypeTheoryDefinition["prepareArguments", {
		Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[complete, Booleans], Typed[all, Booleans],
		Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[items, {Expressions}]
	} |-> "spliceSequences"[keep, complete, "evaluateArguments"[nested, complete, all, first, rest, items]]],

	TypeTheoryTheorem["completeHoldPreservesPreparation",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[all, Booleans], Typed[first, Booleans],
			Typed[rest, Booleans], Typed[keep, Booleans], Typed[items, {Expressions}]},
			"prepareArguments"[nested, "true", all, first, rest, keep, items] == items],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[all, Booleans], Typed[first, Booleans],
			Typed[rest, Booleans], Typed[keep, Booleans], Typed[items, {Expressions}]} |->
			"holdAllCompletePreservesArguments"[keep, items]
	],
	TypeTheoryTheorem["evaluateOverridesOrdinaryHold",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[item, Expressions]},
			"evaluateArgument"[nested, held, Construct["evaluateHead", item]] == nested[item]],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[item, Expressions]} |->
			"equalityReflexivity"[nested[item]]
	],
	TypeTheoryTheorem["writtenUnevaluatedIsMarked",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[parts, Expressions...]},
			"evaluateArgument"[nested, held, Construct["unevaluatedHead", parts]] == Construct["writtenMarker", parts]],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[parts, Expressions...]} |->
			"equalityReflexivity"[Construct["writtenMarker", parts]]
	],
	TypeTheoryTheorem["emptyEvaluateDisappears",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans]},
			"prepareArguments"[nested, "false", all, first, rest, "false", {Construct["evaluateHead"]}] == Typed[{}, {Expressions}]],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans]} |->
			"equalityReflexivity"[Typed[{}, {Expressions}]]
	],
	(* The two results are spliced as well: either may be a Sequence itself. *)
	TypeTheoryTheorem["evaluatePairSplices",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[a, Expressions], Typed[b, Expressions]},
			"prepareArguments"[nested, "false", "true", "false", "false", "false", {Construct["evaluateHead", a, b]}] ==
				"spliceSequences"["false", "false", {nested[a], nested[b]}]],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[a, Expressions], Typed[b, Expressions]} |->
			"joinEmptyRight"["spliceSequences"["false", "false", {nested[a], nested[b]}]]
	]
}]
]
