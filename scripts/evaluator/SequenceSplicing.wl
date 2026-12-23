(* ::Package:: *)

(* One pass of SystemLibrary/Core/Evaluator.wl, after argument evaluation and before Splice and Flat.
   Each held argument is one Expressions value. In particular System`Sequence as a head is a symbol
   atom, distinct from a sequence of values in the type theory. The two Booleans are decoded attributes.
   Loading this file builds an extension of the prelude without changing the default environment. *)

Needs["WolframInstitute`TypeTheory`"]

TypeTheoryEnvironment[TypeTheoryEnvironment["Prelude"], {
	TypeTheoryDefinition["sequenceHead", "atom"["symbolAtom"["System`Sequence"]]],
	TypeTheoryDefinition["directSequenceQ", Typed[argument, Expressions] |->
		"and"["not"[AtomQ[argument]], SameQ[Head[argument], "sequenceHead"]]
	],

	(* The two ordered alternatives in Replace return lists. Even an empty sequence matches once,
	   with an empty list. A failed guard instead selects the singleton fallback. *)
	TypeTheoryDefinition["argumentChoice", {Typed[hit, Booleans], Typed[argument, Expressions]} |->
		InductiveRecursor[OptionType][
			Typed[choice, OptionType[{Expressions}]] |-> {Expressions},
			Typed[{}, {Expressions}],
			Typed[parts, {Expressions}] |-> parts,
			MatchFirst[MatchSum[Condition[MatchValue[{ExpressionArguments[argument]}], hit], MatchValue[{argument}]]]
		]
	],
	TypeTheoryDefinition["argumentParts", Typed[argument, Expressions] |-> "argumentChoice"["directSequenceQ"[argument], argument]],
	TypeTheoryDefinition["concatenateArguments", Typed[groups, {{Expressions}}] |->
		InductiveRecursor[List][
			Typed[lists, {{Expressions}}] |-> {Expressions},
			Typed[{}, {Expressions}],
			{Typed[group, {Expressions}], Typed[rest, {{Expressions}}], Typed[result, {Expressions}]} |-> Join[group, result],
			groups
		]
	],
	TypeTheoryDefinition["spliceSequences", {Typed[holdSequence, Booleans], Typed[holdComplete, Booleans], Typed[arguments, {Expressions}]} |->
		If["or"[holdSequence, holdComplete], arguments, "concatenateArguments"[Map["argumentParts", arguments]]]
	],

	TypeTheoryDefinition["prepareSequenceCall",
		{Typed[holdSequence, Booleans], Typed[holdComplete, Booleans], Typed[head, Expressions], Typed[arguments, {Expressions}]} |->
			Construct[head, Unevaluated @@ "spliceSequences"[holdSequence, holdComplete, arguments]]
	],

	(* Specification by recursion on the input. The output of a direct Sequence is put in front of
	   the processed tail as is. No argument it introduces is inspected during this pass. *)
	TypeTheoryDefinition["spliceOnto", {Typed[arguments, {Expressions}], Typed[suffix, {Expressions}]} |->
		InductiveRecursor[List][
			Typed[items, {Expressions}] |-> {Expressions},
			suffix,
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[result, {Expressions}]} |->
				Join[If["directSequenceQ"[item], {ExpressionArguments[item]}, {item}], result],
			arguments
		]
	],
	TypeTheoryTheorem["argumentChoiceCorrect",
		ForAll[{Typed[hit, Booleans], Typed[item, Expressions]},
			"argumentChoice"[hit, item] == If[hit, {ExpressionArguments[item]}, {item}]],
		{Typed[hit, Booleans], Typed[item, Expressions]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> ("argumentChoice"[b, item] == If[b, {ExpressionArguments[item]}, {item}]),
			"equalityReflexivity"[{item}],
			"equalityReflexivity"[{ExpressionArguments[item]}],
			hit
		]
	],
	TypeTheoryTheorem["sequenceHoldPreservesArguments",
		ForAll[{Typed[complete, Booleans], Typed[items, {Expressions}]}, "spliceSequences"["true", complete, items] == items],
		{Typed[complete, Booleans], Typed[items, {Expressions}]} |-> "equalityReflexivity"[items]
	],
	TypeTheoryTheorem["holdAllCompletePreservesArguments",
		ForAll[{Typed[hold, Booleans], Typed[items, {Expressions}]}, "spliceSequences"[hold, "true", items] == items],
		{Typed[hold, Booleans], Typed[items, {Expressions}]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> ("spliceSequences"[b, "true", items] == items),
			"equalityReflexivity"[items], "equalityReflexivity"[items], hold
		]
	],
	TypeTheoryTheorem["spliceDirectSequence",
		ForAll[{Typed[parts, Expressions...], Typed[rest, {Expressions}]},
			"spliceSequences"["false", "false", Prepend[Construct["sequenceHead", parts]][rest]] ==
				Join[{parts}, "spliceSequences"["false", "false", rest]]],
		{Typed[parts, Expressions...], Typed[rest, {Expressions}]} |->
			"equalityReflexivity"[Join[{parts}, "spliceSequences"["false", "false", rest]]]
	],
	TypeTheoryTheorem["spliceSequencesCorrect",
		ForAll[{Typed[items, {Expressions}], Typed[suffix, {Expressions}]},
			Join["spliceSequences"["false", "false", items], suffix] == "spliceOnto"[items, suffix]],
		{Typed[items, {Expressions}], Typed[suffix, {Expressions}]} |-> InductiveRecursor[List][
			Typed[arguments, {Expressions}] |-> (Join["spliceSequences"["false", "false", arguments], suffix] == "spliceOnto"[arguments, suffix]),
			"equalityReflexivity"[suffix],
			Function[{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, Join["spliceSequences"["false", "false", rest], suffix] == "spliceOnto"[rest, suffix]]
			},
				"equalityTransitivity"[
					"joinAssociativity"["argumentParts"[item], "spliceSequences"["false", "false", rest], suffix],
					"equalityTransitivity"[
						"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["argumentParts"[item], tail], hypothesis],
						"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "spliceOnto"[rest, suffix]],
							"argumentChoiceCorrect"["directSequenceQ"[item], item]]
					]
				]
			],
			items
		]
	]
}]
