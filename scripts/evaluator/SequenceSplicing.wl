(* ::Package:: *)

(* One pass of SystemLibrary/Core/Evaluator.wl, after argument evaluation and before Splice and Flat.
   Each held argument is one Expressions value. In particular System`Sequence as a head is a symbol
   atom, distinct from a sequence of values in the type theory. The two Booleans are decoded attributes.
   Loading this file builds an extension of the prelude without changing the default environment. *)

Needs["WolframInstitute`TypeTheory`"]

With[{base = Get[FileNameJoin[{DirectoryName[$InputFileName], "ExpressionEquality.wl"}]]},
TypeTheoryEnvironment[base, {
	TypeTheoryDefinition["sequenceHead", "atom"["symbolAtom"["System`Sequence"]]],

	(* The two ordered alternatives in Replace return lists. Even an empty sequence matches once,
	   with an empty list. A failed guard instead selects the singleton fallback. *)
	TypeTheoryDefinition["argumentChoice", {Typed[hit, Booleans], Typed[inner, {Expressions}], Typed[argument, Expressions]} |->
		InductiveRecursor[OptionType][
			Typed[choice, OptionType[{Expressions}]] |-> {Expressions},
			Typed[{}, {Expressions}],
			Typed[parts, {Expressions}] |-> parts,
			MatchFirst[MatchSum[Condition[MatchValue[inner], hit], MatchValue[{argument}]]]
		]
	],
	(* The source calls itself on the parts of a Sequence. Here that call is the recursion on expressions, whose value at
	   a sequence of arguments is what all of them leave together. *)
	TypeTheoryDefinition["argumentParts", Typed[argument, Expressions] |->
		InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[inner, {Expressions}]} |->
				"argumentChoice"[SameQ[h, "sequenceHead"], inner, Construct[h, parts]],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			argument
		]
	],
	TypeTheoryDefinition["sequenceParts", Typed[arguments, Expressions...] |->
		InductiveRecursor[Expressions, 1][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[inner, {Expressions}]} |->
				"argumentChoice"[SameQ[h, "sequenceHead"], inner, Construct[h, parts]],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			arguments
		]
	],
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

	TypeTheoryTheorem["argumentChoiceCorrect",
		ForAll[{Typed[hit, Booleans], Typed[inner, {Expressions}], Typed[item, Expressions]},
			"argumentChoice"[hit, inner, item] == If[hit, inner, {item}]],
		{Typed[hit, Booleans], Typed[inner, {Expressions}], Typed[item, Expressions]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> ("argumentChoice"[b, inner, item] == If[b, inner, {item}]),
			"equalityReflexivity"[{item}],
			"equalityReflexivity"[inner],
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
	TypeTheoryTheorem["sequencePartsCorrect",
		ForAll[Typed[parts, Expressions...], "sequenceParts"[parts] == "spliceSequences"["false", "false", {parts}]],
		Typed[parts, Expressions...] |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("sequenceParts"[xs] == "spliceSequences"["false", "false", {xs}]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[hypothesis, "sequenceParts"[rest] == "spliceSequences"["false", "false", {rest}]]} |->
				"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["argumentParts"[x], tail], hypothesis],
			parts
		]
	],
	(* The equation of the source for a Sequence in front of any arguments. *)
	TypeTheoryTheorem["spliceDirectSequence",
		ForAll[{Typed[parts, Expressions...], Typed[rest, {Expressions}]},
			"spliceSequences"["false", "false", Prepend[Construct["sequenceHead", parts]][rest]] ==
				Join["spliceSequences"["false", "false", {parts}], "spliceSequences"["false", "false", rest]]],
		{Typed[parts, Expressions...], Typed[rest, {Expressions}]} |->
			"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "spliceSequences"["false", "false", rest]], "sequencePartsCorrect"[parts]]
	],
	TypeTheoryTheorem["spliceSequencesJoin",
		ForAll[{Typed[a, {Expressions}], Typed[b, {Expressions}]},
			"spliceSequences"["false", "false", Join[a, b]] == Join["spliceSequences"["false", "false", a], "spliceSequences"["false", "false", b]]],
		{Typed[a, {Expressions}], Typed[b, {Expressions}]} |-> InductiveRecursor[List][
			Typed[list, {Expressions}] |->
				("spliceSequences"["false", "false", Join[list, b]] == Join["spliceSequences"["false", "false", list], "spliceSequences"["false", "false", b]]),
			"equalityReflexivity"["spliceSequences"["false", "false", b]],
			{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, "spliceSequences"["false", "false", Join[rest, b]] == Join["spliceSequences"["false", "false", rest], "spliceSequences"["false", "false", b]]]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["argumentParts"[item], tail], hypothesis],
				"equalitySymmetry"["joinAssociativity"["argumentParts"[item], "spliceSequences"["false", "false", rest], "spliceSequences"["false", "false", b]]]
			],
			a
		]
	],
	(* One pass leaves no Sequence for a second one, however deep the Sequences were in one another. *)
	TypeTheoryTheorem["argumentPartsStaySpliced",
		ForAll[Typed[item, Expressions], "spliceSequences"["false", "false", "argumentParts"[item]] == "argumentParts"[item]],
		Typed[item, Expressions] |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("spliceSequences"["false", "false", "argumentParts"[x]] == "argumentParts"[x]),
			Typed[xs, Expressions...] |-> ("spliceSequences"["false", "false", "sequenceParts"[xs]] == "sequenceParts"[xs]),
			Typed[a, Atoms] |-> "equalityReflexivity"[{"atom"[a]}],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "spliceSequences"["false", "false", "argumentParts"[h]] == "argumentParts"[h]],
				Typed[hypothesis, "spliceSequences"["false", "false", "sequenceParts"[parts]] == "sequenceParts"[parts]]
			} |-> InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> Implies[SameQ[h, "sequenceHead"] == b,
					"spliceSequences"["false", "false", "argumentChoice"[b, "sequenceParts"[parts], Construct[h, parts]]] ==
						"argumentChoice"[b, "sequenceParts"[parts], Construct[h, parts]]],
				Typed[other, SameQ[h, "sequenceHead"] == "false"] |-> "equalityCongruence"[
					Typed[b, Booleans] |-> Join["argumentChoice"[b, "sequenceParts"[parts], Construct[h, parts]], Typed[{}, {Expressions}]], other],
				Typed[same, SameQ[h, "sequenceHead"] == "true"] |-> hypothesis,
				SameQ[h, "sequenceHead"]
			]["equalityReflexivity"[SameQ[h, "sequenceHead"]]],
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "spliceSequences"["false", "false", "argumentParts"[x]] == "argumentParts"[x]],
				Typed[others, "spliceSequences"["false", "false", "sequenceParts"[rest]] == "sequenceParts"[rest]]
			} |-> "equalityTransitivity"[
				"spliceSequencesJoin"["argumentParts"[x], "sequenceParts"[rest]],
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "spliceSequences"["false", "false", "sequenceParts"[rest]]], first],
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["argumentParts"[x], tail], others]
				]
			],
			item
		]
	],
	TypeTheoryTheorem["spliceSequencesIdempotent",
		ForAll[{Typed[hold, Booleans], Typed[complete, Booleans], Typed[items, {Expressions}]},
			"spliceSequences"[hold, complete, "spliceSequences"[hold, complete, items]] == "spliceSequences"[hold, complete, items]],
		{Typed[hold, Booleans], Typed[complete, Booleans], Typed[items, {Expressions}]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> (If[b, If[b, items, "spliceSequences"["false", "false", items]],
				"spliceSequences"["false", "false", If[b, items, "spliceSequences"["false", "false", items]]]] ==
					If[b, items, "spliceSequences"["false", "false", items]]),
			InductiveRecursor[List][
				Typed[list, {Expressions}] |->
					("spliceSequences"["false", "false", "spliceSequences"["false", "false", list]] == "spliceSequences"["false", "false", list]),
				"equalityReflexivity"[Typed[{}, {Expressions}]],
				{
					Typed[item, Expressions], Typed[rest, {Expressions}],
					Typed[hypothesis, "spliceSequences"["false", "false", "spliceSequences"["false", "false", rest]] == "spliceSequences"["false", "false", rest]]
				} |-> "equalityTransitivity"[
					"spliceSequencesJoin"["argumentParts"[item], "spliceSequences"["false", "false", rest]],
					"equalityTransitivity"[
						"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "spliceSequences"["false", "false", "spliceSequences"["false", "false", rest]]],
							"argumentPartsStaySpliced"[item]],
						"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["argumentParts"[item], tail], hypothesis]
					]
				],
				items
			],
			"equalityReflexivity"[items],
			"or"[hold, complete]
		]
	]
}]
]
