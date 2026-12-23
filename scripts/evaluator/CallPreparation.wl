(* ::Package:: *)

(* The passes that follow sequence splicing in SystemLibrary/Core/Evaluator.wl: Splice, then Flat, and
   the two ways a written Unevaluated leaves its marker. The caller supplies the pattern test of
   Splice[list, pattern] on the head as a pure function. A quoted list is never a packed array, so the
   source's exception for packed arrays has no counterpart here. *)

Needs["WolframInstitute`TypeTheory`"]

With[{base = Get[FileNameJoin[{DirectoryName[$InputFileName], "ArgumentEvaluation.wl"}]]},
TypeTheoryEnvironment[base, {
	TypeTheoryDefinition["spliceHead", "atom"["symbolAtom"["System`Splice"]]],
	TypeTheoryDefinition["listHead", "atom"["symbolAtom"["System`List"]]],

	(* A marked argument is stripped for the rules that read it and restored where the call stays. *)
	TypeTheoryDefinition["strippedParts", Typed[parts, {Expressions}] |->
		InductiveRecursor[List][
			Typed[items, {Expressions}] |-> Expressions,
			Construct["sequenceHead"],
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[ignored, Expressions]} |->
				InductiveRecursor[List][
					Typed[tail, {Expressions}] |-> Expressions,
					item,
					{Typed[second, Expressions], Typed[others, {Expressions}], Typed[unused, Expressions]} |->
						Construct["sequenceHead", item, second, Unevaluated @@ others],
					rest
				],
			parts
		]
	],
	TypeTheoryDefinition["stripArgument", Typed[item, Expressions] |->
		If["hasDirectHead"[item, "writtenMarker"], "strippedParts"[{ExpressionArguments[item]}], item]
	],
	TypeTheoryDefinition["restoreArgument", Typed[item, Expressions] |->
		If["hasDirectHead"[item, "writtenMarker"], Construct["unevaluatedHead", ExpressionArguments[item]], item]
	],

	(* Splice[{...}] is spliced into a List only, Splice[{...}, pattern] where the pattern matches the head. *)
	TypeTheoryDefinition["spliceParts",
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[whole, Expressions], Typed[parts, {Expressions}]} |->
			InductiveRecursor[List][
				Typed[items, {Expressions}] |-> {Expressions},
				{whole},
				{Typed[list, Expressions], Typed[rest, {Expressions}], Typed[ignored, {Expressions}]} |->
					InductiveRecursor[List][
						Typed[tail, {Expressions}] |-> {Expressions},
						If["and"[SameQ[head, "listHead"], "hasDirectHead"[list, "listHead"]], {ExpressionArguments[list]}, {whole}],
						{Typed[pattern, Expressions], Typed[others, {Expressions}], Typed[unused, {Expressions}]} |->
							InductiveRecursor[List][
								Typed[more, {Expressions}] |-> {Expressions},
								If["and"["hasDirectHead"[list, "listHead"], matches[pattern]], {ExpressionArguments[list]}, {whole}],
								{Typed[next, Expressions], Typed[last, {Expressions}], Typed[skipped, {Expressions}]} |-> {whole},
								others
							],
						rest
					],
				parts
			]
	],
	TypeTheoryDefinition["spliceArgument",
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[item, Expressions]} |->
			If["hasDirectHead"[item, "spliceHead"], "spliceParts"[matches, head, item, {ExpressionArguments[item]}], {item}]
	],
	TypeTheoryDefinition["spliceEach",
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]} |->
			"concatenateArguments"[Map["spliceArgument"[matches, head], items]]
	],
	TypeTheoryDefinition["anySpliceQ", Typed[items, {Expressions}] |->
		InductiveRecursor[List][
			Typed[list, {Expressions}] |-> Booleans,
			"false",
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[found, Booleans]} |-> "or"["hasDirectHead"[item, "spliceHead"], found],
			items
		]
	],
	(* The source returns the arguments early where none of them is a Splice. *)
	TypeTheoryDefinition["spliceArguments", {
		Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[complete, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> If["or"[complete, "not"["anySpliceQ"[items]]], items, "spliceEach"[matches, head, items]]],

	(* The leaves of a call of the Flat head inside a written Unevaluated, each marked for itself. *)
	TypeTheoryDefinition["markLeaves", {Typed[head, Expressions], Typed[item, Expressions]} |->
		InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {Construct["writtenMarker", "atom"[a]]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[leaves, {Expressions}]} |->
				If[SameQ[h, head], leaves, {Construct["writtenMarker", Construct[h, parts]]}],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			item
		]
	],
	TypeTheoryDefinition["markLeavesOf", {Typed[head, Expressions], Typed[items, Expressions...]} |->
		InductiveRecursor[Expressions, 1][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {Construct["writtenMarker", "atom"[a]]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[leaves, {Expressions}]} |->
				If[SameQ[h, head], leaves, {Construct["writtenMarker", Construct[h, parts]]}],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			items
		]
	],
	TypeTheoryDefinition["flattenWritten", {Typed[head, Expressions], Typed[parts, Expressions...]} |->
		InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> {Expressions},
			{Construct["writtenMarker"]},
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[ignored, {Expressions}]} |->
				InductiveRecursor["sequenceOf"][
					Typed[ys, Expressions...] |-> {Expressions},
					If["hasDirectHead"[x, head], "markLeaves"[head, x], {Construct["writtenMarker", x]}],
					{Typed[y, Expressions], Typed[others, Expressions...], Typed[unused, {Expressions}]} |-> {Construct["writtenMarker", x, y, others]},
					rest
				],
			parts
		]
	],
	(* The three rules of the source for one argument, in order, by the results of their tests. *)
	TypeTheoryDefinition["flattenChoice", {
		Typed[same, Booleans], Typed[marked, Booleans], Typed[inner, {Expressions}], Typed[written, {Expressions}], Typed[whole, Expressions]
	} |-> If[same, inner, If[marked, written, {whole}]]],
	TypeTheoryDefinition["flattenArgument", {Typed[head, Expressions], Typed[item, Expressions]} |->
		InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[inner, {Expressions}]} |->
				"flattenChoice"[SameQ[h, head], SameQ[h, "writtenMarker"], inner, "flattenWritten"[head, parts], Construct[h, parts]],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			item
		]
	],
	(* The same recursion on a sequence of arguments. *)
	TypeTheoryDefinition["flattenSequence", {Typed[head, Expressions], Typed[items, Expressions...]} |->
		InductiveRecursor[Expressions, 1][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[inner, {Expressions}]} |->
				"flattenChoice"[SameQ[h, head], SameQ[h, "writtenMarker"], inner, "flattenWritten"[head, parts], Construct[h, parts]],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			items
		]
	],
	TypeTheoryDefinition["flattenEach", {Typed[head, Expressions], Typed[items, {Expressions}]} |->
		"concatenateArguments"[Map["flattenArgument"[head], items]]
	],
	TypeTheoryDefinition["flattenArguments", {Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]} |->
		If[flat, "flattenEach"[head, items], items]
	],

	(* All the passes, in the order of evaluatorEvalCallStep. *)
	TypeTheoryDefinition["prepareCall", {
		Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
		Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
		Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> "flattenArguments"[flat, head, "spliceArguments"[matches, complete, head, "prepareArguments"[nested, complete, all, first, rest, keep, items]]]],

	(* The marker. *)
	TypeTheoryTheorem["writtenUnevaluatedIsRestored",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[parts, Expressions...]},
			"restoreArgument"["evaluateArgument"[nested, held, Construct["unevaluatedHead", parts]]] == Construct["unevaluatedHead", parts]],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[parts, Expressions...]} |->
			"equalityReflexivity"[Construct["unevaluatedHead", parts]]
	],
	TypeTheoryTheorem["writtenUnevaluatedIsStripped",
		ForAll[{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[item, Expressions]},
			"stripArgument"["evaluateArgument"[nested, held, Construct["unevaluatedHead", item]]] == item],
		{Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[held, Booleans], Typed[item, Expressions]} |-> "equalityReflexivity"[item]
	],
	TypeTheoryTheorem["unmarkedIsStripped",
		ForAll[Typed[item, Expressions], Implies["hasDirectHead"[item, "writtenMarker"] == "false", "stripArgument"[item] == item]],
		{Typed[item, Expressions], Typed[unmarked, "hasDirectHead"[item, "writtenMarker"] == "false"]} |->
			"equalityCongruence"[Typed[b, Booleans] |-> If[b, "strippedParts"[{ExpressionArguments[item]}], item], unmarked]
	],
	TypeTheoryTheorem["unmarkedIsRestored",
		ForAll[Typed[item, Expressions], Implies["hasDirectHead"[item, "writtenMarker"] == "false", "restoreArgument"[item] == item]],
		{Typed[item, Expressions], Typed[unmarked, "hasDirectHead"[item, "writtenMarker"] == "false"]} |->
			"equalityCongruence"[Typed[b, Booleans] |-> If[b, Construct["unevaluatedHead", ExpressionArguments[item]], item], unmarked]
	],
	TypeTheoryTheorem["restoredHasNoMarker",
		ForAll[Typed[item, Expressions], "hasDirectHead"["restoreArgument"[item], "writtenMarker"] == "false"],
		Typed[item, Expressions] |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> Implies["hasDirectHead"[item, "writtenMarker"] == b,
				"hasDirectHead"[If[b, Construct["unevaluatedHead", ExpressionArguments[item]], item], "writtenMarker"] == "false"],
			Typed[unmarked, "hasDirectHead"[item, "writtenMarker"] == "false"] |-> unmarked,
			Typed[marked, "hasDirectHead"[item, "writtenMarker"] == "true"] |-> "equalityReflexivity"["false"],
			"hasDirectHead"[item, "writtenMarker"]
		]["equalityReflexivity"["hasDirectHead"[item, "writtenMarker"]]]
	],

	(* Splice. *)
	TypeTheoryTheorem["holdAllCompletePreservesSplice",
		ForAll[{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]},
			"spliceArguments"[matches, "true", head, items] == items],
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]} |-> "equalityReflexivity"[items]
	],
	TypeTheoryTheorem["spliceIntoList",
		ForAll[{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[parts, Expressions...], Typed[rest, {Expressions}]},
			"spliceArguments"[matches, "false", "listHead", Prepend[Construct["spliceHead", Construct["listHead", parts]]][rest]] ==
				Join[{parts}, "spliceEach"[matches, "listHead", rest]]],
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[parts, Expressions...], Typed[rest, {Expressions}]} |->
			"equalityReflexivity"[Join[{parts}, "spliceEach"[matches, "listHead", rest]]]
	],
	TypeTheoryTheorem["spliceWherePatternMatches",
		ForAll[{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[pattern, Expressions], Typed[parts, Expressions...]},
			"spliceArgument"[matches, head, Construct["spliceHead", Construct["listHead", parts], pattern]] ==
				If[matches[pattern], {parts}, {Construct["spliceHead", Construct["listHead", parts], pattern]}]],
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[pattern, Expressions], Typed[parts, Expressions...]} |->
			"equalityReflexivity"[If[matches[pattern], {parts}, {Construct["spliceHead", Construct["listHead", parts], pattern]}]]
	],
	TypeTheoryTheorem["orFalseLeft",
		ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, Implies["or"[a, b] == "false", a == "false"]],
		{Typed[a, Booleans], Typed[b, Booleans]} |-> InductiveRecursor[Booleans][
			Typed[c, Booleans] |-> Implies["or"[c, b] == "false", c == "false"],
			Typed[h, "or"["false", b] == "false"] |-> "equalityReflexivity"["false"],
			Typed[h, "or"["true", b] == "false"] |-> h,
			a
		]
	],
	TypeTheoryTheorem["orFalseRight",
		ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, Implies["or"[a, b] == "false", b == "false"]],
		{Typed[a, Booleans], Typed[b, Booleans]} |-> InductiveRecursor[Booleans][
			Typed[c, Booleans] |-> Implies["or"[c, b] == "false", b == "false"],
			Typed[h, "or"["false", b] == "false"] |-> h,
			Typed[h, "or"["true", b] == "false"] |-> "falseElimination"["trueNotFalse"[h]],
			a
		]
	],
	TypeTheoryTheorem["noSpliceIsUnchanged",
		ForAll[{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]},
			Implies["anySpliceQ"[items] == "false", "spliceEach"[matches, head, items] == items]],
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]} |-> InductiveRecursor[List][
			Typed[list, {Expressions}] |-> Implies["anySpliceQ"[list] == "false", "spliceEach"[matches, head, list] == list],
			Typed[none, "false" == "false"] |-> "equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, Implies["anySpliceQ"[rest] == "false", "spliceEach"[matches, head, rest] == rest]],
				Typed[none, "or"["hasDirectHead"[item, "spliceHead"], "anySpliceQ"[rest]] == "false"]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[
					Typed[b, Booleans] |-> Join[If[b, "spliceParts"[matches, head, item, {ExpressionArguments[item]}], {item}], "spliceEach"[matches, head, rest]],
					"orFalseLeft"["hasDirectHead"[item, "spliceHead"], "anySpliceQ"[rest], none]],
				"equalityCongruence"[Typed[tail, {Expressions}] |-> Prepend[item][tail],
					hypothesis["orFalseRight"["hasDirectHead"[item, "spliceHead"], "anySpliceQ"[rest], none]]]
			],
			items
		]
	],
	(* So the early return changes no result, and Splice is one pass over the arguments. *)
	TypeTheoryTheorem["spliceArgumentsCorrect",
		ForAll[{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]},
			"spliceArguments"[matches, "false", head, items] == "spliceEach"[matches, head, items]],
		{Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[head, Expressions], Typed[items, {Expressions}]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> Implies["anySpliceQ"[items] == b,
				If["or"["false", "not"[b]], items, "spliceEach"[matches, head, items]] == "spliceEach"[matches, head, items]],
			Typed[none, "anySpliceQ"[items] == "false"] |-> "equalitySymmetry"["noSpliceIsUnchanged"[matches, head, items, none]],
			Typed[some, "anySpliceQ"[items] == "true"] |-> "equalityReflexivity"["spliceEach"[matches, head, items]],
			"anySpliceQ"[items]
		]["equalityReflexivity"["anySpliceQ"[items]]]
	],

	(* Flat. *)
	TypeTheoryTheorem["withoutFlatUnchanged",
		ForAll[{Typed[head, Expressions], Typed[items, {Expressions}]}, "flattenArguments"["false", head, items] == items],
		{Typed[head, Expressions], Typed[items, {Expressions}]} |-> "equalityReflexivity"[items]
	],
	TypeTheoryTheorem["flattenEachJoin",
		ForAll[{Typed[head, Expressions], Typed[a, {Expressions}], Typed[b, {Expressions}]},
			"flattenEach"[head, Join[a, b]] == Join["flattenEach"[head, a], "flattenEach"[head, b]]],
		{Typed[head, Expressions], Typed[a, {Expressions}], Typed[b, {Expressions}]} |-> InductiveRecursor[List][
			Typed[list, {Expressions}] |-> ("flattenEach"[head, Join[list, b]] == Join["flattenEach"[head, list], "flattenEach"[head, b]]),
			"equalityReflexivity"["flattenEach"[head, b]],
			{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, "flattenEach"[head, Join[rest, b]] == Join["flattenEach"[head, rest], "flattenEach"[head, b]]]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"[head, item], tail], hypothesis],
				"equalitySymmetry"["joinAssociativity"["flattenArgument"[head, item], "flattenEach"[head, rest], "flattenEach"[head, b]]]
			],
			a
		]
	],
	TypeTheoryTheorem["flattenSequenceCorrect",
		ForAll[{Typed[head, Expressions], Typed[items, Expressions...]}, "flattenSequence"[head, items] == "flattenEach"[head, {items}]],
		{Typed[head, Expressions], Typed[items, Expressions...]} |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("flattenSequence"[head, xs] == "flattenEach"[head, {xs}]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[hypothesis, "flattenSequence"[head, rest] == "flattenEach"[head, {rest}]]} |->
				"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"[head, x], tail], hypothesis],
			items
		]
	],
	(* A nested call of the head gives way to its flattened arguments, at any depth. *)
	TypeTheoryTheorem["nestedCallIsFlattened",
		ForAll[{Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...]},
			Implies[SameQ[h, head] == "true", "flattenArgument"[head, Construct[h, parts]] == "flattenEach"[head, {parts}]]],
		{Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...], Typed[same, SameQ[h, head] == "true"]} |->
			"equalityTransitivity"[
				"equalityCongruence"[
					Typed[b, Booleans] |-> "flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[head, parts], "flattenWritten"[head, parts], Construct[h, parts]],
					same],
				"flattenSequenceCorrect"[head, parts]
			]
	],
	(* Flattening again changes nothing. The marker must not be the head itself, which a private symbol ensures. *)
	TypeTheoryTheorem["markedIsFlattened",
		ForAll[{Typed[head, Expressions], Typed[parts, Expressions...]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[head, {Construct["writtenMarker", parts]}] == "flattenWritten"[head, parts]]],
		{Typed[head, Expressions], Typed[parts, Expressions...], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |->
			"equalityTransitivity"[
				"equalityCongruence"[
					Typed[b, Booleans] |-> Join["flattenChoice"[b, "true", "flattenSequence"[head, parts], "flattenWritten"[head, parts],
						Construct["writtenMarker", parts]], Typed[{}, {Expressions}]],
					distinct],
				"joinEmptyRight"["flattenWritten"[head, parts]]
			]
	],
	TypeTheoryTheorem["leavesStayFlat",
		ForAll[{Typed[head, Expressions], Typed[item, Expressions]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[head, "markLeaves"[head, item]] == "markLeaves"[head, item]]],
		{Typed[head, Expressions], Typed[item, Expressions], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenEach"[head, "markLeaves"[head, x]] == "markLeaves"[head, x]),
			Typed[xs, Expressions...] |-> ("flattenEach"[head, "markLeavesOf"[head, xs]] == "markLeavesOf"[head, xs]),
			Typed[a, Atoms] |-> "markedIsFlattened"[head, Unevaluated["atom"[a]], distinct],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenEach"[head, "markLeaves"[head, h]] == "markLeaves"[head, h]],
				Typed[hypothesis, "flattenEach"[head, "markLeavesOf"[head, parts]] == "markLeavesOf"[head, parts]]
			} |-> InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> Implies[SameQ[h, head] == b,
					"flattenEach"[head, If[b, "markLeavesOf"[head, parts], {Construct["writtenMarker", Construct[h, parts]]}]] ==
						If[b, "markLeavesOf"[head, parts], {Construct["writtenMarker", Construct[h, parts]]}]],
				Typed[other, SameQ[h, head] == "false"] |-> "equalityTransitivity"[
					"markedIsFlattened"[head, Unevaluated[Construct[h, parts]], distinct],
					"equalityCongruence"[Typed[b, Booleans] |-> If[b, "markLeaves"[head, Construct[h, parts]], {Construct["writtenMarker", Construct[h, parts]]}], other]
				],
				Typed[same, SameQ[h, head] == "true"] |-> hypothesis,
				SameQ[h, head]
			]["equalityReflexivity"[SameQ[h, head]]],
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenEach"[head, "markLeaves"[head, x]] == "markLeaves"[head, x]],
				Typed[others, "flattenEach"[head, "markLeavesOf"[head, rest]] == "markLeavesOf"[head, rest]]
			} |-> "equalityTransitivity"[
				"flattenEachJoin"[head, "markLeaves"[head, x], "markLeavesOf"[head, rest]],
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[head, "markLeavesOf"[head, rest]]], first],
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["markLeaves"[head, x], tail], others]
				]
			],
			item
		]
	],
	TypeTheoryTheorem["writtenStaysFlat",
		ForAll[{Typed[head, Expressions], Typed[parts, Expressions...]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[head, "flattenWritten"[head, parts]] == "flattenWritten"[head, parts]]],
		{Typed[head, Expressions], Typed[parts, Expressions...], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("flattenEach"[head, "flattenWritten"[head, xs]] == "flattenWritten"[head, xs]),
			"markedIsFlattened"[head, Unevaluated[], distinct],
			{
				Typed[x, Expressions], Typed[rest, Expressions...],
				Typed[ignored, "flattenEach"[head, "flattenWritten"[head, rest]] == "flattenWritten"[head, rest]]
			} |-> InductiveRecursor["sequenceOf"][
				Typed[ys, Expressions...] |->
					("flattenEach"[head, "flattenWritten"[head, Unevaluated[x, ys]]] == "flattenWritten"[head, Unevaluated[x, ys]]),
				InductiveRecursor[Booleans][
					Typed[b, Booleans] |-> Implies["hasDirectHead"[x, head] == b,
						"flattenEach"[head, If[b, "markLeaves"[head, x], {Construct["writtenMarker", x]}]] ==
							If[b, "markLeaves"[head, x], {Construct["writtenMarker", x]}]],
					Typed[other, "hasDirectHead"[x, head] == "false"] |-> "equalityTransitivity"[
						"markedIsFlattened"[head, Unevaluated[x], distinct],
						"equalityCongruence"[Typed[b, Booleans] |-> If[b, "markLeaves"[head, x], {Construct["writtenMarker", x]}], other]
					],
					Typed[direct, "hasDirectHead"[x, head] == "true"] |-> "leavesStayFlat"[head, x, distinct],
					"hasDirectHead"[x, head]
				]["equalityReflexivity"["hasDirectHead"[x, head]]],
				{
					Typed[y, Expressions], Typed[others, Expressions...],
					Typed[unused, "flattenEach"[head, "flattenWritten"[head, Unevaluated[x, others]]] == "flattenWritten"[head, Unevaluated[x, others]]]
				} |-> "markedIsFlattened"[head, Unevaluated[x, y, others], distinct],
				rest
			],
			parts
		]
	],
	TypeTheoryTheorem["argumentStaysFlat",
		ForAll[{Typed[head, Expressions], Typed[item, Expressions]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[head, "flattenArgument"[head, item]] == "flattenArgument"[head, item]]],
		{Typed[head, Expressions], Typed[item, Expressions], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenEach"[head, "flattenArgument"[head, x]] == "flattenArgument"[head, x]),
			Typed[xs, Expressions...] |-> ("flattenEach"[head, "flattenSequence"[head, xs]] == "flattenSequence"[head, xs]),
			Typed[a, Atoms] |-> "equalityReflexivity"[{"atom"[a]}],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenEach"[head, "flattenArgument"[head, h]] == "flattenArgument"[head, h]],
				Typed[hypothesis, "flattenEach"[head, "flattenSequence"[head, parts]] == "flattenSequence"[head, parts]]
			} |-> InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> Implies[SameQ[h, head] == b,
					"flattenEach"[head, "flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[head, parts], "flattenWritten"[head, parts], Construct[h, parts]]] ==
						"flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[head, parts], "flattenWritten"[head, parts], Construct[h, parts]]],
				Typed[other, SameQ[h, head] == "false"] |-> InductiveRecursor[Booleans][
					Typed[c, Booleans] |-> Implies[SameQ[h, "writtenMarker"] == c,
						"flattenEach"[head, If[c, "flattenWritten"[head, parts], {Construct[h, parts]}]] == If[c, "flattenWritten"[head, parts], {Construct[h, parts]}]],
					Typed[ordinary, SameQ[h, "writtenMarker"] == "false"] |-> "equalityTransitivity"[
						"equalityCongruence"[
							Typed[b, Booleans] |-> Join["flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[head, parts], "flattenWritten"[head, parts],
								Construct[h, parts]], Typed[{}, {Expressions}]],
							other],
						"equalityCongruence"[
							Typed[c, Booleans] |-> Join["flattenChoice"["false", c, "flattenSequence"[head, parts], "flattenWritten"[head, parts],
								Construct[h, parts]], Typed[{}, {Expressions}]],
							ordinary]
					],
					Typed[marked, SameQ[h, "writtenMarker"] == "true"] |-> "writtenStaysFlat"[head, parts, distinct],
					SameQ[h, "writtenMarker"]
				]["equalityReflexivity"[SameQ[h, "writtenMarker"]]],
				Typed[same, SameQ[h, head] == "true"] |-> hypothesis,
				SameQ[h, head]
			]["equalityReflexivity"[SameQ[h, head]]],
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenEach"[head, "flattenArgument"[head, x]] == "flattenArgument"[head, x]],
				Typed[others, "flattenEach"[head, "flattenSequence"[head, rest]] == "flattenSequence"[head, rest]]
			} |-> "equalityTransitivity"[
				"flattenEachJoin"[head, "flattenArgument"[head, x], "flattenSequence"[head, rest]],
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[head, "flattenSequence"[head, rest]]], first],
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"[head, x], tail], others]
				]
			],
			item
		]
	],
	TypeTheoryTheorem["flattenEachIdempotent",
		ForAll[{Typed[head, Expressions], Typed[items, {Expressions}]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[head, "flattenEach"[head, items]] == "flattenEach"[head, items]]],
		{Typed[head, Expressions], Typed[items, {Expressions}], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[List][
			Typed[list, {Expressions}] |-> ("flattenEach"[head, "flattenEach"[head, list]] == "flattenEach"[head, list]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[hypothesis, "flattenEach"[head, "flattenEach"[head, rest]] == "flattenEach"[head, rest]]} |->
				"equalityTransitivity"[
					"flattenEachJoin"[head, "flattenArgument"[head, item], "flattenEach"[head, rest]],
					"equalityTransitivity"[
						"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[head, "flattenEach"[head, rest]]], "argumentStaysFlat"[head, item, distinct]],
						"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"[head, item], tail], hypothesis]
					]
				],
			items
		]
	],
	TypeTheoryTheorem["flattenArgumentsIdempotent",
		ForAll[{Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenArguments"[flat, head, "flattenArguments"[flat, head, items]] == "flattenArguments"[flat, head, items]]],
		{Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |->
			InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> ("flattenArguments"[b, head, "flattenArguments"[b, head, items]] == "flattenArguments"[b, head, items]),
				"equalityReflexivity"[items],
				"flattenEachIdempotent"[head, items, distinct],
				flat
			]
	],
	TypeTheoryTheorem["preparedCallIsFlat",
		ForAll[{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}]
		}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenArguments"[flat, head, "prepareCall"[nested, matches, complete, all, first, rest, keep, flat, head, items]] ==
				"prepareCall"[nested, matches, complete, all, first, rest, keep, flat, head, items]]],
		{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}], Typed[distinct, SameQ["writtenMarker", head] == "false"]
		} |-> "flattenArgumentsIdempotent"[flat, head,
			"spliceArguments"[matches, complete, head, "prepareArguments"[nested, complete, all, first, rest, keep, items]], distinct]
	]
}]
]
