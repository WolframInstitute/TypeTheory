(* ::Package:: *)

(* The passes that follow sequence splicing in SystemLibrary/Core/Evaluator.wl: Splice, then Flat, and
   the two ways a written Unevaluated leaves its marker. Then evaluatorPrepareArgs, which orders the passes
   and says whether the call is to be evaluated again. The caller supplies the pattern test of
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
	(* The arguments of a flattened call are spliced before they are flattened, unless the head has SequenceHold, which
	   keep stands for. So a Sequence among them gives way to its parts at any depth. The recursion does both at once:
	   flattenInner is what one of those arguments leaves, and flattenSequence what a sequence of them leaves. *)
	TypeTheoryDefinition["flattenInner", {Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions]} |->
		InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[inner, {Expressions}]} |->
				If["and"["not"[keep], SameQ[h, "sequenceHead"]], inner,
					"flattenChoice"[SameQ[h, head], SameQ[h, "writtenMarker"], inner, "flattenWritten"[head, parts], Construct[h, parts]]],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			item
		]
	],
	TypeTheoryDefinition["flattenSequence", {Typed[keep, Booleans], Typed[head, Expressions], Typed[items, Expressions...]} |->
		InductiveRecursor[Expressions, 1][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[inner, {Expressions}]} |->
				If["and"["not"[keep], SameQ[h, "sequenceHead"]], inner,
					"flattenChoice"[SameQ[h, head], SameQ[h, "writtenMarker"], inner, "flattenWritten"[head, parts], Construct[h, parts]]],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> Join[first, others],
			items
		]
	],
	(* An argument of the call itself was spliced by the pass before, so a Sequence that is still there stays. *)
	TypeTheoryDefinition["flattenNode", {Typed[keep, Booleans], Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...]} |->
		"flattenChoice"[SameQ[h, head], SameQ[h, "writtenMarker"], "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts], Construct[h, parts]]
	],
	TypeTheoryDefinition["flattenArgument", {Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions]} |->
		InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> {Expressions},
			Typed[xs, Expressions...] |-> {Expressions},
			Typed[a, Atoms] |-> {"atom"[a]},
			{Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, {Expressions}], Typed[unused, {Expressions}]} |-> "flattenNode"[keep, head, h, parts],
			Typed[{}, {Expressions}],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, {Expressions}], Typed[others, {Expressions}]} |-> others,
			item
		]
	],
	TypeTheoryDefinition["flattenEach", {Typed[keep, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]} |->
		"concatenateArguments"[Map["flattenArgument"[keep, head], items]]
	],
	TypeTheoryDefinition["flattenArguments", {
		Typed[keep, Booleans], Typed[complete, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> If["and"["not"[complete], flat], "flattenEach"[keep, head, items], items]],

	(* What the preparation gives: the arguments, whether the call of them is evaluated again, and whether holds keep
	   arguments that moved, so that a call without rules stays as it is. *)
	TypeTheoryInductiveType["PreparedArguments", TypeUniverse[1], {
		"prepared" -> ForAll[{Typed[arguments, {Expressions}], Typed[again, Booleans], Typed[moved, Booleans]}, "PreparedArguments"]
	}],
	TypeTheoryDefinition["preparedList", Typed[outcome, "PreparedArguments"] |->
		InductiveRecursor["PreparedArguments"][Typed[p, "PreparedArguments"] |-> {Expressions},
			{Typed[arguments, {Expressions}], Typed[again, Booleans], Typed[moved, Booleans]} |-> arguments, outcome]
	],
	TypeTheoryDefinition["evaluateAgainQ", Typed[outcome, "PreparedArguments"] |->
		InductiveRecursor["PreparedArguments"][Typed[p, "PreparedArguments"] |-> Booleans,
			{Typed[arguments, {Expressions}], Typed[again, Booleans], Typed[moved, Booleans]} |-> again, outcome]
	],

	(* The holds of the first place and of the places after it, evaluatorHeldPlaces. *)
	TypeTheoryDefinition["placeHeldQ", {Typed[complete, Booleans], Typed[all, Booleans], Typed[place, Booleans]} |-> "or"["or"[complete, all], place]],
	TypeTheoryDefinition["someHeldQ", {Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans]} |-> "or"["placeHeldQ"[complete, all, first], "placeHeldQ"[complete, all, rest]]],
	TypeTheoryDefinition["onlyFirstHeldQ", {Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans]} |-> "and"["placeHeldQ"[complete, all, first], "not"["placeHeldQ"[complete, all, rest]]]],

	(* The two early answers ask for another evaluation of the call, and the last one only sometimes. *)
	TypeTheoryDefinition["chooseOutcome", {
		Typed[one, Booleans], Typed[two, Booleans], Typed[a, {Expressions}], Typed[b, {Expressions}], Typed[last, "PreparedArguments"]
	} |-> If[one, "prepared"[a, "true", "false"], If[two, "prepared"[b, "true", "false"], last]]],
	TypeTheoryDefinition["lastOutcome", {
		Typed[some, Booleans], Typed[onlyFirst, Booleans], Typed[items, {Expressions}], Typed[spliced, {Expressions}], Typed[flattened, {Expressions}]
	} |-> "prepared"[flattened,
		"and"[some, "and"["differQ"[flattened, spliced], "or"[onlyFirst, "anySpliceQ"[flattened]]]],
		"and"[some, "differQ"[flattened, items]]]
	],
	TypeTheoryDefinition["prepareSpliced", {
		Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
		Typed[head, Expressions], Typed[items, {Expressions}], Typed[sequenced, {Expressions}]
	} |-> "chooseOutcome"[
		"and"["onlyFirstHeldQ"[complete, all, first, rest], "differQ"[sequenced, items]],
		"and"["someHeldQ"[complete, all, first, rest], "differQ"["spliceArguments"[matches, complete, head, sequenced], sequenced]],
		"flattenArguments"[keep, complete, flat, head, sequenced],
		"spliceArguments"[matches, complete, head, sequenced],
		"lastOutcome"["someHeldQ"[complete, all, first, rest], "onlyFirstHeldQ"[complete, all, first, rest], items,
			"spliceArguments"[matches, complete, head, sequenced],
			"flattenArguments"[keep, complete, flat, head, "spliceArguments"[matches, complete, head, sequenced]]]
	]],
	TypeTheoryDefinition["prepareEvaluated", {
		Typed[matches, TypeSpecifier[Expressions -> Booleans]], Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
		Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> "prepareSpliced"[matches, complete, all, first, rest, keep, flat, head, items, "spliceSequences"[keep, complete, items]]],
	(* All the passes, in the order of evaluatorEvalCallStep. *)
	TypeTheoryDefinition["prepareCall", {
		Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
		Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
		Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> "prepareEvaluated"[matches, complete, all, first, rest, keep, flat, head, "evaluateArguments"[nested, complete, all, first, rest, items]]],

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
		ForAll[{Typed[keep, Booleans], Typed[complete, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]},
			"flattenArguments"[keep, complete, "false", head, items] == items],
		{Typed[keep, Booleans], Typed[complete, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> ("flattenArguments"[keep, b, "false", head, items] == items),
			"equalityReflexivity"[items], "equalityReflexivity"[items], complete
		]
	],
	TypeTheoryTheorem["holdAllCompletePreservesFlat",
		ForAll[{Typed[keep, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]},
			"flattenArguments"[keep, "true", flat, head, items] == items],
		{Typed[keep, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]} |-> "equalityReflexivity"[items]
	],
	TypeTheoryTheorem["flattenEachJoin",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[a, {Expressions}], Typed[b, {Expressions}]},
			"flattenEach"[keep, head, Join[a, b]] == Join["flattenEach"[keep, head, a], "flattenEach"[keep, head, b]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[a, {Expressions}], Typed[b, {Expressions}]} |-> InductiveRecursor[List][
			Typed[list, {Expressions}] |-> ("flattenEach"[keep, head, Join[list, b]] == Join["flattenEach"[keep, head, list], "flattenEach"[keep, head, b]]),
			"equalityReflexivity"["flattenEach"[keep, head, b]],
			{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, "flattenEach"[keep, head, Join[rest, b]] == Join["flattenEach"[keep, head, rest], "flattenEach"[keep, head, b]]]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"[keep, head, item], tail], hypothesis],
				"equalitySymmetry"["joinAssociativity"["flattenArgument"[keep, head, item], "flattenEach"[keep, head, rest], "flattenEach"[keep, head, b]]]
			],
			a
		]
	],
	(* With SequenceHold the inner arguments are flattened as those of the call are. *)
	TypeTheoryTheorem["keptInnerIsArgument",
		ForAll[{Typed[head, Expressions], Typed[item, Expressions]}, "flattenInner"["true", head, item] == "flattenArgument"["true", head, item]],
		{Typed[head, Expressions], Typed[item, Expressions]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenInner"["true", head, x] == "flattenArgument"["true", head, x]),
			Typed[xs, Expressions...] |-> ("true" == "true"),
			Typed[a, Atoms] |-> "equalityReflexivity"[{"atom"[a]}],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenInner"["true", head, h] == "flattenArgument"["true", head, h]],
				Typed[unused, "true" == "true"]
			} |-> "equalityReflexivity"["flattenNode"["true", head, h, parts]],
			"equalityReflexivity"["true"],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenInner"["true", head, x] == "flattenArgument"["true", head, x]], Typed[others, "true" == "true"]} |->
				others,
			item
		]
	],
	TypeTheoryTheorem["keptSequenceIsFlattened",
		ForAll[{Typed[head, Expressions], Typed[items, Expressions...]}, "flattenSequence"["true", head, items] == "flattenEach"["true", head, {items}]],
		{Typed[head, Expressions], Typed[items, Expressions...]} |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("flattenSequence"["true", head, xs] == "flattenEach"["true", head, {xs}]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[hypothesis, "flattenSequence"["true", head, rest] == "flattenEach"["true", head, {rest}]]} |->
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenSequence"["true", head, rest]], "keptInnerIsArgument"[head, x]],
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"["true", head, x], tail], hypothesis]
				],
			items
		]
	],
	(* Without it they are spliced first. The two sides differ only in whether splicing and flattening take turns. *)
	TypeTheoryTheorem["splicedInnerIsFlattened",
		ForAll[{Typed[head, Expressions], Typed[item, Expressions]},
			"flattenInner"["false", head, item] == "flattenEach"["false", head, "argumentParts"[item]]],
		{Typed[head, Expressions], Typed[item, Expressions]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenInner"["false", head, x] == "flattenEach"["false", head, "argumentParts"[x]]),
			Typed[xs, Expressions...] |-> ("flattenSequence"["false", head, xs] == "flattenEach"["false", head, "sequenceParts"[xs]]),
			Typed[a, Atoms] |-> "equalityReflexivity"[{"atom"[a]}],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenInner"["false", head, h] == "flattenEach"["false", head, "argumentParts"[h]]],
				Typed[hypothesis, "flattenSequence"["false", head, parts] == "flattenEach"["false", head, "sequenceParts"[parts]]]
			} |-> InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> (If[b, "flattenSequence"["false", head, parts], "flattenNode"["false", head, h, parts]] ==
					"flattenEach"["false", head, "argumentChoice"[b, "sequenceParts"[parts], Construct[h, parts]]]),
				"equalitySymmetry"["joinEmptyRight"["flattenNode"["false", head, h, parts]]],
				hypothesis,
				SameQ[h, "sequenceHead"]
			],
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenInner"["false", head, x] == "flattenEach"["false", head, "argumentParts"[x]]],
				Typed[others, "flattenSequence"["false", head, rest] == "flattenEach"["false", head, "sequenceParts"[rest]]]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenSequence"["false", head, rest]], first],
				"equalityTransitivity"[
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenEach"["false", head, "argumentParts"[x]], tail], others],
					"equalitySymmetry"["flattenEachJoin"["false", head, "argumentParts"[x], "sequenceParts"[rest]]]
				]
			],
			item
		]
	],
	TypeTheoryTheorem["splicedSequenceIsFlattened",
		ForAll[{Typed[head, Expressions], Typed[items, Expressions...]},
			"flattenSequence"["false", head, items] == "flattenEach"["false", head, "sequenceParts"[items]]],
		{Typed[head, Expressions], Typed[items, Expressions...]} |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("flattenSequence"["false", head, xs] == "flattenEach"["false", head, "sequenceParts"[xs]]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[hypothesis, "flattenSequence"["false", head, rest] == "flattenEach"["false", head, "sequenceParts"[rest]]]} |->
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenSequence"["false", head, rest]], "splicedInnerIsFlattened"[head, x]],
					"equalityTransitivity"[
						"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenEach"["false", head, "argumentParts"[x]], tail], hypothesis],
						"equalitySymmetry"["flattenEachJoin"["false", head, "argumentParts"[x], "sequenceParts"[rest]]]
					]
				],
			items
		]
	],
	(* The one recursion of the model is the source's: splice the arguments, then flatten each. *)
	TypeTheoryTheorem["flattenSequenceCorrect",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[items, Expressions...]},
			"flattenSequence"[keep, head, items] == "flattenEach"[keep, head, "spliceSequences"[keep, "false", {items}]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[items, Expressions...]} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> ("flattenSequence"[b, head, items] == "flattenEach"[b, head, "spliceSequences"[b, "false", {items}]]),
			"equalityTransitivity"["splicedSequenceIsFlattened"[head, items],
				"equalityCongruence"[Typed[list, {Expressions}] |-> "flattenEach"["false", head, list], "sequencePartsCorrect"[items]]],
			"keptSequenceIsFlattened"[head, items],
			keep
		]
	],
	(* A nested call of the head gives way to its arguments, spliced and flattened, at any depth. *)
	TypeTheoryTheorem["nestedCallIsFlattened",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...]},
			Implies[SameQ[h, head] == "true",
				"flattenArgument"[keep, head, Construct[h, parts]] == "flattenEach"[keep, head, "spliceSequences"[keep, "false", {parts}]]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...], Typed[same, SameQ[h, head] == "true"]} |->
			"equalityTransitivity"[
				"equalityCongruence"[
					Typed[b, Booleans] |-> "flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts], Construct[h, parts]],
					same],
				"flattenSequenceCorrect"[keep, head, parts]
			]
	],
	(* Flattening again changes nothing. The marker must not be the head itself, which a private symbol ensures. *)
	TypeTheoryTheorem["markedIsFlattened",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[parts, Expressions...]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, {Construct["writtenMarker", parts]}] == "flattenWritten"[head, parts]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[parts, Expressions...], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |->
			"equalityTransitivity"[
				"equalityCongruence"[
					Typed[b, Booleans] |-> Join["flattenChoice"[b, "true", "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts],
						Construct["writtenMarker", parts]], Typed[{}, {Expressions}]],
					distinct],
				"joinEmptyRight"["flattenWritten"[head, parts]]
			]
	],
	TypeTheoryTheorem["leavesStayFlat",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, "markLeaves"[head, item]] == "markLeaves"[head, item]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenEach"[keep, head, "markLeaves"[head, x]] == "markLeaves"[head, x]),
			Typed[xs, Expressions...] |-> ("flattenEach"[keep, head, "markLeavesOf"[head, xs]] == "markLeavesOf"[head, xs]),
			Typed[a, Atoms] |-> "markedIsFlattened"[keep, head, Unevaluated["atom"[a]], distinct],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenEach"[keep, head, "markLeaves"[head, h]] == "markLeaves"[head, h]],
				Typed[hypothesis, "flattenEach"[keep, head, "markLeavesOf"[head, parts]] == "markLeavesOf"[head, parts]]
			} |-> InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> Implies[SameQ[h, head] == b,
					"flattenEach"[keep, head, If[b, "markLeavesOf"[head, parts], {Construct["writtenMarker", Construct[h, parts]]}]] ==
						If[b, "markLeavesOf"[head, parts], {Construct["writtenMarker", Construct[h, parts]]}]],
				Typed[other, SameQ[h, head] == "false"] |-> "equalityTransitivity"[
					"markedIsFlattened"[keep, head, Unevaluated[Construct[h, parts]], distinct],
					"equalityCongruence"[Typed[b, Booleans] |-> If[b, "markLeaves"[head, Construct[h, parts]], {Construct["writtenMarker", Construct[h, parts]]}], other]
				],
				Typed[same, SameQ[h, head] == "true"] |-> hypothesis,
				SameQ[h, head]
			]["equalityReflexivity"[SameQ[h, head]]],
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenEach"[keep, head, "markLeaves"[head, x]] == "markLeaves"[head, x]],
				Typed[others, "flattenEach"[keep, head, "markLeavesOf"[head, rest]] == "markLeavesOf"[head, rest]]
			} |-> "equalityTransitivity"[
				"flattenEachJoin"[keep, head, "markLeaves"[head, x], "markLeavesOf"[head, rest]],
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[keep, head, "markLeavesOf"[head, rest]]], first],
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["markLeaves"[head, x], tail], others]
				]
			],
			item
		]
	],
	TypeTheoryTheorem["writtenStaysFlat",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[parts, Expressions...]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, "flattenWritten"[head, parts]] == "flattenWritten"[head, parts]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[parts, Expressions...], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("flattenEach"[keep, head, "flattenWritten"[head, xs]] == "flattenWritten"[head, xs]),
			"markedIsFlattened"[keep, head, Unevaluated[], distinct],
			{
				Typed[x, Expressions], Typed[rest, Expressions...],
				Typed[ignored, "flattenEach"[keep, head, "flattenWritten"[head, rest]] == "flattenWritten"[head, rest]]
			} |-> InductiveRecursor["sequenceOf"][
				Typed[ys, Expressions...] |->
					("flattenEach"[keep, head, "flattenWritten"[head, Unevaluated[x, ys]]] == "flattenWritten"[head, Unevaluated[x, ys]]),
				InductiveRecursor[Booleans][
					Typed[b, Booleans] |-> Implies["hasDirectHead"[x, head] == b,
						"flattenEach"[keep, head, If[b, "markLeaves"[head, x], {Construct["writtenMarker", x]}]] ==
							If[b, "markLeaves"[head, x], {Construct["writtenMarker", x]}]],
					Typed[other, "hasDirectHead"[x, head] == "false"] |-> "equalityTransitivity"[
						"markedIsFlattened"[keep, head, Unevaluated[x], distinct],
						"equalityCongruence"[Typed[b, Booleans] |-> If[b, "markLeaves"[head, x], {Construct["writtenMarker", x]}], other]
					],
					Typed[direct, "hasDirectHead"[x, head] == "true"] |-> "leavesStayFlat"[keep, head, x, distinct],
					"hasDirectHead"[x, head]
				]["equalityReflexivity"["hasDirectHead"[x, head]]],
				{
					Typed[y, Expressions], Typed[others, Expressions...],
					Typed[unused, "flattenEach"[keep, head, "flattenWritten"[head, Unevaluated[x, others]]] == "flattenWritten"[head, Unevaluated[x, others]]]
				} |-> "markedIsFlattened"[keep, head, Unevaluated[x, y, others], distinct],
				rest
			],
			parts
		]
	],
	TypeTheoryTheorem["nodeStaysFlat",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...]}, Implies[SameQ["writtenMarker", head] == "false",
			Implies["flattenEach"[keep, head, "flattenSequence"[keep, head, parts]] == "flattenSequence"[keep, head, parts],
				"flattenEach"[keep, head, "flattenNode"[keep, head, h, parts]] == "flattenNode"[keep, head, h, parts]]]],
		{
			Typed[keep, Booleans], Typed[head, Expressions], Typed[h, Expressions], Typed[parts, Expressions...], Typed[distinct, SameQ["writtenMarker", head] == "false"],
			Typed[hypothesis, "flattenEach"[keep, head, "flattenSequence"[keep, head, parts]] == "flattenSequence"[keep, head, parts]]
		} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> Implies[SameQ[h, head] == b,
				"flattenEach"[keep, head, "flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts], Construct[h, parts]]] ==
					"flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts], Construct[h, parts]]],
			Typed[other, SameQ[h, head] == "false"] |-> InductiveRecursor[Booleans][
				Typed[c, Booleans] |-> Implies[SameQ[h, "writtenMarker"] == c,
					"flattenEach"[keep, head, If[c, "flattenWritten"[head, parts], {Construct[h, parts]}]] == If[c, "flattenWritten"[head, parts], {Construct[h, parts]}]],
				Typed[ordinary, SameQ[h, "writtenMarker"] == "false"] |-> "equalityTransitivity"[
					"equalityCongruence"[
						Typed[b, Booleans] |-> Join["flattenChoice"[b, SameQ[h, "writtenMarker"], "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts],
							Construct[h, parts]], Typed[{}, {Expressions}]],
						other],
					"equalityCongruence"[
						Typed[c, Booleans] |-> Join["flattenChoice"["false", c, "flattenSequence"[keep, head, parts], "flattenWritten"[head, parts],
							Construct[h, parts]], Typed[{}, {Expressions}]],
						ordinary]
				],
				Typed[marked, SameQ[h, "writtenMarker"] == "true"] |-> "writtenStaysFlat"[keep, head, parts, distinct],
				SameQ[h, "writtenMarker"]
			]["equalityReflexivity"[SameQ[h, "writtenMarker"]]],
			Typed[same, SameQ[h, head] == "true"] |-> hypothesis,
			SameQ[h, head]
		]["equalityReflexivity"[SameQ[h, head]]]
	],
	TypeTheoryTheorem["innerStaysFlat",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, "flattenInner"[keep, head, item]] == "flattenInner"[keep, head, item]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenEach"[keep, head, "flattenInner"[keep, head, x]] == "flattenInner"[keep, head, x]),
			Typed[xs, Expressions...] |-> ("flattenEach"[keep, head, "flattenSequence"[keep, head, xs]] == "flattenSequence"[keep, head, xs]),
			Typed[a, Atoms] |-> "equalityReflexivity"[{"atom"[a]}],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenEach"[keep, head, "flattenInner"[keep, head, h]] == "flattenInner"[keep, head, h]],
				Typed[hypothesis, "flattenEach"[keep, head, "flattenSequence"[keep, head, parts]] == "flattenSequence"[keep, head, parts]]
			} |-> InductiveRecursor[Booleans][
				Typed[b, Booleans] |-> ("flattenEach"[keep, head, If[b, "flattenSequence"[keep, head, parts], "flattenNode"[keep, head, h, parts]]] ==
					If[b, "flattenSequence"[keep, head, parts], "flattenNode"[keep, head, h, parts]]),
				"nodeStaysFlat"[keep, head, h, parts, distinct, hypothesis],
				hypothesis,
				"and"["not"[keep], SameQ[h, "sequenceHead"]]
			],
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenEach"[keep, head, "flattenInner"[keep, head, x]] == "flattenInner"[keep, head, x]],
				Typed[others, "flattenEach"[keep, head, "flattenSequence"[keep, head, rest]] == "flattenSequence"[keep, head, rest]]
			} |-> "equalityTransitivity"[
				"flattenEachJoin"[keep, head, "flattenInner"[keep, head, x], "flattenSequence"[keep, head, rest]],
				"equalityTransitivity"[
					"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[keep, head, "flattenSequence"[keep, head, rest]]], first],
					"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenInner"[keep, head, x], tail], others]
				]
			],
			item
		]
	],
	TypeTheoryTheorem["sequenceStaysFlat",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[items, Expressions...]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, "flattenSequence"[keep, head, items]] == "flattenSequence"[keep, head, items]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[items, Expressions...], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("flattenEach"[keep, head, "flattenSequence"[keep, head, xs]] == "flattenSequence"[keep, head, xs]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[hypothesis, "flattenEach"[keep, head, "flattenSequence"[keep, head, rest]] == "flattenSequence"[keep, head, rest]]} |->
				"equalityTransitivity"[
					"flattenEachJoin"[keep, head, "flattenInner"[keep, head, x], "flattenSequence"[keep, head, rest]],
					"equalityTransitivity"[
						"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[keep, head, "flattenSequence"[keep, head, rest]]], "innerStaysFlat"[keep, head, x, distinct]],
						"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenInner"[keep, head, x], tail], hypothesis]
					]
				],
			items
		]
	],
	TypeTheoryTheorem["argumentStaysFlat",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, "flattenArgument"[keep, head, item]] == "flattenArgument"[keep, head, item]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[item, Expressions], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> ("flattenEach"[keep, head, "flattenArgument"[keep, head, x]] == "flattenArgument"[keep, head, x]),
			Typed[xs, Expressions...] |-> ("true" == "true"),
			Typed[a, Atoms] |-> "equalityReflexivity"[{"atom"[a]}],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[ignored, "flattenEach"[keep, head, "flattenArgument"[keep, head, h]] == "flattenArgument"[keep, head, h]],
				Typed[unused, "true" == "true"]
			} |-> "nodeStaysFlat"[keep, head, h, parts, distinct, "sequenceStaysFlat"[keep, head, parts, distinct]],
			"equalityReflexivity"["true"],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, "flattenEach"[keep, head, "flattenArgument"[keep, head, x]] == "flattenArgument"[keep, head, x]],
				Typed[others, "true" == "true"]
			} |-> others,
			item
		]
	],
	TypeTheoryTheorem["flattenEachIdempotent",
		ForAll[{Typed[keep, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]}, Implies[SameQ["writtenMarker", head] == "false",
			"flattenEach"[keep, head, "flattenEach"[keep, head, items]] == "flattenEach"[keep, head, items]]],
		{Typed[keep, Booleans], Typed[head, Expressions], Typed[items, {Expressions}], Typed[distinct, SameQ["writtenMarker", head] == "false"]} |-> InductiveRecursor[List][
			Typed[list, {Expressions}] |-> ("flattenEach"[keep, head, "flattenEach"[keep, head, list]] == "flattenEach"[keep, head, list]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[hypothesis, "flattenEach"[keep, head, "flattenEach"[keep, head, rest]] == "flattenEach"[keep, head, rest]]} |->
				"equalityTransitivity"[
					"flattenEachJoin"[keep, head, "flattenArgument"[keep, head, item], "flattenEach"[keep, head, rest]],
					"equalityTransitivity"[
						"equalityCongruence"[Typed[front, {Expressions}] |-> Join[front, "flattenEach"[keep, head, "flattenEach"[keep, head, rest]]], "argumentStaysFlat"[keep, head, item, distinct]],
						"equalityCongruence"[Typed[tail, {Expressions}] |-> Join["flattenArgument"[keep, head, item], tail], hypothesis]
					]
				],
			items
		]
	],
	TypeTheoryTheorem["flattenArgumentsIdempotent",
		ForAll[{Typed[keep, Booleans], Typed[complete, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]},
			Implies[SameQ["writtenMarker", head] == "false",
				"flattenArguments"[keep, complete, flat, head, "flattenArguments"[keep, complete, flat, head, items]] == "flattenArguments"[keep, complete, flat, head, items]]],
		{
			Typed[keep, Booleans], Typed[complete, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}],
			Typed[distinct, SameQ["writtenMarker", head] == "false"]
		} |-> InductiveRecursor[Booleans][
			Typed[b, Booleans] |-> (If[b, "flattenEach"[keep, head, If[b, "flattenEach"[keep, head, items], items]], If[b, "flattenEach"[keep, head, items], items]] ==
				If[b, "flattenEach"[keep, head, items], items]),
			"equalityReflexivity"[items],
			"flattenEachIdempotent"[keep, head, items, distinct],
			"and"["not"[complete], flat]
		]
	],

	(* The preparation as a whole. HoldAllComplete keeps the arguments as they were written, of a Flat head too, and
	   asks for no other evaluation. *)
	TypeTheoryTheorem["holdAllCompleteKeepsCall",
		ForAll[{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}]
		}, "prepareCall"[nested, matches, "true", all, first, rest, keep, flat, head, items] == "prepared"[items, "false", "false"]],
		{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}]
		} |-> "equalityTransitivity"[
			"equalityCongruence"[
				Typed[list, {Expressions}] |-> "prepareSpliced"[matches, "true", all, first, rest, keep, flat, head, items, list],
				"holdAllCompletePreservesArguments"[keep, items]],
			"equalityCongruence"[
				Typed[d, Booleans] |-> "chooseOutcome"["false", d, items, items, "prepared"[items, "and"[d, "or"["false", "anySpliceQ"[items]]], d]],
				"listDoesNotDifferFromItself"[items]]
		]
	],
	(* Without holds nothing is evaluated again: the arguments were evaluated already. *)
	TypeTheoryTheorem["withoutHoldsOnePass",
		ForAll[{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[keep, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]
		}, "prepareCall"[nested, matches, "false", "false", "false", "false", keep, flat, head, items] ==
			"prepared"["flattenArguments"[keep, "false", flat, head, "spliceArguments"[matches, "false", head,
				"prepareArguments"[nested, "false", "false", "false", "false", keep, items]]], "false", "false"]],
		{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[keep, Booleans], Typed[flat, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]
		} |-> "equalityReflexivity"["prepared"["flattenArguments"[keep, "false", flat, head, "spliceArguments"[matches, "false", head,
			"prepareArguments"[nested, "false", "false", "false", "false", keep, items]]], "false", "false"]]
	],
	TypeTheoryTheorem["chosenOutcome",
		ForAll[{
			Typed[good, TypeSpecifier[{{Expressions}} -> TypeUniverse[0]]], Typed[one, Booleans], Typed[two, Booleans],
			Typed[a, {Expressions}], Typed[b, {Expressions}], Typed[last, "PreparedArguments"], Typed[lastGood, good["preparedList"[last]]]
		}, Implies["evaluateAgainQ"["chooseOutcome"[one, two, a, b, last]] == "false", good["preparedList"["chooseOutcome"[one, two, a, b, last]]]]],
		{
			Typed[good, TypeSpecifier[{{Expressions}} -> TypeUniverse[0]]], Typed[one, Booleans], Typed[two, Booleans],
			Typed[a, {Expressions}], Typed[b, {Expressions}], Typed[last, "PreparedArguments"], Typed[lastGood, good["preparedList"[last]]]
		} |-> InductiveRecursor[Booleans][
			Typed[c, Booleans] |-> Implies["evaluateAgainQ"["chooseOutcome"[c, two, a, b, last]] == "false", good["preparedList"["chooseOutcome"[c, two, a, b, last]]]],
			InductiveRecursor[Booleans][
				Typed[c, Booleans] |-> Implies["evaluateAgainQ"["chooseOutcome"["false", c, a, b, last]] == "false", good["preparedList"["chooseOutcome"["false", c, a, b, last]]]],
				Typed[done, "evaluateAgainQ"[last] == "false"] |-> lastGood,
				Typed[again, "true" == "false"] |-> "falseElimination"["trueNotFalse"[again]],
				two
			],
			Typed[again, "true" == "false"] |-> "falseElimination"["trueNotFalse"[again]],
			one
		]
	],
	(* A call that is not evaluated again is flat, whatever moved. *)
	TypeTheoryTheorem["preparedCallIsFlat",
		ForAll[{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}]
		}, Implies[SameQ["writtenMarker", head] == "false",
			Implies["evaluateAgainQ"["prepareCall"[nested, matches, complete, all, first, rest, keep, flat, head, items]] == "false",
				"flattenArguments"[keep, complete, flat, head, "preparedList"["prepareCall"[nested, matches, complete, all, first, rest, keep, flat, head, items]]] ==
					"preparedList"["prepareCall"[nested, matches, complete, all, first, rest, keep, flat, head, items]]]]],
		{
			Typed[nested, TypeSpecifier[Expressions -> Expressions]], Typed[matches, TypeSpecifier[Expressions -> Booleans]],
			Typed[complete, Booleans], Typed[all, Booleans], Typed[first, Booleans], Typed[rest, Booleans], Typed[keep, Booleans], Typed[flat, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}], Typed[distinct, SameQ["writtenMarker", head] == "false"]
		} |-> ({Typed[evaluated, {Expressions}], Typed[sequenced, {Expressions}]} |-> "chosenOutcome"[
			Typed[list, {Expressions}] |-> ("flattenArguments"[keep, complete, flat, head, list] == list),
			"and"["onlyFirstHeldQ"[complete, all, first, rest], "differQ"[sequenced, evaluated]],
			"and"["someHeldQ"[complete, all, first, rest], "differQ"["spliceArguments"[matches, complete, head, sequenced], sequenced]],
			"flattenArguments"[keep, complete, flat, head, sequenced],
			"spliceArguments"[matches, complete, head, sequenced],
			"lastOutcome"["someHeldQ"[complete, all, first, rest], "onlyFirstHeldQ"[complete, all, first, rest], evaluated,
				"spliceArguments"[matches, complete, head, sequenced],
				"flattenArguments"[keep, complete, flat, head, "spliceArguments"[matches, complete, head, sequenced]]],
			"flattenArgumentsIdempotent"[keep, complete, flat, head, "spliceArguments"[matches, complete, head, sequenced], distinct]
		])["evaluateArguments"[nested, complete, all, first, rest, items], "prepareArguments"[nested, complete, all, first, rest, keep, items]]
	]
}]
]
