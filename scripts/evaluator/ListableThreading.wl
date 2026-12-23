(* ::Package:: *)

(* Threading of a Listable head over the lists among its prepared arguments, evaluatorListableThreadQ and
   evaluatorThreadListable in SystemLibrary/Core/Evaluator.wl. Which arguments resist threading depends on
   the attributes of the heads inside them, so the caller supplies that test as a pure function. The two
   ways to give no call, with and without the message about unequal lengths, are told apart by
   threadMismatchQ. Threading over associations is a separate pass and is left out. *)

Needs["WolframInstitute`TypeTheory`"]

With[{base = Get[FileNameJoin[{DirectoryName[$InputFileName], "CallPreparation.wl"}]]},
TypeTheoryEnvironment[base, {
	(* Lists by position, counted from 0. *)
	TypeTheoryDefinition["partAt", {Typed[fallback, Expressions], Typed[list, {Expressions}], Typed[position, NonNegativeIntegers]} |->
		InductiveRecursor[List][
			Typed[items, {Expressions}] |-> TypeSpecifier[NonNegativeIntegers -> Expressions],
			Typed[n, NonNegativeIntegers] |-> fallback,
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[later, TypeSpecifier[NonNegativeIntegers -> Expressions]]} |->
				(Typed[n, NonNegativeIntegers] |-> InductiveRecursor[NonNegativeIntegers][
					Typed[k, NonNegativeIntegers] |-> Expressions,
					item,
					{Typed[k, NonNegativeIntegers], Typed[ignored, Expressions]} |-> later[k],
					n
				]),
			list
		][position]
	],
	TypeTheoryDefinition["tabulate", {Typed[count, NonNegativeIntegers], Typed[f, TypeSpecifier[NonNegativeIntegers -> Expressions]]} |->
		InductiveRecursor[NonNegativeIntegers][
			Typed[k, NonNegativeIntegers] |-> TypeSpecifier[TypeSpecifier[NonNegativeIntegers -> Expressions] -> {Expressions}],
			Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]] |-> Typed[{}, {Expressions}],
			{Typed[k, NonNegativeIntegers], Typed[result, TypeSpecifier[TypeSpecifier[NonNegativeIntegers -> Expressions] -> {Expressions}]]} |->
				(Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]] |-> Prepend[g[0]][result[Typed[i, NonNegativeIntegers] |-> g[i + 1]]]),
			count
		][f]
	],
	TypeTheoryDefinition["sameNumberQ", {Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]} |->
		InductiveRecursor[NonNegativeIntegers][
			Typed[k, NonNegativeIntegers] |-> TypeSpecifier[NonNegativeIntegers -> Booleans],
			Typed[j, NonNegativeIntegers] |-> InductiveRecursor[NonNegativeIntegers][
				Typed[i, NonNegativeIntegers] |-> Booleans, "true", {Typed[i, NonNegativeIntegers], Typed[ignored, Booleans]} |-> "false", j],
			{Typed[k, NonNegativeIntegers], Typed[same, TypeSpecifier[NonNegativeIntegers -> Booleans]]} |->
				(Typed[j, NonNegativeIntegers] |-> InductiveRecursor[NonNegativeIntegers][
					Typed[i, NonNegativeIntegers] |-> Booleans, "false", {Typed[i, NonNegativeIntegers], Typed[ignored, Booleans]} |-> same[i], j]),
			m
		][n]
	],
	TypeTheoryDefinition["anyArgumentQ", {Typed[test, TypeSpecifier[Expressions -> Booleans]], Typed[items, {Expressions}]} |->
		InductiveRecursor[List][
			Typed[list, {Expressions}] |-> Booleans,
			"false",
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[found, Booleans]} |-> "or"[test[item], found],
			items
		]
	],
	TypeTheoryDefinition["argumentsWhere", {Typed[test, TypeSpecifier[Expressions -> Booleans]], Typed[items, {Expressions}]} |->
		InductiveRecursor[List][
			Typed[list, {Expressions}] |-> {Expressions},
			Typed[{}, {Expressions}],
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[chosen, {Expressions}]} |-> If[test[item], Prepend[item][chosen], chosen],
			items
		]
	],

	(* One call for each position. An argument that is no list is repeated in every call. *)
	TypeTheoryDefinition["listCallQ", Typed[item, Expressions] |-> "hasDirectHead"[item, "listHead"]],
	TypeTheoryDefinition["elementAt", {Typed[position, NonNegativeIntegers], Typed[item, Expressions]} |->
		If["listCallQ"[item], "partAt"[item, {ExpressionArguments[item]}, position], item]
	],
	TypeTheoryDefinition["callAt", {Typed[head, Expressions], Typed[items, {Expressions}], Typed[position, NonNegativeIntegers]} |->
		Construct[head, Unevaluated @@ Map["elementAt"[position], items]]
	],
	TypeTheoryDefinition["threadLength", Typed[items, {Expressions}] |->
		InductiveRecursor[List][
			Typed[list, {Expressions}] |-> NonNegativeIntegers,
			0,
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[length, NonNegativeIntegers]} |->
				If["listCallQ"[item], Length[{ExpressionArguments[item]}], length],
			items
		]
	],
	TypeTheoryDefinition["lengthsAgreeQ", {Typed[count, NonNegativeIntegers], Typed[items, {Expressions}]} |->
		InductiveRecursor[List][
			Typed[list, {Expressions}] |-> Booleans,
			"true",
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[agree, Booleans]} |->
				"and"[If["listCallQ"[item], "sameNumberQ"[Length[{ExpressionArguments[item]}], count], "true"], agree],
			items
		]
	],
	TypeTheoryDefinition["threadedCall", {Typed[head, Expressions], Typed[items, {Expressions}]} |->
		Construct["listHead", Unevaluated @@ "tabulate"["threadLength"[items], "callAt"[head, items]]]
	],
	TypeTheoryDefinition["threadLists", {Typed[head, Expressions], Typed[items, {Expressions}]} |->
		If["lengthsAgreeQ"["threadLength"[items], items], "some"["threadedCall"[head, items]], Typed["none", OptionType[Expressions]]]
	],

	(* An argument that resists stops the threading, except for Plus and Times. These set such
	   arguments aside and put them after the threaded list. *)
	TypeTheoryDefinition["severalQ", Typed[items, {Expressions}] |->
		InductiveRecursor[List][
			Typed[list, {Expressions}] |-> Booleans,
			"false",
			{Typed[item, Expressions], Typed[rest, {Expressions}], Typed[ignored, Booleans]} |-> InductiveRecursor[List][
				Typed[list, {Expressions}] |-> Booleans,
				"false",
				{Typed[next, Expressions], Typed[others, {Expressions}], Typed[unused, Booleans]} |-> "true",
				rest
			],
			items
		]
	],
	TypeTheoryDefinition["setAside", {Typed[head, Expressions], Typed[kept, {Expressions}], Typed[result, OptionType[Expressions]]} |->
		InductiveRecursor[OptionType][
			Typed[choice, OptionType[Expressions]] |-> OptionType[Expressions],
			Typed["none", OptionType[Expressions]],
			Typed[call, Expressions] |-> "some"[Construct[head, Unevaluated @@ Prepend[call][kept]]],
			result
		]
	],
	TypeTheoryDefinition["threadableRest", {Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[items, {Expressions}]} |->
		"argumentsWhere"[Typed[item, Expressions] |-> "not"[resists[item]], items]
	],
	TypeTheoryDefinition["restThreadsQ", {Typed[additive, Booleans], Typed[rest, {Expressions}]} |->
		"and"[additive, "and"["severalQ"[rest], "anyArgumentQ"["listCallQ", rest]]]
	],
	TypeTheoryDefinition["threadListable", {
		Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[additive, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> If["anyArgumentQ"[resists, items],
		If["restThreadsQ"[additive, "threadableRest"[resists, items]],
			"setAside"[head, "argumentsWhere"[resists, items], "threadLists"[head, "threadableRest"[resists, items]]],
			Typed["none", OptionType[Expressions]]
		],
		"threadLists"[head, items]
	]],
	TypeTheoryDefinition["mismatchQ", {
		Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[additive, Booleans], Typed[items, {Expressions}]
	} |-> If["anyArgumentQ"[resists, items],
		"and"["restThreadsQ"[additive, "threadableRest"[resists, items]],
			"not"["lengthsAgreeQ"["threadLength"["threadableRest"[resists, items]], "threadableRest"[resists, items]]]],
		"not"["lengthsAgreeQ"["threadLength"[items], items]]
	]],

	(* The guard, on arguments stripped of their markers, and the pass itself. *)
	TypeTheoryDefinition["opaqueQ", Typed[item, Expressions] |-> "or"[
		"or"["hasDirectHead"[item, "atom"["symbolAtom"["System`SparseArray"]]], "hasDirectHead"[item, "atom"["symbolAtom"["System`NumericArray"]]]],
		"or"["hasDirectHead"[item, "atom"["symbolAtom"["System`ByteArray"]]], "hasDirectHead"[item, "atom"["symbolAtom"["System`Threaded"]]]]
	]],
	TypeTheoryDefinition["threadsQ", {Typed[listable, Booleans], Typed[complete, Booleans], Typed[items, {Expressions}]} |->
		"and"["and"[listable, "not"[complete]], "and"["anyArgumentQ"["listCallQ", items], "not"["anyArgumentQ"["opaqueQ", items]]]]
	],
	TypeTheoryDefinition["threadStep", {
		Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[listable, Booleans], Typed[complete, Booleans], Typed[additive, Booleans],
		Typed[head, Expressions], Typed[items, {Expressions}]
	} |-> If["threadsQ"[listable, complete, Map["stripArgument", items]],
		"threadListable"[resists, additive, head, Map["stripArgument", items]],
		Typed["none", OptionType[Expressions]]
	]],
	TypeTheoryDefinition["threadMismatchQ", {
		Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[listable, Booleans], Typed[complete, Booleans], Typed[additive, Booleans],
		Typed[items, {Expressions}]
	} |-> "and"["threadsQ"[listable, complete, Map["stripArgument", items]], "mismatchQ"[resists, additive, Map["stripArgument", items]]]],

	(* A table of n values has n elements, and the one at each position below n is the value there. *)
	TypeTheoryTheorem["tabulateLength",
		ForAll[{Typed[count, NonNegativeIntegers], Typed[f, TypeSpecifier[NonNegativeIntegers -> Expressions]]}, Length["tabulate"[count, f]] == count],
		{Typed[count, NonNegativeIntegers], Typed[f, TypeSpecifier[NonNegativeIntegers -> Expressions]]} |-> InductiveRecursor[NonNegativeIntegers][
			Typed[k, NonNegativeIntegers] |-> ForAll[Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]], Length["tabulate"[k, g]] == k],
			Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]] |-> "equalityReflexivity"[0],
			{
				Typed[k, NonNegativeIntegers],
				Typed[hypothesis, ForAll[Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]], Length["tabulate"[k, g]] == k]],
				Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]]
			} |-> "equalityCongruence"[Typed[m, NonNegativeIntegers] |-> m + 1, hypothesis[Typed[i, NonNegativeIntegers] |-> g[i + 1]]],
			count
		][f]
	],
	TypeTheoryTheorem["tabulateElement",
		ForAll[{
			Typed[fallback, Expressions], Typed[more, NonNegativeIntegers], Typed[position, NonNegativeIntegers],
			Typed[f, TypeSpecifier[NonNegativeIntegers -> Expressions]]
		}, "partAt"[fallback, "tabulate"[more + position + 1, f], position] == f[position]],
		{
			Typed[fallback, Expressions], Typed[more, NonNegativeIntegers], Typed[position, NonNegativeIntegers],
			Typed[f, TypeSpecifier[NonNegativeIntegers -> Expressions]]
		} |-> InductiveRecursor[NonNegativeIntegers][
			Typed[k, NonNegativeIntegers] |-> ForAll[Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]],
				"partAt"[fallback, "tabulate"[more + k + 1, g], k] == g[k]],
			Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]] |-> "equalityReflexivity"[g[0]],
			{
				Typed[k, NonNegativeIntegers],
				Typed[hypothesis, ForAll[Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]],
					"partAt"[fallback, "tabulate"[more + k + 1, g], k] == g[k]]],
				Typed[g, TypeSpecifier[NonNegativeIntegers -> Expressions]]
			} |-> hypothesis[Typed[i, NonNegativeIntegers] |-> g[i + 1]],
			position
		][f]
	],
	TypeTheoryTheorem["tabulateList",
		ForAll[{Typed[fallback, Expressions], Typed[f, TypeSpecifier[Expressions -> Expressions]], Typed[list, {Expressions}]},
			"tabulate"[Length[list], Typed[i, NonNegativeIntegers] |-> f["partAt"[fallback, list, i]]] == Map[f, list]],
		{Typed[fallback, Expressions], Typed[f, TypeSpecifier[Expressions -> Expressions]], Typed[list, {Expressions}]} |-> InductiveRecursor[List][
			Typed[items, {Expressions}] |-> ("tabulate"[Length[items], Typed[i, NonNegativeIntegers] |-> f["partAt"[fallback, items, i]]] == Map[f, items]),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, "tabulate"[Length[rest], Typed[i, NonNegativeIntegers] |-> f["partAt"[fallback, rest, i]]] == Map[f, rest]]
			} |-> "equalityCongruence"[Typed[tail, {Expressions}] |-> Prepend[f[item]][tail], hypothesis],
			list
		]
	],
	TypeTheoryTheorem["sameNumberReflexive",
		ForAll[Typed[n, NonNegativeIntegers], "sameNumberQ"[n, n] == "true"],
		Typed[n, NonNegativeIntegers] |-> InductiveRecursor[NonNegativeIntegers][
			Typed[k, NonNegativeIntegers] |-> ("sameNumberQ"[k, k] == "true"),
			"equalityReflexivity"["true"],
			{Typed[k, NonNegativeIntegers], Typed[hypothesis, "sameNumberQ"[k, k] == "true"]} |-> hypothesis,
			n
		]
	],

	TypeTheoryTheorem["listCallArguments",
		ForAll[Typed[list, {Expressions}], {ExpressionArguments[Construct["listHead", Unevaluated @@ list]]} == list],
		Typed[list, {Expressions}] |-> InductiveRecursor[List][
			Typed[items, {Expressions}] |-> ({ExpressionArguments[Construct["listHead", Unevaluated @@ items]]} == items),
			"equalityReflexivity"[Typed[{}, {Expressions}]],
			{
				Typed[item, Expressions], Typed[rest, {Expressions}],
				Typed[hypothesis, {ExpressionArguments[Construct["listHead", Unevaluated @@ rest]]} == rest]
			} |-> "equalityCongruence"[Typed[tail, {Expressions}] |-> Prepend[item][tail], hypothesis],
			list
		]
	],

	TypeTheoryTheorem["listedSequence",
		ForAll[Typed[parts, Expressions...], "sequenceOfList"[{parts}] == parts],
		Typed[parts, Expressions...] |-> InductiveRecursor["sequenceOf"][
			Typed[xs, Expressions...] |-> ("sequenceOfList"[{xs}] == xs),
			"equalityReflexivity"[Typed[Unevaluated[], Expressions...]],
			{Typed[x, Expressions], Typed[rest, Expressions...], Typed[hypothesis, "sequenceOfList"[{rest}] == rest]} |->
				"equalityCongruence"[Typed[tail, Expressions...] |-> Unevaluated[x, tail], hypothesis],
			parts
		]
	],

	(* Threading, for any number of lists and other arguments. *)
	TypeTheoryTheorem["equalLengthsThread",
		ForAll[{Typed[head, Expressions], Typed[items, {Expressions}]}, Implies["lengthsAgreeQ"["threadLength"[items], items] == "true",
			"threadLists"[head, items] == "some"["threadedCall"[head, items]]]],
		{Typed[head, Expressions], Typed[items, {Expressions}], Typed[agree, "lengthsAgreeQ"["threadLength"[items], items] == "true"]} |->
			"equalityCongruence"[Typed[b, Booleans] |-> If[b, "some"["threadedCall"[head, items]], Typed["none", OptionType[Expressions]]], agree]
	],
	TypeTheoryTheorem["unequalLengthsStay",
		ForAll[{Typed[head, Expressions], Typed[items, {Expressions}]}, Implies["lengthsAgreeQ"["threadLength"[items], items] == "false",
			"threadLists"[head, items] == Typed["none", OptionType[Expressions]]]],
		{Typed[head, Expressions], Typed[items, {Expressions}], Typed[differ, "lengthsAgreeQ"["threadLength"[items], items] == "false"]} |->
			"equalityCongruence"[Typed[b, Booleans] |-> If[b, "some"["threadedCall"[head, items]], Typed["none", OptionType[Expressions]]], differ]
	],
	TypeTheoryTheorem["threadedCallCount",
		ForAll[{Typed[head, Expressions], Typed[items, {Expressions}]}, Length[{ExpressionArguments["threadedCall"[head, items]]}] == "threadLength"[items]],
		{Typed[head, Expressions], Typed[items, {Expressions}]} |-> "equalityTransitivity"[
			"equalityCongruence"[Typed[calls, {Expressions}] |-> Length[calls], "listCallArguments"["tabulate"["threadLength"[items], "callAt"[head, items]]]],
			"tabulateLength"["threadLength"[items], "callAt"[head, items]]
		]
	],
	(* The call at a position below the common length takes the element there from every list. *)
	TypeTheoryTheorem["threadedCallElement",
		ForAll[{
			Typed[fallback, Expressions], Typed[head, Expressions], Typed[items, {Expressions}],
			Typed[more, NonNegativeIntegers], Typed[position, NonNegativeIntegers]
		}, Implies["threadLength"[items] == more + position + 1,
			"partAt"[fallback, {ExpressionArguments["threadedCall"[head, items]]}, position] ==
				Construct[head, Unevaluated @@ Map["elementAt"[position], items]]]],
		{
			Typed[fallback, Expressions], Typed[head, Expressions], Typed[items, {Expressions}],
			Typed[more, NonNegativeIntegers], Typed[position, NonNegativeIntegers], Typed[length, "threadLength"[items] == more + position + 1]
		} |-> "equalityTransitivity"[
			"equalityCongruence"[Typed[calls, {Expressions}] |-> "partAt"[fallback, calls, position],
				"listCallArguments"["tabulate"["threadLength"[items], "callAt"[head, items]]]],
			"equalityTransitivity"[
				"equalityCongruence"[Typed[n, NonNegativeIntegers] |-> "partAt"[fallback, "tabulate"[n, "callAt"[head, items]], position], length],
				"tabulateElement"[fallback, more, position, "callAt"[head, items]]
			]
		]
	],
	(* With one list and nothing else, threading is Map. *)
	TypeTheoryTheorem["oneListIsMapped",
		ForAll[{Typed[head, Expressions], Typed[parts, Expressions...]},
			"threadLists"[head, {Construct["listHead", parts]}] ==
				"some"[Construct["listHead", Unevaluated @@ Map[Typed[item, Expressions] |-> Construct[head, item], {parts}]]]],
		{Typed[head, Expressions], Typed[parts, Expressions...]} |-> "equalityTransitivity"[
			"equalityCongruence"[
				Typed[b, Booleans] |-> If["and"[b, "true"], "some"["threadedCall"[head, {Construct["listHead", parts]}]], Typed["none", OptionType[Expressions]]],
				"sameNumberReflexive"[Length[{parts}]]],
			"equalityCongruence"[
				Typed[calls, {Expressions}] |-> "some"[Construct["listHead", Unevaluated @@ calls]],
				"tabulateList"[Construct["listHead", parts], Typed[item, Expressions] |-> Construct[head, item], {parts}]]
		]
	],
	(* Plus and Times keep what they set aside, after the threaded list and in its order. *)
	TypeTheoryTheorem["keptFollowThreadedList",
		ForAll[{Typed[head, Expressions], Typed[kept, Expressions...], Typed[call, Expressions]},
			"setAside"[head, {kept}, "some"[call]] == "some"[Construct[head, call, kept]]],
		{Typed[head, Expressions], Typed[kept, Expressions...], Typed[call, Expressions]} |-> "equalityCongruence"[
			Typed[parts, Expressions...] |-> "some"[Construct[head, call, parts]],
			"listedSequence"[kept]
		]
	],
	TypeTheoryTheorem["holdAllCompleteStopsThreading",
		ForAll[{
			Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[additive, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]
		}, "threadStep"[resists, "true", "true", additive, head, items] == Typed["none", OptionType[Expressions]]],
		{Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[additive, Booleans], Typed[head, Expressions], Typed[items, {Expressions}]} |->
			"equalityReflexivity"[Typed["none", OptionType[Expressions]]]
	],
	TypeTheoryTheorem["withoutListableNoThreading",
		ForAll[{
			Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[complete, Booleans], Typed[additive, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}]
		}, "threadStep"[resists, "false", complete, additive, head, items] == Typed["none", OptionType[Expressions]]],
		{
			Typed[resists, TypeSpecifier[Expressions -> Booleans]], Typed[complete, Booleans], Typed[additive, Booleans],
			Typed[head, Expressions], Typed[items, {Expressions}]
		} |-> "equalityReflexivity"[Typed["none", OptionType[Expressions]]]
	]
}]
]
