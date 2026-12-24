(* ::Package:: *)

(* SameQ of an expression with itself. The evaluator compares argument lists before and after a pass, and the
   theorems about a pass that changes nothing need the answer of that comparison for every list. *)

Needs["WolframInstitute`TypeTheory`"]

TypeTheoryEnvironment[TypeTheoryEnvironment["Prelude"], {
	TypeTheoryTheorem["decisionOfTrue",
		ForAll[{TypedImplicit[p, TypeUniverse[0]], Annotation[Typed[d, Decidable[p]], "InstanceImplicit"]}, Implies[p, DecideProposition[p] == "true"]],
		Function[{TypedImplicit[p, TypeUniverse[0]], Annotation[Typed[d, Decidable[p]], "InstanceImplicit"], Typed[holds, p]}, InductiveRecursor[Decidable][
			Typed[t, Decidable[p]] |-> (Construct[DecideProposition, p, t] == "true"),
			Typed[fails, Not[p]] |-> "falseElimination"[fails[holds]],
			Typed[again, p] |-> "equalityReflexivity"["true"],
			d
		]]
	],
	TypeTheoryTheorem["andOfTrue",
		ForAll[{Typed[a, Booleans], Typed[b, Booleans]}, Implies[a == "true", Implies[b == "true", "and"[a, b] == "true"]]],
		{Typed[a, Booleans], Typed[b, Booleans], Typed[first, a == "true"], Typed[second, b == "true"]} |->
			"equalityTransitivity"["equalityCongruence"[Typed[c, Booleans] |-> "and"[c, b], first], second]
	],
	TypeTheoryTheorem["naturalListSameSelf",
		ForAll[Typed[list, {NonNegativeIntegers}], "naturalListSameQ"[list, list] == "true"],
		Typed[list, {NonNegativeIntegers}] |-> InductiveRecursor[List][
			Typed[l, {NonNegativeIntegers}] |-> ("naturalListSameQ"[l, l] == "true"),
			"equalityReflexivity"["true"],
			{Typed[x, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[hypothesis, "naturalListSameQ"[rest, rest] == "true"]} |->
				"andOfTrue"[DecideProposition[x == x], "naturalListSameQ"[rest, rest], "decisionOfTrue"["equalityReflexivity"[x]], hypothesis],
			list
		]
	],
	TypeTheoryTheorem["stringSameSelf",
		ForAll[Typed[s, Strings], "stringSameQ"[s, s] == "true"],
		Typed[s, Strings] |-> InductiveRecursor[Strings][
			Typed[t, Strings] |-> ("stringSameQ"[t, t] == "true"),
			Typed[codes, {NonNegativeIntegers}] |-> "naturalListSameSelf"[codes],
			s
		]
	],
	TypeTheoryTheorem["atomSameSelf",
		ForAll[Typed[a, Atoms], "atomSameQ"[a, a] == "true"],
		Typed[a, Atoms] |-> InductiveRecursor[Atoms][
			Typed[b, Atoms] |-> ("atomSameQ"[b, b] == "true"),
			Typed[s, Strings] |-> "stringSameSelf"[s],
			Typed[n, NonNegativeIntegers] |-> "decisionOfTrue"["equalityReflexivity"[n]],
			Typed[n, NonNegativeIntegers] |-> "decisionOfTrue"["equalityReflexivity"[n]],
			Typed[s, Strings] |-> "stringSameSelf"[s],
			{Typed[h, Strings], Typed[s, Strings]} |-> "andOfTrue"["stringSameQ"[h, h], "stringSameQ"[s, s], "stringSameSelf"[h], "stringSameSelf"[s]],
			a
		]
	],
	(* The second motive compares two sequences of arguments through the calls of one head, whose own comparison is true. *)
	TypeTheoryTheorem["sameExpressionSelf",
		ForAll[Typed[item, Expressions], SameQ[item, item] == "true"],
		Typed[item, Expressions] |-> InductiveRecursor[Expressions][
			Typed[x, Expressions] |-> (SameQ[x, x] == "true"),
			Typed[xs, Expressions...] |-> (SameQ[Construct["atom"["naturalAtom"[0]], xs], Construct["atom"["naturalAtom"[0]], xs]] == "true"),
			Typed[a, Atoms] |-> "atomSameSelf"[a],
			{
				Typed[h, Expressions], Typed[parts, Expressions...], Typed[head, SameQ[h, h] == "true"],
				Typed[arguments, SameQ[Construct["atom"["naturalAtom"[0]], parts], Construct["atom"["naturalAtom"[0]], parts]] == "true"]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[Typed[b, Booleans] |-> "and"[b, SameQ[Construct["atom"["naturalAtom"[0]], parts], Construct["atom"["naturalAtom"[0]], parts]]], head],
				arguments
			],
			"equalityReflexivity"["true"],
			{
				Typed[x, Expressions], Typed[rest, Expressions...], Typed[first, SameQ[x, x] == "true"],
				Typed[others, SameQ[Construct["atom"["naturalAtom"[0]], rest], Construct["atom"["naturalAtom"[0]], rest]] == "true"]
			} |-> "equalityTransitivity"[
				"equalityCongruence"[Typed[b, Booleans] |-> "and"[b, SameQ[Construct["atom"["naturalAtom"[0]], rest], Construct["atom"["naturalAtom"[0]], rest]]], first],
				others
			],
			item
		]
	],
	(* Two argument lists as the evaluator compares them, by the calls of List with these arguments. *)
	TypeTheoryDefinition["differQ", {Typed[a, {Expressions}], Typed[b, {Expressions}]} |->
		"not"[SameQ[Construct["atom"["symbolAtom"["System`List"]], Unevaluated @@ a], Construct["atom"["symbolAtom"["System`List"]], Unevaluated @@ b]]]
	],
	TypeTheoryTheorem["listDoesNotDifferFromItself",
		ForAll[Typed[items, {Expressions}], "differQ"[items, items] == "false"],
		Typed[items, {Expressions}] |-> "equalityCongruence"["not", "sameExpressionSelf"[Construct["atom"["symbolAtom"["System`List"]], Unevaluated @@ items]]]
	]
}]
