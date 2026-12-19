(* ::Package:: *)

(* Tests for Elaboration/Elaboration.wl: implicit arguments, universe levels, binder types taken from
   the expected type, explicit application with Construct, string names, and the errors elaboration
   reports. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]


VerificationTest[
	TypeTheoryType[TypeTheoryTerm["equalityReflexivity"["trueIntroduction"], prelude]],
	TypeTheoryTerm["trueIntroduction" == "trueIntroduction", prelude],
	TestID -> "An-implicit-type-argument-is-inferred"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm["equalityReflexivity"[NonNegativeIntegers], prelude]],
	TypeTheoryTerm[NonNegativeIntegers == NonNegativeIntegers, prelude],
	TestID -> "A-universe-level-is-inferred"
]

VerificationTest[
	{TypeTheoryType[TypeTheoryTerm[Subscript["equalityReflexivity", 1][3], prelude]], First @ TypeTheoryType[TypeTheoryTerm[Subscript["equalityReflexivity", 0][3], prelude]]},
	{TypeTheoryTerm[3 == 3, prelude], "TypeMismatch"},
	TestID -> "Explicit-universe-levels-with-Subscript"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[Construct["equalityReflexivity", NonNegativeIntegers, 3], prelude]],
	TypeTheoryTerm[3 == 3, prelude],
	TestID -> "Construct-gives-every-argument-explicitly"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[Typed[Function[{x}, x + 1], NonNegativeIntegers -> NonNegativeIntegers], prelude]],
	TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers, prelude],
	TestID -> "A-binder-takes-its-type-from-the-expected-type"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[NonNegativeIntegers -> TypeUniverse[0], prelude]],
	TypeTheoryTerm[TypeUniverse[1], prelude],
	TestID -> "A-rule-is-a-function-type"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[1 + 2 + 3 + 4, prelude]],
	TypeTheoryTerm[NonNegativeIntegers, prelude],
	TestID -> "A-sum-of-several-terms-is-read-left-to-right"
]

VerificationTest[
	{
		TypeTheoryType[TypeTheoryTerm[Exists[{Typed[n, NonNegativeIntegers]}, n + n == 4], prelude]],
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["existsIntroduction"[2, "equalityReflexivity"[4]], prelude], TypeTheoryTerm[Exists[{Typed[n, NonNegativeIntegers]}, n + n == 4]]], _Success]
	},
	{TypeTheoryTerm[TypeUniverse[0], prelude], True},
	TestID -> "A-witness-proves-an-existential-statement"
]

VerificationTest[
	With[{booleans = TypeTheoryEnvironment[{TypeTheoryInductiveType["Bool", TypeUniverse[1], {"Bool.false" -> "Bool", "Bool.true" -> "Bool"}]}]},
		TypeTheoryType[TypeTheoryTerm[Function[{Typed["b", "Bool"]}, "b"], booleans]] === TypeTheoryTerm["Bool" -> "Bool", booleans]
	],
	True,
	TestID -> "Strings-name-constants-and-variables"
]

VerificationTest[
	First /@ {
		TypeTheoryType[TypeTheoryTerm[Unknown, prelude]],
		TypeTheoryType[TypeTheoryTerm[Function[{x}, x], prelude]],
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, NonNegativeIntegers]}, "equalityReflexivity"], prelude]],
		TypeTheoryType[TypeTheoryTerm["zero"[1], prelude]]
	},
	{"ElaborationFailed", "ElaborationFailed", "UnsolvedImplicitArgument", "ElaborationFailed"},
	TestID -> "Elaboration-errors-are-Failures"
]

(* A proof where data belongs: the list's element type would be True, a proposition, not a type of TypeUniverse[u].
   The solution that fails is undone, so the expected type is the hole, and the two sorts are named, where the
   message used to read "TrueIntroduction has type True, but the expected type is True". Types of one sort keep the
   plain message. *)
VerificationTest[
	{
		With[{failure = TypeTheoryType[TypeTheoryTerm[Prepend["trueIntroduction"][{}], prelude]]},
			{
				StringContainsQ[failure["Message"], "whose sort is"],
				Length[failure["MessageParameters"]],
				ToString[failure["MessageParameters"][[3]]] =!= "True"
			}
		],
		Length[Last[TypeTheoryType[TypeTheoryTerm[Typed["trueIntroduction", False], prelude]]]["MessageParameters"]]
	},
	{{True, 5, True}, 3},
	TestID -> "A-proof-where-data-belongs-is-told-apart-by-its-sort"
]

VerificationTest[
	MatchQ[TypeTheoryCheck[
		TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[k, NonNegativeIntegers]}, Or[True, k == k]],
				"orIntroductionLeft"["trueIntroduction"],
				Function[{Typed[k, NonNegativeIntegers], Typed[ih, Or[True, k == k]]}, "orIntroductionLeft"["trueIntroduction"]],
				n
			]
		], prelude],
		TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Or[True, n == n]]]
	], _Success],
	True,
	TestID -> "An-implicit-argument-solved-by-the-expected-type-stays-inside-its-binder"
]

VerificationTest[
	MatchQ[TypeTheoryCheck[
		TypeTheoryTerm[
			Function[
				{
					Typed[f, ForAll[{Typed[h, Exists[Function[{Typed[x, TypeUniverse[0]]}, x]]]}, NonNegativeIntegers]],
					Typed[e1, Exists[Function[{Typed[x, TypeUniverse[0]]}, x]]],
					Typed[e2, Exists[Function[{Typed[x, TypeUniverse[0]]}, x]]]
				},
				Typed["equalityReflexivity"[f[e1]], f[e1] == f[e2]]
			],
			prelude
		],
		TypeTheoryTerm[ForAll[
			{
				Typed[f, ForAll[{Typed[h, Exists[Function[{Typed[x, TypeUniverse[0]]}, x]]]}, NonNegativeIntegers]],
				Typed[e1, Exists[Function[{Typed[x, TypeUniverse[0]]}, x]]],
				Typed[e2, Exists[Function[{Typed[x, TypeUniverse[0]]}, x]]]
			},
			f[e1] == f[e2]
		]]
	], _Success],
	True,
	TestID -> "A-binder-type-enters-the-context-with-the-implicit-arguments-solved-in-it"
]

VerificationTest[
	MatchQ[TypeTheoryCheck[
		TypeTheoryTerm[
			Function[{TypedImplicit[A, TypeUniverse[u]], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]], Typed[h, Exists[P]]},
				InductiveRecursor[Exists][
					Function[{Typed[t, Exists[P]]}, And[True, Exists[P]]],
					Function[{Typed[w, A], Typed[k, P[w]]}, "andIntroduction"["trueIntroduction", "existsIntroduction"[w, k]]],
					h
				][[2]]
			],
			prelude
		],
		TypeTheoryTerm[ForAll[{TypedImplicit[A, TypeUniverse[u]], Typed[P, TypeSpecifier[{A} -> TypeUniverse[0]]], Typed[h, Exists[P]]}, Exists[P]]]
	], _Success],
	True,
	TestID -> "A-projection-from-a-term-with-solved-implicit-arguments"
]


(* === overloaded names === *)

VerificationTest[
	{
		TypeTheoryType[TypeTheoryTerm[Typed[True, Booleans]]],
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["trueIntroduction"], TypeTheoryTerm[True]], _Success],
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[b, Booleans]}, b && True]]],
		TypeTheoryType[TypeTheoryTerm[Not[1 == 2]]]
	},
	{TypeTheoryTerm[Booleans, prelude], True, TypeTheoryTerm[Booleans -> Booleans, prelude], TypeTheoryTerm[TypeUniverse[0], prelude]},
	TestID -> "True-and-the-connectives-take-the-meaning-their-type-or-arguments-give"
]

VerificationTest[
	{
		TypeTheoryType[TypeTheoryTerm[Typed[True, Booleans] == False]],
		TypeTheoryType[TypeTheoryTerm[Typed[Identity[Not[False]], Booleans]]],
		TypeTheoryType[TypeTheoryTerm[With[{t = True}, Typed[t, Booleans]]]],
		MatchQ[TypeTheoryCheck[
			TypeTheoryTerm[Function[{Typed[x, TypeUniverse[0]]}, "equalityReflexivity"[True]]],
			TypeTheoryTerm[ForAll[{Typed[x, TypeUniverse[0]]}, Typed[True, TypeUniverse[0]] == True]]
		], _Success]
	},
	{TypeTheoryTerm[TypeUniverse[0], prelude], TypeTheoryTerm[Booleans, prelude], TypeTheoryTerm[Booleans, prelude], True},
	TestID -> "A-name-waits-until-a-later-type-decides-it"
]

VerificationTest[
	First /@ {TypeTheoryType[TypeTheoryTerm[True]], TypeTheoryType[TypeTheoryTerm[True == False]], TypeTheoryType[TypeTheoryTerm[Identity[Not[False]]]], TypeTheoryType[TypeTheoryTerm[And]]},
	{"Ambiguous", "Ambiguous", "Ambiguous", "Ambiguous"},
	TestID -> "A-name-both-meanings-fit-is-ambiguous"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[
		Function[{Typed[B, TypeUniverse[v + 1]]}, Wrapped[B]],
		TypeTheoryEnvironment[TypeTheoryEnvironment[], {
			TypeTheoryInductiveType[Wrapped, ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[x, A]}, TypeUniverse[u + 1]], {
				WrappedIntroduction -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[x, A]}, Wrapped[x]]
			}]
		}]
	]][[1]],
	TypeUniverse[v + 1] -> TypeUniverse[v + 2],
	TestID -> "A-universe-level-unifies-with-a-larger-successor"
]

VerificationTest[
	{
		Naturals,
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, Naturals]}, n + 1]]] === TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, n + 1]]],
		TypeTheoryType[TypeTheoryTerm[InductiveRecursor[Naturals]]] === TypeTheoryType[TypeTheoryTerm[InductiveRecursor[NonNegativeIntegers]]]
	},
	{NonNegativeIntegers, True, True},
	TestID -> "Naturals-stands-for-NonNegativeIntegers"
]

VerificationTest[
	{
		Block[{Counting = NonNegativeIntegers}, TypeTheoryType[TypeTheoryTerm[Function[{Typed[k, Counting]}, k]]]] === TypeTheoryType[TypeTheoryTerm[Function[{Typed[k, NonNegativeIntegers]}, k]]],
		Block[{x = 5}, First[TypeTheoryType[TypeTheoryTerm[x + 1]]]],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[Naturals, TypeUniverse[1]], Typed[x, Naturals]}, x]]],
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[A, TypeUniverse[1]], Typed[x, A]}, x]]]
		]
	},
	{True, "ElaborationFailed", True},
	TestID -> "A-symbol-whose-value-is-a-constant-stands-for-it-unless-bound"
]

VerificationTest[
	With[
		{
			environment = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
				TypeTheoryAxiom[Symmetric, ForAll[{TypedImplicit[A, TypeUniverse[1]], TypedImplicit[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]], Typed[h, ForAll[{Typed[a, A], Typed[b, A]}, Implies[r[a, b], r[b, a]]]]}, TypeUniverse[0]]],
				TypeTheoryDefinition[SymmetricOf, Function[{Typed[A, TypeUniverse[1]], Typed[r, TypeSpecifier[{A, A} -> TypeUniverse[0]]], Typed[h, ForAll[{Typed[a, A], Typed[b, A]}, Implies[r[a, b], r[b, a]]]]}, Symmetric[h]]]
			}]
		},
		FreeQ[Last[Normal[environment]], HoldPattern[Construct[Symmetric, A, r, h]]]
	],
	False,
	TestID -> "A-pattern-solution-is-eta-reduced"
]

VerificationTest[
	FreeQ[TypeTheoryType[TypeTheoryTerm["functionExtensionality"[Function[{Typed[b, Booleans]}, "equalityReflexivity"["not"[b]]]]]], Function],
	True,
	TestID -> "A-constant-applied-to-the-pattern-variables-solves-as-the-constant"
]

VerificationTest[
	{
		SubsetQ[Select[Keys[prelude], StringQ], {"{}", "and", "booleanEqualityDecidable", "equal", "equalFalse", "equalTrue", "false", "falseDecidable", "falseNotTrue", "lessEqual", "lessEqualFalse", "lessEqualTrue", "not", "or", "Prepend", "true", "trueDecidable", "trueNotFalse", "zero", "successor", "pair", "none", "some", "equalityReflexivity", "joinAssociativity"}],
		Join @@ (Names["WolframInstitute`TypeTheory`" <> #] & /@ {"Boolean*", "EqualityReflexivity", "Pair", "NaturalNumberZero", "JoinAssociativity", "OptionSome", "Lists", "ListPrepend"}),
		WeakHeadNormalForm[TypeTheoryTerm["not"["true"]]] === WeakHeadNormalForm[TypeTheoryTerm[Typed[False, Booleans]]],
		Last[TypeTheoryType[TypeTheoryTerm[True]]["MessageParameters"]],
		Last[TypeTheoryType[TypeTheoryTerm[Not]]["MessageParameters"]]
	},
	{
		True,
		{},
		True,
		"true",
		"not"
	},
	TestID -> "The-constructors-and-the-theorems-of-the-prelude-are-named-by-strings"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[
		Function[{Typed[x, NonNegativeIntegers]}, "none"] == Function[{Typed[y, NonNegativeIntegers]}, Typed["none", OptionType[Decidable[y == y]]]],
		prelude
	]],
	TypeTheoryTerm[TypeUniverse[0], prelude],
	TestID -> "A-metavariable-left-in-a-function-is-lifted-out-of-its-binders"
]

VerificationTest[
	{
		First @ TypeTheoryType[TypeTheoryTerm[Map[Function[{Typed[n, NonNegativeIntegers]}, "equalityReflexivity"[n]], {}], prelude]],
		TypeTheoryType[TypeTheoryTerm[Typed[Map[Function[{Typed[n, NonNegativeIntegers]}, "none"], {}], {OptionType[NonNegativeIntegers]}], prelude]]
	},
	{"TypeMismatch", TypeTheoryTerm[{OptionType[NonNegativeIntegers]}, prelude]},
	TestID -> "A-solution-names-only-variables-in-the-scope-of-its-metavariable"
]

VerificationTest[
	{
		TypeTheoryType[TypeTheoryTerm[Exists[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, x + y == 5], prelude]],
		MatchQ[
			TypeTheoryCheck[
				TypeTheoryTerm["existsIntroduction"[2, "existsIntroduction"[3, "equalityReflexivity"[5]]], prelude],
				TypeTheoryTerm[Exists[{Typed[x, NonNegativeIntegers]}, Exists[{Typed[y, NonNegativeIntegers]}, x + y == 5]], prelude]
			],
			_Success
		]
	},
	{TypeTheoryTerm[TypeUniverse[0], prelude], True},
	TestID -> "Exists-with-several-binders-is-one-Exists-in-another"
]

(* a metavariable's solution that names a variable out of its scope only inside a redex is beta reduced: the codomain
   ((t) ↦ N)[o] of a function of o is N, so the function passes where A → ?b is expected, and a getter built with the
   recursor proves the injectivity of "some" *)
VerificationTest[
	{
		DefinitionallyEqualQ[TypeTheoryType[TypeTheoryTerm["equalityCongruence"[Function[{Typed[o, OptionType[NonNegativeIntegers]]}, Typed[0, Function[{Typed[t, OptionType[NonNegativeIntegers]]}, NonNegativeIntegers][o]]], "equalityReflexivity"["some"[3]]]]], TypeTheoryTerm[0 == 0]],
		TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, Implies["some"[m] == "some"[n], m == n]], {
			TypeTheoryTactic["Introduce", m, n, e],
			TypeTheoryTactic["Exact", "equalityCongruence"[Function[{Typed[o, OptionType[NonNegativeIntegers]]}, InductiveRecursor[OptionType][Function[{Typed[t, OptionType[NonNegativeIntegers]]}, NonNegativeIntegers], 0, Function[{Typed[k, NonNegativeIntegers]}, k], o]], e]]
		}]["Goals"]
	},
	{True, {}},
	TestID -> "A-solution-out-of-scope-only-inside-a-redex-is-beta-reduced"
]

(* a variable written without a type takes the type its body gives it, found by unification *)
VerificationTest[
	{
		First[WeakHeadNormalForm[TypeTheoryTerm[ForAll[{n}, n + 0 == n]]]],
		First[WeakHeadNormalForm[TypeTheoryTerm[ForAll[n, n + 0 == n]]]],
		First[TypeTheoryType[TypeTheoryTerm[Function[{x}, x + 1]]]],
		MatchQ[TypeTheoryEnvironment[{TypeTheoryTheorem[AddZeroUntyped, ForAll[{n}, n + 0 == n], Function[{n}, "equalityReflexivity"[n]]]}], _TypeTheoryEnvironment],
		TypeTheoryType[TypeTheoryTerm[ForAll[{x}, x == x]]]["Tag"]
	},
	{
		ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n],
		ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n],
		NonNegativeIntegers -> NonNegativeIntegers,
		True,
		"ElaborationFailed"
	},
	TestID -> "A-binder-without-a-type-takes-the-type-its-body-gives-it"
]

(* ForAll[x, condition, body] and Exists[x, condition, body] read as in the Wolfram Language *)
VerificationTest[
	{
		First[WeakHeadNormalForm[TypeTheoryTerm[ForAll[{Typed[n, Naturals]}, 1 <= n, 0 < n]]]],
		First[WeakHeadNormalForm[TypeTheoryTerm[Exists[{Typed[n, Naturals]}, 1 <= n, n == 2]]]],
		First[WeakHeadNormalForm[TypeTheoryTerm[ForAll[n, 1 <= n, 0 < n]]]]
	},
	{
		ForAll[{Typed[n, NonNegativeIntegers]}, Implies[1 <= n, 0 < n]],
		Exists[{Typed[n, NonNegativeIntegers]}, 1 <= n && n == 2],
		ForAll[{Typed[n, NonNegativeIntegers]}, Implies[1 <= n, 0 < n]]
	},
	TestID -> "ForAll-and-Exists-with-a-condition-read-as-in-the-Wolfram-Language"
]

(* Element[x, A] in the condition of a quantifier, or Element[x | y, A] or Element[{x, y}, A], is the type of its
   variables, as the Wolfram Language writes a domain; the rest of the condition stays one. A variable typed twice keeps
   the second Element, which is no term, and where the environment declares Element, as "ZFC" declares the membership of
   sets, the condition is membership *)
VerificationTest[
	{
		Replace[WeakHeadNormalForm[TypeTheoryTerm[ForAll[n, Element[n, Naturals], 0 < n + 1]]], TypeTheoryTerm[term_, ___] :> HoldComplete[term]],
		Replace[WeakHeadNormalForm[TypeTheoryTerm[ForAll[{a, b}, Element[a | b, Naturals] && a < b, a + 1 <= b]]], TypeTheoryTerm[term_, ___] :> HoldComplete[term]],
		Replace[WeakHeadNormalForm[TypeTheoryTerm[Exists[n, Element[{n}, Naturals], n == 2]]], TypeTheoryTerm[term_, ___] :> HoldComplete[term]],
		DefinitionallyEqualQ[TypeTheoryTerm[ForAll[n, Element[n, Integers], n < 2 n], "Integers"], TypeTheoryTerm[ForAll[Typed[n, Integers], n < 2 n], "Integers"]],
		Information[TypeTheoryTerm[ForAll[{x, n}, Element[x, Integers] && Element[n, Naturals], x + n == n + x], "Integers"], "Constants"],
		First[TypeTheoryType[TypeTheoryTerm[ForAll[n, Element[n, Integers] && Element[n, Rationals], n == n], "Rationals"]]],
		Information[TypeTheoryTerm[ForAll[{Typed[a, "Set"]}, ForAll[x, Element[x, a], Element[x, a]]], "ZFC"], "Constants"]
	},
	{
		HoldComplete[ForAll[{Typed[n, NonNegativeIntegers]}, 0 < n + 1]],
		HoldComplete[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a < b, a + 1 <= b]]],
		HoldComplete[Exists[{Typed[n, NonNegativeIntegers]}, n == 2]],
		True,
		{Integers, NonNegativeIntegers, Equal, "integerAddition", "integerOfNatural"},
		"ElaborationFailed",
		{"Set", Element}
	},
	TestID -> "Element-in-the-condition-of-a-quantifier-is-the-type-of-its-variables"
]

(* a list written as a term is the list of its elements, as a list ending in {} shows *)
VerificationTest[
	{
		First[TypeTheoryType[TypeTheoryTerm[{1, 2}]]],
		First[WeakHeadNormalForm[TypeTheoryTerm[Length[{1, 2, 3}]]]],
		DefinitionallyEqualQ[TypeTheoryTerm[Reverse[{1, 2}]], TypeTheoryTerm[{2, 1}]],
		DefinitionallyEqualQ[TypeTheoryTerm[{1, 2}], TypeTheoryTerm[Prepend[1][Prepend[2][{}]]]],
		First[TypeTheoryType[TypeTheoryTerm[Typed[{}, {Naturals}]]]],
		TypeTheoryType[TypeTheoryTerm[{1}, TypeTheoryEnvironment[]]]["Tag"]
	},
	{{NonNegativeIntegers}, 3, True, True, {NonNegativeIntegers}, "ElaborationFailed"},
	TestID -> "A-list-written-as-a-term-is-the-list-of-its-elements"
]

(* A variable written without a type whose sort nothing decides: a theorem's statement is a proposition where it can be,
   so p is a proposition; a level left over becomes a universe parameter u_1 of the declaration; a
   term on its own, which has no parameters, takes Type; a variable whose type nothing decides is still asked for. A
   declaration reads back without the option "UniverseParameters" where Automatic gives the same list. *)
VerificationTest[
	With[
		{
			environment = TypeTheoryEnvironment[prelude, {
				TypeTheoryTheorem[ClassicalSelfImplication, ForAll[{p}, Implies[p, p]], Function[{p, h}, h]],
				TypeTheoryAxiom[PolymorphicIdentity, ForAll[{a}, a -> a]],
				TypeTheoryTheorem[PolymorphicSelfEquality, ForAll[{A, Typed[x, A]}, x == x], Function[{A, Typed[x, A]}, "equalityReflexivity"[x]]]
			}]
		},
		{
			environment[ClassicalSelfImplication],
			environment[PolymorphicIdentity],
			Length[environment[PolymorphicSelfEquality]],
			TypeTheoryProof[ForAll[{p}, Implies[p, p]], prelude, {TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Assumption"]}]["Goals"],
			First[TypeTheoryType[TypeTheoryTerm[Function[{a}, Function[Typed[x, a], x]], prelude]]],
			First[TypeTheoryType[TypeTheoryTerm[ForAll[{a}, a == a], prelude]]]
		}
	],
	{
		TypeTheoryTheorem[ClassicalSelfImplication, ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], Function[{Typed[p, TypeUniverse[0]], Typed[h, p]}, h]],
		TypeTheoryAxiom[PolymorphicIdentity, ForAll[{Typed[a, TypeUniverse["u_1"]]}, a -> a]],
		3,
		{},
		ForAll[{Typed[a, TypeUniverse[1]]}, a -> a],
		"ElaborationFailed"
	},
	TestID -> "A-level-nothing-decides-is-Prop-a-universe-parameter-or-Type"
]

(* a binder of a type Sequence[...] takes the arguments that are left as one Sequence, as the Wolfram Language applies a
   function to its arguments, and its type gives how many; one argument that is a sequence already is the sequence
   itself, a Sequence among the elements is spliced, and a curried function takes one argument at a time. The type
   Sequence[A, B] is the family at the list of its types, Sequence[As], As a list of types, at As, and Sequence[{A}]
   the sequences of one list of A *)
VerificationTest[
	With[
		{
			pairs = TypeTheoryEnvironment[TypeTheoryEnvironment["Prelude"], {
				TypeTheoryAxiom[sum, Sequence[NonNegativeIntegers, NonNegativeIntegers] -> NonNegativeIntegers],
				TypeTheoryAxiom[curried, Sequence[NonNegativeIntegers] -> Sequence[NonNegativeIntegers] -> NonNegativeIntegers]
			}]
		},
		{
			Replace[TypeTheoryType[TypeTheoryTerm[Sequence[1, Typed[2, Expressions]], pairs]], TypeTheoryTerm[type_, ___] :> HoldComplete[type]],
			DefinitionallyEqualQ[TypeTheoryTerm[sum[1, 2], pairs], TypeTheoryTerm[sum[Sequence[1, 2]], pairs]],
			DefinitionallyEqualQ[TypeTheoryTerm[Function[{Typed[s, Sequence[NonNegativeIntegers, NonNegativeIntegers]]}, sum[s]][Sequence[1, 2]], pairs], TypeTheoryTerm[sum[1, 2], pairs]],
			DefinitionallyEqualQ[TypeTheoryTerm[Sequence[1, Sequence[2, 3]], pairs], TypeTheoryTerm["sequencePrepend"[1, "sequencePrepend"[2, "sequencePrepend"[3, "emptySequence"]]], pairs]],
			First[TypeTheoryType[TypeTheoryTerm[sum[1], pairs]]],
			First[TypeTheoryType[TypeTheoryTerm[curried[1][2], pairs]]],
			First[TypeTheoryType[TypeTheoryTerm[curried[1, 2], pairs]]],
			DefinitionallyEqualQ[TypeTheoryTerm[Join[{1}, {2}], pairs], TypeTheoryTerm[{1, 2}, pairs]],
			DefinitionallyEqualQ[TypeTheoryTerm[Sequence[NonNegativeIntegers, Expressions], pairs], TypeTheoryTerm[Sequence[Prepend[NonNegativeIntegers][Prepend[Expressions][{}]]], pairs]],
			DefinitionallyEqualQ[TypeTheoryTerm[Sequence[NonNegativeIntegers], pairs], TypeTheoryTerm[Sequence[{NonNegativeIntegers}], pairs]],
			First[TypeTheoryType[TypeTheoryTerm[Function[{Typed[As, {TypeUniverse[1]}]}, Sequence[As]], pairs]]]
		}
	],
	{
		HoldComplete[Sequence[NonNegativeIntegers, Expressions]], True, True, True, "TypeMismatch", NonNegativeIntegers, "TypeMismatch", True, True, False,
		{TypeUniverse[1]} -> TypeUniverse[2]
	},
	TestID -> "A-Sequence-binder-takes-the-arguments-that-are-left-as-one-Sequence"
]

(* a term held in a symbol and read in another environment keeps the meaning of its own environment's constants: one the
   other environment does not declare is refused, as a string-named constant would otherwise be read as a string, and the
   term reads as itself in its own environment or one that extends it *)
VerificationTest[
	With[{cited = TypeTheoryEnvironment[{TypeTheoryAxiom["_example", 2 + 2 == 4], TypeTheoryAxiom[Foreign, NonNegativeIntegers]}]},
		Block[{proof = TypeTheoryTerm["_example", cited], number = TypeTheoryTerm[Foreign + 1, cited]},
			{
				First[TypeTheoryType[Typed[proof, 2 + 2 == 4]]],
				First[TypeTheoryType[number + 1]],
				First[TypeTheoryType[proof, TypeTheoryEnvironment["Prelude"]]],
				DefinitionallyEqualQ[TypeTheoryType[Typed[proof, 2 + 2 == 4], cited], TypeTheoryTerm[2 + 2 == 4, cited]],
				DefinitionallyEqualQ[TypeTheoryType[number + 1, TypeTheoryEnvironment[cited, {TypeTheoryAxiom[Other, NonNegativeIntegers]}]], TypeTheoryTerm[NonNegativeIntegers]]
			}
		]
	],
	{"ElaborationFailed", "ElaborationFailed", "ElaborationFailed", True, True},
	TestID -> "A-term-read-in-another-environment-keeps-its-constants"
]

(* body & is a pure function of its slots, with as many arguments as the type expected takes and at least as many as its
   highest slot; a binder whose type comes from the type expected has it with its redexes reduced, as a recursor's case
   of the motive applied *)
VerificationTest[
	With[
		{
			counted = TypeTheoryEnvironment[{
				TypeTheoryInductiveType[BinaryTree, TypeUniverse[1], {BinaryLeaf -> BinaryTree, BinaryNode -> ForAll[{Typed[left, BinaryTree], Typed[right, BinaryTree]}, BinaryTree]}],
				TypeTheoryDefinition[NodeCount, tree |-> InductiveRecursor[BinaryTree][Naturals &, 1, #3 + #4 + 1 &, tree]]
			}]
		},
		{
			DefinitionallyEqualQ[TypeTheoryTerm[NodeCount[BinaryNode[BinaryLeaf, BinaryNode[BinaryLeaf, BinaryLeaf]]], counted], TypeTheoryTerm[5, counted]],
			DefinitionallyEqualQ[TypeTheoryType[Typed[n, NonNegativeIntegers] |-> (# + n &)[1]], TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers]],
			DefinitionallyEqualQ[TypeTheoryType[Typed[#1 + (#1 &)[2] &, NonNegativeIntegers -> NonNegativeIntegers]], TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers]],
			FreeQ[counted[NodeCount], HoldPattern[Function[{_}, NonNegativeIntegers][_]]]
		}
	],
	{True, True, True, True},
	TestID -> "A-pure-function-of-slots-and-binder-types-without-redexes"
]

(* a variable used as a proposition before it is used as a type is one; an implicit
   binder may go without a type; a function whose type is unknown asks for it; a recursor's major premise, a variable,
   is read first; and a function of slots reads back as one *)
VerificationTest[
	With[
		{
			trees = TypeTheoryEnvironment[{
				TypeTheoryInductiveType[BinaryTree, TypeUniverse[1], {BinaryLeaf -> BinaryTree, BinaryNode -> ForAll[{Typed[left, BinaryTree], Typed[right, BinaryTree]}, BinaryTree]}],
				TypeTheoryDefinition[NodeCount, tree |-> InductiveRecursor[BinaryTree][Naturals &, 1, #3 + #4 + 1 &, tree]]
			}]
		},
		{
			DefinitionallyEqualQ[TypeTheoryType[ForAll[{a, b}, Implies[a, Implies[b, And[a, b]]]]], TypeTheoryTerm[TypeUniverse[0]]],
			DefinitionallyEqualQ[TypeTheoryType[ForAll[{a, b}, Implies[b, Or[a, b]]]], TypeTheoryTerm[TypeUniverse[0]]],
			MatchQ[TypeTheoryType[Function[{TypedImplicit[A], Typed[x, A]}, x]], _TypeTheoryTerm],
			StringContainsQ[TypeTheoryEnvironment[{TypeTheoryDefinition[Composite, {g, f, x} |-> g[f[x]]]}]["Message"], "is needed"],
			DefinitionallyEqualQ[TypeTheoryType[Typed[y, OptionType[NonNegativeIntegers]] |-> InductiveRecursor[OptionType][TypeUniverse[0] &, True, False &, y]], TypeTheoryTerm[OptionType[NonNegativeIntegers] -> TypeUniverse[0]]],
			MatchQ[trees[NodeCount], HoldPattern[TypeTheoryDefinition[NodeCount, Typed[Function[_, InductiveRecursor[BinaryTree][Function[NonNegativeIntegers], 1, Function[_], tree]], _]]]]
		}
	],
	{True, True, True, True, True, True},
	TestID -> "Premises-first-implicit-binders-and-recursors-read-their-major-premise-first"
]


(* Named parts. A field of a structure is read by the name of its binder in the constructor, s["element"] or
   s[["element"]], as well as by its index, and shown by that name, as the part s[["element"]]. The core term of a held term, and the term it reads
   back as, are compared here: the name is how the term is written, never part of it. *)
SetAttributes[namedPartCore, HoldFirst]
namedPartCore[term_, environment_] := WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
	First[WolframInstitute`TypeTheory`PackageScope`elaborateClosedTerm[environment, HoldComplete[term], None, {}]]
]
namedPartShown[core_, environment_] := WolframInstitute`TypeTheory`PackageScope`coreToTypeTheoryTerm[environment, <||>, core]
(* a core term with its binders' names left out, which are no part of what the term is: a variable may show under another
   name, as k1 beside a k in scope, and reads back under that one *)
namedPartNameless[core_] := Replace[
	core,
	(head : WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction | WolframInstitute`TypeTheory`PackageScope`dependentFunctionType)[_, rest__] :> head[None, rest],
	{0, Infinity}
]
(* the core term that the shown form of a core term reads back as *)
namedPartReadBack[core_, environment_] := Replace[
	namedPartShown[core, environment],
	TypeTheoryTerm[shown_, _] :> WolframInstitute`TypeTheory`PackageScope`catchKernelFailure[
		First[WolframInstitute`TypeTheory`PackageScope`elaborateClosedTerm[environment, HoldComplete[shown], None, {}]]
	]
]

VerificationTest[
	{
		namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s["element"]], prelude] ===
			namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[[1]]], prelude],
		namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s["proof"]], prelude] ===
			namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[[2]]], prelude],
		namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[["proof"]]], prelude] ===
			namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[[2]]], prelude],
		namedPartCore[Function[{Typed[p, CartesianProductType[Naturals, Naturals]]}, p["first"] + p["second"]], prelude] ===
			namedPartCore[Function[{Typed[p, CartesianProductType[Naturals, Naturals]]}, p[[1]] + p[[2]]], prelude],
		namedPartCore[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[h, a && b]}, "andIntroduction"[h["right"], h["left"]]], prelude] ===
			namedPartCore[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[h, a && b]}, "andIntroduction"[h[[2]], h[[1]]]], prelude],
		(* a part of a part, and a part that is a function, applied *)
		NormalForm[TypeTheoryTerm["pair"[3, "pair"[4, 5]]["second"]["first"], prelude]],
		NormalForm[TypeTheoryTerm["pair"[Function[{Typed[k, Naturals]}, k + 1], 5]["first"][6], prelude]],
		(* the type of the proof of a subtype mentions its element by name *)
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s["proof"]], prelude]]
	},
	{
		True, True, True, True, True,
		TypeTheoryTerm[4, prelude],
		TypeTheoryTerm[7, prelude],
		TypeTheoryTerm[ForAll[{Typed[s, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]]}, s[["element"]] > 0], prelude]
	},
	TestID -> "A-part-of-a-structure-is-read-and-shown-by-its-name"
]

(* a name no part has is a failure that lists the names there are, and only a structure has parts *)
VerificationTest[
	{
		Replace[namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s["value"]], prelude], failure_Failure :> {failure["Tag"], StringContainsQ[ToString[failure["Message"]], "element"]}],
		Replace[namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[["value"]]], prelude], failure_Failure :> failure["Tag"]],
		Replace[namedPartCore[Function[{Typed[n, Naturals]}, n["element"]], prelude], failure_Failure :> failure["Tag"]],
		Replace[namedPartCore[Function[{Typed[n, Naturals]}, n[["element"]]], prelude], failure_Failure :> failure["Tag"]]
	},
	{{"ElaborationFailed", True}, "ElaborationFailed", "ElaborationFailed", "ElaborationFailed"},
	TestID -> "A-name-no-part-has-is-a-failure-that-lists-the-names"
]

(* The element of a subtype has a second name, that of its predicate's variable. It reads wherever the predicate has
   one; it shows where the type is written with no function, behind a definition, as a machine integer's is, since a
   variable of a function written in the type may show under another name. *)
VerificationTest[
	With[{machine = TypeTheoryEnvironment["Machine"]},
		{
			namedPartCore[Function[{Typed[n, "Integer64"]}, n["integer"]], machine] === namedPartCore[Function[{Typed[n, "Integer64"]}, n[[1]]], machine],
			namedPartCore[Function[{Typed[n, "Integer64"]}, n["element"]], machine] === namedPartCore[Function[{Typed[n, "Integer64"]}, n[[1]]], machine],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[n, "Integer64"]}, n[[1]]], machine], machine], TypeTheoryTerm[Function[{Typed[_, "Integer64"]}, _[["integer"]]], _]],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[n, "Integer64"]}, n[[2]]], machine], machine], TypeTheoryTerm[Function[{Typed[_, "Integer64"]}, _[["proof"]]], _]],
			(* a predicate written in the type: its variable reads, and the element shows by the field's own name *)
			namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s["k"]], prelude] ===
				namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[[1]]], prelude],
			MatchQ[
				namedPartShown[namedPartCore[Function[{Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s["k"]], prelude], prelude],
				TypeTheoryTerm[Function[{Typed[_, _Subtype]}, _[["element"]]], _]
			]
		}
	],
	{True, True, True, True, True, True},
	TestID -> "The-element-of-a-subtype-is-also-named-by-its-predicate's-variable"
]

(* A part without a name of its own is read and shown by its index, never by a name that is guessed: a field whose
   binder has no name, as those of a constructor written with arrows, and fields that share a name. *)
VerificationTest[
	With[
		{
			structures = TypeTheoryEnvironment[{
				TypeTheoryInductiveType["Unnamed", TypeUniverse[1], {"unnamed" -> (Naturals -> Naturals -> "Unnamed")}],
				TypeTheoryInductiveType["Twins", TypeUniverse[1], {"twins" -> ForAll[{Typed[twin, Naturals], Typed[twin, Naturals], Typed[other, Naturals]}, "Twins"]}]
			}]
		},
		{
			WolframInstitute`TypeTheory`PackageScope`structurePartNames[structures, HoldComplete["Unnamed"]],
			WolframInstitute`TypeTheory`PackageScope`structurePartNames[structures, HoldComplete["Twins"]],
			Replace[namedPartCore[Function[{Typed[s, "Unnamed"]}, s["x"]], structures], failure_Failure :> failure["Tag"]],
			Replace[namedPartCore[Function[{Typed[s, "Twins"]}, s["twin"]], structures], failure_Failure :> failure["Tag"]],
			namedPartCore[Function[{Typed[s, "Twins"]}, s["other"]], structures] === namedPartCore[Function[{Typed[s, "Twins"]}, s[[3]]], structures],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[s, "Unnamed"]}, s[[2]]], structures], structures], TypeTheoryTerm[Function[{Typed[_, "Unnamed"]}, _[[2]]], _]],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[s, "Twins"]}, s[[1]]], structures], structures], TypeTheoryTerm[Function[{Typed[_, "Twins"]}, _[[1]]], _]],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[s, "Twins"]}, s[[3]]], structures], structures], TypeTheoryTerm[Function[{Typed[_, "Twins"]}, _[["other"]]], _]],
			NormalForm[TypeTheoryTerm["twins"[1, 2, 3][[2]] + "twins"[1, 2, 3]["other"], structures]]
		}
	],
	{{None, None}, {None, None, "other"}, "ElaborationFailed", "ElaborationFailed", True, True, True, True, TypeTheoryTerm[5, _]},
	SameTest -> MatchQ,
	TestID -> "A-part-without-a-name-of-its-own-is-read-and-shown-by-its-index"
]

(* A field's own name comes before a predicate's variable of that name: where the variable of a subtype's predicate is
   called proof, s["proof"] is the proof, and the element reads and shows as s["element"]. *)
VerificationTest[
	With[
		{
			clash = TypeTheoryEnvironment[{
				TypeTheoryDefinition["positiveRange", Typed[Function[{Typed[proof, Naturals]}, proof > 0], Naturals -> TypeUniverse[0]]],
				TypeTheoryDefinition["Positive", Subtype["positiveRange"]]
			}]
		},
		{
			namedPartCore[Function[{Typed[s, "Positive"]}, s["proof"]], clash] === namedPartCore[Function[{Typed[s, "Positive"]}, s[[2]]], clash],
			namedPartCore[Function[{Typed[s, "Positive"]}, s["element"]], clash] === namedPartCore[Function[{Typed[s, "Positive"]}, s[[1]]], clash],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[s, "Positive"]}, s[[1]]], clash], clash], TypeTheoryTerm[Function[{Typed[_, "Positive"]}, _[["element"]]], _]],
			MatchQ[namedPartShown[namedPartCore[Function[{Typed[s, "Positive"]}, s[[2]]], clash], clash], TypeTheoryTerm[Function[{Typed[_, "Positive"]}, _[["proof"]]], _]],
			WolframInstitute`TypeTheory`PackageScope`namedPartIndex[clash, <||>, HoldComplete[Subtype], First[WolframInstitute`TypeTheory`PackageScope`elaborateClosedTerm[clash, HoldComplete["Positive"], None, {}]], "proof"]
		}
	],
	{True, True, True, True, 2},
	TestID -> "A-field's-own-name-comes-before-a-predicate's-variable-of-that-name"
]

(* What a term shows reads back to the same term, in an environment and in one whose constructor names its fields
   otherwise: the two environments show the part under different names and hold the same term. Read back exactly, as
   Normal[environment] writes a declaration, a part is its index. *)
VerificationTest[
	With[
		{
			boxes = TypeTheoryEnvironment[{TypeTheoryInductiveType["Box", TypeUniverse[1], {"box" -> ForAll[{Typed[content, Naturals], Typed[weight, Naturals]}, "Box"]}]}],
			renamed = TypeTheoryEnvironment[{TypeTheoryInductiveType["Box", TypeUniverse[1], {"box" -> ForAll[{Typed[inside, Naturals], Typed[mass, Naturals]}, "Box"]}]}],
			machine = TypeTheoryEnvironment["Machine"]
		},
		With[
			{
				inBoxes = namedPartCore[Function[{Typed[b, "Box"]}, b[[1]] + b[[2]]], boxes],
				inRenamed = namedPartCore[Function[{Typed[b, "Box"]}, b[[1]] + b[[2]]], renamed],
				integer = namedPartCore[Function[{Typed[n, "Integer64"], Typed[m, "Integer64"]}, "machinePlus"[n[[1]], m[[1]]]], machine],
				(* the predicate's variable k shows as k1 beside the k in scope, and the element as the field it is *)
				shadowed = namedPartCore[Function[{Typed[k, Naturals], Typed[s, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, s[[1]] + k], prelude],
				nested = namedPartCore[Function[{Typed[p, CartesianProductType[Naturals, CartesianProductType[Naturals, Naturals]]]}, p[[2]][[1]] + p[[1]]], prelude]
			},
			{
				inBoxes === inRenamed,
				MatchQ[namedPartShown[inBoxes, boxes], TypeTheoryTerm[Function[{Typed[_, "Box"]}, _[["content"]] + _[["weight"]]], _]],
				MatchQ[namedPartShown[inRenamed, renamed], TypeTheoryTerm[Function[{Typed[_, "Box"]}, _[["inside"]] + _[["mass"]]], _]],
				namedPartReadBack[inBoxes, boxes] === inBoxes,
				namedPartReadBack[inRenamed, renamed] === inRenamed,
				(* a name of the other environment is no name here *)
				Replace[namedPartCore[Function[{Typed[b, "Box"]}, b["content"]], renamed], failure_Failure :> failure["Tag"]],
				namedPartReadBack[integer, machine] === integer,
				namedPartReadBack[shadowed, prelude] =!= shadowed && namedPartNameless[namedPartReadBack[shadowed, prelude]] === namedPartNameless[shadowed],
				MatchQ[namedPartShown[shadowed, prelude], TypeTheoryTerm[Function[{Typed[k_, _], Typed[s_, Subtype[Function[{Typed[k1_, _]}, _]]]}, s_[["element"]] + k_], _] /; HoldComplete[k] =!= HoldComplete[k1]],
				namedPartReadBack[nested, prelude] === nested,
				Block[{WolframInstitute`TypeTheory`PackageScope`$exactReadBack = True},
					WolframInstitute`TypeTheory`PackageScope`heldFromSyntax[WolframInstitute`TypeTheory`PackageScope`delaborate[boxes, <||>, namedPartCore[Function[{Typed[b, "Box"]}, b["weight"]], boxes]]]
				]
			}
		]
	],
	{True, True, True, True, True, "ElaborationFailed", True, True, True, True, HoldComplete[Function[{Typed[b, "Box"]}, b[[2]]]]},
	TestID -> "What-a-term-shows-reads-back-to-the-same-term-whatever-the-constructor-names-its-fields"
]


(* Arguments by name, and for every binder. name -> value and name :> value give the binder called name its value,
   implicit or not, after the arguments in order, as options are given; the arguments in order fill the explicit
   binders. Where the usual reading of an application fails, its arguments fill every binder in order, the
   implicit ones too, as Construct gives them. Each form is the same term. *)
VerificationTest[
	With[
		{
			vectors = TypeTheoryEnvironment[{
				TypeTheoryInductiveType[Vector, ForAll[{Typed[A, TypeUniverse[1]], Typed[n, Naturals]}, TypeUniverse[1]], {
					"empty" -> ForAll[{TypedImplicit[A, TypeUniverse[1]]}, Vector[A, 0]],
					"push" -> ForAll[{TypedImplicit[A, TypeUniverse[1]], TypedImplicit[n, Naturals], Typed[x, A], Typed[rest, Vector[A, n]]}, Vector[A, n + 1]]
				}],
				TypeTheoryDefinition[zeros, n |-> InductiveRecursor[Naturals][Vector[Naturals, #] &, "empty"[], {k, rest} |-> "push"[0, rest], n]]
			}]
		},
		With[{exact = namedPartCore[Construct["push", Naturals, 2, 0, zeros[2]], vectors]},
			{
				namedPartCore["push"[0, zeros[2]], vectors] === exact,
				namedPartCore["push"[0, zeros[2], n -> 2], vectors] === exact,
				namedPartCore["push"[0, zeros[2], n :> 2], vectors] === exact,
				namedPartCore["push"[0, zeros[2], n -> 2, A -> Naturals], vectors] === exact,
				namedPartCore["push"[rest -> zeros[2], x -> 0], vectors] === exact,
				namedPartCore["push"[0, rest -> zeros[2], A -> Naturals], vectors] === exact,
				namedPartCore["push"[Naturals, 2, 0, zeros[2]], vectors] === exact,
				(* some of the arguments, by name or for every binder: a function of the rest *)
				DefinitionallyEqualQ[TypeTheoryType[TypeTheoryTerm["push"[A -> Naturals, n -> 2], vectors]], TypeTheoryTerm[Naturals -> Vector[Naturals, 2] -> Vector[Naturals, 3], vectors]],
				DefinitionallyEqualQ[TypeTheoryType[TypeTheoryTerm["push"[0, n -> 2], vectors]], TypeTheoryTerm[Vector[Naturals, 2] -> Vector[Naturals, 3], vectors]],
				(* a name that is a variable in scope still names the argument, where the rule is nothing else *)
				namedPartCore[Function[{Typed[n, Naturals], Typed[v, Vector[Naturals, n]]}, "push"[0, v, n -> n]], vectors] ===
					namedPartCore[Function[{Typed[n, Naturals], Typed[v, Vector[Naturals, n]]}, "push"[0, v]], vectors]
			}
		]
	],
	ConstantArray[True, 10],
	TestID -> "Arguments-are-given-by-name-and-for-every-binder-and-each-form-is-the-same-term"
]

(* What is given is checked as any argument is: a length that the vector does not have is a mismatch, by name or in
   order; a name the function does not have is a failure that lists its names. A rule that is an argument of its own
   stays one: OptionType[a -> b], whose binder is named as the variable is, is the options of functions, and a :> b names
   the argument. *)
VerificationTest[
	With[
		{
			vectors = TypeTheoryEnvironment[{
				TypeTheoryInductiveType[Vector, ForAll[{Typed[A, TypeUniverse[1]], Typed[n, Naturals]}, TypeUniverse[1]], {
					"empty" -> ForAll[{TypedImplicit[A, TypeUniverse[1]]}, Vector[A, 0]],
					"push" -> ForAll[{TypedImplicit[A, TypeUniverse[1]], TypedImplicit[n, Naturals], Typed[x, A], Typed[rest, Vector[A, n]]}, Vector[A, n + 1]]
				}],
				TypeTheoryDefinition[zeros, n |-> InductiveRecursor[Naturals][Vector[Naturals, #] &, "empty"[], {k, rest} |-> "push"[0, rest], n]]
			}],
			(* a type constructor whose binder is named a, as the variable below is *)
			boxes = TypeTheoryEnvironment[{TypeTheoryInductiveType[Boxed, ForAll[{Typed[a, TypeUniverse[1]]}, TypeUniverse[1]], {"boxed" -> ForAll[{TypedImplicit[a, TypeUniverse[1]], Typed[content, a]}, Boxed[a]]}]}]
		},
		{
			Replace[namedPartCore["push"[0, zeros[2], n -> 5], vectors], failure_Failure :> failure["Tag"]],
			(* an argument by name before one in order is no argument by name, and the failure says where they go *)
			Replace[namedPartCore["push"[n -> 2, 0, zeros[2]], vectors], failure_Failure :> {failure["Tag"], StringContainsQ[ToString[failure["Message"]], "come last"]}],
			Replace[namedPartCore["push"[Naturals, 5, 0, zeros[2]], vectors], failure_Failure :> {failure["Tag"], StringContainsQ[ToString[failure["Message"]], "zeros"]}],
			Replace[namedPartCore["push"[0, zeros[2], m -> 2], vectors], failure_Failure :> {failure["Tag"], StringContainsQ[ToString[failure["Message"]], "no argument named"]}],
			Replace[namedPartCore["push"[0], vectors], failure_Failure :> failure["Tag"]],
			(* as many arguments as the explicit binders take are for those: a type is no element, and the failure says so *)
			FailureQ[namedPartCore["push"[Naturals, 2], vectors]],
			(* too many arguments, which no reading takes, are too many *)
			Replace[namedPartCore[Function[{Typed[n, Naturals]}, "successor"[n, n]], vectors], failure_Failure :> StringContainsQ[ToString[failure["Message"]], "more arguments"]],
			namedPartCore[Function[{Typed[a, TypeUniverse[1]], Typed[b, TypeUniverse[1]], Typed[o, Boxed[a -> b]]}, o], boxes] ===
				namedPartCore[Function[{Typed[a, TypeUniverse[1]], Typed[b, TypeUniverse[1]], Typed[o, Boxed[TypeSpecifier[{a} -> b]]]}, o], boxes],
			namedPartCore[Function[{Typed[a, TypeUniverse[1]], Typed[b, TypeUniverse[1]], Typed[o, Boxed[a :> b]]}, o], boxes] ===
				namedPartCore[Function[{Typed[a, TypeUniverse[1]], Typed[b, TypeUniverse[1]], Typed[o, Boxed[b]]}, o], boxes],
			(* a rule where an expression is expected is data, though a binder of the function is called as its key is *)
			TypeTheoryExpression[TypeTheoryTerm[Failure["Tag", <|"x" -> 1|>]]] === TypeTheoryExpression[NormalForm[TypeTheoryTerm[Failure["Tag", <|"x" -> 1|>]]]]
		}
	],
	{"TypeMismatch", {"ElaborationFailed", True}, {"TypeMismatch", True}, {"ElaborationFailed", True}, "UnsolvedImplicitArgument", True, True, True, True, True},
	TestID -> "A-named-argument-is-checked-and-a-rule-that-is-an-argument-stays-one"
]


(* an element of a subtype where its base type is expected is its element, and that element coerced on where another
   type is, as an integer; a function's body is coerced to the type expected as an argument is. A natural-number literal
   where a subtype of the natural numbers is expected is its element, with the decision of the condition as its proof; a
   literal outside the subtype and a variable get no proof and fail, naming the subtype. The kernel still refuses a
   subtype whose proof is of another number. *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		{
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]]}, m + 1], prelude]] ===
				TypeTheoryTerm[Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]] -> NonNegativeIntegers, prelude],
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[a, Integers], Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]]}, Mod[a, m]], integers]] ===
				TypeTheoryTerm[Integers -> Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]] -> Integers, integers],
			TypeTheoryType[TypeTheoryTerm[Typed[Function[{Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]]}, m], Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]] -> NonNegativeIntegers], prelude]] ===
				TypeTheoryTerm[Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]] -> NonNegativeIntegers, prelude],
			NormalForm[TypeTheoryTerm[Typed[5, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]], prelude]] ===
				NormalForm[TypeTheoryTerm[Typed["subtype"[5, "decideSoundness"["equalityReflexivity"["true"]]], Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]], prelude]],
			Replace[TypeTheoryType[Typed[0, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]], prelude], failure_Failure :> {failure["Tag"], StringContainsQ[ToString[failure["Message"]], "k > 0"]}],
			Replace[TypeTheoryType[Typed[Function[{Typed[n, NonNegativeIntegers]}, n], NonNegativeIntegers -> Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]], prelude], failure_Failure :> failure["Tag"]],
			Replace[TypeTheoryType[Typed["subtype"[0, "decideSoundness"["equalityReflexivity"["true"]]], Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]], prelude], failure_Failure :> failure["Tag"]]
		}
	],
	{True, True, True, True, {"TypeMismatch", True}, "TypeMismatch", "TypeMismatch"},
	TestID -> "A-subtype-stands-for-its-element-and-a-literal-is-an-element-of-a-subtype"
]

(* A named subtype fixes the element type even for a list starting with a
   natural literal. The condition and every entry still have to check. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Integers", {
		TypeTheoryDefinition["nonemptyIntegerListSample", Subtype[Function[{Typed[v, {Integers}]}, Length[v] > 0]]],
		TypeTheoryDefinition["entryCount", Function[{Typed[v, "nonemptyIntegerListSample"]}, Length[v["element"]]]]
	}]},
		{
			First[NormalForm[TypeTheoryTerm["entryCount"[{1}], environment]]],
			First[NormalForm[TypeTheoryTerm["entryCount"[{1, -3}], environment]]],
			Head[TypeTheoryType[TypeTheoryTerm[Typed[{}, Subtype[Function[{Typed[v, {Integers}]}, Length[v] == 0]]], environment]]],
			First[TypeTheoryType[TypeTheoryTerm["entryCount"[{}], environment]]],
			First[TypeTheoryType[TypeTheoryTerm[Typed[{-3, 1}, Subtype[Function[{Typed[v, {Integers}]}, Length[v] == 1]]], environment]]],
			First[TypeTheoryType[TypeTheoryTerm[Typed[{-3, 1}, Subtype[Function[{Typed[v, {Naturals}]}, Length[v] == 2]]], environment]]],
			First[TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, Integers]}, "entryCount"[{n}]], environment]]]
		}
	],
	{1, 2, TypeTheoryTerm, "TypeMismatch", "TypeMismatch", "TypeMismatch", "TypeMismatch"},
	TestID -> "Lists-of-integer-literals-are-checked-at-the-base-of-a-named-subtype"
]

(* A literal in an ordinary application can need the same coercion when
   declaring the theorem as when proving it, including at a later argument.
   Construct still gives the kernel the arguments exactly as written. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Integers", {
		TypeTheoryDefinition["belowPositive", Function[{Typed[n, Naturals], Typed[m, Subtype[Function[{Typed[k, Naturals]}, k > 0]]]}, n < m["element"]]],
		TypeTheoryDefinition["nonnegative", Function[{Typed[n, Integers]}, n >= 0]],
		TypeTheoryDefinition["below", Function[{Typed[n, Naturals], Typed[m, Naturals]}, n < m]]
	}]},
		{positive = TypeTheoryProof["belowPositive"[1, 2], environment, {"Decide"}],
		 signed = TypeTheoryProof["nonnegative"[2], environment, {"Decide"}]},
		{
			Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["first", "belowPositive"[1, 2], positive]}]],
			Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["second", "nonnegative"[2], signed]}]],
			FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["zero", "belowPositive"[1, 0], positive]}]],
			FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["wrong", "belowPositive"[2, 1], positive]}]],
			FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["explicit", Construct["belowPositive", 1, 2], positive]}]],
			WolframInstitute`TypeTheory`PackageScope`explicitTerm[environment, HoldComplete["below"[1, 2]], {}] =!= None
		}
	],
	{TypeTheoryEnvironment, TypeTheoryEnvironment, True, True, True, True},
	TestID -> "The-statement-of-a-theorem-coerces-literals-at-an-explicit-parameter"
]

(* a natural literal before the argument that decides an implicit type waits for it where reading in order fails:
   If[n == 0, 1, 2 n] and 1 == n of an integer n elaborate, the If at ℤ, and so does the reading of a Which whose first
   value is a literal; a literal that nothing after decides is a natural number, as it was *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		{
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, Integers]}, If[n == 0, 1, 2 n]], integers]] === TypeTheoryTerm[Integers -> Integers, integers],
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, Integers]}, If[n == 0, 1, n]], integers]] === TypeTheoryTerm[Integers -> Integers, integers],
			Head[TypeTheoryEnvironment[integers, {TypeTheoryAxiom["literalFirstEqual", ForAll[{Typed[n, Integers]}, 1 == n]]}]],
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, Integers]}, If[n == 0, 1, 2]], integers]] === TypeTheoryTerm[Integers -> NonNegativeIntegers, integers],
			Block[{literalFirstWhich},
				literalFirstWhich[literalFirstArgument_Integer] := Which[literalFirstArgument == 0, 0, True, literalFirstArgument];
				TypeTheoryFormalize[literalFirstWhich, integers]
			]
		}
	],
	{
		True,
		True,
		TypeTheoryEnvironment,
		True,
		{TypeTheoryDefinition[literalFirstWhich, Function[{Typed[literalFirstArgument, Integers]}, If[literalFirstArgument == 0, 0, literalFirstArgument]]]}
	},
	TestID -> "A-literal-waits-for-the-argument-that-decides-its-type"
]

(* an argument that decided an implicit type a later argument fails waits for it where reading in order fails, and is
   coerced to the type the later one decides: If[n >= 3, n - 3, -1] and n == -1 of a natural n elaborate at ℤ, and
   Abs[n - 3] of a natural n, the If on the sign of n - 3, is read as a definition with Wolfram's values; branches of
   one type keep it, and a branch that fits no type is still refused *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		{
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, If[n >= 3, n - 3, -1]], integers]] === TypeTheoryTerm[NonNegativeIntegers -> Integers, integers],
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, n == -1], integers]] === TypeTheoryTerm[NonNegativeIntegers -> TypeUniverse[0], integers],
			TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, If[n == 0, 1, n]], integers]] === TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers, integers],
			FailureQ[TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, If[n >= 3, n - 3, "a"]], integers]]],
			Block[{distanceFromThree, numbers = TypeTheoryEnvironment["NumberTheory"]},
				distanceFromThree[n_Integer?NonNegative] := Abs[n - 3];
				If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
					True,
					With[{read = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[distanceFromThree, numbers]]},
						{
							TypeTheoryType[TypeTheoryTerm[distanceFromThree, read]] === TypeTheoryTerm[NonNegativeIntegers -> Integers, read],
							Table[With[{n = n}, TypeTheoryExpression[NormalForm[TypeTheoryTerm[distanceFromThree[n], read]]]], {n, 0, 7}] === Table[distanceFromThree[n], {n, 0, 7}]
						}
					]
				]
			]
		}
	],
	{True, True, True, True, True | {True, True}},
	SameTest -> MatchQ,
	TestID -> "An-argument-waits-for-a-later-one-that-decides-the-integers"
]

(* Signed integers and fractions can be checked at the base of a
   named subtype. Every successful conversion has a proof of its
   predicate, including when a theorem is subsequently admitted. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Rationals", {
		TypeTheoryDefinition["nonzeroIntegerInput", Subtype[Typed[z, Integers] |-> z != 0]],
		TypeTheoryDefinition["nonnegativeFractionInput", Subtype[Typed[q, Rationals] |-> q >= 0]],
		TypeTheoryDefinition["signedIdentity", Typed[u, "nonzeroIntegerInput"] |-> u["element"]],
		TypeTheoryDefinition["fractionIdentity", Typed[v, "nonnegativeFractionInput"] |-> v["element"]]
	}]},
		With[{proof = TypeTheoryProof[
			"signedIdentity"[-3] == -3 && "signedIdentity"[5] == 5 &&
			"fractionIdentity"[0] == 0 && "fractionIdentity"[8/3] == 8/3, environment, {"Decide"}
		]},
			{
				proof["Goals"],
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["checkedInputs",
					"signedIdentity"[-3] == -3 && "signedIdentity"[5] == 5 &&
					"fractionIdentity"[0] == 0 && "fractionIdentity"[8/3] == 8/3, proof
				]}]],
				FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["differentInput", "fractionIdentity"[2/3] == 8/3, proof]}]],
				Head[TypeTheoryType[TypeTheoryTerm[Typed[-3/5, Subtype[Typed[r, Rationals] |-> r < 0]], environment]]],
				Head[TypeTheoryType[TypeTheoryTerm[Typed[-2, Subtype[Typed[r, Rationals] |-> r < 0]], environment]]],
				First[TypeTheoryType[TypeTheoryTerm["signedIdentity"[0], environment]]],
				First[TypeTheoryType[TypeTheoryTerm["fractionIdentity"[-1/2], environment]]],
				FailureQ[TypeTheoryType[TypeTheoryTerm["fractionIdentity"[1/0], environment]]],
				First[TypeTheoryType[TypeTheoryTerm["fractionIdentity"[4 - 3], environment]]],
				First[TypeTheoryType[TypeTheoryTerm[Typed[z, Integers] |-> "signedIdentity"[z], environment]]]
			}
		]
	],
	{{}, TypeTheoryEnvironment, True, TypeTheoryTerm, TypeTheoryTerm, "TypeMismatch", "TypeMismatch", True, "TypeMismatch", "TypeMismatch"},
	TestID -> "At-a-signed-or-rational-subtype-only-a-literal-with-a-decided-condition-is-injected"
]

VerificationTest[
	With[{environment = TypeTheoryEnvironment["Rationals", {
		TypeTheoryDefinition["twoFractions", Subtype[Typed[s, {Rationals}] |-> Length[s] == 2]],
		TypeTheoryDefinition["fractionCount", Typed[s, "twoFractions"] |-> Length[s["element"]]]
	}]},
		{
			First[NormalForm[TypeTheoryTerm["fractionCount"[{-1/2, 3/2}], environment]]],
			First[NormalForm[TypeTheoryTerm["fractionCount"[{1, 2/3}], environment]]],
			First[TypeTheoryType[TypeTheoryTerm["fractionCount"[{3/2}], environment]]],
			FailureQ[TypeTheoryType[TypeTheoryTerm["fractionCount"[{1/0, 3/2}], environment]]],
			FailureQ[TypeTheoryType[TypeTheoryTerm[Typed[x, Rationals] |-> "fractionCount"[{x, 1/2}], environment]]],
			FailureQ[TypeTheoryType[TypeTheoryTerm[Typed[{1, 3/2}, Subtype[Typed[v, {Integers}] |-> Length[v] == 2]], environment]]]
		}
	],
	{2, 2, "TypeMismatch", True, True, True},
	TestID -> "Lists-of-mixed-literals-take-a-rational-element-type-from-their-subtype"
]
