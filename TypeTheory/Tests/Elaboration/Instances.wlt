(* ::Package:: *)

(* Tests for the instances and coercions of Elaboration/Elaboration.wl: an instance-implicit argument is
   found among the definitions declared with "Instance" -> True, its own instance arguments in turn, and a
   term whose type is not the one expected is coerced by the definitions declared with "Coercion" -> True;
   the kernel checks the terms found as any other. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

(* the class of inhabited types, a default element of each, and instances for the naturals, the
   Booleans, lists and pairs; then the coercions of the Booleans to the naturals and of any element to its
   option *)
environment = TypeTheoryEnvironment[prelude, {
	TypeTheoryInductiveType[Inhabited, ForAll[{Typed[\[Alpha], TypeUniverse[u + 1]]}, TypeUniverse[u + 1]], {
		InhabitedIntroduction -> ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]]}, Inhabited[\[Alpha]]]
	}],
	TypeTheoryDefinition[Default, Function[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"]}, h[[1]]]],
	TypeTheoryDefinition[NaturalsInhabited, Typed[InhabitedIntroduction[0], Inhabited[NonNegativeIntegers]], "Instance" -> True],
	TypeTheoryDefinition[BooleansInhabited, Typed[InhabitedIntroduction["false"], Inhabited[Booleans]], "Instance" -> True],
	TypeTheoryDefinition[ListsInhabited, Typed[
		Function[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]]}, InhabitedIntroduction[{}]],
		ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]]}, Inhabited[{\[Alpha]}]]
	], "Instance" -> True],
	TypeTheoryDefinition[PairInhabited, Typed[
		Function[
			{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], TypedImplicit[\[Beta], TypeUniverse[v + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"], Annotation[Typed[k, Inhabited[\[Beta]]], "InstanceImplicit"]},
			InhabitedIntroduction["pair"[h[[1]], k[[1]]]]
		],
		ForAll[
			{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], TypedImplicit[\[Beta], TypeUniverse[v + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"], Annotation[Typed[k, Inhabited[\[Beta]]], "InstanceImplicit"]},
			Inhabited[CartesianProductType[\[Alpha], \[Beta]]]
		]
	], "Instance" -> True],
	TypeTheoryDefinition[NaturalOfBoolean, Function[{Typed[b, Booleans]}, InductiveRecursor[Booleans][Function[{Typed[t, Booleans]}, NonNegativeIntegers], 0, 1, b]], "Coercion" -> True],
	TypeTheoryDefinition[OptionOf, Function[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]]}, "some"[x]], "Coercion" -> True]
}]

(* a copy of the environment's store with one record changed by hand *)
forge[TypeTheoryEnvironment[store_Symbol], name_HoldComplete, change_] := Module[{copy},
	DownValues[copy] = DownValues[store] /. store -> copy;
	copy["Records"] = MapAt[change, copy["Records"], Key[name]];
	TypeTheoryEnvironment[copy]
]


VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[Typed[Default, NonNegativeIntegers], environment]],
		WeakHeadNormalForm[TypeTheoryTerm[Typed[Default, Booleans], environment]]
	},
	{TypeTheoryTerm[0, environment], TypeTheoryTerm["false", environment]},
	TestID -> "An-instance-implicit-argument-is-found-among-the-instances"
]

(* ListsInhabited's element type is implicit, so display read-back ascribes ListsInhabited its type directly, and the
   pair elaborates again *)
VerificationTest[
	WeakHeadNormalForm[TypeTheoryTerm[Typed[Default, CartesianProductType[NonNegativeIntegers, {Booleans}]], environment]],
	TypeTheoryTerm["pair"[NaturalsInhabited[["x"]], Typed[ListsInhabited, Inhabited[{Booleans}]][["x"]]], environment],
	TestID -> "An-instance-finds-its-own-instance-arguments"
]

VerificationTest[
	First @ TypeTheoryType[TypeTheoryTerm[Typed[Default, OptionType[NonNegativeIntegers]], environment]],
	"NoInstance",
	TestID -> "No-instance-is-a-failure"
]

(* an instance whose type names a bound variable is searched for before the variable goes out of scope, so one missing
   is reported as missing, and not as an implicit argument left unsolved *)
VerificationTest[
	{
		First @ TypeTheoryType[TypeTheoryTerm[Function[{Typed[p, TypeUniverse[0]]}, DecideProposition[p]], prelude]],
		First @ TypeTheoryType[TypeTheoryTerm[ForAll[{Typed[p, TypeUniverse[0]]}, DecideProposition[p] == True], prelude]],
		TypeTheoryType[TypeTheoryTerm[ForAll[{TypedImplicit[p, TypeUniverse[0]], Annotation[Typed[d, Decidable[p]], "InstanceImplicit"]}, DecideProposition[p] == True], prelude]],
		TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, DecideProposition[n <= 3 \[Implies] n < 5]], prelude]]
	},
	{"NoInstance", "NoInstance", TypeTheoryTerm[TypeUniverse[0], prelude], TypeTheoryTerm[NonNegativeIntegers -> Booleans, prelude]},
	TestID -> "An-instance-missing-under-a-binder-is-reported-missing"
]

(* an instance of a function type ForAll[x : A, C[x]] is the instance of C[x] found for a variable x, abstracted over
   x: DecideAt's decision at every number is the decision of the order at k, and the definition that uses it checks
   again. A function type whose body has no instance has none, a property with no decision or one that is a variable,
   and the search says so at once *)
VerificationTest[
	With[
		{decisions = TypeTheoryEnvironment[prelude, {
			TypeTheoryDefinition[DecideAt, Function[
				{
					Typed[property, NonNegativeIntegers -> TypeUniverse[0]],
					Annotation[Typed[decision, ForAll[{Typed[k, NonNegativeIntegers]}, Decidable[property[k]]]], "InstanceImplicit"],
					Typed[n, NonNegativeIntegers]
				},
				Construct[DecideProposition, property[n], decision[n]]
			]]
		}]},
		With[{decided = TypeTheoryEnvironment[decisions, {TypeTheoryDefinition[DecidedAtTwo, DecideAt[Function[{Typed[k, NonNegativeIntegers]}, k <= 3], 2]]}]},
			{
				First @ NormalForm[TypeTheoryTerm[DecidedAtTwo, decided]],
				First @ NormalForm[TypeTheoryTerm[DecideAt[Function[{Typed[k, NonNegativeIntegers]}, k <= 3 && k != 2], 2], decisions]],
				MatchQ[TypeTheoryCheck[decided], _Success],
				TimeConstrained[
					{
						First @ TypeTheoryType[TypeTheoryTerm[DecideAt[Function[{Typed[k, NonNegativeIntegers]}, Exists[{Typed[j, NonNegativeIntegers]}, j == k]], 2], decisions]],
						First @ TypeTheoryType[TypeTheoryTerm[Function[{Typed[q, NonNegativeIntegers -> TypeUniverse[0]]}, DecideAt[q, 2]], decisions]]
					},
					30,
					$TimedOut
				]
			}
		]
	],
	{"true", "false", True, {"NoInstance", "NoInstance"}},
	TestID -> "An-instance-of-a-function-type-is-found-under-its-binder"
]

(* inside a function, its instance-implicit variable is the instance of its type *)
VerificationTest[
	With[
		{
			pairs = TypeTheoryEnvironment[environment, {
				TypeTheoryDefinition[DefaultPair, Function[
					{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Annotation[Typed[h, Inhabited[\[Alpha]]], "InstanceImplicit"]},
					"pair"[Typed[Default, \[Alpha]], Typed[Default, \[Alpha]]]
				]]
			}]
		},
		{
			MatchQ[TypeTheoryCheck[pairs], _Success],
			DefinitionallyEqualQ[TypeTheoryTerm[Typed[DefaultPair, CartesianProductType[NonNegativeIntegers, NonNegativeIntegers]], pairs], TypeTheoryTerm["pair"[0, 0], pairs]]
		}
	],
	{True, True},
	TestID -> "A-local-instance-is-found-first"
]

VerificationTest[
	{
		MatchQ[TypeTheoryCheck[environment], _Success],
		MemberQ[Normal[environment], TypeTheoryDefinition[NaturalsInhabited, _, "Instance" -> True]],
		MemberQ[Normal[environment], TypeTheoryDefinition[NaturalOfBoolean, _, "Coercion" -> True]]
	},
	{True, True, True},
	TestID -> "Instances-and-coercions-replay-with-their-options"
]

VerificationTest[
	First /@ {
		TypeTheoryEnvironment[prelude, {TypeTheoryDefinition[NotAnInstance, Typed[NonNegativeIntegers, TypeUniverse[1]], "Instance" -> True]}],
		TypeTheoryEnvironment[prelude, {TypeTheoryDefinition[NotACoercion, Typed[0, NonNegativeIntegers], "Coercion" -> True]}],
		TypeTheoryEnvironment[prelude, {TypeTheoryDefinition[NotAnOption, 0, "Instance" -> 2]}]
	},
	{"InstanceTypeExpected", "CoercionTypeExpected", "InvalidOption"},
	TestID -> "The-options-Instance-and-Coercion-are-checked"
]

(* the instance for the naturals forged with the value of the one for the Booleans *)
VerificationTest[
	{
		First @ TypeTheoryEnvironment[prelude, {
			TypeTheoryDefinition[WrongCoercion, Typed[Function[{Typed[b, Booleans]}, b], TypeSpecifier[{Booleans} -> NonNegativeIntegers]], "Coercion" -> True]
		}],
		With[{booleanValue = First[environment]["Records"][HoldComplete[BooleansInhabited]]["Value"]},
			First @ TypeTheoryCheck[forge[environment, HoldComplete[NaturalsInhabited], Function[record, Association[record, "Value" -> booleanValue]]]]
		]
	},
	{"TypeMismatch", "TypeMismatch"},
	TestID -> "A-forged-instance-is-caught"
]

VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[Typed["true", NonNegativeIntegers], environment]],
		WeakHeadNormalForm[TypeTheoryTerm["successor"["true"], environment]],
		First @ TypeTheoryType[TypeTheoryTerm[Typed["true", NonNegativeIntegers], prelude]]
	},
	{TypeTheoryTerm[1, environment], TypeTheoryTerm["successor"[NaturalOfBoolean["true"]], environment], "TypeMismatch"},
	TestID -> "A-term-of-another-type-is-coerced"
]

VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[Typed[3, OptionType[NonNegativeIntegers]], environment]],
		WeakHeadNormalForm[TypeTheoryTerm[Typed["true", OptionType[NonNegativeIntegers]], environment]],
		First @ TypeTheoryType[TypeTheoryTerm[Typed[{}, NonNegativeIntegers], environment]]
	},
	{TypeTheoryTerm["some"[3], environment], TypeTheoryTerm["some"[NaturalOfBoolean["true"]], environment], "TypeMismatch"},
	TestID -> "Coercions-are-polymorphic-and-chain"
]

VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition["not"["true"] == "false" && 2 < 3], prelude]],
		TypeTheoryProof[Not["true" == "false"] && 2 + 2 == 4 && Not[5 <= 3], prelude, {TypeTheoryTactic["Decide"]}]["Goals"],
		First @ TypeTheoryProof[Nonempty[NonNegativeIntegers], prelude, {TypeTheoryTactic["Decide"]}],
		TypeTheoryProof[Nonempty[NonNegativeIntegers], TypeTheoryEnvironment[prelude, {
			TypeTheoryDefinition[NaturalsNonempty, Typed["decidableTrue"["nonempty"[0]], Decidable[Nonempty[NonNegativeIntegers]]], "Instance" -> True]
		}], {TypeTheoryTactic["Decide"]}]["Goals"]
	},
	{TypeTheoryTerm["true", prelude], {}, "NotDecidable", {}},
	TestID -> "Decide-uses-the-instances-of-Decidable-an-environment-declares"
]

(* a goal that says nothing of the instance it wants has none: the term of a proof by "Decide", read back without its
   statement, leaves the decision of an unknown proposition, Decidable[?p], to the final pass, which fails at once rather
   than choose ?p by the instance that fits first or branch through the instances that decide If[c, p, q], p && q and
   the others by decisions of their parts; a goal whose proposition is known is decided through them as before *)
VerificationTest[
	With[{decided = TypeTheoryProof[2 + 2 == 4, prelude, {TypeTheoryTactic["Decide"]}]},
		TimeConstrained[
			{
				FailureQ[TypeTheoryAxiomClosure[decided["Term"]]],
				WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[If[1 == 1, 2 < 3, 3 < 2] && ! If[1 == 2, 2 < 3, 3 < 2]], prelude]]
			},
			120,
			"TimedOut"
		]
	],
	{True, TypeTheoryTerm["true", prelude]},
	TestID -> "A-goal-whose-class-arguments-are-all-unknown-has-no-instance"
]
