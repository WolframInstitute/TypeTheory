(* ::Package:: *)

(* Tests for Checking/Declarations.wl: the declaration constructors, environments built from them, and
   that adding a declaration leaves the old environment as it was. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]


VerificationTest[
	TypeTheoryAxiom[Excluded, ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]]],
	TypeTheoryAxiom[Excluded, ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]]],
	SameTest -> MatchQ,
	TestID -> "A-declaration-is-inert"
]

VerificationTest[
	With[{classical = Append[prelude, TypeTheoryAxiom[Excluded, ForAll[{Typed[p, TypeUniverse[0]]}, Or[p, Not[p]]]]]},
		TypeTheoryType[TypeTheoryTerm[Excluded[True], classical]] === TypeTheoryTerm[Or[True, Not[True]], classical]
	],
	True,
	TestID -> "An-axiom-can-be-used"
]

VerificationTest[
	With[{doubled = Append[prelude, TypeTheoryDefinition[Double, Function[{Typed[n, NonNegativeIntegers]}, n + n]]]},
		{
			TypeTheoryType[TypeTheoryTerm[Double, doubled]] === TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers, doubled],
			WeakHeadNormalForm[TypeTheoryTerm[Double[21], doubled]] === TypeTheoryTerm[42, doubled]
		}
	],
	{True, True},
	TestID -> "A-definition-has-its-inferred-type-and-unfolds"
]

VerificationTest[
	With[{identity = Append[prelude, TypeTheoryDefinition[PolymorphicIdentity, Function[{TypedImplicit[A, TypeUniverse[u]], Typed[x, A]}, x]]]},
		First /@ {
			TypeTheoryType[TypeTheoryTerm[PolymorphicIdentity[3], identity]],
			TypeTheoryType[TypeTheoryTerm[PolymorphicIdentity["trueIntroduction"], identity]],
			TypeTheoryType[TypeTheoryTerm[PolymorphicIdentity[NonNegativeIntegers], identity]]
		}
	],
	{NonNegativeIntegers, True, TypeUniverse[1]},
	TestID -> "A-universe-polymorphic-definition-is-used-at-each-level"
]

VerificationTest[
	With[
		{
			identity = Append[prelude, TypeTheoryDefinition[
				ExplicitIdentity,
				Typed[Function[{Typed[A, TypeUniverse[1]], Typed[x, A]}, x], ForAll[{TypedImplicit[A, TypeUniverse[1]], Typed[x, A]}, A]]
			]]
		},
		{
			identity[ExplicitIdentity],
			TypeTheoryType[TypeTheoryTerm[ExplicitIdentity[3], identity]] === TypeTheoryTerm[NonNegativeIntegers, identity]
		}
	],
	{
		TypeTheoryDefinition[
			ExplicitIdentity,
			Typed[Function[{Typed[A, TypeUniverse[1]], Typed[x, A]}, x], ForAll[{TypedImplicit[A, TypeUniverse[1]]}, A -> A]]
		],
		True
	},
	TestID -> "A-definition-keeps-the-implicit-binders-of-the-type-it-is-given"
]

VerificationTest[
	With[{secret = Append[prelude, TypeTheoryDefinition[Secret, Typed[42, NonNegativeIntegers], "Opaque" -> True]]},
		{
			TypeTheoryType[TypeTheoryTerm[Secret, secret]] === TypeTheoryTerm[NonNegativeIntegers, secret],
			WeakHeadNormalForm[TypeTheoryTerm[Secret, secret]] === TypeTheoryTerm[Secret, secret],
			DefinitionallyEqualQ[TypeTheoryTerm[Secret, secret], TypeTheoryTerm[42, secret]],
			secret[Secret],
			Information[secret, "Kinds"]["Opaque"]
		}
	],
	{True, True, False, TypeTheoryDefinition[Secret, Typed[42, NonNegativeIntegers], "Opaque" -> True], 1},
	TestID -> "An-opaque-definition-has-its-type-but-never-unfolds"
]

VerificationTest[
	With[{secret = Append[prelude, TypeTheoryDefinition[Secret, Typed[42, NonNegativeIntegers], "Opaque" -> True]]},
		{
			Head[Append[secret, TypeTheoryTheorem[SecretItself, Secret == Secret, "equalityReflexivity"[Secret]]]],
			Head[Append[secret, TypeTheoryTheorem[SecretValue, Secret == 42, "equalityReflexivity"[42]]]]
		}
	],
	{TypeTheoryEnvironment, Failure},
	TestID -> "An-opaque-definition-equals-only-itself"
]

VerificationTest[
	Head[Append[prelude, TypeTheoryDefinition[Forged, Typed["trueIntroduction", NonNegativeIntegers], "Opaque" -> True]]],
	Failure,
	TestID -> "An-opaque-definition-whose-value-has-another-type-gives-a-Failure"
]

VerificationTest[
	With[{arithmetic = Append[prelude, TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]]},
		TypeTheoryType[TypeTheoryTerm[TwoPlusTwo, arithmetic]] === TypeTheoryTerm[2 + 2 == 4, arithmetic]
	],
	True,
	TestID -> "A-theorem-proved-by-computation"
]

VerificationTest[
	With[
		{
			lemmas = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[ZeroAtMost, ForAll[{TypedImplicit[n, NonNegativeIntegers]}, 0 <= n]],
				TypeTheoryDefinition[MonomorphicIdentity, Function[{TypedImplicit[A, TypeUniverse[1]], Typed[x, A]}, x]]
			}]
		},
		Head /@ {
			Append[lemmas, TypeTheoryTheorem[ZeroAtMostThree, 0 <= 3, ZeroAtMost]],
			Append[lemmas, TypeTheoryDefinition[NaturalIdentity, Typed[MonomorphicIdentity, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]]]
		}
	],
	{TypeTheoryEnvironment, TypeTheoryEnvironment},
	TestID -> "A-constant-given-on-its-own-gets-its-implicit-arguments"
]

VerificationTest[
	With[
		{
			named = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[Shift, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]],
				TypeTheoryAxiom[Shift[0], NonNegativeIntegers]
			}]
		},
		{
			! FreeQ[
				WolframInstitute`TypeTheory`PackageScope`constantRecord[Append[named, TypeTheoryAxiom[ShiftAtMostFive, LessEqual[Shift[0], 5]]], HoldComplete[ShiftAtMostFive]]["Type"],
				WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Shift[0]], {}]
			],
			FreeQ[
				WolframInstitute`TypeTheory`PackageScope`constantRecord[Append[prelude, TypeTheoryDefinition[Six, Typed[With[{n = Typed[3, NonNegativeIntegers]}, n + n], NonNegativeIntegers]]], HoldComplete[Six]]["Value"],
				_WolframInstitute`TypeTheory`PackageScope`localDefinition
			]
		}
	],
	{True, True},
	TestID -> "A-declaration-reads-a-constant-named-by-an-application-and-a-With-as-elaboration-does"
]

VerificationTest[
	{
		First[Append[prelude, TypeTheoryDefinition[Zero, Typed[With[{x = Typed[NonNegativeIntegers, NonNegativeIntegers]}, 0], NonNegativeIntegers]]]],
		First[Append[prelude, TypeTheoryDefinition[Four, Typed[With[{x = Typed[3, Booleans]}, x + 1], NonNegativeIntegers]]]],
		With[{negated = TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[Q, TypeUniverse[0]], TypeTheoryAxiom[Not[Q], TypeUniverse[0]]}]},
			FreeQ[
				WolframInstitute`TypeTheory`PackageScope`constantRecord[Append[negated, TypeTheoryAxiom[NotQ, Not[Q]]], HoldComplete[NotQ]]["Type"],
				WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[Not[Q]], _]
			]
		]
	},
	{"TypeMismatch", "TypeMismatch", True},
	TestID -> "A-declaration-checks-a-With-binding-and-reads-an-overloaded-name-before-a-declared-one"
]

VerificationTest[
	With[
		{
			pairs = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[P, TypeUniverse[0]],
				TypeTheoryAxiom[Q, TypeUniverse[0]],
				TypeTheoryAxiom[BothEverywhere, ForAll[{Typed[n, NonNegativeIntegers]}, And[P, Q]]]
			}]
		},
		Head /@ {
			Append[pairs, TypeTheoryTheorem[FirstEverywhere, ForAll[{Typed[n, NonNegativeIntegers]}, P],
				With[{A = Typed[NonNegativeIntegers, TypeUniverse[1]]}, Function[{Typed[n, A]}, BothEverywhere[n][[1]]]]
			]],
			Append[pairs, TypeTheoryTheorem[FirstEverywhereAgain, ForAll[{Typed[n, NonNegativeIntegers]}, P],
				With[{A = Typed[NonNegativeIntegers, TypeUniverse[1]]}, Function[{Typed[n, A]}, With[{p = Typed[BothEverywhere[n][[1]], P]}, Identity[p]]]]
			]]
		}
	],
	{TypeTheoryEnvironment, TypeTheoryEnvironment},
	TestID -> "A-projection-under-a-binder-whose-type-a-With-names"
]

VerificationTest[
	First /@ {
		Append[prelude, TypeTheoryTheorem[Bogus, 2 + 2 == 5, "equalityReflexivity"[4]]],
		Append[prelude, TypeTheoryTheorem[NotAProposition, NonNegativeIntegers, 3]],
		Append[prelude, TypeTheoryAxiom[Plus, True]],
		Append[prelude, TypeTheoryDefinition[Loop, Typed[Function[{Typed[n, NonNegativeIntegers]}, Loop[n]], TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]]],
		Append[prelude, TypeTheoryAxiom[Weird, TypeUniverse[u], "UniverseParameters" -> {}]],
		Append[prelude, 42]
	},
	{"TypeMismatch", "PropositionExpected", "AlreadyDeclared", "ElaborationFailed", "ElaborationFailed", "DeclarationExpected"},
	TestID -> "A-declaration-that-does-not-check-gives-a-Failure"
]

VerificationTest[
	With[{extended = Append[prelude, TypeTheoryAxiom[Scratch, True]]},
		{KeyExistsQ[extended, Scratch], KeyExistsQ[prelude, Scratch], Length[extended] - Length[prelude]}
	],
	{True, False, 1},
	TestID -> "Adding-a-declaration-leaves-the-old-environment-as-it-was"
]

VerificationTest[
	Keys[TypeTheoryEnvironment[TypeTheoryEnvironment[], {TypeTheoryInductiveType[Unit, TypeUniverse[1], {UnitIntroduction -> Unit}], TypeTheoryAxiom[Point, Unit]}]],
	{Unit, UnitIntroduction, InductiveRecursor[Unit], Point},
	TestID -> "An-environment-from-declarations-alone"
]

VerificationTest[
	With[{extended = TypeTheoryEnvironment[{TypeTheoryAxiom[Point, NonNegativeIntegers]}]},
		{Keys[extended] === Append[Keys[prelude], Point], Keys[TypeTheoryEnvironment[TypeTheoryAxiom[Point, NonNegativeIntegers]]] === Keys[extended]}
	],
	{True, True},
	TestID -> "Declarations-without-an-environment-extend-the-prelude"
]

VerificationTest[
	{Head @ TypeTheoryAxiom[OnlyOneArgument], Head @ TypeTheoryEnvironment[42]},
	{TypeTheoryAxiom, TypeTheoryEnvironment},
	TestID -> "Arguments-that-do-not-match-stay-unevaluated"
]

(* the default environment is a value: Block restores it, as each test here must *)
VerificationTest[
	Block[{$TypeTheoryEnvironment},
		With[{doubled = TypeTheoryEnvironment[{TypeTheoryDefinition[Doubled, Function[{Typed[n, Naturals]}, n + n]]}]},
			{
				SetTypeTheoryEnvironment[doubled] === doubled,
				First[WeakHeadNormalForm[TypeTheoryTerm[Doubled[21]]]],
				TypeTheoryProof[Doubled[2] == 4, {TypeTheoryTactic["Reflexivity"]}]["Goals"],
				KeyExistsQ[TypeTheoryEnvironment[{TypeTheoryAxiom[Point, Naturals]}], Doubled],
				SetTypeTheoryEnvironment["Prelude"] === prelude
			}
		]
	],
	{True, 42, {}, True, True},
	TestID -> "SetTypeTheoryEnvironment-sets-the-environment-of-what-names-none"
]

VerificationTest[
	{
		$TypeTheoryEnvironment === prelude,
		Block[{$TypeTheoryEnvironment = TypeTheoryEnvironment["Constructive"]}, KeyExistsQ[TypeTheoryEnvironment[{TypeTheoryAxiom[Point, Naturals]}], "excludedMiddle"]],
		Block[{$TypeTheoryEnvironment}, Keys[SetTypeTheoryEnvironment[{TypeTheoryAxiom[Point, Naturals]}]] === Append[Keys[prelude], Point]],
		First[SetTypeTheoryEnvironment[42]]
	},
	{True, False, True, "NotAnEnvironment"},
	TestID -> "The-default-environment-is-the-prelude-and-Block-scopes-it"
]

(* a library environment's name stands for it in a Block, as in SetTypeTheoryEnvironment; any other value that is no
   environment leaves the prelude *)
VerificationTest[
	{
		Block[{$TypeTheoryEnvironment = "Constructive"}, KeyExistsQ[TypeTheoryEnvironment[{TypeTheoryAxiom[Point, Naturals]}], "excludedMiddle"]],
		Block[{$TypeTheoryEnvironment = "Integers"}, KeyExistsQ[TypeTheoryEnvironment[{TypeTheoryAxiom[Point, Naturals]}], "integerAdditionCommutativity"]],
		Block[{$TypeTheoryEnvironment = "Classical"}, KeyExistsQ[TypeTheoryEnvironment[{TypeTheoryAxiom[Point, Naturals]}], "excludedMiddle"]]
	},
	{False, True, True},
	TestID -> "A-library-environment-name-stands-for-it-in-a-Block"
]

(* an axiom may name the Wolfram Language function that computes it, as a symbol: it is kept in the record, read back,
   replayed and saved by name, and the kernel never runs it; anything but a symbol is refused *)
VerificationTest[
	With[
		{
			environment = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom["Expressions", TypeUniverse[1]],
				TypeTheoryAxiom["simplify", "Expressions" -> "Expressions", "Implementation" -> Simplify]
			}],
			file = FileNameJoin[{$TemporaryDirectory, "implementation-" <> CreateUUID[] <> ".wxf"}]
		},
		Export[file, environment];
		{
			environment["simplify"],
			Information[TypeTheoryTerm["simplify", environment], "Implementation"],
			Information[TypeTheoryTerm["Expressions", environment], "Implementation"],
			Information[TypeTheoryTerm["simplify", TypeTheoryEnvironment[File[file], "Check" -> True]], "Implementation"],
			Information[TypeTheoryTerm["simplify", TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[environment]]], "Implementation"],
			First[TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[Opaque, TypeUniverse[1], "Implementation" -> Function[x, x]]}]],
			DeleteFile[file]
		}
	],
	{TypeTheoryAxiom["simplify", "Expressions" -> "Expressions", "Implementation" -> Simplify], Simplify, None, Simplify, Simplify, "InvalidOption", Null},
	TestID -> "An-axiom-names-the-function-that-computes-it"
]

(* a declaration holds a sequence, Sequence[a, b], as one term, not as the arguments a and b: one of the type its elements
   give is declared, and one of another type, a forged one, is still rejected *)
VerificationTest[
	With[{wolfram = TypeTheoryEnvironment["Prelude"]},
		{
			Head[TypeTheoryEnvironment[wolfram, {TypeTheoryDefinition[numbers, Typed[Sequence[1, 2], Sequence[NonNegativeIntegers, NonNegativeIntegers]]]}]],
			First[TypeTheoryEnvironment[wolfram, {TypeTheoryDefinition[forged, Typed[Sequence[1, 2], Sequence[NonNegativeIntegers]]]}]],
			First[TypeTheoryEnvironment[wolfram, {TypeTheoryTheorem[forgedTheorem, 1 == 2, Sequence["equalityReflexivity"[1]]]}]]
		}
	],
	{TypeTheoryEnvironment, "TypeMismatch", "TypeMismatch"},
	TestID -> "A-declared-sequence-is-one-term-and-a-forged-one-is-rejected"
]

(* a definition's value is coerced to the type it is given, as 0 to an integer; an environment built on the default takes
   Method; rules of a name of none, or with a setting they do not have, are a Failure, and so is an environment with them *)
VerificationTest[
	{
		MatchQ[TypeTheoryType[Origin, TypeTheoryEnvironment["Integers", {TypeTheoryDefinition[Origin, Typed[0, Integers]]}]], HoldPattern[TypeTheoryTerm[Integers, _]]],
		Head[TypeTheoryEnvironment[{TypeTheoryTheorem[WrongSum, 2 + 2 == 5, "equalityReflexivity"[4]]}, Method -> "Compiled"]],
		First[TypeTheoryRules["NoSuchRules"]],
		First[TypeTheoryRules["MartinLofTypeTheory", "Univalence" -> True]],
		First[TypeTheoryEnvironment[TypeTheoryRules["NoSuchRules"], {}]]
	},
	{True, Failure, "UnknownRules", "InvalidRuleSetting", "UnknownRules"},
	TestID -> "Definitions-coerce-options-pass-and-unknown-rules-fail"
]


(* A proof written as TypeTheoryProof[...] in a list of declarations runs in the environment the list has built so far,
   not in the default environment, which here has a "twice" of its own, n + n + 1, and a "late": a tactic proof about
   the list's "twice", declared before it, is accepted, given with its statement or alone, and the same proof of a false
   statement is refused; a "late" declared after it is not there for its tactics, which fail to elaborate the statement, where the proof run
   in the default environment, which has a "late", reached the kernel, which refused the unknown constant. *)
VerificationTest[
	With[
		{
			twice = TypeTheoryDefinition["twice", Function[{Typed[n, NonNegativeIntegers]}, n + n]],
			late = TypeTheoryDefinition["late", Function[{Typed[n, NonNegativeIntegers]}, n + n]]
		},
		Block[{$TypeTheoryEnvironment = TypeTheoryEnvironment[prelude, {TypeTheoryDefinition["twice", Function[{Typed[n, NonNegativeIntegers]}, n + n + 1]], late}]},
			{
				Head[TypeTheoryEnvironment[prelude, {twice, TypeTheoryTheorem["twiceTwo", "twice"[2] == 4, TypeTheoryProof["twice"[2] == 4, {"Reflexivity"}]]}]],
				Head[TypeTheoryEnvironment[prelude, {twice, TypeTheoryTheorem["twiceTwo", TypeTheoryProof["twice"[2] == 4, {"Reflexivity"}]]}]],
				FailureQ[TypeTheoryEnvironment[prelude, {twice, TypeTheoryTheorem["twiceTwoFive", "twice"[2] == 5, TypeTheoryProof["twice"[2] == 5, {"Reflexivity"}]]}]],
				Replace[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["early", TypeTheoryProof["late"[2] == 4, {"Reflexivity"}]], late}], failure_Failure :> First[failure]]
			}
		]
	],
	{TypeTheoryEnvironment, TypeTheoryEnvironment, True, "ElaborationFailed"},
	TestID -> "A-proof-in-a-list-of-declarations-runs-in-the-environment-built-so-far"
]

(* The reference order is the order in the value, including the domains of binders and all three
   parts of a let. Binder names and the name on a projection are not constant occurrences. *)
VerificationTest[
	With[
		{
			references = WolframInstitute`TypeTheory`Checking`Declarations`Private`termConstantReferences,
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			dependentFunctionType = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType,
			lambdaAbstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
			localDefinition = WolframInstitute`TypeTheory`PackageScope`localDefinition,
			projection = WolframInstitute`TypeTheory`PackageScope`projection,
			cubicalSystem = WolframInstitute`TypeTheory`PackageScope`cubicalSystem
		},
		Module[{domain, argument, letType, letValue, target, spine, binders},
			domain = constantReference[HoldComplete["domain"], {}];
			argument = constantReference[HoldComplete["argument"], {}];
			letType = constantReference[HoldComplete["type"], {}];
			letValue = constantReference[HoldComplete["value"], {}];
			target = constantReference[HoldComplete["target"], {}];
			spine = Nest[Function[tail, Construct[application, tail, argument]], domain, 2048];
			binders = dependentFunctionType[HoldComplete["x"], domain,
				lambdaAbstraction[HoldComplete["y"], argument,
					localDefinition[HoldComplete["z"], letType, letValue,
						projection[HoldComplete["structure"], 1, application[target, domain]]], "Explicit"], "Explicit"];
			{references[binders], references[spine], references[cubicalSystem[{{target, argument}, {target, domain}}]]}
		]
	],
	{
		{HoldComplete["domain"], HoldComplete["argument"], HoldComplete["type"], HoldComplete["value"], HoldComplete["target"]},
		{HoldComplete["domain"], HoldComplete["argument"]},
		{HoldComplete["target"], HoldComplete["argument"], HoldComplete["domain"]}
	},
	TestID -> "Definition-references-keep-first-encounter-order-through-binders-lets-projections-and-deep-applications"
]

(* A shared subtree can occur on either side of the change to the explicit stack. The names
   from the first visit keep their places, and a new walk starts with both sets empty. *)
VerificationTest[
	With[
		{
			references = WolframInstitute`TypeTheory`Checking`Declarations`Private`termConstantReferences,
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			projection = WolframInstitute`TypeTheory`PackageScope`projection,
			cubicalSystem = WolframInstitute`TypeTheory`PackageScope`cubicalSystem
		},
		Module[{shared, early, late, nested, compare},
			early = constantReference[HoldComplete["early"], {}];
			late = constantReference[HoldComplete["late"], {}];
			shared = application[constantReference[HoldComplete["first"], {}], constantReference[HoldComplete["second"], {}]];
			nested[term_, count_] := Nest[Function[child, Construct[projection, HoldComplete["ignored"], 1, child]], term, count];
			compare[count_] := With[{path = nested[cubicalSystem[{{early, shared}, {late, shared}}], count]},
				{
					references[application[shared, path]],
					references[application[path, shared]],
					references[shared]
				}
			];
			compare /@ {30, 31, 32}
		]
	],
	ConstantArray[{
		{HoldComplete["first"], HoldComplete["second"], HoldComplete["early"], HoldComplete["late"]},
		{HoldComplete["early"], HoldComplete["first"], HoldComplete["second"], HoldComplete["late"]},
		{HoldComplete["first"], HoldComplete["second"]}
	}, 3],
	TestID -> "Shared-definition-references-keep-their-order-across-the-stack-boundary-in-either-direction"
]

(* deep shared-DAG core terms (2^40 tree nodes, 41 DAG nodes) compute exact definition heights in both deferred
   (coreRecordOf) and non-deferred (definitionHeight) paths, including cubicalSystem branches, and reject undeclared
   universe parameters in bare sorts, compound levels and constant references without expanding the DAG *)
VerificationTest[
	With[
		{
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			universeSort = WolframInstitute`TypeTheory`PackageScope`universeSort,
			cubicalSystem = WolframInstitute`TypeTheory`PackageScope`cubicalSystem,
			levelParameter = WolframInstitute`TypeTheory`PackageScope`levelParameter,
			levelSuccessor = WolframInstitute`TypeTheory`PackageScope`levelSuccessor,
			constantRecord = WolframInstitute`TypeTheory`PackageScope`constantRecord,
			checkUniverseParameters = WolframInstitute`TypeTheory`PackageScope`checkUniverseParameters,
			catchKernelFailure = WolframInstitute`TypeTheory`PackageScope`catchKernelFailure,
			deferredDeclarations = WolframInstitute`TypeTheory`Checking`Declarations`Private`deferredDeclarations,
			definitionHeight = WolframInstitute`TypeTheory`Checking`Declarations`Private`definitionHeight,
			base = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom["combine", NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
				TypeTheoryDefinition["baseZero", Typed[0, NonNegativeIntegers]],
				TypeTheoryDefinition["baseOne", Typed["baseZero", NonNegativeIntegers]]
			}]
		},
		With[
			{
				combineRef = constantReference[HoldComplete["combine"], {}],
				baseOneRef = constantReference[HoldComplete["baseOne"], {}],
				natRef = constantReference[HoldComplete[NonNegativeIntegers], {}],
				diamond = Function[{op, leaf}, Nest[Function[t, Construct[application, Construct[application, op, t], t]], leaf, 40]]
			},
			With[
				{
					dagValue = diamond[combineRef, baseOneRef],
					dagValue2 = diamond[combineRef, constantReference[HoldComplete["dagDef"], {}]],
					cubicalDagValue = diamond[combineRef, Construct[cubicalSystem, {{baseOneRef, baseOneRef}}]],
					bareLevelDag = diamond[combineRef, universeSort[levelParameter[HoldComplete["u"]]]],
					compoundLevelDag = diamond[combineRef, universeSort[levelSuccessor[levelParameter[HoldComplete["u"]], 1]]],
					constLevelDag = diamond[combineRef, constantReference[HoldComplete["poly"], {levelParameter[HoldComplete["u"]]}]]
				},
				With[
					{
						deferredEnv = Block[{WolframInstitute`TypeTheory`PackageScope`$deferKernelChecks = True},
							deferredDeclarations[base, {
								TypeTheoryDefinition["dagDef", Typed[dagValue, natRef], "UniverseParameters" -> {}],
								TypeTheoryDefinition["dagDef2", Typed[dagValue2, natRef], "UniverseParameters" -> {}]
							}]
						]
					},
					{
						definitionHeight[base, dagValue],
						constantRecord[deferredEnv, HoldComplete["dagDef"]]["Height"],
						constantRecord[deferredEnv, HoldComplete["dagDef2"]]["Height"],
						definitionHeight[base, cubicalDagValue],
						First @ catchKernelFailure[checkUniverseParameters[HoldComplete["badBare"], {}, {bareLevelDag}]],
						First @ catchKernelFailure[checkUniverseParameters[HoldComplete["badCompound"], {}, {compoundLevelDag}]],
						First @ catchKernelFailure[checkUniverseParameters[HoldComplete["badConst"], {}, {constLevelDag}]],
						catchKernelFailure[checkUniverseParameters[HoldComplete["okAll"], {HoldComplete["u"]}, {bareLevelDag, compoundLevelDag, constLevelDag}]]
					}
				]
			]
		]
	],
	{3, 3, 4, 3, "UndeclaredUniverseParameter", "UndeclaredUniverseParameter", "UndeclaredUniverseParameter", Null},
	TestID -> "Deep-shared-DAG-definitions-compute-height-and-check-universe-parameters-without-expanding"
]

(* the compiled path keeps no rule around the declarations, whose list goes into compiledDeclarations' right-hand side: a
   definition whose value is a DAG of 2^40 leaves in forty nodes is checked at once, where the rules there were renamed
   after a walk of the declarations as a tree, after the compiled kernel had checked them; a wrong one is still refused *)
VerificationTest[
	With[
		{
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			catchKernelFailure = WolframInstitute`TypeTheory`PackageScope`catchKernelFailure,
			compiledDeclarations = WolframInstitute`TypeTheory`PackageScope`compiledDeclarations,
			base = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom["combine", NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
				TypeTheoryDefinition["baseZero", Typed[0, NonNegativeIntegers]]
			}]
		},
		With[
			{
				combineRef = constantReference[HoldComplete["combine"], {}],
				baseZeroRef = constantReference[HoldComplete["baseZero"], {}],
				natRef = constantReference[HoldComplete[NonNegativeIntegers], {}],
				booleanRef = constantReference[HoldComplete[Booleans], {}],
				diamond = Function[{op, leaf}, Nest[Function[t, Construct[application, Construct[application, op, t], t]], leaf, 40]]
			},
			With[{dagValue = diamond[combineRef, baseZeroRef]},
				{
					TimeConstrained[Head[catchKernelFailure[compiledDeclarations[base, {TypeTheoryDefinition["compiledDag", Typed[dagValue, natRef], "UniverseParameters" -> {}]}]]], 60, "timed out"],
					TimeConstrained[Head[catchKernelFailure[compiledDeclarations[base, {TypeTheoryDefinition["forgedDag", Typed[dagValue, booleanRef], "UniverseParameters" -> {}]}]]], 60, "timed out"]
				}
			]
		]
	],
	{TypeTheoryEnvironment, Failure},
	TestID -> "The-compiled-path-checks-a-DAG-of-2^40-leaves-without-walking-it"
]

(* the symbolic path, the one taken without the compiled kernel's library, refuses the forged DAG as soon: its message
   shows the term, a tree of 2^41 nodes, as a Skeleton, where reading it back took longer than any test waits *)
VerificationTest[
	With[
		{
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			catchKernelFailure = WolframInstitute`TypeTheory`PackageScope`catchKernelFailure,
			addDeclaration = WolframInstitute`TypeTheory`PackageScope`addDeclaration,
			base = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom["combine", NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
				TypeTheoryDefinition["baseZero", Typed[0, NonNegativeIntegers]]
			}]
		},
		With[
			{
				combineRef = constantReference[HoldComplete["combine"], {}],
				baseZeroRef = constantReference[HoldComplete["baseZero"], {}],
				booleanRef = constantReference[HoldComplete[Booleans], {}],
				diamond = Function[{op, leaf}, Nest[Function[t, Construct[application, Construct[application, op, t], t]], leaf, 40]]
			},
			With[{dagValue = diamond[combineRef, baseZeroRef]},
				TimeConstrained[
					Replace[
						catchKernelFailure[Fold[addDeclaration, base, {TypeTheoryDefinition["forgedDag", Typed[dagValue, booleanRef], "UniverseParameters" -> {}]}]],
						failure_Failure :> {failure["Tag"], Count[failure["MessageParameters"], _Skeleton]}
					],
					60,
					"timed out"
				]
			]
		]
	],
	{"TypeMismatch", 1},
	TestID -> "The-symbolic-path-refuses-a-DAG-of-2^40-leaves-without-reading-it-back"
]

(* A theorem keeps the tactics its proof ran, as data that checking never reads, as it keeps its annotation: given a
   TypeTheoryProof, alone or after its statement, it records proof["Tactics"], which prove the statement again; given a
   term, none. Tactics change no verdict: a forged proof is refused with them as without, and a proof is accepted with
   tactics that never ran. The declarations read back keep them. *)
VerificationTest[
	With[
		{
			theorems = TypeTheoryEnvironment[prelude, {
				TypeTheoryTheorem["zeroRight", TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], {"Introduce"[n], "Ring"}]],
				TypeTheoryTheorem["zeroRightStated", ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], {"Introduce"[n], "Ring"}]],
				TypeTheoryTheorem["oneIsOne", 1 == 1, "equalityReflexivity"[1]],
				TypeTheoryTheorem["oneIsOneTagged", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {"Ring"}]
			}]
		},
		{
			theorems["zeroRight"]["Tactics"],
			theorems["zeroRightStated"]["Tactics"] === theorems["zeroRight"]["Tactics"],
			theorems["oneIsOne"]["Tactics"],
			theorems["oneIsOneTagged"]["Tactics"],
			Information[theorems["zeroRight"], "Tactics"] === theorems["zeroRight"]["Tactics"],
			TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], theorems["zeroRight"]["Tactics"]]["Goals"],
			TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[theorems]]["zeroRight"]["Tactics"] === theorems["zeroRight"]["Tactics"],
			First[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["forged", 1 == 2, "equalityReflexivity"[1], "Tactics" -> {"Ring"}]}]],
			First[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["forged", 1 == 2, "equalityReflexivity"[1]]}]]
		}
	],
	{{TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Ring"]}, True, {}, {TypeTheoryTactic["Ring"]}, True, {}, True, "TypeMismatch", "TypeMismatch"},
	TestID -> "A-theorem-keeps-the-tactics-of-its-proof-as-data-checking-never-reads"
]

(* Tactics given by hand are kept as TypeTheoryTactic objects, which hold their arguments, so reading them back
   evaluates nothing; a value that is no tactic is refused *)
sideEffects = 0
sideEffect := (sideEffects++; 0)

VerificationTest[
	{
		TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["tagged", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {"Introduce"[n], "Exact"[sideEffect], "Ring"}]}]["tagged"]["Tactics"],
		sideEffects,
		First[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["badTactics", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {1}]}]]
	},
	{{TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Exact", sideEffect], TypeTheoryTactic["Ring"]}, 0, "InvalidOption"},
	TestID -> "Tactics-given-by-hand-hold-their-arguments"
]

(* A step copied from a notebook has its arguments on the name. The option keeps the same record for it as for the two
   other forms, given directly, declared again from Normal, and read from either kind of file, and evaluates none of them. *)
VerificationTest[
	Module[{dir = CreateDirectory[], calls = 0, argument, environment, forms, again, reloaded, results},
		argument := (calls++; 0);
		environment = TypeTheoryEnvironment[prelude, {
			TypeTheoryTheorem["onName", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {TypeTheoryTactic["Introduce"[n]], TypeTheoryTactic["Exact"[argument]], TypeTheoryTactic["Rewrite"[h, "At" -> argument]], TypeTheoryTactic["Ring"[]]}],
			TypeTheoryTheorem["separate", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Exact", argument], TypeTheoryTactic["Rewrite", h, "At" -> argument], TypeTheoryTactic["Ring"]}],
			TypeTheoryTheorem["bare", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {"Introduce"[n], "Exact"[argument], "Rewrite"[h, "At" -> argument], "Ring"}]
		}];
		forms = Function[loaded, Map[Function[name, loaded[name]["Tactics"]], {"onName", "separate", "bare"}]];
		again = TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[environment]];
		reloaded = Map[
			Function[name, With[{file = FileNameJoin[{dir, name}]}, Export[file, environment]; TypeTheoryEnvironment[File[file]]]],
			{"tactics.wxf", "tactics.tte"}
		];
		results = Block[{n = 8, h = 9},
			{
				Map[Function[step, step["Name"]], First[forms[environment]]],
				Map[Function[step, step["Arguments"]], First[forms[environment]]] ===
					{HoldComplete[n], HoldComplete[argument], HoldComplete[h, "At" -> argument], HoldComplete[]},
				Map[Function[loaded, SameQ @@ forms[loaded] && forms[loaded] === forms[environment]], {environment, again, Splice[reloaded]}],
				calls
			}
		];
		DeleteDirectory[dir, DeleteContents -> True];
		results
	],
	{{"Introduce", "Exact", "Rewrite", "Ring"}, True, {True, True, True, True}, 0},
	TestID -> "Tactics-with-their-arguments-on-the-name-are-kept-as-the-other-forms-are"
]

(* The option takes built-in steps only: no function, no name that is not an atomic string, nothing after a name that has
   its arguments, and no second pair of brackets. Nothing in a value it refuses is evaluated. *)
VerificationTest[
	Module[{calls = 0, argument, operator, refused},
		argument := (calls++; 0);
		operator[_] := (calls++; TypeTheoryTactic["Reflexivity"]);
		refused = Function[tactics,
			First[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["refusedTactics", 1 == 1, "equalityReflexivity"[1], "Tactics" -> {tactics}]}]],
			HoldAllComplete
		];
		{
			refused[TypeTheoryTactic[operator]],
			refused[TypeTheoryTactic[operator[argument]]],
			refused[TypeTheoryTactic[Function[proof, argument]]],
			refused[TypeTheoryTactic[String[argument][n]]],
			refused[TypeTheoryTactic[1[n]]],
			refused[TypeTheoryTactic[Automatic[n]]],
			refused[TypeTheoryTactic["Introduce"[n], argument]],
			refused[TypeTheoryTactic["Introduce"[n][argument]]],
			calls
		}
	],
	{Splice[ConstantArray["InvalidOption", 8]], 0},
	TestID -> "Tactics-that-are-no-built-in-steps-are-refused-unevaluated"
]

(* The steps are data that checking never reads, in this form too *)
VerificationTest[
	First[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["forged", 1 == 2, "equalityReflexivity"[1], "Tactics" -> {TypeTheoryTactic["Exact"["equalityReflexivity"[1]]]}]}]],
	"TypeMismatch",
	TestID -> "Tactics-with-their-arguments-on-the-name-do-not-admit-a-forged-theorem"
]
