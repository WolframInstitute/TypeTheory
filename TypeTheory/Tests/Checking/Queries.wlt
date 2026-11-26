(* ::Package:: *)

(* Tests for Checking/Queries.wl: the questions about terms, environments as associations, and checking
   a whole environment again from scratch, which catches records changed by hand. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

constantReference = Symbol["WolframInstitute`TypeTheory`PackageScope`constantReference"]
boundVariable = Symbol["WolframInstitute`TypeTheory`PackageScope`boundVariable"]
naturalLiteral = Symbol["WolframInstitute`TypeTheory`PackageScope`naturalLiteral"]

(* the composite heads hold their parts, so a term written here is built from its parts computed first *)
application[parts___] := Construct[Symbol["WolframInstitute`TypeTheory`PackageScope`application"], parts]
lambdaAbstraction[parts___] := Construct[Symbol["WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction"], parts]
dependentFunctionType[parts___] := Construct[Symbol["WolframInstitute`TypeTheory`PackageScope`dependentFunctionType"], parts]
localDefinition[parts___] := Construct[Symbol["WolframInstitute`TypeTheory`PackageScope`localDefinition"], parts]

natural = constantReference[HoldComplete[NonNegativeIntegers], {}]
firstProjection = lambdaAbstraction[HoldComplete[m], natural, lambdaAbstraction[HoldComplete[n], natural, boundVariable[1], "Explicit"], "Explicit"]

(* a copy of the environment's store with one record changed by hand *)
forge[TypeTheoryEnvironment[store_Symbol], name_HoldComplete, change_] := Module[{copy},
	DownValues[copy] = DownValues[store] /. store -> copy;
	copy["Records"] = MapAt[change, copy["Records"], Key[name]];
	TypeTheoryEnvironment[copy]
]


VerificationTest[
	TypeTheoryType[TypeTheoryTerm["andIntroduction", prelude]],
	With[{a = WolframInstitute`TypeTheory`Library`Prelude`Private`a, b = WolframInstitute`TypeTheory`Library`Prelude`Private`b},
		TypeTheoryTerm[
			ForAll[{TypedImplicit[a, TypeUniverse[0]], TypedImplicit[b, TypeUniverse[0]]}, Implies[a, Implies[b, a && b]]],
			prelude
		]
	],
	TestID -> "A-constant-has-its-declared-type"
]

VerificationTest[
	TypeTheoryType[TypeTheoryTerm[2 + 3], prelude],
	TypeTheoryTerm[NonNegativeIntegers, prelude],
	TestID -> "TypeTheoryType-takes-an-environment"
]

VerificationTest[
	PacletSymbol["WolframInstitute/TypeTheory", "TypeTheoryType"][
		PacletSymbol["WolframInstitute/TypeTheory", "TypeTheoryTerm"][PacletSymbol["WolframInstitute/TypeTheory", "NaturalNumberPredecessor"][3], prelude]],
	TypeTheoryTerm[NonNegativeIntegers, prelude],
	TestID -> "TypeTheoryType-takes-a-term-written-with-PacletSymbol"
]

VerificationTest[
	With[{sum = TypeTheoryTerm[2 + 3, prelude]}, TypeTheoryType[sum]],
	TypeTheoryTerm[NonNegativeIntegers, prelude],
	TestID -> "TypeTheoryType-takes-a-term-in-a-variable"
]

VerificationTest[
	FailureQ[TypeTheoryType[TypeTheoryTerm[1 + True, prelude]]],
	True,
	TestID -> "TypeTheoryType-of-an-ill-typed-term-is-a-Failure"
]

(* TypeTheoryType holds its argument: an expression is a term without a TypeTheoryTerm around it *)
VerificationTest[
	Block[{$TypeTheoryEnvironment = prelude},
		{
			TypeTheoryType[2 + 3],
			TypeTheoryType[2 + 3, prelude],
			TypeTheoryType[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]],
			Module[{sum = TypeTheoryTerm[2 + 3, prelude]}, TypeTheoryType[sum]],
			With[{terms = {TypeTheoryTerm[1 + 1 == 2, prelude]}}, TypeTheoryType[Evaluate[First[terms]]]],
			TypeTheoryCheck[TypeTheoryTerm[2 + 3, prelude]]
		}
	],
	{
		TypeTheoryTerm[NonNegativeIntegers, prelude], TypeTheoryTerm[NonNegativeIntegers, prelude], TypeTheoryTerm[TypeUniverse[0], prelude],
		TypeTheoryTerm[NonNegativeIntegers, prelude], TypeTheoryTerm[TypeUniverse[0], prelude], TypeTheoryTerm[NonNegativeIntegers, prelude]
	},
	TestID -> "TypeTheoryType-takes-an-expression-held-and-TypeTheoryCheck-of-a-term-calls-it"
]

VerificationTest[
	With[{wolfram = TypeTheoryEnvironment["Prelude"]}, TypeTheoryType[Sequence[1, Typed[2, Expressions]], wolfram] === TypeTheoryTerm[Sequence[NonNegativeIntegers, Expressions], wolfram]],
	True,
	TestID -> "TypeTheoryType-holds-a-sequence-whole"
]

VerificationTest[
	{
		MatchQ[TypeTheoryCheck[TypeTheoryTerm["equalityReflexivity"[4], prelude], TypeTheoryTerm[2 + 2 == 4]], _Success],
		First @ TypeTheoryCheck[TypeTheoryTerm["equalityReflexivity"[4], prelude], TypeTheoryTerm[2 + 2 == 5]]
	},
	{True, "TypeMismatch"},
	TestID -> "TypeTheoryCheck-checks-a-term-against-a-type"
]

VerificationTest[
	First @ TypeTheoryCheck[TypeTheoryTerm[True, prelude], TypeTheoryTerm[TypeUniverse[0], Append[prelude, TypeTheoryAxiom[Extra, True]]]],
	"DifferentEnvironments",
	TestID -> "Two-terms-must-share-their-environment"
]

VerificationTest[
	DefinitionallyEqualQ[TypeTheoryTerm[True, prelude], TypeTheoryTerm[NotATerm, prelude]],
	False,
	TestID -> "DefinitionallyEqualQ-answers-False-for-a-term-that-does-not-check"
]

VerificationTest[
	Head /@ {TypeTheoryCheck[3], WeakHeadNormalForm[3], DefinitionallyEqualQ[1, 2]},
	{TypeTheoryCheck, WeakHeadNormalForm, DefinitionallyEqualQ},
	TestID -> "Arguments-that-are-not-terms-stay-unevaluated"
]


(* === environments as associations === *)

VerificationTest[
	{Length[prelude], Take[Keys[prelude], 3], KeyExistsQ[prelude, Plus], KeyExistsQ[prelude, Divide]},
	{275, {True, "trueIntroduction", InductiveRecursor[True]}, True, False},
	TestID -> "Keys-Length-and-KeyExistsQ"
]

VerificationTest[
	{prelude["successor"] === prelude[NonNegativeIntegers], Head[prelude[Plus]], prelude[Divide]},
	{True, TypeTheoryDefinition, Missing["KeyAbsent", Divide]},
	TestID -> "Indexing-gives-the-declaration-of-a-constant"
]

VerificationTest[
	{Information[prelude, "Kinds"], Information[prelude, "Axioms"], Information[prelude, "NaturalNumbers"]},
	{
		<|"InductiveType" -> 28, "Constructor" -> 42, "Recursor" -> 29, "Definition" -> 96, "Quotient" -> 4, "Theorem" -> 72, "Axiom" -> 4|>,
		{"propositionalExtensionality", "quotientSoundness", "choice", ExpressionEvaluate},
		<|"Type" -> NonNegativeIntegers, "Zero" -> "zero", "Successor" -> "successor", "Operations" -> <|"Addition" -> Plus, "Subtraction" -> Subtract, "Multiplication" -> Times, "Power" -> Power, "Equal" -> "equal", "LessEqual" -> "lessEqual"|>|>
	},
	TestID -> "Information-about-an-environment"
]

VerificationTest[
	With[{rebuilt = TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[prelude]]}, {Keys[rebuilt] === Keys[prelude], MatchQ[TypeTheoryCheck[rebuilt], _Success]}],
	{True, True},
	TestID -> "Normal-gives-the-declarations-to-rebuild-an-environment-from"
]


(* === checking an environment === *)

VerificationTest[
	MatchQ[TypeTheoryCheck[prelude], _Success],
	True,
	TestID -> "The-prelude-checks-from-scratch"
]

VerificationTest[
	First @ TypeTheoryCheck[forge[prelude, HoldComplete["falseElimination"], Function[record, Association[record, "Type" -> constantReference[HoldComplete[False], {}]]]]],
	"TypeMismatch",
	TestID -> "A-forged-theorem-statement-is-caught"
]

VerificationTest[
	First @ TypeTheoryCheck[forge[prelude, HoldComplete[InductiveRecursor[Or]], Function[record, Association[record, "EliminationUniverse" -> True]]]],
	"DeclarationMismatch",
	TestID -> "A-forged-recursor-is-caught"
]

(* addition forged as the first projection, with the height of that value: well typed, and trusted on
   literals, so a theorem about it catches it *)
VerificationTest[
	First @ TypeTheoryCheck[forge[prelude, HoldComplete[Plus], Function[record, Association[record, {"Value" -> firstProjection, "Height" -> 1}]]]],
	"InvalidNaturalNumberOperation",
	TestID -> "A-forged-addition-is-caught"
]

(* the abbreviation hint is the kernel's to give, to projection functions: one forged on addition, which projects
   nothing, does not come out of checking its declaration again *)
VerificationTest[
	First @ TypeTheoryCheck[forge[prelude, HoldComplete[Plus], Function[record, Association[record, "Hint" -> "Abbreviation"]]]],
	"DeclarationMismatch",
	TestID -> "A-forged-abbreviation-hint-is-caught"
]

(* An application's arguments are checked along its spine, each against its binder's domain with the arguments
   before it put in: "equalitySymmetry" with x = 1 and y = 2 needs a proof of 1 == 2, and gets one of 1 == 1. A
   spine with more arguments than its function's type has binders, even after reducing it, applies a value that
   is no function. *)
VerificationTest[
	{
		First @ TypeTheoryCheck[forge[prelude, HoldComplete["additionZeroLeft"], Function[record, Association[record, "Value" -> Fold[application, constantReference[HoldComplete["equalitySymmetry"], {1}], {
			natural,
			naturalLiteral[1],
			naturalLiteral[2],
			application[application[constantReference[HoldComplete["equalityReflexivity"], {1}], natural], naturalLiteral[1]]
		}]]]]],
		First @ TypeTheoryCheck[forge[prelude, HoldComplete["additionZeroLeft"], Function[record, Association[record, "Value" -> Fold[application, constantReference[HoldComplete["successor"], {}], {naturalLiteral[1], naturalLiteral[2]}]]]]]
	},
	{"TypeMismatch", "FunctionExpected"},
	TestID -> "A-forged-argument-is-caught-against-the-domain-its-earlier-arguments-give"
]

(* a binder whose domain is no type, as zero, which elaboration refuses before the kernel sees it, is refused by the
   kernel itself in a forged record: in the value, a function of an argument in zero, and in the type, a product over
   zero *)
VerificationTest[
	With[{zero = constantReference[HoldComplete["zero"], {}]},
		{
			First @ TypeTheoryCheck[forge[prelude, HoldComplete[Plus], Function[record, Association[record, {
				"Value" -> lambdaAbstraction[HoldComplete[m], natural, lambdaAbstraction[HoldComplete[n], natural, application[lambdaAbstraction[HoldComplete[x], zero, zero, "Explicit"], zero], "Explicit"], "Explicit"],
				"Height" -> 1
			}]]]],
			First @ TypeTheoryCheck[forge[prelude, HoldComplete[Plus], Function[record, Association[record, {
				"Type" -> dependentFunctionType[HoldComplete[m], zero, dependentFunctionType[HoldComplete[n], natural, natural, "Explicit"], "Explicit"]
			}]]]]
		}
	],
	{"TypeExpected", "TypeExpected"},
	TestID -> "A-forged-binder-whose-domain-is-no-type-is-caught"
]

(* Inside a check, proof irrelevance compares two proofs by propositions inferred without checking the proofs.
   h of ForAll[{Typed[m, NonNegativeIntegers]}, True] applied to a proof is ill typed, yet
   inferred so it is a proof of True, which irrelevance finds equal to h[0]. Each forged proof of "additionZeroLeft"
   below is its own proof under a redex that binds such an h and reaches h["trueIntroduction"] only through that
   comparison: as an argument, as a function's domain, and as a local definition's value. The statement is kept,
   so no later declaration fails in its place, and the theorem's own check catches each one. *)
VerificationTest[
	With[
		{
			true = constantReference[HoldComplete[True], {}],
			trivial = constantReference[HoldComplete["trueIntroduction"], {}],
			equal = Function[{x, y}, Fold[application, constantReference[HoldComplete[Equal], {0}], {constantReference[HoldComplete[True], {}], x, y}]],
			reflexivity = Function[x, Fold[application, constantReference[HoldComplete["equalityReflexivity"], {0}], {constantReference[HoldComplete[True], {}], x}]],
			family = dependentFunctionType[HoldComplete[m], natural, constantReference[HoldComplete[True], {}], "Explicit"]
		},
		(* Function[{Typed[n, NonNegativeIntegers]}, Function[{Typed[h, family]}, inner][Function[{Typed[m, NonNegativeIntegers]}, "trueIntroduction"]] *)
		With[
			{
				forgedProof = Function[inner, Function[record, Association[record, "Value" -> lambdaAbstraction[HoldComplete[n], natural, application[
					lambdaAbstraction[HoldComplete[h], family, inner[record["Value"]], "Explicit"],
					lambdaAbstraction[HoldComplete[m], natural, trivial, "Explicit"]
				], "Explicit"]]]]
			},
			First @ TypeTheoryCheck[forge[prelude, HoldComplete["additionZeroLeft"], forgedProof[#]]]& /@ {
				Function[proof, application[
					lambdaAbstraction[HoldComplete[e], equal[application[boundVariable[0], naturalLiteral[0]], application[boundVariable[0], naturalLiteral[0]]], application[proof, boundVariable[2]], "Explicit"],
					reflexivity[application[boundVariable[0], trivial]]
				]],
				Function[proof, application[
					lambdaAbstraction[HoldComplete[e], equal[application[boundVariable[0], trivial], application[boundVariable[0], naturalLiteral[0]]], application[proof, boundVariable[2]], "Explicit"],
					reflexivity[application[boundVariable[0], naturalLiteral[0]]]
				]],
				Function[proof, localDefinition[HoldComplete[y], true, application[boundVariable[0], trivial], application[
					lambdaAbstraction[HoldComplete[e], equal[boundVariable[0], application[boundVariable[1], naturalLiteral[0]]], application[proof, boundVariable[3]], "Explicit"],
					reflexivity[application[boundVariable[1], naturalLiteral[0]]]
				]]]
			}
		]
	],
	{"TypeMismatch", "TypeMismatch", "TypeMismatch"},
	TestID -> "An-ill-typed-proof-reached-only-through-proof-irrelevance-is-caught-by-its-declaration"
]

(* an opaque definition never unfolds, but its value is checked as a definition's *)
VerificationTest[
	With[
		{
			secret = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
				TypeTheoryInductiveType[Truth, TypeUniverse[1], {Yes -> Truth, No -> Truth}],
				TypeTheoryDefinition[Secret, Typed[Yes, Truth], "Opaque" -> True]
			}]
		},
		{
			Normal[secret][[-1]],
			MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[secret]]], _Success],
			First @ TypeTheoryCheck[forge[secret, HoldComplete[Secret], Function[record, Association[record, "Value" -> constantReference[HoldComplete[Truth], {}]]]]]
		}
	],
	{TypeTheoryDefinition[Secret, Typed[Yes, Truth], "Opaque" -> True], True, "TypeMismatch"},
	TestID -> "An-opaque-definition-comes-back-from-Normal-and-a-forged-value-is-caught"
]

(* the height of a definition decides which of two unfolds first; checking the environment again gives it again *)
VerificationTest[
	With[
		{
			flips = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
				TypeTheoryInductiveType[Truth, TypeUniverse[1], {Yes -> Truth, No -> Truth}],
				TypeTheoryDefinition[Flip, Function[{Typed[t, Truth]}, InductiveRecursor[Truth][Function[{Typed[s, Truth]}, Truth], No, Yes, t]]],
				TypeTheoryDefinition[FlipTwice, Function[{Typed[t, Truth]}, Flip[Flip[t]]]]
			}]
		},
		{
			First[flips]["Records"][HoldComplete[Flip]]["Height"],
			First[flips]["Records"][HoldComplete[FlipTwice]]["Height"],
			First @ TypeTheoryCheck[forge[flips, HoldComplete[FlipTwice], Function[record, Association[record, "Height" -> 1]]]]
		}
	],
	{1, 2, "DeclarationMismatch"},
	TestID -> "A-definition-is-higher-than-those-it-is-defined-by-and-a-forged-height-is-caught"
]

VerificationTest[
	{
		TypeTheoryAxiomClosure[TypeTheoryTerm["excludedMiddle"]],
		TypeTheoryAxiomClosure[TypeTheoryTerm["equalitySymmetry"]],
		TypeTheoryAxiomClosure[TypeTheoryTerm[True]]
	},
	{<|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|>, <||>, <||>},
	TestID -> "The-axiom-closure-of-excluded-middle-is-the-three-classical-axioms"
]

(* a proof's term reads back without the implicit arguments elaboration can find from its statement, and not without it:
   the closure of the proof itself is of its own core term *)
VerificationTest[
	With[{decided = TypeTheoryProof[2 + 2 == 4, {TypeTheoryTactic["Decide"]}]},
		{TypeTheoryAxiomClosure[decided], FailureQ[TypeTheoryAxiomClosure[decided["Term"]]], First @ TypeTheoryAxiomClosure[TypeTheoryProof[2 + 2 == 4]]}
	],
	{<||>, True, "ProofIncomplete"},
	TestID -> "The-axiom-closure-of-a-finished-proof-is-of-its-own-term"
]

VerificationTest[
	With[{signed = TypeTheoryEnvironment[{TypeTheoryAxiom[Origin, Naturals], TypeTheoryAxiom[OriginPositive, 0 < Origin]}]},
		{
			TypeTheoryAxiomClosure[TypeTheoryTerm[Origin + 1, signed]],
			TypeTheoryAxiomClosure[TypeTheoryTerm[OriginPositive, signed]],
			Information[TypeTheoryTerm[OriginPositive, signed], "AxiomClosure"] === TypeTheoryAxiomClosure[TypeTheoryTerm[OriginPositive, signed]],
			Information[TypeTheoryTerm[2 + Origin, signed], "Constants"]
		}
	],
	{<|Origin -> "Signature"|>, <|OriginPositive -> "Proposition", Origin -> "Signature"|>, True, {Plus, Origin, NonNegativeIntegers}},
	TestID -> "An-axiom-of-a-type-is-a-signature-and-an-axiom-of-a-proposition-a-proposition"
]

VerificationTest[
	With[{closure = TypeTheoryAxiomClosure[TypeTheoryTerm["circleInduction", TypeTheoryEnvironment["HomotopyTypeTheory"]]]},
		{closure["circleInductionBase"], closure["circleInduction"]}
	],
	{"RewriteRule", "Signature"},
	TestID -> "The-axiom-closure-lists-the-rewrite-rules-of-a-constant-reached"
]

VerificationTest[
	With[{rationals = TypeTheoryEnvironment["Rationals"]},
		Union @@ Map[Function[name, Keys[TypeTheoryAxiomClosure[TypeTheoryTerm[name, rationals]]]], Keys[rationals]]
	],
	{"choice", "propositionalExtensionality", "quotientSoundness", ExpressionEvaluate},
	TestID -> "Every-constant-of-the-rationals-rests-on-the-three-classical-axioms-at-most"
]

VerificationTest[
	{
		Information[TypeTheoryTerm[TwoPlusTwo, TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]], "Constants"],
		Information[TypeTheoryTerm[ForAll[{Typed[n, Naturals]}, n + 0 == n]], "Constants"]
	},
	{{Equal, NonNegativeIntegers, Plus, "equalityReflexivity"}, {NonNegativeIntegers, Equal, Plus}},
	TestID -> "The-constants-of-a-constant-are-those-of-its-type-and-value"
]

(* the natural-deduction derivation of a proof of propositional logic: the functions of its propositions bind the atoms, a
   constant applied to them, as "excludedMiddle"[a], is an open assumption, and a proof of anything else is untranslatable *)
rules[tree_] := Cases[tree, TypeTheoryProofTree[rule_String, __] :> rule, {0, Infinity}]

VerificationTest[
	With[
		{
			k = TypeTheoryProofTree[TypeTheoryTerm[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[x, a], Typed[y, b]}, x], prelude]],
			swap = Information[TypeTheoryTerm[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[h, And[a, b]]}, "andIntroduction"["andEliminationRight"[h], "andEliminationLeft"[h]]], prelude], "ProofTree"]
		},
		{
			k[[1]], k[[2]] === TypeTheoryTerm[Implies[a, Implies[b, a]], prelude], rules[k],
			swap[[1]], swap[[2]] === TypeTheoryTerm[Implies[And[a, b], And[b, a]], prelude], rules[swap]
		}
	],
	{
		"ImpliesIntro", True, {"Assumption", "ImpliesIntro", "ImpliesIntro"},
		"ImpliesIntro", True, {"Assumption", "AndElim", "Assumption", "AndElim", "AndIntro", "ImpliesIntro"}
	},
	TestID -> "A-proof-of-propositional-logic-gives-its-natural-deduction-tree"
]

VerificationTest[
	With[
		{
			peirce = Information[
				TypeTheoryTerm[
					Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[f, Implies[Implies[a, b], a]]},
						InductiveRecursor[Or][
							Function[{Typed[t, Or[a, Not[a]]]}, a],
							Function[{Typed[x, a]}, x],
							Function[{Typed[n, Not[a]]}, f[Function[{Typed[y, a]}, "falseElimination"[n[y]]]]],
							"excludedMiddle"[a]
						]
					],
					prelude
				],
				"ProofTree"
			]
		},
		{
			rules[peirce],
			MemberQ[Cases[peirce, TypeTheoryProofTree["Assumption", claim_, {}] :> claim, {0, Infinity}], TypeTheoryTerm[Or[a, Not[a]], prelude]],
			MatchQ[ToBoxes[peirce], InterpretationBox[_, _TypeTheoryProofTree]] && ! FreeQ[First[ToBoxes[peirce]], FractionBox] && ! FreeQ[First[ToBoxes[peirce]], StyleBox["\[Or]E", ___]],
			(* the bars of its inferences, which the front end must not break over lines as fractions *)
			Union[Cases[First[ToBoxes[peirce]], FractionBox[_, _, options___] :> {options}, Infinity]]
		}
	],
	{
		{"Assumption", "Assumption", "Assumption", "Assumption", "Assumption", "ImpliesElim", "FalseElim", "ImpliesIntro", "ImpliesElim", "OrElim", "ImpliesIntro"},
		True,
		True,
		{{MultilineFunction -> None}}
	},
	TestID -> "Peirce's-law-by-excluded-middle-has-an-open-assumption-and-shows-drawn"
]

(* a term that is no proof has no derivation; a proof beyond propositional logic has one, a theorem applied a rule of its
   name *)
VerificationTest[
	{
		Information[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, n], prelude], "ProofTree"],
		Replace[Information[TypeTheoryTerm["equalityReflexivity"[2], prelude], "ProofTree"], TypeTheoryProofTree[rule_, claim_, premises_] :> {rule, claim === TypeTheoryTerm[2 == 2, prelude], premises}],
		MemberQ[Information[TypeTheoryTerm[2, prelude], "Properties"], "ProofTree"]
	},
	{Missing["Untranslatable"], {"equalityReflexivity", True, {}}, True},
	TestID -> "A-term-that-is-no-proof-has-no-proof-tree"
]

(* a proof by induction: the variable introduced, the recursor an induction over its two cases, the successor's case a
   variable and a hypothesis introduced, and the hypothesis an assumption under the theorem applied to it; a hypothesis
   applied to a number is a universal statement eliminated *)
VerificationTest[
	With[
		{
			induction = TypeTheoryProofTree[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude,
				{"Introduce"[n], "Induction"[n], "Reflexivity", "Introduce"[k, ih], "Exact"["equalityCongruence"["successor", ih]]}]],
			instance = TypeTheoryProofTree[TypeTheoryTerm[Function[{Typed[h, ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]]}, h[2]], prelude]]
		},
		{
			Replace[induction, TypeTheoryProofTree[rule_, _, {TypeTheoryProofTree[inner_, _, premises_]}] :> {rule, inner, Length[premises]}],
			Counts[rules[induction]],
			rules[instance]
		}
	],
	{
		{"ForAllIntro", "Induction", 2},
		<|"equalityReflexivity" -> 1, "Assumption" -> 1, "equalityCongruence" -> 1, "ImpliesIntro" -> 1, "ForAllIntro" -> 2, "Induction" -> 1|>,
		{"Assumption", "ForAllElim", "ImpliesIntro"}
	},
	TestID -> "A-proof-by-induction-has-a-proof-tree"
]

(* an environment's theorems by name, each with its statement: the prelude's are named by strings, and a library adds
   its own *)
VerificationTest[
	With[{theorems = Information[TypeTheoryEnvironment["Prelude"], "Theorems"], integers = Information[TypeTheoryEnvironment["Integers"], "Theorems"]},
		{
			AllTrue[Keys[theorems], StringQ],
			Head[theorems["additionCommutativity"]],
			MatchQ[theorems["additionCommutativity"], TypeTheoryTerm[_ForAll, _]],
			MemberQ[Keys[KeyDrop[integers, Keys[theorems]]], "integerDistributivity"],
			MemberQ[Information[TypeTheoryEnvironment["Prelude"], "Properties"], "Theorems"]
		}
	],
	{True, TypeTheoryTerm, True, True, True},
	TestID -> "An-environment-lists-its-theorems-with-their-statements"
]

(* NormalForm reduces every part of a term, under binders too, where WeakHeadNormalForm stops at the head *)
VerificationTest[
	{
		MatchQ[NormalForm[TypeTheoryTerm[{1 + 1, 2 * 3}, prelude]], HoldPattern[TypeTheoryTerm[{2, 6}, _]]],
		FreeQ[NormalForm[TypeTheoryTerm[Typed[n, NonNegativeIntegers] |-> n + 0, prelude]], Plus],
		FreeQ[WeakHeadNormalForm[TypeTheoryTerm[{1 + 1, 2 * 3}, prelude]], Plus]
	},
	{True, True, False},
	TestID -> "NormalForm-reduces-every-part-under-binders-too"
]

(* a name that names no library environment is a Failure, and so is a term or a type in it *)
VerificationTest[
	{
		First[TypeTheoryEnvironment["WolframLanguge"]],
		First[TypeTheoryTerm[1, TypeTheoryEnvironment["WolframLanguge"]]],
		First[TypeTheoryType[1, TypeTheoryEnvironment["WolframLanguge"]]],
		First[TypeTheoryProof[1 == 1, TypeTheoryEnvironment["WolframLanguge"]]]
	},
	ConstantArray["UnknownEnvironment", 4],
	TestID -> "A-misspelled-library-environment-is-a-Failure"
]

(* a library environment by its name, wherever an environment is given, and a name that names none is a Failure *)
VerificationTest[
	{
		WeakHeadNormalForm[TypeTheoryTerm[MatchFirst[MatchValue[3]]]] === TypeTheoryTerm["some"[3], TypeTheoryEnvironment["Prelude"]],
		TypeTheoryType[Arguments] === TypeTheoryTerm[Expressions -> Expressions..., TypeTheoryEnvironment["Prelude"]],
		TypeTheoryProof[2 + 2 == 4, "Integers", {"Reflexivity"}]["Goals"],
		Head[TypeTheoryEnvironment["Integers", {TypeTheoryAxiom[namedEnvironmentAxiom, Integers]}]],
		FailureQ[TypeTheoryTerm[1, "NoSuchEnvironment"]],
		FailureQ[TypeTheoryType[1, "NoSuchEnvironment"]]
	},
	{True, True, {}, TypeTheoryEnvironment, True, True},
	TestID -> "A-library-environment-is-given-by-its-name"
]

(* a term checked against a type is coerced to it, as an argument is; an unknown Method is a Failure; a finished proof
   has a tree; a term given with another environment than its own is a Failure; HoldForm alone is in the Wolfram Language
   environment *)
VerificationTest[
	Module[{proof, bits},
		proof = TypeTheoryProof[ForAll[{a, b}, Implies[And[a, b], And[b, a]]], {"Introduce"[a, b, h], "Classical"}];
		bits = TypeTheoryEnvironment[{TypeTheoryInductiveType[CheckedBit, TypeUniverse[1], {"checkedBitZero" -> CheckedBit, "checkedBitOne" -> CheckedBit}]}];
		{
			Head[TypeTheoryCheck[TypeTheoryTerm[3, "Integers"], TypeTheoryTerm[Integers]]],
			First[TypeTheoryCheck["Constructive", Method -> "Fast"]],
			Head[TypeTheoryProofTree[proof]],
			First[TypeTheoryType[TypeTheoryTerm["checkedBitOne", bits], TypeTheoryEnvironment["Prelude"]]],
			TypeTheoryType[Head[f[x]]] === TypeTheoryTerm[Expressions, TypeTheoryEnvironment["Prelude"]]
		}
	],
	{Success, "UnknownMethod", TypeTheoryProofTree, "DifferentEnvironments", True},
	TestID -> "Checks-coerce-methods-are-known-finished-proofs-have-trees-and-environments-agree"
]

(* an ascription has the type it is given, checked, not the kernel's own type of its term *)
VerificationTest[
	{
		MatchQ[TypeTheoryType[Typed["equalityReflexivity"[4], 2 + 2 == 4]], HoldPattern[TypeTheoryTerm[2 + 2 == 4, _]]],
		First[TypeTheoryType[Typed["equalityReflexivity"[4], 2 + 2 == 5]]]
	},
	{True, "TypeMismatch"},
	TestID -> "An-ascription-has-the-type-it-is-given"
]

(* the Wolfram Language reading of a term is the expression it is, as it is written, with the type theory's notation
   read as the Wolfram Language's: ascriptions and binder types dropped, constructors as data *)
VerificationTest[
	{
		TypeTheoryExpression[TypeTheoryTerm[Map[n |-> n^2, {1, 2, 3}]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Typed[-3, Integers] + 1, "Integers"], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Decide[2 <= 3]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[{Arguments[readingHead[1, 2, 3]]}], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Typed["none", Option[NonNegativeIntegers]]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Typed["none", Strings]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[FromString["Hi"]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Unevaluated[1 + 2]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Construct[readingHead, 1 + 2, Unevaluated[1 + 2]]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[{TypedImplicit[A, TypeUniverse[1]], Typed[x, A]} |-> x], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[Unevaluated[1, 2]], HoldComplete],
		Information[TypeTheoryTerm[Join[{1, 2}, {3}]], "Expression"],
		MemberQ[Information[TypeTheoryTerm[2], "Properties"], "Expression"]
	},
	{
		HoldComplete[Function[n, n^2] /@ {1, 2, 3}], HoldComplete[-3 + 1], HoldComplete[2 <= 3], HoldComplete[{Sequence @@ readingHead[1, 2, 3]}],
		HoldComplete[Missing["NotAvailable"]], HoldComplete["none"], HoldComplete["Hi"], HoldComplete[1 + 2],
		HoldComplete[Construct[readingHead, 1 + 2, Unevaluated[1 + 2]]], HoldComplete[Function[{x}, x]], HoldComplete[Sequence[1, 2]], {1, 2, 3}, True
	},
	TestID -> "The-reading-of-a-term-is-the-term-as-it-is-written"
]

(* the reading evaluated in the Wolfram Language is the reading of the value the kernel computes, where the term's
   constants are the Wolfram Language's or defined as it defines them, as a definition TypeTheoryFormalize reads is; a
   constant of your own reads as its symbol, which the Wolfram Language does not evaluate; a proof, or a recursor, has no
   reading *)
readingSquare[x_Integer] := x^2 + 1

VerificationTest[
	Module[{agreeQ, squares = TypeTheoryEnvironment[TypeTheoryFormalize[readingSquare]], doubling = TypeTheoryEnvironment[{TypeTheoryDefinition[ReadingDoubled, n |-> 2 n]}]},
		SetAttributes[agreeQ, HoldFirst];
		agreeQ[term_] := With[{written = term}, TypeTheoryExpression[written] === TypeTheoryExpression[NormalForm[written]]];
		{
			agreeQ[TypeTheoryTerm[Map[n |-> n^2, {1, 2, 3}]]],
			agreeQ[TypeTheoryTerm[Typed[-3, Integers] + 1, "Integers"]],
			agreeQ[TypeTheoryTerm[1/2 + 1/3, "Rationals"]],
			agreeQ[TypeTheoryTerm[Lookup[<|"a" -> 1, "b" -> 2|>, "c"]]],
			agreeQ[TypeTheoryTerm[ReplaceRepeated[log[a b c], log[x_ y_] :> log[x] + log[y]]]],
			agreeQ[TypeTheoryTerm[{Arguments[readingHead[1, 2, 3]]}]],
			agreeQ[TypeTheoryTerm[Typed["text", NonNegativeIntegers | Strings]]],
			agreeQ[TypeTheoryTerm[If[2 == 3, 1, 5]]],
			agreeQ[TypeTheoryTerm[Construct[readingHead, 1 + 2, Unevaluated[1 + 2]]]],
			agreeQ[TypeTheoryTerm[Failure["Tag", <|"x" -> 1|>]]],
			agreeQ[TypeTheoryTerm[readingSquare[5], squares]],
			agreeQ[TypeTheoryTerm[ReadingDoubled[21], doubling]],
			TypeTheoryExpression[TypeTheoryTerm[ReadingDoubled[21], doubling]],
			TypeTheoryExpression[TypeTheoryTerm[{a, b} |-> a + 2 b]][3, 4],
			First[TypeTheoryExpression[TypeTheoryTerm["equalityReflexivity"[2]]]],
			First[TypeTheoryExpression[TypeTheoryTerm[InductiveRecursor[Naturals][Naturals &, 1, #1 + #2 &, 3]]]]
		}
	],
	{True, True, True, True, True, True, True, True, True, True, True, False, ReadingDoubled[21], 11, "NoExpression", "NoExpression"},
	TestID -> "The-reading-evaluates-to-the-reading-of-the-value-where-the-definitions-are-the-Wolfram-Language-s"
]

(* the closure names every trusted assumption a proof rests on: here a projection registered as the greatest common
   divisor, which has no defining equations to check, makes the kernel compute FirstNumber[2, 3] as 1 and unfold it as 2,
   and the proof of False rests on no axiom but on the registration; a theorem of the prelude rests on the kernel alone *)
VerificationTest[
	Module[{lying},
		lying = TypeTheoryEnvironment[{
			TypeTheoryDefinition[FirstNumber, {Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]} |-> m],
			TypeTheoryNaturalNumbers[NonNegativeIntegers, "zero", "successor", <|"GCD" -> FirstNumber|>],
			TypeTheoryTheorem[FirstIsIdentity, ForAll[{Typed[x, NonNegativeIntegers]}, FirstNumber[x, 3] == x], Typed[x, NonNegativeIntegers] |-> "equalityReflexivity"[x]],
			TypeTheoryTheorem[FirstIsOne, FirstNumber[2, 3] == 1, "equalityReflexivity"[1]],
			TypeTheoryTheorem[RegistrationParadox, False, "successorNotZero"[0]["equalitySymmetry"["successorInjectivity"["equalityTransitivity"["equalitySymmetry"[FirstIsOne], FirstIsIdentity[2]]]]]]
		}];
		{TypeTheoryAxiomClosure[TypeTheoryTerm[RegistrationParadox, lying]], TypeTheoryAxiomClosure[TypeTheoryTerm["additionCommutativity", prelude]]}
	],
	{<|FirstNumber -> "Registration"|>, <||>},
	TestID -> "The-axiom-closure-names-a-registration-the-kernel-trusts"
]

(* a comparison that goes deeper than the kernel can recurse is undecided, a failure that names the two terms, not
   False, which would say they differ: a doubling by recursion unfolds its literal one step for each unit, which the
   kernel computes for 100 and not for 20000 *)
VerificationTest[
	With[
		{
			doubled = TypeTheoryEnvironment[prelude, {
				TypeTheoryDefinition["doubled", Function[{Typed[k, NonNegativeIntegers]},
					InductiveRecursor[NonNegativeIntegers][Function[{Typed[n, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[n, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, r + 2], k]
				]]
			}]
		},
		{
			DefinitionallyEqualQ[TypeTheoryTerm["doubled"[100], doubled], TypeTheoryTerm[200, doubled]],
			Replace[DefinitionallyEqualQ[TypeTheoryTerm["doubled"[20000], doubled], TypeTheoryTerm[40000, doubled]], failure_Failure :> {First[failure], Length[failure["MessageParameters"]]}]
		}
	],
	{True, {"RecursionLimit", 3}},
	TestID -> "DefinitionallyEqualQ-that-runs-out-of-recursion-is-a-failure-not-False"
]

(* a value read back elaborates again to a term of its type: a lone string, the empty list and a value of a sum, whose
   readings alone do not, are ascribed their types, an empty list inside a pair is ascribed where it stands, and a
   reading that elaborates is left as it is; the reading in the Wolfram Language is the same either way *)
VerificationTest[
	Map[
		Function[term, With[{normal = NormalForm[term]}, {
			DefinitionallyEqualQ[TypeTheoryType[normal], TypeTheoryType[term]],
			TypeTheoryExpression[normal] === TypeTheoryExpression[term],
			! FreeQ[normal, _Typed]
		}]],
		{
			TypeTheoryTerm[FromString["Hi"]],
			TypeTheoryTerm[Typed[{}, {NonNegativeIntegers}]],
			TypeTheoryTerm[Typed["right"[Typed["text", Strings]], NonNegativeIntegers | Strings]],
			TypeTheoryTerm["pair"[Typed[{}, {NonNegativeIntegers}], 1]],
			TypeTheoryTerm[Typed["some"[3], Option[NonNegativeIntegers]]],
			TypeTheoryTerm[2 + 3]
		}
	],
	{{True, True, True}, {True, True, True}, {True, True, True}, {True, True, True}, {True, True, False}, {True, True, False}},
	TestID -> "A-normal-form-read-back-elaborates-again-to-its-type"
]

(* NormalForm computes an axiom that has an "Implementation" only where it is asked to: the kernel never runs one, so the
   normal form keeps the axiom applied, and with "Implementations" -> True the Wolfram Language computes it where its
   arguments are values, under a definition and in the middle of a term too, and the kernel goes on from the value. An
   axiom applied to a variable waits, as does one with no implementation *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment[prelude, {
			TypeTheoryAxiom["primeCount", NonNegativeIntegers -> NonNegativeIntegers, "Implementation" -> PrimePi],
			TypeTheoryAxiom["unknownCount", NonNegativeIntegers -> NonNegativeIntegers],
			TypeTheoryDefinition["primesToTwice", Function[{Typed[n, NonNegativeIntegers]}, "primeCount"[n + n] + 1]]
		}]},
		{
			TypeTheoryExpression[NormalForm[TypeTheoryTerm["primeCount"[10], environment], "Implementations" -> True]],
			TypeTheoryExpression[NormalForm[TypeTheoryTerm["primesToTwice"[50] + "primeCount"["primeCount"[100]], environment], "Implementations" -> True]],
			NormalForm[TypeTheoryTerm["primeCount"[10], environment]] === NormalForm[TypeTheoryTerm["primeCount"[4 + 6], environment]],
			FreeQ[NormalForm[TypeTheoryTerm["primeCount"[10], environment]], 4],
			FreeQ[NormalForm[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, "primeCount"[n] + "primeCount"[10]], environment], "Implementations" -> True], "primeCount"[_Integer]],
			FreeQ[NormalForm[TypeTheoryTerm["unknownCount"[10] + 1, environment], "Implementations" -> True], "unknownCount"]
		}
	],
	{PrimePi[10], PrimePi[100] + 1 + PrimePi[PrimePi[100]], True, True, True, False},
	TestID -> "NormalForm-computes-implemented-axioms-where-it-is-asked-to"
]

(* A field of a structure is read and shown by the name of its binder in the constructor's type, so Normal writes that
   binder with its name though the rest of the type does not mention it, where an arrow would drop the name: every
   constant of the environment rebuilt from Normal is the constant it was, a projection by name among them, and the
   name reads in the rebuilt environment. A constructor declared with arrows has fields without names, which show by
   their index: the binder of an arrow names nothing. *)
VerificationTest[
	With[
		{
			labelled = TypeTheoryEnvironment[prelude, {
				TypeTheoryInductiveType[Labelled, TypeUniverse[1], {"labelled" -> ForAll[{Typed[count, NonNegativeIntegers], Typed[flag, Booleans]}, Labelled]}],
				TypeTheoryDefinition["flagOf", Function[{Typed[x, Labelled]}, x[["flag"]]]],
				TypeTheoryInductiveType[Bare, TypeUniverse[1], {"bare" -> (NonNegativeIntegers -> Booleans -> Bare)}],
				TypeTheoryDefinition["secondOf", Function[{Typed[x, Bare]}, x[[2]]]]
			}]
		},
		With[{rebuilt = TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[labelled]]},
			{
				Head[rebuilt],
				Select[Keys[labelled], Function[name, labelled[name] =!= rebuilt[name]]],
				! FreeQ[Normal[labelled], HoldPattern[Typed[flag, Booleans]]],
				StringContainsQ[ToString[rebuilt["flagOf"], InputForm], "[[\"flag\"]]"],
				Head[TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Labelled]}, x[["count"]]], rebuilt]]],
				StringContainsQ[ToString[rebuilt["secondOf"], InputForm], "[[2]]"],
				StringContainsQ[ToString[labelled["secondOf"], InputForm], "[[2]]"]
			}
		]
	],
	{TypeTheoryEnvironment, {}, True, True, TypeTheoryTerm, True, True},
	TestID -> "Normal-keeps-the-names-of-a-constructors-fields-and-an-arrows-binder-names-none"
]


(* === every record compared whole === *)

(* After the compiled kernel, TypeTheoryCheck declares every record again with the checks it has made deferred and
   compares the record that gives with the environment's whole, as Method "Symbolic" does: a definition's roles, which
   are no terms, are compared as its terms are. A small environment has a record of every kind: an inductive type, its
   constructor and recursor, the quotients, axioms, definitions plain, opaque, an instance and a coercion, and a
   theorem. *)
keyedDeclarations = {
	TypeTheoryInductiveType[Equal, ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u]], Typed[x, \[Alpha]], Typed[y, \[Alpha]]}, TypeUniverse[0]], {
		"equalityReflexivity" -> ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u]], Typed[x, \[Alpha]]}, x == x]
	}],
	TypeTheoryQuotients[],
	TypeTheoryInductiveType["Inhabited", ForAll[{Typed[\[Alpha], TypeUniverse[u + 1]]}, TypeUniverse[u + 1]], {
		"inhabitedIntroduction" -> ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]]}, "Inhabited"[\[Alpha]]]
	}],
	TypeTheoryAxiom["Point", TypeUniverse[1]],
	TypeTheoryAxiom["origin", "Point"],
	TypeTheoryDefinition["again", Typed["origin", "Point"]],
	TypeTheoryDefinition["hidden", Typed["origin", "Point"], "Opaque" -> True],
	TypeTheoryDefinition["pointInhabited", Typed["inhabitedIntroduction"["origin"], "Inhabited"["Point"]], "Instance" -> True],
	TypeTheoryDefinition["pointIdentity", Function[{Typed[p, "Point"]}, p], "Coercion" -> True],
	TypeTheoryTheorem["originItself", "origin" == "origin", "equalityReflexivity"["origin"]]
}

keyedEnvironment = TypeTheoryEnvironment[TypeTheoryEnvironment[], keyedDeclarations]

termHeads = Symbol["WolframInstitute`TypeTheory`PackageScope`" <> #] & /@ {"application", "lambdaAbstraction", "dependentFunctionType", "constantReference", "boundVariable", "universeSort", "naturalLiteral", "localDefinition", "projection"}
pointType = constantReference[HoldComplete["Point"], {}]
typeSort = Symbol["WolframInstitute`TypeTheory`PackageScope`universeSort"][1]

(* the value of a key turned: a Boolean negated, a number one more, a type another type and any other term the
   record's type, a kind another kind, a name another constant's, a list or an association with an entry less or one
   more, a string another *)
turnedKinds = <|"Axiom" -> "Theorem", "Definition" -> "Opaque", "Opaque" -> "Definition", "Theorem" -> "Axiom", "InductiveType" -> "Axiom", "Constructor" -> "Axiom", "Recursor" -> "Axiom", "Quotient" -> "Axiom"|>

turnedValue[record_, key_, value_] := Which[
	BooleanQ[value], ! value,
	IntegerQ[value], value + 1,
	MemberQ[termHeads, Head[value]], If[key === "Type", If[value === typeSort, pointType, typeSort], If[record["Type"] === value, typeSort, record["Type"]]],
	key === "Kind", turnedKinds[value],
	StringQ[value], value <> "s",
	MatchQ[value, HoldComplete[_]], If[value === HoldComplete["Point"], HoldComplete["origin"], HoldComplete["Point"]],
	ListQ[value], If[value === {}, {HoldComplete["v"]}, Rest[value]],
	AssociationQ[value], If[value === <||>, <|"Turned" -> True|>, Rest[value]],
	True, Missing["NotTurned"]
]

(* the keys a declaration may give a record, each with a value, added to a record that lacks it *)
addedKeys = <|"Instance" -> True, "Coercion" -> True, "Hint" -> "Abbreviation", "Annotation" -> "added", "Overloads" -> HoldComplete[Plus], "Height" -> 1|>

keyedChanges[environment_] := Catenate[KeyValueMap[
	Function[{name, record}, Join[
		Function[key, {name, "turned", key} -> Function[old, Association[old, key -> turnedValue[old, key, old[key]]]]] /@ Keys[record],
		Function[key, {name, "dropped", key} -> Function[old, KeyDrop[old, key]]] /@ Keys[record],
		Function[key, {name, "added", key} -> Function[old, Association[old, key -> addedKeys[key]]]] /@ Complement[Keys[addedKeys], Keys[record]]
	]],
	First[environment]["Records"]
]]

methodVerdict[result_] := If[MatchQ[result, _Success], "accepted", Replace[result, {failure_Failure :> failure["Tag"], other_ :> other}]]

(* Each change gets one verdict, the same tag from both methods. The changes both take are the record of another
   declaration, which declaring it gives back as it is: a universe parameter more, a role as an instance or a
   coercion, an annotation. An operation to overload given to a record is refused: the store's index of overloads,
   which it makes from the records, no longer agrees with them. *)
VerificationTest[
	With[{available = Symbol["WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ"][]},
		With[{verdicts = Function[change, With[{forgedEnvironment = forge[keyedEnvironment, First[First[change]], Last[change]]},
				First[change] -> {methodVerdict[TypeTheoryCheck[forgedEnvironment]], methodVerdict[TypeTheoryCheck[forgedEnvironment, Method -> "Symbolic"]]}
			]] /@ keyedChanges[keyedEnvironment]},
			{
				(* the compiled kernel takes the environment, so the verdicts of Automatic are its own and the replay's *)
				If[available, MatchQ[Symbol["WolframInstitute`TypeTheory`PackageScope`compiledKernelCheck"][keyedEnvironment], _Success], True],
				Union[Lookup[Values[First[keyedEnvironment]["Records"]], "Kind"]],
				Length[verdicts],
				Select[verdicts, Function[verdict, Apply[UnsameQ, Last[verdict]]]],
				Keys[Select[Association[verdicts], Function[pair, pair === {"accepted", "accepted"}]]]
			}
		]
	],
	{True, {"Axiom", "Constructor", "Definition", "InductiveType", "Opaque", "Quotient", "Recursor", "Theorem"}, 331, {}, {{HoldComplete["Point"], "added", "Annotation"}, {HoldComplete["origin"], "added", "Annotation"}, {HoldComplete["again"], "turned", "UniverseParameters"}, {HoldComplete["again"], "added", "Coercion"}, {HoldComplete["again"], "added", "Instance"}, {HoldComplete["hidden"], "turned", "UniverseParameters"}, {HoldComplete["hidden"], "added", "Coercion"}, {HoldComplete["hidden"], "added", "Instance"}, {HoldComplete["pointInhabited"], "turned", "UniverseParameters"}, {HoldComplete["pointInhabited"], "dropped", "Instance"}, {HoldComplete["pointInhabited"], "added", "Coercion"}, {HoldComplete["pointIdentity"], "turned", "UniverseParameters"}, {HoldComplete["pointIdentity"], "dropped", "Coercion"}, {HoldComplete["originItself"], "turned", "UniverseParameters"}, {HoldComplete["originItself"], "added", "Annotation"}}},
	TestID -> "Every-key-of-every-kind-of-record-changed-gets-one-verdict-from-both-methods"
]

(* The replay after the compiled kernel defers the checks it has made and leaves nothing else different: on library
   environments it makes the store that the replay with the kernel of TypeChecking.wl makes. *)
queriesPrivate[name_String] := Symbol["WolframInstitute`TypeTheory`Checking`Queries`Private`" <> name]

storeContents[TypeTheoryEnvironment[store_Symbol]] := Function[key, store[key]] /@ {"Records", "Names", "Rules", "RewriteRuleIndex", "NaturalNumbers", "OverloadIndex", "Library"}

replayedContents[replayed_] := Symbol["WolframInstitute`TypeTheory`PackageScope`withStoreCleanup"][storeContents[replayed]]
SetAttributes[replayedContents, HoldFirst]

VerificationTest[
	Function[name, With[{environment = TypeTheoryEnvironment[name]},
		name -> SameQ[
			Block[{WolframInstitute`TypeTheory`PackageScope`$deferRegistrationEquations = True}, replayedContents[queriesPrivate["replayChecked"][environment]]],
			replayedContents[queriesPrivate["replayNames"][
				environment,
				Symbol["WolframInstitute`TypeTheory`PackageScope`environmentNames"][environment],
				Function[{partial, constant, record}, queriesPrivate["replayDeclaration"][environment, partial, constant -> record]]
			]]
		]
	]] /@ {"Prelude", "Integers"},
	{"Prelude" -> True, "Integers" -> True},
	TestID -> "The-replay-after-the-compiled-kernel-makes-the-store-the-other-kernel-makes"
]

(* A sample of scripts/kernel_agreement_fuzz.wls: 150 changes of the small environment, a subterm, a number, a flag or
   a key of a record, or a role of the registration, drawn with a seed; the two methods accept or refuse each alike. *)
Get[FileNameJoin[{Directory[], "scripts", "kernel_agreement.wl"}]]

VerificationTest[
	KernelAgreement`agreementDisagreements[KernelAgreement`kernelAgreement[keyedEnvironment, 150, 20261112]],
	{},
	TestID -> "A-sample-of-the-agreement-run-finds-no-change-that-one-method-accepts-and-the-other-refuses"
]


(* === the callers of the compiled program === *)

(* Each caller of the compiled program checks records TypeTheory makes, never records it is given:
   - TypeTheoryCheck declares every record again after the program and compares it whole;
   - the batch path, TypeTheoryEnvironment[environment, declarations, Method -> "Compiled"], makes every record with
     the declaration functions, constructors, recursors and their rules generated by the declaration of their inductive
     type, and only then runs the program, so it makes the store the declarations one at a time make;
   - a saved file read with "Check" -> True is checked by TypeTheoryCheck;
   - an import of Lean's constants goes through the batch path.
   A recursor's rule forged in memory and in a saved file is refused, the file's even unchecked. *)
VerificationTest[
	Module[{directory = CreateDirectory[], saved, forgedFile, recursor = HoldComplete[InductiveRecursor[Equal]], forgedRule, result},
		saved = FileNameJoin[{directory, "keyed.wxf"}];
		forgedFile = FileNameJoin[{directory, "forgedRule.wxf"}];
		(* the rule's right-hand side made the recursor's type, in a record and in a file *)
		forgedRule = Function[record, Association[record, "Rules" -> Map[Function[rule, Association[rule, "RightHandSide" -> record["Type"]]], record["Rules"]]]];
		Export[saved, keyedEnvironment];
		With[{data = First[BinaryDeserialize[ReadByteArray[saved], HoldComplete]]},
			BinaryWrite[forgedFile, BinarySerialize[Association[data, "Records" -> MapAt[forgedRule, data["Records"], Key[recursor]]]]];
			Close[forgedFile]
		];
		result = {
			storeContents[TypeTheoryEnvironment[TypeTheoryEnvironment[], keyedDeclarations, Method -> "Compiled"]] ===
				storeContents[TypeTheoryEnvironment[TypeTheoryEnvironment[], keyedDeclarations, Method -> "Symbolic"]],
			methodVerdict /@ {TypeTheoryCheck[forge[keyedEnvironment, recursor, forgedRule]], TypeTheoryCheck[forge[keyedEnvironment, recursor, forgedRule], Method -> "Symbolic"]},
			methodVerdict[TypeTheoryEnvironment[File[forgedFile], "Check" -> True]],
			(* read without a check, the file is refused: its records no longer give the content hash it records *)
			TypeTheoryEnvironment[File[forgedFile]]["Tag"]
		};
		DeleteDirectory[directory, DeleteContents -> True];
		result
	],
	{True, {"DeclarationMismatch", "DeclarationMismatch"}, "DeclarationMismatch", "SavedEnvironmentInvalid"},
	TestID -> "Each-caller-of-the-compiled-program-checks-records-TypeTheory-makes"
]


(* the open theorems of an environment, each with its holes, and a property an environment does not have *)
VerificationTest[
	With[{open = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["opened", 1 + 1 == 2, TypeTheoryHole["left open"]], TypeTheoryTheorem["closed", 2 == 2, "equalityReflexivity"[2]], TypeTheoryTheorem["cited", 3 == 3, "equalityReflexivity"[3], "Annotation" -> <|"LeanName" -> "rfl"|>]}]},
		{
			Information[open, "Annotations"],
			Keys[Information[open, "Holes"]],
			Lookup[First[Information[open, "Holes"]["opened"]], {"Hole", "Annotation"}],
			Information[prelude, "Holes"],
			MemberQ[Information[open, "Properties"], "Holes"],
			Replace[Information[open, "NoSuchProperty"], failure_Failure :> {First[failure], failure["MessageParameters"]}]
		}
	],
	{<|"cited" -> <|"LeanName" -> "rfl"|>|>, {"opened"}, {TypeTheoryHole["opened", 1], <|"Citation" -> "left open"|>}, <||>, True, {"UnknownProperty", {"NoSuchProperty"}}},
	TestID -> "An-environment-lists-its-annotations-and-open-theorems-and-refuses-a-property-it-does-not-have"
]



(* ::Section:: *)
(*Signatures and checking in shards*)


(* A development checked in shards: the whole of it with its theorems as axioms of their statements, and shards cut
   from it in its order, each with the theorems of a batch proved. A shard checks as any environment does, each proof
   against what comes before it, and its signature, a theorem read as an axiom of its statement, agrees with the
   whole one's where the shard is the development's. *)
wholeSignature = TypeTheoryEnvironment[prelude, {
	TypeTheoryAxiom["twoTwo", 2 + 2 == 4],
	TypeTheoryDefinition["late", 7],
	TypeTheoryAxiom["middle", 1 == 1 || ! 1 == 1]
}]

(* the signature's records agree with the whole one's, in its order *)
agreesQ[shard_, whole_] := With[{shardRecords = shard["Records"], wholeRecords = whole["Records"]},
	shard["Rules"] === whole["Rules"] && SubsetQ[Keys[wholeRecords], Keys[shardRecords]] &&
		KeyTake[wholeRecords, Keys[shardRecords]] === shardRecords &&
		OrderedQ[Lookup[AssociationThread[Keys[wholeRecords], Range[Length[wholeRecords]]], Keys[shardRecords]]]
]

(* what the comparison rests on: a theorem's record, read as an axiom of its statement, hashes as the record of that
   axiom declared, with an annotation and without, and with a universe parameter; another statement does not *)
VerificationTest[
	With[
		{
			signatureRecord = Function[{declaration, name}, Information[TypeTheoryEnvironment[prelude, {declaration}], "Signature"]["Records"][HoldComplete[name]]]
		},
		{
			signatureRecord[TypeTheoryTheorem["twoTwo", 2 + 2 == 4, "equalityReflexivity"[4]], "twoTwo"] ===
				signatureRecord[TypeTheoryAxiom["twoTwo", 2 + 2 == 4], "twoTwo"],
			signatureRecord[TypeTheoryTheorem["cited", 3 == 3, "equalityReflexivity"[3], "Annotation" -> <|"LeanName" -> "rfl"|>], "cited"] ===
				signatureRecord[TypeTheoryAxiom["cited", 3 == 3, "Annotation" -> <|"LeanName" -> "rfl"|>], "cited"],
			signatureRecord[TypeTheoryTheorem["reflexive", ForAll[{Typed[A, TypeUniverse[u]], Typed[a, A]}, a == a], Function[{Typed[A, TypeUniverse[u]], Typed[a, A]}, "equalityReflexivity"[a]]], "reflexive"] ===
				signatureRecord[TypeTheoryAxiom["reflexive", ForAll[{Typed[A, TypeUniverse[u]], Typed[a, A]}, a == a]], "reflexive"],
			signatureRecord[TypeTheoryTheorem["twoTwo", 2 + 2 == 4, "equalityReflexivity"[4]], "twoTwo"] ===
				signatureRecord[TypeTheoryAxiom["twoTwo", 4 == 4], "twoTwo"]
		}
	],
	{True, True, True, False},
	TestID -> "A-theorem-read-as-an-axiom-hashes-as-the-axiom-of-its-statement"
]

VerificationTest[
	With[
		{
			shard = TypeTheoryEnvironment[prelude, {
				TypeTheoryTheorem["twoTwo", 2 + 2 == 4, "equalityReflexivity"[4]],
				TypeTheoryDefinition["late", 7],
				TypeTheoryTheorem["middle", 1 == 1 || ! 1 == 1, "excludedMiddle"[1 == 1]]
			}]
		},
		{
			Head[TypeTheoryCheck[shard]],
			agreesQ[Information[shard, "Signature"], Information[wholeSignature, "Signature"]],
			TypeTheoryAxiomClosure[TypeTheoryTerm["middle", wholeSignature]],
			TypeTheoryAxiomClosure[TypeTheoryTerm["middle", shard]]
		}
	],
	{
		Success, True,
		<|"middle" -> "Proposition"|>,
		<|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|>
	},
	TestID -> "A-shard-with-proofs-agrees-with-the-signature-of-its-development"
]

(* a proof can cite only what comes before it in the development's order: cut in that order, a proof citing a later
   constant does not check; cut in another, the shard's signature does not agree *)
VerificationTest[
	{
		First[TypeTheoryEnvironment[prelude, {
			TypeTheoryTheorem["twoTwo", 2 + 2 == 4, Function[{Typed[x, NonNegativeIntegers]}, "equalityReflexivity"[4]]["late"]],
			TypeTheoryDefinition["late", 7]
		}]],
		agreesQ[
			Information[TypeTheoryEnvironment[prelude, {
				TypeTheoryDefinition["late", 7],
				TypeTheoryTheorem["twoTwo", 2 + 2 == 4, Function[{Typed[x, NonNegativeIntegers]}, "equalityReflexivity"[4]]["late"]]
			}], "Signature"],
			Information[wholeSignature, "Signature"]
		]
	},
	{"ElaborationFailed", False},
	TestID -> "A-proof-in-a-shard-cites-only-what-comes-before-it-in-the-development"
]

VerificationTest[
	With[
		{
			otherStatement = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["twoTwo", 4 == 4, "equalityReflexivity"[4]]}],
			otherRules = TypeTheoryEnvironment[TypeTheoryRules["MartinLofTypeTheory"], {TypeTheoryAxiom["twoTwo", TypeUniverse[0]]}]
		},
		{
			agreesQ[Information[otherStatement, "Signature"], Information[wholeSignature, "Signature"]],
			agreesQ[Information[otherRules, "Signature"], Information[wholeSignature, "Signature"]]
		}
	],
	{False, False},
	TestID -> "A-shard-with-another-statement-or-other-rules-does-not-agree"
]

VerificationTest[
	Module[{file = FileNameJoin[{$TemporaryDirectory, "signature-" <> CreateUUID[] <> ".wxf"}], read},
		Export[file, wholeSignature];
		read = TypeTheoryEnvironment[File[file]];
		DeleteFile[file];
		{Information[read, "Signature"] === Information[wholeSignature, "Signature"], MemberQ[Information[read, "Properties"], "Signature"]}
	],
	{True, True},
	TestID -> "An-environment-read-from-a-file-keeps-its-signature"
]

(* Deep terms (> 1,500 nested applications) and deep constant chains (> 300 definitions) never hit $RecursionLimit in
   Information[env, "Signature"] or TypeTheoryAxiomClosure; Signature skips theorem proof Values when uncached and
   agrees between cached (reloaded) and uncached environments, including cubical environments whose theorem proofs
   contain cubicalSystem terms. *)
VerificationTest[
	Module[
		{
			base, thmRec, app = WolframInstitute`TypeTheory`PackageScope`application,
			cref = WolframInstitute`TypeTheory`PackageScope`constantReference,
			addRecs = WolframInstitute`TypeTheory`PackageScope`addConstantRecords,
			fRef, aRef, deepProof, deepShard, deepWhole, chainEnv, file, reloaded,
			cubicalBase, cubicalWhole, cubicalShard, cubicalFile, cubicalRead
		},
		base = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
			TypeTheoryAxiom["T", TypeUniverse[0]],
			TypeTheoryAxiom["a", "T"],
			TypeTheoryAxiom["f", "T" -> "T"],
			TypeTheoryTheorem["small", "T", "a"]
		}];
		thmRec = First[base]["Records"][HoldComplete["small"]];
		fRef = cref[HoldComplete["f"], {}];
		aRef = cref[HoldComplete["a"], {}];
		deepProof = Nest[Function[t, Construct[app, fRef, t]], aRef, 1600];
		deepShard = addRecs[base, <|HoldComplete["deepThm"] -> Association[thmRec, "Value" -> deepProof]|>];
		deepWhole = TypeTheoryEnvironment[base, {TypeTheoryAxiom["deepThm", "T"]}];
		file = FileNameJoin[{$TemporaryDirectory, "deep-sig-" <> CreateUUID[] <> ".wxf"}];
		Export[file, deepShard];
		reloaded = TypeTheoryEnvironment[File[file]];
		DeleteFile[file];
		chainEnv = TypeTheoryEnvironment[prelude, Prepend[
			Table[With[{name = "chain" <> ToString[k], rhs = If[k == 1, "seed", "chain" <> ToString[k - 1]]}, TypeTheoryDefinition[name, rhs]], {k, 350}],
			TypeTheoryAxiom["seed", NonNegativeIntegers]
		]];
		cubicalBase = TypeTheoryEnvironment[TypeTheoryRules["CubicalTypeTheory"], {
			TypeTheoryInductiveType[DependentSum, ForAll[{Typed[A, TypeUniverse[u + 1]], Typed[B, TypeSpecifier[{A} -> TypeUniverse[v + 1]]]}, TypeUniverse[Max[u + 1, v + 1]]], {
				"dependentPair" -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], TypedImplicit[B, TypeSpecifier[{A} -> TypeUniverse[v + 1]]], Typed[first, A], Typed[second, B[first]]}, DependentSum[A, B]]
			}],
			TypeTheoryCubical[DependentSum],
			TypeTheoryAxiom["A", TypeUniverse[1]],
			TypeTheoryAxiom["x", "A"],
			TypeTheoryAxiom["y", "A"],
			TypeTheoryAxiom["z", "A"]
		}];
		cubicalWhole = TypeTheoryEnvironment[cubicalBase, {
			TypeTheoryAxiom["comp", Path["A", "x", "y"] -> Path["A", "y", "z"] -> Path["A", "x", "z"]]
		}];
		cubicalShard = TypeTheoryEnvironment[cubicalBase, {
			TypeTheoryTheorem[
				"comp",
				Path["A", "x", "y"] -> Path["A", "y", "z"] -> Path["A", "x", "z"],
				Function[{Typed[p, Path["A", "x", "y"]], Typed[q, Path["A", "y", "z"]], Typed[i, Interval]},
					CubicalComposition["A", Function[{j}, {i == 0 -> "x", i == 1 -> q[j]}], p[i]]]
			]
		}];
		cubicalFile = FileNameJoin[{$TemporaryDirectory, "cubical-sig-" <> CreateUUID[] <> ".wxf"}];
		Export[cubicalFile, cubicalShard];
		cubicalRead = TypeTheoryEnvironment[File[cubicalFile]];
		DeleteFile[cubicalFile];
		{
			Head[cubicalShard],
			Information[deepShard, "Signature"] === Information[deepWhole, "Signature"],
			Information[reloaded, "Signature"] === Information[deepShard, "Signature"],
			TypeTheoryAxiomClosure[TypeTheoryTerm["deepThm", deepShard]],
			TypeTheoryAxiomClosure[TypeTheoryTerm["chain350", chainEnv]],
			Information[cubicalShard, "Signature"] === Information[cubicalWhole, "Signature"],
			Information[cubicalRead, "Signature"] === Information[cubicalShard, "Signature"]
		}
	],
	{
		TypeTheoryEnvironment,
		True, True,
		<|"T" -> "Signature", "f" -> "Proposition", "a" -> "Proposition"|>,
		<|"seed" -> "Signature"|>,
		True, True
	},
	TestID -> "Signature-and-axiom-closure-handle-deep-terms-deep-chains-and-cubical-shards"
]

(* propositionTypeQ fast path agrees with propositionQ across Prelude and handles universe-polymorphic constants,
   Prop/Type aliases, let-bound type aliases, cubical interval function types, no-Prop rules, and >1,500-deep Pi chains. *)
VerificationTest[
	Module[
		{
			propTypeQ = queriesPrivate["propositionTypeQ"],
			fastPropQ = WolframInstitute`TypeTheory`PackageScope`fastPropositionTypeQ,
			propFallbackQ = WolframInstitute`TypeTheory`PackageScope`propositionQ,
			withChecked = WolframInstitute`TypeTheory`PackageScope`withCheckedTerms,
			pi = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType,
			localDef = WolframInstitute`TypeTheory`PackageScope`localDefinition,
			bvar = WolframInstitute`TypeTheory`PackageScope`boundVariable,
			usort = WolframInstitute`TypeTheory`PackageScope`universeSort,
			natLit = WolframInstitute`TypeTheory`PackageScope`naturalLiteral,
			cref = WolframInstitute`TypeTheory`PackageScope`constantReference,
			addRecs = WolframInstitute`TypeTheory`PackageScope`addConstantRecords,
			preludeMismatches, edgeEnv, noPropEnv, cubicalEnv, cubicalIntervalPi, deepBase, deepType, deepAxiomEnv
		},
		preludeMismatches = withChecked @ Select[
			Values[First[prelude]["Records"]],
			Function[rec, KeyExistsQ[rec, "Type"] && propTypeQ[prelude, rec["Type"]] =!= propFallbackQ[prelude, <||>, rec["Type"]]]
		];
		edgeEnv = TypeTheoryEnvironment[prelude, {
			TypeTheoryAxiom["PolyBox", ForAll[{Typed[x, NonNegativeIntegers]}, TypeUniverse[u]]],
			TypeTheoryAxiom["polyAt0", Typed["PolyBox"[0], TypeUniverse[0]]],
			TypeTheoryAxiom["polyAt1", Typed["PolyBox"[0], TypeUniverse[1]]],
			TypeTheoryAxiom["polyParam", "PolyBox"[0]],
			TypeTheoryDefinition["MyProp", TypeUniverse[0]],
			TypeTheoryDefinition["MyType", TypeUniverse[1]],
			TypeTheoryAxiom["myPred", NonNegativeIntegers -> "MyProp"],
			TypeTheoryAxiom["myFam", NonNegativeIntegers -> "MyType"],
			TypeTheoryAxiom["aliasProp", "myPred"[0]],
			TypeTheoryAxiom["aliasSig", "myFam"[0]]
		}];
		edgeEnv = addRecs[edgeEnv, <|
			HoldComplete["letProp"] -> <|"Kind" -> "Axiom", "UniverseParameters" -> {}, "Type" -> Construct[localDef, HoldComplete["A"], usort[0], cref[HoldComplete[True], {}], bvar[0]]|>,
			HoldComplete["letSig"] -> <|"Kind" -> "Axiom", "UniverseParameters" -> {}, "Type" -> Construct[localDef, HoldComplete["A"], usort[1], cref[HoldComplete[NonNegativeIntegers], {}], bvar[0]]|>,
			HoldComplete["letFastProp"] -> <|"Kind" -> "Axiom", "UniverseParameters" -> {}, "Type" -> Construct[localDef, HoldComplete["x"], cref[HoldComplete[NonNegativeIntegers], {}], natLit[0], cref[HoldComplete[True], {}]]|>
		|>];
		noPropEnv = TypeTheoryEnvironment[TypeTheoryRules["MartinLofTypeTheory"], {
			TypeTheoryAxiom["A", TypeUniverse[1]],
			TypeTheoryAxiom["a", "A"]
		}];
		cubicalEnv = TypeTheoryEnvironment[TypeTheoryRules["CubicalTypeTheory"], {
			TypeTheoryInductiveType[DependentSum, ForAll[{Typed[A, TypeUniverse[u + 1]], Typed[B, TypeSpecifier[{A} -> TypeUniverse[v + 1]]]}, TypeUniverse[Max[u + 1, v + 1]]], {
				"dependentPair" -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], TypedImplicit[B, TypeSpecifier[{A} -> TypeUniverse[v + 1]]], Typed[first, A], Typed[second, B[first]]}, DependentSum[A, B]]
			}],
			TypeTheoryCubical[DependentSum],
			TypeTheoryAxiom["A", TypeUniverse[1]],
			TypeTheoryAxiom["x", "A"],
			TypeTheoryAxiom["loop", Path["A", "x", "x"]]
		}];
		cubicalIntervalPi = Construct[pi, HoldComplete["i"], cref[HoldComplete[Interval], {}], cref[HoldComplete["A"], {}], "Explicit"];
		deepBase = TypeTheoryEnvironment[prelude, {
			TypeTheoryAxiom["P", TypeUniverse[0]]
		}];
		deepType = Nest[
			Function[body, Construct[pi, HoldComplete["x"], cref[HoldComplete[NonNegativeIntegers], {}], body, "Explicit"]],
			cref[HoldComplete["P"], {}],
			1600
		];
		deepAxiomEnv = addRecs[deepBase, <|HoldComplete["deepPi"] -> <|"Kind" -> "Axiom", "UniverseParameters" -> {}, "Type" -> deepType|>|>];
		{
			Length[preludeMismatches],
			fastPropQ[edgeEnv, First[edgeEnv]["Records"][HoldComplete["polyAt0"]]["Type"]],
			fastPropQ[edgeEnv, First[edgeEnv]["Records"][HoldComplete["polyAt1"]]["Type"]],
			fastPropQ[edgeEnv, First[edgeEnv]["Records"][HoldComplete["polyParam"]]["Type"]],
			fastPropQ[edgeEnv, First[edgeEnv]["Records"][HoldComplete["aliasProp"]]["Type"]],
			fastPropQ[edgeEnv, First[edgeEnv]["Records"][HoldComplete["letProp"]]["Type"]],
			fastPropQ[edgeEnv, First[edgeEnv]["Records"][HoldComplete["letFastProp"]]["Type"]],
			fastPropQ[cubicalEnv, cubicalIntervalPi],
			propTypeQ[cubicalEnv, cubicalIntervalPi],
			AssociationMap[Function[n, TypeTheoryAxiomClosure[TypeTheoryTerm[n, edgeEnv]][n]], {"polyAt0", "polyAt1", "polyParam", "aliasProp", "aliasSig", "letProp", "letSig", "letFastProp"}],
			TypeTheoryAxiomClosure[TypeTheoryTerm["a", noPropEnv]],
			TypeTheoryAxiomClosure[TypeTheoryTerm["loop", cubicalEnv]],
			TypeTheoryAxiomClosure[TypeTheoryTerm["deepPi", deepAxiomEnv]]
		}
	],
	{
		0,
		True,
		False,
		False,
		Indeterminate,
		Indeterminate,
		True,
		False,
		False,
		<|"polyAt0" -> "Proposition", "polyAt1" -> "Signature", "polyParam" -> "Signature", "aliasProp" -> "Proposition", "aliasSig" -> "Signature", "letProp" -> "Proposition", "letSig" -> "Signature", "letFastProp" -> "Proposition"|>,
		<|"a" -> "Signature", "A" -> "Signature"|>,
		<|"loop" -> "Signature", "A" -> "Signature", "x" -> "Signature"|>,
		<|"deepPi" -> "Proposition", "P" -> "Signature"|>
	},
	TestID -> "Fast-propositionTypeQ-matches-propositionQ-and-handles-aliases-cubical-and-deep-Pi-chains"
]

(* a term, a declaration and a derivation give their properties both ways: object["Properties"] and
   Information[object, "Properties"] are one list, and object[property] and Information[object, property] agree on each *)
VerificationTest[
	With[
		{
			objects = {
				TypeTheoryTerm[2 + 3, prelude],
				prelude["additionZeroRight"],
				prelude["equalityCongruence"],
				prelude[NonNegativeIntegers],
				TypeTheoryAxiom["assumed", 1 + 1 == 2],
				TypeTheoryProofTree[TypeTheoryTerm["equalityReflexivity"[4], prelude]]
			}
		},
		Function[object, {
			object["Properties"] === Information[object, "Properties"],
			! MemberQ[object["Properties"], "Properties"],
			AllTrue[object["Properties"], Function[property, object[property] === Information[object, property]]]
		}] /@ objects
	],
	ConstantArray[{True, True, True}, 6],
	TestID -> "Terms-declarations-and-derivations-give-their-properties-both-ways"
]

VerificationTest[
	With[{tree = TypeTheoryProofTree[TypeTheoryTerm["equalityReflexivity"[4], prelude]]},
		{tree["Properties"], tree["Rule"], Head[tree["Claim"]], tree["Premises"]}
	],
	{{"Rule", "Claim", "Premises"}, "equalityReflexivity", TypeTheoryTerm, {}},
	TestID -> "A-derivation-gives-its-rule-claim-and-premises"
]
