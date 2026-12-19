(* ::Package:: *)

(* Library names are declaration keys. A term-valued symbol is held during lookup. *)

PacletDirectoryLoad[Directory[]]
Needs["WolframInstitute`TypeTheory`"]

homotopy = TypeTheoryEnvironment["HomotopyTypeTheory"]
cubical = TypeTheoryEnvironment["Cubical"]
prelude = TypeTheoryEnvironment["Prelude"]

VerificationTest[
	Intersection[
		Last[StringSplit[#, "`"]] & /@ Names["WolframInstitute`TypeTheory`*"],
		{"Transport", "Equivalence", "IsEquivalence", "Arguments", "Match", "Option", "Decide",
			"FromString", "EquivalenceProof", "IsSet", "IsContractible", "Fiber"}
	],
	{},
	TestID -> "The-package-exports-no-superseded-library-names"
]

VerificationTest[
	{
		Head[homotopy[TypeEquivalence]], Head[cubical[TypeEquivalence]],
		Head[homotopy[IsTypeEquivalence]], Head[cubical[IsTypeEquivalence]],
		KeyExistsQ[homotopy, "equivalenceProof"], KeyExistsQ[homotopy, "isSet"],
		KeyExistsQ[cubical, "fiber"], KeyExistsQ[cubical, "isContractible"],
		Keys[homotopy] === ReleaseHold /@ Keys[TypeTheorySignature[homotopy]["Records"]],
		KeyExistsQ[TypeTheorySignature[homotopy]["Records"], HoldComplete[HomotopyTransport]],
		And @@ (KeyExistsQ[prelude, #] & /@ {DecideProposition, OptionType, InductiveRecursor[OptionType],
			ExpressionArguments, MatchResults, FromStringLiteral})
	},
	Join[{TypeTheoryInductiveType, TypeTheoryDefinition, TypeTheoryInductiveType, TypeTheoryDefinition}, ConstantArray[True, 7]],
	TestID -> "Library-keys-identify-the-declarations-in-each-environment-and-its-signature"
]

VerificationTest[
	Module[{key = HomotopyTransport, calls = 0},
		{
			key === TypeTheoryTerm[HomotopyTransport, "HomotopyTypeTheory"] && KeyExistsQ[homotopy, key],
			TypeTheoryType[HomotopyTransport] === TypeTheoryType[TypeTheoryTerm[HomotopyTransport, homotopy]],
			homotopy[key] === homotopy[HomotopyTransport],
			homotopy[(calls++; "univalence")] === homotopy["univalence"], calls,
			WeakHeadNormalForm[TypeTheoryTerm[HomotopyTransport[X |-> X, "equalityReflexivity"[Booleans], "true"], homotopy]]
		}
	],
	{True, True, True, True, 1, TypeTheoryTerm["true", homotopy]},
	TestID -> "Transport-has-a-term-value-and-computed-lookup-keys-evaluate-once"
]

VerificationTest[
	With[{unrelated = TypeTheoryEnvironment[TypeTheoryEnvironment[], TypeTheoryAxiom["transport", TypeUniverse[1]]]},
		{
			KeyExistsQ[unrelated, "transport"], KeyExistsQ[unrelated, HomotopyTransport],
			MissingQ[unrelated[HomotopyTransport]], FailureQ[TypeTheoryType[HomotopyTransport, unrelated]],
			FailureQ[TypeTheoryType[HomotopyTransport, cubical]],
			FailureQ[TypeTheoryEnvironment[homotopy, TypeTheoryTheorem["forged", False, HomotopyTransport]]]
		}
	],
	{True, False, True, True, True, True},
	TestID -> "An-unrelated-constant-cannot-supply-transport-or-certify-a-forged-theorem"
]

VerificationTest[
	{
		FailureQ[TypeTheoryEnvironment[cubical, TypeTheoryAxiom["fiber", Booleans]]],
		WeakHeadNormalForm[TypeTheoryTerm[(Typed["fiber", Booleans] |-> "fiber")["true"], cubical]],
		WeakHeadNormalForm[TypeTheoryTerm[(Typed[OptionType, Booleans] |-> OptionType)["false"], prelude]]
	},
	{True, TypeTheoryTerm["true", cubical], TypeTheoryTerm["false", prelude]},
	TestID -> "A-binder-can-shadow-a-declaration-but-an-extension-cannot-redeclare-it"
]

VerificationTest[
	{
		TypeTheoryExpression[TypeTheoryTerm[DecideProposition[2 <= 3]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[{ExpressionArguments[readingHead[1, 2, 3]]}], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[FromStringLiteral["true"]], HoldComplete],
		DefinitionallyEqualQ[TypeTheoryTerm[FromStringLiteral["true"]], TypeTheoryTerm["string"[{116, 114, 117, 101}]]],
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2 == 2], prelude]],
		MatchQ[TypeTheoryType["fiber"["not", "true"], cubical], _TypeTheoryTerm]
	},
	{HoldComplete[2 <= 3], HoldComplete[{Sequence @@ readingHead[1, 2, 3]}], HoldComplete["true"], True, TypeTheoryTerm["true", prelude], True},
	TestID -> "The-Wolfram-reading-and-the-checked-computation-use-the-same-library-operations"
]

VerificationTest[
	With[{boxes = ToBoxes[HomotopyTransport], declaration = ToBoxes[homotopy[HomotopyTransport]]},
		{
			! FreeQ[First[boxes], "HomotopyTransport"],
			! FreeQ[First[declaration], "HomotopyTransport"],
			MatchQ[boxes, InterpretationBox[_, TypeTheoryTerm[HomotopyTransport, "HomotopyTypeTheory"]]],
			MatchQ[declaration, InterpretationBox[_, TypeTheoryDefinition[HomotopyTransport, ___]]]
		}
	],
	{True, True, True, True},
	TestID -> "Boxes-display-and-copy-the-same-transport-name"
]

VerificationTest[
	Module[{directory = CreateDirectory[], file, loaded, results},
		results = Table[
			file = FileNameJoin[{directory, "homotopy." <> suffix}];
			Export[file, homotopy];
			loaded = TypeTheoryEnvironment[File[file], "Check" -> True];
			{
				Keys[loaded] === Keys[homotopy],
				TypeTheorySignature[loaded] === TypeTheorySignature[homotopy],
				loaded[HomotopyTransport] === homotopy[HomotopyTransport],
				loaded["isSet"] === homotopy["isSet"]
			},
			{suffix, {"wxf", "tte"}}
		];
		DeleteDirectory[directory, DeleteContents -> True];
		results
	],
	ConstantArray[True, {2, 4}],
	TestID -> "Standalone-library-files-keep-their-ordered-keys-and-signatures"
]
