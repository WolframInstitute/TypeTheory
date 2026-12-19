(* ::Package:: *)

(* A preferred spelling and its stored key have one declaration, type and signature. *)

PacletDirectoryLoad[Directory[]]
Needs["WolframInstitute`TypeTheory`"]

homotopy = TypeTheoryEnvironment["HomotopyTypeTheory"]
cubical = TypeTheoryEnvironment["Cubical"]
prelude = TypeTheoryEnvironment["Prelude"]

sameDeclarationQ::usage = "sameDeclarationQ[environment, spelling, key] compares the declaration, type, dependencies and signature under both names."
SetAttributes[sameDeclarationQ, HoldRest]
sameDeclarationQ[environment_, spelling_, key_] := And[
	KeyExistsQ[environment, spelling],
	environment[spelling] === environment[key],
	MatchQ[TypeTheoryType[spelling, environment], _TypeTheoryTerm],
	TypeTheoryType[spelling, environment] === TypeTheoryType[key, environment],
	TypeTheoryAxiomClosure[TypeTheoryTerm[spelling, environment]] === TypeTheoryAxiomClosure[TypeTheoryTerm[key, environment]],
	TypeTheorySignature[environment, spelling] === TypeTheorySignature[environment, key]
]

VerificationTest[
	{
		sameDeclarationQ[homotopy, HomotopyTransport, Transport],
		sameDeclarationQ[homotopy, TypeEquivalence, Equivalence],
		sameDeclarationQ[homotopy, IsTypeEquivalence, IsEquivalence],
		sameDeclarationQ[homotopy, "isSet", IsSet],
		sameDeclarationQ[homotopy, "equivalenceProof", EquivalenceProof],
		sameDeclarationQ[cubical, TypeEquivalence, Equivalence],
		sameDeclarationQ[cubical, IsTypeEquivalence, IsEquivalence],
		sameDeclarationQ[cubical, "fiber", Fiber],
		sameDeclarationQ[cubical, "isContractible", IsContractible],
		Head[homotopy[TypeEquivalence]], Head[cubical[TypeEquivalence]]
	},
	Join[ConstantArray[True, 9], {TypeTheoryInductiveType, TypeTheoryDefinition}],
	TestID -> "Homotopy-and-cubical-spellings-resolve-in-their-own-libraries"
]

VerificationTest[
	{
		sameDeclarationQ[prelude, DecideProposition, Decide],
		sameDeclarationQ[prelude, OptionType, Option],
		sameDeclarationQ[prelude, InductiveRecursor[OptionType], InductiveRecursor[Option]],
		sameDeclarationQ[prelude, ExpressionArguments, Arguments],
		sameDeclarationQ[prelude, MatchResults, Match],
		sameDeclarationQ[prelude, FromStringLiteral, FromString],
		sameDeclarationQ[TypeTheoryEnvironment["Constructive"], OptionType, Option],
		Keys[homotopy] === ReleaseHold /@ Keys[TypeTheorySignature[homotopy]["Records"]],
		MemberQ[Keys[homotopy], Transport] && ! MemberQ[Keys[homotopy], "isSet"]
	},
	ConstantArray[True, 9],
	TestID -> "Library-spellings-include-recursor-names-without-adding-any-records"
]

VerificationTest[
	Module[{key = HomotopyTransport, calls = 0},
		{
			key === TypeTheoryTerm[Transport, "HomotopyTypeTheory"],
			TypeTheoryType[HomotopyTransport] === TypeTheoryType[Transport, homotopy],
			homotopy[key] === homotopy[Transport],
			homotopy[(calls++; "univalence")] === homotopy["univalence"], calls,
			WeakHeadNormalForm[TypeTheoryTerm[HomotopyTransport[X |-> X, "equalityReflexivity"[Booleans], "true"], homotopy]]
		}
	],
	{True, True, True, True, 1, TypeTheoryTerm["true", homotopy]},
	TestID -> "Transport-has-a-term-value-and-computed-lookup-keys-evaluate-once"
]

VerificationTest[
	With[{unrelated = TypeTheoryEnvironment[TypeTheoryEnvironment[], {TypeTheoryAxiom[Transport, TypeUniverse[1]], TypeTheoryAxiom[Option, TypeUniverse[1]]}]},
		{
			KeyExistsQ[unrelated, Transport], KeyExistsQ[unrelated, HomotopyTransport], KeyExistsQ[unrelated, OptionType],
			MissingQ[unrelated[HomotopyTransport]], FailureQ[TypeTheoryType[HomotopyTransport, unrelated]],
			FailureQ[TypeTheoryType[HomotopyTransport, cubical]],
			FailureQ[TypeTheoryEnvironment[homotopy, TypeTheoryTheorem["forged", False, HomotopyTransport]]]
		}
	],
	{True, False, False, True, True, True, True},
	TestID -> "An-unrelated-constant-cannot-supply-transport-or-certify-a-forged-theorem"
]

VerificationTest[
	With[{extension = TypeTheoryEnvironment[cubical, TypeTheoryAxiom["fiber", Booleans]]},
		{
			Head[extension["fiber"]], Head[extension[Fiber]], TypeTheoryType["fiber", extension] === TypeTheoryTerm[Booleans, extension],
			sameDeclarationQ[extension, "isContractible", IsContractible],
			WeakHeadNormalForm[TypeTheoryTerm[(Typed["fiber", Booleans] |-> "fiber")["true"], cubical]],
			WeakHeadNormalForm[TypeTheoryTerm[(Typed[OptionType, Booleans] |-> OptionType)["false"], prelude]]
		}
	],
	{TypeTheoryAxiom, TypeTheoryDefinition, True, True, TypeTheoryTerm["true", cubical], TypeTheoryTerm["false", prelude]},
	TestID -> "An-exact-key-or-a-binder-shadows-a-library-spelling"
]

VerificationTest[
	{
		TypeTheoryExpression[TypeTheoryTerm[DecideProposition[2 <= 3]], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[{ExpressionArguments[readingHead[1, 2, 3]]}], HoldComplete],
		TypeTheoryExpression[TypeTheoryTerm[FromStringLiteral["true"]], HoldComplete],
		DefinitionallyEqualQ[TypeTheoryTerm[FromStringLiteral["true"]], TypeTheoryTerm["string"[{116, 114, 117, 101}]]],
		WeakHeadNormalForm[TypeTheoryTerm[DecideProposition[2 == 2], prelude]],
		WeakHeadNormalForm[TypeTheoryTerm["fiber"["not", "true"], cubical]] === WeakHeadNormalForm[TypeTheoryTerm[Fiber["not", "true"], cubical]]
	},
	{HoldComplete[2 <= 3], HoldComplete[{Sequence @@ readingHead[1, 2, 3]}], HoldComplete["true"], True, TypeTheoryTerm["true", prelude], True},
	TestID -> "The-Wolfram-reading-and-the-checked-computation-use-the-same-library-operations"
]

VerificationTest[
	With[{boxes = ToBoxes[HomotopyTransport], declaration = ToBoxes[homotopy[HomotopyTransport]]},
		{
			! FreeQ[First[boxes], "HomotopyTransport"],
			! FreeQ[First[declaration], "HomotopyTransport"],
			MatchQ[boxes, InterpretationBox[_, TypeTheoryTerm[Transport, "HomotopyTypeTheory"]]],
			MatchQ[declaration, InterpretationBox[_, TypeTheoryDefinition[Transport, ___]]]
		}
	],
	{True, True, True, True},
	TestID -> "Boxes-show-the-preferred-name-and-keep-the-original-expression-for-copying"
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
				loaded[HomotopyTransport] === homotopy[Transport],
				loaded["isSet"] === homotopy[IsSet]
			},
			{suffix, {"wxf", "tte"}}
		];
		DeleteDirectory[directory, DeleteContents -> True];
		results
	],
	ConstantArray[True, {2, 4}],
	TestID -> "Standalone-library-files-keep-their-ordered-keys-and-preferred-spellings"
]
