(* ::Package:: *)

(* Surface names for library constants. The keys in the stores, in saved terms and in signatures stay
   exactly as declared. A library may supply more than one reading of a name across environments. *)


(* ::Section:: *)
(*PackageExported*)


PackageExported[HomotopyTransport]
PackageExported[TypeEquivalence]
PackageExported[IsTypeEquivalence]
PackageExported[ExpressionArguments]
PackageExported[OptionType]
PackageExported[MatchResults]
PackageExported[FromStringLiteral]
PackageExported[DecideProposition]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[libraryKey]
PackageScoped[libraryReadings]
PackageScoped[preferredLibraryName]
PackageScoped[librarySpellingQ]


(* ::Section:: *)
(*Usage Messages*)


HomotopyTransport::usage = "HomotopyTransport is the transport term of the HomotopyTypeTheory environment. HomotopyTransport[P, p, b] carries b from P[x] to P[y] along a path p from x to y."
TypeEquivalence::usage = "TypeEquivalence[A, B] is the type of equivalences from A to B in the homotopy or cubical environment."
IsTypeEquivalence::usage = "IsTypeEquivalence[f] is the type of proofs that f is an equivalence, by inverse data in homotopy type theory and by contractible fibers in cubical type theory."
ExpressionArguments::usage = "ExpressionArguments[e] is the sequence of arguments of the expression e, empty for an atom."
OptionType::usage = "OptionType[A] is the type of optional elements of A, either \"none\" or \"some\"[a] for an element a of A."
MatchResults::usage = "MatchResults[A] is the type of the ordered list of results of a match with results in A."
FromStringLiteral::usage = "FromStringLiteral[s] reads the literal string s at the expected type using its IsString instance."
DecideProposition::usage = "DecideProposition[p] computes the Boolean given by the decision of the proposition p."

libraryReadings::usage = "libraryReadings[environment] gives the head substitutions for library spellings with special Wolfram Language readings."
libraryKey::usage = "libraryKey[environment, held] gives the stored key for a preferred spelling in its library or an extension, leaving exact keys alone."
preferredLibraryName::usage = "preferredLibraryName[environment, held] gives a preferred spelling only where it reads back as held."
librarySpellingQ::usage = "librarySpellingQ[held] tests whether held is a preferred library spelling."
libraryPrefixQ::usage = "libraryPrefixQ[environment, home] tests for the exact library prefix in a stand-alone copy."
libraryAncestorQ::usage = "libraryAncestorQ[store, homes] tests whether the store extends one of the named libraries."
$librarySpellings::usage = "$librarySpellings maps held surface spellings to the corresponding held keys and their home libraries."
$preferredNames::usage = "$preferredNames maps held stored keys to preferred spellings for display."


(* ::Section:: *)
(*Function Definitions*)


$librarySpellings = <|
	HoldComplete[HomotopyTransport] -> {HoldComplete[Transport], {"HomotopyTypeTheory"}},
	HoldComplete[TypeEquivalence] -> {HoldComplete[Equivalence], {"HomotopyTypeTheory", "Cubical"}},
	HoldComplete[IsTypeEquivalence] -> {HoldComplete[IsEquivalence], {"HomotopyTypeTheory", "Cubical"}},
	HoldComplete[ExpressionArguments] -> {HoldComplete[Arguments], {"Prelude"}},
	HoldComplete[OptionType] -> {HoldComplete[Option], {"Constructive"}},
	HoldComplete[MatchResults] -> {HoldComplete[Match], {"Prelude"}},
	HoldComplete[FromStringLiteral] -> {HoldComplete[FromString], {"Prelude"}},
	HoldComplete[DecideProposition] -> {HoldComplete[Decide], {"Constructive"}},
	HoldComplete["equivalenceProof"] -> {HoldComplete[EquivalenceProof], {"HomotopyTypeTheory"}},
	HoldComplete["isSet"] -> {HoldComplete[IsSet], {"HomotopyTypeTheory"}},
	HoldComplete["isContractible"] -> {HoldComplete[IsContractible], {"Cubical"}},
	HoldComplete["fiber"] -> {HoldComplete[Fiber], {"Cubical"}}
|>

$preferredNames = AssociationThread[First /@ Values[$librarySpellings], Keys[$librarySpellings]]

libraryAncestorQ[store_Symbol, homes_List] := MemberQ[homes, store["LibraryName"]] ||
	Replace[store["Library"], {base_Symbol /; base =!= None :> libraryAncestorQ[base, homes], _ -> False}]

(* A library exported on its own and then read back has no LibraryName. Require its rules
   and every record in order, never a shared constant name or a file's claim about its origin. *)
libraryPrefixQ[environment_, home_String] := With[{library = environmentNamed[home]},
	environmentQ[library] && environmentRules[environment] === environmentRules[library] &&
		With[{names = environmentNames[library]},
			Take[environmentNames[environment], UpTo[Length[names]]] === names &&
				AllTrue[names, Function[name, constantRecord[environment, name] === constantRecord[library, name]]]
		]
]

librarySpellingQ[held : HoldComplete[_Symbol | _String]] := KeyExistsQ[$librarySpellings, held]
librarySpellingQ[HoldComplete[InductiveRecursor[name_Symbol]]] := librarySpellingQ[HoldComplete[name]]
librarySpellingQ[_] := False

libraryKey[environment : TypeTheoryEnvironment[store_Symbol], held : HoldComplete[_Symbol | _String]] :=
	Replace[Lookup[$librarySpellings, Key[held], None], {
		{key_, homes_} /; ! constantDeclaredQ[environment, held] && constantDeclaredQ[environment, key] &&
			(libraryAncestorQ[store, homes] || AnyTrue[homes, Function[home, libraryPrefixQ[environment, home]]]) :> key,
		_ :> held
	}]
libraryKey[environment_, held : HoldComplete[InductiveRecursor[name_Symbol]]] /; librarySpellingQ[held] && ! constantDeclaredQ[environment, held] :=
	Replace[libraryKey[environment, HoldComplete[name]], HoldComplete[key_] :> HoldComplete[InductiveRecursor[key]]]
libraryKey[_, held_] := held

preferredLibraryName[environment_, held_] := Replace[Lookup[$preferredNames, Key[held], None], {
	name_HoldComplete /; libraryKey[environment, name] === held :> name,
	_ :> held
}]

(* Translate only the three heads with special Wolfram Language readings. Resolve them before
   stripping type ascriptions so a string literal still receives the requested interpretation. *)
libraryReadings[environment_] := {
	HoldPattern[ExpressionArguments] /; libraryKey[environment, HoldComplete[ExpressionArguments]] === HoldComplete[Arguments] :> Arguments,
	HoldPattern[DecideProposition] /; libraryKey[environment, HoldComplete[DecideProposition]] === HoldComplete[Decide] :> Decide,
	HoldPattern[FromStringLiteral] /; libraryKey[environment, HoldComplete[FromStringLiteral]] === HoldComplete[FromString] :> FromString
}
