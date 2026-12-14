(* ::Package:: *)

(* Tests for user-declared overloads: an axiom or a definition declared with "Overloads" -> operation is one more
   meaning of the operation, chosen by the types as the integers' and rationals' operations are.
   Run with: TestReport["TypeTheory/Tests/Elaboration/Overloads.wlt"] from the repository root. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

polynomials = TypeTheoryEnvironment[{
	TypeTheoryAxiom["Polynomials", TypeUniverse[1]],
	TypeTheoryAxiom["polynomialAddition", TypeSpecifier[{"Polynomials", "Polynomials"} -> "Polynomials"], "Overloads" -> Plus],
	TypeTheoryAxiom["polynomialPower", TypeSpecifier[{"Polynomials", Naturals} -> "Polynomials"], "Overloads" -> Power],
	TypeTheoryAxiom["polynomialNegation", TypeSpecifier[{"Polynomials"} -> "Polynomials"], "Overloads" -> Minus],
	TypeTheoryAxiom[FormSpace, TypeSpecifier[{Naturals} -> TypeUniverse[1]]],
	TypeTheoryAxiom["formAddition", ForAll[{TypedImplicit[k, Naturals]}, TypeSpecifier[{FormSpace[k], FormSpace[k]} -> FormSpace[k]]], "Overloads" -> Plus],
	TypeTheoryAxiom["formPower", ForAll[{TypedImplicit[k, Naturals], Typed[f, FormSpace[k]], Typed[n, Naturals]}, FormSpace[k n]], "Overloads" -> Power]
}]


VerificationTest[
	{
		First[TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, "Polynomials"]}, x^2 + x], polynomials]]],
		First[TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, "Polynomials"]}, -x], polynomials]]],
		First[WeakHeadNormalForm[TypeTheoryTerm[Function[{Typed[x, "Polynomials"]}, x^2 + x], polynomials]]],
		First[TypeTheoryType[TypeTheoryTerm[2 + 3, polynomials]]]
	},
	{
		"Polynomials" -> "Polynomials",
		"Polynomials" -> "Polynomials",
		Function[{Typed[x, "Polynomials"]}, "polynomialAddition"["polynomialPower"[x, 2], x]],
		NonNegativeIntegers
	},
	TestID -> "An-operation-declared-to-overload-Plus-is-chosen-by-the-types"
]

VerificationTest[
	First[TypeTheoryType[TypeTheoryTerm[Function[{Typed[e, FormSpace[4]], Typed[g, FormSpace[6]]}, e^3 + g^2], polynomials]]],
	FormSpace[4] -> FormSpace[6] -> FormSpace[12],
	TestID -> "An-overload-with-an-implicit-argument-is-solved-through-computation"
]

VerificationTest[
	FreeQ[First[ToBoxes[WeakHeadNormalForm[TypeTheoryTerm[Function[{Typed[x, "Polynomials"]}, {x^2 + x, -x}], polynomials]]]], "\"polynomialAddition\"" | "\"polynomialPower\"" | "\"polynomialNegation\""],
	True,
	TestID -> "An-overloading-constant-shows-as-its-operation"
]

VerificationTest[
	{
		MatchQ[TypeTheoryCheck[polynomials], _Success],
		Normal[TypeTheoryEnvironment[TypeTheoryEnvironment[], Normal[polynomials]]] === Normal[polynomials],
		polynomials["polynomialAddition"],
		TypeTheoryEnvironment[{TypeTheoryAxiom["thing", Naturals, "Overloads" -> Sin]}]["Tag"]
	},
	{True, True, TypeTheoryAxiom["polynomialAddition", "Polynomials" -> "Polynomials" -> "Polynomials", "Overloads" -> Plus], "OverloadedOperation"},
	TestID -> "Overloads-replay-read-back-and-name-only-the-operations-that-take-them"
]


(* a declaration read back for showing has an overloading constant as its operation, as a term shows it; read back
   exactly, it keeps the constant *)
VerificationTest[
	With[{selfEqual = TypeTheoryEnvironment[polynomials, {
		TypeTheoryTheorem["selfEqual", ForAll[{Typed[x, "Polynomials"]}, x^2 + x == x^2 + x], Function[{Typed[x, "Polynomials"]}, "equalityReflexivity"[x^2 + x]]]
	}]},
		{
			FreeQ[selfEqual["selfEqual"], "polynomialAddition" | "polynomialPower"],
			! FreeQ[selfEqual["selfEqual"], Plus] && ! FreeQ[selfEqual["selfEqual"], Power],
			! FreeQ[Normal[selfEqual], "polynomialAddition"]
		}
	],
	{True, True, True},
	TestID -> "A-declaration-shown-has-an-overloading-constant-as-its-operation"
]

(* In an overload trial a list literal already fits the list domain. Do not
   give it a proof to make it fit the subtype as well. An explicit ascription
   can select the other meaning. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Prelude", {
		TypeTheoryDefinition["nonemptyNaturalListSample", Subtype[Function[{Typed[v, {Naturals}]}, Length[v] > 0]]],
		TypeTheoryDefinition["nonemptyAddition", Function[{Typed[x, "nonemptyNaturalListSample"], Typed[n, Naturals]}, n + 10], "Overloads" -> Plus],
		TypeTheoryDefinition["listAddition", Function[{Typed[x, {Naturals}], Typed[n, Naturals]}, Length[x] + n], "Overloads" -> Plus]
	}]},
		{
			First[NormalForm[TypeTheoryTerm[{1} + 2, environment]]],
			First[NormalForm[TypeTheoryTerm[{} + 2, environment]]],
			First[NormalForm[TypeTheoryTerm[Typed[{1}, "nonemptyNaturalListSample"] + 2, environment]]],
			First[NormalForm[TypeTheoryTerm[1 + 2, environment]]]
		}
	],
	{3, 2, 12, 3},
	TestID -> "Choosing-an-overload-preserves-the-list-meaning-of-a-literal"
]

(* A fraction has its ordinary arithmetic meaning in an overloaded sum.
   A value already checked at a named subtype picks the other meaning. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Rationals", {
		TypeTheoryDefinition["positiveFractionSample", Subtype[Typed[q, Rationals] |-> q > 0]],
		TypeTheoryDefinition["exampleHalf", Typed[1/2, "positiveFractionSample"]],
		TypeTheoryDefinition["addAtSubtype", Function[{Typed[x, "positiveFractionSample"], Typed[n, Naturals]}, n + 10], "Overloads" -> Plus]
	}]},
		{
			TypeTheoryProof[1/2 + 2 == 5/2, environment, {"Decide"}]["Goals"],
			First[NormalForm[TypeTheoryTerm["exampleHalf" + 2, environment]]],
			First[NormalForm[TypeTheoryTerm[1 + 2, environment]]]
		}
	],
	{{}, 12, 3},
	TestID -> "The-conversion-of-a-fraction-to-a-subtype-does-not-choose-a-different-overload"
]
