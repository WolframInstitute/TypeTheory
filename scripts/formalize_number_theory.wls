#!/usr/bin/env wolframscript
(* ::Package:: *)

(* What TypeTheoryFormalize makes of number-theory definitions as they are written in the Wolfram Language: the shapes
   of PureMath's own (CongruentQ, FermatPseudoprimeQ) and the definitions that a proof of Fermat's little theorem
   needs. For each definition it prints whether it is read as a definition or left an axiom that the function computes,
   and the count of definitions at the end. It is the baseline of docs/notes/SuperfunctionsInNumberTheory.md, whose
   table it prints again as the elaborator grows.

       wolframscript -f scripts/formalize_number_theory.wls [environment]

   The environment is "NumberTheory" by default, which gives Divisible and PowerMod their meanings; "Integers" shows what
   the reading does without them. It needs the paclet Wolfram/Kernel, or Wolfram/KernelCompiler as it was named before,
   as TypeTheoryFormalize does: installed, or in the directory KERNELCOMPILER_DIR names, as on a machine where it is not
   installed. *)

Replace[Environment["KERNELCOMPILER_DIR"], directory_String /; DirectoryQ[directory] :> PacletDirectoryLoad[directory]]

PacletDirectoryLoad[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]]

Needs["WolframInstitute`TypeTheory`"]

(* Mod and Equal on plain integer patterns *)
congruentByMod[a_Integer, b_Integer, m_Integer] := Mod[a - b, m] == 0
dividesByMod[d_Integer, n_Integer] := Mod[n, d] == 0
(* recursion on a natural number *)
factorialByRecursion[0] = 1
factorialByRecursion[n_Integer] /; n > 0 := n factorialByRecursion[n - 1]
(* a condition with a definition after it *)
absoluteByCondition[n_Integer /; n >= 0] := n
absoluteByCondition[n_Integer] := -n
(* SameQ in place of Equal *)
congruentBySameQ[a_Integer, b_Integer, m_Integer] := Mod[a - b, m] === 0
(* PureMath's CongruentQ: a pattern test and a catch-all *)
congruentAsPureMath[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]
congruentAsPureMath[___] := False
congruentWithPatternTest[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]
congruentByDivisible[a_Integer, b_Integer, m_Integer] := Divisible[a - b, m]
(* a condition on the one rule *)
congruentWithCondition[a_Integer, b_Integer, m_Integer] /; m > 0 := Mod[a - b, m] == 0
(* the guard as an If of propositions *)
congruentByIf[a_Integer, b_Integer, m_Integer] := If[m > 0, Mod[a - b, m] == 0, False]
(* a conjunction *)
oddAboveOne[n_Integer] := n > 1 && Mod[n, 2] == 1
(* a call of a formalized predicate *)
congruentByDivides[a_Integer, b_Integer, m_Integer] := dividesByMod[m, a - b]
(* pattern tests that say a natural number *)
doubleOfPositive[n_Integer?Positive] := 2 n
squareOfNonNegative[n_Integer?NonNegative] := n^2
(* PureMath's FermatPseudoprimeQ *)
pseudoprimeAsPureMath[n_Integer, a_Integer] := (PowerMod[a, n - 1, n] === 1) /; n > 1
(* Pascal's rule, written two ways *)
binomialByPascal[n_, 0] := 1
binomialByPascal[0, k_] := 0
binomialByPascal[n_, k_] := binomialByPascal[n - 1, k - 1] + binomialByPascal[n - 1, k]
binomialByPascalGuarded[0, k_Integer] := If[k == 0, 1, 0]
binomialByPascalGuarded[n_Integer, k_Integer] /; n > 0 := binomialByPascalGuarded[n - 1, k - 1] + binomialByPascalGuarded[n - 1, k]
(* trial division over a range *)
primeByTrialDivision[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Mod[n, #] != 0 &]
(* recursions that are not structural *)
gcdByEuclid[a_, 0] := a
gcdByEuclid[a_, b_] := gcdByEuclid[b, Mod[a, b]]
powerModBySquaring[a_, 0, m_] := Mod[1, m]
powerModBySquaring[a_, n_, m_] := If[EvenQ[n], Mod[powerModBySquaring[a, Quotient[n, 2], m]^2, m], Mod[a powerModBySquaring[a, n - 1, m], m]]
(* a sum with an iterator *)
sumOfSquares[n_Integer] := Sum[k^2, {k, 0, n}]

environmentName = Replace[Rest[$ScriptCommandLine], {{name_String, ___} :> name, _ -> "NumberTheory"}]

Print["in TypeTheoryEnvironment[\"", environmentName, "\"]"]

(* the first formalization loads the compiler and builds the environment, near a minute on a slow machine, which is no
   part of the time a definition has *)
With[{name = environmentName}, TypeTheoryFormalize[dividesByMod, name]]

(* "definition", "definition, untyped" where its arguments got no types, "axiom" with the reason the axiom's annotation
   gives, or the tag of a Failure; the environment's name goes in by With, as TypeTheoryFormalize holds its arguments *)
SetAttributes[formalizationKind, HoldFirst]
formalizationKind[symbol_] := Replace[
	With[{name = environmentName}, TimeConstrained[MemoryConstrained[TypeTheoryFormalize[symbol, name], 2 * 10^9, "MemoryCapped"], 60, "TimedOut"]],
	{
		{___, _TypeTheoryDefinition} :> "definition",
		{___, TypeTheoryAxiom[___, "Annotation" -> annotation_Association, ___]} :> "axiom: " <> Lookup[annotation, "NotRead", "?"] <> ": " <> Lookup[annotation, "Message", ""],
		{___, _TypeTheoryAxiom} -> "axiom",
		failure_Failure :> failure["Tag"],
		other_ :> ToString[other]
	}
]

SetAttributes[typedDefinitionQ, HoldFirst]
typedDefinitionQ[symbol_] := With[{name = environmentName}, ! FreeQ[TypeTheoryFormalize[symbol, name], _Typed]]

kinds = Map[
	Function[symbol,
		With[{kind = formalizationKind[symbol]},
			SymbolName[Unevaluated[symbol]] -> If[kind === "definition" && ! typedDefinitionQ[symbol], "definition, untyped", kind]
		],
		HoldFirst
	],
	Unevaluated[{
		congruentByMod, dividesByMod, factorialByRecursion, absoluteByCondition, congruentBySameQ, congruentAsPureMath,
		congruentWithPatternTest, congruentByDivisible, congruentWithCondition, congruentByIf, oddAboveOne, congruentByDivides,
		doubleOfPositive, squareOfNonNegative, pseudoprimeAsPureMath, binomialByPascal, binomialByPascalGuarded,
		primeByTrialDivision, gcdByEuclid, powerModBySquaring, sumOfSquares
	}]
]

Scan[Function[kind, Print[StringPadRight[First[kind], 28], Last[kind]]], kinds]

Print[Count[kinds, _ -> _String?(StringStartsQ["definition"])], " of ", Length[kinds], " are definitions"]
