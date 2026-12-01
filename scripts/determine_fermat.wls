#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Fermat's little theorem as a chain of statements, each given to TypeTheoryDetermine in the environment of the
   theorems before it; the proof Determine finds enters the environment as a theorem, and the chain stops at the first
   statement it does not prove. Nothing is assumed: the vocabulary is TypeTheoryEnvironment["NumberTheory"], whose
   Binomial identities and cancellation of a unit by a prime are theorems by script, and the partial binomial sums
   defined here, the sum of Binomial[n, k] a^k for k up to m, until elaboration reads Sum. It prints each step's time
   and status, and is the measure of docs/notes/SuperfunctionsInNumberTheory.md.

       wolframscript -f scripts/determine_fermat.wls [timeConstraint]

   The time constraint of each step is 120 seconds by default; each runs within 3 GB. A full run takes 53 to 80 s on a
   W15 pod. *)

PacletDirectoryLoad[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]]

Needs["WolframInstitute`TypeTheory`"]

timeConstraint = Replace[Rest[$ScriptCommandLine], {{value_String, ___} :> ToExpression[value], _ -> 120}]

vocabulary = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["binomialSum", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			Binomial[n, 0] a^0,
			Function[{Typed[j, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + Binomial[n, j + 1] a^(j + 1)],
			m
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]]
}]

current = vocabulary
total = 0

(* the statement determined in the environment so far, its proof added as a theorem; Abort at the first not proved *)
SetAttributes[chain, HoldRest]
chain[name_String, statement_] := With[
	{timed = AbsoluteTiming[MemoryConstrained[TypeTheoryDetermine[statement, current, TimeConstraint -> timeConstraint, ProgressReporting -> False], 3*^9, "OutOfMemory"]]},
	total = total + First[timed];
	Print[name, ": ", ToString[NumberForm[First[timed], {6, 1}]], " s, ", Replace[Last[timed], {result_Association :> result["Status"], other_ :> other}]];
	If[ MatchQ[Last[timed], _Association] && Last[timed]["Status"] === "Proved",
		With[{next = TypeTheoryEnvironment[current, {TypeTheoryTheorem[name, Last[timed]["Proof"]]}]},
			If[FailureQ[next], (Print["  not accepted: ", next["Message"]]; Abort[]), current = next]
		],
		(Print["  the chain stops"]; Abort[])
	]
]

chain["binomialSumZero", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, "binomialSum"[n, a, 0] == 1]]
chain["binomialSumSuccessor", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "binomialSum"[n, a, m + 1] == "binomialSum"[n, a, m] + Binomial[n, m + 1] a^(m + 1)]]
chain["primeDividesBinomial", ForAll[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[k + 1 < p, Mod[Binomial[p, k + 1], p] == 0]]]]
chain["binomialSumPascal", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "binomialSum"[n + 1, a, m + 1] == "binomialSum"[n, a, m + 1] + a "binomialSum"[n, a, m]]]
chain["binomialTheorem", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, (a + 1)^n == "binomialSum"[n, a, n]]]
chain["binomialSumBelowPrime", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[m < p, Mod["binomialSum"[p, a, m], p] == 1]]]]
chain["freshmansDream", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[(a + 1)^p, p] == Mod[a^p + 1, p]]]]
chain["fermatLittleTheorem", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[a^p, p] == Mod[a, p]]]]

(* and as PureMath states it, with the congruence as TypeTheoryFormalize reads PureMath's CongruentQ: m > 0 and m divides
   a - b in the integers *)
current = TypeTheoryEnvironment[current, {
	TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]
}]
chain["fermatLittleTheoremCongruent", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], "congruent"[a^p, a, p]]]]

Print["Fermat's little theorem, every step by TypeTheoryDetermine, in ", ToString[NumberForm[total, {6, 1}]], " s; axioms beyond the library's: ", Length[Information[current, "Axioms"]] - Length[Information[TypeTheoryEnvironment["NumberTheory"], "Axioms"]]]
