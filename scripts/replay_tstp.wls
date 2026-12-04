#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Whether a prover's TSTP proof of a library theorem proves it step by step in TypeTheory's kernel, as
   TypeTheoryFindProof proves a goal from a prover's proof:

       wolframscript -f scripts/replay_tstp.wls LIBRARY THEOREM FILE [PREMISE ...]

   THEOREM is a theorem of the library, named as the library names it (divisibleMultiple, or a symbol's name). FILE is
   the TSTP text of a proof of its statement as a TPTP problem in TFA. The premises are the theorems, axioms and
   definitions PREMISE, or else those whose axioms the proof cites, by their names in the problem: a theorem's name, or
   definition_ and a defined constant's name. The script writes the problem as TypeTheoryFindProof would send it with
   those premises, reads the proof (Proofs/TSTP.wl), proves each step again in the kernel's terms (Proofs/Reconstruction.wl)
   and checks the proof of the statement with the kernel. It prints "proved" with the time, or "not proved" with the step
   that is not and why, and exits 0 or 1. The proof's problem may have more axioms than these premises, as a problem of
   scripts/export_tptp.wls with realistic premises does: only those its proof cites matter. The theorem is never its own
   premise. On a Prime worker, starting and loading NumberTheory takes about 40 s, and the re-proof of the 64 records of
   divisibleMultiple's proof (Tests/Proofs/Fixtures/DivisibleMultiple.tstp) 18 s, within 0.4 GB. *)

PacletDirectoryLoad[FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]]

Needs["WolframInstitute`TypeTheory`"]

(* in the scope of the paclet, for its first-order translation and re-proof; the names defined here are none of its own *)
Begin["WolframInstitute`TypeTheory`PackageScope`"]

{library, theorem, file, named} = Replace[Rest[$ScriptCommandLine], {
	{library_String, theorem_String, file_String, premises___String} :> {library, theorem, ExpandFileName[file], {premises}},
	_ :> (Print["wolframscript -f scripts/replay_tstp.wls LIBRARY THEOREM FILE [PREMISE ...]"]; Exit[2])
}]

environment = TypeTheoryEnvironment[library]
If[FailureQ[environment], Print["not proved: ", library, " is no library: ", environment]; Exit[1]]

(* a name as the library declares it: the string, or else the symbol of that name; and back *)
constantName[name_String] := If[constantDeclaredQ[environment, HoldComplete[name]], HoldComplete[name], ToExpression[name, InputForm, HoldComplete]]

constantString[HoldComplete[name_String]] := name
constantString[HoldComplete[name_]] := ToString[Unevaluated[name], InputForm]

text = Quiet[ReadString[file]]
If[! StringQ[text], Print["not proved: ", file, " cannot be read"]; Exit[1]]

derivation = tstpDerivation[text]
If[FailureQ[derivation], Print["not proved: the proof does not read: ", derivation["Message"]]; Exit[1]]

name = constantName[theorem]
If[! constantDeclaredQ[environment, name], Print["not proved: ", theorem, " is no constant of ", library]; Exit[1]]

statement = constantRecord[environment, name]["Type"]

(* the premises whose axioms the proof cites, read back through the words the library's names get; the conjecture's
   source names the theorem, and the theorem is never its own premise, which would prove it from itself *)
libraryNames = Association[Reverse /@ Normal[tptpNames[environmentNames[environment]]]]

citedPremise[axiom_String] := Lookup[libraryNames, StringReplace[axiom, StartOfString ~~ "definition_" -> ""], Nothing]

citedAxioms = Lookup[Select[derivation, KeyExistsQ[#, "Axiom"] && #["Role"] =!= "conjecture" &], "Axiom"]

premiseNames = DeleteCases[DeleteDuplicates[If[named === {}, citedPremise /@ citedAxioms, constantName /@ named]], name]

premises = Association[Function[premise, Replace[firstOrderPremise[environment, premise], {
	None :> (Print["  left out: ", constantString[premise], ", which states no first-order formula"]; Nothing),
	formula_ :> premise -> formula
}]] /@ premiseNames]

formula = Replace[catchKernelFailure[firstOrderFormula[environment, statement]], failure_Failure :> (
	Print["not proved: the statement of ", theorem, " is no first-order formula: ", failure["Message"]];
	Exit[1]
)]

Print[theorem, " in ", library, " from ", Length[premises], " premises: ", StringRiffle[constantString /@ Keys[premises], ", "]]

{seconds, proof} = AbsoluteTiming[derivationProof[environment, statement, firstOrderProblem[environment, formula, premises], text]]

If[ FailureQ[proof],
	Print["not proved (", Round[seconds, 0.1], " s): ", proof["Message"]];
	Exit[1],
	Print["proved (", Round[seconds, 0.1], " s): the kernel checks the proof the ", Length[derivation], " records give"];
	Exit[0]
]
