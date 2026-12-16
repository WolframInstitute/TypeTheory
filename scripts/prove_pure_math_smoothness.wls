#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Power smoothness implies smoothness. The two predicates come from
   the loaded package. All intermediate claims are theorems with proof
   terms, including the comparison of a prime with the power dividing n.

       wolframscript -f scripts/prove_pure_math_smoothness.wls path/to/PureMath

   Give the directory containing PacletInfo.wl. Wolfram/Kernel, or
   Wolfram/KernelCompiler as it was named before, must be installed or its directory given by KERNELCOMPILER_DIR. *)

arguments = Rest[$ScriptCommandLine]
If[Length[arguments] =!= 1 || ! FileExistsQ[FileNameJoin[{First[arguments], "PacletInfo.wl"}]],
	Print["Expected the directory of the PureMath paclet."];
	Exit[1]
]

pureMathDirectory = ExpandFileName[First[arguments]]
theoryDirectory = FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName]], "TypeTheory"}]
Replace[Environment["KERNELCOMPILER_DIR"], directory_String /; DirectoryQ[directory] :> PacletDirectoryLoad[directory]]
PacletDirectoryLoad[theoryDirectory]
PacletDirectoryLoad[pureMathDirectory]
Needs["WolframInstitute`PureMath`"]
Block[{$ContextPath = $ContextPath}, Needs["WolframInstitute`TypeTheory`"]]
$ContextPath = Prepend[DeleteCases[$ContextPath, "WolframInstitute`TypeTheory`"], "WolframInstitute`TypeTheory`"]
If[ PacletObject["WolframInstitute/PureMath"]["Location"] =!= pureMathDirectory ||
	PacletObject["WolframInstitute/TypeTheory"]["Location"] =!= theoryDirectory,
	Print["A different paclet was selected. Check the paclet paths."];
	Exit[1]
]

(* Read both definitions, rejecting even an opaque helper. *)
numberTheory = TypeTheoryEnvironment["NumberTheory"]
strong = TypeTheoryFormalize[PowerSmoothNumberQ, numberTheory]
ordinary = TypeTheoryFormalize[SmoothNumberQ, numberTheory]
If[ ! MatchQ[strong, {___TypeTheoryDefinition, TypeTheoryDefinition[PowerSmoothNumberQ, _]}] ||
	! MatchQ[ordinary, {___TypeTheoryDefinition, TypeTheoryDefinition[SmoothNumberQ, _]}],
	Print["Both predicates must have definitions without auxiliary axioms. ", InputForm[{strong, ordinary}]];
	Exit[2]
]
Print["Read PowerSmoothNumberQ and SmoothNumberQ without adding axioms."]

(* Multiplying by a positive natural number cannot decrease the base. *)
baseBelowMultiple = TypeTheoryTheorem["baseBelowMultiple",
	ForAll[{Typed[b, Naturals], Typed[r, Naturals]}, Implies[1 <= r, b <= r b]],
	Function[{Typed[b, Naturals], Typed[r, Naturals], Typed[h, 1 <= r]},
		Construct["equalitySubstitution", Naturals, Function[{Typed[x, Naturals]}, x <= r b], 1 * b, b,
			"multiplicationOneLeft"[b], "multiplicationMonotonicity"[b, h]]
	]
]

(* The induction step uses the previous multiple with r = b^i. *)
positivePower = TypeTheoryTheorem["positivePower",
	ForAll[{Typed[b, Naturals], Typed[k, Naturals]}, Implies[1 <= b, 1 <= b^k]],
	Function[{Typed[b, Naturals], Typed[k, Naturals], Typed[h, 1 <= b]},
		InductiveRecursor[Naturals][Function[{Typed[j, Naturals]}, 1 <= b^j],
			"lessEqualReflexivity",
			Function[{Typed[i, Naturals], Typed[previous, 1 <= b^i]},
				"lessEqualTransitivity"[h, "baseBelowMultiple"[b, b^i, previous]]],
			k]
	]
]

(* IntegerExponent of a positive multiple is a successor. Split n into
   zero and successor to expose the first remainder tested by the definition. *)
baseBelowValue = TypeTheoryTheorem["baseBelowValue",
	ForAll[{Typed[b, Naturals], Typed[n, Naturals]}, Implies[1 <= b, Implies[1 <= n, Implies[Divisible[n, b], b <= b^IntegerExponent[n, b]]]]],
	Function[{Typed[b, Naturals], Typed[n, Naturals], Typed[h, 1 <= b]},
		InductiveRecursor[Naturals][
			Function[{Typed[j, Naturals]}, Implies[1 <= j, Implies[Divisible[j, b], b <= b^IntegerExponent[j, b]]]],
			Function[{Typed[impossible, 1 <= 0], Typed[divides, Divisible[0, b]]},
				Construct["falseElimination", b <= b^IntegerExponent[0, b], "successorNotLessEqualZero"[0, impossible]]],
			Function[{Typed[i, Naturals], Typed[previous, Implies[1 <= i, Implies[Divisible[i, b], b <= b^IntegerExponent[i, b]]]],
					Typed[positiveValue, 1 <= i + 1], Typed[divides, Divisible[i + 1, b]]},
				With[{k = "exponentWithin"[i, b, Quotient[i + 1, b]]},
					Construct["equalitySubstitution", Naturals, Function[{Typed[m, Naturals]}, b <= b^InductiveRecursor[Booleans][
						Function[{Typed[c, Booleans]}, Naturals], 0, k + 1, "equal"[m, 0]]], 0, Mod[i + 1, b],
						"equalitySymmetry"[divides], "baseBelowMultiple"[b, b^k, "positivePower"[b, k, h]]]
				]
			], n
		]
	]
]

(* The base in the formalized predicate is guarded against zero and one. *)
selectedNumber = TypeTheoryTheorem["selectedNumber",
	ForAll[{Typed[P, TypeUniverse[0]], Typed[d, Decidable[P]], Typed[a, Naturals], Typed[b, Naturals]}, Implies[P, Construct[If, Naturals, P, d, a, b] == a]],
	Function[{Typed[P, TypeUniverse[0]], Typed[d, Decidable[P]], Typed[a, Naturals], Typed[b, Naturals], Typed[h, P]},
		InductiveRecursor[Decidable][
			Function[{Typed[v, Decidable[P]]}, Construct[If, Naturals, P, v, a, b] == a],
			Function[{Typed[denied, Not[P]]}, Construct["falseElimination", b == a, denied[h]]],
			Function[{Typed[yes, P]}, "equalityReflexivity"[a]],
			d
		]
	]
]

keptBase = TypeTheoryTheorem["keptBase",
	ForAll[{Typed[b, Naturals]}, Implies[2 <= b, If[b >= 2, b, 2] == b]],
	Function[{Typed[b, Naturals], Typed[h, 2 <= b]},
		"selectedNumber"[b >= 2, "lessEqualDecidable"[2, b], b, 2, h]
	]
]

(* A prime divisor meets that guard, so the bound for a positive multiple applies. *)
primeDivisorBelowPower = TypeTheoryTheorem["primeDivisorBelowPower",
	ForAll[{Typed[b, Naturals], Typed[n, Naturals]}, Implies[1 <= n, Implies[Divisible[n, b] && PrimeQ[b], b <= b^IntegerExponent[n, If[b >= 2, b, 2]]]]],
	Function[{Typed[b, Naturals], Typed[n, Naturals], Typed[positive, 1 <= n], Typed[h, Divisible[n, b] && PrimeQ[b]]},
		With[{atLeast = Typed["andEliminationLeft"["andEliminationRight"[h]], 2 <= b]},
			Construct["equalitySubstitution", Naturals, Function[{Typed[k, Naturals]}, b <= b^IntegerExponent[n, k]], b, If[b >= 2, b, 2],
				"equalitySymmetry"["keptBase"[b, atLeast]], "baseBelowValue"[b, n, "lessEqualTransitivity"["lessEqualSuccessor"["lessEqualZero"[1]], atLeast], positive,
					"andEliminationLeft"[h]]]
		]
	]
]

(* Pass a bound through a disjunction. Only the case where the prime
   divides the number needs a comparison of the two bounds. *)
weakenIfRelevant = TypeTheoryTheorem["weakenIfRelevant",
	ForAll[{Typed[p, TypeUniverse[0]], Annotation[Typed[answer, Decidable[p]], "InstanceImplicit"], Typed[s, TypeUniverse[0]], Typed[t, TypeUniverse[0]]},
		Implies[Implies[p, Implies[s, t]], Implies[! p || s, ! p || t]]],
	Function[{Typed[p, TypeUniverse[0]], Annotation[Typed[answer, Decidable[p]], "InstanceImplicit"], Typed[s, TypeUniverse[0]], Typed[t, TypeUniverse[0]],
		Typed[transform, Implies[p, Implies[s, t]]], Typed[h, ! p || s]},
		InductiveRecursor[Or][
			Function[{Typed[g, ! p || s]}, ! p || t],
			Function[{Typed[no, ! p]}, Construct["orIntroductionLeft", ! p, t, no]],
			Function[{Typed[yes, s]}, InductiveRecursor[Decidable][
				Function[{Typed[v, Decidable[p]]}, ! p || t],
				Function[{Typed[no, ! p]}, Construct["orIntroductionLeft", ! p, t, no]],
				Function[{Typed[ok, p]}, Construct["orIntroductionRight", ! p, t, transform[ok, yes]]], answer]],
			h]]
]

(* Both predicates treat n = 1 separately. If the condition fails,
   the implication between the remaining branches suffices. *)
weakenOtherwise = TypeTheoryTheorem["weakenOtherwise",
	ForAll[{Typed[p, TypeUniverse[0]], Typed[answer, Decidable[p]], Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]],
		Typed[c, TypeUniverse[0]], Typed[d, TypeUniverse[0]]},
		Implies[Implies[b, d], Implies[Construct[If, TypeUniverse[0], p, answer, a, b], p || Construct[If, TypeUniverse[0], p, answer, c, d]]]],
	Function[{Typed[p, TypeUniverse[0]], Typed[answer, Decidable[p]], Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]],
		Typed[c, TypeUniverse[0]], Typed[d, TypeUniverse[0]], Typed[transform, Implies[b, d]]},
		InductiveRecursor[Decidable][
			Function[{Typed[v, Decidable[p]]}, Implies[Construct[If, TypeUniverse[0], p, v, a, b], p || Construct[If, TypeUniverse[0], p, v, c, d]]],
			Function[{Typed[no, ! p], Typed[h, b]}, Construct["orIntroductionRight", p, d, transform[h]]],
			Function[{Typed[ok, p], Typed[h, a]}, Construct["orIntroductionLeft", p, c, ok]], answer]]
]

(* First weaken the bound for one prime divisor, then for every divisor. *)
weakenDivisorBound = TypeTheoryTheorem["weakenDivisorBound",
	ForAll[{Typed[n, Naturals], Typed[b, Naturals], Typed[d, Naturals]},
		Implies[1 <= n, Implies[! (Divisible[n, d] && PrimeQ[d]) || d^IntegerExponent[n, If[d >= 2, d, 2]] <= b, ! (Divisible[n, d] && PrimeQ[d]) || d <= b]]],
	Function[{Typed[n, Naturals], Typed[b, Naturals], Typed[d, Naturals], Typed[positive, 1 <= n]},
		"weakenIfRelevant"[Divisible[n, d] && PrimeQ[d], d^IntegerExponent[n, If[d >= 2, d, 2]] <= b, d <= b,
			Function[{Typed[applies, Divisible[n, d] && PrimeQ[d]], Typed[within, d^IntegerExponent[n, If[d >= 2, d, 2]] <= b]},
				"lessEqualTransitivity"["primeDivisorBelowPower"[d, n, positive, applies], within]]]]
]

weakenAllBounds = TypeTheoryTheorem["weakenAllBounds",
	ForAll[{Typed[n, Naturals], Typed[b, Naturals]}, Implies[1 <= n, Implies[
		ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d^IntegerExponent[n, If[d >= 2, d, 2]] <= b]],
		ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d <= b]]
	]]],
	Function[{
		Typed[n, Naturals], Typed[b, Naturals], Typed[positive, 1 <= n],
		Typed[h, ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d^IntegerExponent[n, If[d >= 2, d, 2]] <= b]]],
		Typed[d, Naturals], Typed[limited, 1 <= d && d <= n]},
		"weakenDivisorBound"[n, b, d, positive, h[d, limited]]]
]

(* The original definitions specialize the bound at n = 1. Keep that
   branch while transporting the bounds on the remaining integers. *)
allPrimeDivisorBounds = TypeTheoryTheorem["allPrimeDivisorBounds",
	ForAll[{Typed[n, Naturals], Typed[b, Naturals]}, Implies[1 <= n, Implies[
		If[n == 1, 1^1 <= b, ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d^IntegerExponent[n, If[d >= 2, d, 2]] <= b]]],
		n > 0 && (n == 1 || If[n == 1, 1 <= b, ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d <= b]]])
	]]],
	Function[{
		Typed[n, Naturals], Typed[b, Naturals], Typed[positive, 1 <= n],
		Typed[h, If[n == 1, 1^1 <= b, ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d^IntegerExponent[n, If[d >= 2, d, 2]] <= b]]]]},
		"andIntroduction"[positive,
			"weakenOtherwise"[n == 1, "naturalNumberEqualityDecidable"[n, 1], 1^1 <= b,
				ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d^IntegerExponent[n, If[d >= 2, d, 2]] <= b]],
				1 <= b, ForAll[{Typed[d, Naturals]}, Implies[1 <= d && d <= n, ! (Divisible[n, d] && PrimeQ[d]) || d <= b]],
				"weakenAllBounds"[n, b, positive], h]
		]]
]

(* The proof of positivity is a field of the first argument. The two
   predicates in this statement are the functions read from PureMath. *)
strongSmoothImpliesSmooth = TypeTheoryTheorem["strongSmoothImpliesSmooth",
	ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]], Typed[b, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
		Implies[PowerSmoothNumberQ[n, b], SmoothNumberQ[n["element"], b]]],
	Function[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]], Typed[b, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
		"allPrimeDivisorBounds"[n["element"], b["element"], n["proof"]]]
]

(* Admit the chain in order. Checking the theorem at the end follows
   the declarations of both predicates, including all their helpers. *)
theorems = {
	baseBelowMultiple, positivePower, baseBelowValue, selectedNumber, keptBase, primeDivisorBelowPower,
	weakenIfRelevant, weakenOtherwise, weakenDivisorBound, weakenAllBounds, allPrimeDivisorBounds, strongSmoothImpliesSmooth
}
theory = TypeTheoryEnvironment[numberTheory, Join[strong, ordinary, theorems]]
If[Head[theory] =!= TypeTheoryEnvironment, Print[InputForm[theory]]; Exit[2]]
dependencies = TypeTheoryAxiomClosure[TypeTheoryTerm["strongSmoothImpliesSmooth", theory]]
If[! AssociationQ[dependencies], Print[InputForm[dependencies]]; Exit[2]]
Print["Checked ", Length[theorems], " theorems. Axioms used by strongSmoothImpliesSmooth ", InputForm[Keys[dependencies]]]

(* Give each search the general theorem, before admitting any instance
   at two. Check its result at the original statement, including the
   subtype and the projection, and require rejection in reverse. *)
checkedSpecializationQ::usage = "checkedSpecializationQ[report] checks the implication at bound two in the given direction only."

checkedSpecializationQ[report_Association] := report["Status"] === "Proved" && report["Axioms"] === <||> &&
	MatchQ[report["Proof"], _TypeTheoryProof] && report["Proof"]["Goals"] === {} &&
	With[{proof = report["Proof"]},
		Head[TypeTheoryEnvironment[theory, {TypeTheoryTheorem["checkedAtTwo",
			ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
				PowerSmoothNumberQ[n, 2] \[Implies] SmoothNumberQ[n["element"], 2]],
			proof
		]}]] === TypeTheoryEnvironment &&
		FailureQ[TypeTheoryEnvironment[theory, {TypeTheoryTheorem["wrongAtTwo",
			ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
				SmoothNumberQ[n["element"], 2] \[Implies] PowerSmoothNumberQ[n, 2]],
			proof
		]}]]
	]
checkedSpecializationQ[_] := False

determined = TypeTheoryProofReport[
	ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
		PowerSmoothNumberQ[n, 2] \[Implies] SmoothNumberQ[n["element"], 2]],
	theory, TimeConstraint -> 30, ProgressReporting -> False
]
If[! TrueQ[checkedSpecializationQ[determined]] || determined["Details"]["UsedPremises"] =!= {"strongSmoothImpliesSmooth"},
	Print["Determine did not specialize the general theorem."];
	Exit[2]
]
Print["Determine proved the instance by applying ", First[determined["Details"]["UsedPremises"]], "."]

cited = TypeTheoryProofReport[
	ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
		PowerSmoothNumberQ[n, 2] \[Implies] SmoothNumberQ[n["element"], 2]],
	theory, "Search" -> "FindProof", "Premises" -> {"strongSmoothImpliesSmooth"}, TimeConstraint -> 30
]
If[! TrueQ[checkedSpecializationQ[cited]] || cited["UsedPremises"] =!= {"strongSmoothImpliesSmooth"} ||
	cited["Prover"] =!= None || cited["ProofObject"] =!= None,
	Print["FindProof did not use the named theorem directly."];
	Exit[2]
]
Print["FindProof proved the instance by applying ", First[cited["UsedPremises"]], "."]

(* Specialize the theorem at two, then check the original statement
   again when admitting the proof. *)
atTwo = TypeTheoryProof[
	ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
		PowerSmoothNumberQ[n, 2] \[Implies] SmoothNumberQ[n["element"], 2]],
	theory, {"Introduce"[n], "Exact"["strongSmoothImpliesSmooth"[n, 2]]}
]
atFour = TypeTheoryProof[SmoothNumberQ[4, 2] && ! PowerSmoothNumberQ[4, 2], theory, {"Decide"}]
If[ ! MatchQ[{atTwo, atFour}, {_TypeTheoryProof, _TypeTheoryProof}] || atTwo["Goals"] =!= {} || atFour["Goals"] =!= {},
	Print[InputForm[{atTwo, atFour}]];
	Exit[2]
]

(* Four has no prime divisor above two, but the power of two dividing
   four is four itself. Applying the converse to this example refutes it. *)
checked = With[{forward = atTwo, example = atFour}, TypeTheoryEnvironment[theory, {
	TypeTheoryTheorem["atTwo",
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			PowerSmoothNumberQ[n, 2] \[Implies] SmoothNumberQ[n["element"], 2]],
		forward
	],
	TypeTheoryTheorem["atFour", SmoothNumberQ[4, 2] && ! PowerSmoothNumberQ[4, 2], example],
	TypeTheoryTheorem["converseIsFalse",
		! ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			SmoothNumberQ[n["element"], 2] \[Implies] PowerSmoothNumberQ[n, 2]],
		Function[{Typed[converse, ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			SmoothNumberQ[n["element"], 2] \[Implies] PowerSmoothNumberQ[n, 2]]]},
			"andEliminationRight"["atFour"][converse[4, "andEliminationLeft"["atFour"]]]
		]
	]
}]]
If[Head[checked] =!= TypeTheoryEnvironment, Print[InputForm[checked]]; Exit[2]]
If[! FailureQ[With[{forward = atTwo}, TypeTheoryEnvironment[theory, {
	TypeTheoryTheorem["wrongDirection",
		ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]},
			SmoothNumberQ[n["element"], 2] \[Implies] PowerSmoothNumberQ[n, 2]],
		forward
	]
}]]], Print["The forward proof was accepted for the converse."]; Exit[2]]
Print["Checked the specialization at 2 and refuted the converse at 4. The reverse use of the forward proof was rejected."]
Exit[0]
