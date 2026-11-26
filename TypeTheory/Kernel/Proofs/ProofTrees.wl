(* ::Package:: *)

(*
ProofTrees: the natural-deduction derivation of a proof, TypeTheoryProofTree, outside Checking/, whose files are all
trusted sources. It decides nothing: it reads a term that the kernel checks, through checkedQueryTerm, and gives a tree
to look at, so a change to it leaves the kernel's hash, and every saved environment, as they are.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryProofTree]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryProofTree::usage = "TypeTheoryProofTree[proof] gives the natural-deduction derivation of proof, a TypeTheoryTerm that is a proof or a finished TypeTheoryProof. TypeTheoryProofTree[rule, claim, {premise, ...}] is such a derivation of the TypeTheoryTerm claim by rule from the premises, each a TypeTheoryProofTree: rule is \"Assumption\", \"ImpliesIntro\", \"ImpliesElim\", \"ForAllIntro\", \"ForAllElim\", \"AndIntro\", \"AndElim\", \"OrIntro\", \"OrElim\", \"FalseElim\", \"ExistsElim\", \"EqualElim\", \"Induction\", or the name of a theorem, an axiom or a constructor applied, whose premises are the proofs among its arguments."


(* ::Section:: *)
(*Function Definitions*)


TypeTheoryProofTree[term : TypeTheoryTerm[_, ___]] := catchKernelFailure[proofTree[termEnvironment[term], term]]
(* the parts of a derivation, which tree[property] and Information[tree, property] give alike *)
TypeTheoryProofTree[rule_String, _, _List]["Rule"] := rule
TypeTheoryProofTree[_String, claim_, _List]["Claim"] := claim
TypeTheoryProofTree[_String, _, premises_List]["Premises"] := premises
TypeTheoryProofTree[_String, _, _List]["Properties"] := {"Rule", "Claim", "Premises"}
TypeTheoryProofTree /: Information[tree : TypeTheoryProofTree[_String, _, _List], property : "Rule" | "Claim" | "Premises" | "Properties"] := tree[property]
TypeTheoryProof /: Information[proof : TypeTheoryProof[_Association], "ProofTree"] := TypeTheoryProofTree[proof]
(* a proof, by its term; an unfinished proof by the term built so far, each open goal a leaf whose rule is the hole's
   name, ?1 for the first goal listed, and whose claim is the goal, its hypotheses and what is left to prove, as the hole
   shows it on mouseover. The kernel infers the claims of the other parts with the goals' types (ProofStates.wl). *)
TypeTheoryProofTree[TypeTheoryProof[data_Association]] := catchKernelFailure @ If[ data["Goals"] === {},
	coreProofTree[data["Environment"], instantiateProofTerm[data, metavariable[data["Root"]]]],
	Block[
		{
			$openGoalLeaves = AssociationThread[data["Goals"], MapIndexed[Function[{goal, position}, TypeTheoryProofTree["?" <> ToString[First[position]], goalTerm[data, goal], {}]], data["Goals"]]],
			$metavariableTypes = openGoalTypes[data]
		},
		coreProofTree[data["Environment"], instantiateProofTerm[data, metavariable[data["Root"]]]]
	]
]

(* the leaves of an unfinished proof's open goals, by the goals' identifiers, while its tree is made *)
$openGoalLeaves = <||>
TypeTheoryTerm /: Information[term : TypeTheoryTerm[_, ___], "ProofTree"] := TypeTheoryProofTree[term]

(* The natural-deduction derivation of a proof. Its leading functions of propositions bind its atoms; then each part that
   is a proof is a rule by its form, its claim the proposition the part proves where it stands: a hypothesis is an
   assumption, a function of a proof an implication introduced and a function of anything else a universal statement
   introduced, "andIntroduction", "andEliminationLeft" and "andEliminationRight", the two introductions of Or, Or's
   recursor and "falseElimination" their rules, and an application an implication or a universal statement eliminated,
   by whether the argument is a proof.

   A proof of propositional logic has those rules alone, and a constant applied to formulas in it, as "excludedMiddle"[p],
   is an open assumption. Beyond it, a theorem, an axiom or a constructor applied to arguments is a rule of its own
   name, its premises the proofs among its arguments, so that "equalityTransitivity"[p, q] has two premises and
   "additionCommutativity"[k, 1] none; and a recursor whose motive gives propositions is the elimination of its type,
   "Induction" for the natural numbers and the like, with the cases its premises, after the major premise where that
   is a proof, as an existence's or an equation's. The arguments that are no proofs, numbers and functions and types,
   are no premises: they show in the claims.

   A term that is no proof, as 2 + 2, makes the whole Missing["Untranslatable"]. *)
proofTree[environment_, term_] := Catch[
	withCheckedTerms[atomsOpened[environment, <||>, First[checkedQueryTerm[environment, term, None, universeParameterNames[{termSyntax[term]}]]]]],
	untranslatable
]

(* the tree of a core term, as a finished proof's own term, which reading it back could leave without its implicit
   arguments *)
coreProofTree[environment_, core_] := Catch[withCheckedTerms[atomsOpened[environment, <||>, core]], untranslatable]

atomsOpened[environment_, context_, lambdaAbstraction[name_, universeSort[0], body_, binder_]] :=
	atomOpened[environment, context, name, binder, body, freshFreeVariable[]]
atomsOpened[environment_, context_, term_] := derivation[environment, context, term]

atomOpened[environment_, context_, name_, binder_, body_, id_] :=
	atomsOpened[environment, extendContext[context, id, name, universeSort[0], binder], instantiateBoundVariable[body, freeVariable[id]]]

notTranslated[] := Throw[Missing["Untranslatable"], untranslatable]

propositionTypeQ[environment_, context_, type_] := levelEquivalentQ[sortLevel[environment, context, type], 0]

(* a formula of propositional logic over the atoms: an atom, True, False, a conjunction, a disjunction, a negation, or an
   implication, a function type whose codomain does not mention its binder *)
formulaQ[context_, freeVariable[id_]] := MatchQ[Lookup[context, id, <||>], KeyValuePattern["Type" -> universeSort[0]]]
formulaQ[_, constantReference[HoldComplete[True | False], {}]] := True
formulaQ[context_, dependentFunctionType[_, domain_, codomain_, _]] := looseBoundRange[codomain] == 0 && formulaQ[context, domain] && formulaQ[context, codomain]
formulaQ[context_, term_application] := connectiveFormulaQ[context, applicationSpine[term]]
formulaQ[_, _] := False

connectiveFormulaQ[context_, {constantReference[HoldComplete[And | Or], {}], {left_, right_}}] := formulaQ[context, left] && formulaQ[context, right]
connectiveFormulaQ[context_, {constantReference[HoldComplete[Not], {}], {negated_}}] := formulaQ[context, negated]
connectiveFormulaQ[_, _] := False

(* the claim beta-normal, as a recursor's type is its motive applied to the major premise *)
derivation[environment_, context_, metavariable[id_]] /; KeyExistsQ[$openGoalLeaves, id] := $openGoalLeaves[id]
derivation[environment_, context_, term_] := derivationOf[environment, context, term, betaNormalize[inferType[environment, context, term]]]

derivationOf[environment_, context_, term_, claim_] := If[propositionTypeQ[environment, context, claim], derivationNode[environment, context, term, claim], notTranslated[]]

(* a term that proves a proposition *)
proofQ[environment_, context_, term_] := propositionTypeQ[environment, context, inferType[environment, context, term]]

treeNode[environment_, context_, rule_String, claim_, premises_List] := TypeTheoryProofTree[rule, coreToTypeTheoryTerm[environment, context, claim], premises]

derivationNode[environment_, context_, freeVariable[_], claim_] := treeNode[environment, context, "Assumption", claim, {}]
(* a constant alone: an assumption where it claims a formula, and by its name otherwise, as a theorem of arithmetic *)
derivationNode[environment_, context_, constantReference[name_, _], claim_] :=
	treeNode[environment, context, If[formulaQ[context, claim], "Assumption", ruleName[name]], claim, {}]
derivationNode[environment_, context_, lambdaAbstraction[name_, domain_, body_, binder_], claim_] := treeNode[
	environment, context,
	If[propositionTypeQ[environment, context, domain], "ImpliesIntro", "ForAllIntro"],
	claim,
	{assumed[environment, context, name, domain, binder, body, freshFreeVariable[]]}
]
derivationNode[environment_, context_, localDefinition[_, _, value_, body_], _] := derivation[environment, context, instantiateBoundVariable[body, value]]
derivationNode[environment_, context_, projection[structure_, _, proof_], claim_] :=
	treeNode[environment, context, If[structure === HoldComplete[And], "AndElim", "Projection"], claim, If[proofQ[environment, context, proof], {derivation[environment, context, proof]}, {}]]
derivationNode[environment_, context_, term_application, claim_] := applicationDerivation[environment, context, applicationSpine[term], term, claim]
derivationNode[___] := notTranslated[]

(* the rule a constant is: its name *)
ruleName[HoldComplete[name_String]] := name
ruleName[HoldComplete[name_Symbol]] := SymbolName[Unevaluated[name]]
ruleName[HoldComplete[other_]] := ToString[Unevaluated[other], InputForm]

(* the derivation of body with its bound variable, a proof of domain, among the hypotheses *)
assumed[environment_, context_, name_, domain_, binder_, body_, id_] :=
	derivation[environment, extendContext[context, id, name, domain, binder], instantiateBoundVariable[body, freeVariable[id]]]

applicationDerivation[environment_, context_, {constantReference[HoldComplete["andIntroduction"], _], {_, _, left_, right_}}, _, claim_] :=
	treeNode[environment, context, "AndIntro", claim, {derivation[environment, context, left], derivation[environment, context, right]}]
applicationDerivation[environment_, context_, {constantReference[HoldComplete["andEliminationLeft" | "andEliminationRight"], _], {_, _, conjunction_}}, _, claim_] :=
	treeNode[environment, context, "AndElim", claim, {derivation[environment, context, conjunction]}]
applicationDerivation[environment_, context_, {constantReference[HoldComplete["orIntroductionLeft" | "orIntroductionRight"], _], {_, _, disjunct_}}, _, claim_] :=
	treeNode[environment, context, "OrIntro", claim, {derivation[environment, context, disjunct]}]
applicationDerivation[
	environment_,
	context_,
	{constantReference[HoldComplete[InductiveRecursor[Or]], _], {left_, right_, _, leftCase_, rightCase_, disjunction_}},
	_,
	claim_
] := treeNode[environment, context, "OrElim", claim, {
	derivation[environment, context, disjunction],
	caseDerivation[environment, context, left, leftCase],
	caseDerivation[environment, context, right, rightCase]
}]
applicationDerivation[environment_, context_, {constantReference[HoldComplete["falseElimination"], _], {_, falsity_}}, _, claim_] :=
	treeNode[environment, context, "FalseElim", claim, {derivation[environment, context, falsity]}]
(* a recursor applied up to its major premise, where its motive gives propositions: the elimination of its type, its
   premises the major premise where that is a proof and then the cases *)
applicationDerivation[environment_, context_, {constantReference[name : HoldComplete[_InductiveRecursor], _], arguments_List}, _, claim_] /; recursorAppliedQ[environment, name, arguments] :=
	recursorDerivation[environment, context, constantRecord[environment, name], arguments, claim]
(* a constant applied to formulas is an open assumption, and any proofs it is applied to after them eliminate implications;
   applied to anything else, as a theorem of arithmetic to numbers, it is the rule of its name over the proofs among its
   arguments *)
applicationDerivation[environment_, context_, {head : constantReference[name_, _], arguments_List}, _, claim_] := With[
	{proofs = Select[arguments, Function[argument, proofQ[environment, context, argument]]]},
	Which[
		AllTrue[arguments, Function[argument, formulaQ[context, argument]]],
			treeNode[environment, context, "Assumption", claim, {}],
		AllTrue[Select[arguments, Function[argument, ! MemberQ[proofs, argument]]], Function[argument, formulaQ[context, argument]]],
			treeNode[environment, context, "ImpliesElim", claim, {derivation[environment, context, makeApplication[head, Most[arguments]]], derivation[environment, context, Last[arguments]]}],
		True,
			treeNode[environment, context, ruleName[name], claim, Map[Function[proof, derivation[environment, context, proof]], proofs]]
	]
]
(* any other function applied: to a proof, an implication eliminated; to anything else, a universal statement *)
applicationDerivation[environment_, context_, _, application[function_, argument_], claim_] := If[
	proofQ[environment, context, argument],
	treeNode[environment, context, "ImpliesElim", claim, {derivation[environment, context, function], derivation[environment, context, argument]}],
	treeNode[environment, context, "ForAllElim", claim, {derivation[environment, context, function]}]
]

recursorAppliedQ[environment_, name_, arguments_List] := constantDeclaredQ[environment, name] && With[{record = constantRecord[environment, name]},
	Lookup[record, "Kind"] === "Recursor" && Length[arguments] == Total[Lookup[record, {"NumberOfParameters", "NumberOfMotives", "NumberOfMinors", "NumberOfIndices"}]] + 1
]

recursorDerivation[environment_, context_, record_, arguments_List, claim_] := Replace[
	TakeList[arguments, Append[Lookup[record, {"NumberOfParameters", "NumberOfMotives", "NumberOfMinors", "NumberOfIndices"}], 1]],
	{_, _, minors_List, _, {major_}} :> treeNode[environment, context, recursorRule[record["InductiveType"]], claim, Join[
		If[proofQ[environment, context, major], {derivation[environment, context, major]}, {}],
		Map[Function[minor, derivation[environment, context, minor]], minors]
	]]
]

recursorRule[HoldComplete[Or]] := "OrElim"
recursorRule[HoldComplete[And]] := "AndElim"
recursorRule[HoldComplete[False]] := "FalseElim"
recursorRule[HoldComplete[Exists]] := "ExistsElim"
recursorRule[HoldComplete[Equal]] := "EqualElim"
recursorRule[_] := "Induction"

(* a case of Or's recursor proves its claim from one disjunct: the body of a function of it, or the case applied to it *)
caseDerivation[environment_, context_, _, lambdaAbstraction[name_, domain_, body_, binder_]] := assumed[environment, context, name, domain, binder, body, freshFreeVariable[]]
caseDerivation[environment_, context_, disjunct_, case_] := caseApplied[environment, context, disjunct, case, freshFreeVariable[]]

caseApplied[environment_, context_, disjunct_, case_, id_] :=
	derivation[environment, extendContext[context, id, HoldComplete[h], disjunct, "Explicit"], makeApplication[case, {freeVariable[id]}]]
