(* ::Package:: *)

(*
Equational: proofs of equations from equational hypotheses, by replaying a proof that Wolfram's
FindEquationalProof finds, or another prover that gives its ProofObject, THVMLink's TFindProof
(FindProof.wl). A hypothesis is one of the context, or a theorem or axiom of the environment.

The goal s == t and the hypotheses of the form ForAll[{x1, ...}, l == r], all equations of one type,
are written as Wolfram expressions: each head, a constant or a variable of the context applied to
arguments, becomes a symbol of its own, and each bound variable a variable. FindEquationalProof finds a
proof by completion, a list of steps, each with the rewrite rules it used and where. Every step is
replayed: the equation it derives is computed again, checked against the statement the proof gives it,
and proved, a lemma for all values of its variables, from the lemmas before it.

	Axiom              a hypothesis, perhaps turned around, its variables renamed
	CriticalPairLemma  a term with two rewrites: the rule of one lemma at its root, and the rule of
	                   another at a position, their left sides unified; the two results are equal
	SubstitutionLemma  a lemma with one side rewritten at a position by the rule of another
	Hypothesis         the goal; the steps from it rewrite its sides until they are the same term
	Conclusion         the goal with two sides that are the same term

A rule is l -> r, or l <-> r for an equation the ordering leaves unoriented, as commutativity: a critical
pair names the side of it that is matched, and a rewrite uses the side that matches; a variable only the
other side has is a new variable of the equation derived.

A lemma of the goal is no lemma for all values: its sides carry proofs of s, or t, equal to them, and
the conclusion joins the two. The kernel checks the proof again, so a mistake makes it fail to check.

	equation   {left, right, proof}, Wolfram expressions and a core proof of the equation of their terms
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[equationalProof]
PackageScoped[proofFromEquations]
PackageScoped[findProofFromLaws]
PackageScoped[$equationalReport]
PackageScoped[$wolframEquationalProver]
PackageScoped[recordEquationalReport]


(* ::Section:: *)
(*Usage Messages*)


proofFromEquations::usage = "proofFromEquations[object] checks an equational ProofObject from its inference graph and gives the proof with its tactics."
findProofFromLaws::usage = "findProofFromLaws[heldGoal, heldLaws, options] finds an equational certificate and reports its checked proof."

equationalProof::usage = "equationalProof[environment, context, {type, left, right}, {{id, binderCount}, ...}] gives a core proof of left == right in type from the hypotheses id of \
the context, each an equation of type for all values of its binderCount variables, by replaying a proof that Wolfram's FindEquationalProof finds; or a string that says why there is none. \
A hypothesis {HoldComplete[name], binderCount} is the theorem or axiom name of the environment.\n\
equationalProof[environment, context, {type, left, right}, hypotheses, prover] replays a proof that prover finds, <|\"Name\", \"Function\", \"TimeConstraint\"|>, \
its function of the goal and the axioms giving a ProofObject."
$equationalReport::usage = "$equationalReport is None, or, where a Block makes it an Association, the record of the last search: equationalProof sets its \"Prover\" and \
\"ProofObject\", whatever the prover gives, and the tactic \"FindProof\" its \"Premises\"."
recordEquationalReport::usage = "recordEquationalReport[key -> value, ...] adds the rules to $equationalReport where it is an Association."
$wolframEquationalProver::usage = "$wolframEquationalProver is the prover equationalProof uses by default: Wolfram's FindEquationalProof for 30 seconds."
equationalSymbol::usage = "equationalSymbol[name] gives a symbol for the prover that displays by its short name in a notebook."


(* ::Section:: *)
(*Function Definitions*)


(* the state of one replay: the environment, the local context, the type and its level, the
   translation of heads to symbols and back, and the lemmas proved *)
$replayEnvironment = None
$replayContext = <||>
$replayType = None
$replayLevel = 0
$symbolOfHead = <||>
$headOfSymbol = <||>
$goalSides = {}
$hypothesisConstants = <||>
$replayProver = None
$equationalReport = None

$wolframEquationalProver = <|"Name" -> "FindEquationalProof", "Function" -> FindEquationalProof, "TimeConstraint" -> 30|>

equationalProof[environment_, context_, equation_List, hypotheses_List] := equationalProof[environment, context, equation, hypotheses, $wolframEquationalProver]

withEquationContext::usage = "withEquationContext[settings, body] evaluates body with a fresh translation table and local replay settings."
SetAttributes[withEquationContext, HoldRest]
withEquationContext[{environment_, context_, type_, level_, prover_}, body_] := Block[
	{
		$replayEnvironment = environment,
		$replayContext = context,
		$replayType = type,
		$replayLevel = level,
		$symbolOfHead = <||>,
		$headOfSymbol = <||>,
		$goalSides = {},
		$hypothesisConstants = <||>,
		$replayProver = prover
	},
	body
]

equationalProof[environment_, context_, {type_, left_, right_}, hypotheses_List, prover_Association] := withEquationContext[
	{environment, context, type, sortLevel[environment, context, type], prover},
	Catch[
		$goalSides = {wolframTerm[left, <||>], wolframTerm[right, <||>]};
		With[{axioms = DeleteCases[MapIndexed[Function[{hypothesis, index}, hypothesisAxiom[hypothesis, First[index]]], hypotheses], None]},
			With[{proofObject = timeProofReportStage["EquationalSearchSeconds",
				TimeConstrained[Quiet @ prover["Function"][Equal @@ $goalSides, Function[axiom, axiom["Axiom"]] /@ axioms], prover["TimeConstraint"], $Aborted]
			]},
				recordEquationalReport["Prover" -> prover["Name"], "ProofObject" -> proofObject];
				timeProofReportStage["EquationalReplaySeconds", replayed[$goalSides, axioms, proofObject]]
			]
		],
		$replayFailure
	]
]

replayFailure[reason_String] := Throw[reason, $replayFailure]

recordEquationalReport[rules___Rule] := If[AssociationQ[$equationalReport], AssociateTo[$equationalReport, {rules}]]


(* ::Subsection:: *)
(*Translation*)


(* Only the heads and bound variables sent to the prover appear in the theorem and axioms of its ProofObject.
   Keep the symbol itself behind its label so a copied expression cannot pick up a global symbol of the same name. *)
equationalSymbol[name_String] := With[{symbol = Symbol["TypeTheoryEquational`" <> name]},
	If[FormatValues[symbol] === {},
		symbol /: MakeBoxes[symbol, StandardForm | TraditionalForm] := InterpretationBox[name, symbol]
	];
	symbol
]

(* <|"Head" -> proof, "Variables" -> {variable, ...}, "Axiom" -> ForAll[...]|>, the hypothesis a lemma for all values of
   its variables, its proof applied to them the proof of an instance: a hypothesis of the context by its id, or a theorem
   or axiom of the environment, HoldComplete[name], at no universe levels; None for one whose two sides are the same term,
   which says nothing. The index names its variables apart from those of the others. *)
hypothesisAxiom[{name_HoldComplete, binderCount_Integer}, index_Integer] :=
	axiomOf[constantReference[name, {}], constantStatementRecord[$replayEnvironment, name]["Type"], "c" <> ToString[index], binderCount]
hypothesisAxiom[{id_, binderCount_Integer}, _] := axiomOf[freeVariable[id], $replayContext[id]["Type"], ToString[id], binderCount]

axiomOf[head_, statement_, key_String, binderCount_Integer] := Module[{type = statement, ids = {}, variables},
	Do[
		type = Replace[type, {
			dependentFunctionType[_, domain_, codomain_, _] :> With[{fresh = freshFreeVariable[]},
				ids = Append[ids, fresh];
				instantiateBoundVariable[codomain, freeVariable[fresh]]
			]
		}],
		binderCount
	];
	variables = Table[equationalSymbol["x" <> key <> "x" <> ToString[k]], {k, binderCount}];
	Replace[type, {
		application[application[application[constantReference[HoldComplete[Equal], _], _], l_], r_] :> With[
			{variableOf = AssociationThread[ids, variables]},
			{sides = {wolframTerm[l, variableOf], wolframTerm[r, variableOf]}, bound = variables},
			If[ First[sides] === Last[sides],
				None,
				(* ForAll holds its arguments, so the variables and sides go in as values *)
				<|"Head" -> head, "Variables" -> bound, "Axiom" -> If[bound === {}, Equal @@ sides, With[{equation = Equal @@ sides}, ForAll[bound, equation]]]|>
			]
		],
		_ :> replayFailure["a hypothesis is not an equation"]
	}]
]

(* a head applied to arguments becomes a symbol applied to them; a variable of the hypothesis becomes its
   variable, and may not be applied *)
wolframTerm[term_, variableOf_Association] := Replace[applicationSpine[term], {
	{freeVariable[id_], {}} /; KeyExistsQ[variableOf, id] :> variableOf[id],
	{freeVariable[id_], _} /; KeyExistsQ[variableOf, id] :> replayFailure["a variable of a hypothesis is applied"],
	{head_, arguments_} :> With[{symbol = symbolOf[head, variableOf]}, If[arguments === {}, symbol, symbol @@ (Function[argument, wolframTerm[argument, variableOf]] /@ arguments)]]
}]

(* a head that mentions a variable of the hypothesis cannot be a constant *)
symbolOf[head_, variableOf_Association] := (
	If[ ! FreeQ[head, freeVariable[Alternatives @@ Keys[variableOf]]] || looseBoundRange[head] > 0,
		replayFailure["a hypothesis has a term that is not a head applied to terms"]
	];
	Lookup[$symbolOfHead, Key[head], With[{symbol = equationalSymbol["f" <> ToString[Length[$symbolOfHead] + 1]]},
		$symbolOfHead[head] = symbol;
		$headOfSymbol[symbol] = head;
		symbol
	]]
)

(* the core term of a Wolfram expression, its variables the free variables given; a variable without
   one, which a step's rewrites drop, stands for any term of the type, the goal's left side *)
coreTerm[expression_, freeOf_Association] := Replace[expression, {
	variable_Symbol /; KeyExistsQ[freeOf, variable] :> freeOf[variable],
	symbol_Symbol /; KeyExistsQ[$headOfSymbol, symbol] :> $headOfSymbol[symbol],
	(head_Symbol)[arguments___] /; KeyExistsQ[$headOfSymbol, head] :> makeApplication[$headOfSymbol[head], Function[argument, coreTerm[argument, freeOf]] /@ {arguments}],
	_Symbol :> coreTerm[First[$goalSides], <||>],
	_ :> replayFailure["a step of the proof has a term outside the goal and the hypotheses"]
}]


(* ::Subsection:: *)
(*Equations of the type*)


equalityConstant[name_] := constantReference[HoldComplete[name], {$replayLevel}]

reflexivityProof[term_] := makeApplication[equalityConstant["equalityReflexivity"], {$replayType, term}]

symmetricProof[left_, right_, proof_] := makeApplication[equalityConstant["equalitySymmetry"], {$replayType, left, right, proof}]

transitiveProof[left_, middle_, right_, proof_, otherProof_] := makeApplication[equalityConstant["equalityTransitivity"], {$replayType, left, middle, right, proof, otherProof}]

(* context[left] == context[right] from left == right, for core terms in the local context *)
congruenceProof[contextBody_, left_, right_, proof_, local_Association] := With[
	{
		innerType = inferType[$replayEnvironment, local, left],
		outerType = inferType[$replayEnvironment, local, instantiateBoundVariable[contextBody, left]]
	},
	makeApplication[
		constantReference[HoldComplete["equalityCongruence"], {sortLevel[$replayEnvironment, local, innerType], sortLevel[$replayEnvironment, local, outerType]}],
		{innerType, outerType, left, right, lambdaAbstraction[HoldComplete["x"], innerType, contextBody, "Explicit"], proof}
	]
]


(* ::Subsection:: *)
(*Replay*)


replayed[goal_, axioms_List, proof_ProofObject] := replaySteps[goal, axioms, Normal[proof["ProofDataset"]], Function[Slot[3]]]

(* Retain the intermediate proofs inline, or introduce a local lemma and use its hypothesis thereafter. *)
replaySteps::usage = "replaySteps[goal, axioms, rows, save] reconstructs each inference up to the first conclusion, calling save on each result."
replaySteps[goal_, axioms_List, rows_Association, save_] := Module[{lemmas = <||>, steps = throughConclusion[rows], conclusion = None},
	KeyValueMap[
		Function[{key, step}, lemmas[key] = save[key, step, Replace[
			Catch[replayedStep[First[key], step, lemmas, axioms, goal], $replayFailure, Function[{$replayFailure, Slot[1]}]],
			{$replayFailure, reason_} :> replayFailure[reason <> " (" <> StringRiffle[ToString /@ key, " "] <> ")"]
		]]],
		steps
	];
	conclusion = SelectFirst[Keys[lemmas], Function[key, First[key] === "Conclusion"], None];
	If[conclusion === None, replayFailure["the proof has no conclusion"], lemmas[conclusion]["GoalProof"]]
]
(* the steps up to the first conclusion, which proves the goal: FindEquationalProof may go on from it, rewriting the
   conclusion, whose replay is the goal's proof and no lemma, to a second conclusion *)
throughConclusion[steps_Association] := Replace[FirstPosition[Keys[steps], {"Conclusion", ___}, None, {1}], {
	{index_Integer} :> Take[steps, index],
	None :> steps
}]

replayed[_, _, $Aborted] := replayFailure[$replayProver["Name"] <> " finds no proof in " <> ToString[$replayProver["TimeConstraint"]] <> " seconds"]
(* the prover's message ends no sentence: the tactic's message does *)
replayed[_, _, failure_Failure] := replayFailure[$replayProver["Name"] <> " finds no proof: " <>
	StringDelete[ToString[Replace[Quiet[failure["Message"]], Except[_String] -> First[failure]]], "." ~~ EndOfString]]
replayed[_, _, other_] := replayFailure[$replayProver["Name"] <> " finds no proof, and gives " <> ToString[Short[other, 2]]]

statementSides[HoldForm[Equal[left_, right_]]] := {left, right}
(* FindEquationalProof states some lemmas as the rule they rewrite by, l -> r, its variables patterns *)
statementSides[HoldForm[(Rule | TwoWayRule)[left_, right_]]] := {left, right} /. Verbatim[Pattern][name_, Verbatim[Blank][]] :> name
statementSides[_] := replayFailure["a step states no equation"]

(* the variables of a statement: the symbols that are not heads of the goal or the hypotheses *)
statementVariables[sides_List] := Sort @ DeleteDuplicates @ Cases[sides, symbol_Symbol /; ! KeyExistsQ[$headOfSymbol, symbol] && symbol =!= List, {0, Infinity}, Heads -> True]

replayedStep["Axiom", step_, lemmas_, axioms_List, _] := With[{sides = statementSides[step["Statement"]]},
	Replace[
		SelectFirst[
			Function[axiom, {axiom, renamingMatch[sides, axiomSides[axiom], axiom["Variables"]]}] /@ axioms,
			Function[pair, Last[pair] =!= None],
			None
		],
		{
			{axiom_, matched_} :> axiomLemma[sides, axiom, matched],
			None :> replayFailure["an axiom of the proof is none of the hypotheses"]
		}
	]
]

(* FindEquationalProof reads the goal's symbols as variables, and names them anew in the hypothesis; there
   they stand for the goal's heads, constants of the steps from the hypothesis alone *)
replayedStep["Hypothesis", step_, _, _, goal_List] := With[{sides = statementSides[step["Statement"]]},
	{renamed = renamedSymbols[sides, goal], turned = renamedSymbols[Reverse[sides], goal]},
	If[renamed === None && turned === None, replayFailure["the hypothesis of the proof is not the goal"]];
	$hypothesisConstants = Association[Function[pair, First[pair] -> $headOfSymbol[Last[pair]]] /@ If[renamed =!= None, renamed, turned]];
	<|
		"Sides" -> sides,
		"Goal" -> True,
		"Origins" -> If[renamed =!= None, {1, 2}, {2, 1}],
		"Proofs" -> Function[term, reflexivityProof[coreTerm[term, $hypothesisConstants]]] /@ sides
	|>
]

(* {statement symbol -> goal symbol, ...} where the statement is the goal with symbols named anew, or None *)
renamedSymbols[statement_, goal_] := Catch[DeleteDuplicates @ renamings[statement, goal], $notRenamed]

renamings[same_, same_] := {}
renamings[symbol_Symbol, goalSymbol_Symbol] /; KeyExistsQ[$headOfSymbol, goalSymbol] := {symbol -> goalSymbol}
renamings[{first_, rest___}, {goalFirst_, goalRest___}] /; Length[{rest}] === Length[{goalRest}] := Join[renamings[first, goalFirst], renamings[{rest}, {goalRest}]]
renamings[{}, {}] := {}
renamings[(head_)[arguments___], (head_)[goalArguments___]] /; Length[{arguments}] === Length[{goalArguments}] := renamings[{arguments}, {goalArguments}]
renamings[_, _] := Throw[None, $notRenamed]

replayedStep["CriticalPairLemma", step_, lemmas_, _, _] := With[{facts = step["Proof"], sides = statementSides[step["Statement"]]},
	lemmaFromEquation[sides, criticalPair[
		lemmas[stepKey[facts["Construct"]]], facts["Orientation"],
		lemmaRule[orientedRule[facts["Rule"], Lookup[facts, "Side", 1]], lemmas[stepKey[facts["Construct"]]], facts["Orientation"]],
		lemmas[stepKey[facts["MatchingConstruct"]]], facts["MatchingOrientation"],
		lemmaRule[orientedRule[facts["MatchingRule"], Lookup[facts, "MatchingSide", 1]], lemmas[stepKey[facts["MatchingConstruct"]]], facts["MatchingOrientation"]],
		facts["Position"]
	]]
]

replayedStep[kind : "SubstitutionLemma" | "Conclusion", step_, lemmas_, _, _] := With[{facts = step["Proof"], sides = statementSides[step["Statement"]]},
	With[{input = Lookup[lemmas, Key[Lookup[facts, "Input", None]], None]},
		If[ ! AssociationQ[input], replayFailure["the input does not name an earlier proof step"]];
		If[kind === "Conclusion" && ! TrueQ[input["Goal"]], replayFailure["the conclusion does not follow from the hypothesis"]];
		If[ TrueQ[input["Goal"]],
			goalSubstitution[kind, sides, input, facts["InputOrientation"], facts["Side"], facts["Position"], lemmas[stepKey[facts["Construct"]]], facts["Orientation"], facts["Rule"]],
			lemmaFromEquation[sides, substitution[input, facts["InputOrientation"], facts["Side"], facts["Position"], lemmas[stepKey[facts["Construct"]]], facts["Orientation"], facts["Rule"]]]
		]
	]
]

replayedStep[kind_, _, _, _, _] := replayFailure["the proof has a step of a kind not replayed: " <> ToString[kind]]

stepKey[{kind_String, index_Integer}] := {kind, index}

axiomSides[axiom_Association] := Replace[axiom["Axiom"], {ForAll[_, Equal[l_, r_]] :> {l, r}, Equal[l_, r_] :> {l, r}}]


(* ::Subsubsection:: *)
(*Lemmas for all values*)


(* A lemma for all values of its variables: <|"Sides" -> {l, r}, "Variables" -> {v, ...}, "Proof" -> λ v ... . proof|>.
   Its instance for terms of other variables is its proof applied to their core terms. *)

(* {pattern bindings, flipped} where sides are an instance of target, or of target turned around, the variables those of target *)
renamingMatch[sides_List, target_List, variables_List] := With[{pattern = target /. Thread[variables -> (Pattern[#, Blank[]] & /@ variables)]},
	Which[
		MatchQ[sides, pattern], {Replace[sides, pattern :> variables], False},
		MatchQ[sides, Reverse[pattern]], {Replace[sides, Reverse[pattern] :> variables], True},
		True, None
	]
]

(* the lemma of an axiom: the hypothesis applied to the axiom's terms for its variables *)
axiomLemma[sides_List, axiom_Association, {values_List, flipped_}] := lemmaOver[sides, Function[{freeOf, local},
	With[{proof = makeApplication[axiom["Head"], Function[value, coreTerm[value, freeOf]] /@ values]},
		If[flipped, symmetricProof[coreTerm[Last[sides], freeOf], coreTerm[First[sides], freeOf], proof], proof]
	]
]]

(* the lemma of the equation computed for a step, checked against the step's statement *)
lemmaFromEquation[sides_List, equation_Association] := Replace[renamingMatch[sides, equation["Sides"], equation["Variables"]], {
	None :> replayFailure["a step derives an equation other than the one it states"],
	{values_List, flipped_} :> lemmaOver[sides, Function[{freeOf, local},
		With[{proof = equation["Proof"][AssociationThread[equation["Variables"], Function[value, coreTerm[value, freeOf]] /@ values], local]},
			If[flipped, symmetricProof[coreTerm[Last[sides], freeOf], coreTerm[First[sides], freeOf], proof], proof]
		]
	]]
}]

(* the proof of the sides for all values of their variables: body builds it from the free variables
   standing for them, in the context extended by them *)
lemmaOver[sides_List, body_] := With[{variables = statementVariables[sides]},
	With[{ids = Table[freshFreeVariable[], Length[variables]]},
		{local = Fold[Function[{context, id}, extendContext[context, id, HoldComplete["v"], $replayType, "Explicit"]], $replayContext, ids]},
		<|"Sides" -> sides, "Variables" -> variables, "Proof" -> makeLambda[local, ids, body[AssociationThread[variables, freeVariable /@ ids], local]]|>
	]
]

(* the lemma's proof for the sides with values for its variables, terms over other variables *)
instanceProof[lemma_Association, valueOf_Association, freeOf_Association] :=
	makeApplication[lemma["Proof"], Function[variable, coreTerm[Lookup[valueOf, variable, variable], freeOf]] /@ lemma["Variables"]]

(* the rule of a step as l -> r, its left side matched where it rewrites: an equation the ordering leaves
   unoriented, as commutativity, is l <-> r with patterns on both sides, the side matched the side a critical
   pair names, 1 or 2; either side may have variables the other lacks *)
orientedRule[rule_Rule, _] := rule
orientedRule[TwoWayRule[left_, right_], 1] := Rule[left, right /. Verbatim[Pattern][name_, Verbatim[Blank][]] :> name]
orientedRule[TwoWayRule[left_, right_], 2] := Rule[right, left /. Verbatim[Pattern][name_, Verbatim[Blank][]] :> name]
orientedRule[other_, _] := replayFailure["a step rewrites by no rule: " <> ToString[Short[other, 1]]]

(* the rule of a substitution, which names no side: an unoriented equation is matched by the side that matches
   the subterm it rewrites *)
matchedRule[rule_Rule, _] := rule
matchedRule[TwoWayRule[left_, right_], subterm_] := orientedRule[TwoWayRule[left, right], If[MatchQ[subterm, left], 1, 2]]
matchedRule[other_, _] := orientedRule[other, 1]

(* the rule of a step if it is an instance of the lemma the step cites, or else the lemma's own rule, turned as
   orientation says: FindEquationalProof may cite one lemma's rule for another, as for a lemma it states as a rule *)
lemmaRule[rule_Rule, lemma_Association, orientation_Integer] := If[
	renamingMatch[ruleSides[rule], lemma["Sides"], lemma["Variables"]] =!= None,
	rule,
	With[{oriented = If[orientation === 1, lemma["Sides"], Reverse[lemma["Sides"]]], variables = lemma["Variables"]},
		Rule[First[oriented] /. Thread[variables -> (Pattern[#, Blank[]] & /@ variables)], Last[oriented]]
	]
]
lemmaRule[rule_, _, _] := rule

(* {l, r} of a rule, as Wolfram expressions, its patterns' names the variables; the rule names its
   variables in its own order, not the lemma's *)
ruleSides[rule_Rule] := {First[rule] /. Verbatim[Pattern][name_, Verbatim[Blank][]] :> name, Last[rule]}

(* the variables of the left side, then those only the right side has *)
ruleVariables[rule_Rule] := DeleteDuplicates @ Join[Cases[First[rule], Verbatim[Pattern][name_, _] :> name, {0, Infinity}, Heads -> True], statementVariables[{Last[rule]}]]

(* a proof of left == right, an instance of the lemma turned as orientation says, or else turned the other way,
   as an unoriented equation matched by its second side is, the lemma's variables found by matching its sides
   against the instance *)
orientedInstanceProof[lemma_Association, orientation_Integer, pair_List, freeOf_Association] := Replace[
	instanceUnder[lemma, orientation, pair, freeOf],
	None :> Replace[instanceUnder[lemma, -orientation, pair, freeOf], None :> replayFailure["a rule is no instance of its lemma"]]
]

instanceUnder[lemma_Association, orientation_Integer, {left_, right_}, freeOf_Association] := With[
	{oriented = If[orientation === 1, lemma["Sides"], Reverse[lemma["Sides"]]], variables = lemma["Variables"]},
	{patterned = oriented /. Thread[variables -> (Pattern[#, Blank[]] & /@ variables)]},
	If[ ! MatchQ[{left, right}, patterned],
		None,
		(* the variables go into the rule as values, for its right side to name them *)
		With[{proof = instanceProof[lemma, AssociationThread[variables, Replace[{left, right}, patterned :> variables]], freeOf]},
			If[orientation === 1, proof, symmetricProof[coreTerm[right, freeOf], coreTerm[left, freeOf], proof]]
		]
	]
]

(* an equation computed by a step: <|"Sides", "Variables", "Proof" -> Function[{values, local}, proof]|>, values the free variables of its variables *)
criticalPair[construct_Association, orientation_Integer, rule_Rule, matching_Association, matchingOrientation_Integer, matchingRule_Rule, position_List] := Module[
	{l1, r1, l2, r2, renaming, σ, overlap, first, second, variables},
	{l1, r1} = ruleSides[rule];
	renaming = AssociationThread[ruleVariables[matchingRule], Table[Symbol["TypeTheoryEquational`y" <> ToString[k]], {k, Length[ruleVariables[matchingRule]]}]];
	{l2, r2} = ruleSides[matchingRule] /. renaming;
	σ = unified[subtermAt[l1, position], l2, Join[ruleVariables[rule], Values[renaming]]];
	If[σ === None, replayFailure["the rules of a critical pair do not overlap"]];
	overlap = l1 /. σ;
	first = r1 /. σ;
	second = If[position === {}, r2 /. σ, ReplacePart[overlap, position -> (r2 /. σ)]];
	variables = statementVariables[{first, second}];
	<|
		"Sides" -> {first, second},
		"Variables" -> variables,
		"Proof" -> Function[{freeOf, local}, With[
			{
				overlapTerm = coreTerm[overlap, freeOf],
				firstTerm = coreTerm[first, freeOf],
				secondTerm = coreTerm[second, freeOf],
				firstProof = orientedInstanceProof[construct, orientation, {overlap, first}, freeOf],
				secondProof = positionedProof[overlap, position, matching, matchingOrientation, {l2, r2}, σ, freeOf, local]
			},
			transitiveProof[firstTerm, overlapTerm, secondTerm, symmetricProof[overlapTerm, firstTerm, firstProof], secondProof]
		]]
	|>
]
criticalPair[___] := replayFailure["a critical pair cites what the replay does not read"]

(* the step's input with side rewritten at the position by the rule *)
substitution[input_Association, inputOrientation_Integer, side_Integer, position_List, construct_Association, orientation_Integer, stepRule_] := Module[
	{sides, rule, rewritten, σ, result},
	sides = If[inputOrientation === 1, input["Sides"], Reverse[input["Sides"]]];
	rule = matchedRule[stepRule, subtermAt[If[side === 1, First[sides], Last[sides]], position]];
	{rewritten, σ} = rewrittenAt[If[side === 1, First[sides], Last[sides]], position, rule];
	result = If[side === 1, {rewritten, Last[sides]}, {First[sides], rewritten}];
	<|
		"Sides" -> result,
		"Variables" -> DeleteDuplicates[Join[input["Variables"], statementVariables[result]]],
		"Proof" -> Function[{freeOf, local}, Module[{inputProof, stepProof, u, v},
			{u, v} = Function[term, coreTerm[term, freeOf]] /@ sides;
			inputProof = With[{proof = instanceProof[input, <||>, freeOf]}, If[inputOrientation === 1, proof, symmetricProof[v, u, proof]]];
			stepProof = positionedProof[If[side === 1, First[sides], Last[sides]], position, construct, orientation, ruleSides[rule], σ, freeOf, local];
			If[ side === 1,
				transitiveProof[coreTerm[rewritten, freeOf], u, v, symmetricProof[u, coreTerm[rewritten, freeOf], stepProof], inputProof],
				transitiveProof[u, v, coreTerm[rewritten, freeOf], inputProof, stepProof]
			]
		]]
	|>
]

(* {the term rewritten at the position by the rule, the substitution}; a variable only the right side of the
   rule has is a new variable of the term, z1, z2, ..., names no step's statement uses *)
rewrittenAt[term_, position_List, rule_Rule, fixed_List : {}] := With[
	{sub = subtermAt[term, position], patterned = First[rule], names = DeleteDuplicates @ Cases[First[rule], Verbatim[Pattern][name_, _] :> name, {0, Infinity}, Heads -> True]},
	{newNames = Complement[ruleVariables[rule], names, fixed]},
	If[ ! MatchQ[sub, patterned],
		replayFailure["a rule does not apply where a step rewrites"],
		With[{σ = Join[AssociationThread[names, Replace[sub, patterned :> names]], AssociationThread[newNames, Table[Symbol["TypeTheoryEquational`z" <> ToString[k]], {k, Length[newNames]}]]]},
			{If[position === {}, Last[rule] /. σ, ReplacePart[term, position -> (Last[rule] /. σ)]], σ}
		]
	]
]

(* term == term with the subterm at the position rewritten by the rule {l, r} under σ, the lemma turned as
   orientation says *)
positionedProof[term_, position_List, lemma_Association, orientation_Integer, {ruleLeft_, ruleRight_}, σ_Association, freeOf_Association, local_Association] := With[
	{left = ruleLeft /. σ, right = ruleRight /. σ},
	{proof = orientedInstanceProof[lemma, orientation, {left, right}, freeOf]},
	If[ position === {},
		proof,
		congruenceProof[
			coreTerm[ReplacePart[term, position -> $hole], Append[freeOf, $hole -> boundVariable[0]]],
			coreTerm[left, freeOf],
			coreTerm[right, freeOf],
			proof,
			local
		]
	]
]

$hole = Symbol["TypeTheoryEquational`hole"]

(* the subterm at a position, {} being the whole term, which Extract would read as no positions *)
subtermAt[term_, {}] := term
subtermAt[term_, position_List] := Extract[term, position]


(* ::Subsubsection:: *)
(*Lemmas of the goal*)


(* A lemma of the goal: <|"Sides" -> {u, v}, "Goal" -> True, "Origins" -> {i, j}, "Proofs" -> {proof of side i of the goal == u, proof of side j == v}|>.
   A step rewrites a side, and the conclusion, whose sides are the same, joins the proofs into one of
   the goal. *)
goalSubstitution[kind_, sides_List, input_Association, inputOrientation_Integer, side_Integer, position_List, construct_Association, orientation_Integer, stepRule_] := Module[
	{oriented, origins, proofs, rule, rewritten, σ, result, stepProof, original, newProofs},
	oriented = If[inputOrientation === 1, input["Sides"], Reverse[input["Sides"]]];
	origins = If[inputOrientation === 1, input["Origins"], Reverse[input["Origins"]]];
	proofs = If[inputOrientation === 1, input["Proofs"], Reverse[input["Proofs"]]];
	original = If[side === 1, First[oriented], Last[oriented]];
	rule = matchedRule[stepRule, subtermAt[original, position]];
	(* A right side can mention a parameter of the goal by its name in the hypothesis.
	   It is already fixed, even when it did not occur on the matched left side. *)
	{rewritten, σ} = rewrittenAt[original, position, rule, Keys[$hypothesisConstants]];
	result = If[side === 1, {rewritten, Last[oriented]}, {First[oriented], rewritten}];
	stepProof = positionedProof[original, position, construct, orientation, ruleSides[rule], σ, $hypothesisConstants, $replayContext];
	newProofs = MapAt[
		Function[proof, transitiveProof[coreTerm[goalSide[sideOf[origins, side]], <||>], coreTerm[original, $hypothesisConstants], coreTerm[rewritten, $hypothesisConstants], proof, stepProof]],
		proofs,
		side
	];
	Append[Which[
		kind === "Conclusion" && First[result] === Last[result] && result === sides,
			conclusionProof[First[result], origins, newProofs],
		kind === "Conclusion",
			replayFailure["the conclusion does not state the resulting reflexive equation"],
		result === sides,
			<|"Sides" -> result, "Goal" -> True, "Origins" -> origins, "Proofs" -> newProofs|>,
		Reverse[result] === sides,
			<|"Sides" -> sides, "Goal" -> True, "Origins" -> Reverse[origins], "Proofs" -> Reverse[newProofs]|>,
		True,
			replayFailure["a step derives an equation other than the one it states"]
	], "RewriteProof" -> stepProof]
]

sideOf[pair_List, 1] := First[pair]
sideOf[pair_List, 2] := Last[pair]

goalSide[index_Integer] := sideOf[$goalSides, index]

(* s == t from s == w and t == w, or the same with the sides of the goal turned around *)
conclusionProof[common_, origins_List, proofs_List] := With[{s = coreTerm[goalSide[1], <||>], t = coreTerm[goalSide[2], <||>], w = coreTerm[common, $hypothesisConstants]},
	<|"GoalProof" -> If[ origins === {1, 2},
		transitiveProof[s, w, t, First[proofs], symmetricProof[t, w, Last[proofs]]],
		transitiveProof[s, w, t, Last[proofs], symmetricProof[t, w, First[proofs]]]
	]|>
]


(* ::Subsection:: *)
(*Unification*)


(* the most general substitution of the variables that makes a and b the same, or None *)
unified[a_, b_, variables_List] := Catch[Fold[Function[{σ, pair}, unifiedPair[First[pair] /. σ, Last[pair] /. σ, σ, variables]], <||>, {{a, b}}], $notUnified]

unifiedPair[a_, b_, σ_, _] /; a === b := σ
unifiedPair[a_Symbol, b_, σ_, variables_] /; MemberQ[variables, a] := bound[a, b, σ]
unifiedPair[a_, b_Symbol, σ_, variables_] /; MemberQ[variables, b] := bound[b, a, σ]
unifiedPair[(head_)[arguments___], (head_)[otherArguments___], σ_, variables_] /; Length[{arguments}] === Length[{otherArguments}] :=
	Fold[Function[{accumulated, pair}, unifiedPair[First[pair] /. accumulated, Last[pair] /. accumulated, accumulated, variables]], σ, Transpose[{{arguments}, {otherArguments}}]]
unifiedPair[_, _, _, _] := Throw[None, $notUnified]

bound[variable_, value_, σ_] := If[ ! FreeQ[value, variable],
	Throw[None, $notUnified],
	Append[(# /. variable -> value) & /@ σ, variable -> value]
]


(* ::Section:: *)
(*Equations with their laws supplied*)


equationArguments::usage = "equationArguments[held] gives the arguments held separately."
equationSymbol::usage = "equationSymbol[held] reads a symbol with no evaluation rules."
equationNode::usage = "equationNode[held, variables] reads a first-order term and records the arities of its parameters."
recordArity::usage = "recordArity[name, count] checks that every use of name has count arguments."
readEquation::usage = "readEquation[held] gives the bound variables and sides of an equation."
readLaws::usage = "readLaws[held] reads a law or a list of laws."
equationFailure::usage = "equationFailure[reason, tag] reports why the equational proof could not be checked."
equationReport::usage = "equationReport[object] gives the checked proof, the assumptions and the original certificate."
equationBinder::usage = "equationBinder[name] holds the name of a parameter or hypothesis."
operationType::usage = "operationType[arity] gives the type of an operation on the carrier."
lawType::usage = "lawType[law] gives the core type of the law, abstracting its quantified variables."
equationContext::usage = "equationContext[state] gives the local context of the first open goal."
checkedEquations::usage = "checkedEquations[object, target, premises] builds the statement and checks the certificate in the prelude."
saveEquationStep::usage = "saveEquationStep[key, step, lemma] records the rewrites or proves a new local lemma."
equationSyntax::usage = "equationSyntax[term] gives a held surface argument for a tactic."
equationExact::usage = "equationExact[state, term] supplies the proof as a surface term or as a checked core refinement."
saveLocalEquation::usage = "saveLocalEquation[key, lemma] proves the lemma once and returns a reference to the resulting hypothesis."
closeEquationProof::usage = "closeEquationProof[statement, term] applies the recorded rewrites or the full equality proof and checks the result."

(* A first-order signature has one carrier. Each name has one arity, zero for a parameter.
   Inspect the held language before giving it to the prover. A definition on f must not
   evaluate f[x] away or turn it into a different equation. *)
equationArguments[HoldComplete[arguments___]] := List @@ Map[HoldComplete, HoldComplete[arguments]]

equationSymbol[HoldComplete[name_Symbol]] /; OwnValues[name] === {} && DownValues[name] === {} && UpValues[name] === {} &&
	(Context[name] =!= "System`" || MemberQ[{CircleTimes, CirclePlus, OverBar, CenterDot}, name] ||
		StringMatchQ[SymbolName[name], RegularExpression["[\\x{F800}-\\x{F819}]"]]) := name
equationSymbol[_] := replayFailure["expected an uninterpreted symbol with no definitions"]

equationNode[HoldComplete[head_Symbol[arguments__]], variables_List] := With[
	{name = equationSymbol[HoldComplete[head]], argumentsHeld = equationArguments[HoldComplete[arguments]]},
	If[MemberQ[variables, name], replayFailure["a quantified variable is used as an operation"]];
	recordArity[name, Length[argumentsHeld]];
	name @@ (Function[argument, equationNode[argument, variables]] /@ argumentsHeld)
]
equationNode[held_, variables_List] := With[{name = equationSymbol[held]},
	If[! MemberQ[variables, name], recordArity[name, 0]];
	name
]

recordArity[name_, count_] := If[ Lookup[$equationArities, name, count] === count,
	$equationArities[name] = count,
	replayFailure["an operation occurs with different arities"]
]

readEquation[HoldComplete[{equation_}]] := readEquation[HoldComplete[equation]]
readEquation[HoldComplete[ForAll[binder_, body_]]] := With[
	{variables = equationSymbol /@ equationArguments[HoldComplete[binder] /. HoldComplete[{names___}] :> HoldComplete[names]]},
	If[! DuplicateFreeQ[variables], replayFailure["an equation binds the same variable twice"]];
	readEquation[HoldComplete[body], variables]
]
readEquation[held_] := readEquation[held, {}]
readEquation[HoldComplete[Equal[left_, right_]], variables_List] :=
	<|"Variables" -> variables, "Sides" -> {equationNode[HoldComplete[left], variables], equationNode[HoldComplete[right], variables]}|>
readEquation[_, _] := replayFailure["expected one first-order equation, optionally quantified with ForAll"]

readLaws[HoldComplete[{laws__}]] := readEquation /@ equationArguments[HoldComplete[laws]]
readLaws[law_] := {readEquation[law]}

equationFailure[reason_, _] := Failure["EquationalProof", <|"MessageTemplate" -> "Cannot replay the equational proof. `1`.", "MessageParameters" -> {reason}|>]

findProofFromLaws[heldGoal : HoldComplete[goal_], heldLaws : HoldComplete[laws_], options_List] := Catch[
	Block[{$equationArities = <||>}, Module[{seconds, object},
		If[ ! AllTrue[Flatten[options], MatchQ[(Rule | RuleDelayed)[Method | TimeConstraint, _]]] ||
			! MemberQ[{Automatic, "FindEquationalProof"}, OptionValue[TypeTheoryFindProof, options, Method]],
			replayFailure["explicit laws take Method -> Automatic or \"FindEquationalProof\" and TimeConstraint"]
		];
		seconds = OptionValue[TypeTheoryFindProof, options, TimeConstraint];
		If[ ! (seconds === Infinity || (NumberQ[seconds] && TrueQ[seconds > 0])), replayFailure["expected a positive time constraint"]];
		readEquation[heldGoal];
		readLaws[heldLaws];
		object = TimeConstrained[Quiet[FindEquationalProof[goal, laws]], seconds, $Aborted];
		If[! MatchQ[object, _ProofObject], replayFailure["FindEquationalProof found no proof within the time allowed"]];
		equationReport[object]
	]],
	$replayFailure, equationFailure
]

proofFromEquations[object_ProofObject] := Replace[equationReport[object], result_Association :> result["Proof"]]
proofFromEquations[_] := equationFailure["no proof object was produced", None]

equationReport[object : HoldPattern[ProofObject["EquationalLogic", goal_, laws_, _Association]]] := Catch[
	catchKernelFailure @ withEquationContext[{TypeTheoryEnvironment["Prelude"], <||>, None, 1, None},
		Block[{$equationArities = <||>, $equationState, $equationRewrites = <||>, $conclusionPath = None},
			With[{target = readEquation[HoldComplete[goal]]},
				{premises = readLaws[HoldComplete[laws]]},
				checkedEquations[object, target, premises]
			]
		]
	],
	$replayFailure, equationFailure
]
equationReport[_] := equationFailure["expected an equational ProofObject", None]

(* Generated labels are strings. Input symbols keep their identity, even where an input
   has the same spelling as a generated label. *)
equationBinder[name_] := HoldComplete[name]

operationType[arity_Integer] := Nest[Function[result, coreImplication[$replayType, result]], $replayType, arity]

lawType[law_Association] := With[
	{variables = law["Variables"], sides = law["Sides"]},
	{ids = Table[freshFreeVariable[], Length[variables]]},
	{local = AssociationThread[ids, Function[name, <|"Name" -> equationBinder[name], "Type" -> $replayType, "Binder" -> "Explicit"|>] /@ variables],
	 values = AssociationThread[variables, freeVariable /@ ids]},
	makeDependentFunctionType[local, ids, coreEquality[$replayType, coreTerm[First[sides], values], coreTerm[Last[sides], values]]]
]

equationContext[TypeTheoryProof[data_Association]] := currentGoal[data, First[data["Goals"]]]["Context"]

checkedEquations[object_, target_, premises_] := Module[
	{variables, parameters, carrier, ids, context, names, axiomIds, statement, introduced, localIds, axioms, rows, term, checked, labels, used},
	variables = target["Variables"];
	If[ ! DisjointQ[variables, Keys[$equationArities]], replayFailure["a goal variable is also a free parameter of a law"]];
	(* Distinguish an introduced variable from the same letter bound locally in a law.
	   A parameter free in one law and bound in another needs two interpretations. *)
	If[ ! DisjointQ[Flatten[Lookup[premises, "Variables"]], Flatten[Function[law,
		Complement[Cases[law["Sides"], _Symbol, Infinity, Heads -> True], law["Variables"]]
	] /@ premises]], replayFailure["a name is both a parameter and a bound variable of the laws"]];
	names = Join[Keys[$equationArities], variables];
	With[{boundNames = Union[variables, Flatten[Lookup[premises, "Variables"]]]},
		{renaming = Function[name, name -> Unique[]] /@ Intersection[names, boundNames]},
		parameters = names /. renaming;
		$goalSides = target["Sides"] /. renaming
	];
	carrier = freshFreeVariable[];
	$replayType = freeVariable[carrier];
	context = extendContext[<||>, carrier, HoldComplete["U"], universeSort[1], "Explicit"];
	ids = Table[freshFreeVariable[], Length[parameters]];
	$headOfSymbol = AssociationThread[parameters, freeVariable /@ ids];
	MapThread[Function[{id, name},
		context = extendContext[context, id, equationBinder[name], operationType[Lookup[$equationArities, name, 0]], "Explicit"]
	], {ids, names}];
	labels = Table["law" <> ToString[index], {index, Length[premises]}];
	MapThread[Function[{label, law},
		context = extendContext[context, freshFreeVariable[], equationBinder[label], lawType[law], "Explicit"]
	], {labels, premises}];
	statement = makeDependentFunctionType[context, Keys[context], lawType[<|"Variables" -> {}, "Sides" -> $goalSides|>]];
	sortLevel[$replayEnvironment, <||>, statement];
	introduced = TypeTheoryTactic @@ Prepend[Join @@ Lookup[Values[context], "Name"], "Introduce"];
	$equationState = introduced[newProofState[$replayEnvironment, statement, {}]];
	If[FailureQ[$equationState], throwFailure[$equationState]];
	$replayContext = equationContext[$equationState];
	localIds = Keys[$replayContext];
	$replayType = freeVariable[First[localIds]];
	$headOfSymbol = AssociationThread[parameters, freeVariable /@ Take[Rest[localIds], Length[ids]]];
	axiomIds = Take[localIds, -Length[premises]];
	axioms = MapThread[Function[{id, law}, <|
		"Variables" -> law["Variables"], "Head" -> freeVariable[id], "Axiom" -> (Equal @@ law["Sides"])
	|>], {axiomIds, premises}];
	rows = Normal[object["ProofDataset"]];
	If[! AssociationQ[rows], replayFailure["the certificate has no proof dataset"]];
	If[ ! AllTrue[Keys[rows], MatchQ[{_String, _Integer}]] || ! AllTrue[Values[rows], MatchQ[KeyValuePattern[{"Statement" -> _HoldForm, "Proof" -> _Association}]]],
		replayFailure["a row of the proof dataset is malformed"]
	];
	term = replaySteps[$goalSides, axioms, rows, saveEquationStep];
	checked = closeEquationProof[statement, term];
	If[FailureQ[checked], throwFailure[checked]];
	(* Open the introductory lambdas with the original local ids to count law references.
	   A prover can include axioms in its dataset which no derived step used. *)
	used = Fold[Function[{body, id}, Replace[body, lambdaAbstraction[_, _, inner_, _] :> instantiateBoundVariable[inner, freeVariable[id]]]],
		completedProofTerm[checked], localIds];
	<|
		"Statement" -> checked["Statement"], "Proof" -> checked, "Prover" -> "FindEquationalProof",
		"Premises" -> labels, "UsedPremises" -> Pick[labels, Function[id, ! FreeQ[used, freeVariable[id]]] /@ axiomIds, True], "ProofObject" -> object
	|>
]

(* Reusable equations get local names. A goal rewrite carries the path back to the
   hypothesis through its input. Ignore paths which never lead to the conclusion. *)
saveEquationStep[key_, step_, lemma_Association] := Which[
	First[key] === "Axiom", lemma,
	First[key] === "Hypothesis",
		$equationRewrites[key] = {};
		lemma,
	KeyExistsQ[lemma, "RewriteProof"],
		With[{path = Lookup[$equationRewrites, Key[Lookup[step["Proof"], "Input", None]], None]},
			If[ ! ListQ[path], replayFailure["a goal rewrite has no earlier path from the hypothesis"]];
			$equationRewrites[key] = Append[path, lemma["RewriteProof"]];
			If[First[key] === "Conclusion", $conclusionPath = $equationRewrites[key]];
			lemma
		],
	True,
		saveLocalEquation[key, lemma]
]
saveEquationStep[_, _, _] := replayFailure["a proof step could not be reconstructed"]

(* The prover may orient the law in reverse and reverse it again for a rewrite.
   Cancel the two symmetries in the suggested tactic. Elaboration checks it anew. *)
equationSyntax[term_] := heldFromSyntax[delaborate[$replayEnvironment, $replayContext, betaNormalize[term]]] //.
	HoldPattern["equalitySymmetry"["equalitySymmetry"[proof_]]] :> proof

equationExact[state_, term_] := With[{exact = TypeTheoryTactic @@ Prepend[equationSyntax[term], "Exact"]},
	Replace[exact[state], _Failure :> With[{core = abstractFreeVariables[term, Keys[$replayContext]]}, TypeTheoryTactic["Refine", core, {}][state]]]
]

saveLocalEquation[key_, lemma_] := Module[{name, term, type, have, next},
	name = If[First[key] === "CriticalPairLemma", "criticalPair", "substitution"] <> ToString[Last[key]];
	term = lemma["Proof"];
	type = inferType[$replayEnvironment, $replayContext, term];
	have = TypeTheoryTactic @@ Join[HoldComplete["Have"], equationBinder[name], equationSyntax[type]];
	next = equationExact[have[$equationState], term];
	If[FailureQ[next], throwFailure[next]];
	$equationState = next;
	$replayContext = equationContext[next];
	Append[lemma, "Proof" -> freeVariable[Last[Keys[$replayContext]]]]
]

closeEquationProof[statement_, term_] := Module[{tactics, proof},
	If[ ! ListQ[$conclusionPath], replayFailure["the conclusion has no rewrite path from the hypothesis"]];
	With[{data = First[$equationState]},
		checkHasType[$replayEnvironment, $replayContext, term, currentGoal[data, First[data["Goals"]]]["Type"]]
	];
	tactics = Function[step, TypeTheoryTactic @@ Prepend[equationSyntax[step], "Rewrite"]] /@ $conclusionPath;
	proof = runTactics[$equationState, tactics];
	If[ ! MatchQ[proof, _TypeTheoryProof] || proof["Goals"] =!= {}, proof = equationExact[$equationState, term]];
	verifyProofInKernel[$replayEnvironment, statement, {}, proof]
]
