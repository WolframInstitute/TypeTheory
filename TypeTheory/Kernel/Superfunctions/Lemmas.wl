(* ::Package:: *)

(*
The environment's theorems as the saturation uses them: each theorem's shape (its variables, premises, conclusion
and the patterns that find it), the heads that find lemmas, the natural numbers' terms in one form, first-order
matching, and the instances at a goal's subterms and at its target.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[$arithmeticHeads]
PackageScoped[backwardInstances]
PackageScoped[coreMatch]
PackageScoped[theoremSpecialization]
PackageScoped[definitionEquationTheorems]
PackageScoped[conjecturedTheorems]
PackageScoped[statementConjectures]
PackageScoped[restatedProof]
PackageScoped[environmentDefinitionQ]
PackageScoped[environmentLemmas]
PackageScoped[goalCandidates]
PackageScoped[instanceOf]
PackageScoped[integerOrderHeadQ]
PackageScoped[lemmaInstances]
PackageScoped[$localLemmas]
PackageScoped[localLemmas]
PackageScoped[naturalNormalized]
PackageScoped[numericOperationHeadQ]
PackageScoped[$saturationLocalLemmas]
PackageScoped[$saturationPremises]
PackageScoped[$triggerEnvironment]
PackageScoped[triggerHeadQ]
PackageScoped[unnamedBinders]
PackageScoped[userSymbolQ]


(* ::Section:: *)
(*Usage Messages*)


$arithmeticHeads::usage = "$arithmeticHeads is the list of the constants that find no lemma: arithmetic, comparisons, connectives and equality."
backwardInstances::usage = "backwardInstances[environment, target, candidates] gives the instances of the environment's theorems whose conclusion matches target, an unknown the match leaves open solved by algebra or taken from the candidate terms.\n\
backwardInstances[environment, target] takes no candidates."
coreMatch::usage = "coreMatch[pattern, term, variables, binding] gives the binding, id -> term, that extends binding and makes pattern, its free variables variables, equal to term, or None."
conjecturedTheorems::usage = "conjecturedTheorems[environment, conjectures, prove, inline] gives, for each conjecture {name, {statement, case}} of statementConjectures, the theorem prove[statement] proves, as <|\"Name\" -> HoldComplete[name], \"Declaration\" -> TypeTheoryTheorem[name, proof], \"Term\" -> inline[term]|>, and none where prove gives a Failure."
statementConjectures::usage = "statementConjectures[environment, statement] gives {name, {conjecture, case}} for each definition of one natural number that statement applies, that recurses and that a Wolfram Language function computes: the closed form a polynomial fits to its values, d c[n] == P[n], case \"ClosedForm\", or else 1 <= c[n] where every value is at least 1, case \"Positive\"."
definitionEquationTheorems::usage = "definitionEquationTheorems[environment, statement] gives, for each definition c that statement applies and that recurses on a natural number argument, its equations c[..., 0, ...] == z and c[..., m + 1, ...] == s[m, c[..., m, ...]] as <|\"Name\" -> HoldComplete[name], \"Declaration\" -> TypeTheoryTheorem[name, proof], \"Term\" -> term|>, each proved by computation and checked by the kernel, under a name the environment does not declare; for a recursion on the k values before, as the Fibonacci numbers, the values at 0, ..., k - 1 and c[..., m + k, ...] == s[c[..., m, ...], ..., c[..., m + k - 1, ...]], whose record has \"Order\" -> k."
restatedProof::usage = "restatedProof[environment, statement, term] gives the TypeTheoryProof of statement by the proof term term, checked by the kernel, or a Failure."
environmentDefinitionQ::usage = "environmentDefinitionQ[environment, name] gives True if name is a definition of environment that is no coercion, remembered for each environment and name."
environmentLemmas::usage = "environmentLemmas[environment] gives the shapes of the environment's theorems that the saturation uses, <|\"Name\", \"Variables\", \"Slots\", \"Premises\", \"Conclusion\", \"Patterns\", \"Rewrites\", ...|>, and of $localLemmas, computed once for each environment."
goalCandidates::usage = "goalCandidates[environment, context, target, premises] gives the terms of a goal an unknown of a backward instance may stand for, six at most: the sums of a variable and a number in target, then its natural variables.\n\
goalCandidates[environment, context, target] takes no premises."
integerOrderHeadQ::usage = "integerOrderHeadQ[head] gives True if head is the integers' order, <= or <, a relation named by a string that finds no lemmas forward yet is found backward, takes the theorems a hypothesis is a premise of, and is bridged modulo the ring."
instanceOf::usage = "instanceOf[lemma, binding] gives the instance of the theorem shape lemma at the binding, <|\"Lemma\", \"Rewrites\", \"SelfFeeding\", \"Slots\", \"Premises\", \"Conclusion\"|>, or None for a binding None."
lemmaInstances::usage = "lemmaInstances[environment, terms] gives the distinct instances of the environment's theorems at the subterms of the terms, found by the theorems' patterns."
$localLemmas::usage = "$localLemmas is the list of the shapes of the hypotheses of the statement being saturated that are theorems themselves, an implication or a universal statement."
localLemmas::usage = "localLemmas[environment, context, hypothesisIds, premises] gives the shapes of the premises that are implications or universal statements, named by their hypotheses' free variables; none where $saturationLocalLemmas is False."
naturalNormalized::usage = "naturalNormalized[term] gives term with its natural number terms in one form, equal by computation: 0 for \"zero\", x + 1 for a successor, sums of numbers folded and numbers outside, a power by a successor as the product it is defined as."
numericOperationHeadQ::usage = "numericOperationHeadQ[name] gives True if name is an operation of the integers or the rationals named by a string, as \"rationalSubtraction\"."
$saturationLocalLemmas::usage = "$saturationLocalLemmas is True where the hypotheses that are implications or universal statements are used as theorems; False in the provers' early saturation."
$saturationPremises::usage = "$saturationPremises is All, where the saturation takes the environment's theorems its subterms find, or the list of the names of the theorems and propositional axioms it takes alone, each HoldComplete[name] or a string, the closed ones among them as hypotheses."
$triggerEnvironment::usage = "$triggerEnvironment is the environment the saturation works in, whose definitions named by strings are heads that find lemmas, or None."
triggerHeadQ::usage = "triggerHeadQ[head] gives True if the core constant head finds lemmas: not one of $arithmeticHeads, and for string keys and arithmetic overloads, a definition of $triggerEnvironment or a designated operation."
unnamedBinders::usage = "unnamedBinders[type] gives the core type with the names of its binders dropped, so that two statements that differ only in them are the same."
userSymbolQ::usage = "userSymbolQ[name] gives True if name is HoldComplete of a symbol outside System` other than a library arithmetic overload."


(* ::Section:: *)
(*Function Definitions*)


(* The instances of the environment's theorems at the terms' subterms, distinct: each <|"Lemma" -> name, "Slots" ->
   {{"Data", term} | {"Premise", k}, ...}, "Premises" -> {premise, ...}, "Conclusion" -> conclusion|> *)
lemmaInstances[environment_, terms_List] := With[
	{
		sites = triggerSites[terms],
		(* the applications of arithmetic, for the theorems that rewrite by a left side of arithmetic *)
		arithmeticSites = If[ AnyTrue[environmentLemmas[environment], Function[lemma, TrueQ[lemma["Arithmetic"]]]],
			DeleteDuplicates[Cases[terms, site_application /; arithmeticSiteQ[site] && looseBoundRange[site] == 0, {0, Infinity}]],
			{}
		]
	},
	DeleteDuplicatesBy[
		Catenate[Map[
			Function[lemma, Catenate[Map[
				Function[pattern, DeleteCases[Map[Function[site, instanceOf[lemma, coreMatch[pattern, site, lemma["Variables"], <||>]]], If[TrueQ[lemma["Arithmetic"]] && arithmeticSiteQ[pattern], arithmeticSites, sites]], None]],
				lemma["Patterns"]
			]]],
			environmentLemmas[environment]
		]],
		Function[instance, instance["Conclusion"]]
	]
]

instanceOf[_, None] := None
instanceOf[lemma_Association, binding_Association] := <|
	"Lemma" -> lemma["Name"],
	"Rewrites" -> TrueQ[Lookup[lemma, "Rewrites", False]],
	"SelfFeeding" -> TrueQ[Lookup[lemma, "SelfFeeding", False]],
	"Slots" -> Map[Replace[{{"Data", id_} :> {"Data", binding[id]}, other_ :> other}], lemma["Slots"]],
	"Premises" -> Map[Function[premise, naturalNormalized[boundTerm[premise, binding]]], lemma["Premises"]],
	"Conclusion" -> naturalNormalized[boundTerm[lemma["Conclusion"], binding]]
|>

(* the term with the binding's values for its free variables: rules with values, since a delayed rule's right side
   stays unevaluated inside the held application *)
boundTerm[term_, binding_Association] := ReplaceAll[term, KeyValueMap[Function[{id, value}, freeVariable[id] -> value], binding]]

(* first-order matching of a pattern, its variables free variables of the lemma, against a term: the binding, or None *)
coreMatch[_, _, _, None] := None
coreMatch[freeVariable[id_], term_, variables_List, binding_Association] /; MemberQ[variables, id] := Which[
	! KeyExistsQ[binding, id], Append[binding, id -> term],
	binding[id] === term, binding,
	True, None
]

(* a power by a variable matches the product a power by a successor is, b^e b, the variable bound to e + 1: the
   binomial theorem's (a + 1)^n at the (a + 1)^q (a + 1) that (a + 1)^(q + 1) is in the natural numbers' one form *)
coreMatch[
	application[application[constantReference[HoldComplete[Power], _], base_], freeVariable[exponent_]],
	application[application[constantReference[HoldComplete[Times], _], application[application[constantReference[HoldComplete[Power], _], termBase_], termExponent_]], repeated_],
	variables_,
	binding_Association
] /; MemberQ[variables, exponent] && termBase === repeated := coreMatch[
	freeVariable[exponent],
	coreNaturalPlus[termExponent, Construct[naturalLiteral, 1]],
	variables,
	coreMatch[base, termBase, variables, binding]
]

(* a sum with a number matches a number at least as large, its other summand bound to the difference: Pascal's rule's
   Binomial[n + 1, k + 1] at Binomial[n + 1, 1], k bound to 0 *)
coreMatch[
	application[application[constantReference[HoldComplete[Plus], _], pattern_], naturalLiteral[c_Integer]],
	naturalLiteral[m_Integer],
	variables_,
	binding_Association
] /; m >= c := coreMatch[pattern, Construct[naturalLiteral, m - c], variables, binding]

(* and a sum with a larger number, its other summand bound to the term plus the difference: k + 1 at x + 2, k bound to
   x + 1, so that Pascal's rule meets Binomial[n + 2, j + 2] *)
coreMatch[
	application[application[constantReference[HoldComplete[Plus], _], pattern_], naturalLiteral[c_Integer]],
	application[application[constantReference[HoldComplete[Plus], _], term_], naturalLiteral[m_Integer]],
	variables_,
	binding_Association
] /; m > c := coreMatch[pattern, coreNaturalPlus[term, Construct[naturalLiteral, m - c]], variables, binding]

coreMatch[application[f_, a_], application[g_, b_], variables_, binding_] := coreMatch[a, b, variables, coreMatch[f, g, variables, binding]]
coreMatch[pattern_, term_, _, binding_] := If[pattern === term, binding, None]

(* The heads that find a lemma: constants other than the arithmetic, the comparisons, the connectives and equality. A
   string key or scoped arithmetic overload qualifies if it names a definition of the environment
   ($triggerEnvironment) that is no coercion and none of the integers' or rationals' arithmetic, as a definition the
   user declares; the integers' remainder, quotient, divisibility and modular power are always. *)
$arithmeticHeads = HoldComplete /@ Unevaluated[{Plus, Times, Power, Subtract, Minus, Equal, Unequal, LessEqual, Less, GreaterEqual, Greater, And, Or, Not, Implies}]

$numericStringHeads = HoldComplete /@ {
	"successor", "zero", "integerOfNatural", "integerAddition", "integerMultiplication", "integerSubtraction", "integerNegation", "integerPower",
	"integerLessEqual", "integerLess", "integerGreaterEqual", "integerGreater", "rationalOfInteger", "rationalAddition", "rationalMultiplication",
	"rationalSubtraction", "rationalDivision", "rationalNegation", "rationalPower"
}

$triggerEnvironment = None

(* The integers' order, <= and <, an operation named by a string that finds no lemmas forward, so that the integers'
   laws do not fire everywhere, is still a relation of facts: a theorem concluding it is found backward, as x <= y from 0
   <= y - x, a premise of it takes the theorems a hypothesis is a premise of, 0 <= y - x at x <= y, and the bridge
   modulo the ring takes it, 0 <= (y - x) z of the nonnegative product at 0 <= y z - x z *)
integerOrderHeadQ[relation_] := MatchQ[relation, constantReference[HoldComplete["integerLessEqual" | "integerLess"], _]]

triggerHeadQ[constantReference[name_HoldComplete, _]] := ! MemberQ[$arithmeticHeads, name] && (
	! MatchQ[name, HoldComplete[_String]] && ! KeyExistsQ[$arithmeticOperations, name] || definitionTriggerQ[name]
)
triggerHeadQ[_] := False

definitionTriggerQ::usage = "definitionTriggerQ[name] gives True for library operations and definitions that trigger lemma search."

definitionTriggerQ[name_HoldComplete] := MemberQ[{HoldComplete["integerMod"], HoldComplete["integerQuotient"], HoldComplete[integerDivisible], HoldComplete[integerPowerMod]}, name] ||
	! MemberQ[$numericStringHeads, name] && environmentDefinitionQ[$triggerEnvironment, name]

(* whether the name is a definition of the environment that is no coercion, remembered for each environment and name *)
$definitionTriggers = <||>

environmentDefinitionQ[None, _] := False
environmentDefinitionQ[environment_, name_HoldComplete] := Lookup[$definitionTriggers, Key[{environment, name}], With[
	{answer = MatchQ[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], record_Association /; record["Kind"] === "Definition" && ! TrueQ[record["Coercion"]]]},
	$definitionTriggers = Append[If[Length[$definitionTriggers] > 20000, <||>, $definitionTriggers], {environment, name} -> answer];
	answer
]]

(* The natural numbers' terms in one form, the same by computation: 0 for "zero", x + 1 for a successor, and a power by a
   successor as the product it is defined as, a^n a; the provers put targets, hypotheses and the environment's theorems
   in it, so that a goal of an induction, with zero and successors, matches the theorems, written with 0 and n + 1 *)
naturalNormalized[term_] := ReplaceRepeated[term, {
	constantReference[HoldComplete["zero"], _] :> With[{zero = Construct[naturalLiteral, 0]}, zero /; True],
	application[application[constantReference[HoldComplete[Power], _], base_], application[constantReference[HoldComplete["successor"], _], exponent_]] :>
		With[{product = coreNaturalTimes[coreNaturalPower[base, exponent], base]}, product /; True],
	application[application[constantReference[HoldComplete[Power], _], base_], application[application[constantReference[HoldComplete[Plus], _], exponent_], naturalLiteral[1]]] :>
		With[{product = coreNaturalTimes[coreNaturalPower[base, exponent], base]}, product /; True],
	application[constantReference[HoldComplete["successor"], _], argument_] :> With[{sum = coreNaturalPlus[argument, Construct[naturalLiteral, 1]]}, sum /; True],
	(* a sum of a term and numbers is the term and one number, (x + 1) + 1 as x + 2, the one form patterns meet *)
	application[application[constantReference[HoldComplete[Plus], _], application[application[constantReference[HoldComplete[Plus], _], x : Except[_naturalLiteral]], naturalLiteral[a_Integer]]], naturalLiteral[b_Integer]] :>
		With[{sum = coreNaturalPlus[x, Construct[naturalLiteral, a + b]]}, sum /; True],
	(* addition recurses on its second argument, so x + 0 is x and x + (y + c) is (x + y) + c by computation: the
	   number outside, where a power or a definition by a successor meets it, as x^(a + (k + 1)) the step of an
	   induction on k gives *)
	application[application[constantReference[HoldComplete[Plus], _], x_], naturalLiteral[0]] :> x,
	application[application[constantReference[HoldComplete[Plus], _], x_], application[application[constantReference[HoldComplete[Plus], _], y : Except[_naturalLiteral]], naturalLiteral[c_Integer]]] :>
		With[{sum = coreNaturalPlus[coreNaturalPlus[x, y], Construct[naturalLiteral, c]]}, sum /; True],
	(* a sum or a product of numbers is the number it computes to, 0 + 1 as 1 *)
	application[application[constantReference[HoldComplete[Plus], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{sum = Construct[naturalLiteral, a + b]}, sum /; True],
	application[application[constantReference[HoldComplete[Times], _], naturalLiteral[a_Integer]], naturalLiteral[b_Integer]] :> With[{product = Construct[naturalLiteral, a b]}, product /; True]
}]

(* The environment's theorems that a goal can find: each <|"Name", "Variables", "Slots", "Premises", "Conclusion",
   "Patterns"|>, its data binders free variables and its premises the propositions it assumes, its patterns the
   applications of trigger heads in its conclusion that hold all its variables, which find it forward, and none for
   a theorem found only backward, as "remainderUnique"; computed once for each environment, whose stores never change,
   and none for an environment of more than 5000 constants; the cache holds the last 16 *)
$environmentLemmas = <||>

environmentLemmas[environment_] := Join[
	theoremLemmas[environment, $saturationPremises],
	(* and the hypotheses of the statement being saturated that are theorems themselves, an implication or a universal
	   statement, as an induction hypothesis Implies[m < p, Mod[s[m], p] == 1] *)
	$localLemmas
]

theoremLemmas[environment_, All] := Lookup[$environmentLemmas, Key[environment], With[{lemmas = lemmasOf[environment]},
	$environmentLemmas = Append[Take[$environmentLemmas, -Min[15, Length[$environmentLemmas]]], environment -> lemmas];
	lemmas
]]

(* The theorems named, where the saturation is given the premises it may use, as a proof another prover found cites
   them: each with the shape it has among all the theorems, a closed one too, which the saturation takes as a hypothesis
   (saturationProofOf), and none that the environment does not declare as a theorem or an axiom that is a proposition.
   An environment of more than 5000 constants has them too, whose theorems are too many to find by their patterns.
   Remembered for the last 16 environments and lists. *)
$premiseLemmas = <||>

theoremLemmas[environment_, names_List] := Lookup[$premiseLemmas, Key[{environment, names}], With[{lemmas = premiseLemmasOf[environment, names]},
	$premiseLemmas = Append[Take[$premiseLemmas, -Min[15, Length[$premiseLemmas]]], {environment, names} -> lemmas];
	lemmas
]]

premiseLemmasOf[environment_, names_List] := Block[{$triggerEnvironment = environment}, DeleteCases[
	Map[
		Function[name, Replace[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], {
			record_Association /; premiseRecordQ[environment, record] :> Replace[
				Replace[lemmaShape[environment, name, record["Type"]], None :> lemmaShape[environment, name, record["Type"], <||>, True]],
				shape_Association :> Append[shape, "Listed" -> True]
			],
			_ -> None
		}]],
		DeleteDuplicates[Map[Replace[name_String :> HoldComplete[name]], names]]
	],
	None
]]

$saturationPremises = All

(* whether a constant's record is a premise the saturation takes: a theorem, or an axiom that is a proposition, of no
   universe parameters *)
premiseRecordQ[environment_, record_Association] := record["UniverseParameters"] === {} &&
	(record["Kind"] === "Theorem" || record["Kind"] === "Axiom" && TrueQ[Quiet[propositionQ[environment, <||>, record["Type"]]]])

(* The equations of the definitions that a statement applies and that recurse on a natural number argument, as a sum
   that TypeTheoryFormalize reads from Sum: c[x, 0] == z and c[x, m + 1] == s[m, c[x, m]], read off by unfolding c at
   0 and at m + 1 one step at a time, through the constant, the function, the recursor and its step, and folding the
   recursion's value at m back into c[x, m], the value at 0 computed where it is a number; each holds by computation, its
   proof checked by the kernel. The prover proves a statement with them as theorems, which a definition by Sum has from no
   one else, and puts their proofs in place of their names: 6 squares[n] == n (n + 1) (2 n + 1) by induction with
   squares[n + 1] == squares[n] + (n + 1)^2. Kept for each environment and definition. *)
definitionEquationTheorems[environment_, statement_] := Catenate[Map[
	Function[name, With[{stated = statedTheorems[environment, name]},
		Select[definitionEquations[environment, name], Function[equation, ! MemberQ[stated, unnamedBinders[equation["Statement"]]]]]
	]],
	Select[
		DeleteDuplicates[Cases[statement, constantReference[name_HoldComplete, {}] :> name, {0, Infinity}]],
		Function[name, ! MemberQ[$arithmeticHeads, name] && environmentDefinitionQ[environment, name] && (userSymbolQ[name] || ! theoremMentionedQ[environment, name])]
	]
]]

(* Before introducing an implication as a hypothesis, try a theorem
   whose entire conclusion is that implication. Decomposing a subtype
   into a value and a proof can lose this match as well. *)
specializationCandidates::usage = "specializationCandidates[environment, statement, names] gives the theorems to try at a statement, newest first for Automatic."

specializationCandidates[environment_, statement_, Automatic] /; smallEnvironmentQ[environment] := With[
	{heads = Select[DeleteDuplicates[Cases[statement, application[constantReference[name_HoldComplete, _], _] :> name, {0, Infinity}]],
		Function[name, userSymbolQ[name] && environmentDefinitionQ[environment, name]]]},
	If[heads === {}, {}, With[
		{names = TakeWhile[Reverse[environmentNames[environment]], Function[name, ! MemberQ[heads, name]]]},
		Select[names, Function[name, With[{record = constantStatementRecord[environment, name]},
			record["Kind"] === "Theorem" && record["UniverseParameters"] === {} && ContainsAll[termConstants[record["Type"]], heads]
		]], 8]
	]]
]
specializationCandidates[environment_, _, names_List] /; Length[names] <= 8 := With[
	{records = Map[Function[name, Quiet[catchKernelFailure[constantStatementRecord[environment, name]]]], names]},
	If[AllTrue[records, Function[record, AssociationQ[record] && record["Kind"] === "Theorem" && record["UniverseParameters"] === {}]], names, {}]
]
specializationCandidates[_, _, _] := {}

appliedTheorem::usage = "appliedTheorem[environment, statement, introductions, name] tries a theorem after the given introductions, accepting only a closed proof."

appliedTheorem[environment_, statement_, introductions_List, name : HoldComplete[theorem_]] := With[
	{proof = proveFromCore[environment, statement, {}, Append[introductions, TypeTheoryTactic["Apply", theorem]]]},
	If[MatchQ[proof, _TypeTheoryProof] && MemberQ[termConstants[completedProofTerm[proof]], name],
		<|"Name" -> name, "Proof" -> proof|>,
		None
	]
]

theoremSpecialization::usage = "theoremSpecialization[environment, statement, names, seconds] applies a named theorem after introducing the data variables. It gives the checked proof and theorem name or None."

theoremSpecialization[environment_, statement_, names_, seconds_] /; TrueQ[seconds > 0] := TimeConstrained[
	Replace[Quiet[catchKernelFailure[With[{candidates = specializationCandidates[environment, statement, names]},
		If[candidates === {}, None, With[
			{introductions = ConstantArray[TypeTheoryTactic["Introduce"], Length[peelLeadingDataBinders[environment, <||>, statement]["VariableIds"]]]},
			Catch[
				Scan[Function[name, With[{result = appliedTheorem[environment, statement, introductions, name]},
					If[AssociationQ[result], Throw[result, theoremSpecialization]]
				]], candidates];
				None,
				theoremSpecialization
			]
		]]
	]]], _Failure -> None],
	Min[2, seconds], None
]
theoremSpecialization[_, _, _, _] := None

(* User functions always supply their recursion equations. Library arithmetic overloads follow
   the same rule as the corresponding System symbols, even though their keys are scoped. *)
userSymbolQ[name : HoldComplete[symbol_Symbol]] := Context[Unevaluated[symbol]] =!= "System`" && ! KeyExistsQ[$arithmeticOperations, name]
userSymbolQ[_] := False

(* the statements of the environment's theorems about the constant, their binders unnamed, which an equation that says
   the same does not repeat: a rule stated already rewrites as it was stated, in its place among the theorems *)
statedTheorems[environment_, name_HoldComplete] := Map[
	Function[lemma, unnamedBinders[Quiet[catchKernelFailure[constantStatementRecord[environment, lemma["Name"]]["Type"]]]]],
	Select[
		Block[{$triggerEnvironment = environment}, environmentLemmas[environment]],
		Function[lemma, MatchQ[lemma["Name"], _HoldComplete] && ! FreeQ[lemma["Conclusion"], constantReference[name, _]]]
	]
]

unnamedBinders[type_] := Replace[type, dependentFunctionType[_, domain_, codomain_, binder_] :> dependentFunctionType[None, domain, codomain, binder], {0, Infinity}]

(* The lemmas a statement about definitions may need that no one stated: for a definition of one natural number that the
   statement applies, that recurses and that a Wolfram Language function computes, its values at 0, ..., 9, and the
   polynomial of degree at most 4 through them, d c[n] == P[n] with natural coefficients on each side, as
   2 triangle[n] == n (n + 1), or, where no polynomial fits, 1 <= c[n] where every value is at least 1, as for a factorial.
   Each is proved by prove, which gives a proof or a Failure, and its term by inline, in the environment the statement is
   in: 4 cubes[n] == (2 triangle[n])^2 by induction with triangle's closed form, n <= factorial[n] with 1 <= factorial[n]. *)
conjecturedTheorems[environment_, conjectures_List, prove_, inline_] := DeleteCases[
	Map[Apply[Function[{name, conjectured}, conjecturedTheorem[environment, name, conjectured, prove, inline]]], conjectures],
	None
]

(* the conjectures about the definitions the statement applies, {name, {statement, case}} for each that has one, found
   before any search: the values of a Wolfram Language function at 0, ..., 9 *)
statementConjectures[environment_, statement_] := Select[
	Map[
		Function[name, {name, conjecture[environment, name]}],
		Select[
			DeleteDuplicates[Cases[statement, constantReference[name_HoldComplete, {}] :> name, {0, Infinity}]],
			Function[name, environmentDefinitionQ[environment, name] && definitionEquations[environment, name] =!= {}]
		]
	],
	Function[pair, Last[pair] =!= None]
]

(* the conjecture about the definition, {statement, case}, or None *)
conjecture[environment_, name_HoldComplete] := With[{values = computedValues[environment, name]},
	If[ values === None,
		None,
		With[{id = freshFreeVariable[]},
			With[
				{
					context = extendContext[<||>, id, HoldComplete["n"], coreNaturals[], "Explicit"],
					value = makeApplication[constantReference[name, {}], {freeVariable[id]}],
					polynomial = Expand[InterpolatingPolynomial[MapIndexed[Function[{number, index}, {First[index] - 1, number}], values], coreAtom[freeVariable[id]]]]
				},
				Which[
					Exponent[polynomial, coreAtom[freeVariable[id]]] <= 4 && ! FreeQ[polynomial, coreAtom[freeVariable[id]]],
						With[{scale = Apply[LCM, Denominator[CoefficientList[polynomial, coreAtom[freeVariable[id]]]]]},
							With[{scaled = Expand[scale polynomial]},
								With[
									{
										positive = Total[Select[MonomialList[scaled], Function[monomial, ! TrueQ[Negative[monomial /. coreAtom[_] -> 1]]]]],
										negative = Total[Select[MonomialList[scaled], Function[monomial, TrueQ[Negative[monomial /. coreAtom[_] -> 1]]]]]
									},
									{
										makeDependentFunctionType[context, {id}, coreEquality[coreNaturals[], coreOfAlgebra[scale coreAtom[value] - negative], coreOfAlgebra[positive]]],
										"ClosedForm"
									}
								]
							]
						],
					Min[values] >= 1,
						{makeDependentFunctionType[context, {id}, coreNaturalLessEqual[naturalLiteral[1], value]], "Positive"},
					True,
						None
				]
			]
		]
	]
]

(* the values of a definition of one natural number at 0, ..., 9, natural numbers that the Wolfram Language function of
   its name computes; None for any other *)
computedValues[environment_, HoldComplete[symbol_Symbol]] /; unaryNaturalQ[environment, HoldComplete[symbol]] && DownValues[symbol] =!= {} := Replace[
	Quiet[TimeConstrained[Table[symbol[k], {k, 0, 9}], 1, None]],
	{values : {__Integer} /; Min[values] >= 0 :> values, _ -> None}
]
computedValues[_, _] := None

unaryNaturalQ[environment_, name_HoldComplete] := MatchQ[
	Quiet[catchKernelFailure[constantStatementRecord[environment, name]["Type"]]],
	dependentFunctionType[_, constantReference[HoldComplete[NonNegativeIntegers], _], constantReference[HoldComplete[NonNegativeIntegers], _], _]
]

conjecturedTheorem[_, _, None, _, _] := None
conjecturedTheorem[environment_, name_HoldComplete, {statement_, case_String}, prove_, inline_] := Replace[prove[statement], {
	proof_TypeTheoryProof :> With[{label = equationName[environment, name, case, 1]},
		<|"Name" -> HoldComplete[label], "Declaration" -> TypeTheoryTheorem[label, proof], "Term" -> inline[completedProofTerm[proof]]|>
	],
	_ -> None
}]

(* whether a theorem of the environment is about the constant, as the library's laws of Binomial are, whose equations
   would only add to the instances that its laws already give *)
theoremMentionedQ[environment_, name_HoldComplete] := AnyTrue[
	Block[{$triggerEnvironment = environment}, environmentLemmas[environment]],
	Function[lemma, ! FreeQ[{lemma["Conclusion"], lemma["Premises"]}, constantReference[name, _]]]
]

$definitionEquations = <||>

definitionEquations[environment_, name_HoldComplete] := Lookup[$definitionEquations, Key[{environment, name}], With[
	{equations = Quiet[catchKernelFailure[recursionEquations[environment, name]]]},
	With[{kept = If[ ListQ[equations], equations, {}]},
		$definitionEquations = Append[If[Length[$definitionEquations] > 2000, <||>, $definitionEquations], {environment, name} -> kept];
		kept
	]
]]

(* the arguments of the definition as free variables in a context, and for each one of the natural numbers on which
   its value recurses, the shapes of its two equations *)
recursionEquations[environment_, name_HoldComplete] := Module[{context = <||>, type, variables = {}, domains = {}},
	type = constantStatementRecord[environment, name]["Type"];
	While[MatchQ[type, _dependentFunctionType],
		Replace[type, dependentFunctionType[binderName_, domain_, codomain_, _] :> With[{id = freshFreeVariable[]},
			context = extendContext[context, id, binderName, domain, "Explicit"];
			variables = Append[variables, id];
			domains = Append[domains, domain];
			type = instantiateBoundVariable[codomain, freeVariable[id]]
		]]
	];
	Catenate[MapIndexed[
		Function[{domain, position}, If[ MatchQ[domain, constantReference[HoldComplete[NonNegativeIntegers], _]],
			positionEquations[environment, name, context, variables, First[position]],
			{}
		]],
		domains
	]]
]

positionEquations[environment_, name_HoldComplete, context_Association, variables_List, position_Integer] := With[
	{
		constant = constantReference[name, {}],
		arguments = Map[freeVariable, variables],
		successor = makeApplication[coreConstant[HoldComplete["successor"]], {freeVariable[Extract[variables, position]]}]
	},
	With[
		{
			atValue = Function[value, makeApplication[constant, MapIndexed[Function[{argument, index}, If[ First[index] === position, value, argument]], arguments]]],
			stepped = Function[term, FixedPoint[Function[current, If[ unfoldingHeadQ[name, current], reduceHead[environment, context, current], current]], term, 12]]
		},
		With[{stuck = stepped[makeApplication[constant, arguments]]},
			If[ ! MatchQ[First[applicationSpine[stuck]], constantReference[HoldComplete[InductiveRecursor[NonNegativeIntegers]], _]],
				If[ MatchQ[stuck, _projection], tupleEquations[environment, name, context, variables, position, atValue], {} ],
				With[{successorValue = ReplaceAll[stepped[atValue[successor]], stuck -> makeApplication[constant, arguments]]},
					If[ FreeQ[successorValue, constant],
						{},
						DeleteCases[
							{
								equationTheorem[environment, equationName[environment, name, "AtZero", position], context, DeleteCases[variables, Extract[variables, position]], atValue[naturalLiteral[0]], atValue[naturalLiteral[0]], computedValue[environment, context, stepped[atValue[naturalLiteral[0]]]]],
								(* stated at m + 1, as statements write it, where the tactics rewrite as written; the kernel
								   checks it at the successor of m by computation *)
								equationTheorem[environment, equationName[environment, name, "AtSuccessor", position], context, variables, atValue[coreNaturalPlus[freeVariable[Extract[variables, position]], naturalLiteral[1]]], atValue[successor], successorValue]
							},
							None
						]
					]
				]
			]
		]
	]
]

(* Where the definition's value is a part of a recursion on tuples of consecutive values, as TypeTheoryFormalize reads the
   Fibonacci numbers, the first of the pair the recursor gives at m: c[x, m], ..., c[x, m + k - 1] are parts of the
   recursion's value at m, and c[x, m + k] computes from them. Reduced at the heads the definition, functions, the
   recursor and projections give, each value at m + j is a term in the parts at m; for the least k <= 4 at which the
   value at m + k has the values before for its parts and no recursion left, the equation c[x, m + k] == s[c[x, m], ...,
   c[x, m + k - 1]], as fib[m + 2] == fib[m + 1] + fib[m], and the values at 0, ..., k - 1, each proved by computation
   and checked by the kernel *)
tupleEquations[environment_, name_HoldComplete, context_Association, variables_List, position_Integer, atValue_] := With[
	{variable = freeVariable[Extract[variables, position]], others = DeleteCases[variables, Extract[variables, position]]},
	With[{reduced = Table[tupleReduced[environment, context, name, atValue[successors[variable, offset]], 8], {offset, 0, 4}]},
		Replace[SelectFirst[Range[2, 4], Function[count, tupleRecurrenceQ[reduced, count]], None], {
			None -> {},
			count_Integer :> DeleteCases[
				Append[
					Table[
						equationTheorem[
							environment, equationName[environment, name, Extract[{"AtZero", "AtOne", "AtTwo", "AtThree"}, offset + 1], position], context, others,
							atValue[naturalLiteral[offset]], atValue[naturalLiteral[offset]], computedValue[environment, context, atValue[naturalLiteral[offset]]]
						],
						{offset, 0, count - 1}
					],
					(* stated at m + k, checked at the k-th successor of m *)
					Replace[
						equationTheorem[
							environment, equationName[environment, name, "Recurrence", position], context, variables,
							atValue[withOffset[variable, count]], atValue[successors[variable, count]],
							ReplaceAll[Extract[reduced, count + 1], Thread[Take[reduced, count] -> Table[atValue[withOffset[variable, offset]], {offset, 0, count - 1}]]]
						],
						equation_Association :> Append[equation, "Order" -> count]
					]
				],
				None
			]
		}]
	]
]

(* the term reduced at its head while the head is the definition, a function, the recursor of the natural numbers or a
   projection, then in the arguments of the head it stops at, depth levels deep; a projection or a recursion that is
   stuck is a part, kept whole *)
tupleReduced[environment_, context_, name_HoldComplete, term_, depth_Integer] := With[
	{reduced = FixedPoint[Function[current, If[ tupleHeadQ[name, current], reduceHead[environment, context, current], current ]], term, 40]},
	With[{spine = applicationSpine[reduced]},
		If[ depth <= 0 || tupleHeadQ[name, reduced] || Last[spine] === {},
			reduced,
			makeApplication[First[spine], Map[Function[argument, tupleReduced[environment, context, name, argument, depth - 1]], Last[spine]]]
		]
	]
]

tupleHeadQ[name_HoldComplete, term_] := MatchQ[First[applicationSpine[term]],
	constantReference[name, _] | _lambdaAbstraction | constantReference[HoldComplete[InductiveRecursor[NonNegativeIntegers]], _] | _projection
]

(* whether the values at m, ..., m + count - 1 are distinct parts of the recursion at m and the value at m + count is a
   term in them with no recursion left *)
tupleRecurrenceQ[reduced_List, count_Integer] := With[{parts = Take[reduced, count]},
	DuplicateFreeQ[parts] &&
		AllTrue[parts, Function[part, MatchQ[part, _projection] && ! FreeQ[part, constantReference[HoldComplete[InductiveRecursor[NonNegativeIntegers]], _]]]] &&
		FreeQ[ReplaceAll[Extract[reduced, count + 1], Thread[parts -> Range[count]]], constantReference[HoldComplete[InductiveRecursor[NonNegativeIntegers]], _]]
]

successors[term_, count_Integer] := Nest[Function[inner, makeApplication[coreConstant[HoldComplete["successor"]], {inner}]], term, count]

withOffset[term_, 0] := term
withOffset[term_, offset_Integer] := coreNaturalPlus[term, naturalLiteral[offset]]

(* the natural number a term computes to by its head normal forms, whatever its variables, as Binomial[n, 0] a^0 to 1;
   the term itself where it computes to none *)
computedValue[environment_, context_Association, term_] := Replace[Quiet[catchKernelFailure[headNumber[environment, context, term, 64]]], {
	value_Integer :> naturalLiteral[value],
	_ :> term
}]

headNumber[_, _, _, 0] := None
headNumber[environment_, context_, term_, depth_Integer] := Replace[weakHeadNormalForm[environment, context, term], {
	naturalLiteral[value_Integer] :> value,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], inner_] :> Replace[headNumber[environment, context, inner, depth - 1], value_Integer :> value + 1],
	_ -> None
}]

(* whether a term's head is one the unfolding steps through: the definition, a function, or the recursor of the
   natural numbers *)
unfoldingHeadQ[name_HoldComplete, term_] := MatchQ[First[applicationSpine[term]],
	constantReference[name, _] | _lambdaAbstraction | constantReference[HoldComplete[InductiveRecursor[NonNegativeIntegers]], _]
]

(* the equation stated == right over the variables as a theorem named name, proved by computation at computed, the left
   side as the kernel computes it, and its proof checked again against the statement: c[x, successor[m]] computes where
   c[x, m + 1] does not, the kernel keeping m + 1 as m with an offset, and the two agree as terms. None where either check
   fails. *)
equationTheorem[environment_, name_String, context_Association, variables_List, stated_, computed_, right_] := With[
	{
		statementOf = Function[left, makeDependentFunctionType[context, variables, coreEquality[inferType[environment, context, left], left, right]]]
	},
	Replace[
		firstClosedState[{Function[Quiet[catchKernelFailure[TypeTheoryTactic["Reflexivity"][introduceAll[newProofState[environment, statementOf[computed], {}]]]]]]}],
		{
			state_TypeTheoryProof /; goalsClosedQ[state] :> With[{verified = verifyProofInKernel[environment, statementOf[computed], {}, state]},
				If[ FailureQ[verified],
					None,
					With[{proof = If[ stated === computed, verified, Quiet[catchKernelFailure[restatedProof[environment, statementOf[stated], completedProofTerm[verified]]]]]},
						If[ FailureQ[proof] || ! MatchQ[proof, _TypeTheoryProof],
							None,
							<|"Name" -> HoldComplete[name], "Declaration" -> TypeTheoryTheorem[name, proof], "Term" -> completedProofTerm[proof], "Statement" -> statementOf[stated]|>
						]
					]
				]
			],
			_ -> None
		}
	]
]

(* the proof term as a proof of the statement, checked by the kernel *)
restatedProof[environment_, statement_, term_] := With[{state = First[newProofState[environment, statement, {}]]},
	verifyProofInKernel[environment, statement, {}, proofState @ solveGoal[state, First[state["Goals"]], term, {}]]
]

(* the name of an equation of the definition name at an argument: the definition's name, the case and, for an argument
   past the first, its position, as "sumAtSuccessor" or "powerAtZero2", and primes after it where the environment
   declares that name already *)
equationName[environment_, HoldComplete[name_], case_String, position_Integer] := NestWhile[
	Function[candidate, candidate <> "'"],
	StringJoin[If[ StringQ[Unevaluated[name]], name, SymbolName[Unevaluated[name]]], case, If[ position === 1, "", IntegerString[position]]],
	Function[candidate, constantDeclaredQ[environment, HoldComplete[candidate]]]
]

$localLemmas = {}

(* The hypotheses that are implications or universal statements, as theorems named by their free variables; none where
   $saturationLocalLemmas is False, as in the provers' early saturation, where an assumption's laws, commutativity and
   associativity of an operation, made instances whose rewriting took longer than the assumption's check has *)
$saturationLocalLemmas = True

localLemmas[_, _, _, _] /; ! TrueQ[$saturationLocalLemmas] := {}
localLemmas[environment_, context_, hypothesisIds_List, premises_List] := DeleteCases[
	MapThread[
		Function[{id, premise}, If[ MatchQ[weakHeadNormalForm[environment, context, premise], _dependentFunctionType],
			Quiet[catchKernelFailure[lemmaShape[environment, freeVariable[id], premise, context, True]]],
			None
		]],
		{hypothesisIds, premises}
	],
	None | _Failure
]

lemmasOf[environment_] := If[ ! smallEnvironmentQ[environment],
	{},
	Block[{$triggerEnvironment = environment}, DeleteCases[
		Map[
			Function[name, Replace[Quiet[catchKernelFailure[constantStatementRecord[environment, name]]], {
				record_Association /; record["Kind"] === "Theorem" && record["UniverseParameters"] === {} :> lemmaShape[environment, name, record["Type"]],
				(* an axiom that is a proposition, a hypothesis the environment assumes *)
				record_Association /; record["Kind"] === "Axiom" && record["UniverseParameters"] === {} && TrueQ[Quiet[propositionQ[environment, <||>, record["Type"]]]] :>
					lemmaShape[environment, name, record["Type"]],
				_ -> None
			}]],
			environmentNames[environment]
		],
		None
	]]
]

(* A theorem's shape, remembered by its name and statement across environments: an environment built on another, as
   each candidate of an assumption is, has the other's theorems, and their shapes took longer to compute again than an
   assumption's check has (2026-12-01) *)
$lemmaShapes = <||>

lemmaShape[environment_, name_, type_] := Lookup[$lemmaShapes, Key[{name, type}], With[{shape = lemmaShape[environment, name, type, <||>, False]},
	$lemmaShapes = Append[If[Length[$lemmaShapes] > 50000, <||>, $lemmaShapes], {name, type} -> shape];
	shape
]]

(* the shape of a theorem in a context, as a hypothesis of the goal, Implies[m < p, Mod[s[m], p] == 1] of an induction,
   whose name is the hypothesis's free variable; a hypothesis may have no variables of its own *)
lemmaShape[environment_, name_, type_, context_Association, local_] := Module[{telescope},
	telescope = Replace[lemmaTelescope[environment, context, type, {}, {}, {}], shape_Association :> Join[shape, <|
		"Premises" -> Map[naturalNormalized, shape["Premises"]],
		"Conclusion" -> naturalNormalized[shape["Conclusion"]]
	|>]];
	If[ telescope === None,
		None,
		With[{variables = Cases[telescope["Slots"], {"Data", id_} :> id]},
			With[{patterns = Replace[telescope["Conclusion"], {
				(* an equation whose left side applies a lemma's head and holds every variable is found by its left side
				   alone, the way it rewrites: Pascal's rule by Binomial[n + 1, k + 1], not by Binomial[n, k + 1], which
				   would find an instance a level up at each *)
				application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], _] /;
					triggerHeadQ[First[applicationSpine[left]]] && SubsetQ[DeleteDuplicates[Cases[left, freeVariable[id_] :> id, {0, Infinity}]], variables] :> {left},
				(* and an equation of arithmetic of a theorem beyond the integers' library, its left side holding every
				   variable and a number, as (a + 1)^n == s[n, a] or 0^n == 0: a rewrite of its own, where
				   the library's laws of arithmetic, a + b == b + a among them, would rewrite everything *)
				(* and by its applications of a lemma's head that hold every variable, as Binomial[n + 1, k + 1] of
				   (k + 1) Binomial[n + 1, k + 1] == (n + 1) Binomial[n, k], found at Binomial[n + 1, j + 1] where no
				   product shows it, an equation for the cofactor search ("PolynomialReduce") to combine *)
				application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] /;
					arithmeticRewriteQ[name, left, right, variables] :> Prepend[
						Select[
							DeleteDuplicates[Cases[left, site_application /; triggerHeadQ[First[applicationSpine[site]]], {1, Infinity}]],
							Function[pattern, SubsetQ[DeleteDuplicates[Cases[pattern, freeVariable[id_] :> id, {0, Infinity}]], variables]]
						],
						left
					],
				conclusion_ :> Select[
					DeleteDuplicates[Cases[conclusion, site_application /; triggerHeadQ[First[applicationSpine[site]]], {0, Infinity}]],
					Function[pattern, SubsetQ[DeleteDuplicates[Cases[pattern, freeVariable[id_] :> id, {0, Infinity}]], variables]]
				]
			}]},
				If[ variables === {} && ! TrueQ[local],
					None,
					<|
						"Name" -> name, "Variables" -> variables, "Slots" -> telescope["Slots"], "Premises" -> telescope["Premises"], "Conclusion" -> telescope["Conclusion"], "Patterns" -> patterns,
						(* an instance rewrites where its theorem's left side as written applies a lemma's head or is one of
						   arithmetic that rewrites; "divisionIdentity", whose left side is its variable n, never does, though
						   an instance's left side is Mod[a, s] where n is *)
						(* a permutation of its variables with no premise, as commutativity op[x, y] == op[y, x], never: its
						   instances at op[a, b] and op[b, a] would turn a term back and forth; one with a premise, as
						   Mod[x, m] == Mod[y, m] where m divides x - y, rewrites the one way its premise holds *)
						"Rewrites" -> MatchQ[telescope["Conclusion"], application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] /;
							(triggerHeadQ[First[applicationSpine[left]]] || arithmeticRewriteQ[name, left, right, variables]) &&
								! (telescope["Premises"] === {} && permutativeQ[left, right, variables])],
						(* found at the applications of arithmetic rather than of lemmas' heads *)
						"Arithmetic" -> MatchQ[telescope["Conclusion"], application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] /;
							! triggerHeadQ[First[applicationSpine[left]]] && arithmeticRewriteQ[name, left, right, variables]],
						(* a rule whose right side holds an instance of its left side, as "remainderAddition"'s
						   Mod[Mod[a, s] + Mod[b, s], s] of Mod[a + b, s], rewrites without end where its instances are
						   taken again at what it gives: the rewriting closure leaves it out *)
						"SelfFeeding" -> Replace[telescope["Conclusion"], {
							application[application[application[constantReference[HoldComplete[Equal], _], _], left_application], right_] :>
								! FreeQ[right, site_application /; coreMatch[left, site, variables, <||>] =!= None],
							_ -> False
						}]
					|>
				]
			]
		]
	]
]

(* Whether a left side of arithmetic rewrites: an application of arithmetic holding every variable and a number, of a
   theorem beyond the integers' library, or of one of the library's laws that makes a term smaller, as 0 x == 0 and
   1 x == x; the library's laws that do not, a + b == b + a and the successor's, never do *)
(* An equation of the integers' or the rationals' arithmetic, named by strings, rewrites too where it makes the term
   smaller and permutes nothing, as the rationals' (y + z) - (x + z) == y - x: their operations are no heads that find
   lemmas, so that their laws of a ring do not rewrite everything, and such a law was found nowhere (2026-12-01). *)
arithmeticRewriteQ[name_, left_, right_, variables_List] := ! baseTheoremQ[name] && SubsetQ[DeleteDuplicates[Cases[left, freeVariable[id_] :> id, {0, Infinity}]], variables] && Or[
	MatchQ[First[applicationSpine[left]], constantReference[head_, _] /; MemberQ[$arithmeticHeads, head]] && ! FreeQ[left, _naturalLiteral],
	MatchQ[First[applicationSpine[left]], constantReference[head_, _] /; numericOperationHeadQ[head]] && ! permutativeQ[left, right, variables] && Or[
		LeafCount[right] < LeafCount[left],
		(* or an equation that computes an operation at a natural number it recurses on, as the rationals' x^0 == 1
		   and x^(n + 1) == x^n x *)
		MemberQ[Rest[Last[applicationSpine[left]]], naturalLiteral[0] | application[application[constantReference[HoldComplete[Plus], _], _freeVariable], naturalLiteral[1]]]
	]
]

(* an operation of the integers or the rationals named by a string, as "rationalSubtraction" *)
numericOperationHeadQ[head_HoldComplete] := MemberQ[$numericStringHeads, head] && ! StringContainsQ[First[head], "Less" | "Greater"]
numericOperationHeadQ[_] := False

(* whether the right side is the left side with its variables permuted, as op[y, x] of op[x, y] *)
permutativeQ[left_, right_, variables_List] := Replace[coreMatch[left, right, variables, <||>], {
	binding_Association :> AllTrue[Values[binding], MatchQ[freeVariable[id_] /; MemberQ[variables, id]]],
	_ -> False
}]

(* The prelude's theorems, whose laws of arithmetic every environment has. The prelude is built already wherever a
   saturation runs; the integers' library would be built here otherwise, in seconds, inside the short time limits of
   an assumption's check, which aborted the building each time before it was remembered (2026-12-01). The integers'
   own laws are about "integerAddition" and the rest, no arithmetic of natural numbers. *)
baseTheoremQ[name_HoldComplete] := KeyExistsQ[$baseTheoremNames, name]
baseTheoremQ[_] := False

$baseTheoremNames := $baseTheoremNames = AssociationThread[environmentNames[TypeTheoryEnvironment["Prelude"]], True]

(* a theorem's telescope: its data binders as free variables, its nondependent premises, and its conclusion as written,
   Divisible[x - y, m] and not the remainder it unfolds to; None where a premise is depended on *)
lemmaTelescope[environment_, context_, type_, slots_, premises_, _] := Replace[weakHeadNormalForm[environment, context, type], {
	dependentFunctionType[binderName_, domain_, codomain_, binder_] /; TrueQ[Quiet[propositionQ[environment, context, domain]]] :> If[ looseBoundRange[codomain] == 0,
		lemmaTelescope[environment, context, codomain, Append[slots, {"Premise", Length[premises] + 1}], Append[premises, domain], {}],
		None
	],
	dependentFunctionType[binderName_, domain_, codomain_, binder_] :> With[{id = freshFreeVariable[]},
		lemmaTelescope[environment, extendContext[context, id, binderName, domain, binder], betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]], Append[slots, {"Data", id}], premises, {}]
	],
	_ :> <|"Slots" -> slots, "Premises" -> premises, "Conclusion" -> type|>
}]

(* The instances of the theorems whose conclusion matches the target and applies a head that finds lemmas, as
   Mod[n, s] == r, a variable the match leaves solved from an equation among the premises, or else, where it stands in
   the arithmetic of the natural numbers, each of the candidates, terms of the goal (goalCandidates); the solved first *)
backwardInstances[environment_, target_] := backwardInstances[environment, target, {}]
backwardInstances[environment_, target_, candidates_List] := With[
	{instances = Catenate[Map[
		Function[lemma, backwardInstance[lemma, coreMatch[lemma["Conclusion"], target, lemma["Variables"], <||>], candidates]],
		Select[environmentLemmas[environment], Function[lemma, ! FreeQ[lemma["Conclusion"], site_application /; triggerHeadQ[First[applicationSpine[site]]]] || integerOrderHeadQ[First[applicationSpine[lemma["Conclusion"]]]]]]
	]]},
	Join[Select[instances, Function[instance, ! TrueQ[instance["Enumerated"]]]], Select[instances, Function[instance, TrueQ[instance["Enumerated"]]]]]
]

backwardInstance[_, None, _] := {}
backwardInstance[lemma_Association, binding_Association, candidates_List] := With[{left = Complement[lemma["Variables"], Keys[binding]]},
	Which[
		left === {}, {instanceOf[lemma, binding]},
		Length[left] == 1, With[
			{value = FirstCase[
				Map[Function[premise, equationSolution[boundTerm[premise, binding], First[left]]], lemma["Premises"]],
				Except[None],
				None,
				{1}
			]},
			Which[
				value =!= None, {instanceOf[lemma, Append[binding, First[left] -> value]]},
				naturalArithmeticVariableQ[lemma["Premises"], First[left]], Map[
					Function[candidate, Append[instanceOf[lemma, Append[binding, First[left] -> candidate]], "Enumerated" -> True]],
					candidates
				],
				True, {}
			]
		],
		True, {}
	]
]

(* whether the variable stands in the premises as an operand of the natural numbers' arithmetic or order, as the a of
   Mod[a b, p] == 0 and 1 <= a, and in no equation as a variable of its polynomial, as the quotient q of n == s q + r,
   which the equation determines where anything does *)
naturalArithmeticVariableQ[premises_List, id_Integer] := ! FreeQ[
	premises,
	application[application[constantReference[HoldComplete[Plus | Times | LessEqual | Less], _], left_], right_] /; MemberQ[{left, right}, freeVariable[id]]
] && NoneTrue[premises, Function[premise, MatchQ[premise,
	application[application[application[constantReference[HoldComplete[Equal], _], _], left_], right_] /;
		! FreeQ[Variables[Expand[algebraOf[left] - algebraOf[right]]], coreAtom[freeVariable[id]]]
]]]

(* The terms of a goal an unknown of a backward instance may stand for: the sums of a variable and a number in the
   target, then the target's variables of the natural numbers, six at most. The cancellation of a unit by a prime,
   Mod[a b, p] == 0 for Mod[b, p] == 0, takes the k + 1 of Mod[Binomial[q + 1, k + 1], q + 1] for a, which its premises
   1 <= a and a < p admit and the absorption of k + 1 proves the rest of. *)
goalCandidates[environment_, context_Association, target_] := goalCandidates[environment, context, target, {}]
goalCandidates[environment_, context_Association, target_, premises_List] := Take[
	DeleteDuplicates[Join[
		Cases[target, sum : application[application[constantReference[HoldComplete[Plus], _], _freeVariable], _naturalLiteral] :> sum, {0, Infinity}],
		Select[
			DeleteDuplicates[Cases[target, _freeVariable, {0, Infinity}]],
			Function[variable, KeyExistsQ[context, First[variable]] && TrueQ[Quiet[naturalNumberTypeQ[environment, context, context[First[variable]]["Type"]]]]]
		],
		(* and the natural numbers a lemma's head gives in the target and the hypotheses, as Mod[a, p] of
		   Not[Mod[a, p] == 0], the unit whose product with b the prime divides *)
		Select[
			triggerSites[Join[{target}, premises]],
			Function[site, TrueQ[Quiet[naturalNumberTypeQ[environment, context, catchKernelFailure[inferType[environment, context, site]]]]]]
		]
	]],
	UpTo[8]
]

(* The value of the unknown, a free variable, that an equation of natural numbers linear in it determines, as a term
   with no subtraction: of n == s q + r, q = (n - r) / s, where n - r is divided by s once each variable x of a
   remainder or a quotient by d is written d Quotient[x, d] + Mod[x, d] and each remainder Mod[X, d] of a compound X is
   written X - d Quotient[X, d], as the division identity has it: n + s == s q + Mod[n, s] gives Quotient[n, s] + 1. None
   where no such value comes out. *)
equationSolution[
	application[application[application[constantReference[HoldComplete[Equal], _], constantReference[HoldComplete[NonNegativeIntegers], _]], left_], right_],
	unknown_Integer
] /; ! FreeQ[{left, right}, freeVariable[unknown]] := With[
	{difference = Expand[algebraOf[left] - algebraOf[right]], variable = coreAtom[freeVariable[unknown]]},
	If[ PolynomialQ[difference, variable] && Exponent[difference, variable] == 1,
		With[{divisor = -Coefficient[difference, variable]},
			With[{quotient = Together[remaindersExpanded[Expand[difference + divisor variable]] / divisor]},
				If[ FreeQ[quotient, variable] && naturalPolynomialQ[quotient], coreOfAlgebra[quotient], None]
			]
		],
		None
	]
]

equationSolution[_, _] := None
