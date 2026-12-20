(* ::Package:: *)

(*
Elaboration: from a surface syntax tree to a core term, filling in what the surface leaves out.

A surface term omits implicit arguments (Equal[a, b] stands for Equal[A, a, b]) and universe levels.
Elaboration inserts a metavariable for each, solves them by first-order unification of types, and
fails if any remain. It is not trusted: every term it produces is checked again by the kernel, with no
metavariables in sight, before it is used. A mistake here can make elaboration fail, never let an
ill-typed term through.

State, bound with Block for one elaboration (see withElaborationState):

	$metavariableTypes, $metavariableAssignments    metavariable types and solutions (TypeChecking.wl)
	$metavariableContexts                           the free variables in scope where each metavariable was made
	$levelAssignments                               universe level metavariable solutions
	$elaborationEnvironment                         the environment
	$elaborationContext                             the local context
	$elaborationScope                               <|HoldComplete[symbol] -> {term, type}, ...|>: what each name stands for
	$universeParameterNames                         {HoldComplete[u], ...}: the universe parameters a term may mention

A binder's variable stands for a fresh free variable; With[{x = v}, b] makes x stand for v itself. A
symbol whose value is a TypeTheoryTerm stands for that term, and one whose value is a finished
TypeTheoryProof stands for its proof, so terms and proofs can be built up in a notebook. A symbol whose
value is a declared constant stands for that constant, as Naturals = NonNegativeIntegers does, and so
does InductiveRecursor[Naturals] for the recursor.

While a tactic elaborates a term for a goal, $goalMetavariableTypes gives the types of the proof's open
goals, which may occur in the goal's type, and $goalMetavariableContexts their hypotheses.

A metavariable has the local context it was made in: its solution may name only the
variables of that context. A metavariable left unsolved in a function when its binders close is lifted
out of them, so it never names a variable after the variable's binder is gone.

The argument of an instance-implicit binder is a metavariable that waits in $pendingInstances for an
instance: a variable of the local context bound by an instance-implicit binder,
or else a definition declared with "Instance" -> True whose type, under its binders, unifies
with the binder's type, its own instance-implicit arguments found the same way. It is found as soon as the
type's arguments are known, and at the end at the latest; the kernel checks the term found as any
other. A term whose type does not unify with the one its place expects is coerced: x becomes f[x] for a
definition f declared with "Coercion" -> True from the term's type to the one expected, or a chain of at
most three.

True, False, Not, And and Or are overloaded: they stand for the propositions or, in an environment that
declares them, for the Booleans' constants "true", "false", "not", "and" and "or", named by strings. The
type decides: where a type or Prop is expected they are the propositions, where Booleans is expected
the Booleans; elsewhere each meaning is tried, and the one that fits is taken. A name both meanings fit
waits, in $pendingOverloads, until its type is known. A name still undecided when the binders around
it close, or when the term is finished, is ambiguous, and Typed must say which it is.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[$arithmeticFamilies]
PackageScoped[$arithmeticOperations]
PackageScoped[$queryTermNext]
PackageScoped[elaborationTrace]
PackageScoped[withElaborationState]
PackageScoped[elaborateSyntax]
PackageScoped[elaborateClosedTerm]
PackageScoped[elaborateClosedType]
PackageScoped[elaborateInContext]
PackageScoped[finishElaboration]
PackageScoped[unify]
PackageScoped[unifyOrFail]
PackageScoped[instantiateMetavariables]
PackageScoped[newMetavariable]
PackageScoped[unsolvedMetavariables]
PackageScoped[freshMetavariableId]
PackageScoped[attemptOrRestore]
PackageScoped[$goalMetavariableTypes]
PackageScoped[$goalMetavariableContexts]
PackageScoped[$metavariableContexts]
PackageScoped[$levelAssignments]
PackageScoped[$elaborationEnvironment]
PackageScoped[$elaborationContext]
PackageScoped[$elaborationScope]
PackageScoped[$universeParameterNames]
PackageScoped[$levelGeneralization]
PackageScoped[$generalizedLevels]
PackageScoped[$propositionExpected]
PackageScoped[overloadedNameQ]
PackageScoped[nameMeaning]
PackageScoped[$checkQueryAssignments]
PackageScoped[$queryAssignmentChanges]
PackageScoped[aliasResolvedName]
PackageScoped[settleOverloads]
PackageScoped[explicitTerm]
PackageScoped[findInstance]
PackageScoped[unfoldedApplication]


(* ::Section:: *)
(*Usage Messages*)

$arithmeticFamilies::usage = "$arithmeticFamilies gives the held meanings of each overloaded number theory operation in elaboration order."
$arithmeticOperations::usage = "$arithmeticOperations gives the public head of each additional arithmetic meaning, both held."


elaborationTrace::usage = "elaborationTrace[environment, syntax] gives <|piece -> {term, type}, ...|>: what each piece of syntax, as written, \
elaborated to where syntax is elaborated as the whole term of a query, a piece elaborated to several different terms left out, and <||> where \
syntax does not elaborate."
withElaborationState::usage = "withElaborationState[{environment, context, scope, universeParameters}, body] evaluates body with fresh elaboration state."
elaborateSyntax::usage = "elaborateSyntax[syntax, expected] gives {term, type} for a syntax tree, with expected the expected type or None; metavariables may remain."
$queryTermNext::usage = "$queryTermNext is True while the next syntax elaborated is the whole term of a query, which may be an expression of a name that names nothing, as f[1, 2], where nothing is expected."
elaborateClosedTerm::usage = "elaborateClosedTerm[environment, HoldComplete[term], expected, universeParameters] gives {coreTerm, coreType} for a \
closed surface term, checked by the kernel; expected is a core type or None."
elaborateClosedType::usage = "elaborateClosedType[environment, HoldComplete[type], universeParameters] gives the core term of a closed surface type, checked to be a type."
elaborateInContext::usage = "elaborateInContext[environment, context, scope, HoldComplete[term], expected] gives {coreTerm, coreType} for a surface term in a local context, checked by the kernel."
finishElaboration::usage = "finishElaboration[environment, context, {term, type}, expected] solves the remaining metavariables away, fails if any remain, and checks the term with the kernel."
unify::usage = "unify[a, b] gives True if it can solve metavariables so that a and b are definitionally equal, recording the solutions."
unifyOrFail::usage = "unifyOrFail[actual, expected, syntax] unifies actual with expected, or throws a type mismatch failure for syntax."
instantiateMetavariables::usage = "instantiateMetavariables[term] replaces every solved metavariable in term by its solution."
newMetavariable::usage = "newMetavariable[type] gives a fresh metavariable of the given type, made in the local context. \
newMetavariable[type, {id, ...}] gives one made in the context of the free variables ids."
unsolvedMetavariables::usage = "unsolvedMetavariables[term] gives the metavariables and universe level metavariables left in term."
freshMetavariableId::usage = "freshMetavariableId[] gives an identifier no metavariable has used."
rationalLiteralQ::usage = "rationalLiteralQ[syntax] tests whether syntax is an integer literal or a literal fraction with positive denominator."
attemptOrRestore::usage = "attemptOrRestore[attempt] evaluates attempt and gives True if it gives True; otherwise it undoes the solutions attempt recorded and gives False."
$goalMetavariableTypes::usage = "$goalMetavariableTypes is the Association from the open goals of a proof to their types while a tactic elaborates a term."
$goalMetavariableContexts::usage = "$goalMetavariableContexts is the Association from the open goals of a proof to the ids of their hypotheses while a tactic elaborates a term."
$metavariableContexts::usage = "$metavariableContexts is the Association from metavariable identifiers to the ids of the free variables in scope where each was made, while elaborating."
$levelAssignments::usage = "$levelAssignments is the Association of solved universe level metavariables while elaborating."
$elaborationEnvironment::usage = "$elaborationEnvironment is the environment while elaborating."
$elaborationContext::usage = "$elaborationContext is the local context while elaborating."
$elaborationScope::usage = "$elaborationScope gives the term and type each variable name stands for while elaborating."
$universeParameterNames::usage = "$universeParameterNames is the list of universe parameters a term may mention while elaborating."
$levelGeneralization::usage = "$levelGeneralization is what a universe level left unsolved by elaboration becomes: None, a failure; \"Parameters\", a new universe parameter, collected in $generalizedLevels; \"Type\", the level of Type."
$propositionExpected::usage = "$propositionExpected is True while the statement of a theorem or a proof elaborates, which makes it a proposition where the rules have Prop and nothing else decides its sort."
$generalizedLevels::usage = "$generalizedLevels is the list of universe parameters {HoldComplete[name], ...} elaboration made of unsolved levels."
$checkQueryAssignments::usage = "$checkQueryAssignments is True where each elaboration checks that the kernel's caches it kept remember no term with a metavariable, as a test of them; False by default."
$queryAssignmentChanges::usage = "$queryAssignmentChanges counts the elaborations whose kernel caches remembered a term with a metavariable while $checkQueryAssignments was True."
nameMeaning::usage = "nameMeaning[environment, HoldComplete[name]] gives the constant a name on its own stands for: the name itself, the one meaning of an overloaded name that has one, the first meaning of a name elaboration defaults to it, as Length, or Missing[\"Ambiguous\"] for a name whose meanings nothing decides between, as True."
overloadedNameQ::usage = "overloadedNameQ[environment, HoldComplete[name]] gives True if name stands for more than one constant of environment, as True does for the proposition and the Boolean."
settleOverloads::usage = "settleOverloads[term] decides the overloaded names still waiting for their type, and gives term with the solutions found."
explicitTerm::usage = "explicitTerm[environment, HoldComplete[term], {HoldComplete[u], ...}] gives the core term of a term that gives every argument and every \
universe level, or that is a core term already, unchecked, or None if the term is not that explicit."
findInstance::usage = "findInstance[environment, context, type] gives the instance of the class type that elaboration finds in context and environment, \
or None. findInstance[environment, context, type, universeParameters] searches with the given universe parameters in scope."
unfoldedApplication::usage = "unfoldedApplication[environment, context, HoldComplete[name], term] gives term, an application of the definition name, \
unfolded once where it computes, with the recursive calls of a definition by recursion folded back into it, or None."
aliasResolvedName::usage = "aliasResolvedName[environment, HoldComplete[name]] gives the held name of the constant name stands for: a symbol whose value is a declared constant of environment stands for that constant, as Naturals does for NonNegativeIntegers, also inside InductiveRecursor."


(* ::Section:: *)
(*Function Definitions*)


$metavariableCounter = 0
$levelMetavariableCounter = 0
$levelAssignments = <||>
$elaborationEnvironment = None
$elaborationContext = <||>
$elaborationScope = <||>
(* the environment of a term held in a symbol while its syntax elaborates in another, whose constants keep their meaning *)
$sourceEnvironment = None
$universeParameterNames = {}
$levelGeneralization = None
$propositionExpected = False
$generalizedLevels = {}
$goalMetavariableTypes = <||>
$goalMetavariableContexts = <||>
$metavariableContexts = <||>
$pendingOverloads = {}
$pendingInstances = {}
$instanceIndex = <||>
$coercions = True

(* the metavariables standing for the types of variables written without one, by metavariable id, with the binder written *)
$binderTypes = <||>

(* the metavariables standing for holes, by metavariable id, with their annotations; a hole lifted out of a binder
   passes its annotation to the metavariable it is lifted to *)
$holeAnnotations = <||>


(* elaboration compares terms not checked yet, with metavariables, so the kernel's type queries check here even
   where a declaration elaborates inside a check of checked terms *)
SetAttributes[withElaborationState, HoldRest]
withElaborationState[{environment_, context_, scope_, universeParameters_}, body_] := Block[
	{
		$termsChecked = False,
		$metavariableTypes = $goalMetavariableTypes,
		$metavariableContexts = $goalMetavariableContexts,
		$metavariableAssignments = <||>,
		$levelAssignments = <||>,
		$pendingOverloads = {},
		$pendingInstances = {},
		$binderTypes = <||>,
		$holeAnnotations = <||>,
		$elaborationEnvironment = environment,
		$elaborationContext = context,
		$elaborationScope = scope,
		$universeParameterNames = universeParameters,
		$cacheClosedTermsOnly = True
	},
	(* the kernel's caches for the whole elaboration, of the terms with no metavariable only, which no assignment changes;
	   the caches of loose bound ranges and universe instantiations stay off, as before; with
	   TYPETHEORY_ELABORATION_CACHES set to "Off", none is on, to compare the two *)
	If[ $elaborationCachesOff,
		body,
		withFreshKernelCaches[Block[{$looseBoundRangeCache = None, $universeInstantiationCache = None}, If[ TrueQ[$checkQueryAssignments],
			With[{result = body},
				If[! kernelCachesClosedQ[], $queryAssignmentChanges++; kernelFailure["OpenTermCached", "The kernel's caches of an elaboration remember a term with a metavariable.", {}]];
				result
			],
			body
		]]]
	]
]

$elaborationCachesOff = Environment["TYPETHEORY_ELABORATION_CACHES"] === "Off"


elaborateClosedTerm[environment_, held_HoldComplete, expected_, universeParameters_List] := elaborateInContext[environment, <||>, <||>, held, expected, universeParameters]

(* a type is expected, which makes True, And and the other overloaded names propositions *)
elaborateClosedType[environment_, held_HoldComplete, universeParameters_List] := With[
	{
		result = withWaitingArguments[withElaborationState[
			{environment, <||>, <||>, universeParameters},
			finishElaboration[environment, <||>, propositionPreferred[environment, elaborateSyntax[toSyntax @@ held, universeSort[newLevelMetavariable[]]]], None]
		]]
	},
	sortLevel[environment, <||>, First[result]];
	First[result]
]

(* a statement is a proposition where its sort can be Prop: the sort of
   p in ForAll[{p}, Implies[p, p]] is then Prop, not a universe parameter *)
propositionPreferred[environment_, result : {_, type_}] := (
	If[TrueQ[$propositionExpected] && rulesSetting[environment, "Prop"], attemptOrRestore[unify[type, universeSort[0]]]];
	result
)

elaborateInContext[environment_, context_, scope_, held_HoldComplete, expected_] := elaborateInContext[environment, context, scope, held, expected, {}]
elaborateInContext[environment_, context_, scope_, held_HoldComplete, expected_, universeParameters_List] := withWaitingArguments[withElaborationState[
	{environment, context, scope, universeParameters},
	With[{syntax = toSyntax @@ held},
		(* a term checked against a type is coerced to it where its own type is another, as an argument is *)
		With[{result = If[expected === None, elaborateSyntax[loneTermSyntax[syntax], None], {checkAgainst[syntax, expected], expected}]},
			finishElaboration[environment, context, result, expected]
		]
	]
]]

(* The arguments of an application are elaborated in order, and the first argument checked against an implicit type that
   nothing has decided yet decides it: a natural literal ℕ, so that If[n == 0, 1, 2 n] and 1 == n of an integer n are
   refused at n, and a natural number ℕ, so that If[n >= 3, n - 3, -1] of a natural n is refused at -1. Where an
   elaboration fails after a literal decided a type so, or at an argument whose type an earlier argument decided
   ($typesDecided), it is done once more with such arguments waiting for the arguments after them ($argumentsWait), which
   decide the type, ℤ there, and the arguments that waited are coerced to it; a literal that nothing after decides is a
   natural number still. A term that elaborates in order keeps that elaboration, and where both fail, the failure is the
   first one's. In the elaboration once more nothing is tried again, so a failure takes at most two. *)
$argumentsWait = False
$argumentDecided = None
$typesDecided = {}

SetAttributes[withWaitingArguments, HoldFirst]
withWaitingArguments[elaboration_] := If[ TrueQ[$argumentsWait],
	elaboration,
	Block[{$argumentDecided = False, $typesDecided = {}},
		Catch[elaboration, $kernelFailureTag, Function[{failure, tag}, If[ TrueQ[$argumentDecided],
			Replace[
				Catch[Block[{$argumentsWait = True}, elaboration], $kernelFailureTag, Function[{again, againTag}, waitingFailed]],
				waitingFailed :> throwFailure[failure]
			],
			throwFailure[failure]
		]]]
	]
]

(* a string on its own, where no type is expected, is the name of a constant, as in TypeTheoryType["successor"]: one that
   names none is refused rather than taken for a string, as a misspelled name would be; among other terms, or where a
   string is expected, a string is one, and FromStringLiteral[s] is s where nothing decides *)
loneTermSyntax[syntax : syntaxString[text_String]] /; stringExpectedQ[None] && unnamedStringQ[text] && ! foreignConstantQ[HoldComplete[text]] :=
	elaborationFailure["`1` names no constant here. A string on its own is the name of a constant: write Typed[s, Strings] or FromStringLiteral[s] for the string s.", syntax]
loneTermSyntax[syntax_] := syntax

finishElaboration[environment_, context_, {term_, type_}, expected_] := With[{finalTerm = generalizedLevels[closeHoles[settleOverloads[term]]]},
	(* a variable written without a type whose body did not decide one, its type a metavariable still or solved by
	   one, is asked for by name *)
	If[ Complement[unsolvedMetavariables[finalTerm], metavariable /@ Keys[$holeAnnotations]] =!= {},
		Replace[
			Select[Keys[$binderTypes], Function[id, ! FreeQ[instantiateMetavariables[metavariable[id]], _metavariable]]],
			{id_, ___} :> elaborationFailure["The type of the variable `1` is needed: write Typed[x, type].", $binderTypes[id]]
		]
	];
	If[ Complement[unsolvedMetavariables[finalTerm], metavariable /@ Keys[$holeAnnotations]] =!= {},
		kernelFailure["UnsolvedImplicitArgument", "Could not infer every implicit argument and universe level of `1`.", {displayCoreTerm[environment, context, finalTerm]}]
	];
	(* the kernel checks the elaborated term on its own, with no metavariables but the open goals of a proof and its
	   holes, and with type queries that check, as the term is not checked yet *)
	Block[{$metavariableTypes = Join[$goalMetavariableTypes, closedHoleTypes[finalTerm]], $metavariableAssignments = <||>, $termsChecked = False, $cacheClosedTermsOnly = False},
		loggedResult[withFreshKernelCaches[
			If[ expected === None,
				{finalTerm, inferType[environment, context, finalTerm]},
				checkHasType[environment, context, finalTerm, expected];
				{finalTerm, expected}
			]
		]]
	]
]

(* with TYPETHEORY_ELABORATION_LOG a file, each checked result is appended to it, its identifiers of free variables,
   metavariables and levels numbered by first appearance, so that two runs compare byte for byte *)
loggedResult[result_] := (
	If[ StringQ[$elaborationLog],
		PutAppend[canonicalIdentifiers[result], $elaborationLog]
	];
	result
)
$elaborationLog = Replace[Environment["TYPETHEORY_ELABORATION_LOG"], $Failed -> None]
canonicalIdentifiers[expression_] := With[{identified = DeleteDuplicates[Cases[expression, (freeVariable | metavariable | levelMetavariable)[_Integer], Infinity, Heads -> True]]},
	expression /. Thread[identified -> MapIndexed[Function[{identifier, index}, Head[identifier][First[index]]], identified]]
]


(* ::Subsection:: *)
(*Syntax*)


(* the whole term of a query, where nothing is expected, may be an expression as the Wolfram Language writes one, as in
   TypeTheoryType[f[1, 2]]; inside a term, as in the value of a declaration, a name that names nothing is no term, as it
   is most often a name misspelled or the one being declared, which a definition may not use *)
elaborateSyntax[syntax_, expected_] := Block[{$wholeQueryTerm = TrueQ[$queryTermNext], $queryTermNext = False}, traced[syntax, elaborateSyntaxCases[syntax, expected]]]

(* What a display shows on mouseover: with a trace, each piece of syntax is recorded with what it elaborated to, the
   constant at the head of an application and the type of a literal, which the syntax alone does not tell, as Times
   in n x^(n - 1) is a product of natural numbers or, of an expression n, an expression. A piece is recorded as it is
   written, before an elaboration rewrites it, as a - 1 to Subtract[a, 1]. Nothing else changes. *)
$elaborationTrace = None

traced[syntax_, result_] := (
	If[AssociationQ[$elaborationTrace], $elaborationTrace[syntax] = Append[Lookup[$elaborationTrace, Key[syntax], {}], result]];
	result
)

(* the overloads settled and the metavariables solved, as the elaborated term has them; no kernel check, as the term
   only shows *)
elaborationTrace[environment_, syntax_] := Block[{$elaborationTrace = <||>, $queryTermNext = True},
	Replace[
		Quiet[catchKernelFailure[withElaborationState[{environment, <||>, <||>, {}}, (
			settleOverloads[First[elaborateSyntax[loneTermSyntax[syntax], None]]];
			settledTrace[$elaborationTrace]
		)]]],
		Except[_Association] -> <||>
	]
]

settledTrace[trace_Association] := DeleteCases[
	Map[Function[results, Replace[DeleteDuplicates[settledResult /@ results], {{one_} :> one, _ -> None}]], trace],
	None
]
settledResult[{term_, type_}] := {instantiateMetavariables[term], instantiateMetavariables[type]}

elaborateSyntaxCases[syntax_, expected_] := Replace[syntax, {
	syntaxElaborated[elaborated_List, _] :> elaborated,
	syntaxApplication[syntaxSymbol[HoldComplete[Function]], {binders_, body_}] :> elaborateFunction[listElements[binders], body, expected],
	(* body &, a pure function of its slots, #1, #2, ...: as many arguments as the type expected takes, and at least as many
	   as the highest slot it uses, each named by its slot *)
	syntaxApplication[syntaxSymbol[HoldComplete[Function]], {body_}] :> elaborateFunction[slotBinders[body, expected], slotted[body], expected],
	(* cubical type theory: 0 and 1 where an element of the interval is expected, Min, Max and 1 - r for its
	   operations, a type or a path of types where a line is expected, and the sides of a composition *)
	syntaxInteger[n : 0 | 1] /; intervalExpectedQ[expected] :> {intervalEndpoint[n], intervalConstantTerm["Interval"]},
	syntaxApplication[syntaxSymbol[HoldComplete[head : Min | Max]], {first_, second_}] /; cubicalElaborationQ[] :>
		elaborateSyntax[syntaxApplication[syntaxSymbol[Replace[head, {Min -> HoldComplete[IntervalMeet], Max -> HoldComplete[IntervalJoin]}]], {first, second}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Subtract]], {syntaxInteger[1], reversed_}] /; cubicalElaborationQ[] && intervalSyntaxQ[reversed] :>
		elaborateSyntax[syntaxApplication[syntaxSymbol[HoldComplete[IntervalReverse]], {reversed}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Path]], {line_, left_, right_}] /; cubicalElaborationQ[] :> elaboratePath[line, left, right],
	syntaxApplication[syntaxSymbol[HoldComplete[CubicalTransport]], {line_, face_, value_}] /; cubicalElaborationQ[] :> elaborateTransport[line, face, value],
	syntaxApplication[syntaxSymbol[HoldComplete[CubicalComposition]], {type_, tube_, cap_}] /; cubicalElaborationQ[] :> elaborateComposition[type, tube, cap],
	syntaxApplication[syntaxSymbol[HoldComplete[GlueType]], {base_, system_}] /; cubicalElaborationQ[] :> elaborateGlueType[base, system],
	syntaxApplication[syntaxSymbol[HoldComplete[GlueIntroduction]], {terms_, value_}] /; cubicalElaborationQ[] :> elaborateGlueIntroduction[None, terms, value, expected],
	syntaxApplication[syntaxSymbol[HoldComplete[GlueIntroduction]], {base_, system_, terms_, value_}] /; cubicalElaborationQ[] :>
		elaborateGlueIntroduction[elaborateGlueType[base, system], terms, value, expected],
	syntaxApplication[syntaxSymbol[HoldComplete[GlueElimination]], {glued_}] /; cubicalElaborationQ[] :> elaborateGlueElimination[None, glued],
	syntaxApplication[syntaxSymbol[HoldComplete[GlueElimination]], {base_, system_, glued_}] /; cubicalElaborationQ[] :> elaborateGlueElimination[elaborateGlueType[base, system], glued],
	(* a primitive read back exactly, with Construct and its universe level, is elaborated as written plainly *)
	syntaxApplication[syntaxSymbol[HoldComplete[Construct]], {head_, arguments___}] /; cubicalElaborationQ[] && cubicalHeadSyntaxQ[head] :>
		elaborateSyntax[syntaxApplication[cubicalHeadSymbol[head], {arguments}], expected],
	syntaxApplication[head_, arguments_List] /; cubicalElaborationQ[] && MatchQ[head, syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], _]] && cubicalHeadSyntaxQ[head] :>
		elaborateSyntax[syntaxApplication[cubicalHeadSymbol[head], arguments], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[ForAll | RightTee]], {binders_, body_}] :> elaborateForAll[listElements[binders], body],
	syntaxApplication[syntaxSymbol[HoldComplete[Exists]], {binders_, body_}] :> elaborateSyntax[nestedExistential[listElements[binders], body], expected],
	(* ForAll[x, condition, body] and Exists[x, condition, body] read as in the Wolfram Language: every x with the
	   condition has the body, and some x has both; Element[x, A] in the condition is the type of x *)
	syntaxApplication[syntaxSymbol[HoldComplete[ForAll]], {binders_, condition_, body_}] :> Replace[typedByCondition[listElements[binders], condition], {
		{typed_, None} :> elaborateForAll[typed, body],
		{typed_, rest_} :> elaborateForAll[typed, syntaxHead[Implies, {rest, body}]]
	}],
	syntaxApplication[syntaxSymbol[HoldComplete[Exists]], {binders_, condition_, body_}] :> Replace[typedByCondition[listElements[binders], condition], {
		{typed_, None} :> elaborateSyntax[nestedExistential[typed, body], expected],
		{typed_, rest_} :> elaborateSyntax[nestedExistential[typed, syntaxHead[And, {rest, body}]], expected]
	}],
	syntaxApplication[syntaxSymbol[HoldComplete[Implies]], {domain_, codomain_}] :> elaborateArrow[{domain}, codomain],
	syntaxApplication[syntaxSymbol[HoldComplete[TypeSpecifier]], {syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {domains_, codomain_}]}] :>
		elaborateArrow[listElements[domains], codomain],
	(* rules, lhs -> rhs, lhs :> rhs or a list of them, where a function from an expression to its matches is expected, as
	   Replace takes them, are that function: the patterns translated to matches, every rule's results in order *)
	syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {_, _}] /; matchFunctionExpectedQ[expected] :> elaborateSyntax[rulesSyntax[{syntax}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[List]], rules : {syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {_, _}] ..}] /; matchFunctionExpectedQ[expected] :>
		elaborateSyntax[rulesSyntax[rules], expected],
	(* where an expression is expected, a -> b and a :> b are the expressions Rule[a, b] and RuleDelayed[a, b], as in an
	   association <|"Value" -> 3|>, not a function type *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[Rule | RuleDelayed]], arguments : {_, _}] /; expressionExpectedQ[expected] :>
		constructed[quotationSyntax[head], arguments, expected],
	(* and an association, a failure and a missing value are the expressions they write, as in the details of a failure *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[Association | Failure | Missing]], arguments_List] /; expressionExpectedQ[expected] :>
		constructed[quotationSyntax[head], arguments, expected],
	(* a fraction of integers is the rational number the Wolfram Language evaluates it to, an atom *)
	syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[numerator_Integer], syntaxApplication[syntaxSymbol[HoldComplete[Power]], {syntaxInteger[denominator_Integer], syntaxInteger[-1]}]}] /;
		denominator != 0 && expressionExpectedQ[expected] :> With[{rational = numerator / denominator},
			elaborateSyntax[quotationSyntax[If[IntegerQ[rational], syntaxInteger[rational], syntaxOther[HoldComplete[rational]]]], expected]
		],
	(* a function applied to an expression where it takes a number, as Plus[a, 2], is that expression, as the Wolfram
	   Language leaves it, and so is an application whose value is a proposition where an expression is expected, as
	   1 > 0; its arguments, expressions, compute, and 1 + 2 still is 3. Where no type is expected, a proposition or a
	   type is no expression: a == b is an equation *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[_Symbol]], arguments_List] /; expressionApplicationQ[head, arguments, expected] :>
		constructed[quotationSyntax[head], arguments, expected],
	(* a bare arrow has one domain: {A} -> B is a function of lists of A, and a function of several arguments is curried,
	   A -> B -> C, of a sequence, Sequence[A, B] -> C, or the compiler's TypeSpecifier[{A, B} -> C] *)
	syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], domains_List], _}] /; Length[domains] != 1 :>
		elaborationFailure["`1` has a list of domains: write A -> B -> C for a curried function, Sequence[A, B] -> C for a function of a sequence, or TypeSpecifier[{A, B} -> C].", syntax],
	syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {domain_, codomain_}] :> elaborateArrow[{domain}, codomain],
	syntaxApplication[syntaxSymbol[HoldComplete[TypeUniverse]], {level_}] :> With[{elaborated = elaborateLevel[level]},
		{universeSort[elaborated], universeSort[normalizeLevel[levelSuccessor[elaborated, 1]]]}
	],
	syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {term_, type_}] :> elaborateAscription[term, type],
	(* FromStringLiteral["text"] is the value written by the string "text" even where "text" names a constant, as "true" or
	   "none": the literal it is applied to is the string *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[FromStringLiteral]], {syntaxString[text_String]}] /;
		! KeyExistsQ[$elaborationScope, HoldComplete[FromStringLiteral]] &&
		constantDeclaredQ[$elaborationEnvironment, HoldComplete[FromStringLiteral]] && ! KeyExistsQ[$elaborationScope, HoldComplete[text]] :>
		applyArguments[elaborateHead[head], {stringLiteralSyntax[text]}, head, expected],
	(* TypeHint[e, type], which the compiler reads as e of that type and which evaluates to e, is e ascribed the type where
	   it is a type of the type theory, and e alone where it is only the compiler's, as "MachineInteger" *)
	syntaxApplication[syntaxSymbol[HoldComplete[TypeHint]], {term_, type_}] /; compilerTypeSyntaxQ[type] :> elaborateSyntax[term, expected],
	syntaxApplication[syntaxSymbol[HoldComplete[TypeHint]], {term_, type_}] :> elaborateAscription[term, type],
	syntaxApplication[syntaxSymbol[HoldComplete[With]], {bindings_, body_}] :> elaborateWith[listElements[bindings], body, expected],
	syntaxApplication[syntaxSymbol[HoldComplete[head : Plus | Times]], arguments_List] /; Length[arguments] > 2 :>
		elaborateSyntax[leftFold[head, arguments], expected],
	(* a - b is read as Plus[a, Times[-1, b]], and a - 3 as Plus[a, -3]: both are Subtract *)
	syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {first_, syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[-1], second_}]}] :>
		elaborateSyntax[syntaxHead[Subtract, {first, second}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {first_, syntaxInteger[k_Integer?Negative]}] :>
		elaborateSyntax[syntaxHead[Subtract, {first, syntaxInteger[-k]}], expected],
	(* -x, read as Times[-1, x], negates an integer or a rational, and a negative literal is an integer,
	   where the environment has them *)
	syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[-1], second_}] /; integersDeclaredQ[] || overloadingConstants[$elaborationEnvironment, HoldComplete[Minus]] =!= {} :>
		elaborateSyntax[syntaxHead[Minus, {second}], expected],
	syntaxInteger[k_Integer?Negative] /; integersDeclaredQ[] :>
		elaborateSyntax[syntaxApplication[syntaxString["integerNegation"], {syntaxInteger[-k]}], expected],
	(* x^-1, which x / y is read with, is the inverse of a rational, and x^-k that of x^k, where the
	   environment has the rationals *)
	syntaxApplication[syntaxSymbol[HoldComplete[Power]], {base_, syntaxInteger[-1]}] /; rationalsDeclaredQ[] :>
		elaborateSyntax[syntaxApplication[syntaxString["rationalInverse"], {base}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Power]], {base_, syntaxInteger[k_Integer?Negative]}] /; rationalsDeclaredQ[] :>
		elaborateSyntax[syntaxApplication[syntaxString["rationalInverse"], {syntaxHead[Power, {base, syntaxInteger[-k]}]}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Divide]], {first_, second_}] /; rationalsDeclaredQ[] :>
		elaborateSyntax[syntaxApplication[syntaxString["rationalDivision"], {first, second}], expected],
	(* A... is the type of the sequences of any number of elements of A, as p... is the pattern of any number of p, and
	   Unevaluated[a, b, ...] such a sequence, held, as the Wolfram Language holds the arguments it passes on: a sequence
	   among the elements is spliced in, as are Sequence @@ l and Unevaluated @@ l of a list l; Prepend[s, x] puts x in
	   front of a sequence s *)
	syntaxApplication[syntaxSymbol[HoldComplete[RepeatedNull]], {element_}] /; variadicSequencesDeclaredQ[] :>
		elaborateSyntax[syntaxApplication[syntaxString["sequenceOf"], {element}], expected],
	(* Unevaluated[e], of one expression, where an expression is expected or no type is: e itself, nothing in it elaborated
	   as a term, as the Wolfram Language passes e on unevaluated; Unevaluated[1 + 2] is the expression 1 + 2, not 3 *)
	syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], {quoted_}] /; expressionsDeclaredQ[] && quotationExpectedQ[expected] :>
		elaborateSyntax[quotationSyntax[quoted], expected],
	(* Unevaluated[e] where a term of a type that is no sequence's is expected: e, as the Wolfram Language passes it on *)
	syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], {element_}] /; expected =!= None && ! variadicTypeQ[expected] && ! splicedPieceQ[element] :>
		elaborateSyntax[element, expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], elements_List] /; variadicSequencesDeclaredQ[] :> elaborateSyntax[variadicSequenceSyntax[elements], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Apply]], {syntaxSymbol[HoldComplete[Unevaluated]], list_}] /; variadicSequencesDeclaredQ[] :>
		elaborateSyntax[syntaxApplication[syntaxString["sequenceOfList"], {list}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {sequence_, element_}] /; variadicSequencesDeclaredQ[] && (splicedPieceQ[sequence] || variadicTypeQ[expected]) :>
		elaborateSyntax[syntaxApplication[syntaxString["sequenceOfPrepend"], {element, sequence}], expected],
	(* Prepend[l, x] is Prepend[x][l], as in the Wolfram Language, where Prepend[x] is the operator that puts x in front
	   of a list; f \[Application] a \[Application] b, which parses as Application[f, a, b], is f[a][b], unless the
	   environment declares Application, as the theory of combinators of AxiomaticTheory does *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[Prepend]], {list_, element_}] /; ! KeyExistsQ[$elaborationScope, HoldComplete[Prepend]] :>
		elaborateSyntax[syntaxApplication[syntaxApplication[head, {element}], {list}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Application]], {function_, arguments__}] /; ! constantDeclaredQ[$elaborationEnvironment, HoldComplete[Application]] :>
		elaborateSyntax[Fold[Function[{applied, argument}, syntaxApplication[applied, {argument}]], function, {arguments}], expected],
	syntaxApplication[syntaxSymbol[name_], arguments_List] /; ! KeyExistsQ[$elaborationScope, name] && overloadedNameQ[$elaborationEnvironment, name] :>
		elaborateOverloaded[name, arguments, syntax, expected],
	(* a && b && c is a && (b && c) *)
	syntaxApplication[syntaxSymbol[HoldComplete[head : And | Or]], arguments_List] /; Length[arguments] > 2 :>
		elaborateSyntax[rightFold[head, arguments], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], {constant_, levels__}] :> insertImplicitArguments[constantWithLevels[constant, {levels}]],
	(* Failure[tag, details] is a failure, the constructor of the type Failure; Enclose[body] the computation of body that
	   stops at the first Confirm[e] whose e is a failure, which it gives, of the type A | Failure for body of the type A *)
	syntaxApplication[syntaxSymbol[HoldComplete[Failure]], {tag_, details_}] /; failuresDeclaredQ[] && ! expressionExpectedQ[expected] :>
		elaborateSyntax[syntaxApplication[syntaxString["failure"], {tag, details}], expected],
	(* Missing[reason, details...] is a value that is not there, the constructor of the type Missing; <|k -> v, ...|> the
	   association of each key k with its value v, put in one after another, a later value of a key replacing an earlier;
	   where an expression is expected, each is the expression it writes *)
	syntaxApplication[syntaxSymbol[HoldComplete[Missing]], {reason_, details___}] /; constantDeclaredQ[$elaborationEnvironment, HoldComplete["missing"]] && ! expressionExpectedQ[expected] :>
		elaborateSyntax[syntaxApplication[syntaxString["missing"], {reason, details}], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Association]], rules_List] /; associationsDeclaredQ[] && ! expressionExpectedQ[expected] && AllTrue[rules, ruleSyntaxQ] :>
		elaborateSyntax[associationLiteralSyntax[rules], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Enclose]], {body_}] /; failuresDeclaredQ[] :> elaborateSyntax[enclosedSyntax[body], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Confirm]], {_}] /; failuresDeclaredQ[] :>
		elaborationFailure["`1` is outside an Enclose, which gives the failure it confirms where there is one.", syntax],
	(* A | B, the type of the values of A or of B, as the pattern _A | _B matches them: the sum DisjointUnionType[A, B],
	   A | B | C the sum of A and B | C *)
	syntaxApplication[syntaxSymbol[HoldComplete[Alternatives]], types : {_, __}] :> elaborateSyntax[rightNestedSum[types], expected],
	(* Construct[h, a, ...] is the expression h[a, ...] where h is an expression, and h applied to a, ... otherwise *)
	syntaxApplication[syntaxSymbol[HoldComplete[Construct]], {head_, arguments___}] /; expressionsDeclaredQ[] :> constructed[head, {arguments}, expected],
	syntaxSymbol[HoldComplete[Construct]] /; expressionsDeclaredQ[] :> elaborateSyntax[syntaxString["Construct"], expected],
	syntaxApplication[syntaxSymbol[HoldComplete[Construct]], {head_, arguments___}] :> applyExplicitly[elaborateHead[head], {arguments}, head],
	syntaxApplication[syntaxSymbol[HoldComplete[Part]], {structureTerm_, syntaxInteger[index_Integer?Positive]}] :> elaborateProjection[structureTerm, index],
	syntaxApplication[syntaxSymbol[HoldComplete[Part]], {structureTerm_, syntaxString[name_String]}] :> elaborateProjection[structureTerm, name],
	(* a hole stands for a term of the type expected, closed over the variables in scope when elaboration finishes *)
	syntaxApplication[syntaxSymbol[HoldComplete[TypeTheoryHole]], arguments_List] /; Length[arguments] <= 1 :> elaborateHole[arguments, expected, syntax],
	(* a list written as a term is the list of its elements, Prepend over {}, as such a list shows *)
	(* List and Sequence are each a type and its elements: where a type is expected, {A} is the type of lists of A and
	   Sequence[A, B] the type of the sequences of an A and a B; elsewhere {a, b} is a list and Sequence[a, b] a sequence *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[List]], {element_}] /; listsDeclaredQ[] && typeExpectedQ[expected] :>
		applyArguments[elaborateHead[head], {element}, head, expected],
	syntaxApplication[head : syntaxSymbol[HoldComplete[List]], {element_}] /; listsDeclaredQ[] && openExpectedQ[expected] :>
		With[{elaborated = elaborateSyntax[element, None]},
			If[ sortTypeQ[Last[elaborated]],
				applyArguments[elaborateHead[head], {syntaxElaborated[elaborated, element]}, head, expected],
				elaborateSyntax[listLiteralSyntax[{syntaxElaborated[elaborated, element]}], expected]
			]
		],
	(* where an expression is expected, {a, b} is the expression List[a, b], as in the Wolfram Language *)
	syntaxApplication[head : syntaxSymbol[HoldComplete[List]], elements_List] /; expressionExpectedQ[expected] :>
		constructed[quotationSyntax[head], elements, expected],
	(* At a subtype of lists, try subtype[list, decideSoundness[equalityReflexivity[true]]]
	   for a list of integer literals or fractions. The expected subtype fixes the base
	   while the list elaborates, so {1} can have type {Integers} and {1, 1/2} type
	   {Rationals}. A variable entry or a failed condition takes the ordinary path. *)
	syntaxApplication[syntaxSymbol[HoldComplete[List]], elements_List] /;
		listsDeclaredQ[] && TrueQ[$coercions] && expected =!= None && AllTrue[elements, rationalLiteralQ] &&
		knownTypeQ[expected] && MatchQ[subtypeParts[expected], {application[constantReference[HoldComplete[List], _], _], _}] :>
		Replace[
			tried[elaborateSyntax[syntaxApplication[syntaxString["subtype"], {syntax, $decidedProofSyntax}], expected]],
			_Failure :> elaborateSyntax[listLiteralSyntax[elements], expected]
		],
	syntaxApplication[syntaxSymbol[HoldComplete[List]], elements_List] /; listsDeclaredQ[] :> elaborateSyntax[listLiteralSyntax[elements], expected],
	(* Sequence @@ As, the sequence of the elements of a list As, is the type at the list of types As *)
	syntaxApplication[syntaxSymbol[HoldComplete[Apply]], {head : syntaxSymbol[HoldComplete[Sequence]], index_}] /; sequencesDeclaredQ[] :>
		applyArguments[elaborateHead[head], {index}, head, expected],
	syntaxApplication[head : syntaxSymbol[HoldComplete[Sequence]], types_List] /; sequencesDeclaredQ[] && typeExpectedQ[expected] :>
		applyArguments[elaborateHead[head], {sequencesIndex[types]}, head, expected],
	syntaxApplication[head : syntaxSymbol[HoldComplete[Sequence]], elements : {__}] /; sequencesDeclaredQ[] && openExpectedQ[expected] :>
		With[{elaborated = Function[element, syntaxElaborated[elaborateSyntax[element, None], element]] /@ splicedSequenceElements[elements]},
			If[ AllTrue[elaborated, Function[part, sortTypeQ[Last[First[part]]]]] || MatchQ[elaborated, {part_ /; typeListQ[Last[First[part]]]}],
				applyArguments[elaborateHead[head], {sequencesIndex[elaborated]}, head, expected],
				elaborateSyntax[sequenceLiteralSyntax[elaborated], expected]
			]
		],
	syntaxApplication[syntaxSymbol[HoldComplete[Sequence]], elements_List] /; sequencesDeclaredQ[] :> elaborateSyntax[sequenceLiteralSyntax[elements], expected],
	(* a variable of a list of expressions is the expression List[...] of them, as a list is in the Wolfram Language *)
	syntaxSymbol[held : HoldComplete[_Symbol]] /; expressionExpectedQ[expected] && KeyExistsQ[$elaborationScope, held] && typeListOfExpressionsQ[Last[$elaborationScope[held]]] :>
		elaborateSyntax[quotationSyntax[syntax], expected],
	syntaxSymbol[held_] /; KeyExistsQ[$elaborationScope, held] :> $elaborationScope[held],
	syntaxString[name_] /; KeyExistsQ[$elaborationScope, HoldComplete[name]] :> $elaborationScope[HoldComplete[name]],
	(* a constant of the environment of a term read in this one, which does not declare it, keeps its meaning: it is no
	   string or symbol standing for itself here, and the term does not elaborate *)
	(syntaxString[name_] | syntaxSymbol[HoldComplete[name_]]) /; foreignConstantQ[HoldComplete[name]] :>
		elaborationFailure["`1` is a constant of the environment of the term it is in, which this environment does not declare.", syntax],
	(* a string literal, "abc", is the constant named by its InputForm, of the type Strings, where no constant has its text
	   for a name, as "true" does *)
	syntaxString[text_] /; ! constantDeclaredQ[$elaborationEnvironment, HoldComplete[text]] && constantDeclaredQ[$elaborationEnvironment, HoldComplete @@ {ToString[text, InputForm]}] :>
		elaborateSyntax[syntaxString[ToString[text, InputForm]], expected],
	(* a string, and a symbol that names nothing, where a sum is expected is a value of the first side that takes it,
	   injected: "text" where ℕ | Strings is expected is "right"["text"] *)
	syntaxString[text_] /; unnamedStringQ[text] && ! stringExpectedQ[expected] && ! expressionExpectedQ[expected] && literalSummand[expected, stringOrExpressionQ] =!= None :>
		injectedLiteral[syntax, literalSummand[expected, stringOrExpressionQ], expected],
	syntaxSymbol[held : HoldComplete[_Symbol]] /; unnamedSymbolQ[held] && ! expressionExpectedQ[expected] && literalSummand[expected, expressionExpectedQ] =!= None :>
		injectedLiteral[syntax, literalSummand[expected, expressionExpectedQ], expected],
	(* a string literal where a string is expected is the list of its character codes; where an expression is expected,
	   a string, a symbol that names nothing and a head that names nothing applied to its arguments stand for themselves,
	   as a symbol without a value does in the Wolfram Language, and the arguments, expressions, compute *)
	syntaxString[text_] /; unnamedStringQ[text] && stringExpectedQ[expected] :> elaborateSyntax[stringLiteralSyntax[text], expected],
	syntaxString[text_] /; unnamedStringQ[text] && expressionExpectedQ[expected] :> elaborateSyntax[quotationSyntax[syntax], expected],
	syntaxSymbol[held : HoldComplete[_Symbol]] /; unnamedSymbolQ[held] && expressionExpectedQ[expected] :> elaborateSyntax[quotationSyntax[syntax], expected],
	(* and a symbol of the Wolfram Language that names constants none of which is an expression, as Plus or True, is the
	   symbol, as it evaluates to itself *)
	syntaxSymbol[held : HoldComplete[_Symbol]] /; expressionExpectedQ[expected] && languageSymbolQ[held] :> elaborateSyntax[quotationSyntax[syntax], expected],
	syntaxApplication[syntaxSymbol[held : HoldComplete[_Symbol]], arguments_List] /; unnamedSymbolQ[held] && expressionHeadExpectedQ[held, arguments, expected] :>
		constructed[quotationSyntax[syntaxSymbol[held]], arguments, expected],
	syntaxApplication[head : syntaxApplication[_, _List], arguments_List] /; unnamedHeadQ[head] && expressionOrNothingExpectedQ[expected] :>
		constructed[syntaxElaborated[elaborateSyntax[head, expected], head], arguments, expected],
	syntaxSymbol[name_] /; overloadedNameQ[$elaborationEnvironment, name] :> elaborateOverloaded[name, {}, syntax, expected],
	_ /; declaredConstantSyntaxQ[syntax] :> insertImplicitArguments[constantWithFreshLevels[constantNameOfSyntax[syntax]]],
	(* a recursor applied to all its arguments has its major premise, the last, elaborated first where it is a variable,
	   so that its type's parameters are known to the motive and the cases *)
	syntaxApplication[head : syntaxApplication[syntaxSymbol[HoldComplete[InductiveRecursor]], {_}], arguments : {__, major_}] /;
		variableSyntaxQ[major] && explicitArity[Last[elaborateHead[head]]] === Length[arguments] :>
		With[{elaborated = elaborateSyntax[major, None]},
			applyArguments[elaborateHead[head], Append[Most[arguments], syntaxElaborated[elaborated, major]], head, expected]
		],
	syntaxApplication[head_, arguments_List] :> applyArguments[elaborateHead[head], arguments, head, expected],
	syntaxInteger[n_Integer?NonNegative] :> {naturalLiteral[n], naturalNumberTypeForElaboration[syntax]},
	(* a negative integer where an expression is expected is its atom, as a natural number is by a coercion *)
	syntaxInteger[n_Integer?Negative] /; expressionOrNothingExpectedQ[expected] :> elaborateSyntax[quotationSyntax[syntax], expected],
	(* and a real, a complex number or any other atom of the Wolfram Language is its atom *)
	syntaxOther[HoldComplete[atom_]] /; AtomQ[Unevaluated[atom]] && expressionOrNothingExpectedQ[expected] :> elaborateSyntax[quotationSyntax[syntax], expected],
	syntaxSymbol[HoldComplete[HomotopyTransport]] :> elaborationFailure["`1` requires the homotopy type theory environment.", syntax],
	syntaxSymbol[HoldComplete[symbol_Symbol]] /; storedValueQ[symbol] :> elaborateStoredValue[symbol, expected],
	_ :> elaborationFailure["`1` is not a term of the type theory: it is neither a variable in scope nor a declared constant.", syntax]
}]

integersDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["integerNegation"]]

rationalsDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["rationalInverse"]]

listsDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["Prepend"]] && constantDeclaredQ[$elaborationEnvironment, HoldComplete["{}"]]

(* a hole is a metavariable of the type expected, in the variables in scope, which nothing solves *)
elaborateHole[arguments_List, expected_, syntax_] := Which[
	! ListQ[$elaboratedHoles],
		elaborationFailure["`1` stands in the proof of a declared theorem: give it to TypeTheoryTheorem, or close a goal with TypeTheoryTactic[\"Hole\"].", syntax],
	expected === None,
		elaborationFailure["`1` stands for a term of the type expected, and none is expected here: write Typed[TypeTheoryHole[...], type].", syntax],
	True,
		Block[{hole = newMetavariable[expected]},
			$holeAnnotations[First[hole]] = holeAnnotation[ReleaseHold /@ heldFromSyntax /@ arguments];
			{hole, expected}
		]
]

(* Each hole left in a finished term is closed over the variables in scope that it was not lifted out of, the context
   a tactic elaborates in: a metavariable of no context, of the type Π (variables). goal, applied to them, which the
   declaration replaces with a constant. *)
closeHoles[term_] := Block[{openHoles = Select[Cases[unsolvedMetavariables[term], metavariable[id_] :> id], Function[id, KeyExistsQ[$holeAnnotations, id]]]},
	Scan[closeHole, openHoles];
	instantiateMetavariables[term]
]

closeHole[id_] := Block[{holeLocal = Lookup[$metavariableContexts, id, {}], closedHole},
	closedHole = If[ holeLocal === {},
		id,
		First @ newMetavariable[makeDependentFunctionType[instantiateContext[$elaborationContext], holeLocal, instantiateMetavariables[$metavariableTypes[id]]], {}]
	];
	If[ closedHole =!= id,
		$metavariableAssignments[id] = makeApplication[metavariable[closedHole], freeVariable /@ holeLocal];
		$holeAnnotations[closedHole] = $holeAnnotations[id]
	];
	AppendTo[$elaboratedHoles, <|"Id" -> closedHole, "Type" -> instantiateMetavariables[$metavariableTypes[closedHole]], "Annotation" -> $holeAnnotations[closedHole]|>]
]

closedHoleTypes[term_] := Association[Function[id, id -> instantiateMetavariables[$metavariableTypes[id]]] /@ Select[
	Cases[unsolvedMetavariables[term], metavariable[id_] :> id],
	Function[id, KeyExistsQ[$holeAnnotations, id]]
]]

(* a list literal is Prepend over {}; a sequence among its elements is spliced in, {s} the list of its elements, as the
   Wolfram Language splices a Sequence *)
listLiteralSyntax[elements_List] := Fold[listedPiece, syntaxString["{}"], Reverse[If[variadicSequencesDeclaredQ[], variadicPiece /@ elements, elements]]]

listedPiece[syntaxString["{}"], splicedPiece[sequence_]] := syntaxApplication[syntaxString["listOfSequence"], {sequence}]
listedPiece[rest_, splicedPiece[sequence_]] := syntaxHead[Join, {syntaxApplication[syntaxString["listOfSequence"], {sequence}], rest}]
listedPiece[rest_, element_] := syntaxApplication[syntaxString["Prepend"], {element, rest}]

(* The binders of a quantifier with a condition, typed by the conjuncts Element[x, A], Element[x | y, A] and
   Element[{x, y}, A] of the condition whose variables are binders without a type, and the rest of the condition, or
   None for nothing left: ForAll[n, Element[n, Integers], n < 2 n] is ForAll[Typed[n, Integers], n < 2 n], as the
   Wolfram Language writes a domain. A variable a conjunct before has typed keeps the conjunct in the condition. Where
   the environment declares Element, as "ZFC" declares the membership of sets, the condition is all a condition. *)
typedByCondition[binders_List, condition_] := If[ declaredConstantSyntaxQ[syntaxSymbol[HoldComplete[Element]]],
	{binders, condition},
	Replace[Fold[conditionDomain[Cases[binders, syntaxSymbol[HoldComplete[_Symbol]]]], {<||>, {}}, conditionConjuncts[condition]], {
		{domains_, rest_} :> {
			Replace[binders, variable_ /; KeyExistsQ[domains, variable] :> syntaxHead[Typed, {variable, domains[variable]}], {1}],
			conjunctionSyntax[rest]
		}
	}]
]

conditionDomain[untyped_List][{domains_Association, rest_List}, conjunct_] := Replace[elementMembers[conjunct], {
	{members_List, domain_} /; SubsetQ[untyped, members] && DuplicateFreeQ[members] && Intersection[members, Keys[domains]] === {} :>
		{Join[domains, Association[Thread[members -> domain]]], rest},
	_ :> {domains, Append[rest, conjunct]}
}]

(* the variables and the domain of Element[x, A], Element[x | y, A] or Element[{x, y}, A], or None *)
elementMembers[syntaxApplication[syntaxSymbol[HoldComplete[Element]], {syntaxApplication[syntaxSymbol[HoldComplete[Alternatives | List]], members_List], domain_}]] := {members, domain}
elementMembers[syntaxApplication[syntaxSymbol[HoldComplete[Element]], {member_, domain_}]] := {{member}, domain}
elementMembers[_] := None

conditionConjuncts[syntaxApplication[syntaxSymbol[HoldComplete[And]], arguments_List]] := Catenate[conditionConjuncts /@ arguments]
conditionConjuncts[condition_] := {condition}

conjunctionSyntax[{}] := None
conjunctionSyntax[{conjunct_}] := conjunct
conjunctionSyntax[conjuncts_List] := syntaxHead[And, conjuncts]

(* Exists[{x, y}, p] is Exists[{x}, Exists[{y}, p]], each Exists applied to a predicate *)
nestedExistential[{binder_}, body_] := syntaxHead[Exists, {syntaxHead[Function, {syntaxHead[List, {binder}], body}]}]
nestedExistential[{binder_, rest__}, body_] := nestedExistential[{binder}, syntaxHead[Exists, {syntaxHead[List, {rest}], body}]]

rightFold[head_, arguments_List] := Fold[
	Function[{accumulated, previous}, syntaxApplication[syntaxSymbol[HoldComplete[head]], {previous, accumulated}]],
	Last[arguments],
	Reverse[Most[arguments]]
]

leftFold[head_, arguments_List] := Fold[
	Function[{accumulated, next}, syntaxApplication[syntaxSymbol[HoldComplete[head]], {accumulated, next}]],
	First[arguments],
	Rest[arguments]
]

declaredConstantSyntaxQ[syntax : (_syntaxSymbol | _syntaxString | _syntaxApplication)] := constantDeclaredQ[$elaborationEnvironment, constantNameOfSyntax[syntax]]
declaredConstantSyntaxQ[_] := False

constantNameOfSyntax[syntax_] := aliasResolvedName[$elaborationEnvironment, heldFromSyntax[syntax]]

(* the constant a held name names: a symbol whose value is a declared constant names that constant *)
aliasResolvedName[environment_, held_HoldComplete] := Replace[held, {
	HoldComplete[symbol_Symbol] :> Replace[aliasedConstant[environment, symbol], None :> HoldComplete[symbol]],
	HoldComplete[InductiveRecursor[symbol_Symbol]] :> Replace[aliasedConstant[environment, symbol], {
		HoldComplete[constant_] :> HoldComplete[InductiveRecursor[constant]],
		None :> HoldComplete[InductiveRecursor[symbol]]
	}]
}]

(* an overloaded name is left to its own rules, which decide between its meanings by type *)
SetAttributes[aliasedConstant, HoldRest]
aliasedConstant[environment_, symbol_Symbol] := Replace[OwnValues[symbol], {
	{Verbatim[RuleDelayed][_, constant_Symbol]} /; constantDeclaredQ[environment, HoldComplete[constant]] && ! overloadedNameQ[environment, HoldComplete[constant]] :>
		HoldComplete[constant],
	_ :> None
}]

SetAttributes[{storedValueQ, elaborateStoredValue}, HoldFirst]
foreignConstantQ[held_HoldComplete] := And[
	$sourceEnvironment =!= None,
	! KeyExistsQ[$elaborationScope, held],
	constantDeclaredQ[$sourceEnvironment, held],
	! constantDeclaredQ[$elaborationEnvironment, held],
	! overloadedNameQ[$elaborationEnvironment, held]
]
storedValueQ[symbol_Symbol] := MatchQ[OwnValues[symbol], {Verbatim[RuleDelayed][_, _TypeTheoryTerm | TypeTheoryProof[_Association]]}]

(* a finished proof is already a core term, which finishElaboration checks again like any other *)
elaborateStoredValue[symbol_Symbol, expected_] := Replace[First[OwnValues[symbol]], {
	Verbatim[RuleDelayed][_, term : TypeTheoryTerm[_, _]] :> Block[{$sourceEnvironment = termEnvironment[term]}, elaborateSyntax[termSyntax[term], expected]],
	Verbatim[RuleDelayed][_, term_TypeTheoryTerm] :> elaborateSyntax[termSyntax[term], expected],
	Verbatim[RuleDelayed][_, proof : TypeTheoryProof[_Association]] :> {completedProofTerm[proof], proofStatement[proof]}
}]

elaborationFailure[template_String, syntax_] := kernelFailure["ElaborationFailed", template, {HoldForm @@ heldFromSyntax[syntax]}]

naturalNumberTypeForElaboration[syntax_] := Replace[naturalNumberSettings[$elaborationEnvironment], {
	settings_Association :> constantReference[settings["Type"], {}],
	_ :> elaborationFailure["The literal `1` needs an environment with natural numbers.", syntax]
}]


(* ::Subsection:: *)
(*Constants and applications*)


constantWithFreshLevels[held_HoldComplete] := With[{record = constantStatementRecord[$elaborationEnvironment, held]},
	If[record["Kind"] === "RewriteRule", elaborationFailure["`1` is a rewrite rule, not a term.", toSyntax @@ held]];
	With[{levels = Table[newLevelMetavariable[], Length[record["UniverseParameters"]]]},
		{constantReference[held, levels], instantiateUniverseParameters[record["Type"], record["UniverseParameters"], levels]}
	]
]

constantWithLevels[constantSyntax_, levelSyntaxes_List] := With[{held = constantNameOfSyntax[constantSyntax]},
	If[ ! constantDeclaredQ[$elaborationEnvironment, held],
		elaborationFailure["`1` is not a declared constant.", constantSyntax]
	];
	With[{record = constantStatementRecord[$elaborationEnvironment, held], levels = elaborateLevel /@ levelSyntaxes},
		If[ Length[levels] =!= Length[record["UniverseParameters"]],
			elaborationFailure["`1` is given the wrong number of universe levels.", constantSyntax]
		];
		{constantReference[held, levels], instantiateUniverseParameters[record["Type"], record["UniverseParameters"], levels]}
	]
]

(* a constant on its own gets its leading implicit arguments *)
insertImplicitArguments[{term_, type_}] := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	{
		dependentFunctionType[_, domain_, codomain_, binder_] /; ! explicitBinderQ[binder] :> With[{implicit = implicitArgument[domain, binder]},
			insertImplicitArguments[{application[term, implicit], instantiateBoundVariable[codomain, implicit]}]
		],
		_ :> {term, type}
	}
]

elaborateHead[syntax : syntaxSymbol[held_]] /; ! KeyExistsQ[$elaborationScope, held] && declaredConstantSyntaxQ[syntax] := constantWithFreshLevels[constantNameOfSyntax[syntax]]
elaborateHead[syntax : syntaxString[name_]] /; ! KeyExistsQ[$elaborationScope, HoldComplete[name]] && declaredConstantSyntaxQ[syntax] :=
	constantWithFreshLevels[HoldComplete[name]]
elaborateHead[syntax_syntaxApplication] /; declaredConstantSyntaxQ[syntax] := constantWithFreshLevels[constantNameOfSyntax[syntax]]
elaborateHead[syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], {constant_, levels__}]] := constantWithLevels[constant, {levels}]
(* a string that names nothing applied to arguments is no string, which is no function, but a constant misspelled *)
elaborateHead[syntax : syntaxString[name_String]] /; unnamedStringQ[name] :=
	elaborationFailure["`1` is not a term of the type theory: it is neither a variable in scope nor a declared constant.", syntax]
elaborateHead[syntax_] := elaborateSyntax[syntax, None]

(* Implicit binders get metavariables, and each explicit binder takes the next argument, elaborated at
   once against its binder's type; the implicit binders after the last argument get metavariables too.
   Before the first explicit argument, the expected type is unified with the type the application
   will have, where that type does not depend on the arguments: the
   arguments are then checked against what it determines, and the instances it determines are found
   first. An argument whose type is still an unknown applied to arguments, as the proof of P[x] for an
   implicit predicate P, waits: the type of the whole application is unified with the expected type first,
   which is what usually determines P. *)
(* f[], where the first binder of f is the last explicit one and of a type A..., gives f the empty sequence, as the
   Wolfram Language gives a function no arguments *)
applyArguments[{function_, functionType_}, {}, headSyntax_, expected_] /; emptySequenceTakenQ[functionType] :=
	applyArguments[{function, functionType}, {syntaxHead[Unevaluated, {}]}, headSyntax, expected]
applyArguments[head : {_, functionType_}, arguments_List, headSyntax_, expected_] := With[
	{names = If[FreeQ[arguments, syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {_, _}], {1}], {}, binderNames[functionType]]},
	{certain = {}, possible = trailingNames[names, arguments]},
	{everyBinderQ = implicitBinderWithinQ[functionType, Length[arguments]] && Length[arguments] - Length[certain] - Length[possible] > explicitBinderCount[functionType]},
	If[ certain === {} && possible === {} && ! everyBinderQ,
		applyReading[head, arguments, {}, False, headSyntax, expected],
		tryReadings[head, applicationReadings[arguments, certain, possible, everyBinderQ], {}, {arguments, names, functionType}, headSyntax, expected]
	]
]

(* The readings of an application, the usual one first. An argument name -> value or name :> value, where name is the
   name of a binder of the function's type, gives that binder its value by name, implicit or not, as an option is
   given: the arguments by name come after the arguments in order, which fill the explicit binders, and a rule before
   an argument in order is an argument in order itself. A rule names an argument where it can be nothing
   else: it is first read as an argument of its own, a function type, or a rule where an expression is expected, and
   names an argument only if that reading fails, so that List[A -> B] stays the lists of functions and the details of a
   failure stay rules. name :> value is no type, so it names the argument where name -> value would be a function type.
   Where an application so read fails and its arguments are more than the explicit binders of the type take, with an
   implicit binder among the first, the arguments are read once more as filling every binder in order, the implicit
   ones too, as Construct gives them: "push"[Naturals, 2, 0, rest]. As many arguments as the explicit binders take are
   for those. The first reading that elaborates is the application. Where none does, the failure says what was most
   likely meant: a rule whose left side is no term and no binder's name names an argument the function does not have;
   a rule whose left side is a binder's name was meant to name it, and the failure is that reading's; arguments read
   for every binder give that reading's failure, unless the usual one says just that they are too many; otherwise it
   is the usual reading's. *)
applicationReadings[arguments_List, certain_List, possible_List, implicitQ_] := DeleteDuplicates[Join[
	{{certain, False}},
	If[possible === {}, {}, {{Join[certain, possible], False}}],
	If[implicitQ, {{certain, True}}, {}],
	If[implicitQ && possible =!= {}, {{Join[certain, possible], True}}, {}]
]] /. {named_List, all : True | False} :> {DeleteCases[arguments, Alternatives @@ named], named, all}

tryReadings[head_, {{positional_, named_, all_}}, {}, _, headSyntax_, expected_] := applyReading[head, positional, named, all, headSyntax, expected]
tryReadings[head_, {{positional_, named_, all_}, more___}, failures_List, written_, headSyntax_, expected_] := Replace[
	tried[applyReading[head, positional, named, all, headSyntax, expected]],
	failure_Failure :> tryReadings[head, {more}, Append[failures, {all, named =!= {}, failure}], written, headSyntax, expected]
]
tryReadings[_, {}, failures_List, {arguments_List, names_List, functionType_}, headSyntax_, _] := With[
	{
		unknown = SelectFirst[arguments, Function[argument, unknownNameQ[names, argument]], None],
		early = SelectFirst[Drop[arguments, -Length[trailingNames[names, arguments]]], Function[argument, namingRuleQ[names, argument] === Automatic], None]
	},
	Which[
		(* a rule that names a binder before an argument in order: the arguments by name come last *)
		early =!= None && ! termNameQ[First[Last[early]]],
			kernelFailure[
				"ElaborationFailed",
				"The argument `2` of `1` is given by name before an argument in order: the arguments by name come last, as options do.",
				{HoldForm @@ heldFromSyntax[headSyntax], HoldForm @@ heldFromSyntax[early]}
			],
		unknown =!= None,
			kernelFailure[
				"ElaborationFailed",
				"`1` has no argument named `2`: its arguments are named `3`.",
				{HoldForm @@ heldFromSyntax[headSyntax], namedArgumentName[First[Last[unknown]]], DeleteCases[names, None]}
			],
		(* a rule whose left side is a binder's name, which is no argument of its own, was meant to name it *)
		MemberQ[failures, {False, True, _}],
			throwFailure[Last[SelectFirst[failures, Function[entry, MatchQ[entry, {False, True, _}]]]]],
		(* arguments read for every binder: that reading's failure; where the usual reading says that they are too many,
		   that is the failure, since which was meant is not known, and it keeps the other as "EveryBinder" *)
		MemberQ[failures, {True, _, _}] && ! tooManyArgumentsQ[Last[First[failures]]],
			throwFailure[Last[SelectFirst[failures, First]]],
		MemberQ[failures, {True, _, _}],
			throwFailure[Failure["ElaborationFailed", <|
				"MessageTemplate" -> messageTemplate[$tooManyArguments],
				"MessageParameters" -> {HoldForm @@ heldFromSyntax[headSyntax]},
				"EveryBinder" -> Last[SelectFirst[failures, First]]
			|>]],
		True,
			throwFailure[Last[First[failures]]]
	]
]

(* a rule whose left side is a bare name that is no term here and no binder's name: an argument named so was meant *)
unknownNameQ[names_List, syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {name_, _}]] := With[{text = namedArgumentName[name]},
	StringQ[text] && ! MemberQ[names, text] && ! termNameQ[name]
]
unknownNameQ[_, _] := False

$tooManyArguments = "`1` is applied to more arguments than its type takes."
tooManyArgumentsQ[failure_Failure] := templateString[failure] === $tooManyArguments
tooManyArgumentsQ[_] := False

explicitBinderCount[dependentFunctionType[_, _, codomain_, binder_]] := If[explicitBinderQ[binder], 1, 0] + explicitBinderCount[codomain]
explicitBinderCount[_] := 0

(* an elaboration tried: its value, or the failure it threw, with the solutions and the pending work it recorded undone *)
SetAttributes[tried, HoldFirst]
tried[attempt_] := With[
	{assignments = $metavariableAssignments, levels = $levelAssignments, trace = $elaborationTrace, instances = $pendingInstances, overloads = $pendingOverloads},
	Replace[
		Catch[attempt, $kernelFailureTag, Function[{failure, tag}, triedFailure[failure]]],
		triedFailure[failure_] :> (
			$metavariableAssignments = assignments;
			$levelAssignments = levels;
			$elaborationTrace = trace;
			$pendingInstances = instances;
			$pendingOverloads = overloads;
			failure
		)
	]
]

(* one reading: the arguments given by name wait in $namedArguments for their binders, and with $allBinders the others
   fill every binder in order; the type expected is left to the caller where a reading is not the usual one, which
   counts the explicit binders its arguments fill *)
$namedArguments = <||>
$allBinders = False
applyReading[{function_, functionType_}, positional_List, named_List, all_, headSyntax_, expected_] := Block[
	{$namedArguments = Association[Function[rule, namedArgumentName[First[Last[rule]]] -> Last[Last[rule]]] /@ named], $allBinders = all},
	With[{collected = collectArguments[function, functionType, positional, {}, headSyntax, If[named === {} && ! all, expected, None]]},
		If[ $namedArguments =!= <||>,
			kernelFailure["ElaborationFailed", "`1` takes no argument named `2` after the arguments given.", {HoldForm @@ heldFromSyntax[headSyntax], First[Keys[$namedArguments]]}]
		];
		finishApplication[collected, expected]
	]
]

(* the names of the binders at the front of a type, as they are written, without reducing *)
binderNames[dependentFunctionType[name_, _, codomain_, _]] := Prepend[binderNames[codomain], binderNameText[name]]
binderNames[_] := {}

binderNameText[HoldComplete[Null]] := None
binderNameText[HoldComplete[name_String]] := name
binderNameText[HoldComplete[symbol_Symbol]] := SymbolName[Unevaluated[symbol]]
binderNameText[_] := None

namedArgumentName[syntaxSymbol[name_HoldComplete]] := binderNameText[name]
namedArgumentName[syntaxString[name_String]] := name
namedArgumentName[_] := None

(* the arguments by name: the rules at the end of the arguments whose left sides are names of binders *)
trailingNames[names_List, arguments_List] := Reverse[TakeWhile[Reverse[arguments], Function[argument, namingRuleQ[names, argument] === Automatic]]]

(* Automatic for a rule that names an argument where it is nothing else, one whose left side is the name of a binder, and
   False for any other. No rule is taken for a named argument before the usual reading has failed: a rule is data where
   an expression is expected, as "x" -> 1 in the details of a failure, whatever the binders are called. *)
namingRuleQ[names_List, syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {name_, _}]] := With[{text = namedArgumentName[name]},
	If[StringQ[text] && MemberQ[names, text], Automatic, False]
]
namingRuleQ[_, _] := False

(* a name that stands for a term here, a variable in scope or a declared constant *)
termNameQ[syntax : syntaxSymbol[name_HoldComplete]] := KeyExistsQ[$elaborationScope, name] || declaredConstantSyntaxQ[syntax]
termNameQ[syntax : syntaxString[name_String]] := KeyExistsQ[$elaborationScope, HoldComplete[name]] || declaredConstantSyntaxQ[syntax]
termNameQ[_] := False

(* an implicit binder among the first count + 1 binders of a type as it is written: one that arguments in order could fill *)
implicitBinderWithinQ[dependentFunctionType[_, _, codomain_, binder_], count_Integer] := ! explicitBinderQ[binder] || (count > 0 && implicitBinderWithinQ[codomain, count - 1])
implicitBinderWithinQ[_, _] := False

(* the arguments used up where the next binder is the last explicit one, of a type A..., which takes the empty
   sequence, as Missing["NotAvailable"] gives the details of a Missing none, and f[x_, rest___] matches f[a] *)
(* the arguments used up while some given by name still wait: each goes to its binder, past the implicit binders before
   it, which elaboration fills; an explicit binder before it that no argument fills is a failure *)
collectArguments[term_, type_, {}, postponed_List, headSyntax_, expected_] /; $namedArguments =!= <||> := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	{
		dependentFunctionType[binderName_, domain_, codomain_, _] /; namedArgumentGivenQ[binderName] :> With[{argument = checkAgainst[takeNamedArgument[binderName], domain]},
			collectArguments[application[term, argument], instantiateBoundVariable[codomain, argument], {}, postponed, headSyntax, expected]
		],
		dependentFunctionType[_, domain_, codomain_, binder_] /; ! explicitBinderQ[binder] :> With[{implicit = implicitArgument[domain, binder]},
			collectArguments[application[term, implicit], instantiateBoundVariable[codomain, implicit], {}, postponed, headSyntax, expected]
		],
		_ :> kernelFailure["ElaborationFailed", "The argument of `1` named `2` comes after one that is not given.", {HoldForm @@ heldFromSyntax[headSyntax], First[Keys[$namedArguments]]}]
	}
]
collectArguments[term_, type_, {}, postponed_List, headSyntax_, expected_] /; emptySequenceTakenQ[type] :=
	collectArguments[term, type, {syntaxHead[Unevaluated, {}]}, postponed, headSyntax, expected]
collectArguments[term_, type_, {}, postponed_List, _, _] := Append[insertImplicitArguments[{term, type}], postponed]
collectArguments[term_, type_, arguments_List, postponed_List, headSyntax_, expected_] := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	{
		(* a binder whose name an argument gives takes that argument, implicit or not *)
		dependentFunctionType[binderName_, domain_, codomain_, _] /; namedArgumentGivenQ[binderName] :> With[{argument = checkAgainst[takeNamedArgument[binderName], domain]},
			collectArguments[application[term, argument], instantiateBoundVariable[codomain, argument], arguments, postponed, headSyntax, expected]
		],
		dependentFunctionType[_, domain_, codomain_, binder_] /; ! explicitBinderQ[binder] && ! TrueQ[$allBinders] :> With[{implicit = implicitArgument[domain, binder]},
			collectArguments[application[term, implicit], instantiateBoundVariable[codomain, implicit], arguments, postponed, headSyntax, expected]
		],
		(* the last explicit binder of a type A... takes the arguments that are left as one sequence, each an A
		   or a sequence of them spliced in, as the Wolfram Language gives a function its arguments *)
		dependentFunctionType[_, domain_, codomain_, binder_] /; explicitBinderQ[binder] && ! explicitBinderAfterQ[codomain] && variadicTypeQ[domain] :> With[
			{argument = checkAgainst[variadicSequenceSyntax[arguments], domain]},
			collectArguments[application[term, argument], instantiateBoundVariable[codomain, argument], {}, postponed, headSyntax, expected]
		],
		(* a binder of a type Sequence[...] takes the arguments that are left as one Sequence, as the Wolfram Language gives a
		   function its arguments; one argument that is a sequence is the sequence itself, as the tail of "sequencePrepend" *)
		dependentFunctionType[_, domain_, codomain_, binder_] /; explicitBinderQ[binder] && sequenceTypeQ[domain] :> With[
			{argument = sequenceArgument[arguments, domain]},
			collectArguments[application[term, argument], instantiateBoundVariable[codomain, argument], {}, postponed, headSyntax, expected]
		],
		functionType : dependentFunctionType[_, _, _, _] /; expected =!= None :> (
			propagateExpectedType[functionType, Length[arguments], expected];
			collectArguments[term, functionType, arguments, postponed, headSyntax, None]
		),
		(* an argument of a type to be found waits for the arguments after it, and so does, in the elaboration once more of
		   withWaitingArguments, a natural literal of a type nothing has decided yet and an argument of a type nothing has
		   decided yet that an argument after it has too: 2 n decides ℤ in If[n == 0, 1, 2 n], and -1 in
		   If[n >= 3, n - 3, -1] *)
		dependentFunctionType[_, domain_, codomain_, _] /; flexibleTypeQ[domain] || (TrueQ[$argumentsWait] && (undecidedLiteralQ[First[arguments], domain] || sharedTypeQ[domain, codomain, Length[arguments] - 1])) :> With[{placeholder = newMetavariable[domain]},
			collectArguments[
				application[term, placeholder],
				instantiateBoundVariable[codomain, placeholder],
				Rest[arguments],
				Append[postponed, {placeholder, First[arguments]}],
				headSyntax,
				None
			]
		],
		dependentFunctionType[_, domain_, codomain_, _] :> (
			If[$argumentDecided === False && undecidedLiteralQ[First[arguments], domain], $argumentDecided = True];
			With[{argument = checkedArgument[First[arguments], domain, codomain, type, Length[arguments] - 1]},
				collectArguments[application[term, argument], instantiateBoundVariable[codomain, argument], Rest[arguments], postponed, headSyntax, None]
			]
		),
		pathType_ /; asIntervalFunction[pathType] =!= pathType :> collectArguments[term, asIntervalFunction[pathType], arguments, postponed, headSyntax, expected],
		(* a function whose type nothing has decided yet, as a variable written without one *)
		metavariable[id_] /; unassignedMetavariableQ[metavariable[id]] :>
			elaborationFailure["The type of `1` is needed to apply it to arguments: write Typed[x, type] for a variable x.", headSyntax],
		(* a structure applied to the name of one of its parts is that part, s["element"], as s[["element"]] is: a
		   structure is no function, so the name can stand for nothing else *)
		structureType_ /; namedPartApplicationQ[structureType, arguments] :> With[
			{part = projectedPart[structureOfType[structureType], partIndex[structureOfType[structureType], structureType, First[First[arguments]], headSyntax], term]},
			collectArguments[First[part], Last[part], Rest[arguments], postponed, headSyntax, expected]
		],
		_ :> elaborationFailure[$tooManyArguments, headSyntax]
	}
]

namedArgumentGivenQ[binderName_] := $namedArguments =!= <||> && KeyExistsQ[$namedArguments, binderNameText[binderName]]
takeNamedArgument[binderName_] := With[{name = binderNameText[binderName]}, With[{value = $namedArguments[name]}, $namedArguments = KeyDrop[$namedArguments, name]; value]]

sequenceTypeQ[type_] := sequencesDeclaredQ[] && MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	application[constantReference[HoldComplete[Sequence], _], _]
]

(* the arguments as one Sequence, or one argument whose type is a sequence's, elaborated once either way *)
sequenceArgument[{argument_}, domain_] := With[{elaborated = elaborateSyntax[argument, None]},
	checkAgainst[If[sequenceTypeQ[Last[elaborated]], syntaxElaborated[elaborated, argument], syntaxHead[Sequence, {syntaxElaborated[elaborated, argument]}]], domain]
]
sequenceArgument[arguments_List, domain_] := checkAgainst[syntaxHead[Sequence, arguments], domain]

(* a term elaborated already, {term, type}, with the syntax it was elaborated from, which messages show *)
heldFromSyntax[syntaxElaborated[_, syntax_]] := heldFromSyntax[syntax]

sequencesDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["sequencePrepend"]] && constantDeclaredQ[$elaborationEnvironment, HoldComplete["emptySequence"]]

(* Sequence[A, B, ...] is the family at the list of its types, Sequence[A, B, ...]; one argument that is a list of
   types, as As in Sequence[As], is the list itself: its type tells, a list's never being a universe, as a type's is *)
sequencesIndex[{type : syntaxApplication[syntaxSymbol[HoldComplete[List]], _]}] := listLiteralSyntax[{type}]
sequencesIndex[{type_}] := With[{elaborated = elaborateSyntax[type, None]},
	If[ listTypeQ[Last[elaborated]],
		syntaxElaborated[elaborated, type],
		listLiteralSyntax[{syntaxElaborated[elaborated, type]}]
	]
]
sequencesIndex[types_List] := listLiteralSyntax[types]

(* nothing is expected yet, or an unknown *)
openExpectedQ[None] := True
openExpectedQ[expected_] := unassignedMetavariableQ[instantiateMetavariables[expected]]

(* the type of a type: a universe *)
sortTypeQ[type_] := MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]], universeSort[_]]

(* the type of a list of types, as As in Sequence[As] *)
typeListQ[type_] := MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	application[constantReference[HoldComplete[List], _], element_ /; sortTypeQ[element]]
]

(* the syntax of the expression a quotation stands for, of the type Expressions: a symbol its atom, named by its full name,
   a natural number by "naturalAtom", any other atom by its InputForm, and h[a, ...] Construct[h, a, ...] *)
expressionsDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["Construct"]] && constantDeclaredQ[$elaborationEnvironment, HoldComplete["atom"]]

(* a variable of a list of expressions is the expression List[...] of them, as a list is in the Wolfram Language *)
quotationSyntax[syntax : syntaxSymbol[held_]] /; KeyExistsQ[$elaborationScope, held] && typeListOfExpressionsQ[Last[$elaborationScope[held]]] :=
	syntaxHead[Construct, {quotationSyntax[syntaxSymbol[HoldComplete[List]]], syntaxHead[Apply, {syntaxSymbol[HoldComplete[Sequence]], syntax}]}]
quotationSyntax[syntax : syntaxSymbol[held_]] /; KeyExistsQ[$elaborationScope, held] := syntax
quotationSyntax[syntaxSymbol[HoldComplete[symbol_Symbol]]] := atomOfSyntax["symbolAtom", {stringLiteralSyntax[Context[Unevaluated[symbol]] <> SymbolName[Unevaluated[symbol]]]}]
quotationSyntax[syntaxInteger[n_Integer?NonNegative]] := atomOfSyntax["naturalAtom", {syntaxInteger[n]}]
quotationSyntax[syntaxInteger[n_Integer]] := atomOfSyntax["negativeAtom", {syntaxInteger[-n - 1]}]
quotationSyntax[syntaxString[text_String]] := atomOfSyntax["stringAtom", {stringLiteralSyntax[text]}]
quotationSyntax[syntaxOther[HoldComplete[atom_]]] := atomOfSyntax["otherAtom", {
	stringLiteralSyntax[Context[Evaluate[Head[Unevaluated[atom]]]] <> SymbolName[Head[Unevaluated[atom]]]],
	stringLiteralSyntax[ToString[Unevaluated[atom], InputForm]]
}]

atomOfSyntax[constructor_String, fields_List] := syntaxApplication[syntaxString["atom"], {syntaxApplication[syntaxString[constructor], fields]}]

(* a string, the list of its character codes *)
stringLiteralSyntax[text_String] := syntaxApplication[syntaxString["string"], {Replace[ToCharacterCode[text, "Unicode"], {
	{} :> syntaxHead[Typed, {syntaxHead[List, {}], syntaxHead[List, {syntaxSymbol[HoldComplete[NonNegativeIntegers]]}]}],
	codes_ :> syntaxHead[List, syntaxInteger /@ codes]
}]}]

(* the function rules written as a term stand for *)
rulesSyntax[rules_List] := Replace[rulesMatchFunction[heldFromSyntax /@ rules], {
	HoldComplete[function_] :> toSyntax[function],
	{"Untranslatable", rule_} :> elaborationFailure["The rule `1` does not translate to matches: KeyValuePattern does not, as an Association is an atom.", syntaxOther[HoldComplete[rule]]]
}]

(* a function from an expression to the list of its matches is expected *)
matchFunctionExpectedQ[expected_] := expected =!= None && constantDeclaredQ[$elaborationEnvironment, HoldComplete["symbolAtom"]] && MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]],
	dependentFunctionType[_, constantReference[HoldComplete[Expressions], _], codomain_, _] /; typeListOfExpressionsQ[codomain]
]

unnamedStringQ[text_String] := ! constantDeclaredQ[$elaborationEnvironment, HoldComplete[text]] && ! KeyExistsQ[$elaborationScope, HoldComplete[text]]
namedStringQ[text_String] := constantDeclaredQ[$elaborationEnvironment, HoldComplete[text]] && ! KeyExistsQ[$elaborationScope, HoldComplete[text]]
(* the type is Strings itself, where strings are lists of codes, and not a type still undecided *)
stringsTypeQ[expected_] := expected =!= None && constantDeclaredQ[$elaborationEnvironment, HoldComplete["string"]] &&
	MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], constantReference[HoldComplete[Strings], _]]
unnamedSymbolQ[held : HoldComplete[symbol_Symbol]] := And[
	! KeyExistsQ[$elaborationScope, held], ! constantDeclaredQ[$elaborationEnvironment, held], ! overloadedNameQ[$elaborationEnvironment, held], ! storedValueQ[symbol]
]
expressionExpectedQ[expected_] := expected =!= None && constantDeclaredQ[$elaborationEnvironment, HoldComplete["symbolAtom"]] &&
	MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], constantReference[HoldComplete[Expressions], _]]
(* a string is expected where the type is Strings, or nothing decides it, where strings are lists of codes *)
stringExpectedQ[expected_] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["string"]] && Replace[expected, {
	None -> True,
	_ :> MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], constantReference[HoldComplete[Strings], _] | metavariable[_]]
}]
(* h[a, ...] quoted is Construct of h and its arguments quoted, a sequence among them, a variable of that type or
   Sequence @@ l of a list, spliced in *)
quotationSyntax[syntaxApplication[head_, arguments_List]] := syntaxHead[Construct, Prepend[quotedArgument /@ arguments, quotationSyntax[head]]]

quotedArgument[argument_] := If[splicedPieceQ[argument], argument, quotationSyntax[argument]]

(* Construct of an expression h is the expression h[a, ...], and h[] with no arguments, as Construct[h] is in the
   Wolfram Language: h a quotation, an atom, a symbol, string or integer that names nothing, or a term of type
   Expressions, elaborated once; Construct of any other term applies it *)
constructed[head_, arguments_List, expected_] := If[ expressionHeadSyntaxQ[head],
	constructedExpression[head, arguments, expected],
	With[{elaborated = elaborateHead[head]},
		If[ expressionsTypeQ[Last[elaborated]],
			constructedExpression[syntaxElaborated[elaborated, head], arguments, expected],
			applyExplicitly[elaborated, arguments, head]
		]
	]
]

constructedExpression[head_, {}, expected_] := constructedExpression[head, {syntaxHead[Unevaluated, {}]}, expected]
constructedExpression[head_, arguments_List, expected_] :=
	applyArguments[elaborateHead[syntaxString["Construct"]], Prepend[arguments, head], syntaxString["Construct"], expected]

(* a quotation where an expression is expected, or a type still to be decided, as the one a constructor takes implicitly *)
quotationExpectedQ[expected_] := expected === None || expressionExpectedQ[expected] ||
	MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], metavariable[id_] /; unassignedMetavariableQ[metavariable[id]]]

expressionHeadSyntaxQ[syntaxSymbol[held : HoldComplete[_Symbol]]] := unnamedSymbolQ[held]
expressionHeadSyntaxQ[syntaxString[text_]] := unnamedStringQ[text]
expressionHeadSyntaxQ[_syntaxInteger] := True
expressionHeadSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], {_}]] := True
expressionHeadSyntaxQ[syntaxApplication[syntaxString["atom"], {_}]] := True
expressionHeadSyntaxQ[_] := False

failuresDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["confirmBind"]]

(* a type of the compiler only: a string that names no constant, as "MachineInteger", or TypeSpecifier of one, as
   TypeSpecifier["PackedArray"]["Integer64", 1] *)
compilerTypeSyntaxQ[syntaxString[text_String]] := unnamedStringQ[text]
compilerTypeSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[TypeSpecifier]], {syntaxString[_]}]] := True
compilerTypeSyntaxQ[syntaxApplication[head : syntaxApplication[syntaxSymbol[HoldComplete[TypeSpecifier]], {syntaxString[_]}], _]] := True
compilerTypeSyntaxQ[_] := False
associationsDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["associationInsert"]]

(* <|k1 -> v1, k2 -> v2|> as "associationInsert"["associationInsert"["association"[{}], k1, v1], k2, v2] *)
associationLiteralSyntax[rules_List] := Fold[
	Function[{inner, rule}, syntaxApplication[syntaxString["associationInsert"], Prepend[Last[rule], inner]]],
	syntaxApplication[syntaxString["association"], {syntaxHead[List, {}]}],
	rules
]

(* Enclose[body]: each Confirm[e] in body that no binder or inner Enclose holds, in the order the Wolfram Language
   evaluates them, the head first, then the arguments from the left, each Confirm's own argument before it, is bound by
   "confirmBind" to a variable in its place, and the value of body is the left of A | Failure *)
enclosedSyntax[body_] := Replace[Reap[liftedConfirms[body], confirmedTag],
	{lifted_, confirmed_} :> Fold[
		Function[{inner, pair}, syntaxApplication[syntaxString["confirmBind"], {Last[pair], syntaxHead[Function, {syntaxHead[List, {First[pair]}], inner}]}]],
		syntaxApplication[syntaxString["left"], {lifted}],
		Reverse[Catenate[confirmed]]
	]
]

liftedConfirms[syntaxApplication[syntaxSymbol[HoldComplete[Confirm]], {argument_}]] := With[
	{inner = liftedConfirms[argument], variable = syntaxSymbol[HoldComplete @@ {Unique["confirmed"]}]},
	Sow[{variable, inner}, confirmedTag];
	variable
]
liftedConfirms[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Function | ForAll | Exists | Enclose | With]], _]] := syntax
liftedConfirms[syntaxApplication[head_, arguments_List]] := syntaxApplication[liftedConfirms[head], liftedConfirms /@ arguments]
liftedConfirms[syntax_] := syntax

rightNestedSum[{type_}] := type
rightNestedSum[{type_, rest__}] := syntaxHead[DisjointUnionType, {type, rightNestedSum[{rest}]}]

(* an expression is expected, or nothing says what is: an application of a head that names nothing is an expression
   there, as f[1, 2]; a lone symbol that names nothing is not, as it is most often a name misspelled *)
expressionOrNothingExpectedQ[expected_] := expressionsDeclaredQ[] && (expected === None || expressionExpectedQ[expected])

(* where nothing is expected, the head of an expression is a symbol without a value, as increment = n |-> n + 1 makes
   increment[2] three in the Wolfram Language, not an expression; and, inside the whole term of a query, a head applied
   to an expression, as f[x] of a variable x of expressions, a template, where to numbers alone it is most often a name
   misspelled, or the one being defined *)
expressionHeadExpectedQ[HoldComplete[symbol_Symbol], arguments_List, expected_] := expressionOrNothingExpectedQ[expected] && (
	expected =!= None || OwnValues[symbol] === {} && (TrueQ[$wholeQueryTerm] || Block[{$namelessSymbolic = False}, AnyTrue[arguments, symbolicSyntaxQ]])
)

$queryTermNext = False
$wholeQueryTerm = False

(* a declared function applied to arguments that make it an expression of the Wolfram Language: an expression where
   it takes a number, or, where an expression is expected, any arguments of a function whose value is a proposition
   or a type; never a head that elaboration reads itself *)
expressionApplicationQ[head : syntaxSymbol[held_], arguments_List, expected_] := And[
	expressionsDeclaredQ[],
	expressionOrNothingExpectedQ[expected] || undecidedTypeQ[expected],
	! MemberQ[$expressionReadHeads, held],
	Replace[held, HoldComplete[symbol_] :> Context[Unevaluated[symbol]]] =!= "WolframInstitute`TypeTheory`",
	With[{meanings = declaredHeadMeanings[head]}, And[
		meanings =!= {},
		If[ expected === None || undecidedTypeQ[expected],
			Block[{$namelessSymbolic = expected === None && TrueQ[$wholeQueryTerm]}, symbolicMisfitQ[meanings, arguments]] && ! AllTrue[meanings, sortValuedQ],
			symbolicMisfitQ[meanings, arguments] || AllTrue[meanings, sortValuedQ]
		]
	]]
]

(* a type still to be decided, as the type of the sides of an equation before either is elaborated: where a function
   is applied to a variable of expressions there, the application is that expression, as n x^(n - 1) is in
   n x^(n - 1) == n x^(n - 1) *)
undecidedTypeQ[expected_] := expected =!= None && MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]],
	metavariable[id_] /; unassignedMetavariableQ[metavariable[id]]
]

$expressionReadHeads = HoldComplete /@ Unevaluated[{
	Function, Typed, TypedImplicit, Subscript, Construct, Apply, Annotation, Condition, Part, Application, List, Rule, RuleDelayed,
	Association, Failure, Missing, Unevaluated, Sequence, Prepend, Equal, ForAll, Exists, Implies, TypeSpecifier, TypeUniverse, If, TypeHint
}]

(* the constants a head names, none where it is a variable *)
declaredHeadMeanings[head_] := With[{name = constantNameOfSyntax[head]}, Which[
	KeyExistsQ[$elaborationScope, heldFromSyntax[head]], {},
	overloadedNameQ[$elaborationEnvironment, name], declaredMeanings[$elaborationEnvironment, name],
	constantDeclaredQ[$elaborationEnvironment, name], {name},
	True, {}
]]

(* an argument that is an expression and no value where every meaning takes one of its own type there, as a symbol
   that names nothing is where Plus takes a natural number *)
symbolicMisfitQ[meanings_List, arguments_List] := AnyTrue[
	Transpose[{arguments, Range[Length[arguments]]}],
	Function[pair, symbolicSyntaxQ[First[pair]] && AllTrue[meanings, Function[meaning, concreteDomainAtQ[explicitDomains[constantStatementRecord[$elaborationEnvironment, meaning]["Type"]], Last[pair]]]]]
]

(* syntax that is an expression of the Wolfram Language and nothing else: a symbol that names nothing and has no value, as
   x = 5 would make x + 1 six in the Wolfram Language, a variable of
   expressions, an atom that is no integer, a quotation, or an application of a head that names nothing or of a
   function to such an expression where it takes a number; a negative integer is not, as a - b is read a + -1 b *)
symbolicSyntaxQ[syntaxSymbol[held : HoldComplete[_Symbol]]] /; KeyExistsQ[$elaborationScope, held] := expressionsTypeQ[Last[$elaborationScope[held]]]
symbolicSyntaxQ[syntaxSymbol[held : HoldComplete[symbol_Symbol]]] := $namelessSymbolic && unnamedSymbolQ[held] && OwnValues[symbol] === {}
symbolicSyntaxQ[_syntaxOther] := True
symbolicSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], {_}]] := True
symbolicSyntaxQ[syntax : syntaxApplication[_, _List]] /; unnamedHeadQ[syntax] := $namelessSymbolic

(* inside a term where nothing is expected, a name that names nothing makes no expression *)
$namelessSymbolic = True
symbolicSyntaxQ[syntaxApplication[head : syntaxSymbol[held : HoldComplete[_Symbol]], arguments_List]] := And[
	! MemberQ[$expressionReadHeads, held],
	With[{meanings = declaredHeadMeanings[head]}, meanings =!= {} && symbolicMisfitQ[meanings, arguments]]
]
symbolicSyntaxQ[_] := False

(* a symbol of the System context, no variable, whose every meaning is of a type no coercion makes an expression of *)
languageSymbolQ[held : HoldComplete[symbol_Symbol]] := And[
	! KeyExistsQ[$elaborationScope, held],
	Context[Unevaluated[symbol]] === "System`",
	With[{meanings = declaredHeadMeanings[syntaxSymbol[held]]},
		meanings =!= {} && NoneTrue[meanings, Function[meaning, expressionTypeQ[constantStatementRecord[$elaborationEnvironment, meaning]["Type"]]]]
	]
]

expressionTypeQ[type_] := MatchQ[type, constantReference[HoldComplete[Expressions | Atoms | Strings | NonNegativeIntegers], _] | application[constantReference[HoldComplete[List], _], _]]

explicitDomains[dependentFunctionType[_, domain_, codomain_, binder_]] := If[explicitBinderQ[binder], Prepend[explicitDomains[codomain], domain], explicitDomains[codomain]]
explicitDomains[_] := {}

finalCodomain[dependentFunctionType[_, _, codomain_, _]] := finalCodomain[codomain]
finalCodomain[type_] := type

sortValuedQ[meaning_] := MatchQ[finalCodomain[constantStatementRecord[$elaborationEnvironment, meaning]["Type"]], _universeSort]

(* a domain of a type of its own, which no expression is: no variable, and no expressions in it; past the domains, an
   argument the function does not take *)
concreteDomainAtQ[domains_List, position_Integer] := position > Length[domains] || With[{domain = First[Take[domains, {position}]]},
	FreeQ[domain, _boundVariable | _metavariable | constantReference[HoldComplete[Expressions], _]] && ! MatchQ[domain, _universeSort]
]

(* an application whose innermost head is a symbol that names nothing, as f[1] in f[1][2], and no head that elaboration
   reads itself, as InductiveRecursor[T][...] or Function[...][...] *)
unnamedHeadQ[syntaxApplication[head_, _List]] := unnamedHeadQ[head]
unnamedHeadQ[syntaxSymbol[held : HoldComplete[symbol_Symbol]]] :=
	unnamedSymbolQ[held] && ! MemberQ[$elaborationHeads, held] && Context[Unevaluated[symbol]] =!= "WolframInstitute`TypeTheory`"
unnamedHeadQ[_] := False

$elaborationHeads = HoldComplete /@ Unevaluated[{Function, Typed, TypedImplicit, Subscript, Construct, Apply, Annotation, Condition, Part, Application}]

expressionsTypeQ[type_] := MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]], constantReference[HoldComplete[Expressions], _]]

(* the sequences of any number of elements of one type *)
variadicSequencesDeclaredQ[] := constantDeclaredQ[$elaborationEnvironment, HoldComplete["sequenceOfPrepend"]] && constantDeclaredQ[$elaborationEnvironment, HoldComplete["emptySequenceOf"]]

emptySequenceTakenQ[type_] := variadicSequencesDeclaredQ[] && MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	dependentFunctionType[_, domain_, codomain_, binder_] /; explicitBinderQ[binder] && ! explicitBinderAfterQ[codomain] && variadicTypeQ[domain]
]

explicitBinderAfterQ[dependentFunctionType[_, _, codomain_, binder_]] := explicitBinderQ[binder] || explicitBinderAfterQ[codomain]
explicitBinderAfterQ[_] := False

variadicTypeQ[None] := False
variadicTypeQ[type_] := variadicSequencesDeclaredQ[] && MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	application[constantReference[HoldComplete["sequenceOf"], _], _]
]

(* the elements of a sequence as "sequenceOfPrepend" over "emptySequenceOf", as a list is Prepend over {}: a sequence
   among them joined in, and the last one the tail itself *)
variadicSequenceSyntax[elements_List] := Fold[joinedPiece, syntaxString["emptySequenceOf"], Reverse[variadicPiece /@ elements]]

joinedPiece[syntaxString["emptySequenceOf"], splicedPiece[sequence_]] := sequence
joinedPiece[rest_, splicedPiece[sequence_]] := syntaxApplication[syntaxString["sequenceOfJoin"], {sequence, rest}]
joinedPiece[rest_, element_] := syntaxApplication[syntaxString["sequenceOfPrepend"], {element, rest}]

(* a sequence written as one: Unevaluated[...], Sequence @@ l and Unevaluated @@ l of a list, a sequence built, a
   variable of a sequence type, or an application of a declared constant or a variable that gives one; anything else an
   element, elaborated already where it was elaborated to tell *)
variadicPiece[syntaxApplication[syntaxSymbol[HoldComplete[Apply]], {syntaxSymbol[HoldComplete[Sequence] | HoldComplete[Unevaluated]], list_}]] :=
	splicedPiece[syntaxApplication[syntaxString["sequenceOfList"], {list}]]
(* Unevaluated of one expression is that one argument, as the Wolfram Language passes it on: quoted where an expression
   is expected, an element anywhere else; Unevaluated of none or several, or of a sequence, is a sequence *)
variadicPiece[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], {element_}]] /; ! splicedPieceQ[element] := syntax
variadicPiece[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], _List]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxString["emptySequenceOf"]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxApplication[syntaxString["sequenceOfPrepend"], {_, _}]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxApplication[syntaxString["sequenceOfList"], {_}]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {sequence_, _}]] /; splicedPieceQ[sequence] := splicedPiece[syntax]
variadicPiece[syntax : syntaxApplication[syntaxString["sequenceOfJoin"], {_, _}]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxSymbol[held_]] /; KeyExistsQ[$elaborationScope, held] && variadicTypeQ[Last[$elaborationScope[held]]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxElaborated[elaborated_, _]] /; variadicTypeQ[Last[elaborated]] := splicedPiece[syntax]
variadicPiece[syntax : syntaxApplication[head_, _List]] /; sequenceResultQ[head] := splicedPiece[syntaxElaborated[elaborateSyntax[syntax, None], syntax]]
variadicPiece[element_] := element

(* a head whose type ends in a sequence's, so that its application gives one: a variable, or a constant with one meaning *)
sequenceResultQ[syntaxSymbol[held_]] /; KeyExistsQ[$elaborationScope, held] := sequenceCodomainQ[instantiateMetavariables[Last[$elaborationScope[held]]]]
sequenceResultQ[syntaxString[name_]] /; KeyExistsQ[$elaborationScope, HoldComplete[name]] := sequenceCodomainQ[instantiateMetavariables[Last[$elaborationScope[HoldComplete[name]]]]]
sequenceResultQ[syntax : syntaxSymbol[_] | syntaxString[_]] /; declaredConstantSyntaxQ[syntax] && ! overloadedNameQ[$elaborationEnvironment, constantNameOfSyntax[syntax]] :=
	sequenceCodomainQ[constantStatementRecord[$elaborationEnvironment, constantNameOfSyntax[syntax]]["Type"]]
sequenceResultQ[_] := False

sequenceCodomainQ[dependentFunctionType[_, _, codomain_, _]] := sequenceCodomainQ[codomain]
sequenceCodomainQ[type_] := MatchQ[type, application[constantReference[HoldComplete["sequenceOf"], _], _]]

splicedPieceQ[syntax_] := MatchQ[variadicPiece[syntax], _splicedPiece]

typeListOfExpressionsQ[type_] := MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	application[constantReference[HoldComplete[List], _], constantReference[HoldComplete[Expressions], {}]]
]

(* a type is expected: a universe *)
typeExpectedQ[None] := False
typeExpectedQ[expected_] := MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], universeSort[_]]

listTypeQ[type_] := MatchQ[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	application[constantReference[HoldComplete[List], _], _]
]

(* Sequence[a, b, ...] is "sequencePrepend" over "emptySequence", as a list is Prepend over {}; a Sequence among
   the elements is spliced, as the Wolfram Language splices it *)
sequenceLiteralSyntax[elements_List] := Fold[
	Function[{rest, element}, syntaxApplication[syntaxString["sequencePrepend"], {element, rest}]],
	syntaxString["emptySequence"],
	Reverse[splicedSequenceElements[elements]]
]

splicedSequenceElements[elements_List] := Catenate[Replace[elements, {
	syntaxApplication[syntaxSymbol[HoldComplete[Sequence]], inner_List] :> splicedSequenceElements[inner],
	element_ :> {element}
}, {1}]]

(* the expected type unified, if it can be, with the type after the arguments, where that type does not
   depend on them; the instances waiting whose types it determines are found *)
propagateExpectedType[functionType_, count_Integer, expected_] := With[{result = typeAfterArguments[functionType, count]},
	If[ result =!= None && looseBoundRange[result] == 0,
		attemptOrRestore[unify[result, expected]];
		synthesizePendingInstances[False]
	]
]

(* the type after count explicit binders and the implicit binders around them, or None *)
typeAfterArguments[dependentFunctionType[_, _, codomain_, binder_], count_Integer] /; ! explicitBinderQ[binder] := typeAfterArguments[codomain, count]
typeAfterArguments[dependentFunctionType[_, _, codomain_, _], count_Integer] /; count > 0 := typeAfterArguments[codomain, count - 1]
typeAfterArguments[type_, 0] := type
typeAfterArguments[_, _Integer] := None

finishApplication[{term_, type_, {}}, _] := (
	synthesizePendingInstances[False];
	{term, type}
)
finishApplication[{term_, type_, postponed_List}, expected_] := (
	If[expected =!= None, attemptOrRestore[unify[type, expected]]];
	Scan[
		Function[pending, With[{placeholder = First[pending], syntax = Last[pending]},
			If[ ! unify[placeholder, checkAgainst[syntax, instantiateMetavariables[$metavariableTypes[First[placeholder]]]]],
				elaborationFailure["`1` is not the argument the expected type of the application requires.", syntax]
			]
		]],
		postponed
	];
	synthesizePendingInstances[False];
	{term, type}
)

(* an unsolved metavariable applied to arguments *)
flexibleTypeQ[type_] := With[{spine = applicationSpine[instantiateMetavariables[type]]},
	unassignedMetavariableQ[First[spine]] && Last[spine] =!= {}
]

(* a natural literal whose type is an unsolved metavariable itself *)
undecidedLiteralQ[syntaxInteger[n_Integer], type_] := n >= 0 && unassignedMetavariableQ[instantiateMetavariables[type]]
undecidedLiteralQ[_, _] := False

(* a type that is an unsolved metavariable itself, which an explicit binder among the count after it has too, as the two
   branches of If have the type A *)
sharedTypeQ[domain_, codomain_, count_Integer] := With[{type = instantiateMetavariables[domain]},
	unassignedMetavariableQ[type] && laterBinderTypeQ[codomain, type, count]
]
laterBinderTypeQ[dependentFunctionType[_, _, codomain_, binder_], type_, count_Integer] /; ! explicitBinderQ[binder] := laterBinderTypeQ[codomain, type, count]
laterBinderTypeQ[dependentFunctionType[_, domain_, codomain_, _], type_, count_Integer] /; count > 0 :=
	instantiateMetavariables[domain] === type || laterBinderTypeQ[codomain, type, count - 1]
laterBinderTypeQ[_, _, _] := False

(* an argument checked against the type of its binder; in the elaboration in order of withWaitingArguments, a type that
   the argument decides and a later argument has too is noted, and an argument that fails a type an earlier one decided
   so asks for the elaboration once more, in which the earlier one waits *)
checkedArgument[syntax_, domain_, codomain_, written_, count_Integer] /; $argumentDecided === False := (
	If[ sharedTypeQ[domain, codomain, count], $typesDecided = Append[$typesDecided, instantiateMetavariables[domain]]];
	Catch[checkAgainst[syntax, domain], $kernelFailureTag, Function[{failure, tag},
		If[ MemberQ[$typesDecided, writtenDomain[written]], $argumentDecided = True];
		throwFailure[failure]
	]]
)
checkedArgument[syntax_, domain_, _, _, _] := checkAgainst[syntax, domain]

(* the type of the first binder of a type as it is written, before the metavariables in it are instantiated *)
writtenDomain[dependentFunctionType[_, domain_, _, _]] := domain
writtenDomain[_] := None

(* a term whose type does not unify with the one expected is coerced, if a chain of coercions applies; a path
   is a function of the interval *)
(* a string that names a constant, where a string is expected and the constant does not fit, is the string: Typed["zero",
   Strings] is the text "zero", as Typed["hello", Strings] is "hello"; the constant tried first is undone, with what it
   left waiting *)
checkAgainst[syntax : syntaxString[text_String], expected_] /; namedStringQ[text] && stringsTypeQ[expected] := Replace[
	tried[With[{result = elaborateSyntax[syntax, expected]},
		If[ attemptOrRestore[unify[Last[result], expected]], First[result], kernelFailure["NamedStringUnfit", "`1` names a constant that is no string.", {text}]]
	]],
	_Failure :> First[elaborateSyntax[stringLiteralSyntax[text], expected]]
]

rationalLiteralQ[syntaxInteger[_Integer]] := True
rationalLiteralQ[syntaxApplication[syntaxSymbol[HoldComplete[Times]], {
	syntaxInteger[_Integer], syntaxApplication[syntaxSymbol[HoldComplete[Power]], {syntaxInteger[_Integer?Positive], syntaxInteger[-1]}]
}]] := True
rationalLiteralQ[_] := False

(* A fraction is a product in the surface syntax. Read it at the base before
   elaborating multiplication and the inverse. A failed trial restores the
   ordinary check and its diagnostic. *)
checkAgainst[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Times]], {_, _}], expected_] /;
	TrueQ[$coercions] && expected =!= None && rationalLiteralQ[syntax] && knownTypeQ[expected] &&
	MatchQ[subtypeParts[expected], {constantReference[HoldComplete[Rationals], {}], _}] :=
	With[{result = tried[checkAgainst[syntaxApplication[syntaxString["subtype"], {syntax, $decidedProofSyntax}], expected]]},
		result /; ! FailureQ[result]
	]

checkAgainst[syntax_, expected_] := With[{result = elaborateSyntax[syntax, expected]},
	With[{term = If[attemptOrRestore[unify[Last[result], expected] || pathAsFunctionQ[Last[result], expected]], First[result], coercedOrFail[result, expected, syntax]]},
		synthesizePendingInstances[False];
		If[term =!= First[result], retraced[syntax, {term, expected}]];
		term
	]
]

(* a number, a string or a name coerced shows as itself, and has the type it is coerced to, as 1 where an expression is
   expected; an application keeps the constant at its head *)
retraced[syntax : (_syntaxInteger | _syntaxString | _syntaxOther | _syntaxSymbol), result_] /; AssociationQ[$elaborationTrace] && KeyExistsQ[$elaborationTrace, syntax] :=
	($elaborationTrace[syntax] = Append[Most[$elaborationTrace[syntax]], result])
retraced[_, _] := Null

coercedOrFail[{term_, type_}, expected_, syntax_] := Replace[coercedOrNone[{term, type}, expected, syntax], None :> (
	unifyOrFail[type, expected, syntax];
	term
)]

(* the term coerced to the type expected, or None *)
coercedOrNone[{term_, type_}, expected_, syntax_] := If[$coercions,
	Replace[subtypeCoerced[term, type, expected, syntax], None :> coercedFromBase[term, type, expected]],
	None
]
coercedFromBase[term_, type_, expected_] := Replace[injected[term, type, expected], None :> coercedTerm[term, type, expected]]

(* a function's body whose type does not unify with the one expected is coerced to it, as an argument is *)
coercedBody[result_, None, _] := result
coercedBody[result : {_, type_}, expected_, syntax_] := If[attemptOrRestore[unify[type, expected]],
	result,
	Replace[coercedOrNone[result, expected, syntax], {None -> result, coerced_ :> {coerced, expected}}]
]

(* Construct[f, a, ...]: each argument fills the next binder, implicit or not, and nothing is filled in *)
applyExplicitly[{function_, functionType_}, {}, _] := {function, functionType}
applyExplicitly[{function_, functionType_}, {argument_, rest___}, headSyntax_] := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[functionType]],
	{
		dependentFunctionType[_, domain_, codomain_, _] :> With[{value = checkAgainst[argument, domain]},
			applyExplicitly[{application[function, value], instantiateBoundVariable[codomain, value]}, {rest}, headSyntax]
		],
		pathType_ /; asIntervalFunction[pathType] =!= pathType :> applyExplicitly[{function, asIntervalFunction[pathType]}, {argument, rest}, headSyntax],
		_ :> elaborationFailure[$tooManyArguments, headSyntax]
	}
]

(* t[[i]]: the field i of t, whose type must be a structure; t[["name"]] and t["name"]: the field that the structure's
   constructor names name, or the element of a subtype by the name of its predicate's variable *)
elaborateProjection[structureSyntax_, part_] := With[{elaborated = elaborateSyntax[structureSyntax, None]},
	With[
		{
			structure = Replace[
				structureOfType[Last[elaborated]],
				None :> elaborationFailure["The type of `1` is not a structure, so it has no fields.", structureSyntax]
			]
		},
		projectedPart[structure, partIndex[structure, Last[elaborated], part, structureSyntax], First[elaborated]]
	]
]

(* the structure a type is an instance of, the name of an inductive type with one constructor, or None *)
structureOfType[type_] := Replace[
	First @ applicationSpine[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]]],
	{constantReference[name_, _] /; structureLikeQ[$elaborationEnvironment, name] :> name, _ :> None}
]

(* the index of a part written by its index or by its name; a name no part has is a failure that lists the names *)
partIndex[_, _, index_Integer, _] := index
partIndex[structure_, type_, name_String, structureSyntax_] := Replace[
	namedPartIndex[$elaborationEnvironment, $elaborationContext, structure, instantiateMetavariables[type], name],
	None :> kernelFailure[
		"ElaborationFailed",
		"`1` has no part named `2`: the parts of `3` with a name are `4`, and any part is read by its index, as `1`[[1]].",
		{HoldForm @@ heldFromSyntax[structureSyntax], name, HoldForm @@ structure, DeleteCases[structurePartNames[$elaborationEnvironment, structure], None]}
	]
]

namedPartApplicationQ[type_, {syntaxString[_String], ___}] := structureOfType[type] =!= None
namedPartApplicationQ[_, _] := False

(* the solutions found so far go in first: the kernel infers the projection's type, and would see a
   solved universe level metavariable as an unknown *)
projectedPart[structure_, index_Integer, term_] := With[{projected = Construct[projection, structure, index - 1, instantiateMetavariables[term]]},
	{projected, inferType[$elaborationEnvironment, $elaborationContext, projected]}
]


(* ::Subsection:: *)
(*Binders*)


(* Opens binders one by one, each type elaborated in the context the earlier binders made. A bare
   symbol takes its type from the expected function type. *)
openBinders[binders_List, expected_] := Fold[openBinder, <|"Context" -> $elaborationContext, "Scope" -> $elaborationScope, "Ids" -> {}, "Expected" -> expected|>, binders]

openBinder[state_Association, binder_] := Block[{$elaborationContext = state["Context"], $elaborationScope = state["Scope"]},
	With[{parsed = parseBinder[binder]},
		With[
			{
				id = freshFreeVariable[],
				(* with the solutions found while elaborating it: the kernel, inferring types in this context,
				   would not see that a universe level metavariable in it is solved *)
				type = instantiateMetavariables[Replace[parsed["Type"], {None :> expectedDomain[state["Expected"], binder], typeSyntax_ :> elaborateTypeSyntax[typeSyntax]}]]
			},
			<|
				"Context" -> extendContext[state["Context"], id, parsed["Name"], type, expectedQuantityBinder[parsed, state["Expected"]]],
				"Scope" -> Append[state["Scope"], parsed["Name"] -> {freeVariable[id], type}],
				"Ids" -> Append[state["Ids"], id],
				"Expected" -> expectedBody[state["Expected"], id]
			|>
		]
	]
]

(* "Quantity" is the quantity written, Typed[x, type, quantity], or Automatic *)
parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {syntaxSymbol[name_], type_}]] := <|"Name" -> name, "Type" -> type, "Binder" -> "Explicit", "Quantity" -> Automatic|>
parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {syntaxString[name_], type_}]] := <|"Name" -> HoldComplete[name], "Type" -> type, "Binder" -> "Explicit", "Quantity" -> Automatic|>
parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {name_, type_, quantity_}]] :=
	withQuantity[parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {name, type}]], quantity]
parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[Annotation]], {binder_, syntaxString[kind : "Implicit" | "StrictImplicit" | "InstanceImplicit"]}]] :=
	withKind[parseBinder[binder], kind]
parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[TypedImplicit]], {name_}]] := withKind[parseBinder[name], "Implicit"]
parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[TypedImplicit]], {arguments__}]] /; Length[{arguments}] <= 3 :=
	withKind[parseBinder[syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {arguments}]], "Implicit"]
parseBinder[syntaxSymbol[name_]] := <|"Name" -> name, "Type" -> None, "Binder" -> "Explicit", "Quantity" -> Automatic|>
parseBinder[syntaxString[name_]] := <|"Name" -> HoldComplete[name], "Type" -> None, "Binder" -> "Explicit", "Quantity" -> Automatic|>
parseBinder[other_] := elaborationFailure["`1` is not a binder: write Typed[x, type] or TypedImplicit[x, type].", other]

withKind[parsed_, kind_String] := Append[parsed, "Binder" -> quantifiedBinder[kind, binderQuantity[parsed["Binder"]]]]

withQuantity[parsed_, quantitySyntax_] := With[{quantity = parsedQuantity[quantitySyntax]},
	Join[parsed, <|"Binder" -> quantifiedBinder[binderKind[parsed["Binder"]], quantity], "Quantity" -> quantity|>]
]

parsedQuantity[syntaxInteger[quantity : 0 | 1]] := quantity
parsedQuantity[syntaxSymbol[HoldComplete[Infinity]]] := Infinity
parsedQuantity[syntaxApplication[syntaxSymbol[HoldComplete[DirectedInfinity]], {syntaxInteger[1]}]] := Infinity
parsedQuantity[other_] := elaborationFailure["`1` is not a quantity: the quantity of a binder is 0, 1 or Infinity.", other]

(* a binder written without a quantity takes the one the expected function type gives its variable *)
expectedQuantityBinder[parsed_, expected_] := If[ parsed["Quantity"] === Automatic && expected =!= None,
	Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], {
		dependentFunctionType[_, _, _, binder_] :> quantifiedBinder[binderKind[parsed["Binder"]], binderQuantity[binder]],
		_ :> parsed["Binder"]
	}],
	parsed["Binder"]
]

(* a variable written without a type takes the domain of the function type expected, or else a type to be
   found from how the body uses it, by unification *)
expectedDomain[expected_, binder_] := Replace[
	If[expected === None, None, asIntervalFunction[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]]]],
	{
		(* with its redexes reduced, as the motive of a recursor applied to a constructor's arguments, so that the binder
		   reads as the type it is *)
		dependentFunctionType[_, domain_, _, _] :> betaNormalize[domain],
		_ :> binderTypeMetavariable[binder]
	}
]

binderTypeMetavariable[binder_] := Block[{binderType = newMetavariable[universeSort[newLevelMetavariable[]]]},
	$binderTypes[First[binderType]] = binder;
	binderType
]

expectedBody[None, _] := None
expectedBody[expected_, id_] := Replace[
	asIntervalFunction[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]]],
	{dependentFunctionType[_, _, codomain_, _] :> instantiateBoundVariable[codomain, freeVariable[id]], _ :> None}
]

(* The body's type is unified with its expected type inside the binders, before the function is closed:
   an implicit argument of the body solved by the expected type is then solved in terms of the bound
   variables, and abstracted with them, instead of naming a variable outside its binder. *)
elaborateFunction[binders_List, body_, expected_] := With[{start = Length[$pendingOverloads], instancesStart = Length[$pendingInstances], opened = openBinders[binders, expected]},
	Block[{$elaborationContext = opened["Context"], $elaborationScope = opened["Scope"]},
		With[{result = coercedBody[elaborateSyntax[body, opened["Expected"]], opened["Expected"], body]},
			(* an overloaded name inside may mention the bound variables, so it is decided before they go out of scope, and
			   so is an instance of a class with a default, as FromString's *)
			resolvePendingOverloads[start, True];
			defaultPendingInstances[instancesStart];
			resolveScopedInstances[instancesStart, opened["Ids"]];
			liftMetavariables[opened["Ids"], {result, boundVariableTypes[opened["Ids"]]}];
			lambdaWithType[instantiateContext[$elaborationContext], opened["Ids"], instantiateMetavariables[First[result]], instantiateMetavariables[Last[result]]]
		]
	]
]

(* the binders "#1", ..., "#n" of a pure function: n the arguments the type expected takes, or the highest slot of its
   body, outside the pure functions inside it, whichever is more, and at least one *)
slotBinders[body_, expected_] := Function[k, syntaxString["#" <> IntegerString[k]]] /@ Range[Max[1, explicitArity[expected], highestSlot[body]]]

highestSlot[syntaxApplication[syntaxSymbol[HoldComplete[Slot]], {syntaxInteger[k_Integer]}]] := k
highestSlot[syntaxSymbol[HoldComplete[Slot]]] := 1
highestSlot[syntaxApplication[syntaxSymbol[HoldComplete[Function]], {_}]] := 0
highestSlot[syntaxApplication[head_, arguments_List]] := Max[0, highestSlot[head], highestSlot /@ arguments]
highestSlot[_] := 0

(* the body with each slot #k its binder "#k" *)
slotted[syntaxApplication[syntaxSymbol[HoldComplete[Slot]], {syntaxInteger[k_Integer]}]] := syntaxString["#" <> IntegerString[k]]
slotted[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Function]], {_}]] := syntax
slotted[syntaxApplication[head_, arguments_List]] := syntaxApplication[slotted[head], slotted /@ arguments]
slotted[syntax_] := syntax

variableSyntaxQ[syntaxSymbol[held_]] := KeyExistsQ[$elaborationScope, held]
variableSyntaxQ[syntaxString[name_]] := KeyExistsQ[$elaborationScope, HoldComplete[name]]
variableSyntaxQ[_] := False

(* on in a test run that sets the environment variable TYPETHEORY_CHECK_QUERIES to "True": each elaboration ends by
   checking that the kernel's caches it kept remember no term with a metavariable *)
$checkQueryAssignments = Environment["TYPETHEORY_CHECK_QUERIES"] === "True"
$queryAssignmentChanges = 0

(* the explicit arguments a function type takes, 0 for None or any other type *)
explicitArity[None] := 0
explicitArity[type_] := Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]], {
	dependentFunctionType[_, _, codomain_, binder_] :> If[explicitBinderQ[binder], 1, 0] + codomainArity[codomain],
	_ -> 0
}]
codomainArity[dependentFunctionType[_, _, codomain_, binder_]] := If[explicitBinderQ[binder], 1, 0] + codomainArity[codomain]
codomainArity[_] := 0

(* {function, type}: in cubical type theory a function of the interval is a path between its values at the
   endpoints, as the kernel types it *)
lambdaWithType[context_, ids_List, term_, type_] := If[ ! cubicalElaborationQ[] || NoneTrue[ids, Function[id, intervalTypeQ[$elaborationEnvironment, context[id]["Type"]]]],
	{makeLambda[context, ids, term], makeDependentFunctionType[context, ids, type]},
	Fold[
		Function[{accumulated, id}, With[{function = makeLambda[context, {id}, First[accumulated]]},
			{function, Replace[intervalLambdaType[$elaborationEnvironment, context, id, context[id]["Name"], context[id]["Type"], abstractFreeVariable[First[accumulated], id], Last[accumulated]], {
				None :> makeDependentFunctionType[context, {id}, Last[accumulated]],
				pathType_ :> betaNormalize[pathType]
			}]}
		]],
		{term, type},
		Reverse[ids]
	]
]

elaborateForAll[binders_List, body_] := With[{start = Length[$pendingOverloads], instancesStart = Length[$pendingInstances], opened = openBinders[binders, None], outerContext = $elaborationContext},
	With[
		{
			term = Block[{$elaborationContext = opened["Context"], $elaborationScope = opened["Scope"]},
				With[{bodyType = elaborateTypeSyntax[body]},
					resolvePendingOverloads[start, True];
					resolveScopedInstances[instancesStart, opened["Ids"]];
					liftMetavariables[opened["Ids"], {bodyType, boundVariableTypes[opened["Ids"]]}];
					makeDependentFunctionType[instantiateContext[$elaborationContext], opened["Ids"], instantiateMetavariables[bodyType]]
				]
			]
		},
		{term, inferType[$elaborationEnvironment, outerContext, term]}
	]
]

(* A -> B: the result does not depend on the argument, so B is elaborated outside the binder *)
elaborateArrow[domains_List, codomain_] := With[
	{term = Fold[
		Function[{accumulated, domain}, dependentFunctionType[HoldComplete[\[FormalX]], domain, accumulated, "Explicit"]],
		elaborateTypeSyntax[codomain],
		Reverse[elaborateTypeSyntax /@ domains]
	]},
	{term, inferType[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[term]]}
]

elaborateTypeSyntax[syntax_] := With[{result = elaborateSyntax[syntax, universeSort[newLevelMetavariable[]]]},
	Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[Last[result]]], {
		_universeSort :> First[result],
		(* the interval, which only a function or a path may take; the kernel refuses it anywhere else *)
		_intervalUniverse :> First[result],
		_metavariable :> (unify[Last[result], universeSort[newLevelMetavariable[]]]; First[result]),
		_ :> elaborationFailure["`1` is not a type.", syntax]
	}]
]

elaborateAscription[term_, type_] := With[{elaboratedType = elaborateTypeSyntax[type]},
	{checkAgainst[term, elaboratedType], elaboratedType}
]

elaborateWith[{}, body_, expected_] := elaborateSyntax[body, expected]
elaborateWith[{syntaxApplication[syntaxSymbol[HoldComplete[Set]], {syntaxString[name_], value_}], rest___}, body_, expected_] :=
	elaborateWith[{syntaxApplication[syntaxSymbol[HoldComplete[Set]], {syntaxSymbol[HoldComplete[name]], value}], rest}, body, expected]
elaborateWith[{syntaxApplication[syntaxSymbol[HoldComplete[Set]], {syntaxSymbol[name_], value_}], rest___}, body_, expected_] :=
	With[{definition = elaborateSyntax[value, None]},
		Block[{$elaborationScope = Append[$elaborationScope, name -> definition]},
			elaborateWith[{rest}, body, expected]
		]
	]
elaborateWith[{other_, ___}, _, _] := elaborationFailure["`1` is not a binding: write With[{x = value}, body].", other]


(* ::Subsection:: *)
(*Overloaded names*)


(* Private symbols distinguish checked definitions of the same public operation. The first meaning keeps the
   public symbol. This table sets the order for elaboration. A lookup by head uses declaration order instead. *)
$arithmeticFamilies = <|
	(* the functions of elementary number theory, where TypeTheoryEnvironment["NumberTheory"] declares them *)
	HoldComplete[Divisible] -> {HoldComplete[Divisible], HoldComplete[integerDivisible]},
	HoldComplete[GCD] -> {HoldComplete[GCD], HoldComplete[integerGCD]},
	HoldComplete[PrimeQ] -> {HoldComplete[PrimeQ], HoldComplete[integerPrime]},
	HoldComplete[PowerMod] -> {HoldComplete[PowerMod], HoldComplete[integerPowerMod]},
	(* the sequences and, with a second argument, the polynomials, Fibonacci[n, x] and LucasL[n, x] *)
	HoldComplete[Fibonacci] -> {HoldComplete[Fibonacci], HoldComplete[fibonacciPolynomial], HoldComplete[integerFibonacci]},
	HoldComplete[LucasL] -> {HoldComplete[LucasL], HoldComplete[lucasPolynomial], HoldComplete[integerLucasL]},
	(* the forms of other arities, or of integers, of more functions of number theory *)
	HoldComplete[BellB] -> {HoldComplete[BellB], HoldComplete[bellPolynomial]},
	HoldComplete[CoprimeQ] -> {HoldComplete[CoprimeQ], HoldComplete[integerCoprime]},
	HoldComplete[PrimitiveRoot] -> {HoldComplete[PrimitiveRoot], HoldComplete[primitiveRootFrom]},
	HoldComplete[NextPrime] -> {HoldComplete[NextPrime], HoldComplete[nextPrimeByCount], HoldComplete[integerNextPrime], HoldComplete[integerNextPrimeByCount]},
	HoldComplete[NumberDigit] -> {HoldComplete[NumberDigit], HoldComplete[numberDigitInBase], HoldComplete[integerNumberDigit], HoldComplete[integerNumberDigitInBase]},
	HoldComplete[IntegerReverse] -> {HoldComplete[IntegerReverse], HoldComplete[integerReverseInBase], HoldComplete[integerReversePadded], HoldComplete[integerReverseOfInteger], HoldComplete[integerReverseInBaseOfInteger], HoldComplete[integerReversePaddedOfInteger]},
	HoldComplete[PolygonalNumber] -> {HoldComplete[PolygonalNumber], HoldComplete[polygonalNumberOfSides]},
	HoldComplete[BitShiftLeft] -> {HoldComplete[BitShiftLeft], HoldComplete[bitShiftLeftOnce], HoldComplete[integerBitShiftLeft], HoldComplete[integerBitShiftLeftOnce]},
	HoldComplete[BitShiftRight] -> {HoldComplete[BitShiftRight], HoldComplete[bitShiftRightOnce], HoldComplete[integerBitShiftRight], HoldComplete[integerBitShiftRightOnce]},
	(* the forms of other arities, or of integers, of the functions of number theory whose values are lists, DigitCount
	   of one or two arguments the counts of every digit where of three it counts one *)
	HoldComplete[IntegerDigits] -> {HoldComplete[IntegerDigits], HoldComplete[integerDigitsInBase], HoldComplete[integerDigitsPadded], HoldComplete[integerDigitsOfInteger], HoldComplete[integerDigitsInBaseOfInteger], HoldComplete[integerDigitsPaddedOfInteger]},
	HoldComplete[FromDigits] -> {HoldComplete[FromDigits], HoldComplete[fromDigitsInBase], HoldComplete[integerFromDigits], HoldComplete[integerFromDigitsInBase]},
	HoldComplete[DigitCount] -> {HoldComplete[DigitCount], HoldComplete[digitCounts], HoldComplete[digitCountsInBase], HoldComplete[integerDigitCount], HoldComplete[integerDigitCounts], HoldComplete[integerDigitCountsInBase]},
	HoldComplete[DivisorSum] -> {HoldComplete[DivisorSum], HoldComplete[integerDivisorSum]},
	HoldComplete[QuotientRemainder] -> {HoldComplete[QuotientRemainder], HoldComplete[integerQuotientRemainder]},
	HoldComplete[IntegerPartitions] -> {HoldComplete[IntegerPartitions], HoldComplete[integerPartitionsAtMost], HoldComplete[integerPartitionsOfInteger], HoldComplete[integerPartitionsAtMostOfInteger]},
	(* and of those whose values are rationals, the harmonic numbers of an order, the Bernoulli polynomials, the k-th
	   fraction of a Farey sequence, and the decomposition of an integer *)
	HoldComplete[HarmonicNumber] -> {HoldComplete[HarmonicNumber], HoldComplete[harmonicNumberOfOrder]},
	HoldComplete[BernoulliB] -> {HoldComplete[BernoulliB], HoldComplete[bernoulliPolynomial]},
	HoldComplete[FareySequence] -> {HoldComplete[FareySequence], HoldComplete[fareyElement]},
	HoldComplete[NumberDecompose] -> {HoldComplete[NumberDecompose], HoldComplete[integerNumberDecompose], HoldComplete[rationalNumberDecompose]},
	(* and the first terms of a continued fraction *)
	HoldComplete[ContinuedFraction] -> {HoldComplete[ContinuedFraction], HoldComplete[continuedFractionUpTo]},
	(* the meanings for integers of the functions of number theory that are not overloaded otherwise *)
	HoldComplete[LCM] -> {HoldComplete[LCM], HoldComplete[integerLCM]},
	HoldComplete[EulerPhi] -> {HoldComplete[EulerPhi], HoldComplete[integerEulerPhi]},
	HoldComplete[CarmichaelLambda] -> {HoldComplete[CarmichaelLambda], HoldComplete[integerCarmichaelLambda]},
	HoldComplete[PrimeNu] -> {HoldComplete[PrimeNu], HoldComplete[integerPrimeNu]},
	HoldComplete[PrimeOmega] -> {HoldComplete[PrimeOmega], HoldComplete[integerPrimeOmega]},
	HoldComplete[MoebiusMu] -> {HoldComplete[MoebiusMu], HoldComplete[integerMoebiusMu]},
	HoldComplete[LiouvilleLambda] -> {HoldComplete[LiouvilleLambda], HoldComplete[integerLiouvilleLambda]},
	HoldComplete[ThueMorse] -> {HoldComplete[ThueMorse], HoldComplete[integerThueMorse]},
	HoldComplete[DivisorSigma] -> {HoldComplete[DivisorSigma], HoldComplete[integerDivisorSigma]},
	HoldComplete[IntegerExponent] -> {HoldComplete[IntegerExponent], HoldComplete[integerExponentOfInteger]},
	HoldComplete[IntegerLength] -> {HoldComplete[IntegerLength], HoldComplete[integerLengthOfInteger]},
	HoldComplete[Divisors] -> {HoldComplete[Divisors], HoldComplete[integerDivisors]},
	HoldComplete[PrimitiveRootList] -> {HoldComplete[PrimitiveRootList], HoldComplete[integerPrimitiveRootList]},
	HoldComplete[SquareFreeQ] -> {HoldComplete[SquareFreeQ], HoldComplete[integerSquareFree]},
	HoldComplete[PrimePowerQ] -> {HoldComplete[PrimePowerQ], HoldComplete[integerPrimePower]},
	HoldComplete[CompositeQ] -> {HoldComplete[CompositeQ], HoldComplete[integerComposite]},
	HoldComplete[MersennePrimeExponentQ] -> {HoldComplete[MersennePrimeExponentQ], HoldComplete[integerMersennePrimeExponent]},
	HoldComplete[PrimePi] -> {HoldComplete[PrimePi], HoldComplete[integerPrimePi]},
	HoldComplete[PartitionsP] -> {HoldComplete[PartitionsP], HoldComplete[integerPartitionsP]},
	HoldComplete[PartitionsQ] -> {HoldComplete[PartitionsQ], HoldComplete[integerPartitionsQ]},
	HoldComplete[SquaresR] -> {HoldComplete[SquaresR], HoldComplete[integerSquaresR]},
	HoldComplete[RamanujanTau] -> {HoldComplete[RamanujanTau], HoldComplete[integerRamanujanTau]},
	HoldComplete[PowersRepresentations] -> {HoldComplete[PowersRepresentations], HoldComplete[integerPowersRepresentations]},
	HoldComplete[CatalanNumber] -> {HoldComplete[CatalanNumber], HoldComplete[integerCatalanNumber]},
	HoldComplete[Binomial] -> {HoldComplete[Binomial], HoldComplete[integerBinomial]},
	HoldComplete[FactorInteger] -> {HoldComplete[FactorInteger], HoldComplete[integerFactorization]},
	HoldComplete[BitLength] -> {HoldComplete[BitLength], HoldComplete[integerBitLength]},
	HoldComplete[BitAnd] -> {HoldComplete[BitAnd], HoldComplete[integerBitAnd]},
	HoldComplete[BitOr] -> {HoldComplete[BitOr], HoldComplete[integerBitOr]},
	HoldComplete[BitXor] -> {HoldComplete[BitXor], HoldComplete[integerBitXor]},
	HoldComplete[BitGet] -> {HoldComplete[BitGet], HoldComplete[integerBitGet]},
	HoldComplete[BitSet] -> {HoldComplete[BitSet], HoldComplete[integerBitSet]},
	HoldComplete[BitClear] -> {HoldComplete[BitClear], HoldComplete[integerBitClear]},
	HoldComplete[BitFlip] -> {HoldComplete[BitFlip], HoldComplete[integerBitFlip]},
	HoldComplete[DigitSum] -> {
		HoldComplete[DigitSum], HoldComplete[digitSumInBase], HoldComplete[digitSumOfDigits],
		HoldComplete[integerDigitSum], HoldComplete[integerDigitSumInBase], HoldComplete[integerDigitSumOfDigits]
	},
	HoldComplete[NumberExpand] -> {
		HoldComplete[NumberExpand], HoldComplete[numberExpandInBase], HoldComplete[numberExpandPadded],
		HoldComplete[integerNumberExpand], HoldComplete[integerNumberExpandInBase], HoldComplete[integerNumberExpandPadded],
		HoldComplete[rationalNumberExpand], HoldComplete[rationalNumberExpandInBase], HoldComplete[rationalNumberExpandPadded]
	},
	HoldComplete[Multinomial] -> {HoldComplete[Multinomial], HoldComplete[integerMultinomial]},
	HoldComplete[Abs] -> {HoldComplete[Abs], HoldComplete[integerAbs], HoldComplete[rationalAbs]},
	HoldComplete[Sign] -> {HoldComplete[Sign], HoldComplete[integerSign], HoldComplete[rationalSign]},
	HoldComplete[NumberCompose] -> {HoldComplete[NumberCompose], HoldComplete[integerNumberCompose]},
	HoldComplete[FactorialPower] -> {
		HoldComplete[FactorialPower], HoldComplete[integerFactorialPower], HoldComplete[integerFactorialPowerStep],
		HoldComplete[rationalFactorialPower], HoldComplete[rationalFactorialPowerStep]
	},
	HoldComplete[Hyperfactorial] -> {HoldComplete[Hyperfactorial], HoldComplete[integerHyperfactorial]},
	HoldComplete[PerfectNumberQ] -> {HoldComplete[PerfectNumberQ], HoldComplete[integerPerfectNumber]},
	HoldComplete[Convergents] -> {HoldComplete[Convergents], HoldComplete[convergentsOfIntegerTerms], HoldComplete[convergentsOfTerms], HoldComplete[convergentsUpTo]}
|>

$arithmeticOperations = Association @ Catenate @ KeyValueMap[
	Function[{operation, meanings}, Function[meaning, meaning -> operation] /@ Rest[meanings]],
	$arithmeticFamilies
]

(* each overloaded name, with the proposition it stands for first and the Boolean second, or the
   operation of the natural numbers, then the integers', then the rationals' *)
$overloadedNames = Join[$arithmeticFamilies, <|
	HoldComplete[True] -> {HoldComplete[True], HoldComplete["true"]},
	HoldComplete[False] -> {HoldComplete[False], HoldComplete["false"]},
	HoldComplete[Not] -> {HoldComplete[Not], HoldComplete["not"]},
	HoldComplete[And] -> {HoldComplete[And], HoldComplete["and"]},
	HoldComplete[Or] -> {HoldComplete[Or], HoldComplete["or"]},
	(* the operations on associations, where the prelude declares them, and the name's own meaning where one is declared,
	   as Length of lists, or the axiom TypeTheoryFormalize gives Lookup over expressions *)
	HoldComplete[Length] -> {HoldComplete[Length], HoldComplete["associationLength"], HoldComplete["arrayLength"], HoldComplete["matrixLength"]},
	HoldComplete[Lookup] -> {HoldComplete[Lookup], HoldComplete["associationLookup"]},
	HoldComplete[Keys] -> {HoldComplete[Keys], HoldComplete["associationKeys"]},
	HoldComplete[Values] -> {HoldComplete[Values], HoldComplete["associationValues"]},
	HoldComplete[KeyExistsQ] -> {HoldComplete[KeyExistsQ], HoldComplete["associationKeyExistsQ"]},
	HoldComplete[Plus] -> {HoldComplete[Plus], HoldComplete["integerAddition"], HoldComplete["rationalAddition"]},
	HoldComplete[Times] -> {HoldComplete[Times], HoldComplete["integerMultiplication"], HoldComplete["rationalMultiplication"]},
	HoldComplete[Subtract] -> {HoldComplete[Subtract], HoldComplete["integerSubtraction"], HoldComplete["rationalSubtraction"]},
	HoldComplete[Power] -> {HoldComplete[Power], HoldComplete["integerPower"], HoldComplete["rationalPower"]},
	HoldComplete[Quotient] -> {HoldComplete[Quotient], HoldComplete["integerQuotient"]},
	HoldComplete[Mod] -> {HoldComplete[Mod], HoldComplete["integerMod"]},
	HoldComplete[LessEqual] -> {HoldComplete[LessEqual], HoldComplete["integerLessEqual"], HoldComplete["rationalLessEqual"]},
	HoldComplete[Less] -> {HoldComplete[Less], HoldComplete["integerLess"], HoldComplete["rationalLess"]},
	HoldComplete[GreaterEqual] -> {HoldComplete[GreaterEqual], HoldComplete["integerGreaterEqual"], HoldComplete["rationalGreaterEqual"]},
	HoldComplete[Greater] -> {HoldComplete[Greater], HoldComplete["integerGreater"], HoldComplete["rationalGreater"]},
	HoldComplete[Prepend] -> {HoldComplete["Prepend"]},
	(* the operations on the packed arrays of TypeTheoryEnvironment["Machine"], where its library declares them: Length
	   above, and Partition, Take, Total, ConstantArray and Transpose, which name nothing elsewhere; Dimensions is a class *)
	HoldComplete[Partition] -> {HoldComplete["matrixOfPartition"]},
	HoldComplete[Take] -> {HoldComplete["arrayTake"]},
	HoldComplete[Total] -> {HoldComplete["arrayTotal"]},
	HoldComplete[ConstantArray] -> {HoldComplete["arrayConstant"]},
	HoldComplete[Transpose] -> {HoldComplete["arrayTranspose"]},
	HoldComplete[Minus] -> {HoldComplete["integerNegation"], HoldComplete["rationalNegation"]}
|>]

$builtInMeanings = DeleteDuplicates[Catenate[Values[$overloadedNames]]]

(* the operations of the natural numbers, which an environment with the integers overloads *)
$arithmeticNames = HoldComplete /@ Unevaluated[{Plus, Times, Subtract, Power, Quotient, Mod, PowerMod, Divisible, LessEqual, Less, GreaterEqual, Greater}]

(* the names that take their first meaning where nothing decides between them *)
$defaultedNames = Join[$arithmeticNames, HoldComplete /@ Unevaluated[{
	GCD, PrimeQ, Fibonacci, LucasL, BellB, CoprimeQ, PrimitiveRoot, NextPrime, NumberDigit, IntegerReverse,
	PolygonalNumber, BitShiftLeft, BitShiftRight, IntegerDigits, FromDigits, DigitCount, DivisorSum, QuotientRemainder,
	IntegerPartitions, HarmonicNumber, BernoulliB, FareySequence, NumberDecompose, ContinuedFraction, LCM, EulerPhi,
	CarmichaelLambda, PrimeNu, PrimeOmega, MoebiusMu, LiouvilleLambda, ThueMorse, DivisorSigma, IntegerExponent,
	IntegerLength, Divisors, PrimitiveRootList, SquareFreeQ, PrimePowerQ, CompositeQ, MersennePrimeExponentQ, PrimePi,
	PartitionsP, PartitionsQ, SquaresR, RamanujanTau, PowersRepresentations, CatalanNumber, Binomial, FactorInteger,
	BitLength, BitAnd, BitOr, BitXor, BitGet, BitSet, BitClear, BitFlip, DigitSum, NumberExpand, NumberCompose, FactorialPower,
	Hyperfactorial, PerfectNumberQ, Convergents, Multinomial, Abs, Sign, Length, Lookup, Keys, Values, KeyExistsQ
}]]

(* a name with several meanings declared, or with one where the name itself is no constant, as -x where
   only the integers are declared *)
(* the constant a name on its own stands for, as TypeTheoryType[Length] or TypeTheoryType[Transpose] asks: the one
   meaning of an overloaded name that has one, the first of a name elaboration defaults, as Length; True, the
   proposition or the Boolean, stays ambiguous *)
nameMeaning[environment_, name_HoldComplete] := With[{meanings = declaredMeanings[environment, name]}, Which[
	! overloadedNameQ[environment, name], name,
	Length[meanings] == 1 || MemberQ[$defaultedNames, name], First[meanings],
	True, Missing["Ambiguous"]
]]
nameMeaning[_, other_] := other

overloadedNameQ[environment_, name_HoldComplete] := With[{meanings = declaredMeanings[environment, name]},
	Length[meanings] > 1 || Length[meanings] == 1 && ! constantDeclaredQ[environment, name]
]

(* the meanings the paclet gives a name, then the constants declared with "Overloads" -> name *)
declaredMeanings[environment_, name_HoldComplete] := DeleteDuplicates @ Join[
	Select[Lookup[$overloadedNames, name, {}], Function[meaning, constantDeclaredQ[environment, meaning]]],
	overloadingConstants[environment, name]
]

elaborateOverloaded[name_HoldComplete, arguments_List, syntax_, expected_] := Replace[
	chosenMeaning[declaredMeanings[$elaborationEnvironment, name], arguments, expected],
	{
		meaning_HoldComplete :> elaborateMeaning[meaning, arguments, expected],
		None :> postponeOverload[name, arguments, syntax, expected]
	}
]

(* the meaning the expected type allows, or the one meaning that fits, or None if several fit; a meaning
   that fits without coercions is taken before one that needs them, so 2 + 3 adds natural numbers even
   where the integers could take them, and of the operations that fit with coercions the first, so an
   integer plus a natural number is an integer; if none fits, the first, whose elaboration then says why. Of meanings
   that take different numbers of explicit arguments, as Fibonacci[n] and Fibonacci[n, x], only those that take as many
   as the name is given are tried, since one given fewer is a function, which may fit as well *)
chosenMeaning[meanings : {_, __}, arguments_List, expected_] := chosenMeaningAmong[meaningsOfArity[meanings, arguments], arguments, expected]
chosenMeaning[{only_}, _, _] := only

meaningsOfArity::usage = "meaningsOfArity[meanings, arguments] gives the meanings that take as many explicit arguments as given, or all of them where none does or none is given."

meaningsOfArity[meanings_List, arguments_List] := With[
	{exact = Select[meanings, Function[meaning, meaningArity[meaning] === Length[arguments]]]},
	If[arguments === {} || exact === {}, meanings, exact]
]

meaningArity::usage = "meaningArity[meaning] gives the number of explicit arguments the type of a declared constant takes."

meaningArity[meaning_HoldComplete] := explicitBinderCount[constantStatementRecord[$elaborationEnvironment, meaning]["Type"]]

chosenMeaningAmong::usage = "chosenMeaningAmong[meanings, arguments, expected] gives the meaning the expected type or the arguments decide, or None."

chosenMeaningAmong[{only_}, _, _] := only
chosenMeaningAmong[meanings : {_, __}, arguments_List, expected_] := Replace[
	expectedMeaning[Select[meanings, Function[meaning, MemberQ[$builtInMeanings, meaning]]], arguments, expected],
	None :> Replace[Select[meanings, Function[meaning, Block[{$coercions = False}, meaningFitsQ[meaning, arguments, expected]]]], {
		{only_} :> only,
		{} :> Replace[Select[meanings, Function[meaning, meaningFitsQ[meaning, arguments, expected]]], {
			{only_} :> only,
			{} :> First[meanings],
			{first_, __} /; arithmeticMeaningsQ[meanings] :> first,
			_ :> None
		}],
		_ :> None
	}]
]

arithmeticMeaningsQ[meanings_List] := MemberQ[$arithmeticNames, First[meanings]] || MatchQ[meanings, {HoldComplete["integerNegation"], ___}]

(* a type or Prop is expected only of the proposition, and Booleans only of the Boolean; a connective
   with no arguments is a function, which the expected type does not decide this way *)
expectedMeaning[{proposition : HoldComplete[True | False | Not | And | Or], boolean_}, arguments_List, expected_] /; expected =!= None && (arguments =!= {} || MatchQ[proposition, HoldComplete[True | False]]) :=
	Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]], {
		_universeSort :> proposition,
		constantReference[HoldComplete[Booleans], {}] :> boolean,
		_ :> None
	}]
(* a natural number is expected only of the operation on natural numbers, an integer only of the one on
   integers, and a rational only of the one on rationals; a comparison is a proposition either way *)
expectedMeaning[{natural_, integer_, rational___}, _, expected_] /; expected =!= None && MemberQ[$arithmeticNames, natural] :=
	With[{type = instantiateMetavariables[expected]},
		Which[
			MatchQ[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, type], constantReference[HoldComplete[NonNegativeIntegers], {}]], natural,
			numberTypeQ[type, HoldComplete[Integers]], integer,
			MatchQ[{rational}, {_}] && numberTypeQ[type, HoldComplete[Rationals]], First[{rational}],
			True, None
		]
	]
(* a negation of an integer is expected to be an integer, and that of a rational a rational *)
expectedMeaning[{integer : HoldComplete["integerNegation"], rational___}, _, expected_] /; expected =!= None :=
	With[{type = instantiateMetavariables[expected]},
		Which[
			numberTypeQ[type, HoldComplete[Integers]], integer,
			MatchQ[{rational}, {_}] && numberTypeQ[type, HoldComplete[Rationals]], First[{rational}],
			True, None
		]
	]
expectedMeaning[_, _, _] := None

(* the type is the declared number type name, with no metavariable left to decide it; an elaborated type is not
   checked yet, so the type queries of the comparison check *)
numberTypeQ[type_, name_HoldComplete] := And[
	constantDeclaredQ[$elaborationEnvironment, name],
	unassignedFreeQ[type],
	withKernelCaches[definitionallyEqualQ[$elaborationEnvironment, $elaborationContext, type, constantReference[name, {}]]]
]

unassignedFreeQ[term_] := FreeQ[term, metavariable[id_] /; unassignedMetavariableQ[metavariable[id]]]

(* a trial, with the elaboration state restored after *)
meaningFitsQ[meaning_HoldComplete, arguments_List, expected_] := Block[
	{
		$metavariableAssignments = $metavariableAssignments,
		$levelAssignments = $levelAssignments,
		$metavariableTypes = $metavariableTypes,
		$metavariableContexts = $metavariableContexts,
		$pendingOverloads = $pendingOverloads,
		$pendingInstances = $pendingInstances,
		$elaborationTrace = $elaborationTrace
	},
	(* a trial that goes deeper than the kernel can recurse decides nothing, and the failure goes on, so that another
	   meaning is not chosen for it *)
	(* where coercions are allowed, a value that one coerces to the type expected fits, as an argument does, so that
	   x + GCD[x, 4] of an integer x adds integers, GCD of integers being a natural number *)
	Replace[Quiet @ catchKernelFailure[
		With[{result = elaborateMeaning[meaning, arguments, expected]},
			expected === None || unify[Last[result], expected] || coercedOrNone[result, expected, nameSyntax[meaning]] =!= None
		]
	], {exhausted : Failure["RecursionLimit", _] :> throwFailure[exhausted], result_ :> TrueQ[result]}]
]

(* the constant itself, applied to the arguments; a && b && c is a && (b && c) for propositions
   and (a && b) && c for Booleans *)
elaborateMeaning[meaning_HoldComplete, {}, _] := insertImplicitArguments[constantWithFreshLevels[meaning]]
elaborateMeaning[meaning : HoldComplete[head : And | Or], arguments_List, expected_] /; Length[arguments] > 2 :=
	applyArguments[constantWithFreshLevels[meaning], {First[arguments], rightFold[head, Rest[arguments]]}, nameSyntax[meaning], expected]
elaborateMeaning[meaning : HoldComplete["and" | "or"], arguments_List, expected_] /; Length[arguments] > 2 :=
	applyArguments[
		constantWithFreshLevels[meaning],
		{Fold[Function[{accumulated, next}, syntaxApplication[nameSyntax[meaning], {accumulated, next}]], First[arguments], Rest[Most[arguments]]], Last[arguments]},
		nameSyntax[meaning],
		expected
	]
elaborateMeaning[meaning_HoldComplete, arguments_List, expected_] := applyArguments[constantWithFreshLevels[meaning], arguments, nameSyntax[meaning], expected]

(* a name both meanings fit is a metavariable of the expected type until that type decides *)
postponeOverload[name_HoldComplete, arguments_List, syntax_, expected_] := With[
	{type = Replace[expected, None :> newMetavariable[universeSort[newLevelMetavariable[]]]]},
	With[{placeholder = newMetavariable[type]},
		AppendTo[$pendingOverloads, <|"Placeholder" -> placeholder, "Name" -> name, "Arguments" -> arguments, "Syntax" -> syntax|>];
		{placeholder, type}
	]
]

(* Decides the waiting names from position start + 1 on, one whose type now decides it at a time, since
   deciding one can decide others. With final, a name nothing decides is ambiguous. *)
resolvePendingOverloads[start_Integer, final_] := With[
	{
		decided = SelectFirst[
			Function[entry, {entry, chosenMeaning[declaredMeanings[$elaborationEnvironment, entry["Name"]], entry["Arguments"], pendingType[entry]]}] /@ Drop[$pendingOverloads, start],
			Function[pair, Last[pair] =!= None],
			None
		]
	},
	Which[
		decided =!= None,
			$pendingOverloads = DeleteCases[$pendingOverloads, First[decided], {1}, 1];
			decideOverload @@ decided;
			resolvePendingOverloads[start, final],
		(* an arithmetic operation nothing decides is that of the natural numbers, as a numeral nothing decides is a natural number, and an operation
		   on associations its first meaning, of lists or of expressions; where the first does not fit, the next that does, so that
		   NumberDecompose[-17, {5, 3, 1}], which the integers' and the rationals' meanings both fit, is the integers' *)
		final && Length[$pendingOverloads] > start && MemberQ[$defaultedNames, $pendingOverloads[[start + 1]]["Name"]],
			With[{entry = $pendingOverloads[[start + 1]]},
				$pendingOverloads = Delete[$pendingOverloads, start + 1];
				decideDefaultOverload[entry, meaningsOfArity[declaredMeanings[$elaborationEnvironment, entry["Name"]], entry["Arguments"]]];
				resolvePendingOverloads[start, final]
			],
		final && Length[$pendingOverloads] > start,
			ambiguityFailure[$pendingOverloads[[start + 1]]],
		True,
			Null
	]
]

pendingType[entry_Association] := instantiateMetavariables[$metavariableTypes[First[entry["Placeholder"]]]]

(* the value is coerced to the type its use expects where it has another, as an argument is, so that the natural
   DigitCount[n, 2, 1] is the integer EvenQ takes *)
decideOverload[entry_Association, meaning_HoldComplete] := With[{type = pendingType[entry]},
	With[{result = elaborateMeaning[meaning, entry["Arguments"], type]},
		With[{term = If[attemptOrRestore[unify[Last[result], type]], First[result], coercedOrFail[result, type, entry["Syntax"]]]},
			If[ ! unify[entry["Placeholder"], term],
				elaborationFailure["`1` is not the term its use requires.", entry["Syntax"]]
			]
		]
	]
]

decideDefaultOverload::usage = "decideDefaultOverload[entry, meanings] decides a waiting name by the first of its meanings that fits, or by the first, whose elaboration then says why."

(* the first meaning fits as a rule, and the others are tried only where it fails *)
decideDefaultOverload[entry_Association, meanings_List] := If[
	! AnyTrue[meanings, Function[meaning, ! FailureQ[tried[decideOverload[entry, meaning]]]]],
	decideOverload[entry, First[meanings]]
]

(* the Boolean meaning is named by a string, which says which of the two is meant where nothing else does *)
ambiguityFailure[entry_Association] := Which[
	entry["Arguments"] === {} && MatchQ[entry["Name"], HoldComplete[Not | And | Or]],
		kernelFailure[
			"Ambiguous",
			"`1` could be the operation on propositions or on Booleans here: write `2` for the one on Booleans, or give its type with Typed.",
			{HoldForm @@ entry["Name"], First[Last[$overloadedNames[entry["Name"]]]]}
		],
	entry["Arguments"] === {},
		kernelFailure[
			"Ambiguous",
			"`1` could be a proposition or a Boolean here: write `2` for the Boolean, or Typed[`1`, TypeUniverse[0]] for the proposition.",
			{HoldForm @@ entry["Name"], First[Last[$overloadedNames[entry["Name"]]]]}
		],
	True,
		kernelFailure[
			"Ambiguous",
			"`1` could be a proposition or a Boolean here: say which with Typed[`1`, TypeUniverse[0]] or Typed[`1`, Booleans].",
			{HoldForm @@ heldFromSyntax[entry["Syntax"]]}
		]
]

settleOverloads[term_] := (
	resolvePendingOverloads[0, True];
	synthesizePendingInstances[True];
	instantiateMetavariables[term]
)


(* ::Subsection:: *)
(*Instances*)


(* the argument of an implicit binder; one of an instance-implicit binder waits for an instance *)
implicitArgument[domain_, binder_] := With[{argument = newMetavariable[domain]},
	If[binderKind[binder] === "InstanceImplicit", AppendTo[$pendingInstances, First[argument]]];
	argument
]

(* each instance still waiting whose type's arguments are known, or with final each one, solved by an
   instance of the environment *)
synthesizePendingInstances[final_] := Scan[
	Function[id, If[ unassignedMetavariableQ[metavariable[id]] && (final || instanceTypeKnownQ[id]),
		With[{type = instantiateMetavariables[$metavariableTypes[id]]},
			Replace[synthesizedInstance[type, 0], {
				None :> If[ final,
					kernelFailure["NoInstance", "No instance of `1` is found.", {displayCoreTerm[$elaborationEnvironment, $elaborationContext, type]}]
				],
				found_ :> unify[metavariable[id], found]
			}]
		]
	]],
	$pendingInstances
]

(* the classes whose instance, where nothing decides it, is the latest declared that fits, as "IsString" of FromString is
   that of the strings *)
$defaultedClasses = {HoldComplete["IsString"]}

(* the instances waiting from position start + 1 on of a class with a default, found as the final pass finds them *)
defaultPendingInstances[start_Integer] := Scan[
	Function[id, With[{type = instantiateMetavariables[$metavariableTypes[id]]},
		If[ unassignedMetavariableQ[metavariable[id]] && MemberQ[$defaultedClasses, instanceClass[type]],
			Replace[synthesizedInstance[type, 0], found : Except[None] :> unify[metavariable[id], found]]
		]
	]],
	Drop[$pendingInstances, start]
]

(* the instances waiting from position start + 1 on whose types are known and name one of the variables ids, found while
   the variables are in scope: once they are abstracted, an instance waits as a new metavariable applied to them, which no
   pass searches for, and a missing one would fail as an implicit argument unsolved and not as the instance missing *)
resolveScopedInstances[start_Integer, ids_List] := Scan[
	Function[id, With[{type = instantiateMetavariables[$metavariableTypes[id]]},
		If[ unassignedMetavariableQ[metavariable[id]] && instanceTypeKnownQ[id] && IntersectingQ[freeVariableIds[type], ids],
			Replace[synthesizedInstance[type, 0], {
				None :> kernelFailure["NoInstance", "No instance of `1` is found.", {displayCoreTerm[$elaborationEnvironment, $elaborationContext, type]}],
				found_ :> unify[metavariable[id], found]
			}]
		]
	]],
	Drop[$pendingInstances, start]
]

instanceTypeKnownQ[id_] := FreeQ[instantiateMetavariables[$metavariableTypes[id]], metavariable[other_] /; unassignedMetavariableQ[metavariable[other]]]

(* a local instance of the goal's class, or else the first instance of the environment, the latest declared
   first, whose type unifies with the goal and whose own instance arguments are found in turn, at most 32
   deep; None if there is none. A goal with no class that is a function type is found under its binder
   (binderInstance) *)
synthesizedInstance[_, depth_Integer] /; depth > 32 := None
synthesizedInstance[goal_, depth_Integer] := Replace[instanceClass[goal], {
	None :> binderInstance[goal, depth],
	class_ /; undeterminedGoalQ[class, goal] :> None,
	class_ :> Replace[localInstance[class, goal], None :> firstInstance[Reverse @ instancesOf[$elaborationEnvironment, class], goal, depth]]
}]

(* whether a goal of a class with no default says nothing of the instance it wants, every argument unknown, as
   Decidable[?p]: the conclusion of every instance unifies with it and chooses ?p, and the unknown instance arguments of
   one that decides If[c, p, q] by decisions of c, p and q are such goals again, so the search would branch to the bound
   of its depth. There is none, so that a goal unknown at the final pass fails as no instance, and an instance whose own
   instance argument its conclusion leaves unknown does not apply; a class with a default, as "IsString", still takes it *)
undeterminedGoalQ[class_, goal_] := ! MemberQ[$defaultedClasses, class] && With[{arguments = Last @ applicationSpine[instantiateMetavariables[goal]]},
	arguments =!= {} && AllTrue[arguments, Function[argument, unassignedMetavariableQ[First @ applicationSpine[argument]]]]
]

(* an instance of a function type ForAll[x : A, C[x]], as the decision at every k that a decision of a statement
   about the numbers up to a bound takes: x in the local context, an instance of C[x] found there by the same search
   one level deeper, so that a goal that opens binders without end stops at the bound of the depth, and the instance
   abstracted over x. None where the goal is no function type, also in weak head normal form, or where the instance
   found leaves a metavariable, whose solution could name x outside its binder; that None undoes the solutions the
   search recorded, as every None of the search does, so that a caller that waits for more of the goal to be known
   retries from where it was *)
binderInstance[goal_, depth_Integer] := Replace[openedFunctionType[goal], {
	dependentFunctionType[name_, domain_, codomain_, binder_] :> With[{id = freshFreeVariable[]},
		With[{context = extendContext[$elaborationContext, id, name, instantiateMetavariables[domain], binder]},
			attemptOrNone @ Replace[
				Block[{$elaborationContext = context}, synthesizedInstance[instantiateBoundVariable[codomain, freeVariable[id]], depth + 1]],
				found : Except[None] :> With[{instance = instantiateMetavariables[found]},
					If[FreeQ[instance, _metavariable], makeLambda[context, {id}, instance], None]
				]
			]
		]
	],
	_ -> None
}]

(* a type as a function type, as it is or in weak head normal form, or None *)
openedFunctionType[type_dependentFunctionType] := type
openedFunctionType[type_] := Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, type], {
	reduced_dependentFunctionType :> reduced,
	_ -> None
}]

(* the innermost variable of the local context bound by an instance-implicit binder whose type unifies with
   the goal, or None *)
localInstance[class_, goal_] := Replace[
	SelectFirst[
		Reverse @ Keys @ Select[$elaborationContext, Function[entry, binderKind[entry["Binder"]] === "InstanceImplicit" && instanceClass[entry["Type"]] === class]],
		Function[id, attemptOrRestore[unify[$elaborationContext[id]["Type"], goal]]]
	],
	{id_Integer :> freeVariable[id], _ -> None}
]

(* an instance found outside elaboration, as by a tactic, with no metavariable left *)
findInstance[environment_, context_, type_, universeParameters_List : {}] := withElaborationState[{environment, context, <||>, universeParameters},
	Replace[synthesizedInstance[type, 0], found : Except[None] :> With[{instance = instantiateMetavariables[found]},
		If[unsolvedMetavariables[instance] === {}, instance, None]
	]]
]

firstInstance[{}, _, _] := None
firstInstance[{name_, rest___}, goal_, depth_] := Replace[instanceCandidate[name, goal, depth], None :> firstInstance[{rest}, goal, depth]]

instanceCandidate[name_, goal_, depth_] := Replace[openedInstance[constantWithFreshLevels[name], {}], {term_, conclusion_, subgoals_} :> If[
	attemptOrRestore[unify[conclusion, goal] && AllTrue[subgoals, Function[id, subgoalSolvedQ[id, depth]]]],
	instantiateMetavariables[term],
	None
]]

(* the instance applied to new metavariables for its binders: {term, conclusion, {instance-implicit ones}} *)
openedInstance[{term_, dependentFunctionType[_, domain_, codomain_, binder_]}, subgoals_List] := With[{argument = newMetavariable[domain]},
	openedInstance[{application[term, argument], instantiateBoundVariable[codomain, argument]}, If[binderKind[binder] === "InstanceImplicit", Append[subgoals, First[argument]], subgoals]]
]
openedInstance[{term_, conclusion_}, subgoals_List] := {term, conclusion, subgoals}

subgoalSolvedQ[id_, depth_] := Or[
	! unassignedMetavariableQ[metavariable[id]],
	Replace[synthesizedInstance[instantiateMetavariables[$metavariableTypes[id]], depth + 1], {None -> False, found_ :> unify[metavariable[id], found]}]
]



(* ::Subsection:: *)
(*Coercions*)


(* the term coerced from its type to the one expected, or None; both types must be known, with no
   metavariable left *)
(* a value of A or of B where A | B is expected is that sum's "left" or "right" of it, as the pattern _A | _B matches either
   with no tag; in A | (B | C), a value of C is right[right[c]]. Both types are known, so nothing is guessed. *)
injected[term_, actual_, expected_] /; knownTypeQ[actual] && knownTypeQ[expected] := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]],
	{
		application[application[constantReference[HoldComplete[DisjointUnionType], levels_], left_], right_] :> Which[
			attemptOrRestore[unify[actual, left]], makeApplication[constantReference[HoldComplete["left"], levels], {left, right, term}],
			attemptOrRestore[unify[actual, right]], makeApplication[constantReference[HoldComplete["right"], levels], {left, right, term}],
			True, Replace[injected[term, actual, right], inner : Except[None] :> makeApplication[constantReference[HoldComplete["right"], levels], {left, right, inner}]]
		],
		_ -> None
	}
]
injected[_, _, _] := None

(* An element of {x ∶ A /; p} where A is expected is its "element". At another
   type the element can be coerced from A. In the other direction, an integer
   literal of either sign at a subtype of ℤ or ℚ, or a natural literal at any
   subtype whose base its type unifies with, gives
   subtype[n, decideSoundness[equalityReflexivity[true]]]. The decision of p
   at n must compute to true. A variable takes the ordinary path. *)
subtypeCoerced[term_, actual_, expected_, syntax_] /; knownTypeQ[actual] && knownTypeQ[expected] := Replace[
	{subtypeParts[actual], subtypeParts[expected]},
	{
		{{base_, _}, _} :> With[{element = Construct[projection, HoldComplete[Subtype], 0, term]},
			If[attemptOrRestore[unify[base, expected]], element, coercedFromBase[element, base, expected]]
		],
		{_, {base_, _}} /; MatchQ[syntax, syntaxInteger[_Integer]] &&
			(MatchQ[base, constantReference[HoldComplete[Integers | Rationals], {}]] ||
				(MatchQ[syntax, syntaxInteger[_Integer?NonNegative]] && attemptOrRestore[unify[actual, base]])) :> Replace[
			tried[checkAgainst[syntaxApplication[syntaxString["subtype"], {syntax, $decidedProofSyntax}], expected]],
			_Failure -> None
		],
		_ -> None
	}
]
subtypeCoerced[_, _, _, _] := None

(* the base type and the predicate of a subtype, or None for any other type *)
subtypeParts[type_] := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	{application[application[constantReference[HoldComplete[Subtype], _], base_], predicate_] :> {base, predicate}, _ -> None}
]

$decidedProofSyntax := toSyntax["decideSoundness"["equalityReflexivity"["true"]]]

(* the first side of the sum expected, A | (B | ...), for which the test holds, or None where none does or no sum is
   expected *)
literalSummand[expected_, test_] := If[expected === None || ! knownTypeQ[expected], None,
	Replace[summands[expected], {{_} -> None, sides_ :> SelectFirst[sides, test, None]}]
]
summands[type_] := Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]], {
	application[application[constantReference[HoldComplete[DisjointUnionType], _], left_], right_] :> Prepend[summands[right], left],
	other_ :> {other}
}]
stringOrExpressionQ[type_] := stringExpectedQ[type] || expressionExpectedQ[type]

(* a literal checked against the side of the sum that takes it, and injected into the sum *)
injectedLiteral[syntax_, summand_, expected_] := {injected[checkAgainst[syntax, summand], summand, expected], expected}

coercedTerm[term_, actual_, expected_] := If[knownTypeQ[actual] && knownTypeQ[expected],
	coercionChain[term, actual, expected, 0],
	None
]

knownTypeQ[type_] := FreeQ[instantiateMetavariables[type], metavariable[id_] /; unassignedMetavariableQ[metavariable[id]]]

(* the first coercion, the latest declared first, that takes the term to the type expected, or to a type
   from which further coercions do, at most three in all; None if there is none *)
coercionChain[_, _, _, depth_Integer] /; depth >= 3 := None
coercionChain[term_, actual_, expected_, depth_Integer] := firstCoercion[Reverse @ coercionsOf[$elaborationEnvironment], term, actual, expected, depth]

firstCoercion[{}, __] := None
firstCoercion[{name_, rest___}, term_, actual_, expected_, depth_] := Replace[coercionStep[name, term, actual, expected, depth], None :> firstCoercion[{rest}, term, actual, expected, depth]]

(* the coercion's implicit arguments are new metavariables and its instance arguments are found, once its
   domain is the term's type: its codomain is then the type expected, or the start of the rest of a chain *)
coercionStep[name_, term_, actual_, expected_, depth_] := Replace[openedImplicitBinders[constantWithFreshLevels[name], {}], {
	{function_, dependentFunctionType[_, domain_, codomain_, _?explicitBinderQ], subgoals_} :> With[
		{coerced = application[function, term], target = instantiateBoundVariable[codomain, term], solvedQ = Function[id, subgoalSolvedQ[id, 0]]},
		attemptOrNone[Which[
			! unify[domain, actual],
				None,
			attemptOrRestore[unify[target, expected] && AllTrue[subgoals, solvedQ]],
				instantiateMetavariables[coerced],
			AllTrue[subgoals, solvedQ] && knownTypeQ[target],
				coercionChain[instantiateMetavariables[coerced], instantiateMetavariables[target], expected, depth + 1],
			True,
				None
		]]
	],
	_ -> None
}]

(* a constant applied to new metavariables for its leading implicit binders: {term, type, {instance-implicit ones}} *)
openedImplicitBinders[{term_, dependentFunctionType[_, domain_, codomain_, binder_]}, subgoals_List] /; ! explicitBinderQ[binder] := With[{argument = newMetavariable[domain]},
	openedImplicitBinders[{application[term, argument], instantiateBoundVariable[codomain, argument]}, If[binderKind[binder] === "InstanceImplicit", Append[subgoals, First[argument]], subgoals]]
]
openedImplicitBinders[{term_, type_}, subgoals_List] := {term, type, subgoals}

(* constants whose statements elaboration scans for coercions and instances: in a large lazy archive (more than
   $premiseScanLimit constants), scanning every constant would decode all record blocks from disk, so only a small base
   environment and any overlay declarations added on top are scanned *)
scannableNames[environment : TypeTheoryEnvironment[store_Symbol]] := If[
	lazySourceQ[store["LazySource"]] && lazyEnvironmentCount[store["LazySource"]] > $premiseScanLimit,
	With[{base = store["LazySource"]["Base"]},
		Join[
			If[environmentQ[base] && environmentCount[base] <= $premiseScanLimit, environmentNames[base], {}],
			Keys[store["Overlay"]]
		]
	],
	environmentNames[environment]
]
scannableNames[environment_] := environmentNames[environment]

(* the coercions of the environment, in the order declared, worked out once per environment *)
coercionsOf[environment_] := Lookup[$instanceIndex, Key[{environment, "Coercions"}], $instanceIndex[{environment, "Coercions"}] = Select[
	scannableNames[environment],
	Function[name, TrueQ[constantStatementRecord[environment, name]["Coercion"]]]
]]

(* the constant a type applies, unfolding definitions to find one *)
instanceClass[type_] := Replace[First @ applicationSpine[type], {
	constantReference[name_, _] :> name,
	_ :> Replace[First @ applicationSpine[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, type]], {constantReference[name_, _] :> name, _ -> None}]
}]

(* the instances of a class in the environment, in the order declared, worked out once per environment *)
instancesOf[environment_, class_] := Lookup[$instanceIndex, Key[{environment, class}], $instanceIndex[{environment, class}] = Select[
	scannableNames[environment],
	Function[name, With[{record = constantStatementRecord[environment, name]},
		TrueQ[record["Instance"]] && MatchQ[First @ applicationSpine[typeConclusion[record["Type"]]], constantReference[class, _]]
	]]
]]

typeConclusion[dependentFunctionType[_, _, codomain_, _]] := typeConclusion[codomain]
typeConclusion[type_] := type


(* ::Subsection:: *)
(*Explicit terms*)


(* A term that leaves elaboration nothing to infer, as Normal and an import from another proof assistant
   write it, is translated straight into a core term, with no inference and no unification: every universe
   level is given with Subscript, and every argument is given, with Construct or to an explicit binder.
   Names in scope become bound variables, and the rest constants. The translation is not checked, and needs
   not be: the declaration it goes into has the kernel check it, as every declaration does. Anything else,
   an implicit argument to infer, an overloaded name, an ascription, makes the term not explicit, and it is
   elaborated as usual. *)
(* a core term, as an import builds it, is already explicit *)
explicitTerm[_, HoldComplete[term : (_application | _lambdaAbstraction | _dependentFunctionType | _localDefinition | _projection | _constantReference | _universeSort | _naturalLiteral)], _] := term
(* a literal, a symbol or a string on its own is elaborated, which costs nothing and coerces it to the type it is given,
   as 0 to an integer *)
explicitTerm[_, HoldComplete[_Integer | _Symbol | _String], _] := None
explicitTerm[environment_, held_HoldComplete, universeParameters_List] := Block[
	{$elaborationEnvironment = environment, $universeParameterNames = universeParameters},
	Catch[explicitCore[toSyntax @@ held, {}], $notExplicitTag]
]

(* the scope lists the binders around a subterm, innermost first, as {HoldComplete[name], type} *)
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[Construct]], {head_, arguments___}], scope_] :=
	makeApplication[explicitHead[head, scope], Function[argument, explicitCore[argument, scope]] /@ {arguments}]
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[head : ForAll | Function]], {binders_, body_}], scope_] := explicitBinders[head, listElements[binders], body, scope]
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[With]], {bindings_, body_}], scope_] := explicitDefinitions[listElements[bindings], body, scope]
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[TypeUniverse]], {level_}], _] := universeSort[elaborateLevel[level]]
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[Part]], {structureTerm_, syntaxInteger[index_Integer?Positive]}], scope_] :=
	With[{structureCore = explicitCore[structureTerm, scope]}, Construct[projection, explicitStructure[structureCore, scope], index - 1, structureCore]]
explicitCore[syntaxInteger[n_Integer?NonNegative], _] /; naturalNumberSettings[$elaborationEnvironment] =!= None := naturalLiteral[n]
explicitCore[syntax : (syntaxSymbol[_] | syntaxString[_] | syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], {_, __}]), scope_] := onItsOwn[explicitHead[syntax, scope]]
(* A -> B, written as Implies, TypeSpecifier or a bare rule: its binders are anonymous, as the elaborator writes them *)
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[Implies]], {domain_, codomain_}], scope_] := explicitArrow[{domain}, codomain, scope]
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[TypeSpecifier]], {syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {domains_, codomain_}]}], scope_] :=
	explicitArrow[listElements[domains], codomain, scope]
explicitCore[syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {domain_, codomain_}], scope_] := explicitArrow[{domain}, codomain, scope]
(* f[a, ...] is exact when each binder of the type of f that an argument fills is explicit, for elaboration
   would fill an implicit one itself; but a declared constant named f[a, ...], as InductiveRecursor[Paint]
   is, is that constant, as elaboration reads it, after an overloaded name and a difference *)
explicitCore[syntax : syntaxApplication[head : (syntaxSymbol[_] | syntaxString[_] | syntaxApplication[syntaxSymbol[HoldComplete[Subscript | Function | Part]], _] | _syntaxApplication?declaredConstantSyntaxQ), arguments_List], scope_] /;
	! notationHeadQ[head, Length[arguments]] :=
	Which[
		readBeforeNamesQ[syntax, scope],
			Throw[None, $notExplicitTag],
		declaredConstantSyntaxQ[syntax],
			onItsOwn[explicitConstantReference[syntax]],
		True,
			With[{headCore = explicitHead[head, scope], argumentCores = Function[argument, explicitCore[argument, scope]] /@ arguments},
				If[! explicitArgumentsQ[headCore, argumentCores, scope], Throw[None, $notExplicitTag]];
				makeApplication[headCore, argumentCores]
			]
	]
explicitCore[_, _] := Throw[None, $notExplicitTag]

(* a constant at the head of an application takes the arguments given, and no others *)
explicitHead[syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], {constant_, levels__}], _] := With[{name = explicitConstantName[constant]},
	If[ Length[constantStatementRecord[$elaborationEnvironment, name]["UniverseParameters"]] =!= Length[{levels}],
		Throw[None, $notExplicitTag]
	];
	constantReference[name, Function[level, elaborateLevel[level]] /@ {levels}]
]
explicitHead[syntax : (syntaxSymbol[_] | syntaxString[_]), scope_] := With[{held = heldFromSyntax[syntax]},
	Replace[FirstPosition[scope, {Verbatim[held], _}, None, {1}, Heads -> False], {
		{position_Integer} :> boundVariable[position - 1],
		None :> explicitConstantReference[syntax]
	}]
]
explicitHead[syntax_syntaxApplication, _] /; declaredConstantSyntaxQ[syntax] := explicitConstantReference[syntax]
explicitHead[syntax_, scope_] := explicitCore[syntax, scope]

(* a declared constant named without universe levels, which elaboration fills in for a constant that has them *)
explicitConstantReference[syntax_] := With[{name = explicitConstantName[syntax]},
	If[constantStatementRecord[$elaborationEnvironment, name]["UniverseParameters"] =!= {}, Throw[None, $notExplicitTag]];
	constantReference[name, {}]
]

(* a constant on its own gets its leading implicit arguments, which only elaboration finds *)
onItsOwn[reference_constantReference] /; leadingImplicitQ[constantStatementRecord[$elaborationEnvironment, First[reference]]["Type"]] := Throw[None, $notExplicitTag]
onItsOwn[core_] := core

(* what elaboration reads before it looks for a declared constant of the name: an overloaded name applied,
   unless a variable in scope has the name, and a difference written as a sum *)
readBeforeNamesQ[syntaxApplication[syntaxSymbol[name_], _], scope_] /; ! MemberQ[scope, {Verbatim[name], _}] && overloadedNameQ[$elaborationEnvironment, name] := True
readBeforeNamesQ[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {_, syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[-1], _}] | syntaxInteger[_Integer?Negative]}], _] := True
readBeforeNamesQ[_, _] := False

(* the heads elaboration reads as notation, whatever constant they also name: a sum of three terms is a
   sum of sums *)
notationHeadQ[syntaxSymbol[HoldComplete[Function | ForAll | RightTee | Exists | Implies | TypeSpecifier | Rule | TypeUniverse | Typed | With | Subscript | Construct | Part]], _] := True
(* a type or its elements, as the position decides, which an explicit term does not know *)
notationHeadQ[syntaxSymbol[HoldComplete[List | Sequence]], _] := True
notationHeadQ[syntaxSymbol[HoldComplete[Plus | Times | And | Or]], count_Integer] := count =!= 2
notationHeadQ[_, _] := False

explicitBinderQ[binder_] := binderKind[binder] === "Explicit"

(* whether a constant of this type, on its own, gets implicit arguments from elaboration *)
leadingImplicitQ[dependentFunctionType[_, _, _, binder_]] := ! explicitBinderQ[binder]
leadingImplicitQ[type_] := MatchQ[weakHeadNormalForm[$elaborationEnvironment, <||>, type], dependentFunctionType[_, _, _, binder_ /; ! explicitBinderQ[binder]]]

(* each domain lies under the binders of the domains before it, which name nothing a term can refer to *)
explicitArrow[domains_List, codomain_, scope_] := Module[{inner = scope, cores = {}},
	Scan[
		Function[domain, With[{core = explicitCore[domain, inner]},
			cores = Append[cores, core];
			inner = Prepend[inner, {HoldComplete[anonymousBinder], core}]
		]],
		domains
	];
	Fold[
		Function[{accumulated, domainCore}, dependentFunctionType[HoldComplete[\[FormalX]], domainCore, accumulated, "Explicit"]],
		explicitCore[codomain, inner],
		Reverse[cores]
	]
]

(* The binders the arguments fill are read off the type of the head as written. A type that is not a
   function type as written may unfold to one, as DecidableEq Nat does, or become one once the arguments
   before are put in, as the type of a recursor whose motive gives a function does: that type is read as
   the kernel types the application. *)
explicitArgumentsQ[headCore_, argumentCores_List, scope_] := Replace[
	writtenBindersQ[explicitHeadType[headCore, scope], argumentCores],
	None :> unfoldedBindersQ[headCore, argumentCores, scope]
]

explicitHeadType[constantReference[name_, _], _] := constantStatementRecord[$elaborationEnvironment, name]["Type"]
explicitHeadType[boundVariable[index_Integer], scope_] := Last[First[Drop[scope, index]]]
explicitHeadType[lambda_lambdaAbstraction, _] := lambdaBinders[lambda]
explicitHeadType[_, _] := None

(* a function as written takes the binders of its lambdas *)
lambdaBinders[lambdaAbstraction[name_, domain_, body_, binder_]] := Construct[dependentFunctionType, name, domain, lambdaBinders[body], binder]
lambdaBinders[_] := None

(* A natural literal at a different domain can need a coercion, for example the proof
   that 2 belongs to the positive numbers. Let the same check as for an unfolded binder
   decide whether the literal already fits. *)
writtenBindersQ[_, {}] := True
writtenBindersQ[dependentFunctionType[_, domain_, codomain_, _?explicitBinderQ], {argument_, rest___}] := If[
	MatchQ[argument, _naturalLiteral] && domain =!= constantReference[naturalNumberSettings[$elaborationEnvironment]["Type"], {}],
	None,
	writtenBindersQ[codomain, {rest}]
]
writtenBindersQ[_dependentFunctionType, _] := False
writtenBindersQ[_, _] := None

(* each argument is checked against its binder's type before it goes into the types after, as the kernel
   checks it, so an argument that does not fit makes the term not explicit *)
unfoldedBindersQ[headCore_, argumentCores_List, scope_] := With[{opened = openScope[scope]},
	TrueQ[Quiet @ catchKernelFailure[unfoldedBindersFrom[
		First[opened],
		inferType[$elaborationEnvironment, First[opened], openBound[headCore, Last[opened]]],
		Function[argument, openBound[argument, Last[opened]]] /@ argumentCores
	]]]
]

unfoldedBindersFrom[_, _, {}] := True
unfoldedBindersFrom[context_, type_, {argument_, rest___}] := Replace[weakHeadNormalForm[$elaborationEnvironment, context, type], {
	dependentFunctionType[_, domain_, codomain_, _?explicitBinderQ] :> (
		checkHasType[$elaborationEnvironment, context, argument, domain];
		unfoldedBindersFrom[context, instantiateBoundVariable[codomain, argument], {rest}]
	),
	_ :> False
}]

(* a declared constant that names no overloaded meaning, which only elaboration decides *)
explicitConstantName[syntax_] := With[{name = constantNameOfSyntax[syntax]},
	If[ constantDeclaredQ[$elaborationEnvironment, name] && ! overloadedNameQ[$elaborationEnvironment, name] && constantStatementRecord[$elaborationEnvironment, name]["Kind"] =!= "RewriteRule",
		name,
		Throw[None, $notExplicitTag]
	]
]

explicitBinders[head_, binders_List, body_, scope_] := Module[{entries = {}, inner = scope},
	Scan[
		Function[binder, With[{parsed = parseBinder[binder]},
			If[parsed["Type"] === None, Throw[None, $notExplicitTag]];
			With[{entry = {parsed["Name"], explicitCore[parsed["Type"], inner], parsed["Binder"]}},
				entries = Append[entries, entry];
				inner = Prepend[inner, Take[entry, 2]]
			]
		]],
		binders
	];
	Fold[
		Function[{core, entry}, Construct[Replace[head, {ForAll -> dependentFunctionType, Function -> lambdaAbstraction}], First[entry], entry[[2]], core, Last[entry]]],
		explicitCore[body, inner],
		Reverse[entries]
	]
]

(* each value goes in for its name, as elaboration puts it in, once it is checked as elaboration checks it *)
explicitDefinitions[{}, body_, scope_] := explicitCore[body, scope]
explicitDefinitions[{syntaxApplication[syntaxSymbol[HoldComplete[Set]], {name : (syntaxSymbol[_] | syntaxString[_]), syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {value_, type_}]}], rest___}, body_, scope_] :=
	With[{held = heldFromSyntax[name], typeCore = explicitCore[type, scope], valueCore = explicitCore[value, scope]},
		If[! bindingChecksQ[valueCore, typeCore, scope], Throw[None, $notExplicitTag]];
		instantiateBoundVariable[explicitDefinitions[{rest}, body, Prepend[scope, {held, typeCore}]], valueCore]
	]
explicitDefinitions[_, _, _] := Throw[None, $notExplicitTag]

(* the type of a binding is a type, and its value has it, with the binders in scope opened: a value put in
   for a name it is not used under would otherwise go unchecked *)
bindingChecksQ[valueCore_, typeCore_, scope_] := With[{opened = openScope[scope]},
	TrueQ[Quiet @ catchKernelFailure[
		sortLevel[$elaborationEnvironment, First[opened], openBound[typeCore, Last[opened]]];
		checkHasType[$elaborationEnvironment, First[opened], openBound[valueCore, Last[opened]], openBound[typeCore, Last[opened]]];
		True
	]]
]

(* A projection names its structure, the head of the type of the term projected from: the kernel infers it,
   with the binders in scope opened. A term it cannot type so, as one that needs the value of a With to
   type, is left to elaboration. *)
explicitStructure[structureCore_, scope_] := Module[{context, ids, opened},
	{context, ids} = openScope[scope];
	opened = openBound[structureCore, ids];
	Replace[Quiet @ catchKernelFailure[First @ applicationSpine[weakHeadNormalForm[$elaborationEnvironment, context, inferType[$elaborationEnvironment, context, opened]]]], {
		constantReference[name_, _] /; structureLikeQ[$elaborationEnvironment, name] :> name,
		_ :> Throw[None, $notExplicitTag]
	}]
]

(* the binders in scope as free variables, outermost first: the context they make, and their ids, innermost first *)
openScope[scope_] := Module[{context = <||>, ids = {}},
	Scan[
		Function[entry, With[{id = freshFreeVariable[]},
			context = extendContext[context, id, First[entry], openBound[Last[entry], ids], "Explicit"];
			ids = Prepend[ids, id]
		]],
		Reverse[scope]
	];
	{context, ids}
]

(* the bound variables of a term, 0 innermost, as the free variables ids, innermost first *)
openBound[term_, ids_List] := Fold[Function[{core, id}, instantiateBoundVariable[core, freeVariable[id]]], term, ids]


(* ::Subsection:: *)
(*Universe levels*)


elaborateLevel[syntaxInteger[n_Integer?NonNegative]] := n
elaborateLevel[syntaxSymbol[held_]] /; MemberQ[$universeParameterNames, held] := levelParameter[held]
elaborateLevel[syntaxString[name_]] /; MemberQ[$universeParameterNames, HoldComplete[name]] := levelParameter[HoldComplete[name]]
elaborateLevel[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {level_, syntaxInteger[k_Integer?NonNegative]}]] := normalizeLevel[levelSuccessor[elaborateLevel[level], k]]
elaborateLevel[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {syntaxInteger[k_Integer?NonNegative], level_}]] := normalizeLevel[levelSuccessor[elaborateLevel[level], k]]
elaborateLevel[syntaxApplication[syntaxSymbol[HoldComplete[Max]], levels_List]] := normalizeLevel[levelMaximum @@ (elaborateLevel /@ levels)]
elaborateLevel[syntaxApplication[syntaxSymbol[HoldComplete[ImpredicativeMaximum]], {a_, b_}]] :=
	normalizeLevel[levelImpredicativeMaximum[elaborateLevel[a], elaborateLevel[b]]]
elaborateLevel[other_] := elaborationFailure["`1` is not a universe level; a universe parameter must be declared with the option \"UniverseParameters\".", other]


(* ::Subsection:: *)
(*Metavariables*)


freshMetavariableId[] := ++$metavariableCounter

newMetavariable[type_] := newMetavariable[type, Keys[$elaborationContext]]
newMetavariable[type_, context_List] := With[{id = freshMetavariableId[]},
	$metavariableTypes[id] = type;
	$metavariableContexts[id] = context;
	metavariable[id]
]

newLevelMetavariable[] := levelMetavariable[++$levelMetavariableCounter]

(* A level that nothing decided, as the level of the sort of p in ForAll[{p}, Implies[p, p]], becomes a universe parameter
   of the declaration, u_1, u_2, ..., or Type in a term on its own, which has no parameters; a
   variable whose type nothing decided at all is still asked for. *)
generalizedLevels[term_] := With[{levels = Union[Cases[instantiateMetavariables[term], levelMetavariable[id_] :> id, {0, Infinity}]]},
	If[ levels === {} || $levelGeneralization === None,
		term,
		Scan[Function[id, $levelAssignments[id] = generalizedLevel[$levelGeneralization]], levels];
		instantiateMetavariables[term]
	]
]

generalizedLevel["Type"] := 1
generalizedLevel["Parameters"] := With[{name = freshLevelParameterName[]},
	AppendTo[$generalizedLevels, HoldComplete[name]];
	levelParameter[HoldComplete[name]]
]

freshLevelParameterName[] := SelectFirst[
	Function[k, "u_" <> ToString[k]] /@ Range[Length[$universeParameterNames] + Length[$generalizedLevels] + 1],
	Function[name, ! MemberQ[Join[$universeParameterNames, $generalizedLevels], HoldComplete[name]]]
]

instantiateLevels[level_] := ReplaceRepeated[level, levelMetavariable[id_] /; KeyExistsQ[$levelAssignments, id] :> $levelAssignments[id]]

instantiateMetavariables[term_] := ReplaceRepeated[term, metavariable[id_] /; KeyExistsQ[$metavariableAssignments, id] :> With[{assigned = $metavariableAssignments[id]}, assigned /; True]] /. {
	universeSort[level_] :> With[{instantiated = normalizeLevel[instantiateLevels[level]]}, universeSort[instantiated] /; True],
	constantReference[name_, levels_List] :> With[{instantiated = Function[level, normalizeLevel[instantiateLevels[level]]] /@ levels}, constantReference[name, instantiated] /; True]
}

unsolvedMetavariables[term_] := Union[Cases[term, _metavariable | _levelMetavariable, {0, Infinity}]]

(* A binder's type may have metavariables that were solved after the binder was opened; they must be
   filled in before the binder is abstracted, or a solution naming a variable would escape its binder. *)
instantiateContext[context_Association] := Function[entry, Append[entry, "Type" -> instantiateMetavariables[entry["Type"]]]] /@ context

boundVariableTypes[ids_List] := Function[id, $elaborationContext[id]["Type"]] /@ ids

(* Before the variables ids are abstracted, each metavariable left unsolved in terms whose context has one
   of them is replaced by a new one made outside them, applied to them: ?m,
   made with x in scope, becomes ?n[x], where ?n has the type (x : A) -> T. A solution found for it later,
   under another binder, may then depend on the variable there, and no solution names x once x is gone.
   The variables of its context from the first of ids on are abstracted, with the ones after that depend
   on them; they must be in the local context, or the lifting fails. *)
liftMetavariables[ids_List, terms_] := AllTrue[
	Select[reachableMetavariables[terms], Function[id, IntersectingQ[Lookup[$metavariableContexts, id, {}], ids]]],
	Function[id, liftMetavariable[id, Drop[$metavariableContexts[id], First @ FirstPosition[$metavariableContexts[id], Alternatives @@ ids, None, {1}] - 1]]]
]

liftMetavariable[id_, local_List] := And[
	SubsetQ[Keys[$elaborationContext], local],
	With[
		{
			lifted = newMetavariable[
				makeDependentFunctionType[instantiateContext[$elaborationContext], local, instantiateMetavariables[$metavariableTypes[id]]],
				Drop[$metavariableContexts[id], -Length[local]]
			]
		},
		$metavariableAssignments[id] = makeApplication[lifted, freeVariable /@ local];
		If[KeyExistsQ[$holeAnnotations, id], $holeAnnotations[First[lifted]] = $holeAnnotations[id]];
		True
	]
]

(* the unsolved metavariables of terms and of their types, in the order they were made, which puts each after the ones its type mentions *)
reachableMetavariables[terms_] := Sort @ FixedPoint[
	Function[ids, Union[ids, unsolvedMetavariableIds[Lookup[$metavariableTypes, ids, Nothing]]]],
	unsolvedMetavariableIds[terms]
]

unsolvedMetavariableIds[term_] := Union @ Cases[instantiateMetavariables[term], metavariable[id_] :> id, {0, Infinity}]

freeVariableIds[term_] := Union @ Cases[term, freeVariable[id_] :> id, {0, Infinity}]

(* Whether term may stand where only the variables allowed are in scope, as a solution of a metavariable
   made there: it names no other variable, and each unsolved metavariable in it made in a larger context is
   restricted to the variables both contexts have, by a solution that is a
   new metavariable made in the smaller context. A solution found for it later then names no variable the
   solution it is part of must not. *)
withinContextQ[_, All] := True
withinContextQ[term_, allowed_List] := And[
	SubsetQ[allowed, freeVariableIds[instantiateMetavariables[term]]],
	AllTrue[unsolvedMetavariableIds[term], Function[id, restrictedQ[id, allowed]]]
]

restrictedQ[id_, allowed_List] := With[{context = Lookup[$metavariableContexts, id, All]},
	Or[
		context === All || SubsetQ[allowed, context],
		With[{kept = Select[context, Function[variable, MemberQ[allowed, variable]]]},
			withinContextQ[$metavariableTypes[id], kept] && (
				$metavariableAssignments[id] = newMetavariable[instantiateMetavariables[$metavariableTypes[id]], kept];
				True
			)
		]
	]
]


(* ::Subsection:: *)
(*Unfolding*)


(* the term, an application of the definition name, computed as unfold computes it, or None *)
unfoldedApplication[environment_, context_, name_, term_] := Replace[applicationSpine[term], {
	{constantReference[name, levels_], arguments_} :> With[
		{record = constantStatementRecord[environment, name]},
		{value = instantiateUniverseParameters[record["Value"], record["UniverseParameters"], levels]},
		{opened = openedFunction[value, 0]},
		Which[
			Length[arguments] < Last[opened],
				None,
			recursorApplicationQ[environment, First[opened]],
				computedRecursion[environment, context, name, levels, opened, arguments],
			True,
				makeApplication[value, arguments]
		]
	],
	_ :> None
}]

(* {body, count}: the body under the functions nested at the top of term, and their count *)
openedFunction[lambdaAbstraction[_, _, body_, _], count_Integer] := openedFunction[body, count + 1]
openedFunction[body_, count_Integer] := {body, count}

recursorApplicationQ[environment_, body_] := MatchQ[First[applicationSpine[body]], constantReference[recursor_, _] /; constantStatementRecord[environment, recursor]["Kind"] === "Recursor"]

(* A definition by structural recursion has a recursor applied to its parameters, motives and minor
   premises, no indices, and the major premise, one of the definition's count variables, which no
   other argument mentions. Where the recursion gives a function, the recursor may be applied further to the
   definition's last variables, in order, as a loop is to the locals it sets: "While[f]"[fuel, n, s, i] is a recursor on
   fuel applied to s and i, which the recursor's own arguments do not mention. None for any other body. *)
computedRecursion[environment_, context_, name_, levels_, {body_, count_Integer}, arguments_List] := With[
	{spine = applicationSpine[body]},
	{record = constantStatementRecord[environment, First[First[spine]]]},
	{own = record["NumberOfParameters"] + record["NumberOfMotives"] + record["NumberOfMinors"] + 1},
	{recursorArguments = Take[Last[spine], UpTo[own]], further = Drop[Last[spine], UpTo[own]]},
	If[ And[
			record["NumberOfIndices"] === 0,
			Length[recursorArguments] === own,
			further === Table[boundVariable[k], {k, Length[further] - 1, 0, -1}],
			MatchQ[Last[recursorArguments], boundVariable[k_Integer] /; Length[further] <= k < count],
			NoneTrue[Most[recursorArguments], Function[argument, boundVariableOccursQ[argument, First[Last[recursorArguments]]]]],
			NoneTrue[Most[recursorArguments], Function[argument, AnyTrue[Range[0, Length[further] - 1], Function[k, boundVariableOccursQ[argument, k]]]]]
		],
		refoldedRecursion[environment, context, name, levels, First[spine], recursorArguments, count, Length[further], arguments],
		None
	]
]

(* The recursor reduced on the argument given for its major premise, or None if it does not reduce; in
   what it gives, a recursive call, the recursor applied to the same arguments but a smaller major
   premise, is the definition applied to that one in its place. Where the definition applies the recursor to its last
   further variables, the recursive call is the definition without them, a function of them as the recursor's value is,
   and the reduct is applied to the arguments given for them. *)
refoldedRecursion[environment_, context_, name_, levels_, recursor_, recursorArguments_List, count_Integer, further_Integer, arguments_List] := With[
	{
		position = count - First[Last[recursorArguments]],
		given = Take[arguments, count]
	},
	{prefix = makeApplication[recursor, Function[argument, instantiateBoundVariables[argument, given]] /@ Most[recursorArguments]]},
	{reduced = reducedHeadWithoutUnfolding[environment, context, Construct[application, prefix, successorForm[environment, First[Drop[given, position - 1]]]]]},
	If[ MatchQ[reduced, application[Verbatim[prefix], _]] || definitionApplicationQ[environment, context, First[Drop[given, position - 1]]],
		None,
		makeApplication[
			ReplaceAll[reduced, application[Verbatim[prefix], smaller_] :> With[
				{call = makeApplication[constantReference[name, levels], Join[Take[given, position - 1], {smaller}, Take[Drop[given, position], count - position - further]]]},
				call /; True
			]],
			Drop[arguments, count - further]
		]
	]
]


(* the argument recursed on is an application of a definition, which unfolds first, children before their parent: the
   recursion reduced through it would leave that definition's own recursion in the result, where no recursive call of it
   folds back, as total[Join[Prepend[l, x], m]] would leave the recursor of Join in the call of total on the rest *)
definitionApplicationQ[environment_, context_, term_] := ! successorOffsetQ[environment, term] && MatchQ[
	First[applicationSpine[reducedHeadWithoutUnfolding[environment, context, term]]],
	constantReference[name_, _] /; constantStatementRecord[environment, name]["Kind"] === "Definition"
]

(* x + k, for a literal k > 0 and the registered addition, is k successors of x to the kernel, which reduces a recursor on
   it as on a successor: triangular[k + 1] unfolds as triangular[successor[k]] does, which shows as it too *)
successorOffsetQ[environment_, application[application[constantReference[name_, {}], _], naturalLiteral[k_Integer /; k > 0]]] :=
	Replace[naturalNumberSettings[environment], {settings_Association :> name === Lookup[settings["Operations"], "Addition", None], _ :> False}]
successorOffsetQ[_, _] := False

(* x + k so read, written as the successor it is, of x or of x + (k - 1): the recursion then recurses on x as it is
   written, where the addition's own equation would give x + 0 *)
successorForm[environment_, term : application[application[addition_, base_], naturalLiteral[k_Integer]]] /; successorOffsetQ[environment, term] :=
	Construct[application, constantReference[naturalNumberSettings[environment]["Successor"], {}], If[k == 1, base, makeApplication[addition, {base, Construct[naturalLiteral, k - 1]}]]]
successorForm[_, term_] := term


(* ::Subsection:: *)
(*Cubical type theory*)


cubicalElaborationQ[] := cubicalDeclaredQ[$elaborationEnvironment]

intervalConstantTerm[role_String] := constantReference[$cubicalNames[role], {}]

intervalEndpoint[0] := intervalConstantTerm["Zero"]
intervalEndpoint[1] := intervalConstantTerm["One"]

intervalExpectedQ[expected_] := And[
	expected =!= None,
	cubicalElaborationQ[],
	intervalTypeQ[$elaborationEnvironment, weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]]]
]

(* syntax that is an element of the interval as written: a variable of it, or an operation on its elements *)
intervalSyntaxQ[syntaxSymbol[held_]] := KeyExistsQ[$elaborationScope, held] && intervalTypeQ[$elaborationEnvironment, Last[$elaborationScope[held]]]
intervalSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Min | Max | IntervalMeet | IntervalJoin | IntervalReverse]], _]] := True
intervalSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Subtract]], {syntaxInteger[1], reversed_}]] := intervalSyntaxQ[reversed]
intervalSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {syntaxInteger[1], syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[-1], reversed_}]}]] :=
	intervalSyntaxQ[reversed]
intervalSyntaxQ[_] := False

(* a path type is a function type of the interval, to elaborate a function or an application against *)
asIntervalFunction[type_] := Replace[If[cubicalElaborationQ[], pathTypeArguments[$elaborationEnvironment, type], None], {
	{line_, _, _} :> Construct[dependentFunctionType, HoldComplete[i], intervalConstantTerm["Interval"], Construct[application, liftBoundVariables[line, 1, 0], boundVariable[0]], "Explicit"],
	None :> type
}]

(* A line of types, {line, level}: a function of the interval into a universe, a type, which is the constant
   line, or a path of types. *)
elaborateLine[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Function]], _]] := With[{level = newLevelMetavariable[]},
	{checkAgainst[syntax, Construct[dependentFunctionType, HoldComplete[i], intervalConstantTerm["Interval"], universeSort[level], "Explicit"]], level}
]
elaborateLine[syntax_] := With[{result = elaborateSyntax[syntax, None]},
	Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[Last[result]]], {
		universeSort[level_] :> {Construct[lambdaAbstraction, HoldComplete[i], intervalConstantTerm["Interval"], liftBoundVariables[First[result], 1, 0], "Explicit"], level},
		dependentFunctionType[_, domain_, codomain_, _] /; intervalTypeQ[$elaborationEnvironment, domain] :> Replace[
			weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateBoundVariable[codomain, intervalEndpoint[0]]],
			{universeSort[level_] :> {First[result], level}, _ :> elaborationFailure["`1` is no line of types.", syntax]}
		],
		type_ /; pathTypeArguments[$elaborationEnvironment, type] =!= None :> Replace[
			weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, Construct[application, First[pathTypeArguments[$elaborationEnvironment, type]], intervalEndpoint[0]]],
			{
				universeSort[level_] :> {
					Construct[lambdaAbstraction, HoldComplete[i], intervalConstantTerm["Interval"], Construct[application, liftBoundVariables[First[result], 1, 0], boundVariable[0]], "Explicit"],
					level
				},
				_ :> elaborationFailure["`1` is no path of types.", syntax]
			}
		],
		_ :> elaborationFailure["`1` is no line of types: write a type, a path of types or a function of the interval into a universe.", syntax]
	}]
]

elaboratePath[lineSyntax_, leftSyntax_, rightSyntax_] := Replace[elaborateLine[lineSyntax], {line_, level_} :> {
	makeApplication[constantReference[$cubicalNames["Path"], {level}], {
		line,
		checkAgainst[leftSyntax, betaNormalize[Construct[application, line, intervalEndpoint[0]]]],
		checkAgainst[rightSyntax, betaNormalize[Construct[application, line, intervalEndpoint[1]]]]
	}],
	universeSort[level]
}]

elaborateTransport[lineSyntax_, faceSyntax_, valueSyntax_] := Replace[elaborateLine[lineSyntax], {line_, level_} :> {
	makeApplication[constantReference[$cubicalNames["Transport"], {level}], {
		line,
		elaborateFace[faceSyntax],
		checkAgainst[valueSyntax, betaNormalize[Construct[application, line, intervalEndpoint[0]]]]
	}],
	betaNormalize[Construct[application, line, intervalEndpoint[1]]]
}]

(* CubicalComposition[A, Function[{i}, {face -> side, ...}], base]: each side is elaborated against A as it is
   where the first conjunction of its face holds, and the kernel checks the rest *)
elaborateComposition[typeSyntax_, tubeSyntax_, capSyntax_] := Module[{level = newLevelMetavariable[], type, tube},
	type = checkAgainst[typeSyntax, universeSort[level]];
	tube = elaborateTube[tubeSyntax, type];
	{makeApplication[constantReference[$cubicalNames["Composition"], {level}], {type, tube, checkAgainst[capSyntax, type]}], type}
]

pathAsFunctionQ[actual_, expected_] := cubicalElaborationQ[] && Replace[
	{
		pathTypeArguments[$elaborationEnvironment, weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[actual]]],
		weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[expected]]
	},
	{
		{{line_, _, _}, dependentFunctionType[name_, domain_, codomain_, _]} /; intervalTypeQ[$elaborationEnvironment, domain] :> With[{id = freshFreeVariable[]},
			Block[{$elaborationContext = extendContext[$elaborationContext, id, name, domain, "Explicit"]},
				unify[application[line, freeVariable[id]], instantiateBoundVariable[codomain, freeVariable[id]]]
			]
		],
		_ -> False
	}
]

elaborateTube[syntaxApplication[syntaxSymbol[HoldComplete[Function]], {binders_, syntaxApplication[syntaxSymbol[HoldComplete[List]], branches_List]}], type_] /; Length[listElements[binders]] == 1 :=
	With[{parsed = parseBinder[First[listElements[binders]]], id = freshFreeVariable[]},
		Block[
			{
				$elaborationContext = extendContext[$elaborationContext, id, parsed["Name"], intervalConstantTerm["Interval"], "Explicit"],
				$elaborationScope = Append[$elaborationScope, parsed["Name"] -> {freeVariable[id], intervalConstantTerm["Interval"]}]
			},
			With[{system = Construct[cubicalSystem, Function[branch, elaborateBranch[branch, type]] /@ branches]},
				liftMetavariables[{id}, {system}];
				makeLambda[instantiateContext[$elaborationContext], {id}, instantiateMetavariables[system]]
			]
		]
	]
elaborateTube[syntax_, _] := elaborationFailure["`1` is not the sides of a composition: write Function[{i}, {face -> side, ...}].", syntax]

elaborateBranch[syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {faceSyntax_, sideSyntax_}], type_] := With[{face = elaborateFace[faceSyntax]},
	{face, checkAgainst[sideSyntax, faceRestrictedType[face, type]]}
]
elaborateBranch[syntax_, _] := elaborationFailure["`1` is not a branch of a system: write face -> side.", syntax]

faceRestrictedType[face_, type_] := Replace[faceConjunctions[$elaborationEnvironment, instantiateContext[$elaborationContext], instantiateMetavariables[face]], {
	{substitution_, ___} :> restrictedTerm[instantiateMetavariables[type], substitution],
	{} :> type
}]

$cubicalSpecialHeads = HoldComplete /@ Unevaluated[{Path, CubicalTransport, CubicalComposition, GlueType, GlueIntroduction, GlueElimination}]

cubicalHeadSyntaxQ[syntaxSymbol[held_]] := MemberQ[$cubicalSpecialHeads, held]
cubicalHeadSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], {constant_, __}]] := cubicalHeadSyntaxQ[constant]
cubicalHeadSyntaxQ[_] := False

cubicalHeadSymbol[syntax : syntaxSymbol[_]] := syntax
cubicalHeadSymbol[syntaxApplication[syntaxSymbol[HoldComplete[Subscript]], {constant_, __}]] := cubicalHeadSymbol[constant]

(* GlueType[A, {face -> pair, ...}]: each pair, an element of the sum or {T, e}, elaborated against Σ T : Type u, T ≃ A
   as it is where its face holds *)
elaborateGlueType[baseSyntax_, syntaxApplication[syntaxSymbol[HoldComplete[List]], branches_List]] := Module[{level = newLevelMetavariable[], base},
	base = checkAgainst[baseSyntax, universeSort[normalizeLevel[levelSuccessor[level, 1]]]];
	{
		makeApplication[constantReference[$cubicalNames["GlueType"], {level}], {
			base,
			Construct[cubicalSystem, Function[branch, elaborateGlueBranch[branch, gluePairType[cubicalSum[$elaborationEnvironment], level, base]]] /@ branches]
		}],
		universeSort[normalizeLevel[levelSuccessor[level, 1]]]
	}
]
elaborateGlueType[_, syntax_] := elaborationFailure["`1` is not the system of a Glue type: write {face -> {T, e}, ...}.", syntax]

elaborateGlueBranch[syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {faceSyntax_, pairSyntax_}], pairTypeTerm_] := With[{face = elaborateFace[faceSyntax]},
	{face, checkAgainst[pairOfSyntax[pairSyntax], faceRestrictedType[face, pairTypeTerm]]}
]
elaborateGlueBranch[syntax_, _] := elaborationFailure["`1` is not a branch of a system: write face -> pair.", syntax]

(* {T, e} is the pair of the sum *)
pairOfSyntax[syntaxApplication[syntaxSymbol[HoldComplete[List]], {first_, second_}]] := syntaxApplication[
	toSyntax @@ First[constantStatementRecord[$elaborationEnvironment, cubicalSum[$elaborationEnvironment]]["Constructors"]],
	{first, second}
]
pairOfSyntax[syntax_] := syntax

(* the element of a Glue type: its type is given, or expected *)
elaborateGlueIntroduction[given_, syntaxApplication[syntaxSymbol[HoldComplete[List]], branches_List], valueSyntax_, expected_] := Module[{glueType, arguments},
	glueType = Replace[given, {None :> If[expected === None, None, instantiateMetavariables[expected]], {term_, _} :> term}];
	(* a Glue type given in full is read as written: where a face holds it reduces to the glued type *)
	arguments = Which[
		glueType === None, None,
		given =!= None, glueTypeArguments[$elaborationEnvironment, instantiateMetavariables[glueType]],
		True, glueTypeArguments[$elaborationEnvironment, weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, glueType]]
	];
	If[ arguments === None || Length[branches] =!= Length[First[Last[arguments]]],
		elaborationFailure["GlueIntroduction needs the Glue type it builds an element of, with a term for each face of it: `1`.", syntaxHead[List, branches]]
	];
	Replace[arguments, {level_, base_, system : cubicalSystem[pairs_List]} :> {
		makeApplication[constantReference[$cubicalNames["GlueIntroduction"], {level}], {
			base,
			system,
			Construct[cubicalSystem, MapThread[
				Function[{pair, branch}, {First[pair], checkAgainst[branchValueSyntax[branch], faceRestrictedType[First[pair], pairType[cubicalSum[$elaborationEnvironment], Last[pair]]]]}],
				{pairs, branches}
			]],
			checkAgainst[valueSyntax, base]
		}],
		makeApplication[constantReference[$cubicalNames["GlueType"], {level}], {base, system}]
	}]
]
elaborateGlueIntroduction[_, syntax_, _, _] := elaborationFailure["`1` is not the terms of an element of a Glue type: write {face -> t, ...}.", syntax]

branchValueSyntax[syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {_, value_}]] := value
branchValueSyntax[syntax_] := elaborationFailure["`1` is not a branch of a system: write face -> t.", syntax]

elaborateGlueElimination[given_, gluedSyntax_] := Module[{glued, arguments},
	glued = Replace[given, {None :> elaborateSyntax[gluedSyntax, None], {term_, _} :> {checkAgainst[gluedSyntax, term], term}}];
	arguments = If[ given =!= None,
		glueTypeArguments[$elaborationEnvironment, instantiateMetavariables[Last[glued]]],
		glueTypeArguments[$elaborationEnvironment, weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[Last[glued]]]]
	];
	If[arguments === None, elaborationFailure["`1` is not an element of a Glue type.", gluedSyntax]];
	Replace[arguments, {level_, base_, system_} :> {
		makeApplication[constantReference[$cubicalNames["GlueElimination"], {level}], {base, system, First[glued]}],
		base
	}]
]

(* a face: r == 0 and r == 1, And and Or of faces, True and False, or an element of the interval *)
elaborateFace[syntaxApplication[syntaxSymbol[HoldComplete[Equal]], {variable_, syntaxInteger[endpoint : 0 | 1]}]] := With[
	{element = checkAgainst[variable, intervalConstantTerm["Interval"]]},
	If[endpoint === 1, element, Construct[application, intervalConstantTerm["Reverse"], element]]
]
elaborateFace[syntaxApplication[syntaxSymbol[HoldComplete[head : And | Or]], faces_List]] /; faces =!= {} := Fold[
	Function[{accumulated, next}, makeApplication[intervalConstantTerm[Replace[head, {And -> "Meet", Or -> "Join"}]], {accumulated, next}]],
	elaborateFace /@ faces
]
elaborateFace[syntaxSymbol[HoldComplete[True]]] := intervalEndpoint[1]
elaborateFace[syntaxSymbol[HoldComplete[False]]] := intervalEndpoint[0]
elaborateFace[syntax_] := checkAgainst[syntax, intervalConstantTerm["Interval"]]


(* ::Subsection:: *)
(*Unification*)


unify[a_, b_] := unifyTerms[instantiateMetavariables[a], instantiateMetavariables[b]]

(* two terms with no metavariable unify where the kernel finds them equal, which it decides as it will check them,
   with its offset rule for natural numbers: comparing them here as successors would take a step for each *)
unifyTerms[a_, b_] := Which[
	a === b,
		True,
	FreeQ[{a, b}, _metavariable | _levelMetavariable],
		withKernelCaches[definitionallyEqualQ[$elaborationEnvironment, $elaborationContext, a, b]],
	unassignedMetavariableQ[a],
		assignMetavariable[a, b],
	unassignedMetavariableQ[b],
		assignMetavariable[b, a],
	patternApplicationQ[a],
		assignPattern[a, b],
	patternApplicationQ[b],
		assignPattern[b, a],
	MatchQ[a, _universeSort] && MatchQ[b, _universeSort],
		unifyLevels[First[a], First[b]],
	MatchQ[{a, b}, {_dependentFunctionType, _dependentFunctionType} | {_lambdaAbstraction, _lambdaAbstraction}],
		unifyBinders[a, b],
	True,
		attemptOrRestore[unifySpines[a, b]] || unifyReduced[a, b]
]

unassignedMetavariableQ[metavariable[id_]] := ! KeyExistsQ[$metavariableAssignments, id]
unassignedMetavariableQ[_] := False

(* A metavariable applied to distinct variables of the context, ?f[x, y], unifies with a term t by
   ?f = Function[{x, y}, t]: the most general solution, as in higher-order pattern unification. A
   variable applied to the pattern's variables is that variable: ?f[x, y] against g[x, y], with g a
   variable, gives ?f = g, and so is a constant applied to exactly them, as "not"[a]. A constant
   applied to more keeps its function, so the solution reads (n) ↦ 0 + n rather than Plus[0]. *)
patternApplicationQ[term_] := With[{spine = applicationSpine[term]},
	And[
		unassignedMetavariableQ[First[spine]],
		MatchQ[Last[spine], {__freeVariable}],
		DuplicateFreeQ[Last[spine]],
		AllTrue[Last[spine], Function[variable, KeyExistsQ[$elaborationContext, First[variable]]]]
	]
]

(* the metavariables of value made under the pattern's variables are lifted out of them first, for the solution abstracts them *)
assignPattern[term_, value_] := With[{spine = applicationSpine[term]},
	liftMetavariables[First /@ Last[spine], value] && assignMetavariable[First[spine], etaReducedSolution[First /@ Last[spine], instantiateMetavariables[value]]]
]

(* the trailing arguments of value that are the trailing pattern variables, in order and nowhere else, are dropped with their binders *)
etaReducedSolution[ids_List, value_] := With[{valueSpine = applicationSpine[value]},
	With[
		{
			droppable = LengthWhile[
				Range[Min[Length[ids], Length[Last[valueSpine]]]],
				Function[k, And[
					Last[valueSpine][[-k]] === freeVariable[ids[[-k]]],
					FreeQ[Fold[application, First[valueSpine], Drop[Last[valueSpine], -k]], freeVariable[ids[[-k]]]]
				]]
			]
		},
		With[{dropped = If[MatchQ[First[valueSpine], _freeVariable] || droppable === Length[Last[valueSpine]], droppable, 0]},
			makeLambda[instantiateContext[$elaborationContext], Drop[ids, -dropped], Fold[application, First[valueSpine], Drop[Last[valueSpine], -dropped]]]
		]
	]
]

(* A solution must have the metavariable's type; unifying the two types is what solves universe levels,
   such as the level of Equal in a == b once the type of a is known. It names only variables of the
   context the metavariable was made in. A value that names another variable, or the metavariable itself,
   only inside a redex is beta reduced first: ?b against ((t) ↦ N)[o], the
   codomain of a function of o, is N. A solution whose type does not fit is undone, with what unifying the
   types solved, so that no failure is reported with it in place. *)
assignMetavariable[metavariable[id_], value_] := Replace[admissibleSolution[id, value], {
	None -> False,
	solution_ :> attemptOrRestore[
		$metavariableAssignments[id] = solution;
		With[{valueType = Quiet @ catchKernelFailure[inferType[$elaborationEnvironment, $elaborationContext, solution]]},
			FailureQ[valueType] || ! KeyExistsQ[$metavariableTypes, id] || unify[$metavariableTypes[id], valueType]
		]
	]
}]

admissibleSolution[id_, value_] := If[ admissibleSolutionQ[id, value],
	value,
	With[{reduced = betaNormalize[value]}, If[reduced =!= value && admissibleSolutionQ[id, reduced], reduced, None]]
]

admissibleSolutionQ[id_, value_] := FreeQ[value, metavariable[id]] && withinContextQ[value, Lookup[$metavariableContexts, id, All]]

(* the term an attempt gives, or None with the solutions it recorded undone *)
SetAttributes[attemptOrNone, HoldFirst]
attemptOrNone[attempt_] := With[{assignments = $metavariableAssignments, levels = $levelAssignments, trace = $elaborationTrace},
	Replace[attempt, None :> (
		$metavariableAssignments = assignments;
		$levelAssignments = levels;
		$elaborationTrace = trace;
		None
	)]
]

(* undo the solutions a failed attempt recorded *)
SetAttributes[attemptOrRestore, HoldFirst]
attemptOrRestore[attempt_] := With[{assignments = $metavariableAssignments, levels = $levelAssignments, trace = $elaborationTrace},
	If[ TrueQ[attempt],
		True,
		$metavariableAssignments = assignments;
		$levelAssignments = levels;
		$elaborationTrace = trace;
		False
	]
]

(* a constant's universe levels are unified after its arguments, which often solve their metavariables:
   max(?u, ?v) = 0 is solved once the arguments give ?u = 0 and ?v = 0 *)
unifySpines[a_, b_] := With[{spineA = applicationSpine[a], spineB = applicationSpine[b]},
	And[
		Length[Last[spineA]] == Length[Last[spineB]],
		sameHeadQ[First[spineA], First[spineB]],
		AllTrue[Transpose[{Last[spineA], Last[spineB]}], Function[pair, unify[First[pair], Last[pair]]]],
		unifyHeads[First[spineA], First[spineB]]
	]
]

sameHeadQ[constantReference[name_, levels_List], constantReference[name_, otherLevels_List]] := Length[levels] == Length[otherLevels]
sameHeadQ[a_, b_] := a === b

unifyHeads[constantReference[name_, levels_List], constantReference[name_, otherLevels_List]] :=
	Length[levels] == Length[otherLevels] && AllTrue[Transpose[{levels, otherLevels}], Apply[unifyLevels]]
unifyHeads[a_, b_] := a === b

(* as in the kernel, two function types unify only if their binders have the same quantity *)
unifyBinders[(head : dependentFunctionType | lambdaAbstraction)[name_, domain_, body_, binder_], head_[_, otherDomain_, otherBody_, otherBinder_]] := And[
	head === lambdaAbstraction || binderQuantity[binder] === binderQuantity[otherBinder],
	unify[domain, otherDomain],
	With[{id = freshFreeVariable[]},
		Block[{$elaborationContext = extendContext[$elaborationContext, id, name, instantiateMetavariables[domain], binder]},
			unify[instantiateBoundVariable[body, freeVariable[id]], instantiateBoundVariable[otherBody, freeVariable[id]]]
		]
	]
]

(* as the kernel compares terms: reduced without unfolding definitions first, then with *)
unifyReduced[a_, b_] := With[
	{
		coreA = reducedHeadWithoutUnfolding[$elaborationEnvironment, $elaborationContext, a],
		coreB = reducedHeadWithoutUnfolding[$elaborationEnvironment, $elaborationContext, b]
	},
	If[coreA =!= a || coreB =!= b, unify[coreA, coreB], unifyUnfolded[a, b]]
]

(* a definition at the head of either side is unfolded once first, its recursive calls folded back:
   n + (k + 1) against ?m + 1 gives ?m = n + k, not the recursor that Plus
   unfolds to; only where neither unfolds so do both go to their weak head normal forms *)
unifyUnfolded[a_, b_] := With[{unfoldedA = headUnfolded[a], unfoldedB = headUnfolded[b]},
	If[ unfoldedA =!= None || unfoldedB =!= None,
		unify[Replace[unfoldedA, None -> a], Replace[unfoldedB, None -> b]],
		unifyNormalized[a, b]
	]
]

headUnfolded[term_] := Replace[First[applicationSpine[term]], {
	constantReference[name_, _] /; constantStatementRecord[$elaborationEnvironment, name]["Kind"] === "Definition" :>
		unfoldedApplication[$elaborationEnvironment, $elaborationContext, name, term],
	_ -> None
}]

unifyNormalized[a_, b_] := With[
	{
		reducedA = weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, a],
		reducedB = weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, b]
	},
	Which[
		reducedA =!= a || reducedB =!= b,
			unify[reducedA, reducedB],
		MatchQ[a, _naturalLiteral] || MatchQ[b, _naturalLiteral],
			unifyLiterals[a, b],
		MatchQ[a, _lambdaAbstraction],
			unifyEta[a, b],
		MatchQ[b, _lambdaAbstraction],
			unifyEta[b, a],
		(* the terms elaborated are checked only as elaboration finishes, so the type queries here check; with no
		   metavariable in either, and none solved while the kernel compares, its caches serve this one comparison *)
		FreeQ[{a, b}, _metavariable | _levelMetavariable],
			withKernelCaches[definitionallyEqualQ[$elaborationEnvironment, $elaborationContext, a, b]],
		True,
			False
	]
]

unifyLiterals[a_, b_] := With[{formA = toConstructorForm[$elaborationEnvironment, a], formB = toConstructorForm[$elaborationEnvironment, b]},
	(formA =!= a || formB =!= b) && unify[formA, formB]
]

unifyEta[lambdaAbstraction[name_, domain_, body_, binder_], other_] := With[{id = freshFreeVariable[]},
	Block[{$elaborationContext = extendContext[$elaborationContext, id, name, instantiateMetavariables[domain], binder]},
		unify[instantiateBoundVariable[body, freeVariable[id]], application[other, freeVariable[id]]]
	]
]

unifyLevels[a_, b_] := With[{first = normalizeLevel[instantiateLevels[a]], second = normalizeLevel[instantiateLevels[b]]},
	Which[
		first === second,
			True,
		MatchQ[first, _levelMetavariable],
			assignLevel[first, second],
		MatchQ[second, _levelMetavariable],
			assignLevel[second, first],
		(* the successor is injective: u + 2 = ?w + 1 is u + 1 = ?w *)
		MatchQ[{first, second}, {levelSuccessor[_, _], levelSuccessor[_, _]}],
			With[{common = Min[Last[first], Last[second]]}, unifyLevels[lowerLevel[first, common], lowerLevel[second, common]]],
		(* ?w + 1 = max(u + 1, v + 1) is ?w = max(u, v) *)
		MatchQ[first, levelSuccessor[_levelMetavariable, _]] && loweredLevel[second, Last[first]] =!= None,
			unifyLevels[First[first], loweredLevel[second, Last[first]]],
		MatchQ[second, levelSuccessor[_levelMetavariable, _]] && loweredLevel[first, Last[second]] =!= None,
			unifyLevels[First[second], loweredLevel[first, Last[second]]],
		(* imax(a, b) = 0 holds exactly when b = 0: a statement whose sort must be Prop *)
		MatchQ[{first, second}, {levelImpredicativeMaximum[_, _], 0}],
			unifyLevels[Last[first], 0],
		MatchQ[{first, second}, {0, levelImpredicativeMaximum[_, _]}],
			unifyLevels[Last[second], 0],
		(* max(?u, 1) = 1 holds for ?u at most 1, and ?u = 1 is taken, as a translation that keeps Type at least
		   writes its universes *)
		boundedMaximumQ[first, second],
			assignLevel[SelectFirst[List @@ first, MatchQ[_levelMetavariable]], second],
		boundedMaximumQ[second, first],
			assignLevel[SelectFirst[List @@ second, MatchQ[_levelMetavariable]], first],
		True,
			levelEquivalentQ[first, second]
	]
]

(* a maximum of one unsolved metavariable and parts that are all at most the other level *)
boundedMaximumQ[maximum_, other_] := And[
	MatchQ[maximum, _levelMaximum],
	Count[List @@ maximum, _levelMetavariable] == 1,
	FreeQ[other, _levelMetavariable],
	AllTrue[DeleteCases[List @@ maximum, _levelMetavariable], Function[part, levelLessEqualQ[part, other]]]
]

(* a normal level less k, where every part of it is at least k: max(u + 1, v + 1) less 1 is max(u, v);
   None where a part is not *)
loweredLevel[level_Integer, k_Integer] := If[level >= k, level - k, None]
loweredLevel[levelSuccessor[base_, j_Integer], k_Integer] := Which[j > k, levelSuccessor[base, j - k], j == k, base, True, None]
loweredLevel[levelMaximum[parts__], k_Integer] := With[{lowered = Function[part, loweredLevel[part, k]] /@ {parts}},
	If[MemberQ[lowered, None], None, normalizeLevel[levelMaximum @@ lowered]]
]
loweredLevel[_, _] := None

lowerLevel[levelSuccessor[level_, k_], k_] := level
lowerLevel[levelSuccessor[level_, k_], j_] := levelSuccessor[level, k - j]

assignLevel[levelMetavariable[id_], level_] := (
	$levelAssignments[id] = level;
	True
)

(* Types in two different sorts are told apart by their sorts, as True, a proposition, where a type of TypeUniverse[u]
   is expected: the types themselves may read the same. *)
unifyOrFail[actual_, expected_, syntax_] := If[ ! unify[actual, expected],
	With[
		{
			types = instantiateMetavariables /@ {actual, expected},
			sorts = Quiet @ catchKernelFailure[inferType[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[#]]]& /@ {actual, expected}
		},
		If[ NoneTrue[sorts, FailureQ] && ! unifiableSortsQ @@ sorts,
			kernelFailure[
				"TypeMismatch",
				"`1` has type `2`, whose sort is `4`, but the expected type is `3`, whose sort is `5`.",
				Join[{HoldForm @@ heldFromSyntax[syntax]}, displayCoreTerm[$elaborationEnvironment, $elaborationContext, #]& /@ Join[types, sorts]]
			],
			kernelFailure[
				"TypeMismatch",
				"`1` has type `2`, but the expected type is `3`.",
				Join[{HoldForm @@ heldFromSyntax[syntax]}, displayCoreTerm[$elaborationEnvironment, $elaborationContext, #]& /@ types]
			]
		]
	]
]

(* two sorts that unifying could make the same; unifying them here would solve their levels, so only a trial *)
unifiableSortsQ[first_, second_] := With[{assignments = $metavariableAssignments, levels = $levelAssignments},
	With[{unifiable = TrueQ[unify[first, second]]},
		$metavariableAssignments = assignments;
		$levelAssignments = levels;
		unifiable
	]
]
