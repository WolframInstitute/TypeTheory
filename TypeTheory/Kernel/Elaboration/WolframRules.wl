(* ::Package::"Tags"-><|"BadSymbol" -> <|"Match" -> <|Enabled -> False|>|>|>:: *)

(*
WolframRules: the rules of a Wolfram Language symbol as a term of TypeTheoryEnvironment["WolframLanguage"], what
TypeTheoryFormalize[f, "Meaning" -> "Rules"] declares.

The rules of f are the first nonempty table from DownValues, SubValues, OwnValues and UpValues.
The definition has type Expressions -> OptionType[Expressions]. It gives the right side of the first matching rule,
or "none" where the expression stays as it is. It is

	Function[{Typed[expression, Expressions]}, MatchFirst[MatchSum[rule1, MatchSum[rule2, ...]]]]

each rule a MatchResults of the expressions its right side gives, quoted, its pattern variables the parts they match. The
left side of each rule is translated from the pattern itself, construct by construct:

	_, _h, x_                          the part itself, a Condition on SameQ of its Head and h, the part bound to x
	a literal expression               a Condition on SameQ of the part and the expression, quoted
	h[p1, p2, ...]                     a normal expression: a Condition on its length, then each part by MatchPart
	__, ___, p.., p..., OptionsPattern a prefix of the arguments, every split by "splits" tried, shortest first, or
	                                   longest first under Longest; a named one binds the sequence of its expressions,
	                                   Unevaluated @@ l of type Expressions..., spliced where it is used
	PatternSequence, OrderlessPatternSequence   patterns that take a run of arguments, in turn or in every order
	p | q, Except, p /; c, p?t         MatchSum of the alternatives, a Condition on MatchQ, on SameQ of the
	                                   ExpressionEvaluate of the condition, quoted, and True
	_Integer?Positive and the other sign tests on integer blanks inspect the integer atom directly
	p : d, x_.                         MatchSum of the argument given and the default
	an Orderless head, a Flat head     the arguments in every order, by "permutations"; a pattern for one argument
	                                   also takes a run of two or more, wrapped in the head
	HoldPattern, Verbatim              the pattern inside it, the expression inside it as a literal

The matches are those of the Wolfram Language, in its order, so the first is the rule it applies, but an Association is
an atom and KeyValuePattern does not translate. A name met a second time is a Condition on SameQ; a repeated pattern
that binds names binds them at its first repetition. Every symbol and every atom is data of type Atoms, a symbol by its
full name and any other atom by its value or its InputForm, which nothing declares. The right side is quoted as it is:
the rules give one step of evaluation, and the Wolfram Language evaluates the result further.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[rulesDeclarations]
PackageScoped[rulesMatchFunction]
PackageScoped[predicateMatchFunction]


(* ::Section:: *)
(*Usage Messages*)


predicateMatchFunction::usage = "predicateMatchFunction[name, statements] gives the matching function of a predicate defined by patterns with a final False, or None."

rulesMatchFunction::usage = "rulesMatchFunction[{HoldComplete[rule], ...}] gives HoldComplete of the term of type Expressions -> MatchResults[Expressions] whose results are those of the rules at an expression, in order, or {\"Untranslatable\", rule} for the first rule that does not translate."
rulesDeclarations::usage = "rulesDeclarations[environment, HoldComplete[symbol]] gives declarations for the rules of symbol, named by the table that supplies them."


(* ::Section:: *)
(*Function Definitions*)


rulesDeclarations[environment_, held : HoldComplete[symbol_Symbol]] := Which[
	! constantDeclaredQ[environment, HoldComplete[MatchFirst]],
		kernelFailure["RulesEnvironment", "The rules of `1` are terms of an environment that declares Expressions and MatchFirst, as the prelude does.", {HoldForm[symbol]}],
	True,
		Replace[ruleTable[held], {source_String, statements_List} :> Replace[
			Block[{$rootEnvironment = Append[$rootEnvironment, "Theory" -> environment]},
				Reap[translatedRules[statements], atomDeclaration]
			], {
			{value_HoldComplete, atoms_} :> With[{declarations = Append[
				missingDeclarations[environment, DeleteDuplicates[Catenate[Catenate[atoms]]]],
				rulesDefinition[source, held, sharedQuotations[environment, value]]
			]},
				With[{checked = Quiet[TypeTheoryEnvironment[environment, declarations]]},
					If[ FailureQ[checked],
						throwFailure[Failure["Unformalizable", <|
							"MessageTemplate" -> messageTemplate["The rules of `1` do not check. `2`"],
							"MessageParameters" -> {HoldForm[symbol], checked["Message"]},
							"Cause" -> checked
						|>]],
						declarations
					]
				]
			],
			{{"Untranslatable", rule_}, _} :> kernelFailure["Untranslatable", "The rule `1` does not translate: its pattern has a part without a counterpart in matches.", {rule}]
		}]]
]

(* In a long right side the same name can occur dozens of times.
   A quotation uses one natural number for every character of the
   full name. Share at most 24 symbols, each saving at least 55
   character codes. Applying the bindings gives the original term. *)
quotationNames::usage = "quotationNames[term] gives symbols of the held term, including its heads."

quotationNames[term_HoldComplete] := Cases[term, s_Symbol /; AtomQ[Unevaluated[s]] :> HoldComplete[s], {1, Infinity}, Heads -> True]

sharedQuotations::usage = "sharedQuotations[environment, term] binds symbols repeated in quotations, leaving the names of variables and splice operations alone."

sharedQuotations[environment_, term : HoldComplete[Function[_, _]]] /; LeafCount[term] > 120 := With[
	{symbols = quotationNames[term], outside = ReplaceAll[term, Verbatim[Unevaluated][_] :> 0]},
	{forbidden = Join[quotationNames[outside], {HoldComplete[Unevaluated], HoldComplete[Apply],
		HoldComplete[Sequence], HoldComplete[Prepend]}]},
	{groups = KeyDrop[Counts[symbols], forbidden]},
	{savings = Association[KeyValueMap[Function[{name, count},
		If[count >= 3 && ! constantDeclaredQ[environment, name], name -> (count - 1) quotationLength[name], Nothing]
	], groups]]},
	{selected = Take[Keys[ReverseSort[Select[savings, Function[codes, codes >= 55]]]], UpTo[24]]},
	If[selected === {}, term, Block[{$partCount = 0},
		With[{parameters = Table[freshVariable["quotation"], {Length[selected]}]},
			If[ContainsNone[parameters, symbols], shareSymbols[term, selected, parameters], term]
		]
	]]
]
sharedQuotations[_, term_] := term

quotationLength::usage = "quotationLength[held] counts the characters of a symbol's full name."

quotationLength[HoldComplete[symbol_Symbol]] := StringLength[Context[Unevaluated[symbol]]] + StringLength[SymbolName[Unevaluated[symbol]]]

shareSymbols::usage = "shareSymbols[term, names, variables] abstracts the names over variables of type Expressions and supplies their quotations."

shareSymbols[term_HoldComplete, names_List, variables_List] := Replace[
	{ReplaceAll[term, MapThread[renaming, {names, variables}]],
		Apply[Join, Map[Replace[HoldComplete[v_] :> HoldComplete[Typed[v, Expressions]]], variables]],
		Apply[Join, Map[quotation, names]]},
	{HoldComplete[Function[domain_, body_]], HoldComplete[types__], HoldComplete[values__]} :>
		HoldComplete[Function[domain, Function[{types}, body][values]]]
]

(* Keep the original reading wherever a symbol has DownValues. For an accessor such as
   shape[vertices]["Vertices"], match the whole expression down through the head at position 0. *)
ruleTable::usage = "ruleTable[held] gives the name of the value table and its statements in matching order."

(* A rewrite describes one table of a symbol, including the symbol itself
   if its only definitions are its own values. The rules remain held. *)
ruleTable[HoldComplete[symbol_Symbol]] := With[{statements = definitionStatements[symbol]},
	Which[
		statements =!= {}, {"DownValues", statements},
		SubValues[symbol] =!= {}, {"SubValues", Cases[SubValues[symbol], rule_RuleDelayed :> HoldComplete[rule]]},
		OwnValues[symbol] =!= {}, {"OwnValues", Cases[OwnValues[symbol], rule_RuleDelayed :> HoldComplete[rule]]},
		UpValues[symbol] =!= {}, {"UpValues", Cases[UpValues[symbol], rule_RuleDelayed :> HoldComplete[rule]]},
		True, {"DownValues", {}}
	]
]

(* by the symbol's name, without its context, which is where it was defined and would change the name with it; the atoms
   keep their full names, as two symbols of one name in two contexts are different expressions *)
rulesName[source_String, HoldComplete[symbol_Symbol]] := source <> "[" <> SymbolName[Unevaluated[symbol]] <> "]"

rulesDefinition[source_String, held_, HoldComplete[value_]] := With[{name = rulesName[source, held]}, TypeTheoryDefinition[name, Typed[value, Expressions -> OptionType[Expressions]]]]

(* the value of the rules, or {"Untranslatable", rule} for the first rule that does not translate *)
translatedRules[statements_List] := Catch[
	Replace[ruleMatch /@ statements, {
		{} :> HoldComplete[Function[{Typed[expression, Expressions]}, Typed["none", OptionType[Expressions]]]],
		matches_List :> firstMatch[sumOf[matches]]
	}],
	untranslatableRule
]

firstMatch[HoldComplete[sum_]] := HoldComplete[Function[{Typed[expression, Expressions]}, MatchFirst[sum]]]
matchFunction[HoldComplete[sum_]] := HoldComplete[Function[{Typed[expression, Expressions]}, sum]]

(* rules written as a term, lhs -> rhs and lhs :> rhs, as Replace takes them: the function from an expression to the
   results of every rule that matches it, in order, the left side of each matched as a whole, head included *)
rulesMatchFunction[rules_List] := Catch[
	Replace[ruleMatch /@ rules, {
		{} :> HoldComplete[Function[{Typed[expression, Expressions]}, Typed[{}, MatchResults[Expressions]]]],
		matches_List :> matchFunction[sumOf[matches]]
	}],
	untranslatableRule
]

(* A predicate with one or more True clauses and a final False
   recognizes the union of the patterns of its True clauses.
   The match must compute without asking the evaluator. *)
predicateMatchFunction[HoldComplete[symbol_Symbol], statements_List] := If[
	Length[statements] < 2 ||
		! MatchQ[Last[statements], HoldComplete[SetDelayed[Verbatim[HoldPattern][symbol[
			Verbatim[Blank][] | Verbatim[BlankNullSequence][]
		]], False]]] ||
		! FreeQ[Attributes[symbol], Flat | Orderless | Listable],
	None,
	With[{patterns = Cases[Most[statements],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][symbol[pattern_]], True]] :> HoldComplete[RuleDelayed[pattern, True]]
	]},
		If[Length[patterns] =!= Length[statements] - 1 || ! FreeQ[patterns, _Optional | _OptionsPattern],
			None,
			Replace[Block[{$readingPredicate = True}, rulesMatchFunction[patterns]], {
				value_HoldComplete /; FreeQ[value, ExpressionEvaluate] :> value,
				_ -> None
			}]
		]
	]
]

(* DownValues and standalone rules match the entire left side. An expression of the right length
   can still have the wrong head, and x_f binds the whole expression rather than its arguments. *)
ruleMatch[HoldComplete[(Rule | RuleDelayed)[lhs_, rhs_]]] := ruleMatch[HoldComplete[lhs], HoldComplete[rhs], HoldForm[lhs :> rhs]]
ruleMatch[HoldComplete[SetDelayed[Verbatim[HoldPattern][lhs_], rhs_]]] := ruleMatch[HoldComplete[lhs], HoldComplete[rhs], HoldForm[lhs := rhs]]
ruleMatch[left_HoldComplete, right_HoldComplete, source_] := Replace[
	Catch[Block[{$partCount = 0}, patternMatch[left, HoldComplete[expression], $rootEnvironment, ruleFinal[right]]], untranslatable],
	Except[_HoldComplete] :> Throw[{"Untranslatable", source}, untranslatableRule]
]

(* a right side lhs := value /; test is the value where the test is True *)
ruleFinal[HoldComplete[Verbatim[Condition][value_, test_]]] := Function[environment,
	conditioned[valuesOf[quoted[HoldComplete[value], environment]], truthTest[HoldComplete[test], environment]]
]
ruleFinal[value_HoldComplete] := Function[environment, valuesOf[quoted[value, environment]]]

valuesOf[HoldComplete[e_]] := HoldComplete[MatchValue[e]]

(* the names bound so far and the variables of the parts matched, each {HoldComplete[variable], kind}, kind "Expression"
   or "Sequence"; the expression the rules are applied to is the variable expression.
   Reading all the rules of a symbol also supplies the theory whose decisions the tests may use. *)
$rootEnvironment = <|"Names" -> <||>, "Locals" -> <|"expression" -> {HoldComplete[expression], "Expression"}|>|>

$partCount = 0

freshVariable[name_String] := ToExpression[Context[expression] <> name <> ToString[++$partCount], InputForm, HoldComplete]

withLocal[environment_, HoldComplete[variable_], kind_String] := Join[environment, <|"Locals" -> Append[environment["Locals"], ToString[Unevaluated[variable], InputForm] -> {HoldComplete[variable], kind}]|>]
withName[environment_, name_String, binding : {HoldComplete[variable_], kind_String}] := withLocal[Join[environment, <|"Names" -> Append[environment["Names"], name -> binding]|>], HoldComplete[variable], kind]

(* Record the pattern along with the exact binding. A different
   binding for the same name, including a default, gets no such fact. *)
withExpression::usage = "withExpression[environment, name, value, pattern] binds one expression and records the head guaranteed by its pattern."

withExpression[environment_, name_, value_, pattern_] := With[
	{inner = withName[environment, name, {value, "Expression"}]},
	{kind = Replace[pattern, {
		HoldComplete[Verbatim[Blank][Integer]] -> Integer,
		HoldComplete[Verbatim[Blank][List] | _List] -> List,
		_ -> None
	}]},
	If[kind === None, inner,
		Append[inner, "Heads" -> Append[Lookup[environment, "Heads", <||>], name -> {value, kind}]]
	]
]

constrainedBinding::usage = "constrainedBinding[environment, name, head] gives the quoted expression if the pattern fixes its head, and None otherwise."

constrainedBinding[environment_, name_String, head_] := Replace[Lookup[Lookup[environment, "Heads", <||>], name, None], {
	{value_HoldComplete, head} /; environment["Names"][name] === {value, "Expression"} :> value,
	_ -> None
}]

SetAttributes[heldList, HoldAllComplete]
heldList[elements___] := HoldComplete /@ Unevaluated[{elements}]


(* ::Subsection:: *)
(*Patterns*)


(* The match of a pattern at an expression, a variable of type Expressions, continued by a function of the environment,
   which gives the match of what follows. A pattern that matches in several ways has a MatchSum of its ways, in the order
   the Wolfram Language tries them: the splits of a sequence, shortest first, the permutations of the arguments of an
   Orderless head, and an Optional argument given before it is left out. *)

patternMatch[HoldComplete[Verbatim[HoldPattern][p_]], v_, environment_, k_] := patternMatch[HoldComplete[p], v, environment, k]
patternMatch[HoldComplete[Verbatim[Blank][]], _, environment_, k_] := k[environment]
patternMatch[HoldComplete[Verbatim[Blank][head_]], v_, environment_, k_] := conditioned[k[environment], sameTest[headOf[v], headAtom[HoldComplete[head], environment]]]
patternMatch[HoldComplete[Verbatim[Pattern][x_Symbol, p_]], v_, environment_, k_] := With[{name = fullName[x]}, Replace[environment["Names"][name], {
	{bound_HoldComplete, "Expression"} :> patternMatch[HoldComplete[p], v, environment, Function[inner, conditioned[k[inner], sameTest[v, bound]]]],
	{_, "Sequence"} :> Throw[None, untranslatable],
	_Missing :> patternMatch[HoldComplete[p], v, withExpression[environment, name, v, HoldComplete[p]], k]
}]]
patternMatch[HoldComplete[Verbatim[Condition][p_, c_]], v_, environment_, k_] :=
	patternMatch[HoldComplete[p], v, environment, Function[inner, conditioned[k[inner], truthTest[HoldComplete[c], inner]]]]
patternMatch[HoldComplete[Verbatim[PatternTest][p_, test_]], v_, environment_, k_] :=
	patternMatch[HoldComplete[p], v, environment, Function[inner, conditioned[k[inner], argumentTest[HoldComplete[p], HoldComplete[test], v, inner]]]]
(* alternatives that bind names are each a way to match; alternatives that bind none are one test, as the Wolfram
   Language matches _Integer | _ once, not once for each alternative that matches *)
patternMatch[HoldComplete[Verbatim[Alternatives][alternatives__]], v_, environment_, k_] /; FreeQ[Unevaluated[{alternatives}], _Pattern] :=
	conditioned[k[environment], matchTest[sumOf[Function[alternative, patternMatch[alternative, v, environment, Function[inner, valuesOf[v]]]] /@ heldList[alternatives]]]]
patternMatch[HoldComplete[Verbatim[Alternatives][alternatives__]], v_, environment_, k_] :=
	sumOf[Function[alternative, patternMatch[alternative, v, environment, k]] /@ heldList[alternatives]]
patternMatch[HoldComplete[Verbatim[Except][c_]], v_, environment_, k_] := conditioned[k[environment], notTest[matchTest[patternMatch[HoldComplete[c], v, environment, Function[inner, valuesOf[v]]]]]]
patternMatch[HoldComplete[Verbatim[Except][c_, p_]], v_, environment_, k_] :=
	conditioned[patternMatch[HoldComplete[p], v, environment, k], notTest[matchTest[patternMatch[HoldComplete[c], v, environment, Function[inner, valuesOf[v]]]]]]
patternMatch[HoldComplete[Verbatim[Verbatim][e_]], v_, environment_, k_] := conditioned[k[environment], sameTest[v, quoted[HoldComplete[e], environment]]]
patternMatch[HoldComplete[(Verbatim[Optional] | Verbatim[Longest] | Verbatim[Shortest] | Verbatim[PatternSequence])[p_, ___]], v_, environment_, k_] := patternMatch[HoldComplete[p], v, environment, k]
(* any other pattern: an expression without a pattern in it is matched by itself, and a normal expression h[a, ...] by
   its head, a symbol tested at once, then its arguments *)
patternMatch[held : HoldComplete[p_], v_, environment_, k_] := Which[
	sequencePatternQ[held] || ! FreeQ[Unevaluated[p], _KeyValuePattern],
		Throw[None, untranslatable],
	literalQ[held],
		conditioned[k[environment], sameTest[v, quoted[held, environment]]],
	MatchQ[held, HoldComplete[_[___]]],
		normalMatch[held, v, environment, k],
	True,
		Throw[None, untranslatable]
]

(* h[p1, ...], a symbol h tested at once, or any other head matched as the part 0 *)
normalMatch[HoldComplete[head_Symbol[arguments___]], v_, environment_, k_] :=
	argumentsMatch[v, HoldComplete[head], heldList[arguments], environment, k, sameTest[headOf[v], headAtom[HoldComplete[head], environment]]]
normalMatch[HoldComplete[head_[arguments___]], v_, environment_, k_] := With[{variable = partVariable[HoldComplete[head], environment, "head"]},
	partTerm[v, 0, variable, patternMatch[HoldComplete[head], variable, withLocal[environment, variable, "Expression"], Function[inner, argumentsMatch[v, None, heldList[arguments], inner, k]]]]
]

(* the arguments of the expression v against the patterns: a fixed number of them, parts at positions, or a list with
   sequences matched by its splits; the arguments of an Orderless head in every order *)
argumentsMatch[v_, head_, patterns_List, environment_, k_] := argumentsMatch[v, head, patterns, environment, k, None]
argumentsMatch[v_, head_, patterns0_List, environment_, k_, headTest_] := With[{patterns = defaultsFilled[head, patterns0], attributes = headAttributes[head]},
	Which[
		MemberQ[attributes, Orderless],
			With[{permuted = freshVariable["arguments"]},
				conditioned[
					bindTerm[permutationsOf[v], permuted, HoldComplete[{Expressions}],
						listMatch[patterns, permuted, withLocal[environment, permuted, "Sequence"], k, flatHead[head, attributes]]],
					andTests[notAtom[v], headTest]
				]
			],
		fixedArgumentsQ[patterns] && ! MemberQ[attributes, Flat],
			fixedArguments[v, patterns, environment, k, headTest],
		True,
			conditioned[listMatch[patterns, argumentsOf[v], environment, k, flatHead[head, attributes]], andTests[notAtom[v], headTest]]
	]
]

notAtom[HoldComplete[e_]] := HoldComplete[Not[AtomQ[e]]]
argumentsOf[HoldComplete[e_]] := HoldComplete[{ExpressionArguments[e]}]
permutationsOf[HoldComplete[e_]] := HoldComplete["permutations"[{ExpressionArguments[e]}]]
andTests[test_, None] := test
andTests[HoldComplete[a_], HoldComplete[b_]] := HoldComplete[And[a, b]]

headAttributes[HoldComplete[head_Symbol]] := Attributes[head]
headAttributes[_] := {}
flatHead[HoldComplete[head_Symbol], attributes_] /; MemberQ[attributes, Flat] := HoldComplete[head]
flatHead[_, _] := None

(* x_. takes the default of its head at its position, Default[f, i, n], Default[f, i] or Default[f] *)
defaultsFilled[head_, patterns_List] := MapIndexed[Function[{pattern, position}, Replace[pattern, {
	HoldComplete[Verbatim[Optional][p_]] :> withDefault[HoldComplete[p], defaultValue[head, First[position], Length[patterns]]],
	other_ :> other
}]], patterns]
withDefault[HoldComplete[p_], HoldComplete[d_]] := HoldComplete[Optional[p, d]]
withDefault[HoldComplete[p_], None] := HoldComplete[Optional[p]]
defaultValue[HoldComplete[head_Symbol], i_Integer, n_Integer] := Replace[
	Select[{HoldComplete @@ {Default[head, i, n]}, HoldComplete @@ {Default[head, i]}, HoldComplete @@ {Default[head]}}, FreeQ[#, Default] &],
	{{d_, ___} :> d, {} :> None}
]
defaultValue[_, _, _] := None

(* a pattern that takes a sequence of arguments, and one that takes a run of them in one way, which a fixed number of
   arguments around it leaves no choice for *)
sequencePatternQ[HoldComplete[Verbatim[Pattern][_Symbol, p_]]] := sequencePatternQ[HoldComplete[p]]
sequencePatternQ[HoldComplete[(Verbatim[Condition] | Verbatim[PatternTest] | Verbatim[HoldPattern] | Verbatim[Longest] | Verbatim[Shortest])[p_, ___]]] := sequencePatternQ[HoldComplete[p]]
sequencePatternQ[HoldComplete[_BlankSequence | _BlankNullSequence | _Repeated | _RepeatedNull | _PatternSequence | _OrderlessPatternSequence | _OptionsPattern]] := True
sequencePatternQ[HoldComplete[Verbatim[Alternatives][alternatives__]]] := AnyTrue[heldList[alternatives], sequencePatternQ]
sequencePatternQ[_] := False

simpleSequenceQ[HoldComplete[Verbatim[Pattern][_Symbol, p_]]] := simpleSequenceQ[HoldComplete[p]]
simpleSequenceQ[HoldComplete[Verbatim[PatternTest][p_, _]]] := simpleSequenceQ[HoldComplete[p]]
simpleSequenceQ[HoldComplete[(Verbatim[HoldPattern] | Verbatim[Longest] | Verbatim[Shortest])[p_]]] := simpleSequenceQ[HoldComplete[p]]
simpleSequenceQ[HoldComplete[_BlankSequence | _BlankNullSequence | _OptionsPattern]] := True
simpleSequenceQ[HoldComplete[(Verbatim[Repeated] | Verbatim[RepeatedNull])[p_, ___]]] := FreeQ[Unevaluated[p], _Pattern]
simpleSequenceQ[HoldComplete[Verbatim[Pattern][_Symbol, (Verbatim[Repeated] | Verbatim[RepeatedNull])[p_, ___]]]] := FreeQ[Unevaluated[p], _Pattern]
simpleSequenceQ[_] := False

fixedArgumentsQ[patterns_List] := With[{sequences = Select[patterns, sequencePatternQ]},
	sequences === {} || (Length[sequences] == 1 && simpleSequenceQ[First[sequences]] && FreeQ[patterns, HoldComplete[_Optional]])
] && FreeQ[patterns, HoldComplete[_Optional]]

literalQ[HoldComplete[p_]] := FreeQ[Unevaluated[p],
	_Pattern | _Blank | _BlankSequence | _BlankNullSequence | _Alternatives | _Condition | _PatternTest | _Except | _Optional |
	_Repeated | _RepeatedNull | _PatternSequence | _OrderlessPatternSequence | _Longest | _Shortest | _Verbatim | _HoldPattern |
	_KeyValuePattern | _OptionsPattern
]

(* a fixed number of arguments, each at its position, or with one sequence among them, the arguments between those
   before it and those after *)
fixedArguments[v_, patterns_List, environment_, k_, headTest_] := With[
	{n = Length[patterns], s = FirstPosition[patterns, _?sequencePatternQ, {None}, {1}][[1]]},
	If[ s === None,
		conditioned[partsMatch[v, patterns, Range[n], environment, k], andTests[lengthTest[v, lengthEquals[n]], headTest]],
		conditioned[
			partsMatch[v, Delete[patterns, s], Join[Range[s - 1], Range[s - n, -1]], environment,
				Function[inner, sequenceMatch[lengthChecked[patterns[[s]]], Evaluate[sequenceTerm[v, s, n - s]], inner, k]]],
			andTests[lengthTest[v, lengthAtLeast[n - 1 + minimumLength[patterns[[s]]]]], headTest]
		]
	]
]

(* the sequence among fixed arguments, whose least length the length of the arguments checks already *)
lengthChecked[held_HoldComplete] := Replace[held, {Verbatim[BlankSequence][h___] :> BlankNullSequence[h], Verbatim[Repeated][q_] :> RepeatedNull[q]}, {1, 2}]

lengthEquals[n_Integer] := Function[e, HoldComplete[DecideProposition[Length[{ExpressionArguments[e]}] == n]], HoldAllComplete]
lengthAtLeast[0] := Function[e, HoldComplete[True], HoldAllComplete]
lengthAtLeast[n_Integer] := Function[e, HoldComplete[DecideProposition[n <= Length[{ExpressionArguments[e]}]]], HoldAllComplete]

minimumLength[HoldComplete[(Verbatim[Pattern] | Verbatim[HoldPattern] | Verbatim[Longest] | Verbatim[Shortest])[___, p_]]] := minimumLength[HoldComplete[p]]
minimumLength[HoldComplete[Verbatim[PatternTest][p_, _]]] := minimumLength[HoldComplete[p]]
minimumLength[HoldComplete[_BlankSequence | _Repeated]] := 1
minimumLength[_] := 0

(* the parts at the positions, a negative position counted from the end, each matched by its pattern in turn *)
partsMatch[_, {}, {}, environment_, k_] := k[environment]
partsMatch[v_, {pattern_, patterns___}, {position_, positions___}, environment_, k_] := With[{variable = partVariable[pattern, environment, "part"]},
	partTerm[v, position, variable, patternMatch[pattern, variable, withLocal[environment, variable, "Expression"], Function[inner, partsMatch[v, {patterns}, {positions}, inner, k]]]]
]

(* the variable of a part: the name of the pattern that binds it, where that name is free, or a new one *)
partVariable[HoldComplete[(Verbatim[Pattern])[x_Symbol, _]], environment_, _] /; ! KeyExistsQ[environment["Names"], fullName[x]] := HoldComplete[x]
partVariable[HoldComplete[(Verbatim[Condition] | Verbatim[PatternTest] | Verbatim[HoldPattern])[p_, ___]], environment_, base_] := partVariable[HoldComplete[p], environment, base]
partVariable[_, _, base_String] := freshVariable[base]

partTerm[HoldComplete[v_], k_Integer, HoldComplete[variable_], HoldComplete[body_]] /; k >= 0 := HoldComplete[MatchPart[v, k, Function[{Typed[variable, Expressions]}, body]]]
partTerm[HoldComplete[v_], k_Integer, HoldComplete[variable_], HoldComplete[body_]] := With[{index = -k - 1},
	HoldComplete[MatchBind["matchElement"[Reverse[{ExpressionArguments[v]}], index], Function[{Typed[variable, Expressions]}, body]]]
]

bindTerm[HoldComplete[m_], HoldComplete[variable_], HoldComplete[type_], HoldComplete[body_]] := HoldComplete[MatchBind[m, Function[{Typed[variable, type]}, body]]]


(* ::Subsection:: *)
(*Sequences of arguments*)


(* the patterns against a list of expressions, each taking its arguments in turn, the list used up at the end *)
listMatch[{}, HoldComplete[l_], environment_, k_, _] := conditioned[k[environment], HoldComplete[DecideProposition[Length[l] == 0]]]
listMatch[{HoldComplete[Verbatim[PatternSequence][elements___]], rest___}, l_, environment_, k_, flat_] := listMatch[Join[heldList[elements], {rest}], l, environment, k, flat]
listMatch[{HoldComplete[Verbatim[HoldPattern][p_]], rest___}, l_, environment_, k_, flat_] := listMatch[{HoldComplete[p], rest}, l, environment, k, flat]
listMatch[{pattern_HoldComplete, rest___}, l_, environment_, k_, flat_] :=
	elementMatch[pattern, l, environment, Function[{inner, remaining}, listMatch[{rest}, remaining, inner, k, flat]], flat]

(* the arguments one pattern takes from the front of a list: k[environment, the rest of the list] *)
elementMatch[HoldComplete[Verbatim[Condition][p_, c_]], l_, environment_, k_, flat_] :=
	elementMatch[HoldComplete[p], l, environment, Function[{inner, remaining}, conditioned[k[inner, remaining], truthTest[HoldComplete[c], inner]]], flat]
elementMatch[HoldComplete[Verbatim[HoldPattern][p_]], l_, environment_, k_, flat_] := elementMatch[HoldComplete[p], l, environment, k, flat]
elementMatch[HoldComplete[Verbatim[Alternatives][alternatives__]], l_, environment_, k_, flat_] /; sequencePatternQ[HoldComplete[Alternatives[alternatives]]] :=
	sumOf[Function[alternative, elementMatch[alternative, l, environment, k, flat]] /@ heldList[alternatives]]
(* an Optional argument is given, or left out for its default *)
elementMatch[HoldComplete[Verbatim[Optional][p_, d_]], l_, environment_, k_, flat_] := sumOf[{
	elementMatch[HoldComplete[p], l, environment, k, flat],
	defaultMatch[HoldComplete[p], HoldComplete[d], environment, Function[inner, k[inner, l]]]
}]
(* x_. of a head without a default must be given *)
elementMatch[HoldComplete[Verbatim[Optional][p_]], l_, environment_, k_, flat_] := elementMatch[HoldComplete[p], l, environment, k, flat]
elementMatch[HoldComplete[Verbatim[Longest][p_]], l_, environment_, k_, _] := splitMatch[HoldComplete[p], l, environment, k, "longestSplits"]
elementMatch[HoldComplete[Verbatim[Shortest][p_]], l_, environment_, k_, _] := splitMatch[HoldComplete[p], l, environment, k, "splits"]
elementMatch[pattern_HoldComplete, l_, environment_, k_, flat_] := If[sequencePatternQ[pattern], splitMatch[pattern, l, environment, k, "splits"], singleMatch[pattern, l, environment, k, flat]]

(* one argument, the first of the list; under a Flat head, also a run of two or more wrapped in it *)
singleMatch[pattern_HoldComplete, HoldComplete[l_], environment_, k_, flat_] := With[{variable = partVariable[pattern, environment, "part"]},
	sumOf[{
		bindTerm[HoldComplete["matchElement"[l, 0]], variable, HoldComplete[Expressions],
			patternMatch[pattern, variable, withLocal[environment, variable, "Expression"], Function[inner, k[inner, HoldComplete[Drop[l, 1]]]]]],
		If[flat === None, Nothing, flatRunMatch[pattern, HoldComplete[l], environment, k, flat]]
	}]
]

flatRunMatch[pattern_, HoldComplete[l_], environment_, k_, head_HoldComplete] := With[{pair = freshVariable["split"]},
	bindTerm[HoldComplete["splits"[l]], pair, HoldComplete[CartesianProductType[{Expressions}, {Expressions}]], flatRun[pattern, pair, environment, k, head]]
]

(* the run, the first of the split p, of two or more arguments, wrapped in the head *)
flatRun[pattern_, HoldComplete[p_], environment_, k_, HoldComplete[head_]] := With[{run = freshVariable["run"]},
	conditioned[
		bindTerm[HoldComplete[MatchValue[Construct[Unevaluated[head], Sequence @@ p[[1]]]]], run, HoldComplete[Expressions],
			patternMatch[pattern, run, withLocal[environment, run, "Expression"], Function[inner, k[inner, HoldComplete[p[[2]]]]]]],
		HoldComplete[DecideProposition[2 <= Length[p[[1]]]]]
	]
]

(* the default of a pattern left out: its name, if it has one, bound to the default *)
defaultMatch[HoldComplete[(Verbatim[Condition] | Verbatim[PatternTest] | Verbatim[HoldPattern])[p_, ___]], d_, environment_, k_] := defaultMatch[HoldComplete[p], d, environment, k]
defaultMatch[HoldComplete[Verbatim[Pattern][x_Symbol, _]], HoldComplete[d_], environment_, k_] := With[{name = fullName[x]},
	bindTerm[valuesOf[quoted[HoldComplete[d], environment]], HoldComplete[x], HoldComplete[Expressions], k[withName[environment, name, {HoldComplete[x], "Expression"}]]]
]
defaultMatch[_, _, environment_, k_] := k[environment]

(* a sequence pattern takes a prefix of the list, every split tried in order *)
splitMatch[pattern_, HoldComplete[l_], environment_, k_, splits_String] := With[{pair = freshVariable["split"]},
	bindTerm[HoldComplete[splits[l]], pair, HoldComplete[CartesianProductType[{Expressions}, {Expressions}]], splitPrefix[pattern, pair, withLocal[environment, pair, "Pair"], k]]
]

(* the sequence pattern against the prefix of the split p, what follows against the rest *)
splitPrefix[pattern_, HoldComplete[p_], environment_, k_] := sequenceMatch[pattern, HoldComplete[p[[1]]], environment, Function[inner, k[inner, HoldComplete[p[[2]]]]]]

(* a sequence pattern against the whole of a list *)
sequenceMatch[HoldComplete[Verbatim[Pattern][x_Symbol, p_]], s_, environment_, k_] := With[{name = fullName[x]},
	If[KeyExistsQ[environment["Names"], name], Throw[None, untranslatable]];
	sequenceMatch[HoldComplete[p], s, environment, Function[inner,
		bindTerm[sequenceValue[s], HoldComplete[x], HoldComplete[Expressions...], k[withName[inner, name, {HoldComplete[x], "Sequence"}]]]
	]]
]
(* A test on a sequence, as in {__?NumericQ}, is a test of each of its members. Bind the
   sequence only once. An empty sequence has no member on which to run a test. *)
sequenceMatch[HoldComplete[Verbatim[PatternTest][p_, test_]], s_, environment_, k_] /; sequencePatternQ[HoldComplete[p]] :=
	sequenceMatch[HoldComplete[p], s, environment, Function[inner,
		conditioned[k[inner], everyMatch[sequenceEntryTest[HoldComplete[p], HoldComplete[test]], s, inner]]
	]]
sequenceMatch[HoldComplete[Verbatim[Condition][p_, c_]], s_, environment_, k_] := sequenceMatch[HoldComplete[p], s, environment, Function[inner, conditioned[k[inner], truthTest[HoldComplete[c], inner]]]]
sequenceMatch[HoldComplete[(Verbatim[HoldPattern] | Verbatim[Longest] | Verbatim[Shortest])[p_]], s_, environment_, k_] := sequenceMatch[HoldComplete[p], s, environment, k]
sequenceMatch[HoldComplete[Verbatim[BlankSequence][]], s_, environment_, k_] := conditioned[k[environment], lengthOfAtLeast[s, 1]]
sequenceMatch[HoldComplete[Verbatim[BlankSequence][head_]], s_, environment_, k_] :=
	conditioned[k[environment], andTests[lengthOfAtLeast[s, 1], everyHead[s, headAtom[HoldComplete[head], environment], True]]]
sequenceMatch[HoldComplete[Verbatim[BlankNullSequence][]], _, environment_, k_] := k[environment]
sequenceMatch[HoldComplete[Verbatim[BlankNullSequence][head_]], s_, environment_, k_] := conditioned[k[environment], everyHead[s, headAtom[HoldComplete[head], environment], True]]
(* a repeated pattern that binds names binds them at its first repetition, and every other must bind the same *)
sequenceMatch[HoldComplete[(Verbatim[Repeated] | Verbatim[RepeatedNull])[p_, spec___]], HoldComplete[s_], environment_, k_] /; ! FreeQ[Unevaluated[p], _Pattern] :=
	With[{first = freshVariable["first"]},
		conditioned[
			bindTerm[HoldComplete["matchElement"[s, 0]], first, HoldComplete[Expressions],
				patternMatch[HoldComplete[p], first, withLocal[environment, first, "Expression"], Function[inner, conditioned[k[inner], everyMatch[HoldComplete[p], HoldComplete[Drop[s, 1]], inner]]]]],
			repetitionsTest[HoldComplete[s], {spec}, 1]
		]
	]
sequenceMatch[HoldComplete[Verbatim[Repeated][p_, spec___]], s_, environment_, k_] := conditioned[k[environment], andTests[repetitionsTest[s, {spec}, 1], everyMatch[HoldComplete[p], s, environment]]]
sequenceMatch[HoldComplete[Verbatim[RepeatedNull][p_, spec___]], s_, environment_, k_] := conditioned[k[environment], andTests[repetitionsTest[s, {spec}, 0], everyMatch[HoldComplete[p], s, environment]]]
sequenceMatch[HoldComplete[Verbatim[OptionsPattern][___]], s_, environment_, k_] := conditioned[k[environment], everyMatch[HoldComplete[_Rule | _RuleDelayed | _List], s, environment]]
sequenceMatch[HoldComplete[Verbatim[PatternSequence][elements___]], s_, environment_, k_] := listMatch[heldList[elements], s, environment, k, None]
sequenceMatch[HoldComplete[Verbatim[OrderlessPatternSequence][elements___]], HoldComplete[s_], environment_, k_] := With[{permuted = freshVariable["arguments"]},
	bindTerm[HoldComplete["permutations"[s]], permuted, HoldComplete[{Expressions}], listMatch[heldList[elements], permuted, withLocal[environment, permuted, "Sequence"], k, None]]
]
sequenceMatch[HoldComplete[Verbatim[Alternatives][alternatives__]], s_, environment_, k_] := sumOf[Function[alternative, sequenceMatch[alternative, s, environment, k]] /@ heldList[alternatives]]
(* a pattern of one expression as a sequence takes exactly one *)
sequenceMatch[pattern_HoldComplete, s_, environment_, k_] := listMatch[{pattern}, s, environment, k, None]

(* the expressions of a list as one sequence, as a sequence pattern binds them *)
sequenceValue[HoldComplete[l_]] := HoldComplete[MatchValue[Unevaluated @@ l]]

lengthOfAtLeast[HoldComplete[s_], n_Integer] := HoldComplete[DecideProposition[n <= Length[s]]]
repetitionsTest[s_, {}, minimum_] := If[minimum == 0, None, lengthOfAtLeast[s, minimum]]
repetitionsTest[HoldComplete[s_], {max_Integer}, minimum_] := HoldComplete[DecideProposition[minimum <= Length[s] && Length[s] <= max]]
repetitionsTest[HoldComplete[s_], {{n_Integer}}, _] := HoldComplete[DecideProposition[Length[s] == n]]
repetitionsTest[HoldComplete[s_], {{min_Integer, max_Integer}}, _] := HoldComplete[DecideProposition[min <= Length[s] && Length[s] <= max]]
repetitionsTest[HoldComplete[s_], {{min_Integer, Infinity}}, _] := HoldComplete[DecideProposition[min <= Length[s]]]
repetitionsTest[_, _, _] := Throw[None, untranslatable]

andTests[None, test_] := test

(* whether every expression of a list matches a pattern whose names are bound already *)
everyMatch[HoldComplete[p_], HoldComplete[s_], environment_] := With[{first = freshVariable["element"], others = freshVariable["others"], result = freshVariable["result"]},
	If[! SubsetQ[Keys[environment["Names"]], Cases[Unevaluated[p], Verbatim[Pattern][x_Symbol, _] :> fullName[x], {0, Infinity}]], Throw[None, untranslatable]];
	everyTerm[first, others, result, matchTest[patternMatch[HoldComplete[p], first, withLocal[environment, first, "Expression"], Function[inner, valuesOf[first]]]], HoldComplete[s]]
]

everyTerm[HoldComplete[f_], HoldComplete[o_], HoldComplete[r_], HoldComplete[t_], HoldComplete[s_]] := HoldComplete[InductiveRecursor[List][
	Function[{Typed[list, {Expressions}]}, Booleans], True, Function[{Typed[f, Expressions], Typed[o, {Expressions}], Typed[r, Booleans]}, And[t, r]], s
]]


(* ::Subsection:: *)
(*Terms*)


sumOf[{m_HoldComplete}] := m
sumOf[{first_HoldComplete, rest__}] := matchSum[first, sumOf[{rest}]]
matchSum[HoldComplete[a_], HoldComplete[b_]] := HoldComplete[MatchSum[a, b]]

conditioned[HoldComplete[m_], HoldComplete[b_]] := HoldComplete[Condition[m, b]]
conditioned[m_HoldComplete, None] := m
sameTest[HoldComplete[a_], HoldComplete[b_]] := HoldComplete[SameQ[a, b]]
matchTest[HoldComplete[m_]] := HoldComplete[MatchQ[m]]
notTest[HoldComplete[t_]] := HoldComplete[Not[t]]
headOf[HoldComplete[e_]] := HoldComplete[Head[e]]

(* Test the two integer constructors directly. The negative constructor
   represents -(n + 1), so only the natural constructor can hold zero.
   Leave untyped arguments alone since a test may evaluate a compound
   expression before deciding its sign. *)
integerSignCondition::usage = "integerSignCondition[test, value] tests the sign of a quoted integer using the constructors of atoms."

integerSignCondition[HoldComplete[Positive], value_] := integerBranches[value, HoldComplete["not"["equal"[n, 0]]], HoldComplete["false"]]
integerSignCondition[HoldComplete[NonNegative], value_] := integerBranches[value, HoldComplete["true"], HoldComplete["false"]]
integerSignCondition[HoldComplete[Negative], value_] := integerBranches[value, HoldComplete["false"], HoldComplete["true"]]
integerSignCondition[HoldComplete[NonPositive], value_] := integerBranches[value, HoldComplete["equal"[n, 0]], HoldComplete["true"]]

integerBranches::usage = "integerBranches[value, natural, negative] tests each representation of an integer and rejects other expressions."

integerBranches[value_, natural_, negative_] := integerBranches[value, HoldComplete[n], natural, negative]
integerBranches[HoldComplete[value_], HoldComplete[index_], HoldComplete[natural_], HoldComplete[negative_]] := HoldComplete[
	InductiveRecursor[Expressions][
		Function[{Typed[entry, Expressions]}, Booleans],
		Function[{Typed[sequence, Expressions...]}, Booleans],
		Function[{Typed[atom, Atoms]}, InductiveRecursor[Atoms][
			Function[{Typed[a, Atoms]}, Booleans],
			Function[{Typed[name, Strings]}, "false"],
			Function[{Typed[index, NonNegativeIntegers]}, natural],
			Function[{Typed[index, NonNegativeIntegers]}, negative],
			Function[{Typed[string, Strings]}, "false"],
			Function[{Typed[head, Strings], Typed[text, Strings]}, "false"],
			atom
		]],
		Function[{Typed[head, Expressions], Typed[arguments, Expressions...], Typed[first, Booleans], Typed[rest, Booleans]}, "false"],
		"false",
		Function[{Typed[item, Expressions], Typed[tail, Expressions...], Typed[first, Booleans], Typed[rest, Booleans]}, rest],
		value
	]
]

(* For x = a - b and k = c - d, compare a + d with c + b.
   A negative atom holds b - 1. This needs only comparisons of
   naturals and hence works in the prelude. *)
integerComparison::usage = "integerComparison[value, comparison, bound] compares a quoted integer with an integer literal."

integerComparison[value_, comparison_, bound_Integer] := With[
	{positive = Max[0, bound], negative = Max[0, -bound]},
	integerBranches[value, HoldComplete[DecideProposition[comparison[n + negative, positive]]],
		HoldComplete[DecideProposition[comparison[negative, positive + (n + 1)]]]]
]

integerRelation::usage = "integerRelation[condition, variable] gives a comparison of the variable to an integer, or None."

integerRelation[HoldComplete[(comparison : Equal | Unequal | Less | Greater | LessEqual | GreaterEqual)[x_, k_Integer]], variable_] /;
	HoldComplete[x] === variable && IntegerQ[Unevaluated[k]] := {comparison, k}
integerRelation[HoldComplete[(comparison : Equal | Unequal | Less | Greater | LessEqual | GreaterEqual)[k_Integer, x_]], variable_] /;
	HoldComplete[x] === variable && IntegerQ[Unevaluated[k]] := {
		Replace[comparison, {Less -> Greater, Greater -> Less, LessEqual -> GreaterEqual, GreaterEqual -> LessEqual}], k
	}
integerRelation[_, _] := None

integerComparisonTest::usage = "integerComparisonTest[function] gives the comparison of the argument of a pure function to an integer literal."

integerComparisonTest[HoldComplete[Function[body_]]] := integerRelation[HoldComplete[body], HoldComplete[Slot[1]]]
integerComparisonTest[HoldComplete[Function[x_Symbol | {x_Symbol}, body_]]] := integerRelation[HoldComplete[body], HoldComplete[x]]
integerComparisonTest[_] := None

argumentTest::usage = "argumentTest[pattern, test, value, environment] gives the Boolean condition for a pattern test."

argumentTest[
	HoldComplete[Verbatim[Blank][Integer] | Verbatim[Pattern][_, Verbatim[Blank][Integer]]],
	test : HoldComplete[Positive | NonNegative | Negative | NonPositive], value_, _
] := integerSignCondition[test, value]
(* In a Rules reading the ambient theory can already decide some
   integer predicates. Primality, prime powers and parity depend only on
   the magnitude. A negative atom stores its magnitude minus one. *)
integerDecision::usage = "integerDecision[test] gives the declaration that decides a test on an integer blank."

integerDecision[PrimeQ] := HoldComplete["primeDecidable"]
integerDecision[PrimePowerQ] := HoldComplete["primePowerDecidable"]
integerDecision[EvenQ] := HoldComplete["evenDecidable"]
integerDecision[OddQ] := HoldComplete["oddDecidable"]

argumentTest[
	HoldComplete[Verbatim[Blank][Integer] | Verbatim[Pattern][_, Verbatim[Blank][Integer]]],
	HoldComplete[test : PrimeQ | PrimePowerQ | EvenQ | OddQ], value_, environment_
] /; KeyExistsQ[environment, "Theory"] && constantDeclaredQ[environment["Theory"], integerDecision[test]] :=
	integerBranches[value, HoldComplete[DecideProposition[test[n]]], HoldComplete[DecideProposition[test[n + 1]]]]

argumentTest[
	HoldComplete[Verbatim[Blank][Integer] | Verbatim[Pattern][_, Verbatim[Blank][Integer]]],
	test : HoldComplete[_Function], value_, _
] /; ListQ[integerComparisonTest[test]] := Replace[integerComparisonTest[test],
	{comparison_, bound_} :> integerComparison[value, comparison, bound]]

(* Reuse the same match for a named pattern test. Inspect its rules
   only at the outer level so a test that calls itself stays opaque.
   A name already bound by a pattern denotes that binding. *)
argumentTest[_, test : HoldComplete[symbol_Symbol], value_, environment_] /;
	! TrueQ[$readingPredicate] && KeyExistsQ[environment, "Theory"] &&
	AtomQ[Unevaluated[symbol]] && Context[Unevaluated[symbol]] =!= "System`" && ! KeyExistsQ[environment["Names"], fullName[symbol]] &&
	OwnValues[symbol] === {} && UpValues[symbol] === {} &&
	MemberQ[{{}, {Protected}}, Attributes[symbol]] &&
	constantDeclaredQ[environment["Theory"], HoldComplete[MatchQ]] :=
	With[{function = predicateMatchFunction[test, definitionStatements[symbol]]},
		matchTest[applied[function, value]] /; MatchQ[function, _HoldComplete]
	]

argumentTest[_, test_, value_, environment_] := truthTest[applied[test, value], environment]

(* Keep the integer restriction of a sequence on the test of its entries. *)
sequenceEntryTest::usage = "sequenceEntryTest[pattern, test] gives the pattern for one member of a sequence with a test."

sequenceEntryTest[
	HoldComplete[(Verbatim[BlankSequence] | Verbatim[BlankNullSequence])[Integer] |
		Verbatim[Pattern][_, (Verbatim[BlankSequence] | Verbatim[BlankNullSequence])[Integer]]],
	HoldComplete[test : Positive | NonNegative | Negative | NonPositive | PrimeQ | PrimePowerQ | EvenQ | OddQ]
] := HoldComplete[PatternTest[Blank[Integer], test]]
sequenceEntryTest[
	HoldComplete[(Verbatim[BlankSequence] | Verbatim[BlankNullSequence])[Integer] |
		Verbatim[Pattern][_, (Verbatim[BlankSequence] | Verbatim[BlankNullSequence])[Integer]]],
	HoldComplete[test_Function]
] /; ListQ[integerComparisonTest[HoldComplete[test]]] := HoldComplete[PatternTest[Blank[Integer], test]]
sequenceEntryTest[_, HoldComplete[test_]] := HoldComplete[PatternTest[Blank[], test]]

(* A quoted integer needs a split on its two constructors. A literal
   and the length of a list already give the two natural parts a and b
   of a - b. Compare a - b with c - d by comparing a + d with c + b. *)
integerOperand::usage = "integerOperand[term, environment] gives a matched integer, a pair of natural parts or None."

integerOperand[HoldComplete[k_Integer], _] /; IntegerQ[Unevaluated[k]] := With[{positive = Max[k, 0], negative = Max[-k, 0]},
	{HoldComplete[positive], HoldComplete[negative]}
]
integerOperand[HoldComplete[x_Symbol], environment_] := constrainedBinding[environment, fullName[x], Integer]
integerOperand[HoldComplete[Length[x_Symbol]], environment_] := Replace[constrainedBinding[environment, fullName[x], List],
	HoldComplete[items_] :> {HoldComplete[Length[{ExpressionArguments[items]}]], HoldComplete[0]}
]
integerOperand[_, _] := None

compareOperands::usage = "compareOperands[relation, left, right] compares integers and list lengths without evaluating the matched expressions."

compareOperands[relation_, left_HoldComplete, right_] := integerBranches[left, HoldComplete[n],
	compareOperands[relation, {HoldComplete[n], HoldComplete[0]}, right],
	compareOperands[relation, {HoldComplete[0], HoldComplete[n + 1]}, right]
]
compareOperands[relation_, left_List, right_HoldComplete] := integerBranches[right, HoldComplete[m],
	compareOperands[relation, left, {HoldComplete[m], HoldComplete[0]}],
	compareOperands[relation, left, {HoldComplete[0], HoldComplete[m + 1]}]
]
compareOperands[relation_, {HoldComplete[a_], HoldComplete[b_]}, {HoldComplete[c_], HoldComplete[d_]}] :=
	HoldComplete[DecideProposition[relation[a + d, c + b]]]

(* A compound with head Integer matches an integer blank too. SameQ
   compares such expressions as they stand. Equal accepts two
   identical expressions. An order comparison can remain undecided
   even when its arguments are identical. *)
operandTest::usage = "operandTest[relation, left, right] tests a relation of two known operands."

operandTest[relation_, left_, right_] := With[
	{quotedPair = MatchQ[{left, right}, {_HoldComplete, _HoldComplete}]},
	Which[
		relation === SameQ || relation === UnsameQ,
			With[{same = If[quotedPair, sameTest[left, right], compareOperands[Equal, left, right]]},
				If[relation === SameQ, same, notTest[same]]
			],
		quotedPair && relation === Equal,
			orTests[sameTest[left, right], compareOperands[relation, left, right]],
		True,
			compareOperands[relation, left, right]
	]
]

(* On a compound that matches _Integer an inequality can remain
   undecided. Negating the failure of its test would give a spurious
   match. Push negation down to the comparisons instead. *)
oppositeRelation::usage = "oppositeRelation[relation] gives the relation with the opposite truth value on integers."

oppositeRelation[relation_] := Replace[relation, {
	SameQ -> UnsameQ, UnsameQ -> SameQ, Equal -> Unequal, Unequal -> Equal,
	Less -> GreaterEqual, GreaterEqual -> Less, Greater -> LessEqual, LessEqual -> Greater
}]

(* A Boolean combination is structural only where every operand is.
   Otherwise quote the whole condition for the evaluator, preserving
   its order and any short circuit. *)
integerCondition::usage = "integerCondition[condition, environment] gives a structural Boolean test on bound integers or None. A third argument True tests the negation."

integerCondition[condition_, environment_] := integerCondition[condition, environment, False]
integerCondition[HoldComplete[Not[condition_]], environment_, negate_] :=
	integerCondition[HoldComplete[condition], environment, ! negate]
integerCondition[HoldComplete[(operation : And | Or)[conditions__]], environment_, negate_] := With[
	{tests = Map[Function[condition, integerCondition[condition, environment, negate]], heldList[conditions]]},
	If[MatchQ[tests, {__HoldComplete}],
		Fold[If[(operation === And) =!= negate, andTests, orTests], tests],
		None
	]
]
integerCondition[HoldComplete[(relation : SameQ | UnsameQ)[x_Symbol, {}]], environment_, negate_] :=
	integerCondition[HoldComplete[relation[Length[x], 0]], environment, negate]
integerCondition[HoldComplete[(relation : SameQ | UnsameQ)[{}, x_Symbol]], environment_, negate_] :=
	integerCondition[HoldComplete[relation[Length[x], 0]], environment, negate]
(* Negating an arithmetic chain can expose information about
   nonadjacent operands. For example, 1 <= x < 1 is false even
   when a compound x leaves both individual comparisons undecided.
   Keep the whole chain for the evaluator in this case. *)
integerCondition[HoldComplete[(relation : Equal | SameQ | Less | LessEqual | Greater | GreaterEqual)[x_, y_, z_, rest___]], environment_, negate_] /;
	! negate || relation === SameQ :=
	integerCondition[HoldComplete[And[relation[x, y], relation[y, z, rest]]], environment, negate]
integerCondition[HoldComplete[Inequality[x_, relation : Less | LessEqual | Greater | GreaterEqual | Equal, y_, rest__]], environment_, False] :=
	integerCondition[HoldComplete[And[relation[x, y], Inequality[y, rest]]], environment, False]
integerCondition[HoldComplete[Inequality[x_, relation : Less | LessEqual | Greater | GreaterEqual | Equal, y_]], environment_, negate_] :=
	integerCondition[HoldComplete[relation[x, y]], environment, negate]
integerCondition[HoldComplete[(relation : SameQ | UnsameQ | Equal | Unequal | Less | LessEqual | Greater | GreaterEqual)[x_, y_]], environment_, negate_] := With[
	{left = integerOperand[HoldComplete[x], environment], right = integerOperand[HoldComplete[y], environment]},
	If[left === None || right === None, None, operandTest[If[negate, oppositeRelation[relation], relation], left, right]]
]
integerCondition[_, _, _] := None

orTests::usage = "orTests[left, right] forms the disjunction of two held Boolean tests."

orTests[HoldComplete[left_], HoldComplete[right_]] := HoldComplete[Or[left, right]]

truthTest[test_HoldComplete, environment_] := Replace[integerCondition[test, environment],
	None :> sameTest[evaluated[quoted[test, environment]], atomTerm["System`True"]]]
evaluated[HoldComplete[e_]] := HoldComplete[ExpressionEvaluate[e]]
applied[HoldComplete[f_], HoldComplete[v_]] := HoldComplete[f[v]]

(* the head of a pattern, an atom: a symbol by its full name *)
headAtom[HoldComplete[head_Symbol], _] := atomTerm[fullName[head]]
headAtom[head_HoldComplete, environment_] := quoted[head, environment]

(* a normal expression whose length passes the test *)
lengthTest[v : HoldComplete[e_], test_] := normalOfLength[v, test[e]]
normalOfLength[v_, HoldComplete[True]] := notAtom[v]
normalOfLength[v_, test_] := andTests[notAtom[v], test]

(* the arguments of a part from the from-th to the after-th from the end, exclusive *)
sequenceTerm[HoldComplete[e_], 1, 0] := HoldComplete[{ExpressionArguments[e]}]
sequenceTerm[HoldComplete[e_], from_Integer, 0] := With[{dropped = from - 1}, HoldComplete[Drop[{ExpressionArguments[e]}, dropped]]]
sequenceTerm[HoldComplete[e_], from_Integer, after_Integer] := With[{dropped = from - 1}, HoldComplete[Reverse[Drop[Reverse[Drop[{ExpressionArguments[e]}, dropped]], after]]]]

(* whether every expression of a sequence has the head, or none has *)
everyHead[HoldComplete[s_], HoldComplete[head_], True] := HoldComplete[InductiveRecursor[List][
	Function[{Typed[list, {Expressions}]}, Booleans], True, Function[{Typed[first, Expressions], Typed[others, {Expressions}], Typed[result, Booleans]}, And[SameQ[Head[first], head], result]], s
]]


(* ::Subsection:: *)
(*Quoting*)


(* an expression as a term of type Expressions, Unevaluated[e], which elaboration quotes: its pattern variables the parts
   they match, a sequence variable alone the expression Sequence[...] of its expressions, and every symbol and atom but a
   natural number an axiom, declared with the rules *)
quoted[HoldComplete[e_Symbol], environment_] /; MatchQ[environment["Names"][fullName[e]], {_, "Sequence"}] :=
	quoted[HoldComplete[Sequence[e]], environment]
(* In the syntax for a quotation, Sequence @@ values and Unevaluated @@ values splice
   a list into the enclosing application. On the right of a rule they are expressions
   to build. Use Construct along the path to each Apply, still inserting the variables
   for sequences bound by the pattern. *)
quoted[held : HoldComplete[head_[arguments___]], environment_] /; ! FreeQ[held, Verbatim[Apply][Sequence | Unevaluated, _]] :=
	Replace[Join[quoted[HoldComplete[head], environment], Sequence @@ (quotedRuleArgument[#, environment] & /@ heldList[arguments])],
		HoldComplete[pieces__] :> HoldComplete[Construct[pieces]]
	]
quoted[held_HoldComplete, environment_] := quotation[renamed[held, environment]]
quotation[HoldComplete[e_]] := HoldComplete[Unevaluated[e]]

quotedRuleArgument::usage = "quotedRuleArgument[held, environment] gives the quotation of an argument or the variable of a sequence bound in the pattern."

quotedRuleArgument[HoldComplete[symbol_Symbol], environment_] /; MatchQ[environment["Names"][fullName[symbol]], {_, "Sequence"}] :=
	First[environment["Names"][fullName[symbol]]]
quotedRuleArgument[held_, environment_] := quoted[held, environment]

(* each pattern variable as the variable of the part it matches *)
renamed[held_HoldComplete, environment_] := ReplaceAll[held, KeyValueMap[
	Function[{name, binding}, renaming[ToExpression[name, InputForm, HoldComplete], First[binding]]],
	environment["Names"]
]]

renaming[HoldComplete[source_], HoldComplete[variable_]] := HoldPattern[source] :> variable

(* the atom of a symbol, by its full name, quoted *)
atomTerm[name_String] := ToExpression[name, InputForm, Function[symbol, HoldComplete[Unevaluated[symbol]], HoldAllComplete]]
