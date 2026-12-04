(* ::Package:: *)

(*
TPTP: statements of an environment as first-order problems in the TPTP language, for provers outside the paclet.

A statement is first order when it quantifies over sorts, the types whose terms are its individuals, and builds its
propositions from equations between terms of a sort, the connectives, quantifiers over sorts and constants whose
value is a proposition. firstOrderFormula gives it in the form below. It refuses ("Untranslatable", with the reason) a
quantifier over types or propositions, a hypothesis the statement depends on, an argument that is a proof, a function
or an instance, and a constant applied to fewer arguments than its type takes.

	{"ForAll", variable, sort, formula}    {"Exists", variable, sort, formula}
	{"And", formula, formula}    {"Or", ...}    {"Implies", ...}    {"Equivalent", ...}    {"Not", formula}
	{"True"}    {"False"}    {"Equal", sort, term, term}    {"Atom", symbol, {term, ...}}
	terms: {"Variable", variable}    {"Apply", symbol, {term, ...}}    {"Literal", n}

A sort is {HoldComplete[name], {sort, ...}}: a constant whose type is a universe above Prop, applied to the sorts its
parameters take, as {HoldComplete[CartesianProductType], {ℕ, ℕ}}. A symbol is <|"Name", "TypeArguments", "Domains",
"Range"|>: a constant, the sorts its type arguments are, which its name in TPTP carries (pair_nat_nat), the sorts of
its arguments, and its range, a sort or "Prop". A definition whose value is a function of sorts gives the equation of
its constant applied to variables, an equivalence for a predicate. A value by cases on an argument of an enumerated type,
the recursor of a type whose constructors take no arguments, as "not" on the Booleans, gives an equation for each
constructor instead: not(false) = true and not(true) = false.

tptpProblem prints a conjecture and its axioms as a problem:

	"TFF"    every sort a type and every symbol uninterpreted; the number n is the constant n_n, and the problem states
	         n_k = plus(n_k-1, n_1) for the numbers up to the largest it uses, if that is at most $numeralChainLimit
	"TFA"    ℕ and ℤ are $int and ℚ is $rat; the operations whose meaning is the prover's are its own: $sum, $product,
	         $uminus, $difference, $less, $lesseq and $to_rat, and ℕ → ℤ is the identity. A quantifier over ℕ is guarded
	         by 0 <= X, and a symbol whose range is ℕ has the axiom that its values are at least 0. Truncated
	         subtraction, Mod, Quotient, powers and the inverse of ℚ stay uninterpreted: their values at 0, or below 0,
	         are not TPTP's.

In both, a sort that is an enumerated type, one whose constructors take no arguments, has the axioms that its
constructors are all its elements and are distinct, cases_bool and distinct_bool for the Booleans, which
enumeratedSorts finds for tptpProblem. Induction stays out: a proof that analyses an element by its cases is first
order with these axioms.

Nothing here is trusted: the translation states problems for a prover, and decides nothing.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[firstOrderFormula]
PackageScoped[firstOrderConstant]
PackageScoped[firstOrderProposition]
PackageScoped[naturalComparison]
PackageScoped[tptpNames]
PackageScoped[tptpProblem]
PackageScoped[tptpSymbolTable]
PackageScoped[enumeratedSorts]
PackageScoped[$numeralChainLimit]


(* ::Section:: *)
(*Usage Messages*)


firstOrderFormula::usage = "firstOrderFormula[environment, proposition] gives the closed core proposition as a first-order formula, \
{\"ForAll\", variable, sort, formula}, {\"Equal\", sort, term, term}, ..., or throws the kernel failure \"Untranslatable\" with the reason."

firstOrderConstant::usage = "firstOrderConstant[environment, HoldComplete[name]] gives the first-order formula the theorem or axiom name states, \
or the equation of the definition name, or Failure[\"Untranslatable\", ...]."

firstOrderProposition::usage = "firstOrderProposition[environment, formula] gives the proposition, a core term, that the first-order \
formula states: the inverse of firstOrderFormula, for reading back a formula a prover gives in the sorts and symbols of the problem, \
a constant at the universe levels that its type arguments give it, or a Failure \"Unreadable\"."

naturalComparison::usage = "naturalComparison[relation, left, right] gives the first-order formula over ℕ that states the comparison \
relation, \"LessEqual\", \"Less\" or \"Equal\", of two integer expressions whose atoms are naturals, {\"Sum\", a, b}, {\"Difference\", a, b}, \
{\"Product\", a, b}, {\"Negation\", a} and {\"Integer\", n} over first-order terms of sort ℕ: each side a polynomial with nonnegative \
coefficients, the negative terms of the difference moved to the other side, so that it means in ℕ what the comparison means in ℤ."

tptpNames::usage = "tptpNames[{HoldComplete[name], ...}] gives <|HoldComplete[name] -> word, ...|>, a distinct TPTP word for each name: \
a Wolfram symbol's name with its first letter lowered, a string as it is, other characters as _, a later name that would repeat a word numbered."

tptpProblem::usage = "tptpProblem[{name, conjecture}, {{name, axiom}, ...}, encoding, words] gives the TPTP problem of the first-order formula conjecture \
from the axioms, as a string, encoding \"TFF\" or \"TFA\", each constant named by words, an association tptpNames gives. \
tptpProblem[{name, conjecture}, axioms, encoding, words, enumerations] also states, for each sort of the problem that enumerations gives \
constructors, that they are its elements and are distinct."

tptpSymbolTable::usage = "tptpSymbolTable[{name, conjecture}, {{name, axiom}, ...}, encoding, words, enumerations] gives the words \
of the problem that tptpProblem writes with the same arguments, each with what it names: <|\"Sorts\" -> <|word -> sort, ...|>, \
\"Symbols\" -> <|word -> symbol, ...|>|>, the declared sorts and symbols, so that a proof the prover gives in the problem's \
words reads back."

enumeratedSorts::usage = "enumeratedSorts[environment, {formula, ...}] gives <|sort -> {symbol, ...}, ...|>, the constructors as symbols of each sort \
the formulas use that is an enumerated type: no parameters, indices or universe parameters, and constructors without fields."

$numeralChainLimit::usage = "$numeralChainLimit is the largest number whose definition from the numbers before it a problem in \"TFF\" states."


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Formulas*)


$numeralChainLimit = 64

$naturalSort = {HoldComplete[NonNegativeIntegers], {}}

untranslatable[template_String, parameters_List] := kernelFailure["Untranslatable", template, parameters]

firstOrderFormula[environment_, proposition_] := formulaOf[environment, betaNormalize[proposition], <||>]

firstOrderConstant[environment_, name_HoldComplete] := catchKernelFailure[With[{record = constantRecord[environment, name]},
	Switch[record["Kind"],
		"Theorem" | "Axiom", firstOrderFormula[environment, record["Type"]],
		"Definition", definitionFormula[environment, name, record],
		_, untranslatable["`1` is a constant of kind `2`, not a theorem, an axiom or a definition.", {HoldForm @@ name, record["Kind"]}]
	]
]]

(* the variables of a formula are X0, X1, ... by the depth of their quantifier; context maps the free variable that
   stands for each to its name and sort. The free variable's identifier is a string, since a list would be a list of
   keys where the kernel looks a variable up, as reduction does in a definition by cases *)
variableName[context_Association] := "X" <> IntegerString[Length[context]]

boundContext[context_Association, sort_] := With[{identifier = "firstOrder" <> IntegerString[Length[context]]},
	{freeVariable[identifier], Append[context, identifier -> <|"Variable" -> variableName[context], "Sort" -> sort|>]}
]

formulaOf[environment_, dependentFunctionType[_, domain_, codomain_, _], context_Association] := With[{sort = sortOf[environment, domain]},
	Which[
		sort =!= None,
			With[{bound = boundContext[context, sort]},
				{"ForAll", variableName[context], sort, formulaOf[environment, instantiateBoundVariable[codomain, First[bound]], Last[bound]]}
			],
		MatchQ[finalCodomain[domain], _universeSort] || sortOf[environment, finalCodomain[domain]] =!= None,
			untranslatable["The statement quantifies over types, propositions or functions.", {}],
		boundVariableOccursQ[codomain, 0],
			untranslatable["The statement depends on the proof of a hypothesis.", {}],
		True,
			{"Implies", formulaOf[environment, domain, context], formulaOf[environment, instantiateBoundVariable[codomain, constantReference[HoldComplete[True], {}]], context]}
	]
]
(* what a function type gives at the end; a quantifier over a type whose final codomain is a sort or a universe is over
   functions or types, not over proofs of a hypothesis *)
finalCodomain[dependentFunctionType[_, _, codomain_, _]] := finalCodomain[instantiateBoundVariable[codomain, constantReference[HoldComplete[True], {}]]]
finalCodomain[type_] := type

formulaOf[environment_, proposition_, context_Association] := Replace[applicationSpine[proposition], {
	{constantReference[name_, levels_], arguments_} :> constantFormula[environment, name, levels, arguments, context],
	_ :> untranslatable["The statement has a proposition that is not a constant applied to terms: a variable, a function or a local definition.", {}]
}]

constantFormula[environment_, HoldComplete[Equal], _, {type_, left_, right_}, context_] := With[{sort = sortOf[environment, type]},
	If[ sort === None,
		untranslatable["The statement equates terms of a type that is not a sort.", {}],
		{"Equal", sort, First[termOf[environment, left, context]], First[termOf[environment, right, context]]}
	]
]
constantFormula[environment_, HoldComplete[connective : And | Or | Equivalent], _, {left_, right_}, context_] :=
	{SymbolName[connective], formulaOf[environment, left, context], formulaOf[environment, right, context]}
constantFormula[environment_, HoldComplete[Not], _, {proposition_}, context_] := {"Not", formulaOf[environment, proposition, context]}
constantFormula[_, HoldComplete[True], _, {}, _] := {"True"}
constantFormula[_, HoldComplete[False], _, {}, _] := {"False"}
constantFormula[environment_, HoldComplete[Exists], _, {type_, predicate_}, context_] := With[{sort = sortOf[environment, type]},
	If[ sort === None,
		untranslatable["The statement has an existential quantifier over a type that is not a sort.", {}],
		With[{bound = boundContext[context, sort]},
			{"Exists", variableName[context], sort, formulaOf[environment, betaNormalize[application[predicate, First[bound]]], Last[bound]]}
		]
	]
]
constantFormula[environment_, name_, levels_, arguments_, context_] := With[{applied = appliedConstant[environment, name, levels, arguments, context]},
	If[ applied["Symbol"]["Range"] =!= "Prop",
		untranslatable["`1` stands where a proposition is expected, but its value is not one.", {HoldForm @@ name}],
		{"Atom", applied["Symbol"], applied["Arguments"]}
	]
]

(* a term and its sort *)
termOf[_, freeVariable[identifier_], context_] /; KeyExistsQ[context, identifier] :=
	{{"Variable", context[identifier]["Variable"]}, context[identifier]["Sort"]}
termOf[_, naturalLiteral[n_Integer], _] := {{"Literal", n}, $naturalSort}
termOf[environment_, projection[HoldComplete[CartesianProductType], index : 0 | 1, pair_], context_] := With[{translated = termOf[environment, pair, context]},
	Replace[Last[translated], {
		{HoldComplete[CartesianProductType], {first_, second_}} :> With[{sort = If[index === 0, first, second]},
			{{"Apply", <|"Name" -> {"Projection", index}, "TypeArguments" -> {first, second}, "Domains" -> {Last[translated]}, "Range" -> sort|>, {First[translated]}}, sort}
		],
		_ :> untranslatable["The statement projects a pair whose sorts are unknown.", {}]
	}]
]
termOf[_, projection[HoldComplete[structure_], _, _], _] :=
	untranslatable["The statement projects a structure `1`; only pairs are translated.", {HoldForm[structure]}]
termOf[environment_, term_, context_] := Replace[applicationSpine[term], {
	{constantReference[name_, levels_], arguments_} :> With[{applied = appliedConstant[environment, name, levels, arguments, context]},
		If[ applied["Symbol"]["Range"] === "Prop",
			untranslatable["`1` is a proposition where a term is expected.", {HoldForm @@ name}],
			{{"Apply", applied["Symbol"], applied["Arguments"]}, applied["Symbol"]["Range"]}
		]
	],
	_ :> untranslatable["The statement has a term that is not a constant applied to terms: a function, a variable applied or a local definition.", {}]
}]

(* a constant applied to its arguments: <|"Symbol", "Arguments"|>, its type arguments in the symbol, its other arguments translated *)
appliedConstant[environment_, name_, levels_, arguments_, context_] := With[{record = constantRecord[environment, name]},
	appliedFrom[environment, name, instantiateUniverseParameters[record["Type"], record["UniverseParameters"], levels], arguments, context, {}, {}, {}]
]

appliedFrom[environment_, name_, dependentFunctionType[_, domain_, codomain_, binder_], {argument_, rest___}, context_, typeArguments_, domains_, terms_] := Which[
	binder === "InstanceImplicit",
		untranslatable["`1` takes an instance argument.", {HoldForm @@ name}],
	MatchQ[domain, _universeSort],
		With[{sort = sortOf[environment, argument]},
			If[ sort === None,
				untranslatable["`1` takes a type argument that is not a sort.", {HoldForm @@ name}],
				appliedFrom[environment, name, instantiateBoundVariable[codomain, argument], {rest}, context, Append[typeArguments, sort], domains, terms]
			]
		],
	True,
		With[{sort = sortOf[environment, domain]},
			If[ sort === None,
				untranslatable["`1` takes an argument that is a proof or a function.", {HoldForm @@ name}],
				appliedFrom[environment, name, instantiateBoundVariable[codomain, argument], {rest}, context, typeArguments, Append[domains, sort], Append[terms, First[termOf[environment, argument, context]]]]
			]
		]
]
appliedFrom[environment_, name_, type_, {}, _, typeArguments_, domains_, terms_] := With[{range = rangeOf[environment, name, type]},
	<|"Symbol" -> <|"Name" -> name, "TypeArguments" -> typeArguments, "Domains" -> domains, "Range" -> range|>, "Arguments" -> terms|>
]
appliedFrom[_, name_, ___] := untranslatable["`1` is applied to more arguments than its type takes.", {HoldForm @@ name}]

rangeOf[_, _, universeSort[0]] := "Prop"
rangeOf[environment_, name_, type_] := Replace[sortOf[environment, type],
	None :> untranslatable["`1` is applied to fewer arguments than its type takes, or is a type.", {HoldForm @@ name}]
]

(* the sort a type is, or None *)
sortOf[environment_, type_] := Replace[applicationSpine[type], {
	{constantReference[name_, levels_], arguments_} /; constantDeclaredQ[environment, name] :> With[{record = constantRecord[environment, name]},
		sortFrom[environment, name, instantiateUniverseParameters[record["Type"], record["UniverseParameters"], levels], arguments, {}]
	],
	_ -> None
}]

sortFrom[environment_, name_, dependentFunctionType[_, _universeSort, codomain_, _], {argument_, rest___}, sorts_] := With[{sort = sortOf[environment, argument]},
	If[sort === None, None, sortFrom[environment, name, instantiateBoundVariable[codomain, argument], {rest}, Append[sorts, sort]]]
]
sortFrom[_, name_, universeSort[level_], {}, sorts_] /; levelNeverZeroQ[level] := {name, sorts}
sortFrom[___] := None

(* a definition of a function of sorts: its constant applied to variables equals its value, or is equivalent to it;
   a value that analyses one of the variables by the recursor of an enumerated type gives one equation for each of the
   type's constructors, the variable that constructor and the value reduced *)
definitionFormula[environment_, name_, record_] := If[ record["UniverseParameters"] =!= {},
	untranslatable["`1` is universe polymorphic.", {HoldForm @@ name}],
	definitionFrom[environment, name, betaNormalize[record["Type"]], betaNormalize[record["Value"]], <||>, {}]
]

definitionFrom[environment_, name_, dependentFunctionType[_, domain_, codomain_, _], lambdaAbstraction[_, _, body_, _], context_, variables_] := With[{sort = sortOf[environment, domain]},
	If[ sort === None,
		untranslatable["`1` is a function of an argument that is not of a sort.", {HoldForm @@ name}],
		With[{bound = boundContext[context, sort]},
			definitionFrom[environment, name, instantiateBoundVariable[codomain, First[bound]], instantiateBoundVariable[body, First[bound]], Last[bound], Append[variables, First[bound]]]
		]
	]
]
definitionFrom[environment_, name_, type_, value_, context_, variables_] := definitionCases[environment, name, type, value, context, variables, {}]

(* the equation, or else the equations of the cases of the variable the value analyses; instantiated are the variables a
   constructor stands for, which the equation does not quantify *)
definitionCases[environment_, name_, type_, value_, context_, variables_, instantiated_] := Replace[
	catchKernelFailure[definitionEquation[environment, name, type, value, context, variables, Values[KeyDrop[context, instantiated]]]],
	{
		failure : Failure["Untranslatable", _] :> Replace[analysedVariable[environment, value, context], {
			{identifier_, constructors_} :> connectiveChain[
				"And",
				constructorCase[environment, name, type, value, context, variables, instantiated, identifier, constantReference[#, {}]] & /@ constructors
			],
			None :> throwFailure[failure]
		}],
		failure_Failure :> throwFailure[failure]
	}
]

constructorCase[environment_, name_, type_, value_, context_, variables_, instantiated_, identifier_, constructor_] := definitionCases[
	environment,
	name,
	type,
	reducedHeadWithoutUnfolding[environment, <||>, instantiateBoundVariable[abstractFreeVariable[value, identifier], constructor]],
	context,
	Replace[variables, freeVariable[identifier] -> constructor, {1}],
	Append[instantiated, identifier]
]

(* formulas joined by "And" or "Or", the last innermost *)
connectiveChain[_String, {formula_}] := formula
connectiveChain[connective_String, {formula_, rest__}] := {connective, formula, connectiveChain[connective, {rest}]}

definitionEquation[environment_, name_, type_, value_, context_, variables_, bindings_] := With[{applied = makeApplication[constantReference[name, {}], variables]},
	Fold[
		Function[{formula, binding}, {"ForAll", binding["Variable"], binding["Sort"], formula}],
		Which[
			type === universeSort[0],
				{"Equivalent", formulaOf[environment, applied, context], formulaOf[environment, value, context]},
			sortOf[environment, type] =!= None,
				{"Equal", sortOf[environment, type], First[termOf[environment, applied, context]], First[termOf[environment, value, context]]},
			True,
				untranslatable["`1` defines a type, or a function that is not given as a function of its arguments.", {HoldForm @@ name}]
		],
		Reverse[bindings]
	]
]

(* {identifier, constructors}: the variable of the context that the value analyses by the recursor of its sort, an
   enumerated type, and the type's constructors; None if the value is no such analysis *)
analysedVariable[environment_, value_, context_] := Replace[applicationSpine[value], {
	{constantReference[recursor_, _], arguments_} /; constantDeclaredQ[environment, recursor] && constantRecord[environment, recursor]["Kind"] === "Recursor" :>
		With[{record = constantRecord[environment, recursor]},
			With[{before = record["NumberOfParameters"] + record["NumberOfMotives"] + record["NumberOfMinors"] + record["NumberOfIndices"]},
				analysedMajor[environment, If[Length[arguments] > before, Drop[arguments, before], {}], record["InductiveType"], context]
			]
		],
	_ -> None
}]

analysedMajor[environment_, {freeVariable[identifier_], ___}, inductive_, context_] /; Lookup[Lookup[context, Key[identifier], <||>], "Sort", None] === {inductive, {}} :=
	Replace[enumeratedConstructors[environment, inductive], constructors_List :> {identifier, constructors}]
analysedMajor[___] := None

(* the constructors of an enumerated type: no parameters, indices or universe parameters, and constructors without
   fields; None for any other type *)
enumeratedConstructors[environment_, inductive_] := With[{record = constantRecord[environment, inductive]},
	If[ MatchQ[record, KeyValuePattern[{"Kind" -> "InductiveType", "NumberOfParameters" -> 0, "NumberOfIndices" -> 0, "UniverseParameters" -> {}, "Constructors" -> {__}}]] &&
			AllTrue[record["Constructors"], constantRecord[environment, #]["NumberOfFields"] === 0 &],
		record["Constructors"],
		None
	]
]

enumeratedSorts[environment_, formulas_List] := Association[Replace[
	DeleteDuplicates[Join[
		Cases[formulas, {"ForAll" | "Exists", _String, sort_, _} | {"Equal", sort_, _, _} :> sort, Infinity],
		Cases[formulas, {"Apply" | "Atom", symbol_Association, _List} :> symbol["Range"], Infinity],
		Catenate[Cases[formulas, {"Apply" | "Atom", symbol_Association, _List} :> symbol["Domains"], Infinity]]
	]],
	{
		sort : {inductive_HoldComplete, {}} /; constantDeclaredQ[environment, inductive] :> Replace[enumeratedConstructors[environment, inductive], {
			constructors_List :> sort -> Map[<|"Name" -> #, "TypeArguments" -> {}, "Domains" -> {}, "Range" -> sort|> &, constructors],
			None -> Nothing
		}],
		_ -> Nothing
	},
	{1}
]]


(* ::Subsection:: *)
(*Names*)


tptpNames[names_List] := Fold[
	Function[{words, name}, If[KeyExistsQ[words, name], words, Append[words, name -> distinctWord[baseWord[name], Values[words]]]]],
	<||>,
	names
]

baseWord[HoldComplete[name_String]] := tptpWord[name]
baseWord[HoldComplete[name_Symbol]] := tptpWord[SymbolName[Unevaluated[name]]]
baseWord[HoldComplete[name_]] := tptpWord[ToString[Unevaluated[name], InputForm]]

(* a TPTP lower word: letters, digits and _, starting with a lower case letter *)
tptpWord[string_String] := With[{word = StringReplace[string, RegularExpression["[^A-Za-z0-9_]"] -> "_"]},
	If[ StringMatchQ[word, RegularExpression["[A-Za-z].*"]],
		ToLowerCase[StringTake[word, 1]] <> StringDrop[word, 1],
		"c_" <> word
	]
]

(* the words of the sorts, the numbers and the projections are kept from constants *)
$reservedWords = {"nat", "int", "rat", "bool", "prod", "proj0", "proj1"}

distinctWord[word_String, used_List] := If[ ! MemberQ[used, word] && ! MemberQ[$reservedWords, word] && ! StringMatchQ[word, "n_" ~~ DigitCharacter ..],
	word,
	SelectFirst[word <> "_" <> IntegerString[#] & /@ Range[2, Length[used] + 2], ! MemberQ[used, #] &]
]

sortWord[{HoldComplete[NonNegativeIntegers], {}}, _] := "nat"
sortWord[{HoldComplete[Integers], {}}, _] := "int"
sortWord[{HoldComplete[Rationals], {}}, _] := "rat"
sortWord[{HoldComplete[Booleans], {}}, _] := "bool"
sortWord[{HoldComplete[CartesianProductType], arguments_List}, words_] := StringRiffle[Prepend[sortWord[#, words] & /@ arguments, "prod"], "_"]
sortWord[{name_, arguments_List}, words_] := StringRiffle[Prepend[sortWord[#, words] & /@ arguments, Lookup[words, Key[name], baseWord[name]]], "_"]

symbolWord[symbol_Association, words_] := StringRiffle[Prepend[sortWord[#, words] & /@ symbol["TypeArguments"], symbolBase[symbol["Name"], words]], "_"]

symbolBase[{"Projection", index_Integer}, _] := "proj" <> IntegerString[index]
symbolBase[name_, words_] := Lookup[words, Key[name], baseWord[name]]


(* ::Subsection:: *)
(*Reading back*)


(* the proposition a formula states, with a free variable for each quantified variable until its quantifier binds it;
   what a reading gets wrong the kernel refuses where the proposition is used, so a reading is no trusted step *)
firstOrderProposition[environment_, formula_] := catchKernelFailure[propositionOf[environment, formula]]

unreadable[template_String, parameters_List] := kernelFailure["Unreadable", template, parameters]

readingIdentifier[variable_String] := "firstOrderReading" <> variable

$readConnectives = <|"And" -> HoldComplete[And], "Or" -> HoldComplete[Or], "Equivalent" -> HoldComplete[Equivalent]|>

propositionOf[environment_, {quantifier : "ForAll" | "Exists", variable_String, sort_, body_}] := With[{type = sortTerm[environment, sort]},
	With[{abstracted = abstractFreeVariable[propositionOf[environment, body], readingIdentifier[variable]]},
		If[ quantifier === "ForAll",
			dependentFunctionType[HoldComplete[variable], type, abstracted, "Explicit"],
			makeApplication[
				constantReference[HoldComplete[Exists], {typeLevel[environment, type]}],
				{type, lambdaAbstraction[HoldComplete[variable], type, abstracted, "Explicit"]}
			]
		]
	]
]
propositionOf[environment_, {"Implies", left_, right_}] :=
	dependentFunctionType[HoldComplete["hypothesis"], propositionOf[environment, left], propositionOf[environment, right], "Explicit"]
propositionOf[environment_, {connective : "And" | "Or" | "Equivalent", left_, right_}] :=
	makeApplication[constantReference[$readConnectives[connective], {}], {propositionOf[environment, left], propositionOf[environment, right]}]
propositionOf[environment_, {"Not", formula_}] := application[constantReference[HoldComplete[Not], {}], propositionOf[environment, formula]]
propositionOf[_, {"True"}] := constantReference[HoldComplete[True], {}]
propositionOf[_, {"False"}] := constantReference[HoldComplete[False], {}]
propositionOf[environment_, {"Equal", sort_, left_, right_}] := With[{type = sortTerm[environment, sort]},
	makeApplication[constantReference[HoldComplete[Equal], {typeLevel[environment, type]}], {type, termFrom[environment, left], termFrom[environment, right]}]
]
propositionOf[environment_, {"Atom", symbol_Association, arguments_List}] := symbolApplication[environment, symbol, arguments]
propositionOf[_, formula_] := unreadable["`1` is no first-order formula.", {Short[formula]}]

termFrom[_, {"Variable", variable_String}] := freeVariable[readingIdentifier[variable]]
termFrom[_, {"Literal", n_Integer}] /; n >= 0 := naturalLiteral[n]
termFrom[environment_, {"Apply", symbol_Association, arguments_List}] := symbolApplication[environment, symbol, arguments]
termFrom[_, term_] := unreadable["`1` is no first-order term.", {Short[term]}]

symbolApplication[environment_, symbol_Association, arguments_List] := Replace[symbol["Name"], {
	{"Projection", index : 0 | 1} :> Replace[arguments, {
		{pair_} :> projection[HoldComplete[CartesianProductType], index, termFrom[environment, pair]],
		_ :> unreadable["A projection of a pair takes one argument.", {}]
	}],
	name_HoldComplete :> constantApplication[environment, name, sortTerm[environment, #] & /@ symbol["TypeArguments"], termFrom[environment, #] & /@ arguments],
	name_ :> unreadable["`1` names no constant.", {name}]
}]

sortTerm[environment_, {name_HoldComplete, arguments_List}] := constantApplication[environment, name, sortTerm[environment, #] & /@ arguments, {}]
sortTerm[_, sort_] := unreadable["`1` is no sort.", {Short[sort]}]

typeLevel[environment_, type_] := Replace[inferType[environment, <||>, type], {
	universeSort[level_] :> normalizeLevel[level],
	_ :> unreadable["A sort of the formula is no type.", {}]
}]

(* a constant applied to its type arguments where its type takes a type and to its terms elsewhere, at the levels that
   the universes of its type arguments give its universe parameters *)
constantApplication[environment_, name_HoldComplete, types_List, terms_List] := With[{record = constantRecord[environment, name]},
	Replace[argumentOrder[environment, record["Type"], types, terms, {}, <||>], {
		{arguments_List, solved_Association} /; SubsetQ[Keys[solved], record["UniverseParameters"]] :>
			makeApplication[constantReference[name, Lookup[solved, record["UniverseParameters"]]], arguments],
		None :> unreadable["`1` takes other arguments than the formula gives it.", {HoldForm @@ name}],
		_ :> unreadable["The universe levels of `1` do not follow from its type arguments.", {HoldForm @@ name}]
	}]
]

argumentOrder[environment_, dependentFunctionType[_, universeSort[level_], codomain_, _], {type_, types___}, terms_List, arguments_List, solved_Association] :=
	argumentOrder[environment, codomain, {types}, terms, Append[arguments, type], Join[solved, levelSolution[level, typeLevel[environment, type]]]]
argumentOrder[environment_, dependentFunctionType[_, domain_, codomain_, _], types_List, {term_, rest___}, arguments_List, solved_Association] /;
	! MatchQ[domain, _universeSort] := argumentOrder[environment, codomain, types, {rest}, Append[arguments, term], solved]
argumentOrder[_, _, {}, {}, arguments_List, solved_Association] := {arguments, solved}
argumentOrder[___] := None

(* a comparison of integers whose atoms are naturals, as the prover's arithmetic over $int states it, over ℕ: the
   difference of its sides with its positive terms on the left and its negative terms on the right, which in ℕ means
   the same and has the same difference *)
naturalComparison[relation : "LessEqual" | "Less" | "Equal", left_, right_] := Module[{atoms, variables, rules, sides},
	atoms = DeleteDuplicates[Join[integerAtoms[left], integerAtoms[right]]];
	variables = AssociationThread[atoms, Array[readingAtom, Length[atoms]]];
	rules = Select[CoefficientRules[Expand[integerPolynomial[left, variables] - integerPolynomial[right, variables]], Values[variables]], Last[#] =!= 0 &];
	sides = {
		naturalPolynomialTerm[Select[rules, Last[#] > 0 &], atoms],
		naturalPolynomialTerm[Replace[Select[rules, Last[#] < 0 &], (exponents_ -> coefficient_) :> exponents -> - coefficient, {1}], atoms]
	};
	Replace[relation, {
		"LessEqual" :> {"Atom", $naturalLessEqual, sides},
		"Less" :> {"Atom", $naturalLess, sides},
		"Equal" :> {"Equal", $naturalSort, First[sides], Last[sides]}
	}]
]

integerAtoms[{"Sum" | "Difference" | "Product", a_, b_}] := Join[integerAtoms[a], integerAtoms[b]]
integerAtoms[{"Negation", a_}] := integerAtoms[a]
integerAtoms[{"Integer" | "Literal", _Integer}] := {}
integerAtoms[term_] := {term}

integerPolynomial[{"Sum", a_, b_}, variables_] := integerPolynomial[a, variables] + integerPolynomial[b, variables]
integerPolynomial[{"Difference", a_, b_}, variables_] := integerPolynomial[a, variables] - integerPolynomial[b, variables]
integerPolynomial[{"Product", a_, b_}, variables_] := integerPolynomial[a, variables] integerPolynomial[b, variables]
integerPolynomial[{"Negation", a_}, variables_] := - integerPolynomial[a, variables]
integerPolynomial[{"Integer" | "Literal", n_Integer}, _] := n
integerPolynomial[term_, variables_] := Lookup[variables, Key[term]]

naturalPolynomialTerm[{}, _] := {"Literal", 0}
naturalPolynomialTerm[rules_List, atoms_List] := Fold[{"Apply", $naturalAddition, {#1, #2}} &, naturalMonomialTerm[#, atoms] & /@ rules]

naturalMonomialTerm[exponents_List -> coefficient_Integer, atoms_List] := With[{factors = Catenate[MapThread[ConstantArray, {atoms, exponents}]]},
	Which[
		factors === {}, {"Literal", coefficient},
		coefficient === 1, Fold[{"Apply", $naturalMultiplication, {#1, #2}} &, factors],
		True, {"Apply", $naturalMultiplication, {{"Literal", coefficient}, Fold[{"Apply", $naturalMultiplication, {#1, #2}} &, factors]}}
	]
]

$naturalMultiplication = <|"Name" -> HoldComplete[Times], "TypeArguments" -> {}, "Domains" -> {$naturalSort, $naturalSort}, "Range" -> $naturalSort|>

$naturalLessEqual = <|"Name" -> HoldComplete[LessEqual], "TypeArguments" -> {}, "Domains" -> {$naturalSort, $naturalSort}, "Range" -> "Prop"|>

$naturalLess = <|"Name" -> HoldComplete[Less], "TypeArguments" -> {}, "Domains" -> {$naturalSort, $naturalSort}, "Range" -> "Prop"|>

(* the value of a universe parameter that a binder's universe takes, given the universe of the type it is applied to *)
levelSolution[levelParameter[parameter_], level_Integer] := <|parameter -> level|>
levelSolution[levelSuccessor[levelParameter[parameter_], k_Integer], level_Integer] /; level >= k := <|parameter -> level - k|>
levelSolution[_, _] := <||>


(* ::Subsection:: *)
(*Printing*)


(* the operations of the numbers whose meaning in TFA is the prover's own *)
$interpretedSymbols = <|
	HoldComplete[Plus] -> "$sum", HoldComplete[Times] -> "$product", HoldComplete[LessEqual] -> "$lesseq", HoldComplete[Less] -> "$less",
	HoldComplete["integerAddition"] -> "$sum", HoldComplete["integerMultiplication"] -> "$product", HoldComplete["integerNegation"] -> "$uminus",
	HoldComplete["integerSubtraction"] -> "$difference", HoldComplete["integerLessEqual"] -> "$lesseq", HoldComplete["integerLess"] -> "$less",
	HoldComplete["integerOfNatural"] -> Identity,
	HoldComplete["rationalAddition"] -> "$sum", HoldComplete["rationalMultiplication"] -> "$product", HoldComplete["rationalNegation"] -> "$uminus",
	HoldComplete["rationalSubtraction"] -> "$difference", HoldComplete["rationalLessEqual"] -> "$lesseq", HoldComplete["rationalLess"] -> "$less",
	HoldComplete["rationalOfInteger"] -> "$to_rat"
|>

interpretedQ[symbol_Association, style_] := style["Encoding"] === "TFA" && symbol["TypeArguments"] === {} && KeyExistsQ[$interpretedSymbols, symbol["Name"]]

arithmeticSortQ[sort_] := MemberQ[{$naturalSort, {HoldComplete[Integers], {}}, {HoldComplete[Rationals], {}}}, sort]

sortType[sort_, style_] := If[ style["Encoding"] === "TFA" && arithmeticSortQ[sort],
	If[sort === {HoldComplete[Rationals], {}}, "$rat", "$int"],
	sortWord[sort, style["Words"]]
]

formulaString[{"ForAll", variable_, sort_, body_}, style_] := If[ style["Encoding"] === "TFA" && sort === $naturalSort,
	"! [" <> variable <> ": $int] : ($lesseq(0, " <> variable <> ") => " <> formulaString[body, style] <> ")",
	"! [" <> variable <> ": " <> sortType[sort, style] <> "] : " <> formulaString[body, style]
]
formulaString[{"Exists", variable_, sort_, body_}, style_] := If[ style["Encoding"] === "TFA" && sort === $naturalSort,
	"? [" <> variable <> ": $int] : ($lesseq(0, " <> variable <> ") & " <> formulaString[body, style] <> ")",
	"? [" <> variable <> ": " <> sortType[sort, style] <> "] : " <> formulaString[body, style]
]
formulaString[{connective : "And" | "Or" | "Implies" | "Equivalent", left_, right_}, style_] :=
	"(" <> formulaString[left, style] <> Lookup[<|"And" -> " & ", "Or" -> " | ", "Implies" -> " => ", "Equivalent" -> " <=> "|>, connective] <> formulaString[right, style] <> ")"
formulaString[{"Not", formula_}, style_] := "~ (" <> formulaString[formula, style] <> ")"
formulaString[{"True"}, _] := "$true"
formulaString[{"False"}, _] := "$false"
formulaString[{"Equal", _, left_, right_}, style_] := "(" <> termString[left, style] <> " = " <> termString[right, style] <> ")"
formulaString[{"Atom", symbol_, arguments_}, style_] := applicationString[symbol, arguments, style]

termString[{"Variable", variable_}, _] := variable
termString[{"Literal", n_}, style_] := If[style["Encoding"] === "TFA", IntegerString[n], "n_" <> IntegerString[n]]
termString[{"Apply", symbol_, arguments_}, style_] := applicationString[symbol, arguments, style]

applicationString[symbol_, arguments_, style_] := With[{strings = termString[#, style] & /@ arguments},
	Which[
		interpretedQ[symbol, style] && $interpretedSymbols[symbol["Name"]] === Identity, StringRiffle[strings, ", "],
		interpretedQ[symbol, style], $interpretedSymbols[symbol["Name"]] <> "(" <> StringRiffle[strings, ", "] <> ")",
		strings === {}, symbolWord[symbol, style["Words"]],
		True, symbolWord[symbol, style["Words"]] <> "(" <> StringRiffle[strings, ", "] <> ")"
	]
]

typeString[symbol_, style_] := With[{range = If[symbol["Range"] === "Prop", "$o", sortType[symbol["Range"], style]], domains = sortType[#, style] & /@ symbol["Domains"]},
	Switch[Length[domains],
		0, range,
		1, First[domains] <> " > " <> range,
		_, "(" <> StringRiffle[domains, " * "] <> ") > " <> range
	]
]

tptpLine[name_String, role_String, formula_String] := "tff(" <> name <> ", " <> role <> ",\n    " <> formula <> ")."

$naturalAddition = <|"Name" -> HoldComplete[Plus], "TypeArguments" -> {}, "Domains" -> {$naturalSort, $naturalSort}, "Range" -> $naturalSort|>

tptpProblem[conjecture_, axioms_List, encoding_String, words_Association] := tptpProblem[conjecture, axioms, encoding, words, <||>]
tptpProblem[{conjectureName_String, conjecture_}, axioms_List, encoding : "TFF" | "TFA", words_Association, enumerations_Association] := With[
	{parts = problemParts[conjecture, axioms, encoding, words, enumerations]},
	With[{style = parts["Style"], symbols = parts["Symbols"]},
		StringRiffle[
			Join[
				tptpLine["type_" <> sortWord[#, words], "type", sortWord[#, words] <> ": $tType"] & /@ parts["DeclaredSorts"],
				If[encoding === "TFF", tptpLine["type_n_" <> IntegerString[#], "type", "n_" <> IntegerString[#] <> ": nat"] & /@ parts["Numerals"], {}],
				tptpLine["type_" <> symbolWord[#, words], "type", symbolWord[#, words] <> ": " <> typeString[#, style]] & /@ symbols,
				tptpLine[First[#], "axiom", formulaString[Last[#], style]] & /@ parts["NumeralAxioms"],
				If[encoding === "TFA", rangeAxiom[#, style] & /@ Select[symbols, #["Range"] === $naturalSort &], {}],
				tptpLine[First[#], "axiom", formulaString[Last[#], style]] & /@ parts["SortAxioms"],
				tptpLine[First[#], "axiom", formulaString[Last[#], style]] & /@ axioms,
				{tptpLine[conjectureName, "conjecture", formulaString[conjecture, style]]}
			],
			"\n"
		] <> "\n"
	]
]

(* the words of the problem tptpProblem writes, with what each names, for reading back a proof in those words *)
tptpSymbolTable[{_String, conjecture_}, axioms_List, encoding : "TFF" | "TFA", words_Association, enumerations_Association] := With[
	{parts = problemParts[conjecture, axioms, encoding, words, enumerations]},
	<|
		"Sorts" -> Association[Function[sort, sortWord[sort, words] -> sort] /@ parts["DeclaredSorts"]],
		"Symbols" -> Association[Function[symbol, symbolWord[symbol, words] -> symbol] /@ parts["Symbols"]]
	|>
]

(* what a problem declares: the sorts and symbols it names, TFF's chain of numerals, and the axioms of the numerals and
   of the enumerated sorts; the numbers' operations in TFA are the prover's own and are not declared *)
problemParts[conjecture_, axioms_List, encoding_String, words_Association, enumerations_Association] := Module[
	{style, formulas, numbers, chain, symbols, numeralAxioms, sorts},
	style = <|"Encoding" -> encoding, "Words" -> words|>;
	formulas = Append[Last /@ axioms, conjecture];
	numbers = Union[Cases[formulas, {"Literal", n_Integer} :> n, Infinity]];
	chain = If[encoding === "TFF" && numbers =!= {} && Max[numbers] <= $numeralChainLimit, Range[0, Max[numbers]], numbers];
	symbols = Select[
		DeleteDuplicates[Cases[formulas, {"Apply" | "Atom", symbol_Association, _List} :> symbol, Infinity]],
		! interpretedQ[#, style] &
	];
	numeralAxioms = If[ encoding === "TFF" && numbers =!= {} && 2 <= Max[numbers] <= $numeralChainLimit,
		{"numeral_" <> IntegerString[#], {"Equal", $naturalSort, {"Literal", #}, {"Apply", $naturalAddition, {{"Literal", # - 1}, {"Literal", 1}}}}} & /@ Range[2, Max[chain]],
		{}
	];
	sorts = DeleteDuplicates[Join[
		Cases[formulas, {"ForAll" | "Exists", _String, sort_, _} | {"Equal", sort_, _, _} :> sort, Infinity],
		Catenate[Join[#["Domains"], If[#["Range"] === "Prop", {}, {#["Range"]}], #["TypeArguments"]] & /@ symbols],
		If[chain === {}, {}, {$naturalSort}]
	]];
	<|
		"Style" -> style,
		"Numerals" -> chain,
		"DeclaredSorts" -> Select[sorts, ! (encoding === "TFA" && arithmeticSortQ[#]) &],
		"Symbols" -> DeleteDuplicates[Join[symbols, Catenate[Values[KeyTake[enumerations, sorts]]], If[numeralAxioms === {}, {}, {$naturalAddition}]]],
		"NumeralAxioms" -> numeralAxioms,
		"SortAxioms" -> Catenate[KeyValueMap[enumerationAxioms[#1, #2, words] &, KeyTake[enumerations, sorts]]]
	|>
]

(* the constructors of an enumerated sort are its elements, cases_sort, and are distinct, distinct_sort: the facts that
   analysing an element by its cases needs *)
enumerationAxioms[sort_, constructors_List, words_] := With[{elements = {"Apply", #, {}} & /@ constructors},
	Join[
		{{"cases_" <> sortWord[sort, words], {"ForAll", "X0", sort, connectiveChain["Or", {"Equal", sort, {"Variable", "X0"}, #} & /@ elements]}}},
		If[ Length[elements] < 2,
			{},
			{{"distinct_" <> sortWord[sort, words], connectiveChain["And", {"Not", {"Equal", sort, First[#], Last[#]}} & /@ Subsets[elements, {2}]]}}
		]
	]
]

(* in TFA, the values of an uninterpreted symbol of range ℕ are at least 0 *)
rangeAxiom[symbol_Association, style_] := With[{variables = ("X" <> IntegerString[#]) & /@ Range[0, Length[symbol["Domains"]] - 1]},
	tptpLine[
		"range_" <> symbolWord[symbol, style["Words"]],
		"axiom",
		If[ variables === {},
			"$lesseq(0, " <> symbolWord[symbol, style["Words"]] <> ")",
			"! [" <> StringRiffle[MapThread[#1 <> ": " <> sortType[#2, style] &, {variables, symbol["Domains"]}], ", "] <> "] : $lesseq(0, " <>
				symbolWord[symbol, style["Words"]] <> "(" <> StringRiffle[variables, ", "] <> "))"
		]
	]
]
