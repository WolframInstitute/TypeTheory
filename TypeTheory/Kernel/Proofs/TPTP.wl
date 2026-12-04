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

A proof the prover gives back reads in the same words. tstpDerivation (Proofs/TSTP.wl) gives its formulas as trees of
words; derivationFormula reads one, and derivationClause a clause, its variables and its literals, as first-order formulas
of the problem, through the table tptpSymbolTable gives, which derivationTable extends with the Skolem constants the
derivation declares, read as variables. In TFA $int is ℕ, the prover's comparisons and equations of $int are
naturalComparison's, and an argument of ℕ that is a polynomial with negative terms N reads as Subtract[P, N].
certificateLemmaProof proves a lemma of the derivation, a clause with a certificate of its arithmetic, by
certificateClauseProof (Proofs/Ring.wl).

Nothing here is trusted: the translation states problems for a prover, and decides nothing; what reads back is checked
again by the kernel where it is used.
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
PackageScoped[derivationTable]
PackageScoped[derivationFormula]
PackageScoped[derivationClause]
PackageScoped[certificateLemmaProof]
PackageScoped[derivationSort]
PackageScoped[derivationPlaceSort]
PackageScoped[derivationTerm]
PackageScoped[firstOrderTerm]
PackageScoped[closedClauseProof]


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

derivationTable::usage = "derivationTable[table, derivation] gives the table of a problem's words, as tptpSymbolTable gives it, with \
\"Constants\" -> <|word -> sort, ...|>: the Skolem constants that the records of role type of the derivation, as tstpDerivation reads it, declare."

derivationFormula::usage = "derivationFormula[table, formula] gives the first-order formula that a formula of a derivation, in the words \
of the problem the table names, states: $int read as ℕ, its comparisons and equations by naturalComparison, a Skolem constant as a variable; \
or a Failure \"Unreadable\"."

derivationClause::usage = "derivationClause[table, formula] gives {{{variable, sort}, ...}, {literal, ...}}, the variables a clause of a \
derivation quantifies and its literals as first-order formulas, free in the variables; $false has no literals."

certificateLemmaProof::usage = "certificateLemmaProof[environment, table, formula, steps] gives <|\"Proposition\" -> proposition, \"Proof\" -> proof|>, \
the clause formula of a derivation closed over its variables, the Skolem constants left free, and its proof from the certificate steps, \
or None where the certificate does not refute the negations of its literals, or a Failure \"Unreadable\"."

derivationSort::usage = "derivationSort[table, type] gives the sort of a type of a derivation, $int as ℕ, or throws the kernel failure \"Unreadable\"."

derivationPlaceSort::usage = "derivationPlaceSort[table, formulas, atom, type] gives the sort of atom, a variable or a Skolem constant of the type type \
in the formulas of a derivation: $int as ℤ where atom is an argument of a symbol of the problem in a place of ℤ or a side of an equation whose other \
side is a value of ℤ, and as ℕ otherwise; another type as derivationSort gives it."

derivationTerm::usage = "derivationTerm[table, sorts, term, sort] gives the first-order term a term of a derivation reads as at sort, its variables' \
sorts in sorts, a term of ℕ as its polynomial, a term of ℤ with the integers' operations and \"integerOfNatural\" of each part of ℕ, or throws \
the kernel failure \"Unreadable\"."

firstOrderTerm::usage = "firstOrderTerm[environment, term] gives the core term of a first-order term, its variables free as in firstOrderProposition, \
or a Failure \"Unreadable\"."

closedClauseProof::usage = "closedClauseProof[environment, {{{variable, sort}, ...}, {literal, ...}}, proof] gives <|\"Proposition\" -> proposition, \
\"Proof\" -> proof|>: the clause closed over its variables, and the proof, which holds them free, closed over them."


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Formulas*)


$numeralChainLimit = 64

$naturalSort = {HoldComplete[NonNegativeIntegers], {}}

$integerSort = {HoldComplete[Integers], {}}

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
			{"Exists", variableName[context], sort, formulaOf[environment, betaNormalize[Construct[application, predicate, First[bound]]], Last[bound]]}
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

firstOrderTerm[environment_, term_] := catchKernelFailure[termFrom[environment, term]]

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
(* the core heads hold their parts, HoldAllComplete: the parts are evaluated first and then put in, by Construct, where a
   part written in place would stay an unevaluated call that only taking it apart evaluates *)
propositionOf[environment_, {"Implies", left_, right_}] :=
	Construct[dependentFunctionType, HoldComplete["hypothesis"], propositionOf[environment, left], propositionOf[environment, right], "Explicit"]
propositionOf[environment_, {connective : "And" | "Or" | "Equivalent", left_, right_}] :=
	makeApplication[constantReference[$readConnectives[connective], {}], {propositionOf[environment, left], propositionOf[environment, right]}]
propositionOf[environment_, {"Not", formula_}] := Construct[application, constantReference[HoldComplete[Not], {}], propositionOf[environment, formula]]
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
	{"Variable", word_String} :> makeApplication[freeVariable[readingIdentifier[word]], termFrom[environment, #] & /@ arguments],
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
naturalComparison[relation : "LessEqual" | "Less" | "Equal", left_, right_] := With[{sides = naturalSides[left, right]},
	Replace[relation, {
		"LessEqual" :> {"Atom", $naturalLessEqual, sides},
		"Less" :> {"Atom", $naturalLess, sides},
		"Equal" :> {"Equal", $naturalSort, First[sides], Last[sides]}
	}]
]

(* the terms of ℕ whose difference is left - right, the positive terms of the polynomial and the negative ones; its
   atoms in canonical order, so that one polynomial, however the prover writes it, reads as one pair of terms *)
naturalSides[left_, right_] := Module[{atoms, variables, rules},
	atoms = Sort[DeleteDuplicates[Join[integerAtoms[left], integerAtoms[right]]]];
	variables = AssociationThread[atoms, Array[readingAtom, Length[atoms]]];
	rules = Select[CoefficientRules[Expand[integerPolynomial[left, variables] - integerPolynomial[right, variables]], Values[variables]], Last[#] =!= 0 &];
	{
		naturalPolynomialTerm[Select[rules, Last[#] > 0 &], atoms],
		naturalPolynomialTerm[Replace[Select[rules, Last[#] < 0 &], (exponents_ -> coefficient_) :> exponents -> - coefficient, {1}], atoms]
	}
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
(*Derivations*)


(* the words of a problem's table with the constants a derivation introduces: each word its records of role type give a
   sort, a Skolem constant, which reads as a variable, of ℤ where the derivation's formulas use it as an integer, and
   each they give a function type of sorts, a Skolem function or predicate, which reads as a variable applied to its
   arguments *)
derivationTable[table_Association, derivation_List] := Join[
	table,
	<|
		"Constants" -> Association[Cases[
			derivation,
			KeyValuePattern[{"Role" -> "type", "Formula" -> {"Type", word_String, type_String}}] /;
				! KeyExistsQ[table["Symbols"], word] && derivationSortQ[table, type] :>
				word -> derivationPlaceSort[table, Cases[derivation, KeyValuePattern["Formula" -> formula_] :> formula], {"Apply", word, {}}, type]
		]],
		"Functions" -> Association[Cases[
			derivation,
			KeyValuePattern[{"Role" -> "type", "Formula" -> {"Type", word_String, {"Function", domains : {__String}, range_String}}}] /;
				! KeyExistsQ[table["Symbols"], word] && AllTrue[domains, derivationSortQ[table, #] &] && (range === "$o" || derivationSortQ[table, range]) :>
				word -> <|
					"Name" -> {"Variable", word},
					"TypeArguments" -> {},
					"Domains" -> (derivationSort[table, #] & /@ domains),
					"Range" -> If[range === "$o", "Prop", derivationSort[table, range]]
				|>
		]]
	|>
]

derivationSortQ[table_, type_String] := type === "$int" || KeyExistsQ[table["Sorts"], type]

derivationFormula[table_Association, formula_] := catchKernelFailure[formulaReading[table, <||>, formula]]

derivationClause[table_Association, formula_] := catchKernelFailure[clauseOf[table, <||>, {}, formula]]

clauseOf[table_, sorts_, variables_, {"ForAll", bound_List, body_}] := With[{read = boundSorts[table, body, bound]},
	clauseOf[table, Join[sorts, Association[Rule @@@ read]], Join[variables, read], body]
]
clauseOf[_, _, variables_, {"False"}] := {variables, {}}
clauseOf[table_, sorts_, variables_, {"Or", literals_List}] := {variables, formulaReading[table, sorts, #] & /@ literals}
clauseOf[table_, sorts_, variables_, literal_] := {variables, {formulaReading[table, sorts, literal]}}

(* $int is ℕ where nothing says it is ℤ: the problems print both as $int, a quantifier over ℕ with a guard *)
derivationSort[_, "$int"] := $naturalSort
derivationSort[table_, word_String] /; KeyExistsQ[table["Sorts"], word] := table["Sorts"][word]
derivationSort[_, type_] := unreadable["`1` is no sort of the problem.", {Short[type]}]

(* a variable or Skolem constant of $int is an integer where the formulas give it a place of ℤ: an argument of a symbol of
   the problem whose domain there is ℤ, or a side of an equation whose other side is a symbol's value of ℤ. A place of
   ℤ that the prover's arithmetic fills, as $sum(X, 1) in it, says nothing of X, which the problems print so where a
   natural number stands for an integer, "integerOfNatural"[k + 1] *)
derivationPlaceSort[table_, formulas_, atom_, "$int"] := If[integerPlaceQ[table, formulas, atom], $integerSort, $naturalSort]
derivationPlaceSort[table_, _, _, type_] := derivationSort[table, type]

integerPlaceQ[table_, formulas_, atom_] := Or[
	! FreeQ[formulas, {"Apply" | "Atom", word_String, arguments_List} /; integerArgumentQ[table, word, arguments, atom]],
	! FreeQ[formulas, {"Equal", atom, other_} /; integerValueQ[table, other]],
	! FreeQ[formulas, {"Equal", other_, atom} /; integerValueQ[table, other]]
]

integerArgumentQ[table_, word_, arguments_, atom_] := With[{symbol = Lookup[Join[table["Symbols"], Lookup[table, "Functions", <||>]], word, None]},
	AssociationQ[symbol] && Length[symbol["Domains"]] === Length[arguments] && MemberQ[Transpose[{arguments, symbol["Domains"]}], {atom, $integerSort}]
]

integerValueQ[table_, {"Apply", word_String, _List}] := MatchQ[Lookup[table["Symbols"], word, None], KeyValuePattern["Range" -> $integerSort]]
integerValueQ[_, _] := False

(* the variables of a quantifier, each {variable, sort} by its places in the body *)
boundSorts[table_, body_, bound_List] := Function[variable, {First[variable], derivationPlaceSort[table, body, {"Variable", First[variable]}, Last[variable]]}] /@ bound

formulaReading[table_, sorts_, {quantifier : "ForAll" | "Exists", bound_List, body_}] := With[{read = boundSorts[table, body, bound]},
	Fold[
		Function[{formula, variable}, {quantifier, First[variable], Last[variable], formula}],
		formulaReading[table, Join[sorts, Association[Rule @@@ read]], body],
		Reverse[read]
	]
]
formulaReading[table_, sorts_, {"Not", formula_}] := {"Not", formulaReading[table, sorts, formula]}
formulaReading[table_, sorts_, {connective : "And" | "Or", formulas_List}] := Replace[formulaReading[table, sorts, #] & /@ formulas, {
	{} :> If[connective === "And", {"True"}, {"False"}],
	read_List :> Fold[{connective, #2, #1} &, Reverse[read]]
}]
formulaReading[table_, sorts_, {connective : "Implies" | "Equivalent", left_, right_}] := {connective, formulaReading[table, sorts, left], formulaReading[table, sorts, right]}
formulaReading[_, _, {"True"}] := {"True"}
formulaReading[_, _, {"False"}] := {"False"}
formulaReading[table_, sorts_, {"Atom", "$less", {left_, right_}}] := derivationComparison[table, sorts, "Less", left, right]
formulaReading[table_, sorts_, {"Atom", "$lesseq", {left_, right_}}] := derivationComparison[table, sorts, "LessEqual", left, right]
formulaReading[table_, sorts_, {"Atom", "$greater", {left_, right_}}] := derivationComparison[table, sorts, "Less", right, left]
formulaReading[table_, sorts_, {"Atom", "$greatereq", {left_, right_}}] := derivationComparison[table, sorts, "LessEqual", right, left]
formulaReading[table_, sorts_, {"Equal", left_, right_}] := With[{sort = equationSort[table, sorts, left, right]},
	If[ sort === $naturalSort,
		derivationComparison[table, sorts, "Equal", left, right],
		{"Equal", sort, derivationTerm[table, sorts, left, sort], derivationTerm[table, sorts, right, sort]}
	]
]
formulaReading[table_, sorts_, {"Atom", word_String, arguments_List}] := With[{symbol = problemSymbol[table, word]},
	If[ symbol["Range"] === "Prop" && Length[symbol["Domains"]] === Length[arguments],
		{"Atom", symbol, MapThread[derivationTerm[table, sorts, #1, #2] &, {arguments, symbol["Domains"]}]},
		unreadable["`1` is no predicate of `2` arguments.", {word, Length[arguments]}]
	]
]
formulaReading[_, _, formula_] := unreadable["`1` is no formula of the problem.", {Short[formula]}]

(* the sort of an equation: ℤ where a side is of ℤ, the other side then read as an integer too, else its left side's *)
equationSort[table_, sorts_, left_, right_] := With[{sides = {derivationTermSort[table, sorts, left], derivationTermSort[table, sorts, right]}},
	If[MemberQ[sides, $integerSort], $integerSort, First[sides]]
]

(* a comparison of terms of ℕ as naturalComparison normalizes it; one with a side of ℤ as the integers' relation *)
derivationComparison[table_, sorts_, relation_String, left_, right_] := If[
	equationSort[table, sorts, left, right] === $integerSort,
	integerComparison[relation, integerReading[table, sorts, left], integerReading[table, sorts, right]],
	naturalComparison[relation, integerExpression[table, sorts, left], integerExpression[table, sorts, right]]
]

integerComparison["Equal", left_, right_] := {"Equal", $integerSort, left, right}
integerComparison["Less", left_, right_] := {"Atom", $integerLess, {left, right}}
integerComparison["LessEqual", left_, right_] := {"Atom", $integerLessEqual, {left, right}}

(* a term of ℕ reads as the polynomial it is, P or, where it has negative terms N, Subtract[P, N]: the prover's integer,
   when it is at least 0, and in every literal one term of ℕ for one polynomial *)
derivationTerm[table_, sorts_, term_, sort_] /; sort === $naturalSort := Replace[naturalSides[integerExpression[table, sorts, term], {"Integer", 0}], {
	{positive_, {"Literal", 0}} :> positive,
	{positive_, negative_} :> {"Apply", $naturalSubtraction, {positive, negative}}
}]
derivationTerm[table_, sorts_, term_, sort_] /; sort === $integerSort := integerReading[table, sorts, term]
derivationTerm[table_, sorts_, term_, sort_] := atomReading[table, sorts, term, sort]

(* a term at ℤ: a term of ℕ with no subtraction and no negative number, as $sum(X, 1) of a variable X of ℕ, is that
   natural number as an integer, "integerOfNatural" of its polynomial, as the problems print "integerOfNatural"[k + 1];
   the prover's operations otherwise the integers', a negative number the negation of its absolute value, and an atom
   of ℤ itself *)
integerReading[_, _, {"Integer", n_Integer}] /; n < 0 := {"Apply", $integerNegation, {{"Apply", $integerOfNatural, {{"Literal", -n}}}}}
integerReading[table_, sorts_, term_] /; naturalOperationsQ[term] && derivationTermSort[table, sorts, term] === $naturalSort :=
	{"Apply", $integerOfNatural, {derivationTerm[table, sorts, term, $naturalSort]}}
integerReading[table_, sorts_, {"Apply", operation : "$sum" | "$difference" | "$product", {left_, right_}}] :=
	{"Apply", $integerOperations[operation], {integerReading[table, sorts, left], integerReading[table, sorts, right]}}
integerReading[table_, sorts_, {"Apply", "$uminus", {argument_}}] := {"Apply", $integerNegation, {integerReading[table, sorts, argument]}}
integerReading[table_, sorts_, term_] := atomReading[table, sorts, term, $integerSort]

naturalOperationsQ[term_] := FreeQ[term, {"Apply", "$difference" | "$uminus", _List} | {"Integer", _Integer?Negative}]

$integerOfNatural = <|"Name" -> HoldComplete["integerOfNatural"], "TypeArguments" -> {}, "Domains" -> {$naturalSort}, "Range" -> $integerSort|>

$integerNegation = <|"Name" -> HoldComplete["integerNegation"], "TypeArguments" -> {}, "Domains" -> {$integerSort}, "Range" -> $integerSort|>

$integerOperations = Association[Function[pair, First[pair] -> <|
	"Name" -> HoldComplete @@ {Last[pair]},
	"TypeArguments" -> {},
	"Domains" -> {$integerSort, $integerSort},
	"Range" -> $integerSort
|>] /@ {{"$sum", "integerAddition"}, {"$difference", "integerSubtraction"}, {"$product", "integerMultiplication"}}]

$integerLess = <|"Name" -> HoldComplete["integerLess"], "TypeArguments" -> {}, "Domains" -> {$integerSort, $integerSort}, "Range" -> "Prop"|>

$integerLessEqual = <|"Name" -> HoldComplete["integerLessEqual"], "TypeArguments" -> {}, "Domains" -> {$integerSort, $integerSort}, "Range" -> "Prop"|>

integerExpression[table_, sorts_, {"Apply", "$sum", {a_, b_}}] := {"Sum", integerExpression[table, sorts, a], integerExpression[table, sorts, b]}
integerExpression[table_, sorts_, {"Apply", "$difference", {a_, b_}}] := {"Difference", integerExpression[table, sorts, a], integerExpression[table, sorts, b]}
integerExpression[table_, sorts_, {"Apply", "$product", {a_, b_}}] := {"Product", integerExpression[table, sorts, a], integerExpression[table, sorts, b]}
integerExpression[table_, sorts_, {"Apply", "$uminus", {a_}}] := {"Negation", integerExpression[table, sorts, a]}
integerExpression[_, _, {"Integer", n_Integer}] := {"Integer", n}
integerExpression[table_, sorts_, term_] := atomReading[table, sorts, term, $naturalSort]

(* a term that is no operation of the prover's arithmetic: a variable, a Skolem constant, TFF's numeral n_k or a symbol
   of the problem applied to its arguments, of the sort its place takes *)
atomReading[_, sorts_, {"Variable", variable_String}, sort_] := If[ KeyExistsQ[sorts, variable],
	sortChecked[{"Variable", variable}, sorts[variable], sort],
	unreadable["The variable `1` is not bound.", {variable}]
]
atomReading[table_, _, {"Apply", word_String, {}}, sort_] /; KeyExistsQ[Lookup[table, "Constants", <||>], word] :=
	sortChecked[{"Variable", word}, table["Constants"][word], sort]
atomReading[table_, _, {"Apply", word_String, {}}, sort_] /; ! KeyExistsQ[table["Symbols"], word] && StringMatchQ[word, "n_" ~~ DigitCharacter ..] :=
	sortChecked[{"Literal", FromDigits[StringDrop[word, 2]]}, $naturalSort, sort]
atomReading[table_, sorts_, {"Apply", word_String, arguments_List}, sort_] := With[{symbol = problemSymbol[table, word]},
	If[ Length[symbol["Domains"]] === Length[arguments],
		sortChecked[{"Apply", symbol, MapThread[derivationTerm[table, sorts, #1, #2] &, {arguments, symbol["Domains"]}]}, symbol["Range"], sort],
		unreadable["`1` takes `2` arguments, not `3`.", {word, Length[symbol["Domains"]], Length[arguments]}]
	]
]
atomReading[_, _, term_, _] := unreadable["`1` is no term of the problem.", {Short[term]}]

sortChecked[term_, actual_, expected_] := If[actual === expected, term, unreadable["`1` is of the sort `2`, not `3`.", {Short[term], actual, expected}]]

problemSymbol[table_, word_String] := Replace[
	Lookup[table["Symbols"], word, Lookup[Lookup[table, "Functions", <||>], word, None]],
	None :> unreadable["`1` names no symbol of the problem.", {word}]
]

derivationTermSort[_, sorts_, {"Variable", variable_String}] := Replace[Lookup[sorts, variable, None], None :> unreadable["The variable `1` is not bound.", {variable}]]
derivationTermSort[_, _, {"Integer", _Integer}] := $naturalSort
derivationTermSort[table_, sorts_, {"Apply", "$sum" | "$difference" | "$product" | "$uminus", arguments_List}] :=
	If[AnyTrue[arguments, derivationTermSort[table, sorts, #] === $integerSort &], $integerSort, $naturalSort]
derivationTermSort[table_, _, {"Apply", word_String, {}}] /; KeyExistsQ[Lookup[table, "Constants", <||>], word] := table["Constants"][word]
derivationTermSort[table_, _, {"Apply", word_String, {}}] /; ! KeyExistsQ[table["Symbols"], word] && StringMatchQ[word, "n_" ~~ DigitCharacter ..] := $naturalSort
derivationTermSort[table_, _, {"Apply", word_String, _List}] := Replace[problemSymbol[table, word]["Range"], "Prop" :> unreadable["`1` is a predicate, not a term.", {word}]]
derivationTermSort[_, _, term_] := unreadable["`1` is no term of the problem.", {Short[term]}]

$naturalSubtraction = <|"Name" -> HoldComplete[Subtract], "TypeArguments" -> {}, "Domains" -> {$naturalSort, $naturalSort}, "Range" -> $naturalSort|>

(* the proof of a lemma of a derivation from its certificate: the clause's literals read in the problem's words, the terms
   of the certificate's products and squares read as polynomials, and the clause closed over its variables; its Skolem
   constants stay free, as freeVariable[readingIdentifier[word]] *)
certificateLemmaProof[environment_, table_Association, formula_, steps_List] := catchKernelFailure[Module[{clause, sorts, literals, proof},
	clause = clauseOf[table, <||>, {}, formula];
	sorts = Association[Rule @@@ First[clause]];
	literals = propositionOf[environment, #] & /@ Last[clause];
	proof = certificateClauseProof[literals, certificateTerms[environment, table, sorts, clauseWords[formula], steps]];
	If[proof === None, None, closedClauseProof[environment, clause, proof]]
]]

(* the literals of a clause as the prover printed them, in the order of clauseOf's *)
clauseWords[{"ForAll", _List, body_}] := clauseWords[body]
clauseWords[{"False"}] := {}
clauseWords[{"Or", literals_List}] := literals
clauseWords[literal_] := {literal}

(* the clause {variables, literals} closed over its variables, and its proof from proof, which holds them free *)
closedClauseProof[environment_, {variables_List, literals_List}, proof_] := <|
	"Proposition" -> propositionOf[environment, Fold[{"ForAll", First[#2], Last[#2], #1} &, clauseFormula[literals], Reverse[variables]]],
	"Proof" -> Fold[closedProof[environment, #1, #2] &, proof, Reverse[variables]]
|>

clauseFormula[{}] := {"False"}
clauseFormula[literals_List] := Fold[{"Or", #2, #1} &, Reverse[literals]]

closedProof[environment_, proof_, {variable_String, sort_}] :=
	Construct[lambdaAbstraction, HoldComplete[variable], sortTerm[environment, sort], abstractFreeVariable[proof, readingIdentifier[variable]], "Explicit"]

(* the certificate's steps with their terms read: a product's and a square's terms as polynomials, an equation's sides
   as the positive and negative terms of left - right of ℕ, or as terms of another sort, and a congruence's equation
   by its sides as the prover printed them; the words of each fact, the negation of a literal of the clause, an
   equation or a congruence's item rewritten, give a congruence the printed sides of the equation it uses, and the
   proposition its own rewritten words read as, whose atoms are the reading's *)
certificateTerms[environment_, table_, sorts_, literals_List, steps_List] := First[Fold[
	Function[{state, step}, With[{reading = certificateStepReading[environment, table, sorts, Last[state], step]}, {Append[First[state], First[reading]], Last[reading]}]],
	{{}, AssociationThread[Function[k, "h" <> IntegerString[k]] /@ Range[Length[literals]], complementWord /@ literals]},
	steps
]]

complementWord[{"Not", literal_}] := literal
complementWord[literal_] := {"Not", literal}

(* {step read, words}: the step with its terms read, and the words of the facts with the step's added *)
certificateStepReading[environment_, table_, sorts_, words_, {"Square", name_String, term_}] := {{"Square", name, certificateSides[environment, table, sorts, term]}, words}
certificateStepReading[environment_, table_, sorts_, words_, {"Product", name_String, first_, second_}] :=
	{{"Product", name, certificateFactorSides[environment, table, sorts, first], certificateFactorSides[environment, table, sorts, second]}, words}
certificateStepReading[environment_, table_, sorts_, words_, step : {"Equation", name_String, items_List, _, left_, right_}] := With[{sort = derivationTermSort[table, sorts, left]},
	Which[
		sort === $naturalSort,
			{
				{"Equation", name, items, termFrom[environment, #] & /@ naturalSides[integerExpression[table, sorts, left], integerExpression[table, sorts, right]], sortTerm[environment, sort]},
				Append[words, name -> {"Equal", left, right}]
			},
		equationSortQ[environment, sort],
			{{"Equation", name, items, printedSides[environment, table, sorts, sort, left, right], sortTerm[environment, sort]}, Append[words, name -> {"Equal", left, right}]},
		True,
			{step, words}
	]
]
certificateStepReading[environment_, table_, sorts_, words_, step : {"Congruence", name_String, equation_String, item_String}] := Replace[Lookup[words, equation, None], {
	{"Equal", left_, right_} /; equationSortQ[environment, derivationTermSort[table, sorts, left]] :> With[
		{sort = derivationTermSort[table, sorts, left], rewritten = Replace[Lookup[words, item, None], word : Except[None] :> ReplaceAll[word, left -> right]]},
		{
			{
				"Congruence", name, equation, item, printedSides[environment, table, sorts, sort, left, right], sortTerm[environment, sort],
				If[rewritten === None, None, propositionOf[environment, formulaReading[table, sorts, rewritten]]]
			},
			If[rewritten === None, words, Append[words, name -> rewritten]]
		}
	],
	_ :> {step, words}
}]
certificateStepReading[_, _, _, words_, step_] := {step, words}

(* the sides of an equation read as terms of its sort, as the prover printed them *)
printedSides[environment_, table_, sorts_, sort_, left_, right_] := termFrom[environment, derivationTerm[table, sorts, #, sort]] & /@ {left, right}

(* a sort whose equations the certificate's steps carry: its type is in the first universe of types, the one
   ringCertificateContradiction's equations are in *)
equationSortQ[environment_, sort_] := typeLevel[environment, sortTerm[environment, sort]] === 1

certificateFactorSides[environment_, table_, sorts_, {"Term", term_}] := {"Term", certificateSides[environment, table, sorts, term]}
certificateFactorSides[_, _, _, factor_] := factor

certificateSides[environment_, table_, sorts_, term_] := termFrom[environment, #] & /@ naturalSides[integerExpression[table, sorts, term], {"Integer", 0}]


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
