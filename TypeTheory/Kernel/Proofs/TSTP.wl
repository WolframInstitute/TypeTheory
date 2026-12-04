(* ::Package:: *)

(*
TSTP: the proofs a prover gives in the TPTP language, the derivations of the SZS output format, read as data for the
step re-proof.

tstpDerivation[text] reads the annotated formulas between the lines "SZS output start" and "SZS output end", or of the
whole text when it has no such lines, as a list of records in the order the prover gives them:

	<|"Name" -> name, "Language" -> "tff" | "fof" | "cnf" | "tcf", "Role" -> role, "Formula" -> formula, "Rule" -> rule,
	  "Parents" -> {name, ...}, "Bindings" -> <|variable -> term, ...|>, "NewSymbols" -> {word, ...}, "Status" -> status,
	  "Theories" -> {word, ...}, "Introduced" -> kind, "Axiom" -> name, "Certificate" -> {step, ...}|>

with only the keys its source gives. A parent is a record's name or, where an inference cites file(..., name), the name
of a formula of the problem. The rule of a record is the rule of its inference (resolution, factoring,
instantiation, ...), "file" for a formula of the problem, whose name there is its axiom, or, for a formula the prover
introduces, the first plain word of what it says about it (arithmetic_lemma, trichotomy), else the kind it introduces
(tautology, definition). A formula is in the words of the problem, without the sorts that the problem's table of symbols
gives its words:

	{"ForAll", {{variable, type}, ...}, formula}    {"Exists", ...}    {"Not", formula}
	{"And", {formula, ...}}    {"Or", {formula, ...}}    {"Implies", formula, formula}    {"Equivalent", formula, formula}
	{"Equal", term, term}    {"Atom", word, {term, ...}}    {"True"}    {"False"}
	terms: {"Variable", variable}    {"Apply", word, {term, ...}}    {"Integer", n}    {"Rational", r}    {"Real", r}

A variable of fof or cnf has the type None, and a variable free in a formula of cnf is universal. A type is a word, or
{"Function", {type, ...}, type}; a record of role type has the formula {"Type", word, type}. A certificate refutes the
negations of the literals of the clause it comes with, h1, h2, ... in order:

	{"Cut", name, {{hypothesis, multiplier}, ...}, divisor}    {"Rounding", name, {{hypothesis, multiplier}, ...}, divisor}
	{"Product", name, factor, factor}    {"Square", name, term}    {"Antisymmetry", name, hypothesis, hypothesis}
	{"Congruence", name, equation, hypothesis}    {"Equation", name, {{hypothesis, multiplier}, ...}, divisor, term, term}
	{"Sum", {{hypothesis, multiplier}, ...}, constant}    {"Identity", hypothesis}    {"Complementary", hypothesis, hypothesis}
	{"Other", word, {argument, ...}}

a hypothesis the name of a negated literal or of an earlier step, a factor one or {"Term", term}. A cut's divisor divides
every coefficient of its combination, which is positive, and the step is the combination over it, minus 1, at least 0; a
rounding's divides every coefficient but the constant, which it divides and rounds down. A square is term^2 >= 0, its
term one of the clause's or the sum or difference of two; antisymmetry gives p = 0 from p >= 0 and -p >= 0; an equation
is left = right, the combination of equations over the divisor, left the atom it solves; a congruence is the hypothesis
with each occurrence of the equation's left side, as printed, replaced by its right side. Identity,
an equation whose sides are one polynomial, and Complementary, two literals of one atom with opposite signs, are whole
certificates. What does not read is Failure["Unreadable", ...].
Nothing here is trusted: a record says what the prover claims, and the step re-proof proves it again.

FindProof's "ProofSteps" gives the same records, but as Wolfram expressions with live heads, which evaluate (X = X is
True), and without the sorts of the variables; the step re-proof needs every literal as the prover printed it.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[tstpDerivation]
PackageScoped[tstpTokens]


(* ::Section:: *)
(*Usage Messages*)


tstpDerivation::usage = "tstpDerivation[text] gives the annotated formulas of the TSTP derivation text, the part between the lines \
SZS output start and SZS output end where it has them, as a list of <|\"Name\" -> name, \"Role\" -> role, \"Formula\" -> formula, \
\"Rule\" -> rule, ...|>, the formulas as trees in the words of the problem, or Failure[\"Unreadable\", ...]."

tstpTokens::usage = "tstpTokens[text] gives the tokens of the TPTP text: {\"Word\", word}, {\"Variable\", name}, {\"Number\", value}, \
{\"Distinct\", text}, the punctuation and connectives as strings, and {\"Unknown\", character} for a character TPTP does not use; \
comments are dropped."


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Tokens*)


tstpDerivation[text_String] := catchKernelFailure[tstpRecord /@ tstpRecords[tstpTokens[tstpProofBlock[text]]]]

tstpUnreadable[template_String, parameters_List] := kernelFailure["Unreadable", template, parameters]

(* the lines between the SZS markers, the rest of the start line dropped; the "% " before the end marker is a comment *)
tstpProofBlock[text_String] := Replace[
	StringCases[text, RegularExpression["SZS output start[^\\n]*\\n((?s:.)*?)SZS output end"] :> "$1", 1],
	{{block_String} :> block, _ :> text}
]

tstpTokens[text_String] := StringCases[text, {
	RegularExpression["%[^\\n]*"] :> Nothing,
	RegularExpression["/\\*(?s:.)*?\\*/"] :> Nothing,
	quoted : RegularExpression["'(?:[^'\\\\]|\\\\.)*'"] :> {"Word", tstpUnquoted[quoted]},
	distinct : RegularExpression["\"(?:[^\"\\\\]|\\\\.)*\""] :> {"Distinct", tstpUnquoted[distinct]},
	number : RegularExpression["[+-]?[0-9]+(?:/[0-9]+|\\.[0-9]+)?"] :> {"Number", tstpNumber[number]},
	word : RegularExpression["\\$\\$?[A-Za-z_][A-Za-z0-9_]*|[a-z][A-Za-z0-9_]*"] :> {"Word", word},
	variable : RegularExpression["[A-Z][A-Za-z0-9_]*"] :> {"Variable", variable},
	connective : RegularExpression["<=>|<~>|=>|<=|~\\||~&|!=|[()\\[\\],:.!?~&|=>*]"] :> connective,
	character : RegularExpression["\\S"] :> {"Unknown", character}
}]

tstpUnquoted[text_String] := StringReplace[StringTake[text, {2, -2}], {"\\\\" -> "\\", "\\'" -> "'", "\\\"" -> "\""}]

(* an integer, p/q or a decimal, exactly *)
tstpNumber[text_String] := With[{sign = If[StringStartsQ[text, "-"], -1, 1], unsigned = StringDelete[text, StartOfString ~~ ("+" | "-")]},
	Which[
		StringContainsQ[unsigned, "/"], With[{parts = StringSplit[unsigned, "/"]},
			If[ FromDigits[Last[parts]] === 0,
				tstpUnreadable["The number `1` divides by 0.", {text}],
				{"Rational", sign FromDigits[First[parts]] / FromDigits[Last[parts]]}
			]
		],
		StringContainsQ[unsigned, "."], With[{parts = StringSplit[unsigned, "."]},
			{"Real", sign FromDigits[StringJoin[parts]] / 10^StringLength[Last[parts]]}
		],
		True, {"Integer", sign FromDigits[unsigned]}
	]
]

(* the records end at the full stops outside every parenthesis and bracket *)
tstpRecords[tokens_List] := With[
	{
		ends = Flatten[Position[
			Transpose[{tokens, Accumulate[Replace[tokens, {"(" | "[" -> 1, ")" | "]" -> -1, _ -> 0}, {1}]]}],
			{".", 0},
			{1},
			Heads -> False
		]]
	},
	If[ Length[tokens] > Max[ends, 0],
		tstpUnreadable["The derivation ends inside an annotated formula: `1`.", {tstpTokensText[Drop[tokens, Max[ends, 0]]]}],
		Most /@ TakeList[tokens, Differences[Prepend[ends, 0]]]
	]
]

(* the first tokens of a list, for a reason; the end of the text where there are none *)
tstpTokensText[{}] := "the end"
tstpTokensText[tokens_List] := StringRiffle[tstpTokenText /@ Take[tokens, UpTo[12]], " "]

tstpTokenText[{"Number", {_, value_}}] := ToString[value, InputForm]
tstpTokenText[{_String, text_String}] := text
tstpTokenText[text_String] := text

tstpExpect[token_, {token_, rest___}] := {rest}
tstpExpect[token_, tokens_List] := tstpUnreadable["`1` was expected at `2`.", {token, tstpTokensText[tokens]}]


(* ::Subsection:: *)
(*Annotated formulas*)


tstpRecord[{{"Word", language : "tff" | "fof" | "cnf" | "tcf"}, "(", name_, ",", {"Word", role_String}, ",", rest___}] := Module[
	{formula, source, after},
	{formula, after} = If[role === "type", tstpTypeDeclaration[{rest}], tstpFormula[{rest}]];
	{source, after} = Replace[after, {{",", more___} :> tstpGeneral[{more}], _ :> {None, after}}];
	after = Replace[after, {{",", more___} :> Last[tstpGeneral[{more}]], _ :> after}];
	Replace[tstpExpect[")", after], {
		{} :> Join[<|"Name" -> tstpName[name], "Language" -> language, "Role" -> role, "Formula" -> formula|>, tstpSource[source]],
		extra_List :> tstpUnreadable["`1` follows the annotated formula `2`.", {tstpTokensText[extra], tstpName[name]}]
	}]
]
tstpRecord[tokens_List] := tstpUnreadable["`1` is no annotated formula of tff, fof, cnf or tcf.", {tstpTokensText[tokens]}]

tstpName[{"Word", word_String}] := word
tstpName[{"Number", {"Integer", n_Integer}}] := IntegerString[n]
tstpName[token_] := tstpUnreadable["`1` is no name of an annotated formula.", {tstpTokensText[{token}]}]


(* ::Subsection:: *)
(*Formulas*)


(* a unit formula, then a chain of | or of &, or one binary connective; TPTP brackets every other mixture *)
tstpFormula[tokens_List] := With[{unit = tstpUnit[tokens]},
	Replace[Last[unit], {
		{"|", ___} :> tstpChain["Or", "|", unit],
		{"&", ___} :> tstpChain["And", "&", unit],
		{connective : "=>" | "<=>" | "<=" | "<~>" | "~|" | "~&", rest___} :> With[{right = tstpUnit[{rest}]},
			{tstpBinary[connective, First[unit], First[right]], Last[right]}
		],
		_ :> unit
	}]
]

tstpChain[head_String, operator_String, unit_List] := With[
	{
		chain = NestWhile[
			Function[state, With[{next = tstpUnit[Rest[Last[state]]]}, {Append[First[state], First[next]], Last[next]}]],
			{{First[unit]}, Last[unit]},
			Function[state, MatchQ[Last[state], {operator, ___}]]
		]
	},
	{{head, First[chain]}, Last[chain]}
]

tstpBinary["=>", left_, right_] := {"Implies", left, right}
tstpBinary["<=", left_, right_] := {"Implies", right, left}
tstpBinary["<=>", left_, right_] := {"Equivalent", left, right}
tstpBinary["<~>", left_, right_] := {"Not", {"Equivalent", left, right}}
tstpBinary["~|", left_, right_] := {"Not", {"Or", {left, right}}}
tstpBinary["~&", left_, right_] := {"Not", {"And", {left, right}}}

tstpUnit[{"(", rest___}] := Replace[tstpFormula[{rest}], {
	{formula_, {")", after___}} :> {formula, {after}},
	{_, after_List} :> tstpUnreadable["`1` was expected at `2`.", {")", tstpTokensText[after]}]
}]
tstpUnit[{quantifier : "!" | "?", "[", rest___}] := With[{variables = tstpVariables[{rest}]},
	With[{body = tstpUnit[tstpExpect[":", Last[variables]]]},
		{{If[quantifier === "!", "ForAll", "Exists"], First[variables], First[body]}, Last[body]}
	]
]
tstpUnit[{"~", rest___}] := With[{unit = tstpUnit[{rest}]}, {{"Not", First[unit]}, Last[unit]}]
tstpUnit[tokens_List] := tstpAtomic[tokens]

(* X: type, ... ] *)
tstpVariables[tokens_List] := With[
	{
		variables = NestWhile[
			Function[state, With[{next = tstpVariable[Rest[Last[state]]]}, {Append[First[state], First[next]], Last[next]}]],
			With[{first = tstpVariable[tokens]}, {{First[first]}, Last[first]}],
			Function[state, MatchQ[Last[state], {",", ___}]]
		]
	},
	{First[variables], tstpExpect["]", Last[variables]]}
]

tstpVariable[{{"Variable", name_String}, ":", rest___}] := With[{type = tstpType[{rest}]}, {{name, First[type]}, Last[type]}]
tstpVariable[{{"Variable", name_String}, rest___}] := {{name, None}, {rest}}
tstpVariable[tokens_List] := tstpUnreadable["`1` is no quantified variable.", {tstpTokensText[tokens]}]

(* a term, an equation or disequation of terms, or $true and $false *)
tstpAtomic[tokens_List] := With[{left = tstpTerm[tokens]},
	Replace[Last[left], {
		{relation : "=" | "!=", rest___} :> With[{right = tstpTerm[{rest}]},
			{If[relation === "=", {"Equal", First[left], First[right]}, {"Not", {"Equal", First[left], First[right]}}], Last[right]}
		],
		after_ :> {tstpProposition[First[left]], after}
	}]
]

tstpProposition[{"Apply", "$true", {}}] := {"True"}
tstpProposition[{"Apply", "$false", {}}] := {"False"}
tstpProposition[{"Apply", word_String, arguments_List}] := {"Atom", word, arguments}
tstpProposition[term_] := tstpUnreadable["`1` is no proposition.", {term}]

tstpTerm[{{"Variable", name_String}, rest___}] := {{"Variable", name}, {rest}}
tstpTerm[{{"Number", number_List}, rest___}] := {number, {rest}}
tstpTerm[{{"Distinct", text_String}, rest___}] := {{"Distinct", text}, {rest}}
tstpTerm[{{"Word", word_String}, "(", rest___}] := With[{arguments = tstpSequence[tstpTerm, {rest}, ")"]},
	{{"Apply", word, First[arguments]}, Last[arguments]}
]
tstpTerm[{{"Word", word_String}, rest___}] := {{"Apply", word, {}}, {rest}}
tstpTerm[tokens_List] := tstpUnreadable["`1` is no term.", {tstpTokensText[tokens]}]

(* item, item, ... closer, each item read by reader *)
tstpSequence[reader_, tokens_List, closer_String] := With[
	{
		items = NestWhile[
			Function[state, With[{next = reader[Rest[Last[state]]]}, {Append[First[state], First[next]], Last[next]}]],
			With[{first = reader[tokens]}, {{First[first]}, Last[first]}],
			Function[state, MatchQ[Last[state], {",", ___}]]
		]
	},
	{First[items], tstpExpect[closer, Last[items]]}
]


(* ::Subsection:: *)
(*Types*)


tstpTypeDeclaration[{"(", rest___}] := Replace[tstpTypeDeclaration[{rest}], {
	{declaration_, {")", after___}} :> {declaration, {after}},
	{_, after_List} :> tstpUnreadable["`1` was expected at `2`.", {")", tstpTokensText[after]}]
}]
tstpTypeDeclaration[{{"Word", word_String}, ":", rest___}] := With[{type = tstpType[{rest}]}, {{"Type", word, First[type]}, Last[type]}]
tstpTypeDeclaration[tokens_List] := tstpUnreadable["`1` is no type declaration.", {tstpTokensText[tokens]}]

(* a word, word > type, (type * ... * type) > type, or (type) *)
tstpType[{{"Word", word_String}, ">", rest___}] := With[{range = tstpType[{rest}]}, {{"Function", {word}, First[range]}, Last[range]}]
tstpType[{{"Word", word_String}, rest___}] := {word, {rest}}
tstpType[{"(", rest___}] := With[
	{
		factors = NestWhile[
			Function[state, With[{next = tstpType[Rest[Last[state]]]}, {Append[First[state], First[next]], Last[next]}]],
			With[{first = tstpType[{rest}]}, {{First[first]}, Last[first]}],
			Function[state, MatchQ[Last[state], {"*", ___}]]
		]
	},
	Replace[Last[factors], {
		{")", ">", after___} :> With[{range = tstpType[{after}]}, {{"Function", First[factors], First[range]}, Last[range]}],
		{")", after___} /; Length[First[factors]] === 1 :> {First[First[factors]], {after}},
		after_ :> tstpUnreadable["`1` is no type.", {tstpTokensText[after]}]
	}]
]
tstpType[tokens_List] := tstpUnreadable["`1` is no type.", {tstpTokensText[tokens]}]


(* ::Subsection:: *)
(*Sources*)


(* TPTP's general terms: word(general, ...), [general, ...], general : general, variables and numbers; $fot holds a term
   and $fof, $tff and $cnf a formula *)
tstpGeneral[tokens_List] := With[{data = tstpGeneralData[tokens]},
	Replace[Last[data], {
		{":", rest___} :> With[{right = tstpGeneral[{rest}]}, {{"Colon", First[data], First[right]}, Last[right]}],
		_ :> data
	}]
]

tstpGeneralData[{"[", "]", rest___}] := {{"List", {}}, {rest}}
tstpGeneralData[{"[", rest___}] := With[{items = tstpSequence[tstpGeneral, {rest}, "]"]}, {{"List", First[items]}, Last[items]}]
tstpGeneralData[{{"Word", "$fot"}, "(", rest___}] := With[{term = tstpTerm[{rest}]}, {{"Term", First[term]}, tstpExpect[")", Last[term]]}]
tstpGeneralData[{{"Word", "$fof" | "$tff" | "$cnf"}, "(", rest___}] := With[{formula = tstpFormula[{rest}]},
	{{"Formula", First[formula]}, tstpExpect[")", Last[formula]]}
]
tstpGeneralData[{{"Word", word_String}, "(", rest___}] := With[{arguments = tstpSequence[tstpGeneral, {rest}, ")"]},
	{{"Apply", word, First[arguments]}, Last[arguments]}
]
tstpGeneralData[{{"Word", word_String}, rest___}] := {{"Apply", word, {}}, {rest}}
tstpGeneralData[{{"Variable", name_String}, rest___}] := {{"Variable", name}, {rest}}
tstpGeneralData[{{"Number", number_List}, rest___}] := {number, {rest}}
tstpGeneralData[{{"Distinct", text_String}, rest___}] := {{"Distinct", text}, {rest}}
tstpGeneralData[tokens_List] := tstpUnreadable["`1` is no general term.", {tstpTokensText[tokens]}]

tstpSource[None] := <||>
tstpSource[{"Apply", "file", {_, axiom_, ___}}] := <|"Rule" -> "file", "Axiom" -> tstpGeneralWord[axiom]|>
tstpSource[{"Apply", "file", {_}}] := <|"Rule" -> "file"|>
tstpSource[{"Apply", "inference", {{"Apply", rule_String, {}}, {"List", information_List}, {"List", parents_List}}}] := Join[
	<|"Rule" -> rule, "Parents" -> tstpParent /@ DeleteCases[parents, {"Apply", "theory", _}]|>,
	tstpTheories[Cases[parents, {"Apply", "theory", {theory_, ___}} :> tstpGeneralWord[theory]]],
	tstpInformation[information]
]
tstpSource[{"Apply", "introduced", {{"Apply", kind_String, {}}, rest___}}] := With[
	{information = Replace[{rest}, {{{"List", items_List}, ___} :> items, _ -> {}}]},
	Join[
		<|"Rule" -> First[Cases[information, {"Apply", word_String, {}} :> word], kind], "Introduced" -> kind, "Parents" -> {}|>,
		tstpInformation[information]
	]
]
tstpSource[source_] := tstpUnreadable["`1` is no source of an annotated formula.", {source}]

tstpGeneralWord[{"Apply", word_String, {}}] := word
tstpGeneralWord[{"Integer", n_Integer}] := IntegerString[n]
tstpGeneralWord[general_] := tstpUnreadable["`1` is no name.", {general}]

tstpParent[parent : {"Apply", _String, {}} | {"Integer", _Integer}] := tstpGeneralWord[parent]
tstpParent[{"Apply", "file", {_, axiom_, ___}}] := tstpGeneralWord[axiom]
tstpParent[parent_] := tstpUnreadable["The parent `1` is no name of an annotated formula.", {parent}]

tstpTheories[{}] := <||>
tstpTheories[theories_List] := <|"Theories" -> theories|>

(* status(s), bind(X, term), new_symbols(kind, [word, ...]) and certificate([step, ...]); other information is ignored *)
tstpInformation[information_List] := Join[
	Replace[Cases[information, {"Apply", "status", {status_}} :> tstpGeneralWord[status]], {{status_, ___} :> <|"Status" -> status|>, {} -> <||>}],
	Replace[Cases[information, {"Apply", "bind", {{"Variable", variable_String}, term_}} :> (variable -> Replace[term, {"Term", inner_} :> inner])], {
		{} -> <||>,
		bindings_List :> <|"Bindings" -> Association[bindings]|>
	}],
	Replace[Catenate[Cases[information, {"Apply", "new_symbols", {_, {"List", symbols_List}}} :> tstpGeneralWord /@ symbols]], {
		{} -> <||>,
		symbols_List :> <|"NewSymbols" -> symbols|>
	}],
	Replace[Cases[information, {"Apply", "certificate", {{"List", steps_List}}} :> steps], {
		{steps_List, ___} :> <|"Certificate" -> tstpCertificateStep /@ steps|>,
		{} -> <||>
	}]
]

tstpCertificateStep[{"Apply", kind : "cut" | "rounding", {{"Apply", name_String, {}}, {"List", combination_List}, divisor : {"Integer", _Integer}}}] :=
	{Capitalize[kind], name, tstpCombination /@ combination, Last[divisor]}
tstpCertificateStep[{"Apply", "product", {{"Apply", name_String, {}}, left_, right_}}] := {"Product", name, tstpFactor[left], tstpFactor[right]}
tstpCertificateStep[{"Apply", "square", {{"Apply", name_String, {}}, {"Term", term_}}}] := {"Square", name, term}
tstpCertificateStep[{"Apply", "identity", {{"Apply", hypothesis_String, {}}}}] := {"Identity", hypothesis}
tstpCertificateStep[{"Apply", "complementary", {{"Apply", first_String, {}}, {"Apply", second_String, {}}}}] := {"Complementary", first, second}
tstpCertificateStep[{"Apply", "antisymmetry", {{"Apply", name_String, {}}, {"Apply", lower_String, {}}, {"Apply", upper_String, {}}}}] :=
	{"Antisymmetry", name, lower, upper}
tstpCertificateStep[{"Apply", "congruence", {{"Apply", name_String, {}}, {"Apply", equation_String, {}}, {"Apply", item_String, {}}}}] :=
	{"Congruence", name, equation, item}
tstpCertificateStep[{"Apply", "equation", {{"Apply", name_String, {}}, {"List", combination_List}, divisor : {"Integer", _Integer}, {"Term", left_}, {"Term", right_}}}] :=
	{"Equation", name, tstpCombination /@ combination, Last[divisor], left, right}
tstpCertificateStep[{"Apply", "sum", {{"List", combination_List}, constant : {"Integer" | "Rational", _}}}] :=
	{"Sum", tstpCombination /@ combination, Last[constant]}
tstpCertificateStep[{"Apply", word_String, arguments_List}] := {"Other", word, arguments}
tstpCertificateStep[step_] := tstpUnreadable["`1` is no step of a certificate.", {step}]

tstpCombination[{"Colon", {"Apply", hypothesis_String, {}}, multiplier : {"Integer" | "Rational", _}}] := {hypothesis, Last[multiplier]}
tstpCombination[term_] := tstpUnreadable["`1` is no multiple of a hypothesis.", {term}]

tstpFactor[{"Apply", hypothesis_String, {}}] := hypothesis
tstpFactor[{"Term", term_}] := {"Term", term}
tstpFactor[factor_] := tstpUnreadable["`1` is no factor of a product.", {factor}]
