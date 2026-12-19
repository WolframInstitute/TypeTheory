(* ::Package:: *)

(*
Formatting: how terms and proofs look in a notebook.

A TypeTheoryTerm shows its term in mathematical notation. The display is built from built-in operators,
so the Wolfram Language's own typesetting decides where parentheses go:

	Typed[x, A]                         x ∶ A                Colon
	TypedImplicit[x, A]                 {x ∶ A}
	Typed[x, A, q], TypedImplicit[x, A, q]   q x ∶ A, {q x ∶ A}   the quantity first, as Idris writes it
	Annotation[Typed[x, A], kind]       {x ∶ A}, ⦃x ∶ A⦄, [x ∶ A]
	ForAll[{b1, b2}, B]                 ∀_b1 ∀_b2 B          ForAll, one binder at a time
	Exists[{b}, B]                      ∃_b B
	Function[{b1, b2}, t]               (b1) (b2) ↦ t        RightTeeArrow
	Implies[A, Implies[B, C]]           A ⇒ B ⇒ C            DoubleRightArrow
	A -> B -> C, TypeSpecifier[{A, B} -> C]  A → B → C       RightArrow
	RightTee[{h1, h2}, T]               h1, h2 ⊢ T
	TypeUniverse[0], [1], [u + 1], [u]  Prop, Type, Type u, Sort u
	TypeUniverse[Max[1, u]]             Sort (max 1 u)
	TypeUniverse[Max[u + 1, v + 1]]     Type (max u v)
	NonNegativeIntegers                 ℕ
	InductiveRecursor[I]                I_rec
	InductiveRecursor[I, k]             I_rec_k              the recursor on the k-th type I's block nests
	And[a, b], Or[a, b], Not[a]         a ∧ b, a ∨ b, ¬a
	Booleans, "true", "false"          𝔹, true, false       a constant named by a string shows as the string
	Circle                              𝕊¹                   the circle of the HoTT environment
	"and", "or", "not"                  a && b, a || b, !a   the operations of the Booleans
	Integers                            ℤ                    the integers of TypeTheoryEnvironment["Integers"]
	"integerAddition" and the others    x + y, x y, x - y, -x, x^n, x ≤ y, ...   as the natural numbers' operations
	"integerOfNatural"[n]               ↑n, or the literal n itself
	Rationals                           ℚ                    the rationals of TypeTheoryEnvironment["Rationals"]
	"rationalAddition" and the others   x + y, x y, x - y, -x, x^n, x^-1, x / y, x ≤ y, ...   as the integers' operations
	"rationalOfInteger"[x]              ↑x, or the literal itself
	"rationalOfPair"["pair"[a, b]]        a / (b + 1), and a where b is 0, for a literal b
	zero, successor[n]                  0, n + 1             the natural numbers of the term's environment
	NaturalNumberPredecessor[n]         n - 1
	IntervalZero, IntervalOne           0, 1                 the endpoints of the interval of cubical type theory
	IntervalMeet, IntervalJoin, IntervalReverse   r ∧ s, r ∨ s, ~r
	Path[Function[{i}, A], a, b]        a ≡ b                Congruent, where the line is constant
	CartesianProductType[A, B]          A × B                Cross, which takes ×; A × B × C for A × (B × C)
	DisjointUnionType[A, B]             A | B                Alternatives, as the pattern _A | _B; A | B | C for A | (B | C)
	"pair"[a, "pair"[b, c]]                 (a, b, c)
	DependentSum[A, Function[{b}, B]]   Σ_b B                NotExists, which takes Σ, one binder
	"dependentPair"[a, b]                 〈a, b〉              LeftAngleBracket, as AngleBracket shows
	Prepend[1][Prepend[2][{}]]          {1, 2}               in braces: [1, 2] in f[[1, 2]] would read as Part
	Prepend[x][l]                       Prepend • x • l      by Application, where l is no literal
	"sequencePrepend"[1, "emptySequence"]   [1]                  "emptySequence" as [], a sequence in brackets
	Sequence[A, B]                      [A, B]               the type, as the sequences show; Sequence @@ As for a list
	                                                         As of types that is no literal
	List[A]                             {A}                  the type, as the Wolfram Language shows List[A]
	Subtype[Function[{x}, p]]           {x ∶ A // p}         one binder

A constant named by a symbol outside System, a type or a function alike, as Option or a declared degree,
shows in bold, so that it is told apart from a constant named by a string, which shows as the
string does, and from a variable. A constant named by a string is never bold, nor is a notation, as ℕ, nor a System
symbol, as True, And, List or Sequence, which shows as the Wolfram Language shows it.

A variable the term binds, and a hypothesis of a goal in its target, shows in the green of a local variable; a universe
level, as the u of Type u, in gray; an unsolved metavariable, as ?u3, in the orange of a hole ($displayColors).
The display rewrites the syntax tree of the term with these operators, rebuilds it held, and takes its
boxes with MakeBoxes; InterpretationBox keeps the term itself behind the display. The bound variables of
the prelude and of generated recursors are symbols of the paclet's private contexts, shown by their names.

TraditionalForm shows a term for reading. An application is f(x), an equation a = b, and a recursor applied to all its
arguments is its cases: the recursor beside the term it recurses on, a row for its motive and a row for each
constructor, labelled by the constructor applied to the variables of the case; a function whose value is such cases
stands over them. The boxes are StandardForm's all the same, so that a sum and a product keep the order the term has,
and the types on mouseover, which follow the standard layout part by part, are left out.

A TypeTheoryProofTree shows drawn, as natural deduction is written: each conclusion under a line over its premises, the
rule named at the line's right, →I, →E, ∧I, ∧E, ∨I, ∨E or ⊥E, and an assumption bare.
A TypeTheoryProof shows its open goals as a list of hypotheses over the goal, as in a proof assistant's
goal view. A declaration shows as its keyword, its name and its type, as in a proof assistant's source;
a rewrite rule shows its two sides as lhs ⟶ rhs, apart from the arrow of function types.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[typeTheoryBoxes]
PackageScoped[expressionOfSyntax]
PackageScoped[sequencePieces]
PackageScoped[prependedElements]
PackageScoped[associationPairsQ]
PackageScoped[ruleSyntaxQ]
PackageScoped[constructedPieces]
PackageScoped[stringOfSyntax]
PackageScoped[rememberDisplayEnvironment]
PackageScoped[declarationEnvironment]
PackageScoped[displaySyntax]
PackageScoped[$displayColors]
PackageScoped[$displayTooltips]
PackageScoped[tooltipsWanted]
PackageScoped[messageTemplate]
PackageScoped[messageText]
PackageScoped[templateString]
PackageScoped[successTemplate]


(* ::Section:: *)
(*Usage Messages*)


typeTheoryBoxes::usage = "typeTheoryBoxes[syntax, form] gives boxes showing the syntax tree of a term in mathematical notation."
declarationEnvironment::usage = "declarationEnvironment[declaration] gives the environment that declaration was read from or made for, or None."
tooltipsWanted::usage = "tooltipsWanted[] is True where a display shows the types of its parts on mouseover."
displaySyntax::usage = "displaySyntax[syntax] rewrites the syntax tree of a term with the built-in operators that show it in mathematical notation."
$displayTooltips::usage = "$displayTooltips is True where a display shows the types of its parts on mouseover, of constants, bound variables, numbers, strings and operators, False where it does not, and Automatic, the default, where a front end draws the display or TYPETHEORY_NOTEBOOK_BOXES is \"True\"."
prependedElements::usage = "prependedElements[syntax] gives the elements of the list literal syntax, {} where it is none."
ruleSyntaxQ::usage = "ruleSyntaxQ[syntax] gives True if syntax is a rule, lhs -> rhs or lhs :> rhs."
associationPairsQ::usage = "associationPairsQ[syntax] gives True if syntax is a list literal of pairs, the pairs of an association written out."
$displayColors::usage = "$displayColors is the Association of the colors a display gives a bound variable, a universe level and an unsolved metavariable."
messageTemplate::usage = "messageTemplate[template] gives the template of a Failure's message, the string template with its parameters inserted as text, by messageText."
messageText::usage = "messageText[value] gives value as the plain text a message shows: a string as it is, a term or another expression as the text of its boxes, without boxes, tooltips or styles, wherever it is read."
templateString::usage = "templateString[failure] gives the string template of the message of failure, or None where it has none."
successTemplate::usage = "successTemplate[tag] gives the string template of the message of the kernel's Success with that tag."


(* ::Section:: *)
(*Function Definitions*)


(* Naturals, written for the natural numbers, shows as they do, unless the term binds a variable of that name *)
typeTheoryBoxes[syntax_, form_] := displayed[syntax, form,
	traditionalBoxes[form] @ inspectableBoxes @ quantifiedOperandBoxes @ typeOperatorBoxes @ logicalOperatorBoxes @
		Replace[heldFromSyntax[inspectable[displaySyntax[syntax]]], HoldComplete[display_] :> MakeBoxes[display, StandardForm]]
]

(* The boxes are those of StandardForm in TraditionalForm too. The Wolfram Language's TraditionalForm puts the terms of a
   sum and the factors of a product in an order of its own, also in boxes that a rule of MakeBoxes gave it, and a term
   shows its sums as they are. What TraditionalForm shows differently the display decides, by $displayForm: f(x) for an
   application, a recursor as its cases, and = for an equation, which is put in here. *)
(* an equation's sign is "==" from a kernel on its own and the one character of a notebook's from a kernel with a front end *)
traditionalBoxes[TraditionalForm][boxes_] := ReplaceAll[boxes, "==" | "\[Equal]" | "\[LongEqual]" -> "="]
traditionalBoxes[_][boxes_] := boxes

(* the state a display of the syntax of a term reads while it is built, in a notebook and in text alike *)
SetAttributes[displayed, HoldRest]
displayed[syntax_, form_, body_] := Block[
	{
		$displayedNaturalNumbers = displayedNaturalNumbers[],
		$naturalsBound = ! FreeQ[syntax, syntaxApplication[syntaxSymbol[HoldComplete[Typed | TypedImplicit]], {syntaxSymbol[HoldComplete[Naturals]], __}]],
		$boundSymbols = Join[$goalSymbols, boundSymbols[syntax]],
		$boundTypes = Join[$goalTypes, boundTypes[syntax]],
		$symbolConstants = <||>,
		$constantTypes = <||>,
		(* the types on mouseover follow the standard layout, part by part, left to right, which TraditionalForm rearranges *)
		$tooltipsShown = tooltipsWanted[] && form === StandardForm && LeafCount[syntax] <= $tooltipLeafLimit,
		$displayForm = form,
		$notationHeads = notationHeads[form],
		$notationChecks = <||>,
		$displayBoxes = <||>
	},
	Block[{$displayTrace = displayTrace[syntax], $operatorTips = <||>, $leafTips = <||>, $tipKeys = <||>, $tipBoxes = <||>, $coreTypeSyntax = <||>}, body]
]

(* in text, as a front end that shows OutputForm prints it, a term shows as it shows in a notebook; a Format rule with a
   condition never applies, so the test is inside *)
TypeTheoryTerm /: Format[term : TypeTheoryTerm[expression_, environment___], OutputForm] := If[ MatchQ[{environment}, {} | {_?environmentQ} | {_String}],
	withDisplayEnvironment[termEnvironment[term], textDisplay[toSyntax[expression]]],
	OutputForm[ToString[Unevaluated[term], InputForm]]
]
(* TextString, which inserts each parameter of a String template, writes a term as a failure's message does, not as
   TypeTheoryTerm[...]: Wolfram's Success applies only a String template, so the kernel's successes give one *)
TypeTheoryTerm /: TextString[term : TypeTheoryTerm[expression_, environment___]] /; MatchQ[{environment}, {} | {_?environmentQ} | {_String}] :=
	messageText[term]

textDisplay[syntax_] := Replace[
	displayed[syntax, OutputForm, shownForm[heldFromSyntax[displaySyntax[syntax]]]],
	text_String :> With[{plain = plainText[text]}, plain /; True],
	{0, Infinity}
]
shownForm[HoldComplete[shown_]] := HoldForm[shown]

(* a name that is a string shows without its quotes in an input cell too, where a document shows a term as written in
   this display *)
TypeTheoryTerm /: MakeBoxes[term : TypeTheoryTerm[expression_, environment___], form : StandardForm | TraditionalForm] /; MatchQ[{environment}, {} | {_?environmentQ} | {_String}] := With[
	{boxes = withDisplayEnvironment[termEnvironment[term], typeTheoryBoxes[toSyntax[expression], form]]},
	InterpretationBox[StyleBox[boxes, ShowStringCharacters -> False], term] /; notebookBoxesQ[]
]
(* with no front end to draw them, as in a terminal, which prints a failure's message from the boxes of its terms, the
   boxes are those a terminal prints as text: rows of their pieces, without styles, tooltips or tags, and an object's
   summary panel, as an environment's, an ellipsis after its head: TypeTheoryEnvironment[…] *)
TypeTheoryTerm /: MakeBoxes[term : TypeTheoryTerm[expression_, environment___], form : StandardForm | TraditionalForm] /; MatchQ[{environment}, {} | {_?environmentQ} | {_String}] := With[
	{boxes = textBoxes[withDisplayEnvironment[termEnvironment[term], typeTheoryBoxes[toSyntax[expression], form]]]},
	InterpretationBox[boxes, term]
]

textBoxes[boxes_] := Replace[
	boxes //. {
		DynamicModuleBox[_, TemplateBox[_, "SummaryPanel", ___], ___] :> "\[Ellipsis]",
		TemplateBox[{separator_, _, items___}, "RowWithSeparators", ___] :> RowBox[Riffle[{items}, separator]],
		TemplateBox[{items___}, "RowDefault", ___] :> RowBox[{items}],
		SubscriptBox[quantifier : "\[ForAll]" | "\[Exists]", binder_, ___] :> RowBox[{quantifier, binder, " "}],
		(TooltipBox | StyleBox | TagBox | InterpretationBox)[shown_, ___] :> shown
	},
	text_String :> plainText[text],
	{0, Infinity}
]

(* the characters of the Wolfram Language that are code points of Unicode's private use area, which only a front end
   draws, as their Unicode or ASCII counterparts in text: a terminal shows nothing for them. One without a counterpart
   here is written by its name, \[Name] *)
$plainCharacters = <|
	"Equal" -> "==", "Application" -> "\[Bullet]", "Cross" -> "\[Times]", "LeftAssociation" -> "<|", "RightAssociation" -> "|>",
	"DoubleStruckCapitalN" -> "\:2115", "DoubleStruckCapitalZ" -> "\:2124", "DoubleStruckCapitalQ" -> "\:211a", "DoubleStruckCapitalR" -> "\:211d",
	"DoubleStruckCapitalC" -> "\:2102", "DoubleStruckCapitalB" -> "\|01d539", "DoubleStruckCapitalS" -> "\|01d54a"
|>
plainText[text_String] := If[StringFreeQ[text, privateUseCharacter], text, StringJoin[Map[plainCharacter, Characters[text]]]]
privateUseCharacter = _?(Function[character, 57344 <= First[ToCharacterCode[character]] <= 63743])
plainCharacter[character_String] := If[StringMatchQ[character, privateUseCharacter],
	Lookup[$plainCharacters, CharacterName[character], "\\[" <> CharacterName[character] <> "]"],
	character
]

(* the natural numbers a display shows as 0 and n + 1: those of the environment shown, and outside one, as
   in a declaration, the default environment's *)
$displayedNaturalNumbers = Automatic

SetAttributes[withDisplayEnvironment, HoldRest]
withDisplayEnvironment[environment_, expression_] := Block[
	{$displayedNaturalNumbers = settingsOrNone[environment], $displayedOverloads = overloadsOrNone[environment], $displayEnvironment = environment},
	expression
]

(* the environment whose constants a display looks up: the term's, and outside one the default environment *)
$displayEnvironment = Automatic

displayEnvironment[] := Replace[$displayEnvironment, Automatic :> defaultEnvironment[]]

(* the constants declared with "Overloads" -> operation, which show as the operation does: <|HoldComplete[constant] -> operation|> *)
$displayedOverloads = <||>

(* whether a constant is declared with "Coercion" -> True, and shows as ↑x as the library's coercions do: read from its
   record the first time it is shown, and kept for its environment, which never changes. Asking for every coercion of an
   environment read every record, which a large lazy environment, as one read from a TTE file of a million constants,
   reads only on demand: a term of it took minutes to show. Outside an environment's display, none shows so. *)
displayedCoercionQ[name_HoldComplete] := With[{environment = $displayEnvironment},
	environment =!= Automatic && Lookup[$coercionDisplays, Key[{environment, name}],
		$coercionDisplays[{environment, name}] = TrueQ[Quiet[declaredCoercionQ[environment, name]]]
	]
]
displayedCoercionQ[_] := False

$coercionDisplays = <||>

declaredCoercionQ[environment_?environmentQ, name_HoldComplete] := constantDeclaredQ[environment, name] && TrueQ[constantRecord[environment, name]["Coercion"]]
declaredCoercionQ[_, _] := False

overloadsOrNone[environment_] := Replace[
	Quiet @ Association @ Catenate @ Map[
		Function[operation, Function[constant, constant -> First[operation]] /@ overloadingConstants[environment, operation]],
		HoldComplete /@ Unevaluated[{Plus, Times, Subtract, Power, Minus, LessEqual, Less, GreaterEqual, Greater}]
	],
	Except[_Association] -> <||>
]

displayedNaturalNumbers[] := Replace[$displayedNaturalNumbers, Automatic :> settingsOrNone[defaultEnvironment[]]]

settingsOrNone[environment_] := Replace[Quiet[naturalNumberSettings[environment]], Except[_Association] -> <||>]

naturalNumberConstantQ[syntaxSymbol[name_HoldComplete], key_String] := Lookup[displayedNaturalNumbers[], key, None] === name
naturalNumberConstantQ[syntaxString[name_String], key_String] := Lookup[displayedNaturalNumbers[], key, None] === HoldComplete[name]
naturalNumberConstantQ[_, _] := False

(* The rewrites of boxes below compute what they put in before they put it in, With[{shown = ...}, RowBox[shown] /; True]:
   a notation of the user's may give an InterpretationBox or a TemplateBox, which hold their parts, and a rewrite
   written RowBox[Replace[...]] would stay there as it is written, a RowBox of no boxes. *)
(* And, Or and Not show as ∧, ∨ and ¬, with the parentheses MakeBoxes chose for &&, || and !; deeper boxes
   are replaced first. The operations on Booleans are shown as Nand, Nor and PlusMinus, which have the
   precedences of && and || and bind tighter than !, and then take the symbols &&, || and !. *)
logicalOperatorBoxes[boxes_] := Replace[
	Replace[
		boxes,
		{
			RowBox[{"!", operand_}] :> RowBox[{"\[Not]", operand}],
			RowBox[operands : {_, "&&", __}] :> With[{shown = Replace[operands, "&&" -> "\[And]", {1}]}, RowBox[shown] /; True],
			RowBox[operands : {_, "||", __}] :> With[{shown = Replace[operands, "||" -> "\[Or]", {1}]}, RowBox[shown] /; True]
		},
		{0, Infinity}
	],
	{
		RowBox[{"\[PlusMinus]", operand_}] :> RowBox[{"!", operand}],
		RowBox[operands : {_, "\[Nand]", __}] :> With[{shown = Replace[operands, "\[Nand]" -> "&&", {1}]}, RowBox[shown] /; True],
		RowBox[operands : {_, "\[Nor]", __}] :> With[{shown = Replace[operands, "\[Nor]" -> "||", {1}]}, RowBox[shown] /; True]
	},
	{0, Infinity}
]

(* A product of types and a dependent sum show as Cross and NotExists, which bind as × and a quantifier do,
   and then take the symbols × and Σ. CircleTimes is left to the types named by it, which show as ⊗. *)
typeOperatorBoxes[boxes_] := Replace[
	boxes,
	{
		RowBox[operands : {_, "\[Cross]", __}] :> With[{shown = Replace[operands, "\[Cross]" -> "\[Times]", {1}]}, RowBox[shown] /; True],
		SubscriptBox["\[NotExists]", binder_] :> SubscriptBox["\[CapitalSigma]", binder]
	},
	{0, Infinity}
]

(* A quantifier reaches as far right as it can, but for MakeBoxes ∀ binds tighter than
   ∧, ∨ and ⧦, so (∀x, p) ∧ q would show as ∀_x p ∧ q. An operand of those that ends with a quantifier,
   other than the last, is parenthesized, as MakeBoxes already does before ⇒ and ==; a notation given
   with MakeBoxes is parenthesized too. *)
quantifiedOperandBoxes[boxes_] := Replace[
	boxes,
	RowBox[operands : {_, _String, __}] /; OddQ[Length[operands]] && SubsetQ[$looseOperators, operands[[2 ;; ;; 2]]] :> With[
		{shown = MapIndexed[
			Function[{operand, position}, If[OddQ[First[position]] && First[position] < Length[operands] && quantifierEndedQ[operand], RowBox[{"(", operand, ")"}], operand]],
			operands
		]},
		RowBox[shown] /; True
	],
	{0, Infinity}
]

$looseOperators = {"\[And]", "\[Or]", "\[Xor]", "\[Equivalent]", "\[Implies]"}

quantifierEndedQ[RowBox[{SubscriptBox["\[ForAll]" | "\[Exists]", _], _}]] := True
quantifierEndedQ[RowBox[{"\[Not]", operand_}]] := quantifierEndedQ[operand]
quantifierEndedQ[StyleBox[operand_, _String, ___]] := quantifierEndedQ[operand]
quantifierEndedQ[RowBox[{__, operator_String, last_}]] /; MemberQ[$looseOperators, operator] := quantifierEndedQ[last]
quantifierEndedQ[_] := False

(* the symbols the binders of a term name: of ForAll, Function, Exists and the hypotheses of a goal *)
$boundSymbols = <||>

(* the names of the hypotheses of the goal on display, local to its target as a bound variable is, and their types *)
$goalSymbols = <||>
$goalTypes = <||>

(* the type each binder gives the symbol it names, where the term binds it at one type only *)
$boundTypes = <||>

boundTypes[syntax_] := Association[Cases[
	Normal[GroupBy[
		Catenate @ Cases[
			syntax,
			syntaxApplication[syntaxSymbol[HoldComplete[ForAll | Function | Exists | RightTee]], {binders_, __}] :> Catenate[binderTyping /@ listElements[binders]],
			{0, Infinity}
		],
		First -> Last,
		DeleteDuplicates
	]],
	(name_ -> {type_}) :> name -> type
]]

binderTyping[syntaxApplication[syntaxSymbol[HoldComplete[Typed | TypedImplicit]], {syntaxSymbol[name : HoldComplete[_Symbol]], type_, ___}]] := {name -> type}
binderTyping[syntaxApplication[syntaxSymbol[HoldComplete[Annotation]], {binder_, _}]] := binderTyping[binder]
binderTyping[_] := {}

boundSymbols[syntax_] := AssociationMap[True&, DeleteDuplicates @ Catenate @ Cases[
	syntax,
	syntaxApplication[syntaxSymbol[HoldComplete[ForAll | Function | Exists | RightTee]], {binders_, __}] :> Catenate[binderSymbol /@ listElements[binders]],
	{0, Infinity}
]]

binderSymbol[syntaxSymbol[name : HoldComplete[_Symbol]]] := {name}
binderSymbol[syntaxApplication[syntaxSymbol[HoldComplete[Typed | TypedImplicit]], {syntaxSymbol[name : HoldComplete[_Symbol]], ___}]] := {name}
binderSymbol[syntaxApplication[syntaxSymbol[HoldComplete[Annotation]], {binder_, _}]] := binderSymbol[binder]
binderSymbol[_] := {}

SetAttributes[offPathQ, HoldAllComplete]
(* a symbol that would show with its context: one in a context the context path leaves out, or one that another symbol
   of its name shadows, as a variable n1 of a notebook's context is by an n1 of the context that is current *)
offPathQ[symbol_Symbol] := With[{context = Context[Unevaluated[symbol]]},
	(context =!= $Context && ! MemberQ[$ContextPath, context]) || Quiet[Context[Evaluate[SymbolName[Unevaluated[symbol]]]]] =!= context
]

SetAttributes[privateNameQ, HoldAllComplete]
privateNameQ[symbol_Symbol] := With[{context = Context[Unevaluated[symbol]]},
	StringStartsQ[context, "WolframInstitute`TypeTheory`"] && context =!= "WolframInstitute`TypeTheory`"
]


(* ::Subsection:: *)
(*Notation*)


(* the arguments are rewritten first, so each rule sees displayed arguments *)
(* a hole of an unfinished proof's term carries its goal, the hypotheses and what is left to prove: the type of the
   hole, which it shows on mouseover; the goal is read as it is written, before any of it is displayed *)
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[Placeholder]], {name : syntaxString[text_String], goal_}]] /; StringStartsQ[text, "?"] :=
	typeTooltip[styled[name, "Unsolved"], goal]
(* A constant whose head has a notation of the user's, applied to a function, gives the user's rule the function as a
   function of typed binders, Function[{Typed[x, type]}, body], its body and the binders' types shown as the display shows
   them: a rule such as LeanLink's for "Exists" draws the binder itself, where the function laid out as x ↦ body first
   would not match it. *)
displaySyntax[node : syntaxApplication[head : (_syntaxSymbol | _syntaxString), arguments_List]] /; userNotationQ[head] && MemberQ[arguments, functionSyntaxPattern] :=
	registered[node, displayApplication[head, notationArgument /@ arguments]]
displaySyntax[node : syntaxApplication[head_, arguments_List]] := registered[node, displayApplication[head, displaySyntax /@ arguments]]

functionSyntaxPattern = syntaxApplication[syntaxSymbol[HoldComplete[Function]], {_, _}]

notationArgument[syntaxApplication[function : syntaxSymbol[HoldComplete[Function]], {binders_, body_}]] :=
	syntaxApplication[function, {notationBinders[binders], displaySyntax[body]}]
notationArgument[argument_] := displaySyntax[argument]

notationBinders[syntaxApplication[list : syntaxSymbol[HoldComplete[List]], binders_List]] := syntaxApplication[list, notationBinder /@ binders]
notationBinders[binder_] := notationBinder[binder]

notationBinder[syntaxApplication[typed : syntaxSymbol[HoldComplete[Typed | TypedImplicit]], {variable_, type_, rest___}]] :=
	syntaxApplication[typed, {displaySyntax[variable], displaySyntax[type], rest}]
notationBinder[binder_] := binder
(* In TraditionalForm a recursor applied to all its arguments shows as its cases, not as a call of many arguments: the
   recursor beside the term it recurses on, a row for its motive, and a row for each constructor, labelled by the
   constructor applied to the variables the case binds for its fields, with the rest of the case beside it, its induction
   hypotheses and its value. The parameters and the indices, which the motive and the term recursed on determine, are
   not shown, and arguments past the recursor's own are a last row. A recursor of a block of several types, or one
   applied to fewer arguments, shows as in StandardForm. *)
displaySyntax[syntaxApplication[recursor : syntaxApplication[syntaxSymbol[HoldComplete[InductiveRecursor]], {type_}], arguments_List]] /; $displayForm === TraditionalForm :=
	With[{shape = recursorShape[type, arguments]},
		recursorCases[recursor, shape, arguments] /; shape =!= None
	]

(* How the arguments fill the recursor's binders, where the type is an inductive type of the displayed environment on
   its own: the number of arguments before the motive, the constructors, each with the number of its fields, and the
   number of arguments between the cases and the term recursed on. The parameters and the indices are implicit, so a
   term gives them or leaves them out: with as many arguments as the explicit binders, or with the motive, a function,
   first, they are left out; with a function where the motive stands after the parameters, they are given, as a term
   read back from the kernel gives them. Fewer arguments, or a motive that is no function, show as in StandardForm. *)
recursorShape[type_, arguments_List] := With[{name = recursorTypeName[type]},
	If[ name === None,
		None,
		With[{record = constantRecord[$displayEnvironment, name]},
			If[ record["Kind"] === "InductiveType" && Length[record["Block"]] == 1,
				With[
					{
						parameters = record["NumberOfParameters"],
						indices = record["NumberOfIndices"],
						constructors = Map[Function[constructor, {constructor, constantRecord[$displayEnvironment, constructor]["NumberOfFields"]}], record["Constructors"]]
					},
					Which[
						Length[arguments] >= Length[constructors] + 2 && functionSyntaxQ[First[arguments]],
							<|"Before" -> 0, "Between" -> 0, "Constructors" -> constructors|>,
						Length[arguments] >= parameters + Length[constructors] + indices + 2 && functionSyntaxQ[First[Drop[arguments, parameters]]],
							<|"Before" -> parameters, "Between" -> indices, "Constructors" -> constructors|>,
						True,
							None
					]
				],
				None
			]
		]
	]
]

functionSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Function]], {_, _}]] := True
functionSyntaxQ[_] := False

recursorTypeName[syntaxSymbol[name_HoldComplete]] := declaredTypeName[name]
recursorTypeName[syntaxString[text_String]] := declaredTypeName[HoldComplete[text]]
recursorTypeName[_] := None

declaredTypeName[name_HoldComplete] := If[ environmentQ[$displayEnvironment],
	With[{resolved = aliasResolvedName[$displayEnvironment, name]}, If[constantDeclaredQ[$displayEnvironment, resolved], resolved, None]],
	None
]

recursorCases[recursor_, shape_Association, arguments_List] := With[
	{own = shape["Before"] + Length[shape["Constructors"]] + shape["Between"] + 2},
	With[
		{
			motive = First[Drop[arguments, shape["Before"]]],
			minors = Take[Drop[arguments, shape["Before"] + 1], Length[shape["Constructors"]]],
			major = Last[Take[arguments, own]],
			extras = Drop[arguments, own]
		},
		syntaxHead[recursorTable, Join[
			{displaySyntax[recursor], displaySyntax[major]},
			{syntaxHead[List, {caseLabel["motive"], displaySyntax[motive]}]},
			MapThread[Function[{constructor, minor}, syntaxHead[List, caseRow[constructor, minor]]], {shape["Constructors"], minors}],
			If[extras === {}, {}, {syntaxHead[List, {caseLabel["applied to"], tupleRow[displaySyntax /@ extras]}]}]
		]]
	]
]

(* a word that names a row, in the gray of what is no part of the term *)
caseLabel[word_String] := styled[syntaxString[word], "Level"]

tupleRow[{one_}] := one
tupleRow[several_List] := syntaxHead[Row, {syntaxHead[List, several], syntaxString[", "]}]

(* a case's label and what it gives: the constructor applied to the variables the case binds for its fields, and the
   rest of the case; a case that is no function of that many variables shows whole beside the constructor's name *)
caseRow[{constructor_HoldComplete, fields_Integer}, minor_] := Replace[caseBinders[minor, fields], {
	None :> {displaySyntax[toSyntax @@ constructor], displaySyntax[minor]},
	{{}, rest_} :> {displaySyntax[toSyntax @@ constructor], displaySyntax[rest]},
	{variables_List, rest_} :> {displaySyntax[syntaxApplication[toSyntax @@ constructor, variables]], displaySyntax[rest]}
}]

(* the variables of the first count binders of a function, and the function of the binders left or its body *)
caseBinders[minor_, 0] := {{}, minor}
caseBinders[syntaxApplication[syntaxSymbol[HoldComplete[Function]], {binders_, body_}], count_Integer] := With[
	{all = listElements[binders]},
	Which[
		Length[all] == count,
			{Map[binderVariable, all], body},
		Length[all] > count,
			{Map[binderVariable, Take[all, count]], syntaxApplication[syntaxSymbol[HoldComplete[Function]], {syntaxHead[List, Drop[all, count]], body}]},
		True,
			Replace[caseBinders[body, count - Length[all]], {variables_List, rest_} :> {Join[Map[binderVariable, all], variables], rest}]
	]
]
caseBinders[_, _] := None

binderVariable[syntaxApplication[syntaxSymbol[HoldComplete[Typed | TypedImplicit]], {variable_, __}]] := variable
binderVariable[syntaxApplication[syntaxSymbol[HoldComplete[Annotation]], {binder_, _}]] := binderVariable[binder]
binderVariable[variable_] := variable

(* the boxes: the recursor and the term it recurses on in a first row, on the line of what is around it, and the rows
   of the cases under it, indented, each label beside its value *)
recursorTable /: MakeBoxes[recursorTable[head_, major_, rows___], form_] := GridBox[
	Prepend[
		List @@ Map[Function[row, Prepend[caseRowBoxes[row, form], ""], HoldAllComplete], Hold[rows]],
		{RowBox[{MakeBoxes[head, form], "\[MediumSpace]", MakeBoxes[major, form]}], "\[SpanFromLeft]", "\[SpanFromLeft]"}
	],
	GridBoxAlignment -> {"Columns" -> {{Left}}, "Rows" -> {{Baseline}}},
	GridBoxItemSize -> {"Columns" -> {Automatic, Automatic, Fit}},
	GridBoxSpacings -> {"Columns" -> {Offset[0], Offset[0.8], Offset[1.2], Offset[0]}, "Rows" -> {{Offset[0.25]}}},
	BaselinePosition -> {1, 1}
]

(* one binder alone is in parentheses, as the arrow of a function puts it: (x : A) ↦ *)
overBinders[{binder_}] := delimited["(", binder, ")"]
overBinders[binders_List] := binderRow[binders]

(* binders over the cases of their value: the binders and the arrow on a line, the cases under them *)
overDisplay /: MakeBoxes[overDisplay[binders_, body_], form_] := GridBox[
	{{RowBox[{MakeBoxes[binders, form], "\[MediumSpace]", "\[RightTeeArrow]"}]}, {MakeBoxes[body, form]}},
	GridBoxAlignment -> {"Columns" -> {{Left}}, "Rows" -> {{Baseline}}},
	GridBoxItemSize -> {"Columns" -> {{Fit}}},
	GridBoxSpacings -> {"Columns" -> {{Offset[0]}}, "Rows" -> {{Offset[0.25]}}},
	BaselinePosition -> {1, 1}
]

SetAttributes[caseRowBoxes, HoldAllComplete]
caseRowBoxes[{label_, value_}, form_] := {MakeBoxes[label, form], MakeBoxes[value, form]}

(* with types on mouseover, a - 3 and a - b, written Plus[a, -3] and Plus[a, Times[-1, b]], show as Subtract[a, 3] and
   Subtract[a, b], which look the same, so that 3 and b are parts of their own, with their own types, where the sign
   would take them in *)
displaySyntax[node : syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {first_, syntaxInteger[k_Integer ? Negative]}]] /; TrueQ[$tooltipsShown] :=
	registered[node, syntaxHead[Subtract, {displaySyntax[first], typeTooltip[syntaxInteger[-k], subtrahendTip[k]]}]]
(* the number subtracted has the type of the negative number written, -3 of an expression, or of the number elaboration
   subtracts, 3 of a subtraction of numbers *)
subtrahendTip[k_Integer] := Replace[tracedType[syntaxInteger[k]], None :> tracedType[syntaxInteger[-k]]]
displaySyntax[node : syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {first_, syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[-1], second_}]}]] /;
	TrueQ[$tooltipsShown] := registered[node, syntaxHead[Subtract, {displaySyntax[first], displaySyntax[second]}]]
(* products, sums, pairs and lists nested to the right show as one row *)
displaySyntax[syntax : syntaxApplication[syntaxSymbol[HoldComplete[CartesianProductType]], {_, _}]] :=
	syntaxHead[Cross, displaySyntax /@ rightNested[CartesianProductType, syntax]]
displaySyntax[syntax : syntaxApplication[syntaxSymbol[HoldComplete[DisjointUnionType]], {_, _}]] :=
	syntaxHead[Alternatives, displaySyntax /@ rightNested[DisjointUnionType, syntax]]
displaySyntax[syntax : syntaxApplication[syntaxString["pair"], {_, _}]] := tupleDisplay["(", displaySyntax /@ rightNested["pair", syntax], ")"]
displaySyntax[syntax : syntaxApplication[syntaxString["dependentPair"], {_, _}]] :=
	tupleDisplay["\[LeftAngleBracket]", displaySyntax /@ rightNested["dependentPair", syntax], "\[RightAngleBracket]"]
(* the constructor of lists applied as it reads back, "Prepend"[x, l], as written in operator form, Prepend[x][l], and
   in the Wolfram Language's two-argument form, Prepend[l, x] *)
$prependSyntaxPatterns = {
	syntaxApplication[syntaxString["Prepend"], {_, _}],
	syntaxApplication[syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {_}], {_}],
	syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {_, _}]
}

(* one rule for each, put in with With, as the left side of := is not evaluated, and none of alternatives, which would
   rank below the rule for any application *)
Scan[
	Function[pattern, With[{each = pattern}, displaySyntax[syntax : each] /; listLiteralQ[syntax] := tupleDisplay["{", displaySyntax /@ prependedElements[syntax], "}"]]],
	$prependSyntaxPatterns
]
(* the constructor of lists, where its list is no literal, shows as its operator form applied, Prepend \[Application] x
   \[Application] l, each Application of two, as only that shows infix; it reads back as Prepend[x][l] *)
displaySyntax[syntax : syntaxApplication[syntaxString["Prepend"], arguments_List]] /; ! listLiteralQ[syntax] :=
	Fold[Function[{applied, argument}, syntaxHead[Application, {applied, argument}]], syntaxSymbol[HoldComplete[Prepend]], displaySyntax /@ arguments]
displaySyntax[syntaxString["Prepend"]] := syntaxSymbol[HoldComplete[Prepend]]
displaySyntax[syntax : syntaxApplication[syntaxString["sequencePrepend"], {_, _}]] /; sequenceLiteralQ[syntax] :=
	tupleDisplay["[", displaySyntax /@ Most[rightNested["sequencePrepend", syntax]], "]"]
displaySyntax[syntaxString["emptySequence"]] := syntaxString["[]"]
(* a sequence of any number of elements shows in brackets, as every sequence does, [a, b, ...], however it is written,
   Unevaluated[a, b, ...]: a sequence among its elements spliced in, one that is no literal by itself, and the sequence
   of the elements of a list as Sequence @@ l; its type shows as A... *)
displaySyntax[syntaxString["emptySequenceOf"]] := sequenceDisplay[{}]
displaySyntax[syntax : syntaxApplication[syntaxString["sequenceOfPrepend"], {_, _}]] := sequenceDisplay[sequencePieces[syntax]]
displaySyntax[syntax : syntaxApplication[syntaxString["sequenceOfJoin"], {_, _}]] := sequenceDisplay[sequencePieces[syntax]]
displaySyntax[syntax : syntaxApplication[syntaxString["sequenceOfList"], {_}]] := sequenceDisplay[{syntax}]
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], elements_List]] := sequenceDisplay[elements]
displaySyntax[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Apply]], {syntaxSymbol[HoldComplete[Unevaluated]], _}]] := sequenceDisplay[{syntax}]

sequenceDisplay[pieces_List] := tupleDisplay["[", pieceDisplay /@ Catenate[splicedPieces /@ pieces], "]"]
(* the list of the elements of a sequence, {s}, as the Wolfram Language splices a sequence into a list *)
displaySyntax[syntaxApplication[syntaxString["listOfSequence"], {sequence_}]] := syntaxHead[List, pieceDisplay /@ splicedPieces[sequence]]

splicedPieces[syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], elements_List]] := Catenate[splicedPieces /@ elements]
splicedPieces[syntax : syntaxString["emptySequenceOf"]] := sequencePieces[syntax]
splicedPieces[syntax : syntaxApplication[syntaxString["sequenceOfPrepend"], {_, _}]] := Catenate[splicedPieces /@ sequencePieces[syntax]]
splicedPieces[syntax : syntaxApplication[syntaxString["sequenceOfJoin"], {_, _}]] := Catenate[splicedPieces /@ sequencePieces[syntax]]
splicedPieces[piece_] := {piece}

pieceDisplay[syntaxApplication[syntaxString["sequenceOfList"], {list_}]] := syntaxHead[Apply, {syntaxSymbol[HoldComplete[Sequence]], displaySyntax[list]}]
pieceDisplay[syntaxApplication[syntaxSymbol[HoldComplete[Apply]], {syntaxSymbol[HoldComplete[Unevaluated]], list_}]] := syntaxHead[Apply, {syntaxSymbol[HoldComplete[Sequence]], displaySyntax[list]}]
pieceDisplay[piece_] := displaySyntax[piece]
(* A... in one piece, so that an arrow, which binds tighter than ..., does not put it in parentheses, A → (B...) → C *)
displaySyntax[syntaxApplication[syntaxString["sequenceOf"], {element_}]] := displaySyntax[syntaxHead[RepeatedNull, {element}]]
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[RepeatedNull]], {element_}]] := delimited["", displaySyntax[element], "..."]
(* an expression of the Wolfram Language shows as the Wolfram Language shows it: its atoms as symbols, numbers and
   strings in quotes, its arguments in order, a sequence of them that is no literal spliced in; where a part is none of
   these, it shows as Construct[h, a, ...], the head and the arguments it is built from. The display holds the term, so
   what it shows copies as the term. *)
displaySyntax[syntax : syntaxApplication[syntaxString["Construct"], {_, _}]] /; quotableQ[syntax] := quotedDisplay[unquoted[syntax]]
displaySyntax[syntaxApplication[syntaxString["Construct"], {head_, sequence_}]] := syntaxHead[Construct, Prepend[pieceDisplay /@ constructedPieces[sequence], displaySyntax[head]]]
displaySyntax[syntaxString["Construct"]] := syntaxSymbol[HoldComplete[Construct]]
(* the constructor of failures shows as the Wolfram Language writes a failure, Failure[tag, details] *)
displaySyntax[syntaxApplication[syntaxString["failure"], arguments_List]] := syntaxApplication[syntaxSymbol[HoldComplete[Failure]], displaySyntax /@ arguments]
(* a value that is not there shows as Missing[reason, details...], and an association as <|k -> v, ...|>: of a list of
   pairs written out, and as it is put together, key after key *)
displaySyntax[syntaxApplication[syntaxString["missing"], {reason_, details_}]] := syntaxHead[Missing, Prepend[pieceDisplay /@ sequencePieces[details], displaySyntax[reason]]]
displaySyntax[syntax : syntaxApplication[syntaxString["association" | "associationInsert"], _]] /; associationRules[syntax] =!= None :=
	associationDisplay[associationRules[syntax]]
associationPairsQ[pairs_] := listLiteralQ[pairs] && AllTrue[prependedElements[pairs], MatchQ[syntaxApplication[syntaxString["pair"], {_, _}]]]
(* the rules k -> v an association shows, of its pairs written out, then of each key put in; None where it has no such
   form, as an association held in a variable *)
associationRules[syntaxApplication[syntaxString["association"], {pairs_}]] /; associationPairsQ[pairs] :=
	Function[pair, syntaxHead[Rule, displaySyntax /@ Last[pair]]] /@ prependedElements[pairs]
associationRules[syntaxApplication[syntaxString["associationInsert"], {association_, key_, value_}]] :=
	Replace[associationRules[association], rules_List :> Append[rules, syntaxHead[Rule, {displaySyntax[key], displaySyntax[value]}]]]
associationRules[syntaxApplication[syntaxSymbol[HoldComplete[Association]], rules_List]] /; AllTrue[rules, ruleSyntaxQ] := displaySyntax /@ rules
associationRules[_] := None
displaySyntax[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Association]], _List]] /; associationRules[syntax] =!= None :=
	associationDisplay[associationRules[syntax]]
associationDisplay[{}] := syntaxString["\[LeftAssociation]\[RightAssociation]"]
associationDisplay[rules_List] := tupleDisplay["\[LeftAssociation]", rules, "\[RightAssociation]"]
ruleSyntaxQ[syntax_] := MatchQ[syntax, syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {_, _}]]
(* a natural number or a string where an expression is expected shows as itself, as it is an expression in the Wolfram
   Language *)
displaySyntax[syntaxApplication[syntaxString["NaturalExpressionCoercion"], {value_}]] := quotedDisplay[value]
displaySyntax[syntaxApplication[syntaxString["StringExpressionCoercion"], {value_}]] := quotedDisplay[value]
displaySyntax[syntax : syntaxApplication[syntaxString["atom"], {_}]] /; quotableQ[syntax] := quotedDisplay[unquoted[syntax]]
(* a quotation, Unevaluated[e], shows as the expression it quotes, as the Wolfram Language passes e on; a string in it is a
   string, no name of a constant *)
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[Unevaluated]], {quoted_}]] := quotedDisplay[quoted /. syntaxString[text_String] :> syntaxOther[HoldComplete[text]]]
(* a string in an expression shows in quotes, apart from the names of constants *)
displaySyntax[syntaxOther[HoldComplete[text_String]]] := syntaxString[ToString[text, InputForm]]

(* the syntax of the expression of the Wolfram Language an expression's syntax stands for, or None; the text of a string *)
expressionOfSyntax[syntax_] := If[quotableQ[syntax], unquoted[syntax], None]
stringOfSyntax[syntax_] := Replace[stringText[syntax], Except[_String] -> None]

quotableQ[syntaxApplication[syntaxString["atom"], {atom_}]] := atomSyntax[atom] =!= None
quotableQ[syntaxApplication[syntaxString["Construct"], {head_, sequence_}]] := quotableQ[head] && AllTrue[sequencePieces[sequence], quotablePieceQ]
quotableQ[syntaxApplication[syntaxString["NaturalExpressionCoercion"], {_syntaxInteger}]] := True
quotableQ[syntaxSymbol[_]] := True
quotableQ[_] := False

(* an argument, or a sequence of them: a variable, or the sequence of the elements of a list variable, Sequence @@ l *)
quotablePieceQ[syntaxApplication[syntaxString["sequenceOfList"], {syntaxSymbol[_]}]] := True
quotablePieceQ[piece_] := quotableQ[piece]

(* the elements of a sequence, in order, and each sequence joined in that is no literal: a variable, or the sequence of
   the elements of a list; the arguments of Construct, the empty sequence where there are none *)
sequencePieces[syntaxString["emptySequenceOf"]] := {}
sequencePieces[syntaxApplication[syntaxString["sequenceOfPrepend"], {element_, rest_}]] := Prepend[sequencePieces[rest], element]
sequencePieces[syntaxApplication[syntaxString["sequenceOfJoin"], {first_, rest_}]] := Join[sequencePieces[first], sequencePieces[rest]]
sequencePieces[other_] := {other}

constructedPieces[sequence_] := Replace[sequencePieces[sequence], {} -> {syntaxString["emptySequenceOf"]}]

(* the atom an atom's syntax names, or None: a symbol by its full name, a natural number, a negative integer, a string,
   or another atom by its InputForm *)
atomSyntax[syntaxApplication[syntaxString["naturalAtom"], {n : syntaxInteger[_]}]] := n
atomSyntax[syntaxApplication[syntaxString["negativeAtom"], {syntaxInteger[n_Integer]}]] := syntaxInteger[-n - 1]
atomSyntax[syntaxApplication[syntaxString["symbolAtom"], {name_}]] := Replace[stringText[name], {
	text_String :> Replace[Quiet[ToExpression[text, InputForm, HoldComplete]], {HoldComplete[symbol_Symbol] :> syntaxSymbol[HoldComplete[symbol]], _ -> None}],
	None -> None
}]
atomSyntax[syntaxApplication[syntaxString["stringAtom"], {text_}]] := Replace[stringText[text], {string_String :> syntaxOther[HoldComplete[string]], None -> None}]
atomSyntax[syntaxApplication[syntaxString["otherAtom"], {_, form_}]] := Replace[stringText[form], {
	text_String :> Replace[Quiet[ToExpression[text, InputForm, HoldComplete]], {HoldComplete[other_] :> syntaxOther[HoldComplete[other]], _ -> None}],
	None -> None
}]
atomSyntax[syntaxApplication[syntaxString["stringAtom"], {literal : syntaxString[_]}]] := atomSyntax[literal]
atomSyntax[syntaxString[name_String]] := Replace[Quiet[ToExpression[name, InputForm, HoldComplete]], {
	HoldComplete[symbol_Symbol] /; StringContainsQ[name, "`"] :> syntaxSymbol[HoldComplete[symbol]],
	HoldComplete[n_Integer] :> syntaxInteger[n],
	HoldComplete[text_String] :> syntaxString[text],
	HoldComplete[other_ /; AtomQ[Unevaluated[other]]] :> syntaxOther[HoldComplete[other]],
	_ -> None
}]
atomSyntax[_] := None

(* the text of a string, the list of its character codes, or None *)
stringText[syntaxApplication[syntaxString["string"], {codes_}]] := Replace[codes, {
	_?listLiteralQ :> Replace[prependedElements[codes], {elements : {syntaxInteger[_] ...} :> FromCharacterCode[elements[[All, 1]], "Unicode"], _ -> None}],
	syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], {}], _}] :> "",
	_ -> None
}]
stringText[_] := None

(* a string shows as its text, quoted *)
displaySyntax[syntax : syntaxApplication[syntaxString["string"], {_}]] /; StringQ[stringText[syntax]] := syntaxString[ToString[stringText[syntax], InputForm]]

unquoted[syntaxApplication[syntaxString["atom"], {atom_}]] := atomSyntax[atom]
unquoted[syntaxApplication[syntaxString["Construct"], {head_, sequence_}]] := syntaxApplication[unquoted[head], unquotedPiece /@ sequencePieces[sequence]]
unquoted[syntaxApplication[syntaxString["NaturalExpressionCoercion"], {n_syntaxInteger}]] := n
unquoted[variable_] := variable

unquotedPiece[syntaxApplication[syntaxString["sequenceOfList"], {list_}]] := syntaxHead[Apply, {syntaxSymbol[HoldComplete[Sequence]], list}]
unquotedPiece[piece_] := unquoted[piece]

(* a sequence and its type alike in brackets, [a, b] and [A, B], as a sequence shows *)
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[Sequence]], elements_List]] := tupleDisplay["[", displaySyntax /@ elements, "]"]
displaySyntax[syntaxSymbol[HoldComplete[NonNegativeIntegers]]] := syntaxString["\[DoubleStruckCapitalN]"]
displaySyntax[syntaxSymbol[HoldComplete[Naturals]]] /; ! TrueQ[$naturalsBound] := syntaxString["\[DoubleStruckCapitalN]"]
displaySyntax[syntaxSymbol[HoldComplete[Integers]]] := syntaxString["\[DoubleStruckCapitalZ]"]
displaySyntax[syntaxSymbol[HoldComplete[Rationals]]] := syntaxString["\[DoubleStruckCapitalQ]"]
displaySyntax[syntaxSymbol[HoldComplete[Booleans]]] := syntaxString["\[DoubleStruckCapitalB]"]
displaySyntax[syntaxSymbol[HoldComplete[Circle]]] := syntaxString["\[DoubleStruckCapitalS]\:00b9"]
displaySyntax[syntaxSymbol[HoldComplete[IntervalZero]]] := syntaxInteger[0]
displaySyntax[syntaxSymbol[HoldComplete[IntervalOne]]] := syntaxInteger[1]
displaySyntax[name : syntaxSymbol[_] | syntaxString[_]] /; naturalNumberConstantQ[name, "Zero"] := syntaxInteger[0]
(* a variable the term binds shows in the color of a local variable, by its name, also when it was
   read in a context the context path leaves out, or in the paclet's own, where the symbol would show its context *)
displaySyntax[syntaxSymbol[name : HoldComplete[symbol_Symbol]]] /; KeyExistsQ[$boundSymbols, name] := typeTooltip[
	styled[If[offPathQ[symbol] || privateNameQ[symbol], syntaxString[SymbolName[Unevaluated[symbol]]], syntaxSymbol[name]], "BoundVariable"],
	Lookup[$boundTypes, name, None]
]
displaySyntax[syntaxSymbol[HoldComplete[symbol_Symbol]]] /; privateNameQ[symbol] := syntaxString[SymbolName[Unevaluated[symbol]]]
displaySyntax[name : syntaxSymbol[held : HoldComplete[_Symbol]]] /; symbolConstantQ[name] := With[
	{environment = displayEnvironment[]},
	With[{key = libraryKey[environment, held]},
		With[{preferred = preferredLibraryName[environment, key]},
			typeTooltip[If[ KeyExistsQ[$boundSymbols, preferred],
				bold[name],
				Replace[preferred, {HoldComplete[text_String] :> syntaxString[text], _ :> bold[syntaxSymbol[preferred]]}]
			], constantTypeSyntax[key]]
		]
	]
]
(* a constant named by a string shows as the string does, with its type on mouseover *)
displaySyntax[name : syntaxString[text_String]] /; TrueQ[$tooltipsShown] && displayedConstantQ[HoldComplete[text]] := typeTooltip[name, constantTypeSyntax[libraryKey[displayEnvironment[], HoldComplete[text]]]]
displaySyntax[syntax_] := syntax

displayApplication[syntaxSymbol[HoldComplete[Typed]], {term_, type_}] := syntaxHead[Colon, {term, type}]
displayApplication[syntaxSymbol[HoldComplete[TypedImplicit]], {term_, type_}] := delimited["{", syntaxHead[Colon, {term, type}], "}"]
displayApplication[syntaxSymbol[HoldComplete[head : Typed | TypedImplicit]], {term_, type_, quantity_}] :=
	displayApplication[syntaxSymbol[HoldComplete[head]], {syntaxHead[Row, {syntaxHead[List, {quantity, term}], syntaxString[" "]}], type}]
displayApplication[syntaxSymbol[HoldComplete[Annotation]], {binder_, syntaxString[kind : "Implicit" | "StrictImplicit" | "InstanceImplicit"]}] :=
	Replace[kind, {
		"Implicit" :> delimited["{", binder, "}"],
		"StrictImplicit" :> delimited["\:2983", binder, "\:2984"],
		"InstanceImplicit" :> delimited["[", binder, "]"]
	}]
displayApplication[syntaxSymbol[HoldComplete[head : ForAll | Exists]], {binders_, body_}] := Fold[
	Function[{accumulated, binder}, syntaxHead[head, {binder, accumulated}]],
	body,
	Reverse[listElements[binders]]
]
displayApplication[syntaxSymbol[HoldComplete[Function]], {binders_, body : syntaxApplication[syntaxSymbol[HoldComplete[recursorTable]], _]}] :=
	syntaxHead[overDisplay, {overBinders[listElements[binders]], body}]
displayApplication[syntaxSymbol[HoldComplete[Function]], {binders_, body_}] := syntaxHead[RightTeeArrow, {binderRow[listElements[binders]], body}]
displayApplication[syntaxSymbol[HoldComplete[Implies]], {domain_, codomain_}] := arrowChain[DoubleRightArrow, {domain}, codomain]
(* TypeSpecifier[{A, B} -> C] reads A → B → C; its rule is read before the arguments are shown, as the arrow of a rule
   shows on its own *)
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[TypeSpecifier]], {syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {domains_, codomain_}]}]] :=
	arrowChain[RightArrow, displaySyntax /@ listElements[domains], displaySyntax[codomain]]
(* A -> B, as a function type reads back *)
displayApplication[syntaxSymbol[HoldComplete[Rule]], {domain_, codomain_}] := arrowChain[RightArrow, {domain}, codomain]
displayApplication[syntaxSymbol[HoldComplete[RightTee]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], {}], goal_}] :=
	syntaxHead[Row, {syntaxHead[List, {syntaxString["\[RightTee] "], goal}]}]
displayApplication[syntaxSymbol[HoldComplete[RightTee]], {hypotheses_, goal_}] :=
	syntaxHead[RightTee, {syntaxHead[Row, {syntaxHead[List, listElements[hypotheses]], syntaxString[", "]}], goal}]
displayApplication[syntaxSymbol[HoldComplete[TypeUniverse]], {level_}] := universeDisplay[level]
(* a metavariable left unsolved shows as its name, in the color of what is still to do *)
displayApplication[syntaxSymbol[HoldComplete[Placeholder]], {syntaxString[name_String]}] /; StringStartsQ[name, "?"] := styled[syntaxString[name], "Unsolved"]
displayApplication[syntaxSymbol[HoldComplete[InductiveRecursor]], {type_}] := syntaxHead[Subscript, {type, syntaxString["rec"]}]
displayApplication[syntaxSymbol[HoldComplete[InductiveRecursor]], {type_, syntaxInteger[index_Integer]}] := syntaxHead[Subscript, {type, syntaxString["rec_" <> ToString[index]]}]
(* the operations of the interval show as cubical type theory writes them, and a path over a constant line as a ≡ b *)
displayApplication[syntaxSymbol[HoldComplete[IntervalMeet]], arguments : {_, _}] := syntaxHead[And, arguments]
displayApplication[syntaxSymbol[HoldComplete[IntervalJoin]], arguments : {_, _}] := syntaxHead[Or, arguments]
displayApplication[syntaxSymbol[HoldComplete[IntervalReverse]], {argument_}] := prefixed["~", argument]
displayApplication[
	syntaxSymbol[HoldComplete[Path]],
	{syntaxApplication[syntaxSymbol[HoldComplete[RightTeeArrow]], {syntaxApplication[syntaxSymbol[HoldComplete[Colon]], {name_, _}], body_}], left_, right_}
] /; FreeQ[body, name] := syntaxHead[Congruent, {left, right}]
(* the predecessor shows as n - 1, which it is by computation *)
displayApplication[syntaxSymbol[HoldComplete[NaturalNumberPredecessor]], {argument_}] := syntaxHead[Subtract, {argument, syntaxInteger[1]}]
(* (a && b) && c shows as a && b && c, the way it is read *)
displayApplication[syntaxString["not"], {argument_}] := syntaxHead[PlusMinus, {argument}]
displayApplication[syntaxString["and"], {syntaxApplication[syntaxSymbol[HoldComplete[Nand]], rest_List], last_}] := syntaxHead[Nand, Append[rest, last]]
displayApplication[syntaxString["and"], arguments_List] := syntaxHead[Nand, arguments]
displayApplication[syntaxString["or"], {syntaxApplication[syntaxSymbol[HoldComplete[Nor]], rest_List], last_}] := syntaxHead[Nor, Append[rest, last]]
displayApplication[syntaxString["or"], arguments_List] := syntaxHead[Nor, arguments]
(* the integers' operations show as those of the natural numbers, which the types tell apart *)
displayApplication[syntaxString["integerAddition"], arguments_List] := displayApplication[syntaxSymbol[HoldComplete[Plus]], arguments]
displayApplication[syntaxString["integerMultiplication"], arguments_List] := displayApplication[
	syntaxSymbol[HoldComplete[Times]],
	(* a negative factor is parenthesized, 2 (-1), so it does not read as 2 - 1 *)
	Replace[arguments, negative : syntaxApplication[syntaxSymbol[HoldComplete[Row]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], {syntaxString["-" | "-("], ___}]}] :> delimited["(", negative, ")"], {1}]
]
displayApplication[syntaxString["integerSubtraction"], arguments_List] := syntaxHead[Subtract, arguments]
displayApplication[syntaxString["integerPower"], arguments_List] := displayApplication[syntaxSymbol[HoldComplete[Power]], arguments]
displayApplication[syntaxString["integerQuotient"], arguments_List] := syntaxHead[Quotient, arguments]
displayApplication[syntaxString["integerMod"], arguments_List] := syntaxHead[Mod, arguments]
displayApplication[syntaxString["integerNegation"], {argument_}] := prefixed["-", argument]
displayApplication[syntaxString["integerLessEqual"], arguments_List] := syntaxHead[LessEqual, arguments]
displayApplication[syntaxString["integerLess"], arguments_List] := syntaxHead[Less, arguments]
displayApplication[syntaxString["integerGreaterEqual"], arguments_List] := syntaxHead[GreaterEqual, arguments]
displayApplication[syntaxString["integerGreater"], arguments_List] := syntaxHead[Greater, arguments]
(* the second meanings of the functions of number theory, which TypeTheoryEnvironment["NumberTheory"] declares, show
   as the functions they are: the integers' Divisible, GCD, PrimeQ, PowerMod, CoprimeQ, DivisorSum, QuotientRemainder
   and NumberDecompose, the polynomials Fibonacci[n, x], LucasL[n, x], BellB[n, x] and BernoulliB[n, x], the forms of
   other arities of PrimitiveRoot, NextPrime, NumberDigit, IntegerReverse, PolygonalNumber, BitShiftLeft,
   BitShiftRight, IntegerDigits, FromDigits, DigitCount, IntegerPartitions, HarmonicNumber, FareySequence and
   ContinuedFraction, and the integer roots of natural numbers as Floor[Sqrt[n]] and Floor[Surd[n, k]] *)
displayApplication[syntaxString["integerDivisible"], arguments_List] := syntaxHead[Divisible, arguments]
displayApplication[syntaxString["integerGCD"], arguments_List] := syntaxHead[GCD, arguments]
displayApplication[syntaxString["integerPrime"], arguments_List] := syntaxHead[PrimeQ, arguments]
displayApplication[syntaxString["integerPowerMod"], arguments_List] := syntaxHead[PowerMod, arguments]
displayApplication[syntaxString["fibonacciPolynomial"], arguments_List] := syntaxHead[Fibonacci, arguments]
displayApplication[syntaxString["lucasPolynomial"], arguments_List] := syntaxHead[LucasL, arguments]
displayApplication[syntaxString["bellPolynomial"], arguments_List] := syntaxHead[BellB, arguments]
displayApplication[syntaxString["integerCoprime"], arguments_List] := syntaxHead[CoprimeQ, arguments]
displayApplication[syntaxString["primitiveRootFrom"], arguments_List] := syntaxHead[PrimitiveRoot, arguments]
displayApplication[syntaxString["nextPrimeByCount"], arguments_List] := syntaxHead[NextPrime, arguments]
displayApplication[syntaxString["numberDigitInBase"], arguments_List] := syntaxHead[NumberDigit, arguments]
displayApplication[syntaxString["integerReverseInBase" | "integerReversePadded"], arguments_List] := syntaxHead[IntegerReverse, arguments]
displayApplication[syntaxString["polygonalNumberOfSides"], arguments_List] := syntaxHead[PolygonalNumber, arguments]
displayApplication[syntaxString["bitShiftLeftOnce"], arguments_List] := syntaxHead[BitShiftLeft, arguments]
displayApplication[syntaxString["bitShiftRightOnce"], arguments_List] := syntaxHead[BitShiftRight, arguments]
displayApplication[syntaxString["integerDigitsInBase" | "integerDigitsPadded"], arguments_List] := syntaxHead[IntegerDigits, arguments]
displayApplication[syntaxString["fromDigitsInBase"], arguments_List] := syntaxHead[FromDigits, arguments]
displayApplication[syntaxString["digitCounts" | "digitCountsInBase"], arguments_List] := syntaxHead[DigitCount, arguments]
displayApplication[syntaxString["integerDivisorSum"], arguments_List] := syntaxHead[DivisorSum, arguments]
displayApplication[syntaxString["integerQuotientRemainder"], arguments_List] := syntaxHead[QuotientRemainder, arguments]
displayApplication[syntaxString["integerPartitionsAtMost"], arguments_List] := syntaxHead[IntegerPartitions, arguments]
displayApplication[syntaxString["harmonicNumberOfOrder"], arguments_List] := syntaxHead[HarmonicNumber, arguments]
displayApplication[syntaxString["bernoulliPolynomial"], arguments_List] := syntaxHead[BernoulliB, arguments]
displayApplication[syntaxString["fareyElement"], arguments_List] := syntaxHead[FareySequence, arguments]
displayApplication[syntaxString["integerNumberDecompose" | "rationalNumberDecompose"], arguments_List] := syntaxHead[NumberDecompose, arguments]
displayApplication[syntaxString["continuedFractionUpTo"], arguments_List] := syntaxHead[ContinuedFraction, arguments]
displayApplication[syntaxString["digitSumInBase" | "digitSumOfDigits"], arguments_List] := syntaxHead[DigitSum, arguments]
displayApplication[syntaxString["numberExpandInBase" | "numberExpandPadded" | "rationalNumberExpand" | "rationalNumberExpandInBase" | "rationalNumberExpandPadded"], arguments_List] := syntaxHead[NumberExpand, arguments]
displayApplication[syntaxString["convergentsOfIntegerTerms" | "convergentsOfTerms" | "convergentsUpTo"], arguments_List] := syntaxHead[Convergents, arguments]
displayApplication[syntaxString["rationalFactorialPower" | "rationalFactorialPowerStep"], arguments_List] := syntaxHead[FactorialPower, arguments]
(* the meanings for integers of the functions of number theory show as the functions *)
displayApplication[syntaxString["integerFibonacci"], arguments_List] := syntaxHead[Fibonacci, arguments]
displayApplication[syntaxString["integerLucasL"], arguments_List] := syntaxHead[LucasL, arguments]
displayApplication[syntaxString["integerNextPrime" | "integerNextPrimeByCount"], arguments_List] := syntaxHead[NextPrime, arguments]
displayApplication[syntaxString["integerNumberDigit" | "integerNumberDigitInBase"], arguments_List] := syntaxHead[NumberDigit, arguments]
displayApplication[syntaxString["integerReverseOfInteger" | "integerReverseInBaseOfInteger" | "integerReversePaddedOfInteger"], arguments_List] := syntaxHead[IntegerReverse, arguments]
displayApplication[syntaxString["integerBitShiftLeft" | "integerBitShiftLeftOnce"], arguments_List] := syntaxHead[BitShiftLeft, arguments]
displayApplication[syntaxString["integerBitShiftRight" | "integerBitShiftRightOnce"], arguments_List] := syntaxHead[BitShiftRight, arguments]
displayApplication[syntaxString["integerDigitsOfInteger" | "integerDigitsInBaseOfInteger" | "integerDigitsPaddedOfInteger"], arguments_List] := syntaxHead[IntegerDigits, arguments]
displayApplication[syntaxString["integerFromDigits" | "integerFromDigitsInBase"], arguments_List] := syntaxHead[FromDigits, arguments]
displayApplication[syntaxString["integerDigitCount" | "integerDigitCounts" | "integerDigitCountsInBase"], arguments_List] := syntaxHead[DigitCount, arguments]
displayApplication[syntaxString["integerPartitionsOfInteger" | "integerPartitionsAtMostOfInteger"], arguments_List] := syntaxHead[IntegerPartitions, arguments]
displayApplication[syntaxString["integerLCM"], arguments_List] := syntaxHead[LCM, arguments]
displayApplication[syntaxString["integerEulerPhi"], arguments_List] := syntaxHead[EulerPhi, arguments]
displayApplication[syntaxString["integerCarmichaelLambda"], arguments_List] := syntaxHead[CarmichaelLambda, arguments]
displayApplication[syntaxString["integerPrimeNu"], arguments_List] := syntaxHead[PrimeNu, arguments]
displayApplication[syntaxString["integerPrimeOmega"], arguments_List] := syntaxHead[PrimeOmega, arguments]
displayApplication[syntaxString["integerMoebiusMu"], arguments_List] := syntaxHead[MoebiusMu, arguments]
displayApplication[syntaxString["integerLiouvilleLambda"], arguments_List] := syntaxHead[LiouvilleLambda, arguments]
displayApplication[syntaxString["integerThueMorse"], arguments_List] := syntaxHead[ThueMorse, arguments]
displayApplication[syntaxString["integerDivisorSigma"], arguments_List] := syntaxHead[DivisorSigma, arguments]
displayApplication[syntaxString["integerExponentOfInteger"], arguments_List] := syntaxHead[IntegerExponent, arguments]
displayApplication[syntaxString["integerLengthOfInteger"], arguments_List] := syntaxHead[IntegerLength, arguments]
displayApplication[syntaxString["integerDivisors"], arguments_List] := syntaxHead[Divisors, arguments]
displayApplication[syntaxString["integerPrimitiveRootList"], arguments_List] := syntaxHead[PrimitiveRootList, arguments]
displayApplication[syntaxString["integerSquareFree"], arguments_List] := syntaxHead[SquareFreeQ, arguments]
displayApplication[syntaxString["integerPrimePower"], arguments_List] := syntaxHead[PrimePowerQ, arguments]
displayApplication[syntaxString["integerComposite"], arguments_List] := syntaxHead[CompositeQ, arguments]
displayApplication[syntaxString["integerMersennePrimeExponent"], arguments_List] := syntaxHead[MersennePrimeExponentQ, arguments]
displayApplication[syntaxString["integerPrimePi"], arguments_List] := syntaxHead[PrimePi, arguments]
displayApplication[syntaxString["integerPartitionsP"], arguments_List] := syntaxHead[PartitionsP, arguments]
displayApplication[syntaxString["integerPartitionsQ"], arguments_List] := syntaxHead[PartitionsQ, arguments]
displayApplication[syntaxString["integerSquaresR"], arguments_List] := syntaxHead[SquaresR, arguments]
displayApplication[syntaxString["integerRamanujanTau"], arguments_List] := syntaxHead[RamanujanTau, arguments]
displayApplication[syntaxString["integerPowersRepresentations"], arguments_List] := syntaxHead[PowersRepresentations, arguments]
displayApplication[syntaxString["integerCatalanNumber"], arguments_List] := syntaxHead[CatalanNumber, arguments]
displayApplication[syntaxString["integerBinomial"], arguments_List] := syntaxHead[Binomial, arguments]
displayApplication[syntaxString["integerFactorization"], arguments_List] := syntaxHead[FactorInteger, arguments]
displayApplication[syntaxString["integerBitLength"], arguments_List] := syntaxHead[BitLength, arguments]
displayApplication[syntaxString["integerBitAnd"], arguments_List] := syntaxHead[BitAnd, arguments]
displayApplication[syntaxString["integerBitOr"], arguments_List] := syntaxHead[BitOr, arguments]
displayApplication[syntaxString["integerBitXor"], arguments_List] := syntaxHead[BitXor, arguments]
displayApplication[syntaxString["integerBitGet"], arguments_List] := syntaxHead[BitGet, arguments]
displayApplication[syntaxString["integerBitSet"], arguments_List] := syntaxHead[BitSet, arguments]
displayApplication[syntaxString["integerBitClear"], arguments_List] := syntaxHead[BitClear, arguments]
displayApplication[syntaxString["integerBitFlip"], arguments_List] := syntaxHead[BitFlip, arguments]
displayApplication[syntaxString["integerDigitSum" | "integerDigitSumInBase" | "integerDigitSumOfDigits"], arguments_List] := syntaxHead[DigitSum, arguments]
displayApplication[syntaxString["integerNumberExpand" | "integerNumberExpandInBase" | "integerNumberExpandPadded"], arguments_List] := syntaxHead[NumberExpand, arguments]
displayApplication[syntaxString["integerNumberCompose"], arguments_List] := syntaxHead[NumberCompose, arguments]
displayApplication[syntaxString["integerFactorialPower" | "integerFactorialPowerStep"], arguments_List] := syntaxHead[FactorialPower, arguments]
displayApplication[syntaxString["integerHyperfactorial"], arguments_List] := syntaxHead[Hyperfactorial, arguments]
displayApplication[syntaxString["integerPerfectNumber"], arguments_List] := syntaxHead[PerfectNumberQ, arguments]
displayApplication[syntaxString["integerMultinomial"], arguments_List] := syntaxHead[Multinomial, arguments]
displayApplication[syntaxString["integerAbs" | "rationalAbs"], arguments_List] := syntaxHead[Abs, arguments]
displayApplication[syntaxString["integerSign" | "rationalSign"], arguments_List] := syntaxHead[Sign, arguments]
displayApplication[syntaxString["integerSquareRoot"], {argument_}] := syntaxHead[Floor, {syntaxHead[Sqrt, {argument}]}]
displayApplication[syntaxString["integerRoot"], arguments : {_, _}] := syntaxHead[Floor, {syntaxHead[Surd, arguments]}]
displayApplication[syntaxString["integerOfNatural"], {literal : syntaxInteger[_Integer]}] := literal
displayApplication[syntaxString["integerOfNatural"], {argument_}] := prefixed["\[UpArrow]", argument]
(* the rationals' operations show as the integers' do, an inverse as x^-1 and a division as x / y *)
displayApplication[syntaxString["rationalAddition"], arguments_List] := displayApplication[syntaxString["integerAddition"], arguments]
(* A factor that is itself a fraction is parenthesized in a product of rationals, (x/2) 1 and (1/2) 2 3. A literal n/d
   is the product n d^-1, which shows as the fraction n/d, as Power[d, -1] does; as a factor of a larger product the
   Wolfram Language would merge it with the other factors into one fraction, x/2 and 2 3/2, losing the factor 1
   and the grouping. A lone inverse may merge: x d^-1 is x/d. *)
displayApplication[syntaxString["rationalMultiplication"], {numerator_, syntaxApplication[syntaxSymbol[HoldComplete[Power]], {syntaxInteger[denominator_Integer], syntaxInteger[-1]}]}] /;
	integerSyntaxQ[numerator] := syntaxOther[HoldComplete @@ {literalFraction[integerOfSyntax[numerator], denominator]}]
displayApplication[syntaxString["rationalMultiplication"], arguments_List] := displayApplication[
	syntaxString["integerMultiplication"],
	afterNumbersParenthesized[Replace[literalFractionSyntax /@ arguments, fraction_ ? fractionSyntaxQ :> delimited["(", fraction, ")"], {1}]]
]

(* a literal fraction right after a number is parenthesized, 5 (2/3), which would read as the mixed number 5 2/3 *)
afterNumbersParenthesized[factors_List] := MapThread[
	Function[{factor, previous}, If[ MatchQ[factor, syntaxOther[HoldComplete[_literalFraction]]] && (integerSyntaxQ[previous] || MatchQ[previous, syntaxOther[HoldComplete[_literalFraction]]]),
		delimited["(", factor, ")"],
		factor
	]],
	{factors, Prepend[Most[factors], None]}
]

(* A literal fraction, n d^-1 of integers, as a factor shows as the fraction n/d, which no product merges and which
   needs no parentheses, 1/2 (x + y), but after a number *)
literalFractionSyntax[syntaxApplication[syntaxSymbol[HoldComplete[Times]], {numerator_, syntaxApplication[syntaxSymbol[HoldComplete[Power]], {syntaxInteger[denominator_Integer], syntaxInteger[-1]}]}]] /;
	integerSyntaxQ[numerator] := syntaxOther[HoldComplete @@ {literalFraction[integerOfSyntax[numerator], denominator]}]
literalFractionSyntax[syntax_] := syntax

integerSyntaxQ[syntax_] := IntegerQ[integerOfSyntax[syntax]]
integerOfSyntax[syntaxInteger[n_Integer]] := n
integerOfSyntax[syntaxApplication[syntaxSymbol[HoldComplete[Row]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], {syntaxString["-"], syntaxInteger[n_Integer]}]}]] := -n
integerOfSyntax[_] := None

literalFraction /: MakeBoxes[literalFraction[numerator_Integer, denominator_Integer], form_] := FractionBox[MakeBoxes[numerator, form], MakeBoxes[denominator, form]]

fractionSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Divide]], _]] := True
fractionSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Times]], factors_List]] := AnyTrue[factors, inverseSyntaxQ]
fractionSyntaxQ[_] := False

inverseSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Power]], {_, syntaxInteger[_Integer ? Negative]}]] := True
inverseSyntaxQ[_] := False
displayApplication[syntaxString["rationalSubtraction"], arguments_List] := syntaxHead[Subtract, arguments]
displayApplication[syntaxString["rationalPower"], arguments_List] := displayApplication[syntaxSymbol[HoldComplete[Power]], arguments]
displayApplication[syntaxString["rationalNegation"], {argument_}] := prefixed["-", argument]
displayApplication[syntaxString["rationalInverse"], {argument_}] := syntaxHead[Power, {argument, syntaxInteger[-1]}]
displayApplication[syntaxString["rationalDivision"], arguments_List] := syntaxHead[Divide, arguments]
displayApplication[syntaxString["rationalLessEqual"], arguments_List] := syntaxHead[LessEqual, arguments]
displayApplication[syntaxString["rationalLess"], arguments_List] := syntaxHead[Less, arguments]
displayApplication[syntaxString["rationalGreaterEqual"], arguments_List] := syntaxHead[GreaterEqual, arguments]
displayApplication[syntaxString["rationalGreater"], arguments_List] := syntaxHead[Greater, arguments]
displayApplication[syntaxString["rationalOfInteger"], {literal : syntaxInteger[_Integer]}] := literal
displayApplication[syntaxString["rationalOfInteger"], {negative : syntaxApplication[syntaxSymbol[HoldComplete[Row]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], {syntaxString["-"], syntaxInteger[_Integer]}]}]}] := negative
(* a natural number cast to an integer and then to a rational shows with an arrow for each cast, ↑↑n *)
displayApplication[
	syntaxString["rationalOfInteger"],
	{syntaxApplication[syntaxSymbol[HoldComplete[Row]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], {syntaxString["\[UpArrow]"], inner_}]}]}
] := prefixed["\[UpArrow]\[UpArrow]", inner]
displayApplication[syntaxString["rationalOfInteger"], {argument_}] := prefixed["\[UpArrow]", argument]
(* A class of a pair with a literal denominator shows as the fraction it stands for, as computation gives it too.
   These rules read the pair before it is rewritten as a tuple, so they rewrite the syntax, not displayed arguments. *)
displaySyntax[syntaxApplication[
	syntaxSymbol[HoldComplete[QuotientIntroduction]],
	{syntaxString["rationalRelation"], pair : syntaxApplication[syntaxString["pair"], {_, syntaxInteger[_Integer]}]}
]] := displaySyntax[syntaxApplication[syntaxString["rationalOfPair"], {pair}]]
displaySyntax[syntaxApplication[syntaxString["rationalOfPair"], {syntaxApplication[syntaxString["pair"], {numerator_, syntaxInteger[0]}]}]] := displaySyntax[numerator]
(* a class of a pair of literals of the integers shows as the integer a - b it stands for, as computation gives it *)
displaySyntax[syntaxApplication[
	syntaxSymbol[HoldComplete[QuotientIntroduction]],
	{syntaxString["integerRelation"], syntaxApplication[syntaxString["pair"], {syntaxInteger[a_Integer], syntaxInteger[b_Integer]}]}
]] := displaySyntax[syntaxInteger[a - b]]
displaySyntax[syntaxApplication[syntaxString["integerOfPair"], {syntaxApplication[syntaxString["pair"], {syntaxInteger[a_Integer], syntaxInteger[b_Integer]}]}]] :=
	displaySyntax[syntaxInteger[a - b]]
(* a literal numerator makes the fraction the rational number itself, which a product takes without parentheses,
   1/2 (x + y); any other shows as a division *)
displaySyntax[syntaxApplication[syntaxString["rationalOfPair"], {syntaxApplication[syntaxString["pair"], {numerator_, syntaxInteger[denominator_Integer]}]}]] :=
	fractionDisplay[displaySyntax[numerator], denominator + 1]

fractionDisplay[numerator_, denominator_Integer] /; integerSyntaxQ[numerator] := syntaxOther[HoldComplete @@ {literalFraction[integerOfSyntax[numerator], denominator]}]
fractionDisplay[numerator_, denominator_Integer] := syntaxHead[Divide, {numerator, syntaxInteger[denominator]}]

(* -x and ↑x, with an argument that is no name or number in parentheses, so x + -y keeps its sign and
   ↑(m + n) its sum *)
prefixed[sign_String, argument_] /; atomicDisplayQ[argument] := syntaxHead[Row, {syntaxHead[List, {syntaxString[sign], argument}]}]
prefixed[sign_String, argument_] := syntaxHead[Row, {syntaxHead[List, {syntaxString[sign <> "("], argument, syntaxString[")"]}]}]
(* (a b) c shows as a b c, the way it is read. A sum is of two: (a + b) + c and a + (b + c) are different terms, equal
   only by a theorem, and each shows its parentheses *)
displayApplication[syntaxSymbol[HoldComplete[Times]], {syntaxApplication[syntaxSymbol[HoldComplete[Times]], rest_List], last_}] :=
	syntaxHead[Times, Append[rest, last]]
(* a ∧ (b ∧ c) shows as a ∧ b ∧ c, the way it is read *)
displayApplication[syntaxSymbol[HoldComplete[head_]], {first_, syntaxApplication[syntaxSymbol[HoldComplete[head_]], rest_List]}] /; MatchQ[head, And | Or] :=
	syntaxHead[head, Prepend[rest, first]]
(* a successor is the sum with 1, and the successor of a sum that sum in parentheses: (n + 1) + 1 *)
displayApplication[head_, {argument_}] /; naturalNumberConstantQ[head, "Successor"] := syntaxHead[Plus, {argument, syntaxInteger[1]}]
(* a constant declared with "Overloads" -> operation shows as the operation, as the integers' operations do *)
displayApplication[head : (syntaxSymbol[_HoldComplete] | syntaxString[_String]), arguments : {_, _}] /; overloadedDisplayQ[head, 2] :=
	displayApplication[syntaxSymbol[HoldComplete @@ {$displayedOverloads[displayedName[head]]}], arguments]
displayApplication[head : (syntaxSymbol[_HoldComplete] | syntaxString[_String]), {argument_}] /; overloadedDisplayQ[head, 1] := prefixed["-", argument]
(* a coercion declared with "Coercion" -> True shows as ↑x, as the library's do, unless the user gave it a notation *)
displayApplication[head : (syntaxSymbol[_HoldComplete] | syntaxString[_String]), {argument_}] /; displayedCoercionQ[displayedName[head]] && ! userNotationQ[head] :=
	prefixed["\[UpArrow]", argument]
(* a constant whose head has a notation of the user's, a rule of MakeBoxes or Format, is applied undecorated, so that
   the rule shows it. In TraditionalForm the boxes tell which notation there is (notationDisplay): the user's, or the
   Wolfram Language's own for one of its symbols, r_d(n) for SquaresR[d, n]. *)
displayApplication[head : (_syntaxSymbol | _syntaxString), arguments_List] /; $displayForm === TraditionalForm && traditionalNotationQ[head] :=
	syntaxHead[notationDisplay, Join[{displaySyntax[head], head}, arguments]]
displayApplication[head : (_syntaxSymbol | _syntaxString), arguments_List] /; userNotationQ[head] := syntaxApplication[head, arguments]
displayApplication[head_, arguments_List] := With[{shownHead = displaySyntax[head]},
	If[ decoratedQ[shownHead] || ($displayForm === TraditionalForm && ! systemHeadQ[shownHead]),
		syntaxHead[appliedDisplay, Prepend[arguments, shownHead]],
		syntaxApplication[shownHead, arguments]
	]
]

(* the heads TraditionalForm may have a notation for: a constant with a notation of the user's, and a symbol of the
   Wolfram Language other than the operators a term lays out as StandardForm does, in the order they are written; a
   variable the term binds is no constant *)
traditionalNotationQ[head : syntaxSymbol[name : HoldComplete[symbol_Symbol]]] :=
	! KeyExistsQ[$boundSymbols, name] && ! MemberQ[$standardLayoutHeads, name] && (Context[symbol] === "System`" || userNotationQ[head])
traditionalNotationQ[head_syntaxString] := userNotationQ[head]

$standardLayoutHeads = HoldComplete /@ Unevaluated[{
	Plus, Times, Power, Subtract, Divide, Minus, Equal, Unequal, Less, LessEqual, Greater, GreaterEqual, SameQ, UnsameQ, And, Or, Not, Implies, Equivalent, Xor,
	List, Rule, RuleDelayed, Part, Function, Apply, Sequence, Unevaluated, Pattern, Blank, BlankSequence, BlankNullSequence, Condition, Alternatives, Repeated,
	RepeatedNull, Association, Missing, Construct
}]

(* The boxes of an argument are those of the term in every form a notation asks for, in a TagBox: the Wolfram Language's
   TraditionalForm puts in an order of its own the boxes of a sum or a product that a rule gave it, and leaves a TagBox
   as it is. A display makes the boxes of a part once, however many notations ask for them. *)
shownArgument /: MakeBoxes[shownArgument[argument_], _] := TagBox[rememberedBoxes[HoldComplete[argument]], $shownArgumentTag]

$shownArgumentTag = "TypeTheoryArgument"

rememberedBoxes[held : HoldComplete[display_]] := Lookup[$displayBoxes, Key[held], $displayBoxes[held] = MakeBoxes[display, StandardForm]]

(* A constant that may have a notation, in TraditionalForm, kept as notationDisplay[head as shown, head, arguments]: the
   boxes a rule for TraditionalForm gives, with the arguments as the term shows them; failing that those a rule for
   StandardForm gives, as the user's rule for every form does; and where no rule takes this application, as a symbol's
   rule for its evaluated objects does not, f(x) as any other constant. No rule took it where the boxes are the Wolfram
   Language's own for an application of the head. *)
notationDisplay /: MakeBoxes[node_notationDisplay, _] := Lookup[$displayBoxes, Key[HoldComplete[node]], $displayBoxes[HoldComplete[node]] = notationBoxes[node]]

SetAttributes[notationBoxes, HoldAllComplete]
notationBoxes[notationDisplay[shown_, head_, arguments___]] := Replace[
	(* a number or a string stays as it is, which a rule may ask for; any other argument is wrapped *)
	Replace[HoldComplete[head[arguments]], argument : Except[_Integer | _String] :> shownArgument[argument], {2}],
	HoldComplete[shielded_] :> With[{traditional = MakeBoxes[shielded, TraditionalForm]},
		Which[
			(* f(x) from a kernel with a front end, and f[x] from a kernel on its own *)
			! MatchQ[traditional, RowBox[{MakeBoxes[head, TraditionalForm], "(" | "[", ___, ")" | "]"}]],
				parenthesizedOperands[traditional],
			! MatchQ[MakeBoxes[shielded, StandardForm], RowBox[{MakeBoxes[head, StandardForm], "[", ___, "]"}]],
				MakeBoxes[head[arguments], StandardForm],
			True,
				MakeBoxes[appliedDisplay[shown, arguments], StandardForm]
		]
	]
]

(* A notation that hands its arguments to an operator of the Wolfram Language, MakeBoxes[a == b, form], gets boxes whose
   parentheses were chosen for the wrappers, which look like names. An argument that is itself a row of operands, placed
   among operators and not between brackets or commas, is put in parentheses: more of them than a reader needs, never
   fewer. *)
parenthesizedOperands[boxes_] := Replace[
	boxes,
	RowBox[items_List] /; operatorRowQ[items] :> With[
		{shown = Replace[items, argument : TagBox[_?operandRowQ, $shownArgumentTag] :> RowBox[{"(", argument, ")"}], {1}]},
		RowBox[shown] /; True
	],
	{0, Infinity}
]

$delimiterBoxes = {
	",", "(", ")", "[", "]", "{", "}", "\[LeftDoubleBracket]", "\[RightDoubleBracket]", "\[LeftAngleBracket]", "\[RightAngleBracket]", "\[LeftBracketingBar]",
	"\[RightBracketingBar]", "\[LeftDoubleBracketingBar]", "\[RightDoubleBracketingBar]", "\[LeftFloor]", "\[RightFloor]", "\[LeftCeiling]", "\[RightCeiling]"
}

(* a row that sets its items beside operators: one with an argument of a notation in it, and not only brackets and commas
   around its items *)
operatorRowQ[items_List] := And[
	MemberQ[items, TagBox[_, $shownArgumentTag]],
	! MemberQ[items, ","],
	! MatchQ[DeleteCases[items, Alternatives @@ $delimiterBoxes], {_}]
]

(* boxes that are a row of operands, a + b or a quantified statement, and not a name, an application f[x] or f(x), or a
   row within brackets *)
operandRowQ[(StyleBox | TagBox | TooltipBox | InterpretationBox)[inner_, ___]] := operandRowQ[inner]
operandRowQ[RowBox[{_, "[" | "(" | "\[LeftDoubleBracket]", ___, "]" | ")" | "\[RightDoubleBracket]"}]] := False
operandRowQ[RowBox[{"(" | "{" | "\[LeftAngleBracket]", ___, ")" | "}" | "\[RightAngleBracket]"}]] := False
operandRowQ[RowBox[{_}]] := False
operandRowQ[_RowBox] := True
operandRowQ[_] := False

(* a symbol of the Wolfram Language itself, which shows an application of it its own way *)
systemHeadQ[syntaxSymbol[HoldComplete[symbol_Symbol]]] := Context[symbol] === "System`"
systemHeadQ[_] := False

(* a head shown in bold or with its type on mouseover is applied as f[x], where the Wolfram Language would put a head
   that is not a symbol in parentheses, (f)[x] *)
decoratedQ[syntaxApplication[syntaxSymbol[HoldComplete[Style | typeTooltipped]], _]] := True
decoratedQ[_] := False

appliedDisplay /: MakeBoxes[appliedDisplay[head_, arguments___], form_] := RowBox[{
	MakeBoxes[head, form],
	If[$displayForm === TraditionalForm, "(", "["],
	Replace[List @@ Map[Function[argument, MakeBoxes[argument, form], HoldAllComplete], Hold[arguments]], {{one_} :> one, several_ :> RowBox[Riffle[several, ","]]}],
	If[$displayForm === TraditionalForm, ")", "]"]
}]

(* in text, f[x] with its parts unevaluated *)
appliedDisplay /: Format[appliedDisplay[head_, arguments___], OutputForm] :=
	Row[{HoldForm[head], "[", Row[Map[HoldForm, Unevaluated[{arguments}]], ", "], "]"}]

(* the heads that rules of MakeBoxes are given for, MakeBoxes[head[...], form] := ..., which it keeps as its FormatValues *)
notationHeads[form_] := Cases[
	FormatValues[MakeBoxes],
	rule : Verbatim[RuleDelayed][Verbatim[HoldPattern][Verbatim[MakeBoxes][(head : (_Symbol | _String))[___], ___]], _] /; notationRuleQ[rule, form] :> HoldComplete[head]
]

userNotationQ[syntaxSymbol[name : HoldComplete[symbol_Symbol]]] := MemberQ[$notationHeads, name] || formatNotationQ[name]

(* a symbol whose own rules of MakeBoxes or Format show a notation in the form shown, looked at once a display *)
formatNotationQ[name : HoldComplete[symbol_Symbol]] := Lookup[
	$notationChecks,
	Key[name],
	$notationChecks[name] = AnyTrue[FormatValues[symbol], Function[rule, notationRuleQ[rule, $displayForm]]]
]

$notationChecks = <||>

(* A rule is a notation in a form where its form pattern takes that form, and where it does not make a summary box, which
   draws an object, as PureMath's AffineVariety[polynomials, variables]: inside a term a summary box hides the term's
   parts. A summary box is made by BoxForm`ArrangeSummaryBox, in the rule or in a function its right side names. *)
notationRuleQ[rule_, form_] := ruleFormQ[rule, form] && ! summaryBoxRuleQ[rule]

ruleFormQ[Verbatim[RuleDelayed][Verbatim[HoldPattern][Verbatim[MakeBoxes][_, formPattern_]], _], form_] := MatchQ[form, formPattern]
ruleFormQ[Verbatim[RuleDelayed][Verbatim[HoldPattern][Verbatim[Format][_, formPattern_]], _], form_] := MatchQ[form, formPattern]
ruleFormQ[_, _] := True

summaryBoxRuleQ[rule_] := Or[
	! FreeQ[rule, BoxForm`ArrangeSummaryBox],
	AnyTrue[
		Cases[rule, symbol_Symbol /; ! MemberQ[{"System`", "BoxForm`"}, Context[symbol]] :> HoldComplete[symbol], {1, Infinity}, Heads -> True],
		Function[held, Replace[held, HoldComplete[symbol_] :> ! FreeQ[DownValues[symbol], BoxForm`ArrangeSummaryBox]]]
	]
]
userNotationQ[syntaxString[name_String]] := MemberQ[$notationHeads, HoldComplete[name]]
userNotationQ[_] := False

(* a projection of a name shown in color, in bold or with its type on mouseover is x〚1〛, where the Wolfram Language
   would put the styled name in parentheses *)
displaySyntax[syntaxApplication[syntaxSymbol[HoldComplete[Part]], {structure_, indices__}]] := With[{shown = displaySyntax[structure], parts = partIndexDisplay /@ {indices}},
	If[decoratedQ[shown], syntaxHead[partDisplay, Prepend[parts, shown]], syntaxApplication[syntaxSymbol[HoldComplete[Part]], Prepend[parts, shown]]]
]

(* the name of a part is a name, shown plain, also where a constant has it, as "left" and "right" *)
partIndexDisplay[name_syntaxString] := name
partIndexDisplay[index_] := displaySyntax[index]

(* in text, x〚1〛 as well *)
partDisplay /: Format[partDisplay[structure_, indices___], OutputForm] :=
	Row[{HoldForm[structure], "\[LeftDoubleBracket]", Row[Map[HoldForm, Unevaluated[{indices}]], ","], "\[RightDoubleBracket]"}]
partDisplay /: MakeBoxes[partDisplay[structure_, indices___], form_] := RowBox[{
	MakeBoxes[structure, form],
	"\[LeftDoubleBracket]",
	Replace[List @@ Map[Function[index, MakeBoxes[index, form], HoldAllComplete], Hold[indices]], {{one_} :> one, several_ :> RowBox[Riffle[several, ","]]}],
	"\[RightDoubleBracket]"
}]

displayedName[syntaxSymbol[name_HoldComplete]] := name
displayedName[syntaxString[name_String]] := HoldComplete[name]

overloadedDisplayQ[head_, 2] := MemberQ[{Plus, Times, Subtract, Power, LessEqual, Less, GreaterEqual, Greater}, Lookup[$displayedOverloads, Key[displayedName[head]], None]]
overloadedDisplayQ[head_, 1] := Lookup[$displayedOverloads, Key[displayedName[head]], None] === Minus

delimited[left_String, syntax_, right_String] := syntaxHead[Row, {syntaxHead[List, {syntaxString[left], syntax, syntaxString[right]}]}]

bold[syntax_] := syntaxHead[Style, {syntax, syntaxSymbol[HoldComplete[Bold]]}]

(* The colors of a display, each in one place: a bound variable as the front end shows a local variable, a universe level
   dimmed, as bookkeeping, and an unsolved metavariable as a hole shows. *)
$displayColors = <|"BoundVariable" -> RGBColor[0.2, 0.55, 0.2], "Level" -> StandardGray, "Unsolved" -> StandardOrange|>

(* Types on mouseover: a constant shows its declared type and a bound variable the type its binder gives, drawn as a
   term is but without tooltips of their own; a term past $tooltipLeafLimit leaves them out, to keep its boxes small.
   Automatic shows them where a front end draws the boxes, or where the environment variable TYPETHEORY_NOTEBOOK_BOXES
   is "True", as for notebooks built without one and for the tests of the boxes; a terminal prints a message's terms
   from their boxes, and a TooltipBox there as the box it is. *)
$displayTooltips = Automatic
$tooltipLeafLimit = 5000
tooltipsWanted[] := TrueQ[Replace[$displayTooltips, Automatic :> notebookBoxesQ[]]]
notebookBoxesQ[] := ! $plainTextBoxes && ($FrontEnd =!= Null || Environment["TYPETHEORY_NOTEBOOK_BOXES"] === "True")

(* A Failure's message is text wherever it is read: Wolfram writes each parameter that a template inserts as boxes,
   \!\(\*TagBox[...]\) in the string of a log, a test or an agent, a string parameter included. The template of a
   TypeTheory failure inserts its parameters itself, each as the text of its boxes made without a front end, and the
   parameters stay the terms they are. *)
$plainTextBoxes = False
messageTemplate[template_String] := StringTemplate[template, InsertionFunction -> messageText]
messageText[text_String] := text
messageText[value_] := Block[{$plainTextBoxes = True}, ToString[DisplayForm[textBoxes[ToBoxes[value, StandardForm]]]]]

(* The messages of the kernel's successes. Their wording is no part of what the kernel accepts, so it lives here, outside
   $trustedSources and the kernel hash: the trusted code asks for a template only once its check has succeeded. Each is
   a String, the one form of template Wolfram's Success applies (w15-bugs §102); a term parameter inserts as its text
   by TextString. *)
successTemplate["TypeChecked"] := "`1` has type `2`."
successTemplate["EnvironmentChecked"] := "All `1` constants of the environment check again from their declarations."
successTemplate["Translated"] := "`1` of the `2` declarations translate to the rules `3`."
(* StringTemplate gives a TemplateObject of the template's pieces, whose slots are written back as `n` *)
templateString[failure_] := Replace[failure["MessageTemplate"], {
	TemplateObject[pieces_List, ___] :> StringJoin[Replace[pieces, TemplateSlot[slot_Integer] :> "`" <> ToString[slot] <> "`", {1}]],
	template_String :> template,
	_ :> None
}]
$tooltipsShown = False

(* a TooltipBox alone, where Tooltip would also keep the tooltip's boxes in a TagBox's annotation, twice its size *)
typeTooltipped /: MakeBoxes[typeTooltipped[shown_, RawBoxes[tip_]], form_] := TooltipBox[MakeBoxes[shown, form], tip]

typeTooltip[display_, None] := display
typeTooltip[display_, typeSyntax_] := If[ TrueQ[$tooltipsShown],
	syntaxHead[typeTooltipped, {display, syntaxOther[HoldComplete @@ {RawBoxes[tipBoxes[typeSyntax]]}]}],
	display
]

(* the boxes of a type shown on mouseover, drawn once a display *)
tipBoxes[typeSyntax_] := Lookup[$tipBoxes, Key[typeSyntax], $tipBoxes[typeSyntax] = Block[{$displayTooltips = False}, typeTheoryBoxes[typeSyntax, $displayForm]]]
$tipBoxes = <||>

(* What each piece of the term elaborated to, the constant at the head of an application and the type of a literal,
   which the syntax alone does not tell: Times in n x^(n - 1) is a product of natural numbers, or of an expression n an
   expression. A display that shows types elaborates its term once for them, in its environment; a term that does not
   elaborate on its own, as one with variables of a proof's goal, shows the types of its constants only. *)
$displayTrace = <||>
$tracingDisplay = False
displayTrace[syntax_] := If[ TrueQ[$tooltipsShown] && ! TrueQ[$tracingDisplay],
	Replace[readBackTrace[displayEnvironment[], syntax], None :> Block[{$tracingDisplay = True}, elaborationTrace[displayEnvironment[], syntax]]],
	<||>
]

(* A term read back from a core term has its parts already: a node is typed by the kernel's inference in the local
   context it was delaborated in, when a tooltip asks for its type, cheap beside elaborating the term again. The record
   has every node the elaborated trace answers a tooltip for (all 3,319 for the 356 types of the integers); the nodes it
   lacks, the rows of binders and the levels of universes, are ones that trace has no type for either. A term with no
   record, as one written by hand, is elaborated. *)
readBackTrace[environment_, syntax_] := Replace[shownRecord[{environment, heldFromSyntax[syntax]}], {
	record_Association :> readBackRecord[environment, record],
	_ -> None
}]

(* {term, type} of a node of the display, from the elaborated trace or the record; with typed False, the type from the
   record is not inferred, as an operator's tooltip shows the declared type of its constant *)
traceEntry[node_, typed_] := Replace[$displayTrace, {
	readBackRecord[environment_, record_] :> Replace[Lookup[record, Key[node], None], {
		part : {_, _} /; typed :> readBackEntry[environment, part],
		{term_, _} :> {term, None},
		_ -> None
	}],
	trace_Association :> Lookup[trace, Key[node], None]
}]

readBackEntry[environment_, {term_, context_}] := Replace[Quiet[catchKernelFailure[inferType[environment, context, term]]], {
	failure_Failure :> None,
	type_ :> {term, type}
}]

(* The types on mouseover of the parts a display takes from its term, noted as each is shown: an application shows the
   type of its head on its operators, as + and ==, or on its head and brackets, as AtomQ[x]; a part of an expression the
   term quotes is an expression. A number shown alike with two types shows neither. *)
$operatorTips = <||>
$leafTips = <||>
$quotedExpression = False

registered[node_, display_] := (
	If[ TrueQ[$tooltipsShown] && MatchQ[display, _syntaxApplication],
		With[{tip = applicationTip[node]}, If[tip =!= None, noteOperatorTip[display, tip]]]
	];
	display
)

(* parts that show alike, as successor[k] and k + 1, are noted in order, as the display shows them, left to right *)
noteOperatorTip[display_, tip_] := ($operatorTips[display] = Append[Lookup[$operatorTips, Key[display], {}], tip])
takeOperatorTip[display_] := Replace[Lookup[$operatorTips, Key[display], {}], {
	{first_, rest___} :> ($operatorTips[display] = {rest}; first),
	{} -> None
}]
noteLeafTip[leaf_, tip_] := ($leafTips[leaf] = If[KeyExistsQ[$leafTips, leaf] && $leafTips[leaf] =!= tip, None, tip])

applicationTip[node_] := If[TrueQ[$quotedExpression], expressionsTypeSyntax[], tracedHeadTip[node]]

tracedHeadTip[node_] := Replace[traceEntry[node, MatchQ[node, syntaxApplication[syntaxSymbol[HoldComplete[TypeUniverse | Function | Rule | RuleDelayed | ForAll | Exists]], _]]], {
	{term_, type_} :> headTip[First[applicationSpine[term]], node, type],
	_ -> None
}]

(* the head of an expression put together is an expression; a function, rules, a quantifier and a universe, which no
   constant heads, show their own type, as ↦ and :> show the type of the function *)
headTip[constantReference[HoldComplete["Construct"], ___], _, _] := expressionsTypeSyntax[]
headTip[constantReference[name_HoldComplete, ___], _, _] := constantTypeSyntax[name]
headTip[_, syntaxApplication[syntaxSymbol[HoldComplete[TypeUniverse | Function | Rule | RuleDelayed | ForAll | Exists]], _], type_] /; closedCoreQ[type] := coreTypeSyntax[type]
headTip[___] := None

expressionsTypeSyntax[] := syntaxSymbol[HoldComplete[Expressions]]

(* an expression the term quotes, its parts expressions, numbers and symbols alike *)
quotedDisplay[syntax_] := With[{display = Block[{$quotedExpression = True}, displaySyntax[syntax]]},
	If[TrueQ[$tooltipsShown], Scan[Function[leaf, noteLeafTip[leaf, expressionsTypeSyntax[]]], quotedLeaves[display]]];
	display
]

quotedLeaves[syntaxApplication[syntaxSymbol[HoldComplete[Style | typeTooltipped]], _]] := {}
quotedLeaves[syntaxApplication[_, arguments_List]] := Catenate[quotedLeaves /@ arguments]
quotedLeaves[leaf : (_syntaxInteger | _syntaxOther | syntaxSymbol[HoldComplete[_Symbol]])] := {leaf}
quotedLeaves[leaf : syntaxString[text_String]] /; StringStartsQ[text, "\""] := {leaf}
quotedLeaves[_] := {}

(* the type of a number, a string or a symbol that is no variable and no constant shown in bold: an expression where the
   term quotes it, as the number in Unevaluated[1 + x], which elaborates to an atom of a natural number, or else what it
   elaborated to; a constant of System, as AtomQ, or a type shown by its letter, as ℕ, also by its declaration *)
leafTip[leaf_] := Replace[Lookup[$leafTips, Key[leaf], Missing[]], Missing[] :> tracedLeafType[leaf]]

tracedLeafType[leaf : syntaxSymbol[held : HoldComplete[symbol_Symbol]]] /; Context[Unevaluated[symbol]] === "System`" :=
	Replace[tracedType[leaf], None :> If[displayedConstantQ[held], constantTypeSyntax[held], None]]
tracedLeafType[syntaxString[text_String]] /; KeyExistsQ[$displayedTypeNames, text] :=
	With[{name = $displayedTypeNames[text]}, If[displayedConstantQ[name], constantTypeSyntax[name], None]]
tracedLeafType[leaf_] := tracedType[leaf]

tracedType[piece_] := Replace[traceEntry[piece, True], {{_, type_} /; type =!= None && closedCoreQ[type] :> coreTypeSyntax[type], _ -> None}]

$displayedTypeNames = <|
	"\[DoubleStruckCapitalN]" -> HoldComplete[NonNegativeIntegers],
	"\[DoubleStruckCapitalZ]" -> HoldComplete[Integers],
	"\[DoubleStruckCapitalQ]" -> HoldComplete[Rationals],
	"\[DoubleStruckCapitalB]" -> HoldComplete[Booleans],
	"\[DoubleStruckCapitalS]\:00b9" -> HoldComplete[Circle]
|>

closedCoreQ[term_] := FreeQ[term, _metavariable | _freeVariable | _levelMetavariable | _boundVariable]

$coreTypeSyntax = <||>
coreTypeSyntax[type_] := Lookup[$coreTypeSyntax, Key[type], $coreTypeSyntax[type] = Quiet[Check[delaborate[displayEnvironment[], <||>, type], None]]]

(* Once the display is written, each part noted gets its type: a number, a string or a symbol in a tooltip, an
   application in a style named for its type, which keeps the parentheses the Wolfram Language gives the application,
   and which inspectableBoxes replaces by tooltips on its operators. A part that an operator takes in, as -1 in a sum or
   x^-1 in a product, is left as it is, so that it shows as before. *)
inspectable[display_] := If[TrueQ[$tooltipsShown], inspectableSyntax[display, None], display]

inspectableSyntax[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Style | typeTooltipped]], _], _] := syntax
inspectableSyntax[syntax : syntaxApplication[head_, arguments_List], parent_] := With[
	{
		inspected = syntaxApplication[head, Map[Function[argument, inspectableSyntax[argument, head]], arguments]],
		tip = takeOperatorTip[syntax]
	},
	If[tip === None || mergedQ[parent, syntax], inspected, operatorMarked[inspected, tip]]
]
inspectableSyntax[leaf : (_syntaxInteger | _syntaxString | _syntaxOther | _syntaxSymbol), parent_] := With[{tip = leafTip[leaf]},
	If[tip === None || mergedQ[parent, leaf], leaf, typeTooltip[leaf, tip]]
]
inspectableSyntax[other_, _] := other

mergedQ[syntaxSymbol[HoldComplete[Plus]], syntaxInteger[_Integer ? Negative] | syntaxApplication[syntaxSymbol[HoldComplete[Times]], {syntaxInteger[_Integer ? Negative], ___}]] := True
mergedQ[syntaxSymbol[HoldComplete[Times]], syntaxInteger[_Integer ? Negative] | syntaxOther[HoldComplete[_Rational]] | syntaxApplication[syntaxSymbol[HoldComplete[Power]], {_, syntaxInteger[_Integer ? Negative]}]] := True
mergedQ[syntaxSymbol[HoldComplete[Power]], syntaxInteger[_Integer ? Negative] | syntaxOther[HoldComplete[_Rational]]] := True
(* m_, _h and #1 are written with the name itself *)
mergedQ[syntaxSymbol[HoldComplete[Pattern | Blank | BlankSequence | BlankNullSequence | Optional | Slot | SlotSequence | MessageName]], _] := True
mergedQ[_, _] := False

$tipKeys = <||>
operatorMarked[syntax : syntaxApplication[head_, arguments_List], tip_] := With[{key = "TypeTheoryInspectable" <> IntegerString[Length[$tipKeys] + 1]},
	$tipKeys[key] = {tipBoxes[tip], head, Length[arguments]};
	syntaxHead[Style, {syntax, syntaxString[key]}]
]

(* the boxes of each application marked with a type, innermost first: its operators, the strings MakeBoxes puts between
   its arguments, as + and ==, or around them, as the head and brackets of f[x], each with the type on mouseover; an
   application whose boxes have another shape, as x^y, has it on the whole *)
inspectableBoxes[boxes_] := If[ $tipKeys === <||>,
	boxes,
	Replace[boxes, StyleBox[content_, key_String, ___] /; KeyExistsQ[$tipKeys, key] :> With[{tipped = operatorTooltips[content, $tipKeys[key]]}, tipped /; True], {0, Infinity}]
]

operatorTooltips[content_, {tip_, head_, arity_}] := Replace[{content, operatorTokenPositions[head, arity]}, {
	{RowBox[elements_List], {length_, positions_List}} /; Length[elements] === length :> RowBox[MapAt[Function[token, TooltipBox[token, tip]], elements, List /@ positions]],
	_ :> TooltipBox[content, tip]
}]

(* the positions of the operators in the boxes MakeBoxes gives an application of the head to placeholder arguments,
   kept for the heads of System and of the paclet, whose notation does not change *)
$operatorTokenPositions = <||>
operatorTokenPositions[syntaxSymbol[held : HoldComplete[symbol_Symbol]], arity_Integer] := If[ fixedNotationQ[symbol],
	Lookup[$operatorTokenPositions, Key[{held, arity, $displayForm}], $operatorTokenPositions[{held, arity, $displayForm}] = placeholderTokens[held, arity, $displayForm]],
	placeholderTokens[held, arity, $displayForm]
]
operatorTokenPositions[_, _] := None

SetAttributes[fixedNotationQ, HoldAllComplete]
fixedNotationQ[symbol_Symbol] := With[{context = Context[Unevaluated[symbol]]}, context === "System`" || StringStartsQ[context, "WolframInstitute`TypeTheory`"]]

placeholderTokens[HoldComplete[symbol_Symbol], arity_Integer, form_] := With[
	{placeholders = Table["TypeTheoryPlaceholder" <> IntegerString[k], {k, arity}]},
	With[{placeholderBoxes = Map[Function[placeholder, MakeBoxes[placeholder, form]], placeholders]},
		Replace[Replace[HoldComplete @@ placeholders, HoldComplete[arguments___] :> MakeBoxes[symbol[arguments], form]], {
			RowBox[elements_List] :> With[
				{positions = Flatten[Position[Map[Function[element, StringQ[element] && ! MemberQ[placeholderBoxes, element]], elements], True]]},
				If[positions === {}, None, {Length[elements], positions}]
			],
			_ -> None
		}]
	]
]

(* the declared type of a constant of the display's environment, read back once a display; None where it has none *)
constantTypeSyntax[held_HoldComplete] := Lookup[$constantTypes, Key[held], $constantTypes[held] = Replace[
	Quiet[catchKernelFailure[constantRecord[displayEnvironment[], held]]],
	{record : KeyValuePattern["Type" -> type_] :> Quiet[Check[delaborate[displayEnvironment[], <||>, type], None]], _ :> None}
]]

styled[syntax_, role_String] := With[{color = $displayColors[role]}, syntaxHead[Style, {syntax, syntaxOther[HoldComplete[color]]}]]

(* an argument written after its function, as in List A, in parentheses unless it is a name or a number *)
juxtaposed[syntax_] /; atomicDisplayQ[syntax] := syntax
juxtaposed[syntax_] := delimited["(", syntax, ")"]

(* a name, a number or a fraction, also in bold or in a color, which an operator before it takes without parentheses *)
atomicDisplayQ[syntaxSymbol[_] | syntaxString[_] | syntaxInteger[_]] := True
(* a literal fraction, its bar delimiting it *)
atomicDisplayQ[syntaxOther[HoldComplete[_literalFraction]]] := True
atomicDisplayQ[syntaxApplication[syntaxSymbol[HoldComplete[Style | typeTooltipped]], {syntax_, _}]] := atomicDisplayQ[syntax]
atomicDisplayQ[_] := False

(* A constant of the display's environment named by a symbol outside System, a type or a function alike, which a variable
   the term binds does not shadow; each name is looked up once a display. *)
symbolConstantQ[syntaxSymbol[held : HoldComplete[symbol_Symbol]]] := And[
	Context[Unevaluated[symbol]] =!= "System`",
	! KeyExistsQ[$boundSymbols, held],
	If[AssociationQ[$symbolConstants], Lookup[$symbolConstants, Key[held], $symbolConstants[held] = displayedConstantQ[held]], displayedConstantQ[held]]
]

displayedConstantQ[held_HoldComplete] := AssociationQ[Quiet[catchKernelFailure[constantRecord[displayEnvironment[], libraryKey[displayEnvironment[], held]]]]]

tupleDisplay[left_String, elements_List, right_String] := delimited[left, syntaxHead[Row, {syntaxHead[List, elements], syntaxString[", "]}], right]

(* the elements of head[a, head[b, c]]: a, b and c *)
rightNested[head_Symbol, syntaxApplication[syntaxSymbol[HoldComplete[head_]], {first_, rest_}]] := Prepend[rightNested[head, rest], first]
rightNested[_Symbol, last_] := {last}
rightNested[head_String, syntaxApplication[syntaxString[head_], {first_, rest_}]] := Prepend[rightNested[head, rest], first]
rightNested[_String, last_] := {last}

Scan[Function[pattern, With[{each = pattern}, listLiteralQ[syntax : each] := listLiteralQ[prependedRest[syntax]]]], $prependSyntaxPatterns]
listLiteralQ[syntaxString["{}"]] := True
listLiteralQ[syntaxApplication[syntaxSymbol[HoldComplete[List]], _]] := True
(* the elements give the type an ascribed empty list states *)
listLiteralQ[syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {syntaxString["{}"] | syntaxApplication[syntaxSymbol[HoldComplete[List]], {}], _}]] := True
listLiteralQ[_] := False

prependedElement[syntaxApplication[syntaxString["Prepend"], {element_, _}]] := element
prependedElement[syntaxApplication[syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {element_}], {_}]] := element
prependedElement[syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {_, element_}]] := element

prependedRest[syntaxApplication[syntaxString["Prepend"], {_, rest_}]] := rest
prependedRest[syntaxApplication[syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {_}], {rest_}]] := rest
prependedRest[syntaxApplication[syntaxSymbol[HoldComplete[Prepend]], {rest_, _}]] := rest

(* the elements of a list literal, Prepend[x][rest] being x and then the elements of rest *)
Scan[Function[pattern, With[{each = pattern}, prependedElements[syntax : each] := Prepend[prependedElements[prependedRest[syntax]], prependedElement[syntax]]]], $prependSyntaxPatterns]
prependedElements[syntaxApplication[syntaxSymbol[HoldComplete[List]], elements_List]] := elements
prependedElements[_] := {}

sequenceLiteralQ[syntaxApplication[syntaxString["sequencePrepend"], {_, rest_}]] := sequenceLiteralQ[rest]
sequenceLiteralQ[syntaxString["emptySequence"]] := True
sequenceLiteralQ[_] := False

(* a dependent sum over a function of one variable shows its binder, as ∀ does *)
displayApplication[
	syntaxSymbol[HoldComplete[DependentSum]],
	{_, syntaxApplication[syntaxSymbol[HoldComplete[RightTeeArrow]], {binder : syntaxApplication[syntaxSymbol[HoldComplete[Colon]], _], body_}]}
] := syntaxHead[NotExists, {binder, body}]

(* a subtype of a predicate of one variable shows as {x ∶ A /; p}, the condition as a pattern writes it: // is
   postfix application in the Wolfram Language *)
displayApplication[
	syntaxSymbol[HoldComplete[Subtype]],
	{syntaxApplication[syntaxSymbol[HoldComplete[RightTeeArrow]], {binder : syntaxApplication[syntaxSymbol[HoldComplete[Colon]], _], body_}]}
] := delimited["{", syntaxHead[Row, {syntaxHead[List, {binder, syntaxString[" /; "], body}]}], "}"]

(* several binders are each parenthesized, unless their brackets already delimit them *)
binderRow[{binder_}] := binder
(* a space the front end and a page drawn from it keep, which a plain one between two names is not *)
binderRow[binders_List] := syntaxHead[Row, {
	syntaxHead[List, Replace[binders, colon : syntaxApplication[syntaxSymbol[HoldComplete[Colon]], _] :> delimited["(", colon, ")"], {1}]],
	syntaxString["\[NonBreakingSpace]"]
}]

(* a chain of arrows nested to the right is shown flat: A ⇒ B ⇒ C *)
arrowChain[operator_Symbol, domains_List, syntaxApplication[syntaxSymbol[HoldComplete[operator_]], rest_List]] := syntaxHead[operator, Join[domains, rest]]
arrowChain[operator_Symbol, domains_List, codomain_] := syntaxHead[operator, Append[domains, codomain]]

universeDisplay[syntaxInteger[0]] := syntaxString["Prop"]
universeDisplay[syntaxInteger[1]] := syntaxString["Type"]
universeDisplay[syntaxInteger[n_Integer]] := sortDisplay["Type", syntaxInteger[n - 1]]
universeDisplay[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {level_, syntaxInteger[1]}]] := sortDisplay["Type", level]
universeDisplay[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {level_, syntaxInteger[n_Integer]}]] :=
	sortDisplay["Type", syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {level, syntaxInteger[n - 1]}]]
(* a maximum of successors is a successor: Type (max u v) *)
universeDisplay[syntaxApplication[syntaxSymbol[HoldComplete[Max]], levels_List]] /; AllTrue[levels, successorSyntaxQ] :=
	sortDisplay["Type", syntaxHead[Max, predecessorSyntax /@ levels]]
universeDisplay[level_] := sortDisplay["Sort", level]

successorSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {_, syntaxInteger[_Integer?Positive]}]] := True
successorSyntaxQ[syntaxInteger[_Integer?Positive]] := True
successorSyntaxQ[_] := False

predecessorSyntax[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {level_, syntaxInteger[1]}]] := level
predecessorSyntax[syntaxApplication[syntaxSymbol[HoldComplete[Plus]], {level_, syntaxInteger[n_Integer]}]] := syntaxHead[Plus, {level, syntaxInteger[n - 1]}]
predecessorSyntax[syntaxInteger[n_Integer]] := syntaxInteger[n - 1]

(* a level that is a sum or a maximum is parenthesized: Type (u + 1), Sort (max 1 u) *)
sortDisplay[keyword_String, level : syntaxApplication[syntaxSymbol[HoldComplete[Plus | Max | ImpredicativeMaximum]], _]] :=
	sortDisplay[keyword, levelArgumentDisplay[level]]
sortDisplay[keyword_String, level_] := syntaxHead[Row, {syntaxHead[List, {syntaxString[keyword], styled[level, "Level"]}], syntaxString[" "]}]

levelArgumentDisplay[level : syntaxApplication[syntaxSymbol[HoldComplete[Plus]], _]] := delimited["(", level, ")"]
levelArgumentDisplay[syntaxApplication[syntaxSymbol[HoldComplete[head : Max | ImpredicativeMaximum]], levels_List]] := delimited[
	"(",
	syntaxHead[Row, {syntaxHead[List, Prepend[levelArgumentDisplay /@ levels, syntaxString[Replace[head, {Max -> "max", ImpredicativeMaximum -> "imax"}]]]], syntaxString[" "]}],
	")"
]
levelArgumentDisplay[level_] := level


(* ::Subsection:: *)
(*Proofs*)


(* the display is interpretable: it holds the proof itself, so the cell is the proof copied, evaluated again or turned
   to InputForm; a proof by "Ring" or "LinearArithmetic" is some 300 000 characters of InputForm *)
TypeTheoryProof /: MakeBoxes[proof : TypeTheoryProof[data_Association], form : StandardForm | TraditionalForm] := With[
	{boxes = withDisplayEnvironment[data["Environment"], ToBoxes[proofPanel[data, form], form]]},
	InterpretationBox[boxes, proof]
]

proofPanel[data_, form_] := Framed[
	Column[Prepend[Function[goal, goalPanel[data, goal, form]] /@ data["Goals"], proofHeader[Length[data["Goals"]], Length[Lookup[data, "Holes", <||>]]]], Spacings -> 1.2],
	FrameStyle -> LightDarkSwitched[GrayLevel[0.8], GrayLevel[0.35]],
	RoundingRadius -> 4,
	FrameMargins -> 8
]

(* a finished proof reads as one with goals does, Proof in bold and its state in gray; a proof without holes has in
   front the check mark of Wolfram's Success, lighter on a dark background. The whole header in StandardGreen and bold
   was loud on either background. *)
proofHeader[0, 0] := Row[{$proofCheck, Style["Proof", Bold], Style[" complete", StandardGray]}]
proofHeader[0, holes_Integer] := Row[{Style["Proof", Bold], Style[" complete", StandardGray], Style[", with " <> countText[holes, "hole"], StandardOrange]}]
$proofCheck = Style["\[Checkmark] ", LightDarkSwitched[RGBColor[0.36, 0.60, 0.38], RGBColor[0.50, 0.72, 0.55]]]
proofHeader[goals_Integer, 0] := Row[{Style["Proof", Bold], Style["  " <> countText[goals, "goal"], StandardGray]}]
proofHeader[goals_Integer, holes_Integer] := Row[{Style["Proof", Bold], Style["  " <> countText[goals, "goal"], StandardGray], Style[", " <> countText[holes, "hole"], StandardOrange]}]

countText[1, noun_String] := "1 " <> noun
countText[n_Integer, noun_String] := ToString[n] <> " " <> noun <> "s"

(* a hole shows as hole, with its annotation as a tooltip, and stays the hole behind the display *)
TypeTheoryHole /: MakeBoxes[hole : TypeTheoryHole[annotation___], form : StandardForm | TraditionalForm] /; Length[{annotation}] <= 1 := With[
	{
		tooltip = Replace[{annotation}, {{} -> "\"no annotation\"", {given_} :> MakeBoxes[given, form]}],
		color = StandardOrange
	},
	InterpretationBox[TooltipBox[StyleBox["hole", FontSlant -> Italic, FontColor -> color], tooltip], hole]
]

goalPanel[data_, goal_, form_] := Replace[Quiet @ catchKernelFailure[goalDisplaySyntax[data, goal]], {
	{case_, hypotheses_List, target_} :> Block[{$goalSymbols = AssociationMap[True&, Catenate[binderSymbol /@ hypotheses]], $goalTypes = Association[Catenate[binderTyping /@ hypotheses]]}, Column[Join[
		Replace[case, {None -> {}, HoldComplete[name_] :> {Style[Row[{"case ", HoldForm[name]}], Italic, StandardGray]}}],
		Function[hypothesis, RawBoxes[typeTheoryBoxes[hypothesis, form]]] /@ hypotheses,
		{Row[{Style["\[RightTee] ", Bold], RawBoxes[typeTheoryBoxes[target, form]]}]}
	]]],
	_ :> Style["The goal " <> ToString[goal] <> " cannot be displayed.", StandardRed]
}]


(* ::Subsection:: *)
(*Declarations*)


TypeTheoryAxiom /: MakeBoxes[declaration : TypeTheoryAxiom[name_, type_, ___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[declaration, "axiom", {{toSyntax[name], toSyntax[type]}}, form]

TypeTheoryDefinition /: MakeBoxes[declaration : TypeTheoryDefinition[name_, Typed[value_, type_], options___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[declaration, definitionKeyword[Hold[options]], {{toSyntax[name], toSyntax[type], toSyntax[value]}}, form]
TypeTheoryDefinition /: MakeBoxes[declaration : TypeTheoryDefinition[name_, value_, options___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[declaration, definitionKeyword[Hold[options]], {{toSyntax[name], None, toSyntax[value]}}, form]

(* an opaque definition, an instance or a coercion is named so *)
definitionKeyword[heldOptions_Hold] := Replace[
	Select[{"Opaque", "Instance", "Coercion"}, Function[role, MemberQ[heldOptions, (Rule | RuleDelayed)[role, True]]]],
	{{} -> "definition", roles_ :> ToLowerCase[StringRiffle[roles, " "]]}
]

TypeTheoryTheorem /: MakeBoxes[declaration : TypeTheoryTheorem[name_, statement_, Except[_Rule | _RuleDelayed], ___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[declaration, "theorem", {{toSyntax[name], toSyntax[statement]}}, form]

TypeTheoryRewriteRule /: MakeBoxes[declaration : TypeTheoryRewriteRule[name_, rule_, ___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[declaration, "rewrite", {{toSyntax[name], rewriteSyntax[toSyntax[rule]]}}, form]

(* the two sides of a rewrite rule show as lhs ⟶ rhs, an arrow apart from that of function types *)
rewriteSyntax[syntaxApplication[forAll : syntaxSymbol[HoldComplete[ForAll]], {binders_, body_}]] := syntaxApplication[forAll, {binders, rewriteSyntax[body]}]
rewriteSyntax[syntaxApplication[syntaxSymbol[HoldComplete[Rule]], {left_, right_}]] := syntaxHead[LongRightArrow, {left, right}]
rewriteSyntax[syntax_] := syntax

TypeTheoryInductiveType /: MakeBoxes[declaration : TypeTheoryInductiveType[name_, type_, constructors_List, ___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[
		declaration,
		"inductive",
		Prepend[
			Cases[Unevaluated[constructors], (Rule | RuleDelayed)[constructor_, constructorType_] :> {toSyntax[constructor], toSyntax[constructorType]}],
			{toSyntax[name], toSyntax[type]}
		],
		form
	]

(* mutually inductive types: each type on a line of its own, then the constructors of all of them *)
TypeTheoryInductiveType /: MakeBoxes[declaration : TypeTheoryInductiveType[types : {(_Rule | _RuleDelayed) ..}, constructors_List, ___], form : StandardForm | TraditionalForm] :=
	declarationBoxes[
		declaration,
		"inductive",
		Cases[Unevaluated[types], (Rule | RuleDelayed)[name_, type_] :> {toSyntax[name], toSyntax[type]}],
		Cases[Unevaluated[constructors], (Rule | RuleDelayed)[constructor_, constructorType_] :> {toSyntax[constructor], toSyntax[constructorType]}],
		form
	]

(* the keyword, then name : type (:= value), with each constructor of an inductive type on a line of its own. Each line is
   a row of boxes, which breaks where the window ends, as a long value needs; a grid would keep it on one line *)
declarationBoxes[declaration_, keyword_String, {first_, constructors___}, form_] := declarationBoxes[declaration, keyword, {first}, {constructors}, form]

declarationBoxes[declaration_, keyword_String, headings_List, constructors_List, form_] := With[
	{
		boxes = RowBox[Riffle[
			Function[row, RowBox[Riffle[row, " "]]] /@ inDeclarationEnvironment[declaration, Join[
				Function[heading, Join[{StyleBox[keyword, FontWeight -> Bold, FontColor -> StandardBlue]}, declarationRow[heading, form]]] /@ headings,
				Function[constructor, Join[{"  |"}, declarationRow[constructor, form]]] /@ constructors
			]],
			"\n"
		]]
	},
	InterpretationBox[boxes, declaration]
]

(* A declaration has no environment of its own, so it shows in the default one; one that TypeTheoryFormalize made shows in
   the environment it was made for, so that its constants are bold and have their types on mouseover. The table only
   decides a display. *)
$declarationEnvironments = <||>

rememberDisplayEnvironment[declarations_List, environment_] := (
	Scan[Function[declaration, $declarationEnvironments[Hash[declaration]] = environment], declarations];
	declarations
)
rememberDisplayEnvironment[declaration : _TypeTheoryDefinition | _TypeTheoryTheorem | _TypeTheoryAxiom | _TypeTheoryInductiveType | _TypeTheoryRewriteRule, environment_] :=
	First[rememberDisplayEnvironment[{declaration}, environment]]
rememberDisplayEnvironment[other_, _] := other

(* the environment a declaration was read from or made for, or None *)
declarationEnvironment[declaration_] := Lookup[$declarationEnvironments, Hash[declaration], None]

SetAttributes[inDeclarationEnvironment, HoldRest]
inDeclarationEnvironment[declaration_, rows_] := Replace[Lookup[$declarationEnvironments, Hash[declaration], None], {
	None :> rows,
	environment_ :> withDisplayEnvironment[environment, rows]
}]

declarationRow[{name_, type_}, form_] := {nameBoxes[name, form], ":", typeTheoryBoxes[type, form]}
declarationRow[{name_, None, value_}, form_] := {nameBoxes[name, form], ":=", typeTheoryBoxes[value, form]}
declarationRow[{name_, type_, value_}, form_] := {nameBoxes[name, form], ":", RowBox[{typeTheoryBoxes[type, form], " := ", typeTheoryBoxes[value, form]}]}

(* a declared name shows as itself: the constructor "zero" is not shown as 0 where it is declared *)
nameBoxes[name_, form_] := Block[{$displayedNaturalNumbers = <||>}, typeTheoryBoxes[name, form]]


(* ::Subsection:: *)
(*Proof trees*)


TypeTheoryProofTree /: MakeBoxes[tree : TypeTheoryProofTree[_String, _, _List], form : StandardForm | TraditionalForm] :=
	InterpretationBox[#, tree] & [derivationBoxes[tree, form]]

$ruleLabels = <|
	"ImpliesIntro" -> "\[RightArrow]I", "ImpliesElim" -> "\[RightArrow]E", "AndIntro" -> "\[And]I", "AndElim" -> "\[And]E",
	"OrIntro" -> "\[Or]I", "OrElim" -> "\[Or]E", "FalseElim" -> "\[UpTee]E",
	"ForAllIntro" -> "\[ForAll]I", "ForAllElim" -> "\[ForAll]E", "ExistsElim" -> "\[Exists]E", "EqualElim" -> "=E"
|>

derivationBoxes[TypeTheoryProofTree["Assumption", claim_, {}], form_] := MakeBoxes[claim, form]
(* the script level is held, so that a deep derivation keeps one size; an inference's bar is never broken over lines,
   as the front end breaks a fraction wider than its line, into (1/claim) premises, where a reference page's margin
   leaves a wide derivation too little room *)
derivationBoxes[TypeTheoryProofTree[rule_String, claim_, premises_List], form_] := RowBox[{
	StyleBox[
		FractionBox[
			If[premises === {}, "", RowBox[Riffle[Map[Function[premise, derivationBoxes[premise, form]], premises], "\[ThickSpace]\[ThickSpace]\[ThickSpace]"]]],
			MakeBoxes[claim, form],
			MultilineFunction -> None
		],
		ScriptLevel -> 0,
		AllowScriptLevelChange -> False
	],
	StyleBox[Lookup[$ruleLabels, rule, rule], FontSize -> 10]
}]


(* ::Subsection:: *)
(*Summary boxes of environments and rules*)


(* an environment's summary: its counts of constants by kind, its natural numbers and its rules; outside Checking/,
   since showing an environment decides nothing *)
TypeTheoryEnvironment /: MakeBoxes[environment : TypeTheoryEnvironment[store_Symbol], format : StandardForm] /; environmentQ[environment] := With[
	{count = environmentCount[environment], kindCounts = environmentKindCounts[environment], naturalNumbers = store["NaturalNumbers"]},
	BoxForm`ArrangeSummaryBox[
		TypeTheoryEnvironment,
		environment,
		None,
		{
			BoxForm`SummaryItem[{"Constants: ", count}],
			BoxForm`SummaryItem[{"Theorems: ", Lookup[kindCounts, "Theorem", 0]}]
		},
		{
			BoxForm`SummaryItem[{"Inductive types: ", Lookup[kindCounts, "InductiveType", 0]}],
			BoxForm`SummaryItem[{"Axioms: ", Lookup[kindCounts, "Axiom", 0]}],
			BoxForm`SummaryItem[{"Natural numbers: ", If[naturalNumbers === None, "none", HoldForm @@ naturalNumbers["Type"]]}],
			BoxForm`SummaryItem[{"Rules: ", First[store["Rules"]]["Name"]}]
		},
		format,
		"Interpretable" -> Automatic
	]
]

(* rules' summary: their name and settings *)
TypeTheoryRules /: MakeBoxes[rules : TypeTheoryRules[settings_Association], format : StandardForm | TraditionalForm] /; rulesQ[rules] :=
	BoxForm`ArrangeSummaryBox[
		TypeTheoryRules,
		rules,
		None,
		{BoxForm`SummaryItem[{"Name: ", settings["Name"]}]},
		{
			BoxForm`SummaryItem[{"Prop: ", settings["Prop"]}],
			BoxForm`SummaryItem[{"Rewrite rules: ", settings["RewriteRules"]}],
			BoxForm`SummaryItem[{"Quotients: ", settings["Quotients"]}],
			BoxForm`SummaryItem[{"Quantities: ", settings["Quantities"]}],
			BoxForm`SummaryItem[{"Cubical: ", settings["Cubical"]}]
		},
		format,
		"Interpretable" -> Automatic
	]
