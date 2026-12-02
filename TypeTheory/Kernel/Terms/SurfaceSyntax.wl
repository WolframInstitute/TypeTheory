(* ::Package:: *)

(*
Surface terms: the type theory written with built-in symbols, and its conversion to and from core terms.

A surface term is an ordinary Wolfram Language expression, kept unevaluated:

	Function[{Typed[x, A], ...}, b]                   a function
	ForAll[{Typed[x, A], ...}, B]                     a dependent function type, or a universal statement
	Implies[A, B], TypeSpecifier[{A, ...} -> B]       a function type whose result does not depend on the argument;
	A -> B, {A, ...} -> B                             the same, written as a rule
	TypedImplicit[x, A]                               an implicit binder, the same as Annotation[Typed[x, A], "Implicit"]
	Annotation[Typed[x, A], kind]                     a binder of kind "StrictImplicit" or "InstanceImplicit"
	Typed[x, A, q], TypedImplicit[x, A, q]            a binder of quantity q, 0, 1 or Infinity, under rules with quantities
	Exists[{Typed[x, A]}, p]                          Exists applied to Function[{Typed[x, A]}, p]
	Typed[e, A]                                       e, checked against A
	With[{x = v}, b]                                  b with x standing for v
	RightTee[{Typed[x, A], ...}, B]                   the same as ForAll: a goal, its hypotheses and its conclusion
	TypeUniverse[level]                               Sort level: TypeUniverse[0] is Prop, TypeUniverse[1] is Type
	f[a, b]                                           application, curried
	Subscript[c, level, ...]                          the constant c at explicit universe levels
	n                                                 a natural number literal

Every other symbol is a bound variable or a declared constant; the prelude's constants include the
built-in symbols True, False, Not, And, Or, Equal, Exists, NonNegativeIntegers and Plus, so a term reads
like ordinary mathematics. Plus and Times are Flat, so a sum of more than two terms is read as a left
fold.

TypeTheoryTerm[term, environment] holds a surface term (it has the HoldFirst attribute), so built-in
functions never evaluate it: ForAll[Typed[x, A], B] on its own evaluates to B, because a quantifier whose
variable does not occur is dropped. The environment, evaluated, says where its constants come from.

Two more forms make a term exact, as LeanLink and Normal[environment] need:

	Construct[f, a, b]                                f applied to a and b with no implicit arguments filled in
	t[[i]]                                            field i of t, of a structure type

A field is also read by its name, t["name"] or t[["name"]], the name of its binder in the structure's constructor:
s["element"] and s["proof"] of a subtype. The element of a subtype has a second name, that of its predicate's
variable: n["integer"] where n is of the type Subtype[integer |-> ...]. Names are how a term is written and shown,
never part of it: the term is the field by its index, and a field whose binder has no name, or shares its name with
another field, is read and shown by its index. A field's own name comes before a predicate's variable of that name.

Held terms are turned into syntax trees first, so the rest of the code never risks evaluating them:

	syntaxSymbol[HoldComplete[symbol]]
	syntaxInteger[n], syntaxString[text], syntaxOther[HoldComplete[expr]]
	syntaxApplication[headSyntax, {argumentSyntax, ...}]

Delaboration turns a core term back into a syntax tree, opening each binder with a fresh free variable
and naming it with its binder's name, or a numbered variant of that name, as a1, when a variable in
scope already shows it; a binder with no name is called x. For display it drops
implicit arguments; with $exactReadBack it writes every argument, using Construct where an implicit one
would otherwise be filled in again, and every universe level with Subscript, so the term elaborates back
to itself.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryTerm]
PackageExported[TypeUniverse]
PackageExported[ImpredicativeMaximum]
PackageExported[InductiveRecursor]
PackageExported[TypedImplicit]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[syntaxSymbol]
PackageScoped[syntaxInteger]
PackageScoped[syntaxString]
PackageScoped[syntaxOther]
PackageScoped[syntaxApplication]
PackageScoped[toSyntax]
PackageScoped[heldFromSyntax]
PackageScoped[syntaxHead]
PackageScoped[listElements]
PackageScoped[delaborate]
PackageScoped[displayCoreTerm]
PackageScoped[$displayNodeLimit]
PackageScoped[treeWithinQ]
PackageScoped[treeChildren]
PackageScoped[displayOrTerm]
PackageScoped[coreToTypeTheoryTerm]
PackageScoped[$readBackRecords]
PackageScoped[shownRecord]
PackageScoped[slotFunctions]
PackageScoped[$exactReadBack]
PackageScoped[$fieldTelescope]
PackageScoped[$expectedTypeKnown]
PackageScoped[$topExpectedType]
PackageScoped[nameSyntax]
PackageScoped[displayedName]
PackageScoped[structurePartNames]
PackageScoped[namedPartIndex]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryTerm::usage = "TypeTheoryTerm[term, environment] represents a term of the type theory in the TypeTheoryEnvironment environment, \
written with built-in symbols such as Function, Typed, ForAll, Implies, Equal and Plus, and kept unevaluated.\n\
TypeTheoryTerm[term, \"name\"] is a term in the library environment TypeTheoryEnvironment[\"name\"], as TypeTheoryTerm[MatchFirst[MatchValue[3]], \"WolframLanguage\"].\n\
TypeTheoryTerm[term] is a term in the default environment, $TypeTheoryEnvironment: the prelude, unless SetTypeTheoryEnvironment set another. A term held in a symbol and read in another environment keeps the meaning of the constants of its own.\n\
TypeTheoryType[TypeTheoryTerm[term, environment]] gives its type."
TypeUniverse::usage = "TypeUniverse[level] is the universe at level: TypeUniverse[0] is Prop, the universe of propositions, and TypeUniverse[1] is \
Type. level is a non-negative integer, a universe parameter, level + k, Max[level1, level2] or ImpredicativeMaximum[level1, level2]."
ImpredicativeMaximum::usage = "ImpredicativeMaximum[level1, level2] is the universe level 0 when level2 is 0 and Max[level1, level2] otherwise: the \
level of a function type from TypeUniverse[level1] to TypeUniverse[level2]."
InductiveRecursor::usage = "InductiveRecursor[type] is the recursor of the inductive type type, generated when the type is declared. Its arguments \
are the type's parameters (implicit), a motive, one minor premise per constructor, the indices (implicit) and the major premise."
TypedImplicit::usage = "TypedImplicit[x, type] is an implicit binder: a variable x of type type that is found from the other arguments rather than \
written. It is the same as Annotation[Typed[x, type], \"Implicit\"]."

syntaxSymbol::usage = "syntaxSymbol[HoldComplete[symbol]] is a symbol in a syntax tree."
syntaxInteger::usage = "syntaxInteger[n] is an integer in a syntax tree."
syntaxString::usage = "syntaxString[text] is a string in a syntax tree."
syntaxOther::usage = "syntaxOther[HoldComplete[expr]] is any other atom in a syntax tree."
syntaxApplication::usage = "syntaxApplication[head, {argument, ...}] is a compound expression in a syntax tree."
toSyntax::usage = "toSyntax[expr] gives the syntax tree of expr without evaluating it."
heldFromSyntax::usage = "heldFromSyntax[syntax] gives HoldComplete[expr] for the expression syntax describes."
syntaxHead::usage = "syntaxHead[symbol, {argument, ...}] gives the syntax tree of symbol applied to the argument syntax trees."
listElements::usage = "listElements[syntax] gives the elements of the syntax tree of a list, or {syntax} for any other syntax tree."
slotFunctions::usage = "slotFunctions[syntax] writes each function of the syntax tree whose binders are the slots #1, ..., #n as the pure function body &."
delaborate::usage = "delaborate[environment, context, term] gives a syntax tree for the core term in the local context."
displayCoreTerm::usage = "displayCoreTerm[environment, context, term] gives the core term as a TypeTheoryTerm, or the core term itself if it cannot be displayed, or a Skeleton if as a tree it has more than $displayNodeLimit nodes."
$displayNodeLimit::usage = "$displayNodeLimit is the most nodes, counted as a tree, of a core term that displayCoreTerm reads back."
treeWithinQ::usage = "treeWithinQ[term, limit] gives True if the term has at most limit nodes counted as a tree, counting no further than the limit."
treeChildren::usage = "treeChildren[node] gives the parts of a node of a core term as a list, none of an atom or of a held expression."
displayOrTerm::usage = "displayOrTerm[display, term] gives the display if it is a TypeTheoryTerm, and the term otherwise."
coreToTypeTheoryTerm::usage = "coreToTypeTheoryTerm[environment, context, term] gives the core term as a TypeTheoryTerm in environment."
$readBackRecords::usage = "$readBackRecords associates {environment, HoldComplete[expression]} of a term read back from a core term, where a display may show the types of its parts, with the part of the core term and the local context each node of its syntax came from."
shownRecord::usage = "shownRecord[{environment, HoldComplete[expression]}] gives the part of the core term and its local context that each node of the display of a term read back came from, keyed by the nodes as the display shows them, or None where the term has no record."
$exactReadBack::usage = "$exactReadBack is True while core terms are read back exactly, with every argument and universe level written out."
$fieldTelescope::usage = "$fieldTelescope is True while the type of a constructor is read back exactly for its declaration, as Normal reads it, along its binders and not inside their types: a field that the rest of the type does not mention keeps its name, as a binder, where an arrow would drop it."
$expectedTypeKnown::usage = "$expectedTypeKnown is True while a core term is read back in a position where elaboration supplies a known expected type, so implicit arguments determined by the result type alone may be omitted."
$topExpectedType::usage = "$topExpectedType, when not None, is a concise core type to ascribe at the outermost display application instead of delaborating its unfolded result type."
nameSyntax::usage = "nameSyntax[HoldComplete[name]] gives the syntax tree of a binder or constant name, a symbol or a string."
displayedName::usage = "displayedName[HoldComplete[name]] gives the name a symbol or string shows as, without its context."
structurePartNames::usage = "structurePartNames[environment, HoldComplete[structure]] gives the names of the fields of a structure in order, each the name of its binder in the constructor, or None for a field whose binder has no name or shares it with another field."
namedPartIndex::usage = "namedPartIndex[environment, context, HoldComplete[structure], type, name] gives the index, from 1, of the field of the structure that name names for a term of the type, or None: a field of that name, or else the element of a subtype whose predicate's variable has that name."


(* ::Section:: *)
(*Function Definitions*)


SetAttributes[TypeTheoryTerm, HoldFirst]
(* a sequence, Sequence[a, b], is a term, not the arguments a and b *)
SetAttributes[TypeTheoryTerm, SequenceHold]

(* a term in a library environment given by its name, TypeTheoryTerm[term, "WolframLanguage"], keeps the name, which the
   functions that take the term read as the environment: no rule rewrites the term, as one would see a term written
   Unevaluated[a, b] with its wrapper stripped; a term in an environment that failed, or under a name of none, is that
   failure *)
TypeTheoryTerm[_, name_String] /; ! MemberQ[$environmentNames, name] := TypeTheoryEnvironment[name]
TypeTheoryTerm[_, failure_Failure] := failure

(* A term copied from documentation keeps each symbol of a paclet as PacletSymbol[paclet, name], where paclet may be
   the documentation's guard If[PacletFind[...] === {}, PacletInstall[...], "Publisher/Paclet"] and name a full name:
   the term stores the symbol it names instead, as elaboration reads it, so that it shows and compares as the term
   written with the symbol. Neither the guard nor the symbols evaluate. *)
TypeTheoryTerm[term_, rest___] /; ! FreeQ[Unevaluated[term], HoldPattern[PacletSymbol[_, _String]]] && resolvedPacletSymbolsQ[HoldComplete[term]] :=
	Replace[withPacletSymbolsResolved[HoldComplete[term]], HoldComplete[resolved_] :> TypeTheoryTerm[resolved, rest]]

$exactReadBack = False

$fieldTelescope = False

$expectedTypeKnown = False

$topExpectedType = None


(* ::Subsection:: *)
(*Syntax trees*)


SetAttributes[toSyntax, HoldAllComplete]
toSyntax[TypeTheoryTerm[term_, ___]] := toSyntax[term]
(* atoms only: a pattern of a head, as _Symbol, also matches an expression of that head, as Symbol[] *)
toSyntax[symbol_Symbol] /; AtomQ[Unevaluated[symbol]] := syntaxSymbol[HoldComplete[symbol]]
toSyntax[n_Integer] /; AtomQ[Unevaluated[n]] := syntaxInteger[n]
toSyntax[Rational[numerator_, denominator_]] := syntaxHead[Times, {syntaxInteger[numerator], syntaxHead[Power, {syntaxInteger[denominator], syntaxInteger[-1]}]}]
toSyntax[text_String] /; AtomQ[Unevaluated[text]] := syntaxString[text]
(* a symbol of a paclet as documentation copies it, PacletSymbol[paclet, name], is the symbol it names, in the paclet's
   primary context unless the name has a context of its own; nothing is loaded or evaluated to find it *)
toSyntax[reference : HoldPattern[PacletSymbol[paclet_, name_String]]] := Replace[pacletSymbol[paclet, name], {
	HoldComplete[symbol_Symbol] :> syntaxSymbol[HoldComplete[symbol]],
	_ :> syntaxOther[HoldComplete[reference]]
}]
toSyntax[head_[arguments___]] := syntaxApplication[toSyntax[head], toSyntax /@ Unevaluated[{arguments}]]
toSyntax[other_] := syntaxOther[HoldComplete[other]]

(* the paclet symbols of a held term that name a symbol, as pairs {HoldComplete[PacletSymbol[...]], HoldComplete[symbol]};
   each is read held, and every pattern for one too, since PacletSymbol evaluates, even in a pattern *)
pacletSymbolPairs[held_HoldComplete] := Cases[
	DeleteDuplicates[Cases[held, reference : HoldPattern[PacletSymbol[_, _String]] :> HoldComplete[reference], {0, Infinity}, Heads -> True]],
	HoldComplete[reference : HoldPattern[PacletSymbol[paclet_, name_]]] :> With[{symbol = pacletSymbol[paclet, name]}, {HoldComplete[reference], symbol} /; MatchQ[symbol, HoldComplete[_Symbol]]]
]

resolvedPacletSymbolsQ[held_HoldComplete] := pacletSymbolPairs[held] =!= {}

withPacletSymbolsResolved[held_HoldComplete] := With[{pairs = pacletSymbolPairs[held]},
	Replace[Join @@ (Last /@ pairs), HoldComplete[symbols___] :> Block[{symbols},
		ReplaceAll[held, Replace[pairs, {HoldComplete[reference_], HoldComplete[symbol_]} :> (HoldPattern[reference] -> symbol), {1}]]
	]]
]

(* the paclet is held: the documentation's guard would install the paclet, and a full name needs no paclet at all *)
SetAttributes[pacletSymbol, HoldFirst]
pacletSymbol[_, name_String] /; StringContainsQ[name, "`"] := ToExpression[name, InputForm, HoldComplete]
pacletSymbol[If[_, _, paclet_String], name_String] := pacletSymbol[paclet, name]
pacletSymbol[paclet_String, name_String] := Replace[
	Replace[First[PacletFind[paclet], None], {found_PacletObject :> found["PrimaryContext"], _ -> None}],
	{context_String :> ToExpression[context <> name, InputForm, HoldComplete], _ -> None}
]
pacletSymbol[_, _] := None

heldFromSyntax[syntaxSymbol[held_HoldComplete]] := held
heldFromSyntax[syntaxInteger[n_]] := HoldComplete[n]
heldFromSyntax[syntaxString[text_]] := HoldComplete[text]
heldFromSyntax[syntaxOther[held_HoldComplete]] := held
heldFromSyntax[syntaxApplication[head_, arguments_List]] := joinHeld[heldFromSyntax[head], heldFromSyntax /@ arguments]

joinHeld[HoldComplete[head_], {}] := HoldComplete[head[]]
joinHeld[HoldComplete[head_], heldArguments_List] := Replace[
	Join[HoldComplete[head], Join @@ heldArguments],
	HoldComplete[function_, arguments___] :> HoldComplete[function[arguments]]
]

SetAttributes[syntaxHead, HoldFirst]
syntaxHead[symbol_Symbol, arguments_List] := syntaxApplication[syntaxSymbol[HoldComplete[symbol]], arguments]

listElements[syntaxApplication[syntaxSymbol[HoldComplete[List]], elements_List]] := elements
listElements[single_] := {single}


(* ::Subsection:: *)
(*Delaboration*)


(* Where a display may show the types of a term's parts (tooltipsWanted), the term read back keeps what each node of
   its syntax was delaborated from, a part of the core term and its local context ($readBackRecords): the display types
   those parts by the kernel's inference instead of elaborating the term again (Formatting.wl, readBackTrace). *)
coreToTypeTheoryTerm[environment_, context_, term_] := Block[{$readableEnvironment = environment}, If[ TrueQ[tooltipsWanted[]],
	Block[{$delaborationRecord = <||>},
		With[{held = heldFromSyntax[readableSyntax[delaborate[environment, context, term]]]},
			rememberReadBack[environment, held, $delaborationRecord];
			TypeTheoryTerm @@ Append[held, environment]
		]
	],
	TypeTheoryTerm @@ Append[heldFromSyntax[readableSyntax[delaborate[environment, context, term]]], environment]
]]

(* the record as delaboration made it, of the most recent terms only, so that it never outgrows a session's displays; a
   display reads it once by the nodes it shows (shownRecord), as many terms read back are never shown *)
$readBackRecords = <||>
$readBackRecordLimit = 1024

(* a term read back again is the most recent again: its record is taken out and put at the end, where setting it in
   place left it among the oldest, to go with them the next time the records were full *)
rememberReadBack[environment_, held_HoldComplete, record_Association] := With[{key = {environment, held}},
	If[KeyExistsQ[$readBackRecords, key], KeyDropFrom[$readBackRecords, {key}]];
	If[Length[$readBackRecords] >= $readBackRecordLimit, $readBackRecords = Drop[$readBackRecords, Floor[$readBackRecordLimit / 2]]];
	$readBackRecords[key] = delaborationRecord[record]
]

(* the record keyed by the nodes as the display reads them back from the held expression, a node shown for two parts
   that differ left out *)
shownRecord[key_] := Replace[Lookup[$readBackRecords, Key[key], None], {
	delaborationRecord[record_] :> ($readBackRecords[key] = Map[First, Select[
		KeyDrop[GroupBy[KeyValueMap[Function[{syntax, parts}, shownNode[syntax] -> parts], record], First -> Last, Catenate], $Failed],
		Function[parts, Length[DeleteDuplicates[recordedPart /@ parts]] == 1]
	]]),
	shown_Association :> shown,
	_ -> None
}]

shownNode[syntax_] := Quiet[Check[toSyntax @@ heldFromSyntax[readableSyntax[syntax]], $Failed]]

(* a part with each of its free variables named by its name and type, so that the same part met under more binders, or
   under another opening of binders of the same names, is one; the rules are made first, as core terms hold their parts *)
recordedPart[{term_, context_}] := ReplaceAll[term, KeyValueMap[Function[{id, entry}, freeVariable[id] -> {Lookup[entry, "Name", id], Lookup[entry, "Type", None]}], context]]

(* a term read back as it is written: a list literal {a, b}, any other list Prepend[l, x] in the order of the Wolfram
   Language, a string as its text, and an expression of the Wolfram Language quoted, Unevaluated[e], which keeps its type *)
readableSyntax[syntax : syntaxApplication[syntaxString["Prepend"], {_, _}]] /; literalListSyntaxQ[syntax] := syntaxHead[List, readableSyntax /@ literalListElements[syntax]]
readableSyntax[syntaxApplication[syntaxString["Prepend"], {element_, rest_}]] := syntaxHead[Prepend, {readableSyntax[rest], readableSyntax[element]}]
readableSyntax[syntaxString["{}"]] := syntaxHead[List, {}]
(* a string whose text names a constant of the environment it is read back in, as "zero", is ascribed Strings, which reads
   back as the string and not as the constant *)
readableSyntax[syntax : syntaxApplication[syntaxString["string"], {_}]] /; StringQ[stringOfSyntax[syntax]] := With[{text = stringOfSyntax[syntax]},
	If[ environmentQ[$readableEnvironment] && constantDeclaredQ[$readableEnvironment, HoldComplete[text]],
		syntaxHead[Typed, {syntaxString[text], syntaxSymbol[HoldComplete[Strings]]}],
		syntaxString[text]
	]
]
readableSyntax[syntax : syntaxApplication[syntaxString["Construct"], _]] /; expressionOfSyntax[syntax] =!= None := syntaxHead[Unevaluated, {expressionOfSyntax[syntax]}]
readableSyntax[syntax : syntaxApplication[syntaxString["atom"], _]] /; expressionOfSyntax[syntax] =!= None := syntaxHead[Unevaluated, {expressionOfSyntax[syntax]}]
readableSyntax[syntaxApplication[syntaxString["Construct"], {head_, sequence_}]] := syntaxHead[Construct, Prepend[readablePiece /@ constructedPieces[sequence], readableSyntax[head]]]
(* an argument of Construct, or a sequence of them spliced in: the elements of a list as Sequence @@ l *)
readablePiece[syntaxApplication[syntaxString["sequenceOfList"], {list_}]] := syntaxHead[Apply, {syntaxSymbol[HoldComplete[Sequence]], readableSyntax[list]}]
readablePiece[piece_] := readableSyntax[piece]
readableSyntax[syntaxString["Construct"]] := syntaxSymbol[HoldComplete[Construct]]
readableSyntax[syntaxApplication[syntaxString["failure"], arguments_List]] := syntaxApplication[syntaxSymbol[HoldComplete[Failure]], readableSyntax /@ arguments]
readableSyntax[syntaxApplication[syntaxString["missing"], {reason_, details_}]] := syntaxHead[Missing, Prepend[readablePiece /@ sequencePieces[details], readableSyntax[reason]]]
(* an association of a list of pairs written out as <|k -> v, ...|>, which reads back as the same association *)
readableSyntax[syntaxApplication[syntaxString["association"], {pairs_}]] /; associationPairsQ[pairs] :=
	syntaxHead[Association, Function[pair, syntaxHead[Rule, readableSyntax /@ Last[pair]]] /@ prependedElements[pairs]]
(* and an association a key is put in, written with that key last, which reads back as the same insertions *)
readableSyntax[syntaxApplication[syntaxString["associationInsert"], {association_, key_, value_}]] := Replace[readableSyntax[association], {
	syntaxApplication[syntaxSymbol[HoldComplete[Association]], rules_List] :> syntaxHead[Association, Append[rules, syntaxHead[Rule, {readableSyntax[key], readableSyntax[value]}]]],
	other_ :> syntaxApplication[syntaxString["associationInsert"], {other, readableSyntax[key], readableSyntax[value]}]
}]
(* a sequence as it is written, Unevaluated[a, b, ...], and its type, A... *)
readableSyntax[syntaxString["emptySequenceOf"]] := syntaxHead[Unevaluated, {}]
readableSyntax[syntax : syntaxApplication[syntaxString["sequenceOfPrepend"], {_, _}]] := syntaxHead[Unevaluated, readableSyntax /@ sequencePieces[syntax]]
readableSyntax[syntax : syntaxApplication[syntaxString["sequenceOfJoin"], {_, _}]] := syntaxHead[Unevaluated, readableSyntax /@ sequencePieces[syntax]]
readableSyntax[syntaxApplication[syntaxString["listOfSequence"], {sequence_}]] := syntaxHead[List, readablePiece /@ sequencePieces[sequence]]
readableSyntax[syntaxApplication[syntaxString["sequenceOfList"], {list_}]] := syntaxHead[Apply, {syntaxSymbol[HoldComplete[Unevaluated]], readableSyntax[list]}]
readableSyntax[syntaxApplication[syntaxString["sequenceOf"], {element_}]] := syntaxHead[RepeatedNull, {readableSyntax[element]}]
(* a function whose binders are the slots #1, ..., #n, as a pure function of slots is elaborated, reads as one *)
readableSyntax[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Function]], {_syntaxApplication, _}]] /; slotFunction[syntax] =!= syntax :=
	slotFunction[syntaxHead[Function, {First[Last[syntax]], readableSyntax[Last[Last[syntax]]]}]]
readableSyntax[syntaxApplication[head_, arguments_List]] := syntaxApplication[readableSyntax[head], readableSyntax /@ arguments]

(* the functions of a syntax tree whose binders are the slots #1, ..., #n written as pure functions, body &, from the inside
   out, where no function inside binds a slot's name *)
slotFunctions[syntaxApplication[head_, arguments_List]] := slotFunction[syntaxApplication[slotFunctions[head], slotFunctions /@ arguments]]
slotFunctions[syntax_] := syntax

slotFunction[syntax : syntaxApplication[syntaxSymbol[HoldComplete[Function]], {syntaxApplication[syntaxSymbol[HoldComplete[List]], binders_List], body_}]] /;
	slotBindersQ[binders] && FreeQ[body, syntaxApplication[syntaxSymbol[HoldComplete[Function]], {inner_, _}] /; ! FreeQ[inner, syntaxString[_String?slotNameQ]]] :=
	With[{arity = Length[binders]},
		syntaxHead[Function, {body /. syntaxString[name_String /; slotNameQ[name] && slotIndex[name] <= arity] :> syntaxHead[Slot, {syntaxInteger[slotIndex[name]]}]}]
	]
slotFunction[syntax_] := syntax

slotNameQ[name_String] := StringMatchQ[name, "#" ~~ DigitCharacter ..]
slotNameQ[_] := False
slotIndex[name_String] := FromDigits[StringDrop[name, 1]]
slotBindersQ[binders_List] := binders =!= {} && And @@ MapIndexed[
	Function[{binder, index}, MatchQ[binder, syntaxString[name_] | syntaxApplication[syntaxSymbol[HoldComplete[Typed]], {syntaxString[name_], _}] /; name === "#" <> IntegerString[First[index]]]],
	binders
]
readableSyntax[syntax_] := syntax

(* A term is read back for a message only if it is a tree of at most $displayNodeLimit nodes: a term shared as a graph
   of few nodes may be a tree of very many, as a forged definition whose value doubles forty times is, and reading it
   back would hold up its refusal for as long as the tree is large. The function keeps no rule or Function around the
   term, whose substitution would walk it as a tree too. *)
$displayNodeLimit = 100000

displayCoreTerm[environment_, context_, term_] := If[ treeWithinQ[term, $displayNodeLimit],
	displayOrTerm[Quiet[catchKernelFailure[coreToTypeTheoryTerm[environment, context, term]]], term],
	Skeleton[StringJoin["a term of more than ", IntegerString[$displayNodeLimit], " nodes"]]
]

displayOrTerm[display_TypeTheoryTerm, _] := display
displayOrTerm[_, term_] := term

(* the nodes are counted a level at a time, so that a term of very many takes no longer than the limit to count; in a
   Block, whose names are not renamed in the term as a Module's would be *)
treeWithinQ[term_, limit_Integer] := Block[{treeLevelNodes = {term}, treeNodeCount = 1},
	While[Length[treeLevelNodes] > 0 && treeNodeCount <= limit,
		treeLevelNodes = Catenate[Map[treeChildren, treeLevelNodes]];
		treeNodeCount += Length[treeLevelNodes]
	];
	treeNodeCount <= limit
]

(* a held name or expression is one node, whose parts are not taken out, where they would evaluate *)
treeChildren[_HoldComplete | _HoldForm | _Hold] := {}
treeChildren[node_] := If[ AtomQ[node], {}, List @@ node]


(* while a term is read back to be shown with the types of its parts, each node of the syntax is noted with the part of
   the core term it came from and that part's local context *)
$delaborationRecord = None
(* the environment a term is read back in, whose constants a string read back must not be taken for *)
$readableEnvironment = None
delaborate[environment_, context_, term_] := With[{syntax = delaborateCases[environment, context, term]},
	If[AssociationQ[$delaborationRecord], $delaborationRecord[syntax] = Append[Lookup[$delaborationRecord, Key[syntax], {}], {term, context}]];
	syntax
]

delaborateCases[environment_, context_, term_] := Replace[term, {
	freeVariable[id_] :> nameSyntax[Lookup[Lookup[context, id, <||>], "Name", HoldComplete[x]]],
	boundVariable[index_] :> syntaxHead[Placeholder, {syntaxString["bound " <> ToString[index]]}],
	metavariable[id_] :> syntaxHead[Placeholder, {syntaxString["?" <> ToString[id]]}],
	universeSort[level_] :> syntaxHead[TypeUniverse, {levelSyntax[level]}],
	naturalLiteral[n_] :> syntaxInteger[n],
	projection[structure_, index_, structureTerm_] :> partSyntax[environment, context, structure, index, structureTerm],
	localDefinition[name_, type_, value_, body_] :> delaborate[environment, context, instantiateBoundVariable[body, value]],
	lambdaAbstraction[___] :> delaborateBinders[environment, context, term, lambdaAbstraction, Function],
	dependentFunctionType[_, domain_, codomain_, "Explicit"] /; ! boundVariableOccursQ[codomain, 0] && ! namedFieldQ[term] :>
		delaborateArrow[environment, context, domain, codomain],
	dependentFunctionType[___] :> delaborateBinders[environment, context, term, dependentFunctionType, ForAll],
	(* a hole of a theorem applied to the variables in scope reads back as the TypeTheoryHole it was written as *)
	_application | _constantReference /; holeOfContextQ[environment, context, term] :> holeSyntax[environment, First[applicationSpine[term]]],
	_application | _constantReference :> sequenceTypeSyntax[delaborateApplication[environment, context, term]],
	cubicalSystem[branches_List] :> syntaxHead[List, Function[branch, syntaxHead[Rule, {faceSyntax[environment, context, First[branch]], Block[{$expectedTypeKnown = False}, delaborate[environment, context, Last[branch]]]}]] /@ branches],
	intervalUniverse[] :> syntaxString["IntervalUniverse"],
	_ :> syntaxOther[HoldComplete[term]]
}]

(* A field of a structure reads back by its name, s[["element"]], where it has one of its own, and by its index, s[[1]],
   where it has none or the term is read back exactly. It is written as a part and not as s["element"], which reads
   too: an output shows a string without its quotes, and s[element] would look like s applied to a variable. *)
partSyntax[environment_, context_, structure_, index_, structureTerm_] := With[{shown = Block[{$expectedTypeKnown = False}, delaborate[environment, context, structureTerm]]},
	Replace[
		If[TrueQ[$exactReadBack], None, shownPartName[environment, context, structure, index, structureTerm]],
		{
			name_String :> syntaxHead[Part, {shown, syntaxString[name]}],
			_ :> syntaxHead[Part, {shown, syntaxInteger[index + 1]}]
		}
	]
]

(* The names of the fields of a structure in order: the name of each field's binder in the constructor's type, after
   the structure's parameters, or None where the binder has no name or two fields share one. Binder names are no part
   of a term, so a field without a name of its own is read and shown by its index, never by a name that is guessed. *)
structurePartNames[environment_, structure_HoldComplete] := With[
	{constructor = constantRecord[environment, First[constantRecord[environment, structure]["Constructors"]]]},
	With[{names = partName /@ Take[Drop[telescopeNames[constructor["Type"]], constructor["NumberOfParameters"]], UpTo[constructor["NumberOfFields"]]]},
		Replace[names, name_String /; Count[names, name] > 1 :> None, {1}]
	]
]

telescopeNames[dependentFunctionType[name_, _, codomain_, _]] := Prepend[telescopeNames[codomain], name]
telescopeNames[_] := {}

(* an arrow written without a variable has the formal x for its binder (Elaboration.wl), which names no field *)
partName[HoldComplete[Null | \[FormalX]]] := None
partName[HoldComplete[name_String]] /; name =!= "" := name
partName[HoldComplete[symbol_Symbol]] := SymbolName[Unevaluated[symbol]]
partName[_] := None

(* The element of a subtype has a second name, the name of its predicate's variable: n["integer"] where the type of n
   is Subtype[integer |-> ...], also behind a definition, as "Integer64" is. None where the type is no subtype, or its
   predicate, unfolded, is no function of a named variable. *)
subtypeElementName[environment_, context_, type_] := Replace[
	applicationSpine[weakHeadNormalForm[environment, context, type]],
	{
		{constantReference[HoldComplete[Subtype], _], {_, predicate_}} :> Replace[
			weakHeadNormalForm[environment, context, predicate],
			{lambdaAbstraction[name_, _, _, _] :> partName[name], _ :> None}
		],
		_ :> None
	}
]

(* The index, from 1, of the field that a name names for a term of a type that is the structure: a field of that name
   or, where there is none, the element of a subtype by the name of its predicate's variable. A field's own name comes
   first, so a predicate's variable named as a field is that field. *)
namedPartIndex[environment_, context_, structure_HoldComplete, type_, name_String] := Replace[
	FirstPosition[structurePartNames[environment, structure], name, None, {1}, Heads -> False],
	{
		{index_Integer} :> index,
		_ :> If[structure === HoldComplete[Subtype] && subtypeElementName[environment, context, type] === name, 1, None]
	}
]

(* The name a field shows by, or None, which shows its index: the field's own or, for the element of a subtype, the name
   of its predicate's variable where no field has that name. What is shown must read back to the same field, and a
   variable of a function written in the term's type may show under another name, as x1 beside an x in scope; so the
   predicate's variable names the element only where the type is written with no function, behind definitions, as
   "Integer64" is, whose variables are the environment's and show as they are. *)
shownPartName[environment_, context_, structure_HoldComplete, index_Integer, structureTerm_] := With[
	{names = structurePartNames[environment, structure]},
	Replace[
		If[index === 0 && structure === HoldComplete[Subtype], Quiet @ catchKernelFailure[shownElementName[environment, context, structureTerm]], None],
		{
			name_String /; ! MemberQ[names, name] :> name,
			_ :> If[0 <= index < Length[names], Extract[names, index + 1], None]
		}
	]
]
shownPartName[_, _, _, _, _] := None

shownElementName[environment_, context_, structureTerm_] := With[{type = inferType[environment, context, structureTerm]},
	If[FreeQ[type, _lambdaAbstraction], subtypeElementName[environment, context, type], None]
]

(* the type of the sequences of the types of a list literal reads back as it is written, Sequence[A, B], and at a list
   of types that is no literal, As, as Sequence @@ As, the sequence of its elements *)
sequenceTypeSyntax[syntaxApplication[head : syntaxSymbol[HoldComplete[Sequence]], {index_}]] := If[ literalListSyntaxQ[index],
	syntaxApplication[head, literalListElements[index]],
	syntaxHead[Apply, {head, index}]
]
sequenceTypeSyntax[syntax_] := syntax

literalListSyntaxQ[syntaxApplication[syntaxString["Prepend"], {_, rest_}]] := literalListSyntaxQ[rest]
literalListSyntaxQ[syntaxString["{}"]] := True
literalListSyntaxQ[_] := False

literalListElements[syntaxApplication[syntaxString["Prepend"], {first_, rest_}]] := Prepend[literalListElements[rest], first]
literalListElements[syntaxString["{}"]] := {}

holeOfContextQ[environment_, context_, term_] := MatchQ[applicationSpine[term], {constantReference[name_?holeNameQ, _], arguments_List} /; And[
	constantDeclaredQ[environment, name],
	arguments === (freeVariable /@ Keys[context])
]]

holeSyntax[environment_, constantReference[name_, _]] := Replace[constantRecord[environment, name]["Annotation"], {
	None :> syntaxOther[HoldComplete[TypeTheoryHole[]]],
	annotation_ :> syntaxOther[HoldComplete[TypeTheoryHole[annotation]]]
}]

(* a face of a system as conditions on its variables, i == 0 and i == 1, joined by And and Or *)
faceSyntax[environment_, context_, face_] := Replace[Quiet @ catchKernelFailure[intervalForm[environment, context, face]], {
	{} :> syntaxSymbol[HoldComplete[False]],
	{{}} :> syntaxSymbol[HoldComplete[True]],
	form : {__List} :> joinedSyntax[Or, Function[conjunction, joinedSyntax[And, Function[literal,
		syntaxHead[Equal, {nameSyntax[Lookup[Lookup[context, First[literal], <||>], "Name", HoldComplete[x]]], syntaxInteger[Boole[Last[literal]]]}]
	] /@ conjunction]] /@ form],
	_ :> delaborate[environment, context, face]
}]

joinedSyntax[_, {single_}] := single
joinedSyntax[head_, parts_List] := syntaxHead[head, parts]

levelSyntax[n_Integer] := syntaxInteger[n]
levelSyntax[levelParameter[held_]] := nameSyntax[held]
levelSyntax[levelMetavariable[id_]] := syntaxHead[Placeholder, {syntaxString["?u" <> ToString[id]]}]
levelSyntax[levelSuccessor[level_, k_]] := syntaxHead[Plus, {levelSyntax[level], syntaxInteger[k]}]
levelSyntax[levelMaximum[levels___]] := syntaxHead[Max, levelSyntax /@ {levels}]
levelSyntax[levelImpredicativeMaximum[a_, b_]] := syntaxHead[ImpredicativeMaximum, {levelSyntax[a], levelSyntax[b]}]


(* a run of binders of the same kind becomes one Function or ForAll with a list of typed variables *)
delaborateBinders[environment_, context_, term_, head_, displayHead_] := collectBinders[environment, context, term, head, displayHead, {}]

collectBinders[environment_, context_, current : head_[binderName_, domain_, body_, binder_], head_, displayHead_, binders_List] /;
	! (head === dependentFunctionType && arrowBinderQ[current]) := With[
	{id = freshFreeVariable[], name = displayName[context, binderName]},
	collectBinders[
		environment,
		extendContext[context, id, name, domain, binder],
		instantiateBoundVariable[body, freeVariable[id]],
		head,
		displayHead,
		Append[binders, binderSyntax[name, Block[{$fieldTelescope = False, $expectedTypeKnown = False}, delaborate[environment, context, domain]], binder]]
	]
]
collectBinders[environment_, context_, current_, _, displayHead_, binders_List] := syntaxApplication[
	syntaxSymbol[HoldComplete[displayHead]],
	{syntaxHead[List, binders], If[displayHead === Function, delaborate[environment, context, current], Block[{$expectedTypeKnown = False}, delaborate[environment, context, current]]]}
]

arrowBinderQ[type : dependentFunctionType[_, _, codomain_, "Explicit"]] := ! boundVariableOccursQ[codomain, 0] && ! namedFieldQ[type]
arrowBinderQ[_] := False

(* A field of a constructor is read and shown by the name of its binder (structurePartNames), and an arrow writes no
   name: where a constructor's type is read back for its declaration, a binder with a name of its own stays a binder
   though the rest of the type does not mention it, so that the declaration read again names the field as before. *)
namedFieldQ[dependentFunctionType[name_, _, _, _]] := TrueQ[$fieldTelescope] && partName[name] =!= None
namedFieldQ[_] := False

binderSyntax[name_, domainSyntax_, "Explicit"] := syntaxHead[Typed, {nameSyntax[name], domainSyntax}]
binderSyntax[name_, domainSyntax_, "Implicit"] := syntaxHead[TypedImplicit, {nameSyntax[name], domainSyntax}]
binderSyntax[name_, domainSyntax_, binder_String] := syntaxHead[Annotation, {syntaxHead[Typed, {nameSyntax[name], domainSyntax}], syntaxString[binder]}]
(* the quantity is the third argument of Typed or TypedImplicit *)
binderSyntax[name_, domainSyntax_, {kind_String, quantity_}] := Replace[binderSyntax[name, domainSyntax, kind], {
	syntaxApplication[head : syntaxSymbol[HoldComplete[Typed | TypedImplicit]], {nameAndType__}] :> syntaxApplication[head, {nameAndType, syntaxInteger[quantity]}],
	syntaxApplication[annotation_, {syntaxApplication[typed_, {nameAndType__}], kindSyntax_}] :> syntaxApplication[annotation, {syntaxApplication[typed, {nameAndType, syntaxInteger[quantity]}], kindSyntax}]
}]

nameSyntax[HoldComplete[name_String]] := syntaxString[name]
nameSyntax[name_HoldComplete] := syntaxSymbol[name]

(* the binder's own name, unless a variable in the context already shows the same name, as a variable
   of the prelude and a user's variable can: then the first numbered variant of it that no variable shows *)
displayName[context_, name_] := With[
	{
		taken = displayedName /@ Lookup[Values[context], "Name", {}],
		base = Replace[name, HoldComplete[Null] -> HoldComplete[x]]
	},
	SelectFirst[
		Prepend[Function[index, numberedName[base, index]] /@ Range[Length[taken] + 1], base],
		Function[candidate, ! MemberQ[taken, displayedName[candidate]]]
	]
]

displayedName[HoldComplete[name_String]] := name
displayedName[HoldComplete[symbol_Symbol]] := SymbolName[Unevaluated[symbol]]
displayedName[_] := None

(* a variant of a symbol lives in the symbol's own context; a name that ends in a digit, as the slot "#1" of a pure
   function, takes primes, #1′, as a number after it would make another name *)
numberedName[HoldComplete[name_String], index_Integer] /; StringEndsQ[name, DigitCharacter] := HoldComplete @@ {name <> StringRepeat["\[Prime]", index]}
numberedName[HoldComplete[name_String], index_Integer] := HoldComplete @@ {name <> ToString[index]}
numberedName[HoldComplete[symbol_Symbol], index_Integer] :=
	ToExpression[Context[Unevaluated[symbol]] <> SymbolName[Unevaluated[symbol]] <> ToString[index], InputForm, HoldComplete]

(* A -> B: Implies between propositions, a bare rule otherwise, as input takes it; TypeSpecifier[{A, ...} -> B], the
   compiler's form, is input only *)
delaborateArrow[environment_, context_, domain_, codomain_] := With[
	{result = liftedCodomain[codomain], domainSyntax = Block[{$fieldTelescope = False, $expectedTypeKnown = False}, delaborate[environment, context, domain]]},
	With[{resultSyntax = Block[{$expectedTypeKnown = False}, delaborate[environment, context, result]]},
		If[ propositionTermQ[environment, context, domain] && propositionTermQ[environment, context, result],
			syntaxHead[Implies, {domainSyntax, resultSyntax}],
			syntaxHead[Rule, {domainSyntax, resultSyntax}]
		]
	]
]

(* the codomain of a non-dependent function type, with its unused bound variable removed *)
liftedCodomain[codomain_] := instantiateBoundVariable[codomain, metavariable[0]]

propositionTermQ[environment_, context_, type_] := TrueQ[Quiet @ catchKernelFailure[
	MatchQ[weakHeadNormalForm[environment, context, inferType[environment, context, type]], universeSort[0]]
]]


(* an application, with recoverable implicit arguments dropped and Exists written with a binder; an implicit argument
   that elaboration cannot recover is kept as a named argument (or Construct where named arguments do not apply), and an
   application whose implicit arguments depend on the result type is ascribed with Typed where no expected type reaches
   it. Read back exactly, every argument and level is written out. *)
delaborateApplication[environment_, context_, term_] /; TrueQ[$exactReadBack] := With[{spine = applicationSpine[term]},
	exactApplication[environment, context, First[spine], Last[spine]]
]
delaborateApplication[environment_, context_, term_] := With[{spine = applicationSpine[term], topType = $topExpectedType},
	Block[{$topExpectedType = None}, delaborateDisplayApplication[environment, context, First[spine], Last[spine], topType]]
]

delaborateDisplayApplication[environment_, context_, head_, {}, _] := headSyntax[environment, context, head]
(* a beta-redex whose head is a function with explicit binders avoids inferring the body's type: elaborateHead checks
   the head with no expected type, while each argument checks against its binder's domain *)
delaborateDisplayApplication[environment_, context_, head_lambdaAbstraction, arguments_List, _] /;
	With[{kinds = lambdaBinderKinds[head]}, Length[kinds] >= Length[arguments] && MatchQ[Take[kinds, Length[arguments]], {"Explicit" ...}]] :=
	syntaxApplication[
		headSyntax[environment, context, head],
		Function[argument, Block[{$expectedTypeKnown = True}, delaborate[environment, context, argument]]] /@ arguments
	]
delaborateDisplayApplication[environment_, context_, head_, arguments_List, topType_] := Replace[
	Quiet @ catchKernelFailure[applicationTelescope[environment, context, head, Length[arguments]]],
	{
		telescope_Association :> delaborateWithTelescope[environment, context, head, arguments, telescope, topType],
		_ :> syntaxApplication[
			headSyntax[environment, context, head],
			Function[argument, Block[{$expectedTypeKnown = False}, delaborate[environment, context, argument]]] /@ arguments
		]
	}
]

delaborateWithTelescope[environment_, context_, head_, arguments_List, telescope_Association, _] /;
	MatchQ[telescope["Kinds"], {"Explicit" ...}] :=
	syntaxApplication[
		headSyntax[environment, context, head],
		Function[argument, Block[{$expectedTypeKnown = True}, delaborate[environment, context, argument]]] /@ arguments
	]
delaborateWithTelescope[environment_, context_, head_, arguments_List, telescope_Association, topType_] := With[
	{
		kinds = telescope["Kinds"],
		ids = telescope["Ids"],
		domains = telescope["Domains"],
		rawResult = telescope["Result"],
		substitutions = MapThread[Rule, {freeVariable /@ telescope["Ids"], arguments}]
	},
	With[
		{
			explicitPositions = Flatten[Position[kinds, "Explicit", {1}, Heads -> False]],
			instancePositions = Flatten[Position[kinds, "InstanceImplicit", {1}, Heads -> False]],
			implicitPositions = Flatten[Position[kinds, "Implicit" | "StrictImplicit", {1}, Heads -> False]]
		},
		With[
			{
				implicitIdSet = Extract[ids, List /@ Join[implicitPositions, instancePositions]],
				keptInstancePositions = Select[
					instancePositions,
					Function[position, ! instanceMatchesQ[
						environment,
						context,
						ReplaceAll[Extract[domains, position], Take[substitutions, position - 1]],
						Extract[arguments, position]
					]]
				]
			},
			With[
				{
					determinedByExplicit = closeKnownPositions[
						Join[explicitPositions, keptInstancePositions],
						implicitPositions, ids, domains, implicitIdSet
					]
				},
				With[
					{remainingImplicits = Complement[implicitPositions, determinedByExplicit]},
					With[
						{
							resultImplicits = Select[remainingImplicits, Function[position, rigidFreeVariableOccursQ[rawResult, Extract[ids, position], implicitIdSet]]],
							unrecoverableImplicits = Select[remainingImplicits, Function[position, ! rigidFreeVariableOccursQ[rawResult, Extract[ids, position], implicitIdSet]]]
						},
						With[{keptPositions = Sort[Join[keptInstancePositions, unrecoverableImplicits]]},
							Which[
								keptPositions =!= {},
									delaborateKeptApplication[
										environment, context, head, arguments, telescope, substitutions,
										explicitPositions, implicitPositions, instancePositions, keptPositions, resultImplicits, implicitIdSet, topType
									],
								resultImplicits =!= {} && ! TrueQ[$expectedTypeKnown],
									With[
										{
											applicationSyntax = Block[{$expectedTypeKnown = True}, delaborateOrdinaryApplication[
												environment, context, head, arguments, telescope,
												explicitPositions, implicitPositions, instancePositions, {}, implicitIdSet, True
											]],
											resultTypeSyntax = Block[{$expectedTypeKnown = False}, delaborate[environment, context, If[topType =!= None, topType, ReplaceAll[rawResult, substitutions]]]]
										},
										syntaxHead[Typed, {applicationSyntax, resultTypeSyntax}]
									],
								True,
									delaborateOrdinaryApplication[
										environment, context, head, arguments, telescope,
										explicitPositions, implicitPositions, instancePositions, {}, implicitIdSet, TrueQ[$expectedTypeKnown]
									]
							]
						]
					]
				]
			]
		]
	]
]

(* an application whose kept implicit arguments are dropped in ordinary display: Exists writes a binder, and each
   explicit argument receives $expectedTypeKnown according to whether earlier arguments or propagation settled every
   implicit binder in its domain *)
delaborateOrdinaryApplication[environment_, context_, constantReference[HoldComplete[Exists], _], arguments_List, _, {predicatePosition_}, _, _, _, _, _] /;
	MatchQ[Extract[arguments, predicatePosition], _lambdaAbstraction] :=
	Replace[
		Block[{$expectedTypeKnown = False}, delaborateBinders[environment, context, Extract[arguments, predicatePosition], lambdaAbstraction, Function]],
		syntaxApplication[_, {binders_, bodySyntax_}] :> syntaxHead[Exists, {binders, bodySyntax}]
	]
delaborateOrdinaryApplication[environment_, context_, head_, arguments_List, telescope_Association,
	explicitPositions_List, implicitPositions_List, instancePositions_List, keptPositions_List, implicitIdSet_List, expectedAvailableQ_] :=
	If[ explicitPositions === {},
		headSyntax[environment, context, head],
		With[
			{knownMap = argumentExpectedKnownMap[telescope, explicitPositions, implicitPositions, instancePositions, keptPositions, implicitIdSet, expectedAvailableQ]},
			syntaxApplication[
				headSyntax[environment, context, head],
				Function[position, Block[{$expectedTypeKnown = Lookup[knownMap, position, False]}, delaborate[environment, context, Extract[arguments, position]]]] /@ explicitPositions
			]
		]
	]

(* an application that must keep some implicit or instance arguments: named arguments where unambiguous and complete,
   falling back to Construct otherwise. Elaboration gives collectArguments no expected type when named arguments are
   present, so positional arguments do not assume outer $expectedTypeKnown. *)
delaborateKeptApplication[environment_, context_, head_, arguments_List, telescope_Association, substitutions_List,
	explicitPositions_List, implicitPositions_List, instancePositions_List, keptPositions_List, resultImplicits_List, implicitIdSet_List, topType_] := With[
	{
		knownMap = argumentExpectedKnownMap[telescope, explicitPositions, implicitPositions, instancePositions, keptPositions, implicitIdSet, False],
		names = telescope["Names"],
		domains = telescope["Domains"],
		rawResult = telescope["Result"]
	},
	With[
		{
			explicitSyntaxes = Function[position, Block[{$expectedTypeKnown = Lookup[knownMap, position, False]}, delaborate[environment, context, Extract[arguments, position]]]] /@ explicitPositions,
			rawNames = telescope["RawNames"]
		},
		If[ namedArgumentsAllowedQ[environment, telescope["Context"], head, rawNames, domains, rawResult, explicitPositions, keptPositions, explicitSyntaxes],
			With[
				{
					namedSyntaxes = Function[position, syntaxHead[Rule, {
						nameSyntax[Extract[names, position]],
						Block[{$expectedTypeKnown = Lookup[knownMap, position, False]}, delaborate[environment, context, Extract[arguments, position]]]
					}]] /@ keptPositions
				},
				With[{applicationSyntax = syntaxApplication[headSyntax[environment, context, head], Join[explicitSyntaxes, namedSyntaxes]]},
					If[ resultImplicits =!= {} && ! TrueQ[$expectedTypeKnown],
						syntaxHead[Typed, {applicationSyntax, Block[{$expectedTypeKnown = False}, delaborate[environment, context, If[topType =!= None, topType, ReplaceAll[rawResult, substitutions]]]]}],
						applicationSyntax
					]
				]
			],
			syntaxHead[Construct, Prepend[
				Function[argument, Block[{$expectedTypeKnown = True}, delaborate[environment, context, argument]]] /@ arguments,
				headSyntax[environment, context, head]
			]]
		]
	]
]

namedArgumentsAllowedQ[environment_, context_, head_, rawNames_List, domains_List, rawResult_, explicitPositions_List, keptPositions_List, explicitSyntaxes_List] := And[
	! MatchQ[head, constantReference[HoldComplete[Exists], _]],
	Length[rawNames] >= Max[keptPositions],
	AllTrue[keptPositions, Function[position, With[{text = Extract[rawNames, position]}, StringQ[text] && Count[rawNames, text] === 1]]],
	! hasExplicitBinderQ[environment, context, rawResult],
	NoneTrue[Extract[domains, List /@ explicitPositions], Function[domain, variadicOrSequenceDomainQ[environment, context, domain]]],
	NoneTrue[explicitSyntaxes, ruleSyntaxQ]
]

ruleSyntaxQ[syntaxApplication[syntaxSymbol[HoldComplete[Rule | RuleDelayed]], {_, _}]] := True
ruleSyntaxQ[_] := False

variadicOrSequenceDomainQ[environment_, context_, domain_] := MatchQ[
	weakHeadNormalForm[environment, context, domain],
	application[constantReference[HoldComplete["sequenceOf" | Sequence], _], _]
]

hasExplicitBinderQ[environment_, context_, dependentFunctionType[_, _, codomain_, binder_]] :=
	binderKind[binder] === "Explicit" || hasExplicitBinderQ[environment, context, codomain]
hasExplicitBinderQ[environment_, context_, type_] := Replace[
	weakHeadNormalForm[environment, context, type],
	{unfolded_dependentFunctionType :> hasExplicitBinderQ[environment, context, unfolded], _ -> False}
]

rawBinderNames[dependentFunctionType[name_, _, codomain_, _]] := Prepend[rawBinderNames[codomain], binderNameTextOf[name]]
rawBinderNames[_] := {}

binderNameTextOf[HoldComplete[Null]] := None
binderNameTextOf[HoldComplete[text_String]] := text
binderNameTextOf[HoldComplete[symbol_Symbol]] := SymbolName[Unevaluated[symbol]]
binderNameTextOf[_] := None

(* the fixed point of implicit binder positions determined rigidly by the domains of known positions *)
closeKnownPositions[known_List, implicitPositions_List, ids_List, domains_List, implicitIdSet_List] := FixedPoint[
	Function[current, Union[current, Select[
		implicitPositions,
		Function[position, AnyTrue[current, Function[knownPosition, knownPosition > position && rigidFreeVariableOccursQ[Extract[domains, knownPosition], Extract[ids, position], implicitIdSet]]]]
	]]],
	Sort[known]
]

(* for each explicit or kept position p, whether every earlier non-explicit binder occurring in domain p is already
   settled before elaboration checks argument p *)
argumentExpectedKnownMap[telescope_Association, explicitPositions_List, implicitPositions_List, instancePositions_List, keptPositions_List, implicitIdSet_List, expectedAvailableQ_] := With[
	{
		ids = telescope["Ids"],
		domains = telescope["Domains"],
		rawResult = telescope["Result"],
		nonExplicitPositions = Sort[Join[implicitPositions, instancePositions]],
		suppliedPositions = Sort[Join[explicitPositions, keptPositions]]
	},
	With[
		{
			initialFromResult = If[
				TrueQ[expectedAvailableQ] && FreeQ[rawResult, Alternatives @@ (freeVariable /@ Extract[ids, List /@ explicitPositions])],
				Select[implicitPositions, Function[position, rigidFreeVariableOccursQ[rawResult, Extract[ids, position], implicitIdSet]]],
				{}
			]
		},
		Last @ Fold[
			Function[{state, position}, With[{known = First[state], map = Last[state], domain = Extract[domains, position]},
				With[
					{
						unknownBefore = Complement[Select[nonExplicitPositions, Function[earlier, earlier < position]], known],
						suppliedQ = MemberQ[suppliedPositions, position],
						instanceQ = MemberQ[instancePositions, position]
					},
					With[{domainKnownQ = FreeQ[domain, Alternatives @@ (freeVariable /@ Extract[ids, List /@ unknownBefore])]},
						Which[
							suppliedQ,
								{
									closeKnownPositions[Append[known, position], implicitPositions, ids, domains, implicitIdSet],
									Append[map, position -> domainKnownQ]
								},
							instanceQ && domainKnownQ,
								{Union[known, {position}], map},
							True,
								state
						]
					]
				]
			]],
			{closeKnownPositions[initialFromResult, implicitPositions, ids, domains, implicitIdSet], <||>},
			Range[Length[ids]]
		]
	]
]

rigidFreeVariableOccursQ[freeVariable[id_], target_, _] := id === target
rigidFreeVariableOccursQ[dependentFunctionType[_, domain_, codomain_, _], target_, implicitIdSet_List] :=
	rigidFreeVariableOccursQ[domain, target, implicitIdSet] || rigidFreeVariableOccursQ[codomain, target, implicitIdSet]
rigidFreeVariableOccursQ[lambdaAbstraction[_, domain_, body_, _], target_, implicitIdSet_List] :=
	rigidFreeVariableOccursQ[domain, target, implicitIdSet] || rigidFreeVariableOccursQ[body, target, implicitIdSet]
rigidFreeVariableOccursQ[term_application, target_, implicitIdSet_List] := With[{spine = applicationSpine[term]},
	(MatchQ[First[spine], _constantReference] || (MatchQ[First[spine], _freeVariable] && ! MemberQ[implicitIdSet, First[First[spine]]])) &&
		AnyTrue[Last[spine], Function[argument, rigidFreeVariableOccursQ[argument, target, implicitIdSet]]]
]
rigidFreeVariableOccursQ[_, _, _] := False

instanceMatchesQ[environment_, context_, domain_, argument_] := Replace[
	Quiet @ catchKernelFailure[findInstance[environment, context, domain]],
	{
		None | _Failure :> False,
		synthesized_ :> TrueQ[Quiet @ catchKernelFailure[withKernelCaches[definitionallyEqualQ[environment, context, synthesized, argument]]]]
	}
]

applicationTelescope[environment_, context_, constantReference[name_, levels_List], n_Integer] := With[
	{record = constantRecord[environment, name]},
	With[{headType = instantiateUniverseParameters[record["Type"], record["UniverseParameters"], levels]},
		Replace[peelTelescope[environment, context, headType, n, {}, {}, {}, {}],
			telescope_Association :> Append[telescope, "RawNames" -> rawBinderNames[headType]]
		]
	]
]
applicationTelescope[environment_, context_, head_, n_Integer] := With[{headType = inferType[environment, context, head]},
	Replace[peelTelescope[environment, context, headType, n, {}, {}, {}, {}],
		telescope_Association :> Append[telescope, "RawNames" -> rawBinderNames[headType]]
	]
]

peelTelescope[_, context_, type_, 0, names_List, ids_List, domains_List, kinds_List] := <|
	"Names" -> names, "Ids" -> ids, "Domains" -> domains, "Kinds" -> kinds, "Result" -> type, "Context" -> context
|>
peelTelescope[environment_, context_, dependentFunctionType[name_, domain_, codomain_, binder_], n_Integer, names_List, ids_List, domains_List, kinds_List] := With[
	{id = freshFreeVariable[]},
	peelTelescope[
		environment,
		extendContext[context, id, name, domain, binder],
		instantiateBoundVariable[codomain, freeVariable[id]],
		n - 1,
		Append[names, name],
		Append[ids, id],
		Append[domains, domain],
		Append[kinds, binderKind[binder]]
	]
]
peelTelescope[environment_, context_, type_, n_Integer, names_List, ids_List, domains_List, kinds_List] := Replace[
	weakHeadNormalForm[environment, context, type],
	{
		unfolded_dependentFunctionType :> peelTelescope[environment, context, unfolded, n, names, ids, domains, kinds],
		_ :> $Failed
	}
]

headSyntax[environment_, context_, constantReference[HoldComplete[name_], _]] := toSyntax[name]
headSyntax[environment_, context_, head_] := Block[{$expectedTypeKnown = False}, delaborate[environment, context, head]]

(* Construct keeps elaboration from filling in implicit arguments again, which it would do for any
   implicit binder among the arguments given, or before a constant on its own *)
exactApplication[environment_, context_, head_, arguments_List] := With[
	{
		headSyntax = exactHeadSyntax[environment, context, head],
		argumentSyntax = Function[argument, delaborate[environment, context, argument]] /@ arguments
	},
	Which[
		implicitBinderAmongQ[environment, context, head, Max[Length[arguments], 1]],
			syntaxHead[Construct, Prepend[argumentSyntax, headSyntax]],
		arguments === {},
			headSyntax,
		True,
			syntaxApplication[headSyntax, argumentSyntax]
	]
]

exactHeadSyntax[environment_, context_, constantReference[HoldComplete[name_], {}]] := toSyntax[name]
exactHeadSyntax[environment_, context_, constantReference[HoldComplete[name_], levels_List]] := syntaxHead[Subscript, Prepend[levelSyntax /@ levels, toSyntax[name]]]
exactHeadSyntax[environment_, context_, head_] := delaborate[environment, context, head]

implicitBinderAmongQ[environment_, context_, head_, n_Integer] := With[
	{binders = Quiet @ catchKernelFailure[binderKinds[environment, context, head, n]]},
	ListQ[binders] && ! MatchQ[binders, {"Explicit" ...}]
]

(* the binder kinds of the first n arguments of head, read off its type: a function type as written gives
   its binder at once, and a type that is not one is unfolded, with the variables of the binders before it
   put in as placeholders. A constant's type is its declared one, whose universe levels decide no binder,
   and a function takes its own binders, so that only another head's type is inferred. *)
binderKinds[environment_, context_, constantReference[name_, _], n_Integer] := binderKindsFrom[environment, context, constantRecord[environment, name]["Type"], n, 0]
binderKinds[environment_, context_, function_lambdaAbstraction, n_Integer] /; Length[lambdaBinderKinds[function]] >= n := Take[lambdaBinderKinds[function], n]
binderKinds[environment_, context_, head_, n_Integer] := binderKindsFrom[environment, context, inferType[environment, context, head], n, 0]

lambdaBinderKinds[lambdaAbstraction[_, _, body_, binder_]] := Prepend[lambdaBinderKinds[body], binderKind[binder]]
lambdaBinderKinds[_] := {}
binderKindsFrom[_, _, _, 0, _] := {}
binderKindsFrom[environment_, context_, dependentFunctionType[_, _, codomain_, binder_], n_Integer, depth_Integer] :=
	Prepend[binderKindsFrom[environment, context, codomain, n - 1, depth + 1], binderKind[binder]]
binderKindsFrom[environment_, context_, type_, n_Integer, depth_Integer] := Replace[
	weakHeadNormalForm[environment, context, If[depth === 0, type, instantiateBoundVariables[type, ConstantArray[metavariable[0], depth]]]],
	{
		unfolded_dependentFunctionType :> binderKindsFrom[environment, context, unfolded, n, 0],
		_ :> {}
	}
]
