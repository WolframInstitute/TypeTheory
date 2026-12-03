(* ::Package:: *)

(*
AxiomaticTheories: the declarations TypeTheoryFormalize[AxiomaticTheory[spec]] gives, which make a theory of
AxiomaticTheory the axioms of an environment.

AxiomaticTheory states each axiom of a theory as ForAll[x, body] or ForAll[{x, y, ...}, body], its variables the formal
symbols \[FormalA], \[FormalB], ..., all over one domain that nothing names, and gives its operators with their arities,
AxiomaticTheory[spec, "OperatorArities"]: CircleTimes -> 2, OverBar -> 1, OverTilde[1] -> 0 for the groups. The theory
becomes

	the domain        an axiom of type Type, named by the option "Type", or by the theory's name without "Axioms":
	                  "Group" for "GroupAxioms"
	each operator     an axiom under its own name, an element of the domain for arity 0 and a function of the domain
	                  for arity n, {domain, ...} -> domain, or -> Prop where the axioms apply it as a proposition, as
	                  FieldAxioms do the equivalence Tilde
	each axiom        an axiom named by its key in AxiomaticTheory[spec, "AxiomsAssociation"], each variable Typed at
	                  the domain, the formal symbols an axiom leaves free bound by a ForAll around it

The statements stay held from AxiomaticTheory to the declarations: an equation of two equal sides, or a ForAll, would
evaluate. A declaration of a name the environment already declares with the same type is left out, so that the theory
formalized again in its environment gives no declarations, and a domain the environment declares, such as Integers by
"Type" -> Integers, is that type; a name declared with another type is refused.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[axiomaticDeclarations]


(* ::Section:: *)
(*Usage Messages*)


axiomaticDeclarations::usage = "axiomaticDeclarations[environment, spec, type] gives the declarations that make the theory AxiomaticTheory[spec] axioms of environment: its domain, named by type, HoldComplete[name], or, for None, by the theory's name without \"Axioms\", each operator under its own name, and each axiom under its name in AxiomaticTheory[spec, \"AxiomsAssociation\"]."


(* ::Section:: *)
(*Function Definitions*)


axiomaticDeclarations[environment_, spec_, type_] := With[
	{
		axioms = Quiet[AxiomaticTheory[spec, "AxiomsAssociation"]],
		arities = Quiet[AxiomaticTheory[spec, "OperatorArities"]]
	},
	If[ ! AssociationQ[axioms] || ! MatchQ[arities, {(_ -> _Integer) ...}],
		kernelFailure["UnknownTheory", "AxiomaticTheory gives no axioms and operators for `1`: it takes the name of a theory, as \"GroupAxioms\", one of AxiomaticTheory[], or {name, <|role -> operator, ...|>}.", {spec}],
		With[{statements = heldStatements[axioms]},
			withStoreCleanup[theoryDeclarations[environment, Replace[type, None :> HoldComplete @@ {theoryDomainName[spec]}], statements, Join[arities, unlistedOperators[statements, arities]]]]
		]
	]
]

(* the name of the domain of a theory: "Group" for "GroupAxioms" and {"GroupAxioms", <|...|>} *)
theoryDomainName[{name_String, ___}] := theoryDomainName[name]
theoryDomainName[name_String] := Replace[StringDelete[name, "Axioms" ~~ EndOfString], "" -> name]
theoryDomainName[_] := "Theory"

(* the operators the statements apply that the arities leave out, operator -> arity, as OverBar of the near rings:
   each symbol applied in a statement that is no quantifier, connective, equation, list or formal symbol, outside the
   operators of the arities *)
unlistedOperators[statements_Association, arities_List] := With[
	{listed = Function[operator, HoldComplete @@ {operator}] /@ Keys[arities]},
	DeleteDuplicatesBy[
		Catenate[Function[statement, Cases[
			statement,
			application : (head_Symbol)[arguments___] /; ! logicalHeadQ[head] && ! formalSymbolQ[head] && ! MemberQ[listed, HoldComplete[head]] && ! MemberQ[listed, HoldComplete[application]] :>
				Rule @@ {head, Length[HoldComplete[arguments]]},
			{1, Infinity}
		]] /@ Values[statements]],
		First
	]
]

SetAttributes[logicalHeadQ, HoldAllComplete]
logicalHeadQ[head_Symbol] := MemberQ[{ForAll, Exists, Equal, Unequal, Implies, And, Or, Not, Equivalent, Xor, Nand, Nor, List, Typed}, Unevaluated[head]]

(* <|name -> HoldComplete[statement], ...|>, each statement held as AxiomaticTheory gave it *)
heldStatements[axioms_Association] := Association[KeyValueMap[Function[{name, statement}, name -> HoldComplete[statement]], axioms]]

(* the declarations of the domain, the operators and the axioms that environment does not declare yet, each of the
   others declared with the same type; the environment they extend is built, so that a declaration that does not check
   gives its failure here *)
theoryDeclarations[environment_, domain_HoldComplete, statements_Association, arities_List] := With[
	{predicates = DeleteDuplicates[Catenate[Function[statement, Replace[statement, HoldComplete[formula_] :> formulaParts[formula]]] /@ Values[statements]]]},
	{
		declarations = Join[
			{Replace[domain, HoldComplete[name_] :> TypeTheoryAxiom[name, TypeUniverse[1]]]},
			Function[rule, operatorDeclaration[HoldComplete @@ {First[rule]}, Last[rule], domain, MemberQ[predicates, HoldComplete @@ {First[rule]}]]] /@ arities,
			KeyValueMap[Function[{name, statement}, axiomDeclaration[name, typedStatement[closedStatement[statement], domain]]], statements]
		]
	},
	{declared = Select[declarations, Function[declaration, constantDeclaredQ[environment, declaredName[declaration]]]]},
	{missing = Select[declarations, Function[declaration, ! MemberQ[declared, declaration]]]},
	Replace[Quiet[TypeTheoryEnvironment[environment, missing]], {
		failure_Failure :> failure,
		extended_ :> (
			Scan[Function[declaration, sameTypeDeclared[extended, declaration]], declared];
			missing
		)
	}]
]

(* an operator of arity 0 is an element of the domain, or a proposition; of arity n a function of n elements *)
operatorDeclaration[operator_HoldComplete, arity_Integer, domain_HoldComplete, predicate_] := Replace[
	{operator, Join[HoldComplete[], Sequence @@ ConstantArray[domain, arity]], If[TrueQ[predicate], HoldComplete[TypeUniverse[0]], domain]},
	{
		{HoldComplete[name_], HoldComplete[], HoldComplete[range_]} :> TypeTheoryAxiom[name, range],
		{HoldComplete[name_], HoldComplete[domains__], HoldComplete[range_]} :> TypeTheoryAxiom[name, TypeSpecifier[{domains} -> range]]
	}
]

axiomDeclaration[name_, HoldComplete[statement_]] := TypeTheoryAxiom[name, statement]

declaredName[TypeTheoryAxiom[name_, ___]] := HoldComplete[name]


(* ::Subsection:: *)
(*Statements*)


SetAttributes[formulaParts, HoldAllComplete]

(* HoldComplete of each expression where the formula expects a proposition, and of its head: the operators among them
   are predicates; the arguments of a logical connective are propositions *)
formulaParts[(ForAll | Exists)[_, body_]] := formulaParts[body]
formulaParts[(ForAll | Exists)[_, condition_, body_]] := Join[formulaParts[condition], formulaParts[body]]
formulaParts[(Equal | Unequal)[___]] := {}
formulaParts[(Implies | And | Or | Not | Equivalent | Xor | Nand | Nor)[arguments___]] := Catenate[formulaParts /@ Unevaluated[{arguments}]]
formulaParts[True | False] := {}
formulaParts[formula : (head_)[___]] := {HoldComplete[formula], HoldComplete[head]}
formulaParts[formula_] := {HoldComplete[formula]}

SetAttributes[formalSymbolQ, HoldAllComplete]

(* a formal symbol, \[FormalA], ..., \[FormalCapitalZ]: its name is one character, written \[Formal...] in ASCII *)
formalSymbolQ[symbol_Symbol] := Context[Unevaluated[symbol]] === "System`" &&
	StringStartsQ[ToString[SymbolName[Unevaluated[symbol]], InputForm, CharacterEncoding -> "PrintableASCII"], "\"\\[Formal"]
formalSymbolQ[_] := False

(* the statement with a ForAll of the formal symbols it leaves free around it *)
closedStatement[statement_HoldComplete] := With[
	{
		bound = Cases[statement, HoldPattern[(ForAll | Exists)[variables_, __]] :> Cases[HoldComplete[variables], symbol_Symbol :> HoldComplete[symbol], {0, Infinity}], {0, Infinity}],
		occurring = Cases[statement, symbol_Symbol /; formalSymbolQ[symbol] :> HoldComplete[symbol], {0, Infinity}, Heads -> True]
	},
	Replace[
		{Join[HoldComplete[], Sequence @@ Complement[occurring, Catenate[bound]]], statement},
		{
			{HoldComplete[], _} :> statement,
			{HoldComplete[free__], HoldComplete[formula_]} :> HoldComplete[ForAll[{free}, formula]]
		}
	]
]

SetAttributes[{typedForAll, typedExists}, HoldAllComplete]

(* the statement with each variable of its quantifiers Typed at the domain; the quantifiers are written with inert heads
   while the rules rewrite inside them, so that nothing evaluates, and matched by HoldPattern: ForAll[x, body_]
   evaluates to body_, x not in it. A rule's right side is not evaluated inside HoldComplete: the condition /; True
   makes With compute the binders where the rule matches *)
typedStatement[statement_HoldComplete, domain_HoldComplete] := ReplaceAll[
	ReplaceRepeated[statement, {
		HoldPattern[ForAll[variables : (_Symbol | {___Symbol}), body_]] :> With[{binders = typedBinders[HoldComplete[variables], domain]}, typedForAll[binders, body] /; True],
		HoldPattern[Exists[variables : (_Symbol | {___Symbol}), body_]] :> With[{binders = typedBinders[HoldComplete[variables], domain]}, typedExists[binders, body] /; True]
	}],
	{typedForAll -> ForAll, typedExists -> Exists}
]

(* {Typed[x, domain], ...} for the variables of a quantifier, one or a list *)
typedBinders[HoldComplete[variables_], HoldComplete[domain_]] := Cases[HoldComplete[variables], symbol_Symbol :> Typed[symbol, domain], {0, Infinity}]


(* ::Subsection:: *)
(*Declarations the environment has*)


(* a declaration the environment already has: nothing if the constant has the type the declaration gives it *)
sameTypeDeclared[environment_, declaration : TypeTheoryAxiom[name_, type_]] := If[
	elaborateClosedType[environment, HoldComplete[type], {}] =!= constantRecord[environment, HoldComplete[name]]["Type"],
	kernelFailure["DeclaredOtherwise", "The environment already declares `1`, with another type than the theory gives it: name the domain by the option \"Type\", or the operators by AxiomaticTheory[{theory, <|role -> operator, ...|>}].", {HoldForm[name]}]
]
