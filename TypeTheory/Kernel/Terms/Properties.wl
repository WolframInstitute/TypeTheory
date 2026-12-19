(* ::Package:: *)

(*
Properties: what object[property] and Information[object, property] give of a term, a declaration, an environment's
constant and rules, outside Checking/, whose files are all trusted sources. Each property is read from what the kernel
checks or keeps, through its package-scoped functions; the properties that audit a term, its "AxiomClosure" and its
"Holes", stay in Checking/Queries.wl, and so does what the kernel itself reads, as rules[setting]. So a change here
leaves the kernel's hash, and every saved environment, as they are. TypeTheorySignature gives an environment's
signature, which Checking/Queries.wl computes, as a function of its own.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheorySignature]

PackageScoped[evaluatedKey]


(* ::Section:: *)
(*Usage Messages*)


lookupKey::usage = "lookupKey[environment, held] looks up a held declaration key before evaluating a computed key once."
evaluatedKey::usage = "evaluatedKey[environment, key] recognizes a transport term obtained by evaluating a variable."

TypeTheorySignature::usage = "TypeTheorySignature[env] gives the signature of the environment env, as Information[env, \"Signature\"] does: \
<|\"Rules\" -> rules, \"NaturalNumbers\" -> numbers, \"Records\" -> <|HoldComplete[name] -> hash, ...|>|>, the structural hash of each constant in \
the order the constants were declared, a theorem's hash being that of an axiom of its statement. \
TypeTheorySignature[env, name] gives the structural hash of the constant name, a list of four integers."


(* ::Section:: *)
(*Function Definitions*)


(* ::Subsection:: *)
(*Terms*)


TypeTheoryTerm /: Information[term : TypeTheoryTerm[_, ___], "Constants"] := catchKernelFailure[ReleaseHold /@ typeAndValueConstants[termEnvironment[term], term]]
TypeTheoryTerm /: Information[term : TypeTheoryTerm[_, ___], "Annotation"] := catchKernelFailure[termAnnotation[termEnvironment[term], term]]
TypeTheoryTerm /: Information[term : TypeTheoryTerm[_, ___], "Implementation"] := catchKernelFailure[termImplementation[termEnvironment[term], term]]
(* the properties of a term, which Information[term, property] and term[property] give alike *)
$termProperties = {"AxiomClosure", "Holes", "Constants", "Annotation", "ProofTree", "Implementation", "Expression"}
TypeTheoryTerm /: Information[TypeTheoryTerm[_, ___], "Properties"] := $termProperties
TypeTheoryTerm[_, ___]["Properties"] := $termProperties
(term : TypeTheoryTerm[_, ___])[property_String] /; MemberQ[$termProperties, property] := Information[term, property]
TypeTheoryTerm /: Information[term : TypeTheoryTerm[_, ___], "Expression"] := TypeTheoryExpression[term]


(* ::Subsection:: *)
(*An environment's constants*)


(* A term-valued symbol is still a name here. Keep the familiar environment[keyVariable] and
   environment[First[keys]] when the unevaluated expression names no declaration. *)
SetAttributes[TypeTheoryEnvironment, SubValuesHoldAll]

evaluatedKey[environment_, TypeTheoryTerm[Transport, "HomotopyTypeTheory"]] := libraryKey[environment, HoldComplete[HomotopyTransport]]
evaluatedKey[environment_, key_] := libraryKey[environment, HoldComplete[key]]

lookupKey[environment_, held : HoldComplete[key_]] := If[
	librarySpellingQ[held] || constantDeclaredQ[environment, held],
	libraryKey[environment, held],
	evaluatedKey[environment, key]
]

(* the declaration of a constant, which remembers the environment it was read from: it shows its constants there, and
   its type and term are terms of it *)
(environment : TypeTheoryEnvironment[_Symbol])[name_] /; environmentQ[environment] :=
	rememberDisplayEnvironment[declarationOf[environment, lookupKey[environment, HoldComplete[name]], "Display"], environment]


(* ::Subsection:: *)
(*An environment's signature*)


(* the signature Information gives (Checking/Queries.wl), and a constant's hash in it by the constant's name, held as
   names are: two environments whose signatures agree name by name and in order state the same constants, so a
   theorem proved in one is a theorem of the other's statement. A constant's hash is read from the whole signature, as
   Information computes it, so that the two never differ. *)
SetAttributes[TypeTheorySignature, HoldRest]

TypeTheorySignature[environment : TypeTheoryEnvironment[_Symbol]] := Information[environment, "Signature"]

TypeTheorySignature[environment : TypeTheoryEnvironment[_Symbol], name_] := catchKernelFailure @ With[
	{signature = Information[environment, "Signature"]},
	If[ FailureQ[signature],
		signature,
		With[{hash = Lookup[signature["Records"], Key[libraryKey[environment, HoldComplete[name]]], Missing["UnknownConstant"]]},
			If[MissingQ[hash], kernelFailure["UnknownConstant", "`1` is not declared.", {HoldForm[name]}], hash]
		]
	]
]


(* ::Subsection:: *)
(*The parts of a declaration*)


(* a declaration's name as written, and its type and its term as terms of the environment it was read from, or else of
   the default environment; an axiom and an inductive type have no term. declaration[property] and
   Information[declaration, property] give each alike *)
TypeTheoryDefinition[name_, ___]["Name"] := name
TypeTheoryTheorem[name_, ___]["Name"] := name
TypeTheoryAxiom[name_, ___]["Name"] := name
TypeTheoryInductiveType[name_, ___]["Name"] := name
TypeTheoryRewriteRule[name_, ___]["Name"] := name
TypeTheoryRewriteRule[___]["Properties"] := {"Name"}
TypeTheoryRewriteRule /: Information[declaration : TypeTheoryRewriteRule[___], property : "Name" | "Properties"] := declaration[property]

(declaration : TypeTheoryDefinition[_, Typed[_, type_], ___])["Type"] := declarationTerm[declaration, type]
(declaration : TypeTheoryDefinition[_, value_, ___])["Type"] := TypeTheoryType[Evaluate[declarationTerm[declaration, value]]]
(declaration : TypeTheoryDefinition[_, Typed[value_, type_], ___])["Term"] := declarationTerm[declaration, Typed[value, type]]
(declaration : TypeTheoryDefinition[_, value_, ___])["Term"] := declarationTerm[declaration, value]
TypeTheoryDefinition[___]["Properties"] := {"Name", "Type", "Term"}
TypeTheoryDefinition /: Information[declaration : TypeTheoryDefinition[___], property_String] /; MemberQ[Append[declaration["Properties"], "Properties"], property] := declaration[property]

TypeTheoryTheorem[_, proof_TypeTheoryProof, ___]["Type"] := proof["Statement"]
TypeTheoryTheorem[_, proof_TypeTheoryProof, ___]["Term"] := proof["Term"]
(declaration : TypeTheoryTheorem[_, statement_, Except[_Rule | _RuleDelayed], ___])["Type"] := declarationTerm[declaration, statement]
(declaration : TypeTheoryTheorem[_, statement_, term : Except[_Rule | _RuleDelayed], ___])["Term"] := declarationTerm[declaration, Typed[term, statement]]
(* the tactics that built a theorem's proof, as proof["Tactics"] gives them, so TypeTheoryProof[statement,
   declaration["Tactics"]] proves its statement again: kept with the theorem from its TypeTheoryProof, an option of the
   declaration read back; none, {}, for a proof given as a term *)
TypeTheoryTheorem[_, proof_TypeTheoryProof, ___]["Tactics"] := proof["Tactics"]
TypeTheoryTheorem[_, _, proof_TypeTheoryProof, ___]["Tactics"] := proof["Tactics"]
TypeTheoryTheorem[___, "Tactics" -> tactics_List, ___]["Tactics"] := tactics
TypeTheoryTheorem[___]["Tactics"] := {}
TypeTheoryTheorem[___]["Properties"] := {"Name", "Type", "Term", "Tactics"}
TypeTheoryTheorem /: Information[declaration : TypeTheoryTheorem[___], property_String] /; MemberQ[Append[declaration["Properties"], "Properties"], property] := declaration[property]

(declaration : TypeTheoryAxiom[_, type_, ___])["Type"] := declarationTerm[declaration, type]
TypeTheoryAxiom[___]["Properties"] := {"Name", "Type"}
TypeTheoryAxiom /: Information[declaration : TypeTheoryAxiom[___], property_String] /; MemberQ[Append[declaration["Properties"], "Properties"], property] := declaration[property]

(declaration : TypeTheoryInductiveType[_, type_, _List, ___])["Type"] := declarationTerm[declaration, type]
TypeTheoryInductiveType[___]["Properties"] := {"Name", "Type"}
TypeTheoryInductiveType /: Information[declaration : TypeTheoryInductiveType[___], property_String] /; MemberQ[Append[declaration["Properties"], "Properties"], property] := declaration[property]

SetAttributes[declarationTerm, HoldRest]
declarationTerm[declaration_, expression_] := Replace[declarationEnvironment[declaration], {
	None :> TypeTheoryTerm[expression],
	environment_ :> TypeTheoryTerm[expression, environment]
}]


(* ::Subsection:: *)
(*Rules*)


(* the names of the settings of rules, and each setting through Information as rules[setting] gives it *)
(rules : TypeTheoryRules[settings_Association])["Properties"] /; rulesQ[rules] := Keys[settings]
TypeTheoryRules /: Information[rules : TypeTheoryRules[settings_Association], property_String] /; rulesQ[rules] && (property === "Properties" || KeyExistsQ[settings, property]) := rules[property]
