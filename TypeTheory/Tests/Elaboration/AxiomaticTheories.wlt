(* ::Package:: *)

(* Tests for Elaboration/AxiomaticTheories.wl: TypeTheoryFormalize[AxiomaticTheory[spec]] declares a theory's domain,
   its operators under their own names and its axioms under their names, each variable of the domain. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

declaredNames[declarations_List] := Function[declaration, Replace[declaration, TypeTheoryAxiom[name_, ___] :> name]] /@ declarations

(* the groups: the domain "Group", CircleTimes, OverBar and the identity OverTilde[1] under their own names, the three
   axioms under their keys in AxiomsAssociation, each variable Typed at the domain *)
VerificationTest[
	TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]],
	{
		TypeTheoryAxiom["Group", TypeUniverse[1]],
		TypeTheoryAxiom[CircleTimes, TypeSpecifier[{"Group", "Group"} -> "Group"]],
		TypeTheoryAxiom[OverBar, TypeSpecifier[{"Group"} -> "Group"]],
		TypeTheoryAxiom[OverTilde[1], "Group"],
		TypeTheoryAxiom["Associativity", ForAll[{Typed[\[FormalA], "Group"], Typed[\[FormalB], "Group"], Typed[\[FormalC], "Group"]}, CircleTimes[\[FormalA], CircleTimes[\[FormalB], \[FormalC]]] == CircleTimes[CircleTimes[\[FormalA], \[FormalB]], \[FormalC]]]],
		TypeTheoryAxiom["RightIdentity", ForAll[{Typed[\[FormalA], "Group"]}, CircleTimes[\[FormalA], OverTilde[1]] == \[FormalA]]],
		TypeTheoryAxiom["RightInverse", ForAll[{Typed[\[FormalA], "Group"]}, CircleTimes[\[FormalA], OverBar[\[FormalA]]] == OverTilde[1]]]
	},
	TestID -> "AxiomaticTheory-group-declares-domain-operators-and-axioms"
]

(* the notable theorems of the groups follow from the right-handed axioms by TypeTheoryFindProof; the proof of the
   inverse of a product has a lemma FindEquationalProof states as the rule it rewrites by, and a step that cites
   another lemma's rule, which the replay reads *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]]},
		{
			TypeTheoryFindProof[ForAll[\[FormalA], CircleTimes[OverTilde[1], \[FormalA]] == \[FormalA]], environment, Method -> "FindEquationalProof"]["Proof"]["Goals"],
			TypeTheoryFindProof[ForAll[\[FormalA], CircleTimes[OverBar[\[FormalA]], \[FormalA]] == OverTilde[1]], environment, Method -> "FindEquationalProof"]["Proof"]["Goals"],
			TypeTheoryFindProof[ForAll[\[FormalA], OverBar[OverBar[\[FormalA]]] == \[FormalA]], environment, Method -> "FindEquationalProof"]["Proof"]["Goals"],
			TypeTheoryFindProof[ForAll[{\[FormalA], \[FormalB]}, OverBar[CircleTimes[\[FormalA], \[FormalB]]] == CircleTimes[OverBar[\[FormalB]], OverBar[\[FormalA]]]], environment, Method -> "FindEquationalProof"]["Proof"]["Goals"]
		}
	],
	{{}, {}, {}, {}},
	TestID -> "AxiomaticTheory-group-notable-theorems-follow"
]

(* formalized again in its environment, the theory gives no declarations *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]]},
		TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"], environment]
	],
	{},
	TestID -> "AxiomaticTheory-again-in-its-environment-declares-nothing"
]

(* the fields state the equivalence Tilde of propositions, under Implies and Not: Tilde is a predicate *)
VerificationTest[
	With[{declarations = TypeTheoryFormalize[AxiomaticTheory["FieldAxioms"]]},
		{
			MemberQ[declarations, TypeTheoryAxiom[Tilde, TypeSpecifier[{"Field", "Field"} -> TypeUniverse[0]]]],
			MemberQ[declarations, TypeTheoryAxiom[CirclePlus, TypeSpecifier[{"Field", "Field"} -> "Field"]]],
			Head[TypeTheoryEnvironment[declarations]]
		}
	],
	{True, True, TypeTheoryEnvironment},
	TestID -> "AxiomaticTheory-field-equivalence-is-a-predicate"
]

(* operators of one's own, and the domain named by "Type" *)
VerificationTest[
	{
		declaredNames[TypeTheoryFormalize[AxiomaticTheory[{"GroupAxioms", <|"Multiplication" -> "multiply", "Identity" -> "one", "Inverse" -> "inverse"|>}]]],
		declaredNames[TypeTheoryFormalize[AxiomaticTheory["MonoidAxioms"], "Type" -> "monoid"]]
	},
	{
		{"Group", "multiply", "inverse", "one", "Associativity", "RightIdentity", "RightInverse"},
		{"monoid", CircleTimes, OverTilde[1], "Associativity", "LeftIdentity", "RightIdentity"}
	},
	TestID -> "AxiomaticTheory-own-operators-and-domain-name"
]

(* a domain the environment declares is that type: the semigroups over the integers declare their operation and
   axiom only *)
VerificationTest[
	With[{declarations = TypeTheoryFormalize[AxiomaticTheory["SemigroupAxioms"], "Integers", "Type" -> Integers]},
		{declaredNames[declarations], Head[TypeTheoryEnvironment[TypeTheoryEnvironment["Integers"], declarations]]}
	],
	{{CircleTimes, "Associativity"}, TypeTheoryEnvironment},
	TestID -> "AxiomaticTheory-domain-the-environment-declares"
]

(* a name declared with another type, and a theory AxiomaticTheory does not know, are refused *)
VerificationTest[
	{
		First[TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"], TypeTheoryEnvironment[{TypeTheoryAxiom["Group", TypeUniverse[0]]}]]],
		First[TypeTheoryFormalize[AxiomaticTheory["NoSuchAxioms"]]]
	},
	{"DeclaredOtherwise", "UnknownTheory"},
	TestID -> "AxiomaticTheory-refuses-names-declared-otherwise-and-unknown-theories"
]

(* the near rings apply OverBar, which their arities leave out, and state an axiom without its ForAll *)
VerificationTest[
	With[{declarations = TypeTheoryFormalize[AxiomaticTheory["LeftNearRingAxioms"]]},
		{
			MemberQ[declarations, TypeTheoryAxiom[OverBar, TypeSpecifier[{"LeftNearRing"} -> "LeftNearRing"]]],
			MemberQ[declarations, TypeTheoryAxiom["AdditionInverse", ForAll[{Typed[\[FormalA], "LeftNearRing"]}, CirclePlus[\[FormalA], OverBar[\[FormalA]]] == OverTilde[0]]]]
		}
	],
	{True, True},
	TestID -> "AxiomaticTheory-unlisted-operators-and-free-variables"
]

(* f \[Application] a \[Application] b is f[a][b], unless the environment declares Application, as the combinators do *)
VerificationTest[
	{
		TypeTheoryType[Application[OverBar, OverTilde[1]], TypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]]],
		With[{environment = TypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["CombinatorAxioms"]]]},
			TypeTheoryType[Application[CombinatorK, CombinatorS], environment]
		]
	},
	{TypeTheoryTerm["Group", _], TypeTheoryTerm["Combinator", _]},
	SameTest -> MatchQ,
	TestID -> "AxiomaticTheory-application-is-the-declared-constant"
]

(* every theory of AxiomaticTheory gives declarations that check *)
VerificationTest[
	Select[AxiomaticTheory[], Function[theory, ! MatchQ[TypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory[theory]]], _TypeTheoryEnvironment]]],
	{},
	TestID -> "AxiomaticTheory-every-theory-checks"
]
