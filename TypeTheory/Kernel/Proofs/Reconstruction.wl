(* ::Package:: *)

(*
Reconstruction: the steps of a prover's refutation proved again, one by one, in the calculus.

A step of a derivation, as tstpDerivation (Proofs/TSTP.wl) reads it, states a clause that follows from the clauses of
its parents. derivationStepProof proves the clause, closed over its variables, from proofs of its parents' clauses
closed over theirs, in three parts:

- Instances. Each parent's variables, renamed apart, get the terms under which every literal of the parent is a
  literal of the conclusion, whose variables are held fixed, or the complement of a literal of another parent: the
  unification of the prover's terms finds them, an equation unified either way round. This covers resolution,
  factoring and instantiation without reading their rules. A variable that nothing fixes takes 0 in ℕ, or a variable
  of the conclusion of its sort.
- Reading. The parents and the conclusion read in the problem's words (derivationClause, Proofs/TPTP.wl), each
  parent's proof applied to the readings of its terms, and each literal of an instance the parent's literal with
  those readings in place of its variables.
- Case analysis. clauseEntailment proves the conclusion l1 || (l2 || ...) by double negation: the negation of each
  literal is a fact, and the parents' instances, taken apart case by case, end every case in a literal that
  contradicts a fact: its negation, an equation reversed, or, for comparisons and equations of ℕ, two facts whose
  sum or combination is a contradiction (the complementary certificates of Proofs/Ring.wl), which absorbs a
  difference in how the prover's arithmetic is normalized at the top of a literal.

A step whose reading changes the prover's arithmetic inside an argument, or that needs a theory (a normalization, an
instantiation of a variable of ℕ by an integer that may be negative), gives None: nothing is assumed in its place.
Nothing here is trusted: the kernel checks every proof where it is used.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[clauseEntailment]
PackageScoped[derivationStepProof]


(* ::Section:: *)
(*Usage Messages*)


clauseEntailment::usage = "clauseEntailment[{{{literal, ...}, proof}, ...}, {l1, l2, ...}] gives a proof of the clause l1 || (l2 || ...), \
core propositions, from proofs of clauses, each a proof of its literals' disjunction, by case analysis on them, or a proof of False where \
the conclusion has no literals, or None."

derivationStepProof::usage = "derivationStepProof[environment, table, formula, {{parent, proof}, ...}] gives <|\"Proposition\" -> proposition, \
\"Proof\" -> proof|>, the clause formula of a derivation closed over its variables and its proof from the parents' clauses, each formula \
with a proof of its closed proposition, by instances that unification finds and case analysis; or None where the step does not follow so, \
or a Failure \"Unreadable\"."


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Steps*)


derivationStepProof[environment_, table_Association, formula_, parents_List] := catchKernelFailure[Module[
	{read, parentClauses, substitution, instances},
	read = readClause[table, formula];
	parentClauses = MapIndexed[Function[{parent, position}, renamedApart[wordClause[First[parent]], First[position]]], parents];
	substitution = assignedSubstitution[
		Catenate[MapIndexed[Function[{clause, position}, {First[position], #} & /@ Last[clause]], parentClauses]],
		Last[wordClause[formula]] /. {"Variable", variable_String} :> {"Frozen", variable}
	];
	If[ substitution === None,
		None,
		instances = MapThread[
			parentInstance[
				environment,
				<|"Table" -> table, "Sorts" -> Association[Rule @@@ First[read]], "Variables" -> First[read], "Open" -> Association[Rule @@@ Catenate[First /@ parentClauses]]|>,
				#1,
				#2,
				substitution
			] &,
			{parents, parentClauses}
		];
		Replace[
			clauseEntailment[instances, readProposition[environment, #] & /@ Last[read]],
			{None -> None, proof_ :> closedClauseProof[environment, read, proof]}
		]
	]
]]

(* {variables, literals} of a clause in the prover's words: {variable, type} for each variable it quantifies *)
wordClause[{"ForAll", bound_List, body_}] := With[{inner = wordClause[body]}, {Join[bound, First[inner]], Last[inner]}]
wordClause[{"False"}] := {{}, {}}
wordClause[{"Or", literals_List}] := {{}, literals}
wordClause[literal_] := {{}, {literal}}

(* the variables of the k-th parent, renamed "k_X", so that no two parents share one *)
renamedApart[{variables_List, literals_List}, k_Integer] := With[
	{renaming = Association[Function[variable, First[variable] -> IntegerString[k] <> "_" <> First[variable]] /@ variables]},
	{
		Function[variable, {renaming[First[variable]], Last[variable]}] /@ variables,
		literals /. {"Variable", variable_String} /; KeyExistsQ[renaming, variable] :> {"Variable", renaming[variable]}
	}
]

(* the parent's literals and its proof at the terms substitution gives its variables, read in the problem's words;
   step holds the table, the conclusion's variables and their sorts, and the types of all the parents' variables *)
parentInstance[environment_, step_Association, {formula_, proof_}, {renamed_List, _}, substitution_] := With[
	{
		clause = readClause[step["Table"], formula],
		terms = Function[variable, derivationTerm[
			step["Table"],
			step["Sorts"],
			instanceTerm[step, substitution, First[variable]],
			derivationSort[step["Table"], Last[variable]]
		]] /@ renamed
	},
	{
		readProposition[environment, #] & /@ (Last[clause] /. Dispatch[MapThread[Rule, {{"Variable", First[#]} & /@ First[clause], terms}]]),
		If[terms === {}, proof, makeApplication[proof, readTerm[environment, #] & /@ terms]]
	}
]

(* the term in the conclusion's variables that substitution gives a parent's variable, each variable it leaves open
   the default of that variable's sort *)
instanceTerm[step_Association, substitution_, variable_String] :=
	ReplaceAll[
		substitutedTerm[{"Variable", variable}, substitution],
		{"Variable", open_String} :> defaultTerm[derivationSort[step["Table"], step["Open"][open]], step["Variables"]]
	] /. {"Frozen", name_String} :> {"Variable", name}

defaultTerm[sort_, conclusionVariables_List] := If[ sort === {HoldComplete[NonNegativeIntegers], {}},
	{"Integer", 0},
	Replace[FirstCase[conclusionVariables, {name_String, sort} :> {"Variable", name}, None], None :> kernelFailure["Unreadable", "No term of the sort `1` fills a variable of a parent.", {sort}]]
]

(* the readings of Proofs/TPTP.wl, a failure thrown on to the step's *)
readClause[table_, formula_] := thrownFailure[derivationClause[table, formula]]
readProposition[environment_, formula_] := thrownFailure[firstOrderProposition[environment, formula]]
readTerm[environment_, term_] := thrownFailure[firstOrderTerm[environment, term]]

thrownFailure[failure_Failure] := throwFailure[failure]
thrownFailure[value_] := value


(* ::Subsection:: *)
(*Instances*)


(* a substitution under which each {k, literal} of the parents is a literal of the conclusion or the complement of a
   literal of another parent, found by unification, the first that the search meets, or None *)
assignedSubstitution[items_List, conclusion_List] := assignedSubstitution[items, items, conclusion, <||>]
assignedSubstitution[{}, _, _, substitution_] := substitution
assignedSubstitution[{{k_, literal_}, rest___}, items_, conclusion_, substitution_] := FirstCase[
	Join[
		Catenate[literalUnifiers[literal, #, substitution] & /@ conclusion],
		Catenate[literalUnifiers[literal, complementLiteral[Last[#]], substitution] & /@ Select[items, First[#] =!= k &]]
	],
	candidate_Association :> With[{found = assignedSubstitution[{rest}, items, conclusion, candidate]}, found /; found =!= None],
	None
]

literalUnifiers[literal_, target_, substitution_] :=
	DeleteCases[DeleteDuplicates[{wordUnifier[literal, target, substitution], wordUnifier[literal, reversedLiteral[target], substitution]}], None]

reversedLiteral[{"Equal", a_, b_}] := {"Equal", b, a}
reversedLiteral[{"Not", {"Equal", a_, b_}}] := {"Not", {"Equal", b, a}}
reversedLiteral[literal_] := literal

complementLiteral[{"Not", atom_}] := atom
complementLiteral[atom_] := {"Not", atom}

(* the most general unifier of two terms or literals of the prover that extends substitution, or None; a frozen
   variable of the conclusion is a constant *)
wordUnifier[left_, right_, substitution_Association] := unifiedTerms[resolvedTerm[left, substitution], resolvedTerm[right, substitution], substitution]

resolvedTerm[{"Variable", variable_String}, substitution_] /; KeyExistsQ[substitution, variable] := resolvedTerm[substitution[variable], substitution]
resolvedTerm[term_, _] := term

unifiedTerms[term_, term_, substitution_] := substitution
unifiedTerms[{"Variable", variable_String}, term_, substitution_] :=
	If[FreeQ[substitutedTerm[term, substitution], {"Variable", variable}], Append[substitution, variable -> term], None]
unifiedTerms[term_, {"Variable", variable_String}, substitution_] := unifiedTerms[{"Variable", variable}, term, substitution]
unifiedTerms[{head : "Apply" | "Atom", word_String, arguments_List}, {head_, word_, others_List}, substitution_] /; Length[arguments] === Length[others] :=
	Fold[If[#1 === None, None, wordUnifier[First[#2], Last[#2], #1]] &, substitution, Transpose[{arguments, others}]]
unifiedTerms[{"Equal", a_, b_}, {"Equal", c_, d_}, substitution_] := Replace[wordUnifier[a, c, substitution], {None -> None, first_ :> wordUnifier[b, d, first]}]
unifiedTerms[{"Not", a_}, {"Not", b_}, substitution_] := wordUnifier[a, b, substitution]
unifiedTerms[_, _, _] := None

substitutedTerm[term_, substitution_] := term //. {"Variable", variable_String} /; KeyExistsQ[substitution, variable] :> substitution[variable]


(* ::Subsection:: *)
(*Case analysis*)


clauseEntailment[parents_List, literals_List] := With[{ids = Table[freshFreeVariable[], Length[literals]]},
	Replace[clauseRefutation[Catenate[MapThread[negatedConclusionFacts, {literals, freeVariable /@ ids}]], parents], {
		None -> None,
		refutation_ /; literals === {} :> refutation,
		refutation_ :> clauseByContradiction[literals, ids, refutation]
	}]
]

(* the fact the negation of a literal of the conclusion gives: P for not P, by double negation *)
negatedConclusionFacts[application[constantReference[HoldComplete[Not], _], proposition_], hypothesis_] :=
	factVariants[{proposition, makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {proposition, hypothesis}]}]
negatedConclusionFacts[literal_, hypothesis_] := factVariants[{notProposition[literal], hypothesis}]

(* a fact with its equation reversed, a = b as b = a and not (a = b) as not (b = a) *)
factVariants[fact : {application[application[application[constantReference[HoldComplete[Equal], levels_], type_], a_], b_], proof_}] :=
	{fact, {equalityProposition[levels, type, b, a], equalitySymmetryProof[levels, type, a, b, proof]}}
factVariants[fact : {application[constantReference[HoldComplete[Not], _], application[application[application[constantReference[HoldComplete[Equal], levels_], type_], a_], b_]], proof_}] := {
	fact,
	{
		notProposition[equalityProposition[levels, type, b, a]],
		Construct[
			lambdaAbstraction,
			HoldComplete["e"],
			equalityProposition[levels, type, b, a],
			Construct[application, proof, equalitySymmetryProof[levels, type, b, a, boundVariable[0]]],
			"Explicit"
		]
	}
}
factVariants[fact_] := {fact}

equalityProposition[levels_, type_, a_, b_] := makeApplication[constantReference[HoldComplete[Equal], levels], {type, a, b}]

equalitySymmetryProof[levels_, type_, a_, b_, proof_] := makeApplication[constantReference[HoldComplete["equalitySymmetry"], levels], {type, a, b, proof}]

(* False from the facts and the clauses {{literal, ...}, proof}: a clause that holds a fact is dropped, the one with
   fewest literals that no fact contradicts is taken apart, and each case ends in a contradiction or goes on with its
   literal as a fact *)
clauseRefutation[facts_List, clauses_List] := With[
	{remaining = Select[clauses, Function[clause, ! IntersectingQ[First[clause], First /@ facts]]]},
	If[ remaining === {},
		None,
		With[{index = First[Ordering[Length[openLiterals[First[#], facts]] & /@ remaining, 1]]},
			With[{chosen = First[Take[remaining, {index}]], others = Drop[remaining, {index}]},
				clauseCases[First[chosen], Last[chosen], Function[{literal, proof},
					Replace[literalConflict[{literal, proof}, facts], None :> clauseRefutation[Join[facts, factVariants[{literal, proof}]], others]]
				]]
			]
		]
	]
]

openLiterals[literals_List, facts_List] := Select[literals, literalConflict[{#, None}, facts] === None &]

(* False from a proof of l1 || (l2 || ...), by the proof of False that branch gives each literal from a proof of it *)
clauseCases[{}, proof_, _] := proof
clauseCases[{literal_}, proof_, branch_] := branch[literal, proof]
clauseCases[{first_, rest__}, proof_, branch_] := With[{left = freshFreeVariable[]},
	Replace[branch[first, freeVariable[left]], {
		None -> None,
		leftCase_ :> With[{right = freshFreeVariable[]},
			Replace[clauseCases[{rest}, freeVariable[right], branch], {
				None -> None,
				rightCase_ :> makeApplication[constantReference[recursorName[HoldComplete[Or]], {}], {
					first,
					clauseProposition[{rest}],
					Construct[lambdaAbstraction, HoldComplete["t"], orProposition[first, clauseProposition[{rest}]], constantReference[HoldComplete[False], {}], "Explicit"],
					Construct[lambdaAbstraction, HoldComplete["h"], first, abstractFreeVariable[leftCase, left], "Explicit"],
					Construct[lambdaAbstraction, HoldComplete["g"], clauseProposition[{rest}], abstractFreeVariable[rightCase, right], "Explicit"],
					proof
				}]
			}]
		]
	}]
]

(* a proof of False from a literal and a fact that contradicts it, or None *)
literalConflict[{constantReference[HoldComplete[False], _], proof_}, _] := proof
literalConflict[{literal : application[constantReference[HoldComplete[Not], _], proposition_], proof_}, facts_List] := Replace[
	FirstCase[facts, {fact_, factProof_} /; fact === proposition :> application[proof, factProof], None],
	None :> arithmeticConflict[{literal, proof}, facts]
]
literalConflict[{literal_, proof_}, facts_List] := Replace[
	FirstCase[facts, {application[constantReference[HoldComplete[Not], _], fact_], factProof_} /; fact === literal :> application[factProof, proof], None],
	None :> arithmeticConflict[{literal, proof}, facts]
]

(* two comparisons or equations of ℕ that contradict each other however each side is normalized: their sum, or the
   combination of an equation and its negation *)
arithmeticConflict[{literal_, proof_}, facts_List] := With[{fact = literalFact[literal, proof]},
	If[ arithmeticFactQ[fact],
		FirstCase[
			facts,
			{other_, otherProof_} :> With[
				{
					contradiction = With[{otherFact = literalFact[other, otherProof]},
						If[ arithmeticFactQ[otherFact],
							ringCertificateContradiction[<|"h1" -> fact, "h2" -> otherFact|>, {{"Complementary", "h1", "h2"}}],
							None
						]
					]
				},
				contradiction /; contradiction =!= None
			],
			None
		],
		None
	]
]

arithmeticFactQ[fact_] := MatchQ[fact, {"LessEqual" | "Less" | "Equal" | "Unequal", _, _, _}]

notProposition[proposition_] := application[constantReference[HoldComplete[Not], {}], proposition]

orProposition[left_, right_] := makeApplication[constantReference[HoldComplete[Or], {}], {left, right}]
