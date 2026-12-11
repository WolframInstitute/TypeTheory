(* ::Package:: *)

(*
Reconstruction: the steps of a prover's refutation proved again, one by one, in the calculus.

A step of a derivation, as tstpDerivation (Proofs/TSTP.wl) reads it, states a clause that follows from the clauses of
its parents. derivationStepProof proves the clause, closed over its variables, from proofs of its parents' clauses
closed over theirs, in three parts:

- Instances. Each parent's variables, renamed apart, get the terms under which every literal of the parent is a
  literal of the conclusion, whose variables are held fixed, or the complement of a literal of another parent: the
  unification of the prover's terms finds them, an equation unified either way round. This covers resolution,
  factoring and instantiation without reading their rules. A literal that unifies with nothing is left to the case
  analysis, and a variable that nothing fixes takes 0 in ℕ, or a variable of the conclusion of its sort.
- Reading. The parents and the conclusion read in the problem's words (derivationClause, Proofs/TPTP.wl), each
  parent's proof applied to the readings of its terms, and each literal of an instance the parent's literal with
  those readings in place of its variables.
- Case analysis. clauseEntailment proves the conclusion l1 || (l2 || ...) by double negation: the negation of each
  literal is a fact, and the parents' instances, taken apart case by case, end every case in a literal that
  contradicts a fact: its negation, an equation reversed, or, for comparisons and equations of ℕ, two facts whose
  sum or combination is a contradiction (the complementary certificates of Proofs/Ring.wl), which absorbs a
  difference in how the prover's arithmetic is normalized at the top of a literal, or one comparison that is false
  alone, 1 < 0, which a normalization drops. Inside an argument, a literal takes the atoms of the facts whose
  arguments of ℕ have the same normal forms as its own (alignedProposition, Proofs/Ring.wl): an instance at 1 reads
  x * 1 where the prover's conclusion reads x.

A step whose reading changes the prover's arithmetic inside an argument, or that needs a theory (a normalization, an
instantiation of a variable of ℕ by an integer that may be negative), gives None: nothing is assumed in its place.

refutationProof composes the steps into the proof of False from the derivation's step $false: each step it depends
on, in the derivation's order, an arithmetic lemma by its certificate, a trichotomy a < b || a == b || b < a by the
antisymmetry of the negated comparisons, any other inference by derivationStepProof from its parents, and a step of
one parent that is no clause, a clausification, by a tableau. The leaves come with their proofs: the premises and the
Skolemized negated conjecture, whose Skolem constants are free variables.

The tableau proves a clause from any first-order formula: the formula's universal variables take the terms under
which its atoms are the clause's, found by unification, and the formula, with the negations of the clause's
literals, is taken apart until every branch contradicts itself. Conjunctions and negated disjunctions give their
parts, disjunctions their cases, implications, negated conjunctions and equivalences the cases of excluded middle, and
existentials and negated universals a witness each, a fresh variable. Nothing here is trusted: the kernel checks every
proof where it is used.

theoremProof proves the conjecture itself, by double negation: its negation is the leaf that the negated conjecture
step cites. A Skolemization is no entailment, so its step is assumed, its Skolem constants free, and eliminated after
the refutation, the last first: the refutation, abstracted over the step's formula and its constants, is a universal
that the tableau instantiates, together with the step's parent, at the parent's witnesses, each constant at the
witness of the variable it was bound for.

The problem the prover reads is printed from propositions of the calculus, and its formulas read back are not those
propositions: a variable of ℕ is a guarded variable of $int, an implication may come back a disjunction, and a sum in
normal form. Given the statement and the premises as propositions, theoremProof bridges each way by the tableau, the
premise with the negation of its axiom as printed and the negated statement with the conjecture as printed, the
quantified variables paired off in order.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[clauseEntailment]
PackageScoped[derivationStepProof]
PackageScoped[refutationProof]
PackageScoped[theoremProof]


(* ::Section:: *)
(*Usage Messages*)


clauseEntailment::usage = "clauseEntailment[{{{literal, ...}, proof}, ...}, {l1, l2, ...}] gives a proof of the clause l1 || (l2 || ...), \
core propositions, from proofs of clauses, each a proof of its literals' disjunction, by case analysis on them, or a proof of False where \
the conclusion has no literals, or None."

derivationStepProof::usage = "derivationStepProof[environment, table, formula, {{parent, proof}, ...}] gives <|\"Proposition\" -> proposition, \
\"Proof\" -> proof|>, the clause formula of a derivation closed over its variables and its proof from the parents' clauses, each formula \
with a proof of its closed proposition, by instances that unification finds and case analysis; or None where the step does not follow so, \
or a Failure \"Unreadable\"."

refutationProof::usage = "refutationProof[environment, table, derivation, <|name -> proof, ...|>] gives <|\"Proposition\" -> False, \
\"Proof\" -> proof|>, the proof of False from the derivation's step $false, each step it depends on proved again from its parents: an \
arithmetic lemma by its certificate, a trichotomy by antisymmetry, another inference by derivationStepProof, and each step the association \
names by the proof it gives, of the step's clause closed over its variables; or a Failure \"Unproved\" that names the first step that does \
not follow."

theoremProof::usage = "theoremProof[environment, table, derivation, <|name -> proof, ...|>] gives <|\"Proposition\" -> proposition, \
\"Proof\" -> proof|>, the derivation's conjecture and its proof by double negation from the refutation of its negation, as refutationProof \
composes it from the premises the association names, and each Skolemization the refutation uses eliminated, its Skolem constants the \
witnesses of the variables they were bound for; or a Failure \"Unproved\". \
theoremProof[environment, table, derivation, <|axiom -> {proposition, proof}, ...|>, statement] proves statement, the closed proposition the \
problem's conjecture was printed from, from the premises, each named as the problem names its axiom, through the tableau where the prover's \
formulas are no readings of the propositions: guards on variables of ℕ, connectives rewritten, arithmetic normalized; an axiom the problem \
adds itself is proved by the tableau alone."


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Steps*)


derivationStepProof[environment_, table_Association, formula_, parents_List] := catchKernelFailure[Module[
	{read, parentClauses, items, target, attempt},
	read = readClause[table, formula];
	parentClauses = MapIndexed[Function[{parent, position}, renamedApart[wordClause[First[parent]], First[position]]], parents];
	items = Catenate[MapIndexed[Function[{clause, position}, {First[position], #} & /@ Last[clause]], parentClauses]];
	target = Last[wordClause[formula]] /. {"Variable", variable_String} :> {"Frozen", variable};
	attempt = Function[useSuperposition, With[{substitution = assignedSubstitution[items, target, useSuperposition]},
		If[ substitution === None,
			None,
			With[
				{
					instances = MapThread[
						parentInstance[
							environment,
							<|"Table" -> table, "Sorts" -> Association[Rule @@@ First[read]], "Variables" -> First[read], "Open" -> Association[Rule @@@ Catenate[First /@ parentClauses]]|>,
							#1,
							#2,
							substitution
						] &,
						{parents, parentClauses}
					]
				},
				Replace[
					clauseEntailment[instances, readProposition[environment, #] & /@ Last[read]],
					{None -> None, proof_ :> closedClauseProof[environment, read, proof]}
				]
			]
		]
	]];
	Replace[attempt[False], None :> attempt[True]]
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

(* the parent's literals and its proof at the terms substitution gives its variables, each read at the sort the
   parent's clause reads that variable at, in the problem's words; step holds the table, the conclusion's variables and
   their sorts, and the types of all the parents' variables *)
parentInstance[environment_, step_Association, {formula_, proof_}, {renamed_List, _}, substitution_] := With[
	{clause = readClause[step["Table"], formula]},
	With[
		{
			terms = MapThread[
				Function[{variable, read}, derivationTerm[step["Table"], step["Sorts"], instanceTerm[step, substitution, First[variable]], Last[read]]],
				{renamed, First[clause]}
			]
		},
		{
			readProposition[environment, #] & /@ (Last[clause] /. Dispatch[MapThread[Rule, {{"Variable", First[#]} & /@ First[clause], terms}]]),
			If[terms === {}, proof, makeApplication[proof, readTerm[environment, #] & /@ terms]]
		}
	]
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
(*Refutations*)


refutationProof[environment_, table_Association, derivation_List, leaves_Association] := catchKernelFailure[With[
	{records = derivationRecords[derivation]},
	With[{last = falseStep[records]},
		<|"Proposition" -> constantReference[HoldComplete[False], {}], "Proof" -> derivationProofs[environment, table, records, leaves, <||>, last][last]|>
	]
]]

theoremProof[environment_, table_Association, derivation_List, leaves_Association] :=
	catchKernelFailure[conjectureProof[environment, table, derivationRecords[derivation], leaves, None]]
theoremProof[environment_, table_Association, derivation_List, premises_Association, statement_] := catchKernelFailure[With[
	{records = derivationRecords[derivation]},
	conjectureProof[environment, table, records, premiseLeaves[environment, table, records, premises], statement]
]]

(* statement, or the conjecture as the derivation states it where statement is None, from the refutation of its
   negation by double negation: the negation h of statement proves the leaf of the step that negates the conjecture,
   through the tableau where the conjecture as printed is no reading of statement. Each Skolemization the refutation
   uses is assumed, a fresh variable its proof, and eliminated, the last first *)
conjectureProof[environment_, table_, records_, leaves_, statement_] := Module[
	{conjecture, negation, reading, target, last, skolemized, hypothesis, assumptions, proofs},
	conjecture = Replace[SelectFirst[Values[records], #["Role"] === "conjecture" &], _Missing :> kernelFailure["Unproved", "The derivation has no conjecture.", {}]];
	negation = Replace[
		SelectFirst[Values[records], Lookup[#, "Parents", {}] === {conjecture["Name"]} && #["Formula"] === {"Not", conjecture["Formula"]} &],
		_Missing :> kernelFailure["Unproved", "No step of the derivation negates the conjecture `1`.", {conjecture["Name"]}]
	];
	reading = readProposition[environment, thrownFailure[derivationFormula[table, conjecture["Formula"]]]];
	target = Replace[statement, None -> reading];
	last = falseStep[records];
	skolemized = Select[Values[records], Lookup[#, "NewSymbols", {}] =!= {} &];
	hypothesis = freshFreeVariable[];
	assumptions = Association[Function[record, record["Name"] -> freshFreeVariable[]] /@ skolemized];
	proofs = derivationProofs[
		environment,
		table,
		records,
		Append[leaves, negation["Name"] -> Replace[
			entailedProof[{notProposition[target], freeVariable[hypothesis]}, notProposition[reading]],
			None :> kernelFailure["Unproved", "The conjecture `1` as the prover printed it does not follow from the statement.", {conjecture["Name"]}]
		]],
		freeVariable /@ assumptions,
		last
	];
	<|
		"Proposition" -> target,
		"Proof" -> makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {
			target,
			Construct[lambdaAbstraction, HoldComplete["h"], notProposition[target], abstractFreeVariable[
				Fold[
					skolemElimination[environment, table, records, proofs, #1, #2, assumptions[#2["Name"]]] &,
					proofs[last],
					Reverse[Select[skolemized, KeyExistsQ[proofs, #["Name"]] &]]
				],
				hypothesis
			], "Explicit"]
		}]
	|>
]

(* the leaves that the premises <|axiom -> {proposition, proof}, ...|> give: each axiom record whose source names a
   premise, by the name the problem gives it, has the premise's proof, through the tableau where the axiom as printed
   is no reading of the premise's proposition. An axiom the problem adds itself, as that the values of a symbol of ℕ
   are at least 0, is proved by the tableau alone where it closes, and is no leaf otherwise *)
premiseLeaves[environment_, table_, records_, premises_Association] := Association[Function[record, If[
	KeyExistsQ[premises, axiomName[record]],
	record["Name"] -> Replace[entailedProof[premises[axiomName[record]], axiomReading[environment, table, record]], None :> kernelFailure[
		"Unproved",
		"The axiom `1` as the prover printed it does not follow from the premise `2`.",
		{record["Name"], axiomName[record]}
	]],
	Replace[
		catchKernelFailure[entailedProof[
			{constantReference[HoldComplete[True], {}], constantReference[HoldComplete["trueIntroduction"], {}]},
			axiomReading[environment, table, record]
		]],
		{None | _Failure -> Nothing, proof_ :> record["Name"] -> proof}
	]
]] /@ Select[Values[records], #["Role"] === "axiom" &]]

axiomReading[environment_, table_, record_] := readProposition[environment, thrownFailure[derivationFormula[table, record["Formula"]]]]

axiomName[record_Association] := Lookup[record, "Axiom", record["Name"]]

(* the records of the derivation's formulas, by name in the derivation's order, its type declarations left out *)
derivationRecords[derivation_List] :=
	Association[Function[record, record["Name"] -> record] /@ Select[derivation, KeyExistsQ[#, "Formula"] && #["Role"] =!= "type" &]]

falseStep[records_Association] := Replace[SelectFirst[Values[records], #["Formula"] === {"False"} &], {
	record_Association :> record["Name"],
	_ :> kernelFailure["Unproved", "The derivation has no step $false.", {}]
}]

(* the proofs of the steps that the step last depends on, in the derivation's order, from the leaves' proofs; a step
   that assumed names has the proof it gives, and its parents are proved for its elimination *)
derivationProofs[environment_, table_, records_, leaves_, assumed_, last_String] := With[
	{needed = neededSteps[records, leaves, last]},
	Fold[
		Function[{proved, name}, Append[proved, name -> If[KeyExistsQ[assumed, name], assumed[name], provedStep[environment, table, records, records[name], proved]]]],
		leaves,
		Select[Keys[records], MemberQ[needed, #] && ! KeyExistsQ[leaves, #] &]
	]
]

(* the names of the steps the step last depends on, through the parents of each step that is no leaf *)
neededSteps[records_Association, leaves_Association, last_String] := FixedPoint[
	Function[names, Union[names, Catenate[Function[name, If[KeyExistsQ[leaves, name], {}, Lookup[Lookup[records, name, <||>], "Parents", {}]]] /@ names]]],
	{last}
]

(* the proof of a step's clause, closed over its variables, from the proofs of the steps before it *)
provedStep[environment_, table_, records_, record_Association, proved_Association] := With[
	{missing = Select[Lookup[record, "Parents", {}], ! KeyExistsQ[proved, #] &]},
	If[ missing =!= {},
		kernelFailure["Unproved", "The step `1` cites `2`, which is no step proved before it.", {record["Name"], First[missing]}],
		Replace[stepProof[environment, table, records, record, proved], {
			step_Association :> step["Proof"],
			_ :> kernelFailure["Unproved", "The step `1` does not follow from its parents.", {record["Name"]}]
		}]
	]
]

stepProof[environment_, table_, _, record_, _] /; KeyExistsQ[record, "Certificate"] :=
	certificateLemmaProof[environment, table, record["Formula"], record["Certificate"]]
(* A prover can omit the certificate for a simple arithmetic clause, such as a natural product being
   nonnegative. Prove the clause from no premises by refuting its negation in the tableau. *)
stepProof[environment_, table_, _, record_, _] /; Lookup[record, "Rule", None] === "arithmetic_lemma" &&
		! KeyExistsQ[record, "Certificate"] && Lookup[record, "Parents", {}] === {} :=
	catchKernelFailure[formulasClauseProof[environment, table, {}, record["Formula"]]]
stepProof[environment_, table_, _, record_, _] /; Lookup[record, "Rule", None] === "trichotomy" := trichotomyProof[environment, table, record["Formula"]]
stepProof[environment_, table_, records_, record_, proved_] /; Lookup[record, "Parents", {}] =!= {} := With[
	{parents = Function[parent, {Lookup[Lookup[records, parent, <||>], "Formula", None], proved[parent]}] /@ record["Parents"]},
	Replace[
		Replace[derivationStepProof[environment, table, record["Formula"], parents], _Failure -> None],
		None :> If[ MatchQ[parents, {_}],
			Replace[catchKernelFailure[formulaClauseProof[environment, table, First[parents], record["Formula"]]], _Failure -> None],
			Replace[catchKernelFailure[formulasClauseProof[environment, table, parents, record["Formula"]]], _Failure -> None]
		]
	]
]
stepProof[___] := None

(* a < b || a == b || b < a, its literals in any order and either way round: the negations of the two comparisons give
   an equation by antisymmetry, which the negation of the third contradicts *)
trichotomyProof[environment_, table_, formula_] := FirstCase[
	Permutations[{"h1", "h2", "h3"}],
	{first_, second_, third_} :> With[
		{proof = certificateLemmaProof[environment, table, formula, {{"Antisymmetry", "a1", first, second}, {"Complementary", "a1", third}}]},
		proof /; AssociationQ[proof]
	],
	None
]


(* ::Subsection:: *)
(*Formulas*)


(* the clause formula, closed over its variables, from a parent that is any first-order formula with a proof of its
   proposition, as a clausification gives it: the parent's universal variables take the terms under which its atoms
   are the clause's, which unification finds with the clause's variables held fixed, and the tableau of the parent
   and the negations of the clause's literals closes *)
formulaClauseProof[environment_, table_, {parent_, proof_}, formula_] := Module[
	{read, literals, binders, step, substitution, instances, ids},
	read = readClause[table, formula];
	literals = readProposition[environment, #] & /@ Last[read];
	binders = Catenate[Cases[{parent}, {"ForAll" | "Exists", bound_List, _} :> bound, Infinity]];
	step = <|"Table" -> table, "Sorts" -> Association[Rule @@@ First[read]], "Variables" -> First[read], "Open" -> Association[Rule @@@ binders]|>;
	substitution = assignedSubstitution[
		{1, #} & /@ formulaAtoms[parent],
		formulaAtoms[formula] /. {"Variable", variable_String} :> {"Frozen", variable}
	];
	If[ substitution === None,
		None,
		instances = Association[Function[binder, variableBinder[First[binder]] -> {readTerm[environment, derivationTerm[
			table,
			step["Sorts"],
			instanceTerm[step, substitution, First[binder]],
			derivationPlaceSort[table, parent, {"Variable", First[binder]}, Last[binder]]
		]]}] /@ binders];
		ids = Table[freshFreeVariable[], Length[literals]];
		Replace[
			formulaRefutation[
				Join[
					Catenate[MapThread[negatedConclusionFacts, {literals, freeVariable /@ ids}]],
					{{readProposition[environment, thrownFailure[derivationFormula[table, parent]]], proof}}
				],
				instances
			],
			{
				None -> None,
				refutation_ :> closedClauseProof[environment, read, If[literals === {}, refutation, clauseByContradiction[literals, ids, refutation]]]
			}
		]
	]
]

(* the clause formula, closed over its variables, from several parents, first-order formulas each with a proof of its
   proposition, as a theory normalization gives it from a clause and the definitions it unfolds: each universal variable
   of a parent takes every term under which an atom of that parent is an atom of the clause or a ground atom of another
   parent, which unification finds with the clause's variables held fixed, as a definition unfolds at each of its uses,
   and the tableau of the parents and the negations of the clause's literals closes *)
formulasClauseProof[environment_, table_, parents_List, formula_] := Module[
	{read, literals, sorts, targets, instances, ids},
	read = readClause[table, formula];
	literals = readProposition[environment, #] & /@ Last[read];
	sorts = Association[Rule @@@ First[read]];
	targets = instanceTargets[First /@ parents, formulaAtoms[formula] /. {"Variable", variable_String} :> {"Frozen", variable}];
	instances = Merge[parentFormulaInstances[environment, table, sorts, First[#], targets, Identity] & /@ parents, Composition[DeleteDuplicates, Catenate]];
	ids = Table[freshFreeVariable[], Length[literals]];
	Replace[
		formulaRefutation[
			Join[
				Catenate[MapThread[negatedConclusionFacts, {literals, freeVariable /@ ids}]],
				Function[parent, {readProposition[environment, thrownFailure[derivationFormula[table, First[parent]]]], Last[parent]}] /@ parents
			],
			instances
		],
		{
			None -> None,
			refutation_ :> closedClauseProof[environment, read, If[literals === {}, refutation, clauseByContradiction[literals, ids, refutation]]]
		}
	]
]

(* the ground atoms the parents' atoms unify with: the targets, and all of a parent's atoms at each substitution that
   unifies one of them with a ground atom found so far, those it makes ground, as a definition's other side at the
   instance its one side takes, which another definition's atom then unifies with; three rounds at most *)
instanceTargets[parents_List, targets_List] := FixedPoint[
	Function[found, Union[found, Catenate[Function[parent, groundInstances[parent, found]] /@ parents]]],
	Union[targets, Select[Catenate[formulaAtoms /@ parents], FreeQ[#, {"Variable", _}] &]],
	3
]

groundInstances[parent_, targets_List] := With[{atoms = formulaAtoms[parent]},
	Select[
		Catenate[Function[unifier, substitutedTerm[#, unifier] & /@ atoms] /@ Catenate[Catenate[Outer[literalUnifiers[#1, #2, <||>] &, atoms, targets, 1]]]],
		FreeQ[#, {"Variable", _}] &
	]
]

(* <|binder -> {term, ...}|>: the terms each universal variable of a parent takes where an atom of the parent unifies
   with a target, each read at the sort the parent's reading gives the variable and given to transform; a term
   unification leaves a variable of the parent in, or that does not read at that sort, is none *)
parentFormulaInstances[environment_, table_, sorts_, parent_, targets_List, transform_] := With[
	{
		binders = Catenate[Cases[{parent}, {"ForAll" | "Exists", bound_List, _} :> bound, Infinity]],
		unifiers = Catenate[Catenate[Outer[literalUnifiers[#1, #2, <||>] &, formulaAtoms[parent], targets, 1]]]
	},
	Association[Function[binder, variableBinder[First[binder]] -> DeleteDuplicates[Cases[
		Function[unifier, With[{term = substitutedTerm[{"Variable", First[binder]}, unifier]},
			If[ FreeQ[term, {"Variable", _}],
				Replace[
					catchKernelFailure[readTerm[environment, derivationTerm[
						table,
						sorts,
						term /. {"Frozen", name_String} :> {"Variable", name},
						derivationPlaceSort[table, parent, {"Variable", First[binder]}, Last[binder]]
					]]],
					read : Except[_Failure] :> transform[read]
				],
				None
			]
		]] /@ unifiers,
		Except[None | _Failure]
	]]] /@ binders]
]

(* the atoms of a formula of the derivation, its predicates applied and its equations *)
formulaAtoms[formula_] := Cases[{formula}, atom : {"Atom", _String, _List} | {"Equal", _, _} :> atom, Infinity]

(* a proof of False from the formulas {proposition, proof}, closed core propositions, by a tableau: a literal is a fact
   or contradicts one; a conjunction, a negated disjunction, a double negation, a negated implication and an
   equivalence give their parts; an existential and a negated universal give a witness, a fresh variable; a universal
   and a negated existential give their instances at the terms that instances gives their variable's name; a
   disjunction, an implication and a negated conjunction give a case each, the last two by excluded middle; or None
   where a case stays open *)
formulaRefutation[formulas_List, instances_Association] := tableauRefutation[{}, formulas, instances]

tableauRefutation[_, {}, _] := None
tableauRefutation[facts_List, formulas_List, instances_] := With[
	{index = First[Ordering[formulaRank[formulaShape[First[#]], instances] & /@ formulas, 1]]},
	tableauStep[facts, First[Take[formulas, {index}]], Drop[formulas, {index}], instances]
]

(* the shape of a proposition, the rule of the tableau that takes it apart *)
formulaShape[constantReference[HoldComplete[False], _]] := {"False"}
formulaShape[constantReference[HoldComplete[True], _]] := {"True"}
formulaShape[application[application[constantReference[HoldComplete[connective : And | Or | Equivalent], _], a_], b_]] := {SymbolName[connective], a, b}
formulaShape[application[application[constantReference[HoldComplete[Exists], levels_], type_], predicate : lambdaAbstraction[_, _, _, _]]] :=
	{"Exists", levels, type, predicate}
formulaShape[dependentFunctionType[name_, domain_, body_, _]] := If[boundVariableOccursQ[body, 0], {"ForAll", name, domain, body}, {"Implies", domain, body}]
formulaShape[application[constantReference[HoldComplete[Not], _], application[constantReference[HoldComplete[Not], _], positive_]]] := {"NotNot", positive}
formulaShape[application[constantReference[HoldComplete[Not], _], inner_]] := Replace[formulaShape[inner], {
	{"False"} -> {"True"},
	{"True"} -> {"NotTrue"},
	{connective : "And" | "Or" | "Equivalent" | "Implies", a_, b_} :> {"Not" <> connective, a, b},
	{"Exists", levels_, type_, predicate_} :> {"NotExists", levels, type, predicate},
	{"ForAll", name_, domain_, body_} :> {"NotForAll", name, domain, body},
	_ -> {"Literal"}
}]
formulaShape[_] := {"Literal"}

(* universals and negated existentials with ready instance terms run before branching so clauses are not duplicated;
   those with no ready terms yet wait until after branching exposes any nested witness they depend on *)
formulaRank[{"False" | "True" | "NotTrue" | "Literal", ___}, _] := 0
formulaRank[{"And" | "NotOr" | "NotNot" | "NotImplies" | "Equivalent", ___}, _] := 1
formulaRank[{"Exists" | "NotForAll", ___}, _] := 2
formulaRank[{"ForAll", binder_, _, _}, instances_] := If[instanceTerms[instances, binder] === {}, 5, 3]
formulaRank[{"NotExists", _, _, lambdaAbstraction[binder_, _, _, _]}, instances_] := If[instanceTerms[instances, binder] === {}, 5, 3]
formulaRank[{"ForAll" | "NotExists", ___}, _] := 5
formulaRank[_, _] := 4

tableauStep[facts_, {proposition_, proof_}, rest_, instances_] := With[{continue = tableauRefutation[facts, Join[#, rest], instances] &},
	Replace[formulaShape[proposition], {
		{"False"} :> proof,
		{"True"} :> continue[{}],
		{"NotTrue"} :> application[proof, constantReference[HoldComplete["trueIntroduction"], {}]],
		{"Literal"} :> With[{aligned = alignedProposition[proposition, proof, First /@ facts]},
			Replace[literalConflict[aligned, facts], None :> tableauRefutation[Join[facts, factVariants[aligned]], rest, instances]]
		],
		{"And", a_, b_} :> continue[{
			{a, makeApplication[constantReference[HoldComplete["andEliminationLeft"], {}], {a, b, proof}]},
			{b, makeApplication[constantReference[HoldComplete["andEliminationRight"], {}], {a, b, proof}]}
		}],
		{"NotOr", a_, b_} :> continue[{
			{notProposition[a], Construct[lambdaAbstraction, HoldComplete["x"], a, Construct[application, proof, makeApplication[constantReference[HoldComplete["orIntroductionLeft"], {}], {a, b, boundVariable[0]}]], "Explicit"]},
			{notProposition[b], Construct[lambdaAbstraction, HoldComplete["y"], b, Construct[application, proof, makeApplication[constantReference[HoldComplete["orIntroductionRight"], {}], {a, b, boundVariable[0]}]], "Explicit"]}
		}],
		{"NotNot", a_} :> continue[{{a, makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {a, proof}]}}],
		{"NotImplies", a_, b_} :> continue[{
			{a, makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {
				a,
				Construct[lambdaAbstraction, HoldComplete["n"], notProposition[a], Construct[application, proof, Construct[
					lambdaAbstraction,
					HoldComplete["x"],
					a,
					makeApplication[constantReference[HoldComplete["falseElimination"], {}], {b, application[boundVariable[1], boundVariable[0]]}],
					"Explicit"
				]], "Explicit"]
			}]},
			{notProposition[b], Construct[lambdaAbstraction, HoldComplete["y"], b, Construct[application, proof, Construct[lambdaAbstraction, HoldComplete["x"], a, boundVariable[1], "Explicit"]], "Explicit"]}
		}],
		{"Equivalent", a_, b_} :> continue[{
			{impliesProposition[a, b], makeApplication[constantReference[HoldComplete["equivalentForward"], {}], {a, b, proof}]},
			{impliesProposition[b, a], makeApplication[constantReference[HoldComplete["equivalentBackward"], {}], {a, b, proof}]}
		}],
		{"Exists", levels_, type_, predicate_} :> witnessRefutation[facts, rest, instances, proposition, proof, {levels, type, predicate}],
		{"NotForAll", name_, domain_, body_} :> witnessRefutation[facts, rest, instances, proposition, proof, {name, domain, body}],
		{"ForAll", binder_, _, body_} :> continue[Function[term, {instantiateBoundVariable[body, term], application[proof, term]}] /@ instanceTerms[instances, binder]],
		{"NotExists", levels_, type_, predicate : lambdaAbstraction[binder_, _, body_, _]} :> continue[Function[term, With[{instance = instantiateBoundVariable[body, term]},
			{
				notProposition[instance],
				Construct[lambdaAbstraction, HoldComplete["h"], instance, Construct[application, proof, makeApplication[
					constantReference[HoldComplete["existsIntroduction"], levels],
					{type, predicate, term, boundVariable[0]}
				]], "Explicit"]
			}
		]] /@ instanceTerms[instances, binder]],
		{"Or", a_, b_} :> tableauCases[a, b, proof, facts, rest, instances, {{a, #}} &, {{b, #}} &],
		{"Implies", a_, b_} :> tableauCases[
			a,
			notProposition[a],
			makeApplication[constantReference[HoldComplete["excludedMiddle"], {}], {a}],
			facts,
			rest,
			instances,
			{{a, #}, {b, application[proof, #]}} &,
			{{notProposition[a], #}} &
		],
		{"NotAnd", a_, b_} :> tableauCases[
			a,
			notProposition[a],
			makeApplication[constantReference[HoldComplete["excludedMiddle"], {}], {a}],
			facts,
			rest,
			instances,
			Function[x, {{a, x}, {notProposition[b], Construct[lambdaAbstraction, HoldComplete["y"], b, Construct[application, proof, makeApplication[
				constantReference[HoldComplete["andIntroduction"], {}],
				{a, b, x, boundVariable[0]}
			]], "Explicit"]}}],
			{{notProposition[a], #}} &
		],
		(* a and not b, or not a and b: either way the equivalence, introduced from the case, contradicts the proof *)
		{"NotEquivalent", a_, b_} :> tableauCases[
			a,
			notProposition[a],
			makeApplication[constantReference[HoldComplete["excludedMiddle"], {}], {a}],
			facts,
			rest,
			instances,
			Function[x, {{a, x}, {notProposition[b], Construct[lambdaAbstraction, HoldComplete["y"], b, Construct[application, proof, makeApplication[
				constantReference[HoldComplete["equivalentIntroduction"], {}],
				{a, b, Construct[lambdaAbstraction, HoldComplete["z"], a, boundVariable[1], "Explicit"], Construct[lambdaAbstraction, HoldComplete["z"], b, x, "Explicit"]}
			]], "Explicit"]}}],
			Function[x, {{notProposition[a], x}, {b, makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {
				b,
				Construct[lambdaAbstraction, HoldComplete["n"], notProposition[b], Construct[application, proof, makeApplication[
					constantReference[HoldComplete["equivalentIntroduction"], {}],
					{
						a,
						b,
						Construct[lambdaAbstraction, HoldComplete["z"], a, makeApplication[constantReference[HoldComplete["falseElimination"], {}], {b, Construct[application, x, boundVariable[0]]}], "Explicit"],
						Construct[lambdaAbstraction, HoldComplete["z"], b, makeApplication[constantReference[HoldComplete["falseElimination"], {}], {a, Construct[application, boundVariable[1], boundVariable[0]]}], "Explicit"]
					}
				]], "Explicit"]
			}]}}]
		],
		_ -> None
	}]
]

(* the terms a universal's variable, its binder HoldComplete[name], takes: those instances gives its name, a witness
   that a binder of instances stands for as {"Witness", binder}, in them too, and none whose witness is not found yet;
   the witnesses found are rules with evaluated values, since a term's application holds what is spliced into it *)
instanceTerms[instances_, binder_HoldComplete] := With[{witnesses = Normal[KeySelect[instances, MatchQ[{"Witness", _HoldComplete}]]]},
	Select[ReplaceAll[witnesses] /@ Lookup[instances, Key[binder], {}], FreeQ[#, {"Witness", _HoldComplete}] &]
]
instanceTerms[_, _] := {}

(* False from a proof of a || b, each case refuted with what the case gives, proof of its side given *)
tableauCases[a_, b_, proof_, facts_, rest_, instances_, leftFormulas_, rightFormulas_] := With[{left = freshFreeVariable[], right = freshFreeVariable[]},
	Replace[
		{
			tableauRefutation[facts, Join[leftFormulas[freeVariable[left]], rest], instances],
			tableauRefutation[facts, Join[rightFormulas[freeVariable[right]], rest], instances]
		},
		{
			{leftCase : Except[None], rightCase : Except[None]} :> makeApplication[constantReference[recursorName[HoldComplete[Or]], {}], {
				a,
				b,
				Construct[lambdaAbstraction, HoldComplete["t"], orProposition[a, b], constantReference[HoldComplete[False], {}], "Explicit"],
				Construct[lambdaAbstraction, HoldComplete["h"], a, abstractFreeVariable[leftCase, left], "Explicit"],
				Construct[lambdaAbstraction, HoldComplete["g"], b, abstractFreeVariable[rightCase, right], "Explicit"],
				proof
			}],
			_ -> None
		}
	]
]

(* False from an existential, or a negated universal, by a witness w, a fresh variable that instances then holds
   under {"Witness", name} for the quantified variable's name, and the proof h that it is one, a free variable of the
   case's refutation; abstracted, the refutation is the minor premise of the existential's recursor, or proves the
   universal that the negated one refutes, each instance by double negation *)
witnessRefutation[facts_, rest_, instances_, proposition_, proof_, {levels_List, type_, predicate : lambdaAbstraction[binder_, _, body_, _]}] := With[
	{witness = freshFreeVariable[], hypothesis = freshFreeVariable[]},
	With[{instance = instantiateBoundVariable[body, freeVariable[witness]]},
		Replace[
			tableauRefutation[facts, Append[rest, {instance, freeVariable[hypothesis]}], witnessInstances[instances, binder, witness]],
			refutation : Except[None] :> makeApplication[constantReference[recursorName[HoldComplete[Exists]], levels], {
				type,
				predicate,
				Construct[lambdaAbstraction, HoldComplete["t"], proposition, constantReference[HoldComplete[False], {}], "Explicit"],
				Construct[lambdaAbstraction, binder, type, abstractFreeVariable[
					Construct[lambdaAbstraction, HoldComplete["h"], instance, abstractFreeVariable[refutation, hypothesis], "Explicit"],
					witness
				], "Explicit"],
				proof
			}]
		]
	]
]
witnessRefutation[facts_, rest_, instances_, _, proof_, {binder_HoldComplete, domain_, body_}] := With[
	{witness = freshFreeVariable[], hypothesis = freshFreeVariable[]},
	With[{instance = instantiateBoundVariable[body, freeVariable[witness]]},
		Replace[
			tableauRefutation[facts, Append[rest, {notProposition[instance], freeVariable[hypothesis]}], witnessInstances[instances, binder, witness]],
			refutation : Except[None] :> Construct[application, proof, Construct[lambdaAbstraction, binder, domain, abstractFreeVariable[
				makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {
					instance,
					Construct[lambdaAbstraction, HoldComplete["h"], notProposition[instance], abstractFreeVariable[refutation, hypothesis], "Explicit"]
				}],
				witness
			], "Explicit"]]
		]
	]
]

(* the binder of a variable of the derivation, as propositionOf names it *)
variableBinder[variable_String] := HoldComplete[variable]

(* instances with the witness of the binder under {"Witness", binder} *)
witnessInstances[instances_, binder_HoldComplete, witness_] := Append[instances, {"Witness", binder} -> freeVariable[witness]]
witnessInstances[instances_, _, _] := instances

impliesProposition[a_, b_] := Construct[dependentFunctionType, HoldComplete["hypothesis"], a, b, "Explicit"]

(* a proof of the proposition to from {from, proof}, two closed first-order propositions that state the same up to how
   a problem prints it, guards on its variables of ℕ, connectives rewritten and its arithmetic normalized, by double
   negation and the tableau of from and the negation of to; their quantified variables pair off in order, each the
   instance of the other where the other gives a witness. None where the tableau does not close *)
entailedProof[{from_, proof_}, to_] /; from === to := proof
entailedProof[{from_, proof_}, to_] := With[{negation = freshFreeVariable[]},
	Replace[formulaRefutation[{{from, proof}, {notProposition[to], freeVariable[negation]}}, pairedInstances[from, to]], {
		None -> None,
		refutation_ :> makeApplication[constantReference[HoldComplete["doubleNegationElimination"], {}], {
			to,
			Construct[lambdaAbstraction, HoldComplete["n"], notProposition[to], abstractFreeVariable[refutation, negation], "Explicit"]
		}]
	}]
]

(* instances under which the quantified variables of two propositions of the same shape pair off in order: each binder
   takes the witness of the other, which whichever of them the tableau takes apart into a witness gives *)
pairedInstances[from_, to_] := With[{left = quantifiedBinders[from], right = quantifiedBinders[to]},
	If[ Length[left] =!= Length[right],
		<||>,
		GroupBy[
			Join[MapThread[#1 -> {"Witness", #2} &, {left, right}], MapThread[#2 -> {"Witness", #1} &, {left, right}]],
			First -> Last,
			DeleteDuplicates
		]
	]
]

(* the binders of a proposition's universals and existentials, in the order they are written *)
quantifiedBinders[dependentFunctionType[binder_, domain_, body_, _]] :=
	Join[quantifiedBinders[domain], If[boundVariableOccursQ[body, 0], {binder}, {}], quantifiedBinders[body]]
quantifiedBinders[lambdaAbstraction[binder_, _, body_, _]] := Prepend[quantifiedBinders[body], binder]
quantifiedBinders[application[function_, argument_]] := Join[quantifiedBinders[function], quantifiedBinders[argument]]
quantifiedBinders[_] := {}


(* ::Subsection:: *)
(*Skolemizations*)


(* refutation with the Skolemization record eliminated, its assumption the free variable assumption: abstracted over
   the step's formula and its Skolem constants, the refutation proves the universal c1, ... (formula => False), which
   the tableau instantiates, with the step's first parent, at that parent's witnesses, each constant at the witness of
   the variable that the step binds to it, and with the step's other parents, the definitions it unfolds; a step that
   introduces anything else, a Skolem function, is not eliminated *)
skolemElimination[environment_, table_, records_, proofs_, refutation_, record_, assumption_] := Module[
	{constants, parent, others, formula, universal, witnesses, targets},
	constants = Cases[
		Normal[Lookup[record, "Bindings", <||>]],
		(variable_String -> {"Apply", word_String, {}}) /; KeyExistsQ[Lookup[table, "Constants", <||>], word] :> {variable, word}
	];
	If[ Sort[Last /@ constants] =!= Sort[record["NewSymbols"]] || Lookup[record, "Parents", {}] === {},
		kernelFailure["Unproved", "The Skolemization `1` introduces symbols that are no constants bound to variables of its first parent.", {record["Name"]}]
	];
	parent = First[record["Parents"]];
	(* the other parents, as the definitions the prover unfolds while it Skolemizes, are facts of the tableau at the
	   terms their atoms unify with, a Skolem constant in them the witness it is bound to *)
	others = Rest[record["Parents"]];
	formula = thrownFailure[derivationFormula[table, record["Formula"]]];
	universal = readProposition[environment, Fold[{"ForAll", Last[#2], table["Constants"][Last[#2]], #1} &, {"Implies", formula, {"False"}}, Reverse[constants]]];
	witnesses = Function[constant, freeVariable[constantIdentifier[environment, Last[constant]]] -> {"Witness", variableBinder[First[constant]]}] /@ constants;
	targets = instanceTargets[records[#]["Formula"] & /@ others, formulaAtoms[record["Formula"]]];
	Replace[
		formulaRefutation[
			Join[{
				{readProposition[environment, thrownFailure[derivationFormula[table, records[parent]["Formula"]]]], proofs[parent]},
				{universal, Fold[
					Function[{proof, constant}, Construct[
						lambdaAbstraction,
						variableBinder[First[constant]],
						Last[constant],
						abstractFreeVariable[proof, constantIdentifier[environment, First[constant]]],
						"Explicit"
					]],
					Construct[lambdaAbstraction, HoldComplete["s"], readProposition[environment, formula], abstractFreeVariable[refutation, assumption], "Explicit"],
					Reverse[MapThread[List, {Last /@ constants, binderDomains[universal, Length[constants]]}]]
				]}
			}, Function[other, {readProposition[environment, thrownFailure[derivationFormula[table, records[other]["Formula"]]]], proofs[other]}] /@ others],
			Join[
				Merge[
					parentFormulaInstances[environment, table, <||>, records[#]["Formula"], targets, ReplaceAll[witnesses]] & /@ others,
					Composition[DeleteDuplicates, Catenate]
				],
				Association[Function[constant, variableBinder[Last[constant]] -> {{"Witness", variableBinder[First[constant]]}}] /@ constants]
			]
		],
		None :> kernelFailure["Unproved", "The Skolemization `1` does not follow from `2` at the witnesses its bindings name.", {record["Name"], parent}]
	]
]

(* the free variable a Skolem constant reads as *)
constantIdentifier[environment_, word_String] := Replace[readTerm[environment, {"Variable", word}], {
	freeVariable[identifier_] :> identifier,
	term_ :> kernelFailure["Unreadable", "The constant `1` reads as `2`, no variable.", {word, Short[term]}]
}]

(* the domains of a proposition's first n binders *)
binderDomains[dependentFunctionType[_, domain_, body_, _], n_Integer] /; n > 0 := Prepend[binderDomains[body, n - 1], domain]
binderDomains[_, _] := {}


(* ::Subsection:: *)
(*Instances*)


(* a substitution under which each {k, literal} of the parents is a literal of the conclusion or the complement of a
   literal of another parent (or, when useSuperposition is True, becomes one after rewriting a subterm along a positive
   equality of another parent), found by unification, the first that the search meets, or None; a literal that unifies
   with none under any substitution, as 1 < 0 that a normalization drops, is left to the case analysis *)
assignedSubstitution[items_List, conclusion_List] := assignedSubstitution[items, conclusion, False]
assignedSubstitution[items_List, conclusion_List, useSuperposition : True | False] :=
	assignedSubstitution[Select[items, literalCandidates[#, items, conclusion, <||>, useSuperposition] =!= {} &], items, conclusion, <||>, useSuperposition]
assignedSubstitution[{}, _, _, substitution_, _] := substitution
assignedSubstitution[{item_, rest___}, items_, conclusion_, substitution_, useSuperposition_] := FirstCase[
	literalCandidates[item, items, conclusion, substitution, useSuperposition],
	candidate_Association :> With[{found = assignedSubstitution[{rest}, items, conclusion, candidate, useSuperposition]}, found /; found =!= None],
	None
]

literalCandidates[{k_, literal_}, items_, conclusion_, substitution_, useSuperposition_] := DeleteDuplicates[Join[
	Catenate[literalUnifiers[literal, #, substitution] & /@ conclusion],
	Catenate[literalUnifiers[literal, complementLiteral[Last[#]], substitution] & /@ Select[items, First[#] =!= k &]],
	If[useSuperposition, superpositionCandidates[{k, literal}, items, conclusion, substitution], {}]
]]

superpositionCandidates[{k_, literal_}, items_, conclusion_, substitution_] := With[
	{
		equalities = Cases[items, {j_, {"Equal", a_, b_}} /; j =!= k :> {j, a, b}],
		positions = Position[literal, {"Apply", _, _} | {"Integer", _}]
	},
	Catenate[Function[eq, Replace[eq, {j_, a_, b_} :> With[
		{targets = Join[conclusion, complementLiteral[Last[#]] & /@ Select[items, First[#] =!= k && First[#] =!= j &]]},
		Catenate[Function[position,
			With[{subterm = Extract[literal, position]},
				Join[
					superpositionDirection[literal, position, subterm, a, b, targets, substitution],
					superpositionDirection[literal, position, subterm, b, a, targets, substitution]
				]
			]
		] /@ positions]
	]]] /@ equalities]
]

superpositionDirection[literal_, position_, subterm_, from_, to_, targets_, substitution_] := Replace[
	wordUnifier[subterm, from, substitution],
	{
		None -> {},
		unified_Association :> With[{rewritten = ReplacePart[literal, position -> to]},
			Catenate[literalUnifiers[rewritten, #, unified] & /@ targets]
		]
	}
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
   literal as a fact; the literal first takes the facts' atoms where its arguments of ℕ differ from theirs only by the
   laws of the ring, as an instance at 1 gives x * 1 where the prover reads x *)
clauseRefutation[facts_List, clauses_List] := With[
	{remaining = Select[clauses, Function[clause, ! IntersectingQ[First[clause], First /@ facts]]]},
	If[ remaining === {},
		None,
		With[{index = First[Ordering[Length[openLiterals[First[#], facts]] & /@ remaining, 1]]},
			With[{chosen = First[Take[remaining, {index}]], others = Drop[remaining, {index}]},
				clauseCases[First[chosen], Last[chosen], Function[{literal, proof},
					With[{aligned = alignedProposition[literal, proof, First /@ facts]},
						Replace[literalConflict[aligned, facts], None :> clauseRefutation[Join[facts, factVariants[aligned]], others]]
					]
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
	None :> Replace[arithmeticConflict[{literal, proof}, facts], None :> equalityConflict[{literal, proof}, facts]]
]
literalConflict[{literal_, proof_}, facts_List] := Replace[
	FirstCase[facts, {application[constantReference[HoldComplete[Not], _], fact_], factProof_} /; fact === literal :> application[factProof, proof], None],
	None :> Replace[arithmeticConflict[{literal, proof}, facts], None :> equalityConflict[{literal, proof}, facts]]
]

(* a contradiction from a positive equality a == b and two facts P[a] and Not[P[b]], proved by equalitySubstitution *)
equalityConflict[{application[constantReference[HoldComplete[Not], _], application[application[application[constantReference[HoldComplete[Equal], levels_], type_], a_], a_]], proof_}, _] :=
	application[proof, makeApplication[constantReference[HoldComplete["equalityReflexivity"], levels], {type, a}]]
equalityConflict[{application[constantReference[HoldComplete[Not], _], proposition_], proof_}, facts_List] :=
	FirstCase[
		facts,
		{application[application[application[constantReference[HoldComplete[Equal], levels_], type_], a_], b_], eqProof_} :> With[
			{found = FirstCase[
				facts,
				{other_, otherProof_} :> With[
					{step = equalitySubstitutionContradiction[levels, type, a, b, eqProof, other, otherProof, proposition, proof]},
					step /; step =!= None
				],
				None
			]},
			found /; found =!= None
		],
		None
	]
equalityConflict[{literal : application[application[application[constantReference[HoldComplete[Equal], levels_], type_], a_], b_], proof_}, facts_List] := Replace[
	equalityFactConflict[levels, type, a, b, proof, facts],
	None :> Replace[
		equalityFactConflict[levels, type, b, a, equalitySymmetryProof[levels, type, a, b, proof], facts],
		None :> positiveEqualityConflict[{literal, proof}, facts]
	]
]
equalityConflict[fact_, facts_List] := positiveEqualityConflict[fact, facts]

positiveEqualityConflict[{literal_, proof_}, facts_List] := FirstCase[
	facts,
	{application[application[application[constantReference[HoldComplete[Equal], levels_], type_], a_], b_], eqProof_} :> With[
		{found = FirstCase[
			facts,
			{application[constantReference[HoldComplete[Not], _], target_], targetProof_} :> With[
				{step = equalitySubstitutionContradiction[levels, type, a, b, eqProof, literal, proof, target, targetProof]},
				step /; step =!= None
			],
			None
		]},
		found /; found =!= None
	],
	None
]

equalityFactConflict[levels_, type_, a_, b_, eqProof_, facts_List] := FirstCase[
	facts,
	{application[constantReference[HoldComplete[Not], _], target_], targetProof_} :> With[
		{found = FirstCase[
			facts,
			{other_, otherProof_} :> With[
				{step = equalitySubstitutionContradiction[levels, type, a, b, eqProof, other, otherProof, target, targetProof]},
				step /; step =!= None
			],
			None
		]},
		found /; found =!= None
	],
	None
]

equalitySubstitutionContradiction[levels_, type_, a_, b_, eqProof_, source_, sourceProof_, target_, targetProof_] :=
	If[ source === target || a === b || looseBoundRange[source] > 0 || looseBoundRange[target] > 0 || looseBoundRange[a] > 0 || looseBoundRange[b] > 0,
		None,
		With[{body = equalityMotiveBody[source, target, a, b, 0]},
			If[ body === None || ! boundVariableOccursQ[body, 0],
				None,
				application[
					targetProof,
					makeApplication[constantReference[HoldComplete["equalitySubstitution"], levels], {
						type,
						Construct[lambdaAbstraction, HoldComplete["x"], type, body, "Explicit"],
						a,
						b,
						eqProof,
						sourceProof
					}]
				]
			]
		]
	]

equalityMotiveBody[term_, term_, _, _, _] := term
equalityMotiveBody[a_, b_, a_, b_, depth_] := boundVariable[depth]
equalityMotiveBody[application[f1_, x1_], application[f2_, x2_], a_, b_, depth_] := With[
	{f = equalityMotiveBody[f1, f2, a, b, depth], x = equalityMotiveBody[x1, x2, a, b, depth]},
	If[f === None || x === None, None, Construct[application, f, x]]
]
equalityMotiveBody[_, _, _, _, _] := None

(* a comparison or equation of ℕ false alone, 1 < 0 or x < 0, or two that contradict each other however each side is
   normalized: their sum, or the combination of an equation and its negation *)
arithmeticConflict[{literal_, proof_}, facts_List] := With[{fact = literalFact[literal, proof]},
	If[ arithmeticFactQ[fact],
		Replace[aloneContradiction[fact], None :> FirstCase[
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
		]],
		None
	]
]

arithmeticFactQ[fact_] := MatchQ[fact, {"LessEqual" | "Less" | "Equal" | "Unequal", _, _, _}]

(* a fact of ℕ false alone: its sum, 1 < 0, or for a comparison its sum with 0 <= a for its smaller side a, x < 0, the
   guard a problem in TFA puts on a variable of ℕ *)
aloneContradiction[fact_] := Replace[ringCertificateContradiction[<|"h1" -> fact|>, {{"Sum", {{"h1", 1}}, 0}}], None :> nonnegativeContradiction[fact]]

nonnegativeContradiction[{kind : "Less" | "LessEqual", smaller_, larger_, proof_}] := ringCertificateContradiction[
	<|
		"h1" -> {kind, smaller, larger, proof},
		"h2" -> {"LessEqual", naturalLiteral[0], smaller, makeApplication[constantReference[HoldComplete["lessEqualZero"], {}], {smaller}]}
	|>,
	{{"Sum", {{"h1", 1}, {"h2", 1}}, 0}}
]
nonnegativeContradiction[_] := None

notProposition[proposition_] := application[constantReference[HoldComplete[Not], {}], proposition]

orProposition[left_, right_] := makeApplication[constantReference[HoldComplete[Or], {}], {left, right}]
