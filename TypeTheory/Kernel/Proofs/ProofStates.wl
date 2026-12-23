(* ::Package:: *)

(*
Proofs: a proof state with goals, and tactics that refine it.

A proof state holds a partial proof term with holes. Each hole is a metavariable, an open goal with a
local context and a type. A tactic works on the first goal: it assigns the goal's metavariable a term,
which may contain new metavariables, the new goals. A proof with no goals left is finished. Its term is
checked by the kernel when it is declared, so a tactic cannot make a false statement pass: at worst it
fails, or leaves goals open.

	TypeTheoryProof[<|
		"Environment" -> environment,
		"Statement" -> statement,                       the core statement
		"UniverseParameters" -> {HoldComplete[u], ...},
		"Root" -> id,                                   the metavariable of the whole proof
		"Goals" -> {id, ...},                           the open goals, first goal first
		"Metavariables" -> <|id -> <|"Context" -> context, "Type" -> type, "Case" -> None | HoldComplete[name]|>, ...|>,
		"Assignments" -> <|id -> term, ...|>,
		"Tactics" -> {tactic, ...}                      the tactics applied to the proof, in order
	|>]

A function introduced by a tactic is recorded as pendingAbstraction[context, {id, ...}, body], the
function of the free variables id, ... of body. It is abstracted only once body has no metavariables
left, since their solutions may mention those variables.

The tactics:

	"Introduce"[x, ...]     x : A |- B for a goal ForAll[{Typed[x, A]}, B] or A -> B, unfolding definitions to find it
	"Exact"[term]           solves the goal with term
	"Apply"[term]           solves the goal with term applied to as many new goals as its conclusion needs
	"Reflexivity"           solves a goal a == b whose sides are definitionally equal, of Equal or of another type
	                        of equations, such as an imported library's
	"Induction"[x]          splits on the variable x of an inductive type: one goal per constructor, taking
	                        the constructor's fields and an induction hypothesis per recursive field; the
	                        indices of x's type must be variables, and hypotheses that depend on x or them
	                        are generalized
	"Cases"[x]              splits on x as "Induction" does, each goal taking the constructor's fields alone
	"Induction"[term]       for a term that is no hypothesis, splits on a new variable that takes the place of
	"Cases"[term]           every copy of the term in the goal; a proof is split though the goal has no copy of it
	"Generalize"[h, ...]    moves the hypotheses h, ..., with those that depend on them, back into the goal
	"Clear"[h, ...]         removes the hypotheses h, ..., which nothing left depends on: not the goal, another
	                        hypothesis, nor the hole of a goal that may use them; the goal keeps its id and case. A
	                        hypothesis is a name, the last one so named, or its position k in the goal's hypotheses,
	                        counted from the last for a negative k, which names a hypothesis a later one shadows
	"Constructor"           applies the first constructor of the goal's inductive type that applies
	"Assumption"            solves the goal with a hypothesis of the same type
	"Hole"[annotation]      closes the goal with a hole, a proof left to give, which the theorem declares (Holes.wl)
	"Refine"[term, goals]   solves the goal with a core term whose holes are the goals listed, each with binders of its
	                        own, an id and a case, as a program translating a proof step by step gives them (refineGoal)
	"Focus"[id]             puts the open goal listed with the id first; "Focus"[k] puts the kth open goal first, counted
	                        from the last for a negative k, so that a goal no "Refine" named can be chosen
	"Rewrite"[h]            replaces the first instance in the goal of the left side of the equation h, and every
	                        copy of it, by the right side; "Rewrite"[h, "RightToLeft"] replaces the right side;
	                        with "At" -> k last, it rewrites the hypothesis k instead
	"Change"[statement]     replaces the goal by a statement equal to it by computation
	"Have"[h, statement]    makes the statement a goal of its own, to prove first, and the goal goes on with it as the
	                        hypothesis h
	"RewriteRepeated"[h, ...]
	                        rewrites with the equations h, ... until none applies, as ReplaceRepeated does where
	                        "Rewrite" is Replace, then closes an equation whose sides are equal by computation; a
	                        definition among them unfolds where it computes; the equations may be given as a list
	"Decide"                proves a closed statement by computing its decision, the instance of Decidable found:
	                        the prelude's decide equations and inequalities of natural numbers and the connectives
	"Intuitionistic"        proves a statement of intuitionistic propositional logic from the hypotheses that are
	                        propositions, by a search in a sequent calculus without contraction that always ends: the
	                        proof uses the hypotheses and the rules of the connectives alone, never "excludedMiddle"
	"Classical"             proves a statement of classical propositional logic from the hypotheses that are
	                        propositions, by a truth table: each atom split by "excludedMiddle", the goal built from
	                        its cases under every assignment that makes the hypotheses true
	"FindInstance"          proves an existential statement over the natural numbers with witnesses that
	                        Wolfram's FindInstance finds, the instance proved by "Decide"
	"Ring"                  proves an equation of natural numbers that holds in every commutative semiring, by
	                        normal forms with proofs from the prelude's laws (Ring.wl); an equation of the
	                        integers of TypeTheoryEnvironment["Integers"] that holds in every commutative ring,
	                        by normal forms with proofs from the integers' laws, or, in an environment without
	                        all of them, by induction on the class of each integer variable, the soundness of
	                        quotients, and the equation of natural numbers of the pairs
	"PolynomialReduce"      proves an equation of natural numbers from the equations among the hypotheses by a
	                        polynomial combination, whose cofactors Wolfram finds and "Ring" checks; and an
	                        equation of the integers of TypeTheoryEnvironment["Integers"] from the equations of
	                        integers among them, or of the rationals of TypeTheoryEnvironment["Rationals"] from
	                        theirs, by a combination with integer cofactors
	"LinearArithmetic"      proves an inequality, an equation or False, of natural numbers, or of rationals with
	                        strict inequalities too, that follows linearly from the inequalities and equations
	                        among the hypotheses, with multipliers Wolfram finds
	"NonlinearArithmetic"   the same from the hypotheses and their products: each inequality a <= b times each side
	                        of each, a k <= b k, so a product of inequalities follows linearly
	"FindEquationalProof"   proves an equation from the hypotheses that are equations for all values, by replaying
	                        a proof that Wolfram's FindEquationalProof finds (Equational.wl)
	"FindProof"             introduces the goal's variables and hypotheses and proves the equation left from them and
	                        from theorems and axioms of the environment that are equations for all values, selected by
	                        SInE, by replaying a proof that THVMLink's TFindProof finds where it loads, else
	                        FindEquationalProof (FindProof.wl); "FindProof"[{name, ...}] takes those premises, and
	                        "FindProof"[All] every one; options Method, TimeConstraint and "MaxPremises" last. A goal
	                        that is no equation, or an equation the equational route does not prove, goes as TPTP to a
	                        prover in the kernel's process, where there is one (THVMLink's FindProof program, another
	                        process, is not run); each step of the prover's TSTP proof is proved again, or else the
	                        saturation proves the goal again from the premises the proof cites
	"SumOfSquares"          proves an inequality of the integers of TypeTheoryEnvironment["Integers"], or of natural
	                        numbers there, whose larger side less the smaller is a sum of squares of polynomials up
	                        to a positive factor, which Wolfram finds (SumsOfSquares.wl)
	"Witness"               proves Exists[{Typed[x1, A1], ...}, p], each Ai the natural numbers or the integers, with
	                        values that Wolfram finds, by FindInstance or among the smallest values, p of them proved
	                        by "Decide" or left as the goal; "Witness"[v1, ...] takes the integers given, and
	                        "Witness"[t1, ...] with terms takes them as the witnesses of the first variables of an
	                        existential statement over any types
	"Counterexample"        proves Not[ForAll[{Typed[x1, A1], ...}, p]] with values at which p fails that Wolfram
	                        finds, the smallest first: the universal statement applied to them and to a proof of each
	                        premise of p gives the conclusion of p there, which a proof of its negation refutes; the
	                        premises and the negation are proved by "Decide" or left as goals; "Counterexample"[v1, ...]
	                        takes the values given
	Automatic               tries the tactics of a portfolio in turn until one closes the goal: "Assumption", "Decide",
	                        "Counterexample", "Intuitionistic" and "Classical" on the goal as stated, then, its
	                        variables and hypotheses introduced, "Reflexivity", "Assumption", "Decide", "Ring",
	                        "LinearArithmetic", "NonlinearArithmetic", "PolynomialReduce", "SumOfSquares",
	                        "FindEquationalProof", "Witness", "Intuitionistic" and "Classical"

The other open goals may occur in a goal's type. Unification may then solve them while elaborating a
term for the goal, and the proof keeps those solutions.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryProof]
PackageExported[TypeTheoryTactic]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[proofStatement]
PackageScoped[proofUniverseParameters]
PackageScoped[completedProofTerm]
PackageScoped[goalDisplaySyntax]
PackageScoped[instantiateProofTerm]
PackageScoped[openGoalTypes]
PackageScoped[goalTerm]
PackageScoped[conclusionName]
PackageScoped[contextScope]
PackageScoped[currentGoal]
PackageScoped[integerTypeQ]
PackageScoped[mentionedFreeVariables]
PackageScoped[naturalNumberTypeQ]
PackageScoped[neededContext]
PackageScoped[newProofState]
PackageScoped[proofState]
PackageScoped[rationalTypeQ]
PackageScoped[runTactics]
PackageScoped[solveGoal]
PackageScoped[statementQ]
PackageScoped[witnessedProof]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryProof::usage = "TypeTheoryProof[object] replays an equational ProofObject as tactics, quantifying its carrier and operations and taking the laws as hypotheses.\n\
TypeTheoryProof[statement] starts a proof of statement in the default environment, $TypeTheoryEnvironment, with statement itself as its one goal.\n\
TypeTheoryProof[statement, environment] starts the proof in the TypeTheoryEnvironment environment, or in the library environment a name such as \"Integers\" stands for.\n\
TypeTheoryProof[TypeTheoryTerm[statement, environment]] does the same.\n\
TypeTheoryProof[statement, {tactic1, tactic2, ...}], TypeTheoryProof[statement, environment, {tactic1, ...}] and \
TypeTheoryProof[TypeTheoryTerm[statement, environment], {tactic1, ...}] apply the TypeTheoryTactic tactics in turn; in a list written out, \
a tactic may be written \"name\" or \"name\"[arguments...] for TypeTheoryTactic[\"name\"[arguments...]], as in {\"Introduce\"[n], \"Reflexivity\"}.\n\
TypeTheoryProof[statement, Automatic] and TypeTheoryProof[statement, environment, Automatic] prove statement by TypeTheoryTactic[Automatic], \
which tries the tactics of a portfolio in turn until one proves it; in a list of tactics, Automatic stands for TypeTheoryTactic[Automatic].\n\
proof[\"Goals\"] gives the open goals as TypeTheoryTerm[RightTee[{Typed[x, type], ...}, goal], environment]; proof[\"Term\"] gives the proof term; \
proof[\"Statement\"] gives the statement; proof[\"Environment\"] gives the environment. \
The option \"UniverseParameters\" -> {u, ...} lists the universe parameters; Automatic takes the symbols and strings in universe levels in the order they appear."
TypeTheoryTactic::usage = "TypeTheoryTactic[name[arguments...]] represents a tactic with held arguments. TypeTheoryTactic[name] represents a tactic without arguments.\n\
TypeTheoryTactic[operator] applies a Wolfram Language operator to an open proof when the tactic runs. The operator can give a TypeTheoryTerm, a tactic, a list of tactics, the updated proof or a Failure.\n\
TypeTheoryTactic[\"Introduce\"[x, ...]] introduces the variables or hypotheses of a universal statement or implication.\n\
TypeTheoryTactic[\"Exact\"[term]] solves the goal with term.\n\
TypeTheoryTactic[\"Apply\"[term]] solves the goal with term applied to new goals.\n\
TypeTheoryTactic[\"Refine\"[term, goals]] solves the goal with a core term whose holes metavariable[k] are the goals listed, each <|\"Type\" -> type, \"Context\" -> binders, \"Id\" -> id, \"Case\" -> case|>, as a program translating a proof gives them.\n\
TypeTheoryTactic[\"Focus\"[id]] puts the open goal listed with the id first.\n\
TypeTheoryTactic[\"Focus\"[k]] puts the kth open goal first, counted from the last for a negative k.\n\
TypeTheoryTactic[\"Reflexivity\"] solves an equation whose sides are equal by computation.\n\
TypeTheoryTactic[\"Induction\"[x]] splits on the variable x of an inductive type, one goal per constructor.\n\
TypeTheoryTactic[\"Cases\"[x]] splits on x without induction hypotheses.\n\
TypeTheoryTactic[\"Generalize\"[h, ...]] moves the hypotheses h, ..., and those that depend on them, back into the goal.\n\
TypeTheoryTactic[\"Clear\"[h, ...]] removes the hypotheses h, ... from the goal, which nothing left depends on; each h is a name or a position among the goal's hypotheses.\n\
TypeTheoryTactic[\"Constructor\"] applies the first constructor of the goal's inductive type that applies to it.\n\
TypeTheoryTactic[\"Assumption\"] solves the goal with a hypothesis of the same type.\n\
TypeTheoryTactic[\"Rewrite\"[h]] replaces an instance of the left side of the equation h in the goal by its right side; \
TypeTheoryTactic[\"Rewrite\"[h, \"RightToLeft\"]] replaces the right side by the left.\n\
TypeTheoryTactic[\"Rewrite\"[h, \"At\" -> k]] and TypeTheoryTactic[\"Rewrite\"[h, \"RightToLeft\", \"At\" -> k]] rewrite the hypothesis k instead of the goal.\n\
TypeTheoryTactic[\"Change\"[statement]] replaces the goal by statement, which must be equal to it by computation.\n\
TypeTheoryTactic[\"Have\"[h, statement]] makes statement a goal to prove first, and the goal goes on with it as the hypothesis h.\n\
TypeTheoryTactic[\"RewriteRepeated\"[h1, h2, ...]] rewrites the goal with the equations until none applies, as ReplaceRepeated does where \"Rewrite\" is Replace, then closes it if its sides are equal by computation; \
a definition among h1, h2, ... unfolds where it computes, as Join does on Prepend[l, x], with its recursive calls folded back; the equations may also be given as one list.\n\
TypeTheoryTactic[\"Decide\"] proves a closed statement by computing its decision, the instance of Decidable that elaboration finds: \
the prelude's decide == and <= of natural numbers, And, Or, Not, True and False, and an environment may declare more.\n\
TypeTheoryTactic[\"FindInstance\"] proves Exists[{Typed[x1, Naturals], ...}, p] with witnesses that Wolfram's FindInstance finds, proving p of them by computing its decision.\n\
TypeTheoryTactic[\"Witness\"] proves Exists[{Typed[x1, domain1], ...}, p], each domain the natural numbers or the integers, with values that Wolfram finds, \
by ExtendedGCD for linear integer equations, by FindInstance or among the smallest values, proving p of them by computing its decision, or leaving it as the goal where the decision does not compute; \
TypeTheoryTactic[\"Witness\"[v1, ...]] takes the integers v1, ... as the values.\n\
TypeTheoryTactic[\"Counterexample\"] proves Not[ForAll[{Typed[x1, domain1], ...}, p]], each domain the natural numbers or the integers, with values at which p fails \
that Wolfram finds, the smallest first: the universal statement applied to them and to a proof of each premise of p gives the conclusion of p there, which a proof \
of its negation refutes; the premises and the negation are proved by computing their decisions, or left as goals. \
TypeTheoryTactic[\"Counterexample\"[v1, ...]] takes the integers v1, ... as the values.\n\
TypeTheoryTactic[\"Ring\"] proves an equation of natural numbers that holds in every commutative semiring, such as (a + b)^2 == a^2 + 2 a b + b^2, \
and an equation of integers that holds in every commutative ring.\n\
TypeTheoryTactic[\"PolynomialReduce\"] proves an equation of natural numbers from the equations among the hypotheses, by a polynomial combination of them that Wolfram finds.\n\
TypeTheoryTactic[\"LinearArithmetic\"] proves an inequality, an equation or False, of natural numbers, from the inequalities and equations among the hypotheses, \
by a linear combination of them that Wolfram finds.\n\
TypeTheoryTactic[\"NonlinearArithmetic\"] does the same from the inequalities among the hypotheses and their products, each inequality a <= b times each side k of each, a k <= b k, \
so that n <= m gives n n <= m m.\n\
TypeTheoryTactic[\"FindEquationalProof\"] proves an equation from the hypotheses that are equations of its type for all values of their variables, \
by replaying a proof that Wolfram's FindEquationalProof finds.\n\
TypeTheoryTactic[\"FindProof\"] introduces the goal's variables and hypotheses and proves the equation left from the hypotheses and from premises, \
theorems and axioms of the environment, that are equations of its type for all values of their variables, the premises selected for the goal by their \
constants (SInE), by replaying a proof that a first-order prover finds: THVMLink's TFindProof where it is installed and loads, else Wolfram's FindEquationalProof. \
TypeTheoryTactic[\"FindProof\"[{name, ...}]] takes the theorems and axioms name, ... as the premises, and TypeTheoryTactic[\"FindProof\"[All]] every one there is. \
Options: Method -> Automatic, \"TFindProof\" or \"FindEquationalProof\"; TimeConstraint -> 30, the prover's seconds; \"MaxPremises\" -> 16, the most premises selected. \
A goal that is no equation, where THVMLink proves TPTP problems in the kernel's process (its ATP`$TPTPInProcess), goes to it as a TPTP problem with premises among the theorems, axioms \
and definitions that state first-order formulas; each step of the prover's TSTP proof is proved again, or else the saturation proves the goal again from the premises the proof cites. \
THVMLink's FindProof program, \
another process, is not run.\n\
TypeTheoryTactic[\"SumOfSquares\"] proves an inequality of integers, or of natural numbers, in TypeTheoryEnvironment[\"Integers\"], such as 2 x y <= x x + y y, \
by a sum of squares of polynomials that Wolfram finds, a positive multiple of its larger side less the smaller.\n\
TypeTheoryTactic[Automatic] tries \"Assumption\", \"Decide\", \"Counterexample\" and \"Classical\" on the goal as stated, then introduces its variables and hypotheses, \
a hypothesis whose binder has no name named h1, h2, ..., and tries \"Reflexivity\", \"Assumption\", \"Decide\", \"Ring\", \"LinearArithmetic\", \"NonlinearArithmetic\", \
\"PolynomialReduce\", \"SumOfSquares\", \"FindEquationalProof\", \"Witness\" and \"Classical\", until one closes the goal; when none does, it gives Failure[\"NoProofFound\", ...], \
whose \"Tried\" gives, for each goal tried, the tag of each tactic's failure, or \"GoalsLeft\"."

proofStatement::usage = "proofStatement[proof] gives the core statement of the TypeTheoryProof proof."
proofUniverseParameters::usage = "proofUniverseParameters[proof] gives the universe parameters of the TypeTheoryProof proof."
completedProofTerm::usage = "completedProofTerm[proof] gives the core proof term of a finished TypeTheoryProof, or throws a kernel failure if goals are left."
goalDisplaySyntax::usage = "goalDisplaySyntax[data, id] gives {case, {hypothesisSyntax, ...}, goalSyntax} for the goal id of the proof data, case being None or HoldComplete[constructor]."
openGoalTypes::usage = "openGoalTypes[data] gives the types of the open goals of the proof data, by the goals' identifiers, the solved metavariables in them replaced by their solutions."
goalTerm::usage = "goalTerm[data, goal] gives the open goal of the proof data as a TypeTheoryTerm of its hypotheses and what is left to prove, as proof[\"Goals\"] lists it."
instantiateProofTerm::usage = "instantiateProofTerm[data, term] replaces the solved metavariables of the proof data in term by their solutions."
conclusionName::usage = "conclusionName[type] gives the name of the head constant of the conclusion of type, past its binders, or None."
contextScope::usage = "contextScope[context] gives the names of the entries of context with their free variables and types, name -> {freeVariable[id], type}."
currentGoal::usage = "currentGoal[data, goal] gives <|\"Context\", \"Type\"|> of the goal of the proof state data, its metavariables instantiated."
integerTypeQ::usage = "integerTypeQ[environment, type] gives True if type is the integers of an environment that declares them."
mentionedFreeVariables::usage = "mentionedFreeVariables[term] gives the ids of the free variables in term, sorted."
naturalNumberTypeQ::usage = "naturalNumberTypeQ[environment, context, type] gives True if type reduces to the natural numbers."
neededContext::usage = "neededContext[context, term] gives the entries of context that term mentions, with the entries their types and values mention, and so on."
newProofState::usage = "newProofState[environment, statement, universeParameters] gives a proof state with the core statement as its one goal and no tactics recorded."
proofState::usage = "proofState[data] gives the TypeTheoryProof of the proof state data."
rationalTypeQ::usage = "rationalTypeQ[environment, type] gives True if type is the rationals of an environment that declares them.\n\
rationalTypeQ[environment, context, type] gives True if type is the rationals."
runTactics::usage = "runTactics[state, tactics] applies the tactics to the proof state state in turn, stopping at the first Failure."
solveGoal::usage = "solveGoal[data, goal, term, newGoals] gives the proof state data with goal assigned term and the goals newGoals, a list of id -> <|\"Context\", \"Type\", \"Case\"|>, added in front."
statementQ::usage = "statementQ[Unevaluated[expression]] gives True if expression can be a statement: not an Association and free of patterns outside rules."
witnessedProof::usage = "witnessedProof[environment, context, statement, terms, goal] gives the proof by the witnesses in terms and the instance to prove at the metavariable goal."


(* ::Section:: *)
(*Function Definitions*)


Options[TypeTheoryProof] = {"UniverseParameters" -> Automatic}

SetAttributes[TypeTheoryProof, HoldAllComplete]
(* a tactic holds its arguments completely, Evaluate and their upvalues too: a theorem's tactics read from a file
   are data, which nothing evaluates until they run again *)
SetAttributes[TypeTheoryTactic, HoldAllComplete]
SetAttributes[TypeTheoryTactic, SequenceHold]

(* A built-in tactic is a held call. Resolve a variable containing a tactic name without
   evaluating a user-defined function while a tactic is being constructed. *)
TypeTheoryTactic[name_Symbol] /; MatchQ[OwnValues[name], {Verbatim[RuleDelayed][_, _String]}] :=
	With[{evaluated = name}, TypeTheoryTactic[evaluated]]

TypeTheoryTactic[name_String[___]]["Name"] := name
TypeTheoryTactic[_String[arguments___]]["Arguments"] := HoldComplete[arguments]
TypeTheoryTactic[_String[___]]["Properties"] := {"Name", "Arguments"}
TypeTheoryTactic /: Information[tactic : TypeTheoryTactic[_String[___]], property : "Name" | "Arguments" | "Properties"] := tactic[property]

(* Older scripts and the inert records in saved environments store the name and arguments
   separately. Display those records in the same notation as the calls in a notebook. *)
TypeTheoryTactic[name_Symbol, arguments__] /; StringQ[name] := With[{evaluated = name}, TypeTheoryTactic[evaluated[arguments]]]
TypeTheoryTactic[name : _String | Automatic, ___]["Name"] := name
TypeTheoryTactic[_String | Automatic, arguments___]["Arguments"] := HoldComplete[arguments]
TypeTheoryTactic[_String | Automatic, ___]["Properties"] := {"Name", "Arguments"}
TypeTheoryTactic /: Information[tactic : TypeTheoryTactic[_String | Automatic, ___], property : "Name" | "Arguments" | "Properties"] := tactic[property]
TypeTheoryTactic /: MakeBoxes[TypeTheoryTactic[name_String, arguments__], format : StandardForm | TraditionalForm] :=
	MakeBoxes[TypeTheoryTactic[name[arguments]], format]


(* A proof state holds an Association, and patterns such as TypeTheoryProof[_Association] must not start
   a proof either, so a statement that is an Association or contains a pattern is not one. The statement is held,
   and so is a list of tactics written out, whose tactics may be "name", "name"[arguments] and Automatic; the other arguments,
   the environment and the options, and a list of tactics kept in a symbol, evaluate. *)
(* Read a saved certificate even though its rewrite rules contain patterns. Only evaluate a symbol
   here if it already holds a proof object. Ordinary statements remain held. *)
TypeTheoryProof[object_ProofObject] := proofFromEquations[object]
TypeTheoryProof[object_Symbol] /; MatchQ[OwnValues[object], {Verbatim[RuleDelayed][_, _ProofObject]}] := proofFromEquations[object]
TypeTheoryProof[search_FindEquationalProof] := proofFromEquations[search]

TypeTheoryProof[statement_, arguments___] /; statementQ[Unevaluated[statement]] :=
	proofFrom[HoldComplete[statement], preparedArguments[arguments]]

SetAttributes[preparedArguments, HoldAllComplete]
preparedArguments[arguments___] := Hold @@ Map[preparedArgument, Unevaluated[{arguments}]]

SetAttributes[preparedArgument, HoldAllComplete]
preparedArgument[tactics_List] := Map[preparedTactic, Unevaluated[tactics]]
preparedArgument[option : (Rule | RuleDelayed)[_String, _]] := option
preparedArgument[other_] := Replace[other, tactics_List :> Map[preparedTactic, tactics]]

(* an element of a list of tactics is a tactic where it names one; any other element is a term that proves the goal, as
   "Exact" takes it, so a proof can be written in place: {"Introduce"[n], "equalityReflexivity"[n]}. An element held in
   a symbol is read by its value *)
SetAttributes[preparedTactic, HoldAllComplete]
preparedTactic[name_String] /; tacticNameQ[name] := TypeTheoryTactic[name]
preparedTactic[call : name_String[___]] /; tacticNameQ[name] := TypeTheoryTactic[call]
preparedTactic[Automatic] := TypeTheoryTactic[Automatic]
preparedTactic[tactic_TypeTheoryTactic] := tactic
preparedTactic[term : (_String | _String[___])] := TypeTheoryTactic["Exact"[term]]
preparedTactic[other_] := Replace[other, {
	name_String /; tacticNameQ[name] :> TypeTheoryTactic[name],
	call : name_String[___] /; tacticNameQ[name] :> TypeTheoryTactic[call],
	tactic_TypeTheoryTactic :> tactic,
	Automatic :> TypeTheoryTactic[Automatic],
	_ :> TypeTheoryTactic["Exact"[other]]
}]

(* the names of the tactics, as their definitions give them, alone or as alternatives, mode : "Induction" | "Cases", and
   with or without a condition, which the left side of a definition holds *)
tacticNameQ[name_String] := MemberQ[tacticNames[], name]
tacticNames[] := tacticNames[] = DeleteDuplicates[Flatten[Cases[
	Map[First, DownValues[runTactic]],
	HoldPattern[runTactic[first_, ___]] :> Cases[HoldComplete[first], _String, {0, Infinity}],
	{0, Infinity}
]]]

proofFrom[held_, Hold[environment_?environmentQ, tactics : {___TypeTheoryTactic}, options : OptionsPattern[]]] :=
	runTactics[proofFrom[held, Hold[environment, options]], tactics]
(* Automatic in place of the tactics: the proof by TypeTheoryTactic[Automatic] *)
proofFrom[held_, Hold[environment_?environmentQ, Automatic, options : OptionsPattern[]]] :=
	runTactics[proofFrom[held, Hold[environment, options]], {TypeTheoryTactic[Automatic]}]
proofFrom[held_, Hold[environment_?environmentQ, options : OptionsPattern[]]] := startProof[environment, held, Hold[options]]
(* a library environment by its name, as "Integers" *)
proofFrom[held_, Hold[name_String, rest___]] := Replace[TypeTheoryEnvironment[name], environment_?environmentQ :> proofFrom[held, Hold[environment, rest]]]
proofFrom[held_, Hold[tactics : {___TypeTheoryTactic}, options : OptionsPattern[]]] := runTactics[proofFrom[held, Hold[options]], tactics]
proofFrom[held_, Hold[Automatic, options : OptionsPattern[]]] := runTactics[proofFrom[held, Hold[options]], {TypeTheoryTactic[Automatic]}]
(* a TypeTheoryTerm, written out or held in a symbol, carries its own environment; a statement without one is proved
   in the default environment *)
proofFrom[HoldComplete[term_], Hold[options : OptionsPattern[]]] /; termExpressionQ[Unevaluated[term]] := With[{evaluated = term},
	startProof[termEnvironment[evaluated], heldTerm[evaluated], Hold[options]]
]
proofFrom[held_, Hold[options : OptionsPattern[]]] := startProof[unnamedEnvironment[held], held, Hold[options]]
proofFrom[_, Hold[___, failure_Failure, ___]] := failure
proofFrom[_, Hold[arguments___]] := Failure["ProofArguments", <|
	"MessageTemplate" -> messageTemplate["TypeTheoryProof takes a statement, then an environment, a list of tactics and options, in that order, not `1`."],
	"MessageParameters" -> {HoldForm[{arguments}]}
|>]

startProof[environment_, held_HoldComplete, Hold[options___]] := catchKernelFailure @ With[
	{universeParameters = declarationUniverseParameters[TypeTheoryProof, Hold[options], {toSyntax @@ held}]},
	Block[{$levelGeneralization = "Parameters", $generalizedLevels = {}, $propositionExpected = True},
		With[{statement = elaborateClosedType[environment, held, universeParameters]}, newProofState[environment, statement, Join[universeParameters, $generalizedLevels]]]
	]
]

(* the tactics in turn, stopping at the first one that fails *)
runTactics[state_, tactics_List] := Fold[Function[{current, tactic}, If[FailureQ[current], current, tactic[current]]], state, tactics]

statementQ[Unevaluated[_Association]] := False
(* a statement is no pattern, as the left side TypeTheoryProof[data_Association] of a definition is; the patterns of a
   rule in it, as in Replace[f[5], f[x_] :> x] == 5, are the rule's *)
statementQ[Unevaluated[statement_]] :=
	FreeQ[ReplaceAll[HoldComplete[statement], (Rule | RuleDelayed)[_, _] -> Null], _Pattern | _Blank | _BlankSequence | _BlankNullSequence]

termExpressionQ[Unevaluated[_TypeTheoryTerm]] := True
termExpressionQ[Unevaluated[symbol_Symbol]] := MatchQ[OwnValues[symbol], {Verbatim[RuleDelayed][_, _TypeTheoryTerm]}]
termExpressionQ[_] := False

proofState[data_Association] := TypeTheoryProof[data]

newProofState[environment_, statement_, universeParameters_List] := With[{root = freshMetavariableId[]},
	proofState[<|
		"Environment" -> environment,
		"Statement" -> statement,
		"UniverseParameters" -> universeParameters,
		"Root" -> root,
		"Goals" -> {root},
		"Metavariables" -> <|root -> <|"Context" -> <||>, "Type" -> statement, "Case" -> None|>|>,
		"Assignments" -> <||>,
		"Tactics" -> {}
	|>]
]


TypeTheoryProof[data_Association]["Goals"] := Function[goal, goalTerm[data, goal]] /@ data["Goals"]
TypeTheoryProof[data_Association]["Statement"] := coreToTypeTheoryTerm[data["Environment"], <||>, data["Statement"]]
(* the term built so far: each open goal is a hole in it, numbered as the goals are listed, ?1 the first; the ids the
   proof keeps count across a session and say nothing to a reader. A hole carries its goal, the hypotheses and what is
   left to prove, which it shows on mouseover as every other piece of a term shows its type *)
TypeTheoryProof[data_Association]["Term"] := holesWithGoals[
	data,
	coreToTypeTheoryTerm[data["Environment"], <||>, numberedGoals[data, Block[{$delayedHolesShown = True}, instantiateProofTerm[data, metavariable[data["Root"]]]]]]
]

holesWithGoals[data_, term_] := ReplaceAll[term, MapIndexed[Function[{goal, position}, holeRule["?" <> ToString[First[position]], goalTerm[data, goal]]], data["Goals"]]]

holeRule[name_String, TypeTheoryTerm[goal_, ___]] := HoldPattern[Placeholder[name]] :> Placeholder[name, goal]
holeRule[name_String, _] := HoldPattern[Placeholder[name]] :> Placeholder[name]
TypeTheoryProof[data_Association]["Environment"] := data["Environment"]
(* the open goals as data, first goal first, in the form Refine takes: each goal's hypotheses in order, a hypothesis's type
   and value referring to those before it, and its type to all of them, as variables bound outside them, the last nearest;
   an open goal in them is metavariable[id] by the id a step listed it with, or else by its place among the open goals,
   and the hole of a goal with binders of its own the same, applied to their values *)
TypeTheoryProof[data_Association]["CoreGoals"] := With[{rules = goalReferenceRules[data]},
	Map[Function[goal, ReplaceAll[coreGoal[data, goal], rules]], data["Goals"]]
]
(* the tactics applied to the proof, in order, each as it was given: TypeTheoryProof[statement, proof["Tactics"]] proves
   the statement again. A tactic that ran inside another, as the portfolio Automatic runs its own, is not one of them *)
TypeTheoryProof[data_Association]["Tactics"] := Lookup[data, "Tactics", {}]
TypeTheoryProof[data_Association]["ProofTree"] := TypeTheoryProofTree[TypeTheoryProof[data]]

(* the properties of a proof, which proof[property] and Information[proof, property] give alike *)
$proofProperties = {"Statement", "Goals", "CoreGoals", "Term", "Tactics", "Environment", "ProofTree"}

coreGoal[data_, goal_] := With[{current = currentGoal[data, goal], entry = data["Metavariables"][goal]},
	{ids = Keys[current["Context"]]},
	<|
		"Id" -> Lookup[entry, "Label", None],
		"Case" -> entry["Case"],
		"Context" -> MapThread[
			Function[{id, earlier}, coreHypothesis[current["Context"][id], earlier]],
			{ids, Most[FoldList[Append, {}, ids]]}
		],
		"Type" -> abstractFreeVariables[current["Type"], ids]
	|>
]

coreHypothesis[hypothesis_Association, earlier_List] := Join[
	<|"Name" -> hypothesis["Name"], "Type" -> abstractFreeVariables[hypothesis["Type"], earlier]|>,
	If[ KeyExistsQ[hypothesis, "Value"],
		<|"Value" -> abstractFreeVariables[hypothesis["Value"], earlier]|>,
		<|"Binder" -> hypothesis["Binder"]|>
	]
]

(* each open goal, and the hole lifted out of the binders of one, by the goal's id, or else by its place *)
goalReferenceRules[data_] := With[
	{
		names = AssociationThread[
			data["Goals"],
			MapIndexed[Function[{goal, position}, Replace[Lookup[data["Metavariables"][goal], "Label", None], None -> First[position]]], data["Goals"]]
		]
	},
	Join[
		KeyValueMap[Function[{goal, name}, metavariable[goal] -> metavariable[name]], names],
		KeyValueMap[
			Function[{hole, entry}, metavariable[hole] -> metavariable[names[entry["Goal"]]]],
			Select[Lookup[data, "DelayedHoles", <||>], Function[entry, KeyExistsQ[names, entry["Goal"]]]]
		]
	]
]
TypeTheoryProof[_Association]["Properties"] := $proofProperties
TypeTheoryProof /: Information[proof : TypeTheoryProof[_Association], property_String] /; MemberQ[Append[$proofProperties, "Properties"], property] := proof[property]

(* each rule's two sides are built before any is used: a core term holds its parts, so nothing left to compute may go
   into one *)
numberedGoals[data_, term_] := ReplaceAll[term, Thread[Map[metavariable, data["Goals"]] -> Map[metavariable, Range[Length[data["Goals"]]]]]]

proofStatement[TypeTheoryProof[data_Association]] := data["Statement"]
proofUniverseParameters[TypeTheoryProof[data_Association]] := data["UniverseParameters"]

(* a proof's holes go to the declaration being made, which declares a constant for each (Holes.wl). With no open goal,
   the goal of every hole Refine lifted out of binders is proved, so each such hole is taken in at once, as the term a
   proof shows takes it ($delayedHolesShown): testing that its goal's proof is whole would instantiate that proof again,
   twice as often at each hole nested in another. A metavariable with no assignment stays in the term, and the kernel
   refuses it. *)
completedProofTerm[TypeTheoryProof[data_Association]] := If[ data["Goals"] =!= {},
	kernelFailure["ProofIncomplete", "The proof has `1` open goals.", {Length[data["Goals"]]}],
	If[ListQ[$elaboratedHoles], $elaboratedHoles = Join[$elaboratedHoles, Values[Lookup[data, "Holes", <||>]]]];
	Block[{$delayedHolesShown = True}, instantiateProofTerm[data, metavariable[data["Root"]]]]
]


(* ::Subsection:: *)
(*Goals*)


instantiateProofTerm[data_, term_] := resolvePendingAbstractions @ ReplaceRepeated[
	term,
	metavariable[id_] /; KeyExistsQ[data["Assignments"], id] && delayedHoleFilledQ[data, id] :> With[{assigned = data["Assignments"][id]}, assigned /; True]
]

(* A hole Refine lifted out of binders is the function of its goal's proof, taken in only once that proof is whole: the
   function of an open goal, applied, would reduce to the goal without the values in place of its variables. The term a
   proof shows takes it in at once ($delayedHolesShown). *)
delayedHoleFilledQ[data_, id_] := Or[
	! KeyExistsQ[Lookup[data, "DelayedHoles", <||>], id],
	TrueQ[$delayedHolesShown],
	FreeQ[instantiateProofTerm[data, data["Assignments"][id]], _metavariable]
]

resolvePendingAbstractions[term_] := ReplaceRepeated[
	term,
	pendingAbstraction[context_, ids_, body_] /; FreeQ[body, _pendingAbstraction] :> With[{function = pendingFunction[context, ids, body]}, function /; True]
]

(* the function of the variables ids, a variable with a value bound by a local definition, as Refine's goals keep it *)
pendingFunction[context_, ids_, body_] := If[ NoneTrue[ids, Function[id, KeyExistsQ[context[id], "Value"]]],
	makeLambda[context, ids, body],
	bindersWithDefinitions[lambdaAbstraction, context, ids, body]
]

(* a goal with the solutions found so far filled into its hypotheses, the values of local definitions too, and its type:
   a local definition whose value is another goal's hole reads as that goal's solution once it is solved *)
currentGoal[data_, goal_] := With[{entry = data["Metavariables"][goal]},
	<|
		"Context" -> Map[
			Function[hypothesis, Join[hypothesis, Map[Function[term, instantiateProofTerm[data, term]], KeyTake[hypothesis, {"Type", "Value"}]]]],
			entry["Context"]
		],
		"Type" -> instantiateProofTerm[data, entry["Type"]]
	|>
]

openGoalTypes[data_] := AssociationMap[Function[goal, instantiateProofTerm[data, data["Metavariables"][goal]["Type"]]], data["Goals"]]

openGoalContexts[data_] := AssociationMap[Function[goal, Keys[data["Metavariables"][goal]["Context"]]], data["Goals"]]

(* the hypotheses by name, a later hypothesis hiding an earlier one of the same name *)
contextScope[context_Association] := Association @ KeyValueMap[Function[{id, entry}, entry["Name"] -> {freeVariable[id], entry["Type"]}], context]

solveGoal[data_, goal_, term_, newGoals_List] := Join[data, <|
	"Assignments" -> Append[data["Assignments"], goal -> term],
	"Metavariables" -> Join[data["Metavariables"], Association[newGoals]],
	"Goals" -> Join[Keys[newGoals], DeleteCases[data["Goals"], goal]]
|>]

(* A goal closed with a hole: a metavariable of no context, of the type Π (hypotheses). goal, applied to the
   hypotheses, which the theorem declared with this proof replaces with a constant (Holes.wl). *)
holeTactic[data_, goal_, annotation_] := Block[{holeGoal = currentGoal[data, goal], holeId = freshMetavariableId[], holeType},
	holeType = makeDependentFunctionType[holeGoal["Context"], Keys[holeGoal["Context"]], holeGoal["Type"]];
	Join[
		solveGoal[data, goal, makeApplication[metavariable[holeId], freeVariable /@ Keys[holeGoal["Context"]]], {}],
		<|"Holes" -> Append[Lookup[data, "Holes", <||>], holeId -> <|"Id" -> holeId, "Type" -> holeType, "Annotation" -> annotation|>]|>
	]
]

(* other open goals that unification solved while elaborating for this goal *)
keepSolvedGoals[data_, goalTypes_Association] := With[
	{solved = instantiateMetavariables /@ KeyTake[$metavariableAssignments, Keys[goalTypes]]},
	If[ ! FreeQ[Values[solved], metavariable[id_] /; ! KeyExistsQ[goalTypes, id]] || ! FreeQ[Values[solved], _levelMetavariable],
		kernelFailure["UnsolvedImplicitArgument", "Could not infer every implicit argument of the solution of another goal.", {}]
	];
	Join[data, <|
		"Assignments" -> Join[data["Assignments"], solved],
		"Goals" -> Select[data["Goals"], Function[goal, ! KeyExistsQ[solved, goal]]]
	|>]
]

goalTerm[data_, goal_] := Replace[goalDisplaySyntax[data, goal], {_, hypotheses_, target_} :>
	TypeTheoryTerm @@ Append[heldFromSyntax[syntaxHead[RightTee, {syntaxHead[List, hypotheses], target}]], data["Environment"]]
]

goalDisplaySyntax[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	{
		data["Metavariables"][goal]["Case"],
		KeyValueMap[
			Function[{id, entry}, syntaxHead[Typed, {nameSyntax[entry["Name"]], delaborate[environment, current["Context"], entry["Type"]]}]],
			current["Context"]
		],
		delaborate[environment, current["Context"], current["Type"]]
	}
]

goalDisplay[data_, goal_] := Quiet @ catchKernelFailure[goalTerm[data, goal]]


(* ::Subsection:: *)
(*Tactics*)


(* a tactic applied to a Failure, as to a proof that failed, gives that Failure: a theorem declared from it then reports
   the cause, where the tactic left unevaluated around the Failure was no proof, and the Failure's message, which takes
   that expression as its parameter, held the inner Failure's template, whose slot the outer template filled again
   without end (exit 139 in W15) *)
TypeTheoryTactic[_][failure_Failure] := failure
TypeTheoryTactic[_String | Automatic, __][failure_Failure] := failure

(* Only primitive steps enter the replay log. Keep its original inert representation for
   declarations, saved environments and readers that match the records structurally. *)
TypeTheoryTactic[name_String[arguments___]][TypeTheoryProof[data_Association]] :=
	applyNamedTactic[name, HoldComplete[arguments], data]
TypeTheoryTactic[name : _String | Automatic, arguments___][TypeTheoryProof[data_Association]] :=
	applyNamedTactic[name, HoldComplete[arguments], data]

applyNamedTactic::usage = "applyNamedTactic[name, held, data] applies a built-in tactic with held arguments and records it for replay."
applyNamedTactic[name_, HoldComplete[arguments___], data_] := catchKernelFailure @ Replace[data["Goals"], {
	{} :> kernelFailure["NoGoals", "The proof has no open goals.", {}],
	{goal_, ___} :> recordedTactic[
		withOpenGoals[data, proofState[runTactic[name, Hold[arguments], data, goal]]],
		Append[Lookup[data, "Tactics", {}], TypeTheoryTactic[name, arguments]]
	]
}]

(* A Wolfram Language operator runs only on explicit application to an open proof.
   It can inspect the goals and propose steps, or apply them itself. A failed
   attempt leaves the original proof available to the next branch of a search. *)
TypeTheoryTactic[operator : (_Symbol | _Symbol[___])][proof : TypeTheoryProof[data_Association]] /;
	HoldComplete[operator] =!= HoldComplete[Automatic] := catchKernelFailure @ Replace[data["Goals"], {
		{} :> kernelFailure["NoGoals", "The proof has no open goals.", {}],
		{goal_, ___} :> customTacticResult[operator[proof], proof, data, goal]
	}]

customTacticResult::usage = "customTacticResult[result, proof, data, goal] runs the steps a custom tactic gives, or accepts a continuation of the same proof."
customTacticResult[failure_Failure, _, _, _] := failure
customTacticResult[term : TypeTheoryTerm[expression_, ___], proof_, data_, goal_] :=
	If[termEnvironment[term] === data["Environment"],
		TypeTheoryTactic["Exact"[expression]][proof],
		tacticFailure["TacticEnvironmentMismatch", "The term proposed for the goal `1` belongs to another environment.", data, goal]
	]
customTacticResult[step_TypeTheoryTactic, proof_, _, _] := step[proof]
customTacticResult[steps : {___TypeTheoryTactic}, proof_, _, _] := runTactics[proof, steps]
customTacticResult[result : TypeTheoryProof[next_Association], _, data_, _] /;
	And[
		Lookup[next, "Root"] === data["Root"],
		Lookup[next, "Environment"] === data["Environment"],
		Lookup[next, "Statement"] === data["Statement"],
		ListQ[Lookup[next, "Tactics"]],
		Take[next["Tactics"], UpTo[Length[data["Tactics"]]]] === data["Tactics"]
	] := result
customTacticResult[_, _, data_, goal_] := tacticFailure[
	"InvalidTacticResult", "A custom tactic for the goal `1` must give a term, a tactic, a list of tactics, a continuation of the proof or a Failure.", data, goal
]

recordedTactic[TypeTheoryProof[result_Association], tactics_List] := proofState[Append[result, "Tactics" -> tactics]]
recordedTactic[other_, _] := other

(* the open goals of the proof, as the metavariables a tactic's elaboration may meet, each with its type and hypotheses;
   a tactic's terms are not checked until it checks them, so the kernel's type queries check *)
SetAttributes[withOpenGoals, HoldRest]
withOpenGoals[data_, body_] := With[{goalTypes = openGoalTypes[data]},
	Block[{$metavariableTypes = goalTypes, $goalMetavariableTypes = goalTypes, $goalMetavariableContexts = openGoalContexts[data], $termsChecked = False},
		body
	]
]

runTactic["Introduce", Hold[], data_, goal_] := introduceVariable[data, goal, Automatic]
runTactic["Introduce", Hold[names : (_Symbol | _String) ..], data_, goal_] := Fold[
	Function[{state, name}, introduceVariable[state, First[state["Goals"]], name]],
	data,
	HoldComplete /@ Unevaluated[{names}]
]
(* a term whose head is a string that names no constant and no hypothesis is most likely a tactic misspelled, since a
   term can stand in place of a tactic *)
runTactic["Exact", Hold[term : (name_String | name_String[___])], data_, goal_] /; unknownNameQ[data, goal, name] :=
	kernelFailure["UnknownTactic", "`1` is not a tactic, nor a constant or a hypothesis of the proof.", {name}]
runTactic["Exact", Hold[term_], data_, goal_] := exactTerm[data, goal, HoldComplete[term]]

unknownNameQ[data_, goal_, name_String] := And[
	! constantDeclaredQ[data["Environment"], HoldComplete[name]],
	! MemberQ[Lookup[Values[currentGoal[data, goal]["Context"]], "Name"], HoldComplete[name]]
]
runTactic["Apply", Hold[term_], data_, goal_] := applyTerm[data, goal, HoldComplete[term]]
runTactic["Reflexivity", Hold[], data_, goal_] := reflexivity[data, goal]
(* a hypothesis by its name, and any other term by its copies in the goal *)
runTactic[mode : "Induction" | "Cases", Hold[variable : _Symbol | _String], data_, goal_] /; hypothesisNamedQ[data, goal, HoldComplete[variable]] :=
	eliminate[data, goal, HoldComplete[variable], mode]
runTactic[mode : "Induction" | "Cases", Hold[term_], data_, goal_] := eliminateTerm[data, goal, HoldComplete[term], mode]
runTactic["Generalize", Hold[names : (_Symbol | _String) ..], data_, goal_] := generalize[data, goal, HoldComplete /@ Unevaluated[{names}]]
runTactic["Clear", Hold[hypotheses : (_Symbol | _String | _Integer) ..], data_, goal_] := clearHypotheses[data, goal, HoldComplete /@ Unevaluated[{hypotheses}]]
runTactic["Constructor", Hold[], data_, goal_] := constructorTactic[data, goal]
runTactic["Change", Hold[statement_], data_, goal_] := change[data, goal, HoldComplete[statement]]
runTactic["Have", Hold[name : _Symbol | _String, statement_], data_, goal_] := have[data, goal, HoldComplete[name], HoldComplete[statement]]
(* one equation, several, or a list of them *)
runTactic["RewriteRepeated", Hold[{lemmas___}], data_, goal_] := rewriteRepeated[data, goal, HoldComplete /@ Unevaluated[{lemmas}]]
runTactic["RewriteRepeated", Hold[lemmas__], data_, goal_] := rewriteRepeated[data, goal, HoldComplete /@ Unevaluated[{lemmas}]]
runTactic["Simplify", _, _, _] := kernelFailure["UnknownTactic", "The tactic \"Simplify\" is named \"RewriteRepeated\" now, beside \"Rewrite\" as ReplaceRepeated is beside Replace.", {}]
runTactic["Decide", Hold[], data_, goal_] := decide[data, goal]
runTactic["Classical", Hold[], data_, goal_] := classical[data, goal]
runTactic["Intuitionistic", Hold[], data_, goal_] := intuitionistic[data, goal]
runTactic["FindInstance", Hold[], data_, goal_] := findInstance[data, goal]
runTactic["Ring", Hold[], data_, goal_] := ring[data, goal]
runTactic["PolynomialReduce", Hold[], data_, goal_] := polynomialReduce[data, goal]
runTactic["LinearArithmetic", Hold[], data_, goal_] := linearArithmetic[data, goal]
runTactic["NonlinearArithmetic", Hold[], data_, goal_] := Block[{$productInequalities = True}, linearArithmetic[data, goal]]
runTactic["FindEquationalProof", Hold[], data_, goal_] := findEquationalProof[data, goal]
(* premises named as TypeTheoryFindProof gives them, a symbol in HoldForm, are the names *)
runTactic["FindProof", Hold[options___Rule], data_, goal_] := findProof[data, goal, Automatic, {options}]
runTactic["FindProof", Hold[All, options___Rule], data_, goal_] := findProof[data, goal, All, {options}]
runTactic["FindProof", Hold[{premises___}, options___Rule], data_, goal_] :=
	findProof[data, goal, Replace[HoldComplete /@ Unevaluated[{premises}], HoldComplete[HoldForm[name_]] :> HoldComplete[name], {1}], {options}]
runTactic["SumOfSquares", Hold[], data_, goal_] := sumOfSquares[data, goal]
runTactic["Witness", Hold[], data_, goal_] := witnessTactic[data, goal, Automatic]
runTactic["Witness", Hold[values__Integer], data_, goal_] := witnessTactic[data, goal, {values}]
runTactic["Witness", Hold[values__], data_, goal_] := termWitnessTactic[data, goal, HoldComplete[values]]
runTactic["Counterexample", Hold[], data_, goal_] := counterexampleTactic[data, goal, Automatic]
runTactic["Counterexample", Hold[values__Integer], data_, goal_] := counterexampleTactic[data, goal, {values}]
runTactic[Automatic, Hold[], data_, goal_] := portfolioProof[data, goal]
runTactic["Assumption", Hold[], data_, goal_] := assumption[data, goal]
runTactic["Hole", Hold[annotation___], data_, goal_] /; Length[{annotation}] <= 1 := holeTactic[data, goal, holeAnnotation[{annotation}]]
runTactic["Rewrite", Hold[term_], data_, goal_] := rewrite[data, goal, HoldComplete[term], "LeftToRight", None]
runTactic["Rewrite", Hold[term_, direction : "LeftToRight" | "RightToLeft"], data_, goal_] := rewrite[data, goal, HoldComplete[term], direction, None]
runTactic["Rewrite", Hold[term_, "At" -> (hypothesis : _Symbol | _String)], data_, goal_] := rewrite[data, goal, HoldComplete[term], "LeftToRight", HoldComplete[hypothesis]]
runTactic["Rewrite", Hold[term_, direction : "LeftToRight" | "RightToLeft", "At" -> (hypothesis : _Symbol | _String)], data_, goal_] :=
	rewrite[data, goal, HoldComplete[term], direction, HoldComplete[hypothesis]]
(* a core term with holes and the goals they leave, as a program translating a proof step by step gives them (refineGoal);
   the origin, text the program keeps for its reader, is recorded with the tactic and read by nothing here *)
runTactic["Refine", Hold[term_, goals_, Repeated["Origin" -> _String, {0, 1}]], data_, goal_] /; inertRefinementQ[term, goals] :=
	With[{core = term, specifications = goals}, refinementArguments[data, goal, core, specifications]]
runTactic["Refine", Hold[___], data_, goal_] :=
	tacticFailure["RefinementInvalid", "The refinement of the goal `1` is not a core term and a list of goals, with \"Origin\" -> text last.", data, goal]
runTactic["Focus", Hold[label_String], data_, goal_] := focusGoal[data, goal, label]
runTactic["Focus", Hold[position_Integer], data_, goal_] := focusGoal[data, goal, position]
runTactic[name_, _, _, _] := kernelFailure["UnknownTactic", "`1` is not a tactic, or is not given the arguments it takes.", {name}]

refinementArguments[data_, goal_, term_, specifications_] := If[
	ListQ[specifications] && AllTrue[specifications, refinementSpecificationQ] && refinementLabelsQ[data, specifications],
	refineGoal[data, goal, term, specifications],
	tacticFailure["RefinementInvalid", "The goals of the refinement of the goal `1` are not a list of goals, each with its type, binders, case and an id no other open goal has.", data, goal]
]


tacticFailure[tag_String, template_String, data_, goal_, parameters_List : {}] :=
	kernelFailure[tag, template, Prepend[parameters, goalDisplay[data, goal]]]


(* x : A |- B[x] for a goal (x : A) -> B, the solution being the function of x that solves the new goal *)
introduceVariable[data_, goal_, name_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
		dependentFunctionType[binderName_, domain_, codomain_, binder_] :> With[
			{id = freshFreeVariable[], newGoal = freshMetavariableId[]},
			{context = extendContext[current["Context"], id, Replace[name, Automatic -> binderName], domain, binder]},
			solveGoal[
				data,
				goal,
				pendingAbstraction[context, {id}, metavariable[newGoal]],
				{newGoal -> <|"Context" -> context, "Type" -> betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]], "Case" -> None|>}
			]
		],
		_ :> tacticFailure["NothingToIntroduce", "The goal `1` is not a universal statement, an implication or a function type.", data, goal]
	}]
]


exactTerm[data_, goal_, held_HoldComplete] := With[
	{current = currentGoal[data, goal], environment = data["Environment"], goalTypes = openGoalTypes[data]},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		With[{syntax = toSyntax @@ held},
			{result = elaborateSyntax[syntax, current["Type"]]},
			unifyOrFail[Last[result], current["Type"], syntax];
			With[{updated = keepSolvedGoals[data, goalTypes]},
				solveGoal[updated, goal, First @ finishElaboration[environment, current["Context"], result, instantiateMetavariables[current["Type"]]], {}]
			]
		]
	]
]


(* The term is applied to new metavariables until its type unifies with the goal; those left unsolved
   become new goals, the ones no other new goal mentions first, each with the hypotheses of the context
   it was made in. *)
applyTerm[data_, goal_, held_HoldComplete] := With[
	{current = currentGoal[data, goal], environment = data["Environment"], goalTypes = openGoalTypes[data]},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		With[{syntax = toSyntax @@ held},
			{elaborated = elaborateSyntax[syntax, None]},
			{applied = settleOverloads[applyUntilUnified[data, goal, First[elaborated], Last[elaborated], current["Type"]]]},
			{
				newIds = DeleteDuplicates @ Cases[applied, metavariable[id_] /; ! KeyExistsQ[goalTypes, id] :> id, {0, Infinity}],
				updated = keepSolvedGoals[data, goalTypes]
			},
			(* a premise P[x] whose P the conclusion fixed as a function is a redex until beta reduced, which the new
			   goal states it as, as the other tactics state theirs *)
			{newTypes = AssociationMap[Function[id, betaNormalize[instantiateMetavariables[$metavariableTypes[id]]]], newIds]},
			If[ ! FreeQ[{applied, Values[newTypes]}, _levelMetavariable],
				tacticFailure["UnsolvedUniverseLevel", "Could not infer every universe level while applying to the goal `1`.", data, goal]
			];
			(* the partial term is checked now, with its holes standing for terms of their types *)
			Block[{$metavariableTypes = Join[goalTypes, newTypes], $metavariableAssignments = <||>},
				withKernelCaches[checkHasType[environment, current["Context"], applied, instantiateProofTerm[updated, current["Type"]]]]
			];
			solveGoal[
				updated,
				goal,
				applied,
				Function[id, id -> <|"Context" -> KeyTake[current["Context"], $metavariableContexts[id]], "Type" -> newTypes[id], "Case" -> None|>] /@ SortBy[
					newIds,
					Function[id, ! FreeQ[Values[newTypes], metavariable[id]]]
				]
			]
		]
	]
]

applyUntilUnified[data_, goal_, term_, type_, target_] := If[ attemptOrRestore[unify[type, target]],
	instantiateMetavariables[term],
	Replace[weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]], {
		dependentFunctionType[_, domain_, codomain_, _] :> With[{argument = newMetavariable[domain]},
			applyUntilUnified[data, goal, application[term, argument], instantiateBoundVariable[codomain, argument], target]
		],
		_ :> tacticFailure["ApplyFailed", "The conclusion of the term does not match the goal `1`.", data, goal]
	}]
]


(* "Refine", term, goals: the goal solved by a core term with holes, its new goals listed with it, as a program gives them
   that translates a proof from another system step by step. The term refers to the goal's hypotheses as variables bound
   outside it, the last hypothesis nearest, and to the k-th goal listed as metavariable[k], applied to the values of that
   goal's own binders, which are not local definitions: a hole under the term's binders is a function of them, lifted out,
   and one hole may occur several times. metavariable[id] is the open goal another step listed with the id, where its
   hypotheses are this goal's. A goal is <|"Type" -> type, "Context" -> {binder, ...}, "Id" -> id, "Case" -> case|>: its
   binders follow the goal's hypotheses, each <|"Name" -> name, "Type" -> type|>, with "Binder" -> kind or with "Value" ->
   value, a local definition, each referring to those before it; its type is under all of them, and may mention the other
   goals' holes, as a premise mentions a witness, but not in a cycle. A goal of no binders of its own is its hole; one with
   binders is a goal in the context they extend, and its hole is the function of its proof, which other terms take in only
   once that proof is whole (delayedHoleFilledQ). The partial term is checked when the tactic runs, every hole standing
   for a term of its type, and the whole proof again when it is declared. *)
refineGoal[data_, goal_, term_, specifications_List] := With[
	{
		current = currentGoal[data, goal],
		environment = data["Environment"],
		goalTypes = openGoalTypes[data],
		holes = Table[freshMetavariableId[], Length[specifications]]
	},
	{hypotheses = Keys[current["Context"]], holeRules = refinementHoleRules[data, goal, holes, current["Context"]]},
	{
		built = MapThread[
			Function[{hole, specification}, refinementGoal[data, goal, current["Context"], hypotheses, holeRules, hole, specification]],
			{holes, specifications}
		]
	},
	(* each value of a built goal taken by Map, as Lookup over a list of none gives its default and not a list *)
	{solution = refinementCore[data, goal, term, holeRules, freeVariable /@ hypotheses], holeTypes = AssociationThread[holes, Map[Function[entry, entry["HoleType"]], built]]},
	If[ ! acyclicDependenciesQ[Map[Function[type, Intersection[Cases[type, metavariable[id_] :> id, {0, Infinity}], holes]], holeTypes]],
		tacticFailure["RefinementCyclic", "The types of the goals of the refinement of the goal `1` mention one another in a cycle.", data, goal]
	];
	Block[{$metavariableTypes = Join[goalTypes, holeTypes], $metavariableAssignments = <||>},
		withKernelCaches[
			Scan[Function[type, sortLevel[environment, current["Context"], type]], Values[holeTypes]];
			checkHasType[environment, current["Context"], solution, current["Type"]]
		]
	];
	With[{solved = solveGoal[data, goal, solution, Map[Function[entry, entry["Goal"]], built]], lifted = Select[built, Function[entry, entry["Lifted"] =!= None]]},
		Join[solved, <|
			"Assignments" -> Join[solved["Assignments"], Association[Map[Function[entry, entry["Lifted"]], lifted]]],
			"DelayedHoles" -> Join[
				Lookup[data, "DelayedHoles", <||>],
				Association[Map[Function[entry, First[entry["Lifted"]] -> <|"Type" -> entry["HoleType"], "Goal" -> First[entry["Goal"]]|>], lifted]]
			]
		|>]
	]
]

(* metavariable[k] the k-th hole, and metavariable[id] the open goal listed with the id, other than this one, whose
   hypotheses are all this goal's *)
refinementHoleRules[data_, goal_, holes_List, context_Association] := Join[
	MapIndexed[Function[{hole, position}, metavariable[First[position]] -> metavariable[hole]], holes],
	Map[
		Function[open, metavariable[data["Metavariables"][open]["Label"]] -> metavariable[open]],
		Select[
			DeleteCases[data["Goals"], goal],
			Function[open, And[
				StringQ[Lookup[data["Metavariables"][open], "Label", None]],
				SubsetQ[Keys[context], Keys[data["Metavariables"][open]["Context"]]]
			]]
		]
	]
]

(* a core term of Refine in the goal's context: its holes renamed, and the variables bound outside it those of scope, the
   last nearest. A hole that names no goal of the refinement, or a variable beyond scope, is refused. *)
refinementCore[data_, goal_, term_, holeRules_List, scope_List] := Which[
	! FreeQ[term, metavariable[hole_] /; ! MemberQ[Keys[holeRules], metavariable[hole]]],
		tacticFailure[
			"RefinementHole",
			"The refinement of the goal `1` has the hole `2`, which names neither a goal it lists nor an open goal with these hypotheses.",
			data,
			goal,
			{FirstCase[term, metavariable[hole_] /; ! MemberQ[Keys[holeRules], metavariable[hole]], None, {0, Infinity}]}
		],
	looseBoundRange[term] > Length[scope],
		tacticFailure["RefinementUnbound", "The refinement of the goal `1` refers to a variable bound outside it that is neither a hypothesis nor a binder of its goal.", data, goal],
	True,
		instantiateBoundVariables[ReplaceAll[term, holeRules], scope]
]

(* a goal of the refinement: its binders in a context extending the goal's, its type in that context, and its hole *)
refinementGoal[data_, goal_, context_, hypotheses_, holeRules_, hole_, specification_Association] := With[
	{binders = Lookup[specification, "Context", {}]},
	{ids = Table[freshFreeVariable[], Length[binders]]},
	{
		extended = Fold[
			Function[{accumulated, binder}, refinementBinder[data, goal, accumulated, hypotheses, holeRules, binder]],
			context,
			MapThread[List, {ids, binders, Most[FoldList[Append, {}, ids]]}]
		]
	},
	{type = refinementCore[data, goal, specification["Type"], holeRules, freeVariable /@ Join[hypotheses, ids]]},
	{
		entry = <|
			"Context" -> extended,
			"Type" -> type,
			"Case" -> Replace[Lookup[specification, "Case", None], name_String :> HoldComplete[name]],
			"Label" -> Lookup[specification, "Id", None]
		|>
	},
	If[ ids === {},
		<|"Goal" -> (hole -> entry), "HoleType" -> type, "Lifted" -> None|>,
		With[{inner = freshMetavariableId[]},
			<|
				"Goal" -> (inner -> entry),
				"HoleType" -> bindersWithDefinitions[dependentFunctionType, extended, ids, type],
				"Lifted" -> (hole -> pendingAbstraction[extended, ids, metavariable[inner]])
			|>
		]
	]
]

refinementBinder[data_, goal_, context_, hypotheses_, holeRules_, {id_, binder_Association, earlier_List}] := With[
	{scope = freeVariable /@ Join[hypotheses, earlier], name = Replace[binder["Name"], name_String :> HoldComplete[name]]},
	If[ KeyExistsQ[binder, "Value"],
		extendLocalDefinition[context, id, name, refinementCore[data, goal, binder["Type"], holeRules, scope], refinementCore[data, goal, binder["Value"], holeRules, scope]],
		extendContext[context, id, name, refinementCore[data, goal, binder["Type"], holeRules, scope], Lookup[binder, "Binder", "Explicit"]]
	]
]

(* the holes whose types mention no hole left, taken away until none is left, or a cycle is *)
acyclicDependenciesQ[dependencies_Association] := FixedPoint[
	Function[remaining, Select[remaining, Function[mentioned, IntersectingQ[mentioned, Keys[remaining]]]]],
	dependencies
] === <||>

(* Refine's arguments are values: every symbol in them, outside the held names, is a head of a core term or of the lists,
   rules and associations around it, none of which evaluates to anything but itself. They are checked so before they are
   used, so a term from elsewhere cannot run as they are read. *)
SetAttributes[inertRefinementQ, HoldAllComplete]
inertRefinementQ[arguments___] := SubsetQ[
	$refinementSymbols,
	DeleteDuplicates @ Cases[ReplaceAll[Hold[arguments], HoldPattern[HoldComplete[_]] :> Null], symbol_Symbol :> HoldComplete[symbol], {0, Infinity}, Heads -> True]
]

$refinementSymbols = HoldComplete /@ Unevaluated[{
	Hold, List, Rule, Association, Null, None, boundVariable, metavariable, universeSort, constantReference, application,
	lambdaAbstraction, dependentFunctionType, localDefinition, naturalLiteral, projection, levelParameter, levelSuccessor,
	levelMaximum, levelImpredicativeMaximum
}]

$binderKinds = "Explicit" | "Implicit" | "StrictImplicit" | "InstanceImplicit"

refinementSpecificationQ[specification_Association] := And[
	KeyExistsQ[specification, "Type"],
	SubsetQ[{"Type", "Context", "Id", "Case"}, Keys[specification]],
	MatchQ[Lookup[specification, "Context", {}], {___Association}],
	AllTrue[Lookup[specification, "Context", {}], refinementBinderQ],
	MatchQ[Lookup[specification, "Id", None], None | _String],
	MatchQ[Lookup[specification, "Case", None], None | _String | HoldComplete[_]]
]
refinementSpecificationQ[_] := False

refinementBinderQ[binder_Association] := And[
	KeyExistsQ[binder, "Name"] && KeyExistsQ[binder, "Type"],
	SubsetQ[{"Name", "Type", "Value", "Binder"}, Keys[binder]],
	MatchQ[binder["Name"], _String | HoldComplete[_]],
	! (KeyExistsQ[binder, "Value"] && KeyExistsQ[binder, "Binder"]),
	MatchQ[Lookup[binder, "Binder", "Explicit"], $binderKinds | {$binderKinds, 0 | 1}]
]

(* the ids of the goals listed are distinct, and none is an open goal's *)
refinementLabelsQ[data_, specifications_List] := With[
	{
		labels = DeleteCases[Map[Function[specification, Lookup[specification, "Id", None]], specifications], None],
		open = DeleteCases[Map[Function[open, Lookup[data["Metavariables"][open], "Label", None]], data["Goals"]], None]
	},
	DuplicateFreeQ[labels] && ! IntersectingQ[labels, open]
]

(* the binders of the variables ids of context around body, as makeLambda and makeDependentFunctionType make them, a
   variable with a value bound by a local definition, as Refine's goals keep it *)
bindersWithDefinitions[head_, context_Association, ids_List, body_] := Fold[
	Function[{accumulated, pair}, With[{entry = context[First[pair]], earlier = Last[pair]},
		If[ KeyExistsQ[entry, "Value"],
			Construct[localDefinition, entry["Name"], abstractFreeVariables[entry["Type"], earlier], abstractFreeVariables[entry["Value"], earlier], accumulated],
			Construct[head, entry["Name"], abstractFreeVariables[entry["Type"], earlier], accumulated, entry["Binder"]]
		]
	]],
	abstractFreeVariables[body, ids],
	Reverse[MapThread[List, {ids, Most[FoldList[Append, {}, ids]]}]]
]

(* "Focus", id: the open goal listed with the id goes first *)
focusGoal[data_, goal_, label_String] := Replace[
	Select[data["Goals"], Function[open, Lookup[data["Metavariables"][open], "Label", None] === label]],
	{
		{open_} :> Join[data, <|"Goals" -> Prepend[DeleteCases[data["Goals"], open], open]|>],
		_ :> tacticFailure["GoalUnknown", "No open goal of the proof has the id `2`; the first goal is `1`.", data, goal, {label}]
	}
]

(* "Focus", k: the kth open goal goes first, the others keep their order; a negative k counts from the last *)
focusGoal[data_, goal_, position_Integer] := If[ 1 <= Abs[position] <= Length[data["Goals"]],
	With[{open = First[Take[data["Goals"], {position}]]},
		Join[data, <|"Goals" -> Prepend[DeleteCases[data["Goals"], open], open]|>]
	],
	tacticFailure["GoalUnknown", "The proof has `2` open goals and no goal `3`; the first goal is `1`.", data, goal, {Length[data["Goals"]], position}]
]


(* like every tactic's comparison, outside the kernel's check, so the type queries check *)
reflexivity[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
		application[application[application[constantReference[equality_, levels_], type_], left_], right_] /; equalityTypeQ[environment, equality] :> If[
			(* the comparison remembers its steps, as a kernel check does: without them it repeats the comparisons of the
			   parts once for each way it reached them, three times as long for each successor in Quotient[k + d, d] *)
			withKernelCaches[definitionallyEqualQ[environment, current["Context"], left, right]],
			solveGoal[data, goal, makeApplication[constantReference[First[constantRecord[environment, equality]["Constructors"]], levels], {type, left}], {}],
			tacticFailure["NotReflexive", "The two sides of the goal `1` are not equal by computation.", data, goal]
		],
		_ :> tacticFailure["EquationExpected", "The goal `1` is not an equation.", data, goal]
	}]
]

(* a type of equations, as Equal is, or an imported library's: an inductive type of a type A and two elements of
   it, whose one constructor makes an element x equal to x *)
equalityTypeQ[environment_, name_HoldComplete] := With[{record = constantRecord[environment, name]},
	And[
		MatchQ[record, KeyValuePattern[{"Kind" -> "InductiveType", "Constructors" -> {_}}]],
		MatchQ[record["Type"], dependentFunctionType[_, _, dependentFunctionType[_, boundVariable[0], dependentFunctionType[_, boundVariable[1], _universeSort, _], _], _]],
		MatchQ[
			constantRecord[environment, First[record["Constructors"]]]["Type"],
			dependentFunctionType[_, _, dependentFunctionType[_, boundVariable[0], application[application[application[constantReference[name, _], boundVariable[1]], boundVariable[0]], boundVariable[0]], _], _]
		]
	]
]


(* outside the kernel's check, so the type queries check *)
assumption[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[
		SelectFirst[
			Reverse @ Keys[current["Context"]],
			Function[id, withKernelCaches[definitionallyEqualQ[environment, current["Context"], current["Context"][id]["Type"], current["Type"]]]],
			None
		],
		{
			None :> tacticFailure["NoAssumption", "No hypothesis proves the goal `1`.", data, goal],
			id_ :> solveGoal[data, goal, freeVariable[id], {}]
		}
	]
]


(* ::Subsection:: *)
(*Rewrite*)


(* The proof h is applied to new metavariables until its type is an equation lhs == rhs of a type of
   equations. The first subterm of the statement that unifies with the side to replace, children before
   their parent and functions before arguments, fixes those
   metavariables, and every copy of that instance is abstracted into the motive P.
   Left to right, the new goal is P[rhs], carried back along the equation to a proof of the goal P[lhs];
   right to left, the new goal is P[lhs], carried forward to P[rhs]. A new goal whose two sides are the
   same term is closed by reflexivity.
   At a hypothesis k : P[lhs], left to right, k is carried forward to a proof of P[rhs], which a new
   hypothesis of the same name takes, and right to left back; the new hypothesis replaces k unless the
   goal or another hypothesis depends on k. *)
rewrite[data_, goal_, held_HoldComplete, direction_String, location_] := With[
	{current = currentGoal[data, goal], environment = data["Environment"], goalTypes = openGoalTypes[data]},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		Replace[location, {
			None :> rewriteGoal[data, goal, current, goalTypes, rewrittenStatement[data, goal, current, goalTypes, toSyntax @@ held, direction, current["Type"]], direction],
			name_HoldComplete :> With[{id = hypothesisId[data, goal, current["Context"], name]},
				rewriteHypothesis[
					data,
					goal,
					current,
					goalTypes,
					rewrittenStatement[data, goal, current, goalTypes, toSyntax @@ held, direction, current["Context"][id]["Type"]],
					direction,
					id
				]
			]
		}]
	]
]

(* the equation, its instance in the statement and the motive: <|"Left", "Right", "Proof", "Type", "Recursor",
   "Instance", "Motive" -> P, "Statement" -> the statement rewritten|> *)
rewrittenStatement[data_, goal_, current_, goalTypes_, syntax_, direction_String, statement_] := Module[
	{environment = data["Environment"], context = current["Context"], elaborated, equation, side, target, left, right, proof, elementType, levels, instance, motiveBody},
	elaborated = elaborateSyntax[syntax, None];
	equation = equationOf[data, goal, settleOverloads[First[elaborated]], Last[elaborated]];
	side = If[direction === "LeftToRight", equation["Left"], equation["Right"]];
	target = instantiateMetavariables[statement];
	If[ instancePatternKey[instantiateMetavariables[side]] === None,
		tacticFailure["PatternExpected", "In the goal `1`, the side of the equation to rewrite is an unknown term.", data, goal]
	];
	If[ ! firstInstanceUnifiedQ[target, side],
		tacticFailure["NoInstance", "The goal `1` has no instance of `2`.", data, goal, {displayCoreTerm[environment, context, instantiateMetavariables[side]]}]
	];
	{left, right, proof, elementType} = instantiateMetavariables /@ {equation["Left"], equation["Right"], equation["Proof"], equation["Type"]};
	(* levels are instantiated where they stand, in a constant *)
	levels = Last @ instantiateMetavariables[constantReference[equation["Equality"], equation["Levels"]]];
	If[ ! FreeQ[{proof, left, right, levels}, metavariable[id_] /; ! KeyExistsQ[goalTypes, id]] || ! FreeQ[{proof, left, right, levels}, _levelMetavariable],
		tacticFailure["UnsolvedImplicitArgument", "Could not infer every argument of the equation used to rewrite the goal `1`.", data, goal]
	];
	instance = If[direction === "LeftToRight", left, right];
	(* the subterm the side unified with may be equal to the instance only by computation, as m 2 is to m (1 + 1),
	   so every subterm equal to it is abstracted, not only its copies; a goal with none left has no instance *)
	motiveBody = withKernelCaches[abstractInstances[instantiateMetavariables[target], instance, instanceOfQ[environment, context, instance]]];
	If[ ! boundVariableOccursQ[motiveBody, 0],
		tacticFailure["NoInstance", "The goal `1` has no instance of `2`.", data, goal, {displayCoreTerm[environment, context, instance]}]
	];
	<|
		"Left" -> left,
		"Right" -> right,
		"Proof" -> proof,
		"Type" -> elementType,
		"Equality" -> equation["Equality"],
		"Levels" -> levels,
		"Recursor" -> equationRecursor[data, goal, context, equation["Equality"], levels, instantiateMetavariables[target]],
		"Instance" -> instance,
		"Motive" -> motiveBody,
		"Statement" -> betaNormalize[instantiateBoundVariable[motiveBody, If[direction === "LeftToRight", right, left]]]
	|>
]

rewriteGoal[data_, goal_, current_, goalTypes_, rewritten_Association, direction_String] := With[
	{
		newId = freshMetavariableId[],
		environment = data["Environment"],
		context = current["Context"],
		updated = keepSolvedGoals[data, goalTypes]
	},
	With[{solution = If[direction === "LeftToRight", transportBackward, transportForward][rewritten, context, metavariable[newId]]},
		Replace[
			Block[{$metavariableTypes = Join[goalTypes, <|newId -> rewritten["Statement"]|>], $metavariableAssignments = <||>},
				catchKernelFailure[withKernelCaches[checkHasType[environment, context, solution, instantiateProofTerm[updated, current["Type"]]]]]
			],
			_Failure :> motiveFailure[data, goal, context, rewritten]
		];
		closeIfSidesSame[
			solveGoal[updated, goal, solution, {newId -> <|"Context" -> context, "Type" -> rewritten["Statement"], "Case" -> None|>}],
			newId,
			rewritten["Statement"]
		]
	]
]

rewriteHypothesis[data_, goal_, current_, goalTypes_, rewritten_Association, direction_String, id_] := Module[
	{environment = data["Environment"], context = current["Context"], newId = freshFreeVariable[], newGoal = freshMetavariableId[], proof, others, newContext},
	proof = If[direction === "LeftToRight", transportForward, transportBackward][rewritten, context, freeVariable[id]];
	Replace[
		Block[{$metavariableTypes = goalTypes, $metavariableAssignments = <||>},
			catchKernelFailure[withKernelCaches[checkHasType[environment, context, proof, rewritten["Statement"]]]]
		],
		_Failure :> motiveFailure[data, goal, context, rewritten]
	];
	others = KeyDrop[context, id];
	newContext = extendContext[
		If[FreeQ[{current["Type"], rewritten["Statement"], Lookup[Values[others], "Type"]}, freeVariable[id]], others, context],
		newId,
		context[id]["Name"],
		rewritten["Statement"],
		context[id]["Binder"]
	];
	solveGoal[
		keepSolvedGoals[data, goalTypes],
		goal,
		Construct[application, pendingAbstraction[newContext, {newId}, metavariable[newGoal]], proof],
		{newGoal -> <|"Context" -> newContext, "Type" -> current["Type"], "Case" -> None|>}
	]
]

(* m, a proof of P[lhs], carried along the equation to a proof of P[rhs]: the equation's recursor with the
   motive (y, t) ↦ P[y] takes m as its one minor premise *)
transportForward[rewritten_Association, context_, m_] := makeApplication[rewritten["Recursor"], {
	rewritten["Type"],
	rewritten["Left"],
	rewriteMotive[context, rewritten["Equality"], rewritten["Levels"], rewritten["Type"], rewritten["Left"], rewritten["Motive"], None],
	m,
	rewritten["Right"],
	rewritten["Proof"]
}]

(* m, a proof of P[rhs], carried back to a proof of P[lhs]: the recursor with the motive (y, t) ↦ P[y] -> P[lhs]
   and the identity as its minor premise gives a function from P[rhs] to P[lhs] *)
transportBackward[rewritten_Association, context_, m_] := Construct[
	application,
	makeApplication[rewritten["Recursor"], {
		rewritten["Type"],
		rewritten["Left"],
		rewriteMotive[context, rewritten["Equality"], rewritten["Levels"], rewritten["Type"], rewritten["Left"], rewritten["Motive"], rewritten["Left"]],
		Construct[lambdaAbstraction, HoldComplete[p], instantiateBoundVariable[rewritten["Motive"], rewritten["Left"]], boundVariable[0], "Explicit"],
		rewritten["Right"],
		rewritten["Proof"]
	}],
	m
]

motiveFailure[data_, goal_, context_, rewritten_Association] := tacticFailure[
	"MotiveNotTypeCorrect",
	"Abstracting `2` in the goal `1` gives a statement that is not well typed.",
	data,
	goal,
	{displayCoreTerm[data["Environment"], context, rewritten["Instance"]]}
]

(* the proof applied to new metavariables until its type is an equation of a type of equations *)
equationOf[data_, goal_, proof_, type_] := Replace[
	weakHeadNormalForm[$elaborationEnvironment, $elaborationContext, instantiateMetavariables[type]],
	{
		application[application[application[constantReference[equality_, levels_], elementType_], left_], right_] /; equalityTypeQ[$elaborationEnvironment, equality] :>
			<|"Proof" -> proof, "Equality" -> equality, "Levels" -> levels, "Type" -> elementType, "Left" -> left, "Right" -> right|>,
		dependentFunctionType[_, domain_, codomain_, _] :> With[{argument = newMetavariable[domain]},
			equationOf[data, goal, application[proof, argument], instantiateBoundVariable[codomain, argument]]
		],
		_ :> tacticFailure["EquationExpected", "The term given to rewrite the goal `1` does not prove an equation.", data, goal]
	}
]

(* A subterm can be an instance of the pattern only if it has the pattern's head, a constant at any
   levels, a variable or a literal, and as many arguments; a pattern whose head is unknown has no key. *)
instancePatternKey[term_] := Replace[applicationSpine[term], {
	{metavariable[_], _} :> None,
	{constantReference[name_, _], arguments_} :> {name, Length[arguments]},
	{head_, arguments_} :> {head, Length[arguments]}
}]

(* unifies the pattern with the first subterm of term that can be its instance, and gives True if one does *)
firstInstanceUnifiedQ[term_, pattern_] := With[{key = instancePatternKey[instantiateMetavariables[pattern]]},
	AnyTrue[
		instanceCandidates[term],
		Function[candidate, instancePatternKey[candidate] === key && attemptOrRestore[unify[candidate, pattern]]]
	]
]

(* the subterms of term that no binder of term binds into, each once, children before their parent *)
instanceCandidates[term_] := DeleteDuplicates @ Catenate @ Last @ Reap[sowInstanceCandidates[term], "candidate"]

sowInstanceCandidates[term : application[function_, argument_]] := (sowInstanceCandidates[function]; sowInstanceCandidates[argument]; sowInstanceCandidate[term])
sowInstanceCandidates[term : (lambdaAbstraction | dependentFunctionType)[_, domain_, body_, _]] :=
	(sowInstanceCandidates[domain]; sowInstanceCandidates[body]; sowInstanceCandidate[term])
sowInstanceCandidates[term : localDefinition[_, type_, value_, body_]] :=
	(sowInstanceCandidates[type]; sowInstanceCandidates[value]; sowInstanceCandidates[body]; sowInstanceCandidate[term])
sowInstanceCandidates[term : projection[_, _, inner_]] := (sowInstanceCandidates[inner]; sowInstanceCandidate[term])
sowInstanceCandidates[term_] := sowInstanceCandidate[term]

sowInstanceCandidate[term_] := If[looseBoundRange[term] == 0, Sow[term, "candidate"]]

(* term with every copy of instance, or with a test every subterm the test takes, replaced by the variable of a
   binder just outside it *)
abstractInstances[term_, instance_] := abstractInstances[term, instance, Function[candidate, candidate === instance]]
abstractInstances[term_, instance_, instanceQ_] := Block[{$instanceMemo = <||>}, abstractInstance[term, instanceQ, 0]]

abstractInstance[term_, instanceQ_, depth_] := Lookup[
	$instanceMemo,
	Key[{term, depth}],
	$instanceMemo[{term, depth}] = If[instanceQ[term], boundVariable[depth], abstractInstanceBelow[term, instanceQ, depth]]
]

abstractInstanceBelow[application[function_, argument_], instanceQ_, depth_] :=
	Construct[application, abstractInstance[function, instanceQ, depth], abstractInstance[argument, instanceQ, depth]]
abstractInstanceBelow[(head : lambdaAbstraction | dependentFunctionType)[name_, domain_, body_, binder_], instanceQ_, depth_] :=
	Construct[head, name, abstractInstance[domain, instanceQ, depth], abstractInstance[body, instanceQ, depth + 1], binder]
abstractInstanceBelow[localDefinition[name_, type_, value_, body_], instanceQ_, depth_] :=
	Construct[localDefinition, name, abstractInstance[type, instanceQ, depth], abstractInstance[value, instanceQ, depth], abstractInstance[body, instanceQ, depth + 1]]
abstractInstanceBelow[projection[structure_, index_, inner_], instanceQ_, depth_] := Construct[projection, structure, index, abstractInstance[inner, instanceQ, depth]]
abstractInstanceBelow[term_, _, _] := term

(* The subterms a rewrite takes for its instance: a copy, or a subterm with no
   variable of a binder inside the goal and no hole, with the instance's head and number of arguments, equal to it
   without unfolding a definition. A subterm equal to the instance
   only once a definition unfolds is no instance: a full test could unfold far, and leave a motive that is not well
   typed. *)
instanceOfQ[environment_, context_, instance_] := With[{key = instancePatternKey[instance], closedQ = FreeQ[instance, _metavariable]},
	Function[candidate, Or[
		candidate === instance,
		closedQ && looseBoundRange[candidate] == 0 && FreeQ[candidate, _metavariable] && instancePatternKey[candidate] === key && equalWithoutUnfoldingQ[environment, context, candidate, instance]
	]]
]

(* two closed terms equal without unfolding a definition: the same, the same number by arithmetic on literals, the
   same number of successors of bases equal in this way, or the same head applied to arguments equal in the same way.
   m 2 and m (1 + 1) are, and f[k + 1] and f[successor[k]], which show alike; Doubled[2] + 1 and 4 + 1 are not, as
   Doubled must unfold, which reducing the head Plus would do to its arguments. *)
equalWithoutUnfoldingQ[environment_, context_, a_, b_] := Or[
	a === b,
	With[{valueA = literalValue[environment, context, a]}, valueA =!= None && valueA === literalValue[environment, context, b]],
	With[{offsetA = successorOffset[environment, a], offsetB = successorOffset[environment, b]},
		Last[offsetA] > 0 && Last[offsetA] === Last[offsetB] && equalWithoutUnfoldingQ[environment, context, First[offsetA], First[offsetB]]
	],
	With[{spineA = applicationSpine[a], spineB = applicationSpine[b]},
		And[
			Last[spineA] =!= {},
			First[spineA] === First[spineB],
			Length[Last[spineA]] == Length[Last[spineB]],
			AllTrue[Transpose[{Last[spineA], Last[spineB]}], Function[pair, equalWithoutUnfoldingQ[environment, context, First[pair], Last[pair]]]]
		]
	]
]

(* a term as k successors of a base, {base, k}, read without reducing: successor[x], and x + k for a literal k and the
   registered addition, which the kernel reads as k successors of x *)
successorOffset[environment_, term_] := Replace[naturalNumberSettings[environment], {settings_Association :> offsetOver[settings, term], _ :> {term, 0}}]

offsetOver[settings_, application[constantReference[successor_, {}], argument_]] /; successor === settings["Successor"] :=
	With[{inner = offsetOver[settings, argument]}, {First[inner], Last[inner] + 1}]
offsetOver[settings_, application[application[constantReference[addition_, {}], left_], naturalLiteral[k_Integer]]] /; addition === Lookup[settings["Operations"], "Addition", None] :=
	With[{inner = offsetOver[settings, left]}, {First[inner], Last[inner] + k}]
offsetOver[_, term_] := {term, 0}

(* the literal a term computes to by the registered operations on literals alone, or None *)
literalValue[_, _, literal_naturalLiteral] := literal
literalValue[environment_, context_, term_] := With[{spine = applicationSpine[term]},
	If[ MatchQ[First[spine], _constantReference] && Last[spine] =!= {},
		With[{arguments = Function[argument, literalValue[environment, context, argument]] /@ Last[spine]},
			If[FreeQ[arguments, None], Replace[literalOperationResult[environment, context, First[First[spine]], arguments], Except[_naturalLiteral] -> None], None]
		],
		None
	]
]

(* the recursor of the type of equations, eliminating into the sort of the goal *)
equationRecursor[data_, goal_, context_, equality_, levels_List, target_] := With[
	{record = constantRecord[data["Environment"], recursorName[equality]], eliminationLevel = sortLevel[data["Environment"], context, target]},
	If[ ! TrueQ[record["EliminationUniverse"]] && ! levelEquivalentQ[eliminationLevel, 0],
		tacticFailure["LargeElimination", "In the goal `1`, the equation can only rewrite a proposition.", data, goal]
	];
	constantReference[recursorName[equality], If[TrueQ[record["EliminationUniverse"]], Prepend[levels, motiveUniverse[data, goal, eliminationLevel]], levels]]
]

(* The universe parameter of a recursor whose motive goes into a goal of level level. Under rules with Prop a
   motive goes into Sort u, so u is the goal's level; without Prop it goes into Type u, which is Sort (u + 1),
   so u is one level less (InductiveTypes.wl builds the motive so). *)
motiveUniverse[data_, goal_, level_] := If[ rulesSetting[data["Environment"], "Prop"],
	level,
	Replace[levelPredecessor[normalizeLevel[level]], None :> tacticFailure[
		"MotiveUniverse",
		"In the goal `1`, the universe level `2` of the goal has no level below it, which a motive into a Type needs.",
		data,
		goal,
		{level}
	]]
]

(* l - 1 for a canonical level l >= 1 that has one, or None, as for a parameter u, which may be 0 *)
levelPredecessor[n_Integer /; n >= 1] := n - 1
levelPredecessor[levelSuccessor[base_, 1]] := base
levelPredecessor[levelSuccessor[base_, k_Integer /; k > 1]] := levelSuccessor[base, k - 1]
levelPredecessor[levelMaximum[levels__]] := With[{predecessors = levelPredecessor /@ {levels}}, If[MemberQ[predecessors, None], None, normalizeLevel[levelMaximum @@ predecessors]]]
levelPredecessor[_] := None

(* (y, t) ↦ P[y] -> P[result], or (y, t) ↦ P[y] when result is None, t being a proof that start equals y *)
rewriteMotive[context_, equality_, levels_List, elementType_, start_, motiveBody_, result_] := With[
	{variable = freshFreeVariable[], equation = freshFreeVariable[]},
	With[
		{
			local = extendContext[
				extendContext[context, variable, HoldComplete[y], elementType, "Explicit"],
				equation,
				HoldComplete[t],
				makeApplication[constantReference[equality, levels], {elementType, start, freeVariable[variable]}],
				"Explicit"
			],
			atVariable = instantiateBoundVariable[motiveBody, freeVariable[variable]]
		},
		makeLambda[local, {variable, equation}, If[
			result === None,
			atVariable,
			Construct[dependentFunctionType, HoldComplete[p], atVariable, instantiateBoundVariable[motiveBody, result], "Explicit"]
		]]
	]
]

(* ::Subsection:: *)
(*Change, RewriteRepeated and Decide*)


(* The goal replaced by a statement equal to it by computation, which a rewrite can then reach into: the
   new goal's solution solves the goal as it is. The comparison is outside the kernel's check, so its type
   queries check. *)
change[data_, goal_, held_HoldComplete] := With[
	{current = currentGoal[data, goal], environment = data["Environment"], goalTypes = openGoalTypes[data], newGoal = freshMetavariableId[]},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		With[{statement = First @ finishElaboration[
			environment,
			current["Context"],
			elaborateSyntax[toSyntax @@ held, inferType[environment, current["Context"], current["Type"]]],
			inferType[environment, current["Context"], current["Type"]]
		]},
			If[ ! withKernelCaches[definitionallyEqualQ[environment, current["Context"], statement, current["Type"]]],
				tacticFailure["NotDefinitionallyEqual", "The statement given is not equal by computation to the goal `1`.", data, goal]
			];
			solveGoal[keepSolvedGoals[data, goalTypes], goal, metavariable[newGoal], {newGoal -> <|"Context" -> current["Context"], "Type" -> statement, "Case" -> None|>}]
		]
	]
]

(* "Have", h, statement: the statement, a type in the context of the goal, becomes a goal of its own, the first, and the
   goal goes on with it as the hypothesis h. The goal is solved by the function of h that solves it, applied to the
   proof of the statement. *)
have[data_, goal_, name_HoldComplete, held_HoldComplete] := With[
	{
		current = currentGoal[data, goal], environment = data["Environment"], goalTypes = openGoalTypes[data],
		statementGoal = freshMetavariableId[], newGoal = freshMetavariableId[], id = freshFreeVariable[]
	},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		With[{elaborated = finishElaboration[environment, current["Context"], elaborateSyntax[toSyntax @@ held, None], None]},
			{statement = First[elaborated]},
			If[ ! MatchQ[weakHeadNormalForm[environment, current["Context"], Last[elaborated]], _universeSort],
				tacticFailure["StatementExpected", "`2` is not a statement or a type in the goal `1`.", data, goal, {displayCoreTerm[environment, current["Context"], statement]}]
			];
			With[{context = extendContext[current["Context"], id, name, statement, "Explicit"]},
				solveGoal[
					keepSolvedGoals[data, goalTypes],
					goal,
					Construct[application, pendingAbstraction[context, {id}, metavariable[newGoal]], metavariable[statementGoal]],
					{
						statementGoal -> <|"Context" -> current["Context"], "Type" -> statement, "Case" -> None|>,
						newGoal -> <|"Context" -> context, "Type" -> current["Type"], "Case" -> None|>
					}
				]
			]
		]
	]
]


(* Each lemma in turn rewrites the goal, left side to right side, the first that applies each time, until
   none does or the goal repeats, as commutativity would make it; the goal is then closed by reflexivity
   if its sides are equal by computation. A lemma that applies nowhere is no failure, but a goal that no
   lemma changes and reflexivity does not close is. *)
rewriteRepeated[data_, goal_, lemmas_List] := Replace[
	rewritingSteps[data, goal, lemmas, {}],
	{
		{state_, None, _} :> state,
		{state_, current_, _} :> Replace[
			closedByReflexivity[state, current],
			None :> If[
				currentGoal[state, current]["Type"] =!= currentGoal[data, goal]["Type"],
				state,
				tacticFailure["NoProgress", "The lemmas leave the goal `1` as it is, and its sides are not equal by computation.", data, goal]
			]
		]
	}
]

(* {state, the goal as rewritten so far or None once a rewrite closed it, whether a lemma rewrote it};
   at most a hundred rewrites *)
rewritingSteps[state_, goal_, lemmas_List, seen_List] := If[
	Length[seen] >= 100 || MemberQ[seen, currentGoal[state, goal]["Type"]],
	{state, goal, seen =!= {}},
	Replace[firstRewrite[state, goal, lemmas], {
		None :> {state, goal, seen =!= {}},
		(* the rewritten goal comes first, unless the rewrite closed it *)
		rewritten_ /; Length[rewritten["Goals"]] < Length[state["Goals"]] :> {rewritten, None, True},
		rewritten_ :> rewritingSteps[rewritten, First[rewritten["Goals"]], lemmas, Append[seen, currentGoal[state, goal]["Type"]]]
	}]
]

(* the state after the first lemma that rewrites the goal, or None; a definition named among the lemmas
   unfolds where it computes instead *)
firstRewrite[state_, goal_, {}] := None
firstRewrite[state_, goal_, {lemma_, rest___}] := Replace[
	withOpenGoals[state, Quiet @ catchKernelFailure[
		If[definitionNamedQ[state, goal, lemma], unfold[state, goal, lemma], rewrite[state, goal, lemma, "LeftToRight", None]]
	]],
	_Failure :> firstRewrite[state, goal, {rest}]
]

(* a name that is no hypothesis of the goal and stands for a definition *)
definitionNamedQ[data_, goal_, held_HoldComplete] := With[{name = aliasResolvedName[data["Environment"], held]},
	And[
		! MemberQ[Lookup[Values[data["Metavariables"][goal]["Context"]], "Name"], held],
		constantDeclaredQ[data["Environment"], name],
		constantRecord[data["Environment"], name]["Kind"] === "Definition"
	]
]

(* The first application of the definition in the goal, children before their parent, that computes, in
   its place. A definition by recursion on one of its arguments, as Join is on its first, computes where
   that argument is a constructor applied: it gives the recursor's rule for that constructor, with each
   recursive call folded back into the definition, so Join[Prepend[l, x], m] gives
   Prepend[Join[l, m], x]. Any other definition, given all its arguments, is its value applied to them.
   The new goal is equal to the goal by computation, so its solution solves the goal. *)
unfold[data_, goal_, held_HoldComplete] := With[
	{current = currentGoal[data, goal], environment = data["Environment"], name = aliasResolvedName[data["Environment"], held]},
	Replace[
		SelectFirst[
			Function[candidate, {candidate, unfoldedApplication[environment, current["Context"], name, candidate]}] /@ instanceCandidates[current["Type"]],
			Function[pair, Last[pair] =!= None],
			None
		],
		{
			None :> tacticFailure["NothingToUnfold", "The definition `2` computes nowhere in the goal `1`.", data, goal, {HoldForm @@ held}],
			{instance_, unfolded_} :> With[
				{newGoal = freshMetavariableId[], statement = betaNormalize[instantiateBoundVariable[abstractInstances[current["Type"], instance], unfolded]]},
				solveGoal[data, goal, metavariable[newGoal], {newGoal -> <|"Context" -> current["Context"], "Type" -> statement, "Case" -> None|>}]
			]
		}
	]
]

(* the state with the goal closed by reflexivity, or None *)
closedByReflexivity[state_, goal_] := Replace[
	withOpenGoals[state, Quiet @ catchKernelFailure[reflexivity[state, goal]]],
	_Failure -> None
]


(* A closed proposition gets its decision from the instances of Decidable[p]: the
   prelude's decide == and <= on the natural numbers, And, Or, Not, True and False, and an environment may
   declare more; the kernel computes Decide of it to True, and "decideSoundness" turns
   "equalityReflexivity"[True] into a proof of the goal. *)
decide[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$decisionConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["DecisionUnavailable", "The environment of the goal `1` lacks the decisions of the prelude.", data, goal]
	];
	With[{decision = findInstance[environment, current["Context"], makeApplication[preludeConstant[Decidable], {current["Type"]}]]},
		If[ decision === None,
			tacticFailure["NotDecidable", "No instance of Decidable decides the goal `1`.", data, goal]
		];
		(* the computation of a closed decision remembers its steps, as a kernel check does *)
		Replace[withKernelCaches[weakHeadNormalForm[environment, current["Context"], makeApplication[preludeConstant[DecideProposition], {current["Type"], decision}]]], {
			constantReference[HoldComplete["true"], _] :> solveGoal[data, goal, makeApplication[preludeConstant["decideSoundness"], {
				current["Type"],
				decision,
				makeApplication[constantReference[HoldComplete["equalityReflexivity"], {1}], {preludeConstant[Booleans], preludeConstant["true"]}]
			}], {}],
			constantReference[HoldComplete["false"], _] :> tacticFailure["DecidedFalse", "The goal `1` is false.", data, goal],
			_ :> tacticFailure["NotDecided", "The decision of the goal `1` does not compute to True or False, as when it has variables.", data, goal]
		}]
	]
]

$decisionConstants = HoldComplete /@ Unevaluated[{Decidable, DecideProposition, "decideSoundness", Booleans, "true", "equalityReflexivity"}]

SetAttributes[preludeConstant, HoldAll]
preludeConstant[name_] := constantReference[HoldComplete[name], {}]


(* ::Subsection:: *)
(*Classical*)


(* A goal of classical propositional logic, from the hypotheses that are propositions. Its atoms are the parts that no
   connective builds: any proposition but a conjunction, a disjunction, a negation, an implication, True or False. A truth
   table checks that every assignment of the atoms that makes the hypotheses true makes the goal true. Then each atom is
   split by "excludedMiddle", with the recursor of Or, and under each assignment a hypothesis false there proves the goal by
   "falseElimination", and otherwise the goal, true there, is built from the atoms' cases by its connectives. *)
classical[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$classicalConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["ClassicalUnavailable", "The environment of the goal `1` lacks the connectives and the excluded middle of the prelude.", data, goal]
	];
	If[ ! propositionTermQ[environment, current["Context"], current["Type"]],
		tacticFailure["NotAProposition", "The goal `1` is not a proposition.", data, goal]
	];
	classicalProof[data, goal, current["Type"], classicalFormula[environment, current["Context"], current["Type"]], classicalHypotheses[environment, current["Context"]]]
]

$classicalConstants = HoldComplete /@ Unevaluated[{
	True, False, And, Or, Not, "trueIntroduction", "andIntroduction", "andEliminationLeft", "andEliminationRight", "orIntroductionLeft", "orIntroductionRight",
	"falseElimination", "excludedMiddle"
}]

propositionTermQ[environment_, context_, type_] := levelEquivalentQ[sortLevel[environment, context, type], 0]

(* {formula, proof} for each hypothesis that is a proposition *)
classicalHypotheses[environment_, context_] := Cases[
	KeyValueMap[Function[{id, entry}, If[propositionTermQ[environment, context, entry["Type"]], {classicalFormula[environment, context, entry["Type"]], freeVariable[id]}, Nothing]], context],
	{_, _}
]

(* a proposition as a formula: {"Atom", term}, {"True", term}, {"False", term}, or {connective, term, operand, ...} *)
classicalFormula[environment_, context_, term_] := Replace[term, {
	constantReference[HoldComplete[True], {}] :> {"True", term},
	constantReference[HoldComplete[False], {}] :> {"False", term},
	dependentFunctionType[_, domain_, codomain_, _] /; looseBoundRange[codomain] == 0 && propositionTermQ[environment, context, domain] :>
		{"Implies", term, classicalFormula[environment, context, domain], classicalFormula[environment, context, codomain]},
	_application :> spineFormula[environment, context, term, applicationSpine[term]],
	_ :> {"Atom", term}
}]

spineFormula[environment_, context_, term_, {constantReference[HoldComplete[connective : And | Or], {}], {left_, right_}}] :=
	{SymbolName[connective], term, classicalFormula[environment, context, left], classicalFormula[environment, context, right]}
spineFormula[environment_, context_, term_, {constantReference[HoldComplete[Not], {}], {negated_}}] := {"Not", term, classicalFormula[environment, context, negated]}
spineFormula[_, _, term_, _] := {"Atom", term}

(* the truth of a formula under an assignment of {truth, proof} to its atoms *)
classicalTruth[{"Atom", term_}, assignment_] := First[assignment[term]]
classicalTruth[{"True", _}, _] := True
classicalTruth[{"False", _}, _] := False
classicalTruth[{"And", _, left_, right_}, assignment_] := classicalTruth[left, assignment] && classicalTruth[right, assignment]
classicalTruth[{"Or", _, left_, right_}, assignment_] := classicalTruth[left, assignment] || classicalTruth[right, assignment]
classicalTruth[{"Not", _, negated_}, assignment_] := ! classicalTruth[negated, assignment]
classicalTruth[{"Implies", _, domain_, codomain_}, assignment_] := ! classicalTruth[domain, assignment] || classicalTruth[codomain, assignment]

classicalProof[data_, goal_, type_, formula_, hypotheses_List] := Block[
	{classicalAtoms = DeleteDuplicates[Cases[Prepend[First /@ hypotheses, formula], {"Atom", atom_} :> atom, Infinity]]},
	If[ Length[classicalAtoms] > 12,
		tacticFailure["TooManyAtoms", "The goal `1` has `2` atoms, more than the 12 a truth table splits.", data, goal, {Length[classicalAtoms]}]
	];
	If[ AnyTrue[
			Tuples[{True, False}, Length[classicalAtoms]],
			Function[truths, With[{assignment = AssociationThread[classicalAtoms, List /@ truths]},
				AllTrue[hypotheses, Function[hypothesis, classicalTruth[First[hypothesis], assignment]]] && ! classicalTruth[formula, assignment]
			]]
		],
		tacticFailure["NotATautology", "The goal `1` does not follow from its hypotheses in classical propositional logic.", data, goal]
	];
	solveGoal[data, goal, classicalCases[<|"Goal" -> type, "Formula" -> formula, "Hypotheses" -> hypotheses|>, classicalAtoms, <||>], {}]
]

classicalCases[setting_, {}, assignment_] := classicalLeaf[setting, assignment]
classicalCases[setting_, {atom_, rest___}, assignment_] := makeApplication[constantReference[HoldComplete[InductiveRecursor[Or]], {}], {
	atom,
	negationOf[atom],
	classicalLambda[t, makeApplication[preludeConstant[Or], {atom, negationOf[atom]}], Function[ignored, setting["Goal"]]],
	classicalLambda[h, atom, Function[proof, classicalCases[setting, {rest}, Append[assignment, atom -> {True, proof}]]]],
	classicalLambda[h, negationOf[atom], Function[proof, classicalCases[setting, {rest}, Append[assignment, atom -> {False, proof}]]]],
	makeApplication[preludeConstant["excludedMiddle"], {atom}]
}]

negationOf[term_] := makeApplication[preludeConstant[Not], {term}]

(* a function of a fresh variable of type domain, its name name, its body what body gives of the variable *)
SetAttributes[classicalLambda, HoldFirst]
classicalLambda[name_, domain_, body_] := With[{id = freshFreeVariable[]},
	makeLambda[<|id -> <|"Name" -> HoldComplete[name], "Type" -> domain, "Binder" -> "Explicit"|>|>, {id}, body[freeVariable[id]]]
]

classicalLeaf[setting_, assignment_] := Replace[
	SelectFirst[setting["Hypotheses"], Function[hypothesis, ! classicalTruth[First[hypothesis], assignment]], None],
	{
		None :> classicalPositive[setting["Formula"], assignment],
		{formula_, proof_} :> makeApplication[preludeConstant["falseElimination"], {setting["Goal"], makeApplication[classicalNegative[formula, assignment], {proof}]}]
	}
]

(* a proof of a formula true under the assignment *)
classicalPositive[{"Atom", term_}, assignment_] := Last[assignment[term]]
classicalPositive[{"True", _}, _] := preludeConstant["trueIntroduction"]
classicalPositive[{"And", _, left_, right_}, assignment_] :=
	makeApplication[preludeConstant["andIntroduction"], {left[[2]], right[[2]], classicalPositive[left, assignment], classicalPositive[right, assignment]}]
classicalPositive[{"Or", _, left_, right_}, assignment_] := If[ classicalTruth[left, assignment],
	makeApplication[preludeConstant["orIntroductionLeft"], {left[[2]], right[[2]], classicalPositive[left, assignment]}],
	makeApplication[preludeConstant["orIntroductionRight"], {left[[2]], right[[2]], classicalPositive[right, assignment]}]
]
classicalPositive[{"Not", _, negated_}, assignment_] := classicalNegative[negated, assignment]
classicalPositive[{"Implies", _, domain_, codomain_}, assignment_] := classicalLambda[x, domain[[2]], If[ classicalTruth[codomain, assignment],
	Function[ignored, classicalPositive[codomain, assignment]],
	Function[proof, makeApplication[preludeConstant["falseElimination"], {codomain[[2]], makeApplication[classicalNegative[domain, assignment], {proof}]}]]
]]

(* a proof that a formula false under the assignment implies False *)
classicalNegative[{"Atom", term_}, assignment_] := Last[assignment[term]]
classicalNegative[{"False", term_}, _] := classicalLambda[x, term, Function[proof, proof]]
classicalNegative[{"And", term_, left_, right_}, assignment_] := classicalLambda[c, term, If[ ! classicalTruth[left, assignment],
	Function[proof, makeApplication[classicalNegative[left, assignment], {makeApplication[preludeConstant["andEliminationLeft"], {left[[2]], right[[2]], proof}]}]],
	Function[proof, makeApplication[classicalNegative[right, assignment], {makeApplication[preludeConstant["andEliminationRight"], {left[[2]], right[[2]], proof}]}]]
]]
classicalNegative[{"Or", term_, left_, right_}, assignment_] := classicalLambda[d, term, Function[proof, makeApplication[constantReference[HoldComplete[InductiveRecursor[Or]], {}], {
	left[[2]],
	right[[2]],
	classicalLambda[t, term, Function[ignored, preludeConstant[False]]],
	classicalNegative[left, assignment],
	classicalNegative[right, assignment],
	proof
}]]]
classicalNegative[{"Not", term_, negated_}, assignment_] := classicalLambda[n, term, Function[proof, makeApplication[proof, {classicalPositive[negated, assignment]}]]]
classicalNegative[{"Implies", term_, domain_, codomain_}, assignment_] :=
	classicalLambda[g, term, Function[proof, makeApplication[classicalNegative[codomain, assignment], {makeApplication[proof, {classicalPositive[domain, assignment]}]}]]]


(* ::Subsection:: *)
(*Intuitionistic*)


(* A goal of intuitionistic propositional logic, from the hypotheses that are propositions, by a search for a proof in
   Dyckhoff's sequent calculus without contraction, in which every search ends. The rules that lose nothing come first:
   a conjunction among the hypotheses is taken apart, False proves the goal, an implication from an atom that a
   hypothesis proves is applied to it, and an implication from True, a conjunction or a disjunction is applied, curried
   or split. Then the goal is taken apart, a disjunction among the hypotheses is split into cases, and an atom is
   proved by a hypothesis. Last come the rules that choose: a side of a disjunction to prove, or an implication from an
   implication, (c => d) => b, to use: from d => b, c is to give d, and then b is known. Each rule builds its part of
   the proof, so the proof uses the hypotheses and the prelude's rules of the connectives alone, never
   "excludedMiddle". *)
intuitionistic[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$intuitionisticConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["IntuitionisticUnavailable", "The environment of the goal `1` lacks the connectives of the prelude.", data, goal]
	];
	If[ ! propositionTermQ[environment, current["Context"], current["Type"]],
		tacticFailure["NotAProposition", "The goal `1` is not a proposition.", data, goal]
	];
	Replace[
		Catch[
			Block[{$intuitionisticSteps = 0},
				intuitionisticSearch[classicalHypotheses[environment, current["Context"]], classicalFormula[environment, current["Context"], current["Type"]]]
			],
			$intuitionisticTag
		],
		{
			None :> tacticFailure["NotIntuitionistic", "The goal `1` does not follow from its hypotheses in intuitionistic propositional logic.", data, goal],
			"SearchLimit" :> tacticFailure["SearchLimit", "The search for a proof of `1` took more than `2` steps.", data, goal, {$intuitionisticLimit}],
			proof_ :> solveGoal[data, goal, proof, {}]
		}
	]
]

$intuitionisticConstants = HoldComplete /@ Unevaluated[{
	True, False, And, Or, Not, "trueIntroduction", "andIntroduction", "andEliminationLeft", "andEliminationRight", "orIntroductionLeft", "orIntroductionRight",
	"falseElimination"
}]

$intuitionisticLimit = 100000
$intuitionisticTag = "TypeTheoryIntuitionisticSearch"

(* a proof of the goal from the hypotheses, each {formula, proof}, or None *)
intuitionisticSearch[hypotheses_List, goal_] := (
	$intuitionisticSteps++;
	If[$intuitionisticSteps > $intuitionisticLimit, Throw["SearchLimit", $intuitionisticTag]];
	Replace[FixedPoint[intuitionisticLeftStep, hypotheses], {
		{"Absurd", proof_} :> makeApplication[preludeConstant["falseElimination"], {formulaTerm[goal], proof}],
		simple_List :> intuitionisticRight[simple, goal]
	}]
)

formulaTerm[{_, term_, ___}] := term

$falseFormula := {"False", preludeConstant[False]}

(* one rule that loses nothing applied to the hypotheses, or the hypotheses as they are where none applies; False among
   them makes {"Absurd", proof} *)
intuitionisticLeftStep[absurd : {"Absurd", _}] := absurd
intuitionisticLeftStep[hypotheses_List] := Replace[hypotheses, {
	{___, {{"False", _}, proof_}, ___} :> {"Absurd", proof},
	{before___, {{"True", _}, _}, after___} :> {before, after},
	{before___, {{"And", _, left_, right_}, proof_}, after___} :> {
		before,
		{left, makeApplication[preludeConstant["andEliminationLeft"], {formulaTerm[left], formulaTerm[right], proof}]},
		{right, makeApplication[preludeConstant["andEliminationRight"], {formulaTerm[left], formulaTerm[right], proof}]},
		after
	},
	{before___, {{"Not", term_, negated_}, proof_}, after___} :> {before, {{"Implies", term, negated, $falseFormula}, proof}, after},
	{before___, {{"Implies", term_, {"Not", negation_, negated_}, conclusion_}, proof_}, after___} :>
		{before, {{"Implies", term, {"Implies", negation, negated, $falseFormula}, conclusion}, proof}, after},
	{before___, {{"Implies", _, {"True", _}, conclusion_}, proof_}, after___} :>
		{before, {conclusion, makeApplication[proof, {preludeConstant["trueIntroduction"]}]}, after},
	{before___, {{"Implies", _, {"False", _}, _}, _}, after___} :> {before, after},
	{before___, {{"Implies", _, {"Atom", atom_}, conclusion_}, proof_}, after___} /; atomProof[{before, after}, atom] =!= None :>
		{before, {conclusion, makeApplication[proof, {atomProof[{before, after}, atom]}]}, after},
	{before___, {{"Implies", _, {"And", _, left_, right_}, conclusion_}, proof_}, after___} :> {
		before,
		{
			impliesFormula[left, impliesFormula[right, conclusion]],
			intuitionisticFunction[x, formulaTerm[left], Function[first, intuitionisticFunction[y, formulaTerm[right], Function[second,
				makeApplication[proof, {makeApplication[preludeConstant["andIntroduction"], {formulaTerm[left], formulaTerm[right], first, second}]}]
			]]]]
		},
		after
	},
	{before___, {{"Implies", _, {"Or", _, left_, right_}, conclusion_}, proof_}, after___} :> {
		before,
		{
			impliesFormula[left, conclusion],
			intuitionisticFunction[x, formulaTerm[left], Function[side,
				makeApplication[proof, {makeApplication[preludeConstant["orIntroductionLeft"], {formulaTerm[left], formulaTerm[right], side}]}]
			]]
		},
		{
			impliesFormula[right, conclusion],
			intuitionisticFunction[y, formulaTerm[right], Function[side,
				makeApplication[proof, {makeApplication[preludeConstant["orIntroductionRight"], {formulaTerm[left], formulaTerm[right], side}]}]
			]]
		},
		after
	},
	other_ :> other
}]

(* the proof of the atom among the hypotheses, or None *)
atomProof[hypotheses_List, atom_] := FirstCase[hypotheses, {{"Atom", atom}, proof_} :> proof, None]

(* the formula domain => codomain, with its term *)
impliesFormula[domain_, codomain_] := {"Implies", arrowTerm[formulaTerm[domain], formulaTerm[codomain]], domain, codomain}

arrowTerm[domain_, codomain_] := With[{id = freshFreeVariable[]},
	makeDependentFunctionType[<|id -> <|"Name" -> HoldComplete[x], "Type" -> domain, "Binder" -> "Explicit"|>|>, {id}, codomain]
]

(* a function of a fresh variable of type domain, its body what body gives of the variable, or None where body gives
   None *)
SetAttributes[intuitionisticFunction, HoldFirst]
intuitionisticFunction[name_, domain_, body_] := With[{id = freshFreeVariable[]},
	Replace[body[freeVariable[id]], {
		None -> None,
		term_ :> makeLambda[<|id -> <|"Name" -> HoldComplete[name], "Type" -> domain, "Binder" -> "Explicit"|>|>, {id}, term]
	}]
]

(* the goal from hypotheses that no rule losing nothing takes apart: the goal taken apart, a disjunction split, an atom
   assumed, and then the rules that choose *)
intuitionisticRight[hypotheses_, {"True", _}] := preludeConstant["trueIntroduction"]
intuitionisticRight[hypotheses_, {"And", _, left_, right_}] := With[{first = intuitionisticSearch[hypotheses, left]},
	If[ first === None,
		None,
		With[{second = intuitionisticSearch[hypotheses, right]},
			If[second === None, None, makeApplication[preludeConstant["andIntroduction"], {formulaTerm[left], formulaTerm[right], first, second}]]
		]
	]
]
intuitionisticRight[hypotheses_, {"Implies", _, domain_, codomain_}] :=
	intuitionisticFunction[x, formulaTerm[domain], Function[proof, intuitionisticSearch[Append[hypotheses, {domain, proof}], codomain]]]
intuitionisticRight[hypotheses_, {"Not", _, negated_}] :=
	intuitionisticFunction[x, formulaTerm[negated], Function[proof, intuitionisticSearch[Append[hypotheses, {negated, proof}], $falseFormula]]]
intuitionisticRight[hypotheses_, goal_] := Replace[hypotheses, {
	{before___, {{"Or", term_, left_, right_}, proof_}, after___} :> intuitionisticCases[{before, after}, term, left, right, proof, goal],
	_ :> Replace[goal, {
		{"Atom", atom_} /; atomProof[hypotheses, atom] =!= None :> atomProof[hypotheses, atom],
		_ :> intuitionisticChoices[hypotheses, goal]
	}]
}]

(* the goal in each case of a disjunction, by the recursor of Or *)
intuitionisticCases[hypotheses_, term_, left_, right_, proof_, goal_] := With[
	{first = intuitionisticFunction[h, formulaTerm[left], Function[side, intuitionisticSearch[Append[hypotheses, {left, side}], goal]]]},
	If[ first === None,
		None,
		With[{second = intuitionisticFunction[h, formulaTerm[right], Function[side, intuitionisticSearch[Append[hypotheses, {right, side}], goal]]]},
			If[ second === None,
				None,
				makeApplication[constantReference[HoldComplete[InductiveRecursor[Or]], {}], {
					formulaTerm[left],
					formulaTerm[right],
					makeLambda[<|# -> <|"Name" -> HoldComplete[t], "Type" -> term, "Binder" -> "Explicit"|>|>, {#}, formulaTerm[goal]] &[freshFreeVariable[]],
					first,
					second,
					proof
				}]
			]
		]
	]
]

(* the rules that choose, in turn until one gives a proof: a side of a disjunction to prove, and each implication from an
   implication among the hypotheses *)
intuitionisticChoices[hypotheses_, goal_] := Catch[
	If[ MatchQ[goal, {"Or", __}],
		With[{proof = intuitionisticDisjunction[hypotheses, goal]}, If[proof =!= None, Throw[proof, intuitionisticChoices]]]
	];
	Scan[
		Function[position, With[{proof = intuitionisticNested[Delete[hypotheses, position], Extract[hypotheses, position], goal]},
			If[proof =!= None, Throw[proof, intuitionisticChoices]]
		]],
		Position[hypotheses, {{"Implies", _, {"Implies", __}, _}, _}, {1}, Heads -> False]
	];
	None,
	intuitionisticChoices
]

intuitionisticDisjunction[hypotheses_, {"Or", _, left_, right_}] := Replace[intuitionisticSearch[hypotheses, left], {
	None :> Replace[intuitionisticSearch[hypotheses, right], {
		None -> None,
		proof_ :> makeApplication[preludeConstant["orIntroductionRight"], {formulaTerm[left], formulaTerm[right], proof}]
	}],
	proof_ :> makeApplication[preludeConstant["orIntroductionLeft"], {formulaTerm[left], formulaTerm[right], proof}]
}]

(* from (c => d) => b: with d => b, the function fun y => proof[fun z => y], c => d is to prove, and then b is known as
   proof applied to it *)
intuitionisticNested[hypotheses_, {{"Implies", _, inner : {"Implies", _, domain_, codomain_}, conclusion_}, proof_}, goal_] := With[
	{
		weaker = {
			impliesFormula[codomain, conclusion],
			intuitionisticFunction[y, formulaTerm[codomain], Function[value,
				makeApplication[proof, {intuitionisticFunction[z, formulaTerm[domain], Function[ignored, value]]}]
			]]
		}
	},
	Replace[intuitionisticSearch[Append[hypotheses, weaker], inner], {
		None -> None,
		function_ :> intuitionisticSearch[Append[hypotheses, {conclusion, makeApplication[proof, {function}]}], goal]
	}]
]


(* ::Subsection:: *)
(*Ring*)


(* An equation of natural numbers that holds in every commutative semiring: both sides are normalized to
   polynomials in their atoms, with proofs from the prelude's laws (Ring.wl), and the kernel checks the
   proof before it closes the goal. *)
ring[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$ringConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["RingUnavailable", "The environment of the goal `1` lacks the arithmetic of the prelude and its laws.", data, goal]
	];
	Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; naturalNumberTypeQ[environment, current["Context"], type] :>
			Replace[ringEquationProof[arithmeticReduced[environment, current["Context"], left], arithmeticReduced[environment, current["Context"], right]], {
				None :> tacticFailure["NotRingEquation", "The two sides of the goal `1` are not equal in every commutative semiring.", data, goal],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; integerTypeQ[environment, type] && integerRingAvailableQ[environment] :>
			Replace[integerRingEquationProof[integerArithmeticReduced[environment, current["Context"], left], integerArithmeticReduced[environment, current["Context"], right]], {
				None :> tacticFailure["NotRingEquation", "The two sides of the goal `1` are not equal in every commutative ring.", data, goal],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], _], _] /; integerTypeQ[environment, type] :>
			classRing[data, goal, current, integerTypeQ],
		(* an equation of rationals by the rationals' own normal forms, which take any term that is no sum or product for
		   an atom; one that holds only by the arithmetic of fractions, or while the rationals' library is built, is
		   left to the classes of pairs, and one without a fraction that the normal forms do not prove is refused *)
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; rationalTypeQ[environment, type] && rationalRingAvailableQ[environment] :>
			Replace[rationalRingEquationProof[rationalArithmeticReduced[environment, current["Context"], left], rationalArithmeticReduced[environment, current["Context"], right]], {
				None :> If[ polynomialSidesQ[current["Context"], {left, right}],
					tacticFailure["NotRingEquation", "The two sides of the goal `1` are not equal in every commutative ring.", data, goal],
					classRing[data, goal, current, rationalTypeQ]
				],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], _], _] /; rationalTypeQ[environment, type] :>
			classRing[data, goal, current, rationalTypeQ],
		_ :> tacticFailure["EquationExpected", "The goal `1` is not an equation of natural numbers, integers or rationals.", data, goal]
	}]
]

(* The classes of pairs prove an equation of rationals that the normal forms do not where it holds by the arithmetic of
   fractions: an inverse is an atom of a normal form, and computes on a pair. Sides written with the operations of the
   three rings, the casts between them and variables alone are polynomials in variables that nothing relates, equal as
   rationals only where their normal forms are the same, so the classes are not asked: they take four rationals for
   twelve natural numbers, and gigabytes to refuse an equation of them. Any other constant, an inverse or one whose
   definition may unfold to one, and a variable with a value, leave the equation to the classes. *)
$polynomialConstants = HoldComplete /@ {
	"rationalAddition", "rationalMultiplication", "rationalSubtraction", "rationalNegation", "rationalPower", "rationalOfInteger",
	"integerAddition", "integerMultiplication", "integerSubtraction", "integerNegation", "integerPower", "integerOfNatural",
	Plus, Times, Power
}

polynomialSidesQ[context_, terms_] := And[
	SubsetQ[$polynomialConstants, Cases[terms, constantReference[name_, _] :> name, {0, Infinity}, Heads -> True]],
	NoneTrue[mentionedFreeVariables[terms], Function[id, KeyExistsQ[Lookup[context, id, <||>], "Value"]]]
]

(* a term of rationals with its atoms reduced as those of integers are, the integers it casts included *)
rationalArithmeticReduced[environment_, context_, term_] := Replace[term, {
	application[application[head : constantReference[HoldComplete["rationalAddition" | "rationalMultiplication" | "rationalSubtraction"], _], a_], b_] :>
		makeApplication[head, {rationalArithmeticReduced[environment, context, a], rationalArithmeticReduced[environment, context, b]}],
	application[application[head : constantReference[HoldComplete["rationalPower"], _], a_], b_] :>
		makeApplication[head, {rationalArithmeticReduced[environment, context, a], arithmeticReduced[environment, context, b]}],
	application[head : constantReference[HoldComplete["rationalNegation"], _], a_] :> Construct[application, head, rationalArithmeticReduced[environment, context, a]],
	application[head : constantReference[HoldComplete["rationalOfInteger"], _], a_] :> Construct[application, head, integerArithmeticReduced[environment, context, a]],
	_ :> With[{reduced = reducedHeadWithoutUnfolding[environment, context, term]},
		If[reduced === term, term, rationalArithmeticReduced[environment, context, reduced]]
	]
}]

(* A term of integers with its atoms reduced as those of natural numbers are, the natural numbers it casts
   included: a field of a pair written out is the term in it *)
integerArithmeticReduced[environment_, context_, term_] := Replace[term, {
	application[application[head : constantReference[HoldComplete["integerAddition" | "integerMultiplication" | "integerSubtraction"], _], a_], b_] :>
		makeApplication[head, {integerArithmeticReduced[environment, context, a], integerArithmeticReduced[environment, context, b]}],
	application[application[head : constantReference[HoldComplete["integerPower"], _], a_], b_] :>
		makeApplication[head, {integerArithmeticReduced[environment, context, a], arithmeticReduced[environment, context, b]}],
	application[head : constantReference[HoldComplete["integerNegation"], _], a_] :> Construct[application, head, integerArithmeticReduced[environment, context, a]],
	application[head : constantReference[HoldComplete["integerOfNatural"], _], a_] :> Construct[application, head, arithmeticReduced[environment, context, a]],
	_ :> With[{reduced = reducedHeadWithoutUnfolding[environment, context, term]},
		If[reduced === term, term, integerArithmeticReduced[environment, context, reduced]]
	]
}]

(* A term of natural numbers with its atoms, the subterms that are no sum, product, power or successor,
   reduced as far as they reduce without unfolding a definition: a field of a pair written out is the
   term in it, "pair"[a, b][[1]] is a. The term is equal to it by computation, which is all the kernel
   needs of a proof built from the reduced one. *)
arithmeticReduced[environment_, context_, term_] := Replace[term, {
	application[application[head : constantReference[HoldComplete[Plus | Times | Power], _], a_], b_] :>
		makeApplication[head, {arithmeticReduced[environment, context, a], arithmeticReduced[environment, context, b]}],
	application[head : constantReference[HoldComplete["successor"], _], a_] :> Construct[application, head, arithmeticReduced[environment, context, a]],
	_ :> With[{reduced = reducedHeadWithoutUnfolding[environment, context, term]},
		If[reduced === term, term, arithmeticReduced[environment, context, reduced]]
	]
}]

(* the goal solved by a proof that the kernel checks first; the proof shares its subterms many times
   over, which the kernel's caches check once *)
(* a check that goes deeper than the kernel can recurse leaves the proof undecided, which a rejection would misstate *)
solvedByCheckedProof[data_, goal_, current_, proof_] := (
	Replace[catchKernelFailure[withKernelCaches[checkHasType[data["Environment"], current["Context"], proof, current["Type"]]]], {
		exhausted : Failure["RecursionLimit", _] :> tacticFailure[
			"RecursionLimit",
			"The kernel cannot finish checking the proof built for the goal `1`: it goes deeper than `2` calls, so the proof is not known to be wrong.",
			data,
			goal,
			{First[exhausted["MessageParameters"]]}
		],
		failure_Failure :> tacticFailure["ProofRejected", "The kernel rejects the proof built for the goal `1`: `2`", data, goal, {failureText[failure]}]
	}];
	solveGoal[data, goal, proof, {}]
)

(* a Failure's message as plain text, its parameters as text too, for a message that quotes it: a TypeTheory failure's
   message is text already (messageTemplate), and another's template is applied to the text of its parameters *)
failureText[failure_Failure] := Replace[failure["MessageTemplate"], {
	_TemplateObject :> failure["Message"],
	template_String :> TemplateApply[StringTemplate[template], messageText /@ Replace[failure["MessageParameters"], Except[_List] -> {}]],
	_ :> ToString[failure["Tag"]]
}]

$ringConstants = HoldComplete /@ Unevaluated[{
	NonNegativeIntegers, Plus, Times, Power, Equal, "equalityReflexivity", "equalitySymmetry", "equalityTransitivity", "equalityCongruence",
	"additionAssociativity", "additionCommutativity", "additionZeroLeft", "additionZeroRight", "multiplicationAssociativity", "multiplicationCommutativity",
	"multiplicationZeroLeft", "multiplicationZeroRight", "multiplicationOneLeft", "multiplicationDistributivityLeft", "multiplicationDistributivityRight",
	"powerZero", "powerOne", "powerSuccessor", "powerAddition"
}]

(* ::Subsection:: *)
(*Wolfram oracles*)


(* These tactics ask Wolfram for what a proof needs, and the kernel checks the proof built from the
   answer: a wrong answer makes the tactic fail, and can never make a false statement a theorem.

   "FindInstance": for a goal Exists[{Typed[x1, Naturals], ...}, p], with p built from == and <= of
   arithmetic on the variables and literals, and the connectives, Wolfram's FindInstance finds the
   witnesses over the natural numbers. "existsIntroduction" takes them, and "Decide" proves p of them by
   computing; an instance it cannot decide is left as the new goal. *)
findInstance[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$oracleConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["OracleUnavailable", "The environment of the goal `1` lacks the natural numbers and existential statements of the prelude.", data, goal]
	];
	With[{existentials = existentialPrefix[environment, current["Context"], current["Type"], <||>]},
		If[ First[existentials] === <||>,
			tacticFailure["ExistentialExpected", "The goal `1` is not an existential statement over the natural numbers.", data, goal]
		];
		With[{witnesses = foundWitnesses[data, goal, existentials]},
			{newGoal = freshMetavariableId[]},
			{witnessed = witnessedProof[environment, current["Context"], current["Type"], naturalLiteral /@ witnesses, newGoal]},
			decidedInstance[
				solveGoal[data, goal, First[witnessed], {newGoal -> <|"Context" -> current["Context"], "Type" -> Last[witnessed], "Case" -> None|>}],
				newGoal
			]
		]
	]
]

$oracleConstants = HoldComplete /@ Unevaluated[{Exists, "existsIntroduction", NonNegativeIntegers, Equal, LessEqual}]

(* {<|id -> variable, ...|>, body}: the variables of the existential statements over the natural numbers
   at the head of statement, outermost first, each a fresh free variable of the body standing for the
   Wolfram variable given *)
existentialPrefix[environment_, context_, statement_, variables_Association] := Replace[weakHeadNormalForm[environment, context, statement], {
	application[application[constantReference[HoldComplete[Exists], _], type_], predicate_] /; naturalNumberTypeQ[environment, context, type] :>
		With[{id = freshFreeVariable[]},
			existentialPrefix[
				environment,
				extendContext[context, id, HoldComplete[x], type, "Explicit"],
				betaNormalize[application[predicate, freeVariable[id]]],
				Append[variables, id -> Subscript[\[FormalX], Length[variables] + 1]]
			]
		],
	_ :> {variables, statement, context}
}]

naturalNumberTypeQ[environment_, context_, type_] := MatchQ[weakHeadNormalForm[environment, context, type], constantReference[HoldComplete[NonNegativeIntegers], _]]

(* the integers of TypeTheoryEnvironment["Integers"], a quotient of pairs of natural numbers *)
integerTypeQ[environment_, type_] := type === constantReference[HoldComplete[Integers], {}] && constantDeclaredQ[environment, HoldComplete["integerRelation"]]

rationalTypeQ[environment_, type_] := type === constantReference[HoldComplete[Rationals], {}] && constantDeclaredQ[environment, HoldComplete["rationalRelation"]]

(* Where the environment lacks the laws the integers' normal forms are built from, as while the integers'
   library is built, and for the rationals: an equation of integers is one of classes once each integer
   variable it mentions is the class of a pair, and the soundness of quotients makes it the relation of the
   two pairs, an equation of natural numbers that holds in every commutative semiring where the integers'
   holds in every commutative ring; an equation of rationals likewise gives an equation of integers. The
   equation is first a goal with only the hypotheses it mentions, so that no other hypothesis is
   generalized with a variable into the goal of its classes. *)
classRing[data_, goal_, current_, typeQ_] := With[{narrowedGoal = freshMetavariableId[], context = neededContext[current["Context"], current["Type"]]},
	{
		narrowed = solveGoal[data, goal, metavariable[narrowedGoal], {narrowedGoal -> <|"Context" -> context, "Type" -> current["Type"], "Case" -> None|>}],
		variables = Select[Keys[context], Function[id, And[
			typeQ[data["Environment"], context[id]["Type"]],
			! FreeQ[current["Type"], freeVariable[id]]
		]]]
	},
	Replace[
		catchKernelFailure @ With[
			{
				classes = Fold[
					Function[{state, id}, With[{eliminated = eliminate[state, First[state["Goals"]], context[id]["Name"], "Induction"]},
						introduceVariable[eliminated, First[eliminated["Goals"]], Automatic]
					]],
					narrowed,
					variables
				]
			},
			With[{related = applyTerm[classes, First[classes["Goals"]], HoldComplete["quotientSoundness"]]},
				ring[related, First[related["Goals"]]]
			]
		],
		_Failure :> tacticFailure["NotRingEquation", "The two sides of the goal `1` are not equal in every commutative ring.", data, goal]
	]
]

(* the hypotheses that term mentions, with those that their types and values mention, in order *)
neededContext[context_Association, term_] := With[
	{
		needed = FixedPoint[
			Function[ids, Union[ids, mentionedFreeVariables[Function[id, {context[id]["Type"], Lookup[context[id], "Value", {}]}] /@ ids]]],
			Intersection[mentionedFreeVariables[term], Keys[context]]
		]
	},
	KeySelect[context, Function[id, MemberQ[needed, id]]]
]

mentionedFreeVariables[term_] := Union[Cases[term, freeVariable[id_] :> id, {0, Infinity}]]

(* the witnesses FindInstance finds for the variables, in order, or a Failure *)
foundWitnesses[data_, goal_, {variables_Association, body_, context_}] := With[
	{condition = wolframCondition[data, goal, context, variables, body]},
	Replace[
		TimeConstrained[Quiet @ FindInstance[condition && And @@ Thread[Values[variables] >= 0], Values[variables], Integers], 10, $Aborted],
		{
			{solution_List, ___} /; AllTrue[ReplaceAll[Values[variables], solution], Function[value, IntegerQ[value] && value >= 0]] :> ReplaceAll[Values[variables], solution],
			{} :> tacticFailure["NoInstance", "Wolfram's FindInstance finds no natural numbers that make the goal `1` true.", data, goal],
			_ :> tacticFailure["NoInstance", "Wolfram's FindInstance finds no instance of the goal `1` in ten seconds.", data, goal]
		}
	]
]

(* the proposition as a condition on the Wolfram variables; a definition such as Less or Unequal is
   unfolded to find its form, but the order of the integers is read by its names, since each of its
   relations unfolds to an existential statement *)
wolframCondition[data_, goal_, context_, variables_, proposition_] := Replace[proposition, {
	application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; numberDomain[data["Environment"], context, type] =!= None :>
		wolframExpression[data, goal, variables, left] == wolframExpression[data, goal, variables, right],
	application[application[constantReference[HoldComplete[LessEqual], _], left_], right_] :>
		wolframExpression[data, goal, variables, left] <= wolframExpression[data, goal, variables, right],
	application[application[constantReference[HoldComplete[relation :"integerLessEqual" | "integerLess" | "integerGreaterEqual" | "integerGreater"], _], left_], right_] :> With[
		{first = wolframExpression[data, goal, variables, left], second = wolframExpression[data, goal, variables, right]},
		Replace[relation, {"integerLessEqual" :> first <= second, "integerLess" :> first < second, "integerGreaterEqual" :> first >= second, "integerGreater" :> first > second}]
	],
	application[application[constantReference[HoldComplete[And], _], left_], right_] :>
		wolframCondition[data, goal, context, variables, left] && wolframCondition[data, goal, context, variables, right],
	application[application[constantReference[HoldComplete[Or], _], left_], right_] :>
		wolframCondition[data, goal, context, variables, left] || wolframCondition[data, goal, context, variables, right],
	constantReference[HoldComplete[True], _] :> True,
	constantReference[HoldComplete[False], _] :> False,
	dependentFunctionType[_, premise_, constantReference[HoldComplete[False], _], _] :> ! wolframCondition[data, goal, context, variables, premise],
	other_ :> With[{reduced = weakHeadNormalForm[data["Environment"], context, other]},
		If[ reduced =!= other,
			wolframCondition[data, goal, context, variables, reduced],
			tacticFailure["NotTranslatable", "The goal `1` is not built from == and <= of arithmetic on natural numbers and the connectives.", data, goal]
		]
	]
}]

(* subtraction of natural numbers stops at 0, and that of integers does not; the integer of a natural number is
   the number *)
wolframExpression[data_, goal_, variables_, term_] := Replace[term, {
	freeVariable[id_] /; KeyExistsQ[variables, id] :> variables[id],
	naturalLiteral[n_Integer] :> n,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], argument_] :> wolframExpression[data, goal, variables, argument] + 1,
	application[application[constantReference[HoldComplete[operation : Plus | Times | Power | Subtract], _], left_], right_] :> With[
		{first = wolframExpression[data, goal, variables, left], second = wolframExpression[data, goal, variables, right]},
		Replace[operation, {Plus :> first + second, Times :> first * second, Power :> first ^ second, Subtract :> Max[first - second, 0]}]
	],
	application[application[constantReference[HoldComplete[operation : "integerAddition" | "integerMultiplication" | "integerSubtraction" | "integerPower"], _], left_], right_] :> With[
		{first = wolframExpression[data, goal, variables, left], second = wolframExpression[data, goal, variables, right]},
		Replace[operation, {"integerAddition" :> first + second, "integerMultiplication" :> first * second, "integerSubtraction" :> first - second, "integerPower" :> first ^ second}]
	],
	application[constantReference[HoldComplete["integerNegation"], _], argument_] :> -wolframExpression[data, goal, variables, argument],
	application[constantReference[HoldComplete["integerOfNatural"], _], argument_] :> wolframExpression[data, goal, variables, argument],
	_ :> tacticFailure["NotTranslatable", "In the goal `1`, the term `2` is not arithmetic on the variables and natural number literals.", data, goal, {displayCoreTerm[data["Environment"], <||>, term]}]
}]

(* {proof, instance}: "existsIntroduction" applied to each witness, a term, in turn, the statement left for
   the last being instance, whose proof is the metavariable newGoal *)
witnessedProof[environment_, context_, statement_, {}, newGoal_] := {metavariable[newGoal], statement}
witnessedProof[environment_, context_, statement_, {witness_, rest___}, newGoal_] := Replace[weakHeadNormalForm[environment, context, statement], {
	application[application[constantReference[HoldComplete[Exists], levels_], type_], predicate_] :> With[
		{inner = witnessedProof[environment, context, betaNormalize[application[predicate, witness]], {rest}, newGoal]},
		{makeApplication[constantReference[HoldComplete["existsIntroduction"], levels], {type, predicate, witness, First[inner]}], Last[inner]}
	]
}]

(* "PolynomialReduce": an equation of natural numbers that follows from the equations among the
   hypotheses by a polynomial combination, whose cofactors Wolfram's PolynomialReduce, or else linear
   algebra, finds (Ring.wl); or an equation of integers from the equations of integers among them, or of rationals from
   theirs, each by a combination with integer cofactors *)
polynomialReduce[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[Join[$ringConstants, HoldComplete /@ Unevaluated[{Subtract, "additionSubtractionCancellation"}]], Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["RingUnavailable", "The environment of the goal `1` lacks the arithmetic of the prelude and its laws.", data, goal]
	];
	Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; naturalNumberTypeQ[environment, current["Context"], type] :>
			Replace[ringCombinationProof[arithmeticReduced[environment, current["Context"], left], arithmeticReduced[environment, current["Context"], right], equationHypotheses[environment, current["Context"]]], {
				None :> tacticFailure[
					"NoCombination",
					"Wolfram finds no polynomial combination of the equations among the hypotheses that gives the goal `1`.",
					data,
					goal
				],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; integerTypeQ[environment, type] && integerRingAvailableQ[environment] :>
			Replace[integerCombinationProof[
				integerArithmeticReduced[environment, current["Context"], left],
				integerArithmeticReduced[environment, current["Context"], right],
				integerEquationHypotheses[environment, current["Context"]]
			], {
				None :> tacticFailure[
					"NoCombination",
					"Wolfram finds no polynomial combination with integer cofactors of the equations among the hypotheses that gives the goal `1`.",
					data,
					goal
				],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; rationalTypeQ[environment, type] && rationalRingAvailableQ[environment] :>
			Replace[rationalCombinationProof[
				rationalArithmeticReduced[environment, current["Context"], left],
				rationalArithmeticReduced[environment, current["Context"], right],
				rationalEquationHypotheses[environment, current["Context"]]
			], {
				None :> tacticFailure[
					"NoCombination",
					"Wolfram finds no polynomial combination with integer cofactors of the equations among the hypotheses that gives the goal `1`.",
					data,
					goal
				],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}],
		_ :> tacticFailure["EquationExpected", "The goal `1` is not an equation of natural numbers, of integers or of rationals.", data, goal]
	}]
]

(* "LinearArithmetic" of rationals: a goal l <= r, l < r, l == r or False of Rationals, from the hypotheses that are
   inequalities and equations of Rationals as written, since the order of the rationals is a definition that a weak
   head normal form unfolds (Ring.wl, rationalLinearBoundProof); any other goal is the natural numbers' *)
linearArithmetic[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[rationalLinearGoal[environment, current], {
		"NotRational" :> naturalLinearArithmetic[data, goal],
		"Unavailable" :> tacticFailure["RingUnavailable", "The environment of the goal `1` lacks the rationals' arithmetic and the lemmas of their order.", data, goal],
		None :> tacticFailure["NoLinearCombination", "Wolfram finds no linear combination of the inequalities among the hypotheses that gives the goal `1`.", data, goal],
		proof_ :> solvedByCheckedProof[data, goal, current, proof]
	}]
]

rationalLinearGoal[environment_, current_] := With[{context = current["Context"]},
	Replace[current["Type"], {
		application[application[constantReference[HoldComplete["rationalLessEqual"], _], left_], right_] :> If[ ! rationalLinearAvailableQ[environment], "Unavailable",
			rationalLinearBoundProof[environment, context, left, right, rationalInequalityHypotheses[environment, context]]
		],
		application[application[constantReference[HoldComplete["rationalLess"], _], left_], right_] :> If[ ! rationalLinearAvailableQ[environment], "Unavailable",
			rationalStrictProof[environment, context, left, right, rationalInequalityHypotheses[environment, context]]
		],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; rationalTypeQ[environment, context, type] :>
			If[ ! rationalLinearAvailableQ[environment], "Unavailable",
				With[
					{
						hypotheses = rationalInequalityHypotheses[environment, context]
					},
					Replace[
						{rationalLinearBoundProof[environment, context, left, right, hypotheses], rationalLinearBoundProof[environment, context, right, left, hypotheses]},
						{
							{one_, other_} /; one =!= None && other =!= None :>
								makeApplication[constantReference[HoldComplete["rationalLessEqualAntisymmetry"], {}], {left, right, one, other}],
							_ -> None
						}
					]
				]
			],
		constantReference[HoldComplete[False], _] /; rationalLinearAvailableQ[environment] && rationalInequalityHypotheses[environment, context] =!= {} :>
			Replace[rationalLinearContradictionProof[environment, context, rationalInequalityHypotheses[environment, context]], None -> "NotRational"],
		_ -> "NotRational"
	}]
]

(* l < r: r <= l with the hypotheses is contradictory *)
rationalStrictProof[environment_, context_, left_, right_, hypotheses_List] := With[{id = freshFreeVariable[]},
	Replace[
		rationalLinearContradictionProof[
			environment,
			Append[context, id -> <|"Name" -> HoldComplete["k"], "Type" -> rationalLessEqualTerm[right, left], "Binder" -> "Explicit"|>],
			Append[hypotheses, {right, left, freeVariable[id], False}]
		],
		{
			None -> None,
			contradiction_ :> makeApplication[constantReference[HoldComplete["rationalLessOfNotLessEqual"], {}], {
				left,
				right,
				Construct[lambdaAbstraction, HoldComplete["k"], rationalLessEqualTerm[right, left], abstractFreeVariable[contradiction, id], "Explicit"]
			}]
		}
	]
]

(* the type as written, since Rationals is a definition, a quotient type, that a weak head normal form unfolds *)
rationalTypeQ[environment_, context_, type_] := MatchQ[type, constantReference[HoldComplete[Rationals], _]]

(* {{a, b, proof, strict}, ...}: the hypotheses that are a <= b or a < b of rationals as written, an equation of
   rationals giving two *)
rationalInequalityHypotheses[environment_, context_] := Catenate @ KeyValueMap[
	Function[{id, entry}, Replace[entry["Type"], {
		application[application[constantReference[HoldComplete["rationalLessEqual"], _], a_], b_] :> {{a, b, freeVariable[id], False}},
		application[application[constantReference[HoldComplete["rationalLess"], _], a_], b_] :> {{a, b, freeVariable[id], True}},
		application[application[application[constantReference[HoldComplete[Equal], _], type_], a_], b_] /; rationalTypeQ[environment, context, type] :> {
			{a, b, typedTransported[type, a, b, freeVariable[id], Function[side, rationalLessEqualTerm[a, side]], makeApplication[constantReference[HoldComplete["rationalLessEqualReflexivity"], {}], {a}]], False},
			{b, a, typedTransported[type, a, b, freeVariable[id], Function[side, rationalLessEqualTerm[side, a]], makeApplication[constantReference[HoldComplete["rationalLessEqualReflexivity"], {}], {a}]], False}
		},
		_ :> {}
	}]],
	context
]

(* "LinearArithmetic": an inequality, an equation or False, of natural numbers, that follows linearly
   from the inequalities and equations among the hypotheses, each monomial counted as a variable;
   Wolfram's FindInstance finds the multipliers, and "Ring" checks the sum (Ring.wl) *)
naturalLinearArithmetic[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[Join[$ringConstants, $linearConstants, recursorName /@ $linearEliminated], Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["RingUnavailable", "The environment of the goal `1` lacks the arithmetic of the prelude and its laws.", data, goal]
	];
	With[{inequalities = withProducts[inequalityHypotheses[environment, current["Context"]]]},
		Replace[
			Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
				application[application[constantReference[HoldComplete[LessEqual], _], left_], right_] :>
					ringLinearProof[arithmeticReduced[environment, current["Context"], left], arithmeticReduced[environment, current["Context"], right], inequalities],
				application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] /; naturalNumberTypeQ[environment, current["Context"], type] :>
					With[
						{
							one = ringLinearProof[arithmeticReduced[environment, current["Context"], left], arithmeticReduced[environment, current["Context"], right], inequalities],
							other = ringLinearProof[arithmeticReduced[environment, current["Context"], right], arithmeticReduced[environment, current["Context"], left], inequalities]
						},
						If[one === None || other === None, None, makeApplication[constantReference[HoldComplete["lessEqualAntisymmetry"], {}], {left, right, one, other}]]
					],
				constantReference[HoldComplete[False], _] :> ringContradictionProof[inequalities],
				_ :> tacticFailure["InequalityExpected", "The goal `1` is not an inequality or an equation of natural numbers, or False.", data, goal]
			}],
			{
				None :> tacticFailure["NoLinearCombination", "Wolfram finds no linear combination of the inequalities among the hypotheses that gives the goal `1`.", data, goal],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}
		]
	]
]

(* with "NonlinearArithmetic", each inequality a <= b also times each side k of each inequality, a k <= b k by
   "multiplicationMonotonicity", so that a product of inequalities follows linearly: n <= m gives n n <= m n <= m m; a
   literal side multiplies nothing, as a literal multiple is linear already *)
$productInequalities = False

withProducts[inequalities_List] := If[ TrueQ[$productInequalities],
	Join[inequalities, Catenate[Outer[productInequality, inequalities, multipliers[inequalities], 1]]],
	inequalities
]

multipliers[inequalities_List] := DeleteDuplicates[Select[Catenate[Most /@ inequalities], Function[side, ! MatchQ[side, naturalLiteral[_]]]]]

productInequality[{a_, b_, proof_}, k_] := {
	makeApplication[constantReference[HoldComplete[Times], {}], {a, k}],
	makeApplication[constantReference[HoldComplete[Times], {}], {b, k}],
	makeApplication[constantReference[HoldComplete["multiplicationMonotonicity"], {}], {a, b, k, proof}]
}

$linearConstants = HoldComplete /@ Unevaluated[{
	LessEqual, Less, Or, "falseElimination", "lessEqualReflexivity", "lessEqualZero", "lessEqualTotality", "additionMonotonicity", "multiplicationMonotonicity",
	"lessEqualTransitivity", "lessEqualAddition", "lessIrreflexivity", "lessEqualAntisymmetry"
}]

(* the types whose recursors the certificate applies: a case analysis of a <= b or b < a, and a proof carried along an
   equation (Ring.wl) *)
$linearEliminated = HoldComplete /@ Unevaluated[{Or, Equal}]

(* {{a, b, proof}, ...} for the hypotheses that are inequalities a <= b of natural numbers, an equation
   giving two *)
inequalityHypotheses[environment_, context_] := Catenate @ KeyValueMap[
	Function[{id, entry}, Replace[weakHeadNormalForm[environment, context, entry["Type"]], {
		application[application[constantReference[HoldComplete[LessEqual], _], a_], b_] :>
			{{arithmeticReduced[environment, context, a], arithmeticReduced[environment, context, b], freeVariable[id]}},
		application[application[application[constantReference[HoldComplete[Equal], _], type_], a_], b_] /; naturalNumberTypeQ[environment, context, type] :>
			ringEquationInequalities[arithmeticReduced[environment, context, a], arithmeticReduced[environment, context, b], freeVariable[id]],
		_ :> {}
	}]],
	context
]

(* "FindEquationalProof": an equation from the hypotheses that are equations of its type for all values
   of their variables, by replaying a proof that Wolfram's FindEquationalProof finds (Equational.wl) *)
findEquationalProof[data_, goal_] := equationalGoalProof[data, goal, {}, $wolframEquationalProver, 0]

(* "FindProof": the same once the goal's variables and hypotheses are introduced, from the premises too, theorems and
   axioms of the environment that are equations of its type for all values of their variables: those that SInE selects
   for the goal (FindProof.wl), at most "MaxPremises" of them, all of them, or those named. The prover is THVMLink's
   TFindProof where it loads, in the kernel's process, else Wolfram's FindEquationalProof. Where a prover of TPTP
   problems runs in the kernel's process (clausalProver), a goal that is no equation takes the first-order route; an
   equation whose head is not Equal (as Divisible, whose unfolding loses its predicate), whose context holds a
   non-equational hypothesis, or whose sides hold a natural numeral at least 2 goes to the first-order route first,
   falling back to the equational route only if the goal is not first-order; and any other equation tries the
   equational route first and then the first-order route, each route's prover given the TimeConstraint *)
findProof[data_, goal_, premises_, options_List] := With[{settings = findProofSettings[options]},
	If[settings[Method] === Automatic && ListQ[premises] && 0 < Length[premises] <= 8 && data["UniverseParameters"] === {},
		Replace[catchKernelFailure[findProofAfterIntroduction[data, goal, premises, settings]], {
			failure : Failure["NotFirstOrder" | "EquationExpected", _] :>
				Replace[catchKernelFailure[specializedGoalProof[data, goal, premises, settings[TimeConstraint]]], {
					solved_Association :> solved,
					_ :> throwFailure[failure]
				}],
			failure_Failure :> throwFailure[failure]
		}],
		findProofAfterIntroduction[data, goal, premises, settings]
	]
]

(* The goal can fall outside both external languages even though it is
   an instance of a theorem the caller supplied. Restore its original
   binders before applying that theorem, including any local variables. *)
specializedGoalProof::usage = "specializedGoalProof[data, goal, premises, seconds] tries a direct application of a named theorem at the original goal."

specializedGoalProof[data_, goal_, premises_List, seconds_] := With[
	{current = currentGoal[data, goal]}, {ids = Keys[current["Context"]]},
	{statement = makeDependentFunctionType[current["Context"], ids, current["Type"]]},
	Replace[theoremSpecialization[data["Environment"], statement, premises, seconds], {
		result_Association :> With[
			{term = makeApplication[completedProofTerm[result["Proof"]], Map[freeVariable, ids]]},
			{solved = solvedByCheckedProof[data, goal, current, term]},
			recordEquationalReport["Premises" -> premises, "Prover" -> None, "ProofObject" -> None];
			solved
		],
		_ -> None
	}]
]

findProofAfterIntroduction::usage = "findProofAfterIntroduction[data, goal, premises, settings] tries the equational and first-order provers on the introduced goal."

findProofAfterIntroduction[data_, goal_, premises_, settings_Association] := With[
	{introduced = introducedHypotheses[data, goal, 0]},
	With[{target = If[introduced === data, goal, First[introduced["Goals"]]], prover = equationalProver[settings[Method], settings[TimeConstraint]]},
		Which[
			settings[Method] === "FindEquationalProof" || clausalProver[] === None,
				equationalGoalProof[introduced, target, premises, prover, settings["MaxPremises"]],
			! equationGoalQ[introduced, target],
				firstOrderGoalProof[introduced, target, premises, settings],
			firstOrderPreferredQ[introduced, target],
				Replace[catchKernelFailure[firstOrderGoalProof[introduced, target, premises, settings]], {
					Failure["NotFirstOrder", _] :>
						equationalGoalProof[introduced, target, premises, prover, settings["MaxPremises"]],
					failure_Failure :> throwFailure[failure]
				}],
			True,
				Replace[catchKernelFailure[equationalGoalProof[introduced, target, premises, prover, settings["MaxPremises"]]], {
					failure : Failure["NoEquationalProof" | "NoEquationalHypotheses" | "PremiseExpected", _] :>
						firstOrderAfterEquational[introduced, target, premises, settings, failure],
					failure_Failure :> throwFailure[failure]
				}]
		]
	]
]

(* An equation the equational route does not prove goes to the first-order route, which also reads the hypotheses and
   premises that are no equations, as h : PrimeQ[p] or (x : A) -> P[x] -> f[x] == c: the equational route cannot use
   them. Where its goal is no first-order formula, the equational route's failure stands; otherwise the first-order
   route's, which says what the prover answered *)
firstOrderAfterEquational[data_, goal_, premises_, settings_Association, equationalFailure_Failure] := Replace[
	catchKernelFailure[firstOrderGoalProof[data, goal, premises, settings]],
	{
		Failure["NotFirstOrder", _] :> throwFailure[equationalFailure],
		failure_Failure :> throwFailure[failure]
	}
]

equationGoalQ[data_, goal_] := With[{current = currentGoal[data, goal]},
	MatchQ[
		weakHeadNormalForm[data["Environment"], current["Context"], current["Type"]],
		application[application[application[constantReference[HoldComplete[Equal], _], _], _], _]
	]
]

firstOrderPreferredQ[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[current["Type"], {
		application[application[application[constantReference[HoldComplete[Equal], _], _], side_], side_] :> False,
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] :>
			hasNonEquationalHypothesisQ[environment, current["Context"], type] ||
			! FreeQ[{left, right}, naturalLiteral[n_Integer /; n >= 2]],
		_ :> True
	}]
]

hasNonEquationalHypothesisQ[environment_, context_, type_] := AnyTrue[
	Values[context],
	Function[entry,
		TrueQ[catchKernelFailure[propositionTermQ[environment, context, entry["Type"]]]] &&
		universalEquationBinders[environment, context, entry["Type"], type, 0] === None
	]
]

(* The first-order route, for a goal that is no equation where the clausal prover runs: the goal closed over its
   context is a first-order formula, which goes to the prover with the premises selected among the environment's
   theorems, axioms and definitions that state first-order formulas (FindProof.wl). Where the prover gives the TSTP
   text of its proof and every step of it is proved again (derivationProof), that proof of the closed goal is applied
   to the goal's variables and hypotheses; otherwise the premises its proof cites are the only theorems the saturation
   proves the goal from again, lemmaSaturationProof. The kernel checks the proof either way *)
firstOrderGoalProof[data_, goal_, premises_, settings_Association] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	With[{ids = Keys[current["Context"]]},
		With[{statement = makeDependentFunctionType[current["Context"], ids, current["Type"]]},
			With[{formula = catchKernelFailure[firstOrderFormula[environment, statement]]},
				If[ FailureQ[formula],
					tacticFailure["NotFirstOrder", "The goal `1` is neither an equation nor a first-order statement: `2`", data, goal, {failureText[formula]}]
				];
				With[{selected = firstOrderPremises[data, goal, formula, premises, settings["MaxPremises"]]},
					recordEquationalReport["Premises" -> Keys[selected], "Prover" -> "TFindProof", "ProofObject" -> None];
					Replace[firstOrderProverAnswer[environment, statement, formula, selected, clausalProver[], settings[TimeConstraint]], {
						reason_String :> tacticFailure["NoFirstOrderProof", "No proof of the goal `1` is found: `2`.", data, goal, {reason}],
						answer_Association /; ! FailureQ[answer["Proof"]] :>
							solvedByCheckedProof[data, goal, current, makeApplication[answer["Proof"], Map[freeVariable, ids]]],
						answer : KeyValuePattern["UsedPremises" -> used_List] :> Replace[lemmaSaturationProof[environment, statement, data["UniverseParameters"], used], {
							_Failure :> tacticFailure[
								"NoReproof",
								"The prover proves the goal `1` from `2`; its steps do not prove it again (`3`), nor does the saturation from those premises.",
								data,
								goal,
								{premiseName /@ used, failureText[answer["Proof"]]}
							],
							proof_ :> solvedByCheckedProof[data, goal, current, makeApplication[completedProofTerm[proof], Map[freeVariable, ids]]]
						}]
					}]
				]
			]
		]
	]
]

(* <|name -> formula, ...|>: the premises of the first-order route, those SInE selects among the candidates by the
   constants their formulas apply, from those of the goal's formula, at most count of them; all of them; or those named *)
firstOrderPremises[data_, goal_, formula_, Automatic, count_Integer] := With[{candidates = firstOrderCandidatesOf[data, goal]},
	KeyTake[candidates, selectedPremises[formulaConstants /@ candidates, formulaConstants[formula], count]]
]
firstOrderPremises[data_, goal_, _, All, _] := firstOrderCandidatesOf[data, goal]
firstOrderPremises[data_, goal_, _, names_List, _] := AssociationMap[
	Function[name, Replace[firstOrderPremise[data["Environment"], name], None :> tacticFailure["PremiseExpected",
		"`2` is no theorem, axiom or definition of the environment that states a first-order formula, which the goal `1` needs.", data, goal, {premiseName[name]}]]],
	names
]

firstOrderCandidatesOf[data_, goal_] := With[{environment = data["Environment"]},
	If[ environmentCount[environment] > $premiseScanLimit,
		tacticFailure["TooManyConstants", "The environment has `2` constants, more than the `3` whose statements premise selection reads, so it does not select \
premises for the goal `1`: name them, as \"Premises\" -> {name, ...}.", data, goal, {environmentCount[environment], $premiseScanLimit}],
		firstOrderCandidates[environment]
	]
]

$findProofOptions = <|Method -> Automatic, TimeConstraint -> 30, "MaxPremises" -> 16|>

findProofSettings[options_List] := With[{unknown = Complement[Keys[options], Keys[$findProofOptions]]},
	If[ unknown =!= {},
		kernelFailure["UnknownOption", "`1` is not an option of the tactic \"FindProof\", whose options are `2`.", {First[unknown], Keys[$findProofOptions]}]
	];
	Join[$findProofOptions, Association[options]]
]

equationalGoalProof[data_, goal_, premises_, prover_Association, premiseCount_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
		application[application[application[constantReference[HoldComplete[Equal], _], _], side_], side_] :> reflexivity[data, goal],
		application[application[application[constantReference[HoldComplete[Equal], _], type_], left_], right_] :> With[
			{
				hypotheses = Join[
					equationalHypotheses[environment, current["Context"], type],
					equationalPremises[data, goal, type, {left, right}, premises, premiseCount]
				]
			},
			If[ hypotheses === {},
				tacticFailure["NoEquationalHypotheses", "No hypothesis of the goal `1`, and no premise, is an equation of its type for all values of its variables.", data, goal]
			];
			Replace[equationalProof[environment, current["Context"], {type, left, right}, hypotheses, prover], {
				reason_String :> tacticFailure["NoEquationalProof", "No proof of the goal `1` is found to replay: `2`.", data, goal, {reason}],
				proof_ :> solvedByCheckedProof[data, goal, current, proof]
			}]
		],
		_ :> tacticFailure["EquationExpected", "The goal `1` is not an equation.", data, goal]
	}]
]

(* {{HoldComplete[name], binderCount}, ...}: the premises, theorems and axioms of the environment at no universe levels,
   each an equation of the type for all values of its binderCount variables; the standard axioms are no premises *)
equationalPremises[data_, goal_, type_, sides_List, Automatic, count_Integer] := Module[
	{candidates = equationalCandidates[data, goal, type], selected},
	selected = selectedPremises[
		Association[KeyValueMap[Function[{name, binders}, name -> termConstants[constantStatementRecord[data["Environment"], name]["Type"]]], candidates]],
		termConstants[sides],
		count
	];
	recordEquationalReport["Premises" -> selected];
	Function[name, {name, candidates[name]}] /@ selected
]
equationalPremises[data_, goal_, type_, _, All, _] := With[{candidates = equationalCandidates[data, goal, type]},
	recordEquationalReport["Premises" -> Keys[candidates]];
	KeyValueMap[List, candidates]
]
equationalPremises[data_, goal_, type_, _, names_List, _] := (
	recordEquationalReport["Premises" -> names];
	Function[name, {name, Replace[premiseBinders[data["Environment"], type, name], None :> tacticFailure["PremiseExpected",
		"`2` is no theorem or axiom of the environment that is an equation of the type of the goal `1` for all values of its variables.", data, goal, {premiseName[name]}]]}] /@ names
)

(* the candidates depend on the environment and the type alone, and stores never change: they are remembered for the
   last 16 of each, since a proof search asks at every goal, as Determine does at each case and induction step, and the
   scan reads the statement of every constant *)
$equationalCandidates = <||>

equationalCandidates[data_, goal_, type_] := With[{environment = data["Environment"]},
	If[ environmentCount[environment] > $premiseScanLimit,
		tacticFailure["TooManyConstants", "The environment has `2` constants, more than the `3` whose statements premise selection reads, so it does not select \
premises for the goal `1`: name them, as \"Premises\" -> {name, ...}.", data, goal, {environmentCount[environment], $premiseScanLimit}],
		Lookup[$equationalCandidates, Key[{environment, type}], With[{candidates = scannedCandidates[environment, type]},
			$equationalCandidates = Append[Take[$equationalCandidates, -Min[15, Length[$equationalCandidates]]], {environment, type} -> candidates];
			candidates
		]]
	]
]

scannedCandidates[environment_, type_] := Association[
	Function[name, Replace[premiseBinders[environment, type, name], {count_Integer :> name -> count, None :> Nothing}]] /@
		DeleteCases[environmentNames[environment], Alternatives @@ $standardAxiomNames]
]

premiseBinders[environment_, type_, name_HoldComplete] := If[ constantDeclaredQ[environment, name],
	Replace[constantStatementRecord[environment, name], {
		record_Association /; MemberQ[{"Theorem", "Axiom"}, record["Kind"]] && record["UniverseParameters"] === {} :>
			universalEquationBinders[environment, <||>, record["Type"], type, 0],
		_ :> None
	}],
	None
]

(* {{id, binderCount}, ...}: the hypotheses that are equations of the type for all values of their
   variables, all of the type, compared outside the kernel's check, so the type queries check *)
equationalHypotheses[environment_, context_, type_] := KeyValueMap[
	Function[{id, entry}, Replace[universalEquationBinders[environment, context, entry["Type"], type, 0], {count_Integer :> {id, count}, None :> Nothing}]],
	context
]

universalEquationBinders[environment_, context_, statement_, type_, count_Integer] := Replace[statement, {
	dependentFunctionType[name_, domain_, codomain_, binder_] /; withKernelCaches[definitionallyEqualQ[environment, context, domain, type]] :> With[{id = freshFreeVariable[]},
		universalEquationBinders[environment, extendContext[context, id, name, domain, binder], instantiateBoundVariable[codomain, freeVariable[id]], type, count + 1]
	],
	application[application[application[constantReference[HoldComplete[Equal], _], equalityType_], _], _] /; withKernelCaches[definitionallyEqualQ[environment, context, equalityType, type]] :> count,
	_ :> None
}]

(* {{a, b, proof}, ...} for the hypotheses that are equations a == b of natural numbers *)
integerEquationHypotheses[environment_, context_] := KeyValueMap[
	Function[{id, entry}, Replace[weakHeadNormalForm[environment, context, entry["Type"]], {
		application[application[application[constantReference[HoldComplete[Equal], _], type_], a_], b_] /; integerTypeQ[environment, type] :>
			{integerArithmeticReduced[environment, context, a], integerArithmeticReduced[environment, context, b], freeVariable[id]},
		_ :> Nothing
	}]],
	context
]

(* {{a, b, proof}, ...} for the hypotheses that are equations a == b of rationals *)
rationalEquationHypotheses[environment_, context_] := KeyValueMap[
	Function[{id, entry}, Replace[weakHeadNormalForm[environment, context, entry["Type"]], {
		application[application[application[constantReference[HoldComplete[Equal], _], type_], a_], b_] /; rationalTypeQ[environment, type] :>
			{rationalArithmeticReduced[environment, context, a], rationalArithmeticReduced[environment, context, b], freeVariable[id]},
		_ :> Nothing
	}]],
	context
]

equationHypotheses[environment_, context_] := KeyValueMap[
	Function[{id, entry}, Replace[weakHeadNormalForm[environment, context, entry["Type"]], {
		application[application[application[constantReference[HoldComplete[Equal], _], type_], a_], b_] /; naturalNumberTypeQ[environment, context, type] :>
			{arithmeticReduced[environment, context, a], arithmeticReduced[environment, context, b], freeVariable[id]},
		_ :> Nothing
	}]],
	context
]

(* the instance proved by "Decide" where it decides it, or left as the goal; an instance decided false
   means Wolfram's answer was wrong *)
decidedInstance[state_, goal_] := Replace[catchKernelFailure[decide[state, goal]], {
	Failure["DecidedFalse", _] :> tacticFailure["InstanceRejected", "The witnesses Wolfram found do not prove the goal `1`.", state, goal],
	_Failure :> state,
	decided_ :> decided
}]

(* a rewritten goal a == a is closed by reflexivity *)
closeIfSidesSame[data_, goal_, type_] := If[
	MatchQ[type, application[application[application[constantReference[equality_, _], _], side_], side_] /; equalityTypeQ[data["Environment"], equality]],
	reflexivity[data, goal],
	data
]


(* ::Subsection:: *)
(*Witnesses and counterexamples*)


(* "Witness": for a goal Exists[{Typed[x1, A1], ...}, p], each Ai the natural numbers or the integers of
   TypeTheoryEnvironment["Integers"], values of the variables at which p holds. Try Bézout coefficients for an integer
   linear equation, then FindInstance over the integers, each natural number at least 0, then the first values,
   smallest first, at which p evaluates to True.
   "existsIntroduction" takes them, and "Decide" proves p of them where it decides it; otherwise p of them is left as the
   goal. "Witness", v1, ... takes the values given. The kernel computes the decision of the instance, so a wrong value
   makes the tactic fail, and never proves the goal. *)
witnessTactic[data_, goal_, given_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$oracleConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["OracleUnavailable", "The environment of the goal `1` lacks the natural numbers and existential statements of the prelude.", data, goal]
	];
	With[{existentials = existentialVariables[environment, current["Context"], current["Type"], <||>]},
		If[ First[existentials] === <||>,
			tacticFailure["ExistentialExpected", "The goal `1` is not an existential statement over natural numbers or integers.", data, goal]
		];
		With[{values = witnessValues[data, goal, existentials, given], newGoal = freshMetavariableId[]},
			{witnessed = witnessedProof[environment, current["Context"], current["Type"], MapThread[witnessTerm, {Values[First[existentials]], values}], newGoal]},
			decidedInstance[
				solveGoal[data, goal, First[witnessed], {newGoal -> <|"Context" -> current["Context"], "Type" -> Last[witnessed], "Case" -> None|>}],
				newGoal
			]
		]
	]
]

(* "Witness", t1, ... with terms: for a goal Exists[{Typed[x1, A1], ...}, p] over any types, the terms t1, ... are the
   witnesses of the first variables, each elaborated at the type of its variable in the goal's context, so a
   hypothesis can be one. "existsIntroduction" takes them; p of them, an existential statement still where fewer
   terms than variables are given, is the new goal, proved by "Decide" where it decides it. Integers alone go to
   witnessTactic, which checks them in their domains. *)
termWitnessTactic[data_, goal_, held_HoldComplete] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[HoldComplete /@ Unevaluated[{Exists, "existsIntroduction"}], Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["OracleUnavailable", "The environment of the goal `1` lacks the existential statements of the prelude.", data, goal]
	];
	With[{newGoal = freshMetavariableId[]},
		{witnessed = witnessedProof[environment, current["Context"], current["Type"], termWitnesses[data, goal, current["Type"], held], newGoal]},
		decidedInstance[
			solveGoal[data, goal, First[witnessed], {newGoal -> <|"Context" -> current["Context"], "Type" -> Last[witnessed], "Case" -> None|>}],
			newGoal
		]
	]
]

(* the core terms of the witnesses, in order: each held term elaborated at the type of the next existential
   variable of statement, the statement instantiated at it before the next *)
termWitnesses[data_, goal_, statement_, HoldComplete[]] := {}
termWitnesses[data_, goal_, statement_, HoldComplete[first_, rest___]] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[weakHeadNormalForm[environment, current["Context"], statement], {
		application[application[constantReference[HoldComplete[Exists], _], type_], predicate_] :> With[
			{witness = elaboratedWitness[data, goal, type, HoldComplete[first]]},
			Prepend[termWitnesses[data, goal, betaNormalize[application[predicate, witness]], HoldComplete[rest]], witness]
		],
		_ :> tacticFailure["ExistentialExpected", "The goal `1` has fewer existential variables than the witnesses given.", data, goal]
	}]
]

(* a held term elaborated at type in the goal's context, its metavariables solved, and checked by the kernel *)
elaboratedWitness[data_, goal_, type_, held_HoldComplete] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		With[{syntax = toSyntax @@ held},
			{result = elaborateSyntax[syntax, type]},
			unifyOrFail[Last[result], type, syntax];
			First @ finishElaboration[environment, current["Context"], result, instantiateMetavariables[type]]
		]
	]
]

(* {<|id -> domain, ...|>, body, context}: the variables of the existential statements over the natural numbers or the
   integers at the head of statement, outermost first, each a fresh free variable of the body with its domain *)
existentialVariables[environment_, context_, statement_, variables_Association] := Replace[weakHeadNormalForm[environment, context, statement], {
	application[application[constantReference[HoldComplete[Exists], _], type_], predicate_] /; numberDomain[environment, context, type] =!= None :>
		With[{id = freshFreeVariable[]},
			existentialVariables[
				environment,
				extendContext[context, id, HoldComplete[x], type, "Explicit"],
				betaNormalize[application[predicate, freeVariable[id]]],
				Append[variables, id -> numberDomain[environment, context, type]]
			]
		],
	_ :> {variables, statement, context}
}]

(* the domain of the Wolfram Language that a type of numbers stands for: NonNegativeIntegers for the natural numbers,
   Integers for the integers of TypeTheoryEnvironment["Integers"], and None for any other type *)
numberDomain[environment_, context_, type_] := Which[
	naturalNumberTypeQ[environment, context, type],
		NonNegativeIntegers,
	integerTypeQ[environment, type],
		Integers,
	True,
		None
]

(* a value as a term of its domain: a natural number is its literal, an integer the integer of a natural number or its
   negation *)
witnessTerm[NonNegativeIntegers, value_Integer] := naturalLiteral[value]
witnessTerm[Integers, value_Integer?NonNegative] := integerLiteral[value]
witnessTerm[Integers, value_Integer] := integerNegation[integerLiteral[-value]]

(* the values of the variables, in order: those given, each in its variable's domain, or those Wolfram finds *)
witnessValues[data_, goal_, {variables_Association, body_, context_}, Automatic] := With[{wolframVariables = wolframVariablesOf[variables]},
	{condition = wolframCondition[data, goal, context, wolframVariables, body]},
	Replace[
		Replace[bezoutWitnessValues[condition, Values[wolframVariables], Values[variables]],
			None :> searchedValues[condition, Values[wolframVariables], Values[variables], {findInstanceValues, smallestValues}]
		],
		None :> tacticFailure["NoWitness", "Wolfram finds no values that make the goal `1` true, by FindInstance or among the first values.", data, goal]
	]
]
witnessValues[data_, goal_, {variables_Association, _, _}, given_List] := checkedValues[data, goal, given, Values[variables]]

bezoutWitnessValues::usage = "bezoutWitnessValues[condition, variables, domains] proposes integer witnesses for a linear equation by scaling Bézout coefficients, or gives None."

(* A product of two variable expressions or a power can expand to arbitrarily many terms. Leave those to the
   general search. For a linear equation the coefficients of the gcd give witnesses for any multiple of it. *)
bezoutWitnessValues[HoldPattern[Equal[left_, right_]], variables_List, {Integers ..}] := With[
	{difference = left - right},
	If[ FreeQ[difference, _Power] && FreeQ[difference, product_Times /; Count[product, Except[_Integer]] > 1] &&
			PolynomialQ[difference, variables],
		With[{coefficients = Coefficient[difference, #] & /@ variables, target = -(difference /. Thread[variables -> 0])},
			If[ IntegerQ[target] && AllTrue[coefficients, IntegerQ] && Expand[difference] === coefficients . variables - target,
				Replace[ExtendedGCD @@ coefficients, {
					{divisor_Integer?Positive, values_List} /; Divisible[target, divisor] :> Quotient[target, divisor] values,
					_ -> None
				}],
				None
			]
		],
		None
	]
]
bezoutWitnessValues[_, _, _] := None

(* "Counterexample": for a goal Not[ForAll[{Typed[x1, A1], ...}, p]], each Ai the natural numbers or the integers, and
   p perhaps with premises, as ForAll[{x}, q, r] has q, values of the variables at which the premises hold and the
   conclusion fails, which Wolfram finds: the first such values, smallest first, since a person reads them, or else
   FindInstance's. The universal statement h, applied to the values and to a proof of each premise, proves the
   conclusion at the values, which a proof of its negation refutes: the goal is solved by
   Function[h, notConclusion[h[values, premises]]]. The premises and the negation are new goals, each proved by "Decide"
   where it decides it and left otherwise. "Counterexample", v1, ... takes the values given. *)
counterexampleTactic[data_, goal_, given_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[$counterexampleConstants, Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["OracleUnavailable", "The environment of the goal `1` lacks the natural numbers and the negation of the prelude.", data, goal]
	];
	Replace[weakHeadNormalForm[environment, current["Context"], current["Type"]], {
		dependentFunctionType[_, universal_, constantReference[HoldComplete[False], _], binder_] :>
			refutation[data, goal, current, {universal, binder}, universalPrefix[environment, current["Context"], universal, {}], given],
		_ :> tacticFailure["NegatedUniversalExpected", "The goal `1` is not the negation of a universal statement over natural numbers or integers.", data, goal]
	}]
]

$counterexampleConstants = HoldComplete /@ Unevaluated[{Not, False, NonNegativeIntegers, Equal, LessEqual}]

(* the refutation of the universal statement whose prefix took the steps given, at values found or given *)
refutation[data_, goal_, current_, {universal_, binder_}, {steps_List, conclusion_, context_}, given_] := With[
	{variables = Association[Cases[steps, {"Variable", id_, domain_} :> (id -> domain)]]},
	If[ variables === <||>,
		tacticFailure["NegatedUniversalExpected", "The goal `1` is not the negation of a universal statement over natural numbers or integers.", data, goal]
	];
	refutationProof[
		data,
		goal,
		current,
		{universal, binder},
		instanceOfPrefix[data["Environment"], current["Context"], universal, steps, counterexampleValues[data, goal, variables, steps, conclusion, context, given], {}, <||>]
	]
]

(* the goal solved by the universal statement h applied to the instance's arguments, refuted there by the negation of
   the conclusion; the premises and the negation are new goals, in that order, each decided where it computes *)
refutationProof[data_, goal_, current_, {universal_, binder_}, {arguments_List, premiseGoals_Association, conclusion_}] := With[
	{id = freshFreeVariable[], negationGoal = freshMetavariableId[]},
	{
		context = extendContext[current["Context"], id, HoldComplete["h"], universal, binder],
		refuted = Construct[application, metavariable[negationGoal], makeApplication[freeVariable[id], arguments]]
	},
	Fold[
		decidedInstance,
		solveGoal[
			data,
			goal,
			pendingAbstraction[context, {id}, refuted],
			Append[
				KeyValueMap[Function[{premiseGoal, premise}, premiseGoal -> <|"Context" -> current["Context"], "Type" -> premise, "Case" -> None|>], premiseGoals],
				negationGoal -> <|"Context" -> current["Context"], "Type" -> negationOf[conclusion], "Case" -> None|>
			]
		],
		Append[Keys[premiseGoals], negationGoal]
	]
]

(* {steps, conclusion, context}: the binders at the head of a universal statement, outermost first, each step
   {"Variable", id, domain} for a variable of the natural numbers or the integers and {"Premise", id, premise} for a
   hypothesis that is a proposition, each a fresh free variable of the rest; the conclusion is the rest as written,
   since the order of the integers unfolds to an existential statement *)
universalPrefix[environment_, context_, statement_, steps_List] := Replace[weakHeadNormalForm[environment, context, statement], {
	dependentFunctionType[name_, domain_, codomain_, binder_] /; numberDomain[environment, context, domain] =!= None :> With[{id = freshFreeVariable[]},
		universalPrefix[
			environment,
			extendContext[context, id, name, domain, binder],
			betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]],
			Append[steps, {"Variable", id, numberDomain[environment, context, domain]}]
		]
	],
	dependentFunctionType[name_, domain_, codomain_, binder_] /; propositionTermQ[environment, context, domain] :> With[{id = freshFreeVariable[]},
		universalPrefix[
			environment,
			extendContext[context, id, name, domain, binder],
			betaNormalize[instantiateBoundVariable[codomain, freeVariable[id]]],
			Append[steps, {"Premise", id, domain}]
		]
	],
	_ :> {steps, statement, context}
}]

(* {arguments, <|goal -> premise, ...|>, conclusion}: the universal statement applied to the values, in place of its
   variables, and to a new goal for each premise, in place of its proof, following the steps its prefix took *)
instanceOfPrefix[environment_, context_, statement_, {}, {}, arguments_List, premiseGoals_Association] := {arguments, premiseGoals, statement}
instanceOfPrefix[environment_, context_, statement_, {{"Variable", _, domain_}, steps___}, {value_, values___}, arguments_List, premiseGoals_Association] := Replace[
	weakHeadNormalForm[environment, context, statement],
	dependentFunctionType[_, _, codomain_, _] :> With[{term = witnessTerm[domain, value]},
		instanceOfPrefix[environment, context, betaNormalize[instantiateBoundVariable[codomain, term]], {steps}, {values}, Append[arguments, term], premiseGoals]
	]
]
instanceOfPrefix[environment_, context_, statement_, {{"Premise", _, _}, steps___}, values_List, arguments_List, premiseGoals_Association] := Replace[
	weakHeadNormalForm[environment, context, statement],
	dependentFunctionType[_, premise_, codomain_, _] :> With[{premiseGoal = freshMetavariableId[]},
		instanceOfPrefix[
			environment,
			context,
			betaNormalize[instantiateBoundVariable[codomain, metavariable[premiseGoal]]],
			{steps},
			values,
			Append[arguments, metavariable[premiseGoal]],
			Append[premiseGoals, premiseGoal -> betaNormalize[premise]]
		]
	]
]

(* the values of the variables, in order: those given, each in its variable's domain, or those Wolfram finds at which
   the premises hold and the conclusion fails *)
counterexampleValues[data_, goal_, variables_Association, steps_List, conclusion_, context_, Automatic] := With[{wolframVariables = wolframVariablesOf[variables]},
	Replace[
		searchedValues[
			And @@ Append[
				Function[premise, wolframCondition[data, goal, context, wolframVariables, premise]] /@ Cases[steps, {"Premise", _, type_} :> type],
				! wolframCondition[data, goal, context, wolframVariables, conclusion]
			],
			Values[wolframVariables],
			Values[variables],
			{smallestValues, findInstanceValues}
		],
		None :> tacticFailure[
			"NoCounterexample",
			"Wolfram finds no values at which the statement that the goal `1` negates fails, among the first values or by FindInstance, which is no evidence that the statement holds.",
			data,
			goal
		]
	]
]
counterexampleValues[data_, goal_, variables_Association, _, _, _, given_List] := checkedValues[data, goal, given, Values[variables]]

(* values given, one for each variable, each in its variable's domain *)
checkedValues[data_, goal_, given_List, domains_List] := If[ valuesInDomainsQ[given, domains],
	given,
	tacticFailure["ValuesOutsideDomains", "The values `2` are not one for each variable of the goal `1`, each a natural number or an integer as its variable is.", data, goal, {given}]
]

(* the Wolfram variable of each variable, by its identifier *)
wolframVariablesOf[variables_Association] := AssociationThread[Keys[variables], Table[Subscript[\[FormalX], k], {k, Length[variables]}]]

(* the values the first search finds, or else those the second finds, or None *)
searchedValues[condition_, variables_List, domains_List, {first_, second_}] := Replace[first[condition, variables, domains], None :> second[condition, variables, domains]]

(* values at which the condition holds that Wolfram's FindInstance finds over the integers, each natural number at least
   0, or None; a condition it cannot solve in its time and memory gives none *)
findInstanceValues[condition_, variables_List, domains_List] := Replace[
	TimeConstrained[
		MemoryConstrained[Quiet @ FindInstance[condition && domainCondition[variables, domains], variables, Integers], $witnessSearchBytes, $Aborted],
		$witnessSearchSeconds,
		$Aborted
	],
	{
		{solution_List, ___} /; valuesInDomainsQ[ReplaceAll[variables, solution], domains] :> ReplaceAll[variables, solution],
		_ -> None
	}
]

(* the first values, smallest first, at which the condition evaluates to True, or None *)
smallestValues[condition_, variables_List, domains_List] := TimeConstrained[
	SelectFirst[candidateValues[domains], Function[values, TrueQ[Quiet[ReplaceAll[condition, Thread[variables -> values]]]]], None],
	$witnessSearchSeconds,
	None
]

(* about $witnessCandidateCount tuples of values, by their largest absolute value, then the sum of their absolute values,
   then the number of negative values *)
candidateValues[domains_List] := With[{count = Floor[$witnessCandidateCount^(1 / Length[domains])]},
	SortBy[Tuples[Function[domain, domainValues[domain, count]] /@ domains], {Max[Abs[#]] &, Total[Abs[#]] &, Count[#, _?Negative] &}]
]

domainValues[NonNegativeIntegers, count_Integer] := Range[0, count - 1]
domainValues[Integers, count_Integer] := Take[Prepend[Riffle[Range[count], -Range[count]], 0], count]

domainCondition[variables_List, domains_List] := And @@ MapThread[Function[{variable, domain}, If[domain === NonNegativeIntegers, variable >= 0, True]], {variables, domains}]

valuesInDomainsQ[values_List, domains_List] := Length[values] == Length[domains] && AllTrue[MapThread[valueInDomainQ, {values, domains}], TrueQ]
valuesInDomainsQ[___] := False

valueInDomainQ[value_Integer, NonNegativeIntegers] := value >= 0
valueInDomainQ[_Integer, Integers] := True
valueInDomainQ[___] := False

(* each search, FindInstance's and that of the smallest values, stops after this long, and FindInstance's past this much
   memory *)
$witnessSearchSeconds = 10
$witnessSearchBytes = 2^30
$witnessCandidateCount = 10000


(* ::Subsection:: *)
(*Portfolio*)


(* TypeTheoryTactic[Automatic]: the tactics of a portfolio tried in turn on the first goal, until one closes it and leaves
   no goal of its own. The goal as stated goes first to the tactics that read its binders as they stand: a hypothesis of
   the same statement, a decision, a counterexample and a tautology. Then its variables and hypotheses are introduced, a
   hypothesis whose binder has no name, as in Implies[p, q] or Not[p], named h1, h2, ..., and the other tactics are tried
   on what is left, the cheapest and most specific first. A tactic that does not close the goal leaves nothing behind;
   when none closes it the result is Failure["NoProofFound", ...], whose "Tried" gives, for each goal tried, what each
   tactic gave: the tag of its failure, or "GoalsLeft". Each tactic checks what it builds as it does alone, and the kernel
   checks the finished proof when a theorem is declared with it. *)
portfolioProof[data_, goal_] := With[{introduced = introducedHypotheses[data, goal, 0]},
	Replace[
		portfolioAttempts[
			If[ introduced === data,
				{{data, $portfolioTactics}},
				{{data, $portfolioTacticsOnBinders}, {introduced, $portfolioTactics}}
			],
			Rest[data["Goals"]],
			<||>
		],
		{
			TypeTheoryProof[closed_Association] :> closed,
			tried_Association :> throwFailure[Failure["NoProofFound", <|
				"MessageTemplate" -> messageTemplate["No tactic of the portfolio proves the goal `1`."],
				"MessageParameters" -> {goalDisplay[data, goal]},
				"Tried" -> tried
			|>]]
		}
	]
]

(* the tactics tried once the goal's variables and hypotheses are introduced, the cheapest and most specific first *)
$portfolioTactics = {
	"Reflexivity", "Assumption", "Decide", "Ring", "LinearArithmetic", "NonlinearArithmetic", "PolynomialReduce", "SumOfSquares", "FindEquationalProof",
	"Witness", "Intuitionistic", "Classical"
}

(* the tactics tried first, on the goal as stated, which read its binders as they stand *)
$portfolioTacticsOnBinders = {"Assumption", "Decide", "Counterexample", "Intuitionistic", "Classical"}

(* the proof of the first attempt whose tactics close its goal, or the outcomes of the tactics by the goals tried *)
portfolioAttempts[{}, _List, tried_Association] := tried
portfolioAttempts[{{state_Association, tactics_List}, rest___}, others_List, tried_Association] := Replace[
	firstClosingTactic[proofState[state], tactics, others, <||>],
	{
		closed_TypeTheoryProof :> closed,
		outcomes_Association :> portfolioAttempts[{rest}, others, Append[tried, goalDisplay[state, First[state["Goals"]]] -> outcomes]]
	}
]

(* the proof by the first of the tactics that closes the goal, leaving only the other goals, or the outcome of each *)
firstClosingTactic[_TypeTheoryProof, {}, _List, outcomes_Association] := outcomes
firstClosingTactic[proof_TypeTheoryProof, {tactic_String, rest___}, others_List, outcomes_Association] := With[{result = TypeTheoryTactic[tactic][proof]},
	If[ closedGoalQ[result, others],
		result,
		firstClosingTactic[proof, {rest}, others, Append[outcomes, tactic -> tacticOutcome[result]]]
	]
]

closedGoalQ[TypeTheoryProof[data_Association], others_List] := SubsetQ[others, data["Goals"]]
closedGoalQ[___] := False

tacticOutcome[Failure[tag_String, _]] := tag
tacticOutcome[_TypeTheoryProof] := "GoalsLeft"

(* the proof data with the variables and hypotheses at the head of the goal introduced, a hypothesis whose binder has no
   name, as the binder of an implication, named h1, h2, ... *)
introducedHypotheses[data_, goal_, count_Integer] := With[{current = currentGoal[data, goal]},
	Replace[weakHeadNormalForm[data["Environment"], current["Context"], current["Type"]], {
		dependentFunctionType[HoldComplete[\[FormalX]], _, _, _] :> With[{introduced = introduceVariable[data, goal, hypothesisName[count + 1]]},
			introducedHypotheses[introduced, First[introduced["Goals"]], count + 1]
		],
		_dependentFunctionType :> With[{introduced = introduceVariable[data, goal, Automatic]},
			introducedHypotheses[introduced, First[introduced["Goals"]], count]
		],
		_ :> data
	}]
]

hypothesisName[k_Integer] := With[{name = "h" <> IntegerString[k]}, HoldComplete[name]]


(* ::Subsection:: *)
(*Sums of squares*)


(* "SumOfSquares": an inequality x <= y of integers whose difference y - x, times a positive integer d, is
   a sum c1 g1^2 + ... of squares of polynomials, which Wolfram finds (SumsOfSquares.wl).
   "integerLessEqualOfMultiple" takes the equation d (y - x) == c1 g1 g1 + ..., which "Ring" proves, and the
   proof that the sum is at least 0, made of "integerSquareNonnegative", "integerNonnegativeScaling" and
   "integerNonnegativeAddition". The atoms of the polynomials are the subterms that are no sum, difference,
   product, negation or power by a literal of integers, nor the integer of a sum, product, power by a
   literal or literal of natural numbers. An inequality of natural numbers is that of their integers, by
   "integerOfNaturalLessEqual", and a goal x >= y, x < y or x > y is the inequality it unfolds to. *)
sumOfSquares[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	If[ ! AllTrue[Join[$ringConstants, $sumOfSquaresConstants], Function[name, constantDeclaredQ[environment, name]]],
		tacticFailure["SumOfSquaresUnavailable", "The environment of the goal `1` lacks the integers of TypeTheoryEnvironment[\"Integers\"] and their order.", data, goal]
	];
	Replace[inequalitySides[environment, current["Context"], current["Type"]], {
		{"Integers", smaller_, larger_} :> integerSumOfSquares[data, goal, data, goal, smaller, larger],
		{"NaturalNumbers", smaller_, larger_} :> With[{integerGoal = freshMetavariableId[]},
			{
				state = solveGoal[
					data,
					goal,
					makeApplication[constantReference[HoldComplete["integerOfNaturalLessEqual"], {}], {smaller, larger, metavariable[integerGoal]}],
					{integerGoal -> <|"Context" -> current["Context"], "Type" -> integerLessEqual[integerOfNatural[smaller], integerOfNatural[larger]], "Case" -> None|>}
				]
			},
			integerSumOfSquares[state, integerGoal, data, goal, integerOfNatural[smaller], integerOfNatural[larger]]
		],
		None :> tacticFailure["InequalityExpected", "The goal `1` is not an inequality of integers or of natural numbers.", data, goal]
	}]
]

$sumOfSquaresConstants = HoldComplete /@ Unevaluated[{
	Integers, "quotientSoundness", "integerLessEqual", "integerOfNatural", "integerAddition", "integerSubtraction", "integerMultiplication", "integerNegation",
	"integerLessEqualOfMultiple", "integerNonnegativeAddition", "integerNonnegativeScaling", "integerSquareNonnegative", "integerLessEqualReflexivity", "integerOfNaturalLessEqual"
}]

(* {"Integers" | "NaturalNumbers", x, y} for a goal that is x <= y of integers or of natural numbers, or
   that unfolds to it, as x >= y, x < y and x > y do; or None *)
inequalitySides[environment_, context_, type_] := Replace[reducedHeadWithoutUnfolding[environment, context, type], {
	application[application[constantReference[HoldComplete["integerLessEqual"], _], smaller_], larger_] :> {"Integers", smaller, larger},
	application[application[constantReference[HoldComplete[LessEqual], _], smaller_], larger_] :> {"NaturalNumbers", smaller, larger},
	reduced_ :> Replace[headUnfolded[environment, reduced], unfolded : Except[None] :> inequalitySides[environment, context, unfolded]]
}]

(* the definition at the head of term unfolded, or None if its head is no definition *)
headUnfolded[environment_, term_] := Replace[applicationSpine[term], {
	{constantReference[name_, levels_], arguments_List} /; constantRecord[environment, name]["Kind"] === "Definition" :> With[{record = constantRecord[environment, name]},
		makeApplication[instantiateUniverseParameters[record["Value"], record["UniverseParameters"], levels], arguments]
	],
	_ :> None
}]

(* The goal target of state, smaller <= larger of integers, solved by a sum of squares; a failure shows
   the goal goal of data, the one the tactic was given. Each atom of the sides is a Wolfram variable. *)
integerSumOfSquares[state_, target_, data_, goal_, smaller_, larger_] := With[{polynomials = integerPolynomial /@ {smaller, larger}},
	{atoms = DeleteDuplicates[Cases[polynomials, integerAtom[atom_] :> atom, {0, Infinity}]]},
	{variables = Table[Subscript[\[FormalX], k], {k, Length[atoms]}]},
	Replace[
		sumOfSquaresCertificate[ReplaceAll[Last[polynomials] - First[polynomials], Thread[(integerAtom /@ atoms) -> variables]], variables],
		{
			None :> tacticFailure["NoSumOfSquares", "Wolfram finds no sum of squares of polynomials that is a positive multiple of the larger side less the smaller in the goal `1`.", data, goal],
			{scale_Integer, squares_List} :> certifiedInequality[
				state,
				target,
				data,
				goal,
				{smaller, larger, scale - 1},
				Function[square, {First[square], integerTermOfPolynomial[Last[square], variables, atoms]}] /@ squares
			]
		}
	]
]

(* The goal solved by "integerLessEqualOfMultiple" applied to d and to the sum s of the squares, its
   equation a new goal that "Ring" proves, and the proof that s is at least 0 checked by the kernel first.
   The premises are read off the lemma's type. *)
certifiedInequality[state_, target_, data_, goal_, {smaller_, larger_, d_Integer}, squares_List] := With[
	{
		environment = state["Environment"],
		context = currentGoal[state, target]["Context"],
		equationGoal = freshMetavariableId[],
		sum = nonnegativeSum[squares]
	},
	{lemma = makeApplication[constantReference[HoldComplete["integerLessEqualOfMultiple"], {}], {naturalLiteral[d], smaller, larger, First[sum]}]},
	Replace[
		catchKernelFailure @ Replace[lemmaPremises[environment, context, lemma, metavariable[equationGoal]], {equation_, nonnegativity_} :> (
			withKernelCaches[checkHasType[environment, context, Last[sum], nonnegativity]];
			solveGoal[state, target, makeApplication[lemma, {metavariable[equationGoal], Last[sum]}], {equationGoal -> <|"Context" -> context, "Type" -> equation, "Case" -> None|>}]
		)],
		{
			failure_Failure :> tacticFailure["ProofRejected", "The kernel rejects the proof built for the goal `1`: `2`", data, goal, {failureText[failure]}],
			solved_ :> Replace[catchKernelFailure[ring[solved, equationGoal]], _Failure :> tacticFailure[
				"NotRingEquation",
				"\"Ring\" does not prove the equation of the sum of squares that Wolfram finds for the goal `1`, as when an atom of its sides is not a variable.",
				data,
				goal
			]]
		}
	]
]

(* {A, B} for a lemma whose type is A -> B -> C, the premise A taken to be proved by proof *)
lemmaPremises[environment_, context_, lemma_, proof_] := Replace[weakHeadNormalForm[environment, context, inferType[environment, context, lemma]], {
	dependentFunctionType[_, first_, rest_, _] :> Replace[weakHeadNormalForm[environment, context, instantiateBoundVariable[rest, proof]], {
		dependentFunctionType[_, second_, _, _] :> {first, second},
		_ :> kernelFailure["PremiseExpected", "The lemma has fewer premises than expected.", {}]
	}],
	_ :> kernelFailure["PremiseExpected", "The lemma has fewer premises than expected.", {}]
}]

(* {s, proof of 0 <= s} for s the sum of the c g g, right nested; 0 for no squares *)
nonnegativeSum[{}] := {integerLiteral[0], makeApplication[constantReference[HoldComplete["integerLessEqualReflexivity"], {}], {integerLiteral[0]}]}
nonnegativeSum[{square_}] := nonnegativeSquare @@ square
nonnegativeSum[{square_, rest__}] := With[{first = nonnegativeSquare @@ square, others = nonnegativeSum[{rest}]},
	{
		integerAddition[First[first], First[others]],
		makeApplication[constantReference[HoldComplete["integerNonnegativeAddition"], {}], {First[first], First[others], Last[first], Last[others]}]
	}
]

(* {c g g, proof of 0 <= c g g}, a coefficient 1 left out *)
nonnegativeSquare[1, term_] := {integerMultiplication[term, term], makeApplication[constantReference[HoldComplete["integerSquareNonnegative"], {}], {term}]}
nonnegativeSquare[coefficient_Integer, term_] := With[{square = nonnegativeSquare[1, term]},
	{
		integerMultiplication[integerLiteral[coefficient], First[square]],
		makeApplication[constantReference[HoldComplete["integerNonnegativeScaling"], {}], {naturalLiteral[coefficient], First[square], Last[square]}]
	}
]

(* the term of integers as a Wolfram polynomial, each atom integerAtom[atom] *)
integerPolynomial[term_] := Replace[term, {
	application[application[constantReference[HoldComplete["integerAddition"], _], a_], b_] :> integerPolynomial[a] + integerPolynomial[b],
	application[application[constantReference[HoldComplete["integerSubtraction"], _], a_], b_] :> integerPolynomial[a] - integerPolynomial[b],
	application[application[constantReference[HoldComplete["integerMultiplication"], _], a_], b_] :> integerPolynomial[a] * integerPolynomial[b],
	application[constantReference[HoldComplete["integerNegation"], _], a_] :> -integerPolynomial[a],
	application[application[constantReference[HoldComplete["integerPower"], _], a_], naturalLiteral[k_Integer]] :> integerPolynomial[a] ^ k,
	application[constantReference[HoldComplete["integerOfNatural"], _], n_] :> naturalPolynomial[n],
	_ :> integerAtom[term]
}]

(* the integer of a term of natural numbers as a Wolfram polynomial: its sums, products, powers by
   literals and literals carry over, and the integer of any other subterm is an atom *)
naturalPolynomial[term_] := Replace[term, {
	naturalLiteral[n_Integer] :> n,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], a_] :> naturalPolynomial[a] + 1,
	application[application[constantReference[HoldComplete[Plus], _], a_], b_] :> naturalPolynomial[a] + naturalPolynomial[b],
	application[application[constantReference[HoldComplete[Times], _], a_], b_] :> naturalPolynomial[a] * naturalPolynomial[b],
	application[application[constantReference[HoldComplete[Power], _], a_], naturalLiteral[k_Integer]] :> naturalPolynomial[a] ^ k,
	_ :> integerAtom[integerOfNatural[term]]
}]

(* the polynomial, with integer coefficients, as a term of integers, each variable standing for its atom *)
integerTermOfPolynomial[polynomial_, variables_List, atoms_List] := Replace[
	Function[rule, integerMonomialTerm[Last[rule], Catenate[MapThread[ConstantArray, {atoms, First[rule]}]]]] /@ CoefficientRules[polynomial, variables],
	{
		{} :> integerLiteral[0],
		monomials_List :> Fold[integerAddition, monomials]
	}
]

(* the coefficient times the product of the factors, a coefficient 1 left out and a negative one negated *)
integerMonomialTerm[coefficient_Integer?Negative, factors_List] := integerNegation[integerMonomialTerm[-coefficient, factors]]
integerMonomialTerm[coefficient_Integer, {}] := integerLiteral[coefficient]
integerMonomialTerm[1, factors_List] := Fold[integerMultiplication, factors]
integerMonomialTerm[coefficient_Integer, factors_List] := integerMultiplication[integerLiteral[coefficient], Fold[integerMultiplication, factors]]

integerLiteral[n_Integer] := integerOfNatural[naturalLiteral[n]]
integerOfNatural[term_] := application[constantReference[HoldComplete["integerOfNatural"], {}], term]
integerNegation[term_] := application[constantReference[HoldComplete["integerNegation"], {}], term]
integerAddition[a_, b_] := makeApplication[constantReference[HoldComplete["integerAddition"], {}], {a, b}]
integerMultiplication[a_, b_] := makeApplication[constantReference[HoldComplete["integerMultiplication"], {}], {a, b}]
integerLessEqual[a_, b_] := makeApplication[constantReference[HoldComplete["integerLessEqual"], {}], {a, b}]


(* ::Subsection:: *)
(*Induction*)


(* The recursor of the variable's type, applied to its parameters, the goal as a function of the
   variable's indices and the variable (the motive), one new goal per constructor (the minor premises),
   the indices and the variable itself. The indices must be distinct variables. The hypotheses that
   depend on the variable or its indices are reverted into the motive, so each new goal, the goal for
   that constructor, states them again, and so does each induction hypothesis: the recursor's result is
   applied to them. "Induction" gives each new goal the minor premise's type, the constructor's fields
   and an induction hypothesis per recursive field; "Cases" gives it the fields alone. *)
(* a variable of a quotient type is eliminated by the quotient's induction, any other by its inductive
   type's recursor *)
eliminate[data_, goal_, variableName_HoldComplete, mode : "Induction" | "Cases"] := With[
	{current = currentGoal[data, goal], environment = data["Environment"]},
	{id = hypothesisId[data, goal, current["Context"], variableName]},
	{spine = applicationSpine[weakHeadNormalForm[environment, current["Context"], current["Context"][id]["Type"]]]},
	If[ quotientTypeQ[environment, First[spine]],
		quotientElimination[data, goal, current, id, spine, variableName],
		inductiveElimination[data, goal, variableName, mode]
	]
]

quotientTypeQ[environment_, head_] := MatchQ[head, constantReference[name_, _] /; MatchQ[constantRecord[environment, name], KeyValuePattern[{"Kind" -> "Quotient", "QuotientRole" -> "Type"}]]]

hypothesisNamedQ[data_, goal_, name_HoldComplete] := MemberQ[Lookup[Values[currentGoal[data, goal]["Context"]], "Name"], name]

(* A term that is no hypothesis is split where it stands in the goal: every copy of it, and every subterm equal to it
   without unfolding a definition, becomes a new variable, of the term's type, which is then eliminated as a hypothesis
   is. The goal P[term] is solved by the function of the variable that the cases prove, applied to the term. The
   hypotheses keep the term as it is written: one that the cases need is generalized first. *)
eliminateTerm[data_, goal_, held_HoldComplete, mode : "Induction" | "Cases"] := With[
	{current = currentGoal[data, goal], environment = data["Environment"], goalTypes = openGoalTypes[data], newGoal = freshMetavariableId[], id = freshFreeVariable[]},
	withElaborationState[{environment, current["Context"], contextScope[current["Context"]], data["UniverseParameters"]},
		With[{elaborated = finishElaboration[environment, current["Context"], elaborateSyntax[toSyntax @@ held, None], None]},
			{term = First[elaborated], target = instantiateMetavariables[current["Type"]]},
			{body = withKernelCaches[abstractInstances[target, term, instanceOfQ[environment, current["Context"], term]]]},
			(* a proof is split though the goal has no copy of it: a fact is used for its cases, and no goal mentions its proof *)
			If[ ! boundVariableOccursQ[body, 0] && ! levelEquivalentQ[sortLevel[environment, current["Context"], Last[elaborated]], 0],
				tacticFailure["NoInstance", "The goal `1` has no instance of `2`.", data, goal, {displayCoreTerm[environment, current["Context"], term]}]
			];
			With[{context = extendContext[current["Context"], id, $eliminatedTermName, Last[elaborated], "Explicit"]},
				computedCases[
					data,
					eliminate[
						solveGoal[
							keepSolvedGoals[data, goalTypes],
							goal,
							Construct[application, pendingAbstraction[context, {id}, metavariable[newGoal]], term],
							{newGoal -> <|"Context" -> context, "Type" -> betaNormalize[instantiateBoundVariable[body, freeVariable[id]]], "Case" -> None|>}
						],
						newGoal,
						$eliminatedTermName,
						mode
					]
				]
			]
		]
	]
]

(* the variable that stands for the term until its elimination removes it *)
$eliminatedTermName = HoldComplete["term"]

(* A term is split so that what is defined by its cases computes: each new goal states its case with the recursors that
   now meet a constructor computed, its branch for that constructor in its place. A definition by cases is left as it
   is written, for "RewriteRepeated" to unfold. The statement is equal to the case by computation, so what proves it
   proves the case. *)
computedCases[before_, split_] := With[{cases = Select[split["Goals"], Function[goal, ! MemberQ[before["Goals"], goal]]]},
	Join[split, <|"Metavariables" -> Join[split["Metavariables"], AssociationMap[Function[goal, computedCase[split, goal]], cases]]|>]
]

computedCase[data_, goal_] := With[{entry = data["Metavariables"][goal], current = currentGoal[data, goal]},
	Append[entry, "Type" -> withKernelCaches[Block[{$computedMemo = <||>}, computedRecursors[data["Environment"], current["Context"], current["Type"]]]]]
]

(* term with every recursor in it that is applied to a constructor, outside the binders of term, replaced by what its
   rule for the constructor gives, without unfolding a definition *)
computedRecursors[environment_, context_, term_] := Lookup[
	$computedMemo,
	Key[term],
	$computedMemo[term] = computedRecursor[environment, context, computedRecursorsBelow[environment, context, term]]
]

computedRecursorsBelow[environment_, context_, application[function_, argument_]] :=
	Construct[application, computedRecursors[environment, context, function], computedRecursors[environment, context, argument]]
computedRecursorsBelow[environment_, context_, (head : lambdaAbstraction | dependentFunctionType)[name_, domain_, body_, binder_]] :=
	Construct[head, name, computedRecursors[environment, context, domain], computedRecursors[environment, context, body], binder]
computedRecursorsBelow[environment_, context_, localDefinition[name_, type_, value_, body_]] :=
	Construct[localDefinition, name, computedRecursors[environment, context, type], computedRecursors[environment, context, value], computedRecursors[environment, context, body]]
computedRecursorsBelow[environment_, context_, projection[structure_, index_, inner_]] := Construct[projection, structure, index, computedRecursors[environment, context, inner]]
computedRecursorsBelow[_, _, term_] := term

computedRecursor[environment_, context_, term_application] /; looseBoundRange[term] == 0 && recursorOnConstructorQ[environment, term] :=
	With[{reduced = reducedHeadWithoutUnfolding[environment, context, term]},
		If[reduced === term, term, computedRecursors[environment, context, reduced]]
	]
computedRecursor[_, _, term_] := term

(* a recursor applied as far as its major premise, which is a constructor applied as it is written: a number is none, so
   that a recursion on 1000000 is not walked *)
recursorOnConstructorQ[environment_, term_] := Replace[applicationSpine[term], {
	{constantReference[name_, _], arguments_List} /; constantRecord[environment, name]["Kind"] === "Recursor" :> With[
		{before = Total[Lookup[constantRecord[environment, name], {"NumberOfParameters", "NumberOfMotives", "NumberOfMinors", "NumberOfIndices"}]]},
		Length[arguments] > before && MatchQ[
			First[applicationSpine[First[Drop[arguments, before]]]],
			constantReference[constructor_, _] /; constantRecord[environment, constructor]["Kind"] === "Constructor"
		]
	],
	_ :> False
}]

(* A class q of the quotient of α by r: the goal, with the hypotheses that mention q, is a proposition P[q],
   and the quotient's induction proves it from the one goal ForAll[{Typed[a, α]}, P[class of a]].
   Into data, a quotient is eliminated by lifting a function instead. *)
quotientElimination[data_, goal_, current_, id_, {head : constantReference[name_, levels_], {alpha_, relation_}}, variableName_] := With[
	{
		environment = data["Environment"],
		context = current["Context"],
		induction = Last[constantRecord[data["Environment"], name]["QuotientNames"]],
		dependents = dependentHypotheses[current["Context"], {id}],
		newGoal = freshMetavariableId[]
	},
	{goalBody = makeDependentFunctionType[context, dependents, current["Type"]]},
	{motive = makeLambda[context, {id}, goalBody]},
	{premiseType = Replace[
		instantiateUniverseParameters[constantRecord[environment, induction]["Type"], constantRecord[environment, induction]["UniverseParameters"], levels],
		dependentFunctionType[_, _, dependentFunctionType[_, _, dependentFunctionType[_, _, dependentFunctionType[_, premise_, _, _], _], _], _] :>
			betaNormalize[instantiateBoundVariables[premise, {alpha, relation, motive}]]
	]},
	If[ ! levelEquivalentQ[sortLevel[environment, context, goalBody], 0],
		tacticFailure["QuotientEliminationIntoData", "In the goal `1`, the class `2` can only be eliminated into a proposition; lift a function to the classes instead.", data, goal, {HoldForm @@ variableName}]
	];
	solveGoal[
		data,
		goal,
		makeApplication[constantReference[induction, levels], Join[{alpha, relation, motive, metavariable[newGoal], freeVariable[id]}, freeVariable /@ dependents]],
		{newGoal -> <|"Context" -> KeyDrop[context, Join[{id}, dependents]], "Type" -> premiseType, "Case" -> HoldComplete[QuotientIntroduction]|>}
	]
]

inductiveElimination[data_, goal_, variableName_HoldComplete, mode : "Induction" | "Cases"] := Module[
	{
		current = currentGoal[data, goal], environment = data["Environment"], context, id, head, arguments, inductiveName,
		inductiveRecord, recursorRecord, parameters, indices, eliminated, dependents, goalBody, eliminationLevel,
		recursorLevels, motive, minorTypes, caseIds, premises
	},
	context = current["Context"];
	id = hypothesisId[data, goal, context, variableName];
	{head, arguments} = applicationSpine[weakHeadNormalForm[environment, context, context[id]["Type"]]];
	inductiveName = Replace[head, {
		constantReference[name_, _] /; constantRecord[environment, name]["Kind"] === "InductiveType" :> name,
		_ :> tacticFailure["InductiveTypeExpected", "In the goal `1`, the type of `2` is not an inductive type.", data, goal, {HoldForm @@ variableName}]
	}];
	inductiveRecord = constantRecord[environment, inductiveName];
	recursorRecord = constantRecord[environment, recursorName[inductiveName]];
	If[ recursorRecord["NumberOfMotives"] > 1,
		tacticFailure["MutualInduction", "In the goal `1`, `2` is one of a block of mutually inductive or nested types, which induction does not handle yet.", data, goal, {HoldForm @@ inductiveName}]
	];
	parameters = Take[arguments, inductiveRecord["NumberOfParameters"]];
	indices = Drop[arguments, inductiveRecord["NumberOfParameters"]];
	If[ ! (MatchQ[indices, {___freeVariable}] && DuplicateFreeQ[indices] && FreeQ[parameters, Alternatives @@ indices]),
		tacticFailure["IndexNotVariable", "In the goal `1`, an index of the type of `2` is not a variable of its own; generalize it first.", data, goal, {HoldForm @@ variableName}]
	];
	eliminated = Append[First /@ indices, id];
	dependents = dependentHypotheses[context, eliminated];
	goalBody = makeDependentFunctionType[context, dependents, current["Type"]];
	eliminationLevel = sortLevel[environment, context, goalBody];
	If[ ! TrueQ[recursorRecord["EliminationUniverse"]] && ! levelEquivalentQ[eliminationLevel, 0],
		tacticFailure["LargeElimination", "In the goal `1`, `2` can only be eliminated into a proposition.", data, goal, {HoldForm @@ inductiveName}]
	];
	recursorLevels = If[TrueQ[recursorRecord["EliminationUniverse"]], Prepend[Last[head], motiveUniverse[data, goal, eliminationLevel]], Last[head]];
	motive = makeLambda[context, eliminated, goalBody];
	minorTypes = minorPremiseTypes[
		instantiateUniverseParameters[recursorRecord["Type"], recursorRecord["UniverseParameters"], recursorLevels],
		parameters,
		motive,
		recursorRecord["NumberOfMinors"]
	];
	caseIds = Table[freshMetavariableId[], Length[minorTypes]];
	premises = MapThread[
		Function[{caseId, minor}, If[ mode === "Induction",
			{metavariable[caseId], Last[minor]},
			casePremise[KeyDrop[context, Join[eliminated, dependents]], caseId, Last[minor], constructorFieldCounts[environment, First[minor], inductiveRecord]]
		]],
		{caseIds, minorTypes}
	];
	solveGoal[
		data,
		goal,
		makeApplication[
			constantReference[recursorName[inductiveName], recursorLevels],
			Join[parameters, {motive}, First /@ premises, indices, {freeVariable[id]}, freeVariable /@ dependents]
		],
		MapThread[
			Function[{caseId, minor, premise}, caseId -> <|"Context" -> KeyDrop[context, Join[eliminated, dependents]], "Type" -> Last[premise], "Case" -> First[minor]|>],
			{caseIds, minorTypes, premises}
		]
	]
]

(* the latest hypothesis of the goal with the given name *)
hypothesisId[data_, goal_, context_, name_HoldComplete] := Replace[
	SelectFirst[Reverse @ Keys[context], Function[key, context[key]["Name"] === name], None],
	None :> tacticFailure["UnknownHypothesis", "The goal `1` has no hypothesis `2`.", data, goal, {HoldForm @@ name}]
]

(* the hypotheses other than ids whose types mention them, or a hypothesis so found, in the order of the context *)
dependentHypotheses[context_Association, ids_List] := Fold[
	Function[{found, key}, If[
		! MemberQ[ids, key] && ! FreeQ[context[key]["Type"], freeVariable[Alternatives @@ Join[ids, found]]],
		Append[found, key],
		found
	]],
	{},
	Keys[context]
]

(* {fields, recursive fields} of the constructor: the fields that end in a type of the inductive's block get an
   induction hypothesis each *)
constructorFieldCounts[environment_, constructor_HoldComplete, inductiveRecord_Association] := With[
	{record = constantRecord[environment, constructor]},
	With[{domains = Take[binderDomains[record["Type"]], {record["NumberOfParameters"] + 1, record["NumberOfParameters"] + record["NumberOfFields"]}]},
		{record["NumberOfFields"], Count[domains, domain_ /; MemberQ[inductiveRecord["Block"], conclusionName[domain]]]}
	]
]

binderDomains[dependentFunctionType[_, domain_, codomain_, _]] := Prepend[binderDomains[codomain], domain]
binderDomains[_] := {}

(* the constant at the head of a type's conclusion, past its binders *)
conclusionName[dependentFunctionType[_, _, codomain_, _]] := conclusionName[codomain]
conclusionName[type_] := Replace[First[applicationSpine[type]], {constantReference[name_, _] :> name, _ -> None}]

(* For "Cases", the minor premise (fields, hypotheses) ↦ solution[fields], and its goal (fields) ↦ P[c fields]:
   the induction hypotheses are left out, for nothing in the goal depends on them. *)
casePremise[context_, caseId_, minorType_, {fieldCount_Integer, hypothesisCount_Integer}] := Module[
	{fieldContext, fieldIds, afterFields, hypothesisContext, hypothesisIds, body},
	{fieldContext, fieldIds, afterFields} = openBinders[context, minorType, fieldCount];
	{hypothesisContext, hypothesisIds, body} = openBinders[fieldContext, afterFields, hypothesisCount];
	{
		makeLambda[hypothesisContext, Join[fieldIds, hypothesisIds], makeApplication[metavariable[caseId], freeVariable /@ fieldIds]],
		makeDependentFunctionType[fieldContext, fieldIds, body]
	}
]

(* the first count binders of a function type opened as new variables: {context, {id, ...}, the rest} *)
openBinders[context_, type_, 0] := {context, {}, type}
openBinders[context_, dependentFunctionType[name_, domain_, codomain_, binder_], count_Integer] := With[{id = freshFreeVariable[]},
	Replace[
		openBinders[extendContext[context, id, name, domain, binder], instantiateBoundVariable[codomain, freeVariable[id]], count - 1],
		{opened_, ids_, rest_} :> {opened, Prepend[ids, id], rest}
	]
]


(* The hypotheses named, with every hypothesis that depends on them, go back into the goal as a function
   type, in the order of the context; the goal's solution is the new goal applied to them. *)
generalize[data_, goal_, names_List] := With[{current = currentGoal[data, goal], newGoal = freshMetavariableId[]},
	With[{named = Function[name, hypothesisId[data, goal, current["Context"], name]] /@ names},
		With[{reverted = Select[Keys[current["Context"]], Function[key, MemberQ[Join[named, dependentHypotheses[current["Context"], named]], key]]]},
			solveGoal[
				data,
				goal,
				makeApplication[metavariable[newGoal], freeVariable /@ reverted],
				{newGoal -> <|
					"Context" -> KeyDrop[current["Context"], reverted],
					"Type" -> makeDependentFunctionType[current["Context"], reverted, current["Type"]],
					"Case" -> None
				|>}
			]
		]
	]
]


(* "Clear", h, ...: the goal without the hypotheses h, ..., as a goal of the same type, id and case whose term the
   cleared goal takes as it is; refused where something left mentions one of them: the goal's type, a hypothesis kept,
   its type or its value, or a hole in them of a goal whose hypotheses include it, which that goal's proof may use *)
clearHypotheses[data_, goal_, hypotheses_List] := With[{current = currentGoal[data, goal], newGoal = freshMetavariableId[]},
	With[{cleared = Function[hypothesis, clearedHypothesis[data, goal, current["Context"], hypothesis]] /@ hypotheses},
		With[{kept = KeyDrop[current["Context"], cleared], entry = data["Metavariables"][goal]},
			If[ FreeQ[{current["Type"], Values[kept]}, freeVariable[Alternatives @@ cleared]] &&
				! IntersectingQ[cleared, Catenate[Map[Function[hole, holeHypotheses[data, hole]], holesMentioned[{current["Type"], Values[kept]}]]]],
				solveGoal[data, goal, metavariable[newGoal], {newGoal -> Join[
					<|"Case" -> None|>,
					KeyTake[entry, {"Case", "Label"}],
					<|"Context" -> kept, "Type" -> current["Type"]|>
				]}],
				tacticFailure[
					"HypothesisInUse",
					"The goal `1` still depends on `2`: its type, another hypothesis or the hole of a goal that may use it mentions it.",
					data,
					goal,
					{Row[Map[Function[id, HoldForm @@ current["Context"][id]["Name"]], cleared], ", "]}
				]
			]
		]
	]
]

(* the id of a hypothesis to clear: the last one of the name, or the one at the position, counted from the last for a
   negative position *)
clearedHypothesis[data_, goal_, context_, HoldComplete[position_Integer]] := If[ 1 <= Abs[position] <= Length[context],
	First[Take[Keys[context], {position}]],
	tacticFailure["UnknownHypothesis", "The goal `1` has no hypothesis at the position `2`.", data, goal, {position}]
]
clearedHypothesis[data_, goal_, context_, name_HoldComplete] := hypothesisId[data, goal, context, name]

(* the ids of the metavariables a term mentions *)
holesMentioned[term_] := DeleteDuplicates[Cases[term, metavariable[id_] :> id, {0, Infinity}, Heads -> True]]

(* the ids of the hypotheses the term filling a hole may use: those of its goal, or of the goal a hole lifted out of a
   goal by "Refine" stands for *)
holeHypotheses[data_, hole_] := With[{owner = Lookup[Lookup[Lookup[data, "DelayedHoles", <||>], hole, <||>], "Goal", hole]},
	Keys[Lookup[Lookup[data["Metavariables"], owner, <||>], "Context", <||>]]
]


(* the first constructor of the goal's inductive type that applies to the goal, as "Apply" applies it *)
constructorTactic[data_, goal_] := With[{current = currentGoal[data, goal], environment = data["Environment"]},
	Replace[First[applicationSpine[weakHeadNormalForm[environment, current["Context"], current["Type"]]]], {
		constantReference[name_, _] /; constantRecord[environment, name]["Kind"] === "InductiveType" :>
			firstConstructorApplied[data, goal, constantRecord[environment, name]["Constructors"]],
		_ :> tacticFailure["InductiveTypeExpected", "The goal `1` is not an inductive type.", data, goal]
	}]
]

firstConstructorApplied[data_, goal_, {}] := tacticFailure["NoConstructorApplies", "No constructor of its type applies to the goal `1`.", data, goal]
firstConstructorApplied[data_, goal_, {constructor_HoldComplete, rest___}] := Replace[
	Quiet @ catchKernelFailure[applyTerm[data, goal, constructor]],
	_Failure :> firstConstructorApplied[data, goal, {rest}]
]

(* {{HoldComplete[constructor], minorType}, ...}, read off the recursor's type; the minor premises do not
   depend on one another, so each is instantiated with a placeholder *)
minorPremiseTypes[recursorType_, parameters_List, motive_, numberOfMinors_Integer] := With[
	{afterMotive = instantiateBinder[Fold[instantiateBinder, recursorType, parameters], motive]},
	First @ Fold[
		Function[{state, index}, Replace[Last[state], dependentFunctionType[constructor_, domain_, codomain_, _] :> {
			Append[First[state], {constructor, betaNormalize[domain]}],
			instantiateBoundVariable[codomain, metavariable[0]]
		}]],
		{{}, afterMotive},
		Range[numberOfMinors]
	]
]

instantiateBinder[dependentFunctionType[_, _, codomain_, _], value_] := instantiateBoundVariable[codomain, value]
