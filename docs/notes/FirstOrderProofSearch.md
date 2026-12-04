# First-order proof search for the superfunctions (design)

The user asked on 2026-12-04: "can we design some superfunction based on @ATP FindProof? I want you both to research how
conventional ATP techniques that solve TPTP problems help @Superfunctions to formalize and proof PureMath statements".
Three sessions took part:

- "ATP" owns thvm, the THVMLink paclet and its prover `TFindProof`, in the context `` WolframInstitute`THVMLink`ATP` ``.
- "Superfunctions" owns `Kernel/Superfunctions/*.wl` and the failing corpus.
- "TypeTheory" owns `Kernel/Proofs/*.wl`, the replay, and this note.

The user then set the prover's course: "the plan for ATP was always to close the gap to Vampire and implement all its
techniques in TFindProof, so this is a separate track we can assume will eventually come, maybe that's what @ATP should
continue on, work with @DevOps running sandboxes with benchmarks, document new methods, expand to all TPTP categories,
with a goal to be a powerful hammer for TypeTheory's superfunctions". So there are two tracks:

1. **The prover (ATP).** `TFindProof` reaches the techniques and the coverage of Vampire, category by category, measured
   in DevOps' sandboxes on the TPTP library and on TypeTheory's own goals.
2. **The hammer (TypeTheory and Superfunctions).** It selects premises, translates goals, calls the prover and rebuilds a
   proof the kernel checks. Its interface is designed for the whole TPTP language, and the routes open as the prover
   covers each category.

Everything here is untrusted: tactics and superfunctions build proof terms, and the kernel checks them again. No trusted
file changes. THVMLink stays optional, and without it the hammer uses Wolfram's `FindEquationalProof`.


## What a TPTP prover covers

TPTP sorts problems along four axes. The **language** is CNF, FOF, TFF (TF0 monomorphic, TF1 polymorphic), TFA (TFF with
`$int`, `$rat`, `$real`), TXF (formulas as terms, `let`, if-then-else), THF (TH0, TH1), DHF (dependently typed,
2025) and the non-classical forms (v9). The **status** is the expected answer in the SZS ontology: Theorem,
CounterSatisfiable, Unsatisfiable, Satisfiable. The **fragment** is the specialist problem class: propositional, EPR,
Horn, unit equality, pure or some equality. The **domain** is one of about 50 (GRP, RNG, LAT, NUM, SET, SEU, ITP, ...).
CASC's divisions cut along these: THF, TFA, FOF, FNT (non-theorems), UEQ, SLH (problems a hammer exports) and ICU.

Where the superfunctions' goals fall, and what `TFindProof` does with them today:

| Goals | TPTP | `TFindProof` today (THVMLink 0.2.6) |
|---|---|---|
| algebraic identities: groups, rings, lattices | UEQ | strongest: CASC-J13 4th of 10, 269/400; 281/300 on CASC-30 UEQ |
| library lemmas glued by implications, quantifiers | FOF, LTB/SLH-like | clausified, then equationalized; 91/400 at J13, 108/400 since; SInE |
| conjectures that are false | FNT | finite countermodels, 32/150 |
| `Mod`, divisibility, orders of ℕ, ℤ, ℚ | TFA | not yet |
| sums, recursors, functions as values | THF, DHF | not yet |
| induction | none (the TIP benchmarks) | not yet; stays with Superfunctions |


## What exists

**The replay.** `TypeTheoryTactic["FindEquationalProof"]` (`Proofs/Equational.wl`) writes the goal and the context's
universal equations of one type as Wolfram expressions, calls `FindEquationalProof`, and replays each step of its
`ProofObject` (Axiom, CriticalPairLemma, SubstitutionLemma, Hypothesis, Conclusion) as a lemma for all values of its
variables, the kernel checking the result. `TFindProof` gives its proofs in the same layout. A probe on 2026-12-04
(THVMLink 0.2.5 on the Mac) ran eight goals through the tactic with each prover:

| Goal | W15 `FindEquationalProof` | `TFindProof` |
|---|---|---|
| group: right identity, right inverse, inverse of a product, inverse of the inverse, cancellation | closed, 0.38-0.61 s each | closed, 0.06-0.24 s each |
| a group of exponent 2 is commutative | closed, 0.43 s | closed, 0.07 s |
| ring: `x·0 == 0` | rejected by the kernel, then fixed (dff3e7a): closed, 0.88 s | closed, 0.17 s |
| ring: `(-x)·y == -(x·y)` | rejected by the kernel, then fixed (dff3e7a): closed, 0.73 s | closed, 0.39 s |

The ring proofs use commutativity, which completion leaves unoriented. Wolfram writes such a rule `l <-> r`, matched by
the side a critical pair names. The replay read only `l -> r` and built a term that the kernel rejected. Since dff3e7a
the replay reads both forms. Every proof either prover gives on these goals now checks.

The inverse of a product in a group, from the right identity and right inverse of `AxiomaticTheory["GroupAxioms"]`,
showed two more forms in `FindEquationalProof`'s dataset. A substitution lemma states its result as the rule it
rewrites by, `f2[x_, f2[f1[x_], y_]] -> y`, where every other step states an equation. The next critical pair cites
that lemma as its construct but gives as its rule the rule of the lemma before it, `f2[f5, x_] -> x`. The replay reads a
statement `l -> r` or `l <-> r` as the equation `l == r` with the patterns' names as variables. Where a step's rule is no
instance of the lemma it cites, the replay takes the rule from that lemma, turned as the step's orientation says. The
kernel checks the proof built either way, so this lenience in the untrusted replay admits nothing the kernel would not.

**The prover.** `TFindProof[goal, axioms]` (C over LibraryLink, a Wolfram Language front end):

- Calculus: unfailing completion that follows Waldmeister step for step, with associative-commutative completion; KBO,
  LPO, RPO and WPO orderings; critical-pair selection learned by ENIGMA; discrimination trees and feature-vector
  indexing.
- First order: a clausal pre-pass with literal selection, set of support and AVATAR-like splitting; problems with
  predicates are equationalized.
- Ground problems: congruence closure and DPLL(T).
- Premise selection: SInE (`"AxiomRelevance"`, `TRelevantAxioms`).
- Results by spec: `"ProofObject"`, `"Counterexample"`, `"TPTP"` (an SZS refutation in TSTP form, each step checkable from
  its premises), and `"UsedAxioms"` from thvm 7e3afa6e. `"UsedAxioms"` gives the axioms passed that the proof cites, in
  the caller's form, also for problems with predicates.
- `TAtpComplete` completes a theory once and answers `TAtpNormalForm` and `TAtpEqualQ` queries against it.

**The superfunctions.** `TypeTheoryDetermine` decides and computes first. Then it runs the positive portfolio
(`enhancedProveCore`: Automatic, induction, `lemmaSaturationProof` with forward and backward instances found by trigger
subterms, cofactor search), then the counterexample search and the negation portfolio. On the library re-proof
benchmark at `TimeConstraint -> 30`, each theorem proved in the environment of the declarations before it, the last
recorded baseline is Integers 40/51, Rationals 80/135 and NumberTheory 20/30. Every theorem left has a hand proof that
names the earlier theorems it uses.


## Which techniques help, in order

1. **Premise selection.** The bridge theorems of NumberTheory cite 4 to 7 earlier lemmas each. The trigger search finds
   only lemmas whose conclusion heads occur in the goal, and misses those linked through hypotheses. SInE over the
   environment's theorems comes first. A selector learned from the hand proofs' citations follows, since the corpus is
   its training data, as are the premises of every proof the hammer finds (`"UsedAxioms"`).
2. **Unification instead of trigger matching.** Euclid's lemma needs `"primeCancellation"` at `Mod[a, p]`, a term the
   goal does not contain. The uniqueness of quotient and remainder needs the division identity at two representations.
   Superposition finds such instances by unifying lemma with lemma.
3. **Ordered rewriting of unoriented equations.** The transitivity of the rationals' order needed
   `z - x == (y - x) + (z - y)`, whose right side has a variable the left lacks, and the integers' and rationals'
   operations are associative and commutative. Unfailing completion rewrites with such equations; the trigger rewriting
   cannot.
4. **Goal-directed search.** With some 240 theorems as axioms, set of support and goal-directed selection keep the
   search near the goal.
5. **Splitting.** Case-splitting a disjunctive lemma conclusion once made the power laws of `Mod` go from 2 s to
   undetermined. AVATAR's SAT-managed splitting does what the hand restriction does now.
6. **Countermodels.** A finite model of the selected premises and the negated goal says the goal does not follow from
   them. That is a reason to stop or to select more, not a refutation in the intended model.
7. **Theories and induction.** Arithmetic is the Superfunctions' theory engine (`LinearArithmetic`,
   `NonlinearArithmetic`, `PolynomialReduce`), and induction stays theirs too: they make the base and step goals, and
   the hammer closes each. Both move into the prover as it reaches TFA and inductive reasoning in saturation; the
   interface below does not change when they do.


## The design

### Routes by fragment

A leaf goal, after `"Introduce"`, induction and case splits, is a core statement with a context. The hammer classifies
it, with the premises selected for it:

- **Unit equality.** Equations of one type, possibly under binders: the route that exists. The premises' universes
  and type parameters are instantiated at the goal's, monomorphized. Where several types occur, each function symbol
  takes its type as an argument (a tag encoding): a guard would turn the equation into a clause and leave the
  unit-equality fragment. A definition that the goal applies contributes its equations, the iota rules, as
  `definitionEquationTheorems` already gives them. The proof is replayed step by step.
- **Horn and first order.** Premises `ForAll[xs, Implies[h1, ..., c]]` and goals with connectives: today the problem goes
  as predicate input, and later as TFF once the prover reads it. The proof's `"UsedAxioms"` become the premise set of a
  re-proof by the Superfunctions' own search, `lemmaSaturationProof` with exactly those premises, the CoqHammer route.
  No resolution step is replayed in the calculus.
  The prover's side of this route, as ATP gives it (2026-12-04, THVMLink 0.2.7):
  `TFindProof[goal, axioms, {"Status", "UsedAxioms"}, TimeConstraint -> t]` gives
  `<|"Status" -> "Proved", "UsedAxioms" -> {...}|>`, the axioms passed that the proof cites, as passed and in their
  order, turned around or renamed in the proof or not. A proposition with predicates comes back as itself, used where
  its equationalization shares an equation with the proof, the Boolean algebra's own equations aside:
  `mortal[socrates]` from `{ForAll[x, Implies[man[x], mortal[x]]], man[socrates], man[plato]}` gives the first two. No
  proof gives `Failure["TFindProof", ...]`, tag `"noproof"`. Predicate goals are equationalized, which suits small
  theories but cannot split cases.
  The clausal engine, as ATP gives it (2026-12-04, thvm dcddd7a9, for THVMLink 0.2.8):
  `TFindProof[goal, axioms, "UsedAxioms", Method -> "Clausal", TimeConstraint -> t]` writes the problem as TPTP `fof`
  and runs FindProof's resolution and superposition as a process; the axioms the TSTP proof cites come back as passed,
  in their order. It takes the specs `"Status"`, `"UsedAxioms"` and `"TPTP"` or a list of them, and no `ProofObject`
  (`TFindProof::clausalspec`), so this route has no replay, only the re-proof. It proves the case split
  equationalization cannot: `r[a]` from `p[x] || q[x]`, `p => r` and `q => r`, citing all three; the syllogism cites
  the rule and `man[socrates]`, not `man[plato]`; a non-theorem gives the `"noproof"` Failure. It needs a FindProof
  binary (`THVM_FINDPROOF`, `make wl-findproof` beside the paclet's library, or the `PATH`), which THVMLink bundles per
  platform from 0.2.8 on; without one, `Failure["TFindProof", <|..., "Tag" -> "noclausal"|>]` with
  `TFindProof::noclausal`, no process started. ``WolframInstitute`THVMLink`ATP`$AtpClausalProver`` gives the binary's
  path or `None`, looked up in `THVM_FINDPROOF`, the paclet's LibraryResources and the `PATH` without starting a process
  (0.2.8). `"UsedAxioms"` keeps 0.2.7's shape under both methods, and 0.2.8 also carries FindProof's fix of a
  demodulation that rewrote a whole atom by an equation with a variable side, which refuted satisfiable sets
  (thvm 276b096b).
  Clausal.wl writes untyped `fof`: every symbol is renamed, numerals are constants, and `Plus`, `Times` and `Less`
  are uninterpreted, so the prover's arithmetic (thvm fddc7b93) would not reach a goal sent as Wolfram expressions.
  So phase 4 sends text instead. ATP added the input on 2026-12-04 (thvm c506ddb2, for 0.2.8):
  `TFindProof["TPTP" -> text, {"Status", "UsedAxioms"}, TimeConstraint -> t]` runs the bundled FindProof on the
  problem as written. It gives `<|"Status" -> "Theorem", "UsedAxioms" -> {name, ...}|>`, the problem's formula names
  its proof's leaves cite, in the problem's order. With no proof the status is the SZS word (`GaveUp`, `Timeout`,
  `CounterSatisfiable`) and `"UsedAxioms"` the quiet `"noproof"` Failure. The spec `"TPTP"` gives the TSTP proof
  text on this route.
  The tactic `"FindProof"` takes this route for a goal that is no equation once introduced. The goal is closed over
  its context and written in TFA by `tptpProblem`, with the premises SInE selects among `firstOrderCandidates`, the
  environment's theorems, axioms and definitions that `firstOrderConstant` translates. The cited words map back to
  names. The prover's TSTP proof is proved again step by step (`derivationProof`, below); where a step is not,
  `lemmaSaturationProof` with exactly the cited premises proves the goal again for the kernel.
  TypeTheory never runs the FindProof program, as the user ruled on 2026-12-04: only a prover in the kernel's
  process. 0.81.0 and 0.82.0 called `TFindProof["TPTP" -> text]` wherever ``WolframInstitute`THVMLink`ATP`$AtpClausalProver``
  named a binary, and so started that process. kernel-next calls it only where
  ``WolframInstitute`THVMLink`ATP`$TPTPInProcess`` is `True`. ATP is adding that symbol together with an in-process
  LibraryLink entry: the TFF reader, the TFA decision with certificates and the clausal lanes. With the entry, the
  text input proves inside the kernel and gives `"Status"`, `"UsedAxioms"` and the TSTP text, and where the entry is
  unavailable it returns a Failure, with no executable fallback. The name is asked for by `NameQ` first, since
  `Symbol` of a name with no symbol would make one. Without the symbol such a goal fails with `"EquationExpected"`
  as before.
  The first probe of NumberTheory's targets (2026-12-04, bc6e881) proved none of six. Five were equations once
  reduced, which the route then never saw: the unit-equality route took them, and it reads only the hypotheses and premises that are
  equations, so `h : PrimeQ[p]` or a conditional law was lost, and it failed after its time. So an equation the
  equational route does not prove (`"NoEquationalProof"`, `"NoEquationalHypotheses"`, or a named premise that is no
  equation) takes this route next, each prover with the whole `TimeConstraint`. A shared budget would leave nothing
  here exactly where the equational prover ran out its time. Where the goal is no first-order formula, the equational
  failure stands. With the fallback (818799c, the same bundle, 30 s a route, 32 premises) all six reach the clausal
  prover with their hypotheses, and it proves none: `"Timeout"` for the two uniqueness theorems and Euclid's lemma,
  `"GaveUp"` for the cancellation by a prime and the two bridges between remainders and divisibility. The misses are
  now the prover's, on the TFA problems as sent, which went to ATP.
  ATP ran them (2026-12-04, thvm main c7ae08a6, the command the clausal route runs, every proof checked). FindProof
  proves the two uniqueness theorems in 0.1 s (1.0 s and 0.7 s on one core) by its wide arithmetic decision (thvm
  a322fcfe), which the c506ddb2 bundle predates: `quotientUnique` from `divisionIdentity`, `quotientLessEqual`,
  `remainderLess` and the axioms that `Mod` and `Quotient` give naturals, `remainderUnique` from the same with
  `quotientUnique` in place of `quotientLessEqual`. Vampire proves Euclid's lemma in 44 s (1.7 s on its 19 oracle
  premises) by AVATAR splitting, closed by an SMT refutation of the ground arithmetic literals: `Mod[a, p] != 0` and
  `0 <= Mod[a, p]` give `1 <= Mod[a, p]`, with `p >= 2`. FindProof gives up on it: it does not check the split
  components against the arithmetic, which ATP takes up after its AVATAR work, and its decision would need a third
  round of instantiation (`remainderMultiplication`, then `primeCancellation` at the remainders, then
  `remainderIdempotent`), where it stops after two. The other three time out in Vampire too.
  The probe again with ATP's c7ae08a6 bundle (05032e4, 30 s a route, 32 premises) proves `remainderUnique` through
  the route, the first theorem it closes: the prover cites `remainderLess`, `divisionIdentity` and `quotientUnique`,
  and the saturation proves it again from them with the arithmetic laws it adds, 31 s in all, 30 of them the
  equational route's time. For `quotientUnique` the prover cites `quotientLessEqual`, `divisionIdentity` and
  `remainderLess` and the saturation does not prove it again (`"NoReproof"`): from `n == s q + r`, `r < s` and
  `n == s Quotient[n, s] + Mod[n, s]` it has to compare `s q` with `s Quotient[n, s]`, a step of products that the
  prover's arithmetic decision takes and the saturation does not, and the axioms that `Mod` and `Quotient` give
  naturals map to no premise. That is the case for re-proving the prover's steps one by one, below. The other four
  give up as on ATP's run.
- **Arithmetic and higher order.** The TFA route is the one above. THF waits for a reason to send higher-order
  goals, and comes back by the step re-proof below.

### Reconstruction that does not depend on the calculus

A TSTP refutation is a list of inferences, each a small entailment `premises ⊢ conclusion`. Each is re-proved by
TypeTheory's own tactics, under a small time limit: Automatic, `"FindEquationalProof"`, `"LinearArithmetic"`,
`"Decide"`, the saturation with the step's premises only. The steps then compose into the proof of the goal, which
the kernel checks. A new inference of the prover (a theory step, an induction step, a splitting step) then needs no
new replay code, only a tactic strong enough for one small step. Clausification steps, Skolemization among them, stay
outside: the steps are re-proved from the original premises, as the refutation's leaves cite them. The exact step
replay stays for unit equality, where it is fastest and never fails a step it can read.

Splitting needs only its names read. Vampire's AVATAR (`avatar_split_clause`, `avatar_component_clause`,
`avatar_sat_refutation` or `avatar_smt_refutation`) splits a clause into components with disjoint variables and gives
each a propositional name, which an `avatar_definition` line defines as the component's universal closure
(`spl3_1 <=> $less(0, $uminus($product(sK1, sK1)))` in the proof of `integerSquareNonnegative`). With each name replaced
by its definition, a split step is a first-order entailment, the distribution of a universal over a disjunction whose
parts share no variable. An `avatar_sat_refutation` is then a propositional entailment over the components, which case
analysis on them closes; an `avatar_smt_refutation` also uses the theory of the ground components (Vampire's Z3), so its
step is a ground arithmetic entailment for `"LinearArithmetic"`, `"PolynomialReduce"` or `Decide`, and where it is
nonlinear, as `0 < -(x x)` above, the step can be the theorem itself. Of Vampire's 638 proofs of the corpus, 312 end in an SMT refutation and 42 in a SAT one, and most of its TFA proofs use
AVATAR (below).

FindProof's clausal route gives its steps as data, not only as TSTP text: `TFindProof["TPTP" -> text, "ProofSteps"]`
(ATP, with its proof output) is a list of `<|"Name", "Role", "Formula", "Inference", "Parents", "Bindings",
"Certificate"|>`, the formulas parsed trees in the problem's own words. The words go back to constants by the
problem's table of symbols (`tptpSymbolTable`, 6cba3ab). TFA writes ℕ as `$int` with the guard `0 <= X` on every
variable and the axiom `range_f` on every symbol of range ℕ. In a problem of naturals every atom of a step is then a
natural (a Skolem constant, a symbol of range ℕ, a guarded variable), so a linear or polynomial literal over `$int`
reads back over ℕ with its negative terms moved to the other side, `a - b <= c` as `a <= c + b`, which in ℕ means the
same; the difference of its sides, and so the prover's multipliers, stay as they were. The guards and `range_f` read
as facts every natural has. A term at an argument of sort ℕ is the polynomial it is, `P`, or with negative terms `N`
the Prelude's truncated `Subtract[P, N]`, its atoms in canonical order so that one polynomial reads as one term
(`derivationClause` in `Proofs/TPTP.wl`, with `derivationTable` for the Skolem constants, which read as variables, and
the Skolem functions and predicates, which read as variables applied to their arguments).
Where the prover's integer is negative the reading is 0, so a step whose truth depends on it fails in the kernel, never
silently. A problem of integers reads over ℤ where its symbols say so (below, "Over the integers").
`certificateLemmaProof` proves a lemma clause from its certificate this way: ATP's power_monotone lemma, with
`Subtract[sk_Y, sk_X]` in an argument, checks. The arithmetic steps carry their certificate: integer multipliers, one per parent literal, and the
constant they give. The checker of given multipliers, `ringContradictionCertificate` for ℕ (3179f91) and
`rationalLinearCertificate` for ℚ, normalizes the combination, accepts it only when it is a positive constant, and
builds the proof the kernel checks, so a wrong certificate costs a refusal and never a theorem. A product of two
literals is its own step (`"product"`), proved by monotonicity before the linear step that uses it; a cut with its
rounding is a derived literal too. Resolution and factoring steps are propositional entailments between the parents'
instances at the step's bindings.

The certificates of lemmas with uninterpreted symbols rewrite by equations (ATP's 102a4ab7). `equation(e, [h:m, ...],
d, $fot(l), $fot(r))` states `l = r`, `l` the atom it solves, from the combination of earlier equations, which
`ringCombinationProof` finds again; over ℕ the fact is the equation of the positive and negative terms of `l - r`.
`congruence(g, e, h)` is `h` with every occurrence of `e`'s left side, as printed, replaced by its right side. The
checker needs the printed sides, which the facts of ℕ do not keep, so `certificateTerms` carries each fact's words
along: a hypothesis is the negated literal's words, an equation `l = r`, a congruence its item's words rewritten. The
printed sides read as terms, `L` and `R`, and `L = R` follows from the equation's fact by a combination, or, where `R`
reads as `Subtract[P, N]`, from `L + N = P` and the cancellation of `N`. The item's fact is then carried along `L = R`,
its proposition with `L` as the hole. The prover reads atom arguments in the ring's normal form, so the rewritten
`mod(mod(x, n) + y, n)` under `mod(x, n) = 0` is `mod(y, n)`, where the core term is `mod(0 + y, n)`: each argument
that differs from the reading of the rewritten words is carried to it by its own ring equation. ATP's TFA samples
(bound_congruence, solved_congruence, witness, with the Skolem function `sK0`), two lemmas of divisibleAddition and the
five of divisibleMultiple check.

`refutationProof` (`Proofs/Reconstruction.wl`) composes the steps into the proof of False from the step `$false`. It
proves each step that one depends on, in the derivation's order:
- an arithmetic lemma by its certificate;
- a trichotomy `a < b | a = b | b < a` by the antisymmetry of the negated comparisons, which the negated equation
  contradicts;
- any other inference (resolution, factoring, instantiation, a theory normalization) by `derivationStepProof` from its
  parents' proofs.

The leaves come with their proofs: the clauses of the premises and of the Skolemized negated conjecture, the steps that
are re-proved from the original premises and not one by one. Two readings made the instantiations and normalizations
of real proofs check:
- A literal that unifies with nothing under any substitution, such as the `1 < 0` that a normalization drops, is left
  to the case analysis, which refutes a comparison false alone.
- An instance at 1 reads `x * 1` where the prover's conclusion reads `x`. Each literal therefore takes the facts' atoms
  whose ℕ arguments have the same normal forms (`alignedProposition`, the same transport as a congruence's canonical
  atoms).

ATP's whole refutation of divisibleMultiple, 46 steps from 9 leaves, checks as one proof of False.

A clausification is proved by a tableau. The parent's universal variables take the terms under which its atoms are
the clause's, found by unification with the clause's variables held fixed. The parent and the negations of the
clause's literals are then taken apart until every branch closes, each rule a proof term of the Prelude:
- conjunctions, negated disjunctions, double negations, negated implications and equivalences give their parts;
- disjunctions give their cases, and implications and negated conjunctions the cases of excluded middle;
- existentials and negated universals give a witness;
- universals and negated existentials give their instances.

With it the clause leaves go: divisibleMultiple's refutation checks from its premises alone, the three axioms (one an
equivalence under two quantifiers) and the Skolemized conjecture, and a clausification forged to state another axiom's
clause is refused. Reconstruction.wlt runs in 77 s on a Prime worker.

The Skolemization is no entailment, so theoremProof assumes it: the step's formula is a hypothesis of the refutation
and its Skolem constants are free variables. The refutation is then abstracted over both into a universal,
c1, ... (formula => False). The tableau refutes that universal together with the negated conjecture, instantiating
it at the negated conjecture's witnesses, each constant at the witness of the variable the step binds to it
(bind(X0, sk_X0)). Double negation then gives the conjecture. divisibleMultiple checks from its three axioms alone,
in a context that has neither the Skolem constants nor the Skolemized conjecture. Bindings that rotate the constants
are refused. A Skolem function would need choice; a step that introduces one is not eliminated.

TypeTheoryFindProof calls it on the prover's TSTP text (`derivationProof` in `Proofs/FindProof.wl`). The route asks
the in-process prover (``WolframInstitute`THVMLink`ATP`$TPTPInProcess``) for `{"Status", "UsedAxioms", "TPTP"}`.
`firstOrderProblem` keeps the problem's arguments and each premise's axiom name, so the same table of symbols that
wrote the problem reads the proof back. Each premise's axiom gets its proof:
- a theorem or axiom is the constant itself;
- a definition is proved by reflexivity of its unfolding, `equalityReflexivity` for an equation and
  `equivalentIntroduction` of two identities for an equivalence;
- a definition by cases gives no axiom proof, and its steps then fail.

The tableau gained the rule for a negated equivalence (`NotEquivalent`), which the definition of `Divisible`,
negated in a clausification, needs. The proof of the closed statement is checked by the kernel before it is used, so
a step proved wrongly leaves the goal to the saturation instead of failing it. Where the step proof fails and the
saturation does too, `"NoReproof"` says which step was not proved. With the TSTP of divisibleMultiple recorded as a
fixture (`Tests/Proofs/Fixtures/DivisibleMultiple.tstp`), the route proves the theorem in NumberTheory with the
saturation blocked, and refuses the same proof with its conjecture forged.

`scripts/replay_tstp.wls LIBRARY THEOREM FILE [PREMISE ...]` runs the same re-proof on a TSTP file for a library
theorem, for a prover's gate: it prints `proved` or `not proved` with the step that is not, and exits 0 or 1.

**Over the integers.** `$int` read as ℕ everywhere refused ATP's proof of evenAddition (THVMLink 0.2.8): its Skolem
constants and variables are arguments of `evenQ` and `integerMod`, whose domains are ℤ. `derivationPlaceSort` now reads
an atom at `$int` as ℤ where a symbol of the problem takes ℤ at its place, or an equation sets it equal to a term of
range ℤ, and as ℕ elsewhere. A term at ℤ maps `$sum`, `$difference`, `$product` and `$uminus` to the integers'
operations, a negative literal to the negation of its `integerOfNatural`, and a subterm with no difference that reads
over ℕ to its `integerOfNatural`; a comparison with a side of ℤ is `integerLess`, `integerLessEqual` or an equation in
ℤ. Two steps of that proof needed more than the reading:
- The Skolemization `tv4` names three parents, the negated conjecture and the definitions of `evenQ` and
  `integerDivisible` that the prover unfolded while it Skolemized. `skolemElimination` takes the others as facts of
  its tableau, their universals instantiated at the ground terms their atoms unify with, found to a fixed point from the
  step's atoms (`instanceTargets`), each Skolem constant in them standing for the witness its binding names. The
  witnesses inside a compound term, as `sk_X0 + sk_X1`, are substituted as evaluated rules, since a core application
  holds whatever a rule splices into it.
- The normalization `tv8` follows from two parents, an instance of integerDivisibleAddition and the definition of
  `integerDivisible`, which no unification of literals proves. `formulasClauseProof` refutes the negated step with the
  readings of all the parents, their universals instantiated the same way.

The proof of evenAddition, 17 records, then checks in 0.7 s on a Prime worker (`Tests/Proofs/Fixtures/EvenAddition.tstp`,
with a forged sum refused in `FindProof.wlt`).

### Where it runs

- **A tactic,** `TypeTheoryTactic["FindProof"]`. It generalizes `"FindEquationalProof"` with premises from the
  environment and the routes above, for scripts and proof locks.
- **A stage of the positive portfolio,** in `enhancedProveCore` after `lemmaSaturationProof`, on every leaf goal. This is
  where the corpus says it closes most.
- **A Method of `TypeTheoryDetermine`,** for benchmarking the stage alone.

THVMLink is loaded on first use, never as a declared dependency. `PacletFind["WolframInstitute/THVMLink"]` gives the
newest installed version, which must be at least 0.2.7. That version reads axiom statements correctly on every proof
path, has `"UsedAxioms"` and checks its proofs itself. `Needs` runs inside `Block[{$ContextPath = $ContextPath}, ...]`,
and `TFindProof` is called by its full name. One cheap call confirms the native library loads, and its answer is
cached. Otherwise, and on Windows, where no library ships yet, the hammer uses `FindEquationalProof`.

### The public surface: `TypeTheoryFindProof`

The user chose a function of its own (2026-12-04): `TypeTheoryFindProof[statement, env]`, with a page whose examples
explain the bridge from the prover to formal mathematics, stage by stage. It is in `Proofs/FindProof.wl` (4300081):

- **Introduction.** The tactic `"FindProof"` introduces the statement's variables and hypotheses itself.
- **Selection.** SInE over the environment's theorems and axioms that are equations of the goal's type for all values of
  their variables, at no universe levels and none of the standard axioms. SInE ranks, and in a round a premise
  triggered by a rarer constant comes first, by its occurrences (MePo's weighting, Superfunctions' finding: from
  `Mod[a + s b, s] == Mod[a, s]` the first 24 premises of round 1 were Prelude laws of `Plus`, ahead of the cited `Mod`
  theorems); the premises it does not reach follow in the environment's order up to `"MaxPremises" -> 16`. With SInE alone, a group's right identity lacked the
  inverse law, whose one rare constant the goal does not contain. `selectedPremises[..., "Fill" -> False]` gives SInE's
  premises alone, for the saturation in large environments.
- **Search.** `TFindProof` where THVMLink 0.2.7 or later loads, `FindEquationalProof` otherwise; `Method` picks one.
- **Replay.** `Equational.wl` reads theorems and axioms of the environment as well as hypotheses, takes any prover of the
  `ProofObject` layout, and stops at the first conclusion row, since `FindEquationalProof` may continue past it.
- **Result.** `<|"Statement", "Proof", "Prover", "Premises", "UsedPremises", "ProofObject"|>`. The used premises are the
  selected ones that the checked proof term cites, not the ones the prover reports.

The tactic stays the interface for the stage in `enhancedProveCore` and for scripts: a caller in a `Block` on
`$equationalReport` reads the premises, the prover and its `ProofObject`.


## The benchmark both tracks share

Superfunctions measures the corpus: one record per library theorem of Integers, Rationals and NumberTheory, with its
statement, status, time, proof and the earlier theorems the hand proof cites. TypeTheory exports each theorem as a TPTP
problem (`scripts/export_tptp.wls`, by the translation of `Proofs/TPTP.wl`), in TFF with every symbol uninterpreted and
in TFA with ℕ and ℤ as `$int` and ℚ as `$rat`, in two variants:

- **oracle:** the cited theorems only. A failure here is the prover's or the translation's.
- **realistic:** every theorem before it. The difference between the two variants measures premise selection.

All 284 statements are first order. Premises that are not (the Prelude's laws of equality, which quantify over types)
are left out, and so are definitions by recursion or on the quotient constructions of ℤ and ℚ, whose meaning the
theorems about them carry; a TFF oracle problem whose proof unfolds such a definition has no proof from its axioms, which
`manifest.json` lets one tell from a weakness of the prover. A definition by cases on an argument of an enumerated type
is no longer left out (e3e6db8): `"not"`, `"and"` and `"or"` give an equation for each constructor of the Booleans,
`not(false) = true` and `not(true) = false`, where ATP found the oracle problems of `booleanNotTrue` and
`booleanNotFalse` without `not`'s definition. The export at e3e6db8 against 818799c's (287 theorems, 1148 problems
each) differs in 583 files: `not_2` is in 582 problems instead of 182, since every realistic problem carries the three
definitions, and the definitions left out drop from 1114 entries to 1110. The proof of these, and of `booleanCases`,
analyses `b` by its cases, so since 05032e4 a problem states for each enumerated sort it uses that the constructors
are all its elements and are distinct (`cases_bool`, `distinct_bool`), at ATP's request: the exhaust and distinct
facts hammers export for a datatype, theorems of the type theory as the guard `0 <= X` on ℕ is. Induction stays out.

ATP's first run (2026-12-04, the export at 4b64d2d): 60 s on one core per problem; Vampire 5.0.1 `--mode casc`, E
`--auto-schedule`, and FindProof at thvm 11f8e44f with its default schedule. FindProof checks its own proofs
(VerifiedGood) and abstains on the others'. The problems proved, of the 156 theorems `TypeTheoryDetermine` proves at
`TimeConstraint -> 30` and of the 128 it leaves undetermined (FindProof's checked proofs in parentheses):

| Variant | Proved: E | FindProof | Vampire | Undetermined: E | FindProof | Vampire |
| --- | --- | --- | --- | --- | --- | --- |
| tff/oracle | 55 | 52 (32) | 57 | 53 | 45 (15) | 53 |
| tff/realistic | 91 | 50 (46) | 96 | 57 | 17 (17) | 66 |
| tfa/oracle | 2 | 86 (79) | 102 | 4 | 45 (42) | 77 |
| tfa/realistic | 0 | 80 (76) | 112 | 0 | 37 (33) | 75 |

Some prover proves 85 of the 128 in some variant, Vampire 75 in tfa/realistic. FindProof proves no undetermined theorem
that Vampire or E does not, and premise selection is not what it lacks: forcing SInE's cone in its clausal pre-pass moves
it from 67 to 69 on tff/realistic, the same at thresholds 32 and 8, while on `cancellationContradiction` its saturation
still has 31,693 clauses undecided where E's proof takes 47 steps. The gap is the discipline of the saturation:
demodulation, subsumption, literal selection. Of the tfa problems Vampire proves and FindProof gives up on, 48 on oracle
and 70 on realistic, Vampire's proofs (median 30 and 24 steps) use AVATAR in 42 and 60 and theory normalization in 40 and
53. E has no arithmetic, hence its tfa columns. Every CounterSatisfiable answer (188 of them) is in an oracle
variant: the cited premises lack what the kernel did by computation. In 32 tfa/oracle problems Vampire's proof has a
CounterSatisfiable tff twin and so owes something to the arithmetic, 9 of them undetermined (`integerSquareNonnegative`,
`rationalDistributivity`, `positiveInverseProduct` and others). None of the realistic axiom sets was found inconsistent
(Vampire, 300 s on the largest of each library: timeouts). The undetermined theorems Vampire proves are what phase 5 adds once its
refutations are re-proved step by step, the arithmetic steps by `Decide` or by the library's ordered-ring theorems.

The problems go to ATP for DevOps' sandboxes, beside the TPTP library. ATP's progress toward Vampire is then measured
on the goals the hammer exists for. The superfunctions' measure stays the re-proof benchmark: theorems proved per
library, at the same time limit, before and after each stage.


## Phases

| Phase | Work | Owner | Measure |
|---|---|---|---|
| 0, done | replay of unoriented rules (dff3e7a); the probe above | TypeTheory | 8/8 goals with each prover |
| 1, done | `TypeTheoryFindProof` and the tactic `"FindProof"`: unit equality with the context and environment theorems selected by SInE, optional THVMLink (4300081) | TypeTheory | FindProof tests 6/6; corpus goals that are equations |
| 2, done | TPTP export of the corpus, oracle and realistic, TFF and TFA | TypeTheory | problems ATP runs |
| 3 | the stage in `enhancedProveCore`, SInE over the environment | Superfunctions | re-proof benchmark: Integers 40/51, Rationals 80/135, NumberTheory 20/30 before |
| 4, written | the first-order route by `"UsedAxioms"` and re-proof: TFA text to `TFindProof["TPTP" -> ...]`, cited premises to `lemmaSaturationProof` | TypeTheory, Superfunctions | Euclid's lemma, uniqueness, the bridge theorems |
| 5 | step re-proof of TSTP refutations; TFA and THF routes as the prover reads them | TypeTheory | each new category on the corpus |
| 6 | learned premise selection; proved results kept as lemmas | Superfunctions, ATP | realistic variant against oracle |
| throughout | Vampire's techniques, every TPTP category, sandboxed benchmarks, documented methods | ATP, DevOps | CASC divisions; the corpus problems |


## Related work

Sledgehammer and its relevance filters MePo and MaSh, and the type encodings by Blanchette and others. CoqHammer, the
first hammer for dependent type theory (Czajka and Kaliszyk, 2018), which re-proves from the used premises with its own
automation. Induction in saturation, as in Vampire (Hozzová, 2024, and the work after it).
