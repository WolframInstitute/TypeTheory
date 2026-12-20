---
Template: TechNote
Name: MathematicsAcrossFoundations
Title: 27. Mathematics Across Foundations
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/MathematicsAcrossFoundations
Keywords: [foundations, reverse mathematics, independence, intuitionistic logic, constructive analysis, intermediate value theorem, prime ideals, axiom of choice, determinacy, Goodstein sequences, proof irrelevance, univalence]
RelatedGuides: [TypeTheory]
RelatedTutorials: [Foundations, LogicsInsideTypeTheory, ThePrelude, HomotopyTypeTheory, CubicalTypeTheory, ZermeloFraenkelSetTheory, RulesOfInference]
---

Suppose the temperature along a wire varies continuously, from below zero at the left end to above zero at the right. Can you find a point where it is zero?

A classical analyst says yes. An engineer asks how close to zero is good enough. A constructive analyst asks what data describe the temperature and whether a whole stretch of wire could be at zero. A logician asks whether one procedure must handle every possible wire. Each question leads to a different theorem.

Here is a second surprise. A textbook proves that a ring has a prime ideal by choosing a maximal ideal. In the usual formalization for countable rings, the second object takes **strictly stronger assumptions** to obtain. Asking only for a prime ideal avoids the stronger assumption.

These 80 examples compare proofs, countermodels and independence results. The evaluated cells check selected claims and illustrate constructions. The remaining examples are drawn from the literature and suggest future formalizations. For the rules behind the comparisons, see [Foundations](paclet:WolframInstitute/TypeTheory/tutorial/Foundations).

**Three ways in**

- For an elementary first reading, follow the wire, the graph coloring puzzle, the two geometries and the growing number game (09, 15, 62–63 and 71).
- For a comparison within one subject, follow the pairs *prime versus maximal*, *a perfect subset versus the entire perfect kernel*, or *open games versus arbitrary games*.
- For a formalization project, start with the two-world model and the finite branching argument. Each has a small piece that can be checked independently.

## 1. What would count as showing the difference?

Imagine a proof of a statement $S$ that invokes choice. Removing choice from the library makes the proof fail. We have learned something about **the proof**. To learn something about **the statement**, we need more evidence.

| Evidence | What it establishes |
|---|---|
| A proof of $S$ in $T$ | The rules and assumptions of $T$ suffice. |
| Proofs of $S$ in $T$ and of $\neg S$ in $U$ | The two theories give opposite answers to the corresponding question. If $U$ is consistent, it cannot also prove $S$. |
| A model of $U$ where $S$ fails | Soundness rules out a proof of $S$ in $U$. Another model of $U$ may satisfy it. |
| Models of $U+S$ and $U+\neg S$ | Independence from $U$, relative to the assumptions used to construct the models. |
| A proof that $S$ implies a stronger principle over a weak base | A *reversal*. If the weak base cannot prove that principle, it cannot prove $S$ either. |
| A failed tactic, missing declaration or list of axioms used | A useful diagnostic. None establishes unprovability. |

When two systems use different languages, first write down the translation. A proof that a solution exists, an algorithm returning one and a single algorithm that works **uniformly** from a description of the input are three different demands.

### 01 · Is it already true or already false?

**Classical versus intuitionistic logic.** Classical logic proves $P\lor\neg P$. To see why intuitionistic propositional logic cannot, draw two stages of knowledge.

| Stage | What we know about $P$ | Stages accessible from here |
|---|---|---|
| Now | Unsettled | Now and later |
| Later | Established | Later |

At a stage, a disjunction needs a supported alternative. Negation requires that no accessible stage can establish $P$. Now we have neither $P$ nor $\neg P$. The two-stage frame respects persistence of truth. Soundness of intuitionistic logic for these frames supplies the negative result. At the later stage the disjunction holds, so this is not a proof of its negation.

The prelude proves excluded middle. Look up the declaration by its key to see both its kind and its statement.

```wl
$TypeTheoryEnvironment["excludedMiddle"]
```

<!-- => theorem excludedMiddle : ∀_p∶Prop (p ∨ ¬p) -->

Which assumptions does this particular proof use? [TypeTheoryAxiomClosure]() traces the dependencies of its proof term.

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm["excludedMiddle"]]
```

<!-- => <|"choice" -> "Signature", "quotientSoundness" -> "Proposition", "propositionalExtensionality" -> "Proposition"|> -->

The constructive environment has no declaration under that key.

```wl
KeyExistsQ[TypeTheoryEnvironment["Constructive"], "excludedMiddle"]
```

<!-- => False -->

This last result tells us what the library contains. The two-stage argument above explains why no derivation in intuitionistic propositional logic can establish the general law.

### 02 · Can we remove a double negative?

**Classical versus intuitionistic logic.** In the same picture, no stage supports $\neg P$, so the first supports $\neg\neg P$. It still does not support $P$. Hence $\neg\neg P\to P$ fails there. Its converse has a direct constructive proof. Given $p$ and a supposed refutation $r$, apply $r$ to $p$.

### 03 · Can we tell which claim fails?

**Classical versus intuitionistic logic.** From $\neg(P\land Q)$, classical logic infers $\neg P\lor\neg Q$. Give the present two incompatible futures, one establishing only $P$, the other only $Q$. No stage establishes both. Neither can be ruled out now. This branching picture also refutes the proposed universal ordering $(P\to Q)\lor(Q\to P)$.

### 04 · Must something necessary be true?

**Modal T versus modal K.** Here the arrows describe accessibility, with no persistence requirement. In a reflexive frame the current world is among those inspected by $\Box$, so $\Box P\to P$ holds. In K let the origin see only a target where $P$ holds, and let $P$ fail at the origin. The implication fails there. [Logics Inside Type Theory](paclet:WolframInstitute/TypeTheory/tutorial/LogicsInsideTypeTheory) already combines this countermodel with soundness to exclude every K derivation.

### 05 · Is an impossibility enough to conclude anything?

**Intuitionistic versus minimal logic.** Intuitionistic logic permits $\bot\to P$ for arbitrary $P$. Minimal logic drops that rule. In the [minimal semantics](https://pauillac.inria.fr/~herbelin/articles/godel-completeness-draft22.pdf#page=12) one allows an abnormal world that supports $\bot$ without supporting $P$. A single such world refutes the implication. This example separates two logics that both reject unrestricted excluded middle.

**Reading.** [Intuitionistic logic, especially Kripke semantics](https://plato.stanford.edu/entries/logic-intuitionistic/) and [the development of intuitionistic logic](https://plato.stanford.edu/entries/intuitionistic-logic-development/). The first three frames concern propositional logic. Transferring a countermodel to a full dependent type theory requires a separate interpretation.

## 2. Analysis with incomplete information

In the next examples a real number comes with approximations to any requested accuracy. Constructions use these data. **Bishop-style constructive mathematics** avoids deciding arbitrary propositions. Stronger intuitionistic theories can add continuity principles, while computable mathematics can restrict objects to computable ones. These give different reasons for declining a classical argument.

### 06 · Will a sensor ever flash?

**Limited principle of omniscience, LPO.** A device emits an endless sequence of zeros and ones. Either every entry is zero or some entry is one. Classical logic proves this. A procedure inspecting finitely many readings cannot always decide it. Run it on all zeros and place a one beyond everything it inspected. With the usual continuity principle for functions of sequences, such a decision is impossible. A finite experiment alone establishes only the obstruction to a uniform procedure.

### 07 · Is a measured real exactly zero?

Given readings $a_n$ indexed from zero, put

$$x=\sum_{n\geq 0} a_n 2^{-(n+1)}.$$

The tail after $N$ readings is at most $2^{-N}$. Thus $x$ is readily approximated. A decision $x=0$ or $x>0$ would solve the sensor problem. In the positive case a sufficiently accurate lower bound forces a one in a finite prefix. In particular unrestricted real trichotomy is stronger than the comparison of two rationals.

### 08 · Can we even say which side of zero?

**Lesser limited principle of omniscience, LLPO.** Promise that at most one flash occurs. Give even positions positive weights and odd positions negative ones. The weak sign decision $x\leq0\lor x\geq0$ identifies a parity class containing no flash, even when both answers are admissible. That is LLPO. By contrast, for any rational $\varepsilon>0$ one approximation suffices to decide $x<\varepsilon$ or $x>-\varepsilon$.

### 09 · Where does the wire reach zero?

**Exact intermediate value.** Start with a polygonal function that climbs from $-1$ to $0$ on $[0,1/3]$, stays zero to $2/3$, then climbs to $1$. Add an unknown constant $c$ with $|c|<1/2$. Any exact root $r$ satisfies at least one of the following decidable-with-slack alternatives, obtained by approximating $r$.

- If $r<2/3$, the original height was nonpositive, so $c\geq0$.
- If $r>1/3$, the original height was nonnegative, so $c\leq0$.

An exact root would settle the weak sign question. This reduces LLPO to a familiar theorem about continuous functions. It also explains why the flat stretch matters.

See how the flat interval changes the answer. The sum of the two ramps gives the original height. Use [Reduce]() to find the entire zero set for a slight downward shift, no shift and a slight upward shift.

```wl
Table[
    Reduce[0 <= x <= 1 && Min[0, 3 x - 1] + Max[0, 3 x - 2] + offset == 0, x, Reals],
    {offset, {-1/10, 0, 1/10}}
]
```

<!-- => {x == 7/10, 1/3 <= x <= 2/3, x == 3/10} -->

The first and last roots lie on opposite sides of the plateau. Even an arbitrarily small shift forces the exact solver to choose a side.

### 10 · What if a tolerance is enough?

**Constructive positive result.** Assume $f(0)<0<f(1)$. With a modulus of uniform continuity, sample a mesh fine enough that neighboring values differ by less than $\varepsilon/3$. Approximate every sampled value to within $\varepsilon/6$. Return any sample whose approximate value has magnitude at most $\varepsilon/2$. Otherwise consecutive approximations must change sign. In the latter case the adjacent true values are close, so one is within $\varepsilon$ of zero. The procedure never tests equality of arbitrary reals. With stronger hypotheses such as strict increase, one can also locate an exact zero by nested intervals.

### 11 · Where does a function attain its maximum?

**Classical extreme value versus constructive approximation.** Maximize $f(t)=ct$ on $[0,1]$. A maximizer to the left of $2/3$ forces $c\leq0$. One to the right of $1/3$ forces $c\geq0$. Even this straight line encodes LLPO. The maximum **value** is easy to compute, $(c+|c|)/2$. The difficulty is selecting a point that realizes it.

### 12 · Does knowing a search cannot fail produce an answer?

**Markov's principle.** For a decidable predicate on natural numbers, infer a witness from $\neg\neg\exists n\,P(n)$. Classical logic and some schools of constructive mathematics accept this. It is an extra principle in intuitionistic arithmetic. Once a witness exists, scanning successive integers will find it. The disagreement concerns the proof that scanning terminates. Unlike LPO this principle need not classify searches that never succeed.

### 13 · Is every function continuous?

**Brouwerian analysis versus classical analysis.** In an intuitionistic setting with the relevant continuity principles for choice sequences, every total real-to-real map is continuous. Classically the function that is one exactly at zero is a discontinuous counterexample. Constructing it as a total function on arbitrary real data already requires a sharp test. Avoid attributing universal continuity to every constructive school.

### 14 · Can every input finish without a common deadline?

**The fan theorem.** A test on finite binary prefixes eventually succeeds along every infinite input. Must there be one finite bound sufficient for all inputs? For decidable tests this is the decidable fan theorem. It follows classically from compactness and holds in Brouwerian analysis. In a computable interpretation a decidable infinite binary tree with no computable path supplies the obstruction. Test whether the input has left that tree. Every computable input eventually leaves, yet arbitrarily long prefixes survive.

**Reading.** [Constructive mathematics](https://plato.stanford.edu/entries/mathematics-constructive/) develops the distinctions between omniscience, constructive intermediate values, continuity and Markov's principle. [Reverse mathematics](https://plato.stanford.edu/entries/reverse-mathematics/) explains computable counterexamples. Classical weak arithmetic can prove an individual intermediate value theorem without providing one continuous root selector. This is why the precise interpretation matters.

## 3. What is the price of an existence proof?

**Reverse mathematics** keeps classical logic and varies which sets of natural numbers may be formed. Such a set can encode a sequence, an infinite graph, a countable ring or a continuous function. Fix the base system, prove a theorem from a principle, then try to recover the principle from the theorem. That return trip measures the strength of the statement.

| System | Extra resource, informally | First example to try |
|---|---|---|
| $\mathsf{RCA}_0$ | A weak base with recursive comprehension and limited induction | Building successive approximations at a given rate |
| $\mathsf{WKL}_0$ | A path through an infinite binary tree | Completing a coloring |
| $\mathsf{ACA}_0$ | Sets defined by arithmetic formulas, allowing number quantifiers | Recovering the range of an injection |
| $\mathsf{ATR}_0$ | Iterating arithmetic definitions along countable well-orders | Comparing well-orders |
| $\Pi^1_1\text{-}\mathsf{CA}_0$ | Sets defined using a universal block of set quantifiers followed by arithmetic | Collecting indices of well-founded trees |

These five standard systems increase strictly in strength. Many results lie off this scale. In sections 3 and 4 **equivalent** means equivalent over $\mathsf{RCA}_0$ with the standard second-order codes in [Simpson, Chapter I, especially §I.13](https://sgslogic.net/t20/sosoa/chapter1.pdf), unless another base is stated. The restriction to countable data is essential.

### 15 · If every finite subgraph is colorable with k colors, is the whole graph?

**Graph compactness — WKL.** Fix $k\geq2$. Suppose every finite subgraph of a countably infinite graph admits a proper $k$-coloring. It need not be possible to extend a particular coloring. Instead, put **all** legal colorings of the first $n$ vertices on level $n$ of a tree, joined by restriction. Every level is inhabited and each node has at most $k$ children. A path is one coherent coloring of the graph.

For the converse with two colors, start from two enumerations with disjoint ranges. Make two anchor vertices adjacent. For each number $n$ make a vertex $v_n$. When $n$ appears in one enumeration, connect it to the corresponding anchor by a path of length two through a new vertex labeled by the stage. Intermediate vertices carry the finite evidence so that the graph relation is decidable. Every finite part is bipartite. A global coloring partitions the $v_n$ by which anchor they match, separating the enumerations. This separation principle gives WKL. Add a clique of $k-2$ new vertices adjacent to all old vertices to obtain the higher-color case.

*Try it.* Color the two endpoints of a length-two path differently before its middle vertex is revealed. This illustrates why a greedy extension can fail. [Graph coloring and reverse mathematics](https://ludovicpatey.com/media/talks/probabilistic-algorithms.pdf#page=24).

### 16 · Can a tree have arbitrarily long routes and no infinite route?

**Weak König's lemma.** For a binary tree, existence of a route is precisely WKL. A concrete separation uses two disjoint computably enumerable sets with no computable separator. Retain the bit strings of length $n$ that respect all membership constraints seen by stage $n$ at positions below $n$. Arbitrarily long strings exist. An infinite path would separate the two sets. The model containing only computable sets satisfies the base but has no such path.

### 17 · What changes with finitely many children instead of two?

**König's lemma — ACA.** A tree on natural-number labels can have finitely many successors at each node without a given function that bounds their labels. The general theorem then reaches ACA. Supply a bound on the possible successor labels at every node and finite blocks of bits encode the choices, bringing it back to WKL. A bound on the *number* of children alone need not tell us when to stop looking for their labels.

### 18 · Can infinitely many constraints be met at once?

**Propositional compactness — WKL.** If every finite selection from a countable list of clauses is satisfiable, there is a simultaneous truth assignment. Build a tree of partial assignments. In the other direction, forbid the finite bit strings outside a given binary tree by one clause apiece. A satisfying assignment must follow an infinite branch.

### 19 · Does every consistent theory have a model?

**Countable first-order completeness — WKL.** A Henkin construction introduces witnesses and chooses a coherent completion of all sentences. The choices along an infinite construction account for the strength. Contrast the syntactic task of checking one finite derivation. The countable compactness theorem gives another equivalent formulation.

### 20 · Do finitely many umbrellas cover the interval?

**Heine–Borel — WKL.** A countable cover of $[0,1]$ by rational open intervals has a finite subcover. If no finite part works, repeatedly subdivide and track candidate uncovered regions. An infinite branch points to a missed point. In Cantor space the converse is particularly transparent. The cylinders determined by strings outside a pathless tree cover all sequences. A finite subcover bounds the tree's height.

### 21 · Can a pointwise guarantee become a common error bound?

**Heine–Cantor — WKL.** A continuous real function on $[0,1]$ given by a local continuity code is uniformly continuous. A finite cover turns local controls into a common one. When the input already includes a modulus of uniform continuity, this part of the task has been supplied by the caller.

### 22 · Where is the hottest point?

**Extreme value theorem — WKL.** In the standard classical coding, a continuous function on the closed interval has a point where its maximum occurs. Nested candidate intervals give a way to think about the path being selected. Compare 11, which concerned a uniform constructive choice even for a linear function.

### 23 · Does every continuous graph on the unit interval have a signed area?

**Riemann integrability — WKL.** Here the curve is the graph of a continuous real function on the unit interval. The general result from a local code needs WKL. For a known modulus, an explicit partition makes oscillations small and controls the difference of upper and lower sums.

### 24 · Can polynomials approximate every continuous function?

**Weierstrass approximation — WKL.** Given a continuous function on $[0,1]$ and a positive rational tolerance, find a polynomial approximating it uniformly. In the reverse direction, good uniform approximants give global control of oscillation because polynomials come with explicit estimates. The input representation again matters.

### 25 · Does stirring a liquid leave a fixed point?

**Brouwer's fixed point theorem — WKL.** Every continuous self-map of the closed square has a fixed point. Finite triangulations provide approximate fixed points. Selecting a coherent sequence converging to an exact fixed point is an additional task. One dimension is exceptional, since it reduces to the individual intermediate value theorem available in the classical base.

### 26 · Does a differential equation have a solution?

**Peano versus Picard.** On a rectangle around an initial point, give a continuous right-hand side for $y'=f(x,y)$, a uniform continuity modulus in both variables and an explicit bound on $|f|$. Local existence by Peano's theorem is equivalent to WKL even with these data. With a supplied Lipschitz bound in $y$, Picard's theorem is available in the base. The stronger hypothesis makes a stronger conclusion, existence *and uniqueness*, easier to prove by controlling successive approximations.

### 27 · Can a bounded linear measurement be extended?

**Separable Hahn–Banach — WKL.** Extend a bounded linear functional from a coded subspace of a separable real Banach space without increasing the bound. Values chosen on a dense sequence must meet increasingly many compatibility constraints. Countable coding distinguishes this result from an unrestricted choice principle about arbitrary normed spaces.

### 28 · Do finitely approximable fixed points survive in a function space?

**Schauder fixed point — WKL.** A continuous self-map of a nonempty compact convex subset of a separable Banach space has a fixed point in the standard coded setting. Finite-dimensional approximations help supply a fixed point in the limit. The converse already contains the square. Compactness of the domain is crucial.

### 29 · Can a countable field be made into an ordered field?

**Formally real fields — WKL.** The condition is that $-1$ is not a finite sum of squares. An ordering forces this immediately. Constructing a positive cone that decides signs coherently for every field element is the substantial converse. Existence of a real closure for every such field is another WKL equivalent.

### 30 · How can uniqueness be harder than existence?

**Algebraic closures.** The base proves existence of an algebraic closure for each countable field in the ordinary coded sense. The embedding is given, but its range need not exist as a set. Requiring that set, as in the strong closure theorem, raises existence to ACA. Given two closures, producing an isomorphism fixing the ground field is equivalent to WKL. Here “unique” asks for an entire infinite map. It does not assert that there is only one possible isomorphism.

### 31 · Can the maximal ideal proof be avoided?

**Prime ideals — WKL.** Take a nonzero countable commutative ring with identity. To ask for a prime ideal is to ask for a coherent assignment of membership bits. Require zero in, one out, closure under subtraction and multiplication by ring elements, and

$$ab\in I\ \Longrightarrow\ a\in I\ \lor\ b\in I.$$

Each violation has finite evidence. Compactness helps assemble the bits. Establishing finite consistency still needs an algebraic argument. Simply invoking the maximal ideal theorem there would lose the comparison.

### 32 · What is the extra cost of maximality?

**Maximal ideals — ACA.** In this coding, maximal means $I$ is proper and $R/I$ is a field. For every $a$ outside $I$, some $b$ satisfies $1-ab\in I$. Such an inverse witness may occur arbitrarily far along the enumeration. The change in quantifiers suggests why the preceding compactness argument no longer suffices. The exact lower bound comes from a reversal encoding arithmetic comprehension, not from quantifier counting. Even the passage from inclusion-maximality to the field condition needs care over this base. See [Downey, Lempp and Mileti, Proposition 3.4](https://homepages.ecs.vuw.ac.nz/~downey/publications/ideals.pdf#page=12) and [Simpson §§III.5 and IV.6](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=58).

## 4. Limits, classifications and infinite games

The next step replaces choosing one coherent path by constructing a set that answers infinitely many questions. A single real number can encode all of those answers.

### 33 · Must a rising sequence that stays below one converge?

**Monotone convergence — ACA.** Let $f$ be an injection of natural numbers into natural numbers. Form

$$s_n=\sum_{i<n} 4^{-(f(i)+1)}.$$

The rational sums increase and stay below $1/3$. Suppose we have their limit $s$. Its base-four digits record the range of $f$. Here is a way to recover them without any convention about ambiguous expansions.

After subtracting already recovered contributions below $k$, put $w=4^{-(k+1)}$. If $k$ occurs, the remainder is at least $w$. Otherwise the entire possible tail is at most $w/3$. An approximation with error less than $w/6$ distinguishes these cases at threshold $2w/3$. Thus a limit for every such sequence produces the range of every injection, an equivalent form of ACA.

*Try it.* Enumerate an infinite computably enumerable set that is not decidable, without repetitions. The sums are computable but a computable limit would decide the set. This is the idea behind a Specker sequence.

### 34 · Does a bounded sequence have a least upper bound?

**Sequential supremum — ACA.** For the increasing sequence above the supremum is its limit. Conversely, taking successive maxima turns the general sequential supremum problem into monotone convergence. The word *sequence* keeps the quantifiers within second-order arithmetic.

### 35 · Is every Cauchy sequence convergent?

**Completeness without a supplied rate — ACA.** Compare an ordinary Cauchy condition with a function that tells us, for each precision, how far to go. A fast Cauchy sequence already gives the standard representation of a real. Extracting a limit from a general Cauchy sequence without such data can recover the set in 33.

### 36 · Can we select a convergent subsequence?

**Bolzano–Weierstrass — ACA.** Every bounded real sequence has a subsequence converging to a real. On an increasing sequence any convergent subsequence has the same limit as the entire sequence. The usual identification of sequential compactness with open-cover compactness therefore conceals a jump from WKL to ACA.

### 37 · Can a sequence of curves converge uniformly along a subsequence?

**Arzelà–Ascoli — ACA.** Use the standard bounded equicontinuous family of functions on a compact domain, with the hypotheses as coded in Simpson §III.2. The lower bound is visible without any complicated curves. Let every function be constant. A uniformly convergent subsequence would solve 36.

### 38 · Does every vector space have coordinates?

**Countable bases — ACA.** For a countable vector space over a countable field, asking for a basis as a set requires ACA. To skip a vector because it already belongs to a finite span, one can search for coefficients. A failed search does not in general certify independence over an infinite field. For arbitrary vector spaces the question reappears as an axiom of choice equivalent in 50.

### 39 · Can every finite coloring be made constant on an infinite set?

**Ramsey's theorem.** Color the unordered triples of natural numbers red or blue. There is an infinite set all of whose triples have the same color. This is equivalent to ACA. For pairs the theorem is strictly weaker than ACA and incomparable with WKL over the base. The familiar table of five systems is not a complete ordering of mathematics.

For the triple reversal, take an injection $f$ as in 33. Color $i<j<k$ by whether the range seen before stage $j$ and before stage $k$ agrees below $i$. For a fixed $i$ there are only finitely many possible new small values, so a homogeneous infinite set must have the agreement color. Its next element after $i$ gives a stage by which the range below $i$ has settled. [Reverse mathematics, §§4.2 and 5](https://plato.stanford.edu/entries/reverse-mathematics/).

### 40 · Which of two well-orders is longer?

**Comparability — ATR.** One of any two countable well-orders is isomorphic to an initial segment of the other, allowing equality. Match first elements, then next elements, then the least unmatched ones at limit stages. The completed matching is a set recording a transfinite recursion.

### 41 · Can one identify which puzzles have a solution?

**Unique paths — ATR.** Given a sequence of trees on natural numbers, each with at most one infinite path, collect the indices of those with a path. Uniqueness does not provide an algorithm for finding that path or for recognizing that there is none. For arbitrary trees, collecting the indices of pathless trees is equivalent to $\Pi^1_1$ comprehension.

### 42 · Does an uncountable closed set hide a copy of Cantor space?

**Perfect set theorem — ATR.** An uncountable closed subset of Cantor space has a nonempty perfect subset. A branching construction inside it yields a copy of Cantor space. The standard perfect set theorem for analytic sets also reaches ATR. “Uncountable” cannot be dropped. A singleton is closed.

### 43 · Can we remove all the isolated points?

**Cantor–Bendixson decomposition — $\Pi^1_1$ comprehension.** Repeatedly remove isolated points, intersecting at limit stages. Ask for the full perfect kernel and a countable remainder of a coded closed set in Cantor space. Obtaining the whole decomposition is stronger than finding one perfect subset. [Simpson §§V.4, VI.1](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=61).

### 44 · Can an infinite game have a winner before we know a time limit?

**Open determinacy — ATR.** Two players alternate natural numbers forever. A win for the first player has a finite certificate, although there may be no uniform bound on when it appears. One player must have a winning strategy. Even the clopen version, in which every outcome is settled by some finite prefix, reaches ATR. The infinite move set matters. With finite branching a clopen payoff on compact play space has a finite decision bound classically.

For classical intuition only, label immediately winning positions. Add first-player positions with some winning successor and second-player positions with all successors winning. At a limit stage retain everything already labeled. The stage at which a position enters guides play. Collecting all winning positions at once can exceed ATR. The formal proof in the weaker system uses a more careful construction. [Simpson §V.8](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=60).

### 45 · Can one choose an answer from each nonempty section of a relation?

**Kondo uniformization.** For a coanalytic relation on Baire space, a coanalytic subrelation can choose exactly one point in every nonempty vertical section. The requirement on the *description* of the selector matters as much as its existence. The coded theorem is equivalent to $\Pi^1_1$ comprehension **over $\mathsf{ATR}_0$**, as in [Simpson §VI.2](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=62).

## 5. How much choice did the proof use?

Switch to **ZF**, classical Zermelo–Fraenkel set theory. ZFC adds the axiom of choice, AC. Dependent choice (DC) supports successive choices along a relation. The Boolean prime ideal theorem (BPI) supports many compactness arguments. Both are weaker than full choice. Avoid treating them as successive rungs of a single ladder.

The equivalences in this section are over ZF. A full AC equivalent is independent of ZF if ZF is consistent. A consequence of AC needs its own lower bound before one can say that it requires choice.

### 46 · Can we choose one sock from every pair?

**Countable choice for pairs.** Given a sequence of two-element sets, is there a function picking one member of each? For pairs of real numbers, choose the smaller. For pairs of arbitrary objects there need be no common ordering or other rule. The general principle can fail in models of ZF. See [Jech's symmetric model for pairs](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=73). It is weaker than choosing from every countable family of nonempty sets. The distinction is between one family with usable structure and a universal statement about all families.

### 47 · Can an infinite set lack an infinite list of different members?

**Dedekind finiteness.** AC rules this out. Even countable choice suffices. For each positive integer $n$ choose a list of $n$ distinct members. Scan the concatenated lists, retaining first appearances. Infinitely many are retained. In [some ZF models](https://people.math.wisc.edu/~awmille1/res/ded.pdf) an infinite set admits no injection of the natural numbers. Defining “infinite” by the existence of that injection would erase the question.

### 48 · If a next move is always possible, can play continue forever?

**Dependent choice.** In a nonempty set with a relation giving every element at least one successor, seek an infinite chain starting at a prescribed point. If an actual successor function is given, recursion solves the problem in ZF. If only existence is given, the general assertion is DC. This is the choice hidden in many instructions to “continue in the same way”.

### 49 · Can countably many thin sets fill a complete space?

**Baire category — DC.** In every nonempty complete metric space a countable intersection of dense open sets is dense. At stage $n$ pick a smaller closed ball in the previous open ball and in the next dense open set, with radius tending to zero. Completeness finishes the proof. Conversely, an appropriate space of attempts to build a chain recovers DC. With an enumerated dense subset available one can make many choices by taking the first suitable basic ball. The equivalence concerns arbitrary complete metric spaces.

### 50 · Does every vector space have a basis?

**Hamel bases — AC.** Order linearly independent subsets by inclusion. The union of a chain stays independent because a dependence uses only finitely many vectors. A maximal independent subset spans. The reverse implication for the general basis theorem is a deep result of Blass. Counting pivot positions in a finite matrix would never reveal it. Compare 38.

### 51 · Can every set be well-ordered?

**Well-ordering theorem — AC.** A well-order of the union of a family selects the least member of each nonempty set. Conversely, a choice function on nonempty subsets lets us remove one new element at a time by transfinite recursion. Hartogs' theorem supplies an ordinal too large to inject into the original set, so the removal process must exhaust it.

### 52 · Must a partially ordered set have a maximal element?

**Zorn's lemma — AC.** Assume every chain, including the empty one, has an upper bound. Apply the lemma to partial choice functions ordered by extension. The union along a chain is a partial choice function. Any missing coordinate could be filled by a single choice. Thus maximality already provides a total choice function. This proves one half of the equivalence in a few lines.

### 53 · Does every surjection have a right inverse?

**Splitting in sets — AC.** Each fiber is nonempty. A right inverse is exactly a choice of one element from each fiber. Conversely project the disjoint union of a family onto its index set. A section chooses a member from every set. Requiring a continuous or linear section would change the problem.

### 54 · Does a nonzero commutative ring always have a maximal ideal?

**Arbitrary rings with identity — AC.** The zero ideal handles the empty chain. A nonempty chain of proper ideals has a proper union, since membership of one would already occur at some stage. Apply Zorn's lemma. The assertion for all such rings implies AC. Restrict instead to Boolean rings and maximality coincides with primality, leading to the weaker BPI. Compare 31–32, where both the coding and the base theory differed.

### 55 · Can every consistent set of yes-or-no decisions be completed?

**Ultrafilter lemma — BPI.** A proper filter on a Boolean algebra extends to an ultrafilter. Apply this to the cofinite filter on the natural numbers to obtain a nonprincipal ultrafilter. The existence of just one such ultrafilter is a consequence. The equivalence uses the extension theorem for *all* proper filters.

### 56 · Can an abstract Boolean algebra be represented by ordinary sets?

**Stone representation — BPI.** Send an element $b$ to the set of ultrafilters containing $b$. Boolean operations become operations on sets. The key step is separating distinct elements by an ultrafilter. Conversely any representation of a nontrivial Boolean algebra by sets yields a two-valued evaluation at a point of the representing space.

### 57 · Is a product of compact spaces compact?

**Tychonoff's theorem.** For arbitrary compact spaces with the product topology the answer for all families is equivalent to AC. Restrict the factors to compact Hausdorff spaces and the assertion is equivalent to BPI. An ultrafilter has at most one limit in each Hausdorff factor. That uniqueness removes a simultaneous choice of limits.

### 58 · Does propositional compactness change when the language is huge?

**Arbitrary sets of variables — BPI.** Every finitely satisfiable set of propositional formulas has a model. Turn formulas into elements of a Boolean algebra modulo logical equivalence and extend the filter generated by the constraints. The converse encodes a Boolean algebra's operations as propositional constraints. Compare the countable, second-order arithmetic problem in 18.

**Reading.** [The axiom of choice](https://plato.stanford.edu/entries/axiom-choice/) surveys the equivalences and weaker principles. See also [Miller on choice, especially §5](https://people.math.wisc.edu/~awmille1/old/m873-08/ac.pdf#page=10), [the compactness theorem and ZF equivalents](https://iep.utm.edu/wp-content/media/CompactnessTheorem.pdf#page=22) and [the general product theorem](https://www.math.vanderbilt.edu/~schectex/papers/kelley.pdf).

## 6. Measure, geometry and the real line

### 59 · Can every subset of an interval have a length?

**Vitali versus Solovay.** Regard the interval as a circle of circumference one. Identify points whose difference modulo one is rational. AC selects one representative per class. The countably many rational translates of the selected set partition the circle. Translation invariance gives them equal measure. If that common value were zero the circle would have measure zero, and if positive its measure would be unbounded. Thus the representative set cannot be Lebesgue measurable.

[Solovay](https://people.math.wisc.edu/~awmille1/old/m873-03/solovay.pdf) constructed, starting from a model of ZFC with an inaccessible cardinal, a model of ZF with DC in which every subset of the reals is Lebesgue measurable. Standard sequential arguments can survive even though the representative set does not. This is a relative consistency result with a stated hypothesis.

### 60 · Can one ball be rearranged into two?

**Banach–Tarski.** In ZFC, finitely many disjoint pieces of a solid three-dimensional ball can be moved by rigid motions to make two disjoint copies. The proof exploits rotations generating a free group and a choice of orbit representatives. If all pieces were Lebesgue measurable, finite additivity and invariance under rigid motion would give a contradiction. In the Solovay setting all sets in finite-dimensional Euclidean space are measurable, ruling out the decomposition. The proof does not give a procedure for cutting physical matter. [A geometric proof](https://math.colorado.edu/~rohi1040/expository/banach_tarski.pdf).

### 61 · Can an additive real function fail to be a straight line?

**Cauchy's functional equation.** In ZFC extend $\{1,\sqrt2\}$ to a basis of the reals over the rationals. Define a rational-linear functional sending $1$ to zero, $\sqrt2$ to one and all remaining basis elements to zero. It is additive and cannot be $x\mapsto cx$.

In the Solovay model every preimage of an open set is measurable. [A measurable additive function is linear](https://dornsife.usc.edu/sergey-lototsky/wp-content/uploads/sites/211/2024/05/CauchyFunctEq.pdf). To see the key step, some set of positive finite measure has bounded function values. Its difference set contains a neighborhood of zero by Steinhaus' theorem. Additivity now gives local boundedness, hence continuity, and the rational values determine everything.

### 62 · Do the angles of every triangle add to two right angles?

**Euclidean versus hyperbolic geometry.** For nondegenerate geodesic triangles, the Euclidean answer is yes. In the hyperbolic plane of curvature $-1$ the angle sum in radians is $\pi$ minus the area. A model such as the Poincaré disk establishes that the Euclidean answer cannot be derived from the shared neutral geometry alone. In that disk the geodesics are diameters and circular arcs orthogonal to the boundary.

### 63 · Can a triangle be enlarged while preserving its angles?

**The same geometries, another observable.** Euclidean dilations give similar noncongruent triangles. In a [hyperbolic plane at fixed curvature](https://www.math.uci.edu/~ndonalds/math161/hyper.pdf) the three angles determine the three side lengths. Thus a demand about scale carries much the same geometric information as a demand about parallels. See [hyperbolic geometry](https://math.hmc.edu/funfacts/hyperbolic-geometry/) and [the geometrical origins of reversals](https://plato.stanford.edu/entries/reverse-mathematics/).

### 64 · Is the real line determined by its order properties?

**Suslin's hypothesis.** A nonempty dense linear order without endpoints, complete for nonempty bounded-above subsets and having a countable dense subset, is isomorphic to the real line. Replace the last condition by the requirement that every family of pairwise disjoint nonempty open intervals be countable. Must the conclusion survive? The assertion is independent of ZFC, assuming consistency. A counterexample exists in the constructible universe. There are also forcing models with none. [Suslin lines and forcing](https://plato.stanford.edu/entries/set-theory/).

### 65 · Is there an intermediate size of infinity?

**Continuum hypothesis, CH.** Is there a set of real numbers larger than the natural numbers and smaller than the full continuum? CH says no. Gödel's constructible universe gives a model of CH, and Cohen's forcing supplies a model of its negation, relative to consistency of ZFC. Asking the same question about *closed* sets has a definite answer. An uncountable closed set contains a perfect subset and thus has continuum size. [The continuum hypothesis](https://plato.stanford.edu/entries/continuum-hypothesis/).

### 66 · Can an algebra problem depend on the set-theoretic universe?

**Whitehead's problem.** Let $A$ be an abelian group. Suppose every short exact sequence of abelian groups

$$0\longrightarrow\mathbb Z\longrightarrow B\longrightarrow A\longrightarrow 0$$

splits. Must $A$ be free abelian? Already at size $\aleph_1$ this is independent of ZFC. In the constructible universe the answer is yes. Martin's axiom with the failure of CH gives a nonfree example at that size. The statement mentions groups and maps alone. [Eklof on Shelah's solution](https://www.math.uci.edu/~peklof/stanford.pdf#page=7).

## 7. Games that separate set theories

Keep the rules of play fixed. The players take turns writing natural numbers, with full knowledge of the moves already made. The resulting infinite sequence belongs to a payoff set $A$ precisely when player I wins. A strategy must prescribe a move after **every** history at which it is that player's turn.

### 67 · Does a winning strategy exist for a Borel payoff?

**Martin's theorem.** ZFC proves determinacy for every Borel payoff, including countably iterated unions and complements of open sets. One example asks whether a particular symbol appears infinitely often. It is an intersection, over starting positions, of open conditions saying that the symbol appears later. Proving the theorem for every Borel code is much harder than analyzing one such game. Compare the weaker open case in 44.

### 68 · What if a win has an infinite witness?

**Analytic determinacy.** Allow a win to mean that *there exists another infinite sequence* such that the pair belongs to a closed set. These payoffs are analytic. A measurable cardinal suffices to prove determinacy for them. The universal claim fails in the constructible universe by [Harrington’s lower bound](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/analytic-determinacy-and-0/BBF9EC7CF0907F5DC79F9B1C0A4CB2F2). The distinction between a finite witness and a whole auxiliary real can change the set theory needed.

### 69 · Can every game have a winning strategy?

**Determinacy versus choice.** The axiom of determinacy, AD, asserts exactly this for games of natural numbers. ZFC proves there is a game for which neither player has a winning strategy.

Well-order the strategies of each player in a list of length the initial ordinal of the continuum. At stage $\alpha$ reserve a fresh play compatible with the next strategy for player I and mark it a loss for I. Reserve a different fresh play compatible with the next strategy for II and mark it a win for I. Each strategy permits continuum many plays, since the opponent may move freely. Fewer than continuum many have been reserved at each stage. Complete the payoff set arbitrarily. Every strategy now has a recorded defeat.

### 70 · Are definable sets of real numbers always well behaved?

**Projective determinacy versus constructibility.** Begin with Borel sets and allow finitely many projections and complements. Projective determinacy gives measurability and the Baire property for all these sets. In the constructible universe there are already projective sets at the second level that lack those properties. Restricting determinacy to this definable class allows it to coexist with choice under suitable large-cardinal hypotheses.

**Reading.** [Set theory, §§6.1–6.2](https://plato.stanford.edu/entries/set-theory/), [Marker on infinite games](https://homepages.math.uic.edu/~marker/math512/dst.pdf#page=56) and [Martin on determinacy](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf). An axiom sufficient for a proof need not have the same consistency strength as the theorem.

## 8. Finite puzzles beyond Peano arithmetic

Here every input is finite. Write PA for first-order Peano arithmetic with its full induction scheme. The gap is between verifying each particular finished computation and proving one assertion about **all** starting inputs. The following PA independence results use the usual consistency assumptions and standard arithmetizations.

### 71 · Can repeatedly increasing a base force a number down to zero?

**Goodstein's theorem.** Write the number in hereditary base two, expressing each exponent in the same manner. Replace every occurrence of the base by three, subtract one, and continue with successive bases. For example, starting from four gives

$$2^{2^1}\ \longmapsto\ 3^{3^1}-1=26\ \longmapsto\ 2\cdot4^2+2\cdot4+2-1=41.$$

The numbers initially grow. Replace the base by the infinite ordinal $\omega$ in the hereditary expansion instead. The base change now makes no difference to the ordinal, and subtracting one makes it smaller. There is no infinite descent of these ordinals below $\varepsilon_0$. Ordinary set theory proves termination. Kirby and Paris proved that PA cannot prove the universal termination theorem. Seeing that one proposed proof uses ordinals would not by itself establish the lower bound.

### 72 · Can every battle with a regrowing tree be won?

**The Kirby–Paris hydra.** A hydra is a finite rooted tree. Cut a leaf. If it hung from the root, stop that move. Otherwise the shortened branch at its parent is copied at the grandparent, with the number of copies increasing with the move number. Despite the regrowth, every legal battle terminates in the standard Kirby–Paris game. Ordinal labels decrease even as the tree grows. The uniform termination result goes beyond PA. Changing the regrowth rule can change the result. [The hydra game and its proof](https://people.csail.mit.edu/carroll/probSem/Documents/HydraBattle.pdf).

### 73 · How large must a monochromatic set be?

**Paris–Harrington.** Given positive integers $r,k,m$, find $N$ such that every $k$-coloring of the $r$-element subsets of $\{1,\ldots,N\}$ has a homogeneous set $H$ with

$$|H|\geq m \quad\text{and}\quad |H|\geq\min H.$$

Drop the second inequality and this is ordinary finite Ramsey theory, provable in PA. Add it and the universal statement is unprovable there, though provable in ZFC. The condition makes a late-starting homogeneous set pay for its late start with extra members. [Paris–Harrington and Goodstein](https://plato.stanford.edu/entries/goedel-incompleteness/) and [Avigad's exposition](https://www.andrew.cmu.edu/user/avigad/Talks/survey1.pdf#page=24).

### 74 · Can arithmetic certify its own proof checker?

**Second incompleteness theorem.** Fix the usual primitive recursive predicate checking PA proofs. The sentence that no natural number codes a PA proof of $0=1$ is a statement about finite strings. Consistent PA cannot prove that standard consistency sentence. ZFC proves it by constructing the ordinary model of arithmetic. A stronger metatheory has made a commitment of its own. [Proof theory](https://plato.stanford.edu/entries/proof-theory/) explains Gentzen's alternative via ordinal descent.

## 9. Back to proof assistants

The examples above concern statements. Two proof assistants may instead disagree about how many times a hypothesis may be used, which terms compute, or when two types can be interchanged. Those differences deserve their own demonstrations.

### 75 · Can a resource be duplicated?

**Ordinary versus linear logic.** Ordinary intuitionistic logic derives $A\to A\land A$ by using one assumption twice. With multiplicative pairing, pure linear logic cannot generally derive $A\otimes A$ from a single assumption $A$ when $A$ is atomic. In a cut-free proof, the two tensor premises divide the context. A single atomic resource cannot supply both. Add the exponential $!A$ and copying becomes available. The additive conjunction has a different rule, so translating both connectives as “and” hides the issue.

### 76 · Can an unused hypothesis be thrown away?

**Linear versus affine logic.** The sequent $A,B\vdash A$ for distinct atoms requires disposing of $B$. Affine logic permits weakening. Pure linear logic rules it out. A proof by counting atomic occurrences in the multiplicative fragment illustrates the obstruction. [Substructural logics](https://plato.stanford.edu/entries/logic-substructural/) explains both resource rules.

### 77 · Does choosing a witness require an axiom?

**Dependent pairs versus mere existence.** Given $h:\prod_x\sum_y R(x,y)$, form $f(x)$ by taking the first projection of $h(x)$. The second projection proves $R(x,f(x))$. This constructive choice theorem has a short term. Replace each pair by an existence proof in a proof-irrelevant proposition or by a propositional truncation. Projection into data is no longer generally available. This is a change in the input, so it would be misleading to call the first proof a derivation of unrestricted set-theoretic choice. See the [HoTT Book, §§3.8 and 3.9](https://homotopytypetheory.org/book/).

### 78 · Can a choice rule decide arbitrary propositions?

**Diaconescu's argument.** For a proposition $P$, form two subsets of $\{0,1\}$, one containing zero and additionally one if $P$, the other containing one and additionally zero if $P$. Choose from each using a single function of the subset. Equal chosen bits imply $P$. Different bits imply $\neg P$, since $P$ would make the subsets equal. Equality of bits is decidable. Thus suitable extensional choice implies excluded middle even with intuitionistic logic. [Constructive set theory](https://plato.stanford.edu/entries/set-theory-constructive/) gives the foundational context. [The Prelude](paclet:WolframInstitute/TypeTheory/tutorial/ThePrelude) shows the related derivation using the library's axioms.

### 79 · Can two identifications of the same objects differ?

**Proof irrelevance versus univalence.** Ask whether for all small types $A,B$ and all $p,q:A=B$ we have $p=q$. In the prelude equality is proposition-valued and proofs are irrelevant. In the HoTT environment, consider the two identifications of the Boolean type with itself corresponding to identity and negation. Applying transport to true distinguishes them. If the paths were equal, true and false would be equal. The library's `"universeNotSet"` proves the negation. Compare [Homotopy Type Theory](paclet:WolframInstitute/TypeTheory/tutorial/HomotopyTypeTheory).

Check both judgments with [TypeTheoryCheck](). In the prelude, reflexivity at $p$ suffices for the proposed type because the two proofs are definitionally equal.

```wl
TypeTheoryCheck[
    TypeTheoryTerm[{a, b, p, q} |-> "equalityReflexivity"[p]],
    TypeTheoryTerm[ForAll[{
        Typed[a, TypeUniverse[1]], Typed[b, TypeUniverse[1]],
        Typed[p, a == b], Typed[q, a == b]
    }, p == q]]
]
```

<!-- => Success["TypeChecked", ...] -->

Switch to the homotopy interpretation of equality.

```wl
SetTypeTheoryEnvironment["HomotopyTypeTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 41 constants -->

Look up the theorem. Its statement abbreviates the property of having at most one path between any two points by the string key `"isSet"`.

```wl
$TypeTheoryEnvironment["universeNotSet"]
```

<!-- => theorem universeNotSet : ¬isSet[Type] -->

Expand that property and check the proof against the negation of the same four-binder formula.

```wl
TypeTheoryCheck[
    TypeTheoryTerm["universeNotSet"],
    TypeTheoryTerm[!ForAll[{
        Typed[a, TypeUniverse[1]], Typed[b, TypeUniverse[1]],
        Typed[p, a == b], Typed[q, a == b]
    }, p == q]]
]
```

<!-- => Success["TypeChecked", ...] -->

Both checks succeed. The same surface equality denotes a proposition in the first check and a path type in the second. The different interpretations explain why the results are compatible.

Restore the prelude for subsequent examples.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

### 80 · Can two theories prove the same result and compute differently?

**Axiomatic versus computational univalence.** Transport true along the identification induced by Boolean negation. With axiomatic univalence one can prove that the result equals false even when evaluation stops. In the cubical theory the transport reduces to false. This is a useful control experiment. A difference in reduction is not a separation in theoremhood. [Foundations](paclet:WolframInstitute/TypeTheory/tutorial/Foundations) and [Cubical Type Theory](paclet:WolframInstitute/TypeTheory/tutorial/CubicalTypeTheory) give the two computations.

## 10. A plan for formalizing the examples

Start with pairs that share definitions. Record both directions of every claimed equivalence, or explicitly leave the missing direction open.

| Priority | Examples | First artifact | Evidence to require before calling it a separation |
|---|---|---|---|
| 1 | 01–05 | A tiny evaluator for finite frames with persistent valuations where appropriate | Soundness for the chosen proof rules and a checked refuting world. Use 04 as the existing model. |
| 2 | 06–11 | Rational approximations, one-flash streams and the plateau function | A term turning any exact root selector into a weak sign selector, plus a separate constructive approximation algorithm. |
| 3 | 15–18 | A binary tree of partial colorings and a tree of partial assignments | Both reductions and a statement of the set-existence principles available in the base. |
| 4 | 33–39 | Base-four sums, gap estimates and a range decoder | Prove the decoder works at every index. Then audit that the argument is available in the weak system. |
| 5 | 31–32, 38, 50, 54 | A shared interface for coded rings and spaces | Keep countable and arbitrary presentations separate. Avoid maximality when proving primality. |
| 6 | 46–61 | Four separate assumptions for countable choice, DC, BPI and AC | Compare exact dependency closures. Supply models or cite independence separately. |
| 7 | 71–74 | A hereditary-base evaluator, finite traces and ordinal labels | Prove descent, state the well-foundedness principle, and separate this from the metatheorem about PA. |
| 8 | 40–45, 64–70 | Codes for games, trees, well-orders and sets of reals | Formalize payoff classes and the metatheory before attributing an independence result to the kernel. |

**A reusable record.** Give each example a statement, a representation of its inputs, a base theory, a positive proof or citation, a negative argument or citation, and an explicit list of remaining obligations. Track the difference between *proved in the object theory*, *proved about that theory in a metatheory*, and *cited from the literature*.

**A good first experiment.** Implement the wire in 09 with rational offsets and rational piecewise-linear interpolation. For each requested tolerance, produce an approximate zero. Then assume an exact solver for all real offsets and recover the sign decision. Showing the construction and the obstruction on the same graph makes the foundational difference visible before any formal metatheory is needed.
