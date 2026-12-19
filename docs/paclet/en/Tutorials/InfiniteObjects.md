---
Template: TechNote
Name: InfiniteObjects
Title: 23. Infinite Objects and Programs That May Not Stop
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/InfiniteObjects
Keywords: [streams, coinduction, bisimulation, corecursion, iteration, fuel, halting, partial functions]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, ProgramsAndProofs, Foundations, Paradoxes]
---

The even numbers form the stream $0,2,4,\ldots$. To find its entry at index $n$, compute $2n$. Now reverse the question. At what index does a given number occur? A search for 6 succeeds at index 3. How can we describe a search that might never find its target?

## A Stream Is a Function

Start in the prelude.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

Represent a stream with entries of type $A$ by a function $ℕ \to A$. Its head is its entry at zero. Its tail shifts the index by one. To put a head in front of a stream, use [InductiveRecursor]() to distinguish zero from a successor. With [TypedImplicit]() the three operations infer $A$ from their arguments.

The two observations recover the arguments of `StartStream`. Both equations hold by computation, so reflexivity proves them.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[StreamOf, Typed[A, TypeUniverse[1]] |-> (Naturals -> A)],
	TypeTheoryDefinition[StreamHead, {TypedImplicit[A, TypeUniverse[1]], Typed[s, StreamOf[A]]} |-> s[0]],
	TypeTheoryDefinition[StreamTail, {TypedImplicit[A, TypeUniverse[1]], Typed[s, StreamOf[A]], Typed[n, Naturals]} |-> s[n + 1]],
	TypeTheoryDefinition[StartStream, {TypedImplicit[A, TypeUniverse[1]], Typed[x, A], Typed[s, StreamOf[A]], Typed[n, Naturals]} |->
		InductiveRecursor[Naturals][A &, x, {k, previous} |-> s[k], n]
	],
	TypeTheoryTheorem[HeadOfStart,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[x, A], Typed[s, StreamOf[A]]}, StreamHead[StartStream[x, s]] == x],
		{A, x, s} |-> "equalityReflexivity"[x]
	],
	TypeTheoryTheorem[TailOfStart,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[x, A], Typed[s, StreamOf[A]]}, StreamTail[StartStream[x, s]] == s],
		{A, x, s} |-> "equalityReflexivity"[s]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 284 constants -->

Read the two equations in the extended environment.

```wl
Map[$TypeTheoryEnvironment, {HeadOfStart, TailOfStart}]
```

<!-- => {theorem HeadOfStart : ∀_A∶Type ∀_x∶A ∀_s∶StreamOf[A] StreamHead[StartStream[x, s]] == x, theorem TailOfStart : ∀_A∶Type ∀_x∶A ∀_s∶StreamOf[A] StreamTail[StartStream[x, s]] == s} -->

Iteration gives the stream $x,f(x),f(f(x)),\ldots$. To compute entry $n$, build a function of the starting value by recursion on $n$. The function at zero returns its input. The next one applies $f$ before calling the preceding function. Mapping a function over a stream applies it once at each index. The function can change the entry type from $A$ to $B$.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[IterateStream, {TypedImplicit[A, TypeUniverse[1]], Typed[f, A -> A], Typed[x, A], Typed[n, Naturals]} |->
		InductiveRecursor[Naturals][
			(A -> A) &,
			y |-> y,
			{k, previous} |-> (y |-> previous[f[y]]),
			n
		][x]
	],
	TypeTheoryDefinition[MapStream, {TypedImplicit[A, TypeUniverse[1]], TypedImplicit[B, TypeUniverse[1]], Typed[f, A -> B], Typed[s, StreamOf[A]], Typed[n, Naturals]} |-> f[s[n]]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 286 constants -->

The tail of an iteration starts one step later. Mapping commutes with taking the tail. The order of composition in the recursion makes these equations compute even at a variable index.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[HeadOfIterate,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[f, A -> A], Typed[x, A]}, StreamHead[IterateStream[f, x]] == x],
		{A, f, x} |-> "equalityReflexivity"[x]
	],
	TypeTheoryTheorem[TailOfIterate,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[f, A -> A], Typed[x, A]}, StreamTail[IterateStream[f, x]] == IterateStream[f, f[x]]],
		{A, f, x} |-> "equalityReflexivity"[IterateStream[f, f[x]]]
	],
	TypeTheoryTheorem[HeadOfMap,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[B, TypeUniverse[1]], Typed[f, A -> B], Typed[s, StreamOf[A]]}, StreamHead[MapStream[f, s]] == f[StreamHead[s]]],
		{A, B, f, s} |-> "equalityReflexivity"[f[StreamHead[s]]]
	],
	TypeTheoryTheorem[TailOfMap,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[B, TypeUniverse[1]], Typed[f, A -> B], Typed[s, StreamOf[A]]}, StreamTail[MapStream[f, s]] == MapStream[f, StreamTail[s]]],
		{A, B, f, s} |-> "equalityReflexivity"[MapStream[f, StreamTail[s]]]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 290 constants -->

## Equality by Bisimulation

A bisimulation is a relation on streams. Whenever it relates two streams, their heads agree and it relates their tails again. A proof of this condition gives two pieces of information at each step.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[StreamRelation, Typed[A, TypeUniverse[1]] |-> (StreamOf[A] -> StreamOf[A] -> TypeUniverse[0])],
	TypeTheoryDefinition[IsBisimulation, {TypedImplicit[A, TypeUniverse[1]], Typed[r, StreamRelation[A]]} |-> ForAll[{Typed[s, StreamOf[A]], Typed[t, StreamOf[A]]},
		r[s, t] \[Implies] StreamHead[s] == StreamHead[t] && r[StreamTail[s], StreamTail[t]]
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 292 constants -->

Prove agreement at index $n$ by induction on $n$. Leave both streams arbitrary in the induction hypothesis. At zero take the first part of the condition. At a successor apply the induction hypothesis to the tails, using the second part.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[BisimilarAt,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[r, StreamRelation[A]], Typed[step, IsBisimulation[r]], Typed[n, Naturals], Typed[s, StreamOf[A]], Typed[t, StreamOf[A]]},
			r[s, t] \[Implies] s[n] == t[n]
		],
		{A, r, step, n} |-> InductiveRecursor[Naturals][
			k |-> ForAll[{Typed[s, StreamOf[A]], Typed[t, StreamOf[A]]}, r[s, t] \[Implies] s[k] == t[k]],
			{s, t, pair} |-> "andEliminationLeft"[step[s, t, pair]],
			{k, previous} |-> Function[{s, t, pair},
				previous[StreamTail[s], StreamTail[t], "andEliminationRight"[step[s, t, pair]]]
			],
			n
		]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 293 constants -->

The prelude's `"functionExtensionality"` turns agreement at every index into equality of the functions.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[BisimilarStreamsEqual,
		ForAll[{Typed[A, TypeUniverse[1]], Typed[r, StreamRelation[A]], Typed[step, IsBisimulation[r]], Typed[s, StreamOf[A]], Typed[t, StreamOf[A]]},
			r[s, t] \[Implies] s == t
		],
		{A, r, step, s, t, pair} |-> "functionExtensionality"[Typed[n, Naturals] |-> BisimilarAt[A, r, step, n, s, t, pair]]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 294 constants -->

The first theorem gives equality at a chosen index. The second gives equality of streams.

```wl
Map[$TypeTheoryEnvironment, {BisimilarAt, BisimilarStreamsEqual}]
```

<!-- => {theorem BisimilarAt : ∀_A∶Type ∀_r∶StreamRelation[A] IsBisimulation[r] ⇒ ∀_n∶ℕ ∀_s∶StreamOf[A] ∀_t∶StreamOf[A] r[s, t] ⇒ s[n] == t[n], theorem BisimilarStreamsEqual : ∀_A∶Type ∀_r∶StreamRelation[A] IsBisimulation[r] ⇒ ∀_s∶StreamOf[A] ∀_t∶StreamOf[A] r[s, t] ⇒ s == t} -->

## Two Descriptions of the Even Numbers

Compare the formula $2n+x$ with the iteration that starts at $x$ and adds two. Taking tails changes the starting value, so the relation includes a pair for every $x$. A single constructor records which starting value the two streams share.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[AdvanceByTwo, Typed[x, Naturals] |-> 2 + x],
	TypeTheoryDefinition[DoublesFrom, {Typed[x, Naturals], Typed[n, Naturals]} |-> 2 n + x],
	TypeTheoryInductiveType[SameProgression, TypeSpecifier[{StreamOf[Naturals], StreamOf[Naturals]} -> TypeUniverse[0]], {
		PairedAt -> ForAll[{Typed[x, Naturals]}, SameProgression[DoublesFrom[x], IterateStream[AdvanceByTwo, x]]]
	}]
}]
```

<!-- => TypeTheoryEnvironment summary box: 299 constants -->

For the formula, taking the tail gives $2(n+1)+x$. Multiplication computes the first summand as $2n+2$. Associativity gives $2n+(2+x)$.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[TailOfDoubles,
		ForAll[{Typed[x, Naturals]}, StreamTail[DoublesFrom[x]] == DoublesFrom[AdvanceByTwo[x]]],
		x |-> "functionExtensionality"[Typed[n, Naturals] |-> "additionAssociativity"[2 n, 2, x]]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 300 constants -->

Rewrite the tail of the formula. The tail of the iteration computes directly. The constructor at $2+x$ then relates the two tails.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[PairedTails, TypeTheoryProof[
		ForAll[{Typed[x, Naturals]}, SameProgression[StreamTail[DoublesFrom[x]], StreamTail[IterateStream[AdvanceByTwo, x]]]],
		{"Introduce"[x], "Rewrite"[TailOfDoubles[x]], "Exact"[PairedAt[AdvanceByTwo[x]]]}
	]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 301 constants -->

There is only one way to construct a related pair. In that case the heads are $0+x$ and $x$. Combine their equality with the result for the tails.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[ProgressionBisimulation, IsBisimulation[SameProgression],
		{s, t, pair} |-> InductiveRecursor[SameProgression][
			{a, b, related} |-> StreamHead[a] == StreamHead[b] && SameProgression[StreamTail[a], StreamTail[b]],
			x |-> "andIntroduction"["additionZeroLeft"[x], PairedTails[x]],
			s, t, pair
		]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 302 constants -->

At $x=0$ the formula reduces to $2n$. Apply the bisimulation theorem to the pair at zero. The result is equality of the entire streams.

```wl
TypeTheoryProof[(Typed[n, Naturals] |-> 2 n) == IterateStream[AdvanceByTwo, 0], {
	"Exact"[BisimilarStreamsEqual[Naturals, SameProgression, ProgressionBisimulation, DoublesFrom[0], IterateStream[AdvanceByTwo, 0], PairedAt[0]]]
}]
```

<!-- => Proof complete -->

## A Search That May Not Stop

To search an iteration, test each value and stop at the first one that passes. Count one unit of fuel for each test. The answer has type [OptionType]() of [Naturals](). A successful test gives `"some"[x]`. After a failed test, continue with the next value and one less unit of fuel. At zero fuel the search returns `"none"` without testing the value.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[ChooseResult, {Typed[found, Booleans], Typed[x, Naturals], Typed[rest, OptionType[Naturals]]} |->
		InductiveRecursor[Booleans][OptionType[Naturals] &, rest, "some"[x], found]
	],
	TypeTheoryDefinition[SearchWithFuel, {Typed[test, Naturals -> Booleans], Typed[next, Naturals -> Naturals], Typed[fuel, Naturals]} |->
		InductiveRecursor[Naturals][
			(Naturals -> OptionType[Naturals]) &,
			x |-> "none",
			{k, previous} |-> (x |-> ChooseResult[test[x], x, previous[next[x]]]),
			fuel
		]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 304 constants -->

The prelude's `"equal"[x, 6]` is a Boolean comparison of natural numbers that the kernel computes on literals. The first three tests see 0, 2 and 4. A fourth test reaches 6. Compute the results side by side.

```wl
{
	NormalForm[TypeTheoryTerm[SearchWithFuel[x |-> "equal"[x, 6], AdvanceByTwo, 3, 0]]],
	NormalForm[TypeTheoryTerm[SearchWithFuel[x |-> "equal"[x, 6], AdvanceByTwo, 4, 0]]]
}
```

<!-- => {none ∶ OptionType[ℕ], some[6]} -->

A search halts if there is a finite amount of fuel for which it returns a value. To compare two runs, require the second to keep any answer the first produced. The recursor of [OptionType]() makes this condition true when the first run ran out of fuel, and an equation when it returned a value.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[SearchHalts, {Typed[test, Naturals -> Booleans], Typed[next, Naturals -> Naturals], Typed[x, Naturals]} |->
		Exists[{Typed[fuel, Naturals], Typed[value, Naturals]}, SearchWithFuel[test, next, fuel, x] == "some"[value]]
	],
	TypeTheoryDefinition[KeepsResult, {Typed[first, OptionType[Naturals]], Typed[second, OptionType[Naturals]]} |->
		InductiveRecursor[OptionType][TypeUniverse[0] &, True, value |-> second == "some"[value], first]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 306 constants -->

Four tests and the result 6 are witnesses. After `"Witness"` supplies them, reflexivity checks the resulting equation by computation.

```wl
TypeTheoryProof[SearchHalts[x |-> "equal"[x, 6], AdvanceByTwo, 0], {"Witness"[4, 6], "Reflexivity"}]
```

<!-- => Proof complete -->

First compare two runs that make the same test. If it fails, use the result for the rest of the search. If it succeeds, both return the current value.

Induct on the original fuel. At zero there is no answer to preserve. At a successor the induction hypothesis applies at the next value. Write the larger amount as $m+n$ so that addition computes on the induction variable $n$.

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem[SameChoice,
		ForAll[{Typed[found, Booleans], Typed[x, Naturals], Typed[a, OptionType[Naturals]], Typed[b, OptionType[Naturals]]},
			KeepsResult[a, b] \[Implies] KeepsResult[ChooseResult[found, x, a], ChooseResult[found, x, b]]
		],
		{found, x, a, b, keep} |-> InductiveRecursor[Booleans][
			c |-> KeepsResult[ChooseResult[c, x, a], ChooseResult[c, x, b]],
			keep,
			"equalityReflexivity"["some"[x]],
			found
		]
	],
	TypeTheoryTheorem[MoreFuelKeepsResult,
		ForAll[{Typed[test, Naturals -> Booleans], Typed[next, Naturals -> Naturals], Typed[m, Naturals], Typed[n, Naturals], Typed[x, Naturals]},
			KeepsResult[SearchWithFuel[test, next, n, x], SearchWithFuel[test, next, m + n, x]]
		],
		{test, next, m, n} |-> InductiveRecursor[Naturals][
			k |-> ForAll[{Typed[x, Naturals]}, KeepsResult[SearchWithFuel[test, next, k, x], SearchWithFuel[test, next, m + k, x]]],
			x |-> "trueIntroduction",
			{k, previous} |-> (x |-> SameChoice[test[x], x, SearchWithFuel[test, next, k, next[x]], SearchWithFuel[test, next, m + k, next[x]], previous[next[x]]]),
			n
		]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 308 constants -->

The theorem allows any number of extra tests.

```wl
$TypeTheoryEnvironment[MoreFuelKeepsResult]
```

<!-- => theorem MoreFuelKeepsResult : ∀_test∶ℕ → 𝔹 ∀_next∶ℕ → ℕ ∀_m∶ℕ ∀_n∶ℕ ∀_x∶ℕ KeepsResult[SearchWithFuel[test, next, n, x], SearchWithFuel[test, next, m + n, x]] -->

Compare the assumptions behind the two proofs. Equality of functions uses function extensionality, which the prelude derives from the rule for quotients. The proof about fuel uses only induction and computation.

```wl
{
	Keys[TypeTheoryAxiomClosure[TypeTheoryTerm[BisimilarStreamsEqual]]],
	Keys[TypeTheoryAxiomClosure[TypeTheoryTerm[MoreFuelKeepsResult]]]
}
```

<!-- => {{"quotientSoundness"},{}} -->

Omitting the bound leaves an unrestricted call to the function being defined. The environment rejects the definition. Its name is unavailable inside its own body. See [Paradoxes](tutorial/Paradoxes) for why such a restriction matters.

```wl
TypeTheoryEnvironment[{
	TypeTheoryDefinition[SearchWithoutFuel, {Typed[test, Naturals -> Booleans], Typed[next, Naturals -> Naturals], Typed[x, Naturals]} |->
		ChooseResult[test[x], x, SearchWithoutFuel[test, next, next[x]]]
	]
}]
```

<!-- => Failure["ElaborationFailed", ...] -->

## What Is Native and What Is Encoded

Natural numbers, functions, inductive types and their recursors are native. As [What the Rules Leave Out](tutorial/Foundations) explains, there is no native coinductive type of streams. Each stream here is productive because it supplies a value at every natural index. An observation computes by recursion on the index. To define a stream by its head and tail, we had to give the function that answers each index. Bisimulation became a theorem proved by induction and function extensionality.

Each bounded search is a total function. Termination of the unbounded search is a proposition about its finite runs. A success persists with more fuel. Running out of fuel leaves open what a longer run might find.

Restore the prelude.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
