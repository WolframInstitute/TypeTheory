---
Template: TechNote
Name: TensorKernels
Title: 29. Proving Tensor Kernels Correct and Fast
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/TensorKernels
Keywords: [tensor compiler, kernel, index arithmetic, Quotient, Mod, division with remainder, certificate, inductive type, cost semantics, roofline, lower bound, autotuning, pruning]
RelatedGuides: [TypeTheory, Proofs, IntegersAndRationals]
RelatedTutorials: [NumberTheory, TypeTheoryIntroduction, ProgramsAndProofs, AutomatedAnalysisAndDiscovery]
---

A tensor compiler turns a program on arrays into kernels: loops that read and write memory at addresses computed from the loop variables. A kernel can go wrong in two ways. It can compute something other than the program it came from, and it can run slower than the machine allows. The tensor compiler [thvm](https://github.com/sw1sh/thvm) states the facts that rule out both as theorems of TypeTheory. This tutorial proves some of each kind: the rules by which thvm's index simplifier rewrites addresses, one rewrite of a real kernel checked against them, what evaluating an address costs, the least time a run can take on a machine, and why a search for fast kernels may skip a candidate without compiling or timing it. TypeTheory's kernel checks every proof.

## Index Arithmetic

The loop variables of a kernel count up from $0$, so its addresses are arithmetic on natural numbers, and there C's `/` and `%` are [Quotient]() and [Mod](). The library environment `"NumberTheory"` defines both, with the theorems of division with remainder. Make it the default environment:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

Transposing a matrix of 4 rows and 8 columns, stored row after row, puts element $8 (i \bmod 4) + \lfloor i/4 \rfloor$ of the input at position $i$ of the result. The compiler splits the loop over $i$ into two loops, $i = a_0 \cdot 4 + a_1$ with $a_1 < 4$, and $\lfloor i/4 \rfloor$ becomes the quotient of $a_0 \cdot 4 + a_1$ by $4$, a function of the two loop variables:

```wl
TypeTheoryType[{Typed[a0, Naturals], Typed[a1, Naturals]} |-> Quotient[a0 4 + a1, 4]]
```

<!-- => ℕ → ℕ → ℕ -->

The simplifier rewrites it to $a_0$ by its rule `th.affinediv`: $\lfloor (x c + y)/c \rfloor = x$ where $y < c$. The library's `"quotientUnique"` says that where $n = s q + r$ with $r < s$, $q$ is the quotient:

```wl
$TypeTheoryEnvironment["quotientUnique"]
```

<!-- => theorem quotientUnique : ∀_n∶ℕ ∀_s∶ℕ ∀_q∶ℕ ∀_r∶ℕ r < s ⇒ n == s q + r ⇒ Quotient[n, s] == q -->

The rule follows, since $x c + y$ is $c x + y$ with the remainder $y$ below $c$. `"Apply"` reduces the goal by `"quotientUnique"` with $n = x c + y$, $s = c$, $q = x$ and $r = y$, given the hypothesis `h`, to that equation, which holds in every commutative semiring, so `"Ring"` proves it:

```wl
affineDivision = TypeTheoryProof[ForAll[{Typed[x, Naturals], Typed[c, Naturals], Typed[y, Naturals]}, y < c \[Implies] Quotient[x c + y, c] == x],
	{"Introduce"[x, c, y, h], "Apply"["quotientUnique"[x c + y, c, x, y, h]], "Ring"}]
```

<!-- => Proof complete -->

Keep the proof as a theorem of the default environment:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem["affineDivision", affineDivision]}]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

The environment states it:

```wl
$TypeTheoryEnvironment["affineDivision"]
```

<!-- => theorem affineDivision : ∀_x∶ℕ ∀_c∶ℕ ∀_y∶ℕ y < c ⇒ Quotient[x c + y, c] == x -->

The hypothesis does more than keep the divisor from $0$. With only a positive divisor, [TypeTheoryDetermine]() searches small numbers and finds a counterexample:

```wl
TypeTheoryDetermine[ForAll[{Typed[x, Naturals], Typed[c, Naturals], Typed[y, Naturals]}, 0 < c \[Implies] Quotient[x c + y, c] == x]]
```

<!-- => <|"Status" -> "Refuted", "Statement" -> ∀_x∶ℕ ∀_c∶ℕ ∀_y∶ℕ 0 < c ⇒ Quotient[x c + y, c] == x, "Proof" -> Proof complete, "Counterexample" -> <|"x" -> 0, "c" -> 1, "y" -> 1|>, "Witness" -> None, "Models" -> None, "Axioms" -> <||>, "Constructive" -> True, "ComputationallyDecidable" -> False, "Method" -> "InstanceSearch", "Details" -> <||>|> -->

With $c = 1$ and $y = 1$ the remainder is not below the divisor, and $(0 \cdot 1 + 1)/1$ is $1$, not $0$. TypeTheory's kernel decides the instance false, and the refutation is a theorem, the negation of the statement.

Its twin `th.affinemod`, $(x c + y) \bmod c = y$ where $y < c$, follows the same way from `"remainderUnique"`:

```wl
TypeTheoryProof[ForAll[{Typed[x, Naturals], Typed[c, Naturals], Typed[y, Naturals]}, y < c \[Implies] Mod[x c + y, c] == y],
	{"Introduce"[x, c, y, h], "Apply"["remainderUnique"[x c + y, c, x, y, h]], "Ring"}]
```

<!-- => Proof complete -->

Before the split, the simplifier recombines a quotient and a remainder into the number they came from, by its rule `th.recomb1`: $(n \bmod d)\, m + \lfloor n/d \rfloor\, w = n m$ where $w = d m$, which at $m = 1$ is $(n \bmod d) + \lfloor n/d \rfloor\, d = n$. It needs no bound on $d$, since by $0$ the quotient is $0$ and the remainder $n$. `"Have"` states the library's `"divisionIdentity"`, $n = d \lfloor n/d \rfloor + (n \bmod d)$, as `e`, `"Exact"` proves it, and `"PolynomialReduce"` proves the rule from `e` and the hypothesis `hw`, as a combination of the two:

```wl
TypeTheoryProof[ForAll[{Typed[n, Naturals], Typed[d, Naturals], Typed[m, Naturals], Typed[w, Naturals]}, w == d m \[Implies] Mod[n, d] m + Quotient[n, d] w == n m],
	{"Introduce"[n, d, m, w, hw], "Have"[e, n == d Quotient[n, d] + Mod[n, d]], "Exact"["divisionIdentity"[n, d]], "PolynomialReduce"}]
```

<!-- => Proof complete -->

thvm states every rule of its simplifier this way, over the integers, where C's division truncates toward zero. Checking each one found 13 rules that computed a wrong value for some inputs and 17 that could overflow where the original program did not. All are fixed, except six reassociations kept on purpose, as tinygrad, the compiler thvm follows, makes them too; they give the right value on hardware whose integer arithmetic wraps around.

## Addresses as Terms

thvm records each rewrite its simplifier makes, with the rule it applied, in a certificate. To check a rewrite, an address must be a term that TypeTheory can evaluate. Index expressions are an inductive type with a constructor for each operation, and a variable is a loop variable named by its number:

```wl
SetTypeTheoryEnvironment[{TypeTheoryInductiveType[IndexExpression, TypeUniverse[1], {
	IndexConstant -> ForAll[{Typed[n, Naturals]}, IndexExpression],
	IndexVariable -> ForAll[{Typed[k, Naturals]}, IndexExpression],
	IndexAdd -> ForAll[{Typed[a, IndexExpression], Typed[b, IndexExpression]}, IndexExpression],
	IndexMultiply -> ForAll[{Typed[a, IndexExpression], Typed[b, IndexExpression]}, IndexExpression],
	IndexQuotient -> ForAll[{Typed[a, IndexExpression], Typed[b, IndexExpression]}, IndexExpression],
	IndexRemainder -> ForAll[{Typed[a, IndexExpression], Typed[b, IndexExpression]}, IndexExpression]
}]}]
```

<!-- => TypeTheoryEnvironment summary box: 941 constants -->

The value of an expression, where $g$ gives each loop variable its value, is a recursion over the expression that reads each constructor as its operation. The cases of the operations take the two operands and their values, `u` and `v`:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[IndexValue, {Typed[g, Naturals -> Naturals], e} |->
	InductiveRecursor[IndexExpression][Naturals &, n |-> n, k |-> g[k], {a, b, u, v} |-> u + v, {a, b, u, v} |-> u v,
		{a, b, u, v} |-> Quotient[u, v], {a, b, u, v} |-> Mod[u, v], e]]}]
```

<!-- => TypeTheoryEnvironment summary box: 942 constants -->

It takes the values of the loop variables and an expression to a natural number:

```wl
TypeTheoryType[IndexValue]
```

<!-- => (ℕ → ℕ) → IndexExpression → ℕ -->

The address of the transpose before the rewrite, $\lfloor (a_0 \cdot 4 + a_1)/4 \rfloor$, as the certificate records it, is an index expression:

```wl
TypeTheoryType[IndexQuotient[IndexAdd[IndexMultiply[IndexVariable[0], IndexConstant[4]], IndexVariable[1]], IndexConstant[4]]]
```

<!-- => IndexExpression -->

Checking the rewrite means proving that the two sides have the same value wherever $g(1)$, the value of $a_1$, is below its extent, $4$. By the recursion, the value of the left side is the quotient in `"affineDivision"`, so `"Exact"` proves it by the theorem at $x = g(0)$, $c = 4$ and $y = g(1)$, given the hypothesis `h`:

```wl
TypeTheoryProof[ForAll[{Typed[g, Naturals -> Naturals]}, g[1] < 4 \[Implies]
		IndexValue[g, IndexQuotient[IndexAdd[IndexMultiply[IndexVariable[0], IndexConstant[4]], IndexVariable[1]], IndexConstant[4]]] == IndexValue[g, IndexVariable[0]]],
	{"Introduce"[g, h], "Exact"["affineDivision"[g[0], 4, g[1], h]]}]
```

<!-- => Proof complete -->

The statement is built from the two sides the certificate records, not from the rule it names, so a wrong name cannot make a false step pass. thvm replays whole certificates this way, over the integers with C's division and comparisons.

## The Cost Beside the Value

Evaluating an address costs work: one unit for each operation, besides what its operands cost. The cost is a second recursion over the same expressions:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[IndexCost, e |->
	InductiveRecursor[IndexExpression][Naturals &, n |-> 0, k |-> 0, {a, b, u, v} |-> u + v + 1, {a, b, u, v} |-> u + v + 1,
		{a, b, u, v} |-> u + v + 1, {a, b, u, v} |-> u + v + 1, e]]}]
```

<!-- => TypeTheoryEnvironment summary box: 943 constants -->

The rewrite by `"affineDivision"` never costs more, whatever its operands are. The cost of the left side is three operations besides the costs of its operands, as `"Change"` states, and `"LinearArithmetic"` compares the two:

```wl
TypeTheoryProof[ForAll[{Typed[a, IndexExpression], Typed[b, IndexExpression], Typed[c, IndexExpression]},
		IndexCost[a] <= IndexCost[IndexQuotient[IndexAdd[IndexMultiply[a, c], b], c]]],
	{"Introduce"[a, b, c], "Change"[IndexCost[a] <= IndexCost[a] + IndexCost[c] + 1 + IndexCost[b] + 1 + IndexCost[c] + 1], "LinearArithmetic"}]
```

<!-- => Proof complete -->

thvm computes the value and the cost in one recursion that returns both, and proves the cost the same for every value of the loop variables. Here that holds by construction: `IndexCost` takes no $g$, so the cost of an address depends on its shape, not on the data it indexes.

## The Least Time a Run Can Take

A machine can do only so much in one cycle. If $u(s)$ is how much of one resource, such as bytes stored, the machine uses in cycle $s$, a run of $t$ cycles uses $\sum_{s<t} u(s)$:

```wl
SetTypeTheoryEnvironment[{TypeTheoryDefinition[UsageTotal, {Typed[u, Naturals -> Naturals], t} |->
	InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> r + u[k], t]]}]
```

<!-- => TypeTheoryEnvironment summary box: 944 constants -->

If no cycle uses more than $c$, then $t$ cycles use at most $c t$. The proof is by induction on $t$. At $0$ cycles both sides compute to $0$, as `"Change"` states. In the step to $k + 1$ cycles, `"Have"` bounds cycle $k$ and the cycles before it by the hypothesis `h`, the induction hypothesis `ih` bounds the total of the first $k$ cycles, and `"Change"` writes the total of $k + 1$ cycles as that total plus cycle $k$:

```wl
capacityBound = TypeTheoryProof[ForAll[{Typed[u, Naturals -> Naturals], Typed[c, Naturals], Typed[t, Naturals]},
		ForAll[{Typed[s, Naturals]}, s < t \[Implies] u[s] <= c] \[Implies] UsageTotal[u, t] <= c t],
	{"Introduce"[u, c, t], "Induction"[t],
		"Introduce"[h], "Change"[0 <= c 0], "NonlinearArithmetic",
		"Introduce"[k, ih, h],
		"Have"[hk, u[k] <= c], "Apply"[h], "LinearArithmetic",
		"Have"[hs, ForAll[{Typed[s, Naturals]}, s < k \[Implies] u[s] <= c]], "Introduce"[s, hlt], "Apply"[h], "LinearArithmetic",
		"Have"[hi, UsageTotal[u, k] <= c k], "Exact"[ih[hs]],
		"Change"[UsageTotal[u, k] + u[k] <= c k + c], "LinearArithmetic"}]
```

<!-- => Proof complete -->

Keep the proof as a theorem, for the next one to use:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem["capacityBound", capacityBound]}]
```

<!-- => TypeTheoryEnvironment summary box: 945 constants -->

The environment states it:

```wl
$TypeTheoryEnvironment["capacityBound"]
```

<!-- => theorem capacityBound : ∀_u∶ℕ → ℕ ∀_c∶ℕ ∀_t∶ℕ (∀_s∶ℕ s < t ⇒ u[s] ≤ c) ⇒ UsageTotal[u, t] ≤ c t -->

So a run of $t$ cycles that must use $w$ of the resource has $w \le c t$, and its time is at least $w/c$. `"Exact"` chains the hypothesis `hw`, $w \le \sum_{s<t} u(s)$, with `"capacityBound"` by `"lessEqualTransitivity"`:

```wl
roofline = TypeTheoryProof[ForAll[{Typed[u, Naturals -> Naturals], Typed[c, Naturals], Typed[t, Naturals], Typed[w, Naturals]},
		ForAll[{Typed[s, Naturals]}, s < t \[Implies] u[s] <= c] \[Implies] w <= UsageTotal[u, t] \[Implies] w <= c t],
	{"Introduce"[u, c, t, w, h, hw], "Exact"["lessEqualTransitivity"[hw, "capacityBound"[u, c, t, h]]]}]
```

<!-- => Proof complete -->

The same holds for each resource, operations and loads as well as stores, so the largest of these quotients is a floor no run beats. Keep this proof as a theorem too:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem["roofline", roofline]}]
```

<!-- => TypeTheoryEnvironment summary box: 946 constants -->

The environment states it:

```wl
$TypeTheoryEnvironment["roofline"]
```

<!-- => theorem roofline : ∀_u∶ℕ → ℕ ∀_c∶ℕ ∀_t∶ℕ ∀_w∶ℕ (∀_s∶ℕ s < t ⇒ u[s] ≤ c) ⇒ w ≤ UsageTotal[u, t] ⇒ w ≤ c t -->

A transpose of a matrix of 2048 by 2048 numbers of 4 bytes each stores $2^{24}$ bytes. On a core that stores at most 32 bytes per cycle, no run of it is shorter than $2^{19}$ cycles. `"Have"` states what `"roofline"` gives, $2^{24} \le 32 t$, `"Exact"` proves it from the hypotheses `h` and `hw`, and `"LinearArithmetic"` divides by $32$:

```wl
TypeTheoryProof[ForAll[{Typed[u, Naturals -> Naturals], Typed[t, Naturals]},
		ForAll[{Typed[s, Naturals]}, s < t \[Implies] u[s] <= 32] \[Implies] 16777216 <= UsageTotal[u, t] \[Implies] 524288 <= t],
	{"Introduce"[u, t, h, hw], "Have"[hb, 16777216 <= 32 t], "Exact"["roofline"[u, 32, t, 16777216, h, hw]], "LinearArithmetic"}]
```

<!-- => Proof complete -->

## Pruning a Search

thvm's autotuner times candidate schedules of a kernel and keeps the fastest. The floor lets it skip a candidate without compiling it: one whose floor exceeds the best time so far by more than a tick of the timer cannot be faster. With $m(i)$ the measured time of candidate $i$ and $f(i)$ its floor, in ticks, where no measurement falls more than a tick below its floor, `"Have"` takes the hypothesis `h` at $j$, and `"LinearArithmetic"` chains $m(b) + 1 < f(j) \le m(j) + 1$:

```wl
TypeTheoryProof[ForAll[{Typed[m, Naturals -> Naturals], Typed[f, Naturals -> Naturals], Typed[b, Naturals], Typed[j, Naturals]},
		ForAll[{Typed[i, Naturals]}, f[i] <= m[i] + 1] \[Implies] m[b] + 1 < f[j] \[Implies] m[b] < m[j]],
	{"Introduce"[m, f, b, j, h, hj], "Have"[hf, f[j] <= m[j] + 1], "Exact"[h[j]], "LinearArithmetic"}]
```

<!-- => Proof complete -->

The proofs are done, so make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Further Reading

thvm's libraries are lists of declarations like the ones above, in the [thvm repository](https://github.com/sw1sh/thvm):

- `tests/atp/uop_rules/UOpCertificate.wl` evaluates index expressions over the integers, with C's truncating division, comparisons and selections, and replays whole certificates of the simplifier.
- `tests/atp/kernel_cost/KernelCost.wl` computes the cost as a writer beside the value, proves it the same for every value of the loop variables, and proves a cost bound for each rule of the simplifier.
- `tests/atp/kernel_cost/Roofline.wl` holds the bound above and proves that an affine address whose coefficients each exceed the span of the ones before it reads a distinct element at each point of its loops, which is how a kernel's distinct bytes are counted.
- `tests/atp/float_rounding/SmallFloats.wl` gives the values of the small floating-point formats of kernels, BF16, FP16, FP8 and the elements of NVFP4, and bounds the error of rounding to them, for every mantissa width at once.

The [research notes](https://github.com/sw1sh/thvm/blob/main/docs/research/formal_kernels.md) describe each step with its results.
