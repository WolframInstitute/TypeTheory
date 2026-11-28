# Large literals in elaboration and definitional equality: design note

Status: (1) built (4c9cdc8). (2) built and approved by Stephen, 2026-11-07: the offset rule, read through Plus, the registration check that justifies it, and literal values read by offsets (see Result of (2)). Items (1) and (2) of the TypeTheory kernel findings. (3), arithmetic on stuck terms with literals, proposed 2026-11-16 for review.

## What the measurements show

The two items have different causes, and only (2) is in the trusted kernel.

**(1) `Typed[2^k, Integers]`: elaboration reduces without caches.**
- Case: `TypeTheoryType[Typed["equalityReflexivity"["true"], "integerLessEqualQ"[Typed[5, Integers], Typed[2^k, Integers]] == "true"], env]`.
- Time: 1.0 s at k = 11, 2.0 s at k = 12, 31 s at k = 16.
- Calls to `weakHeadNormalForm` grow as 2^k: 1465, 5345 and 20745 at k = 6, 8 and 10. `definitionallyEqualQ` stays at 30 calls.
- Every one of those calls runs with `$weakHeadNormalFormCache` inactive. The stacks show `finishElaboration` → `propositionPreferred` → `finishApplication`: elaboration unifying the application's type with the expected one. The final kernel check makes none of them.
- `integerPower` on quotient classes builds pairs whose components repeat the term below. Without a cache, each projection reduces that term again, so the work doubles at each step.
- With the kernel's caches around the same query, it takes 0.02 s at k = 12, 0.03 s at k = 16 and 0.08 s at k = 63.

**(2) A literal offset in definitional equality: a descent of c steps.**
- `DefinitionallyEqualQ` of `m |-> (0 + (m + c)) + 0` and `m |-> m + c` takes 0.17, 0.33, 0.56 and 0.84 s at c = 250, 500, 1000 and 2000: linear in c.
- Inside the `LinearArithmetic` lemma at c = 2^63, 15 s hold 207595 calls to `weakHeadNormalForm` and 207559 literal operations, one step each, without end.
- The heads are equal (`Plus`) and the arguments differ, so `+` unfolds. It recurses on its second argument, the literal, one successor at a time: `m + c` is `successor[m + (c - 1)]`, and so on c times, down to `0 + m` against `m`, which isn't definitional anyway.
- Caching does not help: each step's term is new.
- Lean's kernel meets the same shape and avoids it with an offset rule (`is_def_eq_offset_nat`): it compares `x + k` with `y + k'` by their offsets, without unfolding k times.

## Result of (1)

A fresh cache per query was not enough: 2^12 still took 2.0 s and 2^16 31 s. The repeated work spans queries, as
unify asks about the same closed subterms again and again. The condition that is safe is narrower: cache only terms
with no metavariable, whose reduction and type no assignment changes, for the whole elaboration
(`$cacheClosedTermsOnly`). The trusted check after elaboration starts from fresh caches. Measured: 2^12 in 0.05 s, 2^16
in 0.06 s, 2^63 in 0.3 s. Checked: with `TYPETHEORY_CHECK_QUERIES=True` every elaboration asserts that no cache
remembers a term with a metavariable, and the suite passes 456/456 with it on. The suite run with elaboration's caching
on and forced off (`TYPETHEORY_ELABORATION_CACHES=Off`) logs 2460 checked results, which are byte for byte the same
once the identifiers and Module symbols are numbered by first appearance.

## Result of (2)

Built as in the routes below, with one more change the lemma showed. The c = 2^63 lemma did not finish with the rule
alone. Its descent was in the literal extension: to compute `0 + (m + c)`, `literalOperationResult` asks whether `m + c`
is a literal, and `literalValue` took its weak head normal form and peeled successors one at a time, 2^63 of them,
before it reached the base `m` and gave None.

`literalValue` now reads a term's offset first, with the reading of the rule, `{base, k}`, and then reduces the base and
reads it again: the value is k over zero, k more than the base's value, or None once a base reduces no further and is
no literal, zero or successor. Each step is literal semantics, the constructor, or one of the two equations of addition.
**So the registration check carries `literalValue` too:** an addition that fails the equations would make the literal
values wrong, not only the definitional equalities. The `reduced === base` check stops the loop on a stable weak head
normal form. It is complete because a stuck base made the old loop end in None as well.

Measured, with the values injected by `With`:
- the measured case, `(0 + (m + c)) + 0` against `m + c`: 0.007 s at c = 2000 and at c = 2^63 (0.84 s at c = 2000 before);
- (1): 2^12, 2^16 and 2^63 in about 0.01 s each;
- the c = 2^63 lemma: 0.035 s, under a 2 GB memory limit; with the rule alone it aborted at 60 s. It is a test in
  `Checking/NaturalNumbers.wlt`.

`scripts/offset_agreement.wls` checks the agreement: the 38025 pairs of the test of agreement below, with the rule on and
off, agree, 801 of them equal; the literal values of their 195 terms and of the 38025 sums agree with peeling, 1560
integers and 36660 None; and 120 terms with random offsets up to 2^64, which peeling cannot finish, have the offsets'
sums for values. The suite has the pairs of offsets 0 to 4. Elaboration's `unify` gives two terms with no metavariable
to the kernel's definitional equality, so a forged `x + 2^63 == x + 2^63 + 1` is a type mismatch, not a recursion limit.

Two corrections followed, approved 2026-11-07. `literalValue` recursed once per reduction, so a value many
reductions deep, as `Twice[1000]` of a recursion by two successors, reached the recursion limit: it now reads in a loop,
as the old peeling did. And `literalValues` gives None at once when an argument is stuck, read without reducing: a
variable without a value, a successor of one, or a sum by the registered addition with one, since a sum is a literal only
where both sides are, by the checked equations. Without it, `X * N` unfolded into `Plus[ℕ_rec[..., N - 1], X]` was reduced
N deep before the variable sum `X` was seen, which a certificate of `LinearArithmetic` with a coefficient that grows with
the constant met. The script also checks that every term read as stuck has no literal value by peeling: all 36660 of
the None values are read as stuck.

Then the ordering, approved 2026-11-07, which the machine layer's bound needed: a natural number below 2^63 is in the
range of the machine integers. Its check took `literalValue` of the first component of the pair of `m + 2^63`. Weak head
reduction projected out `Plus[m, 2^63]` and went on: the literal operation failed, as `m` is a variable, and the
definition unfolded into its recursor, whose iota on the literal exposed one successor, so the offset was no longer
readable and 2^63 successors were peeled one by one. Lazy delta unfolded the addition in definitional equality the same
way, before the rule could read through it.

- **The registered addition reduces by its two checked equations, its recursion folded,** never into its recursor:
  with the second argument reduced, `t + zero` is `t`, `t + n` for a literal `n > 0` is `successor[t + (n - 1)]`,
  `t + successor[s]` is `successor[t + s]`, and `t + s` stays as it is where `s` is stuck. Each result is the same sum by
  one equation; the recursor reaches a constructor exactly where the second argument does, and the same one. So every
  later reading, `literalValue`, the offset rule and lazy delta, still sees the offset. Lazy delta still unfolds a stuck
  addition as any definition, so a sum written as its recursor is equal to it. `$foldedAddition` turns it off for the
  agreement test.
- **The registered multiplication and power reduce by their checked equations where the second argument reduces to
  zero or a successor** (post-0.65.0 batch, 2026-11-27, approved by Stephen for review): `t * 0` is `0`,
  `t * successor[s]` is `t * s + t`, `t ^ 0` is `1` and `t ^ successor[s]` is `t ^ s * t`, the sum and product the
  registered ones, in weak head reduction and in lazy delta alike (`productReduct`, `unfoldedConstant`). Six theorems of
  the grh-lean development reached the recursion limit without it: Lean compiles `Nat.mul` and `Nat.pow` from structural
  recursion, the first of the pairs a recursor builds of the values below each call, so unfolding a product by
  `x + 100000001` forced the product at every predecessor first, each inside the last. A positive literal and a stuck
  argument stay with the definition, as before: peeling a literal by the equation turned `x^3 2^63` against
  `x^2 2^63`, which the recursors on the literal decide by their steps, into the products at each predecessor in turn.
  `$foldedProducts` turns it off for the agreement test; `A-multiplication-and-a-power-compiled-from-structural-recursion-reduce-by-their-equations-folded`
  checks the compiled shape. Unequal factors times `y + 100000001`, `x^3 (y + 100000001)` against
  `x^2 (y + 100000001)`, still reach the recursion limit, folded or not. The same batch unfolds the registered addition by its
  equations in lazy delta too, where its second argument reduces to zero, a successor or a positive literal
  (`unfoldedConstant`): lazy delta called `unfoldDefinition` directly, so the folded addition held only in weak head
  reduction. A seventh shard showed it: the product fold turned `1500000 (y + 1)` into `1500000 y + 1500000`, and
  comparing two such sums unfolded Lean's compiled `Nat.add` by the literal, 442 nested comparisons deep before the
  limit. Folded, the offset rule reads the 1500000 at once. A stuck addition still unfolds as any definition.
  `An-addition-compiled-from-structural-recursion-unfolds-by-its-equations-in-lazy-delta` checks it. The last of the
  seven shards then looped instead: products of literals such as 10^10 by `s + k` were peeled one successor a round,
  1.1 million additions in 14 minutes and 8 GiB in 80. A product by a positive literal `c` now reads the whole offset
  `k` of its second argument at once, `c (s + k)` as `c s + c k` (`literalFactorProduct`, approved by Stephen only for a
  literal factor): `k` steps of `c successor[u] = c u + c`, each with `c` steps of the addition by the literal `c`, give
  its `k c` successors. A factor that is no literal takes no shortcut: `((t s + t) + t) ...` is `t s + k t` only by the
  associativity of addition, a theorem. `A-product-by-a-literal-reads-the-offset-of-its-second-argument-at-once` checks
  both, and the agreement script compares products of 2 and 7 by `y + n` with their unfolded chains.
- **The offset rule is a loop,** at one depth: both offsets positive, the smaller is stripped; one offset 0 over a base
  that is not zero, against a positive one, that base is reduced and read again; two numerals are decided by their
  numbers; and what is left once neither side has an offset to strip is compared once by general definitional equality.
  A rule that recursed once per round overflowed the stack of W15 (w15-bugs §69): `Twice[2900] + 1` against 5801, 1450
  rounds, crashed the process.
- **A reading that took a step is compared at once** (task 56, approved by PureMathLead, 2026-11-14). `t 2082 + 0`
  against `t 2082` read the same offsets, 0 over `t 2082`, so the rule decided nothing and lazy delta unfolded the
  product, the higher definition, one unit of 2082 at a time past the recursion limit. Where a side's reading has offset
  0 over a base that is not zero and not the side itself, the reading dropped an addition of zero, and the bases, parts
  of the sides that read as themselves, are compared once by general definitional equality before lazy delta
  (`offsetStepQ`). A reading with successors left takes no such step: written back, `t + k` reduces to a successor that
  reads as `t + k` again, which a first version looped on.
- **A closed term of registered operations on literals reads as the literal it computes** (`closedLiteral`): `0 32` as
  0, so `t 2082 + (0 + 0 32)`, the shape a `"NonlinearArithmetic"` proof's term has, reads as `t 2082`. The value is the
  role's function on the integers, the arithmetic of `literalOperationResult` at a weak head normal form and of
  `literalFolded` at beta; an operation no role registers, an opaque one among them, or a part that is no literal leaves
  the term as it is.
- **A beta-redex is stuck where its reduct is** (`stuckQ`): the literal extension reading the value of
  `(x |-> x 2082)[n n]` reduced it with its definitions, a unit of 2082 at a time; stuck only declines that computation,
  so taking a redex for its reduct accepts nothing more.

  Measured on pod 4: the twelve probes in 11-56 ms on both kernels, where eleven ran out of recursion; the 36-module
  cone accepted constant by constant on both kernels, 1366 s in the Wolfram Language kernel against 1381 s before;
  task 52's three proofs with large literals read back. Lean's kernel checks the probes and the first of those proofs
  through LeanLink's export; the other two stop in Lean's elaborator, which unfolds the exported `TypeTheory.Times` a
  unit at a time, as no literal arithmetic is Lean's for it.

Measured: the three bridge lemmas on the literal 2^63 in 0.41 s together (aborted at 300 s and 2.3 GB before);
`Twice[2900] + 1` against 5801 and 5802 in 0.94 s, `Twice[20000] + 1` in 6.5 s. The agreement script adds 150 additions
written as their recursor, applied to a successor, inside a sum and under a successor, which are equal, and with a step of
two successors, which are not, but where the recursion takes no step: with the rule and the folded addition on and with
both off, all of them agree with each other and with what is expected, and so does everything else in the script.

## Registrations and the trusted base

Approved by Stephen, 2026-11-07, after a registration proved `False` with an empty axiom closure: a projection
registered as the greatest common divisor computes `FirstNumber[2, 3]` as 1 on literals, and unfolds to 2, so
`1 == 2`. The rule since:

- **Checked:** an operation with defining equations is checked against them by computation, for variables, when it is
  registered, and refused where one fails. The equations are those the prelude's definitions satisfy:
  - addition: `t + zero == t`, `t + successor[s] == successor[t + s]`;
  - multiplication: `t * zero == zero`, `t * successor[s] == t * s + t`, with an addition registered;
  - power: `t ^ zero == successor[zero]`, `t ^ successor[s] == t ^ s * t`, with a multiplication registered;
  - subtraction: `t - zero == t`, `t - successor[s] == predecessor[t - s]`, the predecessor by the recursor;
  - equality and order: `equal` and `lessEqual` on `zero` and successors, in four and three equations;
  - remainder and quotient, by recursion on the dividend with the divisor `s` fixed, with an equality registered, the
    quotient with a remainder too, and the choice by the recursor of the Booleans the equality gives:

        remainder[zero, s] == zero
        remainder[successor[t], s] == if equal[successor[remainder[t, s]], s] then zero else successor[remainder[t, s]]
        quotient[zero, s] == zero
        quotient[successor[t], s] == if equal[successor[remainder[t, s]], s] then successor[quotient[t, s]] else quotient[t, s]

    With `s` zero the remainder plus one is never `s`, which gives Lean's `t % 0 = t` and `t / 0 = 0`.

  An operation equal to the prelude's only by a proof, as `isZero[(m - n) + (n - m)]` for equality, fails its
  equations: the kernel computes the role on literals, which must agree with what the definition computes.
- **Refused or trusted:** where the equations fail, an operation of a role the kernel reads terms through, addition for
  the offset rule, and multiplication, power, subtraction, equality and order, is refused. A quotient or a remainder is
  accepted and trusted: Lean's `Nat.div` and `Nat.mod` are defined by well-founded recursion, which does not compute on
  a variable, so the bridge from Lean is honest only by reporting them. Approved by Stephen, 2026-11-07.
- **Trusted:** an operation without equations, the greatest common divisor, the logarithm, the bitwise operations and
  the shifts, is accepted and trusted, as Lean's kernel trusts GMP. A trusted registration stays a trusted assumption:
  `TypeTheoryAxiomClosure` names it, as `"Registration"`, wherever a proof rests on it, so every role is either checked
  or in the closure. Whether a quotient or a remainder is trusted is decided where the closure asks, by its equations
  in the environment, so the natural numbers an environment stores keep their form. The prelude registers none of
  these. The greatest common divisor can follow by Euclid's equations, `gcd[zero, s] == s` and a step through the
  remainder.
- **The closure** names every trusted assumption a proof rests on: axioms, rewrite rules and unchecked registrations.
  An empty closure means the proof rests on the kernel alone.

## Routes

**(1): elaboration only, no trusted code changed.**
- Elaboration runs each kernel query it makes (`weakHeadNormalForm`, `inferType`, `definitionallyEqualQ`) in a fresh cache scope of its own: `Block`ed caches, `<||>`, per query.
- `unify` already does this for one call (`Elaboration.wl`, `withKernelCaches[definitionallyEqualQ[…]]`).
- Why per query: reduction reads `$metavariableAssignments` (`TypeChecking.wl`, `reduceSpine` of an assigned metavariable), and assignments change and are undone between queries (`attemptOrRestore`). Within one query they don't change, since no query assigns. So an entry made in a query is valid for the whole of that query.
- The check in `finishElaboration` gets a fresh scope too. Today it calls `withKernelCaches`, which reuses an enclosing scope; it should `Block` the caches to `<||>`, so the trusted check never reads an entry made during elaboration.
- Soundness: the trusted code is unchanged, and so are its results. A cache entry is a result the kernel's own functions derived, keyed by structural identity (`{environment, term}`, `{environment, a, b}`), and used only inside the query that derived it. Elaboration's output is still checked by the kernel, from empty caches.

**(2): your route (b) narrowed to an offset rule, in the trusted kernel.** Route (a) does not apply: no subterm repeats in the descent.
- **Scope:** a new case of `definitionallyEqualCases` for the registered natural numbers only, as Lean's.
- **Offset form:** a term written as a base and an offset, `offset[t] = {base, k}`, read off by:
  - a literal n is `{zero, n}`;
  - `successor[t]` is `offset[t]` with k + 1;
  - the registered `Plus[t, s]` with `offset[s] = {b, k}`, k > 0, is `{Plus[t, b], k}`, and `{t, k}` where b is `zero`;
    `Plus[t, s]` with `offset[s] = {zero, 0}` is `offset[t]`;
  - anything else is `{t, 0}`.

  Reading offsets through `Plus` is what makes the rule finish on the case measured: `(0 + (m + c)) + 0` is
  `{0 + m, c}` and `m + c` is `{m, c}`, so one step strips c and compares `0 + m` with `m`, which the normal path refuses
  at once. Without it, each round exposes one successor of the left side, and the rule takes c rounds.
- **What justifies reading through `Plus`:** the two defining equations of addition, `Plus[t, zero] ≡ t` and
  `Plus[t, successor[s]] ≡ successor[Plus[t, s]]`. Registration today trusts the addition only to compute on literals
  as integer addition does, which does not imply them on open terms; an addition by recursion on its first argument
  satisfies the literal condition and not the equations. So `registerNaturalNumbers` (trusted) checks both equations by
  definitional equality, for fresh variables t and s, when an addition is registered, and refuses the registration
  where they fail. The offset rule then shortcuts k uses of equations the kernel has checked itself.
- **The rule**, for `a` and `b` with offsets `{x, k}` and `{y, k'}`:
  - both offsets positive: strip m = min(k, k') from both, and compare `x` with offset k − m against `y` with offset k' − m, written back in offset form, by general definitional equality. This is progress: it is m successor steps on each side, removed by constructor injectivity.
  - both bases `zero`, both sides literals or successors of them: decide k == k' directly.
  - one offset 0 over a base that is not `zero`: the rule does not apply. The normal path reduces that side to weak head normal form. If it becomes a successor or a literal, the rule applies on the next round with a positive offset; if it is stuck, the comparison goes on as today.
  The literal arithmetic is on k and k' only, Wolfram Language integers, as the registered operations already compute on literals.
- **Agreement with unfolding:** each step of the rule is a step the kernel takes itself:
  - `Plus[t, n + 1]` unfolds by the definition of `Plus`, recursion on its second argument, to `successor[Plus[t, n]]`;
  - `successor[s] ≡ successor[s']` iff `s ≡ s'`, by constructor injectivity in defeq: same constructor, compare arguments;
  - a literal `n + 1` is `successor[n]` (`NaturalNumbers.wl`).

  So the rule decides what k ↑ k' steps of unfolding would decide, and doesn't decide anything else.
- **The test of agreement**, as you asked:
  - Small range: every pair of terms from bases {zero, x, y, successor[x], x + y} with offsets 0..12, built in each of the three offset forms, compared with the rule on and off. The off path is today's unfolding, which terminates in this range. The results must be equal.
  - Random large: offsets up to 2^64, checked by an independent route. Two terms with a common base and offsets k and k' must be equal iff k == k'; with different variable bases, never.
  - Forged-proof tests: an equation that holds only after a nonzero offset difference, `x + 5 == x + 6`, must stay rejected. So must `Typed["equalityReflexivity"[x + 5], x + 5 == y + 5]` for distinct variables x and y.
  - Registration: an addition by recursion on its first argument, which computes the literals right, is refused, with
    the equation that fails named; the prelude's and the integers' registrations pass.
  - Termination, for the third case: `t` against `x + 3`, where `t` is a term whose weak head normal form is a successor, a definition unfolding to `successor[successor[successor[x]]]`, which must be found equal; and where `t` is stuck, an application of a variable, which must be found unequal, with no loop. Both run under a time limit.

## Acceptance

- `2^16` under a second, and `2^63` finishing: (1).
- The `c = 9223372036854775808` lemma under a set memory cap, `MemoryConstrained` inside plus the outside footprint watchdog: (2).
- The whole TypeTheory suite unchanged, today 456 of 456.

Order: (1) first, since it touches no trusted code; then (2), after this note is reviewed.

## (3) Arithmetic on stuck terms with literals

Status: approved by Stephen 2026-11-16, (B) then (A), after 0.52.0, with the conditions written into (A) and the tests
below. Task 56 reopened as one item with task 87's kernel side: arithmetic on terms that do not reduce, with large
literals, decided without unary unfolding.

### What the measurements show

Definitional equality in the prelude today (`probe-stuck.wls` in the job's scratch; 20 s and 1 GB per case):

| Case | K = 10 | K = 1000 | K = 2^63 |
|---|---|---|---|
| `x K` against `x K` | True | True | True |
| `x K + 0` against `x K` | True | True | True |
| `x K` against `y K` (not equal) | False | RecursionLimit | RecursionLimit |
| `x K` against `x (K + 1)` (not equal) | False | RecursionLimit | RecursionLimit |
| `Length[m] K + 0` against `Length[m] K` | True | RecursionLimit | RecursionLimit |
| `(Length[m] + 1) K + 0` against `(Length[m] + 1) K` | True | RecursionLimit | RecursionLimit |
| `Length[m]^K + 0` against `Length[m]^K` | True | RecursionLimit | RecursionLimit |
| `Length[m] K` against `Length[l] K` (not equal) | False | RecursionLimit | RecursionLimit |

Each failure comes within 0.5 s: the recursion limit, not the time. Two causes:

- **(B) A stuck term that is not a variable.** `stuckQ` reads a term as no literal without reducing it: a variable
  without a value, a successor of one, a sum, product, power or difference of stuck parts by the registered operations,
  a beta-redex by its reduct. `Length[m]`, a definition whose recursor is stuck on the variable `m`, is none of these.
  So `literalValue` of `Length[m] K` reduces it: the product's recursor on the literal exposes `Length[m] (K - 1) +
  Length[m]`, whose value `literalValues` reads argument by argument, the left one first, K levels down before it
  meets `Length[m]`, which has none. For variables the same shape was the 0.46.0 fix; it did not reach other stuck
  terms. Task 87's `"LinearArithmetic"` certificates met it with multipliers near 3 2^63.
- **(A) Two different stuck products.** `x K` against `y K`: the heads are the same definition, the arguments differ,
  and lazy delta unfolds both products, `x (K - 1) + x` against `y (K - 1) + y`; the sums compare their first
  arguments first, so the descent is K levels before `x` meets `y`. Even for variables, a product by a literal is decided
  unequal only by unfolding the literal. A real statement with a large constant and a mistake in it gives a recursion
  limit, which says only that the kernel did not finish, where it should say that the sides differ.

### (B) A term whose weak head normal form is neutral is stuck

`stuckQ` of an application whose spine head is a constant that no role names, or a recursor or a projection, takes
the term's weak head normal form, the kernel's own reduction, cached, and reads the result as stuck where it is
**neutral**: a variable without a value, or an application whose spine head is one; an axiom or an opaque constant,
applied; a recursor or a projection applied to a major premise that is itself neutral. The rest of `stuckQ` stays.

- **Soundness.** Stuck only declines the computation on literals; the term is then reduced by its definitions, as
  without the rule. Declining is exact: a neutral term's weak head normal form has no constructor and no literal at its
  head, and no reduction inside its arguments puts one there, so peeling its value ends in None too, only later.
- **Termination and cost.** `stuckQ` reduces a strict part of the term it was asked about, whose reduction may read
  `stuckQ` again only of parts of that; each weak head normal form is cached by the kernel already. The reading of
  sums and products as trees, which the comment on `stuckQ` notes, is unchanged.
- **What it decides.** `Length[m] K + 0` against `Length[m] K`, the same shape with `Length[m] + 1` and with a power,
  and task 87's original certificates: the value reading stops at `Length[m]` at once, and the offset rule's step
  (`offsetStepQ`) compares the bases.

### (A) Products and powers of neutral terms by literals, compared by their parts

A new case of `definitionallyEqualCases`, before lazy delta, for the registered multiplication and power only: `t n`
against `s n'`, with `n` and `n'` positive literals and `t` and `s` **neutral** (B's reading; a successor of a variable
is stuck but not neutral, and is left to the paths of today) are equal exactly where `n == n'` and `t` is equal to `s`,
compared once by general definitional equality. The same for `t^n` against `s^n'`.

- **What the argument rests on.** Definitional equality of these terms is equality of their normal forms: the prelude's
  arithmetic is confluent and normalizing, so two terms are convertible exactly where their normal forms are the same.
  The registration checks the equations `t 0 == 0` and `t (k + 1) == t k + t` for variables (power: `t^0 == 1`,
  `t^(k + 1) == t^k t`), so for a neutral `t` and a positive literal `n` the normal form of `t n` is the left-nested
  chain of n additions of the normal form of `t`, `((0 + nf(t)) + nf(t)) + ... + nf(t)`. That chain is neutral: each
  addition's second argument is neutral, the folded addition leaves such a sum as it is, and its recursor is stuck on
  that argument. Two such chains are the same exactly where their lengths are and their summands are. So `t n` and
  `s n'` are convertible exactly where `n == n'` and `nf(t) == nf(s)`, that is where `t` and `s` are convertible: both
  directions of the rule. The same for `t^n`, a left-nested chain of n products of `nf(t)` from `1`. The rule decides
  what min(n, n') unfoldings decide, and nothing else, as the offset rule does for sums.
- **The case answers only on the literal shape.** Both sides must be written `t n`, an application of the registered
  multiplication (or power) to a factor and a positive literal, read as they stand, with both factors neutral by (B).
  Anything else, `t (k + 1)` with `k` a literal, a product of a term that is not neutral, two different operations, a
  side that is no product, falls through to today's path unchanged. The rule makes no product equal to a sum:
  `t K + K` against `(t + 1) K` is convertible, by K unfoldings, and stays a matter for `"Ring"`, which proves it with
  a term.
- **Subtraction is left out.** Nothing has met it, and each role the rule reads adds to what is trusted; it can follow
  when a proof needs it, under the same argument.

### Tests

- **Agreement**, in `scripts/offset_agreement.wls`: pairs of products and powers of the bases `x`, `y`, `Length[m]`,
  `Length[l]`, `x y`, `x + y` and `x + 1` by the literals 1 to 12, as written and written as their unfolded sums, and the
  nestings `(t n)^k`, `t^k n` and `(x + y) n`, which meet the rule against other neutral heads, where a wrong False would
  show; compared with (A) and (B) on and off, the results agree, and the off path finishes in that range. With literals
  up to 2^64, equal exactly where the base and the literal are the same, by an independent route.
- **Forged proofs:** `x 1000 == y 1000`, `x 1000 == x 1001` and `Length[m] 2^63 == Length[l] 2^63` refused at once;
  `Typed["equalityReflexivity"[Length[m] K], Length[m] K == Length[l] K]` refused. Each test checks the failure's tag:
  a refusal is a type mismatch, and a `"RecursionLimit"`, which only says that the kernel did not finish, fails the
  test as a wrong answer would.
- **Registration:** a multiplication by recursion on its first argument, which computes literals right, is refused by
  its equations, as today; the rule reads only a registered operation whose equations passed.
- **The rows of the table** at K = 2^63, each answered in under 0.1 s, the four unequal ones False.

### The compiled kernel

Unchanged in this item. It uses a role only where every argument is a literal and unfolds an open application
otherwise, so it accepts nothing the Wolfram Language kernel refuses; where it does not finish, the record is undecided
and checked by the Wolfram Language kernel (0.43.0). A compiled counterpart of (A) and (B), if the cones need one, is a
change of the program, which would carry the debug cut (task 86) and its gate with it.

### Acceptance

- The table's rows, at K = 2^63, decided right in under 0.1 s each.
- Task 87's old certificates, with the multipliers FindInstance gave (kept in the scratch), checked by the kernel.
- The whole suite, the agreement script, and the 36-module cone checked constant by constant on pod 4 in no more time
  than today's.

Order: (B) first, which changes a reading that only declines; then (A), a new case of definitional equality.

### Result of (3)

Built 2026-11-17, (B) and then (A), as approved, with two refinements of (B) that the suite showed:

- **The reading reduces once.** The general reading takes the term's weak head normal form and reads what it reduces to
  by the rules of `stuckQ` without reducing again, and by its head. Reading the result with the general rule again went
  down chains: `OffsetTwice[2900]` reduces to two successors over the recursion at 2898, which the successor rule read
  by the general rule again, 1450 levels, and the test of the offset loop met `$IterationLimit`.
- **A recursor applied is read by one step.** A recursor's application is stuck where one step of the kernel's head
  reduction (`reduceHead`, now package-scoped) leaves it as it is: its major premise reduced to no constructor, and no
  structure's eta or K-like rule applying. Its weak head normal form would go on: reducing a sum calls `literalValues`,
  which asks `stuckQ` of the sum's arguments first to last, and in `0 + n 2082` against `n 2082` the first argument was
  the product's recursion at 2081, whose reduction is a sum whose first argument is the recursion at 2080, and so on, one
  level of the kernel's recursion per unit of 2082: the old reading answered that recursion False at once, and the
  variable `n` after it decided. One step is the exact test, and bounded.

**Why one step is exact** (Stephen's condition, 2026-11-17: (A)'s False answers rest on it). One step of `reduceHead` on
a recursor's application is `reduceRecursorApplication` (`TypeChecking.wl`): it takes the weak head normal form of the
major premise, `weakHeadNormalForm`, which reduces with definitions unfolded whatever `$unfoldDefinitions` the caller has,
reads a literal as a successor (`toConstructorForm`), and only then tests for a constructor; where there is none it tries
the K-like rule and a structure's eta, and gives the term unchanged where neither applies, or where the recursor lacks
arguments. So:

- unchanged by one step ⇒ no head rule applies to the term: iota does not, since the major premise is already in weak
  head normal form and no constructor is at its head; the K-like rule and eta do not;
- ⇒ the term is a fixed point of `reduceHead`, and its weak head normal form, `FixedPoint[reduceHead]` with definitions
  unfolded, is the term itself;
- ⇒ it is neutral exactly where its major premise is: a weak head normal form with no constructor at its head is neutral
  or a value of no inductive type, and a term of the type of the major premise is no abstraction or sort, so its head
  stays where it is under any reduction inside it, and no later iota fires.

A major premise that reaches a constructor only after several unfoldings is no exception: the step reduces it to its weak
head normal form before testing, so iota fires and the term is changed, not stuck. The test
`A-recursor-whose-major-premise-unfolds-to-a-constructor-is-no-stuck-term` checks it, and that (A) answers no False on a
product of such a term.

`$neutralStuckReading` and `$naturalProductRule` switch (B) and (A) off for the agreement test, as `$naturalOffsetRule`
and `$foldedAddition` do.

Measured:
- The table's rows at K = 2^63, and the nestings `(x 3)^K`, `x^3 K` and `(x + y) K` against each other and against
  themselves plus 0: each decided right in under 0.02 s. `x (K + 1)`, the sum of two literals as written, and `(x + 1) K`,
  a successor and no neutral term, still reach the recursion limit, as the rule leaves them to the paths of today.
- Task 87's certificates with 0.51.0's multipliers, near 2.77 10^19: the four that reached the recursion limit are
  declared in 0.09 s each.
- `scripts/offset_agreement.wls` on pod 4: 38025 pairs of offsets, 38220 literal values, 120 large offsets, 36660 terms
  read as stuck and 150 additions written as recursors as before, none disagreeing; 59616 pairs of products and powers,
  367 equal, none disagreeing with unfolding alone and none undecided; 80 products by literals up to 2^64, none
  disagreeing.
- The suite: 667 of 667, with the tests `Arithmetic-on-stuck-terms-with-literals-is-decided-without-unfolding-the-literal`
  and `Forged-equations-of-products-by-large-literals-are-refused-not-left-undecided`, which check the tag of each refusal.
