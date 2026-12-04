# Changelog

Changes to TypeTheory, gathered by week. A week runs Monday to Sunday (ISO 8601) and the newest comes first.
Each entry names the versions released in that week; releases are tagged `v<version>` from 0.15.0 on, and
`git log v0.38.0..v0.39.0` gives the commits of one. An entry is a summary, not a list of commits: several
commits and releases that build one feature are one line.

## 2026-W49 (November 30 to December 6), in progress

Versions 0.65.1 to 0.78.0.

### Added

- **`TypeTheoryFormalize` turns a theory of `AxiomaticTheory` into axioms.** `TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]` declares the theory's domain, a type named by the option `"Type"` or by the theory, `"Group"`; each operator under its own name, `CircleTimes`, `OverBar` and `OverTilde[1]`, a function of the domain or, where the axioms apply it as a proposition, as the fields' equivalence `Tilde`, a predicate; and each axiom under its name in `"AxiomsAssociation"`, its formal variables bound over the domain. Operators of one's own come from `AxiomaticTheory[{theory, <|role -> operator|>}]`, a domain the environment declares is that type (`"Type" -> Integers`), the theory formalized again in its environment declares nothing, and a name declared with another type is refused. Every one of the 33 theories checks, the near rings' unlisted `OverBar` and unquantified axiom and the combinators' `Application` included, and `TypeTheoryFindProof` proves the groups' notable theorems from the formalized axioms.
- **`TypeTheoryFindProof`, the bridge from a first-order prover to a checked proof (0.78.0).** `TypeTheoryFindProof[statement, env]` introduces the statement's variables and hypotheses, selects premises among the environment's theorems and axioms that are equations of the goal's type for all values of their variables, by SInE's ranking of the constants they share with the goal, the premises a rarer constant triggers first, gives the goal and the premises to a prover, replays its `ProofObject` step by step as a proof of the type theory and has the kernel check it. The prover is `TFindProof` of THVMLink where version 0.2.7 or later is installed and loads, which TypeTheory looks for on first use and never depends on, and Wolfram's `FindEquationalProof` otherwise. The result gives the proof, the premises selected and the premises the checked proof cites, `"UsedPremises"`: in the integers, `(a + b) + c == b + (a + c)` from the 16 premises selected cites the associativity and the commutativity of addition, and a group given by its left identity and left inverses as axioms gets its right identity, its right inverses and the inverse of a product. The tactic `"FindProof"` does the same inside a proof, with the premises selected, named or `All`, and the options `Method`, `TimeConstraint` and `"MaxPremises"`.
- **`TypeTheoryDetermine` proves equations by a first-order prover.** Where the instances of the environment's theorems at the subterms of an equation of a type that is not a number type do not prove it, the search gives it to the tactic `"FindProof"` in a quarter of the time left, in an environment of at most 5000 constants, with the equations of the hypotheses and those of the environment that SInE selects. The prover completes equations that rewrite both ways and finds instances at terms the equation does not show, as a group's right identity from a left identity, left inverses and associativity, and its proof is replayed and checked by the kernel.
- **The library's theorems as TPTP problems.** `scripts/export_tptp.wls DIRECTORY` writes each theorem of `"Integers"`, `"Rationals"` and `"NumberTheory"` as four problems for a first-order prover: its statement as the conjecture, in TFF with every sort and symbol uninterpreted or in TFA with ℕ and ℤ as `$int` and ℚ as `$rat` and the prover's arithmetic, and as axioms either the theorems, axioms and definitions its proof cites ("oracle") or every one declared before it ("realistic"). A statement that quantifies over types, propositions or functions is not translated, and a manifest lists each theorem's problem and premises and why any was left out. All 284 statements of the three libraries translate, 112 of them equations; `docs/notes/FirstOrderProofSearch.md` has the benchmark.
- **The library's theorems as a corpus for premise selection.** `scripts/library_corpus.wls` gives each of these theorems to `TypeTheoryDetermine` in the environment of the declarations before it, at a `TimeConstraint` of 30, and writes one JSON line per theorem to `benchmarks/superfunctions/library-corpus.jsonl`: its statement, the status and time of the search, and the declarations and tactics its proof in the library uses.
- **`TypeTheoryFormalize` reads a predicate by its name in `Select` and `Count`, and `CoprimeQ`.** `Length[Select[Range[n], PrimeQ]]` and `Count[Range[n], _?PrimeQ]` were axioms, as the idiom of counting took a pure function alone; they are now the sum of `If[PrimeQ[k], 1, 0]` over the range. `CoprimeQ[a, b]`, which the environments do not declare, is `GCD[a, b] == 1`, so Euler's totient as `Length[Select[Range[n], CoprimeQ[#, n] &]]` computes as Wolfram does.
- **`TypeTheoryFormalize` reads loops that end only while their value stays positive.** Halving while the value is even, `While[EvenQ[m], m = m/2]`, never ends at 0, so the decrease that the reading through fuel asks for was not proved and the loop stayed an axiom. Where the value starts positive, as from `n_Integer?Positive`, and each step keeps it so while the test holds, as `Quotient[m, k]` where the test says that $k$ divides $m$, the loop's recursion has $m \ge 1$ in its test too, which every step of a run meets: the odd part by `While`, by `m /= 2` or by `NestWhile[Quotient[#, 2] &, n, EvenQ]`, the part free of 3 and the exponent of 2 compute as Wolfram does. `m/k` in the body of a `While` whose test says that $k$ divides $m$ is `Quotient[m, k]` there. The part free of a positive $p$, which never ends at $p = 1$, and the odd part of a natural number stay axioms.
- **`TypeTheoryFormalize` reads `NestWhile`.** `NestWhile[f, x, test]`, and the number and the last of the values of `NestWhileList[f, x, test]`, of a function and a test of one variable, were axioms, as the compiler quotes them. They are now the `While` loops that compute them, read through fuel where the value falls at every step: the number of decimal digits `Length[NestWhileList[Quotient[#, 10] &, n, # > 0 &]] - 1`, the halvings to 1, a remainder by repeated subtraction and the last value of a halving compute as Wolfram does.
- **`TypeTheoryFormalize` reads a range quantifier inside another.** `AllTrue`, `AnyTrue` or `NoneTrue` over a `Range` inside the predicate of another was not read, as its predicate is code the compiler leaves to the evaluator: `AnyTrue[Range[0, n], Function[a, AnyTrue[Range[a, n], Function[b, a^2 + b^2 == n]]]]` is now the proposition $\exists a\, (0 \le a \le n \wedge \exists b\, (a \le b \le n \wedge a^2 + b^2 = n))$. Each variable is a natural number where its range and its predicate are, an outer one counted natural inside where it is natural, so the sums of two squares from 0 are natural numbers throughout, and an inner quantifier whose predicate names an outer integer is over the integers too.
- **`TypeTheoryFormalize` reads whether a difference of natural numbers is a square.** `IntegerQ[Sqrt[x - y]]` of natural numbers, as `IntegerQ[Sqrt[n - a^2]]` in a search for sums of two squares, stayed Wolfram's: the difference may be negative, where the integer square root of a natural number does not apply. It is now whether some $r \le x$ has $r^2 + y = x$, an `AnyTrue` over `Range[0, x]` that subtracts nothing and is false where the difference is negative, as Wolfram's is, with or without a bound $a^2 \le n$ before it.
- **`TypeTheoryFormalize` reads the idioms of an iterator.** The iterator of a `Sum`, `Product` or `Table`, and the variable of the predicate of `AllTrue`, `AnyTrue` or `NoneTrue` over a `Range`, is a natural number where its lower bound is 0 and a positive one where it is 1, so the idioms of divisors and of the square root read inside them: `Sum[DivisorSigma[1, k], {k, 1, n}]`, `Sum[Length[Divisors[k]], {k, n}]` and `Sum[Floor[Sqrt[k]], {k, 0, n}]` are definitions, and `DivisorSigma` of an iterator from 0 is not read.
- **`"NumberTheory"` defines the integer square root (0.78.0).** `"integerSquareRoot"[n]` is `Floor[Sqrt[n]]`, one less than the bound that the prime decision finds by Newton's iteration. In an environment that declares it, as `"NumberTheory"` and the environments that extend it do, `TypeTheoryFormalize` reads `Floor[Sqrt[n]]` of a natural number `n` as a call of it, so that every reading of the root is the one constant; elsewhere, as in `"Integers"`, the root is still read as Newton's loop.
- **`"NumberTheory"` defines `DivisorSigma` (0.78.0).** `DivisorSigma[k, n]` of natural numbers is the sum of `d^k` over the divisors `d` of `n`, by recursion on the candidates `1 <= d <= n`, Wolfram's value at a positive `n` and 0 at `n = 0`, `"divisorSigmaZero"`, where Wolfram leaves it unevaluated. `TypeTheoryFormalize` reads `Total[Divisors[n]]`, `Length[Divisors[n]]` and `DivisorSigma[k, n]` of a positive `n`, a name tested `Positive` or a sum of natural numbers with one such as `n + 1`, and a natural `k`, as calls of it, where each reading wrote its own sum over the range, so that every reading has the one constant and its theorems; `DivisorSigma` of an `n` not known positive is not read.
- **`TypeTheoryFormalize` reads the integer square root (0.77.0).** `Floor[Sqrt[n]]` of a natural number `n` is read as Newton's loop, `x` from `n` and `y` from `Quotient[n + 1, 2]`, which while `0 < y < x` sets `x = y` and `y = Quotient[x + Quotient[n, x], 2]`, so that its test proves it ends; `IntegerQ[Sqrt[n]]` is whether that root squared is `n`, and trial division up to the root, `AllTrue[Range[2, Floor[Sqrt[n]]], ...]`, has the root as its bound. The root of 10000 takes a few steps.
- **`TypeTheoryFormalize` reads the digits of a natural number (0.77.0).** `Total[IntegerDigits[n, b]]`, `Plus @@` and `Times @@` of the digits, their `Length`, `First`, `Last` and `Max`, `IntegerReverse[n, b]` and `FromDigits[Reverse[IntegerDigits[n, b]], b]`, `IntegerLength[n, b]`, and `IntegerExponent[n, b]` of a positive `n`, for a literal base `b` of at least 2, are read as the `While` loop that takes the digits from the last, which ends as the remaining number decreases, each as Wolfram gives it at 0: the digits of 0 are `{0}`, so their product is 0 and their number 1, and `IntegerLength[0]` is 0. Harshad's numbers, `Divisible[n, Total[IntegerDigits[n]]]`, and palindromes, `IntegerReverse[n] == n`, read too.
- **`TypeTheoryFormalize` reads `While` loops with a condition (0.76.0).** A `While` whose test is no counter, as the digit sum's `While[m > 0, s += Mod[m, 10]; m = Quotient[m, 10]]` or Euclid's `While[y != 0, {x, y} = {y, Mod[x, y]}]`, is read as the recursion on its locals that steps them while the test holds, through fuel where `TypeTheoryTermination` proves that a natural number among them decreases, and the loop is its value at the locals' initial values. A local is a natural number where its steps keep it one while the test holds, so the quotient by subtraction, `While[m >= d, m -= d; q++]`, reads too. A loop whose decrease is not proved stays an axiom.
- **`TypeTheoryFormalize` reads sums of ranges and of divisors (0.76.0).** `Total[Range[n]]`, `Plus @@ Range[n]` and `Times @@ Range[n]`, and `Plus @@ Table[...]` and `Times @@ Table[...]`, are read as the `Sum` and `Product` they equal, each 0 or 1 on an empty range as `Plus[]` and `Times[]` are; `Total[Divisors[n]]`, `Length[Divisors[n]]` and `DivisorSigma[k, n]` of an `n_Integer?Positive` as the sum over `1 <= d <= n` of `d^k` where `d` divides `n`. Divisors of an `n` not known positive stay, since `Divisors[0]` does not evaluate.
- **`TypeTheoryFormalize` reads loops that update several locals (0.76.0).** `Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}, {n}]; a]` is the `Nest` of the pair of the locals' values, `(a, b) -> (b, a + b)` from `(0, 1)`, and its result the first of the pair after `n` steps, the Fibonacci number; a loop over `{k, n}` or `{k, l, m}` is the `Fold` over the `Range`. The statements of a step act in order, `{a, b} = {e, f}` takes both from the values before it, an `If` may update some locals and not others, and each local is a natural number or an integer by what its updates do. A `While` over a counter, a local that one statement steps by 1 and nothing else assigns, is the loop over the count its test and initial value give: `k < m` from 0, `k <= m` from 1 or 0, and `k > 0` or `k >= 1` counting down. A loop that does anything else, as print, or a `While` with no counter, as Euclid's `While[y != 0, ...]`, leaves an axiom.
- **`TypeTheoryFormalize` reads recursions on the positive numbers through fuel (0.75.0).** A recursion read through fuel needed definitions that cover every natural number; now definitions that cover the arguments their patterns bound from below, `n_Integer?Positive` from 1 and a literal by itself, are enough where every call keeps its arguments there, which the environment proves as it proves the decrease. `oddPart[n_Integer?Positive] := If[OddQ[n], n, oddPart[Quotient[n, 2]]]`, the 2-adic valuation and `binaryLength[1] = 1; binaryLength[n_Integer?Positive] := 1 + binaryLength[Quotient[n, 2]]` read and compute as Wolfram does; a recursion whose calls may reach an argument no definition takes, as `stepDown[n - 2]` reaches 0 from 2, stays an axiom.
- **`TypeTheoryFormalize` reads loops that accumulate a local (0.75.0).** A `Do` loop that updates the one local of a `Module`, `Module[{s = 0}, Do[s += k, {k, n}]; s]` or `Module[{s}, s = 1; Do[s *= k, {k, 1, n}]; s]`, is read as the `Fold` over `Range` or the `Nest` it computes, `Fold[Function[{s, k}, s + k], 0, Range[n]]`, which the reading has as a recursion on `n`; the update may be `s = e`, `s += e`, `s -= e`, `s *= e`, `s++` or `s--`, under `If`, the loop over `{k, n}`, `{k, l, m}` or `{n}`, and the result any expression of `s`, read with `s` the loop's value. A loop over a list, or one that assigns any other name, leaves an axiom as before.
- **`TypeTheoryFormalize` reads exact quotients (0.75.0).** `n/2` is a rational number, which no reading over the integers gives, but where the conditions it is under say that 2 divides `n`, in the branch of `If` or `Which` under `EvenQ[n]` or where `OddQ[n]` fails, under a pattern `n_?EvenQ` or a definition's condition, it equals `Quotient[n, 2]` and is read so; so is `x/k` under `Divisible[x, k]` or `Mod[x, k] == 0`, and `(n - 1)/2` where `OddQ[n]` holds. `collatzStep[n_Integer?Positive] := If[EvenQ[n], n/2, 3 n + 1]` reads and takes 6 to 3, and a recursion on `n/2` under `EvenQ` is read through fuel. A divisor of `x` is forgotten inside a construct that binds a name of `x`, and the branch where `OddQ[x]` fails says nothing of a real `x`.
- **`"NumberTheory"` decides `PrimeQ` (0.75.0).** `"primeDecidable"`, an instance of `Decidable[PrimeQ[p]]`, lets `Decide` compute whether a closed number is prime: `TypeTheoryDetermine` proves `PrimeQ[997]` and refutes `PrimeQ[91]` by computation, where it left both undetermined, and `TypeTheoryFormalize` reads a count of primes, `Sum[Boole[PrimeQ[k]], {k, 1, n}]`, whose `If` needs the decision. The decision tries the divisors below a bound `s` with `p < s^2`, one more than the square root, which Newton's iteration finds and the decision checks by computation, so `Decide[PrimeQ[1000003]]` checks 1001 numbers in 5 seconds, where a search up to `p` went deeper than the kernel recurses from `PrimeQ[7919]` on. It rests on `"divisorsBelowSquareRoot"`, by which the divisors below `s` that are 1 or `p` are all the divisors there are, and `"boundedForAllDecidable"`, which decides `ForAll[k, k < m \[Implies] property[k]]` for any decidable property.
- **The prelude decides implications (0.74.0).** `"impliesDecidable"` decides `p \[Implies] q` from the decisions of `p` and `q`, as the prelude's instances for `Not`, `And` and `Or` do, so `Decide` computes on implications and `"decideSoundness"` proves one: `Decide[3 <= 2 \[Implies] 0 == 1]` is `true`.
- **The parity of an integer sum.** `"NumberTheory"` adds `"integerDivisibleAddition"`, a positive `m` divides the sum of two integers it divides, the remainders 0 making the sum `m` times the sum of the quotients, and `"evenAddition"`, the sum of two even integers is even, each by a script. `TypeTheoryDetermine` then proves `EvenQ[a] && EvenQ[b] => EvenQ[a + b]` of the integers, of three summands too, and `Divisible[a, 3] => Divisible[b, 3] => Divisible[a + b, 3]`. The prover's last strategy unfolds a predicate defined by another one definition deep, `EvenQ[x]` to `"integerDivisible"[x, 2]`, whose theorems are about it, and only a predicate defined by an equation or an inequality to that, so that `"evenAddition"` follows from `"integerDivisibleAddition"` alone (`Library/NumberTheory.wl`; `Superfunctions/Prover.wl`, untrusted).
- **`TypeTheoryDetermine` conjectures the lemmas a statement about sums needs.** Where the search with a definition's equations fails with time left, a definition of one natural number that the statement applies, that recurses and that a Wolfram Language function computes, gets the closed form that a polynomial of degree at most 4 fits to its values at 0, ..., 9, `d c[n] == P[n]` with natural coefficients on each side, or else `1 <= c[n]` where every value is at least 1; each is proved with the definition's equations in a share of the time, and the search runs again with the proved ones as theorems, their proofs put in place of their names. So `4 cubes[n] == (2 triangle[n])^2` is proved by induction with `2 triangle[n] == n^2 + n`, which no one stated. A case of an induction that the prover's closers leave, an order, is rewritten by the theorems that rewrite at its subterms, a definition's rule at the successor among them, and closed again: the step of `n <= factorial[n]`, `k + 1 <= factorial[k + 1]`, becomes `k + 1 <= (k + 1) factorial[k]`, which the conjectured `1 <= factorial[k]` at its subterm and arithmetic close, so it is proved for `factorial` defined by recursion or as a `Product` (`Superfunctions/Lemmas.wl` and `Prover.wl`, untrusted).
- **A definition by recursion gives the prover its equations.** Where a statement applies a definition that recurses on a natural number argument and that no theorem of the environment is about, as a sum read from `Sum`, `TypeTheoryDetermine` proves it in the environment extended with the definition's equations `c[x, 0] == z` and `c[x, m + 1] == s[m, c[x, m]]`, read off by unfolding the definition one step at a time, the value at 0 computed where it is a number, each proved by computation; the proof found has their proofs in place of their names and is checked again in the environment. So `6 squares[n] == n (n + 1) (2 n + 1)`, `2 gauss[n] == n (n + 1)`, `1 <= factorial[n]` and Pascal's rule for the Fermat tutorial's partial binomial sums are proved with no rule of the sum stated first, and in `"Integers"`, which has no theorem about `Mod`, that a congruence respects sums follows from the definition of `Mod`. A Wolfram Language function read by `TypeTheoryFormalize` keeps its equations where theorems are about it, but for the equations a theorem states already, so that the binomial theorem follows from Pascal's rule for the sums alone (`Superfunctions/Lemmas.wl` and `Prover.wl`, untrusted).
- **`TypeTheoryFormalize` reads `Sum` and `Product` over a natural range.** `Sum[body, {k, 0, m}]`, `Sum[body, {k, 1, m}]` and `Sum[body, {k, m}]`, which the compiler leaves to the evaluator, are read as the recursion on `m` that adds `body` at each `k`, as the sum is defined, and `Product` with 1 and times: `f[n_Integer?NonNegative] := Sum[k^2, {k, 0, n}]` is a definition that computes `f[3]` as 14. The sum is one of natural numbers where its bound and every variable of `body` are natural numbers and `body` subtracts nothing, and one of the integers otherwise. A bound of the integers, as `n` of `n_Integer`, is the recursion at `max(n, 0)`, the natural number `"integerNormalPair"[n][[1]]`, under `If[0 <= n, ..., 0]` where the sum starts at 0, so that below 0 it is empty, as Wolfram's is; any other bound, as `n - 1` of natural numbers, whose subtraction stops at 0, leaves the definition an axiom that says why. The bound may be the natural number of a positive argument, so that `divisorSum[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, 1, n}]` is the sum of the divisors, and a call of a function on the subtype of such an argument passes the argument itself, so that `perfectQ[n_Integer?Positive] := divisorSum[n] == 2 n` is a definition too. The partial binomial sums `Sum[Binomial[n, k] a^k, {k, 0, m}]` so read are the ones the Fermat tutorial wrote by hand, and the tutorial now defines them so, with `TypeTheoryDetermine` proving their rules and the binomial theorem as before (`Elaboration/WolframDefinitions.wl`, untrusted).
- **`TypeTheoryFormalize` reads idioms of counting and rounding.** `Boole[c]`, `Floor[x/y]`, `Ceiling[x/k]` for a positive number `k` and an integer `x`, `Total[Table[body, iterator]]`, and the number of the elements of a range with a property, `Length[Select[Range[n], p]]` with a named or a pure function or `Count[Range[n], k_ /; condition]`, are read as the forms they equal on the integers: `If[c, 1, 0]`, `Quotient[x, y]`, `Quotient[x + k - 1, k]`, `Sum[body, iterator]` and the sum of `If[..., 1, 0]` over the range. The compiler lowered `Table`, `Select` and `Count` to loops, which the reading does not translate, and `Boole`, `Floor` and `Ceiling` have no meaning in the environment. The analysis of a decreasing argument, in the reading through fuel and in `TypeTheoryTermination`, sees the same forms, so `f[n_Integer?Positive] := 1 + f[Floor[n/2]]` is read through fuel. Of a survey of 20 common definitions of number theory, 3 read before; 13 of 22 read now, with a pure function's `Select` and a recursion on `Floor[n/2]` added, each computing as Wolfram does (`Elaboration/WolframDefinitions.wl`, untrusted).
- **`TypeTheoryFormalize` reads `Nest` and `Fold` over a `Range` as recursions.** The compiler lowered both to loops. Now `Nest[f, x, n]` of a natural number `n` is the recursion on `n` whose value at 0 is `x` and at `k + 1` is `f` of the value at `k`, and `Fold[f, x, Range[n]]` the recursion whose value at `k + 1` is `f` of the value at `k` and of `k + 1`, or of `k` for `Range[0, n]`; `f` is a function of its variables, closed or not, a pure function or a name, as `Times`. The values are natural numbers where the initial value and the step are, as `Fold[Times, 1, Range[n]]`, and integers otherwise, as `Nest[Function[x, a x], 1, n]` of an integer `a`; a `Fold` over a range from neither 0 nor 1, or a count that is no natural number, leaves an axiom that says why. The survey of common definitions reads 15 of 22 with them, two more (`Elaboration/WolframDefinitions.wl`, untrusted).
- **`TypeTheoryFormalize` reads `AllTrue`, `AnyTrue` and `NoneTrue` over a `Range`.** The compiler lowers each to a loop, which the reading did not translate; the reading now gives it the definitions with the quantifier inactive, which it leaves to the evaluator, and reads `AllTrue[Range[l, m], predicate]` as the proposition that every `k` with `l <= k <= m` has the predicate, `AnyTrue` as that some `k` has it and `NoneTrue` as that none has. So trial division, `f[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]]`, is the definition `n > 1 && ForAll[{Typed[d, Integers]}, 2 <= d && d <= n - 1 \[Implies] Mod[n, d] != 0]`. `k` is a natural number where the range and the predicate's other variables are, and the predicate a pure function, whose variable names `k`, or a function's name, as `Positive`; a `Range` with a step or a list that is no `Range` leaves an axiom that says why (`Elaboration/WolframDefinitions.wl`, untrusted).
- **`TypeTheoryDetermine` decides a quantifier bounded by closed terms by its cases.** A natural number `k` with a hypothesis `k <= m` or `k < m`, `m` closed and at most 100, is split into its values, each case decided by its parts and the case past the bound refuted by it; an integer `d` with `l <= d` and `d <= m` is written `l` plus a natural number bounded by `m - l`, and split so. A conjunction is proved side by side, a negated conjunction refuted by one of its sides, a negated universal statement by an instance at one of the bound's values, and an existential premise gives its witness first. So trial division read from `AllTrue` decides `trialPrime[7]`, proved, and `trialPrime[8]`, refuted, a square test `perfectSquare[8]` is refuted and `-3 <= d && d <= 3 \[Implies] d^2 <= 9` proved in the integers. `TypeTheoryDetermine` tried them by induction, which a bound by a closed term does not need (`Superfunctions/Prover.wl`, untrusted).
- **`TypeTheoryDetermine` splits an `If` into its cases.** An `If` whose condition the statement leaves open, as in `clampAtThree[x_Integer?NonNegative] := If[x <= 3, x, 3]` read by `TypeTheoryFormalize`, computes to neither branch, and every statement about such a definition was undetermined. The prover now unfolds a definition whose body is an `If` and splits the statement by the recursor of the condition's decision: with `Not[c]` as a hypothesis each `If` of that decision is its second branch, with `c` its first, and each case is proved by the whole prover, a case with another open `If` split again, three deep at most. A hypothesis that denies an order, `Not[a <= b]` or `Not[a < b]`, as written or one definition deep, as `x >= 0` is `0 <= x`, is used as the reverse order, `b < a` or `b <= a`, by a theorem of the order's totality, the prelude's `"lessEqualTotality"` of the natural numbers or `"NumberTheory"`'s new `"integerLessEqualTotality"`, `x <= y || y < x` of the integers by the cases of `y - x`, since the arithmetic uses orders and not their negations. So `clampAtThree[x] <= 3`, `clampAtThree[x] <= x`, `x <= largerOf[x, y]`, `largerOf[x, y] == largerOf[y, x]` and `0 <= absoluteValue[x]` of `absoluteValue[x_Integer] := If[x >= 0, x, -x]` are proved in 0.5 to 1.6 s, and `Not[x <= 3] \[Implies] 3 <= x` in the prelude. The `If` may sit inside arithmetic, as in `1 + If[x <= 3, x, 3]`: a definition is unfolded where its body holds an `If` anywhere. `TypeTheoryFormalize` reads the branching that Wolfram code writes without `If` as the `If`s it chooses by, so that it computes and the prover splits it: `Which` whose last condition is `True`, `Max` and `Min` of two values or more, and `Abs` of an integer, which was an axiom; of an argument without a type, which has no order, they stay calls. So `signOf[x] <= 1` of `Which[x < 0, -1, x == 0, 0, True, 1]` and `Min[x, y] <= Max[x, y]` are proved (`Superfunctions/Prover.wl`, untrusted; `Elaboration/WolframDefinitions.wl`; `Library/NumberTheory.wl`).
- **`TypeTheoryDetermine` proves an equation under orders by antisymmetry, and refutes contradicting cases.** The cases of an `If` give equations under orders, as `-x == x` where `0 <= -x` and `0 <= x` in `absoluteValue[-x] == absoluteValue[x]`, and cases that cannot occur, where `-x < 0` and `x < 0`. The prover proves an equation under a hypothesis that is an order as its two orders, by the antisymmetry of the order: the prelude's `"lessEqualAntisymmetry"`, `"rationalLessEqualAntisymmetry"`, or `"NumberTheory"`'s new `"integerLessEqualAntisymmetry"`. The integers' linear arithmetic, which proved orders only, derives `False`: it proves `1 <= 0` from the hypotheses and refutes it by the decision of the closed order. A case of an `If` whose hypotheses contradict is proved so before the whole prover runs, and the split comes before the portfolio with three quarters of the time, so that the cases two splits deep have time enough. So `absoluteValue[-x] == absoluteValue[x]`, `absoluteValue[absoluteValue[x]] == absoluteValue[x]` and `distanceOf[x, y] == distanceOf[y, x]` of `If[x <= y, y - x, x - y]` are proved in 2.4 to 6.3 s. The outermost open `If` is split first, so that the case `x < 0` of `Which[x < 0, -1, x == 0, 0, True, 1]` is `-1` with no `If` left, and an application that holds an `If` already, as the integers' order and product of `If[...] x`, stays folded for the arithmetic: `0 <= signOf[x] x` and `signOf[x] absoluteValue[x] == x` are proved in 1.5 and 4.9 s. Antisymmetry is tried only where both sides of the equation are arithmetic, so that `Mod[Binomial[p, k + 1], p] == 0`, one of whose orders is the equation again, no longer spends 12 to 17 s of each pass on it (`Superfunctions/Prover.wl` and `Superfunctions/Arithmetic.wl`, untrusted; `Library/NumberTheory.wl`).
- **`TypeTheoryTermination` proves a recursion on several arguments terminating by an argument every call decreases.** Euclid's algorithm, `gcd[a_, 0] := a; gcd[a_, b_] := gcd[b, Mod[a, b]]`, repeated squaring and halving were undetermined: the integer recursions it measured take one argument. Each call is taken with what leads to it, the conditions of the `If` and `Which` around it, its definition's pattern tests and condition, and that the definitions tried before did not match, and an argument is a measure where at every call it is a natural number below its value at the caller. `TypeTheoryDetermine` proves each decrease in `"NumberTheory"`, as `1 <= b \[Implies] Mod[a, b] < b`, and that the arguments the measure depends on stay natural numbers, a subtraction stated without one (`n - 1 < n` as `n < n + 1`, beside `1 <= n`); over the integers where the patterns make those arguments integers. A condition whose reading in those numbers may differ from Wolfram's, as `n - 5 == 0` of natural numbers, is no hypothesis. Arguments no pattern makes natural numbers give `"ConditionallyTerminating"` with the `"Precondition"` that they are (`"Method" -> "DecreasingArgument"`, `"Statements"`, `"Proofs"`). A symbol is formalized once where it was twice.
- **`TypeTheoryFormalize` reads a recursion by a decreasing argument through fuel.** Where no reading translates a recursion and the analysis of `TypeTheoryTermination` proves an argument that every call decreases over the natural numbers, the definition is a recursion on a natural number `k`, the fuel, whose value at `k + 1` is the definitions as a chain of conditions with each call its value at `k`, taken at `x + 1` for the decreasing argument `x`: each call lowers `x` by at least 1, so the fuel never runs out and its value at 0 is never used. Euclid's algorithm `gcd[a_, 0] := a; gcd[a_, b_] := gcd[b, Mod[a, b]]` is a definition of `ℕ → ℕ → ℕ` in `"NumberTheory"`, and so are repeated squaring, of `ℤ → ℕ → ℤ → ℤ`, and halving; each computes as Wolfram does. A measured argument that the patterns make an integer, as `n_Integer` without a test `NonNegative`, stays an axiom, since the natural numbers would narrow it. `TypeTheoryTermination` still reports the measure and its proofs. `scripts/formalize_number_theory.wls` reads 21 of its 21 definitions, where it read 19. A natural recursion's other arguments tested `NonNegative` with an `Integer` head are natural numbers too.
- **`TypeTheoryFormalize` reads through fuel definitions whose conditions together cover the natural numbers.** The fuel's chain of conditions needed a definition that matches every argument, so `digitSum[0] = 0; digitSum[n_Integer?Positive] := Mod[n, 10] + digitSum[Quotient[n, 10]]`, the binary length, repeated squaring with `n_Integer?Positive` and Pascal's rule in three definitions were axioms, though their decreases were proved. Where no definition matches every argument but their conditions do together, as `Resolve` decides over the integers for conditions that compare sums and multiples of natural numbers and integers, the chain ends in a value never taken, and each definition is read under its condition, so that `n - 1` and `k - 1` of Pascal's rule under `Positive[n] && Positive[k]` are natural numbers. An argument that every definition gives a natural literal or tests `NonNegative` or `Positive` with the head `Integer` is a natural number of the fuel, as the base of `powerBySquaring[a_Integer?NonNegative, n_Integer?Positive]`. Each computes as Wolfram does; definitions that leave an argument to none of them, as `f[n_Integer /; 1 <= n <= 5]` beside `f[0]`, stay an axiom (`Elaboration/WolframDefinitions.wl`).
- **`Factorial` and `GCD` in `"NumberTheory"`.** `Factorial` is a definition by the recursor of the natural numbers, with `"factorialZero"`, `"factorialSuccessor"`, `(n + 1)! == (n + 1) n!`, and `"factorialPositive"`, `1 <= n!`. `GCD` of natural numbers is Euclid's algorithm through fuel, as `TypeTheoryFormalize` reads a recursion by a decreasing argument: `"gcdFuel"[k, a, b]` is the algorithm run at most `k` steps, and `GCD[a, b]` is it with `b + 1` steps, which never run out since each step lowers `b`. `"gcdFuelAgree"` proves that any fuel above `b` gives the same value, by induction on the fuel, and from it `"gcdZero"`, `GCD[a, 0] == a`, and `"gcdStep"`, `1 <= b \[Implies] GCD[a, b] == GCD[b, Mod[a, b]]`, the equations of the algorithm as Wolfram code writes it. `"gcdDividesFirst"` and `"gcdDividesSecond"`, `GCD[a, b]` divides `a` and `b`, and `"gcdGreatest"`, every common divisor of `a` and `b` divides it, follow by induction on the fuel, with the divisibility of natural numbers they rest on: `"divisibleSelf"`, `"divisibleMultiple"`, `"divisibleAddition"` and `"divisibleCancellation"`, `m` divides the second of two whose sum and first it divides. Each is a tactic script. A closed instance computes as Wolfram does, and `TypeTheoryDetermine` proves `n <= n!`, the step of the algorithm, `Divisible[a, GCD[a, b]]`, `Divisible[a, d] && Divisible[b, d] \[Implies] Divisible[GCD[a, b], d]` and `Divisible[a b, GCD[a, b]]` (`Library/NumberTheory.wl`).
- **`TypeTheoryDetermine` proves a statement about a function the user wrote with the library's function it computes.** Euclid's algorithm, `gcd[a_, 0] := a; gcd[a_, b_] := gcd[b, Mod[a, b]]`, which `TypeTheoryFormalize` reads through fuel, is by computation the `GCD` of `"NumberTheory"`, and a factorial by its recursion is `Factorial`; but the prover finds a theorem by the names in its conclusion, so no theorem about `GCD` met `gcd`. A definition the statement applies that the user wrote and that the kernel finds equal by computation to a definition of the same type that the environment's theorems are about is now replaced by it, and the proof of that statement is the original's, checked by the kernel. So `Divisible[a, gcd[a, b]]`, `Divisible[a, d] && Divisible[b, d] \[Implies] Divisible[gcd[a, b], d]`, `gcd[a, b] == GCD[a, b]` and the step of the algorithm are proved in under a second (`Superfunctions/Prover.wl`, untrusted).
- **`TypeTheoryFormalize` reads literal arguments outside a recursion.** Definitions that call none of them are read as a chain of conditions, an integer or a string literal at an argument the condition that the argument is that value, and an argument with no name, as `_Integer`, given one: `addOrKeep[x_Integer, 0] := x; addOrKeep[x_Integer, y_Integer] := x + y` is `If[y == 0, x, x + y]`, `smallName[1] := "one"; smallName[2] := "two"; smallName[_Integer] := "many"` two `If`s, and `zeroQ[0] := True; zeroQ[_Integer] := False` the proposition that its argument is 0, each an axiom before; a literal where the last definition tests `NonNegative` is an argument of the natural numbers too, and `TypeTheoryDetermine` proves `addOrKeep[x, y] == x + y` (`Elaboration/WolframDefinitions.wl`, untrusted).
- **`TypeTheoryFormalize` reads recursion on a natural number as it is commonly written.** The recursive case of `f[0]` and `f[n_]` may have a pattern test, `n_Integer?Positive`, or any condition every positive `n` meets, the case at 0 being tried first; one definition whose body is an `If` on whether `n` is 0, `f[n_] := If[n == 0, a, b]` or `If[n > 0, b, a]`, is the same recursion; and a body `f[n] = value`, which remembers the value, is read as the value. Values at 0, ..., `c - 1` and a definition from `f[n - 1]`, ..., `f[n - c]`, as the Fibonacci numbers are defined, are the recursion of `c` consecutive values kept as pairs, so that `fibonacci[n + 2]` is `fibonacci[n + 1] + fibonacci[n]` by definition and `TypeTheoryDetermine` decides `fibonacci[25] == 75025` by computation. A recursive call that changes the other arguments, as Pascal's rule `b[n - 1, k - 1] + b[n - 1, k]`, an accumulator `f[n - 1, 2 a]` or a call in another's argument, is the recursion whose value at each `n` is a function of the other arguments, of the type `"Type"` gives or of the case at 0 as such a function: Pascal's rule with `k_Integer` is `ℕ → ℤ → ℕ`, computes `Binomial` and is Pascal's rule by definition. A call in last position, which the compiler lowers with its arguments at a level, is read as any other call. The recursion may be written with literal arguments, as Pascal's rule commonly is, `b[n_, 0] := 1; b[0, k_] := 0; b[n_, k_] := ...`: a definition with 0 at `n` is a case at 0, one with a pattern there a case of every `n`, and an integer literal at another argument the condition that the argument is that integer, so that `b[n + 1, k]` is `If[k == 0, 1, ...]`, and an argument the calls change with no head is an integer where the environment has them. Each was an axiom that said its recursion was not read (`Elaboration/WolframDefinitions.wl`, untrusted).
- **`"PolynomialReduce"` in the rationals.** In `TypeTheoryEnvironment["Rationals"]` the tactic proves an equation of rationals from the equations of rationals among the hypotheses, by a polynomial combination with integer cofactors that Wolfram finds, as it does in the integers, so `q c == u v` gives `(-q) c == (-u) v` with the cofactor -1; it said the goal was no equation of natural numbers or of integers. The combination's differences are written with the ring's own negation, the rationals' there (`Proofs/ProofStates.wl` and `Proofs/Ring.wl`, untrusted).
- **`TypeTheorySignature`, an environment's signature as a function of its own (0.68.0).** `TypeTheorySignature[env]` gives what `Information[env, "Signature"]` gives, the rules, the natural numbers and each constant's structural hash, a theorem's as that of an axiom of its statement; `TypeTheorySignature[env, name]` gives the hash of one constant, as the Riemann Hypothesis tutorial compares `riemannHypothesis` across editions. It has its page, and the tutorial and the environment's page link it. It is outside `$trustedSources` (`Terms/Properties.wl`), so the kernel hash stays 481509d2.
- **`TypeTheoryDetermine` solves a quotient by the remainders it knows.** The remainders the hypotheses know, as `Mod[b, a] == 0`, solve a backward theorem's unknown at the target too, where only the unfolded backward step used them: `"remainderUnique"` at `Mod[c, a] == 0` takes the quotient `Quotient[b, a] Quotient[c, b]`, so that `Divisible[b, a] && Divisible[c, b] => Divisible[c, a]` of natural numbers is proved. A known remainder of a compound, as the induction hypothesis `Mod[k^2 + k, 2] == 0`, reduces the polynomials the unknown is solved from by the relation `k^2 + k == 2 Quotient[k^2 + k, 2]`, so that `Mod[n^2 + n, 2] == 0` and `Mod[n^3 + 2 n, 3] == 0` are proved by induction (`Superfunctions/Saturation.wl` and `Rewriting.wl`, untrusted).
- **No zero divisors.** `"NumberTheory"` adds `"productZero"` and `"integerProductZero"`, `x y == 0` only where `x == 0` or `y == 0`, each by a script. The prover takes the theorems a hypothesis is a premise of where the premise is an equation with an operation on a side, as `x y == 0`, splits a theorem's disjunctive conclusion found so, and counts a case that a hypothesis refutes as settled: `Not[y == 0] => x y == 0 => x == 0` of the integers is proved, and `TypeTheoryAssumptions` finds `Not[y == 0]` for `x y == 0 => x == 0`. A hypothesis of the integers whose sides differ by a product, factored by Wolfram's `FactorList`, meets the theorem too, so that `x y == x z && Not[x == 0] => y == z` and `x^2 == 0 => x == 0` are proved; the natural numbers' cancellation splits a conjunction among the hypotheses first, so that `a b == a c && Not[a == 0] => b == c` is proved too (`Superfunctions/Saturation.wl` and `Arithmetic.wl`, untrusted; `Library/NumberTheory.wl`).
- **`TypeTheoryDetermine` reasons with the integers' order as an ordered ring.** The integers' `<=` and `<` find no lemmas forward, so that their laws do not fire at every inequality; they are now still relations of facts: a theorem concluding one is found backward, as `x <= y` from `0 <= y - x`; a hypothesis takes the theorems it is a premise of; a backward premise of the order is proved by the whole prover once more; and the bridge modulo the ring takes them, `0 <= y z - x z` from the nonnegative product `(y - x) z`. `"NumberTheory"` adds `"integerNonnegativeMultiplication"` and `"integerDifferenceOfLessEqual"`. So `x <= y && 0 <= z => x z <= y z` and `0 <= x && 0 <= y => 0 <= x y + x` of the integers are proved (`Superfunctions/Saturation.wl` and `Lemmas.wl`, untrusted; `Library/NumberTheory.wl`).
- **`TypeTheoryDetermine` proves divisibility and remainders at every divisor.** The theorems about `Mod` assume `1 <= s`; a statement without that premise, as `Mod[a b, s] == Mod[Mod[a, s] Mod[b, s], s]` or `Divisible[n, n]`, is proved by splitting the divisor into 0 and a successor, where `"NumberTheory"`'s new `"remainderZero"`, `Mod[n, 0] == n`, and `"quotientZero"`, `Quotient[n, 0] == 0`, compute the case 0. A variable the target compares with 0 splits too, so that `a b == 0 => a == 0 || b == 0` of natural numbers is proved, and a predicate whose definition is an equation, as `Divisible[n, m]`, is unfolded to it by the prover's last strategy, where nothing proves the statement as written: `Divisible[a, d] => Divisible[a b, d]`. A divisor the hypotheses already make positive is not split (`Superfunctions/Saturation.wl` and `Prover.wl`, untrusted; `Library/NumberTheory.wl`).
- **`TypeTheoryAssumptions` repairs statements about remainders and quotients.** A solution of `Reduce` with a parameter, `n == 2 C[1]` for `2 Quotient[n, 2] == n`, is read as the congruence it states, `Mod[n, 2] == 0`. Where Reduce solves nothing, as with a remainder by a variable, comparisons of the statement's own terms are guards: `u < v`, `u <= v` and `u == 0` for its variables and the applications of its arithmetic, kept where the instances show no counterexample under the guard and at least three that meet it and the premises. So `Mod[a + b, s] == Mod[a, s] + Mod[b, s]` gets `Mod[a, s] + Mod[b, s] < s`, and `Mod[a, s] == a` and `Quotient[a, s] == 0` get `a < s`, each proved. The saturation computes `x + 0` and `x + (y + c)` as addition does, and an equation of the rationals' or the integers' operations at 0 or a successor, as `x^0 == 1` and `x^(n + 1) == x^n x`, rewrites (`Proofs/Superfunctions.wl`, untrusted).
- **`TypeTheoryDetermine` proves by contradiction, by cases and by an order's totality, and `TypeTheoryConsequences` specializes where a premise holds.** The saturation closes a goal where a hypothesis meets its negation, where every disjunct of a theorem's disjunctive conclusion meets one, or where a negated equation meets the equation proved by arithmetic. It splits a theorem's disjunctive conclusion into cases each proved with the disjunct as a hypothesis, and an order of natural numbers into its two cases, the other refuted. It tries a closed premise such as `PrimeQ[7]` by `"Decide"`, matches a number as a successor, so that `Binomial[n + 1, k + 1]` meets `Binomial[n + 1, 1]`, and splits a positive variable inside an induction's step. Of the number-theory library's 24 theorems, `TypeTheoryDetermine` alone now proves 14 with `TimeConstraint -> 30`, among them the vanishing of `Binomial` above n, the division identity and the bound on the remainder, against 11; with `TimeConstraint -> 60` also absorption, `(k + 1) Binomial[n + 1, k + 1] == (n + 1) Binomial[n, k]`, by a split without positivity, a theorem with an arithmetic left side found by its applications of `Binomial`, and the cofactor search where the target follows from the instances' equations as polynomials. An instance under a binder that uses its variable is no longer taken; its loose bound variable made the kernel refuse the proof. An equation of the integers' or the rationals' arithmetic that makes a term smaller, as `(y + z) - (x + z) == y - x`, now rewrites, so that the rationals' orders follow from their differences: of the rationals' 135 theorems Determine proves 79 alone, against 69. A closed implication with no Decidable instance is decided by its parts: a premise `"Decide"` refutes closes it, as in the cases of a Boolean. The polynomials it compares now read the integers' and the rationals' ring operations, and a theorem's conclusion `R[c, f[a, b]]` meets a target `R[c, T]` where two known `R[c, t]` give `f[t1, t2]` equal to `T` as a polynomial, the bridge proved by `"Ring"`: the transitivity of the rationals' order from the nonnegative's closure under addition. `TypeTheoryConsequences` specializes a universal statement whose premise the kernel decides at the smallest values where it holds, the other variables kept (`Proofs/Superfunctions.wl`, untrusted).
- **`TypeTheoryDetermine` and `TypeTheoryAssumptions` use the environment's theorems.** Where the tactics alone fail, it takes instances of the environment's theorems as hypotheses: forward at the statement's subterms (`"divisionIdentity"` at each `Mod[n, s]`, `"remainderAddition"` at `Mod[a + b, s]`), and backward at its target (`"remainderUnique"`), the variable its conclusion leaves solved by algebra (the quotient of `n == s q + r`: `Quotient[n, s] + 1` for `Mod[n + s, s]`). It proves their premises by arithmetic and closes the statement by rewriting or arithmetic; the kernel checks the proof (`Proofs/Superfunctions.wl`, untrusted). It also closes the steps of an induction, where a power by a successor is the product it is defined as, and induction tries an exponent first. In `"NumberTheory"`, `TypeTheoryDetermine` proves that a congruence respects sums, products and powers, `Mod[a^n, s] == Mod[Mod[a, s]^n, s]`, `Mod[n + s, s] == Mod[n, s]`, `Quotient[n + s, s] == Quotient[n, s] + 1` and the remainder of a sum of three, and the laws of `Mod` for sums and products from the uniqueness theorems alone. `"NumberTheory"` adds `"remainderIdempotent"`, `Mod[Mod[n, s], s] == Mod[n, s]`; `TypeTheoryDetermine`'s proof slices scale with `TimeConstraint`.
- **`TypeTheoryDetermine` proves that a congruence written as PureMath writes `CongruentQ` is a congruence.** `"NumberTheory"` adds the bridge between the integers' divisibility and the natural numbers' remainders: for natural numbers `x`, `y` and `1 <= m`, `Divisible[x - y, m]` exactly where `Mod[x, m] == Mod[y, m]` (`"divisibleOfEqualRemainders"`, `"equalRemaindersOfDivisible"`), with `"integerCases"` (an integer is a natural number or the negation of a successor), the integers' quotient of a negative number, and `"remainderAddMultiple"`. The prover splits conjunctions in hypotheses and targets, folds an operation of the integers on casts of natural numbers, `"integerOfNatural"[x] + "integerOfNatural"[z]`, into the cast of the natural numbers' operation, takes the theorems a hypothesis is a premise of, proves a backward instance's premise about a lemma's head by the whole prover once more, and keeps each theorem's conclusion as written. With `m > 0 && Divisible[a - b, m]` as the congruence, `TypeTheoryDetermine` proves it reflexive, symmetric and transitive and that it respects sums, products and powers, each in 0.9 to 7.5 s.
- **`TypeTheoryDetermine` proves Fermat's little theorem step by step.** With the partial binomial sums defined, each statement of an outline is proved by `TypeTheoryDetermine` in the environment of the proofs it found before, with no axiom: that a prime `p` divides `Binomial[p, k + 1]` for `k + 1 < p`, Pascal's rule for the sums, the binomial theorem `(a + 1)^n == binomialSum[n, a, n]`, the sums below a prime, the freshman's dream `Mod[(a + 1)^p, p] == Mod[a^p + 1, p]` and `Mod[a^p, p] == Mod[a, p]`, in 80 s in all. `"NumberTheory"` adds `Binomial` by Pascal's rule with `"binomialVanishes"`, `"binomialDiagonal"`, `"binomialOne"` and `"binomialAbsorption"`, `"primeCancellation"` (a prime cancels from a product a unit below it), `"euclidLemma"` and `"remainderBelow"`, each by a tactic script. The prover's saturation rewrites with every rule before those that feed on themselves, the remainder of a sum and of a product, the outermost first, and with reductions eagerly, so that the binomial theorem rewrites `(a + 1)^q (a + 1)` before the remainder of a product splits it; an unknown a theorem's match leaves open takes a term of the goal where the prover may nest itself, as the cancellation's unit takes `k + 1`; and its last strategy splits a positive variable with nesting on. Its rewriting is cheaper: an attempt runs its tactics only where the rewriting simulated on the terms closes the equation, each premise is proved once, and a proof state's goals are read without building their display, which took most of a saturation's time (`Proofs/Superfunctions.wl`, untrusted).

### Changed

- **Saved environments stay readable across releases: the soundness epoch (0.77.0).** A `.tte` or `.wxf` file was read without a check only by the kernel whose hash it recorded, the hash of every byte of the trusted sources, so an edit there that decides nothing new, a wording or a signature's shape, made every hosted file be checked again, as 0.73.0 did to RH's archive for about 14 hours. A file now records `"SoundnessEpoch"`, 1, beside the hash, and a kernel reads without a check the files of its own epoch, whatever kernel of it wrote them. Files written before, which record no epoch, read by their kernel: 481509d2 (0.65.0 to 0.72.0) and a3ac13e2 (0.73.0 to 0.76.0) are both of epoch 1, so every hosted archive, RH's, grh-lean's and Mathlib's, stays readable with no check. The epoch moves only for a soundness fix, a stricter rule or a change in what saved records mean, and every file of an older epoch reads only with `"Check" -> True`. The kernel hash changes with this release and only names the kernel; a statement-only file cut from a file keeps its source's kernel and epoch.
- **The kernel hash is a3ac13e2 (0.73.0).** The two fixes in the trusted sources below change it, from 481509d2: a `.tte` or `.wxf` file saved under the old hash reads with `"Check" -> True`, which checks it again, and saving it again records the new one.
- **The code of `TypeTheoryDetermine`, `TypeTheoryAssumptions`, `TypeTheoryConsequences` and `TypeTheoryTermination` is split by component.** `Proofs/Superfunctions.wl`, 8,900 lines, is the area `Superfunctions/`: `Common` (proof states, core terms, the time budget, the trust gate), `Translation` (core terms and Wolfram Language expressions, the search of instances), the prover in `Prover`, `Booleans`, `Arithmetic`, `Saturation`, `Lemmas` and `Rewriting`, one file for each of `TypeTheoryDetermine`, `TypeTheoryAssumptions` and `TypeTheoryConsequences`, `Termination`, `RewriteTermination` and `LoopTermination` for `TypeTheoryTermination`, and `LLM`; the helpers that cross files are scoped, each with its usage message, and the tests are split the same way. Unused definitions are gone and the lasso proofs share their induction; the behavior is unchanged, and all of it stays outside `$trustedSources`.
- **A finished proof is no longer shown in bold green (0.71.0).** Its header reads as one with goals does, Proof in bold and complete in gray, behind the muted check mark of Wolfram's `Success`, lighter on a dark background; a proof with holes keeps its count of holes in orange and no check mark (`Terms/Formatting.wl`, untrusted).
- **`TextString` writes a term as a failure's message does (0.71.0).** `TextString[TypeTheoryTerm[...]]`, which a string template inserts each parameter with, gave the term's full form, `TypeTheoryTerm[equalityReflexivity[4]]`; it now gives the text of its display, `equalityReflexivity[4]`. This is the half outside the kernel of showing a `Success`'s message: Wolfram's `Success` applies only a string template, which the kernel's successes give from its next kernel-hash release (`Terms/Formatting.wl`, untrusted).
- **`TypeTheoryFormalize` reads a lower bound on an integer argument as its type.** In a definition alone, or one before a catch-all, a condition that bounds an integer argument from below leaves the conditions and becomes the argument's type. A bound of 0, `?NonNegative` or `n >= 0`, gives the natural numbers. A bound of 1 or more, `?Positive`, `n > k` or `n >= k`, gives the subtype of the natural numbers where it holds, shown as `{m ∶ ℕ /; m > 0}` (`/;` as a pattern's condition is written, since `//` is postfix application in the Wolfram Language), and the body reads its natural number as a part, `m[["m"]]`, shown `m〚"m"〛`. `congruentQ[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m]` with a catch-all is `ℤ → ℤ → {m ∶ ℕ /; m > 0} → Prop`, where it was `m > 0 ∧ Divisible[a - b, m]` over `ℕ`. A condition `a && b` is split into its conjuncts, as the compiler lowers it to an `If` (`Elaboration/WolframDefinitions.wl`, `Terms/Formatting.wl`, untrusted).
- **A subtype stands for its element, and a literal is an element of a subtype.** Where its base type is expected, a value of a subtype is its `"element"`, and where another type is, that element coerced on, so that `Mod[a, m]` and `a^m` take a positive natural number `m`. A function's body is coerced to the type expected, as an argument is. Where a subtype of the natural numbers is expected, a natural-number literal is its element with the decision of the condition as its proof, `"subtype"[5, "decideSoundness"["equalityReflexivity"["true"]]]`. A literal outside the subtype, or a variable, gets no proof and fails as a type mismatch that names the subtype (`Elaboration/Elaboration.wl`, untrusted).
- **`TypeTheoryDetermine` and `TypeTheoryAssumptions` take variables of a subtype.** A variable of `{m ∶ ℕ /; m > 0}`, as `TypeTheoryFormalize` reads `m_Integer?Positive`, is taken apart after it is introduced into its element and the proof of its condition, and the parts of `"subtype"[x, h]` left in the goal are reduced, so that `1 <= m["element"]` is proved by arithmetic. The search of instances tries the elements that meet the condition, each made a value of the subtype with the condition decided by computation for the kernel's check, and gives a counterexample as the element: `ForAll[{Typed[n, Subtype[n |-> n > 0]], Typed[a, Naturals]}, congruentQ[a^n, a, n]]` is refuted at `n = 4`, `a = 2`. `TypeTheoryAssumptions` reads such a variable as a natural number with its condition a premise and proposes guards about its element, `PrimeQ[n〚element〛]`. The Fermat tutorial's congruences quantify over the subtype `congruentQ` now takes, and Fermat's little theorem in their form is proved as before (`Superfunctions/Common.wl`, `Translation.wl`, `Determine.wl` and `Assumptions.wl`, untrusted).
- **A recursion on the values before gives the prover its recurrence.** A definition that `TypeTheoryFormalize` reads as a recursion on tuples of consecutive values, as the Fibonacci numbers, gave the prover no equations, since its value at `m` is a part of the recursion's value and not the recursion. Its values at `0, ..., k - 1` and the recurrence `fib[m + 2] == fib[m + 1] + fib[m]` are now read off the definition, reduced at `m`, `m + 1`, ... until the value at `m + k` is a term in the values before, and the kernel checks each by computation: `fib[n] <= fib[n + 1]`, `fib[n + 1] <= 2^n` and `fib[n] <= fib[n + 2]` are proved, which were undetermined. Where a definition recurses on `k >= 2` values before and the search fails in half of the time, the statement of `n` is proved as its instances at `n, ..., n + w - 1`, `w = 2, ..., k`, by induction, and taken as the first of them: the step of `trib[n] <= trib[n + 1]` needs `trib[m + 3]`, which only the instance at `m + 2` has (`Superfunctions/Lemmas.wl` and `Prover.wl`, untrusted).

### Fixed

- **The replay of `FindEquationalProof` reads a lemma stated as a rule.** A proof may state a lemma as the rule it rewrites by, `f[x_, g[x_]] -> e`, and a later step may cite that lemma with another lemma's rule; the replay now reads the statement as the equation and takes the rule from the lemma the step cites, so `TypeTheoryFindProof` proves the inverse of a product in a group, which failed with "a step states no equation".
- **`f \[Application] x` is the declared constant where the environment declares `Application`.** The notation stays `f[x]` elsewhere; the combinators of `AxiomaticTheory` declare `Application` as their operation.
- **The searches read the record of every constant only in an environment of at most 5000.** `TypeTheoryAssumptions` tried the theorems whose conclusion has a goal's head, `TypeTheoryDetermine` looked for the propositional axioms its models of opaque symbols must satisfy, and the proof of an existential statement looked for the unary functions of the witness's type, each by reading the record of every constant of the environment: in an environment that extends a lazily read archive, this decodes the whole archive, 1.5 million constants for the Riemann hypothesis's. In an environment of more than 5000 constants they now read none, as the saturation's theorems and the predicates of `TypeTheoryAssumptions` already did; `TypeTheoryDetermine` then gives no verdict of independence, since a model that has not seen every axiom on its symbols may break one.
- **`TypeTheoryFormalize` reads a range quantifier's predicate that names no local.** `AllTrue[Range[n], Function[d, d >= 1 || d == 1]]` and `NoneTrue[Range[n], # < 1 &]`, whose predicates use none of the definition's variables, were not read: the compiler quotes such a function, where it interprets one that names a local, as `Function[d, Mod[n, d] != 0]`. Both are read the same way now.
- **The replay of an equational proof stops at its first conclusion (0.78.0).** `FindEquationalProof` may go on from the conclusion that proves the goal, rewriting it to a second one, and the replay read the first as a lemma and failed, in `"FindEquationalProof"` and `"FindProof"` alike: `"FindProof"` now proves `(0 + a) + b == b + a` in the integers from the premises it selects.
- **`TypeTheoryTactic["FindEquationalProof"]` replays proofs that use an unoriented equation (0.78.0).** A completion leaves an equation such as commutativity unoriented and writes it `l <-> r`, matched by either side, and the replay read only `l -> r`: a proof from ring axioms, as `x·0 == 0` or `(-x)·y == -(x·y)`, built a term the kernel rejected. The replay now takes the side a critical pair names, or for a rewrite the side that matches, and a variable only one side has becomes a new variable of the equation; a step it cannot read fails with its reason instead of reaching the kernel. The replay also checks the proofs of THVMLink's `TFindProof`, which come in the same form.
- **A library changed under the same kernel is built again (0.77.0).** The library environments the release saves were read wherever their kernel hash was this kernel's, so a checkout whose library or elaboration changed read the old file, as 0.66.0's NumberTheory once lacked `Binomial`. A saved library now records the hash of every source of the paclet's Kernel directory and is read only by the sources that saved it. A library whose build fails gives its failure, where marking it with the library's name failed with a message.
- **An instance missing under a binder is reported missing (0.74.0).** An instance whose type names a variable of a `Function` or `ForAll` was lifted, with the variable abstracted, before it was searched for, and no pass searched for the lifted one, so `Decide[p]` of a variable `p` without an instance failed as an implicit argument left unsolved. Such instances are searched for while their variables are in scope, and a missing one gives `NoInstance`: "No instance of `Decidable[p]` is found."
- **A string that names a constant is the string where `Strings` is expected (0.74.0).** `Typed["zero", Strings]` failed, as `"zero"` names the natural number; a literal that names no constant was already the string there. Where the type expected is `Strings` and the constant does not fit, the literal is the string, so `Typed["zero", Strings]` and a list of such strings at `{Strings}` elaborate, and a string read back whose text names a constant is ascribed `Strings`, so that it reads back as the string and not as the constant.
- **An argument waits for a later one that decides the integers (0.74.0).** Elaboration typed `If[c, a, b]` by its first branch, so `If[n >= 3, n - 3, -1]` of a natural `n` was refused at `-1`, and `TypeTheoryFormalize` left `Abs[n - 3]` an axiom. Where a later argument fails the implicit type an earlier one decided, the term is elaborated once more with the earlier one waiting, as a natural literal already did, and coerced to the type the later one decides: both elaborate at the integers, and `Abs[n - 3]` is a definition ℕ → ℤ with Wolfram's values.
- **`TypeTheoryFormalize` reads a difference of natural numbers as Wolfram computes it.** A difference `a - b` of arguments that are natural numbers was the natural numbers' subtraction, which stops at 0, so `fiveAway[n_Integer?NonNegative] := If[n - 5 == 0, 0, 1]` was 0 at 3, where Wolfram's is 1. A difference is now the natural numbers' only where `a >= b` is known where it is written: under a condition or an `If` branch that says so, as `y - x` in `If[x <= y, y - x, x - y]`, `n - 1` after a definition for `f[0]`, and `n - 3` in `Max[n - 3, 0]`, or for an argument of a subtype, `m - 1` of `m_Integer?Positive`. Anywhere else it is the integers' difference, and in an environment without the integers the definition is an axiom that says why. The reading through fuel no longer refuses a definition that subtracts, so `countdown[n_] := If[n - 5 == 0, 0, If[n == 0, 1, countdown[n - 1]]]` is a definition that computes as Wolfram does. `Abs[n - 3]` of a natural `n` is an axiom now, where it was 0 below 3: its branches are natural numbers and integers, and elaboration types an `If` by its first branch (`Elaboration/WolframDefinitions.wl`, untrusted).
- **The kernel's successes show their messages (0.73.0).** `TypeTheoryCheck[term, type]`, `TypeTheoryCheck[env]` with either kernel and `TypeTheoryTranslate` gave their `Success` a `TemplateObject`, which Wolfram's `Success`, applying only a string or a message name, shows as raw fields. Each gives a string now, and the box reads "All 428 constants of the environment check again from their declarations." The wording is `successTemplate`'s, in `Terms/Formatting.wl`, outside the kernel hash: the trusted code asks for it only once its check has succeeded, and keeps it only as a string.
- **A theorem's signature leaves out the tactics that proved it (0.73.0).** `Information[env, "Signature"]` and `TypeTheorySignature` read a theorem as an axiom of its statement, but the record kept the tactics a theorem has recorded since 0.65.0, so an environment, its `.tte` and a statement-only file cut from it hashed a theorem otherwise than a statement-only file written directly. The four readings are one, which drops the tactics; a record without tactics hashes as before, so no published fingerprint changes.
- **A natural literal no longer decides a type that the arguments after it decide (0.73.0).** The arguments of an application are elaborated in order, so the literal in `If[n == 0, 1, 2 n]` or `1 == n` of an integer `n` made the implicit type ℕ, and `n` was refused; `TypeTheoryFormalize` then read `Which[x == 0, 0, True, x]` and the `If` of `f[0] := 1; f[n_Integer] := 2 n` without their integer types. Where an elaboration fails after a literal decided a type so, it is now done once more with such literals waiting for the arguments after them, which give ℤ; a literal that nothing after decides is a natural number still, and a term that elaborated in order keeps its elaboration (`Elaboration/Elaboration.wl`, untrusted).
- **A forged definition is refused at once without the compiled kernel's library (0.73.0).** A failure's message reads its terms back, and a term shared as a graph of few nodes can be a tree of very many: a definition whose value doubles forty times, 2^40 leaves in forty nodes, given the wrong type, was refused by the compiled kernel in a tenth of a second and by the Wolfram Language checker only after more than five minutes, all of them spent reading the term back for the message. A term of more than 100,000 nodes as a tree is now shown as a `Skeleton`, «a term of more than 100000 nodes», and the refusal takes 0.05 s (`Terms/SurfaceSyntax.wl`, untrusted).
- **`TypeTheoryDetermine` proves with the time left after a pass whose cases ran out (0.73.0).** The proof portfolio runs first in a slice of `TimeConstraint`, and again with the time left only where it failed as `TimedOut`; a case or a split inside it that ran out of its share fails otherwise, so that `absoluteValue[-x] == absoluteValue[x]`, two splits deep, was undetermined on a loaded machine after 10.8 s of `TimeConstraint -> 30`. A pass that used most of its slice is tried again now (`Superfunctions/Determine.wl`, untrusted).
- **The search of instances stops where its instances run out of time, and its bound is what it reached.** Each instance has half a second, and the search went on past the ones that ran out of it: a definition the Wolfram Language computes in exponential time, as the Fibonacci numbers by their two values before, took the search's whole share, 12 s of `TimeConstraint -> 30`, before the prover began. The search now stops at the third instance in a row that runs out, and the evidence's `"Bound"` is the largest value it evaluated, as documented, not the largest it would have tried, 1999 for one variable: statements about the Fibonacci numbers take 3 to 5 s (`Superfunctions/Translation.wl`, untrusted).
- **The conjectured lemmas come before the search, not after it.** `TypeTheoryDetermine` searched with a definition's equations first and conjectured lemmas only in the time that search left; on 4 CPUs it left none, and `4 cubes[n] == (2 triangle[n])^2` was undetermined. The lemmas are now proved first, each by induction on its variable with the equations in an equal part of half of the time, and the search runs once, with the equations and the proved lemmas, in the rest; induction alone proves `2 triangle[n] == n^2 + n` in less time than the whole search, which tried the environment's theorems first (`Superfunctions/Prover.wl` and `Lemmas.wl`, untrusted).

- **`TypeTheoryAssumptions` finds `1 <= c` for cancellation again.** At the default `TimeConstraint`, `TypeTheoryAssumptions[ForAll[{a, b, c}, a c == b c \[Implies] a == b]]` gave `{}`: the candidates ran out of time one after another, among them ones true where the statement fails, which cannot suffice. A candidate true at one of the statement's counterexamples is now dropped before any proof, candidates equal after arithmetic on literals are one, and where none is verified by the deadline the two simplest that ran out of time are tried once more with a longer budget; `0 + 1 <= c` is verified then, as `1 <= c` (`Superfunctions/Assumptions.wl`, untrusted).
- **A type given to `TypeTheoryFormalize` may name `Naturals` (0.70.0).** `TypeTheoryFormalize[f, "Type" -> (Naturals -> Naturals)]` and `TypeTheoryFormalize[Typed[f, Naturals -> Naturals]]` made a definition by recursion on a natural number an axiom, `"NotRead" -> "Type"`, where the same type written with `NonNegativeIntegers` gave the definition: the reading compares the held domains with `NonNegativeIntegers` to find the recursion, and `Naturals`, the name the prelude exports for it, was not read as the constant it names. It is now (`Elaboration/WolframDefinitions.wl`).
- **`TypeTheoryConsequences` and `TypeTheoryTermination` give their steps a share of `TimeConstraint`.** Their proofs ran under fixed limits, a consequence's proof 5 s and its check against the background 0.35 s, a loop invariant's 1.5 s and a rewrite weight's 3 s, whatever `TimeConstraint` said, so that a slower machine lost proofs a larger `TimeConstraint` could not give back. Each limit is now its value at the default budget scaled by `TimeConstraint`, as `TypeTheoryAssumptions` and `TypeTheoryDetermine` scale theirs, and so are `TypeTheoryDetermine`'s model, axiom and classical checks; at the default the limits are as before (`Superfunctions/Consequences.wl`, `Termination.wl`, `LoopTermination.wl`, `RewriteTermination.wl` and `Determine.wl`, untrusted).
- **`TypeTheoryDetermine` uses the time left before it gives up.** Its proof portfolio has a share of `TimeConstraint`, 48 s of 120, and a proof that ran out of it was reported `"Undetermined"` with the rest unused: the first step of Fermat's little theorem, that a prime divides `Binomial[p, k + 1]`, took 35 s in one kernel and over 48 s in another, after other definitions, and the tutorial's step failed from 0.67.0 on, whose new strategies run before the one that proves it. Where the portfolio ran out of its share and the other searches find nothing, it runs again with the time left, as `TypeTheoryAssumptions` retries a candidate. The test of the tutorial's steps proved each step in an environment that had it as an axiom already; each is now proved from the steps before it only (`Superfunctions/Determine.wl`, untrusted).
- **`TypeTheoryTermination` no longer calls a divergent definition terminating (0.68.0).** Its weight interpretation weighed a rule's left side as written, pattern syntax included, so `f[a_Integer] := f[a + 1]` was `"Terminating"`, `"Verified" -> True`, by a certificate about the expression `f[Pattern[a, Blank[Integer]]]`: a true theorem about the rule's written left side, which the kernel checked rightly and which says nothing about the rule's calls. The error was the untrusted step from that theorem to termination. A named blank `x_h` is now a variable, and the weights are used only where every right side is built from the rules' own symbols and symbols with no values, since a right side such as `f[Apply[g, {x}]]` evaluates back to what the rule removed. An integer recursion or loop is analyzed only where its definitions call no other code: a base value that called the function, or a helper that called back, gave a ranking for a recursion that never ends. Base cases on integer literals, `f[0] := 0`, join the recursion's guard; a recursion with no base test, `f[n_Integer] := f[n + 1]`, is proved `"NonTerminating"`; a divergence is reported only with its proof, and only where nothing around the recursive call holds or stops its evaluation, as `And` does. The fuel bound reads with the loop's names (`Proofs/Superfunctions.wl`, untrusted).
- **`TypeTheoryEnvironment["NumberTheory"]` has 0.66.0's theorems (0.66.1).** A library environment is read from the file the release saves with it wherever that file's kernel hash is the running kernel's, and 0.66.0 kept 0.65's kernel, so its release read 0.65's `NumberTheory.wxf` and saved it again: the archive's environment had no `Binomial`, and the steps of Fermat's little theorem failed with `ElaborationFailed`. A release now removes the saved files before saving the libraries, so each is built from its source (`pacletpage.wl`).
- **`"PolynomialReduce"` among many atoms stays within memory.** Where Wolfram's `PolynomialReduce` finds no cofactors, the tactic solves for cofactors of growing degree, and it listed their monomials as the tuples of exponents filtered by their total: (d + 1)^n tuples for n atoms, 4^15 at degree 3 among 15, which filled gigabytes in a fraction of a second on a goal with a dozen hypotheses. The monomials are now made degree by degree, C(n + d, d) of them, the search stops past 2000 unknowns, and a goal with no useful hypothesis no longer gives `Dot::dotsh` (`Proofs/Ring.wl`).
- **`TypeTheoryTermination` shows a recursion's measure in the function's own names (0.67.0).** The measure and the divergence invariant read in the names of the function's parameter and the variable it steps, `n` and `n <= -1` for `f[n] -> f[n - 1]`, where they showed an internal `i` and nothing; `TypeTheoryAssumptions` computes the sums and products of numbers in an assumption it proposes, so a domain's bound reads `1 <= c` and not `0 + 1 <= c` (`Proofs/Superfunctions.wl`).

### Performance

- **The first-order stage scans the environment's equations once.** The candidates of `"FindProof"`, the theorems and axioms of the environment that are equations up to binders, were found by reading the record of every constant at each goal, so each `TypeTheoryDetermine` call with the first-order stage paid the whole scan again; they are now kept for the last 16 pairs of environment and type, as an environment never changes.
- **`TypeTheoryTermination` proves a structural recursion by checking its one definition (0.75.0).** The proof of a `"StructuralRecursor"` result was the check of every constant of the extended environment again; it is now the kernel's check of the definition's value against its type, which is what makes the function total. A Fibonacci recursion in `"NumberTheory"`, 447 constants, takes 0.22 s instead of 31.3 s (`Superfunctions/Termination.wl`).

### Documentation

- **The Mathlib tutorial's notation applies again (0.74.0).** Since 0.58.0 a term shows an instance argument that elaboration cannot find again by name, and the import does not declare Lean's instances as instances, so `a + b` showed as `HAdd.hAdd[a, b, self → instHAdd[...]]`, which the tutorial's two-argument `MakeBoxes` rules did not match: its terms and goals kept Lean's heads instead of `a + b`, `a^2` and `a | b`. The rules take what follows the explicit arguments with `___` now, and the tutorial says why the instance shows.
- **Every page follows the documentation rules (0.70.0).** The rules for TypeTheory's pages are in `DOC_GUIDE.md`: the analysis functions named as themselves, mathematics in the prose as inline LaTeX, another environment made the default with `SetTypeTheoryEnvironment` and extended with `SetTypeTheoryEnvironment[{...}]` instead of passed to each call, the options and constructions a reader would not guess explained, `Naturals` for the natural numbers, operators infix (`a \[Implies] b`, `a && b`, `!a`) and no helper definitions. The 101 pages beside the analysis functions' follow them: their code writes 204 blocks infix and with `Naturals`, each checked to parse to the same expression, their prose about 600 formulas in LaTeX, and every tutorial and example that sets the default sets the prelude back at its end. The Programs and Proofs tutorial keeps its named environments for the machine, which later cells build on. `TypeTheoryFormalize`'s page and the Elaboration tutorial show `Sum` and `Product`.
- **The pages of the four analysis functions and their two tutorials extend the default environment.** The pages of `TypeTheoryDetermine`, `TypeTheoryAssumptions`, `TypeTheoryConsequences` and `TypeTheoryTermination`, Automated Analysis and Discovery and Determining Fermat's Little Theorem set and extend `$TypeTheoryEnvironment` with `SetTypeTheoryEnvironment` where they passed an environment to each call, and set the prelude back at their end. They write implications infix, `a \[Implies] b`, the mathematics of the prose in LaTeX, the natural numbers as `Naturals`, and explain the options they use; the Fermat tutorial takes each step by `TypeTheoryDetermine` and `SetTypeTheoryEnvironment` directly, without a helper of its own.
- **The Riemann Hypothesis tutorial compares the public proofs.** A section from the RH session sets the original release (1,484,705 constants, 1,246,092 theorems) beside the readable and compact editions of lsernau/grh-lean: code lines, constants, theorems checked, CPU-hours and peak memory, with the same `riemannHypothesis` fingerprint in all three; the readable edition is verified in full (177,369 theorems) and the compact one but for three theorems.
- **The Riemann Hypothesis tutorial runs on the archive of kernel a3ac13e2 (0.73.0, 0.78.0).** The kernel hash a3ac13e2 refused `rh-statements-481509d2.tte` but with `"Check" -> True`, so 0.73.0 to 0.77.0 showed the tutorial's examples without their results while the library was checked again. 0.78.0 evaluates them on `rh-statements-a3ac13e2.tte`, saved from that check, and says why later releases keep reading it: it belongs to soundness epoch 1.
- **The tutorial Determining Fermat's Little Theorem.** The congruence is read from a Wolfram Language definition by `TypeTheoryFormalize`. `TypeTheoryDetermine` refutes the conjecture without a prime at `n == 4, a == 2`, `TypeTheoryAssumptions` proposes `PrimeQ`, and the theorem alone stays undetermined. Then an outline is determined step by step, each proof kept as a theorem, to Fermat's little theorem in `Mod`'s form and in the congruence's. The tutorial ends with what was supplied by hand and how the prover finds the proofs; the guide, `TypeTheoryDetermine`, `TypeTheoryAssumptions` and Automated Analysis and Discovery link it.
- **Six guides instead of one, every listing dashed.** The TypeTheory guide's sixteen sections become six guides it links, as PureMath's are: Terms and Environments, Checking and Computing, Proofs, The Prelude, Integers, Rationals and Machine Integers, and Homotopy and Cubical Type Theory. Every function listing shows a long dash between its names and its description, those that list the names of constants too (issue #2).
- **The site on PacletPage 0.3.111 (0.66.2).** Its pages follow the reader's system between light and dark until the reader picks one, and dark pages draw line art on a transparent background (`pacletpage.wl` pins 0.3.111, where 0.65.0 to 0.66.1 pinned 0.3.104).
- **The tutorials in order (0.69.0).** The twenty-one tutorials run from Getting Started through the prelude, elaboration, the integers and rationals, the Wolfram Language, automated analysis and Fermat's little theorem, other rules and foundations, to Mathlib, the Riemann Hypothesis and Wolfram's (2,3) machine, numbered in their titles, which PacletPage 0.3.113 reads as their order and hides where a title shows; the site lists them so, and the TypeTheory guide too. PacletPage 0.3.113 also gives a notebook in the desktop Wolfram 15 front end its dark or light background.

## 2026-W48 (November 23 to 29), in progress

Versions 0.60.1 to 0.65.0.

### Added

- **TTE files (`.tte`): a single seekable file a `TypeTheoryEnvironment` is read from lazily.** Large environments can now be exported to and opened from a pure-WL single-file seekable binary container (`Checking/LazyEnvironments.wl`, inside `$trustedSources`) via `Export["env.tte", env]` and `TypeTheoryEnvironment[File["env.tte"]]` without deserializing the full environment into RAM (`docs/notes/Format3.md`). The format uses 64-bit offsets and single-pass forward streaming (with a bounded streaming writer), separates statement/definition node blocks from trailing proof-value node blocks so type and signature queries perform zero proof I/O and a statement-only `.tte` can be cut without decoding proofs, stores an optional CSR dependency index for O(1) `TypeTheoryAxiomClosure` and overlay `CompiledKernel` cone extraction, authenticates every block with a SHA-256 hash table bound into the manifest hash, gives the same content hash as a WXF file of the environment (`Information[env, "Hash"]`), and round-trips identically across Wolfram 15.0 and WolframKernel v2.
- **Proof analysis and discovery: `TypeTheoryDetermine`, `TypeTheoryAssumptions`, `TypeTheoryConsequences` and `TypeTheoryTermination`.** Four untrusted proof-search and analysis functions sit on top of `TypeTheoryProof` and `TypeTheoryTactic` (`Proofs/Superfunctions.wl`, outside `$trustedSources`), with every returned proof certificate checked again by the trusted kernel: `TypeTheoryDetermine` decides propositions as `"Proved"`, `"Refuted"` (with counterexample witness), `"Independent"` (with kernel-checked true and false models), or `"Undetermined"`; `TypeTheoryAssumptions` abducts ranked, sensible, non-vacuous missing assumptions that turn an unprovable statement into a kernel-checked theorem or close open goals of a `TypeTheoryProof`; `TypeTheoryConsequences` derives ranked, non-trivial consequences verified to genuinely use the hypothesis in their proof term (short-circuiting to `False` on inconsistent assumptions); and `TypeTheoryTermination` certifies termination, conditional termination, or divergence (lasso cycles, self-embedding invariants, polynomial weight interpretations, and Farkas affine ranking functions) of formalized Wolfram Language functions, loops, and rewrite rules. All four run strictly offline by default (`Method -> Automatic`) with optional `LLMFunction` assistance (`Method -> "LLM"` or `{"Heuristic", "LLM"}`), documented in four symbol reference pages and the tutorial `AutomatedAnalysisAndDiscovery`.
- **Zermelo-Fraenkel set theory, `TypeTheoryEnvironment["ZFC"]`.** The prelude with Aczel's model of the sets of ZFC (`Library/ZFC.wl`, outside `$trustedSources`): a set is a well-founded tree of sets, `"Set"`, a quotient of pre-sets by extensional equivalence, with membership `Element` and classes, and every axiom of ZFC (extensionality, regularity, separation, pairing, union, power set, replacement, infinity and choice) is a theorem proved from the prelude's three axioms; the library declares no axiom of its own. It is saved with the other library environments, and the tutorial Zermelo-Fraenkel Set Theory builds it and reads its theorems back. MetamathLink imports set.mm into it.
- **TTE, the format of Import and Export for environment files.** Loading the paclet registers TTE (`.tte`) with `ImportExport`RegisterImport` and `ImportExport`RegisterExport` (`Formats/EnvironmentFiles.wl`, outside `$trustedSources`): `Import[file, "TTE"]` gives the environment, read lazily, `Import[file, {"TTE", element}]` its `"Constants"` or `"Hash"`, `Import[file, "TTE", "Check" -> True]` checks every declaration again, and `Export[file, env, "TTE"]` writes it with the writer's options. Import reads only through `TypeTheoryEnvironment[File[file]]`. Wolfram 15 takes a registered format by its name, so `Export["x.tte", env]` and `"FormatVersion" -> 3` name it, and `Import` names it too. `Export` of an environment as TTE gives the file name, as `Export` does, where it gave `File[...]`. The format has its reference page, ref/format/TTE.
- **Domains in the condition of a quantifier.** `ForAll[n, Element[n, Integers], n < 2 n]` is `ForAll[Typed[n, Integers], n < 2 n]`, as the Wolfram Language writes a domain: in `ForAll[x, condition, body]` and `Exists[x, condition, body]` a conjunct `Element[x, A]`, `Element[x | y, A]` or `Element[{x, y}, A]` of the condition, over variables without a type, is their type, and the rest of the condition stays one (`Elaboration/Elaboration.wl`, outside `$trustedSources`). Where the environment declares `Element`, as `"ZFC"` does for the membership of sets, the condition is that membership, as before. From 0.65.0 `TypeTheoryExpression` reads such a quantifier back the same way, `ForAll[{Typed[n, Integers]}, n < 2 n]` as `ForAll[n, Element[n, Integers], n < 2 n]`, so the reading elaborates to the same statement, where it gave `ForAll[{n}, n < 2 n]`, a statement about natural numbers; the domains read so are the natural numbers, `Integers`, `Rationals` and `Booleans`, and variables of one domain share an `Element` (`Checking/Queries.wl`).
- **Elementary number theory, `TypeTheoryEnvironment["NumberTheory"]`.** The integers with the meanings of the Wolfram Language's functions of elementary number theory, each a definition named by its symbol, no axiom of its own (`Library/NumberTheory.wl`, outside `$trustedSources`; its name joins `$environmentNames`): `Divisible` of natural numbers and of integers, overloaded as `Mod` is, `EvenQ` and `OddQ` of integers, `PrimeQ` of natural numbers and `PowerMod` with a natural exponent. Divisibility and parity are decidable, so `"Decide"` settles a closed instance as the Wolfram Language computes it, and division with remainder is proved: `"divisionIdentity"`, `n == s Quotient[n, s] + Mod[n, s]`, and `"remainderLess"`, `Mod[n, s] < s` for `1 <= s`. It is saved with the other library environments. It is the vocabulary of the plan in `docs/notes/SuperfunctionsInNumberTheory.md`: a function written with these built-ins is read by `TypeTheoryFormalize` with nothing declared by hand.
- **`TypeTheoryFormalize` reads conditions and connectives, and says why where it does not.** Pattern tests (`m_Integer?Positive`), a condition on a single definition, and a catch-all `f[___] := False` after it are read, so that a predicate is the conjunction of its conditions and its body; `&&`, `||`, `True`, `False`, `===` as equality and calls in last position are read too, and an integer that a definition's conditions require to be at least 0 is a natural number. PureMath's `CongruentQ` and `FermatPseudoprimeQ`, as PureMath writes them, are definitions in the number-theory environment. An axiom that stands for definitions not read says why in its `"Annotation"`, `<|"NotRead" -> tag, "Message" -> sentence|>`, which `Information[environment, "Annotations"]` lists (`Elaboration/WolframDefinitions.wl`, outside `$trustedSources`). Of 21 number-theory definitions in `scripts/formalize_number_theory.wls`, 15 are read in the number-theory environment and 11 in the integers, against 5 before.
- **`TypeTheoryDetermine` and `TypeTheoryAssumptions` search instances, evaluated by name.** `TypeTheoryDetermine` searches a universal statement over natural numbers and integers at small instances, each evaluated by the Wolfram Language with every constant named by a function of the language computed by that function (`PrimeQ`, or a function `TypeTheoryFormalize` read, as PureMath's `CongruentQ`); the kernel decides each instance found false, premise by premise, so the naive conjecture `1 <= n ⇒ CongruentQ[a^n, a, n]` is refuted at `n == 4, a == 2`, and an undetermined result carries `"Evidence"`, the instances that hold. `TypeTheoryAssumptions` proposes the environment's predicates as guards, kept where the search finds no counterexample under them: `PrimeQ[n]` for that conjecture, open with its evidence (`Proofs/Superfunctions.wl`, outside `$trustedSources`). These are stages 1 to 3 of the plan in `docs/notes/SuperfunctionsInNumberTheory.md`.
- **A proof records its tactics.** `proof["Tactics"]` gives the tactics applied to a `TypeTheoryProof`, in order, each as it was given (a term in place of a tactic as `"Exact"` takes it), so `TypeTheoryProof[statement, proof["Tactics"]]` proves the statement again; a tactic that fails records nothing, and the tactics a tactic runs inside it, as `Automatic` runs its portfolio, are not among them (`Proofs/ProofStates.wl`, outside `$trustedSources`). `proof["Properties"]` lists a proof's properties, and `Information[proof, property]` gives each as `proof[property]` does; a tactic gives its `"Name"` and its `"Arguments"`, held, both ways too. From 0.65.0 a theorem proved by a `TypeTheoryProof` keeps them, so `TypeTheoryEnvironment["Wolfram23"]["minskySimulation"]["Tactics"]` gives the tactics of that rung: `theorem["Tactics"]` and `Information[theorem, "Tactics"]` give them, the declaration read back shows its option `"Tactics"`, and `TypeTheoryProof[statement, theorem["Tactics"]]` proves the statement again. They are data that checking never reads, `TypeTheoryTactic` objects that hold their arguments completely, so reading them evaluates nothing, even from a forged file; `.wxf` and whole `.tte` files keep them and a `.tte` of statements alone leaves them out with the proofs (`Checking/Declarations.wl`, `Terms/Properties.wl`).

### Changed

- **A smaller trusted kernel, whose hash is 481509d2.** What decides no theorem left `$trustedSources` in 0.65.0: proof trees (`Proofs/ProofTrees.wl`), the properties objects give (`Terms/Properties.wl`) and the summary boxes of environments and rules (`Terms/Formatting.wl`); no trusted code calls them, and what audits a term, its `"AxiomClosure"` and `"Holes"`, stays (`docs/notes/Kernel.md`). Terms, declarations, rules and derivations now give their properties both ways, as proofs and tactics do since 0.64.2: `object["Properties"]` and `Information[object, "Properties"]` are one list, and `object[property]` and `Information[object, property]` agree on each. The kernel hash a saved environment records changes with the trusted sources, so a `.wxf` or `.tte` file saved by 0.64.x is refused unless it is read with `"Check" -> True`, which checks it again; the Riemann Hypothesis tutorial's archive was checked again under the new kernel, not stamped with its hash.

### Fixed

- **Arithmetic imported from Lean no longer reaches the recursion limit.** Lean compiles `Nat.add`, `Nat.mul` and `Nat.pow` from structural recursion, so unfolding a product by `x + 100000001` computed the product at every predecessor first, and six theorems of the grh-lean development stopped at the recursion limit. The registered addition, multiplication and power now reduce by the defining equations their registration checks, in weak head reduction and in lazy delta alike, where the second argument reduces to zero or a successor, and a product by a positive literal reads the whole offset of its second argument at once, `c (s + k)` as `c s + c k`; a literal or stuck second argument unfolds the definition as before (`Checking/NaturalNumbers.wl`, `Checking/TypeChecking.wl`). All six now check, with no hole; `scripts/offset_agreement.wls` compares the folds with unfolding alone, products and powers by `y + n` among them, and finds no disagreement.
- **The symbol list on the right of the site is back.** 0.63.1 to 0.64.1 published the site without PacletPage's symbol index rail, from a request read backwards; `pacletpage.wl` now sets `"SymbolsRail" -> True`, which also keeps it once PacletPage turns it off by default.
- **Checks with Method -> "Compiled" end when the compiled kernel does.** On a theorem imported from Lean whose proof is a DAG of billions of leaves, `TypeTheoryEnvironment[env, declarations, Method -> "Compiled"]` spent minutes after the compiled kernel had checked it, applying the rules with which `compiledDeclarations` (`Checking/Declarations.wl`) chose its outcome, which held the declarations; it chooses with `Block` and `Which` now, outcome for outcome the same. On RH's replay the last such theorem is checked in 52 s, where the old code had not finished in 900 s.
- **Immediate failure unwinding on shared DAGs in the compiled kernel.** `arenaEnter` in `Checking/CompiledKernel.wl` now returns immediately whenever `hStatus != 0` (and `arenaInstUniv` skips `arenaUnivStore` on failure), preventing mid-walk `eCapacity` failures inside deep shared DAGs from unrolling sibling branches unmemoized instead of returning `eCapacity` to trigger the automatic `2x` capacity retry.
- **Open large-literal natural-number arithmetic in the compiled kernel.** Registered natural-number definitions no longer force full delta reduction on their arguments while `arenaWhnfCore` runs without unfolding (`unfold == 0`), and binary literal evaluation checks the second (recursive) argument before the first, preventing open products such as `(x + 1) * 10^9` inside sums from unfolding one unit at a time to the recursion-depth limit.
- **`TypeTheoryAssumptions` keeps its answers on a slower kernel.** Each candidate's sufficiency proof had a fixed 2.5 s, so a slower machine or kernel lost assumptions while most of the `TimeConstraint` was left: on 0.62.2 the proofs of `4 <= n` and `n != 3` for `n^2 <= 2^n` grew from about 2 s to 2.9 s and 3.6 s, and only `n == 0` came back. A candidate whose proof runs out of time now tries again with twice its share of what is left of the budget, so every answer of the first pass stays and leftover time finds the slow ones; and a proof search that runs out of time says so even when the time limit's abort comes back as a plain abort, which had made those candidates look refuted. Every other step's own time limit (candidate generation with `Reduce`, the non-vacuity and ranking checks, the algebraic catalog) now scales with `TimeConstraint` too, unchanged at the default 15 s, so a larger budget on a slower machine reaches every step; and a tie in ranking goes to the earlier candidate, where it had followed the session counters in the proofs' environment names.
- **A time limit around TypeTheory gives its own fail value.** `TimeConstrained[TypeTheoryProof[...], t, fail]`, and a time limit around any exported function, gave `$Aborted` where the limit ran out during a kernel call: the wrapper that turns the kernel's recursion limit into `Failure["RecursionLimit", ...]` (`catchKernelFailure`, `Checking/Environment.wl`) caught every abort with `CheckAll` and raised it again as a new one, which the enclosing `TimeConstrained` did not take for its own. It now catches the recursion limit by its tag and lets aborts and other throws through.
- **`scripts/run_tests.wls` tests the checkout it is run from.** The test files load the paclet with `Needs`, which takes the highest version the paclet manager knows, so a checkout older than an installed release was tested as that release. The runner now loads the checkout's own code first and prints the version and directory it tests.

### Performance

- **A compiled check that runs out of room keeps what it checked.** A compiled pass whose arena fills has declared a prefix of the order; the pass again with twice the room now takes those constants as they are and checks the rest, where it started from the first constant (`Checking/CompiledKernel.wl`). A declaration's check writes nothing a later one reads but the mark that the constant is declared, so the verdict is a whole pass's, and a proof forged after the prefix is still refused.
- **TTE files are written in linear time.** Writing a batch of records appended each record's dependency entries to the writer's buffers, copying them every time, so a batch was quadratic in its records; the entries are now joined once (`Checking/LazyEnvironments.wl`).
- **A term of a large lazy environment shows at once.** Showing a term asked for every coercion of its environment, reading every record: a term of a TTE environment of 1,484,705 constants took minutes to show, and the docs build timed out on the Riemann Hypothesis tutorial. Whether a constant is a coercion is now read from its record when it is first shown (`Terms/Formatting.wl`).
- **Hash-consing where it pays.** A rebuild of a term (substitution, lifting, abstraction in `Terms/CoreTerms.wl`) is plain first, and starts again hash-consed once the new nodes it builds make a tree of more than `$hashConsTreeLimit` (30,000) nodes; an unchanged subterm counts nothing, since comparing two rebuilds stops at a subterm they share. Small checks no longer pay about two microseconds a node for hash-consing that shares nothing: a proof of `4 <= n => n^2 <= 2^n` by `TypeTheoryAssumptions`' prover takes 1.77 s, from 2.27 s, as fast as with none, and a large shared DAG is hash-consed after a few of its levels. `TYPETHEORY_HASHCONS` set to `"On"` or `"Off"` hash-conses every rebuild or none, for tests.
- **Amortized compaction/rollback threshold in `Checking/CompiledKernel.wl`.** `compiledCheckWith` now passes `settings[[14]] = Max[200000, Quotient[hCap - numNodes, 2]]` via `compiledRunSettings` (outside `$program`, zero binary rebuild), guaranteeing that every scratch rollback or compaction reclaims at least as many nodes as `arenaReinsertScratch` rehashes and eliminating quadratic thrashing on multi-million-node proof cones.
- **Two-level flat-tuple term encoding across serialization and compiled-kernel input.** `Checking/SavedEnvironments.wl`, `Checking/CompiledKernel.wl`, and `Checking/LazyEnvironments.wl` now deduplicate composite terms globally only by flat integer/leaf row tuples while isolating each kernel-generated `Recursor` record in a fresh per-record pointer cache (and bypassing seeded root lookups for recursors in `CompiledKernel.wl`). Non-recursor records still share one pointer cache across a batch so shared DAG subterms from an import table are visited once, eliminating cross-record structural `SameQ` explosions between imported constructors and rebuilt recursors during `Information[env, "Signature"]`, saving to WXF and TTE files, and compiled-kernel input preparation.
- **Hash-consed term rebuilding in `Terms/CoreTerms.wl`.** Bottom-up integer-ID hash-consing (`withHashCons` / `withFreshHashCons`, scoped to kernel check caches in `Checking/TypeChecking.wl`) across bound-variable substitution, lifting, and free-variable abstraction keeps structurally equal rebuilt subterms sharing one canonical expression pointer (including across binder depths and between shifted and unchanged bound variables), preventing subsequent `Association`-memoized walks such as `occursQ` in `Checking/InductiveTypes.wl` from falling back to exponential structural `SameQ` on multi-billion-tree-node shared-DAG constructors.
- **Large reflective proofs and deep telescopes in the compiled kernel.** The compiled kernel now computes natural-number literals up to 1,024 limbs of 30 bits (30,720 bits, up from 64 limbs / 1,920 bits), scales its walk memo table with the input size (up to `2^24`, with prime-mixed hashing and leaf fast-paths so deep bound-variable sharing never clusters into probe overflow), batches consecutive `lambda`, dependent-function and `let` telescopes in a single instantiation/abstraction pass, compacts transient reduction scratch inside long `whnf` and lazy-delta loops, rolls back dead scratch nodes and local-context entries at completed zero-root type-checking and definitional-equality boundaries (gated on 75% arena fill while preserving live `whnf`, `core` and `infer` cache entries for surviving scratch nodes across epochs), resets accumulated scratch between declarations at 65,536 nodes or 4,096 free variables, and retries capacity overflows in `2x` steps with a compact initial local-context table.

### Documentation

- **The Riemann Hypothesis in TypeTheory**, a tutorial from the RH session: it downloads `rh-statements.tte` (737 MB, the statements of the 1,484,705 constants of Levent Alpöge's claimed Lean proof, checked in TypeTheory's kernel), opens it lazily with `Import[file, "TTE"]` in a fraction of a second, reads the statement of `riemannHypothesis` and of Mathlib's `RiemannHypothesis` from the blocks that hold them, and proves a theorem on top of the archive, reading only the statements its proof needs. In 0.65.0 it opens `rh-statements-481509d2.tte` (693,856,374 bytes), every constant checked again under the new kernel before the statements were written, says why the archive's summary counts no theorem (each of the 1,246,092 theorems was checked with its proof, then saved without it, as an axiom of its statement), proves `RiemannHypothesis` from the archive's lemma `rhOfAll` in the kernel, and tells how the archive was made with LeanLink and the compiled kernel.
- **The site on PacletPage 0.3.101.** The site requires PacletPage 0.3.101, which lists Format pages such as ref/format/TTE, keys its page cache alike from any directory, and gives each page install code that installs the latest TypeTheory instead of naming a version, so a page stays the same from one release to the next and a release uploads only the pages that changed; the A-Z index of the symbols on the right is off until a reader turns it on with its button. Each release also publishes its archive at a URL that names the paclet, `https://www.wolframcloud.com/obj/wolframinstitute/Paclets/WolframInstitute__TypeTheory-<version>.paclet`, and the latest at `.../Paclets/WolframInstitute__TypeTheory.paclet`, which the pages' install code uses. From 0.65.0 the site is built with exactly the PacletPage `pacletpage.wl` names, 0.3.104, which also publishes the SHA-256 of each archive beside it in `Paclets/` (`<archive>.sha256`), so an install that pins an archive can verify it.

## 2026-W47 (November 16 to 22)

Versions 0.50.0 to 0.60.0.

### Added

- **The signature of an environment, for checking a large development in shards.** `Information[environment,
  "Signature"]` gives an environment's rules, its natural numbers and each record's structural hash, a theorem read as an
  axiom of its statement. A development too large to check at once is
  checked as its signature, its theorems as axioms, and its proofs in ordinary environments cut from it in its order, a
  batch's theorems proved in each; where a shard's signature agrees with the development's, name by name and in order,
  each proof that checks in it proves the development's statement from what comes before it (docs/notes/ShardedChecking.md).
- **Vectors in typed code.** `TypeTheoryEnvironment["Machine"]` has the packed arrays of rank 1 of the compiler's typed
  entries, `"PackedArray"[A, 1]`: the lists whose length a machine integer holds, of `"Integer64"`, and of `"Real64"`
  in `TypeTheoryEnvironment["MachineReals"]`. `TypeTheoryFormalize` reads `Length`, `Part`, `Take`, `Total` and
  `ConstantArray` of them as typed code computes them, with its leaves (`"PartRange"`, `"Range"`,
  `"IntegerOverflow"`), and `a[[i]] = v` as the local set to the array with the part set, so a loop carries the array
  in its state. A function of a vector takes its types with it, `TypeTheoryFormalize[Typed[f, {types} -> result],
  "Machine"]`, as FunctionCompile takes them; `Typed[f, type]` is the option `"Type"` for every meaning. The library
  (Library/MachineArrays.wl) proves that a part set keeps the length, that Take gives the length asked for, and that
  neither leaves for want of memory, which the model leaves out; the tests prove that a sum over the parts by a While
  is the array's Total for all fuel above its length, and the exact sum where no partial sum leaves, and that a loop
  setting parts gives the squares of 1 to n. The machine library also has the order, the sum and the product of
  natural numbers that proofs about loops rewrite with (`"integerLessEqualQOfNatural"`, `"machinePlusOfNatural"`,
  `"machineTimesOfNatural"`).
- **Matrices in the machine library.** `"PackedArray"[A, 2]` is the matrices typed code makes inside a function, a
  structure that keeps its columns as typed code's own matrix does: `m["columns"]`, `m["rows"]`, and the proof that
  every row is as long as the columns and that the columns, the rows and their product are below 2^63. Typed code's
  operations are there with their leaves: `"matrixOfPartition"` (`Partition`, `"Range"` for a count below 1),
  `"matrixLength"`, `"matrixRow"` and `"matrixPart"` (`"PartRange"`). So are `"matrixDimensions"`,
  `"matrixTranspose"` and `"matrixVectorProduct"`, which typed code does not have, as the mathematics its loops are
  stated against. The library proves that Transpose twice is the identity on every matrix, with no axiom, that the
  dimensions of a transpose are the pair swapped, that Partition by a machine count of 1 or more is the matrix of its
  rows, and that a row or an element leaves by a part that is not there alone. A rank above 2 is the lists of the rank
  below, and `TypeTheoryFormalize` refuses it by name. With KernelCompiler 0.1.8, `TypeTheoryFormalize` reads
  typed code's matrices: `Partition` of a vector, `Length` of a matrix and `Part` at one and two levels, as the
  library's operations with their leaves. The tests prove that a matrix-vector product by two loops computes
  `"matrixVectorProduct"` where nothing leaves; the library has the machine's dot product and the rows' dot products
  that such a proof rests on.
- **A real to an integer power in typed code.** `TypeTheoryFormalize` reads `x^n` of a machine real and an integer, a
  constant or a machine integer, as `"real64IntegerPower"` of `TypeTheoryEnvironment["MachineReals"]`: the products
  Wolfram 15 rounds one by one, in the order of the exponent's bits from the top (a bit at a time below 8, two at a
  time from 8 with the base, its square or its cube, and a last bit alone), and 1 / x^-n for a negative n, as the
  WolframKernel project's typed code and evaluator now compute it. It leaves with `"Range"` from 2^31 and `"Domain"`
  for 0^0 first, then on the final value only: `"NotFinite"` for an infinity and `"Underflow"` below 2^-1022, so
  10.^-400 leaves as an underflow, the reciprocal of a power past the largest real. From 2^25 typed code calls the C
  library's pow, a fifth axiom of the reals, `"real64LibraryPower"`, about whose values nothing is assumed.

- **The tactic `"Intuitionistic"`.** It proves a statement of intuitionistic propositional logic from the hypotheses
  that are propositions, by a search in a sequent calculus without contraction, which always ends; the proof uses the
  hypotheses and the prelude's rules of the connectives alone, so its axiom closure is empty, and a statement that needs
  the excluded middle is refused with `"NotIntuitionistic"`. `Automatic` tries it before `"Classical"`, so it proves the
  combinator S with no axiom, where the truth table rested on the excluded middle. It takes up what PureMath's
  FindTypeInhabitant did, which left with its type theory layer (0.55.0).
- **The Wolfram Language names of the operations on packed arrays.** In `TypeTheoryEnvironment["Machine"]`, `Length`
  chooses among the lists', the associations', the vectors' and the matrices' by the type, and `Partition`, `Take`,
  `Total`, `ConstantArray`, `Dimensions` and `Transpose` are the machine library's operations, so a theorem reads
  `Transpose[Transpose[m]] == m`; elsewhere the names mean what they meant (0.55.0).

- **Packed arrays of every rank.** An array of rank 3 or more in the machine library is rectangular, a `"Tensor"`: the
  matrix of its first two levels over the levels below, of one shape, `"Nested"[A, inner]`, and all its elements below
  2^63; it was a list of arrays of the rank below, of any shapes. `Dimensions` takes every rank,
  `PackedArray[A, n] -> {ℕ}`, and `Transpose` every rank of 2 or more, swapping the first two levels as the Wolfram
  Language does; for every rank, `Length[Dimensions[a]] == n`, `Transpose[Transpose[a]] == a`, and the dimensions of a
  transpose are the first two swapped, with no axiom. Typed code still has ranks 1 and 2; the path to higher ranks, by
  views of the compiler's flat buffer, is in docs/notes/MachineArraysOfEveryRank.md (0.56.0).

- **The universality of Wolfram's (2,3) Turing machine.** `TypeTheoryEnvironment["Wolfram23"]` formalizes Alex Smith's
  proof that Wolfram's 2-state, 3-color Turing machine is universal, end-to-end across all seven rungs of his chain of
  emulations (design in docs/notes/Wolfram23Universality.md, tutorial in Tutorials/Wolfram23Universality.md, 1,089
  constants, zero axioms):
  - step systems, forward simulations, their lifting to any number of steps, and their composition;
  - rung 6: Smith's lookahead Systems 0 to 3 on one zipper tape, System 0 being Wolfram's machine, with the relabelings
    between them. The standard machine, whose tape grows by blanks, follows System 3 (`wolfram23Simulates3`), every
    table case computed by the kernel;
  - rung 2: cyclic tag systems that carry their appendants rotated in the configuration, and Cook's encoding of a
    2-tag system's symbols as one-hot blocks. Where every production keeps its symbols below k, the cyclic tag system
    follows the tag system, k + k steps for each step (`cookSimulation`);
  - rung 1, after Cocke and Minsky: a 2-tag system follows any binary Turing machine (`minskySimulation`). One step of
    the machine is three rounds of the tag system for a move to the right and five for a move to the left
    (`minskyStep`). A round reads every other symbol, and over a word of odd length its last symbol takes the first
    symbol appended as its partner (0.58.0).
  - rungs 1 and 2 joined: the symbols become numbers below 84 S + 1 for a machine of S states, decoded by a division
    that computes, and Cook's cyclic tag system follows every binary Turing machine whose states stay below S
    (`machineToCyclicTag`) (0.58.0).
  - rung 3 (`Library/Wolfram23System5.wl`): Smith's System 5 on strictly increasing bags and rule queues of positive
    natural numbers with structural `xorMerge` follows any fueled cyclic tag system (`system5Simulation`), together with
    the encoder (`ctsToSystem5`), bag decoder (`decodeBag`, `representsDecode`), budget-zero termination
    (`representsRulesEmpty`, `representsBagNonEmpty`, `representsTerminal`), and the per-step element bound
    (`bound5Step`), all with empty axiom closure.
  - rung 4 (`Library/Wolfram23System4.wl`): Smith's System 4 as a zipper (`System4Configuration`, `system4Step`) follows
    any fueled System 5 configuration (`system4Simulation`), together with the encoder (`system5ToSystem4`),
    well-formedness (`system5ToSystem4WellFormed`), odd-parity-guarded decoder (`decodeS4`, `repS4DecodeBand`,
    `repS4TurnStep`), and budgeted exit in state C (`repS4Exit`, `repS4Terminal`), all with empty axiom closure.
  - rung 5 (`Library/Wolfram23System3.wl`): Smith's System 3 emulates fueled System 4 via width-2^w Rule-60 parity
    blocks (`stepRIteratePow2` Frobenius identity, `parAtRowBits` orthogonality, `system3Simulation`, and the rung 5+6
    composition `system0SimulatesSystem4`), together with the initial encoder (`encSet`, `initAC`, `rep3Init`), exit
    lemmas (`rep3Exit`, `phiExit`, `phi2StateNotC`, `wolfram23ExitStep`), and the Wolfram (2,3) tape decoder
    (`decodeBlocks`, `decodeW23`, `rep3Decode`), all with empty axiom closure.
  - rung 7 (`Library/Wolfram23Universality.wl`): schedule lifting (`forwardSimulationSchedule`), tape confinement for
    the standard (2,3) machine (`turingMachineConfinement`), Smith's finite-form Conjecture 0 (`conjecture0Finite`), the
    computable binary-machine decoder stack (`undbl`, `decodeOneHot`, `decodeTagWord`, `parseWord`, `natToBits`,
    `trimTrailingFalse`, `canon`, `decodeCTS`, `decodeTM`), and the headline universality theorem
    (`wolfram23Universal`), all with empty axiom closure.

### Changed

- **Saved environments are tied to the trust boundary alone.** The kernel hash a saved file records is of the trusted
  sources, listed once in `$trustedSources`, so a release that changes only a library, a tactic or the display keeps
  saved files readable. A file's base is compared by its declarations' content hash, and a base that changed refuses
  the file (`"SavedEnvironmentBaseChanged"`). The content hash is structural, a fingerprint of each record's terms
  whatever the table's numbering, so an environment read from a file and extended has the hash of one built from the
  same declarations, and reading a file without a check asks that its records give the hash it records.
- **`If` takes a Boolean condition.** A Boolean where a proposition is expected is the proposition that it is true, by
  the prelude's coercion `"booleanProposition"`, which `"booleanPropositionDecidable"` decides, so `If[Head[e] ===
  Integer, a, b]` is written as the Wolfram Language writes it, with the Boolean that `SameQ` or `MatchQ` gives; a
  proposition such as `n == 0` is decided as before. The prelude has 259 constants.
- **`Dimensions` of a matrix is a list.** `"matrixDimensions"[m]`, which `Dimensions[m]` names in
  `TypeTheoryEnvironment["Machine"]`, is the list `{rows, columns}` as the Wolfram Language gives it, no longer a pair,
  and the theorem of a transpose reads `Dimensions[Transpose[m]] == Reverse[Dimensions[m]]` (0.56.0).
- **`Dimensions` is a class, for every expression.** The Wolfram Language's `Dimensions` takes every expression, and
  so does the prelude's: `Dimensions` is the method of the class `"Dimensional"[T]`, typed `T -> {ℕ}` for every type
  with an instance. The prelude's instances are the expressions, the lists of values that have dimensions, the
  associations, and the natural numbers, strings and Booleans, which have none; the machine library's packed arrays
  are one more instance, giving the shape as before, and their theorems are unchanged. On an expression it computes
  as the Wolfram Language does: a level counts while every subexpression at it has the head of the whole and the
  same length, so `f[g[1, 2], g[3, 4]]` has `{2}` and the ragged `{{1, 2}, {3}}` has `{2}`. The suite compares it with
  the Wolfram Language's own `Dimensions` on ragged lists, mixed heads, empty levels and nesting. The prelude has
  275 constants (0.57.0).

- **A term in place of a tactic.** In a list of tactics, an element that names no tactic is a term that proves the goal,
  as `"Exact"` takes it: `{"Introduce"[n, m], "additionCommutativity"[n, m]}`, a hypothesis `h`, or `h[x]`. A constant
  named as a tactic is written in `"Exact"`. A name that is neither a tactic, nor a constant, nor a hypothesis is still
  an unknown tactic, so a misspelled tactic is not read as a term (0.58.0).

### Fixed

- **Compiled kernel capacity retries and DAG-memoized declaration checks.** `compiledCheckWith` (`CompiledKernel.wl`)
  now re-packs `Settings` via `` Developer`ToPackedArray `` after `ReplacePart` on an `eCapacity` retry so
  `programInputQ` accepts the retried input instead of falling back to the symbolic kernel. Definition-height
  constant collection (`coreRecordOf`, `definitionHeight` in `Declarations.wl`), universe-parameter checking
  (`checkUniverseParameters` in `Environment.wl`), and inductive occurrence checks (`occursQ`, `eliminateNested` in
  `InductiveTypes.wl`) now walk shared-DAG core terms iteratively on a cons-list stack with per-call memoization
  instead of expanding them into trees with `Cases` or `FreeQ`, `looseBoundVariablesQ` in `InductiveTypes.wl` now
  checks every parameter in a nested inductive's parameter list (`"NestedParameters"`), and `largeEliminationQ`
  reuses `fastPropositionTypeQ` (`TypeChecking.wl`) to avoid calling symbolic `sortLevel` on `Prop`-headed fields.
- **The type of an overloaded name on its own.** `TypeTheoryType[Length]` failed with an unsolved implicit argument,
  in the prelude too, since `Length` is overloaded for associations, and so did `TypeTheoryType[Dimensions]` in the
  machine environment; a name on its own has the type of its first meaning, the one elaboration takes where nothing
  decides (0.56.0).
- **Failure messages are plain text.** A failure's `"Message"` carried Wolfram's linear syntax for boxes,
  `\!\(\*TagBox[...]\)`, for each parameter, with the environments' session handles inside, wherever the string was read:
  a log, a test, an agent. The message template now inserts each parameter as the text of its boxes, so a type
  mismatch reads `equalityReflexivity[4] has type 4 ⩵ 4, ...`, the same with a front end or without, and
  `"MessageParameters"` stays the terms it was.
- **Arithmetic on stuck terms with large literals decided without unfolding them.** Definitional equality reached the
  recursion limit, where it should decide, on products of terms that do not reduce by literals of a thousand or more:
  `x K` against `y K` and against `x (K + 1)`, which differ, and `Length[m] K + 0` against `Length[m] K`, which are equal.
  Two rules of the kernel, reviewed before they were built (docs/notes/KernelLiterals.md, (3)): a term whose weak head
  normal form is neutral, as `Length[m]`, is read as no literal at once; and products and powers of neutral terms by
  positive literals are equal exactly where the literals and the factors are, by the equations each registration
  checks. Each such comparison at 2^63 is decided in under 0.02 s; forged equations of such products are refused as
  type mismatches.
- **"LinearArithmetic" with a large literal among its hypotheses.** The tactic took the first multipliers that Wolfram's
  FindInstance found, which with a bound such as 2^63 were near three times the bound. Its certificate then held the
  product of such a multiplier with each atom, and where an atom does not reduce, as the length of a list, the kernel
  unfolds that product one unit at a time and gave up, `Failure["RecursionLimit", ...]`. It takes the smallest
  multipliers now, which Minimize finds (FindInstance where Minimize gives none in time), over the natural numbers and
  over the rationals: a bound then needs none, and the certificate is a third the size.
- A term read back from a core term a second time keeps the types its display shows on mouseover. The records of
  terms read back hold the most recent 1,024, and one read back again kept its old place among them, so it could go
  with the older half moments later and its display elaborated it again (since 0.47.0).

- **Text for a terminal.** Failure messages and the text of a term wrote ℕ, 𝔹, `==` and a few other symbols as
  characters of Unicode's private use area, which only a front end draws: a terminal showed `k ∶ ,`. They are written in
  Unicode and ASCII now, and notebooks are unchanged (0.58.0).
- **A match on a proof of a conjunction that a theorem gives.** Both kernels left a recursor stuck on a proof of a
  proposition such as `P && Q` that was no constructor, since a theorem is never unfolded, so the decoder of Mathlib's
  `Rat.instEncodable` did not compute and the replay refused it. Where a proposition is a structure whose recursor
  eliminates into every universe, every field is a proof, and the proof equals its constructor applied to its
  projections by proof irrelevance: the recursor now reduces on those projections. A proposition with data, as
  `Exists`, and an indexed recursive family, as `Acc`, are left alone (0.58.0).
- **Display read-back keeps implicit arguments elaboration cannot recover.** Reading a declaration or term back for
  display dropped every implicit and instance-implicit argument, so `env[name]["Term"]` and `TypeTheoryProofTree` failed
  to re-elaborate proofs using `"equalitySubstitution"`'s predicate, a non-canonical `Decide` instance, or
  result-determined implicits (`{}`, `"none"`, `"existsIntroduction"`) where no expected type reached the call (such as
  `Length[{}]`, `ChosenWitness[...]`, or tactic beta-redexes). Display read-back now keeps unrecoverable implicit and
  non-canonical instance arguments by name (falling back to `Construct` where named arguments do not apply) and ascribes
  result-determined applications with `Typed` when no expected type reaches them, so every definition and theorem of the
  prelude and `minskySimulation` round-trip cleanly.
- **Deep terms and deep dependency chains in saving, signatures, and axiom closures.** Term interning (`nodeRow` in
  `Checking/SavedEnvironments.wl`) and dependency traversal (`collectConstants` and `visitConstants` in
  `Checking/Queries.wl`) now walk iteratively on explicit cons-list stacks instead of the Wolfram Language recursion
  stack, so saving, fingerprinting, and `TypeTheoryAxiomClosure` handle terms deeper than `$RecursionLimit` (1,024) and
  long constant chains without overflow while preserving DAG sharing. `Information[env, "Signature"]` also hashes
  theorem statements directly when hashes are not yet cached, avoiding walking theorem proof values and keeping cubical
  shards consistent with their axiomatized whole. `TypeTheoryAxiomClosure` now classifies axioms with an iterative
  syntactic sort check (`fastPropositionTypeQ`) that peels binders and inspects the head constant's declared return
  sort without calling `inferType`, falling back to `propositionQ` inside `withCheckedTerms` only on type aliases,
  redexes, or cubical environments.

### Performance

- **Saving and reading large environments.** An environment read from a file keeps the file's table, and saving it
  again writes that table and makes rows only of the records added, after checking that the records read are the very
  ones read and that the table still gives their hashes. The table is hashed and its depths found as packed arrays, and
  reading picks the parts of rows from them. On a chain of seven batches of Mathlib, growing to 53,712 constants, a
  save takes 26 to 42 s instead of 60 to 275 s, the largest memory is 2.15 GiB instead of 5.14 GiB, and the whole chain
  takes 15 minutes instead of about 70.
- **The compiled kernel gives up what its checks make.** The nodes, levels and free variables made while checking are
  a scratch region, given up once they fill half its room; every cell that names one carries the epoch that wrote it,
  so nothing given up is read again. The room is twice the input instead of 16 times. On the 36-module cone of 11,899
  constants the memory is 0.372 GiB instead of 2.424 GiB (35.6 cells per input node instead of 294, and 85 MB fixed)
  and the check is 7.6% faster (6.58 s against 7.12 s), the smaller memory keeping its tables nearer the processor.

### Documentation

- **The tutorial Wolfram Language Theorems.** Statements about every value of Wolfram Language code, proved and
  checked: what computation decides with unknowns in it, the order of rules by a split on the Boolean of a pattern's
  test, the Booleans and `If` by cases, `Enclose[Confirm[x]]` for every value that may fail, the converse of
  `"decideSoundness"` and with it `SameQ` of natural numbers and `Lookup` of a key that is a variable, the rules of a
  function for every call of a shape, vectors and matrices of typed code (Partition by a count below 1 leaves with
  "Range" for every input, Take gives the length asked for, an entry of a matrix leaves by a part that is not there
  alone, Transpose twice is the identity, a transpose swaps the dimensions), and where the tactics stop (0.54.1).

## 2026-W46 (November 9 to 15)

Versions 0.35.0 to 0.49.0.

### Added

- **The parts of a declaration.** A `TypeTheoryDefinition`, `TypeTheoryTheorem` or `TypeTheoryAxiom` gives `"Name"`,
  and `"Type"` and `"Term"` as `TypeTheoryTerm` objects of the environment it was read from, `environment[name]`, or of
  the default environment; `"Properties"` lists them, and an axiom has no `"Term"`.
- **The certificate of the rounding and the standard model of the machine reals.** In
  `TypeTheoryEnvironment["MachineReals"]`, `"real64ResultOfNearestQ"`: where the Boolean `"real64NearestQ"[q, m, a, b]`
  computes to `"true"`, `"real64Result"[q]` is the machine real m 2^a / 2^b, so a rounding that the Wolfram Language
  computed enters a proof once the kernel has computed its check. `"real64StandardModel"`: for |q| below the bound the
  result r of q is q (1 + d) with |d| <= 2^-53 in the normal range and within 2^-1075 of q in the subnormal range,
  with `"real64PlusStandardModel"` and `"real64TimesStandardModel"` for sums and products. Their closure is the
  soundness of quotients, the rounding as a signature and its specification `"real64ResultNearest"`, nothing new. The
  proofs work in the scale 2^1074, by the spacing of the machine reals around a significand in [2^52, 2^53).
- `"LinearArithmetic"` over the rationals, strict inequalities too, by multipliers that Wolfram finds and a certificate
  the rationals' `"Ring"` checks.

- **Proofs found by a portfolio of tactics.** `TypeTheoryProof[statement, Automatic]`, and the tactic `Automatic` on
  the first goal, try `"Assumption"`, `"Decide"`, `"Counterexample"` and `"Classical"` on the goal as stated, then
  introduce its variables and hypotheses and try `"Reflexivity"`, `"Assumption"`, `"Decide"`, `"Ring"`,
  `"LinearArithmetic"`, `"NonlinearArithmetic"`, `"PolynomialReduce"`, `"SumOfSquares"`, `"FindEquationalProof"`,
  `"Witness"` and `"Classical"`, until one closes it; a statement none proves gives `Failure["NoProofFound", ...]`,
  whose `"Tried"` says what each tactic gave. The tactic `"Witness"` proves an existential statement over the natural
  numbers or the integers with values that Wolfram finds, by `FindInstance` or smallest first, or with values given,
  and `"Counterexample"` proves the negation of a universal statement from values at which it fails, the premises
  of the statement made true; the kernel decides the instance at the values.
- **Compiled code as mathematics.** `TypeTheoryFormalize[f, "Machine"]` reads more of what the compiler
  produces: a recursion, which is proved to compute the mathematical recursion; `While` loops, each a
  constant by recursion on fuel; an `If` whose branch sets a local; a `Do` with an iterator; a loop that
  calls its function; functions that call each other. A compiled loop is proved to compute the triangular
  number.
- A machine result computes its integer first, so a stored value is a literal and stays small.
- The tactic `"RewriteRepeated"`, which replaces `"Simplify"`, and a proof tree for every proof, not only
  those of propositional logic.
- The holes of a proof's term are numbered as its goals and show their goal on mouseover.
- The parts of a structure by name, `s["element"]`, shown `s〚element〛`.
- Arguments by name, `f[x, n -> 2]`, after the positional ones; implicit arguments by plain application.
- A recursion unfolds at `k + 1` and where it gives a function.
- `TraditionalForm` of a term shows it for reading: `f(x)`, `=`, and a recursor as a table of its cases. A
  constant shows by the notation `TraditionalForm` has for it, the Wolfram Language's own for one of its
  symbols, `r_d(n)` for `SquaresR[d, n]` and `a mod b` for `Mod[a, b]`, or a rule of `MakeBoxes` given for
  `TraditionalForm`; its arguments keep the order they are written in.
- **The machine reals.** `TypeTheoryEnvironment["MachineReals"]`, the 64-bit reals as rationals with a
  witness the kernel checks, with typed code on machine reals read from compiled code, which
  `TypeTheoryFormalize[f, "Machine"]` reads there by itself; `NormalForm[term, "Implementations" -> True]`
  computes implemented axioms. The edges of real arithmetic were run against compiled code on arm64 and
  x86-64.
- The rounding of the machine reals has its specification, the axiom `"real64ResultNearest"`: the nearest machine
  real, the even one of two as near, and the leave from 2^1024 - 2^970 on. Sums and products of machine reals are
  proved commutative. `"real64NearestQ"` is the Boolean the kernel computes for a rational and a machine real,
  whether the real is the rounding of the rational; `scripts/real64_nearest_grid.wl` holds it to the machine. The
  implementation of the rounding computes by integers.
- **The order of the rationals.** It is total, transitive and antisymmetric, sums keep it and so do products by a
  nonnegative rational, and its Booleans decide it, so `"Decide"` proves an inequality of numbers. From it, three
  properties of the rounding of the machine reals are theorems: a machine real is its own rounding, the rounding is
  monotone, and a result is within half the distance of any two machine reals around the rational.
- `"Ring"` proves an equation of rationals from the rationals' own laws, as it does for integers: a term that is no
  sum or product is an atom, and an identity in four variables, which through the classes of pairs took gigabytes,
  takes hundredths of a second, and one that does not hold is refused at once. An equation that holds by the
  arithmetic of fractions is still left to the classes. The rationals' library has the twelve laws it lacked.
- The tactic `"Have"` states a step on the way: `"Have"[e, statement]` makes the statement a goal to prove first, and
  the goal goes on with it as the hypothesis `e`. `"Cases"` splits a proof though the goal has no copy of it, so a
  fact is used for its cases, `"Cases"["lessEqualTotality"[m, n]]`.
- `"Cases"` and `"Induction"` split on a term that is no hypothesis, `"Cases"[Decide[n <= m]]`: every copy
  of the term in the goal becomes a variable, and each case is stated with its recursors computed.
- The proof tree of an unfinished proof: the term built so far, each open goal a leaf named by its hole.
- `Information[env, "Holes"]`, every open theorem of an environment with its holes, and
  `Information[env, "Annotations"]`, the annotation of each constant whose declaration gives one.
- A rule of `MakeBoxes` for a constant applied to a function, as a library's notation for an existential
  quantifier, receives the function as `Function[{Typed[x, type]}, body]`, its body and type drawn as the term
  draws them, so the rule draws the binder itself, where it was given the function already laid out as x ↦ body.
- The release carries the compiled kernel's library for Linux too, built for Wolfram 15.0.1 on x86-64, beside the
  macOS libraries for 15.0 and 15.1; a kernel that finds none for its version checks with the kernel written in
  Wolfram Language, as before.

### Changed

- A declaration displays as lines that break where the window ends, so a long definition wraps; a grid kept it on one
  line. A proof's display holds the proof itself rather than a symbol of the session whose value it is: the cell turned
  to InputForm, or copied into another session, is `TypeTheoryProof[...]`.
- Displays agree with each other: a coercion declared with `"Coercion" -> True` shows as ↑x, as the library's
  do; an integer computed shows as the number, where it showed as the class of a pair; a constant declared with
  `"Overloads"` shows as its operation in `env[name]` too; and an object whose rule of `MakeBoxes` makes a summary box
  shows as the constant applied inside a term, where the box hid the term's parts.
- `NormalForm` gives a natural number over a part that does not compute as that part and a number, one form however
  it is written: `(k + 1) + 1` and the successor of the successor of `k` normalize to `k + 2`, where they gave two
  successors. `k + 1000000` is its own normal form, where it was a failure of the recursion limit, as was the normal
  form of a machine operation on an integer that does not compute.
- A sum in a sum shows its parentheses: `(k + 1) + 1` and `k + (1 + 1)` are different terms.
- Pages, usage messages and comments describe each feature on its own terms; comparisons with Lean remain
  only where Lean is the subject.

### Fixed

- `"LinearArithmetic"` decides inequalities of numbers alone, over the natural numbers and the rationals: with no atom
  in the hypotheses, the search for multipliers took the multipliers for variables and found none, so `0 <= 971` had
  no proof and `2 <= 1` refuted nothing.
- The paclet archive carries the machine reals' saved environment, as it does the other libraries'.

- **`TypeTheoryCheck` accepted a record without its value (0.16.0 to 0.42.1).** Where the compiled kernel has its
  library, the check of an environment passed a record of a theorem, an opaque constant or a definition that had no
  value: a theorem of any statement, with no proof, was reported as checked. Measured on 0.42.1; the code that makes
  it is in every release from 0.16.0. It takes a store or a saved file changed by hand; no declaration, import or
  saved environment of TypeTheory writes such a record, so an environment built from declarations was not affected.
  The compiled program is now run only on an input in which every reference is one and every constant it checks has
  what it checks; otherwise the other kernel, which always refused such a record, answers.
  `TypeTheoryCheck[environment, Method -> "Symbolic"]` was never affected. From 0.43.0 the compiled program refuses
  such an input itself as well: it reads every row as that check does, a field that a row's kind does not use is 0,
  the order names every constant once, and a constant is declared only on a success that its check returns.
- **A seed the batch path did not check (0.17.0 to 0.43.0).** `TypeTheoryEnvironment[environment, declarations,
  Method -> "Compiled"]` checked the rows of the seed an import gives in place of the terms the records hold, so a seed
  whose term described another could make a theorem with a wrong proof accepted. It takes a seed bound by hand or a
  faulty table; LeanLink's imports, whose seeds are Lean's own terms, are not affected. A seed is now used only where
  its terms are those its rows describe; otherwise a message names its first position that does not match, and the
  records' terms are read instead.
- **A forged rewrite-rule index (0.6.0 to 0.42.2).** Under rules with rewrite rules, a store changed by hand, and from
  0.16.0 a saved file read with `"Check" -> True`, could file a rewrite rule under another axiom: `TypeTheoryCheck`
  reported it checked, and that axiom then computed by the rule. A rule is now taken only for the constant its left
  side names, a store makes its indexes from its records and takes none from a file, and `TypeTheoryCheck` compares
  every key a store makes from its records with the one its replay makes. Environments built by declarations were not
  affected; of the libraries, only HomotopyTypeTheory has rewrite rules.
- **`TypeTheoryCheck` compares every record whole.** After the compiled kernel every record is declared again and
  compared with the environment's, as `Method -> "Symbolic"` does: on 0.42.2 a definition whose `"Instance"` or
  `"Coercion"` was turned by hand passed, since only inductive types and quotients were declared again.
  `scripts/kernel_agreement_fuzz.wls` runs the two methods on records changed one at a time.
- The term of an unfinished proof is open: `TypeTheoryCheck`, `TypeTheoryAxiomClosure` and `Information` of it give a
  `Failure` tagged `"OpenTerm"` that names its holes, where they said that its hole `?1` is no term.
- The term of a proof by `"LinearArithmetic"` or `"NonlinearArithmetic"` checks against its statement, as the term of
  any finished proof does, and its axiom closure computes: the certificate left out a predicate that no elaboration
  finds again.
- `Normal` writes the fields of a constructor with their names, `Typed["fst", "α"]`, where it wrote an arrow and the
  name was lost: an environment rebuilt from `Normal` read a projection by its index and showed it so, or showed
  the name of an arrow's own binder, a blank. The binder of an arrow names no field now.
- A rule is data before it names an argument; arguments by name come last.
- A bound variable that another symbol shadows shows by its name.
- `TraditionalForm` writes `=` also where a notebook writes the equation's sign as one character.
- A term shows the names that are strings without quotes in an input cell too, where a document typesets
  a term as written.
- A notation that gives an `InterpretationBox` or a `TemplateBox` shows inside a term: the display's rewrites of
  boxes stayed unevaluated in boxes that hold their parts, a red box in a notebook.
- A saved environment reads under another engine of the Wolfram Language than the one that saved it: the hash that
  names the kernel's sources is of bytes, where it was of an expression, which each engine hashes its own way, and
  the file was checked again in full.
- A tactic that compares two terms answers in time: `"Reflexivity"` on
  `Quotient[k + 12, 12] == Quotient[k, 12] + 1` took half an hour to say no, and takes 23 ms.
- A proof written as `TypeTheoryProof[...]` in a list of declarations runs in the environment the list has
  built so far, where it ran in the default environment: a tactic proof about a definition declared before it in
  the same list failed to elaborate.
- `Information[env, property]` of a property an environment does not have gives a `Failure`, where it gave
  the property's private function unevaluated.
- Definitional equality of t k + 0 and t k, for a literal k, is decided at once, where it unfolded the product a unit
  of k at a time and ran out of recursion from k = 2082; so is t k + (0 + 0 32), as a closed term of registered
  operations on literals reads as the literal it computes. Proofs by "NonlinearArithmetic" with large literals
  check again when their terms are read back.
- The term of a proof by `"LinearArithmetic"` or `"NonlinearArithmetic"` names its binders plainly, where it named them
  by symbols of a private context of TypeTheory; a name a variable in scope already shows is numbered.
- A derivation of `TypeTheoryProofTree` wider than its line showed on a page with a narrow line, as the reference pages
  have, as 1 over its claim followed by its premises: the front end broke the inference's bar as a fraction. The bar is
  never broken over lines now.
- Each declaration of an inductive type, and each `TypeTheoryCheck` of an environment with one, kept the local
  functions of nested elimination and the auxiliary types they hold: about 80 symbols and 0.23 MB a check of the
  integers on Wolfram 15. They are freed when the declaration is done, refused or not.

### Performance

- A term the engine gives back, as a type, a normal form or a statement, shows the types of its parts on mouseover
  from the core term it was read from, where the display elaborated the term again: the 356 types of the integers
  read back and draw with their types in 1.60 s where they took 2.37 s, and the operators elaboration left without a
  type show theirs, 1,002 more tooltips.
- The compiled kernel computes with natural number literals of up to 1,920 bits, exactly, where a literal of 2^62 or
  more was a constant to it: a record that needs such a literal's value is the compiled kernel's, and is not checked
  again by the kernel written in Wolfram Language.
- `TypeTheoryCheck` of an environment with a natural number literal of 2^62 or more rechecks only the records the
  compiled kernel leaves undecided, as a batch of declarations does, where it checked the whole environment with the
  kernel written in Wolfram Language.
- A beta reduction computes the operations on literals that it builds.
- The compiled kernel takes an environment with a natural number literal of 2^62 or more, which it declined whole: the
  literal is an opaque constant there, and the few records that need its value are checked by the other kernel. A
  batch of 11,899 constants of Mathlib's lowest modules, six of them with such a literal (`UInt64.size` among them),
  imports in 10 s where it took 569 s.
- The compiled kernel checks the defining equations of the registered operations of the natural numbers, as theorems
  in its one pass, and a check does not compare them a second time: 80 ms less in every check of a cone of Mathlib on
  Wolfram 15. The compiled program is unchanged.
- A registration's defining equations are compared with the kernel's caches: 160 ms less in every check of
  an environment that registers the natural numbers' operations, as a cone of Mathlib does.
- The compiled kernel's input leaves out the proofs of the theorems and the values of the opaque constants that a
  check takes as given, which the program never reads. A batch of 1,190 constants on 10,709 of a Mathlib cone has an
  input of 319,600 nodes, where it had 1,105,505, built in 5.9 s instead of 21.1 s, in an arena of 0.66 GB instead of
  2.35 GB, and checked in half the time.

### Documentation

- Programs and Proofs: the recursion on the machine, Gauss's formula by tactics with the term at each
  step and by hand one rewrite at a time, and a recursion whose result's type depends on the number.

## 2026-W45 (November 2 to 8)

Versions 0.18.0 to 0.34.0. Version 0.17.1 was not published.

### Added

- **Display.** Constants named by symbols show in bold; bound variables, universe levels and unsolved
  metavariables in colors; every part of a term shows its type on mouseover. Function types read back as
  bare arrows, and a level that nothing decides is `Prop`, a universe parameter or `Type`.
- **Wolfram Language functions as constants.** An axiom names the function that computes it
  (`"Implementation"`). `TypeTheoryFormalize` makes a function's definitions a constant: structural
  recursion on lists and on natural numbers, also with other arguments, and conditions and `If` by the
  decision of the condition.
- **The Wolfram Language in the prelude.** Expressions as data, with atoms and strings that `SameQ` and
  rewriting compute on in the kernel; the rules of a symbol as matches (`Match`, `MatchValue`, `MatchSum`,
  `MatchPart`), translated from every pattern; `List` and `Sequence`, each a type and its elements; lists
  built from `{}` by `Prepend`; sequences of any length, `A...`, with `Construct` and `Arguments`.
- Sums of types, `A | B`; computations that may fail, `A | Failure`, with `Enclose` and `Confirm`;
  associations, `Association[K, V]`, with `Missing`.
- `TypeTheoryType` gives the type of a term and holds its expression. Tactics are written
  `"Name"[arguments]`. Constructors, theorems and axioms are named by strings; a lone string names a
  constant, with `FromString` and `TypeHint` for the other readings. `Unevaluated` is the one head that
  quotes. Pure functions of slots, and more types that elaboration infers.
- `NormalForm` reduces a term in every part; `ExpressionEvaluate`; `TypeTheoryExpression`, the Wolfram
  Language reading of a term as it is written.
- `TypeTheoryProofTree[proof]`; the tactic `"NonlinearArithmetic"`; a rejected proof says why.
- A library environment is given by its name wherever an environment is.
- **Kernel.** The offset rule compares `x + k` with `y + k'` without counting; addition reduces by its
  equations; a registered operation is checked by its equations or named in the axiom closure; the order
  of the integers is decided.
- `Quotient` and `Mod` of natural numbers and of integers, rounded as the Wolfram Language rounds them.
- **The machine.** `TypeTheoryEnvironment["Machine"]`, the 64-bit integers of the compiler's typed code,
  and `TypeTheoryFormalize[f, "Machine"]`, a function as its compiled code computes it, with `Quotient`,
  `Mod` and recursion.

### Fixed

- With no front end a term's boxes are those a terminal prints as text, and a failure's message prints
  as text.
- A normal form holds no beta-redex and elaborates again to its type.
- Definitional equality never walks a literal, and running out of recursion is no answer.
- Checks and definitions coerce their values; an ascription has the type it is given; unknown methods and
  rules fail.
- A term read in another environment keeps the meaning of its constants.
- A proof's display holds a handle to the proof, not its term.

### Documentation

- New tutorials: Elaboration, The Wolfram Language, Patterns and Rewriting, Programs and Proofs, and
  Paradoxes, from unsound environments.
- Every symbol page expanded to all its sections, by real uses, and reread against its outputs.

## 2026-W44 (October 26 to November 1)

Versions 0.15.0 to 0.17.0.

### Added

- Environments save to WXF files, and the libraries load from them.
- **A compiled kernel** checks environments about a hundred times faster; a list of declarations is
  checked at once with `Method -> "Compiled"`.
- `TypeTheoryAxiomClosure` gives the axioms a term rests on.
- Theorems with holes, proofs left to give, which a theorem keeps with the annotation it is declared with.
- A declaration overloads an arithmetic operation.
- `CartesianProductType` and `DisjointUnionType`; products, sums, pairs, lists, dependent sums and subtypes
  display in notation; a list written as a term is the list of its elements; a type shows in bold.
- A binder without a type takes the type its body gives it.
- A proof of propositional logic gives its natural-deduction tree, and the tactic `"Classical"` proves
  classical propositional logic.

### Fixed

- `"Rewrite"` and `"Induction"` pass the right motive universe under rules without `Prop`; `"Rewrite"`
  takes an instance equal by computation and compares candidates without unfolding a definition.
- A saved environment is checked before anything in it evaluates, and reading one runs nothing an
  annotation holds.
- A recursion too deep for the Wolfram Language's stack is a failure, not a crash.
- The axiom closure of a finished proof is of its own term.

### Performance

- Definitional equality decides in a fixed order and infers types only inside checks; an application's
  type is inferred along its spine at once; a check remembers its universe instantiations.
- The compiled kernel's input is built as packed tables, a kind of row at a time.
- The paclet loads without loading `TypeOf`'s own implementation.

### Documentation

- Design notes on definitional equality and on the costs of evaluation; more examples on 127 symbol
  pages, every output read against its hint.

## 2026-W43 (October 19 to 25)

Versions 0.8.0 to 0.14.0.

### Added

- **Tactics.** `"Rewrite"`, also in a hypothesis, `"Cases"`, `"Generalize"`, `"Change"`, `"Simplify"` and
  `"Decide"`; and tactics that ask the Wolfram Language for what the kernel then checks: `"FindInstance"`,
  `"Ring"`, `"PolynomialReduce"`, `"LinearArithmetic"`, `"FindEquationalProof"` and `"SumOfSquares"`.
- **The prelude** decides propositions (`Decidable`, `Decide`) and has pairs, sums, options and lists.
- Instances and coercions in elaboration; decisions are found as instances.
- **Quotient types** in the kernel, with induction on the classes of a quotient.
- **The integers**, a quotient of pairs of natural numbers, with their equations decided and `"Ring"` over
  them; **the rationals**, a quotient over the integers, with their inverse.
- Mutual and nested inductive types.
- Registered operations on natural numbers compute on literals with integers.
- **Quantities**: erased and affine binders, checked by the kernel.
- **Cubical type theory**: the interval, paths, transport, composition, and Glue types with univalence
  that computes.
- `TypeTheoryTranslate` moves declarations between the rules of two type theories.
- Opaque definitions; definitional heights, and lazy unfolding of definitions in the kernel.
- `SetTypeTheoryEnvironment` and `$TypeTheoryEnvironment`; a declaration takes a core term as it is.

### Changed

- The Booleans' constants are named by strings.

### Performance

- A term given in full skips elaboration; the kernel remembers what it computed in a check; substitution
  keeps the sharing of a term; an environment shares the records of the one it extends.

### Documentation

- New tutorials: Mathlib in TypeTheory, with 147 modules of Mathlib checked; Rules and Computation;
  Instances and Coercions; The Integers; The Rationals; Quantities; Cubical Type Theory. Notation for
  constants with `MakeBoxes` and `Format`.

## 2026-W42 (October 12 to 18)

Versions 0.1.0 to 0.7.0, all on October 18.

### Added

- **The engine**: a kernel for the Calculus of Inductive Constructions in pure Wolfram Language, with
  elaboration, tactics and proof states.
- Environments are explicit values built from declarations (`TypeTheoryAxiom`, `TypeTheoryDefinition`,
  `TypeTheoryTheorem`, `TypeTheoryInductiveType`), and the prelude is the environment that is not given.
- A classical prelude, and a constructive environment without it.
- The Booleans, with `True`, `And` and the other connectives overloaded by type.
- The rules of a type theory are a value every environment carries (`TypeTheoryRules`); rewrite rules;
  the homotopy type theory environment, with univalence and the circle.
- `TypedImplicit`, `Naturals`, and symbols whose value is a constant stand for it.
- A check that passes gives a `Success`, and a proof displays as itself.

### Documentation

- The README, the kernel design notes and the design document; reference pages, a guide and the first
  tutorials (an introduction, The Prelude, Homotopy Type Theory), published with PacletPage.
