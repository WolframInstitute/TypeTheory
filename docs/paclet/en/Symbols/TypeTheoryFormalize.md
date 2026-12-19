---
Template: Symbol
Name: TypeTheoryFormalize
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheoryFormalize
Keywords: [formalization, Wolfram Language definitions, DownValues, implementation, compiler, built-in signatures, rules, pattern matching, Match, recursion, axiom, Expressions, AxiomaticTheory, axiom systems, algebraic theories]
SeeAlso: [TypeTheoryDefinition, TypeTheoryAxiom, TypeTheoryEnvironment, TypeTheoryType, MatchFirst, Expressions, Strings, TypeTheoryAxiomClosure, TypeTheoryFindProof, AxiomaticTheory]
RelatedGuides: [TypeTheory]
RelatedTutorials: [Elaboration, TheWolframLanguage, PatternsAndRewriting]
---

## Usage

<code>[TypeTheoryFormalize]()[*symbol*]</code> gives the declarations that make the Wolfram Language function *symbol* a constant of the default environment: a definition read off its definitions where they translate, typed by elaboration, and otherwise an axiom that *symbol* computes.

<code>[TypeTheoryFormalize]()[*symbol*, *environment*]</code> makes the declarations for *environment*, an environment or the name of a library environment, such as `"Integers"`.

<code>[TypeTheoryFormalize]()[*symbol*, "Machine"]</code> gives what the compiler's typed code of *symbol* computes, in the environment of the machine integers: a function of `"Integer64"` whose value is the result, or `Failure["IntegerOverflow", <||>]` where the typed code leaves.

<code>[TypeTheoryFormalize]()[[Typed]()[*symbol*, {*type*<sub>1</sub>, ...} -> *result*], "Machine"]</code> gives what the typed code of *symbol* computes for arguments of the types given, as [FunctionCompile]() takes a function with its types, such as a vector `"PackedArray"::["Integer64", 1]`.

<code>[TypeTheoryFormalize]()[*symbol*, *environment*, "Meaning" -> "Rules"]</code> gives the rules of *symbol* instead, a definition of type `Expressions -> OptionType[Expressions]`, in an environment with the Wolfram Language's expressions, as the prelude.

<code>[TypeTheoryFormalize]()[[AxiomaticTheory]()[*theory*]]</code> gives the declarations that make a theory of [AxiomaticTheory]() axioms of the default environment: its domain, its operators and its axioms.

## Details & Options

- The definitions are read by the compiler of the WolframKernel project, from the paclet Wolfram/Kernel, which TypeTheory loads when it first formalizes a symbol. The paclet was named Wolfram/KernelCompiler before, and that one is loaded where it alone is installed. Where both are missing, [TypeTheoryFormalize]() gives a [Failure]() tagged `"KernelCompilerMissing"` that names how to install it.
- [TypeTheoryFormalize]() has the [HoldAll]() attribute. It reads the [DownValues]() of *symbol* without running their right sides. With `"Meaning" -> "Rules"`, the reading uses the first nonempty table in the order [DownValues](), [SubValues](), [OwnValues](), [UpValues]().
- A symbol is a [TypeTheoryDefinition]() where it has one definition, its arguments bound by plain patterns or by `_Integer` and `_Rational`, and its body arithmetic, list literals, string literals, calls of built-ins that have a signature, and calls of other symbols, formalized first and declared before it. Its arguments are the variables of the body; any other symbol in the body, as `t` in `D[y, t]`, has no counterpart, and the function is an axiom.
- A pattern test, `n_Integer?Positive`, is a condition, `Positive[n]` read as `n > 0`, and `n_Integer?NonNegative` gives the argument the natural numbers. In a definition alone, or before a catch-all, a condition that bounds an integer argument from below is its type. A bound of 0, `n >= 0` or `?NonNegative`, gives the natural numbers. A bound of 1 or more, `?Positive` or `n > 1`, gives the [Subtype]() of the natural numbers where the condition holds, `n ∶ {n ∶ ℕ /; n > 1}`. The body then reads the natural number of the argument as a part, `n[["n"]]`, shown as `n〚"n"〛`, and passes the argument itself to a function whose parameter is of a subtype, `divisorSum[n]` in `perfectQ[n_Integer?Positive] := divisorSum[n] == 2 n`, where the subtypes agree. The integers the condition excludes are outside the type, and such a condition leaves the conditions. A definition with other conditions is read as its body where they hold. Where they do not, a definition for any arguments after it, `f[___] := False`, gives the value, so that a predicate with its conditions and such a catch-all is their conjunction with its body; with no catch-all, a predicate is false there, and any other function is its body everywhere, the conditions then the domain on which the definition is the function.
- A difference `a - b` of natural numbers is their subtraction, which stops at 0, only where $a \ge b$ is known where it is written: under a condition or an [If]() branch that says so, as `y - x` in `If[x <= y, y - x, x - y]` or `n - 1` after a definition for `f[0]`, or for an argument of a [Subtype]() such as `n_Integer?Positive`, and `a - 1` of an *a* known positive, a power of a positive base to a natural exponent, a factorial, or a product of such, as the Mersenne numbers `2^n - 1` of a natural *n*. Elsewhere it is the integers' difference, as Wolfram's is, so that `n - 5 == 0` is false at $n = 3$; in an environment without the integers such a definition is an axiom that says why.
- `&&`, `||` and `!` are the connectives, an [If]() whose branch is [True]() or [False]() one of them, and [SameQ]() and [UnsameQ]() of two values equality and inequality.
- A named test such as `radixQ[b_] := IntegerQ[b] && b >= 2` gives `b_?radixQ` the same domain as `b_Integer /; b >= 2`. The reader inspects the single definition of the test without running it. The bound also suffices for `b_Integer?(# > 1 &)`. In `"NumberTheory"`, [DigitSum]() and `Total[IntegerDigits[n, b]]` can then use the variable base *b*.
- A test such as `m > 0` on a computed integer lets a later call in the same branch pass *m* as a positive natural number. When *m* is itself a call, the function must have an integer or natural result at that number of arguments. The same test can guard the next operand of [And](). With [Or](), the next operand uses the negation of the earlier test.
- [Union]() of [PowerMod]() applied to a range from zero through a positive modulus divided by a positive integer gives the distinct residues in increasing order for a positive integer exponent. A test by [MemberQ]() can compare a natural number or an integer reduced modulo the same modulus with this list. When the general [MemberQ]() call has a type, the reader can keep that call. A list of integers or residues alone cannot give an unrestricted second argument a type. That argument can be a pattern.
- An earlier test in [And]() can establish that a division in a later test is exact. In [Or](), the earlier tests must be false for evaluation to reach the quotient. A divisibility condition applies only to its own dividend and divisor.
- [Differences]() of the primes at consecutive positive indices gives the gaps in order, one for each index before the last.
- The first <code>[PrimePi]()[*n*]</code> primes are the primes up to *n*. Their largest gap requires at least two primes, so the bound must be at least 3.
- [Switch]() of a pure integer expression with integer literal cases and a final `_` reads as nested [If]() expressions, in case order. With [PrimePi]() in the environment, `Times @@ Prime[Range[PrimePi[n]]]` and its mapped form read as the product of the primes up to the natural number $n$. The empty product is 1.
- In `"NumberTheory"`, [SquaresR]() of natural numbers is a count by dimension, and [PrimeQ]() and [GCD]() on integer arguments use their absolute values. [MultiplicativeOrder]() and [ModularInverse]() read as bounded searches when the modulus is known positive and the arguments are known coprime, for example after `CoprimeQ[a, m]` has succeeded. [ChineseRemainder]()`[{r1, ..., rk}, {m1, ..., mk}]` of listed residues and moduli is read where its congruences are known to have a solution: where each modulus is known positive and every two known coprime, as the literal moduli of `ChineseRemainder[{a, b}, {3, 5}]` are, or where all are literals that Wolfram's solves. Elsewhere it is not read, since Wolfram's may stay unevaluated there. For the same reason [PrimitiveRoot]() is read only of literals where Wolfram's has a value, [NextPrime]()`[n, k]` where $k$ is known positive, [IntegerReverse](), [NumberDigit](), [IntegerDigits]() and [DigitCount]() of a base known to be at least 2, [Divisors]() and [DivisorSum]() of a number known positive, [QuotientRemainder]() of a divisor known not to be 0, [FrobeniusSolve]() of literal positive coefficients, [PowersRepresentations]() of a power known positive, [FromContinuedFraction]() of a list whose terms after the first are known positive, [FareySequence]() of an order known positive, and [NumberDecompose]() of literal decreasing positive units.
- A [Subtype]() supplied with `"Type"` can express the guard on an integer pattern. The reader compares the conditions, including both ends of a closed interval. For a pattern `n_Integer /; n >= 2`, a narrower domain such as $n > 2$ selects the same clause. The reader keeps the bound from the pattern when interpreting the body. A named test can combine comparisons with integers and the predicates [PrimeQ](), [EvenQ](), [OddQ]() and [SquareFreeQ](). A test for a nonnegative real number also admits the nonnegative rationals.
- A chain can end with a guarded clause when the conditions together cover the integer arguments, using common lower bounds to give the argument types. A literal zero case and a positive case can cover all natural numbers. With [IntegerLength]() in the environment, `IntegerLength[n, b] - 1` is a natural difference for a positive $n$ and $b \ge 2$.
- The two-integer [ExtendedGCD]() returns the greatest common divisor and a pair of Bézout coefficients. An index path such as `ExtendedGCD[a, b][[2, 1]]` reads as projections of the nested pair.
- A predicate that returns [True]() for the given patterns and [False]() for every other argument can have type `Expressions -> TypeUniverse[0]`. This reading requires the patterns to match by structure alone. Use [Unevaluated]() to give the predicate an expression.
- A string pattern `s_String` has type `Strings`. A list pattern `v_List` gives a list of expressions and `v : {___Integer}` a list of integers, including the empty list. `Total[Unitize[v]]` counts its nonzero entries. A helper can take the element type from a caller that passes its single integer list argument unchanged.
- A triangular sum over an integer vector can take its coefficients from [Binomial](), [StirlingS1](), [StirlingS2]() or the signed binomial coefficients of the inverse transform. The reader checks the helper's [Table]() and [Sum]() limits and the list position `k + 1`.
- The distinct sums of $h$ elements of an integer list, with repetition, start with the one sum 0 of no elements. Each step adds the entries of the list to the previous sums and takes the union. [DuplicateFreeQ]() on the sums over multisets of positions compares the number of sums with the number of choices.
- A test defined on lists by `VectorQ[v, IntegerQ]` with a final [False]() for other inputs gives the type `{Integers}`. A search with [SelectFirst]() for the first unequal entries can order two such lists, with a proper extension preceding its prefix.
- On a list blank, `VectorQ[v, IntegerQ]` in a pure function or in a named test gives the domain `{Integers}`. An explicit type can restrict a broader vector test to this domain. A call that supplies an integer default can carry the restriction through to the longer definition when both use the same test.
- To test pairs from `Union[v]` for an increasing arithmetic progression, the reader takes each pair $x < y$ in the input and tests membership of $x+i(y-x)$ for $2 \leq i < k$. The test ends immediately when the requested length $k$ exceeds the length of the list.
- `v : {__Integer}` requires at least one entry. Its type is a [Subtype]() of integer lists with positive length. The reader can take [Min]() and [Max]() on this domain.
- On a list of integers, `Total[v]` gives the integer sum, `Total[Abs[v]]` gives the sum of the absolute values in the number theory environment and `MemberQ[v, a]` tests for an integer value. A [VectorQ]() argument can be restricted to lists of integers when the entry test accepts every integer. The body can impose a stronger requirement, such as a nonempty list for [Min]().
- [DuplicateFreeQ]() on a list of integers compares its length with the number of distinct entries. It can guard a definition when it tests the argument itself. `Length[Union[Mod[v, m]]]` counts the residue classes represented by the entries of *v* for a positive modulus *m*.
- [Union]() orders the entries of an integer list and removes duplicates. `Union[Flatten[Outer[Plus, v, w]]]` does the same for all pairwise sums. To test whether such a sum belongs to the original set, the reading looks for three entries with $x+y=z$. Reducing the entries and the sums modulo the same positive integer changes the test to a congruence.
- On a list of integers, `Length[DeleteDuplicates[v]]` counts distinct entries and `Total[Differences[v]^2]` sums squared consecutive differences. Both give zero on the empty list. `Total[v^k]` requires a positive integer exponent because a zero entry to the power zero is indeterminate.
- [NumericQ]() accepts approximate numbers as well as exact ones. A specified type can restrict a numeric argument to natural numbers, integers or rationals. A sequence of numeric entries can be restricted to integers, keeping any nonempty condition.
- Two definitions by structural recursion on a list, `f[{}]` and `f[{x_, rest___}]`, whose body calls `f` only on `{rest}`, are a definition by the recursor of [List](). Its result type is the type of the empty case, or the one `"Type"` gives as `{a} -> b`, and its elements are of any type where they can be.
- Two definitions by recursion on a natural number, `f[0]` and `f[n_]`, whose body calls `f` only on `n - 1`, perhaps with `n_Integer` and a condition every positive `n` meets, as `n > 0` or the pattern test `n_Integer?Positive`, are a definition by the recursor of the natural numbers, of the type its zero case gives the result, or the one `"Type"` gives. So is one definition whose body is an [If]() on whether `n` is 0, `f[n_] := If[n == 0, a, b]` or `If[n > 0, b, a]`, with `n_Integer?NonNegative` or `n >= 0` where `n` is an integer, and a body `f[n] = value` that remembers the value it gives is read as *value*. Values at 0, ..., *c* - 1 and a definition that calls `f` on `n - 1`, ..., `n - c`, as the Fibonacci numbers are defined, are the recursion of the *c* values before `n`, kept as nested [CartesianProductType]() pairs, so that `f[n + 2]` is `f[n + 1] + f[n]` by definition. Where the values at 0 are natural numbers and the step is an integer, as Sylvester's `s[n - 1]^2 - s[n - 1] + 1` and `4 a[n - 1] - a[n - 2]` subtract, the results are integers. Other arguments, passed on unchanged in the recursive call as in `power[x_, 0] = 1; power[x_, n_] := x power[x, n - 1]`, are arguments of the definition outside the recursion. Where the recursive call changes them, as Pascal's rule `b[n - 1, k - 1] + b[n - 1, k]` or an accumulator `f[n - 1, 2 a]`, the recursion's value at each `n` is a function of the other arguments, and the call `f[n - 1, e]` is that function at `e`; its type is the one `"Type"` gives, or that of the case at 0 as a function of the other arguments, each of which then has a type, as `k_Integer` gives, or with no head the integers, where the environment has them. The recursion may be written with literal arguments, as Pascal's rule commonly is, `b[n_, 0] := 1; b[0, k_] := 0; b[n_, k_] := b[n - 1, k - 1] + b[n - 1, k]`: a definition with 0 at `n` is a case at 0, one with a pattern there a case of every `n`, and an integer literal at another argument the condition that the argument is that integer, so that `b[0, k]` is `If[k == 0, 1, 0]` and `b[n + 1, k]` is `If[k == 0, 1, b[n, k - 1] + b[n, k]]`.
- A predecessor recursion can start at a positive literal $m$. Where the base case is at $m$ and the recursive clause starts at $m+1$, the argument has the subtype $n \ge m$ and the reading recurs on $n-m$. The other arguments keep the same domains in the two clauses, as in the Josephus recurrence with $J(1,k)=0$ for positive $k$.
- A unary recurrence with base 0 can use a [Sum]() or [Product]() over the earlier indices. The reading keeps previous values and checks that every recursive call uses an index in that range, as in the Catalan convolution.
- The rotation average $n^{-1}\sum_{d\mid n}\varphi(d)a^{n/d}$ for a positive length $n$ and a positive alphabet size $a$ reads as [Quotient](). Burnside's lemma identifies the average as the number of rotation orbits of words of length $n$.
- A sequence of first assignments to compiler locals can read as a definition. Each later expression uses the values already bound. A global assignment leaves the definition as an axiom.
- A recursion that none of these readings translates, where one argument decreases at every call, is read through fuel where [TypeTheoryTermination]() proves the decrease in the environment over the natural numbers. Euclid's algorithm `gcd[a_, 0] := a; gcd[a_, b_] := gcd[b, Mod[a, b]]` is such a recursion: its second argument decreases, as $a \bmod b < b$ where $b \ne 0$. The definition is a recursion on a natural number *k*, whose value at *k* + 1 is the definitions as a chain of conditions, each call replaced by the value at *k*. It is taken at *k* = *x* + 1 for the decreasing argument *x*. Each call lowers *x* by at least 1, so *x* + 1 steps are enough, and the value at 0, that of a definition that calls nothing, is never used. The decreasing argument and the arguments it depends on are natural numbers, and so is an argument that every definition gives a natural literal or tests `NonNegative` or `Positive` with the head [Integer](); a decreasing argument of the head [Integer]() alone is read where its definition's condition bounds it from below by a natural number, as `n >= 2` does, since the natural numbers would otherwise narrow it. A condition of an argument, as `n_Integer /; n >= 2`, is a condition of its definition. The definitions need not end in one that matches every argument: where their conditions together cover every natural number, as those of `f[0] := ...; f[n_Integer?Positive] := ...` do, which [Resolve]() decides over the integers for conditions that compare sums and multiples of the arguments, each is read under its condition, and [EvenQ]() and [OddQ]() are the remainder by 2, so that the conditions `n == 0`, `n == 1` and `n >= 2` with `EvenQ[n]` and with `OddQ[n]` of Stern's diatomic sequence `s[n/2]` and `s[(n - 1)/2] + s[(n + 1)/2]` cover the natural numbers. Where they cover only the arguments the patterns bound from below, a literal by itself and `n_Integer?Positive` from 1, every call must keep its arguments there, which the environment proves as it proves the decrease: `oddPart[n_Integer?Positive] := If[OddQ[n], n, oddPart[Quotient[n, 2]]]` calls itself at `Quotient[n, 2]`, at least 1 where *n* is positive and even. Its value at an argument no definition takes, as `oddPart[0]`, which Wolfram leaves unevaluated, is then a value of the definitions, as a single definition's value outside its conditions is its body. A recursion whose decrease is not proved, or whose calls may reach an argument no definition takes, stays an axiom.
- A [Sum]() or a [Product]() over a range of natural numbers, `Sum[body, {k, 0, m}]`, `Sum[body, {k, 1, m}]` or `Sum[body, {k, m}]`, is the recursion on *m* that adds *body* at each *k*, as $\sum_{k=0}^{m}$ is defined, and a [Product]() the recursion that starts from 1 and multiplies. It is a sum of natural numbers where *m* and the variables of *body* are natural numbers and *body* subtracts nothing, and a sum of integers otherwise. The natural number of an argument of a subtype is a natural number, so `Sum[If[Divisible[n, d], d, 0], {d, 1, n}]` with `n_Integer?Positive` is the sum of the divisors of *n*. A bound of the integers, each of its variables an integer, as `Sum[body, {k, 0, n}]` with `n_Integer`, is the recursion at $\max(n, 0)$, and the sum below 0 is the empty one, 0, and the product 1, as Wolfram's are. A bound of natural numbers that subtracts is one where its minuend is known at least its subtrahend, so that the subtraction, which stops at 0, is Wolfram's: `Sum[If[Divisible[n, d], d, 0], {d, n - 1}]` with `n_Integer?Positive`, $n \ge 1$, is the sum of the proper divisors of *n*. A bound `n - c` of a natural *n* and a literal *c*, as in the left factorial `Sum[k!, {k, 0, n - 1}]`, is the sum from *c* of the body at $k - c$, the same terms, natural where the body at $k - c$ is, and a sum from a literal $l \ge 2$ is the sum from 0 of `If[k >= l, body, 0]`, or of 1 for a product, so that the body is read where $k \ge l$, as `(k - 2)!` from 2 is. Any other bound, as `n - m` of two natural numbers, leaves an axiom whose annotation says why. A sum or product over several iterators, `Sum[body, {i, ...}, {j, ...}]`, is the one over the first of the one over the others, as Wolfram evaluates it, and a sum or product inside the body of another is read as this one is, its bound naming the outer iterator, a natural number, as in `Sum[i j, {i, 1, n}, {j, 1, i}]`. The recursion names its binders `sumIndex` and `partialSum`, and one inside another `sumIndex1` and `partialSum1`, and so on by depth, so that no inner recursion binds an outer one's names.
- Idioms of counting and rounding are read as the forms they equal on the integers: `Boole[c]` as `If[c, 1, 0]`, `Floor[x/y]` as [Quotient]()`[x, y]`, `Ceiling[x/k]` for a positive number *k* and an *x* of arguments of the head [Integer]() as `Quotient[x + k - 1, k]`, each by the factors of a product, as `Floor[3 n/4]` is `Quotient[3 n, 4]`, `Total[Table[body, iterator]]` and `Plus @@ Table[body, iterator]` as `Sum[body, iterator]` and `Times @@ Table[...]` as [Product](), `Total[Range[n]]`, `Plus @@ Range[n]` and `Times @@ Range[n]` as the [Sum]() and [Product]() over the range, `GCD @@ Range[n]` and `GCD @@ Table[body, {k, n}]` as the [Fold]() of [GCD]() over the range from `GCD[]`, 0, and `LCM @@ Range[n]` and `LCM @@ Table[body, {k, n}]` of a range not empty, as `Range[n]` of a positive *n* or `Range[0, n]` of a natural one, as the `Fold` of [LCM]() from 1, since Wolfram's `LCM[]` does not evaluate, the divisors of a positive *n*, a name tested [Positive]() or a sum of natural numbers with one, summed or counted, `Total[Divisors[n]]` and `Length[Divisors[n]]`, as [DivisorSigma]()`[1, n]` and `DivisorSigma[0, n]`, and `DivisorSigma[k, n]` of a natural number *k* as the environment's `DivisorSigma`, the sum of $d^k$ over the divisors *d* of *n*; `DivisorSigma` of an *n* not known positive is not read, since the environment's is 0 at 0, where Wolfram leaves it unevaluated; a sum, a product or a count over the divisors of a positive *n*, `Sum[body, {d, Divisors[n]}]`, `Product[body, {d, Divisors[n]}]`, [DivisorSum]()`[n, f]` and `DivisorSum[n, f, condition]`, `Total[f /@ Divisors[n]]`, `Length[Select[Divisors[n], p]]` or `Count[Divisors[n], ...]`, is the one over $1 \le d \le n$ where *d* divides *n*, and a sum of $d^k$ over the divisors, however it is written, the environment's `DivisorSigma[k, n]`; the iterator of a [Sum](), [Product]() or [Table](), or the variable of the predicate of [AllTrue]() over a [Range](), is known natural from a lower bound of 0 and positive from 1, and the number of the elements of a range with a property, `Length[Select[Range[n], p]]` or `Count[Range[n], k_ /; condition]`, as the sum of `If[..., 1, 0]` over the range, which the compiler would otherwise lower to loops, *p* a function or the name of one, as `Length[Select[Range[n], PrimeQ]]` and `Count[Range[n], _?PrimeQ]` count the primes up to *n*; the sum and the product of the elements of a range with a property, `Total[Select[Range[n], p]]`, `Plus @@ Select[...]` and `Times @@ Select[...]`, as the [Sum]() and the [Product]() over the range of `If[p[k], k, 0]` and `If[p[k], k, 1]`, as `Times @@ Select[Range[n], PrimeQ]` is the primorial of *n*, and a sum or a product over such a selection, `Sum[body, {k, Select[Range[n], p]}]`, or over the divisors of a positive *n* with a property, as `Product[p, {p, Select[Divisors[n], PrimeQ]}]`, the same of *body*; [CoprimeQ]()`[a, b]` is `GCD[a, b] == 1`, as Wolfram defines it; a count of the primes up to a natural number *n*, or of the $1 \le k \le n$ coprime to *n*, however it is written, with [Select](), [Count](), [Boole]() or [Sum](), is a call of the environment's [PrimePi]()`[n]` or [EulerPhi]()`[n]` where it declares them, and a count of the coprime *k* from 0, which takes 0 at $n = 1$, stays a sum; a count of the prime divisors of a positive *n*, as `Count[Divisors[n], _?PrimeQ]`, is a call of [PrimeNu]()`[n]`; the factorization [FactorInteger]()`[n]` of a positive *n* is read by what is taken of it, the number of its primes, `Length[FactorInteger[n]]`, as that count, the sum of its exponents, `Total[Last /@ FactorInteger[n]]`, as [PrimeOmega]()`[n]`, the sum of its primes, `Total[First /@ FactorInteger[n]]`, as the sum over the prime divisors, the product of its primes, `Times @@ First /@ FactorInteger[n]`, as the product over the prime divisors, and the greatest and the least prime, `FactorInteger[n][[-1, 1]]` and `FactorInteger[n][[1, 1]]`, as a [Fold]() over the candidates, each 1 at $n = 1$, as Wolfram's of `FactorInteger[1]`, `{{1, 1}}`, and where the environment declares [IntegerExponent](), as `"NumberTheory"` does, any other total, product, greatest, least, [GCD]() or [LCM]() of what a function takes of each pair, `f /@ FactorInteger[n]` or `g @@@ FactorInteger[n]`, as the sum of the prime factors with their multiplicity `Total[Times @@@ FactorInteger[n]]`, the greatest exponent `Max[Last /@ FactorInteger[n]]`, the product of the exponents `Times @@ Last /@ FactorInteger[n]` or their greatest common divisor `GCD @@ FactorInteger[n][[All, 2]]`, above 1 where *n* is a perfect power, as the [Sum](), the [Product]() or the [Fold]() over the primes $p \le n$ that divide *n* of the function at *p* and `IntegerExponent[n, p]`, and the function at (1, 1) for $n = 1$; and `a b / GCD[a, b]` of natural numbers one of which is positive, so that the divisor is, is the environment's [LCM]()`[a, b]`; where both may be 0, as Wolfram's $0/0$ is `Indeterminate`, it is not read. A quotient of factorials `n!/(k! (n - k)!)` of natural numbers is the environment's [Binomial]()`[n, k]`, which it is at every pair, 0 where $k > n$, as Wolfram's $(n - k)!$ is `ComplexInfinity` there, and the Catalan quotients `Binomial[2 n, n]/(n + 1)` and `(2 n)!/(n! (n + 1)!)` of a natural *n* are its [CatalanNumber]()`[n]`; [PrimeNu](), [PrimeOmega]() and [Prime]() of an *n* not known positive are not read, since the environment's are 0, 0 and 1 at 0, where Wolfram leaves them unevaluated. [Fibonacci]()`[n, x]` and [LucasL]()`[n, x]` of natural numbers, the Fibonacci and the Lucas polynomials at *x*, as `Fibonacci[n, 2]` gives the Pell numbers, are calls of the environment's Fibonacci and Lucas polynomials where it declares them, as `"NumberTheory"` does, which show as `Fibonacci[n, x]` and `LucasL[n, x]`. An exact quotient `x/k`, where the conditions it is under say that *k* divides *x*, as `n/2` under `EvenQ[n]` or where `OddQ[n]` fails, is read as `Quotient[x, k]`, which it equals there; the conditions are those of the [If]() and [Which]() it is in and of the definition's left side and its arguments, as `n_Integer /; n >= 2 && EvenQ[n]`, and under `OddQ[n]` the halves `(n - 1)/2` and `(n + 1)/2` are `Quotient[n, 2]` and `Quotient[n, 2] + 1`. So is a polynomial *P* with integer coefficients of integers over a literal *k* that divides it at every integer, as `n (n + 1)/2`, under no condition: since $P(n + k) \equiv P(n) \pmod{k}$, *k* divides *P* everywhere where it divides it at each residue modulo *k*, a finite check. *P* may have powers $c^e$ of literals to exponents that are polynomials with natural coefficients of natural numbers, as the Jacobsthal numbers `(2^n - (-1)^n)/3` and the repunits `(10^n - 1)/9` do: $c^{m + \lambda(k)} \equiv c^m \pmod{k}$ where *m* is at least the greatest exponent *s* of a prime in *k* and $\lambda$ is Carmichael's function, so an exponent's name is checked from 0 to $s + \operatorname{lcm}(k, \lambda(k)) - 1$. The iterator of a [Sum](), [Product](), [Table]() or [Do]() that steps by 1 from an integer is an integer inside it, so `Sum[k (k + 1)/2, {k, n}]` is read too. Any other quotient of integers is a rational, where the environment holds the rationals, as `"NumberTheory"` does, and its divisor is known other than 0, a literal other than 0 or a positive expression, as `n/2` is; by a divisor of integers that may be 0 it is not read, since Wolfram's $x/0$ is `ComplexInfinity` and $0/0$ `Indeterminate`, which no rational is.
- [Select]() over a natural range with a literal lower bound, or over the [Divisors]() of a positive integer, can return the list of matching elements in order. A cofactor `n/d` in the divisor test is an exact quotient.
- A [Fold]() that collects sums of subsets of the proper divisors of $n$ and tests membership of $n$ can be read using bits. Bit $s$ records whether some subset sums to $s$. Only bits 0 through $n$ are needed.
- A product of $1+c/p$ over the distinct prime divisors $p$ of a positive integer $n$, multiplied by $n$, is computed by exact divisions when $c$ is a nonnegative integer literal. At 1, [FactorInteger]() gives `{{1, 1}}`. An explicit rule at 1 takes precedence.
- For a natural exponent $k$, the product of $1-1/p^k$ over the same primes, multiplied by $n^k$, also uses exact divisions. A bound such as `Floor[r^2]` is $r^2$ for a natural number $r$.
- A sum or product over `Divisors[GCD[n, q]]` with $q>0$ ranges over the divisors of $q$ which divide $n$. This includes every divisor of $q$ when $n=0$.
- To compare each prime with the product of the preceding prime powers, [MapThread]() pairs the primes with the initial products from [FoldList](). A single [Fold]() checks the comparisons in order.
- On integer arguments, [Factor]() of a polynomial with rational coefficients reads as the polynomial. An explicit integer domain can satisfy a condition that excludes reals, complexes, rationals and strings by head.
- A [With]() can remove full powers of distinct literal primes from a positive integer $n$ before testing its remaining factors. In `m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && f[First[#]] &]`, each remaining prime $p$ must satisfy `f[p]`, and $p^2$ must not divide $n$.
- On the factorization of a positive integer, [AllTrue](), [AnyTrue]() and [NoneTrue]() test the values obtained from its prime divisors. At 1, each tests the value from the single pair $\{1,1\}$ that [FactorInteger]() returns. A literal added to a list of exponents is applied to each exponent before taking the product.
- A factor projection that explicitly returns the empty list at 1 keeps that value in sums, products and quantifiers. In particular, every exponent in that empty list satisfies any given predicate.
- For `f[x_] := f[x, x]`, the setting `"Arity" -> 1` with an explicit type can use a two-argument clause that accepts the entire domain in both places. Any other clause must be disjoint from the calls being read.
- A lookup in a fixed list under `1 <= n <= Length[values]`, or in an association under `KeyExistsQ[values, n]` for positive integer *n*, gives a function on the stored indices. The values must be literal integers or lists of integers. The reading inspects the table without evaluating delayed entries.
- A fixed table can also have pairs of integers as keys. With `key = Sort[{x, y}]` for positive integers, [Which]() can test the first component or use [KeyExistsQ]() to look up the pair. The first matching branch gives the result. A final branch gives the result at missing keys.
- For lists of integers, `x === Range[0, Length[y] - 1]` compares `x` with the positions of `y` numbered from zero. The same reading works with [Equal]() and with the comparison reversed.
- [Table]() can start at zero or one and run to a natural number. With indices 0 through $n-1$, it has exactly $n$ entries. Each entry can be an integer polynomial of the index and integer arguments with positive exponents, or a call such as `Fibonacci[k]` or `BernoulliB[k]`.
- [AllTrue]() can test whether every run of a given digit in [IntegerDigits]() has even length, using [Cases]() on the groups given by [Split](). The base must be at least 2.
- [NestWhileList]() with [All]() and a finite step count can follow a function on positive integers through the first zero or repeated value. The list includes the starting value and the value that stopped the iteration. For a step count that can also be [Infinity](), use `"Type"` to restrict the count to [Naturals]().
- [NestList]() can form successive rows of partial sums starting with `{1}` or iterate `1/(2 Floor[#] + 1 - #) &` starting at 1. In both forms the list has positive length.
- [Nest]()`[f, x, n]` of a natural number *n* is the recursion on *n* whose value at 0 is *x* and at $k + 1$ is *f* of the value at *k*, and [Fold]()`[f, x, Range[n]]` the recursion whose value at $k + 1$ is *f* of the value at *k* and of $k + 1$, or of *k* for `Range[0, n]`, *f* a function of its variables, a pure function or a name, as [Times](); the compiler would lower either to a loop. The recursion names its binders `iterationIndex` and `iteratedValue`, and a [Fold]() over a range that starts at neither 0 nor 1 leaves an axiom.
- A [Do]() loop that accumulates the one local of a [Module](), `Module[{s = 0}, Do[s += k, {k, n}]; s]` or `Module[{s}, s = 1; Do[...]; result]`, is read as the [Fold]() or [Nest]() it computes: an update `s = e`, `s += e`, `s -= e`, `s *= e`, `s++` or `s--`, under [If]() where it is conditional, is a function of *s* and the iterator *k*, the loop over `{k, n}` or `{k, l, m}` of integers is `Fold[Function[{s, k}, ...], init, Range[...]]` and over `{n}` is `Nest[Function[s, ...], init, n]`, and the result is read with *s* written as that value. A loop over a list, or whose update assigns another name, leaves an axiom.
- A loop that updates several locals of a [Module](), `Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}, {n}]; a]`, is read as the [Nest]() or [Fold]() of the tuple of their values, nested pairs: the statements of a step give the locals' values after it in order, `{a, b} = {e, f}` both of the values before it, and the result is read of the values after the loop. Each local is a natural number where its initial value is one and its updates stay among the natural numbers, and an integer otherwise. A [While]() over a counter, a local *k* that one statement of the body steps by 1 and no other assigns, is read as the loop over the number of steps its test and initial value give: `k < m` from 0 and `k <= m` from 1 take *m* steps and `k <= m` from 0 $m + 1$, and `k > 0` or `k >= 1` from a value *e*, counting down, *e* steps. A local without an initial value takes it from the statements before the loop.
- A [While]() whose test is no counter, as Euclid's `Module[{x = a, y = b}, While[y != 0, {x, y} = {y, Mod[x, y]}]; x]`, may never end, so it is read as the recursion on its locals, `loop[x_, y_] := If[y != 0, loop[y, Mod[x, y]], x]`, through fuel, as a recursion by a decreasing argument is: where [TypeTheoryTermination]() proves that a natural number among the locals decreases at each step the test allows, the loop is the value of that recursion at the locals' initial values. Each local is a natural number where its initial value is one and its steps keep it one while the test holds, as `m -= d` does while `m >= d`, and an integer otherwise, so a sum of negated digits holds its values below 0. A loop that ends only while a local stays positive, as halving `While[EvenQ[m], m = m/2]`, which at 0 never ends, is read where the local starts positive, as from `n_Integer?Positive`, and its step keeps it so while the test holds: a quotient `Quotient[m, k]`, or `m/k` and `m /= k` where the test says that *k* divides *m*, as [EvenQ]()`[m]`, [Divisible]()`[m, k]` or `Mod[m, k] == 0` do. Its recursion's test then has `m >= 1` too, which every step of a run meets. The part of a positive *e* free of a literal base *b* of at least 2, `e/b^IntegerExponent[e, b]` or `Quotient[e, b^IntegerExponent[e, b]]`, as the odd part `n/2^IntegerExponent[n, 2]`, is such a loop, `While[Divisible[m, b], m = Quotient[m, b]]` from *e*. A search whose counter counts up by 1 from a literal toward an argument that a condition bounds below by it, and whose test fails where the counter reaches the argument, as the smallest factor `Module[{p = 2}, While[Mod[n, p] != 0, p++]; p]` of `n_Integer /; n >= 2`, has nothing that decreases, but its counter never passes the argument: its recursion has a local beside the counter that counts down from the argument, and a test that asks it to stay above the start, which agrees with the loop's own on every state of a run. From 2 for `n_Integer?Positive`, where Wolfram's loop never ends at $n = 1$, it stays an axiom. A loop whose decrease is not proved, as `While[m > 0, m = m + 1]`, or `While[Divisible[m, p], m = Quotient[m, p]]`, which at $p = 1$ never ends, stays an axiom.
- [NestWhile]()`[f, x, test]`, and the number and the last of the values of [NestWhileList]()`[f, x, test]`, of a function and a test of one variable, are read as the [While]() loop that computes them, `Module[{v = x}, While[test[v], v = f[v]]; v]`, which counts the values from 1 for [Length](), and so through fuel as such a loop is.
- With a fixed positive integer power and a base known to be at least two, [MemberQ]() can test whether the [NestWhileList]() of sums of powers of digits reaches 1. The test `UnsameQ, All` stops at the first repeated value. The definition compares two iterates with a finite bound on the number of steps.
- The patterns `x_Integer | x_Rational` and `x_Rational | x_Integer` both give the type [Rationals](). To compute the period of a rational number in base $b \ge 2$, [FixedPoint]() can remove common factors of the denominator and the base before [MultiplicativeOrder]() gives the period. A denominator reduced to 1 gives period zero.
- For $q \ge 2$, the partial binomial sum $\sum_{i=0}^t \binom{n}{i}(q-1)^i$ begins with 1. Its value can divide $q^n$ inside [Floor]() or [Ceiling](). A bound on $q$ in a condition on the right of a definition applies within its body.
- To compute $n \prod_{p \mid n}(1+1/p)$ over distinct prime divisors, divide by each such $p$ and multiply by $p+1$. The helper listing the prime divisors must return an empty list at 1.
- [NestList]() can give the remainders of long division of $p$ by $q$ in base $b$, with $p \ge 0$, $q > 0$ and $b \ge 2$. When the step count is the number of initial digits plus one period, the reading keeps the first zero or repeated remainder. There are only $q$ possible remainders, so $q$ steps suffice.
- The digits of a natural number *e* in a base *b*, a literal of at least 2 and 10 where none is given, are read as the [While]() loop that takes them from the last, `While[m > 0, ...; m = Quotient[m, b]]`, through fuel as the loops above: `Total[IntegerDigits[e, b]]` and `Plus @@ IntegerDigits[e, b]` are the sum of the digits, `Times @@ IntegerDigits[e, b]` their product, [Length]() their number, [First](), [Last](), [Max]() and [Min]() the leading, the last, the greatest and the least digit, [IntegerReverse]()`[e, b]` and `FromDigits[Reverse[IntegerDigits[e, b]], b]` the number of the digits reversed, [IntegerLength]()`[e, b]` the number of digits, 0 at 0, a call of the environment's `IntegerLength` where it declares it, as `"NumberTheory"` does, so that the body of a loop may call it, as `Total[IntegerDigits[n]^IntegerLength[n]]` of a positive *n*, whose power is then positive, does, and [IntegerExponent]()`[e, b]` of an *e* known positive, as `2 n` or `n (n + 1)` of a positive *n*, the number of its last digits that are 0, since Wolfram's is `Infinity` at 0, a call of the environment's `IntegerExponent` where it declares it, as `"NumberTheory"` does, and not read there of an *e* not known positive or of a base not a literal of at least 2; [DigitCount]()`[e, b, d]` of a digit *d* and `Count[IntegerDigits[e, b], d]` the number of the digits that are *d*, 1 of *d* = 0 at 0, whose digits are `{0}`, `Total[IntegerDigits[e, b]^k]` of a positive *k* the sum of the *k*-th powers of the digits, `Total[f /@ IntegerDigits[e, b]]` and `Plus @@ (f /@ IntegerDigits[e, b])` of a function *f* of one variable the sum of *f* at each digit, and `Times @@` their product, *f*`[0]` at 0, whose digits are `{0}`, [PalindromeQ]()`[e]`, which Wolfram defines as `IntegerReverse[e] == e`, that equation, and so `PalindromeQ[IntegerDigits[e, b]]` and `IntegerDigits[e, b] == Reverse[IntegerDigits[e, b]]` are `IntegerReverse[e, b] == e`, since the leading digit of *e* is not 0, and [FromDigits]()`[IntegerDigits[e, b], c]` of a literal *c* of at least 2, 10 where none is given, the digits read in the base *c*, as `FromDigits[IntegerDigits[n, 2]]` reads the binary digits of *n* as a decimal number, and *e* itself where *c* is *b*. *e* is natural where its names are tested [NonNegative]() or [Positive](); the digits of another stay an axiom.
- For positive integer `n`, the [IntegerPart]() of the exact iteration `NestWhile[(# + n/#)/2 &, 1, Abs[#2 - #1] >= 1 &, 2]` is the integer square root of `n`. The start can also be another positive integer literal, `n`, or `2^Quotient[IntegerLength[n, 2] + 1, 2]`.
- [Floor]()`[Sqrt[e]]` of a natural number *e*, its integer square root, is read as the integer square root that <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> defines, where the environment declares it, by Newton's iteration: from $x = e$, *x* steps to $\lfloor (x + \lfloor e/x \rfloor)/2 \rfloor$ until $x^2 \le e$. Elsewhere it is read as that iteration written as a loop: *x* from *e* and *y* from `Quotient[e + 1, 2]`, and while $0 < y < x$, `x = y` and `y = Quotient[x + Quotient[e, x], 2]`, so that *x* falls at each step by the test itself. [IntegerQ]()`[Sqrt[e]]` is whether that root squared is *e*; of a difference $x - y$ of natural numbers, which may be negative, it is whether some $r \le x$ has $r^2 + y = x$, an [AnyTrue]() over `Range[0, x]` that subtracts nothing. A trial division up to the root, `AllTrue[Range[2, Floor[Sqrt[n]]], ...]`, is the proposition with the root as its bound. `Floor[Sqrt[e - k^2]]` of a natural *k* at most `Floor[Sqrt[e]]`, by the iterator of a sum or a condition, is the root of a natural number, read under the condition $k^2 \le e$, which holds there, as in the lattice points of a disc, `Sum[Floor[Sqrt[n - k^2]], {k, 0, Floor[Sqrt[n]]}]`.
- The integer logarithm of a positive *e* in a base $b \ge 2$, [Floor]()`[Log[b, e]]`, `Floor[Log2[e]]` or `Floor[Log10[e]]`, the exponent of the greatest power of *b* at most *e*, is one less than the number of digits of *e* in base *b*, which is the number of digits of $\lfloor e/b \rfloor$: it is read as [IntegerLength]()`[Quotient[e, b], b]`, a natural number with no subtraction, and Josephus' survivor `2 (n - 2^Floor[Log2[n]]) + 1` with it. [Multinomial]()`[a1, ..., ak]` of natural numbers is read as the product of the binomial coefficients $\binom{a_1 + \cdots + a_i}{a_i}$ for $2 \le i \le k$, which place each part after the ones before it. [IntegerExponent]() of $n!$ or of $2^n$, positive at every natural *n*, is the environment's, as the trailing zeros of $n!$, `IntegerExponent[n!, 10]`. The shifts of natural numbers, [BitShiftRight]()`[n, k]` and [BitShiftLeft]()`[n, k]`, are read as `Quotient[n, 2^k]` and `n 2^k`, and `BitShiftRight[n]` as `Quotient[n, 2]`, so the Gray code `BitXor[n, BitShiftRight[n]]` is a call of the environment's [BitXor]().
- [MemberQ]()`[{k1, ..., km}, x]` of one or more integer literals and an *x* that is an integer by its form, a polynomial of integer arguments or [Mod]() or [Quotient]() of one by a literal other than 0, is read as `x == k1 || ... || x == km`: `MemberQ` compares by sameness, which on integers is equality. Of an *x* not known to be an integer it stays Wolfram's `MemberQ`, which the kernel does not compute.
- A quotient of factorials `n!/k!` in the body of a [Sum](), [Product]() or [Table]() whose iterator *k* runs up to *n*, as in `Sum[n!/k!, {k, 0, n}]`, the number of the arrangements of *n* things, is read as [Quotient]()`[n!, k!]`, exact since $k!$ divides $n!$ where $k \le n$, and so is one under a condition that says $k \le n$, of an [If]() or of the left side, as in the Lah numbers `Binomial[n - 1, k - 1] n!/k!` of `k_Integer /; 1 <= k <= n`; past the bound it stays a quotient of rational numbers. A product with a factorial $(n + j)!$ over a literal *c*, of factors that are integers wherever the left side allows *n*, is read as the [Quotient]() where *c* divides it at each such *n*: *c* divides $m!$ from the least such *m*, Kempner's number of *c*, on, and the values of *n* below it are computed. So `(n - 1) n!/2` of a positive *n*, the Lah numbers $L(n, 2)$, is `Quotient[(n - 1) n!, 2]`, as is `(n - 1)!/2` of `n_Integer /; n >= 3`, the ways to seat *n* guests at a round table up to reflection; `n!/2` of a natural *n*, $1/2$ at 0 and 1, stays. `n!/(k! (n - 2 k)! 2^k)`, the number of the involutions of *n* things with *k* pairs, is read as `Binomial[n, 2 k] Quotient[(2 k)!, k! 2^k]`, the ways to choose the things paired times the ways to pair them, equal at every pair of natural numbers.
- [AllTrue](), [AnyTrue]() and [NoneTrue]() over [Range]() read as bounded propositions. The lower bound of `Range[m]` is $1$. A predicate may be a function name, a pure function with a named variable or one written with `#`. In the last case the reader names the variable `rangeElement`. Bounds and predicates on natural numbers can keep that type. A signed bound can require an integer variable.
- In `Range[l, m, s]`, a fixed nonzero integer step $s$ selects the points congruent to $l$ modulo $|s|$. A negative step reverses the bounds. A zero or variable step leaves an opaque declaration. The decision for a closed proposition in the `"NumberTheory"` environment can visit the whole interval between the bounds.
- Range predicates can themselves contain quantifiers. For instance, `AnyTrue[Range[0, Floor[Sqrt[n]]], IntegerQ[Sqrt[n - #^2]] &]` asks whether $n$ is a sum of two squares.
- Definitions each but the last with a condition, `f[x_ /; c] := a`, and [If]() in a body, are [If]() by the decision of the condition, a [Decidable]() instance that elaboration finds. So are definitions that call none of them with literal arguments: an integer or a string literal at an argument is the condition that the argument is that value, so that `f[x_, 0] := x; f[x_, y_] := x + y` is `If[y == 0, x, x + y]`, and an argument with no name, as `f[_Integer]`, is given one. A condition of an argument that names an argument before it, as `k_Integer /; 1 <= k <= n` after `n_`, is a condition of the whole definition, as Wolfram tests it with both names bound, and a chain of comparisons, `1 <= k <= n`, is the conjunction of the comparisons of neighbors, `1 <= k && k <= n`; the conditions of the left side hold in the right side, so that they make its integer names natural and bound them above there, as those of an [If]() do in its branches. A predicate's values [True]() and [False]() are its condition, `f[0] := True; f[_Integer] := False` the proposition that its argument is 0. [If]() is a definition of the prelude by the recursor of [Decidable](), and is declared with the definition where the environment has no [If](), as the constructive one. [Which]() whose last condition is [True]() is the [If]()s it chooses by, the last its value; [Max]() and [Min]() of two values are the [If]() on whether the first is at most the second, of more the pairs from the left, and so are those of integers where the compiler leaves them to the evaluator, as in the bound of a [Sum](), and [Abs]() the [If]() on whether its argument is at least 0, so that each computes as Wolfram does and the prover splits a statement about it into the cases.
- An explicit `"Type"` can narrow the domain of an argument. For a predicate with an integer clause and a final `True` or `False`, it can also give the domain [Rationals](). A reduced denominator of one selects the integers. Other fractions take the final answer. An integer pattern alone gives no values for other fractions. Without a type the heads decide, so an argument of `x_Integer` is an integer, and a body that takes it as a natural number, as [Factorial]() of <code>[TypeTheoryEnvironment]()["NumberTheory"]</code> does, is no definition, since Wolfram calls the function with any integer. The axiom's reason names each such argument and the remedies: the pattern test `x_Integer?NonNegative`, which makes it a natural number, or the type to give. A condition before the call that bounds the argument below by a natural number, as in `n >= 0 && n! < 100` or `n >= 0 && IntegerQ[Sqrt[n]]`, makes it one there: the call takes its natural part, which is the argument where the condition holds, and the function is a definition of the integers.
- Otherwise it is a [TypeTheoryAxiom]() with `"Implementation" -> symbol`: the Wolfram Language computes it, and the kernel never does. A function that calls itself through another function is an axiom, and a function whose rules take different numbers of arguments can need `"Arity"` to select the mathematical function to read.
- A pattern such as `x_Integer | x_Rational` can hide the argument count of a rule from the compiler. If the original patterns give just one fixed count and the rules have no common reading, `Automatic` keeps an axiom at that count. Use `"Arity"` to select one of the forms the reader finds after combining the two patterns.
- The axiom's `"Annotation"` says why its definitions are not read, as `<|"NotRead" -> tag, "Message" -> sentence|>`, and <code>[Information]()[*environment*, "Annotations"]</code> lists it. The tag is `"Call"` for a call of a function with no meaning in the environment, `"Pattern"` for a pattern with no counterpart, `"Form"` for a part of the body with none, `"Recursion"` for a recursion that is not read, `"Definitions"` for several definitions that are no recursion and no chain of conditions, `"Domain"` for a call whose domain condition is unverified, `"Type"` for a value read that does not type, and `"Lowering"` where the compiler does not lower the definitions. For a pattern test left to the evaluator, the message shows the predicate without applying it.
- The option `"Type" -> type` gives the type the constant must have, and <code>[TypeTheoryFormalize]()[[Typed]()[*symbol*, *type*], ...]</code> is the same: a definition is checked against it, and where none checks, the axiom takes it. Without it, an axiom's type is `Expressions -> ... -> Expressions`, one [Expressions]() for each argument, [Expressions]() being the type of any Wolfram Language expression: the inductive type of expressions of the prelude, and an axiom, declared with the coercions of the environment's numbers into it, where the environment lacks it, as the constructive environment does.
- The strings are [Strings](): [StringReverse]() has the signature `Strings -> Strings`, [StringLength]() `Strings -> ℕ` and [StringJoin]() `Strings -> Strings -> Strings`. In the prelude, which has [Strings](), a string literal is the string it is. Where the environment has no [Strings](), as the constructive one, [Strings]() is declared as an axiom where a definition needs it, and a string literal `"abc"` is a constant of it, named by its [InputForm]() and declared with the definition that uses it.
- A built-in that a body calls is declared by its signature, where the environment does not declare it already: precise where the built-in allows, as [Simplify]() with the type $\forall A, A \to A$, and over [Expressions]() otherwise, as [D]() with `Expressions -> Expressions -> Expressions` and [Sqrt]() with `Expressions -> Expressions`. The numbers of the environment go into [Expressions]() by coercions. No equation about a built-in is assumed.
- In an environment of the machine integers, [TypeTheoryEnvironment]()`["Machine"]` or one that extends it, the meaning is `"Compiled"`: the function that the compiler's typed entry of *symbol* computes. The compiler's `TypedSignatures` gives the types of the parameters and the result, `"Int64"` read as `"Integer64"` and `"Bool"` as `"Boolean"`, and the typed body, one statement for each step the C takes. A sum or a product is `"machinePlus"` or `"machineTimes"` of the integers of its arguments, `n["integer"]` for a machine integer `n`: the machine result of the exact one, `"machineResult"[x + y]`. A machine result computes the exact integer first, so that a machine value holds one number, not the expression it came from, and a step of the meaning is computed once however long the code ran before it. A call of three numbers or more is the pairwise steps in order, so that `a + b + c` leaves where `a + b` overflows, as the C does. [Quotient]() and [Mod]() are `"machineQuotient"` and `"machineMod"`, rounded down as the integers' and leaving with `Failure["DivideByZero", <||>]` by 0, and the quotient also at $-2^{63} / -1$, as the C does. A comparison is a Boolean of the integers' order or equality, [If]() is `"machineIf"` of the test, [And]() and [Or]() of tests are the `If`s the compiler writes for them, so that the second test is computed only where the first leaves the value open, and a call of another function with a typed entry is that function, formalized and declared first.
- A step that may leave continues by `"confirmBind"`, so the value is of `"Integer64" | Failure`: the result, or `Failure["IntegerOverflow", <||>]` where the typed code leaves, and the Wolfram Language's generic code computes the call exactly instead. The checks of the recursion level are not part of the meaning, but a function that calls itself takes first the levels its recursion may use, a natural number: each call of itself is one, and where none is left it leaves with `Failure["RecursionLimit", <||>]`, as a typed entry leaves where its recursion passes its bound. A function that calls such a function takes the levels too, and passes them on.
- An [If]() whose branch sets a local gives the locals back: its value is the locals its branches set, each branch as it leaves them and a local a branch does not set as it was, and the function goes on with them. The compiler keeps such a local lazily, its value in the C local, and the meaning reads it as a local.
- A [While]() of typed code is a constant of its own, `"While[symbol]"`, and `"While[symbol, k]"` for the *k*-th of a function, so that a proof can state what the loop keeps. Typed code puts no bound on a loop, and a definition must end, so the loop is a recursion on fuel, a natural number, the iterations it may take: its arguments are the fuel, the locals it reads and the locals its test or its body set, and its value is the pair of the locals it sets. A function with a loop takes the fuel after the levels and passes it to each of its loops and to the functions it calls. Out of fuel, the value is `Failure["OutOfFuel", <||>]`, which is no leave of the typed code: it says the meaning was given too few iterations, so a theorem about a loop holds of all fuel from some on, and of a run that nothing aborts. A local set outside a loop is its new value from there on.
- Functions that call each other are one recursion on the levels: the constant `"Recursion[f, g]"`, named by the functions in the order of their names, is the tuple of them, and each function is its part of it. With no level each leaves with `Failure["RecursionLimit", <||>]`, and with one more each is its body, whose call of a function of the group is that function's part of the tuple at the level below. So every call of one of them is a level, as compiled code counts them: recursion of one function and of two that call each other decline at the same depth, past 4096 levels. A call of the function itself as its last step is the exception in compiled code, where it uses no level and never declines, while such calls between two functions do; the meaning counts a level for every call, and the levels are a variable of a theorem, which holds of both.
- A loop that calls its function, in its test or its body, takes one more argument after the fuel: the function at the level below, of the function's own type, or the tuple at the level below where functions call each other, which the function passes to it from its recursion on the levels. A call of the function in the loop is a call of that argument, so a theorem about the loop says what it takes the argument to compute, and the induction on the levels gives it.
- A [Do]() with an iterator is the [While]() the compiler writes for it: the end and the step of its range are locals it reads, and its counter is the last local it sets. The compiler keeps the iterator's symbol, which the `Do` localizes, in step with the counter, and the meaning reads the symbol as a local that each round sets from the counter. The counter's step is the machine's sum, so a `Do` whose range ends at the largest machine integer leaves after its last round, where the Wolfram Language's finishes: a theorem about a `Do` carries that the end and the step add up below $2^{63}$. A range over the elements of a list is not read, and a body that sets its iterator gives `"UnmodeledOperation"`.
- A vector of typed code, `"PackedArray"::["Integer64", 1]` or `"PackedArray"::["Real64", 1]`, is a `"PackedArray"[A, 1]`: a list whose length a machine integer holds, a subtype of the lists `{A}`, `a["list"]` its list. Its type is given with the function, <code>[Typed]()[*f*, {*types*} -> *result*]</code>, in the compiler's names or the environment's, since an argument `x_List` says none. [Length]() is `"arrayLength"`, which never leaves; a[[i]] is `"arrayPart"`, from 1, or below 0 from the end, and a part that is not there leaves with `Failure["PartRange", <||>]`; [Take]() is `"arrayTake"`, with the same leave for more than there is; [ConstantArray]() is `"arrayConstant"`, leaving with `Failure["Range", <||>]` for a negative length; [Total]() of machine integers is `"arrayTotal"`, the machine's sums from 0, left to right, leaving where one does. a[[i]] = v sets the local `a` to the array with the part set, `"arraySetPart"`, so a loop that sets parts carries the array in its state. A loop over the parts, `While[i <= Length[v], ...; i = i + 1]`, computes for every vector whose length and one more are machine integers: its counter passes the last part as `Length[v] + 1`, which leaves where the length is $2^{63} - 1$, so a theorem about such a loop has the condition `Length[v["list"]] + 1 < 2^63`. Whether an allocation fails depends on the machine, not on the values, and is not part of the meaning: the library proves that these operations leave by a part that is not there alone (`"arraySetPartLeave"`, `"arrayTakeLeave"`), that a part set keeps the length and Take gives the length asked for (`"arraySetPartLength"`, `"arrayTakeLength"`).
- A matrix of typed code, `"PackedArray"::["Integer64", 2]`, is made inside a function by [Partition]() of a vector and is never an argument or a result; it is a `"PackedArray"[A, 2]`, which keeps its columns, `m["columns"]`, and its rows, `m["rows"]`, each as long as the columns. Partition is `"matrixOfPartition"`, leaving with `Failure["Range", <||>]` for a count below 1; [Length]() is `"matrixLength"`, the rows, which never leaves; m[[i]] is `"matrixRow"`, a vector, and m[[i, j]] is `"matrixPart"`, each index counted as for a vector. Typed code has no arrays of a rank above 2, and a type of one is refused with a [Failure]() tagged `"UnmodeledType"` naming it.
- Typed code on machine reals is read in [TypeTheoryEnvironment]()`["MachineReals"]`, the rationals with the machine integers and the reals. <code>[TypeTheoryFormalize]()[*f*, "Machine"]</code> reads such code there by itself; an environment given as a value is taken as it is, and one without the reals gives a [Failure]() tagged `"NoMachineReals"`. An argument `x_Real` is a `"Real64"`, a rational that binary64 represents, and `x["rational"]` is its value. A sum, a difference and a product are `"real64Plus"`, `"real64Subtract"` and `"real64Times"` of the values: the result of the exact one, the machine real nearest it, ties to even. A quotient is the two steps the compiler writes for it, `"real64Reciprocal"` of the divisor and a product, as the Wolfram Language divides machine reals. A machine integer in an operation with a real is first made a real, `"real64OfInteger"`, which rounds past $2^{53}$. An order of reals is the rationals', a Boolean, and [Equal]() is `"real64EqualQ"`, within $2^{-46}$ of the larger; an order of a machine integer with a real leaves with `Failure["Range", <||>]` past $2^{53}$. [Round](), [Floor](), [Ceiling]() and [IntegerPart]() give a machine integer, `Round` half to even; [Abs](), [Minus](), [N]() and [Sqrt]() are read too. A real to an integer power, `x^n` of a constant or a machine integer *n*, is `"real64IntegerPower"`: the products Wolfram 15 rounds one by one, in the order of the exponent's bits from the top, and $1 / x^{-n}$ for a negative $n$.
- A real operation leaves where compiled code declines: `Failure["NotFinite", <||>]` for a result past the largest real or a division by 0., `Failure["Underflow", <||>]` for a product or a reciprocal whose result is not 0 and below $2^{-1022}$, `Failure["Domain", <||>]` for the square root of a negative number or `0.^0`, `Failure["Range", <||>]` for an exponent from $2^{31}$ in size, and `Failure["IntegerOverflow", <||>]` for a whole number from $9 \cdot 10^{18}$ on. A power is checked once, on its final value, as typed code checks it, so `10.^-400` leaves with `"Underflow"`, the reciprocal of a power past the largest real. These edges were run as compiled code against the evaluator on arm64 and on x86-64 (`scripts/machine_real_checks.wl`), with the same results.
- The rounding `"real64Result"`, the whole number below a rational and the square root are axioms with an `"Implementation"`: the Wolfram Language computes them, with <code>[NormalForm]()[*term*, "Implementations" -> True]</code>, and the kernel never does, so [TypeTheoryAxiomClosure]() of a theorem about real code names them. The specification of the rounding is a fourth axiom, the proposition `"real64ResultNearest"`: from $2^{1024} - 2^{970}$ on the leave, and below it a machine real that none is nearer than, the even one of two as near. `"real64PlusCommutativity"` and `"real64TimesCommutativity"` are theorems. `"real64NearestQ"` is the Boolean the kernel computes for a rational and a machine real $m \cdot 2^a / 2^b$, whether the real is the rounding of the rational, so that a value the Wolfram Language computed is one the kernel can check; `scripts/real64_nearest_grid.wl` holds it to the machine's own arithmetic. The model has no NaN and no infinity, since typed code leaves before it holds one, and it takes -0. for 0: a theorem states the equality of numbers.
- The compiled meaning needs one definition and the types of its arguments: `x_Integer` and `x_Real` say their own, and others are given with the function. It gives a [Failure]() tagged `"NoTypedEntry"` otherwise, saying to give the types, or where the compiler gives no typed entry, as for [Total]() of machine reals; `"TypedResult"` for a result given that is not the one the compiler finds, `"TypedArguments"` for a number of types other than the arguments', and `"TypedSignature"` for types not written {*types*} -> *result*. Typed code with a machine real in an environment without the reals gives `"NoMachineReals"`, a type other than the machine integers, the machine reals, the Booleans and their vectors `"UnmodeledType"`, a step the model does not have yet, as a loop in a branch of an [If](), `"UnmodeledOperation"`, and `"Meaning" -> "Compiled"` in an environment without the machine integers `"NoMachineIntegers"`.
- The option `"Meaning"` is `"Function"` for a mathematical reading (the default outside the machine environment), `"Compiled"` for the value of the compiled code, or `"Rules"` for a single rewrite of an expression. The first matching rule gives the result. A miss gives `"none"`. The rules need an environment that declares expressions and matches, such as the prelude. In `"Constructive"` the reading gives a [Failure]() tagged `"RulesEnvironment"`.
- In a long rule, the reading can bind a repeated symbol once and reuse its quoted value. The resulting definition still quotes every argument in place and leaves the right side unevaluated.
- The name of a rewrite identifies its table. The usual name `"DownValues[symbol]"` is for calls of the symbol. A property call like `polygon[v]["Vertices"]` can match `"SubValues[polygon]"`. A symbol on its own can match `"OwnValues[symbol]"` and a surrounding call can match `"UpValues[symbol]"`.
- For `"Meaning" -> "Rules"`, the `"NumberTheory"` environment decides [PrimeQ](), [PrimePowerQ](), [EvenQ]() and [OddQ]() on integer blanks. Each test applies to the absolute value of the integer. Without the corresponding decision the reading keeps an evaluator test.
- On an integer blank, [Positive](), [NonNegative](), [Negative]() and [NonPositive]() test the sign in the kernel. This also applies to a sequence of integer blanks. A pattern such as `x_?Positive` can match other expressions, so it uses [ExpressionEvaluate]().
- A rule can compare matched integers, integer literals and lengths of matched lists. The kernel tests these comparisons, chains of inequalities and combinations of comparisons with [And](), [Or]() and [Not](). A negated chain such as `! (a <= b < c)` keeps its evaluator test, since a symbolic middle expression can leave individual comparisons undecided. For example, `f[n_Integer, a_List] /; 0 < n <= Length[a]` checks whether $n$ is a valid positive position in $a$. A pure function such as `# < 2 &` can test an integer blank or each member of an integer sequence.
- A named test can recognize a pattern by returning `True` on the shapes it accepts and `False` on every other input. If all the shapes can be matched without [ExpressionEvaluate](), the kernel can check a rule with this test directly.
- Each rule gives one step of evaluation. [MatchSum]() tries the matches in rule order and [MatchFirst]() takes the first. [Length](), [ExpressionArguments]() and [MatchPart]() inspect a call. [SameQ]() tests its head and literal parts. A sequence tries each split, an [Orderless]() head each order, [MatchSum]() each alternative and [MatchQ]() each exception. A condition that needs evaluation compares [ExpressionEvaluate]() of the whole condition with `True`. The right side stays quoted, with the matched parts substituted for the pattern names. See [Patterns and Rewriting](tutorial/PatternsAndRewriting).
- The atoms of the rules are data of the type [Atoms](), which nothing declares, so the kernel computes every test but a condition or a pattern test, which only the Wolfram Language evaluates.
- [KeyValuePattern]() does not translate, as an [Association]() is an atom, and gives a [Failure]() tagged `"Untranslatable"`.
- A theory of [AxiomaticTheory](), named, as `"GroupAxioms"`, or with operators of its own, as `{"GroupAxioms", <|"Multiplication" -> mul, ...|>}`, is declared in three parts. Its domain is a type, named by the option `"Type"` or by the theory without `Axioms`, as `"Group"`. Each operator of <code>[AxiomaticTheory]()[*theory*, "OperatorArities"]</code> is declared under its own name, as [CircleTimes]() or `OverTilde[1]`: an element of the domain for arity 0, and otherwise a function of the domain, whose value is a proposition where the axioms apply the operator as one, as `"FieldAxioms"` apply the equivalence [Tilde](). Each axiom of <code>[AxiomaticTheory]()[*theory*, "AxiomsAssociation"]</code> is declared under its name, its formal variables bound over the domain.
- A name the environment already declares with the same type is left out: the theory formalized again in its environment gives no declarations, and a domain the environment declares is that type, so that `"Type" -> Integers` states the axioms of the integers. A name declared with another type gives a [Failure]() tagged `"DeclaredOtherwise"`, and a theory [AxiomaticTheory]() does not know one tagged `"UnknownTheory"`.
- An operator an axiom applies that the arities leave out, as [OverBar]() of `"LeftNearRingAxioms"`, is declared with the number of arguments it is applied to, and a formal variable an axiom leaves free is bound by a [ForAll]() around the axiom. Where the environment declares [Application](), as `"CombinatorAxioms"` do, `f \[Application] x` is that constant applied to *f* and *x*, and otherwise it is *f* applied to *x*.
- The result is a list of declarations, to extend an environment with: <code>[TypeTheoryEnvironment]()[*environment*, [TypeTheoryFormalize]()[*symbol*, *environment*]]</code>, or the default environment, and make the result the default, with <code>[SetTypeTheoryEnvironment]()[[TypeTheoryFormalize]()[*symbol*]]</code>.

## Basic Examples

A Wolfram Language function on integers translates, and elaboration types it:

```wl
square[x_Integer] := x^2 + 1;
TypeTheoryFormalize[square, "Integers"]
```

<!-- => {definition square := (x ∶ ℤ) ↦ x^2 + 1} -->

---

A function whose arguments are not typed by their patterns is typed by elaboration, here in the prelude:

```wl
twice[x_] := 2 x;
TypeTheoryFormalize[twice]
```

<!-- => {definition twice := x ↦ 2 x} -->

---

A function that does not translate, because [Framed]() has no signature, is an axiom that the Wolfram Language computes:

```wl
framed[x_] := Framed[x];
TypeTheoryFormalize[framed]
```

<!-- => {axiom framed : Expressions → Expressions} -->

The axiom's annotation says why:

```wl
Information[TypeTheoryEnvironment[TypeTheoryFormalize[framed]], "Annotations"]
```

<!-- => <|framed -> <|"NotRead" -> "Call", "Message" -> "It calls Framed, which has no meaning in the environment."|>|> -->

## Scope

A function formalized and added to the default environment:

```wl
twice[x_] := 2 x;
SetTypeTheoryEnvironment[TypeTheoryFormalize[twice]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Its type:

```wl
TypeTheoryType[twice]
```

<!-- => ℕ → ℕ -->

The kernel computes it:

```wl
WeakHeadNormalForm[TypeTheoryTerm[twice[21]]]
```

<!-- => 42 -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Make the integers the default:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

A function that calls another is formalized after it:

```wl
square[x_Integer] := x^2 + 1;
next[x_Integer] := square[x] + 1;
TypeTheoryFormalize[next]
```

<!-- => {definition square := (x ∶ ℤ) ↦ x^2 + 1, definition next := (x ∶ ℤ) ↦ square[x] + 1} -->

Extend the default with the declarations:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[next]]
```

<!-- => TypeTheoryEnvironment summary box: 379 constants -->

The function's type:

```wl
TypeTheoryType[next]
```

<!-- => ℤ → ℤ -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A function of strings is a definition over [Strings](). Make the constructive environment, which has no strings, the default:

```wl
SetTypeTheoryEnvironment["Constructive"]
```

<!-- => TypeTheoryEnvironment summary box: 159 constants -->

[Strings]() is declared with the function, and a string literal is a constant of it:

```wl
greeting[s_] := StringJoin["Hello, ", s];
TypeTheoryFormalize[greeting]
```

<!-- => {axiom Strings : Type, axiom StringJoin : Strings → Strings → Strings, axiom "Hello, " : Strings, definition greeting := s ↦ "Hello, " <> s} -->

Extend the default with the declarations:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[greeting]]
```

<!-- => TypeTheoryEnvironment summary box: 163 constants -->

The function's type:

```wl
TypeTheoryType[greeting]
```

<!-- => Strings → Strings -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The prelude has the strings already, and the literal is the string it is:

```wl
greeting[s_] := StringJoin["Hello, ", s];
TypeTheoryFormalize[greeting]
```

<!-- => {axiom StringJoin : Strings → Strings → Strings, definition greeting := s ↦ "Hello, " <> s} -->

---

A built-in with a precise signature is declared with it:

```wl
simplified[x_Integer] := Simplify[x + 1];
TypeTheoryFormalize[simplified, "Integers"]
```

<!-- => {axiom Simplify : ∀_{A∶Type u} A → A, definition simplified := (x ∶ ℤ) ↦ Simplify[x + 1]} -->

---

A built-in that takes any expression has a signature over [Expressions]():

```wl
derivative[y_, x_] := D[y, x];
TypeTheoryFormalize[derivative]
```

<!-- => {axiom D : Expressions → Expressions → Expressions, definition derivative := y x ↦ ∂_x y} -->

---

Structural recursion on a list is a definition by the recursor of lists, added here to the default environment:

```wl
size[{}] = 0;
size[{x_, rest___}] := 1 + size[{rest}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[size]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Its elements are of any type:

```wl
TypeTheoryType[size]
```

<!-- => ∀_{elementType∶Type u} {elementType} → ℕ -->

It computes:

```wl
WeakHeadNormalForm[TypeTheoryTerm[size[{4, 5, 6}]]]
```

<!-- => 3 -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A factorial is a definition by the recursor of the natural numbers, added here to the default environment:

```wl
fact[0] = 1;
fact[n_] := n fact[n - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[fact]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Its type:

```wl
TypeTheoryType[fact]
```

<!-- => ℕ → ℕ -->

The kernel computes it:

```wl
WeakHeadNormalForm[TypeTheoryTerm[fact[5]]]
```

<!-- => 120 -->

A factorial written with one definition, an [If]() on whether $n$ is 0, that remembers the values it computes, is the same recursion:

```wl
rememberedFactorial[n_Integer?NonNegative] := rememberedFactorial[n] = If[n == 0, 1, n rememberedFactorial[n - 1]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[rememberedFactorial]]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

```wl
WeakHeadNormalForm[TypeTheoryTerm[rememberedFactorial[6]]]
```

<!-- => 720 -->

The Fibonacci numbers, defined at 0 and 1 and from the two numbers before, are a recursion on the pairs of consecutive values:

```wl
fibonacciNumber[0] = 0;
fibonacciNumber[1] = 1;
fibonacciNumber[n_Integer /; n > 1] := fibonacciNumber[n - 1] + fibonacciNumber[n - 2];
SetTypeTheoryEnvironment[TypeTheoryFormalize[fibonacciNumber]]
```

<!-- => TypeTheoryEnvironment summary box: 281 constants -->

$F_{30}$, computed by the kernel:

```wl
NormalForm[TypeTheoryTerm[fibonacciNumber[30]]]
```

<!-- => 832040 -->

$F_{n+2} = F_{n+1} + F_n$ holds by definition:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[Typed[n, Naturals] |-> fibonacciNumber[n + 2]], TypeTheoryTerm[Typed[n, Naturals] |-> fibonacciNumber[n + 1] + fibonacciNumber[n]]]
```

<!-- => True -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A [Sum]() over a range of natural numbers is the recursion on its bound that adds the body at each step, here $\sum_{k=0}^{n} k^2$, added to the default environment:

```wl
squaresUpTo[n_Integer?NonNegative] := Sum[k^2, {k, 0, n}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[squaresUpTo]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The kernel computes $0^2 + 1^2 + 2^2 + 3^2$:

```wl
WeakHeadNormalForm[TypeTheoryTerm[squaresUpTo[3]]]
```

<!-- => 14 -->

A [Product]() starts from 1 and multiplies, so $\prod_{k=1}^{n} k$ is the factorial:

```wl
productUpTo[n_Integer?NonNegative] := Product[k, {k, n}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[productUpTo]]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

```wl
WeakHeadNormalForm[TypeTheoryTerm[productUpTo[5]]]
```

<!-- => 120 -->

A sum inside another, or over two iterators, is a recursion inside a recursion; the products $i j$ of the multiplication table up to 4 add up to $(1 + 2 + 3 + 4)^2 = 100$:

```wl
multiplicationTableTotal[n_Integer?NonNegative] := Sum[i j, {i, 1, n}, {j, 1, n}];
WeakHeadNormalForm[TypeTheoryTerm[multiplicationTableTotal[4], TypeTheoryEnvironment[TypeTheoryFormalize[multiplicationTableTotal]]]]
```

<!-- => 100 -->

A bound $n - 1$ of a natural number, where the natural numbers' subtraction would stop at 0, is the sum from 1 of the body at $k - 1$, the same terms:

```wl
sumBelowBound[n_Integer?NonNegative] := Sum[k, {k, 0, n - 1}];
WeakHeadNormalForm[TypeTheoryTerm[sumBelowBound[4], TypeTheoryEnvironment[TypeTheoryFormalize[sumBelowBound]]]]
```

<!-- => 6 -->

A bound that subtracts a variable is not read, since the subtraction of natural numbers stops at 0 and Wolfram's does not: the axiom's annotation says why:

```wl
sumBelowDifference[n_Integer?NonNegative, m_Integer?NonNegative] := Sum[k, {k, 0, n - m}];
Information[TypeTheoryEnvironment[TypeTheoryFormalize[sumBelowDifference]], "Annotations"]
```

<!-- => <|sumBelowDifference -> <|"NotRead" -> "Form", "Message" -> "Its body has a Sum whose bound is no natural number."|>|> -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A sum whose body can be negative is a sum of integers, here $\sum_{k=0}^{n} (-1)^k$, read in the integers:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

```wl
alternatingSum[n_Integer?NonNegative] := Sum[(-1)^k, {k, 0, n}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[alternatingSum]]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

Its values are integers:

```wl
TypeTheoryType[alternatingSum]
```

<!-- => ℕ → ℤ -->

A bound of the integers, which may be negative, is the recursion at $\max(n, 0)$, and below 0 the sum is empty, as Wolfram's is:

```wl
sumToInteger[n_Integer] := Sum[k, {k, 0, n}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[sumToInteger]]
```

<!-- => TypeTheoryEnvironment summary box: 379 constants -->

```wl
{WeakHeadNormalForm[TypeTheoryTerm[sumToInteger[-3]]], WeakHeadNormalForm[TypeTheoryTerm[sumToInteger[4]]]}
```

<!-- => {0, 10} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A difference of natural numbers that may be negative is read in the integers, as Wolfram computes it, since the natural numbers' subtraction stops at 0, where $3 - 5 = 0$. Make the integers the default:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

```wl
fiveAway[n_Integer?NonNegative] := If[n - 5 == 0, 0, 1];
TypeTheoryFormalize[fiveAway]
```

<!-- => {definition fiveAway := (n ∶ ℕ) ↦ If[n - 5 == 0, 0, 1]} -->

Its $n - 5$ is the integers' difference, shown as any other. Extend the default with it. At 3 its value is 1, as Wolfram's is:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[fiveAway]]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

```wl
NormalForm[TypeTheoryTerm[fiveAway[3]]]
```

<!-- => 1 -->

Where a condition says that the difference is not negative, it stays one of natural numbers, and so do the values:

```wl
naturalGap[x_Integer?NonNegative, y_Integer?NonNegative] := If[x <= y, y - x, x - y];
SetTypeTheoryEnvironment[TypeTheoryFormalize[naturalGap]]
```

<!-- => TypeTheoryEnvironment summary box: 379 constants -->

```wl
TypeTheoryType[naturalGap]
```

<!-- => ℕ → ℕ → ℕ -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

[AllTrue]() of a predicate over a [Range]() is the proposition that every number of the range has it, here that no $d$ with $2 \le d \le n - 1$ divides $n$, read in the integers:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

```wl
trialPrimeQ[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]];
TypeTheoryFormalize[trialPrimeQ]
```

<!-- => {definition trialPrimeQ := (n ∶ ℤ) ↦ (n > 1 ∧ ∀_{d∶ℤ} (2 ≤ d ∧ d ≤ n - 1) ⇒ Mod[n, d] ≠ 0)} -->

[AnyTrue]() is the proposition that some number of the range has it, and here a natural number, since the range and the predicate's other variable are. The variable of a pure function written with `#` is `rangeElement`:

```wl
perfectSquareQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], #^2 == n &];
TypeTheoryFormalize[perfectSquareQ]
```

<!-- => {definition perfectSquareQ := (n ∶ ℕ) ↦ ∃_{rangeElement∶ℕ} (0 ≤ rangeElement ∧ rangeElement ≤ n ∧ rangeElement^2 == n)} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Which positive integers have an odd part that is a product of distinct primes less than 7? Remove the full power of 2 before looking at the factors.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
primeBelowSeven[p_Integer?Positive] := p < 7;
smallOddFactors[n_Integer?Positive] := With[{m = n/2^IntegerExponent[n, 2]},
	m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && primeBelowSeven[First[#]] &]
];
SetTypeTheoryEnvironment[TypeTheoryFormalize[smallOddFactors]]
```

<!-- => TypeTheoryEnvironment summary box: 934 constants -->

The odd part of 8 is 1, the empty product. The factors of 15 are 3 and 5. The prime 3 occurs twice in 9, and 7 fails the strict bound.

```wl
TypeTheoryProof[smallOddFactors[8] && smallOddFactors[15] && ! smallOddFactors[9] && ! smallOddFactors[7], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A descending range starts at its first argument. With a step of $-2$ the values here are $5, 3, 1, -1, \ldots$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
visitsNegativeOne[n_Integer] := AnyTrue[Range[5, n, -2], # == -1 &];
SetTypeTheoryEnvironment[TypeTheoryFormalize[visitsNegativeOne]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

A lower limit of $-2$ includes $-1$. A limit of $0$ stops the range at $1$, and a limit of $6$ leaves the range empty.

```wl
TypeTheoryProof[visitsNegativeOne[-2] && ! visitsNegativeOne[0] && ! visitsNegativeOne[6], {"Decide"}]
```

<!-- => Proof complete -->

Set the prelude back as the default.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

An argument passed on unchanged in the recursive call is an argument outside the recursion. The function, added to the default environment:

```wl
power[x_, 0] = 1;
power[x_, n_] := x power[x, n - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[power]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Its type:

```wl
TypeTheoryType[power]
```

<!-- => ℕ → ℕ → ℕ -->

The kernel computes it:

```wl
WeakHeadNormalForm[TypeTheoryTerm[power[2, 10]]]
```

<!-- => 1024 -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

An argument that the recursive call changes, as $k - 1$ in Pascal's rule $\binom{n + 1}{k} = \binom{n}{k - 1} + \binom{n}{k}$, makes the recursion's value at each $n$ a function of that argument. Its pattern `k_Integer` needs the integers, so first make their environment the default:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

Pascal's rule, added to the default environment:

```wl
pascalBinomial[0, k_Integer] := If[k == 0, 1, 0];
pascalBinomial[n_Integer, k_Integer] /; n > 0 := pascalBinomial[n - 1, k - 1] + pascalBinomial[n - 1, k];
SetTypeTheoryEnvironment[TypeTheoryFormalize[pascalBinomial]]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

Its type, read from its case at 0 as a function of $k$:

```wl
TypeTheoryType[pascalBinomial]
```

<!-- => ℕ → ℤ → ℕ -->

$\binom{6}{2}$, computed by the kernel:

```wl
NormalForm[TypeTheoryTerm[pascalBinomial[6, 2]]]
```

<!-- => 15 -->

Pascal's rule holds by definition:

```wl
DefinitionallyEqualQ[TypeTheoryTerm[Function[{Typed[n, Naturals], Typed[k, Integers]}, pascalBinomial[n + 1, k]]], TypeTheoryTerm[Function[{Typed[n, Naturals], Typed[k, Integers]}, pascalBinomial[n, k - 1] + pascalBinomial[n, k]]]]
```

<!-- => True -->

Written as it commonly is, with literal arguments 0 and no heads, Pascal's rule is the same recursion, its case `b[n_, 0]` the condition $k = 0$ at every $n$ and $k$ an integer:

```wl
textbookPascal[n_, 0] := 1;
textbookPascal[0, k_] := 0;
textbookPascal[n_, k_] := textbookPascal[n - 1, k - 1] + textbookPascal[n - 1, k];
SetTypeTheoryEnvironment[TypeTheoryFormalize[textbookPascal]]
```

<!-- => TypeTheoryEnvironment summary box: 379 constants -->

```wl
TypeTheoryType[textbookPascal]
```

<!-- => ℕ → ℤ → ℕ -->

$\binom{7}{3}$:

```wl
NormalForm[TypeTheoryTerm[textbookPascal[7, 3]]]
```

<!-- => 35 -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A predicate can recognize an expression by its head and arguments. The pattern below accepts a pair with an integer first argument. The final rule rejects every other expression.

```wl
markedPairQ[markedPair[_Integer, _]] := True;
markedPairQ[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[markedPairQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

The head agrees in both calls. Only the first pair has an integer in the required position.

```wl
{NormalForm[TypeTheoryTerm[DecideProposition[markedPairQ[Unevaluated[markedPair[1, a]]]]]],
 NormalForm[TypeTheoryTerm[DecideProposition[markedPairQ[Unevaluated[markedPair["one", a]]]]]]}
```

<!-- => {true, false} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The first $n$ squares starting at zero have indices 0 through $n-1$. The recursion makes the list of indices by prepending the current index to the list starting one place later. At $n=0$ it returns the empty list.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
initialSquares[n_Integer?NonNegative] := Table[k^2, {k, 0, n - 1}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[initialSquares]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
{NormalForm[TypeTheoryTerm[initialSquares[0]]], NormalForm[TypeTheoryTerm[initialSquares[4]]]}
```

<!-- => {{} ∶ {ℕ}, {0, 1, 4, 9}} -->

In a table starting at zero, $k-1$ can be negative. The subtraction therefore takes place in the integers even when its square is the only result needed.

```wl
shiftedSquares[n_Integer?NonNegative] := Table[(k - 1)^2, {k, 0, n}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[shiftedSquares]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
TypeTheoryProof[shiftedSquares[4] == Typed[{1, 0, 1, 4, 9}, {Integers}], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Count the edges of a [TuranGraph]() without constructing the graph. Divide the number of vertices by the number of parts, $n=kq+s$. Each part has $q$ vertices and $s$ parts have one extra. Subtract the $k\binom{q}{2} + sq$ pairs in the same part from the total number of pairs. For $r=3$ there are two parts, so five vertices give $2\cdot3=6$ edges.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
cliqueBound[n_Integer?Positive, r_Integer] /; r >= 2 := EdgeCount[TuranGraph[n, r - 1]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[cliqueBound]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[cliqueBound[5, 3] == 6 && cliqueBound[3, 5] == 3, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Use the number theory environment to work with lists of integers.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

A function can look up a value in a fixed table. Here only lengths 1 and 3 have a stored list of steps. The [KeyExistsQ]() condition restricts the argument to those two keys.

```wl
walkTable = <|1 -> {1}, 3 -> {1, -1, 1}|>;
storedSteps[n_Integer?Positive] /; KeyExistsQ[walkTable, n] := walkTable[n];
SetTypeTheoryEnvironment[TypeTheoryFormalize[storedSteps]]
```

<!-- => TypeTheoryEnvironment summary box -->

The two entries have the same type. The step $-1$ makes both entries lists of integers.

```wl
TypeTheoryProof[storedSteps[1] == {1} && storedSteps[3] == {1, -1, 1}, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete -->

The argument 2 lies between the keys. It fails the condition on the argument type.

```wl
TypeTheoryType[TypeTheoryTerm[storedSteps[2]]]
```

<!-- => Failure["TypeMismatch", ...] -->

A one-argument definition can pass its argument twice to the two-argument definition of the same function. Specify the domain and choose the one-argument form.

```wl
pairSums[v_List] := pairSums[v, v];
pairSums[v_List, w_List] := Union[Flatten[Outer[Plus, v, w]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[pairSums, "Type" -> {Integers} -> {Integers}, "Arity" -> 1]]
```

<!-- => TypeTheoryEnvironment summary box -->

The same entry can occur twice in a sum. The two copies of $1$ in the input give just one copy of $2$ in the result.

```wl
TypeTheoryProof[pairSums[{1, -2, 1}] == {-4, -1, 2}, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Find the length of the repeating block in a rational expansion. Remove the factors of the denominator that divide the base. If the denominator left over is 1, the expansion terminates.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
expansionPeriod[x_Rational | x_Integer, b_Integer] /; b >= 2 := With[
    {c = FixedPoint[#/GCD[#, b] &, Denominator[x]]},
    If[c === 1, 0, MultiplicativeOrder[b, c]]
];
SetTypeTheoryEnvironment[TypeTheoryFormalize[expansionPeriod]]
```

<!-- => TypeTheoryEnvironment summary box -->

In base 10, $1/8$ terminates and $1/27$ repeats the three digits 037. In base 3, $1/27$ terminates.

```wl
TypeTheoryProof[expansionPeriod[1/8, 10] == 0 && expansionPeriod[1/27, 10] == 3 && expansionPeriod[1/27, 3] == 0, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Look up the bounds for a pair of positive integers in either order. The table stores the smaller argument first.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
edgeLimits = <|{2, 4} -> {3, 6}, {3, 5} -> {5, 8}|>;
edgeBounds[x_Integer?Positive, y_Integer?Positive] := With[{key = Sort[{x, y}]},
    Which[KeyExistsQ[edgeLimits, key], edgeLimits[key], True, {First[key], Last[key]}]
];
SetTypeTheoryEnvironment[TypeTheoryFormalize[edgeBounds]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

For $(4,2)$ the key is $(2,4)$. For $(4,1)$ the table has no entry, so the final branch of [Which]() returns the sorted pair.

```wl
TypeTheoryProof[edgeBounds[4, 2] == {3, 6} && edgeBounds[4, 1] == {1, 4}, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Compare two lists at the first position where they differ. If they agree up to the end of one list, place the longer list first. The result is 1 when the first list precedes the second, −1 for the reverse order and 0 for equal lists.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
integerWordQ[s_List] := VectorQ[s, IntegerQ];
integerWordQ[_] := False;
extensionOrder[s_?integerWordQ, t_?integerWordQ] :=
    With[{i = SelectFirst[Range[Min[Length[s], Length[t]]], s[[#]] =!= t[[#]] &, None]},
        Which[
            i =!= None, If[s[[i]] < t[[i]], 1, -1],
            Length[s] > Length[t], 1,
            Length[s] < Length[t], -1,
            True, 0
        ]
    ];
SetTypeTheoryEnvironment[TypeTheoryFormalize[extensionOrder]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[
    extensionOrder[{2, 1}, {2}] == 1 && extensionOrder[{2, 1}, {2, -1}] == -1,
    {"Decide"}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Check that the entries of a list are its positions numbered from zero.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
positionLabelsQ[v : {___Integer}] := v === Range[0, Length[v] - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[positionLabelsQ]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

The empty list has no positions. A nonempty list must start at zero and end at its length less one.

```wl
TypeTheoryProof[positionLabelsQ[{}] && positionLabelsQ[{0, 1, 2}] && ! positionLabelsQ[{1, 2}], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Fix a word of length $n$ on $q$ letters. Exactly $\sum_{i=0}^t \binom{n}{i}(q-1)^i$ words differ from it in at most $t$ positions. Use this count as the denominator of two bounds. The condition $q \ge 2$ ensures that even the initial power has a positive base.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
ballVolume[n_, radius_, q_] := Sum[Binomial[n, i] (q - 1)^i, {i, 0, radius}];
packingBound[n_Integer, d_Integer, q_Integer : 2] :=
    Floor[q^n/ballVolume[n, Floor[(d - 1)/2], q]] /; n >= 1 && d >= 1 && q >= 2;
coveringBound[n_Integer, d_Integer, q_Integer : 2] :=
    Ceiling[q^n/ballVolume[n, d - 1, q]] /; n >= 1 && d >= 1 && q >= 2;
SetTypeTheoryEnvironment[Join[TypeTheoryFormalize[packingBound], TypeTheoryFormalize[coveringBound]]]
```

<!-- => TypeTheoryEnvironment summary box: 934 constants -->

```wl
TypeTheoryProof[packingBound[7, 3, 2] == 16 && coveringBound[7, 3, 2] == 5, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The next product runs over distinct prime divisors. At $n=1$ the product is empty and has value 1.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
distinctPrimes[1] = {};
distinctPrimes[n_] := First /@ FactorInteger[n];
primeProduct[n_] := n Times @@ ((1 + 1/# &) /@ distinctPrimes[n]);
weightedBound[k_Integer?Positive, n_Integer?Positive] := Floor[k primeProduct[n]/12];
SetTypeTheoryEnvironment[TypeTheoryFormalize[weightedBound]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[weightedBound[12, 1] == 1 && weightedBound[4, 6] == 4, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Which remainders occur in long division? In base $b$, a remainder $r$ gives the next remainder $b r \bmod q$ when dividing by $q$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

Count the digits before the repeating part and the digits in one period. The first count uses the primes shared by the reduced denominator and the base. The period comes from the order of the base after removing those primes.

```wl
primeDivisors[1] = {};
primeDivisors[n_Integer?Positive] := First /@ FactorInteger[n];
initialDigits[q_Integer, b_Integer] := Max[0, Ceiling[IntegerExponent[q, #]/IntegerExponent[b, #]] & /@ primeDivisors[GCD[q, b]]];
cycleSize[x_Rational | x_Integer, b_Integer] /; b >= 2 := With[{c = FixedPoint[#/GCD[#, b] &, Denominator[x]]},
    If[c === 1, 0, MultiplicativeOrder[b, c]]
];
divisionSteps[p_Integer?NonNegative, q_Integer?Positive, b_Integer] /; b >= 2 := With[{reduced = Denominator[p/q]},
    NestList[Mod[b #, q] &, Mod[p, q], initialDigits[reduced, b] + cycleSize[p/q, b]]
];
SetTypeTheoryEnvironment[TypeTheoryFormalize[divisionSteps]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

Dividing $1$ by $4$ in base ten ends at zero. Dividing $1$ by $6$ reaches $4$ twice.

```wl
TypeTheoryProof[
    divisionSteps[1, 4, 10] == {1, 2, 0} && divisionSteps[1, 6, 10] == {1, 4, 4},
    {"Decide"}
]
```

<!-- => TypeTheoryProof summary box: Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Test the lengths of the runs of zeroes in the binary digits of $n$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
evenZeroRuns[n_Integer?NonNegative] := Boole[AllTrue[
    Cases[Split[IntegerDigits[n, 2]], run : {0 ..} :> Length[run]], EvenQ]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[evenZeroRuns]]
```

<!-- => TypeTheoryEnvironment summary box -->

The binary expansion of 9 is $1001$. Doubling it appends a single zero, so 18 fails the test.

```wl
{NormalForm[TypeTheoryTerm[evenZeroRuns[9]]], NormalForm[TypeTheoryTerm[evenZeroRuns[18]]]}
```

<!-- => {1, 0} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Test whether distinct integers miss at least one residue class modulo every prime. It suffices to check primes no larger than the length of the list. A list of length $k$ can cover at most $k$ classes.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
missesResidues[v : {__Integer}] /; DuplicateFreeQ[v] :=
    AllTrue[Prime[Range[PrimePi[Length[v]]]], Length[Union[Mod[v, #]]] < # &];
missesResidues[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[missesResidues]]
```

<!-- => TypeTheoryEnvironment summary box -->

The list $\{0,2,6\}$ misses a class modulo 2 and a class modulo 3. Replacing 6 by 4 covers all three classes modulo 3. Repeating an entry fails the guard.

```wl
TypeTheoryProof[missesResidues[{0, 2, 6}] && ! missesResidues[{0, 2, 4}] && ! missesResidues[{1, 1}], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A word of integers can include negative entries. Its Hamming weight counts all entries other than zero. [Unitize]() replaces each of them by 1.

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
nonzeroLetterCount[word : {___Integer}] := Total[Unitize[word]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[nonzeroLetterCount]]
```

<!-- => TypeTheoryEnvironment summary box -->

The empty word and a word with two nonzero entries give different weights.

```wl
{NormalForm[TypeTheoryTerm[nonzeroLetterCount[{}]]], NormalForm[TypeTheoryTerm[nonzeroLetterCount[{0, -3, 0, 7}]]]}
```

<!-- => {0, 2} -->

A list with at least one entry has a minimum and a maximum. Their difference is the spread of the entries.

```wl
entrySpread[v : {__Integer}] := Max[v] - Min[v];
SetTypeTheoryEnvironment[TypeTheoryFormalize[entrySpread]]
```

<!-- => TypeTheoryEnvironment summary box -->

The largest entry of this list is $-2$ and the smallest is $-5$.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[entrySpread[{-4, -2, -5}] == 3]]]
```

<!-- => "true" -->

An empty list does not belong to the domain.

```wl
TypeTheoryType[entrySpread[{}]]
```

<!-- => Failure["TypeMismatch", ...] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The periodic function used in a Dedekind sum is zero at integers. Elsewhere it measures the signed distance from the midpoint of the unit interval containing its argument. For $d=4$ and $m=6$, the term with $k=3$ vanishes because $3 \cdot 4/6$ is an integer.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
periodicOffset[x_] := If[IntegerQ[x], 0, x - Floor[x] - 1/2];
periodicProducts[d_Integer, m_Integer?Positive] :=
    Sum[periodicOffset[k/m] periodicOffset[k d/m], {k, 1, m - 1}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[periodicProducts]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[periodicProducts[-1, 3] == -1/18 && periodicProducts[4, 6] == -1/18, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

[CoprimeQ]() makes the modular inverse in this table well-defined. The second argument has a type that depends on the first. Its elements are integers coprime to $p$. For each index $i$, reduce $-i^2 r$ modulo $p$ before dividing by $p$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
inverseResidues[p_Integer?Positive, q_Integer] /; CoprimeQ[p, q] :=
    With[{r = PowerMod[q, -1, p]}, Table[Mod[-i^2 r/p, 1], {i, 0, Floor[p/2]}]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[inverseResidues]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[ForAll[{Typed[q, Subtype[Typed[x, Integers] |-> GCD[5, x] == 1]]},
    Length[inverseResidues[5, q]] == 3], {"Introduce", "Reflexivity"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

For rational coordinates $x_1,\ldots,x_n$, let $d$ be the least common multiple of the denominators. The height is the largest of $d$ and the absolute values $|d x_i|$. Including $d$ gives $1/5$ height $5$. The scalar clause calls the list clause on one coordinate. Use the scalar type here.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
rationalEntryQ[x_] := MatchQ[x, _Integer | _Rational];
scaledHeight[v : {__?rationalEntryQ}] :=
    With[{d = LCM @@ (Denominator /@ v)}, Max[Abs /@ Append[d v, d]]];
scaledHeight[x_?rationalEntryQ] := scaledHeight[{x}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[scaledHeight, "Type" -> Rationals -> Integers]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[scaledHeight[-1/5] == 5 && scaledHeight[0] == 1, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A probability vector must have nonnegative entries that add to one. Restrict its type to nonempty lists of rational numbers so that [Min]() always has a value. The second list below adds to one but has a negative entry.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
fractionalMass[v : {__?NumericQ}] := TrueQ[Min[v] >= 0 && Total[v] == 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[fractionalMass,
    "Type" -> Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> TypeUniverse[0]]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[fractionalMass[{0, 1}] && ! fractionalMass[{-1, 2}], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Two words of signs form a complementary pair when their correlations cancel at every nonzero shift. At shift $j$ each word of length $n$ contributes $n-j$ products. A product is $1$ when the letters agree and $-1$ otherwise. Thus the words need $n-j$ agreements between them. The same count works for bits after converting them to signs.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
binaryWordQ[v_List] := v =!= {} && (MatchQ[v, {(0 | 1) ..}] || MatchQ[v, {(1 | -1) ..}]);
binaryWordQ[_] := False;
wordSigns[v_List] := If[FreeQ[v, 0], v, (-1)^v];
overlaps[v_List] := With[{n = Length[v]},
    Table[Take[v, n - j] . Drop[v, j], {j, 1, n - 1}]];
oppositeOverlapsQ[a_List?binaryWordQ, b_List?binaryWordQ] /; Length[a] == Length[b] :=
    AllTrue[overlaps[wordSigns[a]] + overlaps[wordSigns[b]], # == 0 &];
oppositeOverlapsQ[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[oppositeOverlapsQ]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[oppositeOverlapsQ[{0, 0}, {0, 1}] &&
    ! oppositeOverlapsQ[{1, -1}, {1, -1}], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A codeword of length $n$ uses a fraction $2^{-n}$ of a binary code tree. The lengths satisfy the Kraft inequality when all are nonnegative and their fractions add up to at most one. A fixed alphabet size greater than two works in the same way.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
lengthsFit[v_List] := TrueQ[VectorQ[v, (IntegerQ[#] && # >= 0) &] && Total[2^(-v)] <= 1];
lengthsFit[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[lengthsFit]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[lengthsFit[{1, 2, 2}] && ! lengthsFit[{1, 1, 1}], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Three rational points determine three squared distances $u$, $v$ and $w$. The middle point lies on the segment between the endpoints when $\sqrt{u}+\sqrt{v}=\sqrt{w}$, with $w$ the squared distance between the endpoints. The reading checks that $w-u-v$ is nonnegative and its square is $4 u v$. Both tests use rational arithmetic.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
onInterval[a : {__?NumericQ}, b : {__?NumericQ}, c : {__?NumericQ}] /;
    Length[a] === Length[b] && Length[b] === Length[c] :=
    If[a === c, b === a, TrueQ[RegionMember[Line[{a, c}], b]]];
onInterval[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[onInterval,
    "Type" -> {Rationals} -> {Rationals} -> {Rationals} -> TypeUniverse[0]]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[onInterval[{0}, {1/2}, {1}] && ! onInterval[{0}, {2}, {1}], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

For a nonzero fraction the exponent of a prime in the numerator minus its exponent in the denominator gives the valuation. Specify both domains to exclude zero and composite bases.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
orderAtPrime[0, p_Integer?PrimeQ] := Infinity;
orderAtPrime[n_Integer, p_Integer?PrimeQ] := IntegerExponent[n, p];
orderAtPrime[q_Rational, p_Integer?PrimeQ] :=
    IntegerExponent[Numerator[q], p] - IntegerExponent[Denominator[q], p];
SetTypeTheoryEnvironment[TypeTheoryFormalize[orderAtPrime,
    "Type" -> Subtype[Typed[r, Rationals] |-> r != 0] ->
        Subtype[Typed[p, Naturals] |-> PrimeQ[p]] -> Integers]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[orderAtPrime[45/7, 3] == 2 && orderAtPrime[2/9, 3] == -2, {"Decide"}]
```

<!-- => Proof complete -->

Removing the power of $p$ leaves a fraction with numerator and denominator prime to $p$. Modulo a power of $p$, its inverse is the denominator times the modular inverse of the numerator.

```wl
hasExactValue[x_] := IntegerQ[x] || MatchQ[x, _Rational];
nonzeroExactValue[x_] := hasExactValue[x] && x != 0;
unitInverseModulo[x_?nonzeroExactValue, q_Integer /; q >= 2 && PrimePowerQ[q]] :=
    With[{p = First[First[FactorInteger[q]]]},
        With[{u = x/p^orderAtPrime[x, p]},
            Mod[PowerMod[Numerator[u], -1, q] Denominator[u], q]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[unitInverseModulo,
    "Type" -> Subtype[Typed[r, Rationals] |-> r != 0] ->
        Subtype[Typed[m, Naturals] |-> m >= 2 && PrimePowerQ[m]] -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box: 934 constants -->

```wl
TypeTheoryProof[unitInverseModulo[6, 9] == 5 && unitInverseModulo[-6/5, 9] == 2, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The squares modulo a positive integer $m$ are already represented by the integers from 0 through $\lfloor m/2\rfloor$. The remaining integers give the same residues by symmetry.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
squareClasses[m_Integer?Positive] := Union[PowerMod[Range[0, m/2], 2, m]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[squareClasses]]
```

<!-- => TypeTheoryEnvironment summary box -->

The reading checks each candidate in increasing order and includes it once. At modulus 1 the only residue is 0.

```wl
{NormalForm[TypeTheoryTerm[squareClasses[8]]], NormalForm[TypeTheoryTerm[squareClasses[1]]]}
```

<!-- => {{0, 1, 4}, {0}} -->

Use [MemberQ]() on the computed list to test a signed integer.

```wl
hasSquareRootQ[a_Integer, m_Integer?Positive] := MemberQ[squareClasses[m], Mod[a, m]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[hasSquareRootQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

The integer $-1$ is a square modulo 5 and has no square root modulo 3.

```wl
TypeTheoryProof[hasSquareRootQ[-1, 5] && ! hasSquareRootQ[-1, 3], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The integer $d/4$ can be tested for squarefreeness when 4 divides $d$. In a conjunction, the divisibility test comes before the quotient.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
quarterSquareFreeQ[d_Integer] := Mod[d, 4] == 0 && SquareFreeQ[d/4];
SetTypeTheoryEnvironment[TypeTheoryFormalize[quarterSquareFreeQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

The quotient $-3$ is squarefree. The number 6 fails the divisibility test, and the quotient of 16 by 4 has a square factor.

```wl
Map[Function[d, NormalForm[TypeTheoryTerm[DecideProposition[quarterSquareFreeQ[d]]]]], {-12, 6, 16}]
```

<!-- => {"true", "false", "false"} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A divisor $d$ of $n$ is unitary when $d$ and $n/d$ are coprime. A biunitary divisor is one for which 1 is the only common unitary divisor of $d$ and $n/d$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
unitaryFactors[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
biunitaryFactors[n_Integer?Positive] := Select[Divisors[n],
    Max[Intersection[unitaryFactors[#], unitaryFactors[n/#]]] === 1 &];
SetTypeTheoryEnvironment[TypeTheoryFormalize[biunitaryFactors]]
```

<!-- => TypeTheoryEnvironment summary box -->

Both arguments of `unitaryFactors` are positive at each selected divisor. The reader recognizes the two lists from the definition of `unitaryFactors`, so it can compare their common divisors as natural numbers. At $n=12$, the divisors 2 and 6 are excluded because they share the unitary divisor 2.

```wl
NormalForm[TypeTheoryTerm[biunitaryFactors[12]]]
```

<!-- => {1, 3, 4, 12} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Iterate the sum of proper divisors. Each step takes a positive integer. Stop as soon as the list ends in zero or contains a repeated value. The definition also accepts an infinite step limit. Restrict it to a finite number of steps for the recursion.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
properDivisorStep[n_Integer?Positive] := DivisorSigma[1, n] - n;
properDivisorWalk[n_Integer?Positive, k : (_Integer?NonNegative | Infinity)] :=
    NestWhileList[properDivisorStep, n, (Last[{##}] =!= 0 && UnsameQ[##]) &, All, k];
SetTypeTheoryEnvironment[TypeTheoryFormalize[properDivisorWalk,
    "Type" -> Subtype[Typed[u, Naturals] |-> u > 0] -> Naturals -> {Naturals}]]
```

<!-- => TypeTheoryEnvironment summary box -->

Starting at 8 the list reaches zero. Starting at 6 the first step repeats the initial value. Starting at 12 the limit of three steps stops the calculation.

```wl
TypeTheoryProof[properDivisorWalk[8, 4] == {8, 7, 1, 0} && properDivisorWalk[6, 5] == {6, 6} && properDivisorWalk[12, 3] == {12, 16, 15, 9}, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Can distinct proper divisors of a positive integer sum to the integer itself? At 4 the only proper divisors are 1 and 2. At 12 one can use $2+4+6$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
divisorSubsetQ[n_Integer?Positive] := MemberQ[Fold[Union[#1, Select[#1 + #2, # <= n &]] &, {0}, Most[Divisors[n]]], n];
SetTypeTheoryEnvironment[TypeTheoryFormalize[divisorSubsetQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

Decide whether each number belongs to the final set of sums.

```wl
{NormalForm[TypeTheoryTerm[DecideProposition[divisorSubsetQ[4]]]], NormalForm[TypeTheoryTerm[DecideProposition[divisorSubsetQ[12]]]]}
```

<!-- => {false, true} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

For Dedekind's psi function, multiply $n$ by $1+1/p$ for each distinct prime factor $p$. At $n=12$ the factors are 2 and 3. A separate rule gives the value at 1.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
primeFactorProduct[1] := 1;
primeFactorProduct[n_Integer?Positive] := n Times @@ ((1 + 1/#) & /@ (First /@ FactorInteger[n]));
SetTypeTheoryEnvironment[TypeTheoryFormalize[primeFactorProduct]]
```

<!-- => TypeTheoryEnvironment summary box -->

The empty product is 1. At 12 the two factors multiply the argument by 2.

```wl
{NormalForm[TypeTheoryTerm[primeFactorProduct[1]]], NormalForm[TypeTheoryTerm[primeFactorProduct[12]]]}
```

<!-- => {1, 24} -->

A Ramanujan sum involves only the common divisors of two integers. A positive first argument makes this a finite sum even when the second argument is zero.

```wl
sumOverCommonDivisors[q_Integer?Positive, n_Integer] := Sum[d MoebiusMu[q/d], {d, Divisors[GCD[n, q]]}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[sumOverCommonDivisors]]
```

<!-- => TypeTheoryEnvironment summary box -->

The common divisors of 4 and 2 are 1 and 2. Every divisor of 3 also divides 0.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[sumOverCommonDivisors[4, 2] == -2 && sumOverCommonDivisors[3, 0] == 2]]]
```

<!-- => "true" -->

Jordan's totient counts the ordered $k$-tuples of residues whose entries together with $n$ have greatest common divisor 1. Restrict its first argument to natural numbers. With $k=2$ and $n=12$, the product gives $12^2(1-1/4)(1-1/9)=96$.

```wl
totientOfOrder[k_, 1] := 1;
totientOfOrder[k_, n_Integer?Positive] := n^k Times @@ ((1 - #^(-k)) & /@ (First /@ FactorInteger[n]));
SetTypeTheoryEnvironment[TypeTheoryFormalize[totientOfOrder,
    "Type" -> Naturals -> Subtype[Typed[u, Naturals] |-> u > 0] -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box -->

Evaluate the clause for 1 and the count of coprime pairs modulo 12.

```wl
{NormalForm[TypeTheoryTerm[totientOfOrder[0, 1]]], NormalForm[TypeTheoryTerm[totientOfOrder[2, 12]]]}
```

<!-- => {1, 96} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A test on the second argument restricts the digit base to integers at least two. The binary digits of $13$ are $1,1,0,1$. [IntegerDigits]() uses the same digits for $-13$.

```wl
digitRadixQ[b_] := IntegerQ[b] && b >= 2;
sumInRadix[n_Integer, b_?digitRadixQ] := Total[IntegerDigits[n, b]];
NormalForm[TypeTheoryTerm[sumInRadix[-13, 2], TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[sumInRadix, "NumberTheory"]]]]
```

<!-- => 3 -->

---

Does repeatedly summing the squares of the digits reach 1? In base 10, $13$ goes to $10$ and then to $1$. In base 3, $2$ alternates with $4$, whose digits are $1,1$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
reachesOneQ[n_Integer?NonNegative, b_Integer /; b >= 2] :=
    MemberQ[NestWhileList[Total[IntegerDigits[#, b]^2] &, n, UnsameQ, All], 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[reachesOneQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

Test both orbits in the kernel.

```wl
{NormalForm[TypeTheoryTerm[DecideProposition[reachesOneQ[13, 10]]]],
 NormalForm[TypeTheoryTerm[DecideProposition[reachesOneQ[2, 3]]]]}
```

<!-- => {true, false} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

Euclid's algorithm calls itself on $(b, a \bmod b)$, which is no structural recursion. Its second argument decreases at every call, $a \bmod b < b$ where $b \ne 0$, which the number theory environment proves. Make it the default:

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

The recursion is read through fuel: a recursion on a natural number taken at $b + 1$, enough steps since each call lowers $b$:

```wl
euclideanGCD[a_, 0] := a;
euclideanGCD[a_, b_] := euclideanGCD[b, Mod[a, b]];
TypeTheoryFormalize[euclideanGCD]
```

<!-- => {definition euclideanGCD := (a ∶ ℕ) (b ∶ ℕ) ↦ ℕ-recursor[..., (a ∶ ℕ) (b ∶ ℕ) ↦ a, ... ↦ ((a ∶ ℕ) (b ∶ ℕ) ↦ If[b == 0, a, recursionResult[b, Mod[a, b]]]), b + 1][a, b]} -->

Extend the default with the definition:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[euclideanGCD]]
```

<!-- => TypeTheoryEnvironment summary box -->

The decreasing argument, and the first argument it depends on, are natural numbers:

```wl
TypeTheoryType[euclideanGCD]
```

<!-- => ℕ → ℕ → ℕ -->

The definition computes $\gcd(84, 36)$ as Wolfram does:

```wl
NormalForm[TypeTheoryTerm[euclideanGCD[84, 36]]]
```

<!-- => 12 -->

[Factorial]() of the environment is a function of natural numbers, as Wolfram's factorial of a negative integer is no integer. A function of `x_Integer` that calls it is no definition, since Wolfram calls it with any integer and the body takes only natural numbers; the axiom's annotation says how to write one:

```wl
factorialArgument[x_Integer] := x!;
Information[TypeTheoryEnvironment[TypeTheoryFormalize[factorialArgument]], "Annotations"]
```

<!-- => <|factorialArgument -> <|"NotRead" -> "Type", "Message" -> "x is an integer (x_Integer), and the body takes it as a natural number: write x_Integer?NonNegative, or give "Type" -> NonNegativeIntegers -> NonNegativeIntegers."|>|> -->

With the pattern test [NonNegative](), the argument is a natural number, and the function a definition:

```wl
naturalFactorial[x_Integer?NonNegative] := x!;
TypeTheoryFormalize[naturalFactorial]
```

<!-- => {definition naturalFactorial := (x ∶ ℕ) ↦ x!} -->

A condition before the call that bounds the argument below by a natural number makes it one there. The call takes its natural part, the first of its normal pair, which is the argument itself where $n \ge 0$, and the function is a definition of the integers:

```wl
smallFactorialQ[n_Integer] := n >= 0 && n! < 100;
TypeTheoryFormalize[smallFactorialQ]
```

<!-- => {definition smallFactorialQ := (n ∶ ℤ) ↦ (n ≥ 0 ∧ integerNormalPair[n]〚1〛! < 100)} -->

Extend the default with the definition:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[smallFactorialQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

It is false at a negative integer, as Wolfram's is, and true where the factorial is below 100:

```wl
Map[Function[n, NormalForm[TypeTheoryTerm[DecideProposition[smallFactorialQ[n]]]]], {-7, 4, 5}]
```

<!-- => {false, true, false} -->

A condition can also guard a computed value. The sum of the proper divisors of 1 is 0. Check that the sum is positive before passing it back to a function on positive integers.

```wl
properSum[n_Integer?Positive] := DivisorSigma[1, n] - n;
amicableQ[n_Integer?Positive] := With[{m = properSum[n]}, m =!= n && m > 0 && properSum[m] === n];
SetTypeTheoryEnvironment[TypeTheoryFormalize[amicableQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

The numbers 1 and 6 are excluded. The numbers 220 and 284 are partners.

```wl
Map[Function[n, NormalForm[TypeTheoryTerm[DecideProposition[amicableQ[n]]]]], {1, 6, 220, 284}]
```

<!-- => {false, false, true, true} -->

The test `m > 0` applies only to the same value in the branch where it holds. The test `m >= 0` would still allow zero. The test `m != 0` would still allow negative integers.

A quantifier over a [Range]() is decided where its predicate is. Whether $n$ is a sum of two squares reads as two quantifiers, the second inside the first's predicate:

```wl
twoSquaresDecidedQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], Function[a, AnyTrue[Range[a, n], Function[b, a^2 + b^2 == n]]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[twoSquaresDecidedQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

[DecideProposition]() computes it as Wolfram does, 13 a sum of two squares and 21 not:

```wl
Map[Function[n, NormalForm[TypeTheoryTerm[DecideProposition[twoSquaresDecidedQ[n]]]]], {13, 21}]
```

<!-- => {true, false} -->

Over the integers too: $a$ is a square modulo $p$ where some $x$ with $0 \le x \le p - 1$ has $x^2 \equiv a$, and the bound $p - 1$ subtracts, so $x$ is an integer:

```wl
squareModuloQ[a_Integer?NonNegative, p_Integer?Positive] := AnyTrue[Range[0, p - 1], Function[x, Mod[x^2, p] == Mod[a, p]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[squareModuloQ]]
```

<!-- => TypeTheoryEnvironment summary box -->

2 is a square modulo 7, as $3^2 = 9$, and 3 is not:

```wl
{NormalForm[TypeTheoryTerm[DecideProposition[squareModuloQ[2, 7]]]], NormalForm[TypeTheoryTerm[DecideProposition[squareModuloQ[3, 7]]]]}
```

<!-- => {true, false} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

[If]() is the decision of its condition, a definition of the prelude. The option `"Type"` gives the function a type on the natural numbers, which the prelude has, in place of the integers its pattern `_Integer` names:

```wl
clamp[x_Integer] := If[x <= 3, x, 3];
TypeTheoryFormalize[clamp, "Type" -> Naturals -> Naturals]
```

<!-- => {definition clamp : ℕ → ℕ := x ↦ If[x <= 3, x, 3]} -->

The constructive environment has no [If](), so it is declared with the definition:

```wl
clamp[x_Integer] := If[x <= 3, x, 3];
TypeTheoryFormalize[clamp, "Constructive", "Type" -> Naturals -> Naturals]
```

<!-- => {definition If := {A∶Type u} (condition∶Prop) [decision∶Decidable[condition]] (a∶A) (b∶A) ↦ (Decidable_rec)[(d∶Decidable[condition]) ↦ A, (h∶¬condition) ↦ b, (h∶condition) ↦ a, decision], definition clamp : ℕ → ℕ := x ↦ If[x <= 3, x, 3]} -->

The definition, added to the default environment:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[clamp, "Type" -> Naturals -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The kernel computes the decision:

```wl
WeakHeadNormalForm[TypeTheoryTerm[clamp[5]]]
```

<!-- => 3 -->

```wl
WeakHeadNormalForm[TypeTheoryTerm[clamp[2]]]
```

<!-- => 2 -->

[Max]() is the [If]() that picks the larger value:

```wl
largerOfTwo[x_Integer?NonNegative, y_Integer?NonNegative] := Max[x, y];
TypeTheoryFormalize[largerOfTwo]
```

<!-- => {definition largerOfTwo := (x ∶ ℕ) (y ∶ ℕ) ↦ If[x <= y, y, x]} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Make the integers the default:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

A pattern test `Positive` of an integer makes the argument an element of the subtype of the natural numbers where it holds. The arguments that the catch-all after it would take are outside the types:

```wl
congruent[a_Integer, b_Integer, m_Integer?Positive] := Mod[a - b, m] == 0;
congruent[___] := False;
TypeTheoryFormalize[congruent]
```

<!-- => {definition congruent := (a ∶ ℤ) (b ∶ ℤ) (m ∶ {m ∶ ℕ /; m > 0}) ↦ Mod[a - b, m〚"m"〛] == 0} -->

Extend the default with the definition:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[congruent]]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

In a closed instance, the literal 5 is the element of the subtype whose proof is the decision of $5 > 0$, and the instance is decided by computation:

```wl
TypeTheoryProof[congruent[17, 2, 5], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

A pattern test `NonNegative` of an integer gives the natural numbers:

```wl
squared[n_Integer?NonNegative] := n^2;
TypeTheoryFormalize[squared]
```

<!-- => {definition squared := (n ∶ ℕ) ↦ n^2} -->

A literal argument is the condition that the argument is that value:

```wl
addOrKeep[x_Integer, 0] := x;
addOrKeep[x_Integer, y_Integer] := x + y;
TypeTheoryFormalize[addOrKeep]
```

<!-- => {definition addOrKeep := (x ∶ ℤ) (y ∶ ℤ) ↦ If[y == 0, x, x + y]} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A quotient by the current divisor is exact inside [DivisorSum]() or a sum or product over [Divisors](). The reading uses [Quotient]() for that factor and keeps the other factors of the summand. At $n=6$, the weighted cofactor sum is $6+3+2+1$.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

Extend the environment with the reading of the weighted cofactor sum.

```wl
cofactorWeightOf[n_Integer?Positive] := DivisorSum[n, MoebiusMu[#]^2 n/# &];
SetTypeTheoryEnvironment[TypeTheoryFormalize[cofactorWeightOf]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

Decide the value in the extended environment.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[cofactorWeightOf[6] == 12]]]
```

<!-- => "true" -->

Restore the prelude.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The axioms of a theory of [AxiomaticTheory](): the groups, whose identity and inverses are given on the right. The domain is `"Group"`, and the operators keep their own names:

```wl
TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]
```

<!-- => {axiom "Group" : Type, axiom CircleTimes : Group → Group → Group, axiom OverBar : Group → Group, axiom 1̃ : Group, axiom "Associativity" : ∀_𝕒∶Group ∀_𝕓∶Group ∀_𝕔∶Group 𝕒 ⊗ (𝕓 ⊗ 𝕔) == (𝕒 ⊗ 𝕓) ⊗ 𝕔, axiom "RightIdentity" : ∀_𝕒∶Group 𝕒 ⊗ 1̃ == 𝕒, axiom "RightInverse" : ∀_𝕒∶Group 𝕒 ⊗ 𝕒̄ == 1̃} -->

Make them axioms of the default environment:

```wl
SetTypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["GroupAxioms"]]]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

The identity is also a left identity, which the axioms do not state; [TypeTheoryFindProof]() proves it from them:

```wl
TypeTheoryFindProof[ForAll[\[FormalA], OverTilde[1] \[CircleTimes] \[FormalA] == \[FormalA]]]
```

<!-- => <|"Statement" -> ∀ 𝕒∶Group 1̃ ⊗ 𝕒 == 𝕒, "Proof" -> Proof complete, "Prover" -> "FindEquationalProof", "Premises" -> {...}, "UsedPremises" -> {"RightIdentity", "Associativity", "RightInverse"}, "ProofObject" -> ProofObject[...]|> -->

The inverse of a product, one of the notable theorems that [AxiomaticTheory]() names:

```wl
AxiomaticTheory["GroupAxioms", "NotableTheorems"]["InverseOfComposite"]
```

<!-- => {∀_{𝕒,𝕓} (𝕒 ⊗ 𝕓)‾ == 𝕓̄ ⊗ 𝕒̄} -->

Its proof uses all three axioms:

```wl
TypeTheoryFindProof[ForAll[{\[FormalA], \[FormalB]}, OverBar[\[FormalA] \[CircleTimes] \[FormalB]] == OverBar[\[FormalB]] \[CircleTimes] OverBar[\[FormalA]]]]["UsedPremises"]
```

<!-- => {"RightInverse", "Associativity", "RightIdentity"} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The fields state the equivalence [Tilde]() of two elements, which their axioms apply as a proposition, under [Implies]() and [Not](): it is a predicate:

```wl
TypeTheoryType[Tilde, TypeTheoryEnvironment[TypeTheoryFormalize[AxiomaticTheory["FieldAxioms"]]]]
```

<!-- => Field → Field → Prop -->

---

Operators of one's own, which [AxiomaticTheory]() takes by their roles, and a domain named by the option `"Type"`:

```wl
TypeTheoryFormalize[AxiomaticTheory[{"SemigroupAxioms", <|"Multiplication" -> "compose"|>}], "Type" -> "Paths"]
```

<!-- => {axiom "Paths" : Type, axiom "compose" : Paths → Paths → Paths, axiom "Associativity" : ∀_𝕒∶Paths ∀_𝕓∶Paths ∀_𝕔∶Paths compose[𝕒, compose[𝕓, 𝕔]] == compose[compose[𝕒, 𝕓], 𝕔]} -->

---

A domain the environment declares is that type. The semigroups over the integers declare their operation and its axiom, and not the integers:

```wl
TypeTheoryFormalize[AxiomaticTheory["SemigroupAxioms"], "Integers", "Type" -> Integers]
```

<!-- => {axiom CircleTimes : ℤ → ℤ → ℤ, axiom "Associativity" : ∀_𝕒∶ℤ ∀_𝕓∶ℤ ∀_𝕔∶ℤ 𝕒 ⊗ (𝕓 ⊗ 𝕔) == (𝕒 ⊗ 𝕓) ⊗ 𝕔} -->

A condition such as `n > 0` can establish positivity for a factor projection in its [If]() branch or a subsequent conjunct. A predicate can take a natural number and return `False` at zero while using the factor projection on its positive inputs.

## Options

### Type

A function that does not translate is an axiom of the type given, which it computes:

```wl
styled[x_] := Style[x, Bold];
TypeTheoryFormalize[styled, "Type" -> Integers -> Integers]
```

<!-- => {axiom styled : ℤ → ℤ} -->

---

Read a test for integers less than three on a domain that also includes fractions.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
integerBelowThreeQ[n_Integer] := n < 3;
integerBelowThreeQ[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[integerBelowThreeQ, "Type" -> Rationals -> TypeUniverse[0]]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

Although $1/2 < 3$, the first pattern requires an integer. The final clause gives `False` at $1/2$.

```wl
TypeTheoryProof[integerBelowThreeQ[2] && ! integerBelowThreeQ[1/2], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Restrict the argument of a function defined on integers to natural numbers.

```wl
square[x_Integer] := x^2 + 1;
TypeTheoryFormalize[square, "Type" -> Naturals -> Naturals]
```

<!-- => {definition square : ℕ → ℕ := x ↦ x^2 + 1} -->

The function with its type is the same, the form [FunctionCompile]() takes:

```wl
TypeTheoryFormalize[Typed[square, Naturals -> Naturals]]
```

<!-- => {definition square : ℕ → ℕ := x ↦ x^2 + 1} -->

---

The exponent in this sum has no pattern restriction. Specify natural exponents and positive upper bounds to read the sum in the natural numbers. With exponent 0 it counts the divisors of each integer up to 6.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
divisorTotals[k_, n_Integer?Positive] := Sum[DivisorSigma[k, m], {m, 1, n}];
SetTypeTheoryEnvironment[TypeTheoryFormalize[divisorTotals,
    "Type" -> Naturals -> Subtype[Typed[u, Naturals] |-> u > 0] -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box -->

Sum the six divisor counts.

```wl
NormalForm[TypeTheoryTerm[divisorTotals[0, 6]]]
```

<!-- => 14 -->

The chosen type restricts this definition. The original function can still take other exponents.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The binomial transform replaces each prefix by a weighted sum. Number the entries of the input from 0, so that row $n$ has $n+1$ terms. The list positions in the sum start at 1.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
weighPrefixes[f_, a_List] := With[{m = Length[a]},
    Table[Sum[f[n, k] a[[k + 1]], {k, 0, n}], {n, 0, m - 1}]
];
binomialSums[a_?VectorQ] := weighPrefixes[Binomial, a];
SetTypeTheoryEnvironment[TypeTheoryFormalize[binomialSums, "Type" -> {Integers} -> {Integers}]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

The last row gives $1+2\cdot 2-1=4$.

```wl
TypeTheoryProof[binomialSums[{1, 2, -1}] == Typed[{1, 3, 4}, {Integers}], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Find the distinct pairwise sums of two vectors. The reading inserts each sum in order, ignoring repetitions.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
pairwiseTotals[v_?VectorQ, w_?VectorQ] := Union[Flatten[Outer[Plus, v, w]]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[Typed[pairwiseTotals, {Integers} -> {Integers} -> {Integers}]]]
```

<!-- => TypeTheoryEnvironment summary box -->

The sum 1 occurs twice, as $-1+2$ and $1+0$. An empty vector contributes no sums.

```wl
TypeTheoryProof[
    pairwiseTotals[{-1, 1}, {0, 2}] == {-1, 1, 3} &&
    pairwiseTotals[{}, {0, 2}] == Typed[{}, {Integers}],
    {"Decide"}
]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

Can the sum of two entries belong to the same set? Taking both entries equal is allowed. In the second set, $1+1=2$.

```wl
avoidsSums[v : {___Integer}] := With[{s = Union[v]},
    ! IntersectingQ[Union[Flatten[Outer[Plus, s, s]]], s]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[avoidsSums]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
TypeTheoryProof[avoidsSums[{-1, 1}] && ! avoidsSums[{1, 2}], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A [VectorQ]() test accepts every nonempty list of integers. This makes it possible to read a predicate on that domain even if the original function also accepts other vectors.

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
unitMassQ[v_?VectorQ] := TrueQ[Min[v] >= 0 && Total[v] == 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[unitMassQ,
    "Type" -> Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> TypeUniverse[0]]]
```

<!-- => TypeTheoryEnvironment summary box -->

Both lists have total 1. Only the first has a nonnegative minimum.

```wl
TypeTheoryProof[unitMassQ[{0, 1}] && ! unitMassQ[{-1, 2}], {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

In the number theory environment, take the total of the absolute values instead. The empty list has total zero.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
absoluteTotal[v : {___Integer}] := Total[Abs[v]];
SetTypeTheoryEnvironment[TypeTheoryFormalize[absoluteTotal]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
TypeTheoryProof[absoluteTotal[{-1, 2}] == 3 && absoluteTotal[{}] == 0, {"Decide"}]
```

<!-- => TypeTheoryProof summary box: Proof complete, 0 goals -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

The minimum of a nonempty numeric list can be restricted to exact integers. Include the length condition in the type to match the double blank.

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
lowestEntry[v : {__?NumericQ}] := Min[v];
SetTypeTheoryEnvironment[TypeTheoryFormalize[lowestEntry,
    "Type" -> Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> Integers]]
```

<!-- => TypeTheoryEnvironment summary box -->

The first entry can be positive even when another entry is negative.

```wl
NormalForm[TypeTheoryTerm[DecideProposition[lowestEntry[{3, -1, 0}] == -1]]]
```

<!-- => "true" -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A [VectorQ]() test that requires every entry to be an integer gives the argument its type. The empty list has squared length zero.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
integerEntriesQ[v_] := VectorQ[v, IntegerQ];
squaredVectorLength[v_List?integerEntriesQ] := Total[v^2];
SetTypeTheoryEnvironment[TypeTheoryFormalize[squaredVectorLength]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[squaredVectorLength[{-2, 1, 2}] == 9 && squaredVectorLength[{}] == 0, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The next predicate tests a set for the absence of an increasing arithmetic progression. Its vector test accepts other numbers as well, so specify a list of integers. The one-argument form supplies the length three. Repeated entries contribute only once.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
numericVectorQ[v_] := VectorQ[v, NumericQ];
progressionFreeQ[v_?numericVectorQ] := progressionFreeQ[v, 3];
progressionFreeQ[v_?numericVectorQ, k_Integer /; k >= 3] := With[{s = Union[v]},
    NoneTrue[Subsets[s, {2}], Function[pair,
        AllTrue[Range[2, k - 1], MemberQ[s, First[pair] + # (Last[pair] - First[pair])] &]
    ]]
];
SetTypeTheoryEnvironment[TypeTheoryFormalize[progressionFreeQ,
    "Arity" -> 1, "Type" -> {Integers} -> TypeUniverse[0]]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[
    progressionFreeQ[{1, 1, 1}] && ! progressionFreeQ[{3, 1, 2}],
    {"Decide"}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Restrict the argument of a ratio of gamma functions to positive integers. The two arguments $n/2$ and $3n/2$ differ by the integer $n$. The recurrence $\Gamma(z+1)=z\Gamma(z)$ turns their quotient into a finite product. The resulting definition needs only factorials, integer arithmetic and one rational division.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
ratioOfVolumes[n_?NumericQ] /; TrueQ[n >= 1] :=
    Simplify[Gamma[n + 1] Gamma[n/2]/(2 Gamma[3 n/2])];
SetTypeTheoryEnvironment[TypeTheoryFormalize[ratioOfVolumes,
    "Type" -> Subtype[Typed[u, Naturals] |-> u > 0] -> Rationals]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[ratioOfVolumes[3] == 8/35 && ratioOfVolumes[4] == 1/10, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A sum of $h$ elements may repeat an element. If there are $m$ distinct entries, there are $\binom{m+h-1}{h}$ choices of summands up to order. The sums are distinct exactly when the set of sums has that length.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
integerSequenceQ[v_] := VectorQ[v, IntegerQ];
distinctSumsQ[v_List?integerSequenceQ, h_Integer?Positive] := With[{s = Union[v]},
    DuplicateFreeQ[Total[s[[# - Range[0, h - 1]]]] & /@
        Subsets[Range[Length[s] + h - 1], {h}]]
];
distinctSumsQ[v_List?integerSequenceQ] := distinctSumsQ[v, 2];
distinctSumsQ[___] := False;
SetTypeTheoryEnvironment[TypeTheoryFormalize[distinctSumsQ, "Arity" -> 1]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

The two choices $1+3$ and $2+2$ give the same sum.

```wl
TypeTheoryProof[
    distinctSumsQ[{1, 1, 2}] && ! distinctSumsQ[{1, 2, 3}],
    {"Decide"}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The second argument can be another vector or a count. Give the count a positive type. At each step, the reading forms all sums of one entry and a previous sum, retaining each result once.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
numbersInVectorQ[v_] := VectorQ[v, NumericQ];
repeatedSums[v_?numbersInVectorQ, w_?numbersInVectorQ] := Union[Flatten[Outer[Plus, v, w]]];
repeatedSums[v_?numbersInVectorQ] := repeatedSums[v, v];
repeatedSums[v_?numbersInVectorQ, h_Integer?Positive] :=
    Nest[repeatedSums[#, v] &, Union[v], h - 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[repeatedSums, "Arity" -> 2,
    "Type" -> {Integers} -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> {Integers}]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[repeatedSums[{-1, 2}, 3] == Typed[{-3, 0, 3, 6}, {Integers}], {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The formula for `boundedCount` covers the integers from 3 through 6. Specify the interval to use the formula at both endpoints. Extending the domain to 7 would also require a value for the next clause.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box: 932 constants -->

```wl
boundedCount[n_Integer /; 3 <= n <= 6] := 2^(n - 2) + 1;
boundedCount[n_Integer /; n >= 7] := Missing["Unknown"];
boundedCount[___] := Missing["OutsideDomain"];
SetTypeTheoryEnvironment[TypeTheoryFormalize[boundedCount, "Type" ->
    Subtype[Function[{Typed[u, Naturals]}, u >= 3 && u <= 6]] -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box: 933 constants -->

```wl
TypeTheoryProof[boundedCount[3] == 3 && boundedCount[6] == 17, {"Decide"}]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A type of the list recursion's elements and result:

```wl
size[{}] = 0;
size[{x_, rest___}] := 1 + size[{rest}];
TypeTheoryFormalize[size, "Type" -> {Naturals} -> Naturals]
```

<!-- => {definition size : {ℕ} → ℕ := (listArgument∶{ℕ}) ↦ List_rec[(list∶{ℕ}) ↦ ℕ, 0, (x∶ℕ) (rest∶{ℕ}) (recursionResult∶ℕ) ↦ 1 + recursionResult, listArgument]} -->

---

Definitions with different numbers of arguments are an axiom of the type given:

```wl
norm[x_] := Abs[x];
norm[x_, y_] := Sqrt[x^2 + y^2];
TypeTheoryFormalize[norm, "Type" -> Expressions -> Expressions]
```

<!-- => {axiom norm : Expressions → Expressions} -->

### Arity

The empty list and a call with no arguments both have a head. The reader keeps the head while it translates the surrounding expression. Here `stepUnit[]` supplies the constant $1$.

```wl
stepUnit[] := 1;
advanceByOne[n_Integer?NonNegative] := n + stepUnit[];
SetTypeTheoryEnvironment[TypeTheoryFormalize[advanceByOne]]
```

<!-- => TypeTheoryEnvironment summary box -->

The nullary helper contributes 1.

```wl
NormalForm[TypeTheoryTerm[advanceByOne[4]]]
```

<!-- => 5 -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

Select the two-argument rules of a symbol that also has a one-argument form.

```wl
arityProduct[n_Integer?NonNegative] := n + 1;
arityProduct[n_Integer?NonNegative, m_Integer?NonNegative] := n m;
TypeTheoryFormalize[arityProduct, "Arity" -> 2]
```

<!-- => {definition arityProduct := (n ∶ ℕ) (m ∶ ℕ) ↦ n m} -->

If every direct call to a helper passes the same number of arguments, the reader can use that number to select a rule. Here `advanceTwice` passes one argument to `arityProduct`, so the reader selects the rule that adds one.

```wl
advanceTwice[n_Integer?NonNegative] := arityProduct[n + 1];
SetTypeTheoryEnvironment[TypeTheoryFormalize[advanceTwice]]
```

<!-- => TypeTheoryEnvironment summary box -->

The caller adds one to $3$ and the helper adds one to $4$.

```wl
NormalForm[TypeTheoryTerm[advanceTwice[3]]]
```

<!-- => 5 -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

If a definition uses both forms of `arityProduct`, the calls do not select a single meaning. When the reader must declare the helper, the calling function then becomes an axiom with the reason `"Call"`.

With the default `"Arity" -> Automatic`, [TypeTheoryFormalize]() reads the longest form when the shorter rules pass their arguments in order and supply integer, rational or string literals as defaults. The resulting definition takes the full argument list. A zero-argument reading gives a constant.

A single definition can also give trailing arguments literal integer defaults with [Optional](). At a shorter arity, only the omitted arguments take those defaults. If every argument is an unrestricted blank, give the arity or the type. The integer default gives no type for a supplied argument. At full arity both the slope and the intercept must be supplied.

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
affineValue[n_Integer, a_Integer : 2, b_Integer : 3] := a n + b;
TypeTheoryFormalize[affineValue, "Arity" -> 1]
```

<!-- => {definition affineValue := (n ∶ ℤ) ↦ 2 n + 3} -->

With the automatic choice of arity the slope and intercept are arguments.

```wl
TypeTheoryFormalize[affineValue]
```

<!-- => {definition affineValue := (n ∶ ℤ) (a ∶ ℤ) (b ∶ ℤ) ↦ a n + b} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

When a definition calls a helper at just one fixed arity, the reader selects that arity for the helper. A definition that needs two distinct arities of the same undeclared helper can instead give an axiom with the reason `"Call"`.

A separate short rule can supply a literal to the full rule. The literal must satisfy the longer rule's argument type. Here 10 is a valid digit base.

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
baseLength[n_Integer?Positive] := baseLength[n, 10];
baseLength[n_Integer?Positive, b_Integer /; b >= 2] := IntegerLength[n, b];
SetTypeTheoryEnvironment[TypeTheoryFormalize[baseLength, "Arity" -> 1]]
```

<!-- => TypeTheoryEnvironment summary box -->

The one-argument form counts the decimal digits.

```wl
NormalForm[TypeTheoryTerm[baseLength[2026]]]
```

<!-- => 4 -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

### Meaning

The rules of a function, a rewriting of expressions:

```wl
listed[x_, y_, z___] := {x, y, z};
rules = TypeTheoryFormalize[listed, "Meaning" -> "Rules"]
```

<!-- => {definition DownValues[listed] : Expressions → OptionType[Expressions] := (expression ∶ Expressions) ↦ MatchFirst[...]} -->

Extend the default environment with them:

```wl
SetTypeTheoryEnvironment[rules]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The kernel matches the entire expression. A call of `listed` with at least two arguments rewrites to the list of them.

```wl
NormalForm[TypeTheoryTerm["DownValues[listed]"[listed[1, 2]]]]
```

<!-- => some[{1, 2}] -->

A call of another head stays as it is, even with two arguments.

```wl
NormalForm[TypeTheoryTerm["DownValues[listed]"[anotherHead[1, 2]]]]
```

<!-- => none ∶ OptionType[Expressions] -->

So does a call of `listed` with fewer arguments.

```wl
NormalForm[TypeTheoryTerm["DownValues[listed]"[listed[1]]]]
```

<!-- => none ∶ OptionType[Expressions] -->

The same, by [DefinitionallyEqualQ]():

```wl
DefinitionallyEqualQ[TypeTheoryTerm["DownValues[listed]"[listed[1, 2]]], TypeTheoryTerm[Typed["some"[{1, 2}], OptionType[Expressions]]]]
```

<!-- => True -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A single rule application leaves `Sequence @@ x` on the right side as an expression. A sequence variable such as `tail___` supplies the arguments it matched.

```wl
attach[x_, tail___] := collection[Sequence @@ x, tail];
SetTypeTheoryEnvironment[TypeTheoryFormalize[attach, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

A list in the first position stays inside [Apply](). The last two arguments are passed to `collection`.

```wl
NormalForm[TypeTheoryTerm["DownValues[attach]"[Unevaluated[attach[{1, 2}, 3, 4]]]]]
```

<!-- => some[collection[Sequence @@ {1, 2}, 3, 4]] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

An object can have rules for its properties while the object itself stays unevaluated. [SubValues]() holds the property rules. The vertices belong to a `polygonShape`, so an object with a different head fails to match.

```wl
polygonShape[points_List]["Vertices"] := points;
SetTypeTheoryEnvironment[TypeTheoryFormalize[polygonShape, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

The rule matches the whole call, including its head.

```wl
{
    NormalForm[TypeTheoryTerm["SubValues[polygonShape]"[Unevaluated[polygonShape[{1, 2, 3}]["Vertices"]]]]],
    NormalForm[TypeTheoryTerm["SubValues[polygonShape]"[Unevaluated[otherShape[{1, 2, 3}]["Vertices"]]]]]
}
```

<!-- => {some[{1, 2, 3}], none ∶ OptionType[Expressions]} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A delayed value for a symbol is an [OwnValues]() rule. A rule attached to a symbol
inside a call is an [UpValues]() rule. Read one of each.

```wl
unitFrame := frame[1];
frameTag /: unpack[frameTag, value_] := frame[value];
SetTypeTheoryEnvironment[Join[
    TypeTheoryFormalize[unitFrame, "Meaning" -> "Rules"],
    TypeTheoryFormalize[frameTag, "Meaning" -> "Rules"]
]]
```

<!-- => TypeTheoryEnvironment summary box -->

Quote the input, including the symbol that has a value.

```wl
{
    NormalForm[TypeTheoryTerm["OwnValues[unitFrame]"[Unevaluated[unitFrame]]]],
    NormalForm[TypeTheoryTerm["UpValues[frameTag]"[Unevaluated[unpack[frameTag, 3]]]]]
}
```

<!-- => {some[frame[1]], some[frame[3]]} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

A condition on a whole call tests the arguments after the pattern has bound them. Placing the same condition on the right side gives the same test. Here the two end points of the interval are integer literals, so the kernel can decide whether the argument lies between them.

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

```wl
shortShift[n_Integer] /; -2 <= n <= 1 := {n, n + 1};
shiftRules = TypeTheoryFormalize[shortShift, "Meaning" -> "Rules"]
```

<!-- => {definition "DownValues[shortShift]" : Expressions → OptionType[Expressions] := ("expression" ∶ Expressions) ↦ MatchFirst[MatchPart[...]]} -->

Check that the match uses no evaluator test.

```wl
FreeQ[shiftRules, ExpressionEvaluate]
```

<!-- => True -->

```wl
SetTypeTheoryEnvironment[shiftRules]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The lower endpoint gives a result with its sum still quoted. A smaller argument has no match.

```wl
{
    NormalForm[TypeTheoryTerm["DownValues[shortShift]"[Unevaluated[shortShift[-2]]]]],
    NormalForm[TypeTheoryTerm["DownValues[shortShift]"[Unevaluated[shortShift[-3]]]]]
}
```

<!-- => {"some"[{-2, -2 + 1}], "none" ∶ OptionType[Expressions]} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

The sign of an integer is present in the quoted expression itself. Match one or more
positive integers and check whether the resulting rule uses the evaluator.

```wl
positiveRun[n__Integer?Positive] := {n};
signRules = TypeTheoryFormalize[positiveRun, "Meaning" -> "Rules"]
```

<!-- => {definition "DownValues[positiveRun]" : Expressions → OptionType[Expressions] := ("expression" ∶ Expressions) ↦ MatchFirst[...]} -->

```wl
FreeQ[signRules, ExpressionEvaluate]
```

<!-- => True -->

The number theory environment can decide primality on the integer in each position. The sign makes no difference to [PrimeQ]().

```wl
SetTypeTheoryEnvironment["NumberTheory"]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
primeRun[n__Integer?PrimeQ] := {n};
SetTypeTheoryEnvironment[TypeTheoryFormalize[primeRun, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

One composite argument prevents a match.

```wl
{
	NormalForm[TypeTheoryTerm["DownValues[primeRun]"[Unevaluated[primeRun[2, -3, 5]]]]],
	NormalForm[TypeTheoryTerm["DownValues[primeRun]"[Unevaluated[primeRun[2, 4]]]]]
}
```

<!-- => {some[{2, -3, 5}], none ∶ OptionType[Expressions]} -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

A test on a sequence applies to each of its members. Matching `{__?NumericQ}` requires at least one member and asks [ExpressionEvaluate]() to test each one.

```wl
numericRow[row : {__?NumericQ}] := row;
rowRules = TypeTheoryFormalize[numericRow, "Meaning" -> "Rules"]
```

<!-- => {definition DownValues[numericRow] : Expressions → OptionType[Expressions] := (expression ∶ Expressions) ↦ MatchFirst[...]} -->

The term contains a call to the evaluator for the sequence test.

```wl
FreeQ[rowRules, ExpressionEvaluate]
```

<!-- => False -->

The rules translate whatever the right side calls, quoted as it is:

```wl
slope[y_] := D[y, t];
TypeTheoryFormalize[slope, "Meaning" -> "Rules"]
```

<!-- => {definition "DownValues[slope]" : Expressions → OptionType[Expressions] := ("expression" ∶ Expressions) ↦ MatchFirst[MatchPart["expression", 1, (y ∶ Expressions) ↦ MatchValue[∂_t y]] /; (¬AtomQ["expression"] ∧ DecideProposition[Length[{ExpressionArguments["expression"]}] == 1]) ∧ Head["expression"] === slope]} -->

---

In the environment of the machine integers, a function means what its compiled code computes. Make it the default:

```wl
SetTypeTheoryEnvironment["Machine"]
```

<!-- => TypeTheoryEnvironment summary box: 531 constants -->

The pronic numbers $n (n + 1)$:

```wl
pronic[n_Integer] := n (n + 1);
compiledPronic = TypeTheoryFormalize[pronic]
```

<!-- => {definition pronic : Integer64 → (Integer64 | Failure) := (n∶Integer64) ↦ confirmBind[machinePlus[n〚"integer"〛, 1], (t3∶Integer64) ↦ machineTimes[n〚"integer"〛, t3〚"integer"〛]]} -->

Each step is the machine result of the exact one, as the compiler's typed code computes it. Extend the default with the definition:

```wl
SetTypeTheoryEnvironment[compiledPronic]
```

<!-- => TypeTheoryEnvironment summary box: 532 constants -->

`"machineResult"` makes a number a machine integer, of the type `"Integer64" | Failure`, and `"confirmBind"` applies the function to it. At the largest argument whose product is a machine integer, the value is the product:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm["confirmBind"["machineResult"[3037000499], pronic]]]]
```

<!-- => 9223372033963249500 -->

At the next, the typed code leaves, and the Wolfram Language computes the call exactly instead:

```wl
TypeTheoryExpression[NormalForm[TypeTheoryTerm["confirmBind"["machineResult"[3037000500], pronic]]]]
```

<!-- => Failure["IntegerOverflow", <||>] -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Make the machine integers the default:

```wl
SetTypeTheoryEnvironment["Machine"]
```

<!-- => TypeTheoryEnvironment summary box: 531 constants -->

A function of a vector takes its types with it, as [FunctionCompile]() does: the argument `v_List` says none. Its [While]() is a constant of its own, whose fuel the function takes first:

```wl
vectorSum[v_List] := Module[{s = 0, i = 1}, While[i <= Length[v], s = s + v[[i]]; i = i + 1]; s];
compiledSum = TypeTheoryFormalize[Typed[vectorSum, {"PackedArray"::["Integer64", 1]} -> "Integer64"]];
Map[Function[declaration, declaration["Type"]], compiledSum]
```

<!-- => {ℕ → PackedArray[Integer64, 1] → Integer64 → Integer64 → (Integer64 × Integer64 | Failure), ℕ → PackedArray[Integer64, 1] → (Integer64 | Failure)} -->

Extend the default with the declarations:

```wl
SetTypeTheoryEnvironment[compiledSum]
```

<!-- => TypeTheoryEnvironment summary box: 533 constants -->

`"arrayConstant"[y, 3]` is the vector of three copies of *y*, and `vectorSum[4]` gives the loop the fuel 4, past the vector's length. The sum of three 7s is 21, and the total of two halves of $2^{63}$ leaves:

```wl
Map[
    Function[x, TypeTheoryExpression[NormalForm[TypeTheoryTerm[
        "confirmBind"["machineResult"[Typed[x, Integers]], Typed[y, "Integer64"] |-> "confirmBind"["arrayConstant"[y, 3], vectorSum[4]]]
    ]]]],
    {7, 2^62}
]
```

<!-- => {21, Failure["IntegerOverflow", <||>]} -->

A matrix is made inside the function, by [Partition]() of a vector. Partition and a part at two levels are the library's operations, each a result, since a count below 1 and a part that is not there leave:

```wl
partitionedEntry[data_List, k_Integer, i_Integer, j_Integer] := Partition[data, k][[i, j]];
TypeTheoryFormalize[Typed[partitionedEntry, {"PackedArray"::["Integer64", 1], "Integer64", "Integer64", "Integer64"} -> "Integer64"]]
```

<!-- => {definition partitionedEntry : PackedArray[Integer64, 1] → Integer64 → Integer64 → Integer64 → (Integer64 | Failure) := (data∶PackedArray[Integer64, 1]) (k∶Integer64) (i∶Integer64) (j∶Integer64) ↦ confirmBind[matrixOfPartition[data, k〚"integer"〛], (t3∶PackedArray[Integer64, 2]) ↦ matrixPart[t3, i〚"integer"〛, j〚"integer"〛]]} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

Typed code on machine reals is read in the environment of the machine reals. Make it the default:

```wl
SetTypeTheoryEnvironment["MachineReals"]
```

<!-- => TypeTheoryEnvironment summary box: 871 constants -->

A quotient is the two steps the compiler writes, the reciprocal of the divisor and a product:

```wl
mean[a_Real, b_Real] := (a + b) / 2.;
compiledMean = TypeTheoryFormalize[mean]
```

<!-- => {definition mean : Real64 → Real64 → (Real64 | Failure) := (a∶Real64) (b∶Real64) ↦ confirmBind[real64Plus[a〚"rational"〛, b〚"rational"〛], (t3∶Real64) ↦ confirmBind[real64Reciprocal[2 ∶ ℚ], (t4∶Real64) ↦ real64Times[t3〚"rational"〛, t4〚"rational"〛]]]} -->

Extend the default with the definition:

```wl
SetTypeTheoryEnvironment[compiledMean]
```

<!-- => TypeTheoryEnvironment summary box: 872 constants -->

The rounding is an axiom that the Wolfram Language computes, so the value needs `"Implementations" -> True`. A machine real is the rational it is exactly: 0.1 is not $1/10$, and the mean of 0.1 and 0.2 is the machine real 0.15000000000000002:

```wl
value = TypeTheoryExpression[NormalForm[TypeTheoryTerm[
    "confirmBind"["real64Result"[1/10], Typed[x, "Real64"] |-> "confirmBind"["real64Result"[2/10], mean[x]]]
], "Implementations" -> True]]
```

<!-- => 1351079888211149/9007199254740992 -->

The kernel computes whether a machine real is the rounding of a rational: `"real64NearestQ"` takes the rational and the machine real $m \cdot 2^a / 2^b$ as $m$, $a$ and $b$. The machine real 0.1 is $7205759403792794 / 2^{56}$, the nearest to $1/10$:

```wl
WeakHeadNormalForm[TypeTheoryTerm["real64NearestQ"[Typed[1/10, Rationals], 7205759403792794, 0, 56]]]
```

<!-- => true -->

The machine real next to it is not:

```wl
WeakHeadNormalForm[TypeTheoryTerm["real64NearestQ"[Typed[1/10, Rationals], 7205759403792795, 0, 56]]]
```

<!-- => false -->

The value is the mean the Wolfram Language computes on machine reals:

```wl
{N[value], value == SetPrecision[mean[0.1, 0.2], Infinity]}
```

<!-- => {0.15000000000000002, True} -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

## Properties and Relations

The declarations extend an environment. Make the integers the default:

```wl
SetTypeTheoryEnvironment["Integers"]
```

<!-- => TypeTheoryEnvironment summary box: 377 constants -->

Extend the default with the declarations of a function, and make the result the default:

```wl
square[x_Integer] := x^2 + 1;
SetTypeTheoryEnvironment[TypeTheoryFormalize[square]]
```

<!-- => TypeTheoryEnvironment summary box: 378 constants -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A function that does not translate, added to the default environment as an axiom:

```wl
styled[x_] := Style[x, Bold];
SetTypeTheoryEnvironment[TypeTheoryFormalize[styled, "Type" -> Naturals -> Naturals]]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

The axiom names the function that computes it:

```wl
Information[TypeTheoryTerm[styled], "Implementation"]
```

<!-- => styled -->

It is an axiom the terms that use it rest on:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[styled[2]]]
```

<!-- => <|styled -> "Signature"|> -->

Make the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->

---

A definition rests on the signatures of the built-ins it calls:

```wl
derivative[y_, x_] := D[y, x];
differentiating = TypeTheoryEnvironment[TypeTheoryFormalize[derivative]]
```

<!-- => TypeTheoryEnvironment summary box: 280 constants -->

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[derivative, differentiating]]
```

<!-- => <|D -> "Signature"|> -->

## Possible Issues

Without a type, a function that does not translate takes [Expressions]() for each argument, and where the environment has no [Expressions](), as the constructive one, it is declared with it, with a coercion of the natural numbers into it:

```wl
styled[x_] := Style[x, Bold];
TypeTheoryFormalize[styled, "Constructive"]
```

<!-- => {axiom Expressions : Type, axiom expressionOfNatural : ℕ → Expressions, coercion ExpressionOfNaturalCoercion := (n ∶ ℕ) ↦ expressionOfNatural[n], axiom styled : Expressions → Expressions} -->

---

A symbol in the body that is not an argument, here `t`, has no counterpart, so the function is an axiom, even where [D]() has a signature:

```wl
slope[y_] := D[y, t];
TypeTheoryFormalize[slope]
```

<!-- => {axiom slope : Expressions → Expressions} -->

The variable as an argument translates:

```wl
derivative[y_, x_] := D[y, x];
TypeTheoryFormalize[derivative]
```

<!-- => {axiom D : Expressions → Expressions → Expressions, definition derivative := y x ↦ ∂_x y} -->

---

A type the definitions do not have is the type of an axiom, which the kernel takes on trust:

```wl
square[x_Integer] := x^2 + 1;
TypeTheoryFormalize[square, "Integers", "Type" -> Booleans -> Booleans]
```

<!-- => {axiom square : 𝔹 → 𝔹} -->

---

A function that calls itself through another function is an axiom:

```wl
evenQ[n_] := If[n == 0, True, oddQ[n - 1]];
oddQ[n_] := If[n == 0, False, evenQ[n - 1]];
TypeTheoryFormalize[evenQ]
```

<!-- => {axiom evenQ : Expressions → Expressions} -->

---

These rules give different functions of one and two arguments. Ask for the counts that the `"Arity"` option can select.

```wl
coordinateNorm[x_] := Abs[x];
coordinateNorm[x_, y_] := Sqrt[x^2 + y^2];
normFailure = TypeTheoryFormalize[coordinateNorm]
```

<!-- => Failure["Unformalizable", ...] -->

The failure lists the argument counts that occur in the rules.

```wl
normFailure["FixedArities"]
```

<!-- => {1, 2} -->

Each count selects a set of rules. The reader still has to translate those rules. A variable pattern that can affect the result can leave no count to select.

---

The rules are terms of the Wolfram Language's expressions and matches, which the constructive environment does not have:

```wl
listed[x_, y_, z___] := {x, y, z};
TypeTheoryFormalize[listed, "Constructive", "Meaning" -> "Rules"]
```

<!-- => Failure["RulesEnvironment", ...] -->

---

Adding the same rules twice would give two declarations with the same name. When the environment rejects translated rules, the failure keeps the original diagnostic under `"Cause"`.

```wl
swapRuleParts[x_, y_] := {y, x};
SetTypeTheoryEnvironment[TypeTheoryFormalize[swapRuleParts, "Meaning" -> "Rules"]]
```

<!-- => TypeTheoryEnvironment summary box -->

```wl
repeatedRules = TypeTheoryFormalize[swapRuleParts, "Meaning" -> "Rules"]
```

<!-- => Failure["Unformalizable", ...] -->

```wl
repeatedRules["Cause"]
```

<!-- => Failure["AlreadyDeclared", ...] -->

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box -->

---

[KeyValuePattern]() has no counterpart among the matches:

```wl
valueOf[KeyValuePattern[{"a" -> x_}]] := x;
TypeTheoryFormalize[valueOf, "Meaning" -> "Rules"]
```

<!-- => Failure["Untranslatable", ...] -->

---

`"Meaning"` is `"Function"` or `"Rules"`:

```wl
listed[x_, y_, z___] := {x, y, z};
TypeTheoryFormalize[listed, "Meaning" -> "Values"]
```

<!-- => Failure["InvalidOption", ...] -->

---

The function is given as its symbol; a string is left as it is:

```wl
TypeTheoryFormalize["square"]
```

<!-- => TypeTheoryFormalize["square"] -->
