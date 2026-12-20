(* ::Package:: *)

(*
WolframDefinitions: reading the definitions of a Wolfram Language symbol, the first step of typing them.

The definitions are lowered by the compiler of the WolframKernel project, which the paclet Wolfram/Kernel publishes,
and the paclet Wolfram/KernelCompiler published before it was renamed: its ToCore turns a symbol's definitions into a
Core`Program, each definition a match program of the Match IR for its left side and Core for its right side.
TypeTheory loads one of the two paclets only when definitions are read, Wolfram/Kernel where both are installed,
and gives a Failure naming how to install it where both are missing. The Core`/Match` forms
are versioned by $CoreVersion, which must be the version this file is written for; they are read by their names, in
whichever context the paclet puts them, as coreForm["Call"][...].

TypeTheoryFormalize makes a symbol a constant, at the best of two tiers:

	a definition       its definitions translate: arguments bound by plain, head-typed or tested patterns, conditions
	                   and a catch-all read as a chain of If or, for a predicate, as a conjunction, a body of
	                   arithmetic, connectives, calls of built-ins with a signature here and of other symbols,
	                   formalized first, a structural recursion on a list or a natural number, or a recursion by an
	                   argument that every call decreases, as TypeTheoryTermination proves, read through fuel
	                   (fuelDeclarations); elaboration types it, or checks it against the type the option "Type" gives
	an axiom           otherwise, of the type "Type" gives, or of the type Expressions -> ... -> Expressions its
	                   arguments take, with "Implementation" -> symbol: Wolfram computes it, the kernel never does;
	                   its "Annotation" says why its definitions are not read (readingAnnotation)

A built-in that a body calls gets its signature from $wolframSignatures, declared only where it is used and not
declared already: precise where the built-in allows, as Simplify : A -> A, and over Expressions, the type of any
Wolfram Language expression, otherwise. No equation about a built-in is assumed, so nothing more is trusted.
*)


(* ::Section:: *)
(*PackageExported*)


PackageExported[TypeTheoryFormalize]


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[lowerDefinitions]
PackageScoped[loadKernelCompiler]
PackageScoped[kernelCompilerSymbol]
PackageScoped[kernelCompilerInstalledQ]
PackageScoped[kernelCompilerPaclet]
PackageScoped[coreNormal]
PackageScoped[coreForm]
PackageScoped[definitionStatements]
PackageScoped[idiomsRewritten]
PackageScoped[fullName]
PackageScoped[missingDeclarations]
PackageScoped[$fuelReadings]


(* ::Section:: *)
(*Usage Messages*)


TypeTheoryFormalize::usage = "TypeTheoryFormalize[symbol] gives the declarations that make the Wolfram Language function symbol a constant of the default environment: a definition read off its definitions where they translate, typed by elaboration, and otherwise an axiom that symbol computes. TypeTheoryFormalize[symbol, environment] makes them for environment. The option \"Type\" -> type gives the type the constant must have. The option \"Arity\" -> n selects the fixed clauses of a mathematical function for n arguments. Automatic reads the longest form where the shorter ones only forward with literal defaults. With \"Meaning\" -> \"Rules\", it reads the first nonempty table of symbol among DownValues, SubValues, OwnValues and UpValues as a definition of type Expressions -> OptionType[Expressions] in TypeTheoryEnvironment[\"WolframLanguage\"]: the expression each expression rewrites to by the first rule that matches it. In an environment of the machine integers, TypeTheoryEnvironment[\"Machine\"], or with \"Meaning\" -> \"Compiled\", it gives what the compiler's typed code of symbol computes, a function of \"Integer64\" whose value is the result or the leave Failure[\"IntegerOverflow\", <||>]. TypeTheoryFormalize[Typed[symbol, type], ...] is TypeTheoryFormalize[symbol, ..., \"Type\" -> type]: for typed code, type is {types} -> result, as FunctionCompile takes it, which an argument other than x_Integer and x_Real needs, such as a vector \"PackedArray\"::[\"Integer64\", 1]. TypeTheoryFormalize[AxiomaticTheory[theory], ...] gives the declarations that make a theory of AxiomaticTheory axioms: its domain, a type named by the option \"Type\" or by the theory, \"Group\" for \"GroupAxioms\"; each operator, under its own name, a function of the domain or, where the axioms apply it as a proposition, a predicate; and each axiom, under its name in AxiomaticTheory[theory, \"AxiomsAssociation\"], its variables of the domain."
lowerDefinitions::usage = "lowerDefinitions[HoldComplete[symbol]] gives the Core`Program of the definitions of symbol, by the compiler's ToCore, or a Failure."
kernelCompilerSymbol::usage = "kernelCompilerSymbol[name] gives the symbol of the compiler named name, in the context of the paclet that loadKernelCompiler loaded, or None where it has loaded none or the compiler has no such name."
kernelCompilerPaclet::usage = "kernelCompilerPaclet[] gives the name of the paclet that loadKernelCompiler loaded the compiler from, \"Wolfram/Kernel\" or \"Wolfram/KernelCompiler\", or None where it has loaded none."
kernelCompilerInstalledQ::usage = "kernelCompilerInstalledQ[] gives True where a paclet that publishes the compiler is installed in any version, Wolfram/Kernel or Wolfram/KernelCompiler as it was named before, and False otherwise."
coreNormal::usage = "coreNormal[program] gives program with each form of Core and Match as coreForm[name]."
coreForm::usage = "coreForm[name] is the form of Core or Match named name, as coreNormal writes it."
definitionStatements::usage = "definitionStatements[symbol] gives the DownValues of symbol as held statements HoldComplete[lhs := rhs], in the order the Wolfram Language tries them."
idiomsRewritten::usage = "idiomsRewritten[statements] gives the held statements with idioms of counting and rounding written as the forms the reading reads, each equal to the idiom on the integers: Boole[c] as If[c, 1, 0], Floor[x/y] as Quotient[x, y] by the factors of a product, Total[Table[body, iterator]] and Plus @@ Table[body, iterator] as Sum[body, iterator], Times @@ Table[...] as Product, Total[Range[...]], Plus @@ Range[...] and Times @@ Range[...] as Sum and Product over the range, GCD @@ Range[...] and GCD @@ Table[...] as the Fold of GCD over the range from 0, and LCM @@ Range[...] and LCM @@ Table[...] of a range not empty, as Range[n] of a positive n, as the Fold of LCM from 1, Length[Select[Range[...], p]] and Count[Range[...], _?p] as a sum of If[..., 1, 0], Total[Select[Range[...], p]], Plus @@ and Times @@ of it, and Sum and Product over Select[Range[...], p] or Select[Divisors[n], p] of a positive n, as the Sum or Product over the range of If[p[k], ..., 0] or If[p[k], ..., 1], CoprimeQ[a, b] as GCD[a, b] == 1, a count of the primes up to a natural n, Sum[If[PrimeQ[k], 1, 0], {k, n}] however it was written, as PrimePi[n], of the k <= n coprime to n as EulerPhi[n] and of the prime divisors of a positive n as PrimeNu[n] where the environment declares them, FactorInteger[e] of a positive e by the number of its primes, the sum of its exponents, the sum and the product of its primes and the greatest and the least of them, Length, Total[Last /@ ...], Total[First /@ ...], Times @@ First /@ ..., FactorInteger[e][[-1, 1]] and First[First[...]], as the count, the call of PrimeOmega, the sum, the product and the folds over the k <= e they equal, 1 at e = 1 as Wolfram's, and where the environment declares IntegerExponent any other Total, Plus @@, Times @@, GCD @@, LCM @@, Max or Min of f /@ FactorInteger[e] or g @@@ FactorInteger[e] as the Sum, Product or Fold over the primes p <= e that divide e of the function at p and IntegerExponent[e, p], and at (1, 1) for e = 1, e/b^IntegerExponent[e, b] and Quotient[e, b^IntegerExponent[e, b]] of a positive e and a literal b >= 2 as the While loop that divides by b while b divides, a b / GCD[a, b] of natural numbers one of which is positive as LCM[a, b], n!/(k! (n - k)!) of natural numbers as Binomial[n, k], Binomial[2 n, n]/(n + 1) and (2 n)!/(n! (n + 1)!) of a natural n as CatalanNumber[n] where the environment declares it, PrimeNu, PrimeOmega and Prime of an n not known positive inactive, since Wolfram leaves them unevaluated at 0, and Total[Divisors[n]], Length[Divisors[n]], Total[Divisors[n]^k] and DivisorSigma[k, n] of a positive n as DivisorSigma, the library's sum over the divisors, a sum, a product or a count over the divisors of a positive n, Sum[body, {d, Divisors[n]}], Product, DivisorSum, Total[f /@ Divisors[n]], Length[Select[Divisors[n], p]] and Count[Divisors[n], ...], as the one over 1 <= d <= n where d divides n, and such a sum of d^k as DivisorSigma[k, n] where the environment declares it, and any other DivisorSigma inactive, since Wolfram leaves it unevaluated at 0, where the iterators of sums, products, tables and quantifiers over a Range are natural from a lower bound of 0 and positive from 1, and an integer argument is natural in the parts of the right side that the conditions of If, && and || before them bound it below by a natural number; NestWhile[f, x, test] and the number and the last of the values of NestWhileList[f, x, test] as the While loops that compute them; the sum, product, number, first, last, greatest and least of the digits IntegerDigits[e, b] of a natural number e in a literal base b, the number of those that are a digit d, Count and DigitCount, the sum of their k-th powers, Total[IntegerDigits[e, b]^k], and the sum and product of a function f at each, Total[f /@ IntegerDigits[e, b]] and Times @@ (f /@ IntegerDigits[e, b]), IntegerReverse, IntegerLength and IntegerExponent of a positive e, and FromDigits[IntegerDigits[e, b], c] of a literal c >= 2, the digits read in the base c, as the While loops that take the digits from the last, IntegerExponent[e, b] of a positive e as the environment's IntegerExponent where it declares it, and of another e or base inactive; PalindromeQ[e] of a natural e, and PalindromeQ[IntegerDigits[e, b]] and IntegerDigits[e, b] == Reverse[IntegerDigits[e, b]], as IntegerReverse[e, b] == e; Floor[Sqrt[e]] of a natural number e as the integer square root \"integerSquareRoot\"[e], given the compiler inactive by its name, where the environment declares it, and as Newton's loop elsewhere, and IntegerQ[Sqrt[e]] as whether its square is e, Floor[Log[b, e]], Floor[Log2[e]] and Floor[Log10[e]] of a positive e and a literal b >= 2 as IntegerLength[Quotient[e, b], b], Multinomial of natural numbers as the product of the binomial coefficients that place each part after the ones before it, BitShiftRight[n, k] and BitShiftLeft[n, k] of natural numbers as Quotient[n, 2^k] and n 2^k, MemberQ[{k1, ..., km}, x] of m >= 1 integer literals and an integer x, a polynomial of integer names or Mod or Quotient of one by a literal other than 0, as x == k1 || ... || x == km, n!/k! in the body of a Sum, Product or Table whose iterator k runs up to n as Quotient[n!, k!], n!/(k! (n - 2 k)! 2^k) as Binomial[n, 2 k] Quotient[(2 k)!, k! 2^k], and IntegerQ[Sqrt[x - y]] of natural numbers x and y as whether some r <= x has r^2 + y == x, Min and Max of integers as the Ifs that pick one, a sum, product or table over several iterators as the one over the first of the one over the others, a quantifier's predicate written with # as the pure function of rangeElement, a chain of comparisons, a <= b <= c, as a <= b && b <= c, a sum or product from a literal l >= 2 as the one from 0 of If[k >= l, body, 0] or 1, and one to e - c of a natural e and a literal c as the one from c of the body at k - c, where a condition of an argument that names an argument before it is one of the whole definition, and the conditions of the left side bound its names in the right side as those of If do in its branches, n!/k! being Quotient[n!, k!] where they say k <= n; a Module whose Do loop accumulates its one local as the Fold or Nest it computes, and one whose Do or While loop over a counter updates several as the Fold or Nest of the tuple of their values; and x/k where the conditions it is under, of If, Which, the left side and the test of a While whose body it is in, say that k divides x, as n/2 under EvenQ[n], as Quotient[x, k], and x /= k there as x = Quotient[x, k], and a polynomial P of integers and of powers of literals to natural exponents over a literal k that divides it at every integer, as n (n + 1)/2 or (2^n - (-1)^n)/3 of a natural n, as Quotient[P, k]."
fullName::usage = "fullName[symbol] gives the full name of symbol, its context and its name, without evaluating it."
missingDeclarations::usage = "missingDeclarations[environment, declarations] gives the declarations whose constants environment does not declare yet."
loadKernelCompiler::usage = "loadKernelCompiler[] loads the compiler from the paclet Wolfram/Kernel, or from Wolfram/KernelCompiler as it was named before where that one alone is installed, and gives True, or gives a Failure where both are missing or the one loaded writes Core of another version."
$fuelReadings::usage = "$fuelReadings is True where TypeTheoryFormalize may read a recursion by a decreasing argument through fuel, and False where it must not, as inside such a reading and where TypeTheoryTermination asks for a structural recursion."


(* ::Section:: *)
(*Function Definitions*)


(* how to get the compiler where it is missing, the one place that says it, as the sentence that ends the message of
   the Failure "KernelCompilerMissing": the public resource of Wolfram/Kernel *)
$kernelCompilerInstallation = "Install it with PacletInstall[ResourceObject[\"https://www.wolframcloud.com/obj/nikm/DeployedResources/Paclet/Wolfram/Kernel\"]]."

(* the version of the compiler's Core`/Match` forms that reading definitions is written for, and the paclet's versions
   that write it *)
$kernelCompilerCoreVersion = 1
$kernelCompilerVersions = "0.1."

(* the paclets that publish the compiler, the current name first and then the name it had before, each with the context
   that loads it and the contexts it has put the compiler's functions in, the published one first *)
$kernelCompilerProviders = {
	<|"Paclet" -> "Wolfram/Kernel", "Context" -> "Wolfram`Kernel`", "Contexts" -> {"Wolfram`Kernel`"}|>,
	<|"Paclet" -> "Wolfram/KernelCompiler", "Context" -> "Wolfram`KernelCompiler`", "Contexts" -> {"Wolfram`KernelCompiler`", "Compiler`"}|>
}

(* the one of them that the compiler is loaded from, and None before it is loaded *)
$kernelCompilerProvider = None

kernelCompilerPaclet[] := Replace[$kernelCompilerProvider, provider_Association :> provider["Paclet"]]

kernelCompilerInstalledQ[] := AnyTrue[$kernelCompilerProviders, Function[provider, PacletFind[provider["Paclet"]] =!= {}]]

(* the first of the paclets that is installed in a version that reading definitions is written for, or None *)
installedKernelCompilerProvider[] := SelectFirst[
	$kernelCompilerProviders,
	Function[provider, AnyTrue[PacletFind[provider["Paclet"]], Function[paclet, StringStartsQ[paclet["Version"], $kernelCompilerVersions]]]],
	None
]

compilerSymbol[contexts_List, name_String] := Replace[SelectFirst[contexts, Function[context, NameQ[context <> name]]], {
	context_String :> Symbol[context <> name],
	_ :> None
}]

(* in the contexts of the one paclet that is loaded, so that where both are installed the compiler's functions and the
   forms they give are never those of two *)
kernelCompilerSymbol[name_String] := Replace[$kernelCompilerProvider, {
	provider_Association :> compilerSymbol[provider["Contexts"], name],
	_ :> None
}]

(* loaded once, from one paclet, the current name where both are installed; only a success is kept, so a paclet
   installed after a failure is found the next time *)
loadKernelCompiler[] := If[ $kernelCompilerProvider =!= None,
	True,
	Replace[installedKernelCompilerProvider[], {
		None :> Failure["KernelCompilerMissing", <|
			"MessageTemplate" -> messageTemplate["Reading Wolfram Language definitions needs the paclet Wolfram/Kernel `1`*, or Wolfram/KernelCompiler `1`* as it was named before. `2`"],
			"MessageParameters" -> {$kernelCompilerVersions, $kernelCompilerInstallation}
		|>],
		provider_Association :> loadedKernelCompiler[provider]
	}]
]

(* off the context path, which it would join: the paclet's names, its own TypeTheoryCheck among them, must not shadow
   TypeTheory's; its functions are called by their full names *)
loadedKernelCompiler[provider_Association] := (
	Block[{$ContextPath = $ContextPath}, Needs[provider["Context"]]];
	With[{coreVersion = compilerSymbol[provider["Contexts"], "$CoreVersion"]},
		If[ coreVersion === $kernelCompilerCoreVersion,
			$kernelCompilerProvider = provider;
			True,
			Failure["KernelCompilerVersion", <|
				"MessageTemplate" -> messageTemplate["The paclet `3` writes Core of version `1`, and reading definitions is written for version `2`."],
				"MessageParameters" -> {coreVersion, $kernelCompilerCoreVersion, provider["Paclet"]}
			|>]
		]
	]
)

(* the definitions as held statements, lhs := rhs, which is what ToCore takes; nothing of them evaluates *)
SetAttributes[definitionStatements, HoldAllComplete]
definitionStatements[symbol_Symbol] := Cases[DownValues[symbol], RuleDelayed[HoldPattern[lhs_], rhs_] :> HoldComplete[SetDelayed[lhs, rhs]]]

lowerDefinitions[HoldComplete[symbol_Symbol]] := lowerStatements[definitionStatements[symbol]]

(* the Core`Program of held statements, their idioms rewritten, or a Failure *)
lowerStatements[statements_List] := lowerRewritten[idiomsRewritten[statements]]

(* the Core`Program of held statements whose idioms are rewritten already, or a Failure *)
lowerRewritten[statements_List] := Replace[loadKernelCompiler[], {
	True :> coreNormal[kernelCompilerSymbol["ToCore"][rangeQuantifiersInactive[statements]]],
	failure_Failure :> failure
}]

(* the statements with AllTrue, AnyTrue and NoneTrue over a Range inactive, and Nest[f, x, n] and Fold[f, x, Range[...]]:
   the compiler lowers each to a loop, and leaves the inactive one to the evaluator as it leaves Sum, so that the reading
   sees the quantifier or the iteration *)
rangeQuantifiersInactive[statements_List] := ReplaceAll[
	statements,
	{
		(quantifier : AllTrue | AnyTrue | NoneTrue)[range_Range, predicate_] :> Inactive[quantifier][range, predicate],
		HoldPattern[Nest[function_, initial_, count_]] :> Inactive[Nest][function, initial, count],
		HoldPattern[Fold[function_, initial_, range_Range]] :> Inactive[Fold][function, initial, range]
	}
]

(* The statements with idioms of counting and rounding written as the forms the reading reads, each equal to the idiom
   on the integers: Boole[c] as If[c, 1, 0]; Floor[x/y] as Quotient[x, y], which is the floor of the quotient, and
   Ceiling[x/k] for a positive number k and an integer x, a polynomial of arguments of the head Integer, as
   Quotient[x + (k - 1), k], each by the factors of the product, as Floor[3 n/4], held 3 (n/4), is Quotient[3 n, 4];
   Total[Table[body, iterator]] as
   Sum[body, iterator]; and the number of the elements of a Range with a property, Length[Select[Range[...], p]] or
   Count[Range[...], k_ /; condition], as the sum of If[..., 1, 0] over the range. The compiler would lower Table, Select
   and Count to loops, and leaves Sum to the evaluator, where the reading sees it. An idiom inside another is rewritten
   in the next round, or in this one inside an idiom that is not read, which stays as it is; each is replaced as it is
   written, Verbatim, since Count's argument is a pattern itself. *)
idiomsRewritten[statements_List] := FixedPoint[idiomsRewrittenOnce, statements, 5]

idiomsRewrittenOnce[statements_List] := Map[idiomsRewrittenIn, statements]

(* For a positive integer n, PrimePi[n] >= 2 holds exactly at n >= 3. *)
idiomsRewrittenIn[HoldComplete[SetDelayed[Verbatim[HoldPattern][
	Verbatim[Condition][head_Symbol[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]], GreaterEqual[PrimePi[n_Symbol], 2]]
], body_]]] := statementFromParts[HoldComplete[head],
	{ReplaceAll[HoldComplete[conditionOf[patternOf[n, Blank[Integer]], n >= 3]], {conditionOf -> Condition, patternOf -> Pattern}]},
	{}, HoldComplete[body]
]

(* If d is a positive denominator and the base is at least two,
   d/GCD[d, base] either equals d or is at most half of it. Its
   binary digit count therefore bounds the number of strict steps. *)
idiomsRewrittenIn[HoldComplete[SetDelayed[Verbatim[HoldPattern][
	Verbatim[Condition][head_Symbol[Verbatim[Pattern][x_Symbol, Verbatim[Blank][Rational]], Verbatim[Pattern][b_Symbol, Verbatim[Blank][Integer]]],
		GreaterEqual[b_Symbol, 2]]
], Verbatim[With][
	{Verbatim[Set][c_Symbol, FixedPoint[Function[Times[Slot[1], Power[GCD[Slot[1], b_Symbol], -1]]], Denominator[x_Symbol]]]},
	If[SameQ[c_Symbol, 1], 0, MultiplicativeOrder[b_Symbol, c_Symbol]]
]]]] /; DuplicateFreeQ[{HoldComplete[x], HoldComplete[b], HoldComplete[c]}] && MemberQ[$countingConstants, HoldComplete[IntegerLength]] :=
	statementFromParts[HoldComplete[head], {
		ReplaceAll[HoldComplete[patternOf[x, Blank[Rational]]], patternOf -> Pattern],
		ReplaceAll[HoldComplete[patternOf[b, Blank[Integer]]], patternOf -> Pattern]
	}, {HoldComplete[b >= 2]}, HoldComplete[Inactive[digitPeriod][x, b]]]

(* a definition with a condition on an argument that names an argument before it, f[n_, k_Integer /; 1 <= k <= n], as
   the one with that condition on the whole (argumentConditionsLifted): the compiler reads the condition of an argument
   as a function of that argument alone *)
idiomsRewrittenIn[statement : HoldComplete[SetDelayed[Verbatim[HoldPattern][_], _]]] /; argumentConditionsLifted[statement] =!= statement :=
	idiomsRewrittenIn[argumentConditionsLifted[statement]]

(* Read integer tests before the idioms on the right, so a digit base tested by baseQ has the same bounds
   as b_Integer /; b >= 2. Lift a condition referring to an earlier argument to the whole left side, before
   any condition it already had. The compiler reads a condition on an argument as a function of it alone. *)
argumentConditionsLifted[statement : HoldComplete[SetDelayed[Verbatim[HoldPattern][left_], rhs_]]] := Replace[
	leftCallAndConditions[HoldComplete[left]],
	{HoldComplete[head_[arguments___]], conditions_List} :> With[
		{original = heldParts[HoldComplete[arguments]]},
		{parts = Map[integerTestArgument, original]},
		With[
			{lifts = MapIndexed[Function[{part, position}, liftedCondition[part, Take[parts, First[position] - 1], Drop[parts, First[position]]]], parts]},
			With[{lifted = Catenate[Map[Last, lifts]]},
				If[ lifted === {} && parts === original,
					statement,
					statementFromParts[HoldComplete[head], Map[First, lifts], Join[lifted, conditions], HoldComplete[rhs]]
				]
			]
		]
	]
]
argumentConditionsLifted[statement_] := statement

statementFromParts::usage = "statementFromParts[head, arguments, conditions, body] rebuilds one held definition without evaluating its patterns, tests or body."
statementFromParts[head_HoldComplete, arguments_List, conditions_List, HoldComplete[body_]] := Replace[
	{Join @@ Prepend[arguments, head], conditions},
	{
		{HoldComplete[function_, pieces___], {}} :> ReplaceAll[
			HoldComplete[rewrittenDefinition[heldPatternOf[function[pieces]], body]],
			{rewrittenDefinition -> SetDelayed, heldPatternOf -> HoldPattern}
		],
		{HoldComplete[function_, pieces___], tests_List} :> Replace[heldConjunction[tests], HoldComplete[condition_] :> ReplaceAll[
			HoldComplete[rewrittenDefinition[heldPatternOf[conditionOf[function[pieces], condition]], body]],
			{rewrittenDefinition -> SetDelayed, heldPatternOf -> HoldPattern, conditionOf -> Condition}
		]]
	}
]

(* A tested blank such as b_?baseQ. Inspect only a single plain definition of the test, never evaluating
   it. A comparison alone implies an integer domain only on an argument already matched by _Integer. *)
integerTestArgument::usage = "integerTestArgument[argument] gives the number pattern for an integer test or an alternative of integers and rationals, or the argument unchanged."
integerTestArgument[argument : HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, blank : Verbatim[Blank][] | Verbatim[Blank][Integer]], test_]]] :=
	Replace[integerTestBound[HoldComplete[test], HoldComplete[blank] === HoldComplete[Blank[Integer]]], {
		Integers :> ReplaceAll[HoldComplete[patternOf[name, Blank[Integer]]], patternOf -> Pattern],
		bound_Integer :> ReplaceAll[
			HoldComplete[conditionOf[patternOf[name, Blank[Integer]], name >= bound]],
			{patternOf -> Pattern, conditionOf -> Condition}
		],
		_ -> argument
	}]

(* Both alternatives name the same argument. Their union includes
   the integers, as the library's type of rational numbers does. *)
integerTestArgument[HoldComplete[Verbatim[Alternatives][Verbatim[Pattern][x_Symbol, Verbatim[Blank][Rational]], Verbatim[Pattern][x_Symbol, Verbatim[Blank][Integer]]]]] :=
	ReplaceAll[HoldComplete[patternOf[x, Blank[Rational]]], patternOf -> Pattern]
integerTestArgument[HoldComplete[Verbatim[Alternatives][Verbatim[Pattern][x_Symbol, Verbatim[Blank][Integer]], Verbatim[Pattern][x_Symbol, Verbatim[Blank][Rational]]]]] :=
	ReplaceAll[HoldComplete[patternOf[x, Blank[Rational]]], patternOf -> Pattern]

(* A list that passes VectorQ with IntegerQ consists of integers.
   Keep the list blank, since the predicate by itself can accept
   array objects. Inspect a named test without evaluating it. *)
integerListTestQ::usage = "integerListTestQ[test] recognizes VectorQ with IntegerQ as its element test."

integerListTestQ[HoldComplete[Function[VectorQ[Slot[1], IntegerQ]]]] := True
integerListTestQ[HoldComplete[Function[x_Symbol | {x_Symbol}, VectorQ[x_Symbol, IntegerQ]]]] := True
integerListTestQ[held : HoldComplete[test_Symbol]] := plainNumericHelperQ[held] && MatchQ[definitionStatements[test], {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][x_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]]]],
		VectorQ[x_Symbol, IntegerQ]]]
}]
integerListTestQ[_] := False

(* A named test which itself checks the list head can stand alone.
   Its final clause must reject every other argument. *)
integerListGuardQ::usage = "integerListGuardQ[test] tests whether a predicate accepts exactly lists of integers, with a final False clause."

integerListGuardQ[held : HoldComplete[test_Symbol]] := plainNumericHelperQ[held] && MatchQ[definitionStatements[test], {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][x_Symbol, Verbatim[Blank][List]]]],
		VectorQ[x_Symbol, IntegerQ]]],
	HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Blank][]]], False]]
}]
integerListGuardQ[_] := False

integerTestArgument[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, Verbatim[Blank][List]], test_]]] /;
	integerListTestQ[HoldComplete[test]] || integerListGuardQ[HoldComplete[test]] :=
	ReplaceAll[HoldComplete[patternOf[name, {BlankNullSequence[Integer]}]], patternOf -> Pattern]

integerTestArgument[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, Verbatim[Blank][]], test_Symbol]]] /;
	integerListGuardQ[HoldComplete[test]] :=
	ReplaceAll[HoldComplete[patternOf[name, {BlankNullSequence[Integer]}]], patternOf -> Pattern]

integerTestArgument[argument_] := argument

integerTestBound::usage = "integerTestBound[test, integer] gives Integers, a literal lower bound, or None for a held pattern test."
integerTestBound[HoldComplete[IntegerQ], _] := Integers
integerTestBound[HoldComplete[Function[body_]], integer_] := integerTestBody[HoldComplete[Slot[1]], HoldComplete[body], integer]
integerTestBound[HoldComplete[test_Symbol], integer_] /; ! systemSymbolQ[test] && OwnValues[test] === {} && UpValues[test] === {} &&
	MemberQ[{{}, {Protected}}, Attributes[test]] := Replace[definitionStatements[test], {
		{HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][variable_Symbol, Verbatim[Blank][]]]], body_]]} :>
			integerTestBody[HoldComplete[variable], HoldComplete[body], integer],
		_ -> None
	}]
integerTestBound[_, _] := None

integerTestBody::usage = "integerTestBody[variable, body, integer] reads an exact integer test and optional lower bound of its own argument."
integerTestBody[variable_, HoldComplete[IntegerQ[x_]], _] /; variable === HoldComplete[x] := Integers
integerTestBody[variable_, HoldComplete[And[IntegerQ[x_], condition_]], _] /; variable === HoldComplete[x] :=
	integerTestBody[variable, HoldComplete[condition], True]
integerTestBody[variable_, HoldComplete[GreaterEqual[x_, k_Integer] | LessEqual[k_Integer, x_]], True] /; variable === HoldComplete[x] := k
integerTestBody[variable_, HoldComplete[Greater[x_, k_Integer] | Less[k_Integer, x_]], True] /; variable === HoldComplete[x] := k + 1
integerTestBody[variable_, HoldComplete[Positive[x_]], True] /; variable === HoldComplete[x] := 1
integerTestBody[variable_, HoldComplete[NonNegative[x_]], True] /; variable === HoldComplete[x] := 0
integerTestBody[_, _, _] := None

(* {HoldComplete[f[arguments]], conditions} of a held left side f[arguments] /; c, each condition held *)
leftCallAndConditions[HoldComplete[Verbatim[Condition][inner_, condition_]]] :=
	Replace[leftCallAndConditions[HoldComplete[inner]], {call_, conditions_List} :> {call, Append[conditions, HoldComplete[condition]]}]
leftCallAndConditions[call_HoldComplete] := {call, {}}

(* {HoldComplete[piece], {HoldComplete[condition]}} of an argument piece /; condition whose condition names a pattern
   name of the arguments before it and none of those after it, and {argument, {}} of any other argument *)
liftedCondition[argument : HoldComplete[Verbatim[Condition][piece_, condition_]], before_List, after_List] := If[
	! FreeQ[HoldComplete[condition], Alternatives @@ patternNamesOf[before]] && FreeQ[HoldComplete[condition], Alternatives @@ patternNamesOf[after]],
	{HoldComplete[piece], {HoldComplete[condition]}},
	{argument, {}}
]
liftedCondition[argument_HoldComplete, _List, _List] := {argument, {}}

(* the pattern names of held arguments, each HoldPattern[name] *)
patternNamesOf[arguments_List] := DeleteDuplicates[Cases[arguments, Verbatim[Pattern][name_Symbol, _] :> HoldPattern[name], {0, Infinity}]]

(* the held conjunction of held conditions, the one condition itself *)
heldConjunction[{condition_HoldComplete}] := condition
heldConjunction[conditions_List] := Replace[Join @@ conditions, HoldComplete[parts___] :> HoldComplete[And[parts]]]

integerListAbsoluteTotal::usage = "integerListAbsoluteTotal marks the sum of absolute values over an integer list."
integerListTotal::usage = "integerListTotal marks the sum of an integer list."
nonzeroIntegerEntries::usage = "nonzeroIntegerEntries marks the count of nonzero entries in an integer list."
integerListMember::usage = "integerListMember marks membership of an integer in a list of integers."
naturalListMember::usage = "naturalListMember marks membership of a natural number in a list of natural numbers."

(* TrueQ can be omitted from an exact comparison. Each reducer below is
   defined on every list in its declared domain. *)
integerListComparisonQ::usage = "integerListComparisonQ[test, lists, nonempty] recognizes comparisons of integer list reductions with integer literals."

integerListComparisonQ[HoldComplete[And[parts__]], lists_, nonempty_] :=
	AllTrue[heldParts[HoldComplete[parts]], Function[part, integerListComparisonQ[part, lists, nonempty]]]
integerListComparisonQ[HoldComplete[(Equal | Unequal | Less | Greater | LessEqual | GreaterEqual)[Total[name_Symbol], _Integer]], lists_, _] :=
	MemberQ[lists, HoldComplete[name]]
integerListComparisonQ[HoldComplete[(Equal | Unequal | Less | Greater | LessEqual | GreaterEqual)[(Min | Max)[name_Symbol], _Integer]], _, nonempty_] :=
	MemberQ[nonempty, HoldComplete[name]]
integerListComparisonQ[_, _, _] := False

(* On a list of integers, SameQ and integer equality agree. Translate
   the guard only where the pattern binds the entire list by name. *)
integerListConditions::usage = "integerListConditions[left] reads the condition that the entries of an integer list are distinct."

integerListConditions[left_HoldComplete] := ReplaceAll[ReplaceAll[left,
	HoldPattern[Verbatim[Condition][call_, DuplicateFreeQ[name_Symbol]]] /;
		MemberQ[lhsArguments[HoldComplete[call]],
			HoldComplete[Verbatim[Pattern][name, {Verbatim[BlankSequence][Integer] | Verbatim[BlankNullSequence][Integer]}]]
		] :> rewrittenGuard[call, Length[name] == Inactive[integerListDistinctCount][name]]
], rewrittenGuard -> Condition]

(* Union of the pairwise sums can be computed without materializing a matrix.
   The same three entries decide whether any such sum is back in a set. *)
integerListUnion::usage = "integerListUnion marks the sorted distinct entries of an integer list."
integerPairSums::usage = "integerPairSums marks the sorted distinct sums of two lists of integers."
sumOccurs::usage = "sumOccurs marks the existence of x, y and z in a list with x + y == z, optionally modulo a positive integer."

integerSetBody::usage = "integerSetBody[body, lists] recognizes union, pairwise sums and tests on finite sets of integers."

(* The pairs of a sorted set are all x, y in the input with x < y.
   Duplicates change neither the pairs tested nor membership of a term. *)
progressionOccurs::usage = "progressionOccurs marks the existence of an increasing arithmetic progression in an integer list."

integerSetBody[HoldComplete[Verbatim[With][{Verbatim[Set][set_Symbol, Union[items_Symbol]]},
	NoneTrue[Subsets[set_Symbol, {2}], Function[pair_Symbol, AllTrue[Range[2, Plus[count_Symbol, -1]],
		Function[MemberQ[set_Symbol, Plus[First[pair_Symbol] | Verbatim[Part][pair_Symbol, 1],
			Times[Slot[1], Plus[Last[pair_Symbol] | Verbatim[Part][pair_Symbol, 2], Times[-1, First[pair_Symbol] | Verbatim[Part][pair_Symbol, 1]]]]]]]]]]
]], lists_List] /;
	MemberQ[lists, HoldComplete[items]] && atLeastTwoQ[HoldComplete[count]] &&
	DuplicateFreeQ[{HoldComplete[items], HoldComplete[set], HoldComplete[pair], HoldComplete[count]}] :=
	HoldComplete[Not[Inactive[progressionOccurs][items, count]]]

(* Subtracting the offsets 0 through h - 1 from an increasing
   h-subset of 1 through m + h - 1 gives each multiset of h positions
   in 1 through m exactly once. *)
distinctSums::usage = "distinctSums marks a test that distinct multisets of the same size have different sums."

integerSetBody[HoldComplete[Verbatim[With][{Verbatim[Set][set_Symbol, Union[items_Symbol]]},
	DuplicateFreeQ[Map[Function[Total[Verbatim[Part][set_Symbol, Plus[Slot[1], Times[-1, Range[0, Plus[k_Symbol, -1]]]]]]],
		Subsets[Range[Plus[Length[set_Symbol], k_Symbol, -1]], {k_Symbol}]]]
]], lists_List] /;
	MemberQ[lists, HoldComplete[items]] && positiveExpressionQ[HoldComplete[k]] &&
	DuplicateFreeQ[{HoldComplete[items], HoldComplete[set], HoldComplete[k]}] :=
	HoldComplete[Inactive[distinctSums][items, k]]

(* Compare the first differing entries of two sequences. A proper
   extension of a common prefix comes first. *)
sequenceOrder::usage = "sequenceOrder marks the comparison at the first differing position, with a proper extension ordered first."

integerSetBody[HoldComplete[Verbatim[With][{Verbatim[Set][i_Symbol, SelectFirst[
	Range[Min[Length[s_Symbol], Length[t_Symbol]]], Function[UnsameQ[Verbatim[Part][s_Symbol, Slot[1]], Verbatim[Part][t_Symbol, Slot[1]]]], None
]]}, Which[
	UnsameQ[i_Symbol, None], If[Less[Verbatim[Part][s_Symbol, i_Symbol], Verbatim[Part][t_Symbol, i_Symbol]], 1, -1],
	Greater[Length[s_Symbol], Length[t_Symbol]], 1,
	Less[Length[s_Symbol], Length[t_Symbol]], -1, True, 0
]]], lists_List] /; MemberQ[lists, HoldComplete[s]] && MemberQ[lists, HoldComplete[t]] &&
	DuplicateFreeQ[{HoldComplete[i], HoldComplete[s], HoldComplete[t]}] :=
	HoldComplete[Inactive[sequenceOrder][s, t]]

integerSetBody[body_HoldComplete, lists_List] := Replace[body, {
	HoldComplete[Union[items_Symbol]] /; MemberQ[lists, HoldComplete[items]] :>
		HoldComplete[Inactive[integerListUnion][items]],
	HoldComplete[Union[Flatten[Outer[Plus, first_Symbol, second_Symbol]]]] /;
		MemberQ[lists, HoldComplete[first]] && MemberQ[lists, HoldComplete[second]] :>
		HoldComplete[Inactive[integerPairSums][first, second]],
	HoldComplete[Verbatim[With][{Verbatim[Set][set_Symbol, Union[items_Symbol]]},
		Not[IntersectingQ[Union[Flatten[Outer[Plus, set_Symbol, set_Symbol]]], set_Symbol]]]] /;
		MemberQ[lists, HoldComplete[items]] && HoldComplete[items] =!= HoldComplete[set] :> HoldComplete[Not[Inactive[sumOccurs][items]]],
	HoldComplete[Verbatim[With][{Verbatim[Set][set_Symbol, Union[Mod[items_Symbol, modulus_Symbol]]]},
		Not[IntersectingQ[Union[Mod[Flatten[Outer[Plus, set_Symbol, set_Symbol]], modulus_Symbol]], set_Symbol]]]] /;
		MemberQ[lists, HoldComplete[items]] && ! MemberQ[{HoldComplete[modulus], HoldComplete[items]}, HoldComplete[set]] &&
		positiveExpressionQ[HoldComplete[modulus]] :> HoldComplete[Not[Inactive[sumOccurs][items, modulus]]]
}]

(* Row i uses the first i + 1 entries, starting at row 0. Require the
   exact helper body, including the endpoints and the one-based list
   index. Inspect the helper without evaluating it. *)
triangularSumQ::usage = "triangularSumQ[name] tests for a table of triangular sums with a coefficient function and a list."

triangularSumQ[HoldComplete[helper_Symbol]] := OwnValues[helper] === {} && UpValues[helper] === {} &&
	FreeQ[Attributes[helper], Listable | Flat | Orderless | HoldAll | HoldFirst | HoldRest | HoldAllComplete] &&
	MatchQ[definitionStatements[helper], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[
			Verbatim[Pattern][coefficient_Symbol, Verbatim[Blank][]], Verbatim[Pattern][vector_Symbol, Verbatim[Blank][List]]]],
			Verbatim[With][{Verbatim[Set][size_Symbol, Length[vector_Symbol]]},
				Table[Sum[Times[coefficient_Symbol[row_Symbol, column_Symbol], Verbatim[Part][vector_Symbol, Plus[column_Symbol, 1]]],
					{column_Symbol, 0, row_Symbol}], {row_Symbol, 0, Plus[size_Symbol, -1]}]]
		]] /; DuplicateFreeQ[{HoldComplete[coefficient], HoldComplete[vector], HoldComplete[size], HoldComplete[row], HoldComplete[column]}]
	}]

triangularCoefficient::usage = "triangularCoefficient[function] gives the index for a supported coefficient of a triangular sum, or None."

triangularCoefficient[HoldComplete[Binomial]] := 1
triangularCoefficient[HoldComplete[StirlingS2]] := 2
triangularCoefficient[HoldComplete[StirlingS1]] := 3
triangularCoefficient[HoldComplete[Function[Times[Power[-1, Plus[Slot[1], Times[-1, Slot[2]]]], Binomial[Slot[1], Slot[2]]]]]] := 4
triangularCoefficient[_] := None

(* Mark these operations only on a list of integers, with a nonempty
   pattern for Min and Max. A binder in the body can hide the argument. *)
integerListOperations::usage = "integerListOperations[left, body] marks reductions of an integer list for recursion on the list."

(* Only plain, fixed definitions can justify changing a count of
   digits into the stopping condition on the remainders themselves. *)
plainNumericHelperQ::usage = "plainNumericHelperQ[held] tests whether a function has ordinary evaluation and no values on its name or as an argument."

plainNumericHelperQ[HoldComplete[helper_Symbol]] := AtomQ[Unevaluated[helper]] && ! systemSymbolQ[helper] &&
	OwnValues[helper] === {} && UpValues[helper] === {} &&
	MemberQ[{{}, {Protected}}, DeleteCases[Attributes[helper], Temporary]]

reducedPeriodQ::usage = "reducedPeriodQ[held] tests for the multiplicative order after removing the factors of the base from the denominator."

reducedPeriodQ[held : HoldComplete[helper_Symbol]] := plainNumericHelperQ[held] &&
	MatchQ[definitionStatements[helper], {
		RepeatedNull[HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[Verbatim[Alternatives][
				Verbatim[Pattern][x_Symbol, Verbatim[Blank][Rational]], Verbatim[Pattern][x_Symbol, Verbatim[Blank][Integer]]
			]]], helper[x_Symbol, 10]]], 1],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][helper[
			Verbatim[Alternatives][Verbatim[Pattern][v_Symbol, Verbatim[Blank][Rational]], Verbatim[Pattern][v_Symbol, Verbatim[Blank][Integer]]],
			Verbatim[Pattern][b_Symbol, Verbatim[Blank][Integer]]
		], GreaterEqual[b_Symbol, 2]]], Verbatim[With][
			{Verbatim[Set][c_Symbol, FixedPoint[Function[Times[Slot[1], Power[GCD[Slot[1], b_Symbol], -1]]], Denominator[v_Symbol]]]},
			If[SameQ[c_Symbol, 1], 0, MultiplicativeOrder[b_Symbol, c_Symbol]]
		]]] /; DuplicateFreeQ[{HoldComplete[v], HoldComplete[b], HoldComplete[c]}]
	}]

(* The prime divisors exclude one. Check the separate clause at one
   before reading a product whose value there must be one. *)
distinctPrimeFactorsQ::usage = "distinctPrimeFactorsQ[helper] tests whether a function returns the prime divisors, with the empty list at one."

distinctPrimeFactorsQ[HoldComplete[helper_Symbol]] := plainNumericHelperQ[HoldComplete[helper]] &&
	MatchQ[definitionStatements[helper], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[1]], {}]],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[
			Verbatim[Pattern][n_Symbol, Verbatim[Blank][] | Verbatim[Blank][Integer]] |
			Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]
		]],
			Verbatim[Part][FactorInteger[n_Symbol], All, 1] | Map[First, FactorInteger[n_Symbol]]]]
	}]

nonrepeatingDigitsQ::usage = "nonrepeatingDigitsQ[held] tests for the maximum over common prime divisors of the ceiling of the exponent ratio."

nonrepeatingDigitsQ[held : HoldComplete[helper_Symbol]] := plainNumericHelperQ[held] &&
	MatchQ[definitionStatements[helper], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[
			Verbatim[Pattern][q_Symbol, Verbatim[Blank][Integer]], Verbatim[Pattern][b_Symbol, Verbatim[Blank][Integer]]
		]], Max[0, Map[Function[Ceiling[Times[IntegerExponent[q_Symbol, Slot[1]], Power[IntegerExponent[b_Symbol, Slot[1]], -1]]]],
			primes_Symbol[GCD[q_Symbol, b_Symbol]]]]]] /;
				DuplicateFreeQ[{HoldComplete[q], HoldComplete[b], HoldComplete[primes]}] &&
				distinctPrimeFactorsQ[HoldComplete[primes]]
	}]

integerArgumentNames::usage = "integerArgumentNames[left] gives the names bound by integer patterns on a left side."

integerArgumentNames[left_HoldComplete] := Cases[left,
	Verbatim[Pattern][x_Symbol, Verbatim[Blank][Integer]] :> HoldComplete[x], Infinity]

(* In base b the successive remainders stay in [0,q). Each prime
   divisor of b in the reduced denominator is removed after at most
   the preperiod. The rest has multiplicative order equal to the period.
   Thus the first zero or repeated remainder ends the list, and q steps
   suffice. Keep the final remainder just as NestList does. *)
integerListOperations[left_HoldComplete, HoldComplete[Verbatim[With][
	{Verbatim[Set][reduced_Symbol, Denominator[Times[p_Symbol, Power[q_Symbol, -1]]]]},
	NestList[Function[Mod[Times[b_Symbol, Slot[1]], q_Symbol]], Mod[p_Symbol, q_Symbol],
		Plus[before_Symbol[reduced_Symbol, b_Symbol], period_Symbol[Times[p_Symbol, Power[q_Symbol, -1]], b_Symbol]]]
]]] /; DuplicateFreeQ[{HoldComplete[p], HoldComplete[q], HoldComplete[b], HoldComplete[reduced], HoldComplete[before], HoldComplete[period]}] &&
	SubsetQ[integerArgumentNames[left], {HoldComplete[p], HoldComplete[q], HoldComplete[b]}] &&
	FreeQ[left, HoldPattern[before | period]] && MemberQ[$naturalNames, HoldComplete[p]] && positiveExpressionQ[HoldComplete[q]] &&
	atLeastTwoQ[HoldComplete[b]] && nonrepeatingDigitsQ[HoldComplete[before]] && reducedPeriodQ[HoldComplete[period]] :=
	HoldComplete[Inactive[distinctOrbit][Function[Mod[b Slot[1], q]], Mod[p, q], q]]

(* A fixed table may key a pair of positive integers by their sorted
   order. Keep the priority of the tables and the final formula. *)
orderedTableEntries::usage = "orderedTableEntries[table] gives literal entries keyed by pairs of integers."

orderedTableEntries[HoldComplete[table_Symbol]] /; ! systemSymbolQ[table] && UpValues[table] === {} := Replace[OwnValues[table], {
	{Verbatim[RuleDelayed][_, Verbatim[Association][entries : Verbatim[Rule][{_Integer, _Integer}, _Integer | {_Integer, _Integer}] ..]]} /;
		FreeQ[HoldComplete[entries], Verbatim[Integer][___]] && DuplicateFreeQ[Map[First, {entries}]] :> {entries},
	_ -> None
}]

orderedTableEntries[_] := None

orderedTableCases::usage = "orderedTableCases[pair, clauses] gives the branches of a lookup keyed by the sorted pair, using the final formula at missing keys."

orderedTableCases[_, {HoldComplete[True], value_HoldComplete}] := value
orderedTableCases[pair : HoldComplete[key_], {HoldComplete[SameQ[First[key_], k_Integer]], HoldComplete[value_], rest__}] /; IntegerQ[Unevaluated[k]] :=
	Replace[orderedTableCases[pair, {rest}], HoldComplete[other_] :> HoldComplete[If[First[key] == k, value, other]]]
orderedTableCases[pair : HoldComplete[key_], {HoldComplete[KeyExistsQ[table_Symbol, key_]], value_, rest__}] := With[
	{entries = orderedTableEntries[HoldComplete[table]], fallback = orderedTableCases[pair, {rest}]},
	If[ListQ[entries] && Length[entries] <= 128 && MatchQ[fallback, _HoldComplete] &&
		MemberQ[{HoldComplete[table[key]], HoldComplete[{table[key], table[key]}]}, value],
		Fold[Function[{later, rule}, Replace[{rule, later}, {
			{Verbatim[Rule][{i_, j_}, result_], HoldComplete[other_]} :> With[
				{answer = If[value === HoldComplete[table[key]], result, {result, result}]},
				HoldComplete[If[First[key] == i && Last[key] == j, answer, other]]
			]
		}]], fallback, Reverse[entries]],
		None
	]
]
orderedTableCases[_, _] := None

(* MemberQ can match a pattern. Compare numbers only when the argument
   is a natural number and the helper makes a list of natural residues.
   The helper itself is still read and checked as a separate declaration. *)
residueListQ::usage = "residueListQ[helper] tests whether a function lists the distinct residues of modular powers for a positive modulus."

residueListQ[held : HoldComplete[helper_Symbol]] := plainNumericHelperQ[held] && MatchQ[definitionStatements[helper], {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]]],
		Union[PowerMod[Range[0, Times[n_Symbol, Power[divisor_Integer, -1]]], exponent_Integer, n_Symbol]]]] /;
		divisor > 0 && exponent > 0
}]

naturalEntryQ::usage = "naturalEntryQ[entry, modulus, left] tests for a natural number or the remainder of an integer by the positive modulus."

naturalEntryQ[HoldComplete[n_Integer], _, _] := n >= 0
naturalEntryQ[name : HoldComplete[_Symbol], _, _] := MemberQ[$naturalNames, name]
naturalEntryQ[HoldComplete[Mod[x_Symbol, m_Symbol]], HoldComplete[m_Symbol], left_] :=
	! FreeQ[left, Verbatim[Pattern][x, Verbatim[Blank][Integer]]]
naturalEntryQ[_, _, _] := False

integerListOperations[left_HoldComplete, HoldComplete[MemberQ[helper_Symbol[m_Symbol], entry_]]] /;
	MemberQ[$positiveNames, HoldComplete[m]] && FreeQ[left, helper] &&
	naturalEntryQ[HoldComplete[entry], HoldComplete[m], left] && residueListQ[HoldComplete[helper]] :=
	HoldComplete[Inactive[naturalListMember][helper[m], entry]]

(* Sort two positive integers once. Their minimum and maximum give
   the two components of the key. A table must be a fixed value
   distinct from the argument names and the locally bound pair. *)
integerListOperations[left_HoldComplete, HoldComplete[Verbatim[With][
	{Verbatim[Set][pair_Symbol, Sort[{x_Symbol, y_Symbol}]]}, Which[clauses__]
]]] /; DuplicateFreeQ[{HoldComplete[pair], HoldComplete[x], HoldComplete[y]}] &&
	positiveExpressionQ[HoldComplete[x]] && positiveExpressionQ[HoldComplete[y]] &&
	! FreeQ[left, Verbatim[Pattern][x, Verbatim[Blank][Integer]]] && ! FreeQ[left, Verbatim[Pattern][y, Verbatim[Blank][Integer]]] &&
	FreeQ[HoldComplete[clauses], _Function | _With | _Module | _Block | _Set | _SetDelayed | _Rule | _RuleDelayed] &&
	FreeQ[reboundNames[HoldComplete[clauses]], HoldComplete[pair]] &&
	! IntersectingQ[Cases[HoldComplete[clauses], HoldPattern[KeyExistsQ[table_Symbol, _]] :> HoldComplete[table], Infinity],
		Prepend[Cases[left, name_Symbol :> HoldComplete[name], Infinity, Heads -> True], HoldComplete[pair]]] := With[
	{choices = heldParts[HoldComplete[clauses]]},
	{result = If[Length[choices] <= 48, orderedTableCases[HoldComplete[pair], choices], None]},
	{expanded = ReplaceAll[result, {HoldPattern[First[pair]] :> Min[x, y], HoldPattern[Last[pair]] :> Max[x, y]}]},
	expanded /; MatchQ[expanded, _HoldComplete] && FreeQ[expanded, HoldPattern[pair]]
]

integerListOperations[left_HoldComplete, HoldComplete[helper_Symbol[function_, entries_Symbol]]] /;
	! FreeQ[left, Verbatim[Pattern][entries, {Verbatim[BlankNullSequence][Integer]}]] &&
	triangularCoefficient[HoldComplete[function]] =!= None &&
	triangularSumQ[HoldComplete[helper]] && FreeQ[left, helper] :=
	With[{which = triangularCoefficient[HoldComplete[function]]}, HoldComplete[Inactive[integerTriangle][which, entries]]]

integerListOperations[left_HoldComplete, body_HoldComplete] := If[
	FreeQ[left, Verbatim[BlankSequence][Integer] | Verbatim[BlankNullSequence][Integer]] ||
		FreeQ[body, HoldPattern[(Min | Max | Length | Total | DuplicateFreeQ | Union)[_] | MemberQ[_, _]]],
	body,
	With[{
		nonempty = Cases[left, Verbatim[Pattern][name_Symbol, {Verbatim[BlankSequence][Integer]}] :> HoldComplete[name], Infinity],
		arbitrary = Cases[left, Verbatim[Pattern][name_Symbol, {Verbatim[BlankNullSequence][Integer]}] :> HoldComplete[name], Infinity],
		integers = Cases[left, Verbatim[Pattern][name_Symbol, Verbatim[Blank][Integer]] :> HoldComplete[name], Infinity],
		rebound = reboundNames[body]
	},
		{lists = Complement[Union[nonempty, arbitrary], rebound], nonemptyLists = Complement[nonempty, rebound]},
		ReplaceAll[Replace[integerSetBody[body, Union[arbitrary, nonempty]],
			HoldComplete[TrueQ[test_]] /; integerListComparisonQ[HoldComplete[test], lists, nonemptyLists] :> HoldComplete[test]
		], {
			HoldPattern[(Equal | SameQ)[values_Symbol, Range[0, Plus[Length[items_Symbol], -1]]]] /;
				MemberQ[lists, HoldComplete[values]] && MemberQ[lists, HoldComplete[items]] :>
				Equal[values, Inactive[integerListPositions][items]],
			HoldPattern[(Equal | SameQ)[Range[0, Plus[Length[items_Symbol], -1]], values_Symbol]] /;
				MemberQ[lists, HoldComplete[values]] && MemberQ[lists, HoldComplete[items]] :>
				Equal[Inactive[integerListPositions][items], values],
			HoldPattern[Total[name_Symbol]] /; MemberQ[lists, HoldComplete[name]] :> Inactive[integerListTotal][name],
			HoldPattern[Total[Unitize[name_Symbol]]] /; MemberQ[lists, HoldComplete[name]] :> Inactive[nonzeroIntegerEntries][name],
			HoldPattern[Total[Abs[name_Symbol]]] /; MemberQ[lists, HoldComplete[name]] :> Inactive[integerListAbsoluteTotal][name],
			HoldPattern[MemberQ[name_Symbol, entry : _Symbol | _Integer]] /;
				MemberQ[lists, HoldComplete[name]] && (
					MatchQ[HoldComplete[entry], HoldComplete[_Integer]] || MemberQ[Complement[integers, rebound], HoldComplete[entry]]
				) :>
					Inactive[integerListMember][name, entry],
			HoldPattern[Min[name_Symbol]] /; MemberQ[nonemptyLists, HoldComplete[name]] :> Inactive[integerListMinimum][name],
			HoldPattern[Max[name_Symbol]] /; MemberQ[nonemptyLists, HoldComplete[name]] :> Inactive[integerListMaximum][name],
			HoldPattern[DuplicateFreeQ[name_Symbol]] /; MemberQ[lists, HoldComplete[name]] :>
				Equal[Length[name], Inactive[integerListDistinctCount][name]],
			HoldPattern[Length[Union[Mod[name_Symbol, modulus : _Symbol | _Integer]]]] /;
				MemberQ[lists, HoldComplete[name]] && positiveExpressionQ[HoldComplete[modulus]] &&
				FreeQ[rebound, HoldComplete[modulus]] :> Inactive[residueClassCount][name, modulus],
			HoldPattern[AllTrue[Prime[Range[PrimePi[Length[bound_Symbol]]]],
				Function[Less[Length[Union[Mod[name_Symbol, Slot[1]]]], Slot[1]]]]] /;
				MemberQ[$countingConstants, HoldComplete[PrimePi]] &&
				MemberQ[lists, HoldComplete[bound]] && MemberQ[lists, HoldComplete[name]] :>
				Inactive[missingPrimeResidues][name, Length[bound]],
			HoldPattern[Length[(DeleteDuplicates | Union)[name_Symbol]]] /; MemberQ[lists, HoldComplete[name]] :>
				Inactive[integerListDistinctCount][name],
			HoldPattern[Total[Differences[name_Symbol]^2]] /; MemberQ[lists, HoldComplete[name]] :>
				Inactive[integerListVariation][name],
			HoldPattern[Total[Power[name_Symbol, k : _Integer | _Symbol]]] /;
				MemberQ[lists, HoldComplete[name]] && positiveExpressionQ[HoldComplete[k]] &&
				FreeQ[rebound, HoldComplete[k]] :> Inactive[integerListPowerSum][name, k]
		}]
	]
]

integerListMinimum::usage = "integerListMinimum marks the minimum of a nonempty integer list."
integerListMaximum::usage = "integerListMaximum marks the maximum of a nonempty integer list."
integerListDistinctCount::usage = "integerListDistinctCount marks the number of distinct entries in an integer list."
integerListVariation::usage = "integerListVariation marks the sum of the squares of consecutive differences in an integer list."
integerListPowerSum::usage = "integerListPowerSum marks the sum of a positive power of each integer in a list."

(* a statement's idioms, with the names of its left side that take integers alone, n of n_Integer, n_Integer?Positive
   or n_Integer /; condition, for the idioms equal to their forms on the integers alone, those that take positive
   integers alone, n of n_Integer?Positive, for the idioms of divisors, and those that take natural numbers alone, n of
   n_Integer?NonNegative or n_Integer?Positive, for the idioms of digits; the iterators of its sums, products, tables
   and quantifiers over a Range are natural or positive by their lower bounds (rangeIterators), and the conditions of
   its left side (leftConditions), which hold wherever its right side is evaluated, make its integer names natural
   where they bound them below by a natural number and give the upper bounds they say, as 1 <= k <= n does of k; then
   its exact quotients *)
idiomsRewrittenIn[HoldComplete[SetDelayed[lhs_, rhs_]]] := With[
	{
		integers = DeleteDuplicates[Cases[HoldComplete[lhs], Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]] :> HoldComplete[symbol], {0, Infinity}]],
		positives = DeleteDuplicates[Cases[HoldComplete[lhs], Verbatim[PatternTest][Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]], Positive] :> HoldComplete[symbol], {0, Infinity}]],
		naturals = DeleteDuplicates[Cases[HoldComplete[lhs], Verbatim[PatternTest][Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]], NonNegative | Positive] :> HoldComplete[symbol], {0, Infinity}]],
		iterators = KeyDrop[rangeIterators[HoldComplete[rhs]], Cases[HoldComplete[lhs], Verbatim[Pattern][symbol_Symbol, _] :> HoldComplete[symbol], {0, Infinity}]]
	},
	Block[
		{
			$untypedArguments = Cases[HoldComplete[lhs], Verbatim[Pattern][name_Symbol, Verbatim[Blank][]] :> HoldPattern[name], Infinity],
			$positiveNames = Fold[
				Function[{names, condition}, positiveUnder[condition, Complement[integers, reboundNames[HoldComplete[rhs]]], names]],
				Union[positives, Keys[Select[iterators, Positive]]],
				leftConditions[HoldComplete[lhs]]
			],
			$naturalNames = Fold[
				Function[{names, condition}, naturalUnder[condition, Complement[integers, reboundNames[HoldComplete[rhs]]], names]],
				Union[naturals, Keys[iterators]],
				leftConditions[HoldComplete[lhs]]
			],
			$upperBounds = Fold[Function[{bounds, condition}, upperBoundsUnder[condition, bounds]], <||>, leftConditions[HoldComplete[lhs]]],
			$lowerBounds = lowerBoundsOf[positives, naturals, iterators, leftConditions[HoldComplete[lhs]], Complement[integers, reboundNames[HoldComplete[rhs]]]]
		},
		uncertainDivisionsInactive[
			exactQuotientsRewritten[
				ReplaceAll[
					Replace[
						{idiomsReplaced[integerListConditions[HoldComplete[lhs]], integers], guardedIdiomsReplaced[integerListOperations[HoldComplete[lhs], HoldComplete[rhs]], integers, Complement[integers, reboundNames[HoldComplete[rhs]]]]},
						{HoldComplete[left_], HoldComplete[right_]} :> HoldComplete[rewrittenDefinition[left, right]]
					],
					rewrittenDefinition -> SetDelayed
				],
				integers
			],
			integers
		]
	]
]

(* the held statement with each division of integers left after its exact quotients, x/d, x d^-k or Divide[x, d] of a
   divisor d of integer names and literals, inert where d is not known other than 0 (uncertainDivisorQ), so that the
   statement is an axiom there: Wolfram's x/0 is ComplexInfinity and 0/0 Indeterminate, which no rational is, and the
   inverse of 0 among the rationals is 0. A divisor of other names, as reals, stays. The statement is built with an
   inert head and given SetDelayed after, as exactQuotientsRewritten does *)
uncertainDivisionsInactive[statement : HoldComplete[SetDelayed[lhs_, rhs_]], integers_List] := With[
	{
		right = ReplaceAll[HoldComplete[rhs], {
			(HoldPattern[Power[divisor_, exponent_Integer?Negative]] /; uncertainDivisorQ[HoldComplete[divisor], integers]) :> Inactive[Power][divisor, exponent],
			(HoldPattern[Divide[dividend_, divisor_]] /; uncertainDivisorQ[HoldComplete[divisor], integers]) :> Inactive[Divide][dividend, divisor]
		}]
	},
	If[ right === HoldComplete[rhs],
		statement,
		ReplaceAll[Replace[right, HoldComplete[changed_] :> HoldComplete[rewrittenDefinition[lhs, changed]]], rewrittenDefinition -> SetDelayed]
	]
]
uncertainDivisionsInactive[statement_, _List] := statement

(* whether a held divisor is one of integer names and literals alone that is not known other than 0 (nonzeroFactorQ) *)
uncertainDivisorQ[divisor_HoldComplete, integers_List] := ! nonzeroFactorQ[divisor] && AllTrue[
	Cases[divisor, name_Symbol :> HoldComplete[name], {-1}, Heads -> False],
	Function[name, MemberQ[Join[integers, $naturalNames, $positiveNames], name]]
]

(* whether a held divisor is known other than 0 by its form: a literal other than 0 or an expression known positive
   (nonzeroDivisorQ), a factorial, which is never 0, and a product, a power or the absolute value of such *)
nonzeroFactorQ[held_HoldComplete] := nonzeroDivisorQ[held] || Replace[held, {
	HoldComplete[(Factorial | Factorial2)[_]] -> True,
	HoldComplete[Times[parts__]] :> AllTrue[heldParts[HoldComplete[parts]], nonzeroFactorQ],
	HoldComplete[Power[base_, _]] :> nonzeroFactorQ[HoldComplete[base]],
	HoldComplete[Abs[part_]] :> nonzeroFactorQ[HoldComplete[part]],
	_ -> False
}]

(* the held code with its idioms rewritten (idiomRewritten), each replaced as it is written, Verbatim, since Count's
   argument is a pattern itself *)
idiomsReplaced[held_HoldComplete, integers_List] := ReplaceAll[held, Map[
	Function[idiom, Replace[{idiom, idiomRewritten[idiom, integers]}, {{same_, same_} -> Nothing, {HoldComplete[old_], HoldComplete[new_]} :> (HoldPattern[Verbatim[old]] :> new)}]],
	DeleteDuplicates[Cases[held, idiom : $idiom :> HoldComplete[idiom], {0, Infinity}]]
]]

(* the held right side of a definition with its idioms rewritten, each where it is (idiomReplacement), and in the parts
   of the code that is no idiom (guardedPartsReplaced) the integer names guarded, which no construct in the right side
   binds again, counted natural where the conditions they are under bound them below by a natural number, and the upper
   bounds of the iterators known where they iterate *)
guardedIdiomsReplaced[held_HoldComplete, integers_List, guarded_List] := Replace[
	idiomReplacement[held, integers],
	None :> guardedPartsReplaced[held, integers, guarded]
]

(* the held code rewritten as the idiom it is (idiomRewritten), None where it is no idiom or its rewriting gives it back;
   the pattern $idiom goes into HoldComplete by With, which would hold the name itself *)
idiomReplacement[held_HoldComplete, integers_List] := With[{idiom = $idiom}, If[
	MatchQ[held, HoldComplete[idiom]],
	Replace[idiomRewritten[held, integers], same_ /; same === held -> None],
	None
]]

(* the parts of held code that is no idiom with their idioms rewritten: the branches of an If under its condition and
   its negation, the body of a right side's condition, body /; condition, under it, and the conjuncts of && and the
   disjuncts of || under the conditions of those before them, each with the integer names its conditions make natural
   (naturalUnder), as n is natural in the second conjunct of n >= 0 && IntegerQ[Sqrt[n]], whose idiom of natural numbers
   is then read there, and the upper bounds they give (upperBoundsUnder); the body of a Sum, Product or Table with the
   upper bounds of its iterators ($upperBounds); and the head and the arguments of any other expression
   (headAndArgumentsReplaced), of a Function, Module, With or Block without the bounds of the names it binds, but an
   atom, as the Rational 1/2 a With puts in a definition, which matches head_[arguments___] *)
guardedPartsReplaced[HoldComplete[If[condition_, then_, else_]], integers_List, guarded_List] := Replace[
	{
		guardedIdiomsReplaced[HoldComplete[condition], integers, guarded],
		underCondition[HoldComplete[condition], guarded, HoldComplete[then], integers],
		underCondition[HoldComplete[Not[condition]], guarded, HoldComplete[else], integers]
	},
	{HoldComplete[test_], HoldComplete[yes_], HoldComplete[no_]} :> HoldComplete[If[test, yes, no]]
]
guardedPartsReplaced[HoldComplete[Verbatim[Condition][body_, condition_]], integers_List, guarded_List] := Replace[
	{underCondition[HoldComplete[condition], guarded, HoldComplete[body], integers], guardedIdiomsReplaced[HoldComplete[condition], integers, guarded]},
	{HoldComplete[rewrittenBody_], HoldComplete[rewrittenCondition_]} :> ReplaceAll[HoldComplete[conditionOf[rewrittenBody, rewrittenCondition]], conditionOf -> Condition]
]
guardedPartsReplaced[HoldComplete[(junction : And | Or)[parts__]], integers_List, guarded_List] := Replace[
	Join @@ First[Fold[
		Function[{state, part}, Replace[state, {done_List, naturals_List, positives_List, bounds_Association} :> With[
			{condition = If[junction === And, part, negatedCondition[part]]},
			{
				Append[done, Block[{$naturalNames = naturals, $positiveNames = positives, $upperBounds = bounds}, guardedIdiomsReplaced[part, integers, guarded]]],
				naturalUnder[condition, guarded, naturals],
				positiveUnder[condition, guarded, positives],
				upperBoundsUnder[condition, bounds]
			}
		]]],
		{{}, $naturalNames, $positiveNames, $upperBounds},
		heldParts[HoldComplete[parts]]
	]],
	HoldComplete[rewritten___] :> HoldComplete[junction[rewritten]]
]
guardedPartsReplaced[HoldComplete[(construct : Sum | Product | Table)[body_, iterators__]], integers_List, guarded_List] := Replace[
	{
		Block[{$upperBounds = Join[$upperBounds, iteratorBounds[HoldComplete[iterators]]]}, guardedIdiomsReplaced[HoldComplete[body], integers, guarded]],
		Join @@ Map[Function[iterator, guardedIdiomsReplaced[iterator, integers, guarded]], heldParts[HoldComplete[iterators]]]
	},
	{HoldComplete[rewrittenBody_], HoldComplete[rewrittenIterators___]} :> HoldComplete[construct[rewrittenBody, rewrittenIterators]]
]
(* Only the step of a fold binds the range element. In particular a selection over Range[n] can
   test PrimeOmega at the element because it starts at 1. Keep the initial value and bound outside. *)
guardedPartsReplaced[HoldComplete[Fold[Function[{value_Symbol, element_Symbol}, body_], initial_, range : Range[_] | Range[1, _]]], integers_List, guarded_List] /;
	! MemberQ[reboundNames[HoldComplete[body]], HoldComplete[element]] := Replace[
	{
		Block[{$positiveNames = Append[$positiveNames, HoldComplete[element]], $naturalNames = Append[$naturalNames, HoldComplete[element]]},
			guardedIdiomsReplaced[HoldComplete[Function[{value, element}, body]], integers, guarded]
		],
		guardedIdiomsReplaced[HoldComplete[initial], integers, guarded],
		guardedIdiomsReplaced[HoldComplete[range], integers, guarded]
	},
	{HoldComplete[step_], HoldComplete[start_], HoldComplete[bounds_]} :> HoldComplete[Fold[step, start, bounds]]
]
guardedPartsReplaced[held : HoldComplete[(Function | Module | With | Block)[___]], integers_List, guarded_List] := Block[
	{$upperBounds = KeyDrop[$upperBounds, Replace[boundNames[held], Verbatim[HoldPattern][symbol_] :> HoldComplete[symbol], {1}]]},
	headAndArgumentsReplaced[held, integers, guarded]
]
guardedPartsReplaced[held : HoldComplete[_[___]], integers_List, guarded_List] /; Replace[held, HoldComplete[expression_] :> ! AtomQ[Unevaluated[expression]]] :=
	headAndArgumentsReplaced[held, integers, guarded]
guardedPartsReplaced[held_HoldComplete, _List, _List] := held

(* held code with its idioms rewritten (guardedIdiomsReplaced) where a condition holds: with the integer names it makes
   natural and the bounds it gives without rebinding those names *)
underCondition[condition_HoldComplete, guarded_List, held_HoldComplete, integers_List] := Block[
	{
		$naturalNames = naturalUnder[condition, guarded, $naturalNames],
		$positiveNames = positiveUnder[condition, guarded, $positiveNames],
		$upperBounds = upperBoundsUnder[condition, $upperBounds],
		$lowerBounds = lowerBoundsOf[{}, {}, $lowerBounds, {condition}, guarded]
	},
	guardedIdiomsReplaced[held, integers, guarded]
]

(* Rewrite the head and arguments in one held sequence. For {} or f[] the head alone still gives a
   HoldComplete. Joining the arguments separately would give an ordinary empty list and lose the statement. *)
headAndArgumentsReplaced[HoldComplete[head_[arguments___]], integers_List, guarded_List] := Replace[
	Join @@ Prepend[
		Map[Function[argument, guardedIdiomsReplaced[argument, integers, guarded]], heldParts[HoldComplete[arguments]]],
		guardedIdiomsReplaced[HoldComplete[head], integers, guarded]
	],
	HoldComplete[rewrittenHead_, rewrittenArguments___] :> HoldComplete[rewrittenHead[rewrittenArguments]]
]

(* the upper bounds of the iterators of a Sum, Product or Table, each HoldComplete[name] -> {HoldComplete[upper]}, of
   {name, upper} and {name, lower, upper}, over which name is at most upper; an iterator over a list of values has none.
   An iterator's bounds replace those of the name outside, which is another *)
iteratorBounds[HoldComplete[iterators___]] := Association[Cases[
	heldParts[HoldComplete[iterators]],
	HoldComplete[{name_Symbol, upper_} | {name_Symbol, _, upper_}] /; ! MatchQ[Unevaluated[upper], _List] :> (HoldComplete[name] -> {HoldComplete[upper]})
]]

(* the upper bounds known where a condition holds: those known, and those it gives (conditionUpperBounds) *)
upperBoundsUnder[condition_HoldComplete, bounds_Association] := Merge[{bounds, conditionUpperBounds[condition]}, Catenate]

(* the upper bounds a held condition gives names where it holds, each HoldComplete[name] -> {HoldComplete[upper], ...}:
   k <= e or k < e, e >= k or e > k, of a name k, their negations, and those of each conjunct *)
conditionUpperBounds[HoldComplete[And[conditions__]]] := Merge[Map[conditionUpperBounds, heldParts[HoldComplete[conditions]]], Catenate]
conditionUpperBounds[HoldComplete[(LessEqual | Less)[name_Symbol, upper_] | (GreaterEqual | Greater)[upper_, name_Symbol]]] := <|HoldComplete[name] -> {HoldComplete[upper]}|>
conditionUpperBounds[HoldComplete[Not[(GreaterEqual | Greater)[name_Symbol, upper_] | (LessEqual | Less)[upper_, name_Symbol]]]] := <|HoldComplete[name] -> {HoldComplete[upper]}|>
conditionUpperBounds[_HoldComplete] := <||>

(* the upper bounds of the names around the idiom being rewritten, by the iterators (iteratorBounds) and the conditions
   (upperBoundsUnder) it is under, each HoldComplete[name] -> the list of its bounds; none outside them *)
$upperBounds = <||>

(* the least values known of the statement's names, each HoldComplete[name] -> the greatest lower bound known: 1 of a
   positive name, 0 of a natural one, the lower bound of an iterator, and the literal bounds that the conditions of the
   left side give its integer names that the right side does not bind again (lowerBoundsOf); none outside a statement *)
$lowerBounds = <||>

lowerBoundsOf[positives_List, naturals_List, iterators_Association, conditions_List, integers_List] := Merge[
	Join[
		Map[Function[name, <|name -> 1|>], positives],
		Map[Function[name, <|name -> 0|>], naturals],
		{iterators},
		Cases[Catenate[Map[integerConditionBounds, conditions]], {name_HoldComplete, HoldComplete[bound_Integer]} /; MemberQ[integers, name] :> <|name -> bound|>]
	],
	Max
]

(* the names that the constructs in held code bind (boundNames), each HoldComplete[name] *)
reboundNames[held_HoldComplete] := Replace[
	Catenate[Map[boundNames, Cases[held, construct : (Function | Module | With | Block | Table | Sum | Product | Do)[___] :> HoldComplete[construct], {0, Infinity}]]],
	Verbatim[HoldPattern][symbol_] :> HoldComplete[symbol],
	{1}
]

(* the iterators of a held right side that are natural numbers, each HoldComplete[name] -> the least lower bound it
   has: of Sum, Product and Table over {k, l, m} or {k, m}, from 1, and the variable of the predicate of AllTrue, AnyTrue
   or NoneTrue over Range[l, m] or Range[m], where l is a natural literal; an iterator over a list of values is none *)
rangeIterators[held_HoldComplete] := Select[
	GroupBy[
		Join[
			Cases[held, HoldPattern[(Sum | Product | Table)[_, {name_Symbol, lower_Integer, Except[_List]}]] :> {HoldComplete[name], lower}, {0, Infinity}],
			Cases[held, HoldPattern[(Sum | Product | Table)[_, {name_Symbol, Except[_List]}]] :> {HoldComplete[name], 1}, {0, Infinity}],
			Cases[held, HoldPattern[(AllTrue | AnyTrue | NoneTrue)[Range[lower_Integer, _], Function[name_Symbol | {name_Symbol}, _]]] :> {HoldComplete[name], lower}, {0, Infinity}],
			Cases[held, HoldPattern[(AllTrue | AnyTrue | NoneTrue)[Range[_], Function[name_Symbol | {name_Symbol}, _]]] :> {HoldComplete[name], 1}, {0, Infinity}]
		],
		First -> Last,
		Min
	],
	NonNegative
]

(* the names of the statement's left side that take positive integers alone, and natural numbers alone, each
   HoldComplete[name] *)
$positiveNames = {}
$naturalNames = {}
$untypedArguments::usage = "$untypedArguments holds patterns for the arguments of the current definition with an unrestricted blank."
$untypedArguments = {}

(* A compound expression such as Abs[x] or Mod[x, 5] can have
   a numerical outer head even when the argument has no known type. *)
restrictedArgumentsQ::usage = "restrictedArgumentsQ[expression] tests whether the held expression is free of arguments with an unrestricted blank."

restrictedArgumentsQ[expression_HoldComplete] := AllTrue[$untypedArguments, Function[name, FreeQ[expression, name]]]

idiomsRewrittenIn[statement_] := statement

$idiom = HoldPattern[
	EdgeCount[TuranGraph[_, _]] | Table[_, {__}] | NestList[_, _, _] |
	Boole[_] | (Floor | Ceiling)[product_Times /; quotientParts[productFactors[HoldComplete[product]]] =!= None] | Total[Table[_, _List]] |
		Select[Range[__] | Divisors[_], _] | Length[Select[Range[__], _Function | _Symbol]] | Count[Range[__], Verbatim[Condition][Verbatim[Pattern][_Symbol, Verbatim[Blank][]], _]] |
		Count[Range[__], Verbatim[PatternTest][Verbatim[Blank][], _Symbol | _Function]] | CoprimeQ[_, _] |
		Total[Select[Range[__], _]] | Apply[Plus | Times, Select[Range[__], _]] | (Sum | Product)[_, {_Symbol, Select[Range[__] | Divisors[_], _]}] | (product_Times /; namedQuotientQ[HoldComplete[product]]) | Sum[If[_, 1, 0], {_Symbol, __}] |
		Total[Range[__]] | Apply[Plus | Times | LCM | GCD, Range[__] | Table[_, _List]] |
		Apply[Times, Prime[Range[PrimePi[_]]] | Map[Prime, Range[PrimePi[_]]]] | Times[_, Apply[Times, Map[_Function, _]]] | Union[_PowerMod] | Factor[_] | Switch[_, __] |
		Differences[Prime[Range[_, _]]] | Max[Differences[Prime[Range[PrimePi[_]]]]] |
		Prime[Range[PrimePi[_]]] | Map[Prime, Range[PrimePi[_]]] |
		(Total | Length)[Divisors[_]] | Apply[Plus, Divisors[_]] | DivisorSigma[_, _] | (PrimeNu | PrimeOmega | Prime)[_] |
		(Length | Total | Max | Min | First | Last)[FactorInteger[_] | Map[First | Last, FactorInteger[_]] | Part[FactorInteger[_], All, 1 | 2] | (First | Last)[Transpose[FactorInteger[_]]] | Part[Transpose[FactorInteger[_]], 1 | 2]] |
		Apply[Plus | Times | GCD | LCM, Map[First | Last, FactorInteger[_]] | Part[FactorInteger[_], All, 1 | 2] | (First | Last)[Transpose[FactorInteger[_]]] | Part[Transpose[FactorInteger[_]], 1 | 2]] |
		Part[FactorInteger[_], 1 | -1, 1] | First[(First | Last)[FactorInteger[_]]] | Part[(First | Last)[FactorInteger[_]], 1] |
		(Total | Max | Min)[Map[_, FactorInteger[_]] | MapApply[_, FactorInteger[_]] | Apply[_, FactorInteger[_], {1}]] |
		Apply[Plus | Times | GCD | LCM, Map[_, FactorInteger[_]] | MapApply[_, FactorInteger[_]] | Apply[_, FactorInteger[_], {1}]] |
		Apply[And, MapThread[_Function, {_, Most[_FoldList]}]] |
		Verbatim[With][{Verbatim[Set][_Symbol, _FactorInteger]}, Apply[And, _MapThread]] |
		Verbatim[With][{Verbatim[Set][_Symbol, Times[_Symbol, Power[_, -1]]]}, Or[_, AllTrue[_FactorInteger, _Function]]] |
		Apply[Plus | Times | GCD | LCM, _Plus] | (AllTrue | AnyTrue | NoneTrue)[Except[_Range], _] |
		Total[_Symbol[_]] | Apply[Plus | Times, _Symbol[_]] |
		Times[_, Power[Power[_Integer, IntegerExponent[_, _Integer]], -1]] | Times[Power[Power[_Integer, IntegerExponent[_, _Integer]], -1], _] |
		Quotient[_, Power[_Integer, IntegerExponent[_, _Integer]]] |
		(Sum | Product)[_, {_Symbol, Divisors[_]}] | DivisorSum[_, _] | DivisorSum[_, _, _] | Total[Map[_, Divisors[_]] | Power[Divisors[_], _]] |
		Length[Select[Divisors[_], _]] | Count[Divisors[_], _] | Sum[If[Divisible[_, _Symbol], _, 0], {_Symbol, __}] |
		(Total | Length | First | Last | Max | Min)[IntegerDigits[_] | IntegerDigits[_, _Integer]] | Apply[Plus | Times, IntegerDigits[_] | IntegerDigits[_, _Integer]] |
		DigitSum[_] | DigitSum[_, _] | Total[IntegerDigits[_, _Symbol]] | Apply[Plus, IntegerDigits[_, _Symbol]] |
		Total[Map[_, IntegerDigits[_] | IntegerDigits[_, _Integer]]] | Apply[Plus | Times, Map[_, IntegerDigits[_] | IntegerDigits[_, _Integer]]] | PalindromeQ[_] |
		Apply[Times, DeleteCases[IntegerDigits[_] | IntegerDigits[_, _Integer], _Integer]] | LiouvilleLambda[_] |
		(Equal | SameQ)[IntegerDigits[_] | IntegerDigits[_, _Integer], Reverse[IntegerDigits[_] | IntegerDigits[_, _Integer]]] |
		(Equal | SameQ)[Reverse[IntegerDigits[_] | IntegerDigits[_, _Integer]], IntegerDigits[_] | IntegerDigits[_, _Integer]] |
		Total[Power[IntegerDigits[_] | IntegerDigits[_, _Integer], _]] | Count[IntegerDigits[_] | IntegerDigits[_, _Integer], _Integer] | DigitCount[___] |
		FromDigits[Reverse[IntegerDigits[_]]] | FromDigits[Reverse[IntegerDigits[_, _Integer]], _Integer] |
		FromDigits[IntegerDigits[_] | IntegerDigits[_, _Integer]] | FromDigits[IntegerDigits[_] | IntegerDigits[_, _Integer], _Integer] |
		(IntegerReverse | IntegerLength | IntegerExponent)[_] | (IntegerReverse | IntegerLength | IntegerExponent)[_, _Integer] | IntegerExponent[_, _] |
		IntegerReverse[_, _] | IntegerReverse[_, _, _] | NumberDigit[_, _, _] | PrimitiveRoot[___] | NextPrime[_, _] |
		IntegerDigits[_, _] | IntegerDigits[_, _, _] | Divisors[_] | QuotientRemainder[_, _] | FrobeniusSolve[_, _] | PowersRepresentations[_, _, _] |
		FromContinuedFraction[_] | FareySequence[_] | FareySequence[_, _] | NumberDecompose[_, _] |
		Floor[_Symbol | Sqrt[_] | Power[_, _]] | SameQ[Max[_Intersection], _Integer] | Floor[Log[_Integer, _] | Log2[_] | Log10[_]] | Multinomial[___] | BitShiftRight[_] | (BitShiftRight | BitShiftLeft)[_, _] |
		IntegerQ[Sqrt[_]] | (Fibonacci | LucasL)[_, _] | MemberQ[{__Integer} | _Fold | _NestWhileList, _] | (Min | Max)[_, __] |
		(Sum | Product | Table)[_, _List, __List] | (AllTrue | AnyTrue | NoneTrue)[_Range, Function[_]] |
		(LessEqual | Less | GreaterEqual | Greater | Equal)[_, _, __] | Inequality[_, _, _, __] | (Sum | Product)[_, {_Symbol, _Integer, Except[_List]}] |
		NestWhileList[_, _, _, All, _] | IntegerPart[NestWhile[_, _, _, 2]] | NestWhile[_, _, _] | (Length | Last)[NestWhileList[_, _, _]] |
		Module[{__}, _CompoundExpression]
]

(* With n = k q + r, the k parts have q vertices each and r of them
   have one more. Among all pairs, k Binomial[q, 2] + r q share a part. *)
idiomRewritten[HoldComplete[EdgeCount[TuranGraph[vertices_, parts_]]], _] /;
	restrictedArgumentsQ[HoldComplete[vertices, parts]] &&
	positiveExpressionQ[HoldComplete[vertices]] && positiveExpressionQ[HoldComplete[parts]] :=
	HoldComplete[Binomial[vertices, 2] - parts Binomial[Quotient[vertices, parts], 2] - Mod[vertices, parts] Quotient[vertices, parts]]

(* The number of entries, before arithmetic on natural numbers could
   truncate a negative upper bound. In particular k = 0, ..., n - 1
   has n entries even at n = 0. *)
idiomRewritten[HoldComplete[Table[value_, {index_Symbol, upper_}]], integers_List] :=
	tableReading[HoldComplete[value], HoldComplete[index], 1, HoldComplete[upper], integers]
idiomRewritten[HoldComplete[Table[value_, {index_Symbol, start : 0 | 1, upper_}]], integers_List] :=
	tableReading[HoldComplete[value], HoldComplete[index], start, HoldComplete[upper], integers]

tableReading::usage = "tableReading[value, index, lower, upper, integers] reads the entries of a table over an interval starting at zero or one."

tableReading[body : HoldComplete[value_], name : HoldComplete[index_], start_, upper_, integers_] :=
	Replace[tableLength[start, upper], {
		HoldComplete[count_] /; ! MemberQ[integers, name] && tableEntryQ[body, name, integers] :>
			HoldComplete[Inactive[tabulation][Function[{index}, value], start, count]],
		_ -> None
	}]

tableLength::usage = "tableLength[start, upper] gives the number of entries of a table ending at upper, or None."

tableLength[0, HoldComplete[Plus[n_Symbol, -1] | Subtract[n_Symbol, 1]]] /; MemberQ[$naturalNames, HoldComplete[n]] := HoldComplete[n]
tableLength[0, HoldComplete[-1]] := HoldComplete[0]
tableLength[start_, upper : HoldComplete[n_]] /; MatchQ[upper, HoldComplete[_Integer?NonNegative]] || MemberQ[$naturalNames, upper] :=
	If[start === 0, HoldComplete[n + 1], upper]
tableLength[_, _] := None

tableEntryQ::usage = "tableEntryQ[value, index, integers] tests for a polynomial or a number sequence defined at every natural index."

tableEntryQ[HoldComplete[(BernoulliB | Fibonacci | LucasL | Factorial | BellB | CatalanNumber | Subfactorial | PrimePi | DigitSum | IntegerDigits)[index_Symbol]], HoldComplete[index_Symbol], _] := True
tableEntryQ[held_HoldComplete, index_HoldComplete, integers_List] := integerPolynomialQ[held, Append[integers, index]] && FreeQ[held, HoldPattern[Power[_, 0]]]

(* Record the parity of the length of the current run. An odd run
   followed by a different digit can no longer be extended. *)
idiomRewritten[HoldComplete[AllTrue[Cases[Split[IntegerDigits[n_, b_]],
	Verbatim[RuleDelayed][Verbatim[Pattern][run_Symbol, {Verbatim[Repeated][digit_Integer?NonNegative]}], Length[run_Symbol]]
], EvenQ]], _] /;
	restrictedArgumentsQ[HoldComplete[n, b]] &&
	naturalExpressionQ[HoldComplete[n], $naturalNames] && atLeastTwoQ[HoldComplete[b]] &&
	MemberQ[$countingConstants, HoldComplete[IntegerDigits]] :=
	HoldComplete[Inactive[evenDigitRuns][IntegerDigits[n, b], digit]]

(* Preserve the initial entry. An iteration with n - 1 steps has n
   entries only for a positive n. *)
idiomRewritten[HoldComplete[NestList[Function[Times[1, Power[Plus[Times[2, Floor[Slot[1]]], 1, Times[-1, Slot[1]]], -1]]],
	1, Plus[n_Symbol, -1]]], _] /; MemberQ[$positiveNames, HoldComplete[n]] :=
	HoldComplete[Inactive[rationalSuccessors][n]]
idiomRewritten[HoldComplete[NestList[Function[row_Symbol, FoldList[Plus, Last[row_Symbol], row_Symbol]], {1}, Plus[n_Symbol, -1]]], _] /;
	MemberQ[$positiveNames, HoldComplete[n]] :=
	HoldComplete[Inactive[partialSumRows][n]]

idiomRewritten[HoldComplete[Boole[condition_]], _] := HoldComplete[If[condition, 1, 0]]
(* Quotient[x, y] is Floor[x/y] for real numbers too, x and y the products of the factors and of the divisors *)
idiomRewritten[HoldComplete[Floor[product_Times]], _] :=
	Replace[quotientParts[productFactors[HoldComplete[product]]], {{HoldComplete[x_], HoldComplete[y_]} :> HoldComplete[Quotient[x, y]], None -> HoldComplete[Floor[product]]}]
(* Ceiling[x/k] is Quotient[x + k - 1, k] for an integer x alone: a polynomial of names that take integers *)
idiomRewritten[HoldComplete[Ceiling[product_Times]], integers_List] := Replace[
	quotientParts[productFactors[HoldComplete[product]]],
	{
		{HoldComplete[x_], HoldComplete[k_Integer]} /; k > 0 && integerPolynomialQ[HoldComplete[x], integers] :> With[{less = k - 1}, HoldComplete[Quotient[x + less, k]]],
		_ -> HoldComplete[Ceiling[product]]
	}
]
idiomRewritten[HoldComplete[Total[Table[body_, iterator_List]]], _] := HoldComplete[Sum[body, iterator]]
(* the sum and the product of a table, Plus @@ Table[body, iterator] and Times @@ Table[...], and of a range, Total[Range[...]],
   Plus @@ Range[...] and Times @@ Range[...], as Sum and Product over its iterator, for a range a name of its own;
   each is 0 or 1 where it is empty, as Plus[] and Times[] are *)
idiomRewritten[HoldComplete[Apply[Plus, Table[body_, iterator_List]]], _] := HoldComplete[Sum[body, iterator]]
idiomRewritten[HoldComplete[Apply[Times, Table[body_, iterator_List]]], _] := HoldComplete[Product[body, iterator]]
idiomRewritten[HoldComplete[Total[Range[bounds__]] | Apply[Plus, Range[bounds__]]], _] := rangeOperation[Sum, HoldComplete[bounds]]
idiomRewritten[HoldComplete[Apply[Times, Range[bounds__]]], _] := rangeOperation[Product, HoldComplete[bounds]]
(* Factoring an exact numeric polynomial leaves its value unchanged. Keep
   symbolic arguments and possible poles outside this reading. *)
idiomRewritten[HoldComplete[Factor[polynomial_]], integers_List] /;
	rationalPolynomialQ[HoldComplete[polynomial], integers] := HoldComplete[polynomial]

rationalPolynomialQ::usage = "rationalPolynomialQ[expression, integers] tests for a polynomial with rational coefficients in names of integer type."

rationalPolynomialQ[HoldComplete[_Integer | _Rational], _] := True
rationalPolynomialQ[name : HoldComplete[_Symbol], integers_] := MemberQ[integers, name]
rationalPolynomialQ[HoldComplete[(Plus | Times | Minus | Subtract)[terms__]], integers_] :=
	AllTrue[heldParts[HoldComplete[terms]], Function[term, rationalPolynomialQ[term, integers]]]
rationalPolynomialQ[HoldComplete[Power[n_Integer, _Integer?Negative]], _] := n =!= 0
rationalPolynomialQ[HoldComplete[Power[value_, _Integer?Positive]], integers_] := rationalPolynomialQ[HoldComplete[value], integers]
rationalPolynomialQ[_, _] := False

(* A common positive divisor divides the positive argument and the other
   integer. Enumerate the divisors of the positive one so an exact quotient
   by the bound divisor is visible to the existing sum reading. *)
idiomRewritten[HoldComplete[(operation : Sum | Product)[body_, {divisor_Symbol, Divisors[GCD[a_Symbol, b_Symbol]]}]], integers_List] /;
	FreeQ[HoldComplete[a, b], HoldPattern[divisor]] &&
		MemberQ[integers, HoldComplete[a]] && MemberQ[integers, HoldComplete[b]] &&
		(positiveExpressionQ[HoldComplete[a]] || positiveExpressionQ[HoldComplete[b]]) := With[
	{neutral = If[operation === Sum, 0, 1]},
	If[ positiveExpressionQ[HoldComplete[b]],
		HoldComplete[operation[If[Divisible[a, divisor], body, neutral], {divisor, Divisors[b]}]],
		HoldComplete[operation[If[Divisible[b, divisor], body, neutral], {divisor, Divisors[a]}]]
	]
]

(* Listing the first PrimePi[n] primes is selecting the primes up to n. *)
idiomRewritten[HoldComplete[Prime[Range[PrimePi[upper_]]] | Map[Prime, Range[PrimePi[upper_]]]], _] /;
	restrictedArgumentsQ[HoldComplete[upper]] &&
	MemberQ[$countingConstants, HoldComplete[PrimePi]] && naturalExpressionQ[HoldComplete[upper], $naturalNames] :=
	HoldComplete[Select[Range[upper], PrimeQ]]

(* The first two primes are 2 and 3. Only a bound of at least 3 gives
   a nonempty list of gaps. Compare each new gap with the largest so far. *)
idiomRewritten[HoldComplete[Max[Differences[Prime[Range[PrimePi[upper_Symbol]]]]]], _] /;
	MemberQ[$countingConstants, HoldComplete[PrimePi]] && Lookup[$lowerBounds, Key[HoldComplete[upper]], 0] >= 3 := With[
	{largest = Unique[primeGap], index = Unique[primeIndex]},
	HoldComplete[Fold[Function[{largest, index},
		If[index < PrimePi[upper] && largest < Subtract[Prime[index + 1], Prime[index]],
			Subtract[Prime[index + 1], Prime[index]], largest]
	], 0, Range[upper]]]
]

(* The consecutive differences of the primes from lower to upper have
   indices lower through upper - 1. Subtraction is exact since primes increase. *)
idiomRewritten[HoldComplete[Differences[Prime[Range[lower_, upper_]]]], _] /;
	restrictedArgumentsQ[HoldComplete[lower, upper]] &&
	positiveExpressionQ[HoldComplete[lower]] && naturalExpressionQ[HoldComplete[upper], $naturalNames] := With[
	{gaps = Unique[primeGaps], index = Unique[primeIndex]},
	HoldComplete[Fold[Function[{gaps, index},
		If[lower <= index && index < upper, Append[gaps, Subtract[Prime[index + 1], Prime[index]]], gaps]
	], {}, Range[upper]]]
]

(* Selecting the primes by their indices or by primality yields the same product, including the empty product. *)
idiomRewritten[HoldComplete[Apply[Times, Prime[Range[PrimePi[upper_]]] | Map[Prime, Range[PrimePi[upper_]]]]], _] /;
	MemberQ[$countingConstants, HoldComplete[PrimePi]] && naturalExpressionQ[HoldComplete[upper], $naturalNames] :=
	selectionReduced[Product, HoldComplete[PrimeQ], HoldComplete[upper], None]
(* the greatest common divisor of a range or a table of at most two bounds, GCD @@ Range[...] and
   GCD @@ Table[body, {k, ...}], as the Fold of GCD over its range from GCD[], 0, which GCD[0, k] leaves at k of every
   natural number k; and the least common multiple, LCM @@ Range[...] and LCM @@ Table[...], as the Fold of LCM from 1,
   which LCM[1, k] leaves at k, where the range is not empty (nonEmptyRangeQ), since Wolfram's LCM[] does not evaluate *)
idiomRewritten[HoldComplete[Apply[operation : LCM | GCD, Range[bounds__]]], _] /; Length[HoldComplete[bounds]] <= 2 && (operation === GCD || nonEmptyRangeQ[HoldComplete[bounds]]) :=
	With[{value = Unique[foldValue], element = Unique[rangeElement], initial = Replace[operation, {LCM -> 1, GCD -> 0}]},
		scopesMade[HoldComplete[Fold[loopFunction[{value, element}, operation[value, element]], initial, Range[bounds]]]]
	]
idiomRewritten[HoldComplete[Apply[operation : LCM | GCD, Table[body_, {element_Symbol, bounds__}]]], _] /; Length[HoldComplete[bounds]] <= 2 && (operation === GCD || nonEmptyRangeQ[HoldComplete[bounds]]) :=
	With[{value = Unique[foldValue], initial = Replace[operation, {LCM -> 1, GCD -> 0}]},
		scopesMade[HoldComplete[Fold[loopFunction[{value, element}, operation[value, body]], initial, Range[bounds]]]]
	]
(* the sum of the k-th powers of the divisors of a positive n, Total[Divisors[n]] or Plus @@ Divisors[n] for k = 1,
   Length[Divisors[n]] for k = 0, and DivisorSigma[k, n] of a natural number k, as DivisorSigma[k, n], the library's
   sum over the divisors. Its value at 0 is 0, where Wolfram leaves DivisorSigma unevaluated: DivisorSigma of a k not
   known natural or an n not known positive is given the compiler inactive, and not read, and Divisors of such an n
   stays, since Divisors[0] does not evaluate either *)
idiomRewritten[HoldComplete[Total[Divisors[number_]] | Apply[Plus, Divisors[number_]]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	HoldComplete[DivisorSigma[1, number]]
idiomRewritten[HoldComplete[Length[Divisors[number_]]], _] /; positiveExpressionQ[HoldComplete[number]] := HoldComplete[DivisorSigma[0, number]]
idiomRewritten[held : HoldComplete[DivisorSigma[power_, number_]], _] /; naturalExpressionQ[HoldComplete[power], $naturalNames] && positiveExpressionQ[HoldComplete[number]] :=
	held
idiomRewritten[HoldComplete[DivisorSigma[arguments__]], _] := HoldComplete[Inactive[DivisorSigma][arguments]]
(* the number of the primes that divide a positive n, distinct or with their multiplicity, PrimeNu[n] and
   PrimeOmega[n], and the n-th prime, Prime[n], as the library's, and each of an n not known positive given the compiler
   inactive, and not read, since Wolfram leaves them unevaluated at 0, where the library's are 0, 0 and 1 *)
idiomRewritten[held : HoldComplete[(PrimeNu | PrimeOmega | Prime)[number_]], _] /; positiveExpressionQ[HoldComplete[number]] := held
idiomRewritten[HoldComplete[(operation : PrimeNu | PrimeOmega | Prime)[number_]], _] := HoldComplete[Inactive[operation][number]]
(* the number of times a base b known at least 2 divides a positive e, IntegerExponent[e, b], and IntegerExponent[e] of
   b = 10, as the library's IntegerExponent where the environment declares it, so that one constant stands for the
   function, and IntegerExponent of an e not known positive or of another base given the compiler inactive, and not
   read, since Wolfram's is Infinity at 0 and unevaluated at a base below 2, where the library's is 0 and a count of
   steps; where the environment does not declare it, the idioms of digits read it as a loop. b is a literal of at least
   2 or If[x >= 2, x, k] of one (atLeastTwoQ), as the idioms of FactorInteger write the exponent of a prime p,
   IntegerExponent[e, If[p >= 2, p, 2]], so that a second round keeps it *)
idiomRewritten[HoldComplete[IntegerExponent[number_]], _] /; MemberQ[$countingConstants, HoldComplete[IntegerExponent]] && positiveExpressionQ[HoldComplete[number]] :=
	HoldComplete[IntegerExponent[number, 10]]
idiomRewritten[held : HoldComplete[IntegerExponent[number_, base_]], _] /;
	MemberQ[$countingConstants, HoldComplete[IntegerExponent]] && atLeastTwoQ[HoldComplete[base]] && positiveExpressionQ[HoldComplete[number]] := held
idiomRewritten[HoldComplete[IntegerExponent[arguments___]], _] /; MemberQ[$countingConstants, HoldComplete[IntegerExponent]] :=
	HoldComplete[Inactive[IntegerExponent][arguments]]
(* PrimitiveRoot[n] and PrimitiveRoot[n, k] of literals where Wolfram's has a value, as the library's, and elsewhere given
   the compiler inactive, and not read, since Wolfram's stays unevaluated where n has no primitive root, or none from
   k, or at k = 0, where the library's is 0; the k-th prime above n, NextPrime[n, k], of a k known positive as the
   library's, and else not read, since at k = 0 Wolfram's stays unevaluated where the library's is n *)
idiomRewritten[held : HoldComplete[PrimitiveRoot[arguments__Integer]], _] /;
	MemberQ[$countingConstants, HoldComplete[PrimitiveRoot]] && IntegerQ[Quiet[PrimitiveRoot[arguments]]] := held
idiomRewritten[HoldComplete[PrimitiveRoot[arguments___]], _] /; MemberQ[$countingConstants, HoldComplete[PrimitiveRoot]] :=
	HoldComplete[Inactive[PrimitiveRoot][arguments]]
idiomRewritten[held : HoldComplete[NextPrime[_, count_]], _] /;
	MemberQ[$countingConstants, HoldComplete[NextPrime]] && positiveExpressionQ[HoldComplete[count]] := held
idiomRewritten[HoldComplete[NextPrime[number_, count_]], _] /; MemberQ[$countingConstants, HoldComplete[NextPrime]] :=
	HoldComplete[Inactive[NextPrime][number, count]]
(* IntegerReverse[n, b], IntegerReverse[n, b, length] and NumberDigit[n, k, b] of a base b not known at least 2, where
   Wolfram's stays unevaluated and the library's computes a value, given the compiler inactive, and not read; of a base
   known at least 2 the idioms of digits or the library's constants read them *)
idiomRewritten[HoldComplete[IntegerReverse[number_, base_, rest___]], _] /;
	MemberQ[$countingConstants, HoldComplete[IntegerReverse]] && ! atLeastTwoQ[HoldComplete[base]] :=
	HoldComplete[Inactive[IntegerReverse][number, base, rest]]
idiomRewritten[HoldComplete[NumberDigit[number_, place_, base_]], _] /;
	MemberQ[$countingConstants, HoldComplete[NumberDigit]] && ! atLeastTwoQ[HoldComplete[base]] :=
	HoldComplete[Inactive[NumberDigit][number, place, base]]
(* the functions whose values are lists where Wolfram's stays unevaluated and the library's computes one, given the
   compiler inactive, and not read: IntegerDigits[n, b] and IntegerDigits[n, b, length] of a base not known at least 2,
   Divisors[n], and DivisorSum[n, f] and DivisorSum[n, f, c] beside the reading of the sum over the divisors, of an n not
   known positive, Wolfram's unevaluated at 0, QuotientRemainder[m, n] of an n neither known positive nor a literal other
   than 0, FrobeniusSolve of coefficients not a literal list of positive numbers, and PowersRepresentations[n, k, p] of
   a p not known positive *)
idiomRewritten[HoldComplete[IntegerDigits[number_, base_, rest___]], _] /;
	MemberQ[$countingConstants, HoldComplete[IntegerDigits]] && ! atLeastTwoQ[HoldComplete[base]] :=
	HoldComplete[Inactive[IntegerDigits][number, base, rest]]
idiomRewritten[HoldComplete[Divisors[number_]], _] /;
	MemberQ[$countingConstants, HoldComplete[Divisors]] && ! positiveExpressionQ[HoldComplete[number]] :=
	HoldComplete[Inactive[Divisors][number]]
idiomRewritten[HoldComplete[DivisorSum[number_, rest__]], _] /;
	MemberQ[$countingConstants, HoldComplete[DivisorSum]] && ! positiveExpressionQ[HoldComplete[number]] :=
	HoldComplete[Inactive[DivisorSum][number, rest]]
idiomRewritten[HoldComplete[QuotientRemainder[number_, divisor_]], _] /;
	MemberQ[$countingConstants, HoldComplete[QuotientRemainder]] && ! nonzeroDivisorQ[HoldComplete[divisor]] :=
	HoldComplete[Inactive[QuotientRemainder][number, divisor]]
idiomRewritten[HoldComplete[FrobeniusSolve[coefficients_, total_]], _] /;
	MemberQ[$countingConstants, HoldComplete[FrobeniusSolve]] && ! MatchQ[HoldComplete[coefficients], HoldComplete[{literals__Integer} /; Min[literals] >= 1]] :=
	HoldComplete[Inactive[FrobeniusSolve][coefficients, total]]
idiomRewritten[HoldComplete[PowersRepresentations[number_, count_, power_]], _] /;
	MemberQ[$countingConstants, HoldComplete[PowersRepresentations]] && ! positiveExpressionQ[HoldComplete[power]] :=
	HoldComplete[Inactive[PowersRepresentations][number, count, power]]
(* and of those whose values are rationals: FromContinuedFraction of other than a list of terms whose terms after the
   first are known positive, where Wolfram's may be Infinity or ComplexInfinity; FareySequence[n] of an n not known
   positive, Wolfram's Null at 0, and FareySequence[n, k] of other than literals Wolfram's gives a fraction of; and
   NumberDecompose of units not a literal list of decreasing positive numbers, where Wolfram's stays unevaluated *)
idiomRewritten[HoldComplete[FromContinuedFraction[terms_]], _] /;
	MemberQ[$countingConstants, HoldComplete[FromContinuedFraction]] && ! positiveTailQ[HoldComplete[terms]] :=
	HoldComplete[Inactive[FromContinuedFraction][terms]]
idiomRewritten[HoldComplete[FareySequence[number_]], _] /;
	MemberQ[$countingConstants, HoldComplete[FareySequence]] && ! positiveExpressionQ[HoldComplete[number]] :=
	HoldComplete[Inactive[FareySequence][number]]
idiomRewritten[held : HoldComplete[FareySequence[number_Integer, place_Integer]], _] /;
	MemberQ[$countingConstants, HoldComplete[FareySequence]] && MatchQ[Quiet[FareySequence[number, place]], _Integer | _Rational] := held
idiomRewritten[HoldComplete[FareySequence[number_, place_]], _] /; MemberQ[$countingConstants, HoldComplete[FareySequence]] :=
	HoldComplete[Inactive[FareySequence][number, place]]
idiomRewritten[HoldComplete[NumberDecompose[number_, units_]], _] /;
	MemberQ[$countingConstants, HoldComplete[NumberDecompose]] && ! decreasingUnitsQ[HoldComplete[units]] :=
	HoldComplete[Inactive[NumberDecompose][number, units]]
(* the number of digits of a natural e in a base b known at least 2, IntegerLength[e, b], and IntegerLength[e] of b = 10,
   as the library's IntegerLength where the environment declares it, 0 at 0 as Wolfram's, so that one constant stands
   for the function and the body of a loop may call it, as the sum of the digits to the power of their number does;
   elsewhere, and of another e or base, the idioms of digits read it as a loop or leave it. IntegerLength[e] is
   IntegerLength[e, 10] of every e, of an integer the meaning for integers, so that it is never a function of the base *)
idiomRewritten[HoldComplete[IntegerLength[number_]], _] /; MemberQ[$countingConstants, HoldComplete[IntegerLength]] :=
	HoldComplete[IntegerLength[number, 10]]
idiomRewritten[held : HoldComplete[IntegerLength[number_, base_]], _] /;
	MemberQ[$countingConstants, HoldComplete[IntegerLength]] && atLeastTwoQ[HoldComplete[base]] && naturalExpressionQ[HoldComplete[number], $naturalNames] := held
(* the integer logarithm of a positive e in a base b of at least 2, Floor[Log[b, e]], Floor[Log2[e]] and
   Floor[Log10[e]], the exponent of the greatest power of b at most e: one less than the number of the digits of e in
   base b, which is the number of the digits of Quotient[e, b], IntegerLength[Quotient[e, b], b], a natural number with
   no subtraction, which the rules above read as the library's or the idioms of digits as a loop *)
idiomRewritten[HoldComplete[Floor[Log[base_Integer, number_]]], _] /; base >= 2 && positiveExpressionQ[HoldComplete[number]] :=
	HoldComplete[IntegerLength[Quotient[number, base], base]]
idiomRewritten[HoldComplete[Floor[Log2[number_]]], _] /; positiveExpressionQ[HoldComplete[number]] := HoldComplete[IntegerLength[Quotient[number, 2], 2]]
idiomRewritten[HoldComplete[Floor[Log10[number_]]], _] /; positiveExpressionQ[HoldComplete[number]] := HoldComplete[IntegerLength[Quotient[number, 10], 10]]
(* the multinomial coefficient of natural numbers, Multinomial[a1, ..., ak] = (a1 + ... + ak)!/(a1! ... ak!), as the
   product of the binomial coefficients Binomial[a1 + ... + ai, ai] for i from 2 to k, which choose the places of the
   ai things among the first a1 + ... + ai; 1 of none or of one *)
idiomRewritten[HoldComplete[Multinomial[arguments___]], _] /; AllTrue[heldParts[HoldComplete[arguments]], Function[argument, naturalExpressionQ[argument, $naturalNames]]] :=
	multinomialProduct[heldParts[HoldComplete[arguments]]]

(* the product of Binomial[a1 + ... + ai, ai] for i from 2 to k of held natural numbers a1, ..., ak, 1 of none or of
   one: a fold that keeps the held sum so far and the held product, None before the first factor *)
multinomialProduct[{}] := HoldComplete[1]
multinomialProduct[{first_HoldComplete, rest___HoldComplete}] := Replace[
	Last[Fold[
		Function[{state, part}, Replace[{state, part}, {
			{{HoldComplete[sum_], None}, HoldComplete[term_]} :> {HoldComplete[sum + term], HoldComplete[Binomial[sum + term, term]]},
			{{HoldComplete[sum_], HoldComplete[product_]}, HoldComplete[term_]} :> {HoldComplete[sum + term], HoldComplete[product Binomial[sum + term, term]]}
		}]],
		{first, None},
		{rest}
	]],
	None -> HoldComplete[1]
]
(* the shifts of a natural number n by a natural k, BitShiftRight[n, k] and BitShiftLeft[n, k], as Quotient[n, 2^k] and
   n 2^k, which they are on natural numbers, and BitShiftRight[n], by 1, as Quotient[n, 2] *)
idiomRewritten[HoldComplete[BitShiftRight[number_]], _] /; naturalExpressionQ[HoldComplete[number], $naturalNames] := HoldComplete[Quotient[number, 2]]
idiomRewritten[HoldComplete[BitShiftRight[number_, shift_]], _] /; naturalExpressionQ[HoldComplete[number], $naturalNames] && naturalExpressionQ[HoldComplete[shift], $naturalNames] :=
	HoldComplete[Quotient[number, 2^shift]]
idiomRewritten[HoldComplete[BitShiftLeft[number_, shift_]], _] /; naturalExpressionQ[HoldComplete[number], $naturalNames] && naturalExpressionQ[HoldComplete[shift], $naturalNames] :=
	HoldComplete[number 2^shift]
(* the Fibonacci and the Lucas polynomials, Fibonacci[n, x] and LucasL[n, x], as Fibonacci[n, 2] gives the Pell numbers:
   calls of the environment's fibonacciPolynomial and lucasPolynomial, given the compiler inactive by their names,
   where it declares them, each call typed as any call of the environment's constants *)
idiomRewritten[HoldComplete[Fibonacci[n_, x_]], _] /; MemberQ[$countingConstants, HoldComplete[fibonacciPolynomial]] :=
	HoldComplete[Inactive[fibonacciPolynomial][n, x]]
idiomRewritten[HoldComplete[LucasL[n_, x_]], _] /; MemberQ[$countingConstants, HoldComplete[lucasPolynomial]] :=
	HoldComplete[Inactive[lucasPolynomial][n, x]]
(* the factorization of a positive e, FactorInteger[e], which lists the primes that divide e, in order, with their
   exponents, and {{1, 1}} for e = 1: the number of the primes, Length of it or of its primes or exponents, as
   If[e == 1, 1, ...] of the count of the k <= e that divide e and are prime, which the next round reads as PrimeNu[e];
   the sum of the exponents, Total or Plus @@, as If[e == 1, 1, PrimeOmega[e]]; the product of the primes, Times @@, as
   the product over k <= e of k where k divides e and is prime, 1 at e = 1 as Wolfram's; and the greatest and the least
   prime, Max, Last, FactorInteger[e][[-1, 1]] or First[Last[FactorInteger[e]]], and Min, First, FactorInteger[e][[1, 1]]
   or First[First[FactorInteger[e]]], as the Fold over Range[e] that keeps the last prime divisor, or the first divisor
   at least 2, 1 at e = 1 as Wolfram's (factorFold). The primes are First /@ FactorInteger[e], FactorInteger[e][[All, 1]]
   or the first row of its transpose, and the exponents the same by Last or 2 (factorList). The factorization of an e not
   known positive stays, as FactorInteger[0] is {{0, 1}} *)
idiomRewritten[HoldComplete[Length[list_]], _] /; MatchQ[factorList[HoldComplete[list]], {_, number_HoldComplete} /; positiveExpressionQ[number]] :=
	Replace[factorList[HoldComplete[list]], {_, HoldComplete[number_]} :> With[{divisor = Unique[divisorElement]},
		HoldComplete[If[number == 1, 1, Sum[If[Divisible[number, divisor] && PrimeQ[divisor], 1, 0], {divisor, 1, number}]]]
	]]
idiomRewritten[HoldComplete[Total[list_] | Apply[Plus, list_]], _] /; MatchQ[factorList[HoldComplete[list]], {"Exponents" | "Primes", number_HoldComplete} /; positiveExpressionQ[number]] :=
	Replace[factorList[HoldComplete[list]], {
		{"Exponents", HoldComplete[number_]} :> HoldComplete[If[number == 1, 1, PrimeOmega[number]]],
		{"Primes", HoldComplete[number_]} :> With[{divisor = Unique[divisorElement]},
			HoldComplete[If[number == 1, 1, Sum[If[Divisible[number, divisor] && PrimeQ[divisor], divisor, 0], {divisor, 1, number}]]]
		]
	}]
idiomRewritten[HoldComplete[Apply[Times, list_]], _] /; MatchQ[factorList[HoldComplete[list]], {"Primes", number_HoldComplete} /; positiveExpressionQ[number]] :=
	Replace[factorList[HoldComplete[list]], {_, HoldComplete[number_]} :> With[{divisor = Unique[divisorElement]},
		HoldComplete[Product[If[Divisible[number, divisor] && PrimeQ[divisor], divisor, 1], {divisor, 1, number}]]
	]]
idiomRewritten[HoldComplete[(Max | Last)[list_]], _] /; MatchQ[factorList[HoldComplete[list]], {"Primes", number_HoldComplete} /; positiveExpressionQ[number]] :=
	Replace[factorList[HoldComplete[list]], {_, number_HoldComplete} :> factorFold["Greatest", number]]
idiomRewritten[HoldComplete[(Min | First)[list_]], _] /; MatchQ[factorList[HoldComplete[list]], {"Primes", number_HoldComplete} /; positiveExpressionQ[number]] :=
	Replace[factorList[HoldComplete[list]], {_, number_HoldComplete} :> factorFold["Least", number]]
(* any other total, product, greatest or least of what a function takes of each pair {p, x} of FactorInteger[e] of a
   positive e, f /@ FactorInteger[e] of a function of the pair or g @@@ FactorInteger[e] of a function of the prime and
   its exponent, and of its exponents, as Total[Times @@@ FactorInteger[n]], the sum of the prime factors with their
   multiplicity, Max[Last /@ FactorInteger[n]], the greatest exponent, Times @@ Last /@ FactorInteger[n], the product
   of the exponents, and GCD @@ and LCM @@ of them, as GCD @@ Last /@ FactorInteger[n] > 1 of a perfect power, where
   the environment declares IntegerExponent: the Sum, the Product or the Fold over the primes p <= e that divide e of
   the function at p and IntegerExponent[e, p], and the function at (1, 1) for e = 1, as Wolfram's FactorInteger[1] is
   {{1, 1}} (factorPairs, factorAggregate) *)
idiomRewritten[HoldComplete[(aggregate : Total | Max | Min)[list_] | Apply[aggregate : Plus | Times | GCD | LCM, list_]], _] /; MemberQ[$countingConstants, HoldComplete[IntegerExponent]] :=
	With[{read = factorAggregate[aggregate, factorPairs[HoldComplete[list]]]}, read /; read =!= None]
(* After removing all powers of distinct primes, a remaining prime
   divisor occurs once exactly when its square does not divide the
   original number. The separate case for a remainder of one means
   there is no factor (1, 1) to test. *)
removedPrimes::usage = "removedPrimes[denominator, number] gives the product of the distinct primes removed with their full exponents."

removedPrimes[denominator_HoldComplete, number_] := With[
	{factors = Replace[denominator, {HoldComplete[Times[parts__]] :> heldParts[HoldComplete[parts]], _ :> {denominator}}]},
	{primes = Cases[factors, HoldComplete[Power[p_Integer, IntegerExponent[n_Symbol, p_Integer]]] /;
		HoldComplete[n] === number && p >= 2 && PrimeQ[p] :> p]},
	If[Length[primes] === Length[factors] && DuplicateFreeQ[primes], Times @@ primes, None]
]

idiomRewritten[HoldComplete[Verbatim[With][
	{Verbatim[Set][part_Symbol, Times[number_Symbol, Power[denominator_, -1]]]},
	Or[SameQ[part_Symbol, 1], AllTrue[FactorInteger[part_Symbol],
		Function[And[SameQ[Last[Slot[1]], 1], test_Symbol[First[Slot[1]]]]]]]
]], _] /; positiveExpressionQ[HoldComplete[number]] &&
	DuplicateFreeQ[{HoldComplete[number], HoldComplete[part], HoldComplete[test]}] := With[
	{primes = removedPrimes[HoldComplete[denominator], HoldComplete[number]], divisor = Unique[divisorElement]},
	HoldComplete[Sum[If[PrimeQ[divisor] && Divisible[number, divisor] && ! Divisible[primes, divisor],
		If[Divisible[number, divisor^2] || ! test[divisor], 1, 0], 0], {divisor, 1, number}] == 0] /; IntegerQ[primes]
]

(* The primes of n and the products of the prime powers before each one. The fold keeps
   their product while every test passes. Zero records a failure and stays zero. At 1 the
   single row of FactorInteger still calls the test on 1 and the empty product. *)
idiomRewritten[HoldComplete[Verbatim[With][{Verbatim[Set][factors_Symbol, FactorInteger[number_]]},
	tests : Apply[And, MapThread[test_Function, {_, Most[_FoldList]}]]
]], integers_] /; FreeQ[HoldComplete[test], HoldPattern[factors]] := With[
	{expanded = ReplaceAll[HoldComplete[tests], HoldPattern[factors] :> FactorInteger[number]]},
	With[{read = idiomRewritten[expanded, integers]}, read /; read =!= expanded]
]
idiomRewritten[HoldComplete[Apply[And, MapThread[condition_Function, {primes_, Most[FoldList[Times, 1,
	MapApply[Power, FactorInteger[number_]] | Apply[Power, FactorInteger[number_], {1}]
]]}]]], _] /;
	restrictedArgumentsQ[HoldComplete[number]] &&
	MemberQ[$countingConstants, HoldComplete[IntegerExponent]] &&
	factorList[HoldComplete[primes]] === {"Primes", HoldComplete[number]} && positiveExpressionQ[HoldComplete[number]] :=
	With[{read = factorPrefixTest[HoldComplete[number], HoldComplete[condition]]}, read /; read =!= None]

factorPrefixTest::usage = "factorPrefixTest[number, condition] reads the test of each prime factor and the product of the preceding prime powers, or gives None."

factorPrefixTest[HoldComplete[number_], condition_HoldComplete] := With[
	{prime = Unique[factorPrime], prefix = Unique[foldValue]},
	Replace[pairBody["Arguments", condition, prime, prefix], {
		test_HoldComplete :> Replace[{
			ReplaceAll[test, {HoldPattern[prime] :> 1, HoldPattern[prefix] :> 1}],
			ReplaceAll[test, HoldPattern[prefix] :> If[prefix > 0, prefix, 1]]
		}, {HoldComplete[atOne_], HoldComplete[atPrime_]} :> scopesMade[HoldComplete[If[number == 1, atOne, Fold[
			loopFunction[{prefix, prime}, If[Divisible[number, prime] && PrimeQ[prime],
				If[atPrime, prefix prime^IntegerExponent[number, If[prime >= 2, prime, 2]], 0], prefix
			]], 1, Range[number]
		] > 0]]]],
		_ -> None
	}]
]

(* A positive integral power of a natural argument is already a natural bound. *)
idiomRewritten[HoldComplete[Floor[Power[value_Symbol, exponent_Integer?Positive]]], _] /;
	MemberQ[$naturalNames, HoldComplete[value]] := HoldComplete[value^exponent]

(* A product of 1 - 1/p^k over the distinct prime divisors of positive n,
   with the factor n^k outside. Each divisor's power still divides the running
   value when its quotient is taken. The form without a base case at 1 gives
   zero there because FactorInteger[1] contributes a row with first entry 1. *)
idiomRewritten[HoldComplete[Times[Power[number_Symbol, exponent_Symbol], Apply[Times, Map[
	Function[Plus[1, Times[-1, Power[Slot[1], Times[-1, exponent_Symbol]]]]], primes_
]]]], _] /; factorList[HoldComplete[primes]] === {"Primes", HoldComplete[number]} &&
	positiveExpressionQ[HoldComplete[number]] && MemberQ[$naturalNames, HoldComplete[exponent]] :=
	With[{value = Unique[foldValue], divisor = Unique[divisorElement]},
		scopesMade[HoldComplete[If[number == 1, 0, Fold[
			loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor],
				Quotient[value, divisor^exponent] NaturalNumberPredecessor[divisor^exponent], value]],
			number^exponent, Range[number]
		]]]]
	]

(* Union of modular powers in a range gives the residues in increasing order,
   with each one present only once. The result is a selection of candidates
   from 0 to m - 1. The inner bound is the floor of m/d, including for odd m. *)
idiomRewritten[HoldComplete[Union[PowerMod[Range[0, Times[modulus_Symbol, Power[divisor_Integer, -1]]],
	exponent_Integer, modulus_Symbol]]], _] /; divisor > 0 && exponent > 0 && positiveExpressionQ[HoldComplete[modulus]] :=
	With[{candidate = Unique[residueCandidate], input = Unique[powerInput]},
		scopesMade[HoldComplete[Select[Range[0, modulus - 1], loopFunction[candidate,
			AnyTrue[Range[0, Quotient[modulus, divisor]], loopFunction[input, PowerMod[input, exponent, modulus] == candidate]]
		]]]]
	]

(* For a positive n, multiply n by 1 + c/p at each distinct prime divisor p. Each divisor still divides
   the accumulator when its turn comes, so the quotient is exact. FactorInteger[1] supplies {{1, 1}},
   hence the raw product at 1 is 1 + c. A separate definition at 1 can give a different value. *)
idiomRewritten[HoldComplete[Times[number_, Apply[Times, Map[Function[Plus[1, Times[c_Integer, Power[Slot[1], -1]]]], primes_]]]], _] /;
	restrictedArgumentsQ[HoldComplete[number]] &&
	c >= 0 && factorList[HoldComplete[primes]] === {"Primes", HoldComplete[number]} && positiveExpressionQ[HoldComplete[number]] :=
	With[{value = Unique[foldValue], divisor = Unique[divisorElement]},
		scopesMade[HoldComplete[If[number == 1, 1 + c, Fold[
			loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor], Quotient[value, divisor] (divisor + c), value]],
			number, Range[number]
		]]]]
	]
(* the part of a positive e free of a base b of at least 2, e/b^IntegerExponent[e, b] or Quotient[e, b^IntegerExponent[e,
   b]], as the odd part n/2^IntegerExponent[n, 2], as the loop that divides by b while b divides the local, which the
   reading reads through fuel, the local positive in its test; the loop's Module is written loopModule until the rule
   is done, as a rule would rename its locals *)
idiomRewritten[HoldComplete[
	Times[number_, Power[Power[base_Integer, IntegerExponent[number_, base_Integer]], -1]] | Times[Power[Power[base_Integer, IntegerExponent[number_, base_Integer]], -1], number_] |
		Quotient[number_, Power[base_Integer, IntegerExponent[number_, base_Integer]]]
], _] /; base >= 2 && positiveExpressionQ[HoldComplete[number]] := With[{remaining = Unique[remainingNumber]},
	ReplaceAll[HoldComplete[loopModule[{remaining = number}, While[Divisible[remaining, base], remaining = Quotient[remaining, base]]; remaining]], loopModule -> Module]
]
idiomRewritten[HoldComplete[Part[FactorInteger[number_], -1, 1] | First[Last[FactorInteger[number_]]] | Part[Last[FactorInteger[number_]], 1]], _] /;
	positiveExpressionQ[HoldComplete[number]] := factorFold["Greatest", HoldComplete[number]]
idiomRewritten[HoldComplete[Part[FactorInteger[number_], 1, 1] | First[First[FactorInteger[number_]]] | Part[First[FactorInteger[number_]], 1]], _] /;
	positiveExpressionQ[HoldComplete[number]] := factorFold["Least", HoldComplete[number]]

(* {kind, HoldComplete[e]} of a list from the factorization of e: "Pairs" for FactorInteger[e], "Primes" for its
   primes, First /@ FactorInteger[e], FactorInteger[e][[All, 1]], First[Transpose[FactorInteger[e]]] or
   Transpose[FactorInteger[e]][[1]], and "Exponents" for its exponents, the same by Last and 2; None for another *)
factorList[HoldComplete[FactorInteger[number_]]] := {"Pairs", HoldComplete[number]}
factorList[HoldComplete[Map[First, FactorInteger[number_]] | Part[FactorInteger[number_], All, 1] | First[Transpose[FactorInteger[number_]]] | Part[Transpose[FactorInteger[number_]], 1]]] :=
	{"Primes", HoldComplete[number]}
factorList[HoldComplete[Map[Last, FactorInteger[number_]] | Part[FactorInteger[number_], All, 2] | Last[Transpose[FactorInteger[number_]]] | Part[Transpose[FactorInteger[number_]], 2]]] :=
	{"Exponents", HoldComplete[number]}
factorList[_HoldComplete] := None

(* the greatest prime that divides a positive e, as the Fold over Range[e] that takes each k that divides e and is
   prime, or the least, as the one that takes the first k >= 2 that divides e, which is prime; each 1 at e = 1, as
   Wolfram's of FactorInteger[1], {{1, 1}}. The Function is built with an inert head (scopesMade) *)
factorFold["Greatest", HoldComplete[number_]] := With[{value = Unique[foldValue], divisor = Unique[divisorElement]},
	scopesMade[HoldComplete[Fold[loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor], divisor, value]], 1, Range[number]]]]
]
factorFold["Least", HoldComplete[number_]] := With[{value = Unique[foldValue], divisor = Unique[divisorElement]},
	scopesMade[HoldComplete[Fold[loopFunction[{value, divisor}, If[value == 1 && divisor >= 2 && Divisible[number, divisor], divisor, value]], 1, Range[number]]]]
]

(* A literal, an integer argument with a known lower bound, or If[x >= 2, x, k] with k at least 2. *)
atLeastTwoQ[HoldComplete[base_Integer]] := base >= 2
atLeastTwoQ[held : HoldComplete[_Symbol]] := Lookup[$lowerBounds, Key[held], 0] >= 2
atLeastTwoQ[HoldComplete[If[GreaterEqual[value_, 2], value_, bound_Integer]]] := bound >= 2
atLeastTwoQ[HoldComplete[If[Greater[value_, 1], value_, bound_Integer]]] := bound >= 2
atLeastTwoQ[_HoldComplete] := False

(* whether a held divisor is known other than 0: a literal other than 0, or an expression known positive *)
nonzeroDivisorQ[HoldComplete[divisor_Integer]] := divisor != 0
nonzeroDivisorQ[held_HoldComplete] := positiveExpressionQ[held]

(* whether a held list of the terms of a continued fraction has a first term and every term after it known positive *)
positiveTailQ[HoldComplete[{_, rest___}]] := AllTrue[HoldComplete /@ Unevaluated[{rest}], positiveExpressionQ]
positiveTailQ[_HoldComplete] := False

(* whether a held list of units is a literal list of decreasing positive integers *)
decreasingUnitsQ[HoldComplete[{units__Integer}]] := Min[units] >= 1 && Greater[units]
decreasingUnitsQ[_HoldComplete] := False

(* {HoldComplete[e], p, x, HoldComplete[body]} of a list of what a function takes of each pair of FactorInteger[e] of a
   positive e, body the function at the prime p and its exponent x, symbols of its own: of f /@ FactorInteger[e] f a
   function of the pair, First, Last, or a function whose variable or slot is taken only by its parts 1 and 2, by
   First and Last or by Apply, of g @@@ FactorInteger[e] a function of two variables or slots or a name, and of the
   primes and the exponents (factorList) p and x; None of another list *)
factorPairs[HoldComplete[Map[function_, FactorInteger[number_]]]] := pairFunction["Pair", HoldComplete[function], HoldComplete[number]]
factorPairs[HoldComplete[MapApply[function_, FactorInteger[number_]] | Apply[function_, FactorInteger[number_], {1}]]] :=
	pairFunction["Arguments", HoldComplete[function], HoldComplete[number]]
(* Plus threads a scalar literal over the factor list, so add it to the value for each pair. *)
factorPairs[HoldComplete[Plus[list_, shift_Integer] | Plus[shift_Integer, list_]]] := Replace[
	factorPairs[HoldComplete[list]],
	{number_HoldComplete, prime_Symbol, exponent_Symbol, HoldComplete[body_]} :> {number, prime, exponent, HoldComplete[body + shift]}
]
factorPairs[held_HoldComplete] := Replace[factorList[held], {
	{"Primes", number_HoldComplete} :> pairFunction["Arguments", HoldComplete[#1 &], number],
	{"Exponents", number_HoldComplete} :> pairFunction["Arguments", HoldComplete[#2 &], number],
	_ -> None
}]

pairFunction[kind_String, function_HoldComplete, number_HoldComplete] /; positiveExpressionQ[number] := With[
	{prime = Unique[factorPrime], exponent = Unique[factorExponent]},
	Replace[pairBody[kind, function, prime, exponent], body_HoldComplete :> {number, prime, exponent, body}]
]
pairFunction[___] := None

(* the held body of a function of a pair, "Pair", or of a prime and its exponent, "Arguments", at the symbols p and x,
   or None *)
pairBody["Pair", HoldComplete[First], prime_Symbol, _Symbol] := HoldComplete[prime]
pairBody["Pair", HoldComplete[Last], _Symbol, exponent_Symbol] := HoldComplete[exponent]
pairBody["Pair", HoldComplete[Function[variable_Symbol | {variable_Symbol}, body_]], prime_Symbol, exponent_Symbol] :=
	pairSubstituted[HoldComplete[body], HoldComplete[variable], prime, exponent]
pairBody["Pair", HoldComplete[Function[body_]], prime_Symbol, exponent_Symbol] /; FreeQ[HoldComplete[body], _Function] :=
	pairSubstituted[HoldComplete[body], HoldComplete[Slot[1]], prime, exponent]
pairBody["Arguments", HoldComplete[function_Symbol], prime_Symbol, exponent_Symbol] := HoldComplete[function[prime, exponent]]
pairBody["Arguments", HoldComplete[Function[{first_Symbol, second_Symbol}, body_]], prime_Symbol, exponent_Symbol] :=
	ReplaceAll[HoldComplete[body], {HoldPattern[first] :> prime, HoldPattern[second] :> exponent}]
pairBody["Arguments", HoldComplete[Function[body_]], prime_Symbol, exponent_Symbol] /; FreeQ[HoldComplete[body], _Function] := With[
	{substituted = ReplaceAll[HoldComplete[body], {HoldPattern[Slot[1]] :> prime, HoldPattern[Slot[2]] :> exponent}]},
	If[FreeQ[substituted, _Slot | _SlotSequence], substituted, None]
]
pairBody[___] := None

(* the body with the parts of the pair, pair[[1]], First[pair], pair[[2]] and Last[pair], and g @@ pair, written of
   the prime and the exponent, or None where the pair is taken otherwise *)
pairSubstituted[HoldComplete[body_], HoldComplete[pair_], prime_Symbol, exponent_Symbol] := With[
	{substituted = ReplaceAll[HoldComplete[body], {
		HoldPattern[Part[pair, 1] | First[pair]] :> prime,
		HoldPattern[Part[pair, 2] | Last[pair]] :> exponent,
		HoldPattern[Apply[function_, pair]] :> function[prime, exponent]
	}]},
	If[FreeQ[substituted, HoldPattern[pair]], substituted, None]
]

(* the total, product, greatest or least over the primes p that divide a positive e of a function of p and its exponent
   (factorPairs), the exponent IntegerExponent[e, If[p >= 2, p, 2]], which is IntegerExponent[e, p] at a prime and which
   the next rounds keep (atLeastTwoQ), and the function at (1, 1) for e = 1: Total and Plus @@ the Sum over
   1 <= p <= e, Times @@ the Product, of 0 or 1 where p does not divide e or is not prime, and Max and Min the Fold over
   Range[e] that keeps the greater or the lesser value from the value at the least prime that divides e (factorFold),
   that Fold given the compiler inactive, as the reading takes the outer one, since it does not look inside the Fold
   it makes inactive, and GCD @@ and LCM @@ the Fold over Range[e] of GCD from 0 and of LCM from 1 at each prime that
   divides e; None where there is no such function *)
factorAggregate[aggregate_Symbol, {HoldComplete[number_], prime_Symbol, exponent_Symbol, body_HoldComplete}] := With[
	{divisor = Unique[divisorElement], value = Unique[foldValue]},
	Replace[
		{
			ReplaceAll[body, {HoldPattern[prime] :> 1, HoldPattern[exponent] :> 1}],
			ReplaceAll[body, {HoldPattern[prime] :> divisor, HoldPattern[exponent] :> IntegerExponent[number, If[divisor >= 2, divisor, 2]]}],
			Replace[
				factorFold["Least", HoldComplete[number]],
				HoldComplete[Fold[arguments___]] :> ReplaceAll[body, {
					HoldPattern[prime] :> Inactive[Fold][arguments],
					HoldPattern[exponent] :> IntegerExponent[number, If[Inactive[Fold][arguments] >= 2, Inactive[Fold][arguments], 2]]
				}]
			]
		},
		{HoldComplete[atOne_], HoldComplete[atDivisor_], HoldComplete[atLeast_]} :> Replace[aggregate, {
			Total | Plus :> HoldComplete[If[number == 1, atOne, Sum[If[Divisible[number, divisor] && PrimeQ[divisor], atDivisor, 0], {divisor, 1, number}]]],
			Times :> HoldComplete[If[number == 1, atOne, Product[If[Divisible[number, divisor] && PrimeQ[divisor], atDivisor, 1], {divisor, 1, number}]]],
			Max :> scopesMade[HoldComplete[If[number == 1, atOne, Fold[loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor] && atDivisor > value, atDivisor, value]], atLeast, Range[number]]]]],
			Min :> scopesMade[HoldComplete[If[number == 1, atOne, Fold[loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor] && atDivisor < value, atDivisor, value]], atLeast, Range[number]]]]],
			GCD :> scopesMade[HoldComplete[If[number == 1, atOne, Fold[loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor], GCD[value, atDivisor], value]], 0, Range[number]]]]],
			LCM :> scopesMade[HoldComplete[If[number == 1, atOne, Fold[loopFunction[{value, divisor}, If[Divisible[number, divisor] && PrimeQ[divisor], LCM[value, atDivisor], value]], 1, Range[number]]]]],
			_ -> None
		}]
	]
]
factorAggregate[_, _] := None

(* Some factor projection helpers return {} at 1. Confirm their definitions before using that empty list's
   aggregate identity or the usual projection at larger arguments. *)
emptyFactorProjection::usage = "emptyFactorProjection[list] recognizes a positive integer's factor projection with an empty list at 1."

emptyFactorProjection[HoldComplete[helper_Symbol[number_]]] /; positiveExpressionQ[HoldComplete[number]] &&
	OwnValues[helper] === {} && UpValues[helper] === {} &&
	! IntersectingQ[Attributes[helper], {HoldFirst, HoldRest, HoldAll, HoldAllComplete, Listable, Flat, Orderless}] :=
	Replace[definitionStatements[helper], {
		{
			HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[1]], {}]],
			HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[
				Verbatim[PatternTest][Verbatim[Pattern][argument_Symbol, Verbatim[Blank][Integer]], Positive]
			]], body_]]
		} :> Replace[factorList[HoldComplete[body]], {
			{"Primes", HoldComplete[argument]} :> {HoldComplete[number], HoldComplete[First /@ FactorInteger[number]]},
			{"Exponents", HoldComplete[argument]} :> {HoldComplete[number], HoldComplete[Last /@ FactorInteger[number]]},
			_ -> None
		}],
		_ -> None
	}]
emptyFactorProjection[_HoldComplete] := None

(* Match the prefix and infix forms of the aggregates with a defined identity on the empty list. *)
idiomRewritten[HoldComplete[Total[list : _Symbol[_]] | Apply[Plus, list : _Symbol[_]]], _] := With[{view = emptyFactorProjection[HoldComplete[list]]},
	Replace[view, {HoldComplete[number_], HoldComplete[projection_]} :> HoldComplete[If[number == 1, 0, Total[projection]]]] /; view =!= None
]
idiomRewritten[HoldComplete[Apply[Times, list : _Symbol[_]]], _] := With[{view = emptyFactorProjection[HoldComplete[list]]},
	Replace[view, {HoldComplete[number_], HoldComplete[projection_]} :> HoldComplete[If[number == 1, 1, Times @@ projection]]] /; view =!= None
]

(* A quantifier over factorization values tests (1, 1) at n = 1 and otherwise tests the value from each prime divisor.
   The test on the range includes or skips its current candidate according to the requested quantifier. *)
idiomRewritten[HoldComplete[(quantifier : AllTrue | AnyTrue | NoneTrue)[list : Except[_Range], predicate_]], _] /;
	MemberQ[$countingConstants, HoldComplete[IntegerExponent]] :=
	With[{read = Replace[emptyFactorProjection[HoldComplete[list]], {
		{HoldComplete[number_], HoldComplete[projection_]} :> Replace[
			If[quantifier === AnyTrue, HoldComplete[False], HoldComplete[True]],
			HoldComplete[empty_] :> HoldComplete[If[number == 1, empty, quantifier[projection, predicate]]]
		],
		None :> factorQuantifier[quantifier, factorPairs[HoldComplete[list]], HoldComplete[predicate]]
	}]}, read /; read =!= None]

factorQuantifier::usage = "factorQuantifier[quantifier, factors, predicate] reads a quantifier over values of a positive integer's factorization, or gives None."

factorQuantifier[quantifier_Symbol, {HoldComplete[number_], prime_Symbol, exponent_Symbol, body_HoldComplete}, predicate_HoldComplete] := With[
	{element = Unique[factorElement], divisor = Unique[divisorElement]},
	Replace[
		{
			heldApplication[predicate, element],
			ReplaceAll[body, {HoldPattern[prime] :> 1, HoldPattern[exponent] :> 1}],
			ReplaceAll[body, {HoldPattern[prime] :> divisor, HoldPattern[exponent] :> IntegerExponent[number, If[divisor >= 2, divisor, 2]]}]
		},
		{
			{test_HoldComplete, HoldComplete[atOne_], HoldComplete[atDivisor_]} /; FreeQ[test, _Slot | _SlotSequence] :> Replace[
				{
					divisorBody[ReplaceAll[test, HoldPattern[element] :> atOne], HoldComplete[number], HoldComplete[1]],
					divisorBody[ReplaceAll[test, HoldPattern[element] :> atDivisor], HoldComplete[number], HoldComplete[divisor]]
				},
				{HoldComplete[one_], HoldComplete[property_]} :> scopesMade[Replace[quantifier, {
					AllTrue :> HoldComplete[If[number == 1, one, AllTrue[Range[number], loopFunction[divisor, ! (Divisible[number, divisor] && PrimeQ[divisor]) || property]]]],
					AnyTrue :> HoldComplete[If[number == 1, one, AnyTrue[Range[number], loopFunction[divisor, Divisible[number, divisor] && PrimeQ[divisor] && property]]]],
					NoneTrue :> HoldComplete[If[number == 1, ! one, NoneTrue[Range[number], loopFunction[divisor, Divisible[number, divisor] && PrimeQ[divisor] && property]]]]
				}]]
			],
			_ -> None
		}
	]
]
factorQuantifier[_, _, _] := None

(* a sum or a product over the divisors of a positive n, Sum[body, {d, Divisors[n]}], Product[body, {d, Divisors[n]}],
   DivisorSum[n, f] and DivisorSum[n, f, condition] and Total[f /@ Divisors[n]], and the number of the divisors with a
   property, Length[Select[Divisors[n], p]] and Count[Divisors[n], pattern], as the sum or the product over 1 <= d <= n
   of the body where d divides n and of 0 or 1 elsewhere (divisorSummed); Total[Divisors[n]^k] of a natural k is
   DivisorSigma[k, n], as Total[Divisors[n]] is, and so is the sum of d^k where d divides n over 1 <= d <= n of a
   positive n, however it was written, where the environment declares it; of a natural n it stays the sum, read as one,
   since the next round would give DivisorSigma of an n not known positive the compiler inactive. Divisors of an n not
   known positive stay, as Divisors[0] does not evaluate *)
idiomRewritten[HoldComplete[Sum[body_, {divisor_Symbol, Divisors[number_]}]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	Replace[divisorBody[HoldComplete[body], HoldComplete[number], HoldComplete[divisor]],
		HoldComplete[term_] :> HoldComplete[Sum[If[Divisible[number, divisor], term, 0], {divisor, 1, number}]]
	]
idiomRewritten[HoldComplete[Product[body_, {divisor_Symbol, Divisors[number_]}]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	Replace[divisorBody[HoldComplete[body], HoldComplete[number], HoldComplete[divisor]],
		HoldComplete[term_] :> HoldComplete[Product[If[Divisible[number, divisor], term, 1], {divisor, 1, number}]]
	]
idiomRewritten[HoldComplete[DivisorSum[number_, function_] | Total[Map[function_, Divisors[number_]]]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	With[{summed = divisorSummed[HoldComplete[number], HoldComplete[function], None]}, summed /; summed =!= None]
idiomRewritten[HoldComplete[DivisorSum[number_, function_, condition_]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	With[{summed = divisorSummed[HoldComplete[number], HoldComplete[function], HoldComplete[condition]]}, summed /; summed =!= None]
idiomRewritten[HoldComplete[Length[Select[Divisors[number_], condition_]]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	With[{summed = divisorSummed[HoldComplete[number], HoldComplete[1 &], HoldComplete[condition]]}, summed /; summed =!= None]
idiomRewritten[HoldComplete[Count[Divisors[number_], Verbatim[Condition][Verbatim[Pattern][variable_Symbol, Verbatim[Blank][]], condition_]]], _] /;
	positiveExpressionQ[HoldComplete[number]] := divisorSummed[HoldComplete[number], HoldComplete[1 &], HoldComplete[Function[variable, condition]]]
idiomRewritten[HoldComplete[Count[Divisors[number_], Verbatim[PatternTest][Verbatim[Blank][], name_Symbol]]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	divisorSummed[HoldComplete[number], HoldComplete[1 &], HoldComplete[name]]
idiomRewritten[HoldComplete[Total[Power[Divisors[number_], power_]]], _] /;
	positiveExpressionQ[HoldComplete[number]] && naturalExpressionQ[HoldComplete[power], $naturalNames] := HoldComplete[DivisorSigma[power, number]]
idiomRewritten[HoldComplete[Sum[If[Divisible[number_, divisor_Symbol], Power[divisor_Symbol, power_.], 0], {divisor_Symbol, 1, number_} | {divisor_Symbol, number_}]], _] /;
	MemberQ[$countingConstants, HoldComplete[DivisorSigma]] && positiveExpressionQ[HoldComplete[number]] &&
		naturalExpressionQ[HoldComplete[power], $naturalNames] := HoldComplete[DivisorSigma[power, number]]
(* the digits of a natural number e in a base b, a literal of at least 2 and 10 where none is given, by the loop that
   takes them from the last, While[m > 0, ...; m = Quotient[m, b]], which ends as m decreases (digitLoop):
   Total[IntegerDigits[e, b]] and Plus @@ IntegerDigits[e, b] are the sum of the digits, Times @@ their product, 0 at 0,
   whose digits are {0}, Length their number, 1 at 0, and IntegerLength[e, b] the same but 0 at 0; IntegerReverse[e, b]
   and FromDigits[Reverse[IntegerDigits[e, b]], b] the number of the digits reversed; First the leading digit, Last the
   last, Mod[e, b], Max the greatest and Min the least, 0 at 0; IntegerExponent[e, b] of a positive e the number of its
   last digits that are 0; Count[IntegerDigits[e, b], d] of a literal d, and DigitCount[e, b, d] of a digit d, the
   number of the digits that are d, as Wolfram's, 1 of d = 0 at 0, whose digits are {0}; Total[IntegerDigits[e, b]^k] of
   a positive k the sum of the k-th powers of the digits; Total[f /@ IntegerDigits[e, b]] and Plus @@ the sum of f at
   each digit, and Times @@ the product, of f a function of one variable, f[0] at 0; and FromDigits[IntegerDigits[e, b], c]
   of a literal c of at least 2, 10 where none is given, the digits read in the base c, as the binary digits of n read as
   a decimal number, e itself where c is b. Others stay, as the digits of a number not known natural do *)
idiomRewritten[held : HoldComplete[DigitCount[number_, base_Integer, digit_Integer]], _] /;
	MemberQ[$countingConstants, HoldComplete[DigitCount]] && base >= 2 && 0 <= digit < base && naturalExpressionQ[HoldComplete[number], $naturalNames] :=
	held
idiomRewritten[held : HoldComplete[(Total | Apply | Length | First | Last | Max | Min | FromDigits | IntegerReverse | IntegerLength | IntegerExponent | Count | DigitCount)[__]], _] :=
	With[{read = digitReading[held]}, read /; read =!= None]
(* A digit sum in a base given by an argument. Reading the digits in base 1 adds them, so an environment
   with the two list operations already suffices. Where DigitSum is declared use that constant directly. *)
idiomRewritten[HoldComplete[Total[IntegerDigits[number_, base_Symbol]] | Apply[Plus, IntegerDigits[number_, base_Symbol]]], _] /;
	atLeastTwoQ[HoldComplete[base]] && MemberQ[$countingConstants, HoldComplete[IntegerDigits]] := HoldComplete[DigitSum[number, base]]
idiomRewritten[HoldComplete[DigitSum[number_]], _] /;
	! MemberQ[$countingConstants, HoldComplete[DigitSum]] && MemberQ[$countingConstants, HoldComplete[IntegerDigits]] :=
	HoldComplete[FromDigits[IntegerDigits[number], 1]]
idiomRewritten[HoldComplete[DigitSum[number_, base_]], _] /; ! atLeastTwoQ[HoldComplete[base]] :=
	HoldComplete[Inactive[DigitSum][number, base]]
idiomRewritten[HoldComplete[DigitSum[number_, base_]], _] /;
	atLeastTwoQ[HoldComplete[base]] && ! MemberQ[$countingConstants, HoldComplete[DigitSum]] && MemberQ[$countingConstants, HoldComplete[IntegerDigits]] :=
	HoldComplete[FromDigits[IntegerDigits[number, base], 1]]
(* the counts of every digit of a natural e, DigitCount[e] in base 10 and DigitCount[e, b] in a base b known at least 2,
   as the library's lists; DigitCount elsewhere, of a digit the base has not or of a base below 2, where Wolfram's stays
   unevaluated, given the compiler inactive, and not read *)
idiomRewritten[held : HoldComplete[DigitCount[number_]], _] /;
	MemberQ[$countingConstants, HoldComplete[DigitCount]] && naturalExpressionQ[HoldComplete[number], $naturalNames] := held
idiomRewritten[held : HoldComplete[DigitCount[number_, base_]], _] /;
	MemberQ[$countingConstants, HoldComplete[DigitCount]] && atLeastTwoQ[HoldComplete[base]] && naturalExpressionQ[HoldComplete[number], $naturalNames] :=
	held
idiomRewritten[HoldComplete[DigitCount[arguments___]], _] /; MemberQ[$countingConstants, HoldComplete[DigitCount]] :=
	HoldComplete[Inactive[DigitCount][arguments]]

(* LiouvilleLambda[n] of a positive n as the library's, which counts the prime factors with multiplicity, and of an n
   not known positive given the compiler inactive, and not read, since Wolfram leaves it unevaluated at 0, where the
   library's is 1 *)
idiomRewritten[held : HoldComplete[LiouvilleLambda[number_]], _] /;
	MemberQ[$countingConstants, HoldComplete[LiouvilleLambda]] && positiveExpressionQ[HoldComplete[number]] := held
idiomRewritten[HoldComplete[LiouvilleLambda[number_]], _] /; MemberQ[$countingConstants, HoldComplete[LiouvilleLambda]] :=
	HoldComplete[Inactive[LiouvilleLambda][number]]
(* whether a natural number e is a palindrome in a base b, 10 where none is given: PalindromeQ[e], which Wolfram defines
   as IntegerReverse[e] == e, and PalindromeQ[IntegerDigits[e, b]] and IntegerDigits[e, b] == Reverse[IntegerDigits[e, b]],
   by SameQ too, whether the digits read backwards are the same, which is IntegerReverse[e, b] == e, since the leading
   digit of e is not 0 where e is not, so that no reversed number drops a digit *)
idiomRewritten[HoldComplete[PalindromeQ[number_]], _] /; naturalExpressionQ[HoldComplete[number], $naturalNames] := HoldComplete[IntegerReverse[number] == number]
idiomRewritten[HoldComplete[
	PalindromeQ[IntegerDigits[number_, base___Integer]] |
		(Equal | SameQ)[IntegerDigits[number_, base___Integer], Reverse[IntegerDigits[number_, base___Integer]]] |
		(Equal | SameQ)[Reverse[IntegerDigits[number_, base___Integer]], IntegerDigits[number_, base___Integer]]
], _] /; Length[{base}] <= 1 && naturalExpressionQ[HoldComplete[number], $naturalNames] := HoldComplete[IntegerReverse[number, base] == number]
(* Stop at the first repetition of the sums of powers of digits. The value 1 is
   fixed. A starting value 0 stays 0. Only use this reading in a valid integer base. *)
idiomRewritten[HoldComplete[MemberQ[NestWhileList[
	Function[Total[Power[IntegerDigits[Slot[1]], exponent_Integer?Positive]]], number_, UnsameQ, All
], 1]], _] /;
	restrictedArgumentsQ[HoldComplete[number]] &&
	naturalExpressionQ[HoldComplete[number], $naturalNames] &&
	MemberQ[$countingConstants, HoldComplete[IntegerDigits]] && MemberQ[$countingConstants, HoldComplete[IntegerLength]] :=
	HoldComplete[Inactive[digitPowerOrbit][number, 10, exponent]]
idiomRewritten[HoldComplete[MemberQ[NestWhileList[
	Function[Total[Power[IntegerDigits[Slot[1], base : _Integer | _Symbol], exponent_Integer?Positive]]], number_, UnsameQ, All
], 1]], _] /;
	restrictedArgumentsQ[HoldComplete[number, base]] &&
	naturalExpressionQ[HoldComplete[number], $naturalNames] && atLeastTwoQ[HoldComplete[base]] &&
	MemberQ[$countingConstants, HoldComplete[IntegerDigits]] && MemberQ[$countingConstants, HoldComplete[IntegerLength]] :=
	HoldComplete[Inactive[digitPowerOrbit][number, base, exponent]]

(* whether an integer x is one of the integers listed, MemberQ[{k1, ..., km}, x] of m >= 1, as x == k1 || ... || x == km:
   MemberQ compares by SameQ, which on integers is Equal; x is an integer by its form (integerFormQ). Of an empty list
   it stays MemberQ, as the proposition False, Typed[False, TypeUniverse[0]], does not pass the compiler and a bare
   False could be a proposition or a Boolean *)
idiomRewritten[HoldComplete[MemberQ[{elements__Integer}, element_]], integers_List] /; integerFormQ[HoldComplete[element], Union[integers, $naturalNames]] :=
	Replace[Join @@ Map[Function[k, HoldComplete[element == k]], {elements}], {
		HoldComplete[equality_] :> HoldComplete[equality],
		HoldComplete[equalities__] :> HoldComplete[Or[equalities]]
	}]

(* whether a held expression is an integer by its form: a polynomial of the integer names (integerPolynomialQ), or Mod or
   Quotient of one by an integer literal other than 0 *)
integerFormQ[HoldComplete[(Mod | Quotient)[x_, k_Integer]], integers_List] := k != 0 && integerFormQ[HoldComplete[x], integers]
integerFormQ[held_HoldComplete, integers_List] := integerPolynomialQ[held, integers]

(* the least and the greatest of integers, Min[a, b, ...] and Max[a, b, ...], as If[a <= b, a, b] and If[a <= b, b, a],
   the Ifs the compiler lowers them to where it compiles them, folded over the arguments from the first, so that they
   are read where the compiler leaves them to the evaluator too, as in the bound of a Sum; each argument is an integer
   by its form (integerFormQ), as a list, whose elements Min and Max would take, is not *)
idiomRewritten[HoldComplete[(extreme : Min | Max)[arguments__]], integers_List] /;
	Length[HoldComplete[arguments]] >= 2 && AllTrue[heldParts[HoldComplete[arguments]], Function[argument, integerFormQ[argument, Union[integers, $naturalNames]]]] :=
	With[{parts = heldParts[HoldComplete[arguments]]},
		Fold[
			Function[{chosen, argument}, Replace[{chosen, argument}, {HoldComplete[x_], HoldComplete[y_]} :> If[extreme === Min, HoldComplete[If[x <= y, x, y]], HoldComplete[If[x <= y, y, x]]]]],
			First[parts],
			Rest[parts]
		]
	]

(* a chain of comparisons, a <= b <= c, LessEqual[a, b, c], or a < b <= c, Inequality[a, Less, b, LessEqual, c], as
   the conjunction of the comparisons of neighbors, a <= b && b <= c, whose bounds the conditions read one by one *)
idiomRewritten[HoldComplete[(comparison : LessEqual | Less | GreaterEqual | Greater | Equal)[arguments__]], _] /; Length[HoldComplete[arguments]] >= 3 :=
	neighborComparisons[heldParts[HoldComplete[arguments]], ConstantArray[HoldComplete[comparison], Length[HoldComplete[arguments]] - 1]]
idiomRewritten[HoldComplete[Inequality[arguments__]], _] /; With[
	{parts = heldParts[HoldComplete[arguments]]},
	OddQ[Length[parts]] && Length[parts] >= 3 && AllTrue[Take[parts, {2, -1, 2}], MatchQ[HoldComplete[LessEqual | Less | GreaterEqual | Greater | Equal]]]
] := With[{parts = heldParts[HoldComplete[arguments]]}, neighborComparisons[Take[parts, {1, -1, 2}], Take[parts, {2, -1, 2}]]]

(* Integer literals in Switch match an integer exactly where it equals them. An explicit final blank supplies
   the value outside the listed cases. The subject is a pure, held integer expression. *)
idiomRewritten[HoldComplete[Switch[subject_, cases__]], integers_List] /; integerFormQ[HoldComplete[subject], integers] :=
	With[{read = literalSwitch[HoldComplete[subject], heldParts[HoldComplete[cases]]]}, read /; read =!= None]

literalSwitch::usage = "literalSwitch[subject, cases] reads the ordered cases of an integer Switch with a final catch-all."

literalSwitch[HoldComplete[subject_], cases_List] /; EvenQ[Length[cases]] && Length[cases] >= 2 := With[{pairs = Partition[cases, 2]},
	If[ MatchQ[Last[pairs], {HoldComplete[Verbatim[Blank][]], _HoldComplete}] &&
			AllTrue[Most[pairs], MatchQ[{HoldComplete[_Integer], _HoldComplete}]],
		Fold[
			Function[{fallback, pair}, Replace[{pair, fallback},
				{{HoldComplete[label_], HoldComplete[body_]}, HoldComplete[otherwise_]} :> HoldComplete[If[subject == label, body, otherwise]]
			]],
			Last[Last[pairs]],
			Reverse[Most[pairs]]
		],
		None
	]
]
literalSwitch[_, _] := None

(* the held conjunction of the comparisons of each value with the next, by the comparisons given, each held *)
neighborComparisons[values_List, comparisons_List] := Replace[
	Join @@ MapThread[
		Function[{left, comparison, right}, Replace[{comparison, left, right}, {HoldComplete[relation_], HoldComplete[x_], HoldComplete[y_]} :> HoldComplete[relation[x, y]]]],
		{Most[values], comparisons, Rest[values]}
	],
	HoldComplete[pairs___] :> HoldComplete[And[pairs]]
]

(* a sum, a product or a table over several iterators as the one over the first of the one over the others, as Wolfram
   evaluates it, an iterator naming the ones before it *)
idiomRewritten[HoldComplete[(construct : Sum | Product | Table)[body_, first_List, rest__List]], _] := HoldComplete[construct[construct[body, rest], first]]

(* the predicate of a quantifier over a range written with #, AnyTrue[Range[0, n], #^2 == n &], as the pure function of
   rangeElement, the name the reading gives its variable, so that the idioms of its body see it a natural number where
   the range is (rangeIterators); a body with a function of its own, whose # are its own, stays. The function is built
   with an inert head, as a Function in a right side would rename its variable *)
idiomRewritten[HoldComplete[(quantifier : AllTrue | AnyTrue | NoneTrue)[range_Range, Function[body_]]], _] /;
	FreeQ[HoldComplete[body], Function | SlotSequence | Slot[Except[1]]] :=
	Replace[
		ReplaceAll[HoldComplete[body], HoldPattern[Slot[1]] -> rangeElement],
		HoldComplete[predicate_] :> ReplaceAll[HoldComplete[quantifier[range, predicateFunction[rangeElement, predicate]]], predicateFunction -> Function]
	]

(* For positive n and x, the next Newton iterate y = (x + n/x)/2 satisfies y^2 = n + (x-y)^2.
   After the first step it decreases toward Sqrt[n], by at least 1 on every continuing step.
   At the stopping test n <= y^2 < n+1, so y and Sqrt[n] have the same integer part. *)
idiomRewritten[HoldComplete[IntegerPart[NestWhile[
	Function[Times[Plus[Slot[1], Times[number_Symbol, Power[Slot[1], -1]]], Power[2, -1]]],
	start_, Function[GreaterEqual[Abs[Plus[Slot[2], Times[-1, Slot[1]]]], 1]], 2
]]], _] /; positiveExpressionQ[HoldComplete[number]] &&
	MatchQ[HoldComplete[start], HoldComplete[_Integer?Positive | number | Power[2, Quotient[Plus[IntegerLength[number, 2], 1], 2]]]] :=
	integerSquareRootOf[HoldComplete[number]]
(* the integer square root of a natural number e, Floor[Sqrt[e]] (integerSquareRootOf), and whether e is a square,
   IntegerQ[Sqrt[e]], as whether that root squared is e *)
idiomRewritten[HoldComplete[Floor[Sqrt[number_]]], _] /; naturalExpressionQ[HoldComplete[number], $naturalNames] := integerSquareRootOf[HoldComplete[number]]
(* The floor of an exact positive-degree root of a natural number, with the square-root reading kept for degree two. *)
idiomRewritten[HoldComplete[Floor[Power[number_, Rational[1, 2] | Power[2, -1] | Times[1, Power[2, -1]]]]], _] /;
	naturalExpressionQ[HoldComplete[number], $naturalNames] :=
	integerSquareRootOf[HoldComplete[number]]
idiomRewritten[HoldComplete[Floor[Power[number_, Rational[1, degree_Integer] | Power[degree_Integer, -1] | Times[1, Power[degree_Integer, -1]]]]], _] /;
	degree >= 3 && MemberQ[$countingConstants, HoldComplete["integerRoot"]] && naturalExpressionQ[HoldComplete[number], $naturalNames] :=
	HoldComplete[Inactive["integerRoot"][number, degree]]
(* the integer square root of x - k^2 of a natural x and a natural k at most Floor[Sqrt[x]], by an iterator or a
   condition ($upperBounds), as in the lattice points of a disc, Sum[Floor[Sqrt[n - k^2]], {k, 0, Floor[Sqrt[n]]}]: k^2
   is at most x there, so the difference is a natural number, and the root is read under the condition k^2 <= x, which
   holds wherever it is evaluated and makes the reading's subtraction that of natural numbers *)
idiomRewritten[HoldComplete[Floor[Sqrt[Plus[whole_, Times[-1, Power[name_Symbol, 2]]] | Plus[Times[-1, Power[name_Symbol, 2]], whole_]]]], _] /;
	naturalExpressionQ[HoldComplete[whole], $naturalNames] && MemberQ[$naturalNames, HoldComplete[name]] &&
		MemberQ[Lookup[$upperBounds, HoldComplete[name], {}], HoldComplete[Floor[Sqrt[whole]]]] :=
	Replace[integerSquareRootOf[HoldComplete[whole - name^2]], HoldComplete[root_] :> HoldComplete[If[name^2 <= whole, root, 0]]]
idiomRewritten[HoldComplete[IntegerQ[Sqrt[number_]]], _] /; naturalExpressionQ[HoldComplete[number], $naturalNames] :=
	Replace[integerSquareRootOf[HoldComplete[number]], HoldComplete[root_] :> HoldComplete[root^2 == number]]
(* whether a difference x - y of natural numbers is a square, IntegerQ[Sqrt[x - y]], as whether some r with 0 <= r <= x
   has r^2 + y == x, a quantifier over a Range of natural numbers that subtracts nothing: where the difference is negative,
   and its root no integer, none has, so the reading needs no bound that says y <= x. The root's name is the reading's own,
   squareRoot, which no user's name is, and x and y, natural expressions, hold no other; the rule writes the predicate
   with the inert head rootPredicate, as a rule would rename the variable of a Function on its right side *)
idiomRewritten[HoldComplete[IntegerQ[Sqrt[Plus[terms__]]]], _] := With[
	{
		added = DeleteCases[HoldComplete[terms], $subtractedPart],
		subtracted = Cases[HoldComplete[terms], part : $subtractedPart :> subtractedTerm[HoldComplete[part]]]
	},
	ReplaceAll[
		Replace[{heldSum[added], heldSum[Apply[Join, subtracted]]}, {HoldComplete[x_], HoldComplete[y_]} :> HoldComplete[AnyTrue[Range[0, x], rootPredicate[squareRoot, squareRoot^2 + y == x]]]],
		rootPredicate -> Function
	] /;
		subtracted =!= {} && added =!= HoldComplete[] &&
		naturalExpressionQ[heldSum[added], $naturalNames] && naturalExpressionQ[heldSum[Apply[Join, subtracted]], $naturalNames]
]
idiomRewritten[HoldComplete[NestWhileList[f_Symbol, initial_, Function[
	And[UnsameQ[Last[{SlotSequence[1]}], 0], UnsameQ[SlotSequence[1]]]
], All, steps_]], _] /;
	restrictedArgumentsQ[HoldComplete[f, initial, steps]] &&
	naturalExpressionQ[HoldComplete[initial], $naturalNames] &&
	naturalExpressionQ[HoldComplete[steps], $naturalNames] && ! systemSymbolQ[f] :=
	HoldComplete[Inactive[distinctOrbit][Function[{point}, f[point]], initial, steps]]

(* NestWhile[f, x, test], f applied from x while test holds, and of the list of its values NestWhileList[f, x, test]
   the number of the values, Length, and the last, Last, as the While loop that steps a local of its own from x, and
   counts the values from 1 for Length (nestWhileLoop); the reading reads the loop through fuel where a local falls at
   every step. A function or a test that is no function of one variable stays *)
idiomRewritten[HoldComplete[NestWhile[function_, initial_, test_] | Last[NestWhileList[function_, initial_, test_]]], _] :=
	With[{loop = nestWhileLoop["Last", HoldComplete[function], HoldComplete[initial], HoldComplete[test]]}, loop /; loop =!= None]
idiomRewritten[HoldComplete[Length[NestWhileList[function_, initial_, test_]]], _] :=
	With[{loop = nestWhileLoop["Length", HoldComplete[function], HoldComplete[initial], HoldComplete[test]]}, loop /; loop =!= None]
idiomRewritten[HoldComplete[Length[Select[Range[bounds__], Function[variable_Symbol | {variable_Symbol}, body_]]]], _] := HoldComplete[Sum[If[body, 1, 0], {variable, bounds}]]
(* a pure function of #, its slot named by a symbol of its own *)
idiomRewritten[HoldComplete[Length[Select[Range[bounds__], Function[body_]]]], _] := With[{element = Unique[selectedElement]},
	Replace[ReplaceAll[HoldComplete[body], HoldPattern[Slot[1]] -> element], HoldComplete[property_] :> HoldComplete[Sum[If[property, 1, 0], {element, bounds}]]]
]
(* A natural range must be a range of numbers before its predicate can
   become a test on the index. Floor can disappear on a known integer.
   Do not infer the domain of another argument from a use in the test. *)
selectionBoundQ::usage = "selectionBoundQ[bound, integers] recognizes an integral bound of a selection or count."

selectionBoundQ[HoldComplete[Floor[value_]], integers_List] := integerFormQ[HoldComplete[value], integers]
selectionBoundQ[bound_HoldComplete, integers_List] := integerFormQ[bound, integers]

selectionDomainQ::usage = "selectionDomainQ[bounds, predicate, integers] tests the bounds and the free arguments of a range predicate."

selectionDomainQ[bounds_HoldComplete, predicate_HoldComplete, integers_List] :=
	1 <= Length[bounds] <= 3 &&
	(Length[bounds] < 3 || MatchQ[bounds, HoldComplete[_, _, step_Integer /; step != 0]]) &&
	restrictedArgumentsQ[predicate] &&
	With[{names = Union[integers, $naturalNames]},
		AllTrue[heldParts[bounds], Function[bound, selectionBoundQ[bound, names]]]
	]

(* Test a pure predicate on each value, once. A predicate with other
   slots or a nested binder needs its own reading. *)
idiomRewritten[HoldComplete[Count[Range[bounds__], Verbatim[PatternTest][Verbatim[Blank][], predicate_Function]]], integers_List] /;
	selectionDomainQ[HoldComplete[bounds], HoldComplete[predicate], integers] &&
	FreeQ[HoldComplete[predicate], _SlotSequence | Slot[Except[1]] | _Module | _With | _Block] := With[
	{element = Unique[selectedElement]},
	Replace[heldApplication[HoldComplete[predicate], element], {
		HoldComplete[test_] /; FreeQ[HoldComplete[test], _Function | _Slot | _SlotSequence] :>
			HoldComplete[Sum[If[test, 1, 0], {element, bounds}]],
		_ -> None
	}]
]

idiomRewritten[HoldComplete[Floor[number_Symbol]], integers_List] /;
	MemberQ[integers, HoldComplete[number]] := HoldComplete[number]

(* A common maximum of two lists of unitary divisors compares
   natural numbers. The quotient paired with a divisor in a selection
   is passed to the positive argument only within the divisor range. *)
unitaryListQ::usage = "unitaryListQ[helper] tests whether a function selects the divisors coprime to their complements."

unitaryListQ[held : HoldComplete[helper_Symbol]] := plainNumericHelperQ[held] && MatchQ[definitionStatements[helper], {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]]],
		Select[Divisors[n_Symbol], Function[CoprimeQ[Slot[1], Times[n_Symbol, Power[Slot[1], -1]]]]]]]
}]

divisorPairQ::usage = "divisorPairQ[first, second] recognizes two positive arguments or a divisor with its complementary quotient."

divisorPairQ[HoldComplete[d_Symbol], HoldComplete[Quotient[n_Symbol, d_Symbol]]] :=
	MemberQ[$positiveNames, HoldComplete[d]] && MemberQ[$positiveNames, HoldComplete[n]]
divisorPairQ[first_HoldComplete, second_HoldComplete] := positiveExpressionQ[first] && positiveExpressionQ[second]

idiomRewritten[HoldComplete[SameQ[Max[Intersection[helper_Symbol[first_], helper_Symbol[second_]]], maximum_Integer?Positive]], _] /;
	restrictedArgumentsQ[HoldComplete[helper, first, second]] &&
	divisorPairQ[HoldComplete[first], HoldComplete[second]] && unitaryListQ[HoldComplete[helper]] :=
	HoldComplete[Inactive[commonMaximum][helper[first], helper[second], maximum]]

idiomRewritten[HoldComplete[Count[Range[bounds__], Verbatim[Condition][Verbatim[Pattern][variable_Symbol, Verbatim[Blank][]], condition_]]], _] := HoldComplete[Sum[If[condition, 1, 0], {variable, bounds}]]
(* a predicate by its name, Length[Select[Range[n], PrimeQ]] or Count[Range[n], _?PrimeQ], called at a symbol of its
   own *)
idiomRewritten[HoldComplete[Length[Select[Range[bounds__], name_Symbol]] | Count[Range[bounds__], Verbatim[PatternTest][Verbatim[Blank][], name_Symbol]]], _] :=
	With[{element = Unique[selectedElement]}, HoldComplete[Sum[If[name[element], 1, 0], {element, bounds}]]]
(* the sum and the product of the elements of a range with a property, Total[Select[Range[...], p]], Plus @@ and Times @@
   of it, as the Sum and the Product over the range of the element where it has the property and of 0 or 1 elsewhere,
   as Times @@ Select[Range[n], PrimeQ], the primorial of n; and a sum or a product over such a selection, or over the
   divisors of a positive n with a property, Sum[body, {k, Select[Range[...], p]}] or Product[body, {k,
   Select[Divisors[n], p]}], the same of the body; p a function of one variable or a function's name (heldApplication) *)
idiomRewritten[HoldComplete[Total[Select[Range[bounds__], predicate_]] | Apply[Plus, Select[Range[bounds__], predicate_]]], _] :=
	With[{read = selectionReduced[Sum, HoldComplete[predicate], HoldComplete[bounds], None]}, read /; read =!= None]
idiomRewritten[HoldComplete[Apply[Times, Select[Range[bounds__], predicate_]]], _] :=
	With[{read = selectionReduced[Product, HoldComplete[predicate], HoldComplete[bounds], None]}, read /; read =!= None]
idiomRewritten[HoldComplete[(operation : Sum | Product)[body_, {element_Symbol, Select[Range[bounds__], predicate_]}]], _] :=
	With[{read = selectionReduced[operation, HoldComplete[predicate], HoldComplete[bounds], {element, HoldComplete[body], None}]}, read /; read =!= None]
idiomRewritten[HoldComplete[(operation : Sum | Product)[body_, {element_Symbol, Select[Divisors[number_], predicate_]}]], _] /; positiveExpressionQ[HoldComplete[number]] :=
	With[{read = selectionReduced[operation, HoldComplete[predicate], HoldComplete[1, number], {element, HoldComplete[body], HoldComplete[number]}]}, read /; read =!= None]
(* A fold of subset sums starts with the empty subset. Bit s of the accumulator indicates
   whether s is reachable. Including d shifts the bits left by d, union is BitOr and reduction
   modulo 2^(n+1) drops just the sums above n. The proper divisors of positive n are the divisors
   encountered in Range[n-1]. The final membership test asks for bit n. *)
idiomRewritten[HoldComplete[MemberQ[Fold[
	Function[Union[Slot[1], Select[Plus[Slot[1], Slot[2]], Function[LessEqual[Slot[1], number_Symbol]]]]],
	{0}, Most[Divisors[number_Symbol]]
], number_Symbol]], _] /; positiveExpressionQ[HoldComplete[number]] && MemberQ[$countingConstants, HoldComplete[BitOr]] :=
	With[{bits = Unique[foldValue], divisor = Unique[divisorElement]},
		scopesMade[HoldComplete[OddQ[Quotient[
			Fold[loopFunction[{bits, divisor}, If[Divisible[number, divisor],
				Mod[BitOr[bits, bits 2^divisor], 2^(number + 1)], bits
			]], 1, Range[number - 1]],
			2^number
		]]]]
	]
(* A selection that returns the list itself, in increasing order. Fold starts at 1 for a positive
   lower bound. Testing the lower bound first keeps the original predicate on its stated domain. *)
idiomRewritten[HoldComplete[Select[Range[upper_], predicate_]], integers_List] /;
	selectionDomainQ[HoldComplete[upper], HoldComplete[predicate], integers] :=
	With[{read = selectedList[HoldComplete[predicate], 1, HoldComplete[upper], False]}, read /; read =!= None]
idiomRewritten[HoldComplete[Select[Range[lower_Integer?NonNegative, upper_], predicate_]], integers_List] /;
	selectionDomainQ[HoldComplete[upper], HoldComplete[predicate], integers] :=
	With[{read = selectedList[HoldComplete[predicate], lower, HoldComplete[upper], False]}, read /; read =!= None]
idiomRewritten[HoldComplete[Select[Divisors[number_], predicate_]], _] /;
	restrictedArgumentsQ[HoldComplete[number, predicate]] &&
	positiveExpressionQ[HoldComplete[number]] :=
	With[{read = selectedList[HoldComplete[predicate], 1, HoldComplete[number], True]}, read /; read =!= None]
(* A sum of binomial coefficients with integer weights is positive
   for nonnegative bounds and an alphabet of at least two letters. Its initial
   term is one, so rounding a quotient by this sum is total. *)
binomialSumHelperQ::usage = "binomialSumHelperQ[helper] tests for the sum of Binomial[n, i] (q - 1)^i for i from zero through the second argument."

binomialSumHelperQ[HoldComplete[helper_Symbol]] := plainNumericHelperQ[HoldComplete[helper]] &&
	MatchQ[definitionStatements[helper], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[
			Verbatim[Pattern][n_Symbol, Verbatim[Blank][]], Verbatim[Pattern][t_Symbol, Verbatim[Blank][]], Verbatim[Pattern][q_Symbol, Verbatim[Blank][]]
		]], Sum[Times[Binomial[n_Symbol, i_Symbol], Power[Plus[q_Symbol, -1], i_Symbol]], {i_Symbol, 0, t_Symbol}]]] /;
			DuplicateFreeQ[{HoldComplete[n], HoldComplete[t], HoldComplete[q], HoldComplete[i]}]
	}]

binomialSumBound::usage = "binomialSumBound[bound] gives the nonnegative upper limit of a binomial sum when rounding a quotient."

binomialSumBound[HoldComplete[Plus[d_Symbol, -1]]] /; positiveExpressionQ[HoldComplete[d]] := HoldComplete[d - 1]
binomialSumBound[HoldComplete[Floor[Times[Plus[d_Symbol, -1], Power[2, -1]]]]] /; positiveExpressionQ[HoldComplete[d]] := HoldComplete[Quotient[d - 1, 2]]
binomialSumBound[_] := None

(* The denominator starts with one. Since q^n is positive, rounding
   the quotient up gives one plus the integer quotient of q^n - 1
   by the same denominator. Preserve the order of the roundings. *)
binomialSumQuotient::usage = "binomialSumQuotient[round, power, bound] reads a power divided by its partial binomial sum."

binomialSumQuotient[round_, HoldComplete[q_, n_], HoldComplete[last_]] := With[
	{i = Unique[sumIndex]},
	If[round === Floor,
		HoldComplete[Quotient[q^n, Sum[Binomial[n, i] (q - 1)^i, {i, 0, last}]]],
		HoldComplete[Quotient[q^n - 1, Sum[Binomial[n, i] (q - 1)^i, {i, 0, last}]] + 1]
	]
]

idiomRewritten[HoldComplete[Floor[Times[Power[q_, n_Symbol], Power[helper_Symbol[n_Symbol, limit_, q_], -1]]]], ints_List] /;
	MemberQ[ints, HoldComplete[n]] && ! MemberQ[ints, HoldComplete[helper]] &&
	(MemberQ[ints, HoldComplete[q]] || IntegerQ[Unevaluated[q]]) &&
	positiveExpressionQ[HoldComplete[n]] && atLeastTwoQ[HoldComplete[q]] &&
	MatchQ[binomialSumBound[HoldComplete[limit]], _HoldComplete] && binomialSumHelperQ[HoldComplete[helper]] :=
	binomialSumQuotient[Floor, HoldComplete[q, n], binomialSumBound[HoldComplete[limit]]]

idiomRewritten[HoldComplete[Ceiling[Times[Power[q_, n_Symbol], Power[helper_Symbol[n_Symbol, limit_, q_], -1]]]], ints_List] /;
	MemberQ[ints, HoldComplete[n]] && ! MemberQ[ints, HoldComplete[helper]] &&
	(MemberQ[ints, HoldComplete[q]] || IntegerQ[Unevaluated[q]]) &&
	positiveExpressionQ[HoldComplete[n]] && atLeastTwoQ[HoldComplete[q]] &&
	MatchQ[binomialSumBound[HoldComplete[limit]], _HoldComplete] && binomialSumHelperQ[HoldComplete[helper]] :=
	binomialSumQuotient[Ceiling, HoldComplete[q, n], binomialSumBound[HoldComplete[limit]]]

shiftedPrimeProductQ::usage = "shiftedPrimeProductQ[helper] tests whether a function multiplies its argument by the product of 1 + 1/p over its prime divisors."

shiftedPrimeProductQ[HoldComplete[helper_Symbol]] := plainNumericHelperQ[HoldComplete[helper]] &&
	MatchQ[definitionStatements[helper], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[Verbatim[Pattern][n_Symbol, Verbatim[Blank][]]]],
			Times[n_Symbol, Apply[Times, Map[Function[Plus[1, Times[1, Power[Slot[1], -1]]]], primes_Symbol[n_Symbol]]]]]] /;
			HoldComplete[primes] =!= HoldComplete[n] && distinctPrimeFactorsQ[HoldComplete[primes]]
	}]

idiomRewritten[HoldComplete[Floor[Times[weight_Symbol, Times[helper_Symbol[n_Symbol], Power[k_Integer, -1]]]]], ints_List] /;
	MemberQ[ints, HoldComplete[weight]] && MemberQ[ints, HoldComplete[n]] && ! MemberQ[ints, HoldComplete[helper]] &&
	IntegerQ[Unevaluated[k]] && k > 0 && positiveExpressionQ[HoldComplete[weight]] && positiveExpressionQ[HoldComplete[n]] &&
	shiftedPrimeProductQ[HoldComplete[helper]] := With[{value = Unique[foldValue], divisor = Unique[divisorElement]},
	scopesMade[HoldComplete[Quotient[weight Fold[
		loopFunction[{value, divisor}, If[Divisible[n, divisor] && PrimeQ[divisor], Quotient[value, divisor] (divisor + 1), value]],
		n, Range[n]
	], k]]]
]

(* CoprimeQ[a, b], which Wolfram defines as GCD[a, b] == 1, CoprimeQ[0, 0] false *)
idiomRewritten[HoldComplete[CoprimeQ[a_, b_]], _] := HoldComplete[GCD[a, b] == 1]
(* a count over a range, Sum[If[c, 1, 0], {k, ...}], however it was written, with Select, Count, Boole or Sum, as the
   environment's constant it equals (countedConstant) *)
idiomRewritten[HoldComplete[Sum[If[condition_, 1, 0], {element_Symbol, bounds__}]], _] :=
	With[{named = countedConstant[HoldComplete[condition], HoldComplete[element], HoldComplete[bounds]]}, named /; named =!= None]
(* a sum or product whose iterator k runs from a literal l >= 2, as the one from 0 of If[k >= l, body, 0], or of 1
   for a product, the terms below l empty, since the reading reads iterators from 0 or 1; the body is read where k >= l,
   as (k - 2)! of a k from 2 needs. It comes after the counts above, which read such a sum as a constant *)
idiomRewritten[HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, lower_Integer, upper_}]], _] /; lower >= 2 && ! MatchQ[Unevaluated[upper], _List] :=
	With[{empty = If[operation === Sum, 0, 1]}, HoldComplete[operation[If[index >= lower, body, empty], {index, 0, upper}]]]
(* a sum or product whose iterator k runs from l >= 0 to e - c, of a natural e and a literal c >= 1, as the one from
   l + c to e of the body at k - c, the same terms, so that its bound is natural; n - 1 of a positive n from 1 stays,
   a natural bound already, and so does a body that binds k again *)
idiomRewritten[HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, lower_Integer, Plus[upper_, negated_Integer]}]], _] /;
	negated < 0 && lower >= 0 && naturalExpressionQ[HoldComplete[upper], $naturalNames] &&
		! (negated === -1 && lower === 1 && positiveExpressionQ[HoldComplete[upper]]) && ! MemberQ[reboundNames[HoldComplete[body]], HoldComplete[index]] :=
	With[{start = lower - negated},
		Replace[ReplaceAll[HoldComplete[body], HoldPattern[index] :> index + negated], HoldComplete[shifted_] :> HoldComplete[operation[shifted, {index, start, upper}]]]
	]
(* a quotient whose factors (productFactors), in any order and grouping, are those of the least common multiple or of a
   binomial coefficient, as the environment's function it equals (factorsRewritten) *)
idiomRewritten[held : HoldComplete[_Times], _] := With[{named = factorsRewritten[productFactors[held]]}, named /; named =!= None]
(* A loop that accumulates the one local of a Module, Module[{s = init}, Do[update, iterator]; result] or Module[{s},
   s = init; Do[update, iterator]; result], is the Fold or the Nest it computes: the update s = e, s += e, s -= e,
   s *= e, s++ or s--, under If where it is conditional, gives the value of s after a step, of s and the iterator's
   name k; Do over {k, n} or {k, l, m} of integers is Fold[Function[{s, k}, value], init, Range[...]], which does
   nothing where the range is empty, as Do does, and over {n} Nest[Function[s, value], init, n]; the result is the
   result with s written as that value. sumByDo[n_Integer?NonNegative] := Module[{s = 0}, Do[s += k, {k, n}]; s] is
   Fold[Function[{s, k}, s + k], 0, Range[n]]. A loop of any other form, or whose update assigns anything else, stays. *)
idiomRewritten[held : HoldComplete[Module[{Set[local_Symbol, initial_]}, CompoundExpression[loop_, result_]]], integers_List] :=
	Replace[accumulatedLoop[HoldComplete[local], HoldComplete[initial], HoldComplete[loop], HoldComplete[result], integers], $Failed -> held]
idiomRewritten[held : HoldComplete[Module[{local_Symbol}, CompoundExpression[Set[local_Symbol, initial_], loop_, result_]]], integers_List] :=
	Replace[accumulatedLoop[HoldComplete[local], HoldComplete[initial], HoldComplete[loop], HoldComplete[result], integers], $Failed -> held]
(* A loop that updates several locals of a Module, Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}, {n}]; a], is the
   Nest or the Fold of the tuple of their values, nested pairs as a recursion on the values before has them; a local
   without an initial value gets it from the statements before the loop, Module[{a, b}, a = 0; b = 1; loop; result].
   The statements of a step give the locals' values after it of their values before, in order: a = e, a += e, a -= e,
   a *= e, a++ and a--, {a, b} = {e, f} of the values before it, and If of those. A While over a counter, a local
   that one statement of the body steps by 1 and nothing else assigns, runs the steps its test and initial value say
   (loopCount), as Do over their number does: Module[{a = 0, b = 1, k = 0}, While[k < n, {a, b} = {b, a + b}; k++]; a]
   is the first of Nest over the triples of a, b and k, n times. The result is read of the locals' values after the loop, both inactive *)
idiomRewritten[held : HoldComplete[Module[{_, __}, CompoundExpression[__]]], integers_List] :=
	Replace[updatedLocalsLoop[held, integers], $Failed -> held]
idiomRewritten[held_HoldComplete, _] := held

(* the loop of an idiom of digits, or None *)
digitReading[held_HoldComplete] := Replace[digitIdiom[held], {
	{kind_, digits_HoldComplete} :> Replace[digitsOf[digits], {{number_HoldComplete, base_Integer} :> digitLoop[kind, number, base], _ -> None}],
	_ -> None
}]

(* the loop of NestWhile, "Last", or of the number of the values of NestWhileList, "Length", with locals of its own,
   the value and the count: Module[{v = x}, While[test[v], v = f[v]]; v] and Module[{v = x, c = 1}, While[test[v],
   v = f[v]; c = c + 1]; c], written loopModule until the rule is done, as a rule would rename the locals of a Module on
   its right side; None where the function or the test is no function of one variable *)
nestWhileLoop[kind_String, function_HoldComplete, HoldComplete[initial_], test_HoldComplete] := With[
	{value = Unique[nestedValue], count = Unique[nestCount]},
	Replace[
		{heldApplication[test, value], heldApplication[function, value]},
		{
			{HoldComplete[holds_], HoldComplete[step_]} :> ReplaceAll[
				If[ kind === "Length",
					HoldComplete[loopModule[{value = initial, count = 1}, While[holds, value = step; count = count + 1]; count]],
					HoldComplete[loopModule[{value = initial}, While[holds, value = step]; value]]
				],
				loopModule -> Module
			],
			_ :> None
		}
	]
]

(* a held function of one variable applied to a symbol, held: Function[v, body] or Function[{v}, body] with v the
   symbol, a pure function of # with # the symbol, and a function's name called at it; None for any other *)
heldApplication[HoldComplete[Function[variable_Symbol | {variable_Symbol}, body_]], argument_Symbol] := ReplaceAll[HoldComplete[body], HoldPattern[variable] -> argument]
heldApplication[HoldComplete[Function[body_]], argument_Symbol] /; FreeQ[HoldComplete[body], Function] := ReplaceAll[HoldComplete[body], HoldPattern[Slot[1]] -> argument]
heldApplication[HoldComplete[name_Symbol], argument_Symbol] := HoldComplete[name[argument]]
heldApplication[_, _] := None

selectedList::usage = "selectedList[predicate, lower, upper, divisors] gives a fold that collects matching elements of a natural range, optionally restricted to divisors of its upper bound."
selectedList[predicate_HoldComplete, lower_Integer, HoldComplete[upper_], divisors_] := With[
	{element = Unique[selectedElement], list = Unique[foldValue]},
	{test = heldApplication[predicate, element]},
	Replace[
		If[divisors, divisorBody[test, HoldComplete[upper], HoldComplete[element]], test],
		{
			HoldComplete[property_] /; FreeQ[HoldComplete[property], _Slot | _SlotSequence] :> Replace[{
				Which[
					divisors, HoldComplete[Divisible[upper, element] && property],
					lower > 1, HoldComplete[element >= lower && property],
					True, HoldComplete[property]
				],
				If[lower === 0, HoldComplete[Range[0, upper]], HoldComplete[Range[upper]]]
			}, {HoldComplete[condition_], HoldComplete[range_]} :> scopesMade[HoldComplete[
				Fold[loopFunction[{list, element}, If[condition, Append[list, element], list]], {}, range]
			]]],
			_ -> None
		}
	]
]

(* the Sum or the Product over the bounds of If[property, value, unit]: the value the element itself where no body is
   given, or the body at its own iterator, and where a number is given the property that the element divides it as
   well; None where the predicate is no function of one variable *)
selectionReduced[operation_, predicate_HoldComplete, bounds_HoldComplete, None] := With[{element = Unique[selectedElement]},
	selectionReduced[operation, predicate, bounds, {element, HoldComplete[element], None}]
]
selectionReduced[operation_, predicate_HoldComplete, HoldComplete[bounds__], {element_Symbol, HoldComplete[body_], divided_}] := With[
	{unit = Replace[operation, {Sum -> 0, Product -> 1}]},
	Replace[
		{heldApplication[predicate, element], divided},
		{
			{HoldComplete[property_], None} :> HoldComplete[operation[If[property, body, unit], {element, bounds}]],
			{HoldComplete[property_], HoldComplete[number_]} :> HoldComplete[operation[If[Divisible[number, element] && property, body, unit], {element, bounds}]],
			_ -> None
		}
	]
]

(* {kind, HoldComplete[IntegerDigits[...]]} of an idiom of digits, or None: the kind a name, or {"PowerTotal", k} of
   the power k, {"MapTotal", f} and {"MapProduct", f} of the function f at each digit, {"Count", d} of the digit d and
   {"FromDigits", c} of the base c the digits are read in *)
digitIdiom[HoldComplete[Total[Power[digits_, power_]]]] := {{"PowerTotal", HoldComplete[power]}, HoldComplete[digits]}
digitIdiom[HoldComplete[Total[Map[function_, digits_]] | Apply[Plus, Map[function_, digits_]]]] := {{"MapTotal", HoldComplete[function]}, HoldComplete[digits]}
digitIdiom[HoldComplete[Apply[Times, Map[function_, digits_]]]] := {{"MapProduct", HoldComplete[function]}, HoldComplete[digits]}
digitIdiom[HoldComplete[Count[digits_, digit_Integer]]] := {{"Count", digit}, HoldComplete[digits]}
digitIdiom[HoldComplete[DigitCount[number_, base_Integer, digit_Integer]]] /; 0 <= digit < base := {{"Count", digit}, HoldComplete[IntegerDigits[number, base]]}
(* Removing a digit before a product is the same as replacing its factor by 1. *)
digitIdiom[HoldComplete[Apply[Times, DeleteCases[digits_, digit_Integer]]]] :=
	{{"MapProduct", HoldComplete[Function[If[Slot[1] == digit, 1, Slot[1]]]]}, HoldComplete[digits]}
digitIdiom[HoldComplete[Total[digits_] | Apply[Plus, digits_]]] := {"Total", HoldComplete[digits]}
digitIdiom[HoldComplete[Apply[Times, digits_]]] := {"Product", HoldComplete[digits]}
digitIdiom[HoldComplete[Length[digits_]]] := {"Length", HoldComplete[digits]}
digitIdiom[HoldComplete[First[digits_]]] := {"First", HoldComplete[digits]}
digitIdiom[HoldComplete[Last[digits_]]] := {"Last", HoldComplete[digits]}
digitIdiom[HoldComplete[Max[digits_]]] := {"Max", HoldComplete[digits]}
digitIdiom[HoldComplete[Min[digits_]]] := {"Min", HoldComplete[digits]}
digitIdiom[HoldComplete[FromDigits[Reverse[digits : IntegerDigits[_]]]]] := {"Reverse", HoldComplete[digits]}
digitIdiom[HoldComplete[FromDigits[Reverse[digits : IntegerDigits[_, base_]], base_]]] := {"Reverse", HoldComplete[digits]}
digitIdiom[HoldComplete[FromDigits[digits : IntegerDigits[__]]]] := {{"FromDigits", 10}, HoldComplete[digits]}
digitIdiom[HoldComplete[FromDigits[digits : IntegerDigits[__], radix_Integer]]] /; radix >= 2 := {{"FromDigits", radix}, HoldComplete[digits]}
digitIdiom[HoldComplete[IntegerReverse[arguments__]]] := {"Reverse", HoldComplete[IntegerDigits[arguments]]}
digitIdiom[HoldComplete[IntegerLength[arguments__]]] := {"IntegerLength", HoldComplete[IntegerDigits[arguments]]}
digitIdiom[HoldComplete[IntegerExponent[arguments__]]] := {"Exponent", HoldComplete[IntegerDigits[arguments]]}
digitIdiom[_] := None

(* {HoldComplete[e], b} of IntegerDigits[e, b], e a natural expression of the names that take natural numbers alone and
   b a literal of at least 2, 10 where none is given, or None *)
digitsOf[HoldComplete[IntegerDigits[number_]]] := digitsOf[HoldComplete[IntegerDigits[number, 10]]]
digitsOf[HoldComplete[IntegerDigits[number_, base_Integer]]] /; base >= 2 && naturalExpressionQ[HoldComplete[number], $naturalNames] := {HoldComplete[number], base}
digitsOf[_] := None

(* the loop of a kind of idiom of digits, of a natural number and a base, with locals of its own, the remaining
   number and the value; the exponent of an expression positive where the statement's names are (positiveExpressionQ),
   as 2 n of a positive n, since Wolfram's is Infinity at 0, and None of another *)
digitLoop[{"PowerTotal", HoldComplete[power_]}, HoldComplete[number_], base_Integer] /; positiveExpressionQ[HoldComplete[power]] :=
	With[{remaining = Unique[remainingNumber], value = Unique[digitValue]},
		ReplaceAll[
			HoldComplete[loopModule[{remaining = number, value = 0}, While[remaining > 0, value = value + Mod[remaining, base]^power; remaining = Quotient[remaining, base]]; value]],
			loopModule -> Module
		]
	]
(* the loop of a function of one variable at each digit, summed or multiplied, its value at 0 where the number is 0,
   whose digits are {0}: the function applied to a name for the digit, 0 there and the last digit of the remaining
   number in the loop; None where it is no function of one variable *)
digitLoop[{kind : "MapTotal" | "MapProduct", function_HoldComplete}, HoldComplete[number_], base_Integer] :=
	With[{remaining = Unique[remainingNumber], value = Unique[digitValue], digit = Unique[mappedDigit]},
		Replace[heldApplication[function, digit], {
			applied_HoldComplete :> Replace[
				{ReplaceAll[applied, HoldPattern[digit] -> 0], ReplaceAll[applied, HoldPattern[digit] :> Mod[remaining, base]]},
				{HoldComplete[atZero_], HoldComplete[term_]} :> ReplaceAll[
					If[ kind === "MapTotal",
						HoldComplete[If[number == 0, atZero, loopModule[{remaining = number, value = 0}, While[remaining > 0, value = value + term; remaining = Quotient[remaining, base]]; value]]],
						HoldComplete[If[number == 0, atZero, loopModule[{remaining = number, value = 1}, While[remaining > 0, value = value term; remaining = Quotient[remaining, base]]; value]]]
					],
					loopModule -> Module
				]
			],
			_ -> None
		}]
	]
digitLoop[{"Count", digit_Integer}, HoldComplete[number_], base_Integer] :=
	With[{remaining = Unique[remainingNumber], value = Unique[digitValue], atZero = If[digit == 0, 1, 0]},
		ReplaceAll[
			HoldComplete[If[number == 0, atZero, loopModule[{remaining = number, value = 0}, While[remaining > 0, value = value + If[Mod[remaining, base] == digit, 1, 0]; remaining = Quotient[remaining, base]]; value]]],
			loopModule -> Module
		]
	]
digitLoop[{"FromDigits", radix_Integer}, HoldComplete[number_], radix_Integer] := HoldComplete[number]
digitLoop[{"FromDigits", radix_Integer}, HoldComplete[number_], base_Integer] :=
	With[{remaining = Unique[remainingNumber], value = Unique[digitValue], place = Unique[digitPlace]},
		ReplaceAll[
			HoldComplete[loopModule[{remaining = number, value = 0, place = 1}, While[remaining > 0, value = value + Mod[remaining, base] place; place = radix place; remaining = Quotient[remaining, base]]; value]],
			loopModule -> Module
		]
	]
digitLoop[kind_String, HoldComplete[number_], base_Integer] /; kind =!= "Exponent" || positiveExpressionQ[HoldComplete[number]] :=
	With[{remaining = Unique[remainingNumber], value = Unique[digitValue], largest = base - 1},
		ReplaceAll[
			Replace[kind, {
				"Total" :> HoldComplete[loopModule[{remaining = number, value = 0}, While[remaining > 0, value = value + Mod[remaining, base]; remaining = Quotient[remaining, base]]; value]],
				"Product" :> HoldComplete[If[number == 0, 0, loopModule[{remaining = number, value = 1}, While[remaining > 0, value = value Mod[remaining, base]; remaining = Quotient[remaining, base]]; value]]],
				"Length" :> HoldComplete[If[number == 0, 1, loopModule[{remaining = number, value = 0}, While[remaining > 0, value = value + 1; remaining = Quotient[remaining, base]]; value]]],
				"IntegerLength" :> HoldComplete[loopModule[{remaining = number, value = 0}, While[remaining > 0, value = value + 1; remaining = Quotient[remaining, base]]; value]],
				"Reverse" :> HoldComplete[loopModule[{remaining = number, value = 0}, While[remaining > 0, value = base value + Mod[remaining, base]; remaining = Quotient[remaining, base]]; value]],
				"First" :> HoldComplete[loopModule[{remaining = number}, While[remaining >= base, remaining = Quotient[remaining, base]]; remaining]],
				"Last" :> HoldComplete[Mod[number, base]],
				"Max" :> HoldComplete[loopModule[{remaining = number, value = 0}, While[remaining > 0, value = Max[value, Mod[remaining, base]]; remaining = Quotient[remaining, base]]; value]],
				"Min" :> HoldComplete[If[number == 0, 0, loopModule[{remaining = number, value = largest}, While[remaining > 0, value = Min[value, Mod[remaining, base]]; remaining = Quotient[remaining, base]]; value]]],
				"Exponent" :> HoldComplete[loopModule[{remaining = number, value = 0}, While[remaining > 0 && Mod[remaining, base] == 0, value = value + 1; remaining = Quotient[remaining, base]]; value]]
			}],
			loopModule -> Module
		]
	]
digitLoop[_, _HoldComplete, _Integer] := None

(* the integer square root of a natural number e: "integerSquareRoot"[e], given the compiler inactive by its name, where
   the environment being formalized in declares it, as "NumberTheory" does, so that every reading of the root is a
   call of the one constant; elsewhere Newton's loop *)
integerSquareRootOf[HoldComplete[number_]] /; TrueQ[$squareRootConstant] := HoldComplete[Inactive["integerSquareRoot"][number]]
integerSquareRootOf[number_HoldComplete] := squareRootLoop[number]

(* whether the environment being formalized in declares "integerSquareRoot", which formalize sets *)
$squareRootConstant = False

(* Newton's loop for the integer square root of a natural number e: x from e and y from Quotient[e + 1, 2], and while
   0 < y < x, x = y and y = Quotient[x + Quotient[e, x], 2]; x falls at each step by the test itself. The iterates stay
   at least the root, so y is 0 only where e is, where the loop does not run, and 0 < y adds nothing to Wolfram's test
   but lets the analysis prove that Quotient[e, x] divides by at least 1 *)
squareRootLoop[HoldComplete[number_]] := With[{root = Unique[squareRoot], next = Unique[nextRoot]},
	ReplaceAll[
		HoldComplete[loopModule[{root = number, next = Quotient[number + 1, 2]}, While[0 < next && next < root, root = next; next = Quotient[root + Quotient[number, root], 2]]; root]],
		loopModule -> Module
	]
]

(* the loop's result with its local written as the loop's value, as With would give it and the reading reads, or
   $Failed where the result assigns or binds the local again *)
accumulatedLoop[local : HoldComplete[name_Symbol], initial_HoldComplete, loop_HoldComplete, result_HoldComplete, integers_List] := Replace[
	loopValue[local, initial, loop, integers],
	{
		value : HoldComplete[_] /; FreeQ[result, $assignment] && FreeQ[result, construct_ /; MemberQ[boundNames[HoldComplete[construct]], Verbatim[HoldPattern[name]]]] :>
			substitutedBody[result, {local -> value}],
		_ -> $Failed
	}
]

(* the Fold or Nest of a Do loop over at most two bounds or a count, integer polynomials free of the local and the
   iterator's name, or $Failed *)
loopValue[HoldComplete[local_Symbol], HoldComplete[initial_], HoldComplete[Do[update_, {element_Symbol, bounds__}]], integers_List] /;
	Length[HoldComplete[bounds]] <= 2 && AllTrue[heldParts[HoldComplete[bounds]], Function[bound, integerPolynomialQ[bound, integers]]] && FreeQ[HoldComplete[bounds], HoldPattern[local] | HoldPattern[element]] :=
	Replace[stepValue[HoldComplete[update], HoldComplete[local]], HoldComplete[step_] :> scopesMade[HoldComplete[Fold[loopFunction[{local, element}, step], initial, Range[bounds]]]]]
loopValue[HoldComplete[local_Symbol], HoldComplete[initial_], HoldComplete[Do[update_, {count_}]], integers_List] /; integerPolynomialQ[HoldComplete[count], integers] && FreeQ[HoldComplete[count], HoldPattern[local]] :=
	Replace[stepValue[HoldComplete[update], HoldComplete[local]], HoldComplete[step_] :> scopesMade[HoldComplete[Nest[loopFunction[local, step], initial, count]]]]
loopValue[___] := $Failed

(* the local's value after an update, of its value before, or $Failed where the update assigns anything else *)
stepValue[HoldComplete[Set[local_, value_]], HoldComplete[local_Symbol]] /; FreeQ[HoldComplete[value], $assignment] := HoldComplete[value]
stepValue[HoldComplete[AddTo[local_, value_]], HoldComplete[local_Symbol]] /; FreeQ[HoldComplete[value], $assignment] := HoldComplete[local + value]
stepValue[HoldComplete[SubtractFrom[local_, value_]], HoldComplete[local_Symbol]] /; FreeQ[HoldComplete[value], $assignment] := HoldComplete[local - value]
stepValue[HoldComplete[TimesBy[local_, value_]], HoldComplete[local_Symbol]] /; FreeQ[HoldComplete[value], $assignment] := HoldComplete[local value]
stepValue[HoldComplete[(Increment | PreIncrement)[local_]], HoldComplete[local_Symbol]] := HoldComplete[local + 1]
stepValue[HoldComplete[(Decrement | PreDecrement)[local_]], HoldComplete[local_Symbol]] := HoldComplete[local - 1]
stepValue[HoldComplete[If[condition_, update_]], held : HoldComplete[local_Symbol]] /; FreeQ[HoldComplete[condition], $assignment] :=
	Replace[stepValue[HoldComplete[update], held], HoldComplete[step_] :> HoldComplete[If[condition, step, local]]]
stepValue[HoldComplete[If[condition_, update_, otherwise_]], held_HoldComplete] /; FreeQ[HoldComplete[condition], $assignment] :=
	Replace[{stepValue[HoldComplete[update], held], stepValue[HoldComplete[otherwise], held]}, {{HoldComplete[step_], HoldComplete[other_]} :> HoldComplete[If[condition, step, other]], _ -> $Failed}]
stepValue[_, _] := $Failed

$assignment = HoldPattern[(Set | SetDelayed | AddTo | SubtractFrom | TimesBy | DivideBy | Increment | Decrement | PreIncrement | PreDecrement | AppendTo | PrependTo | Unset)[___]]

(* the Function of a loop's step, built with an inert head: a rule whose right side has Function of the local's
   pattern name renames it there, s to s$, and not where the update brings it in *)
scopesMade[held_HoldComplete] := ReplaceAll[held, loopFunction -> Function]

(* the result of a loop over several locals of the tuple of their values after it, inactive, or $Failed where the
   Module is no such loop: its locals given initial values, by the Module or by the statements before the loop, free of
   the locals and of assignments, and neither the loop nor the result binds a local again *)
updatedLocalsLoop[HoldComplete[Module[{specifications__}, CompoundExpression[statements__]]], integers_List] := With[
	{parts = heldParts[HoldComplete[statements]]},
	Replace[
		If[Length[parts] >= 2, initializedLocals[Map[localSpecification, heldParts[HoldComplete[specifications]]], Drop[parts, -2]], $Failed],
		{
			initials : {{_HoldComplete, _HoldComplete} ..} /; With[{names = Map[localPattern, Map[First, initials]]},
				And[
					DuplicateFreeQ[names],
					FreeQ[Map[Last, initials], Alternatives @@ names | $assignment],
					FreeQ[Last[parts], $assignment],
					FreeQ[Take[parts, -2], construct_ /; IntersectingQ[boundNames[HoldComplete[construct]], names]]
				]
			] :> tupleLoop[Map[First, initials], Map[Last, initials], Last[Most[parts]], Last[parts], integers],
			_ -> $Failed
		}
	]
]

(* {HoldComplete[local], HoldComplete[initial]} of a local of a Module, the initial value None where it has none *)
localSpecification[HoldComplete[Set[local_Symbol, initial_]]] := {HoldComplete[local], HoldComplete[initial]}
localSpecification[HoldComplete[local_Symbol]] := {HoldComplete[local], None}
localSpecification[_] := $Failed

localPattern[HoldComplete[local_Symbol]] := HoldPattern[local]

(* the locals with their initial values, those the Module gives none from the statements before the loop, each
   local = value of a local still without one; $Failed where a statement is another or a local stays without one *)
initializedLocals[given_List, initializations_List] := Replace[
	Fold[
		Function[{locals, initialization}, Replace[{locals, initialization}, {
			{_List, HoldComplete[Set[local_Symbol, initial_]]} /; MemberQ[locals, {HoldComplete[local], None}] :>
				Replace[locals, {HoldComplete[local], None} :> {HoldComplete[local], HoldComplete[initial]}, {1}],
			_ -> $Failed
		}]],
		If[MemberQ[given, $Failed], $Failed, given],
		initializations
	],
	{locals_List /; FreeQ[locals, None] :> locals, _ -> $Failed}
]

(* The loop's result of the tuple after a Do over a count, a Do over {k, n} or {k, l, m} of integer bounds free of the
   locals and of k, or a While over a counter, as Nest or Fold of the tuple's step, or $Failed *)
tupleLoop[locals_List, initials_List, loop_HoldComplete, result_HoldComplete, integers_List] := With[
	{state = Unique[loopState], names = Map[localPattern, locals]},
	With[{before = AssociationThread[locals, Map[Function[index, tupleProjection[HoldComplete[state], Length[locals], index]], Range[Length[locals]]]]},
		Replace[
			{loop, loopCount[loop, locals, initials, integers]},
			{
				{HoldComplete[Do[body_, {element_Symbol, bounds__}]], _} /; And[
					Length[HoldComplete[bounds]] <= 2,
					AllTrue[heldParts[HoldComplete[bounds]], Function[bound, integerPolynomialQ[bound, integers]]],
					FreeQ[HoldComplete[bounds], Alternatives @@ names | HoldPattern[element]]
				] :> tupleIteration[HoldComplete[body], before, locals, initials, result, HoldComplete[state], HoldComplete[Fold, {element}, Range[bounds]]],
				{HoldComplete[Do[body_, _] | While[_, body_]], HoldComplete[count_]} :>
					tupleIteration[HoldComplete[body], before, locals, initials, result, HoldComplete[state], HoldComplete[Nest, {}, count]],
				_ -> $Failed
			}
		]
	]
]

(* the number of the steps of a Do over a count, an integer polynomial free of the locals, or of a While over a counter,
   a local k that one statement of the body steps by 1 and no other assigns, so that k is its initial value moved by the
   number of the steps before: k < m from 0 and k <= m from 1 take m steps, k <= m from 0 m + 1, up, and k > 0 or
   k >= 1 from a value e take e, down; m and e such polynomials. None for another loop *)
loopCount[HoldComplete[Do[_, {count_}]], locals_List, _, integers_List] /;
	integerPolynomialQ[HoldComplete[count], integers] && FreeQ[HoldComplete[count], Alternatives @@ Map[localPattern, locals]] := HoldComplete[count]
loopCount[HoldComplete[While[test_, body_]], locals_List, initials_List, integers_List] := Replace[
	counterCount[HoldComplete[test], AssociationThread[locals, initials]],
	{
		{counter_HoldComplete, step_Integer, count_HoldComplete} /; And[
			integerPolynomialQ[count, integers],
			FreeQ[count, Alternatives @@ Map[localPattern, locals]],
			counterStepQ[HoldComplete[body], counter, step]
		] :> count,
		_ -> None
	}
]
loopCount[___] := None

(* {HoldComplete[k], step, HoldComplete[count]} of a While's test over a local k of the initial value it has, or None *)
counterCount[HoldComplete[Less[counter_Symbol, bound_]], initials_Association] /; Lookup[initials, Key[HoldComplete[counter]]] === HoldComplete[0] :=
	{HoldComplete[counter], 1, HoldComplete[bound]}
counterCount[HoldComplete[LessEqual[counter_Symbol, bound_]], initials_Association] /; Lookup[initials, Key[HoldComplete[counter]]] === HoldComplete[1] :=
	{HoldComplete[counter], 1, HoldComplete[bound]}
counterCount[HoldComplete[LessEqual[counter_Symbol, bound_]], initials_Association] /; Lookup[initials, Key[HoldComplete[counter]]] === HoldComplete[0] :=
	{HoldComplete[counter], 1, HoldComplete[bound + 1]}
counterCount[HoldComplete[Greater[counter_Symbol, 0] | GreaterEqual[counter_Symbol, 1]], initials_Association] /; KeyExistsQ[initials, HoldComplete[counter]] :=
	{HoldComplete[counter], -1, Lookup[initials, Key[HoldComplete[counter]]]}
counterCount[_, _] := None

(* whether one statement of a loop's body steps the counter by step, k++ or k += 1 or k = k + 1 up and their
   counterparts down, and no other statement assigns it *)
counterStepQ[body_HoldComplete, counter_HoldComplete, step_Integer] := With[
	{statements = Replace[body, {HoldComplete[CompoundExpression[parts___]] :> heldParts[HoldComplete[parts]], held_ :> {held}}]},
	Count[statements, statement_ /; counterStepStatementQ[statement, counter, step]] === 1 &&
		Count[statements, statement_ /; MemberQ[assignedLocals[statement], counter]] === 1
]

counterStepStatementQ[HoldComplete[(Increment | PreIncrement)[counter_Symbol] | AddTo[counter_Symbol, 1]], HoldComplete[counter_Symbol], 1] := True
counterStepStatementQ[HoldComplete[Set[counter_Symbol, Plus[counter_Symbol, 1] | Plus[1, counter_Symbol]]], HoldComplete[counter_Symbol], 1] := True
counterStepStatementQ[HoldComplete[(Decrement | PreDecrement)[counter_Symbol] | SubtractFrom[counter_Symbol, 1] | AddTo[counter_Symbol, -1]], HoldComplete[counter_Symbol], -1] := True
counterStepStatementQ[HoldComplete[Set[counter_Symbol, Plus[counter_Symbol, -1] | Plus[-1, counter_Symbol]]], HoldComplete[counter_Symbol], -1] := True
counterStepStatementQ[_, _, _] := False

(* the names a statement assigns anywhere in it, each HoldComplete[name], both of {a, b} = {e, f} *)
assignedLocals[held_HoldComplete] := Catenate[Cases[
	held,
	(Set | AddTo | SubtractFrom | TimesBy | DivideBy | Increment | Decrement | PreIncrement | PreDecrement | AppendTo | PrependTo | Unset)[target_, ___] :>
		Replace[HoldComplete[target], {HoldComplete[List[targets___]] :> heldParts[HoldComplete[targets]], other_ :> {other}}],
	{0, Infinity}
]]

(* Nest[Function[state, step], initial, count], or Fold over a Range with the iterator's name, of the tuple's step,
   and the result as a function of the tuple after it *)
tupleIteration[body_HoldComplete, before_Association, locals_List, initials_List, result_HoldComplete, HoldComplete[state_], HoldComplete[operation_, {element___}, range_]] := Replace[
	updatedValues[body, before],
	after_Association :> Replace[
		{
			nestedPairs[Map[Function[local, Lookup[after, Key[local]]], locals], "pair"],
			Join @@ initials,
			substitutedBody[result, Normal[before]]
		},
		{HoldComplete[step_], HoldComplete[values___], HoldComplete[value_]} :> scopesMade[HoldComplete[
			Inactive[localsResult][loopFunction[state, value], operation[loopFunction[{state, element}, step], Inactive[localsTuple][values], range]]
		]]
	]
]

(* the part of index i, from 1, of count values as nested pairs, as previousValuePart takes it *)
tupleProjection[state_HoldComplete, count_Integer, index_Integer] := Fold[
	Function[{held, key}, Replace[held, HoldComplete[tuple_] :> HoldComplete[Part[tuple, key]]]],
	state,
	Join[ConstantArray["second", index - 1], If[index < count, {"first"}, {}]]
]

(* the locals' values after a statement, each HoldComplete[local] -> HoldComplete[value], of their values before, or
   $Failed where the statement assigns anything but a local or in another way *)
updatedValues[HoldComplete[CompoundExpression[statements___]], values_Association] := Fold[
	Function[{current, statement}, If[current === $Failed, $Failed, updatedValues[statement, current]]],
	values,
	heldParts[HoldComplete[statements]]
]
updatedValues[HoldComplete[Set[List[targets__Symbol], List[new__]]], values_Association] /; And[
	Length[HoldComplete[targets]] === Length[HoldComplete[new]],
	DuplicateFreeQ[heldParts[HoldComplete[targets]]],
	AllTrue[heldParts[HoldComplete[targets]], Function[target, KeyExistsQ[values, target]]],
	FreeQ[HoldComplete[new], $assignment]
] := Join[values, AssociationThread[heldParts[HoldComplete[targets]], Map[Function[value, substitutedBody[value, Normal[values]]], heldParts[HoldComplete[new]]]]]
updatedValues[update : HoldComplete[(Set | AddTo | SubtractFrom | TimesBy | Increment | PreIncrement | Decrement | PreDecrement)[local_Symbol, ___]], values_Association] /;
	KeyExistsQ[values, HoldComplete[local]] := Replace[
	stepValue[update, HoldComplete[local]],
	{value_HoldComplete :> Append[values, HoldComplete[local] -> substitutedBody[value, Normal[values]]], _ -> $Failed}
]
updatedValues[HoldComplete[If[condition_, update_]], values_Association] := updatedValues[HoldComplete[If[condition, update, Null]], values]
updatedValues[HoldComplete[If[condition_, update_, otherwise_]], values_Association] /; FreeQ[HoldComplete[condition], $assignment] := Replace[
	{updatedValues[HoldComplete[update], values], updatedValues[HoldComplete[otherwise], values], substitutedBody[HoldComplete[condition], Normal[values]]},
	{
		{taken_Association, other_Association, HoldComplete[test_]} :> Association[KeyValueMap[
			Function[{local, value}, local -> If[value === Lookup[other, Key[local]], value, Replace[{value, Lookup[other, Key[local]]}, {HoldComplete[then_], HoldComplete[else_]} :> HoldComplete[If[test, then, else]]]]],
			taken
		]],
		_ -> $Failed
	}
]
updatedValues[HoldComplete[Null], values_Association] := values
updatedValues[_, _] := $Failed

(* whether a held term is an integer where its names are: integer numbers, names among the integers', and sums,
   products, differences and powers to natural numbers of those *)
integerPolynomialQ[held_HoldComplete, integers_List] := And[
	FreeQ[held, _Real | _Rational | _Complex | _String],
	FreeQ[held, HoldPattern[Power[_, exponent_]] /; ! MatchQ[Unevaluated[exponent], _Integer?NonNegative]],
	SubsetQ[Join[integers, $integerPolynomialHeads], Cases[held, symbol_Symbol :> HoldComplete[symbol], {0, Infinity}, Heads -> True]]
]

$integerPolynomialHeads = HoldComplete /@ Unevaluated[{HoldComplete, Plus, Times, Subtract, Minus, Power}]

(* An exact quotient x/k by a positive number k, under conditions that say k divides x, written Quotient[x, k], which
   it equals there: the conditions are those of the branches of If and Which it is in, a pattern x_?EvenQ, the
   conditions of the left side and of its arguments and their tests EvenQ and OddQ (leftConditions), as
   n_Integer /; n >= 2 && OddQ[n] of Stern's sequence, and the test of a While in the statements of its body before one
   assigns x, and say that k divides x with EvenQ[x], OddQ[x] false, Divisible[x, k], Mod[x, k] == 0,
   or for x - 1 and x + 1 with OddQ[x] or EvenQ[x] false, x an integer where the condition alone does not say so; the
   halves of x - 1 and x + 1 are Quotient[x, 2] and Quotient[x, 2] + 1.
   collatzStep[n_Integer?Positive] := If[EvenQ[n], n/2, 3 n + 1] is If[EvenQ[n], Quotient[n, 2], 3 n + 1], an
   integer where n/2 would be a rational. A divisor of x is forgotten inside a construct that binds a name of x. A
   quotient of a polynomial of integers, and of powers of literals to natural exponents, by a literal that divides it at
   every integer, as n (n + 1)/2 or (2^n - (-1)^n)/3, is one under no condition (polynomialQuotient). A statement whose quotients change is built with an inert head and given SetDelayed
   after: a rule whose right side has SetDelayed of the left side's pattern names renames them there, n_ to n$_, and
   not in the body. *)
exactQuotientsRewritten[statement : HoldComplete[SetDelayed[lhs_, rhs_]], integers_List] := Replace[
	exactQuotientsIn[
		HoldComplete[rhs],
		DeleteDuplicates[Join[
			Cases[HoldComplete[lhs], Verbatim[PatternTest][Verbatim[Pattern][symbol_Symbol, _], EvenQ] :> {HoldComplete[symbol], 2}, {0, Infinity}],
			Catenate[Map[Function[condition, conditionDivisors[condition, True, integers]], leftConditions[HoldComplete[lhs]]]]
		]],
		integers
	],
	{
		Verbatim[HoldComplete[rhs]] :> statement,
		HoldComplete[new_] :> ReplaceAll[HoldComplete[rewrittenDefinition[lhs, new]], rewrittenDefinition -> SetDelayed]
	}
]
exactQuotientsRewritten[statement_, _] := statement

(* the held conditions a left side sets: the condition of the whole, f[n_] /; c, and of each argument, n_Integer /; c,
   and its test EvenQ or OddQ, n_?OddQ as OddQ[n], under the HoldPattern the left side of a definition has *)
leftConditions[HoldComplete[Verbatim[HoldPattern][lhs_]]] := leftConditions[HoldComplete[lhs]]
leftConditions[HoldComplete[Verbatim[Condition][lhs_, condition_]]] := Append[leftConditions[HoldComplete[lhs]], HoldComplete[condition]]
leftConditions[HoldComplete[_[arguments___]]] := Catenate[Map[argumentConditions, heldParts[HoldComplete[arguments]]]]
leftConditions[_HoldComplete] := {}

argumentConditions[HoldComplete[Verbatim[Condition][pattern_, condition_]]] := Append[argumentConditions[HoldComplete[pattern]], HoldComplete[condition]]
argumentConditions[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][symbol_Symbol, _], test : EvenQ | OddQ]]] := {HoldComplete[test[symbol]]}
argumentConditions[_HoldComplete] := {}

(* the pairs {HoldComplete[x], k} of the divisors k of x a held condition says, where it holds (True) or fails (False) *)
conditionDivisors[HoldComplete[EvenQ[x_]], True, _] := {{HoldComplete[x], 2}}
conditionDivisors[HoldComplete[OddQ[x_]], True, _] := neighborDivisors[HoldComplete[x]]
conditionDivisors[HoldComplete[Divisible[x_, k_Integer]], True, _] /; k > 0 := {{HoldComplete[x], k}}
conditionDivisors[HoldComplete[Equal[Mod[x_, k_Integer], 0]], True, integers_] /; k > 0 && integerPolynomialQ[HoldComplete[x], integers] := {{HoldComplete[x], k}}
conditionDivisors[HoldComplete[OddQ[x_]], False, integers_] /; integerPolynomialQ[HoldComplete[x], integers] := {{HoldComplete[x], 2}}
conditionDivisors[HoldComplete[EvenQ[x_]], False, integers_] /; integerPolynomialQ[HoldComplete[x], integers] := neighborDivisors[HoldComplete[x]]
conditionDivisors[HoldComplete[Unequal[Mod[x_, k_Integer], 0]], False, integers_] /; k > 0 && integerPolynomialQ[HoldComplete[x], integers] := {{HoldComplete[x], k}}
conditionDivisors[HoldComplete[Not[condition_]], holds_, integers_] := conditionDivisors[HoldComplete[condition], ! holds, integers]
conditionDivisors[HoldComplete[And[conditions___]], True, integers_] := Catenate[Map[Function[condition, conditionDivisors[condition, True, integers]], heldParts[HoldComplete[conditions]]]]
conditionDivisors[HoldComplete[Or[conditions___]], False, integers_] := Catenate[Map[Function[condition, conditionDivisors[condition, False, integers]], heldParts[HoldComplete[conditions]]]]
conditionDivisors[_HoldComplete, _, _] := {}

(* 2 divides x - 1 and x + 1 of an odd x *)
neighborDivisors[HoldComplete[x_]] := {{HoldComplete[x - 1], 2}, {HoldComplete[x + 1], 2}}

(* whether the range of the held bounds of a Range or an iterator is not empty where the statement's names are: {n}
   and {1, n} of a positive n, and {0, n} of a natural n *)
nonEmptyRangeQ[HoldComplete[upper_] | HoldComplete[1, upper_]] := positiveExpressionQ[HoldComplete[upper]]
nonEmptyRangeQ[HoldComplete[0, upper_]] := naturalExpressionQ[HoldComplete[upper], $naturalNames]
nonEmptyRangeQ[_HoldComplete] := False

(* Sum or Product over a range of the elements themselves, the iterator a symbol of its own *)
rangeOperation[operation_, HoldComplete[bounds__]] := With[{element = Unique[rangeElement]}, HoldComplete[operation[element, {element, bounds}]]]

(* whether a held Wolfram Language expression is a positive integer where the statement's names that take positive and
   natural numbers are: a positive literal, such a name, a sum of natural numbers one of which is positive, a product of
   positive ones, a power of one to a natural literal or to a natural exponent, the factorial of a natural number, at
   least 0! = 1, and the number of digits of one in a base of at least 2 *)
positiveExpressionQ[held_HoldComplete] := Replace[held, {
	HoldComplete[number_Integer] :> number > 0,
	HoldComplete[name_Symbol] :> MemberQ[$positiveNames, HoldComplete[name]],
	HoldComplete[If[Greater[name_Symbol, 0], name_Symbol, _Integer?Positive]] :> True,
	HoldComplete[Plus[name_Symbol, offset_Integer?Negative] | Plus[offset_Integer?Negative, name_Symbol]] :> With[
		{lower = Lookup[$lowerBounds, Key[HoldComplete[name]], None]},
		IntegerQ[lower] && lower + offset > 0
	],
	HoldComplete[Plus[name_Symbol, Times[-1, offset_Integer?Positive]] | Plus[Times[-1, offset_Integer?Positive], name_Symbol]] :> With[
		{lower = Lookup[$lowerBounds, Key[HoldComplete[name]], None]},
		IntegerQ[lower] && lower > offset
	],
	HoldComplete[Plus[arguments__]] :> With[{parts = heldParts[HoldComplete[arguments]]},
		AllTrue[parts, Function[argument, naturalExpressionQ[argument, $naturalNames]]] && AnyTrue[parts, positiveExpressionQ]
	],
	HoldComplete[Times[arguments__]] :> AllTrue[heldParts[HoldComplete[arguments]], positiveExpressionQ],
	HoldComplete[Power[base_, _Integer?NonNegative]] :> positiveExpressionQ[HoldComplete[base]],
	HoldComplete[Power[base_, exponent_]] :> positiveExpressionQ[HoldComplete[base]] && naturalExpressionQ[HoldComplete[exponent], $naturalNames],
	HoldComplete[Factorial[number_]] :> naturalExpressionQ[HoldComplete[number], $naturalNames],
	HoldComplete[IntegerLength[number_] | IntegerLength[number_, base_Integer /; base >= 2]] :> positiveExpressionQ[HoldComplete[number]],
	_ -> False
}]

(* the call of the environment's function that a product with the held factors equals, None where there is none: a b
   over GCD[a, b] of natural numbers, LCM[a, b], which it equals where a or b is positive, so that the divisor is,
   Quotient[a b, GCD[a, b]]; and n! over k! and (n - k)! of natural numbers, Binomial[n, k], which it is at every pair:
   where k > n, Wolfram's (n - k)! is ComplexInfinity and the quotient 0, as Binomial's, and no natural subtraction
   n - k, which stops at 0, is read; and Binomial[2 n, n] over n + 1 and (2 n)! over n! and (n + 1)! of a natural n,
   CatalanNumber[n], where the environment declares it ($countingConstants) *)
factorsRewritten[{OrderlessPatternSequence[HoldComplete[x_], HoldComplete[y_], HoldComplete[Power[GCD[x_, y_] | GCD[y_, x_], -1]]]}] /;
	naturalExpressionQ[HoldComplete[x], $naturalNames] && naturalExpressionQ[HoldComplete[y], $naturalNames] &&
		(positiveExpressionQ[HoldComplete[x]] || positiveExpressionQ[HoldComplete[y]]) := HoldComplete[LCM[x, y]]
factorsRewritten[{OrderlessPatternSequence[
	HoldComplete[Factorial[n_]], HoldComplete[Power[Factorial[k_], -1]], HoldComplete[Power[Factorial[Plus[n_, Times[-1, k_]]], -1]]
]}] /; naturalExpressionQ[HoldComplete[n], $naturalNames] && naturalExpressionQ[HoldComplete[k], $naturalNames] := HoldComplete[Binomial[n, k]]
factorsRewritten[{OrderlessPatternSequence[HoldComplete[Binomial[Times[2, n_], n_]], HoldComplete[Power[Plus[n_, 1] | Plus[1, n_], -1]]]}] /;
	MemberQ[$countingConstants, HoldComplete[CatalanNumber]] && naturalExpressionQ[HoldComplete[n], $naturalNames] := HoldComplete[CatalanNumber[n]]
factorsRewritten[{OrderlessPatternSequence[
	HoldComplete[Factorial[Times[2, n_]]], HoldComplete[Power[Factorial[n_], -1]], HoldComplete[Power[Factorial[Plus[n_, 1] | Plus[1, n_]], -1]]
]}] /; MemberQ[$countingConstants, HoldComplete[CatalanNumber]] && naturalExpressionQ[HoldComplete[n], $naturalNames] := HoldComplete[CatalanNumber[n]]
(* n!/k! of a natural n and a natural k whose upper bound is n, as an iterator or by the conditions it is under
   ($upperBounds), times factors that divide nothing, as Quotient[n!, k!], exact since k! divides n! where k <= n *)
factorsRewritten[{OrderlessPatternSequence[HoldComplete[Factorial[n_]], HoldComplete[Power[Factorial[k_Symbol], -1]], rest___]}] /;
	NoneTrue[{rest}, MatchQ[HoldComplete[Power[_, -1] | _Rational]]] && naturalExpressionQ[HoldComplete[n], $naturalNames] &&
		MemberQ[$naturalNames, HoldComplete[k]] && MemberQ[Lookup[$upperBounds, HoldComplete[k], {}], HoldComplete[n]] :=
	heldProduct[{rest, HoldComplete[Quotient[Factorial[n], Factorial[k]]]}]
(* n!/(k! (n - 2 k)! 2^k) of natural numbers n and k, the number of the involutions of n things with k pairs, as
   Binomial[n, 2 k] Quotient[(2 k)!, k! 2^k]: the ways to choose the 2 k things paired, times the pairings of them, whose
   quotient is exact; where 2 k > n both are 0, Wolfram's since the factorial of a negative integer is ComplexInfinity *)
factorsRewritten[{OrderlessPatternSequence[
	HoldComplete[Factorial[n_]], HoldComplete[Power[Factorial[k_], -1]],
	HoldComplete[Power[Factorial[Plus[n_, Times[-2, k_] | Times[-1, 2, k_] | Times[-1, Times[2, k_]]]], -1]],
	HoldComplete[Power[Power[2, k_], -1]]
]}] /; naturalExpressionQ[HoldComplete[n], $naturalNames] && naturalExpressionQ[HoldComplete[k], $naturalNames] :=
	HoldComplete[Binomial[n, 2 k] Quotient[Factorial[2 k], Factorial[k] 2^k]]
(* Burnside's average for rotations of a word of length n: for each d dividing n there are EulerPhi[d]
   rotations of order d, and each fixes alphabet^(n/d) words. Its whole numerator is divisible by n. *)
factorsRewritten[{OrderlessPatternSequence[
	HoldComplete[Sum[
		Times[EulerPhi[divisor_Symbol], Power[alphabet_, Times[number_, Power[divisor_Symbol, -1]]]] |
		Times[Power[alphabet_, Times[number_, Power[divisor_Symbol, -1]]], EulerPhi[divisor_Symbol]],
		{divisor_Symbol, Divisors[number_]}
	]],
	HoldComplete[Power[number_, -1]]
]}] /; MemberQ[$countingConstants, HoldComplete[EulerPhi]] && positiveExpressionQ[HoldComplete[number]] &&
	positiveExpressionQ[HoldComplete[alphabet]] && FreeQ[HoldComplete[alphabet, number], HoldPattern[divisor]] :=
	HoldComplete[Quotient[Sum[EulerPhi[divisor] alphabet^Quotient[number, divisor], {divisor, Divisors[number]}], number]]
factorsRewritten[_List] := None

(* the call of the environment's constant that a count of the k in a range with a property equals, None where there is
   none: of the primes up to a natural number n, from 0, 1 or 2, as 0 and 1 are not prime, PrimePi[n]; and of the k
   coprime to n, GCD[k, n] == 1 or CoprimeQ[k, n], from 1, EulerPhi[n], where a count from 0 would take 0 at n = 1, as
   GCD[0, 1] is 1; and of the divisors of a positive n, from 1, DivisorSigma[0, n], since the next round gives
   DivisorSigma of an n not known positive the compiler inactive, and a count of a natural n stays the sum it is; and of
   the prime divisors of a positive n, from 1 or 2, PrimeNu[n], for the same reason; each where the environment declares
   the constant ($countingConstants) *)
countedConstant[HoldComplete[PrimeQ[element_]], HoldComplete[element_], HoldComplete[upper_] | HoldComplete[0 | 1 | 2, upper_]] /;
	MemberQ[$countingConstants, HoldComplete[PrimePi]] && naturalExpressionQ[HoldComplete[upper], $naturalNames] := HoldComplete[PrimePi[upper]]
countedConstant[
	HoldComplete[(CoprimeQ[element_, upper_] | CoprimeQ[upper_, element_]) | (Equal[GCD[element_, upper_] | GCD[upper_, element_], 1] | Equal[1, GCD[element_, upper_] | GCD[upper_, element_]])],
	HoldComplete[element_],
	HoldComplete[upper_] | HoldComplete[1, upper_]
] /; MemberQ[$countingConstants, HoldComplete[EulerPhi]] && naturalExpressionQ[HoldComplete[upper], $naturalNames] := HoldComplete[EulerPhi[upper]]
countedConstant[HoldComplete[Divisible[upper_, element_]], HoldComplete[element_], HoldComplete[upper_] | HoldComplete[1, upper_]] /;
	MemberQ[$countingConstants, HoldComplete[DivisorSigma]] && positiveExpressionQ[HoldComplete[upper]] := HoldComplete[DivisorSigma[0, upper]]
countedConstant[
	HoldComplete[And[Divisible[upper_, element_] | Equal[Mod[upper_, element_], 0], PrimeQ[element_]] | And[PrimeQ[element_], Divisible[upper_, element_] | Equal[Mod[upper_, element_], 0]]],
	HoldComplete[element_],
	HoldComplete[upper_] | HoldComplete[1 | 2, upper_]
] /; MemberQ[$countingConstants, HoldComplete[PrimeNu]] && positiveExpressionQ[HoldComplete[upper]] := HoldComplete[PrimeNu[upper]]
countedConstant[_HoldComplete, _HoldComplete, _HoldComplete] := None

(* the sum over 1 <= d <= n of a positive n of f[d] where d divides n and condition[d] holds, of a function f and a
   condition of one variable, condition None for none, d a name of its own; None where either is no such function *)
divisorSummed[HoldComplete[number_], function_HoldComplete, condition_] := With[
	{divisor = Unique[divisorElement]},
	Replace[
		{
			divisorBody[heldApplication[function, divisor], HoldComplete[number], HoldComplete[divisor]],
			If[condition === None, HoldComplete[True], divisorBody[heldApplication[condition, divisor], HoldComplete[number], HoldComplete[divisor]]]
		},
		{
			{HoldComplete[body_], HoldComplete[True]} :> HoldComplete[Sum[If[Divisible[number, divisor], body, 0], {divisor, 1, number}]],
			{HoldComplete[body_], HoldComplete[holds_]} :> HoldComplete[Sum[If[Divisible[number, divisor] && holds, body, 0], {divisor, 1, number}]],
			_ -> None
		}
	]
]

(* While the body visits a divisor d of n, n/d is exact and d is positive. Carry that fact into nested arithmetic. *)
divisorBody::usage = "divisorBody[body, number, divisor] rewrites exact quotients in a held body that visits a positive divisor of number."

divisorBody[body_HoldComplete, number_HoldComplete, divisor_HoldComplete] /; ! FreeQ[body, HoldPattern[Power[_, -1]]] :=
	exactQuotientsIn[body, unassignedDivisors[{{number, divisor}}, body], {}]
divisorBody[body_HoldComplete, _, _] := body
divisorBody[None, _, _] := None

(* the counting constants the environment being read declares, of PrimePi, EulerPhi, DivisorSigma, CatalanNumber,
   PrimeNu, IntegerExponent and the Fibonacci and Lucas polynomials, each HoldComplete[name]: set by formalize, none
   elsewhere *)
$countingConstants = {}

(* Reserve quotients with a known library interpretation for factorsRewritten, including the rotation average. *)
namedQuotientQ[held_HoldComplete] := With[{factors = productFactors[held]},
	MemberQ[factors, HoldComplete[Power[GCD[_, _] | Factorial[_], -1]]] ||
		(MemberQ[factors, HoldComplete[_Binomial]] && MemberQ[factors, HoldComplete[Power[_Plus, -1]]]) ||
		MemberQ[factors, HoldComplete[Sum[_, {_Symbol, Divisors[_]}]]]
]

(* the factors of a held product, each in HoldComplete: those of a product in it too, as the parser holds a b / c as
   a (b / c) and n!/k!/(n - k)! as (n!/k!)/(n - k)!, and a quotient by a product as the quotients by its factors,
   1/(a b) as 1/a and 1/b *)
productFactors[HoldComplete[Times[parts__]]] := Apply[Join, Map[productFactors, heldParts[HoldComplete[parts]]]]
productFactors[HoldComplete[Power[Times[parts__], -1]]] :=
	Map[Function[factor, Replace[factor, HoldComplete[part_] :> HoldComplete[Power[part, -1]]]], productFactors[HoldComplete[Times[parts]]]]
productFactors[held_HoldComplete] := {held}

(* {HoldComplete[x], HoldComplete[y]} of held factors whose product is x/y: x the product of those that are no
   quotients, 1 where there are none, y that of the divisors, None where there are no divisors *)
quotientParts[factors_List] := With[
	{divisors = Cases[factors, HoldComplete[Power[divisor_, -1]] :> HoldComplete[divisor]]},
	If[divisors === {}, None, {heldProduct[DeleteCases[factors, HoldComplete[Power[_, -1]]]], heldProduct[divisors]}]
]

(* the held product of held factors: the number of integer literals, 1 of none, the factor of one, and Times of more *)
heldProduct[factors : {HoldComplete[_Integer] ...}] := With[{product = Times @@ Map[First, factors]}, HoldComplete[product]]
heldProduct[{factor_HoldComplete}] := factor
heldProduct[factors_List] := Replace[Join @@ factors, HoldComplete[parts___] :> HoldComplete[Times[parts]]]

(* the held parts of a held sequence, each in HoldComplete *)
heldParts[held_HoldComplete] := Apply[List, Map[HoldComplete, held]]

(* the held term with its exact quotients written as quotients, given the divisors its context says; an atom such as
   the Rational 1/2 a With puts in a definition matches head_[arguments___] and stays itself *)
(* Every earlier conjunct holds where the next is needed, and every
   earlier disjunct fails. Keep these divisibility facts inside that branch. *)
exactQuotientsIn[HoldComplete[(junction : And | Or)[parts__]], divisors_List, integers_List] := Replace[
	Join @@ First[Fold[
		Function[{state, part}, With[{facts = Last[state]},
			{Append[First[state], exactQuotientsIn[part, facts, integers]],
				Join[facts, conditionDivisors[part, junction === And, integers]]}
		]],
		{{}, divisors},
		heldParts[HoldComplete[parts]]
	]],
	HoldComplete[rewritten___] :> HoldComplete[junction[rewritten]]
]

exactQuotientsIn[HoldComplete[If[condition_, then_, else_]], divisors_List, integers_List] := Replace[
	{
		exactQuotientsIn[HoldComplete[condition], divisors, integers],
		exactQuotientsIn[HoldComplete[then], Join[divisors, conditionDivisors[HoldComplete[condition], True, integers]], integers],
		exactQuotientsIn[HoldComplete[else], Join[divisors, conditionDivisors[HoldComplete[condition], False, integers]], integers]
	},
	{HoldComplete[newCondition_], HoldComplete[newThen_], HoldComplete[newElse_]} :> HoldComplete[If[newCondition, newThen, newElse]]
]
exactQuotientsIn[HoldComplete[Which[condition_, value_, rest___]], divisors_List, integers_List] := Replace[
	{
		exactQuotientsIn[HoldComplete[condition], divisors, integers],
		exactQuotientsIn[HoldComplete[value], Join[divisors, conditionDivisors[HoldComplete[condition], True, integers]], integers],
		exactQuotientsIn[HoldComplete[Which[rest]], Join[divisors, conditionDivisors[HoldComplete[condition], False, integers]], integers]
	},
	{HoldComplete[newCondition_], HoldComplete[newValue_], HoldComplete[Which[newRest___]]} :> HoldComplete[Which[newCondition, newValue, newRest]]
]
exactQuotientsIn[HoldComplete[Verbatim[Condition][body_, condition_]], divisors_List, integers_List] := Replace[
	{exactQuotientsIn[HoldComplete[body], Join[divisors, conditionDivisors[HoldComplete[condition], True, integers]], integers], exactQuotientsIn[HoldComplete[condition], divisors, integers]},
	{HoldComplete[newBody_], HoldComplete[newCondition_]} :> HoldComplete[Condition[newBody, newCondition]]
]
(* the body of a While runs where its test holds: the test's divisors hold in its statements until one assigns a name
   of theirs (stepQuotientsIn), as m = m/2 under While[EvenQ[m], ...] is m = Quotient[m, 2]; a divisor from outside the
   loop is forgotten where the loop assigns a name of it, as it holds before the first step alone *)
exactQuotientsIn[HoldComplete[While[test_, body_]], divisors_List, integers_List] := With[
	{kept = unassignedDivisors[divisors, HoldComplete[body]]},
	Replace[
		{exactQuotientsIn[HoldComplete[test], kept, integers], stepQuotientsIn[HoldComplete[body], Join[kept, conditionDivisors[HoldComplete[test], True, integers]], integers]},
		{HoldComplete[newTest_], HoldComplete[newBody_]} :> HoldComplete[While[newTest, newBody]]
	]
]
(* x /= k where k divides x, x = Quotient[x, k] *)
exactQuotientsIn[HoldComplete[DivideBy[x_Symbol, k_Integer]], divisors_List, _List] /; MemberQ[divisors, {HoldComplete[x], k}] := HoldComplete[Set[x, Quotient[x, k]]]
(* the half of y - 1 and of y + 1 where 2 divides it, y odd: Quotient[y, 2] and Quotient[y, 2] + 1, which equal it
   there, so that no subtraction is read, as y - 1 of a natural number y is an integer *)
exactQuotientsIn[HoldComplete[(Times[Plus[y_, -1], Power[2, -1]] | Times[Power[2, -1], Plus[y_, -1]] | Times[Rational[1, 2], Plus[y_, -1]])], divisors_List, integers_List] /;
	MemberQ[divisors, {HoldComplete[y - 1], 2}] := Replace[exactQuotientsIn[HoldComplete[y], divisors, integers], HoldComplete[odd_] :> HoldComplete[Quotient[odd, 2]]]
exactQuotientsIn[HoldComplete[(Times[Plus[y_, 1], Power[2, -1]] | Times[Power[2, -1], Plus[y_, 1]] | Times[Rational[1, 2], Plus[y_, 1]])], divisors_List, integers_List] /;
	MemberQ[divisors, {HoldComplete[y + 1], 2}] := Replace[exactQuotientsIn[HoldComplete[y], divisors, integers], HoldComplete[odd_] :> HoldComplete[Quotient[odd, 2] + 1]]
exactQuotientsIn[HoldComplete[(Times[x_, Power[k_Integer, -1]] | Times[Power[k_Integer, -1], x_] | Times[Rational[1, k_Integer], x_])], divisors_List, integers_List] /;
	MemberQ[divisors, {HoldComplete[x], k}] := Replace[exactQuotientsIn[HoldComplete[x], divisors, integers], HoldComplete[dividend_] :> HoldComplete[Quotient[dividend, k]]]
exactQuotientsIn[held : HoldComplete[_Times], divisors_List, _List] /; AnyTrue[divisors, Function[fact, MatchQ[Last[fact], _HoldComplete]]] :=
	With[{quotient = firstExactFactorQuotient[productFactors[held], divisors]}, quotient /; quotient =!= None]
exactQuotientsIn[held : HoldComplete[_Times], _List, integers_List] := With[{quotient = polynomialQuotient[productFactors[held], integers]}, quotient /; quotient =!= None]
exactQuotientsIn[held : HoldComplete[_Times], _List, integers_List] := With[{quotient = factorialQuotient[productFactors[held], integers]}, quotient /; quotient =!= None]
exactQuotientsIn[held : HoldComplete[head_[arguments___]], divisors_List, integers_List] /; Replace[held, HoldComplete[expression_] :> ! AtomQ[Unevaluated[expression]]] := With[
	{kept = Select[divisors, Function[divisor, FreeQ[divisor, Alternatives @@ boundNames[held]]]], scoped = scopedIntegers[held, integers]},
	Replace[
		{exactQuotientsIn[HoldComplete[head], kept, scoped], Map[Function[argument, exactQuotientsIn[argument, kept, scoped]], heldParts[HoldComplete[arguments]]]},
		{HoldComplete[newHead_], newArguments_List} :> Replace[Join @@ Prepend[newArguments, HoldComplete[]], HoldComplete[parts___] :> HoldComplete[newHead[parts]]]
	]
]
exactQuotientsIn[held_HoldComplete, _List, _List] := held

(* Among the factors of a product, turn the factors of an exact dividend times its inverse divisor into Quotient.
   Remove each factor once so a repeated factor outside the quotient is preserved. *)
firstExactFactorQuotient::usage = "firstExactFactorQuotient[factors, divisors] replaces the first exact quotient it finds in a held product, or gives None."

firstExactFactorQuotient[factors_List, divisors_List] := SelectFirst[
	Map[Function[fact, Replace[fact, {
		{dividend : HoldComplete[x_], HoldComplete[d_]} :> With[
			{taken = Append[productFactors[dividend], HoldComplete[Power[d, -1]]]},
			With[{rest = Fold[Function[{remaining, factor}, DeleteCases[remaining, Verbatim[factor], {1}, 1]], factors, taken]},
				If[Length[rest] + Length[taken] === Length[factors], heldProduct[Prepend[rest, HoldComplete[Quotient[x, d]]]], None]
			]
		],
		_ -> None
	}]], divisors],
	MatchQ[_HoldComplete],
	None
]

(* Quotient[P, k] of the held factors of a product, P an exponential polynomial (exponentialPolynomialQ), times 1/k for
   literals whose product k is at least 2, where k divides P at every integer, None where it does not or the factors
   are not such. P(n + k e) and P(n) are congruent mod k for every unit vector e of a name n of P's polynomial, and
   P(n + L e) and P(n) for n >= s of a name of an exponent, where L is the least common multiple of k and Carmichael's
   lambda(k) and s the greatest exponent of a prime in k, as c^(m + lambda(k)) and c^m are congruent mod k for every
   m >= s; so k divides P everywhere where it divides P at each tuple of residues, 1 to k of a name of the polynomial
   and 0 to s + L - 1 of a name of an exponent, a finite check, made where there are at most $residueTuples tuples.
   n (n + 1)/2 is Quotient[n (n + 1), 2], n (n + 1) (2 n + 1)/6 the sum of the squares up to n, and (2^n - (-1)^n)/3
   of a natural n Jacobsthal's numbers; n/2 is no quotient of integers *)
polynomialQuotient[factors_List, integers_List] := With[
	{divisor = Times @@ Cases[factors, HoldComplete[Power[k_Integer, -1] | Rational[1, k_Integer]] /; k > 1 :> k]},
	Replace[
		heldProduct[DeleteCases[factors, HoldComplete[Power[k_Integer, -1] | Rational[1, k_Integer]] /; k > 1]],
		{
			held : HoldComplete[polynomial_] /; divisor > 1 && exponentialPolynomialQ[held, integers] && residuesDivisibleQ[held, divisor, integers] :>
				HoldComplete[Quotient[polynomial, divisor]],
			_ -> None
		}
	]
]

(* whether a held expression is a polynomial with integer coefficients of names that take integers and of natural
   powers (naturalPowerQ), as 2^n - (-1)^n of a natural n: every power with an exponent that is no natural literal is a
   natural power as a whole, so that 2^(2^n), whose exponent is none, is not one for the natural power 2^n inside it *)
exponentialPolynomialQ[held_HoldComplete, integers_List] := And[
	FreeQ[held, power : HoldPattern[Power[_, exponent_]] /; ! MatchQ[Unevaluated[exponent], _Integer?NonNegative] && ! naturalPowerQ[HoldComplete[power], integers]],
	integerPolynomialQ[ReplaceAll[held, power : HoldPattern[Power[_Integer, _]] /; naturalPowerQ[HoldComplete[power], integers] :> 1], integers]
]

(* whether a held power is c^e of a nonzero literal c and an exponent e that is a polynomial with natural coefficients
   of names that take natural numbers: its value is a natural number, and at least the value of each name it is not
   constant in, as polynomialQuotient needs *)
naturalPowerQ[HoldComplete[Power[base_Integer, exponent_]], integers_List] := And[
	base != 0,
	integerPolynomialQ[HoldComplete[exponent], Intersection[integers, $naturalNames]],
	FreeQ[HoldComplete[exponent], Subtract | Minus],
	FreeQ[HoldComplete[exponent], number_Integer /; number < 0]
]
naturalPowerQ[_HoldComplete, _List] := False

(* whether a literal k divides a held exponential polynomial at each tuple of residues of its names, 1 to k of a name of
   the polynomial and 0 to s + L - 1 of a name of an exponent (polynomialQuotient), False where there are more than
   $residueTuples tuples *)
residuesDivisibleQ[held_HoldComplete, divisor_Integer, integers_List] := With[
	{
		names = Select[integers, Function[name, ! FreeQ[held, Replace[name, HoldComplete[symbol_] :> HoldPattern[symbol]]]]],
		exponents = Cases[held, power : HoldPattern[Power[_Integer, exponent_]] /; naturalPowerQ[HoldComplete[power], integers] :> HoldComplete[exponent], {0, Infinity}],
		period = LCM[divisor, CarmichaelLambda[divisor]],
		start = Max[Map[Last, FactorInteger[divisor]]]
	},
	With[
		{
			ranges = Map[
				Function[name, If[FreeQ[exponents, Replace[name, HoldComplete[symbol_] :> HoldPattern[symbol]]], Range[divisor], Range[0, start + period - 1]]],
				names
			]
		},
		Times @@ Map[Length, ranges] <= $residueTuples && AllTrue[
			Tuples[ranges],
			Function[residues,
				Divisible[
					ReleaseHold[ReplaceAll[held, MapThread[Function[{name, residue}, Replace[name, HoldComplete[symbol_] :> (HoldPattern[symbol] -> residue)]], {names, residues}]]],
					divisor
				]
			]
		]
	]
]

(* the most tuples of residues residuesDivisibleQ checks *)
$residueTuples = 4096

(* Quotient[P, c] of the held factors of a product, P the product of a factorial (n + j)! of an integer name n with a
   known lower bound b ($lowerBounds), b + j >= 0, and of factors of n alone that are integers wherever n >= b
   (integerFactorQ), times 1/k for literals whose product c is at least 2, where c divides P at every n >= b; None
   where it is not such or c does not divide it. c divides m! for every m from Kempner's number of c, s, the least such
   m, so c divides P where n + j >= s, and P is evaluated at each n from b below s - j. (n - 1) n!/2 of a positive n,
   the Lah numbers L(n, 2), is Quotient[(n - 1) n!, 2], as is (n - 1)!/2 of an n >= 3 *)
factorialQuotient[factors_List, integers_List] := With[
	{
		divisor = Times @@ Cases[factors, HoldComplete[Power[k_Integer, -1] | Rational[1, k_Integer]] /; k > 1 :> k],
		numerator = DeleteCases[factors, HoldComplete[Power[k_Integer, -1] | Rational[1, k_Integer]] /; k > 1]
	},
	Replace[
		Map[factorialArgument, numerator],
		{
			{___, {name_HoldComplete, shift_Integer}, ___} /; divisor > 1 && factorialDividedQ[numerator, divisor, name, shift, integers] :>
				Replace[heldProduct[numerator], HoldComplete[product_] :> HoldComplete[Quotient[product, divisor]]],
			_ -> None
		}
	]
]

(* {HoldComplete[n], j} of a held factor (n + j)! of a name n and a literal j, n! being (n + 0)!; None of another *)
factorialArgument[HoldComplete[Factorial[name_Symbol]]] := {HoldComplete[name], 0}
factorialArgument[HoldComplete[Factorial[Plus[name_Symbol, shift_Integer] | Plus[shift_Integer, name_Symbol]]]] := {HoldComplete[name], shift}
factorialArgument[_HoldComplete] := None

(* whether a literal c divides the product of the held factors at every value of the name n from its lower bound b,
   their factorial (n + j)! (factorialQuotient): every factor an integer where n >= b, and the product divisible by c at
   each n from b below s - j, s Kempner's number of c, where (n + j)! is not *)
factorialDividedQ[numerator_List, divisor_Integer, name_HoldComplete, shift_Integer, integers_List] := With[
	{lower = Lookup[$lowerBounds, Key[name], None]},
	IntegerQ[lower] && lower + shift >= 0 && MemberQ[integers, name] && AllTrue[numerator, Function[factor, integerFactorQ[factor, name, lower]]] && With[
		{values = Range[lower, kempnerNumber[divisor] - shift - 1]},
		Length[values] <= $residueTuples && AllTrue[values, Function[value, With[
			{product = ReleaseHold[ReplaceAll[heldProduct[numerator], Replace[name, HoldComplete[symbol_] :> (HoldPattern[symbol] -> value)]]]},
			IntegerQ[product] && Divisible[product, divisor]
		]]]
	]
]

(* the least m whose factorial a positive literal c divides, Kempner's number of c, as 4 of 8 *)
kempnerNumber[divisor_Integer] := NestWhile[Function[m, m + 1], 0, Function[m, ! Divisible[m!, divisor]]]

(* whether a held factor is an integer at every value at least b of the name n: made of integer literals, n, sums,
   products, binomial coefficients, powers to natural literals or to n where b >= 0, and factorials of natural literals
   and of n + j where b + j >= 0 *)
integerFactorQ[held_HoldComplete, name_HoldComplete, lower_Integer] := And[
	SubsetQ[
		Join[{HoldComplete[HoldComplete], HoldComplete[Plus], HoldComplete[Times], HoldComplete[Power], HoldComplete[Binomial], HoldComplete[Factorial]}, {name}],
		Cases[held, symbol_Symbol :> HoldComplete[symbol], {0, Infinity}, Heads -> True]
	],
	FreeQ[held, _Rational | _Real | _Complex | _String],
	FreeQ[held, HoldPattern[Power[_, exponent_]] /; ! (MatchQ[HoldComplete[exponent], HoldComplete[_Integer?NonNegative]] || HoldComplete[exponent] === name && lower >= 0)],
	FreeQ[held, HoldPattern[Factorial[argument_]] /; ! factorialNaturalQ[HoldComplete[argument], name, lower]]
]

(* whether the held argument of a factorial is a natural number at every value at least b of the name n: a natural
   literal, n where b >= 0, or n + j where b + j >= 0 *)
factorialNaturalQ[HoldComplete[number_Integer], _HoldComplete, _Integer] := number >= 0
factorialNaturalQ[HoldComplete[symbol_Symbol], name_HoldComplete, lower_Integer] := HoldComplete[symbol] === name && lower >= 0
factorialNaturalQ[HoldComplete[Plus[symbol_Symbol, shift_Integer] | Plus[shift_Integer, symbol_Symbol]], name_HoldComplete, lower_Integer] :=
	HoldComplete[symbol] === name && lower + shift >= 0
factorialNaturalQ[_HoldComplete, _HoldComplete, _Integer] := False

(* the names that take integers in the parts of a held construct: those outside it but the names it binds, and the
   iterators of a Sum, Product, Table or Do that step by 1 from an integer, {k, m} for a polynomial m of integers, from
   1, and {k, l, m} or {k, l, m, s} for polynomials l and s, each counting the iterators before it as integers *)
scopedIntegers[held_HoldComplete, integers_List] := Union[
	Complement[integers, Replace[boundNames[held], Verbatim[HoldPattern][symbol_] :> HoldComplete[symbol], {1}]],
	integerIterators[held, integers]
]

integerIterators[HoldComplete[(Table | Sum | Product | Do)[_, iterators___]], integers_List] := Fold[
	Function[{names, iterator},
		Replace[iterator, {
			HoldComplete[{symbol_Symbol, upper_}] /; integerPolynomialQ[HoldComplete[upper], Join[integers, names]] :> Append[names, HoldComplete[symbol]],
			HoldComplete[{symbol_Symbol, lower_, _}] /; integerPolynomialQ[HoldComplete[lower], Join[integers, names]] :> Append[names, HoldComplete[symbol]],
			HoldComplete[{symbol_Symbol, lower_, _, step_}] /; integerPolynomialQ[HoldComplete[lower, step], Join[integers, names]] :> Append[names, HoldComplete[symbol]],
			_ :> names
		}]
	],
	{},
	heldParts[HoldComplete[iterators]]
]
integerIterators[_HoldComplete, _List] := {}

(* the statements of a loop's body with their exact quotients written as quotients, each with the divisors that no
   statement before it forgot by assigning a name of theirs *)
stepQuotientsIn[HoldComplete[CompoundExpression[first_, rest__]], divisors_List, integers_List] := Replace[
	{
		exactQuotientsIn[HoldComplete[first], divisors, integers],
		stepQuotientsIn[HoldComplete[CompoundExpression[rest]], unassignedDivisors[divisors, HoldComplete[first]], integers]
	},
	{HoldComplete[new_], HoldComplete[CompoundExpression[newRest__]]} :> HoldComplete[CompoundExpression[new, newRest]]
]
stepQuotientsIn[HoldComplete[CompoundExpression[single_]], divisors_List, integers_List] :=
	Replace[exactQuotientsIn[HoldComplete[single], divisors, integers], HoldComplete[new_] :> HoldComplete[CompoundExpression[new]]]
stepQuotientsIn[held_HoldComplete, divisors_List, integers_List] := exactQuotientsIn[held, divisors, integers]

(* the divisibility facts whose dividend and divisor have no name that the held code assigns *)
unassignedDivisors[divisors_List, held_HoldComplete] := With[
	{assigned = Alternatives @@ Replace[assignedLocals[held], HoldComplete[name_] :> HoldPattern[name], {1}]},
	Select[divisors, Function[divisor, FreeQ[divisor, assigned]]]
]

(* The names a construct binds. Function[body] uses slots and leaves free names in the body in their enclosing scope. *)
boundNames[HoldComplete[Function[names_, _, ___]]] /; HoldComplete[names] =!= HoldComplete[Null] :=
	Cases[HoldComplete[names], symbol_Symbol :> HoldPattern[symbol], {0, Infinity}]
(* An argument in an initializer keeps the bounds on the left side.
   Only the assigned names are local. Keep the broader exclusion for
   declarations with other forms of binding. *)
boundNames[HoldComplete[(Module | With | Block)[{specifications___}, _]]] /;
	MatchQ[HoldComplete[specifications], HoldComplete[(_Symbol | Verbatim[Set][_Symbol, _] | Verbatim[SetDelayed][_Symbol, _]) ...]] :=
	Replace[heldParts[HoldComplete[specifications]], {
		HoldComplete[symbol_Symbol] :> HoldPattern[symbol],
		HoldComplete[(Set | SetDelayed)[symbol_Symbol, _]] :> HoldPattern[symbol]
	}, {1}]
boundNames[HoldComplete[(Module | With | Block)[names_, ___]]] := Cases[HoldComplete[names], symbol_Symbol :> HoldPattern[symbol], {0, Infinity}]
boundNames[HoldComplete[(Table | Sum | Product | Do)[_, iterators___]]] := Cases[HoldComplete[iterators], {symbol_Symbol, ___} :> HoldPattern[symbol]]
boundNames[_HoldComplete] := {}

(* the Core and Match forms by their names, coreForm["Call"], coreForm["Bind"], ..., whichever context they are in *)
coreNormal[program_] := ReplaceAll[program, form_Symbol /; coreContextQ[form] :> coreForm[SymbolName[Unevaluated[form]]]]

SetAttributes[coreContextQ, HoldAllComplete]
coreContextQ[form_Symbol] := MemberQ[
	{"Wolfram`Kernel`Core`", "Wolfram`Kernel`Match`", "Wolfram`KernelCompiler`Core`", "Wolfram`KernelCompiler`Match`", "Core`", "Match`"},
	Context[Unevaluated[form]]
]


(* ::Subsection:: *)
(*Formalizing a symbol*)


SetAttributes[TypeTheoryFormalize, HoldAll]

(* a function with its type, as FunctionCompile takes one: the type is the option "Type", for any meaning *)
TypeTheoryFormalize[Typed[symbol_Symbol, type_], rest___] := TypeTheoryFormalize[symbol, rest, "Type" -> type]

(* a theory of AxiomaticTheory, named, or with operators of its own: its domain, operators and axioms *)
TypeTheoryFormalize[AxiomaticTheory[spec_], options : OptionsPattern[]] := With[{environment = defaultEnvironment[]},
	rememberDisplayEnvironment[catchKernelFailure[axiomaticDeclarations[environment, spec, formalizeType[Hold[options]]]], environment]
]
TypeTheoryFormalize[AxiomaticTheory[spec_], name_String, options : OptionsPattern[]] :=
	Replace[TypeTheoryEnvironment[name], environment_?environmentQ :> TypeTheoryFormalize[AxiomaticTheory[spec], environment, options]]
TypeTheoryFormalize[AxiomaticTheory[spec_], environment_, options : OptionsPattern[]] /; environmentQ[environment] :=
	rememberDisplayEnvironment[catchKernelFailure[axiomaticDeclarations[environment, spec, formalizeType[Hold[options]]]], environment]

TypeTheoryFormalize[symbol_Symbol, options : OptionsPattern[]] := With[{environment = defaultEnvironment[]},
	formalizedSymbol[environment, HoldComplete[symbol], Hold[options]]
]
(* "Machine" names the machine's environment for the code the function has: where its typed code computes on machine
   reals, the environment of the machine reals, which holds the machine integers too *)
TypeTheoryFormalize[symbol_Symbol, name_String, options : OptionsPattern[]] :=
	Replace[TypeTheoryEnvironment[name], environment_?environmentQ :> Replace[
		TypeTheoryFormalize[symbol, environment, options],
		Failure["NoMachineReals", _] /; name === "Machine" :> TypeTheoryFormalize[symbol, "MachineReals", options]
	]]
TypeTheoryFormalize[symbol_Symbol, environment_, options : OptionsPattern[]] /; environmentQ[environment] :=
	formalizedSymbol[environment, HoldComplete[symbol], Hold[options]]

(* The reading checks each declaration in the environment built so far. Only the declarations and the
   caller's environment are needed for display. Catch failures before leaving the cleanup scope. *)
formalizedSymbol::usage = "formalizedSymbol[environment, held, options] reads a function and releases the temporary environments used to check its declarations."
formalizedSymbol[environment_, held_, options_Hold] :=
	rememberDisplayEnvironment[withStoreCleanup[catchKernelFailure[formalizeMeaning[environment, held, options]]], environment]

(* the option "Meaning": "Function", the default, a constant that is the function symbol computes; "Compiled", the
   default in an environment of the machine integers, the function its compiled code computes, which may leave; or
   "Rules", its rules as a rewriting of expressions *)
$codedStrings = False

(* whether the environment declares the integers' subtraction, in which the reading takes a difference of natural
   numbers that may be negative, as Wolfram computes it *)
$integerDifferences = False

formalizeMeaning[environment_, held_, options_Hold] := Block[
	{$codedStrings = constantDeclaredQ[environment, HoldComplete["string"]], $integerDifferences = constantDeclaredQ[environment, HoldComplete["integerSubtraction"]]},
	formalizeMeaningIn[environment, held, options]
]
formalizeMeaningIn[environment_, held_, options_Hold] := Replace[Cases[options, HoldPattern["Meaning" -> meaning_] :> meaning, {1}], {
	(* in an environment of the machine integers, a function means what its compiled code computes *)
	{} /; machineEnvironmentQ[environment] :> compiledDeclarations[environment, held, formalizeType[options]],
	{} | {"Function", ___} :> formalize[environment, held, formalizeType[options], formalizeArity[options]],
	{"Compiled", ___} :> compiledDeclarations[environment, held, formalizeType[options]],
	{"Rules", ___} :> rulesDeclarations[environment, held],
	{other_, ___} :> kernelFailure["InvalidOption", "The value of the option \"Meaning\" must be \"Function\", \"Compiled\" or \"Rules\", not `1`.", {other}]
}]

(* A mathematical reading can explicitly select the rules for one number of arguments. *)
formalizeArity::usage = "formalizeArity[options] gives the requested nonnegative arity, defaulting to Automatic."

formalizeArity[Hold[options___]] := Replace[Cases[Hold[options], HoldPattern["Arity" -> count_] :> count, {1}], {
	{} | {Automatic, ___} -> Automatic,
	{count_Integer?NonNegative, ___} :> count,
	{other_, ___} :> kernelFailure["InvalidOption", "The value of the option \"Arity\" must be Automatic or a nonnegative integer, not `1`.", {other}]
}]

(* the type the option "Type" gives, held, or None. Naturals, the name the prelude exports for NonNegativeIntegers, is
   read as the constant it names: the reading compares the held domains with NonNegativeIntegers, to find a recursion
   on a natural number, and Typed[f, Naturals -> Naturals] was an axiom where Typed[f, NonNegativeIntegers ->
   NonNegativeIntegers] was a definition *)
formalizeType[Hold[options___]] := Replace[
	Cases[Hold[options], HoldPattern["Type" -> type_] :> HoldComplete[type], {1}],
	{{} -> None, {type_, ___} :> ReplaceAll[type, HoldPattern[Naturals] :> NonNegativeIntegers]}
]

(* the symbols formalized now, so that two that call each other end as axioms, not in a loop *)
$formalizing = {}

(* Why a symbol's definitions are not read as a definition: notRead[tag, sentence], which the axiom that stands for the
   symbol keeps as its annotation, <|"NotRead" -> tag, "Message" -> sentence|>, so that Information[environment,
   "Annotations"] says of each such axiom what kept it one. The tags group the reasons:
	"Call"         the body calls a function that has no meaning in the environment
	"Pattern"      a pattern of the arguments has no counterpart
	"Form"         the body has a form of Core with no counterpart
	"Recursion"    a recursion the reading does not translate
	"Definitions"  several definitions that are no recursion and no chain of conditions
	"Type"         the value read does not type
	"Lowering"     the compiler does not lower the definitions *)
readingAnnotation[notRead[tag_String, message_String]] := <|"NotRead" -> tag, "Message" -> message|>

(* the sentence of a failure, for a reason notRead keeps: its template filled with each parameter as text
   (parameterText), the term a type message names on one line, since the failure's "Message" writes them as boxes
   without a front end, x^2 as a superscript on two lines in OutputForm, and a string in quotes; the "Message" where
   the template is no string or the parameters no list *)
failureSentence[failure : Failure[_, association_Association]] := With[
	{template = Lookup[association, "MessageTemplate", None], parameters = Lookup[association, "MessageParameters", {}]},
	If[ StringQ[template] && ListQ[parameters],
		TemplateApply[StringTemplate[template], Map[parameterText, parameters]],
		failure["Message"]
	]
]

(* a parameter of a failure as text: a held expression by heldText, a string as it is, and anything else, as a term
   the kernel displays, by TextString, as the message writes it, ℕ → ℤ, a lone name without the quotes TextString
   gives it, ℤ for "ℤ" *)
parameterText[HoldForm[expression_]] := heldText[HoldComplete[expression]]
parameterText[text_String] := text
parameterText[other_] := Replace[TextString[other], quoted_String /; StringMatchQ[quoted, "\"" ~~ Except["\""] .. ~~ "\""] :> StringTake[quoted, {2, -2}]]

(* a held expression in InputForm on one line, its symbols without their contexts, as the reading's own names,
   recursionResult rather than its full name; a held string, as the name of a type "ℤ", is its text, as OutputForm
   writes it *)
heldText[HoldComplete[text_String]] := text
heldText[HoldComplete[expression_]] := StringReplace[ToString[Unevaluated[expression], InputForm], RegularExpression["(?:[A-Za-z$][A-Za-z0-9$]*`)+"] -> ""]

SetAttributes[heldName, HoldAllComplete]
heldName[symbol_Symbol] := SymbolName[Unevaluated[symbol]]
heldName[other_] := ToString[Unevaluated[other], InputForm]

(* the declarations read from a symbol's definitions, their idioms rewritten and then their loops with a condition read
   (conditionalLoopsRead), so that the loops the idioms of digits write are read too, the loops' values given to the
   reading as $loopValues; the integer square root, and the counts of primes and of coprime numbers, calls of the
   environment's constants where it declares them *)
formalize[environment_, held : HoldComplete[symbol_Symbol], type_, arity_ : Automatic] := Block[
	{
		$formalizing = Append[$formalizing, held], $squareRootConstant = constantDeclaredQ[environment, HoldComplete["integerSquareRoot"]],
		$countingConstants = Select[HoldComplete /@ Unevaluated[{
			PrimePi, EulerPhi, DivisorSigma, CatalanNumber, PrimeNu, IntegerExponent, IntegerLength,
			fibonacciPolynomial, lucasPolynomial, LiouvilleLambda, "integerRoot", DigitCount, PrimitiveRoot, NextPrime, IntegerReverse,
			NumberDigit, IntegerDigits, DigitSum, Divisors, DivisorSum, QuotientRemainder, FrobeniusSolve, PowersRepresentations, FromContinuedFraction,
			FareySequence, NumberDecompose, BitOr
		}], Function[name, constantDeclaredQ[environment, name]]]
	},
	With[{statements = fixedOptionalArguments[definitionStatements[symbol], arity, type]},
		{read = Replace[formalizeStatements[environment, held, type, arity, statements],
			opaque : {___, _TypeTheoryAxiom} /; MatchQ[arity, Automatic | 1] && MatchQ[type, None | HoldComplete[Expressions -> TypeUniverse[0]]] :>
				structuralPredicate[environment, held, type, statements, opaque]
		]},
		If[ type === None || ! ListQ[read] || FreeQ[read, _TypeTheoryAxiom],
			read,
			(* A matching subtype can supply the guard, but the body may need
			   the bound in the pattern itself to read a range or a loop. *)
			Fold[Function[{prior, restricted},
				If[restricted === statements || FreeQ[prior, _TypeTheoryAxiom], prior, Replace[
					catchKernelFailure[formalizeStatements[environment, held, type, arity, restricted]],
					{
						checked : {__TypeTheoryDefinition} :> checked,
						checked : {___, _TypeTheoryDefinition} /; MatchQ[prior, {___, _TypeTheoryAxiom}] :> checked,
						_ :> prior
					}
				]]
			], read, DeleteDuplicates[{
				restrictedStatements[statements, type],
				If[FreeQ[type, _Subtype], Nothing, restrictedStatements[statements, type, restrictedPattern]]
			}]]
		]
	]
]

(* A predicate may recognize a set of expressions by their structure alone.
   Read the patterns which give True as one match on the argument. There
   must be a final False for every other argument, and no evaluator test. *)
structuralPredicate::usage = "structuralPredicate[environment, name, type, statements, fallback] tries a predicate of an expression by matching the patterns that return True."

structuralPredicate[environment_, held_, type_, statements_List, fallback_] := If[
	! constantDeclaredQ[environment, HoldComplete[MatchQ]],
	fallback,
	Replace[predicateMatchFunction[held, statements], {
		HoldComplete[Function[{Typed[argument_, Expressions]}, matches_]] :>
			Replace[isolatedDefinition[environment, held,
				HoldComplete[Function[{Typed[argument, Expressions]}, MatchQ[matches] == "true"]], type], None -> fallback],
		_ -> fallback
	}]
]

(* At a list domain, an additional two-argument call whose second
   argument must be an integer cannot match either of the calls in
   the diagonal reading. *)
separateCountClauseQ::usage = "separateCountClauseQ[statement, domain] tests for a count argument that cannot be a list."

separateCountClauseQ[HoldComplete[SetDelayed[Verbatim[HoldPattern][_Symbol[_,
	Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]] |
	Verbatim[PatternTest][Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]], _]
]], _]], HoldComplete[{Integers} | Subtype[Function[{Typed[_Symbol, {Integers}]}, _]]]] := True
separateCountClauseQ[_, _] := False

(* At a specified unary type, a definition f[x_] := f[x, x] can be read
   by applying the two-argument function at equal inputs. Each pattern
   must cover the supplied domain. Neither rule may compete with another
   rule at its own arity, and the longer body may not call f. *)
diagonalDeclaration::usage = "diagonalDeclaration[environment, name, type, clauses] reads a unary call at two copies of its argument or gives None."

diagonalDeclaration[environment_, held : HoldComplete[head_Symbol], type : HoldComplete[domain_ -> result_], clauses_List] /;
	Length[clauses] >= 2 && FreeQ[Attributes[head], Flat | Orderless | Listable] := With[
	{binaryType = HoldComplete[domain -> domain -> result], rules = Select[clauses, Function[clause, ! separateCountClauseQ[clause, HoldComplete[domain]]]]},
	{short = Cases[rules,
		statement : HoldComplete[SetDelayed[Verbatim[HoldPattern][head[pattern_]], head[x_Symbol, x_Symbol]]] /;
			Cases[HoldComplete[pattern], Verbatim[Pattern][name_Symbol, _] :> HoldComplete[name], Infinity] === {HoldComplete[x]} &&
			domainCoveredQ[HoldComplete[pattern], HoldComplete[domain]] :> statement
	]},
	Replace[If[Length[rules] === 2 && Length[short] === 1, Complement[rules, short], {}], {
		{statement_} /; TrueQ[Last[restrictedStatement[statement, binaryType]]] :>
			Replace[catchKernelFailure[formalizeStatements[environment, held, binaryType, 2, restrictedStatements[{statement}, binaryType]]], {
				{helpers___TypeTheoryDefinition, TypeTheoryDefinition[head, value_]} :> With[
					{argument = Unique[repeatedArgument]},
					{declarations = {helpers, definitionOf[held, HoldComplete[Function[{Typed[argument, domain]}, value[argument, argument]]], type]}},
					withStoreCleanup[If[Head[Quiet[TypeTheoryEnvironment[environment, declarations]]] === TypeTheoryEnvironment, declarations, None]]
				],
				_ -> None
			}],
		_ -> None
	}]
]
diagonalDeclaration[_, _, _, _] := None

formalizeStatements[environment_, held_, type_HoldComplete, 1, source : {_, _, ___}] :=
	With[{declarations = diagonalDeclaration[environment, held, type, source]}, declarations /; ListQ[declarations]]

(* Try a direct reading of a self-contained value. The ordinary
   reading is still available if the environment lacks a constant
   or the supplied type does not check. *)
isolatedDefinition::usage = "isolatedDefinition[environment, name, value, type] gives one definition only if the environment accepts it, and None otherwise."

isolatedDefinition[environment_, held_, value_HoldComplete, type_] := With[
	{declarations = {definitionOf[held, value, type]}},
	withStoreCleanup[If[Head[Quiet[TypeTheoryEnvironment[environment, declarations]]] === TypeTheoryEnvironment, declarations, None]]
]

(* A list and a positive count select different clauses of the
   same binary function. In the repeated call both arguments are
   vectors, so only the clause forming all pairwise sums can match. *)
iteratedSumsQ::usage = "iteratedSumsQ[name, statements] recognizes a positive number of additions of an integer vector to itself."

iteratedSumsQ[held : HoldComplete[head_Symbol], statements_List] := plainNumericHelperQ[held] && MatchQ[statements, {
	OrderlessPatternSequence[
		HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
			Verbatim[PatternTest][Verbatim[Pattern][a_Symbol, Verbatim[Blank][]], test_Symbol],
			Verbatim[PatternTest][Verbatim[Pattern][b_Symbol, Verbatim[Blank][]], test_Symbol]
		]], Union[Flatten[Outer[Plus, a_Symbol, b_Symbol]]]]],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
			Verbatim[PatternTest][Verbatim[Pattern][p_Symbol, Verbatim[Blank][]], test_Symbol],
			Verbatim[PatternTest][Verbatim[Pattern][k_Symbol, Verbatim[Blank][Integer]], Positive]
		]], Nest[Function[head[Slot[1], p_Symbol]], Union[p_Symbol], Plus[k_Symbol, -1]]]],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
			Verbatim[PatternTest][Verbatim[Pattern][x_Symbol, Verbatim[Blank][]], test_Symbol]
		]], head[x_Symbol, x_Symbol]]]
	]
} /; HoldComplete[a] =!= HoldComplete[b] && HoldComplete[p] =!= HoldComplete[k] &&
	FreeQ[HoldComplete[a, b, p, k, x], HoldPattern[head] | HoldPattern[test]] &&
	plainNumericHelperQ[HoldComplete[test]] && integerVectorTestQ[HoldComplete[test]]]

formalizeStatements[environment_, held_, type : HoldComplete[{Integers} ->
	(domain : Subtype[Function[{Typed[u_Symbol, Naturals | NonNegativeIntegers]}, Greater[u_Symbol, 0]]]) -> {Integers}],
	Automatic | 2, source : {_, _, _}] /; iteratedSumsQ[held, source] := With[
	{declarations = Replace[
		iteratedSums[HoldComplete[items], HoldComplete[count["element"]]], HoldComplete[sums_] :>
			isolatedDefinition[environment, held, HoldComplete[Function[{Typed[items, {Integers}], Typed[count, domain]}, sums]], type]
	]},
	declarations /; ListQ[declarations]
]

(* A period-one function which vanishes at integers and otherwise
   subtracts one half from the fractional part. At r / m the value
   is zero if m divides r, and (2 Mod[r,m] - m)/(2m) otherwise. *)
periodicHalfQ::usage = "periodicHalfQ[helper] tests for the periodic function that subtracts one half from a nonzero fractional part."

periodicHalfQ[held : HoldComplete[helper_Symbol]] := plainNumericHelperQ[held] && MatchQ[definitionStatements[helper], {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[Verbatim[Pattern][x_Symbol, Verbatim[Blank][]]]],
		If[IntegerQ[x_Symbol], 0, Plus[x_Symbol, Times[-1, Floor[x_Symbol]], Times[-1, Times[1, Power[2, -1]]]]]]]
}]

periodicSum::usage = "periodicSum[] gives the sum of products at k/m and k d/m from 1 to m - 1."

periodicSum[] := HoldComplete[Function[{
	Typed[factor, Integers], Typed[period, Subtype[Function[{Typed[m, NonNegativeIntegers]}, m > 0]]]
},
	InductiveRecursor[NonNegativeIntegers][
		Function[{Typed[step, NonNegativeIntegers]}, Integers], Typed[0, Integers],
		Function[{Typed[step, NonNegativeIntegers], Typed[previous, Integers]},
			With[{k = "integerOfNatural"[step + 1], m = "integerOfNatural"[period["element"]]},
				With[{r = Mod[k factor, m]}, If[r == 0, previous, previous + (2 k - m) (2 r - m)]]
			]
		], period["element"] - 1
	] / (4 period["element"]^2)
]]

formalizeStatements[environment_, held_, type_, Automatic | 2, {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][_Symbol[Verbatim[Pattern][d_Symbol, Verbatim[Blank][Integer]],
		Verbatim[PatternTest][Verbatim[Pattern][m_Symbol, Verbatim[Blank][Integer]], Positive]]],
		Sum[Times[helper_Symbol[Times[k_Symbol, Power[m_Symbol, -1]]],
			helper_Symbol[Times[k_Symbol, Times[d_Symbol, Power[m_Symbol, -1]]]]], {k_Symbol, 1, Plus[m_Symbol, -1]}]
	]]
}] /; plainNumericHelperQ[held] && DuplicateFreeQ[{HoldComplete[d], HoldComplete[m], HoldComplete[k], HoldComplete[helper]}] &&
	periodicHalfQ[HoldComplete[helper]] :=
	With[{declarations = isolatedDefinition[environment, held, periodicSum[], type]}, declarations /; ListQ[declarations]]

(* Gamma[z + r] / Gamma[z] is the product of z through z + r - 1
   in steps of one. Use it at z = n / b with n positive, where
   r = (k - 1) n / b is a natural number. Clear all denominators
   in the product before performing one rational division. *)
positiveRatioArgumentQ::usage = "positiveRatioArgumentQ[left, name, type] tests whether a quotient of gamma functions is being read on the positive integers."

positiveRatioArgumentQ[
	HoldComplete[Verbatim[HoldPattern][Verbatim[Condition][_Symbol[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][]], NumericQ]],
		TrueQ[GreaterEqual[n_Symbol, 1]]]]], HoldComplete[n_Symbol],
	HoldComplete[domain_ -> Rationals]
] := MatchQ[readingDomain[HoldComplete[domain]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, Naturals | NonNegativeIntegers]}, Greater[u_Symbol, 0] | GreaterEqual[u_Symbol, 1]]]]
]
positiveRatioArgumentQ[HoldComplete[Verbatim[HoldPattern][_Symbol[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]]]],
	HoldComplete[n_Symbol], _] := True
positiveRatioArgumentQ[_, _, _] := False

gammaQuotient::usage = "gammaQuotient[step, scale, multiple] gives a rational function of the positive integers by a finite product."

gammaQuotient[b_Integer, c_Integer, multiple_Integer] := HoldComplete[
	Function[{Typed[input, Subtype[Function[{Typed[t, NonNegativeIntegers]}, t > 0]]]},
		(Factorial[input["element"]] b^(multiple input["element"])) /
			(c InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[index, NonNegativeIntegers]}, NonNegativeIntegers], 1,
				Function[{Typed[index, NonNegativeIntegers], Typed[previous, NonNegativeIntegers]},
					(input["element"] + b index) previous
				], multiple input["element"]
			])
	]
]

formalizeStatements[environment_, held_, type_, Automatic | 1, {
	HoldComplete[SetDelayed[left_, Simplify[Times[Gamma[Plus[n_Symbol, 1]], Times[Gamma[Times[n_Symbol, Power[b_Integer, -1]]],
		Power[Times[c_Integer, Gamma[Times[k_Integer, Times[n_Symbol, Power[b_Integer, -1]]]]], -1]]]]]]
}] /; plainNumericHelperQ[held] && positiveRatioArgumentQ[HoldComplete[left], HoldComplete[n], type] &&
	AllTrue[{HoldComplete[b], HoldComplete[c], HoldComplete[k]}, MatchQ[HoldComplete[x_Integer] /; IntegerQ[Unevaluated[x]] && x > 0]] &&
	k > 1 && Divisible[k - 1, b] :=
	With[{declarations = isolatedDefinition[environment, held, gammaQuotient[b, c, Quotient[k - 1, b]], type]},
		declarations /; ListQ[declarations]
	]

(* With p positive, Mod[a / p, 1] is Mod[a, p] / p. The inverse
   of q exists under the coprimality condition, retained on the
   second argument as a subtype depending on the first. *)
modularFractions::usage = "modularFractions[power, step] tabulates the negatives of powers multiplied by an inverse, reduced modulo one."

modularFractions[power_Integer, step_Integer] := Replace[
	tabulatedValues[HoldComplete[index], HoldComplete[
		Mod[-index^power ModularInverse[other["element"], modulus["element"]], modulus["element"]]/modulus["element"]
	], 0, HoldComplete[Quotient[modulus["element"], step] + 1]],
	HoldComplete[values_] :> HoldComplete[Function[{
		Typed[modulus, Subtype[Function[{Typed[m, NonNegativeIntegers]}, m > 0]]],
		Typed[other, Subtype[Function[{Typed[r, Integers]}, GCD[modulus["element"], r] == 1]]]
	}, values]]
]

formalizeStatements[environment_, held_, None, Automatic | 2, {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][_Symbol[
		Verbatim[PatternTest][Verbatim[Pattern][p_Symbol, Verbatim[Blank][Integer]], Positive],
		Verbatim[Pattern][q_Symbol, Verbatim[Blank][Integer]]], CoprimeQ[p_Symbol, q_Symbol]]],
		Verbatim[With][{Verbatim[Set][inverse_Symbol, PowerMod[q_Symbol, -1, p_Symbol]]},
			Table[Mod[Times[Times[-1, Power[i_Symbol, exponent_Integer]], Times[inverse_Symbol, Power[p_Symbol, -1]]], 1],
				{i_Symbol, 0, Floor[Times[p_Symbol, Power[step_Integer, -1]]]}]
		]
	]]
}] /; plainNumericHelperQ[held] && DuplicateFreeQ[{HoldComplete[p], HoldComplete[q], HoldComplete[inverse], HoldComplete[i]}] &&
	IntegerQ[Unevaluated[exponent]] && exponent > 0 && IntegerQ[Unevaluated[step]] && step > 0 :=
	With[{declarations = isolatedDefinition[environment, held, modularFractions[exponent, step], None]},
		declarations /; ListQ[declarations]
	]

(* Clear denominators before comparing coordinates. Include the
   common denominator itself, the last homogeneous coordinate. *)
rationalHeight::usage = "rationalHeight[coordinates] gives the largest absolute integer coordinate after clearing denominators, including the common denominator."

rationalHeight[HoldComplete[coordinates_]] := HoldComplete[
	Function[{Typed[scale, NonNegativeIntegers]},
		InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]}, Integers], Typed[scale, Integers],
			Function[{Typed[x, Rationals], Typed[xs, {Rationals}], Typed[previous, Integers]},
				Function[{Typed[current, Integers]}, If[current > previous, current, previous]][
					Abs[Numerator[x]] Typed[Quotient[scale, Denominator[x]], Integers]
				]
			], coordinates
		]
	][
		InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]}, NonNegativeIntegers], 1,
			Function[{Typed[x, Rationals], Typed[xs, {Rationals}], Typed[previous, NonNegativeIntegers]},
				LCM[Denominator[x], previous]
			], coordinates
		]
	]
]

rationalHeightQ::usage = "rationalHeightQ[name, statements] recognizes the height of a nonempty vector of rational numbers and its scalar case."

rationalHeightQ[held : HoldComplete[head_Symbol], source_List] := plainNumericHelperQ[held] && MatchQ[source, {
	OrderlessPatternSequence[
		HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
			Verbatim[Pattern][v_Symbol, {Verbatim[PatternTest][Verbatim[BlankSequence][], test_Symbol]}]
		]], Verbatim[With][{Verbatim[Set][d_Symbol, Apply[LCM, Map[Denominator, v_Symbol]]]},
			Max[Map[Abs, Append[Times[d_Symbol, v_Symbol], d_Symbol]]]
		]]],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
			Verbatim[PatternTest][Verbatim[Pattern][x_Symbol, Verbatim[Blank][]], test_Symbol]
		]], head[{x_Symbol}]]]
	]
} /; HoldComplete[d] =!= HoldComplete[v] && FreeQ[HoldComplete[d, v, x], HoldPattern[head] | HoldPattern[test]] &&
	plainNumericHelperQ[HoldComplete[test]] && MatchQ[definitionStatements[test], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][z_Symbol, Verbatim[Blank][]]]],
			MatchQ[z_Symbol, Verbatim[Alternatives][Verbatim[Blank][Integer], Verbatim[Blank][Rational]]]
		]]
	}]]

nonemptyRationalVectorQ::usage = "nonemptyRationalVectorQ[domain] tests for a subtype of lists of rationals requiring positive length."

nonemptyRationalVectorQ[domain_HoldComplete] := MatchQ[readingDomain[domain],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, {Rationals}]}, Greater[Length[u_Symbol], 0]]]]
]

formalizeStatements[environment_, held_, type : HoldComplete[domain_ -> Integers], Automatic | 1, source : {_, _}] /;
	(HoldComplete[domain] === HoldComplete[Rationals] || nonemptyRationalVectorQ[HoldComplete[domain]]) &&
	rationalHeightQ[held, source] := With[
	{value = Replace[rationalHeight[If[HoldComplete[domain] === HoldComplete[Rationals], HoldComplete[{input}], HoldComplete[input["element"]]]],
		HoldComplete[body_] :> HoldComplete[Function[{Typed[input, domain]}, body]]
	]},
	{read = isolatedDefinition[environment, held, value, type]},
	read /; ListQ[read]
]

(* On the stated domain the first pattern must cover every rational vector.
   Inspect both tests of a real vector without evaluating either. *)
rationalVectorArgument::usage = "rationalVectorArgument[pattern] gives the name bound by a pattern covering all nonempty lists of rational numbers, or None."

rationalVectorArgument[HoldComplete[Verbatim[Pattern][v_Symbol, Verbatim[Blank][List] |
	{Verbatim[BlankSequence][] | Verbatim[BlankNullSequence][] |
		Verbatim[PatternTest][Verbatim[BlankSequence][] | Verbatim[BlankNullSequence][], NumericQ | NumberQ]}]]] := HoldComplete[v]
rationalVectorArgument[HoldComplete[
	Verbatim[Condition][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol[v_Symbol]] |
	Verbatim[PatternTest][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol]
]] := If[HoldComplete[test] === HoldComplete[VectorQ] ||
	(plainNumericHelperQ[HoldComplete[test]] && MatchQ[definitionStatements[test], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][x_Symbol, Verbatim[Blank][]]]],
			VectorQ[x_Symbol, entry_]]] /; rationalEntryTestQ[HoldComplete[entry]]
	}]), HoldComplete[v], None]
rationalVectorArgument[_] := None

rationalVectorValue::usage = "rationalVectorValue[body, argument] reads a reduction or a test of reductions of a nonempty rational list."

rationalVectorValue[HoldComplete[TrueQ[test_]], argument_] /; integerListComparisonQ[HoldComplete[test], {argument}, {argument}] :=
	rationalVectorValue[HoldComplete[test], argument]
rationalVectorValue[HoldComplete[And[tests__]], argument_] := With[
	{values = Map[Function[test, rationalVectorValue[test, argument]], heldParts[HoldComplete[tests]]]},
	If[AllTrue[values, MatchQ[_HoldComplete]], heldConjunction[values], None]
]
rationalVectorValue[HoldComplete[(relation : Equal | Unequal | Less | Greater | LessEqual | GreaterEqual)[value_, k_Integer]], argument_] /;
	IntegerQ[Unevaluated[k]] := Replace[rationalVectorValue[HoldComplete[value], argument], HoldComplete[term_] :> HoldComplete[relation[term, k]]]
rationalVectorValue[HoldComplete[(operation : Min | Max | Total)[v_Symbol]], HoldComplete[v_Symbol]] :=
	listReduction[Switch[operation, Min, integerListMinimum, Max, integerListMaximum, Total, integerListTotal], Rationals, HoldComplete[v["element"]]]
rationalVectorValue[HoldComplete[Total[Abs[v_Symbol]]], HoldComplete[v_Symbol]] :=
	listReduction[integerListAbsoluteTotal, Rationals, HoldComplete[v["element"]]]
rationalVectorValue[_, _] := None

formalizeStatements[environment_, held : HoldComplete[head_Symbol], type : HoldComplete[domain_ -> (Rationals | TypeUniverse[0])],
	Automatic | 1, {HoldComplete[SetDelayed[Verbatim[HoldPattern][head_Symbol[pattern_]], body_]], ___}] /;
	nonemptyRationalVectorQ[HoldComplete[domain]] && plainNumericHelperQ[held] := With[
	{read = Replace[rationalVectorArgument[HoldComplete[pattern]],
		argument : HoldComplete[name_Symbol] :> Replace[rationalVectorValue[HoldComplete[body], argument],
			HoldComplete[value_] :> isolatedDefinition[environment, held, HoldComplete[Function[{Typed[name, domain]}, value]], type]
		]
	]},
	read /; ListQ[read]
]

(* On either alphabet the product of two signs is positive
   exactly where the original entries agree. At shift k we need
   n - k coincidences between the two words and their suffixes.
   There are 2 (n - k) products altogether. *)
complementaryWords::usage = "complementaryWords[] gives the predicate that two binary words with the same length have cancelling aperiodic correlations."

complementaryWords[] := HoldComplete[Function[{Typed[a, {Integers}], Typed[b, {Integers}]},
	Function[{Typed[alphabet, {Integers} -> Integers -> Naturals], Typed[agreements, {Integers} -> {Integers} -> Naturals]},
		If[Length[a] > 0 && Length[a] == Length[b] &&
			(alphabet[a, 0] == 1 || alphabet[a, -1] == 1) && (alphabet[b, 0] == 1 || alphabet[b, -1] == 1),
			InductiveRecursor[List][
				Function[{Typed[l, {Integers}]}, {Integers} -> Naturals],
				Function[{Typed[other, {Integers}]}, 1],
				Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[previous, {Integers} -> Naturals], Typed[other, {Integers}]},
					InductiveRecursor[List][
						Function[{Typed[l, {Integers}]}, Naturals], 0,
						Function[{Typed[y, Integers], Typed[ys, {Integers}], Typed[unused, Naturals]},
							If[agreements[a, xs] + agreements[b, ys] == Length[xs], previous[ys], 0]
						], other
					]
				], a
			][b],
			0
		] == 1
	][
		Function[{Typed[word, {Integers}], Typed[letter, Integers]},
			InductiveRecursor[List][
				Function[{Typed[l, {Integers}]}, Naturals], 1,
				Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[previous, Naturals]},
					If[x == 1 || x == letter, previous, 0]
				], word
			]
		],
		Function[{Typed[word, {Integers}], Typed[suffix, {Integers}]},
			InductiveRecursor[List][
				Function[{Typed[l, {Integers}]}, {Integers} -> Naturals],
				Function[{Typed[other, {Integers}]}, 0],
				Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[previous, {Integers} -> Naturals], Typed[other, {Integers}]},
					InductiveRecursor[List][
						Function[{Typed[l, {Integers}]}, Naturals], 0,
						Function[{Typed[y, Integers], Typed[ys, {Integers}], Typed[unused, Naturals]},
							If[x == y, 1, 0] + previous[ys]
						], other
					]
				], word
			][suffix]
		]
	]
]]

(* A sign list contains only 1 and -1, a bit list only 0 and 1.
   The change of alphabet leaves the product of two equal letters
   positive and of two different letters negative. *)
binaryAlphabetQ::usage = "binaryAlphabetQ[test, signs] recognizes the two binary alphabets and the conversion to signs."

binaryAlphabetQ[predicate : HoldComplete[test_Symbol], conversion : HoldComplete[signs_Symbol]] :=
	plainNumericHelperQ[predicate] && plainNumericHelperQ[conversion] &&
	MatchQ[definitionStatements[test], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][v_Symbol, Verbatim[Blank][List]]]],
			And[UnsameQ[v_Symbol, {}], Or[
				MatchQ[v_Symbol, {Verbatim[Repeated][Verbatim[Alternatives][0, 1]]}],
				MatchQ[v_Symbol, {Verbatim[Repeated][Verbatim[Alternatives][1, -1]]}]
			]]
		]],
		HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Blank][]]], False]]
	}] &&
	MatchQ[definitionStatements[signs], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][signs[Verbatim[Pattern][v_Symbol, Verbatim[Blank][List]]]],
			If[FreeQ[v_Symbol, 0], v_Symbol, Power[-1, v_Symbol]]
		]]
	}]

aperiodicCorrelationsQ::usage = "aperiodicCorrelationsQ[name] recognizes the dot products of overlapping parts at all positive shifts shorter than a list."

aperiodicCorrelationsQ[held : HoldComplete[correlations_Symbol]] :=
	plainNumericHelperQ[held] && MatchQ[definitionStatements[correlations], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][correlations[Verbatim[Pattern][v_Symbol, Verbatim[Blank][List]]]],
			Verbatim[With][{Verbatim[Set][n_Symbol, Length[v_Symbol]]}, Table[
				Dot[Verbatim[Part][v_Symbol, Span[1, Plus[n_Symbol, Times[-1, j_Symbol]]]],
					Verbatim[Part][v_Symbol, Span[Plus[j_Symbol, 1], All]]] |
				Dot[Take[v_Symbol, Plus[n_Symbol, Times[-1, j_Symbol]]], Drop[v_Symbol, j_Symbol]],
				{j_Symbol, 1, Plus[n_Symbol, -1]}
			]]
		]] /; DuplicateFreeQ[{HoldComplete[v], HoldComplete[n], HoldComplete[j]}]
	}]

formalizeStatements[environment_, held : HoldComplete[head_Symbol], type_, Automatic | 2, {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][head_Symbol[
		Verbatim[PatternTest][Verbatim[Pattern][a_Symbol, Verbatim[Blank][List]], test_Symbol],
		Verbatim[PatternTest][Verbatim[Pattern][b_Symbol, Verbatim[Blank][List]], test_Symbol]
	], Equal[Length[a_Symbol], Length[b_Symbol]]]],
		AllTrue[Plus[correlations_Symbol[signs_Symbol[a_Symbol]], correlations_Symbol[signs_Symbol[b_Symbol]]],
			Function[Equal[Slot[1], 0]]]
	]],
	HoldComplete[SetDelayed[Verbatim[HoldPattern][head_Symbol[Verbatim[BlankNullSequence][]]], False]]
}] /; plainNumericHelperQ[held] && DuplicateFreeQ[{held, HoldComplete[a], HoldComplete[b],
	HoldComplete[test], HoldComplete[signs], HoldComplete[correlations]}] &&
	binaryAlphabetQ[HoldComplete[test], HoldComplete[signs]] && aperiodicCorrelationsQ[HoldComplete[correlations]] :=
	With[{declarations = isolatedDefinition[environment, held, complementaryWords[], type]}, declarations /; ListQ[declarations]]

(* Every term is nonnegative. At a negative length the source
   rejects the whole word. Returning 2 from that step makes the
   final bound fail, regardless of earlier entries. *)
lengthBound::usage = "lengthBound[radix] checks the sum of inverse powers for a list of code lengths in the given radix."

lengthBound[radix_Integer] := HoldComplete[Function[{Typed[lengths, {Integers}]},
	InductiveRecursor[List][
		Function[{Typed[rest, {Integers}]}, Rationals], Typed[0, Rationals],
		Function[{Typed[x, Integers], Typed[tail, {Integers}], Typed[prior, Rationals]},
			If[x < 0, Typed[2, Rationals], (1/radix)^"integerAbsoluteNatural"[x] + prior]
		], lengths
	] <= 1
]]

formalizeStatements[environment_, held : HoldComplete[head_Symbol], type_, Automatic | 1, {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][head_Symbol[Verbatim[Pattern][v_Symbol, Verbatim[Blank][List]]]],
		TrueQ[And[VectorQ[v_Symbol, Function[And[IntegerQ[Slot[1]], GreaterEqual[Slot[1], 0]]]],
			LessEqual[Total[Power[radix_Integer, Times[-1, v_Symbol]]], 1]]]
	]],
	HoldComplete[SetDelayed[Verbatim[HoldPattern][head_Symbol[Verbatim[BlankNullSequence][]]], False]]
}] /; plainNumericHelperQ[held] && IntegerQ[Unevaluated[radix]] && radix >= 2 :=
	With[{read = isolatedDefinition[environment, held, lengthBound[radix], type]}, read /; ListQ[read]]

(* If the distances from a to b and from b to c have squares u
   and v, then b lies on the segment precisely when the square w
   of the distance from a to c satisfies w - u - v = 2 Sqrt[u v].
   Compare the sign first, then the squares, all over the rationals. *)
segmentMembership::usage = "segmentMembership[] gives the predicate that the middle point lies on the closed segment between the other two rational vectors."

segmentMembership[] := HoldComplete[Function[{Typed[a, {Rationals}], Typed[b, {Rationals}], Typed[c, {Rationals}]},
	Length[a] > 0 && Length[a] == Length[b] && Length[b] == Length[c] &&
	With[{square = Function[{Typed[u, {Rationals}], Typed[v, {Rationals}]},
		InductiveRecursor[List][
			Function[{Typed[l, {Rationals}]}, {Rationals} -> Rationals],
			Function[{Typed[other, {Rationals}]}, Typed[0, Rationals]],
			Function[{Typed[x, Rationals], Typed[xs, {Rationals}], Typed[previous, {Rationals} -> Rationals], Typed[other, {Rationals}]},
				InductiveRecursor[List][
					Function[{Typed[l, {Rationals}]}, Rationals], Typed[0, Rationals],
					Function[{Typed[y, Rationals], Typed[ys, {Rationals}], Typed[unused, Rationals]},
						(x - y)^2 + previous[ys]
					], other
				]
			], u
		][v]
	]},
		With[{left = square[a, b], right = square[b, c], across = square[a, c]},
			across >= left + right && (across - left - right)^2 == 4 left right
		]
	]
]]

formalizeStatements[environment_, held : HoldComplete[head_Symbol],
	type : HoldComplete[{Rationals} -> {Rationals} -> {Rationals} -> TypeUniverse[0]], Automatic | 3, {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][head_Symbol[
		Verbatim[Pattern][a_Symbol, {Verbatim[PatternTest][Verbatim[BlankSequence][], NumericQ]}],
		Verbatim[Pattern][b_Symbol, {Verbatim[PatternTest][Verbatim[BlankSequence][], NumericQ]}],
		Verbatim[Pattern][c_Symbol, {Verbatim[PatternTest][Verbatim[BlankSequence][], NumericQ]}]
	], And[SameQ[Length[a_Symbol], Length[b_Symbol]], SameQ[Length[b_Symbol], Length[c_Symbol]]]]],
		If[SameQ[a_Symbol, c_Symbol], SameQ[b_Symbol, a_Symbol], TrueQ[RegionMember[Line[{a_Symbol, c_Symbol}], b_Symbol]]]
	]],
	HoldComplete[SetDelayed[Verbatim[HoldPattern][head_Symbol[Verbatim[BlankNullSequence][]]], False]]
}] /; plainNumericHelperQ[held] && DuplicateFreeQ[{held, HoldComplete[a], HoldComplete[b], HoldComplete[c]}] :=
	With[{read = isolatedDefinition[environment, held, segmentMembership[], type]}, read /; ListQ[read]]

(* A clause on a single constructed object cannot intercept a call
   with two arguments. Retain optional and sequence patterns for the full check. *)
unaryConstructorClauseQ::usage = "unaryConstructorClauseQ[statement] recognizes a unary clause on a constructed object with a fixed head."

unaryConstructorClauseQ[HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][_Symbol[argument_], _]], _]]] :=
	Replace[HoldComplete[argument], {
		HoldComplete[Verbatim[Pattern][_Symbol, constructor_Symbol[___]]] :> AtomQ[Unevaluated[constructor]] && ! systemSymbolQ[constructor],
		HoldComplete[constructor_Symbol[___]] :> AtomQ[Unevaluated[constructor]] && ! systemSymbolQ[constructor],
		_ -> False
	}]
unaryConstructorClauseQ[_] := False

valuationClausesQ::usage = "valuationClausesQ[held, statements] recognizes the valuation at a prime of nonzero integers and fractions."

valuationClausesQ[held : HoldComplete[head_Symbol], statements_List] := plainNumericHelperQ[held] && MatchQ[
	Select[statements, Not @* unaryConstructorClauseQ], {
		OrderlessPatternSequence[
			HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
				0, Verbatim[PatternTest][Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]], PrimeQ]
			]], Infinity]],
			HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
				Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]],
				Verbatim[PatternTest][Verbatim[Pattern][p_Symbol, Verbatim[Blank][Integer]], PrimeQ]
			]], IntegerExponent[n_Symbol, p_Symbol]]],
			HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
				Verbatim[Pattern][q_Symbol, Verbatim[Blank][Rational]],
				Verbatim[PatternTest][Verbatim[Pattern][b_Symbol, Verbatim[Blank][Integer]], PrimeQ]
			]], Plus[IntegerExponent[Numerator[q_Symbol], b_Symbol], Times[-1, IntegerExponent[Denominator[q_Symbol], b_Symbol]]]]]
		]
	} /; HoldComplete[n] =!= HoldComplete[p] && HoldComplete[q] =!= HoldComplete[b]
]

nonzeroRationalDomainQ::usage = "nonzeroRationalDomainQ[domain] tests whether the domain is the subtype of nonzero rationals."

nonzeroRationalDomainQ[domain_HoldComplete] := MatchQ[readingDomain[domain],
	HoldComplete[Subtype[Function[{Typed[r_Symbol, Rationals]}, Unequal[r_Symbol, 0]]]]
]

formalizeStatements[environment_, held_, type : HoldComplete[domain_ -> primes_ -> Integers], Automatic | 2, statements_List] /;
	nonzeroRationalDomainQ[HoldComplete[domain]] && MatchQ[readingDomain[HoldComplete[primes]],
		HoldComplete[Subtype[Function[{Typed[p_Symbol, Naturals | NonNegativeIntegers]}, PrimeQ[p_Symbol]]]]
	] && valuationClausesQ[held, statements] := With[
	{read = isolatedDefinition[environment, held, HoldComplete[
		Function[{Typed[x, domain], Typed[prime, primes]},
			Typed[IntegerExponent[Numerator[x["element"]], prime["element"]], Integers] -
				Typed[IntegerExponent[Denominator[x["element"]], prime["element"]], Integers]
		]
	], type]},
	read /; ListQ[read]
]

nonzeroFractionTestQ::usage = "nonzeroFractionTestQ[held] recognizes an exact rational test followed by comparison with zero."

nonzeroFractionTestQ[held : HoldComplete[predicate_Symbol]] := plainNumericHelperQ[held] &&
	MatchQ[definitionStatements[predicate], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][predicate[Verbatim[Pattern][a_Symbol, Verbatim[Blank][]]]],
			And[test_Symbol[a_Symbol], Unequal[a_Symbol, 0]]
		]]
	} /; HoldComplete[a] =!= HoldComplete[test] && plainNumericHelperQ[HoldComplete[test]] &&
		MatchQ[definitionStatements[test], {
			HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][n_Symbol, Verbatim[Blank][]]]],
				Or[IntegerQ[n_Symbol], MatchQ[n_Symbol, Verbatim[Blank][Rational]]]
			]]
		}]]

(* The modulus is a prime power, so its first divisor above one is
   its sole prime factor. Remove that factor from numerator and
   denominator separately. Both remaining factors are units. *)
inverseUnitClauseQ::usage = "inverseUnitClauseQ[held, clause] recognizes inversion modulo a prime power after removing the valuation."

inverseUnitClauseQ[held : HoldComplete[head_Symbol], clause_] := plainNumericHelperQ[held] &&
	MatchQ[clause, HoldComplete[SetDelayed[Verbatim[HoldPattern][head[
		Verbatim[PatternTest][Verbatim[Pattern][x_Symbol, Verbatim[Blank][]], test_Symbol],
		Verbatim[Condition][Verbatim[Pattern][q_Symbol, Verbatim[Blank][Integer]], And[GreaterEqual[q_Symbol, 2], PrimePowerQ[q_Symbol]]]
	]], Verbatim[With][{Verbatim[Set][p_Symbol,
		Verbatim[Part][FactorInteger[q_Symbol], 1, 1] | First[First[FactorInteger[q_Symbol]]]]},
		Verbatim[With][{Verbatim[Set][u_Symbol, Times[x_Symbol, Power[Power[p_Symbol, valuation_Symbol[x_Symbol, p_Symbol]], -1]]]},
			Mod[Times[PowerMod[Numerator[u_Symbol], -1, q_Symbol], Denominator[u_Symbol]], q_Symbol]
		]
	]]] /; DuplicateFreeQ[{held, HoldComplete[x], HoldComplete[q], HoldComplete[p], HoldComplete[u],
		HoldComplete[test], HoldComplete[valuation]}] && nonzeroFractionTestQ[HoldComplete[test]] &&
			valuationClausesQ[HoldComplete[valuation], definitionStatements[valuation]]]

formalizeStatements[environment_, held_, type : HoldComplete[domain_ -> powers_ -> (Naturals | NonNegativeIntegers)],
	Automatic | 2, {clause_, ___}] /;
	nonzeroRationalDomainQ[HoldComplete[domain]] && MatchQ[readingDomain[HoldComplete[powers]],
		HoldComplete[Subtype[Function[{Typed[m_Symbol, Naturals | NonNegativeIntegers]}, And[GreaterEqual[m_Symbol, 2], PrimePowerQ[m_Symbol]]]]]
	] && inverseUnitClauseQ[held, clause] := With[
	{read = isolatedDefinition[environment, held, HoldComplete[
		Function[{Typed[x, domain], Typed[power, powers]},
			With[{a = Numerator[x["element"]], b = Denominator[x["element"]], q = power["element"]},
				With[{p = "firstNaturalFrom"[Typed[d, Naturals] |-> DecideProposition[Divisible[q, d]], q, 2]},
					Mod[ModularInverse[Quotient[a, p^IntegerExponent[a, p]], q] Quotient[b, p^IntegerExponent[b, p]], q]
				]
			]
		]
	], type]},
	read /; ListQ[read]
]

(* A guarded lookup in a fixed table has a finite domain. Inspect the
   value while held. Neither a computation of the table nor a delayed
   entry is run to get a definition. *)
integerTableValues::usage = "integerTableValues[table, kind] gives the integer keys of a literal list or association and the integers or lists of integers stored there."

integerTableValues[HoldComplete[table_Symbol], List] := Replace[OwnValues[table], {
	{Verbatim[RuleDelayed][_, values : {(_Integer | {___Integer}) ..}]} /;
		FreeQ[HoldComplete[values], Verbatim[Integer][___]] :> Thread[Range[Length[values]] -> values],
	_ -> None
}]
integerTableValues[HoldComplete[table_Symbol], Association] := Replace[OwnValues[table], {
	{Verbatim[RuleDelayed][_, Verbatim[Association][entries : Verbatim[Rule][_Integer, _Integer | {___Integer}] ..]]} /;
		FreeQ[HoldComplete[entries], Verbatim[Integer][___]] :> SortBy[{entries}, First],
	_ -> None
}]

integerTableDomain::usage = "integerTableDomain[values] gives the common type of the numbers or lists of numbers stored in a table."

integerTableDomain[values : {__Integer}] := If[Min[values] < 0, Integers, NonNegativeIntegers]
integerTableDomain[values : {{___Integer} ..}] := {If[Min[Flatten[values]] < 0, Integers, NonNegativeIntegers]}
integerTableDomain[_] := None

integerTableCases::usage = "integerTableCases[entries, domain] gives a balanced tree of comparisons selecting the entry for a key in the table."

integerTableCases[{entry_Rule}, domain_] := With[{value = Last[entry]}, HoldComplete[Typed[value, domain]]]
integerTableCases[entries_List, domain_] := With[{middle = Quotient[Length[entries], 2]},
	{first = Take[entries, middle], second = Drop[entries, middle]},
	With[{bound = First[Last[first]]},
		Replace[{integerTableCases[first, domain], integerTableCases[second, domain]}, {
			{HoldComplete[left_], HoldComplete[right_]} :> HoldComplete[If[tableIndex["element"] <= bound, left, right]]
		}]
	]
]

integerTableDeclaration::usage = "integerTableDeclaration[environment, name, type, entries] checks a finite table at the subtype of its keys."

integerTableDeclaration[environment_, name_, type_, entries : {__Rule}] /; First[First[entries]] > 0 &&
	DuplicateFreeQ[Map[First, entries]] && integerTableDomain[Map[Last, entries]] =!= None := With[
	{keys = Map[First, entries], domain = integerTableDomain[Map[Last, entries]]},
	{guard = Which[
		Length[keys] === 1, With[{key = First[keys]}, HoldComplete[tableIndex == key]],
		keys === Range[Length[keys]], With[{size = Length[keys]}, HoldComplete[1 <= tableIndex && tableIndex <= size]],
		True, Replace[Apply[Join, Map[Function[key, HoldComplete[tableIndex == key]], keys]], HoldComplete[conditions__] :> HoldComplete[Or[conditions]]]
	]},
	Replace[{guard, integerTableCases[entries, domain]}, {
		{HoldComplete[condition_], HoldComplete[body_]} :>
			isolatedDefinition[environment, name, HoldComplete[Function[{
				Typed[tableIndex, Subtype[Function[{Typed[tableIndex, NonNegativeIntegers]}, condition]]]}, body]], type],
		_ -> None
	}]
]
integerTableDeclaration[_, _, _, _] := None

integerTableEntries::usage = "integerTableEntries[statement] recognizes a guarded lookup of a literal entry by its index."

integerTableEntries[HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][
	head_Symbol[Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]]],
	LessEqual[1, n_Symbol, Length[table_Symbol]]]], Verbatim[Part][table_Symbol, n_Symbol]]]] /;
	FreeQ[Attributes[head], Flat | Orderless] && ! MemberQ[{HoldComplete[n], HoldComplete[head]}, HoldComplete[table]] :=
	integerTableValues[HoldComplete[table], List]
integerTableEntries[HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][
	head_Symbol[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]],
	KeyExistsQ[table_Symbol, n_Symbol]]], table_Symbol[n_Symbol]]]] /;
	FreeQ[Attributes[head], Flat | Orderless] && ! MemberQ[{HoldComplete[n], HoldComplete[head]}, HoldComplete[table]] :=
	integerTableValues[HoldComplete[table], Association]
integerTableEntries[_] := None

(* Other rules may be ignored at arity one only when they cannot take
   one argument. Do not ignore a default, a sequence or a competing key. *)
otherTableArityQ::usage = "otherTableArityQ[statement] tests whether a clause requires at least two ordinary arguments."

otherTableArityQ[HoldComplete[SetDelayed[Verbatim[HoldPattern][left_], _]]] := Replace[
	leftCallAndConditions[HoldComplete[left]], {
		{HoldComplete[_Symbol[arguments__]], _} :> Length[HoldComplete[arguments]] > 1 &&
			FreeQ[HoldComplete[arguments], _Optional | _BlankNullSequence | _BlankSequence | _Repeated | _RepeatedNull |
				_OptionsPattern | _PatternSequence | _OrderlessPatternSequence | _Alternatives | _Sequence],
		_ -> False
	}
]
otherTableArityQ[_] := False

(* A second clause can report a missing key. It cannot change a
   lookup for any member of the declared domain. *)
missingKeyMessageQ::usage = "missingKeyMessageQ[statements] tests for a table lookup followed by a message on the complementary keys."

missingKeyMessageQ[{
	HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][head_Symbol[_], KeyExistsQ[table_Symbol, _]]], _]],
	HoldComplete[SetDelayed[Verbatim[HoldPattern][Verbatim[Condition][
		head_Symbol[Verbatim[PatternTest][Verbatim[Pattern][n_Symbol, Verbatim[Blank][Integer]], Positive]],
		And[Not[KeyExistsQ[table_Symbol, n_Symbol]], Message[MessageName[head_Symbol, _String], n_Symbol]]]], Null]]
}] := True
missingKeyMessageQ[_] := False

formalizeStatements[environment_, held_, type_, arity : Automatic | 1, source : {__}] /;
	(Length[source] === 1 || missingKeyMessageQ[source] || (arity === 1 && AllTrue[Rest[source], otherTableArityQ])) :=
	With[{table = integerTableDeclaration[environment, held, type, integerTableEntries[First[source]]]}, table /; ListQ[table]]

formalizeStatements::usage = "formalizeStatements[environment, name, type, arity, source] reads the held statements into declarations at the requested type and arity."

formalizeStatements[environment_, held_, type_, arity_, source_List] := Replace[conditionalLoopsRead[environment, idiomsRewritten[source]], {statements_List, values_Association} :> Block[{$loopValues = values},
	Replace[lowerRewritten[statements], {
		failure_Failure /; type =!= None :> {implementedAxiom[held, type, notRead["Lowering", failureSentence[failure]]]},
		failure_Failure :> failure,
		program_ :> With[{definitions = Cases[Lookup[First[program], fullName @@ held, {}], coreForm["Definition"][___]]},
			With[{selected = definitionsAtArity[held, definitions, arity]},
				If[ selected === definitions,
					formalizeProgram[environment, held, type, selected],
					Replace[forwardedReading[environment, held, type, definitions, selected, arity],
						Except[{___, _TypeTheoryDefinition}] :> branchingProgram[environment, held, type, selected]]
				]
			]
		]
	}]
]]

(* A unary call can supply a literal second argument. Restrict its
   common parameter in both clauses, with the same pattern in each.
   The ordinary arity check still verifies the default at the full
   function's parameter type. *)
restrictedParameters::usage = "restrictedParameters[statements, type, reader] restricts the common parameter of a unary call and its binary definition."

restrictedParameters[statements : {_, _}, HoldComplete[domain_ -> Except[_Rule]], reader_] := With[
	{defaults = Cases[statements, HoldComplete[SetDelayed[Verbatim[HoldPattern][head_Symbol[pattern_]], head_Symbol[x_Symbol, value_Integer]]] /;
		IntegerQ[Unevaluated[value]] && FreeQ[Attributes[head], Flat | Orderless | Listable] &&
		Cases[HoldComplete[pattern], Verbatim[Pattern][name_Symbol, _] :> HoldComplete[name], Infinity] === {HoldComplete[x]} &&
		domainCoveredQ[HoldComplete[pattern], HoldComplete[domain]] :> HoldComplete[head, pattern]
	]},
	Replace[defaults, {
		{HoldComplete[function_, common_]} :> Replace[statements,
			HoldComplete[SetDelayed[Verbatim[HoldPattern][function[first_, second_]], body_]] /;
				HoldComplete[first] === HoldComplete[common] && FreeQ[HoldComplete[body], _Condition | HoldPattern[function]] :>
				statementFromParts[HoldComplete[function], {reader[HoldComplete[first], HoldComplete[domain]], HoldComplete[second]}, {}, HoldComplete[body]],
			{1}
		],
		_ -> statements
	}]
]
restrictedParameters[statements_, _, _] := statements

(* A type supplied by the caller can restrict a pattern before idioms on its right
   are read. Keep a checked reading unless the restriction removes its auxiliary axioms. Automatic
   never turns the exponent of an unrestricted sum into a natural number. *)
restrictedStatements::usage = "restrictedStatements[statements, type, reader] makes the domains in an explicit function type available to the pattern reader."

restrictedStatements[statements_List, type_HoldComplete, reader_ : dischargedPattern] := With[
	{entries = Map[Function[statement, restrictedStatement[statement, type, reader]], restrictedParameters[statements, type, reader]]},
	If[entries =!= {} && TrueQ[Last[First[entries]]], {First[First[entries]]}, Map[First, entries]]
]

(* Keep the first rule alone only where its distinct plain arguments match the whole
   requested domain in order, and neither side can reject a match by a condition. *)
restrictedStatement::usage = "restrictedStatement[statement, type, reader] gives the restricted statement and whether it covers the requested argument types."

restrictedStatement[statement : HoldComplete[SetDelayed[Verbatim[HoldPattern][left_], body_]], type_, reader_ : dischargedPattern] := Replace[
	leftCallAndConditions[HoldComplete[left]], {
		{HoldComplete[head_Symbol[arguments__]], conditions_List} /; FreeQ[Attributes[head], Flat | Orderless] :> With[
			{parts = heldParts[HoldComplete[arguments]]},
			Replace[curriedParts[type, Length[parts]], {
				{domains_List, HoldComplete[Except[_Rule]]} :> With[
					{patterns = MapThread[reader, {parts, domains}]},
					{
						If[parts === patterns, statement, statementFromParts[HoldComplete[head], patterns, conditions, HoldComplete[body]]],
						conditions === {} && FreeQ[HoldComplete[body], _Condition | HoldPattern[head]] &&
							DuplicateFreeQ[Cases[parts, Verbatim[Pattern][name_Symbol, _] :> HoldComplete[name], Infinity]] &&
							And @@ MapThread[domainCoveredQ, {parts, domains}]
					}
				],
				_ -> {statement, False}
			}]
		],
		_ -> {statement, False}
	}
]
restrictedStatement[statement_, _, _ : dischargedPattern] := {statement, False}

(* A tighter natural lower bound can select the clause. It does
   not discharge the condition when reading the body. *)
lowerDomainQ::usage = "lowerDomainQ[bound, domain] tests whether a natural domain has a lower bound at least as large as bound."

lowerDomainQ[bound_Integer, HoldComplete[Subtype[Function[{Typed[u_Symbol, NonNegativeIntegers | Naturals]},
	(relation : Greater | GreaterEqual)[u_Symbol, k_Integer]]]]] :=
	bound >= 0 && k + If[relation === Greater, 1, 0] >= bound
lowerDomainQ[_, _] := False

domainCoveredQ::usage = "domainCoveredQ[pattern, domain] tests whether an argument pattern accepts every value of a specified domain."

domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, Verbatim[Blank][]]], HoldComplete[Integers | NonNegativeIntegers | Strings | {Integers}]] := True
domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]]], HoldComplete[Integers | NonNegativeIntegers]] := True
domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, Verbatim[Blank][List]]], HoldComplete[{_}]] := True
domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, Verbatim[Blank][String]]], HoldComplete[Strings]] := True
domainCoveredQ[HoldComplete[Verbatim[Condition][Verbatim[Pattern][name_Symbol, Verbatim[Blank][Integer]], GreaterEqual[name_Symbol, k_Integer]]],
	domain : HoldComplete[_Subtype]] /; lowerDomainQ[k, domain] := True
domainCoveredQ[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]], NonNegative]],
	HoldComplete[NonNegativeIntegers]] := True
domainCoveredQ[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][_Symbol, Verbatim[Blank][] | Verbatim[Blank][Integer]], Positive]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, NonNegativeIntegers]}, Greater[u_Symbol, 0]]]]] := True
domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, {Verbatim[BlankSequence][] | Verbatim[BlankSequence][Integer]}]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, {Integers}]}, Greater[Length[u_Symbol], 0]]]]] := True
(* NumericQ holds on the exact number domains. Only an explicit type can
   select one of those domains for a function that also accepts approximations. *)
domainCoveredQ[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][_Symbol, Verbatim[Blank][]], NumericQ]],
	HoldComplete[NonNegativeIntegers | Integers | Rationals]] := True
domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, {Verbatim[PatternTest][Verbatim[BlankNullSequence][], NumericQ]}]],
	HoldComplete[{Integers}]] := True
domainCoveredQ[HoldComplete[Verbatim[Pattern][_Symbol, {Verbatim[PatternTest][Verbatim[BlankSequence][], NumericQ]}]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, {Integers}]}, Greater[Length[u_Symbol], 0]]]]] := True
(* Test only held definitions, including the definition of a helper used as
   the element test. A name ending in Q says nothing about its domain. *)
integerEntryTestQ::usage = "integerEntryTestQ[test] recognizes predicates that hold on every exact integer without evaluating them."

integerEntryTestQ[HoldComplete[IntegerQ]] := True
integerEntryTestQ[test_] := rationalEntryTestQ[test]

rationalEntryTestQ::usage = "rationalEntryTestQ[test] recognizes predicates that hold on every rational number, including integers."

rationalEntryTestQ[HoldComplete[NumberQ | NumericQ]] := True
rationalEntryTestQ[HoldComplete[Function[MatchQ[Slot[1], Verbatim[Alternatives][Verbatim[Blank][Integer], Verbatim[Blank][Rational]]]]]] := True
rationalEntryTestQ[HoldComplete[test_Symbol]] := OwnValues[test] === {} && FreeQ[Attributes[test], Listable | Flat | Orderless] &&
	MatchQ[definitionStatements[test], {HoldComplete[SetDelayed[
		Verbatim[HoldPattern][test[Verbatim[Pattern][x_Symbol, Verbatim[Blank][]]]],
		TrueQ[And[UnsameQ[Head[x_Symbol], Complex], NumericQ[x_Symbol], Equal[Im[x_Symbol], 0]]] | TrueQ[Element[x_Symbol, Reals]]
	]]}]
rationalEntryTestQ[_] := False

integerVectorTestQ::usage = "integerVectorTestQ[test] recognizes a single clause testing for a vector whose entry test accepts integers."

integerVectorTestQ[HoldComplete[VectorQ]] := True
integerVectorTestQ[HoldComplete[test_Symbol]] := OwnValues[test] === {} && FreeQ[Attributes[test], Listable | Flat | Orderless] &&
	Replace[definitionStatements[test], {
		{HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][x_Symbol, Verbatim[Blank][]]]], VectorQ[x_Symbol, elementTest_]]]} :>
			integerEntryTestQ[HoldComplete[elementTest]],
		_ -> False
	}]
integerVectorTestQ[_] := False

(* The check concerns every entry, so the empty vector also meets it.
   A nonempty domain is still needed for a minimum or a maximum. *)
domainCoveredQ[HoldComplete[
	Verbatim[Condition][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol[v_Symbol]] |
	Verbatim[PatternTest][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol]
], HoldComplete[{Integers} | Subtype[Function[{Typed[u_Symbol, {Integers}]}, Greater[Length[u_Symbol], 0]]]]] :=
	integerVectorTestQ[HoldComplete[test]]

(* A named test of an integer can carry the same restriction as the
   domain the caller supplied. Inspect its definition without running
   it. Keep only comparisons and predicates of exact integers. *)
integerGuardForm::usage = "integerGuardForm[condition, name, argument] writes an integer condition with name replaced by argument, or gives None."

integerGuardForm[HoldComplete[And[clauses__]], name_, argument_] := With[
	{parts = Map[Function[clause, integerGuardForm[clause, name, argument]], heldParts[HoldComplete[clauses]]]},
	If[FreeQ[parts, None], heldConjunction[parts], None]
]
integerGuardForm[HoldComplete[LessEqual[lo_Integer, x_Symbol, hi_Integer]], name_, argument_] /; HoldComplete[x] === name :=
	integerGuardForm[HoldComplete[x >= lo && x <= hi], name, argument]
integerGuardForm[HoldComplete[(relation : Equal | SameQ | Unequal | UnsameQ | Less | LessEqual | Greater | GreaterEqual)[x_Symbol, k_Integer]],
	name_, HoldComplete[y_Symbol]] /; HoldComplete[x] === name && IntegerQ[Unevaluated[k]] :=
	ReplaceAll[HoldComplete[relation[y, k]], {SameQ -> Equal, UnsameQ -> Unequal}]
integerGuardForm[HoldComplete[(predicate : PrimeQ | EvenQ | OddQ | SquareFreeQ)[x_Symbol]], name_, HoldComplete[y_Symbol]] /;
	HoldComplete[x] === name := HoldComplete[predicate[y]]
integerGuardForm[_, _, _] := None

restrictedIntegerGuard::usage = "restrictedIntegerGuard[pattern, domain] gives a guarded integer blank when its test coincides with the predicate of the supplied subtype."

restrictedIntegerGuard[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][x_Symbol, Verbatim[Blank][Integer]], test_Symbol]], domain_] /;
	plainNumericHelperQ[HoldComplete[test]] :=
	Replace[definitionStatements[test], {
		{HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][variable_Symbol, Verbatim[Blank][Integer]]]], condition_]], ___} :>
			Replace[integerGuardForm[HoldComplete[condition], HoldComplete[variable], HoldComplete[x]], {
				HoldComplete[guard_] :> restrictedIntegerGuard[ReplaceAll[
					HoldComplete[conditionOf[patternOf[x, Blank[Integer]], guard]], {conditionOf -> Condition, patternOf -> Pattern}
				], domain],
				_ -> None
			}],
		_ -> None
	}]
restrictedIntegerGuard[HoldComplete[Verbatim[Condition][Verbatim[Pattern][x_Symbol, Verbatim[Blank][Integer]], condition_]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, Integers | NonNegativeIntegers | Naturals]}, requested_]]]] := With[
	{guard = integerGuardForm[HoldComplete[condition], HoldComplete[x], HoldComplete[x]]},
	If[MatchQ[guard, _HoldComplete] && guard === integerGuardForm[HoldComplete[requested], HoldComplete[u], HoldComplete[x]],
		ReplaceAll[HoldComplete[patternOf[x, Blank[Integer]]], patternOf -> Pattern],
		None
	]
]
restrictedIntegerGuard[_, _] := None

domainCoveredQ[pattern : HoldComplete[_Condition | _PatternTest], domain : HoldComplete[_Subtype]] /;
	MatchQ[restrictedIntegerGuard[pattern, domain], _HoldComplete] := True

(* A rational argument is numeric and real. Inspect both
   predicates, including the comparison that sets the boundary. *)
nonnegativeRealTestQ::usage = "nonnegativeRealTestQ[test] checks for a pair of definitions for a nonnegative real argument."

nonnegativeRealTestQ[held : HoldComplete[test_Symbol]] := plainNumericHelperQ[held] && MatchQ[definitionStatements[test], {
	HoldComplete[SetDelayed[Verbatim[HoldPattern][test[Verbatim[Pattern][n_Symbol, Verbatim[Blank][]]]],
		And[real_Symbol[n_Symbol], GreaterEqual[n_Symbol, 0]]]] /;
		plainNumericHelperQ[HoldComplete[real]] && MatchQ[definitionStatements[real], {
			HoldComplete[SetDelayed[Verbatim[HoldPattern][real[Verbatim[Pattern][z_Symbol, Verbatim[Blank][]]]],
				And[NumericQ[z_Symbol], Equal[Im[z_Symbol], 0]]]]
		}]
	}]
nonnegativeRealTestQ[_] := False

domainCoveredQ[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][_Symbol, Verbatim[Blank][]], test_Symbol]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, Rationals]}, GreaterEqual[u_Symbol, 0]]]]] :=
	nonnegativeRealTestQ[HoldComplete[test]]

domainCoveredQ[_, _] := False

restrictedPattern::usage = "restrictedPattern[pattern, domain] restricts a named pattern to an explicitly supplied number or list type."

restrictedPattern[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, Verbatim[Blank][]], NumericQ]],
	domain : HoldComplete[NonNegativeIntegers | Integers | Rationals]] := With[
	{head = If[domain === HoldComplete[Rationals], Rational, Integer]},
	restrictedPattern[ReplaceAll[HoldComplete[patternOf[name, Blank[head]]], patternOf -> Pattern], domain]
]
restrictedPattern[HoldComplete[Verbatim[Pattern][name_Symbol, {Verbatim[PatternTest][Verbatim[BlankNullSequence][], NumericQ]}]],
	HoldComplete[{Integers}]] :=
	ReplaceAll[HoldComplete[patternOf[name, {BlankNullSequence[Integer]}]], patternOf -> Pattern]
restrictedPattern[HoldComplete[Verbatim[Pattern][name_Symbol, {Verbatim[PatternTest][Verbatim[BlankSequence][], NumericQ]}]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, {Integers}]}, Greater[Length[u_Symbol], 0]]]]] :=
	ReplaceAll[HoldComplete[patternOf[name, {BlankSequence[Integer]}]], patternOf -> Pattern]
restrictedPattern[HoldComplete[Verbatim[Pattern][name_Symbol, {Verbatim[BlankSequence][]}]],
	HoldComplete[Subtype[Function[{Typed[u_Symbol, {Integers}]}, Greater[Length[u_Symbol], 0]]]]] :=
	ReplaceAll[HoldComplete[patternOf[name, {BlankSequence[Integer]}]], patternOf -> Pattern]
restrictedPattern[HoldComplete[Verbatim[Pattern][name_Symbol, Verbatim[Blank][] | Verbatim[Blank][Integer]] |
	Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, Verbatim[Blank][]], NonNegative]], HoldComplete[NonNegativeIntegers]] :=
	ReplaceAll[HoldComplete[PatternTest[patternOf[name, Blank[Integer]], NonNegative]], patternOf -> Pattern]
restrictedPattern[HoldComplete[Verbatim[Pattern][name_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]]], HoldComplete[{Integers}]] :=
	ReplaceAll[HoldComplete[patternOf[name, {BlankNullSequence[Integer]}]], patternOf -> Pattern]
(* On a caller-supplied integer domain, a guard excluding only incompatible
   heads always succeeds. Test the held pattern, never the evaluator. *)
restrictedPattern[HoldComplete[Verbatim[Condition][Verbatim[Pattern][name_Symbol, Verbatim[Blank][]],
	Not[MatchQ[name_Symbol, excluded_]]]], domain : HoldComplete[Integers | NonNegativeIntegers]] /;
	excludesIntegersQ[HoldComplete[excluded]] :=
	Replace[ReplaceAll[HoldComplete[patternOf[name, Blank[Integer]]], patternOf -> Pattern],
		pattern_HoldComplete :> restrictedPattern[pattern, domain]]

excludesIntegersQ::usage = "excludesIntegersQ[pattern] tests whether a blank or each of its alternatives requires a head other than Integer."

excludesIntegersQ[HoldComplete[Verbatim[Blank][Real | Complex | Rational | String | List | Symbol]]] := True
excludesIntegersQ[HoldComplete[Verbatim[Alternatives][patterns__]]] := AllTrue[heldParts[HoldComplete[patterns]], excludesIntegersQ]
excludesIntegersQ[_] := False

restrictedPattern[pattern : HoldComplete[
	Verbatim[Condition][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol[v_Symbol]] |
	Verbatim[PatternTest][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol]
], domain : HoldComplete[{Integers}]] /; domainCoveredQ[pattern, domain] :=
	ReplaceAll[HoldComplete[patternOf[v, {BlankNullSequence[Integer]}]], patternOf -> Pattern]

restrictedPattern[pattern : HoldComplete[
	Verbatim[Condition][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol[v_Symbol]] |
	Verbatim[PatternTest][Verbatim[Pattern][v_Symbol, Verbatim[Blank][] | Verbatim[Blank][List]], test_Symbol]
], domain : HoldComplete[Subtype[Function[{Typed[u_Symbol, {Integers}]}, Greater[Length[u_Symbol], 0]]]]] /; domainCoveredQ[pattern, domain] :=
	ReplaceAll[HoldComplete[patternOf[v, {BlankSequence[Integer]}]], patternOf -> Pattern]

restrictedPattern[HoldComplete[Verbatim[Pattern][name_Symbol, Verbatim[Blank][]]], HoldComplete[Integers]] :=
	ReplaceAll[HoldComplete[patternOf[name, Blank[Integer]]], patternOf -> Pattern]

restrictedPattern[HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, Verbatim[Blank][]], Positive]],
	HoldComplete[Subtype[Function[{Typed[x_Symbol, NonNegativeIntegers]}, Greater[x_Symbol, 0] | GreaterEqual[x_Symbol, 1]]]]] :=
	ReplaceAll[HoldComplete[PatternTest[patternOf[name, Blank[Integer]], Positive]], patternOf -> Pattern]

(* A supplied natural type selects the finite counts in the alternative
   with Infinity. An unbounded iteration has no such interpretation. *)
restrictedPattern[HoldComplete[Verbatim[Pattern][k_Symbol, Verbatim[Alternatives][
	Verbatim[PatternTest][Verbatim[Blank][Integer], NonNegative], Infinity | DirectedInfinity[1]
]]], HoldComplete[NonNegativeIntegers]] :=
	ReplaceAll[HoldComplete[PatternTest[patternOf[k, Blank[Integer]], NonNegative]], patternOf -> Pattern]

dischargedPattern::usage = "dischargedPattern[pattern, domain] restricts a pattern, dropping an integer guard only when the domain has that same predicate."

dischargedPattern[pattern : HoldComplete[_Condition | _PatternTest], domain : HoldComplete[_Subtype]] :=
	With[{result = restrictedIntegerGuard[pattern, domain]}, result /; MatchQ[result, _HoldComplete]]
dischargedPattern[pattern_, domain_] := restrictedPattern[pattern, domain]

restrictedPattern[pattern : HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][x_Symbol, Verbatim[Blank][]], _Symbol]],
	domain : HoldComplete[Subtype[Function[{Typed[u_Symbol, Rationals]}, GreaterEqual[u_Symbol, 0]]]]] /; domainCoveredQ[pattern, domain] :=
	ReplaceAll[HoldComplete[patternOf[x, Blank[Rational]]], patternOf -> Pattern]

restrictedPattern[pattern_, _] := pattern

(* A single clause ending in optional named blanks with literal integer defaults. The compiler otherwise
   sends the whole match back to the evaluator. At a fixed arity keep the supplied patterns and substitute
   only the omitted defaults, in the guards as well as the body. A literal default alone says nothing about
   the domain of a supplied argument. Keep the arity diagnostic for a wholly unrestricted call.
   Leave overlapping clauses, sequences, reordered arguments and defaults computed by code to the compiler. *)
fixedOptionalArguments::usage = "fixedOptionalArguments[statements, arity, type] gives the fixed form of one definition with trailing integer defaults where it is unambiguous."
fixedOptionalArguments[statements : {HoldComplete[SetDelayed[Verbatim[HoldPattern][left_], body_]]}, arity_, type_] /; ! FreeQ[HoldComplete[left], _Optional] :=
	Replace[leftCallAndConditions[HoldComplete[left]], {
		{HoldComplete[head_Symbol[arguments___]], conditions_List} /; FreeQ[Attributes[head], Flat | Orderless] :> With[
			{parts = heldParts[HoldComplete[arguments]]},
			{required = LengthWhile[parts, FreeQ[#, _Optional] &], count = Replace[arity, Automatic :> Length[parts]]},
			If[ required <= count <= Length[parts] &&
				(arity =!= Automatic || type =!= None || conditions =!= {} || ! AllTrue[parts, MatchQ[HoldComplete[
					Verbatim[Pattern][_Symbol, Verbatim[Blank][]] |
					Verbatim[Optional][Verbatim[Pattern][_Symbol, Verbatim[Blank][]], _Integer]
				]]]) &&
				FreeQ[parts, _BlankSequence | _BlankNullSequence | _Repeated | _RepeatedNull | _OptionsPattern | _PatternSequence | _OrderlessPatternSequence] &&
				DuplicateFreeQ[Cases[parts, Verbatim[Pattern][name_Symbol, _] :> HoldComplete[name], Infinity]] &&
				AllTrue[Drop[parts, required], MatchQ[HoldComplete[Verbatim[Optional][
					Verbatim[Pattern][_Symbol, Verbatim[Blank][] | Verbatim[Blank][Integer]], _Integer
				]]]],
				Replace[withIntegerDefaults[HoldComplete[head], Take[parts, count], Drop[parts, count], conditions, HoldComplete[body]], None -> statements],
				statements
			]
		],
		_ :> statements
	}]
fixedOptionalArguments[statements_List, _, _] := statements

withIntegerDefaults::usage = "withIntegerDefaults[head, given, omitted, conditions, body] fills omitted integer arguments unless the statement binds one of their names again."
withIntegerDefaults[head_HoldComplete, given_List, omitted_List, conditions_List, body_HoldComplete] := With[
	{
		patterns = Replace[given, HoldComplete[Verbatim[Optional][pattern_, _]] :> HoldComplete[pattern], {1}],
		names = Cases[omitted, Verbatim[Pattern][name_Symbol, _] :> HoldComplete[name], Infinity],
		defaults = Cases[omitted, HoldComplete[Verbatim[Optional][Verbatim[Pattern][name_Symbol, _], value_Integer]] :> (HoldPattern[name] :> value)]
	},
	{statement = statementFromParts[head, patterns, conditions, body]},
	If[ names === {} || Intersection[names, Join[
			{head}, reboundNames[statement], Cases[statement, Verbatim[Pattern][name_Symbol, _] :> HoldComplete[name], Infinity]
		]] === {},
		{ReplaceAll[statement, defaults]},
		None
	]
]

(* An explicit arity selects fixed match programs and any ordinary catch-all. Automatic selects the longest form
   only where each shorter form passes its own positions unchanged and supplies literal defaults. *)
definitionsAtArity::usage = "definitionsAtArity[held, definitions, arity] selects the applicable compiler definitions for a fixed or inferred arity."

definitionsAtArity[held_HoldComplete, definitions_List, arity_Integer] := With[
	{arities = Map[Function[definition, FirstCase[definitionArities[{definition}], _Integer, None]], definitions]},
	If[ ! MemberQ[arities, arity],
		arityFailure[held, definitions, arity]
	];
	Which[
		AllTrue[Pick[definitions, arities, None], catchAllQ],
			Pick[definitions, Map[Function[count, count === arity || count === None], arities]],
		(* Inside a call, the sole fixed arity agrees with the caller. Keep the whole program as
		   Automatic does, including any variable patterns and their reason for an opaque helper.
		   An explicit choice by the user still requires a selection of unambiguous clauses. *)
		Length[$formalizing] > 1 && DeleteCases[Union[arities], None] === {arity},
			definitions,
		True,
			kernelFailure["AmbiguousArity", "`1` has a variable-arity pattern that can affect the requested reading.", {HoldForm @@ held}]
	]
]
definitionsAtArity[held_HoldComplete, definitions_List, Automatic] := With[
	{arities = definitionArities[definitions]},
	If[ Length[arities] < 2,
		definitions,
		With[{largest = Last[arities]},
			If[ AllTrue[definitions, Function[definition,
					catchAllQ[definition] || definitionArities[{definition}] === {largest} || defaultForwardingQ[held, definition, largest]
				]],
				definitionsAtArity[held, definitions, largest],
				definitions
			]
		]
	]
]

(* List only counts the user can actually select. A variable pattern beside
   the fixed clauses can affect them, unless it is an ordinary catch-all. *)
arityFailure::usage = "arityFailure[name, definitions, arity] reports the fixed argument counts selectable with the Arity option."

arityFailure[held_, definitions_List, arity_] := With[
	{choices = If[AllTrue[definitions, Function[definition, catchAllQ[definition] || definitionArities[{definition}] =!= {}]],
		definitionArities[definitions], {}]},
	{message = Which[
		arity === Automatic && choices =!= {},
			"The fixed argument counts of `1` are `2`. Select one with \"Arity\" or give a function type with \"Type\".",
		arity === Automatic,
			"The definitions of `1` have no single argument count. Read the patterns with \"Meaning\" -> \"Rules\" or give a function type with \"Type\".",
		choices =!= {},
			"`1` has no fixed definition of arity `3`. Select one of `2` with \"Arity\".",
		True,
			"`1` has no fixed definition of arity `3`. Read the patterns with \"Meaning\" -> \"Rules\"."
	]},
	throwFailure[Failure[If[arity === Automatic, "Unformalizable", "NoFixedArity"], <|
		"MessageTemplate" -> messageTemplate[message], "MessageParameters" -> {HoldForm @@ held, choices, arity},
		"FixedArities" -> choices
	|>]]
]

(* The shorter definition's only action is to call the same symbol at the full arity with its parameters in order. *)
defaultForwardingQ::usage = "defaultForwardingQ[held, definition, arity] tests whether a shorter definition forwards with literal default arguments."

defaultForwardingQ[held_HoldComplete, definition_, arity_Integer] := Replace[
	definitionArities[{definition}],
	{
		{count_Integer /; count < arity} :> With[
			{callee = fullName @@ held, named = KeySort[Association[Cases[
				definitionInstructions[definition], coreForm["Bind"][_String, local_String, {position_Integer}] :> (position -> local)
			]]]},
			And[
				Keys[named] === Range[count],
				Replace[levelStripped[definitionBody[definition]], {
					(coreForm["Call"] | coreForm["Continue"])[callee, arguments_List] :> With[{parts = Replace[Map[levelStripped, arguments],
						coreForm["Evaluated"][local : coreForm["Local"][_String]] :> local, {1}]},
						Length[parts] === arity &&
							DeleteCases[parts, coreForm["Constant"][_Integer | _Rational | _String]] === Map[coreForm["Local"], Values[named]]
					],
					_ -> False
				}]
			]
		],
		_ -> False
	}
]

(* At the shorter arity f[n_] := f[n, 10] is an application of the full definition, not recursion
   on n. Apply the checked function itself, so the two arities need no second name in the environment.
   Both the short form's binders and every literal default must check against the full definition. *)
forwardedReading::usage = "forwardedReading[environment, name, type, definitions, selected, arity] reads a shorter call that supplies literal defaults to a longer definition."
forwardedReading[environment_, held_, type_, definitions_List, selected_List, arity_Integer] := With[
	{rules = DeleteCases[selected, _?catchAllQ], longest = Last[definitionArities[definitions], 0]},
	If[ arity < longest && Length[rules] === 1 && defaultForwardingQ[held, First[rules], longest],
		catchKernelFailure[Catch[
			With[{clause = withGuardedTypes[clauseParts[definitionInstructions[First[rules]]]]},
				If[ clause["Guard"] === None,
					Replace[branchingProgram[environment, held, None, definitionsAtArity[held, definitions, longest]], {
						{helpers___, TypeTheoryDefinition[_, function : Function[{parameters__}, _]]} /; Length[HoldComplete[parameters]] === longest :>
							With[{value = forwardedValue[clause, levelStripped[definitionBody[First[rules]]], HoldComplete[function], heldParts[HoldComplete[parameters]]]},
								With[{declarations = {helpers, definitionOf[held, value, type]}},
									If[Head[Quiet[TypeTheoryEnvironment[environment, declarations]]] === TypeTheoryEnvironment, declarations, None]
								]
							],
						_ -> None
					}],
					None
				]
			],
			untranslatable
		]],
		None
	]
]
forwardedReading[_, _, _, _, _, _] := None

forwardedValue::usage = "forwardedValue[clause, call, function, parameters] applies a checked function to the clause's variables and literal defaults."
forwardedValue[clause_, (coreForm["Call"] | coreForm["Continue"])[_, arguments_List], function_HoldComplete, parameters_List] := With[
	{binders = subtypeBinders[chainBinders[{clause}], clause]},
	{locals = clauseLocals[clause, binders], symbols = AssociationThread[Values[clause["Locals"]], Lookup[binders, "Symbol"]]},
	{values = MapThread[Function[{argument, parameter},
		translatedCore[levelStripped[argument], If[MatchQ[parameter, HoldComplete[Typed[_, _Subtype]]], symbols, locals]]
	], {arguments, parameters}]},
	Replace[Join @@ Prepend[values, function], HoldComplete[body_, supplied___] :> functionOfBinders[binders][HoldComplete[body[supplied]]]]
]

(* the values of the loops with a condition read in the definitions being formalized, by the names of their recursions *)
$loopValues = <||>

SetAttributes[fullName, HoldAllComplete]
fullName[symbol_Symbol] := Context[Unevaluated[symbol]] <> SymbolName[Unevaluated[symbol]]

(* The declarations read; where they end in an axiom and the definitions call the symbol, the reading through fuel,
   where it applies *)
formalizeProgram[environment_, held_, type_, definitions_List] := With[{read = branchingProgram[environment, held, type, definitions]},
	If[ MatchQ[read, {___, _TypeTheoryAxiom}] && TrueQ[$fuelReadings] && ! FreeQ[definitions, (coreForm["Call"] | coreForm["Continue"])[fullName @@ held, _]],
		Replace[fuelDeclarations[environment, held, type], {declarations : {___, _TypeTheoryDefinition} :> declarations, _ :> read}],
		read
	]
]

(* The declarations read, Max, Min and Abs as the Ifs they choose by; where that reading is an axiom, as Abs[x] of an
   expression x, which has no order, the reading with the calls as they are, where that is a definition, as Abs of an
   expression is the signatures' *)
branchingProgram[environment_, held_, type_, definitions_List] := With[{read = formalizeProgramOnce[environment, held, type, definitions]},
	If[ TrueQ[$branchingCallsAsCases] && MatchQ[read, {___, _TypeTheoryAxiom}] && ! FreeQ[definitions, coreForm["Call"]["System`Max" | "System`Min" | "System`Abs", _]],
		Replace[
			Block[{$branchingCallsAsCases = False}, formalizeProgramOnce[environment, held, type, definitions]],
			{called : {___, _TypeTheoryDefinition} :> called, _ :> read}
		],
		read
	]
]

(* whether Max, Min and Abs are read as the Ifs they choose by *)
$branchingCallsAsCases = True

(* A final constant Boolean clause covers integer inputs outside a guard and
   rational inputs outside the integers. With an explicit domain read
   the integer clause as a whole, keeping its guard. The ordinary
   reading can continue to use a subtype for a positive argument. *)
integerPredicateTranslation::usage = "integerPredicateTranslation[type, definitions] gives the guarded integer predicate and its requested domains, or None."

integerPredicateTranslation[type_HoldComplete, definitions : {clause_, otherwise_}] /;
	catchAllQ[otherwise] && MatchQ[definitionBody[otherwise], coreForm["Global"]["System`False" | "System`True"]] &&
	! recurringDefinitionsQ[definitions] := With[
	{default = If[definitionBody[otherwise] === coreForm["Global"]["System`True"], HoldComplete[True], HoldComplete[False]]},
	Replace[chainTranslation[{clause}, default], {
		{"Values", {value : HoldComplete[Function[{binders : Typed[_Symbol, Integers | NonNegativeIntegers] ..}, _]]}, calls_List} :>
			Replace[curriedParts[type, Length[HoldComplete[binders]]], {
				{domains : {HoldComplete[NonNegativeIntegers | Naturals | Integers | Rationals] ..}, HoldComplete[TypeUniverse[0]]} :>
					If[And @@ Map[Function[position,
						MemberQ[definitionInstructions[clause], coreForm["HeadIs"][{position}, "System`Integer"]]
					], Range[Length[domains]]],
						{"IntegerPredicate", domains, value, calls, default},
						None
					],
				_ -> None
			}],
		_ -> None
	}]
]
integerPredicateTranslation[_, _] := None

(* On the rationals a reduced denominator of one is exactly the
   integer pattern. Projecting an integer to its natural part is
   justified on the branch that tests it is nonnegative. *)
integerPredicateArgument::usage = "integerPredicateArgument[binder, domain] gives the outer parameter, the integer argument and the tests on the parameter."

integerPredicateArgument[HoldComplete[Typed[x_, original_]], HoldComplete[domain_]] := With[
	{integer = If[domain === Rationals, HoldComplete[Numerator[x]], HoldComplete[x]],
		check = If[domain === Rationals, {HoldComplete[Denominator[x] == 1]}, {}]},
	Replace[integer, HoldComplete[n_] :> If[
		original === NonNegativeIntegers && MemberQ[{Integers, Rationals}, domain],
		{HoldComplete[Typed[x, domain]], HoldComplete["integerNormalPair"[n]["first"]], Append[check, HoldComplete[n >= 0]]},
		{HoldComplete[Typed[x, domain]], integer, check}
	]]
]

integerPredicateValue::usage = "integerPredicateValue[value, domains, default] applies an integer predicate at explicitly requested numerical domains."

integerPredicateValue[HoldComplete[function : Function[{binders__}, _]], domains_List, default_] := With[
	{arguments = MapThread[integerPredicateArgument, {heldParts[HoldComplete[binders]], domains}]},
	Replace[Transpose[arguments], {parameters_, inputs_, checks_} :>
		Replace[{Join @@ parameters, Join @@ inputs}, {HoldComplete[outer__], HoldComplete[inner__]} :>
			Replace[Switch[{Catenate[checks], default},
				{{}, _}, HoldComplete[function[inner]],
				{_, HoldComplete[False]}, heldConjunction[Append[Catenate[checks], HoldComplete[function[inner]]]],
				_, Replace[heldConjunction[Catenate[checks]], HoldComplete[guard_] :> HoldComplete[Implies[guard, function[inner]]]]
			], HoldComplete[body_] :> HoldComplete[Function[{outer}, body]]]
		]
	]
]

(* A computed list can now supply the element type to the general
   MemberQ declaration. That does not restrict a blank in the second
   argument. It can still stand for a pattern or a noninteger. *)
unrestrictedEntryReason::usage = "unrestrictedEntryReason[value] gives the reason a membership check cannot use an unrestricted argument as an entry in a numerical list, or None."

unrestrictedEntryReason[HoldComplete[Function[{binders__}, MemberQ[list_, entry_]]]] /;
	AnyTrue[Cases[HoldComplete[binders], name_Symbol :> HoldPattern[name], {1}],
		Function[name, ! FreeQ[HoldComplete[entry], name]]] := Replace[HoldComplete[list], {
	HoldComplete[name_Symbol] /; ! FreeQ[HoldComplete[binders], HoldPattern[Typed[name, {Integers}]]] :>
		notRead["Pattern", "The second argument of MemberQ can be a pattern. To test an integer value, give that argument an integer pattern or specify the type."],
	HoldComplete[helper_Symbol[modulus_Symbol]] /;
		MemberQ[HoldComplete[binders], HoldPattern[modulus]] && residueListQ[HoldComplete[helper]] :>
		notRead["Type", "The modulus of the residue list needs a positive integer type. Give it a pattern such as m_Integer?Positive."],
	HoldComplete[helper_Symbol[_]] /; residueListQ[HoldComplete[helper]] :>
		notRead["Type", "The entry tested for membership in a residue list needs a type. Specify a natural entry or the remainder of an integer."],
	_ -> None
}]
unrestrictedEntryReason[_] := None

formalizeProgramOnce[environment_, held_, type_, definitions_List] := Replace[
	Replace[integerPredicateTranslation[type, definitions], None :> translatedDefinitions[held, definitions]], {
	{"IntegerPredicate", domains_List, value_, calls_List, default_} :> candidateDeclarations[
		environment, held, type, definitions, calls,
		Function[extended, Map[Function[reading, integerPredicateValue[reading, domains, default]], valueCandidates[extended, None, {value}]]]
	],
	{"Values", values_List, calls_List} :> With[{
		reason = If[type === None && MemberQ[calls, HoldComplete[MemberQ]],
			SelectFirst[Map[unrestrictedEntryReason, values], Function[problem, problem =!= None], None],
			None
		]
	},
		If[reason === None,
			candidateDeclarations[
				environment, held, type, definitions, calls,
				Function[extended, valueCandidates[extended, type, values]],
				Function[{extended, candidates}, valuesTypeReason[extended, held, type, values, candidates]]
			],
			fallbackDeclarations[environment, held, type, definitions, reason]
		]
	],
	{"NaturalRecursion", parts_Association, calls_List} :>
		candidateDeclarations[environment, held, type, definitions, calls, Function[extended, naturalRecursionCandidates[extended, type, parts]]],
	{"PreviousValuesRecursion", parts_Association, calls_List} :>
		candidateDeclarations[environment, held, type, definitions, calls, Function[extended, previousValuesCandidates[extended, type, parts]]],
	{"ListRecursion", parts_Association, calls_List} :>
		candidateDeclarations[environment, held, type, definitions, calls, Function[extended, listRecursionCandidates[extended, type, parts]]],
	reason_notRead :> fallbackDeclarations[environment, held, type, definitions, reason],
	_ :> fallbackDeclarations[environment, held, type, definitions, notRead["Definitions", "Its definitions are not read."]]
}]

(* the declarations the calls need, then the definition of the first candidate value that checks; the fallback where
   none does, with the reason reasonOf gives of the environment and the candidates, the failure of the first unless
   another is given (typeReason) *)
candidateDeclarations[environment_, held_, type_, definitions_, calls_, candidatesOf_] :=
	candidateDeclarations[environment, held, type, definitions, calls, candidatesOf, Function[{extended, candidates}, typeReason[extended, held, type, candidates]]]
candidateDeclarations[environment_, held_, type_, definitions_, calls_, candidatesOf_, reasonOf_] := Replace[calledDeclarations[environment, held, calls, definitions], {
	declarations_List :> With[{extended = TypeTheoryEnvironment[environment, declarations]},
		With[{candidates = candidatesOf[extended]},
			Replace[
				SelectFirst[candidates, Function[value, ! FailureQ[Quiet[TypeTheoryEnvironment[extended, {definitionOf[held, value, type]}]]]], None],
				{
					None :> fallbackDeclarations[environment, held, type, definitions, reasonOf[extended, candidates]],
					value_ :> Append[declarations, definitionOf[held, value, type]]
				}
			]
		]
	],
	reason_notRead :> fallbackDeclarations[environment, held, type, definitions, reason]
}]

(* why no candidate value is a definition: the failure of the first, or that there is none *)
typeReason[_, _, _, {}] := notRead["Type", "No value read from its definitions has a type."]
typeReason[environment_, held_, type_, {value_, ___}] := notRead["Type", Replace[
	Quiet[TypeTheoryEnvironment[environment, {definitionOf[held, value, type]}]],
	{failure_Failure :> failureSentence[failure], _ -> "The value read from its definitions does not type."}
]]

(* An explicit narrower domain can supply the type of an integer
   parameter. Forgetting the integer head at a rational parameter
   would apply the body to arguments for which its pattern fails. *)
integerHeadWidenedQ::usage = "integerHeadWidenedQ[value, type] tests whether an integer parameter would be used at a rational domain."

integerHeadWidenedQ[HoldComplete[Function[{binders___}, _]], type_HoldComplete] :=
	Replace[curriedParts[type, Length[HoldComplete[binders]]], {
		{domains_List, _} :> ! FreeQ[Transpose[{heldParts[HoldComplete[binders]], domains}],
			{HoldComplete[Typed[_, Integers]], HoldComplete[Rationals | Subtype[Function[{Typed[_, Rationals]}, _]]]}],
		_ -> False
	}]
integerHeadWidenedQ[_, _] := False

(* A guarded body projects the argument by the name of its predicate
   variable. Keep that name when restricting the same lower bound to
   the smaller domain the caller supplied. *)
narrowerBinder::usage = "narrowerBinder[binder, domain] restricts a lower bound on a natural argument to a tighter one in the stated type."

narrowerBinder[HoldComplete[Typed[name_Symbol, Subtype[Function[{Typed[v_Symbol, NonNegativeIntegers]}, GreaterEqual[v_Symbol, k_Integer]]]]],
	domain : HoldComplete[Subtype[Function[{Typed[u_Symbol, NonNegativeIntegers | Naturals]}, (relation : Greater | GreaterEqual)[u_Symbol, n_Integer]]]]] /;
	lowerDomainQ[k, domain] := HoldComplete[Typed[name, Subtype[Function[{Typed[v, NonNegativeIntegers]}, relation[v, n]]]]]
narrowerBinder[binder_, _] := binder

narrowerValue::usage = "narrowerValue[value, type] gives a guarded function with the lower bounds from a more restrictive type."

narrowerValue[value : HoldComplete[Function[{binders__}, body_]], type_HoldComplete] /; ! FreeQ[HoldComplete[binders], _Subtype] :=
	Replace[curriedParts[type, Length[HoldComplete[binders]]], {
		{domains_List, _} :> Replace[Join @@ MapThread[narrowerBinder, {heldParts[HoldComplete[binders]], domains}],
			HoldComplete[parameters__] :> HoldComplete[Function[{parameters}, body]]],
		_ -> value
	}]
narrowerValue[value_, _] := value

(* the candidates of the values read: each value; where a type is given, the value without the types the heads of its
   patterns give its arguments (withoutHeadTypes), which the type decides instead; the value with its elements of a
   subtype passed as the binders (subtypeArgumentsPassed); and the value with its integers passed as their natural parts
   where a condition makes them natural numbers (guardedArgumentsPassed). Without a type, an argument of x_Integer
   stays an integer, so that a body that takes it as a natural number, as PrimeQ[x] does, makes no definition of the
   natural numbers alone for a function Wolfram calls with any integer, and the reason says how to write one
   (valuesTypeReason) *)
valueCandidates[environment_, type_, values_List] := DeleteDuplicates[Catenate[Map[
	Function[value, With[{passed = subtypeArgumentsPassed[environment, value]}, {
		value,
		narrowerValue[value, type],
		If[type === None || integerHeadWidenedQ[value, type], Nothing, withoutHeadTypes[value]],
		passed,
		guardedArgumentsPassed[environment, value],
		If[passed === value, Nothing, guardedArgumentsPassed[environment, passed]],
		stepArgumentsPassed[environment, passed]
	}]],
	values
]]]

(* the value with each argument of the integers that the conditions around a call bound below by a natural number passed
   as its natural part, "integerNormalPair"[x][[1]], the first of its normal pair, which is x where x >= 0, where the
   callee's parameter there is a natural number. A predicate of the integers that holds only of natural numbers, as
   n >= 0 && IntegerQ[Sqrt[n]], p > 2 && PrimeQ[p] or If[q > 1, PrimePowerQ[q], False], is then read over the integers,
   its condition deciding it where the natural part is not the integer. An argument that a construct in the body binds
   again keeps its name there, so it is not guarded *)
guardedArgumentsPassed[environment_, value : HoldComplete[Function[{binders___}, body_]]] := With[
	{
		integerSymbols = Join[
			Complement[
				Cases[HoldComplete[binders], HoldPattern[Typed[symbol_Symbol, Integers]] :> HoldComplete[symbol]],
				reboundNames[HoldComplete[body]]
			],
			guardedCalls[environment, HoldComplete[body]]
		]
	},
	If[ integerSymbols === {} || ! constantDeclaredQ[environment, HoldComplete["integerNormalPair"]],
		value,
		Replace[guardedBody[environment, HoldComplete[body], integerSymbols, {{}, {}}], HoldComplete[guarded_] :> HoldComplete[Function[{binders}, guarded]]]
	]
]
guardedArgumentsPassed[_, value_] := value

(* Restrict a range by its literal lower bound inside the predicate.
   Keep the two inequalities intact so the bounded decision still
   recognizes the iterator, even where an upper limit can be negative. *)
guardedRange::usage = "guardedRange[environment, quantifier, iterator, lower, upper, body, symbols, bounds] reads the predicate using the facts about the local iterator."

guardedRange[environment_, quantifier_, variable : HoldComplete[index_], lower : HoldComplete[start_], upper : HoldComplete[stop_], predicate_, symbols_, bounds_] := With[
	{outer = Map[Function[entries, Select[entries, FreeQ[#, HoldPattern[index]] &]], bounds], local = Union[symbols, {variable}]},
	rangeProposition[
		quantifier, variable, HoldComplete[Integers],
		guardedBody[environment, lower, symbols, outer], guardedBody[environment, upper, symbols, outer],
		guardedBody[environment, predicate, local, argumentBounds[HoldComplete[start <= index], local, outer]]
	]
]

guardedBody[environment_, HoldComplete[ForAll[{Typed[index_Symbol, Integers]}, Implies[lower_ <= index_Symbol && index_Symbol <= upper_, body_]]], symbols_List, bounds_List] /;
	FreeQ[HoldComplete[lower, upper], HoldPattern[index]] && ! MemberQ[reboundNames[HoldComplete[body]], HoldComplete[index]] :=
	guardedRange[environment, AllTrue, HoldComplete[index], HoldComplete[lower], HoldComplete[upper], HoldComplete[body], symbols, bounds]

guardedBody[environment_, HoldComplete[Exists[{Typed[index_Symbol, Integers]}, lower_ <= index_Symbol && index_Symbol <= upper_ && body_]], symbols_List, bounds_List] /;
	FreeQ[HoldComplete[lower, upper], HoldPattern[index]] && ! MemberQ[reboundNames[HoldComplete[body]], HoldComplete[index]] :=
	guardedRange[environment, AnyTrue, HoldComplete[index], HoldComplete[lower], HoldComplete[upper], HoldComplete[body], symbols, bounds]

(* Each branch can use the bounds its condition implies. A later conjunct can
   use the earlier ones, a later disjunct their negations. Keep nonnegative
   arguments and strictly positive ones separate. *)
guardedBody[environment_, HoldComplete[If[condition_, then_, else_]], symbols_List, bounds_List] := Replace[
	{
		guardedBody[environment, HoldComplete[condition], symbols, bounds],
		guardedBody[environment, HoldComplete[then], symbols, argumentBounds[HoldComplete[condition], symbols, bounds]],
		guardedBody[environment, HoldComplete[else], symbols, argumentBounds[HoldComplete[Not[condition]], symbols, bounds]]
	},
	{HoldComplete[test_], HoldComplete[yes_], HoldComplete[no_]} :> HoldComplete[If[test, yes, no]]
]
guardedBody[environment_, HoldComplete[(junction : And | Or)[parts__]], symbols_List, bounds_List] := Replace[
	Join @@ First[Fold[
		Function[{state, part}, {
			Append[First[state], guardedBody[environment, part, symbols, Last[state]]],
			argumentBounds[If[junction === And, part, negatedCondition[part]], symbols, Last[state]]
		}],
		{{}, bounds},
		heldParts[HoldComplete[parts]]
	]],
	HoldComplete[guarded___] :> HoldComplete[junction[guarded]]
]
guardedBody[environment_, HoldComplete[callee_[arguments___]], symbols_List, bounds_List] := Replace[
	Join @@ Prepend[
		naturalPartsPassed[
			environment,
			HoldComplete[callee],
			Map[Function[argument, guardedBody[environment, argument, symbols, bounds]], heldParts[HoldComplete[arguments]]],
			bounds
		],
		HoldComplete[callee]
	],
	HoldComplete[function_, parts___] :> HoldComplete[function[parts]]
]
guardedBody[_, held_HoldComplete, _, _] := held

(* the integers bounded below by a natural number where the condition holds, as n >= 0 and
   p > 2 do, of bounds that hold of integers, so not x != 0, which conditionBounds takes as x >= 1 of a natural x *)
naturalUnder[condition_HoldComplete, symbols_List, natural_List] := Union[natural, Cases[
	integerConditionBounds[condition],
	{argument_HoldComplete, HoldComplete[k_Integer]} /; k >= 0 && MemberQ[symbols, argument] :> argument
]]

(* Positivity from an earlier condition permits factor projections in the next branch or conjunct. *)
positiveUnder::usage = "positiveUnder[condition, symbols, positive] gives the integer names known to be positive under the condition."

positiveUnder[condition_HoldComplete, symbols_List, positive_List] := Union[positive, Cases[
	integerConditionBounds[condition],
	{name_HoldComplete, HoldComplete[_Integer?Positive]} /; MemberQ[symbols, name] :> name
]]

integerConditionBounds::usage = "integerConditionBounds[condition] gives the lower bounds a condition implies on integers."

integerConditionBounds[condition_HoldComplete] := conditionBounds[
	condition /. (Not[Equal[_, 0] | Equal[0, _]] | Unequal[_, 0] | Unequal[0, _]) -> True
]

(* Only an integer or natural result can be passed as its natural part. Calls of
   opaque expression-valued helpers often occur in nested conditions.
   Keep the original reading in that case. *)
integerCallQ::usage = "integerCallQ[environment, call] tests whether a named function returns an integer or natural at the given number of arguments."

integerCallQ[environment_, HoldComplete[head_Symbol[arguments___]]] := MatchQ[
	Replace[Quiet[TypeTheoryType[TypeTheoryTerm[head, environment]]],
		TypeTheoryTerm[type_, ___] :> curriedParts[HoldComplete[type], Length[HoldComplete[arguments]]]],
	{_List, HoldComplete[Integers | NonNegativeIntegers | Naturals]}
]

guardedCalls::usage = "guardedCalls[environment, body] lists calls with integer results that conditions in the same scope can bound."

guardedCalls[environment_, body_HoldComplete] := If[
	FreeQ[body, If | And | Or] || FreeQ[body, Less | Greater | GreaterEqual | LessEqual | Equal | Unequal | Positive] ||
		! FreeQ[body, Function | ForAll | Exists | With | Block | Module | Sum | Product | Table | Do],
	{},
	Select[
		DeleteDuplicates[Cases[body, call : head_Symbol[___] /; ! systemSymbolQ[head] :> HoldComplete[call], Infinity]],
		Function[call, integerCallQ[environment, call]]
	]
]

argumentBounds::usage = "argumentBounds[condition, arguments, bounds] adds the arguments known nonnegative and those known positive where condition holds."

argumentBounds[condition_, arguments_List, {natural_List, positive_List}] :=
	{naturalUnder[condition, arguments, natural], positiveUnder[condition, arguments, positive]}

(* A positive natural is the successor of its predecessor. Use this
   representation only where a guard or a recursion ensures positivity. *)
positiveNatural::usage = "positiveNatural[value] gives a known positive value with a proof of its positive subtype."

positiveNatural[HoldComplete[value_]] := HoldComplete[Typed[
	"subtype"[NaturalNumberPredecessor[value] + 1,
		"lessEqualSuccessor"["lessEqualZero"[NaturalNumberPredecessor[value]]]],
	Subtype[Function[{Typed[positiveValue, NonNegativeIntegers]}, positiveValue > 0]]
]]

boundedArgument::usage = "boundedArgument[argument, domain, natural, positive] passes a guarded integer at a parameter for a natural number or a positive natural number."

boundedArgument[argument : HoldComplete[value_], HoldComplete[NonNegativeIntegers | Naturals], natural_List, _] /;
	MemberQ[natural, argument] := HoldComplete["integerNormalPair"[value][[1]]]
boundedArgument[argument : HoldComplete[value_], HoldComplete[Subtype[Function[{Typed[x_Symbol, NonNegativeIntegers]},
	Greater[x_Symbol, 0] | GreaterEqual[x_Symbol, 1]
]]], _, positive_List] /; MemberQ[positive, argument] :=
	positiveNatural[HoldComplete["integerNormalPair"[value]["first"]]]
boundedArgument[argument_, _, _, _] := argument

naturalPartsPassed[_, _, arguments_List, {{}, {}}] := arguments
naturalPartsPassed[environment_, HoldComplete[callee_], arguments_List, {natural_List, positive_List}] := If[
	NoneTrue[arguments, Function[argument, MemberQ[natural, argument]]],
	arguments,
	Replace[Quiet[TypeTheoryType[TypeTheoryTerm[callee, environment]]], {
		TypeTheoryTerm[type_, ___] :> Replace[curriedParts[HoldComplete[type], Length[arguments]], {
			{domains_List, _} :> MapThread[
				Function[{argument, domain}, boundedArgument[argument, domain, natural, positive]],
				{arguments, domains}
			],
			_ -> arguments
		}],
		_ -> arguments
	}]
]

(* A step of a recursion with n steps has 0 <= i < n. Hence i + 1 and
   Quotient[n, i + 1] are positive. A function inside the step may bind
   the same names again. Only use the bound when no name is shadowed. *)
stepArgumentsPassed::usage = "stepArgumentsPassed[environment, value] passes the positive index of a range and its complementary divisor to functions requiring positive arguments."

stepArgumentsPassed[environment_, value_HoldComplete] := If[
	FreeQ[value, HoldPattern[InductiveRecursor[NonNegativeIntegers][_, _, _, _]]] ||
		FreeQ[value, HoldPattern[callee_Symbol[___, Plus[_, 1] | Quotient[_, Plus[_, 1]], ___]] /; ! systemSymbolQ[callee]],
	value,
	ReplaceAll[value, DeleteDuplicates[Cases[value,
		call : HoldPattern[InductiveRecursor[NonNegativeIntegers][motive_, start_,
			Function[{Typed[i_Symbol, NonNegativeIntegers], Typed[accumulator_Symbol, type_]}, step_], count_]] /;
			FreeQ[HoldComplete[count], HoldPattern[i] | HoldPattern[accumulator]] :>
			Replace[positiveStep[environment, HoldComplete[step], HoldComplete[i], HoldComplete[count]],
				HoldComplete[result_] :> (HoldPattern[call] :> InductiveRecursor[NonNegativeIntegers][motive, start,
					Function[{Typed[i, NonNegativeIntegers], Typed[accumulator, type]}, result], count])],
		{1, Infinity}
	]]]
]

positiveStep::usage = "positiveStep[environment, body, index, count] passes positive arguments in a single recursion step."

positiveStep[environment_, body_HoldComplete, index : HoldComplete[i_], HoldComplete[count_]] := With[
	{
		bound = Join[reboundNames[body], Cases[body, Typed[name_Symbol, _] :> HoldComplete[name], Infinity]],
		names = Cases[HoldComplete[count], symbol_Symbol :> HoldComplete[symbol], Infinity]
	},
	If[ MemberQ[bound, index],
		body,
		With[{positive = {HoldComplete[i + 1], If[DisjointQ[bound, names], HoldComplete[Quotient[count, i + 1]], Nothing]}},
			ReplaceAll[body, DeleteDuplicates[Cases[body,
				call : HoldPattern[callee_Symbol[___, Plus[i, 1] | Quotient[count, Plus[i, 1]], ___]] /;
					! systemSymbolQ[callee] && ! MemberQ[bound, HoldComplete[callee]] :>
					Replace[subtypeArgumentsCall[environment, HoldComplete[call], {}, positive],
						HoldComplete[result_] :> (HoldPattern[call] :> result)],
				{1, Infinity}
			]]]
		]
	]
]

(* the value with its arguments untyped, for a type given that the heads of its patterns, as _Integer, would contradict,
   such as NonNegativeIntegers -> NonNegativeIntegers *)
withoutHeadTypes[HoldComplete[Function[{binders___}, body_]]] := HoldComplete[Function[{binders}, body]] /. HoldPattern[Typed[symbol_Symbol, Integers | Rationals]] :> symbol
withoutHeadTypes[value_] := value

(* why no value read is a definition: where no type is given and the first value types with its arguments untyped, the
   arguments it takes as others than the heads of their patterns say, with the remedies (headTypesReason); the failure
   of the first otherwise (typeReason) *)
valuesTypeReason[environment_, held_, None, {value_, ___}, candidates_] := Replace[
	headTypesReason[environment, held, value],
	None :> typeReason[environment, held, None, candidates]
]
valuesTypeReason[environment_, held_, type_, _, candidates_] := typeReason[environment, held, type, candidates]

(* the reason of a value that types with its arguments untyped: the arguments that must be untyped, each one with which
   typed and the others not the value does not type, since an untyped argument the body needs no natural number of is
   one too, as y of y > 0; the type the value has with those untyped, or all where that does not type, by which
   headTypesSentence names them. None where the value has no argument a head types, or does not type untyped *)
headTypesReason[environment_, held : HoldComplete[symbol_], value : HoldComplete[Function[{binders___}, _]]] := With[
	{typed = Cases[HoldComplete[binders], HoldPattern[Typed[name_Symbol, Integers | Rationals]] :> HoldComplete[name]]},
	If[ typed === {} || ! valueTypesQ[environment, held, withoutHeadTypes[value]],
		None,
		With[{needed = Select[typed, Function[name, ! valueTypesQ[environment, held, withoutHeadTypesOf[value, DeleteCases[typed, name]]]]]},
			With[{narrowed = If[needed =!= {} && valueTypesQ[environment, held, withoutHeadTypesOf[value, needed]], withoutHeadTypesOf[value, needed], withoutHeadTypes[value]]},
				With[{extended = TypeTheoryEnvironment[environment, {definitionOf[held, narrowed, None]}]},
					Replace[Quiet[TypeTheoryType[TypeTheoryTerm[symbol, extended]]], {
						TypeTheoryTerm[narrowedType_, ___] :> Replace[headTypesSentence[HoldComplete[binders], HoldComplete[narrowedType]], sentence_String :> notRead["Type", sentence]],
						_ -> None
					}]
				]
			]
		]
	]
]
headTypesReason[_, _, _] := None

(* whether the definition of the value checks in the environment *)
valueTypesQ[environment_, held_, value_] := ! FailureQ[Quiet[TypeTheoryEnvironment[environment, {definitionOf[held, value, None]}]]]

(* the value with the arguments of the names given untyped, of those the heads of their patterns type *)
withoutHeadTypesOf[HoldComplete[Function[{binders___}, body_]], names_List] :=
	HoldComplete[Function[{binders}, body]] /. HoldPattern[Typed[symbol_Symbol, Integers | Rationals]] /; MemberQ[names, HoldComplete[symbol]] :> symbol

(* the sentence that names each argument whose head, x_Integer, types it as the integers, and that the value with it
   untyped takes as another type, with the remedies: x_Integer?NonNegative where that type is the natural numbers, and
   that value's type given as "Type", "x is an integer (x_Integer), and the body takes it as a natural number: write
   x_Integer?NonNegative, or give "Type" -> NonNegativeIntegers -> TypeUniverse[0]."; the type alone where it is no
   function of as many arguments, as a dependent one; None where no argument changes type *)
headTypesSentence[HoldComplete[binders___], untypedType_HoldComplete] := With[{typeText = heldText[untypedType]},
	Replace[curriedParts[untypedType, Length[HoldComplete[binders]]], {
		{domains_List, _} :> Replace[DeleteCases[MapThread[changedArgument, {List @@ Map[HoldComplete, HoldComplete[binders]], domains}], None], {
			{} -> None,
			changed_List :> StringJoin[
				StringRiffle[Lookup[changed, "Clause"], "; "],
				": ",
				StringRiffle[
					Append[
						Replace[Cases[changed, KeyValuePattern["Remedy" -> remedy_String] :> remedy], {{} -> {}, remedies_List :> {"write " <> StringRiffle[remedies, " and "]}}],
						"give \"Type\" -> " <> typeText
					],
					", or "
				],
				"."
			]
		}],
		None -> "Its value types with its arguments untyped, as " <> typeText <> ", and not with the types the heads of their patterns give them: give \"Type\" -> " <> typeText <> "."
	}]
]

(* an argument a head types and the untyped value takes as another type: its clause, "x is an integer (x_Integer), and
   the body takes it as a natural number", and the pattern test that makes its pattern the natural numbers, where it is
   of the integers and they are the other type; None for an argument that keeps its type or has no head *)
changedArgument[HoldComplete[Typed[symbol_Symbol, head : Integers | Rationals]], domain_HoldComplete] /; domain =!= HoldComplete[head] := With[
	{
		name = heldText[HoldComplete[symbol]],
		pattern = Replace[HoldComplete[head], {HoldComplete[Integers] -> "_Integer", HoldComplete[Rationals] -> "_Rational"}],
		naturalQ = MatchQ[domain, HoldComplete[NonNegativeIntegers | Naturals]]
	},
	<|
		"Clause" -> StringJoin[
			name, " is ", Replace[HoldComplete[head], {HoldComplete[Integers] -> "an integer", HoldComplete[Rationals] -> "a rational number"}],
			" (", name, pattern, "), and the body takes it as ", If[naturalQ, "a natural number", "an element of " <> heldText[domain]]
		],
		"Remedy" -> If[naturalQ && pattern === "_Integer", name <> "_Integer?NonNegative", None]
	|>
]
changedArgument[_, _] := None

(* the value with each element of a subtype, x〚"x"〛, passed as the binder x itself where it is the argument of a
   function whose parameter there is of a subtype: perfectQ[n_Integer?Positive] := divisorSum[n] == 2 n calls divisorSum,
   of {n ∶ ℕ /; n > 0} -> ℕ, with n; whether the two subtypes agree the definition's check decides *)
subtypeArgumentsPassed[environment_, value : HoldComplete[Function[{binders___}, _]]] := With[
	{subtypeSymbols = Cases[HoldComplete[binders], HoldPattern[Typed[symbol_Symbol, _Subtype]] :> HoldComplete[symbol]]},
	If[ subtypeSymbols === {},
		value,
		ReplaceAll[value, Map[
			Function[call, Replace[{call, subtypeArgumentsCall[environment, call, subtypeSymbols]}, {HoldComplete[old_], HoldComplete[new_]} :> (HoldPattern[old] :> new)]],
			DeleteDuplicates[Cases[
				value,
				call : HoldPattern[callee_Symbol[___, Part[element_Symbol, _String], ___]] /; ! systemSymbolQ[callee] && MemberQ[subtypeSymbols, HoldComplete[element]] :> HoldComplete[call],
				{2, Infinity}
			]]
		]]
	]
]
subtypeArgumentsPassed[_, value_] := value

(* the call with the elements of the subtype binders passed as the binders where the callee's parameter is of a subtype *)
subtypeArgumentsCall[environment_, call : HoldComplete[callee_Symbol[arguments___]], subtypeSymbols_List, positive_List : {}] := Replace[
	Quiet[TypeTheoryType[TypeTheoryTerm[callee, environment]]],
	{
		TypeTheoryTerm[type_, ___] :> Replace[curriedParts[HoldComplete[type], Length[HoldComplete[arguments]]], {
			{domains_List, _} :> Replace[
				Join[HoldComplete[callee], Join @@ MapThread[
					Function[{argument, domain}, Replace[{argument, domain}, {
						{HoldComplete[Part[element_Symbol, _String]], HoldComplete[_Subtype]} /; MemberQ[subtypeSymbols, HoldComplete[element]] :> HoldComplete[element],
						{held_HoldComplete, HoldComplete[Subtype[Function[{Typed[x_Symbol, NonNegativeIntegers]}, Greater[x_Symbol, 0] | GreaterEqual[x_Symbol, 1]]]]} /;
							MemberQ[positive, held] :> positiveNatural[held],
						_ :> argument
					}]],
					{List @@ Map[HoldComplete, HoldComplete[arguments]], domains}
				]],
				HoldComplete[function_, parts___] :> HoldComplete[function[parts]]
			],
			_ -> call
		}],
		_ -> call
	}
]

definitionOf[HoldComplete[symbol_], HoldComplete[value_], None] := TypeTheoryDefinition[symbol, value]
definitionOf[HoldComplete[symbol_], HoldComplete[value_], HoldComplete[type_]] := TypeTheoryDefinition[symbol, Typed[value, type]]

(* A pattern with alternatives can hide a length test from the compiler. Combining x_Integer | x_Rational into
   x_Rational can reveal a second fixed arity. If there is no definition, preserve the original axiom at the one
   fixed arity of the unmodified patterns. *)
rationalAlternativeQ::usage = "rationalAlternativeQ[statement] tests whether statement has a parameter x_Integer | x_Rational \
that the reader combines into one rational parameter."

rationalAlternativeQ[HoldComplete[SetDelayed[Verbatim[HoldPattern][left_], _]]] := MatchQ[
	First[leftCallAndConditions[HoldComplete[left]]],
	HoldComplete[_[___, argument_Alternatives, ___]] /;
		integerTestArgument[HoldComplete[argument]] =!= HoldComplete[argument]
]
rationalAlternativeQ[_] := False

originalFixedArity::usage = "originalFixedArity[name] gives a sole fixed argument count before combining the alternatives in an argument pattern."

originalFixedArity[HoldComplete[symbol_Symbol]] := With[{source = definitionStatements[symbol]},
	If[ ! FreeQ[source, _Alternatives] && AnyTrue[source, rationalAlternativeQ],
		Replace[catchKernelFailure[lowerRewritten[source]], {
			_[definitions_Association, ___] :>
				Replace[definitionArities[Lookup[definitions, fullName[symbol], {}]], {
					{arity_Integer} :> arity,
					_ -> None
				}],
			_ -> None
		}],
		None
	]
]

(* the axiom that the symbol computes, of the type given, or of the type Expressions -> ... -> Expressions its
   arguments take, with the reason it is no definition *)
fallbackDeclarations[_, held : HoldComplete[symbol_Symbol], None, {}, _] /; DownValues[symbol] === {} && SubValues[symbol] =!= {} :=
	kernelFailure["Unformalizable", "`1` has SubValues for calls whose head is itself a call. Read them with \"Meaning\" -> \"Rules\" or give a function type with \"Type\".", {HoldForm[symbol]}]
fallbackDeclarations[_, HoldComplete[symbol_Symbol], None, {}, _] /;
	DownValues[symbol] === {} && SubValues[symbol] === {} && (OwnValues[symbol] =!= {} || UpValues[symbol] =!= {}) :=
	kernelFailure["Unformalizable", "`1` has `2` but no definitions of calls. Read its rules with \"Meaning\" -> \"Rules\".", {
		HoldForm[symbol], If[OwnValues[symbol] =!= {}, "OwnValues", "UpValues"]
	}]

fallbackDeclarations[_, held_, None, {}, _] /; definitionStatements @@ held =!= {} :=
	kernelFailure["Unformalizable", "`1` has DownValues, but the compiler gave no definition of a call of it. Read the patterns with \"Meaning\" -> \"Rules\" or give a function type with \"Type\".", {HoldForm @@ held}]
fallbackDeclarations[_, held_, None, {}, _] :=
	kernelFailure["Unformalizable", "`1` has no definitions to formalize: define it, or give its type with \"Type\".", {HoldForm @@ held}]
fallbackDeclarations[environment_, held_, None, definitions_, reason_] := With[
	{signature = Replace[definitionArities[definitions], {
		{arity_Integer} :> {arity, reason},
		choices : {_Integer, _Integer, ___} :> Replace[originalFixedArity[held], {
			arity_Integer /; MemberQ[choices, arity] :> {arity, notRead["Pattern",
				"Its clauses take " <> ToString[choices, InputForm] <>
				" arguments. Before combining alternative patterns, only the clauses of arity " <> ToString[arity] <>
				" have a fixed length test. Select another count with \"Arity\"."]},
			_ -> None
		}]
	}]},
	Replace[signature, {
		{arity_Integer, note_notRead} :> Append[missingDeclarations[environment, expressionsDeclarations[environment]],
			implementedAxiom[held, expressionsType[arity], note]],
		_ :> arityFailure[held, definitions, Automatic]
	}]
]
fallbackDeclarations[_, held_, type_HoldComplete, _, reason_] := {implementedAxiom[held, type, reason]}

(* the annotation goes in evaluated, as TypeTheoryAxiom holds its arguments *)
implementedAxiom[HoldComplete[symbol_], HoldComplete[type_], reason_notRead] := With[{annotation = readingAnnotation[reason]},
	TypeTheoryAxiom[symbol, type, "Implementation" -> symbol, "Annotation" -> annotation]
]

definitionArities[definitions_] := Union[Cases[definitions, coreForm["Definition"][_, coreForm["Program"][{___, coreForm["Length"][{}, arity_Integer], ___}], ___] :> arity]]

expressionsType[arity_Integer] := HoldComplete @@ {Fold[Function[{codomain, domain}, domain -> codomain], Expressions, ConstantArray[Expressions, arity]]}

(* the declarations of a list that the environment does not declare yet *)
missingDeclarations[environment_, declarations_List] := Select[declarations, Function[declaration, ! constantDeclaredQ[environment, declarationName[declaration]]]]

SetAttributes[declarationName, HoldAllComplete]
declarationName[(TypeTheoryAxiom | TypeTheoryDefinition)[name_, ___]] := HoldComplete[name]

(* the declarations the calls of a body need: the signatures of the built-ins not declared yet, and the formalization of
   the other symbols first; the reason, notRead, where a call has neither *)
calledDeclarations[environment_, held_, calls_List, definitions_List] := Catch[
	Fold[
		Function[{declarations, call}, Join[declarations, calledDeclaration[TypeTheoryEnvironment[environment, declarations], held, call, definitions]]],
		{},
		DeleteDuplicates[calls]
	],
	untranslatable,
	Function[{value, tag}, value]
]

(* A helper that counts nonzero entries can take its integer list
   from the caller if the caller passes precisely its sole argument.
   Neither an arbitrary call nor the helper alone supplies that domain. *)
forwardedCountType::usage = "forwardedCountType[caller, helper] gives the type of a nonzero count applied directly to an integer list."

forwardedCountType[HoldComplete[caller_Symbol], held : HoldComplete[helper_Symbol]] /;
	MatchQ[definitionStatements[caller], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][caller[Verbatim[Pattern][v_Symbol, {Verbatim[BlankNullSequence][Integer]}]]], helper[v_Symbol]]]
	}] && FreeQ[Attributes[caller], Flat | Orderless | Listable] && plainNumericHelperQ[held] &&
	MatchQ[definitionStatements[helper], {
		HoldComplete[SetDelayed[Verbatim[HoldPattern][helper[Verbatim[Pattern][x_Symbol, Verbatim[Blank][]]]], Total[Unitize[x_Symbol]]]]
	}] := HoldComplete[{Integers} -> NonNegativeIntegers]
forwardedCountType[_, _] := None

calledDeclaration[environment_, held_, call_HoldComplete, definitions_List] := Which[
	constantDeclaredQ[environment, call],
		{},
	call === held,
		Throw[notRead["Recursion", "It calls itself other than by a recursion on a list or a natural number that the reading translates."], untranslatable],
	MemberQ[$formalizing, call],
		Throw[notRead["Recursion", "It calls " <> heldName @@ call <> ", which calls it back."], untranslatable],
	KeyExistsQ[$wolframSignatures, call],
		missingDeclarations[environment, Join[
			If[FreeQ[$wolframSignatures[call], Expressions], {}, expressionsDeclarations[environment]],
			If[FreeQ[$wolframSignatures[call], Strings], {}, stringsDeclarations[environment]],
			{$wolframSignatures[call]}
		]],
	(* a string literal, a constant of the type Strings named by its InputForm *)
	MatchQ[call, HoldComplete[name_String /; StringStartsQ[name, "\""]]],
		missingDeclarations[environment, Append[stringsDeclarations[environment], Replace[call, HoldComplete[name_] :> TypeTheoryAxiom[name, Strings]]]],
	(* a constant of the library the reading calls by its name, as "integerSquareRoot" *)
	MatchQ[call, HoldComplete[_String]],
		Throw[notRead["Call", "It calls " <> heldName @@ call <> ", which the environment does not declare."], untranslatable],
	systemSymbolQ @@ call,
		Throw[notRead["Call", "It calls " <> heldName @@ call <> ", which has no meaning in the environment."], untranslatable],
	True,
		Replace[catchKernelFailure[formalize[environment, call, forwardedCountType[held, call], calledArity[call, definitions]]], {
			declarations_List :> declarations,
			failure_Failure :> Throw[notRead["Call", "It calls " <> heldName @@ call <> ", which is not formalized: " <> failureSentence[failure]], untranslatable],
			_ :> Throw[notRead["Call", "It calls " <> heldName @@ call <> ", which is not formalized."], untranslatable]
		}]
]

(* The clauses being read supply the arity of a direct call, even when the helper itself has unrelated
   definitions of other arities. One constant cannot stand for two of those definitions. *)
calledArity::usage = "calledArity[call, definitions] gives the common arity of the direct calls in the selected definitions, or Automatic for an indirect reference."
calledArity[call_HoldComplete, definitions_List] := With[{name = fullName @@ call},
	Replace[Union[Cases[definitions, coreForm["Call" | "Continue"][name, arguments_List] :> Length[arguments], Infinity]], {
		{} -> Automatic,
		{arity_Integer} :> arity,
		_ :> Throw[notRead["Call", "It calls " <> heldName @@ call <> " with different numbers of arguments."], untranslatable]
	}]
]

SetAttributes[systemSymbolQ, HoldAllComplete]
systemSymbolQ[symbol_Symbol] := Context[Unevaluated[symbol]] === "System`"


(* ::Subsection:: *)
(*Recursion by a decreasing argument*)


(* A recursion that no reading translates, whose argument at a position m every call decreases, as the analysis of
   TypeTheoryTermination proves in the environment over the natural numbers: the recursion on a natural number k, the
   fuel, whose value at k + 1 is the clauses as a chain of conditions with each call the value at k, read at x_m + 1.
   The measure falls by at least 1 at each call and stays a natural number, so from x_m a chain of calls is at most x_m
   long and the fuel never runs out; its value at 0, a value of a clause that calls nothing, is never taken. The fuel
   is inlined, so that the definition is the recursor at x_m + 1. gcd[a_, 0] := a; gcd[a_, b_] := gcd[b, Mod[a, b]] is
   the fuel at b + 1 of fuel[0, a, b] = a and fuel[k + 1, a, b] = If[b == 0, a, fuel[k, b, Mod[a, b]]], a and b natural
   numbers. None where no measure is proved or the fuel is not read. TypeTheoryTermination turns the reading off where
   it asks for a structural recursion, as its own analysis of the decreasing argument follows *)
$fuelReadings = True

fuelDeclarations[environment_, held : HoldComplete[symbol_Symbol], type_] := Block[{$fuelReadings = False},
	Replace[
		Block[{$superfunctionDeadline = Min[$superfunctionDeadline, AbsoluteTime[] + budgetScaled[$fuelAnalysisTime]]},
			Quiet[decreasingArgument[held, idiomsRewritten[definitionStatements[symbol]], environment, {"Naturals"}]]
		],
		{
			analysis_Association :> Replace[fuelStatements[held, analysis, environment], {
				{fuel_HoldComplete, statements_List} :> fuelDefinitions[environment, held, type, fuel, statements, analysis["Measure"]],
				_ -> None
			}],
			_ -> None
		}
	]
]

(* the seconds the analysis has, the default TimeConstraint of TypeTheoryTermination, scaled as the time limits of
   its steps are (budgetScaled), so that a caller that gives the steps more time, as a test on a slow machine does, gives
   the analysis as much more *)
$fuelAnalysisTime = 15

(* The fuel and its statements, {HoldComplete[fuel], {HoldComplete[fuel[0, x1, ..., xn] := value], HoldComplete[fuel[k_Integer?Positive,
   x1, ..., xn] := chain]}}. Each xq is the name that the last clause naming position q gives, tested NonNegative where
   the measure depends on it or every clause's pattern takes natural numbers alone (naturalPatternQ), and else of the
   head Integer where every clause gives it that head. The chain takes the
   clauses in order up to the first that matches every argument of the fuel's patterns, each under the condition of
   its literals, tests and condition, leaving out a clause with a literal that no natural number is; where none matches
   every argument but their conditions cover the arguments, as n == 0 and Positive[n] do, a last case that is never
   taken matches every argument (coveringCases). None where a
   position has no name, two positions have one, a clause gives the measure's argument the head Integer without the
   test NonNegative or Positive or a condition that bounds it from below by a natural number (measureBoundedQ), which
   the natural numbers would narrow, as stepTwo[x_Integer, n_Integer] takes n below 0, a clause tests a head the fuel's
   pattern does not, no clause matches every argument, or every value calls.
   A difference in the chain is read as any other, in the integers where it may be negative *)
fuelStatements[held_HoldComplete, analysis_Association, environment_] := With[{names = fuelNames[analysis["Clauses"]], fuel = fuelSymbol[]},
	If[ MemberQ[names, None] || ! DuplicateFreeQ[names] || integerMeasureQ[analysis],
		None,
		With[
			{
				naturals = Map[
					Function[position, MemberQ[analysis["Positions"], position] || AllTrue[analysis["Clauses"], Function[clause, naturalPatternQ[clause["Patterns"][position]]]]],
					Range[Length[names]]
				],
				integers = Map[
					Function[position, MemberQ[analysis["Positions"], position] || AllTrue[analysis["Clauses"], Function[clause, clause["Patterns"][position]["Integer"] || naturalPatternQ[clause["Patterns"][position]]]]],
					Range[Length[names]]
				]
			},
			With[{cases = Map[Function[clause, fuelCase[clause, names, naturals, integers, held, fuel]], analysis["Clauses"]]},
				If[ MemberQ[cases, $Failed],
					None,
					With[{covering = coveringCases[cases, names, naturals, integers, fuel, analysis, environment]},
						fuelStatementsOf[fuel, MapThread[fuelPattern, {names, naturals, integers}], Take[covering, First[FirstPosition[covering, case_ /; case["Condition"] === None, {0}, {1}]]]]
					]
				]
			]
		]
	]
]

(* whether an argument pattern takes natural numbers alone: a literal that is one, or the head Integer tested NonNegative
   or Positive; a position where every clause's pattern does is a natural number of the fuel, as the base a of
   powerBySquaring[a_Integer?NonNegative, n_Integer?Positive], since Wolfram's function is defined nowhere else *)
naturalPatternQ[pattern_Association] := Or[
	IntegerQ[pattern["Literal"]] && NonNegative[pattern["Literal"]],
	TrueQ[pattern["Integer"]] && MemberQ[{HoldComplete[NonNegative], HoldComplete[Positive]}, pattern["Test"]]
]

(* The cases and a last one that matches every argument, where none does and the conditions of all of them cover every
   argument the fuel's patterns take: the last is never taken, so its value is any value of the chain that does not
   call the fuel, a number or a name first, and each case keeps its condition, under which its body is read, as the
   n - 1 of Pascal's rule under Positive[n] && Positive[k]. digitSum[0] = 0; digitSum[n_Integer?Positive] := ... has
   the conditions n == 0 and Positive[n], which cover the natural numbers. Where they cover only the arguments the
   patterns bound from below, a literal by itself and n_Integer?Positive by 1, and every call keeps its arguments there,
   as callsWithinBounds proves, the last case too is never taken from an argument a clause takes: oddPart[n_Integer?Positive]
   := If[OddQ[n], n, oddPart[Quotient[n, 2]]] calls itself at Quotient[n, 2], at least 1. Its value at an argument no
   clause takes, as oddPart[0], which Wolfram leaves unevaluated, is that case's, as a single definition's value is its
   body outside its conditions. The cases as they are otherwise. *)
coveringCases[cases_List, names_List, naturals_List, integers_List, fuel_HoldComplete, analysis_Association, environment_] := With[
	{base = With[{leaves = Select[Catenate[Map[Function[case, bodyLeaves[case["Body"]]], cases]], Function[leaf, fuelFreeQ[leaf, fuel]]]},
		FirstCase[leaves, HoldComplete[_Integer | _Symbol], FirstCase[leaves, _HoldComplete, None]]
	]},
	If[
		cases === {} || base === None || AnyTrue[cases, Function[case, case["Condition"] === None]] ||
			! casesCoverQ[Map[Function[case, case["Condition"]], cases], names, naturals, integers, analysis, environment],
		cases,
		Append[cases, <|"Condition" -> None, "Body" -> base|>]
	]
]

(* whether the conditions cover every argument of the fuel's patterns, or every one at the bounds from below the
   clauses' patterns set at natural positions, each call keeping its arguments at those bounds *)
casesCoverQ[conditions_List, names_List, naturals_List, integers_List, analysis_Association, environment_] := Or[
	conditionsCoverQ[conditions, names, naturals, integers, ConstantArray[0, Length[names]]],
	With[
		{bounds = MapThread[
			Function[{natural, position}, If[natural, Min[Map[Function[clause, patternLowerBound[clause["Patterns"][position]]], analysis["Clauses"]]], 0]],
			{naturals, Range[Length[names]]}
		]},
		And[
			Max[bounds] >= 1,
			conditionsCoverQ[conditions, names, naturals, integers, bounds],
			Quiet[Block[{$superfunctionDeadline = Min[$superfunctionDeadline, AbsoluteTime[] + budgetScaled[$fuelAnalysisTime]]},
				callsWithinBounds[analysis, Association[Select[Thread[Range[Length[names]] -> bounds], Function[rule, Last[rule] >= 1]]], Pick[Range[Length[names]], naturals], environment]
			]]
		]
	]
]

(* the least argument a pattern takes at a natural position: its literal, 1 for the test Positive, and 0 otherwise *)
patternLowerBound[pattern_Association] := Which[
	IntegerQ[pattern["Literal"]], pattern["Literal"],
	pattern["Test"] === HoldComplete[Positive], 1,
	True, 0
]

(* Whether the disjunction of the held conditions holds of every natural number at a natural position and every integer
   at an integer one, as Resolve decides it over the integers: only for conditions that compare sums and multiples of
   those positions, Positive and the other sign tests among them, and their remainders, EvenQ and OddQ among them as the
   remainder by 2, as n == 0, n == 1, n >= 2 && EvenQ[n] and n >= 2 && OddQ[n] of Stern's sequence cover the natural
   numbers, where Resolve is a decision procedure for remainders by a literal; False for any
   other, for a condition on a position of neither, or where Resolve takes over a second. The positions are renamed to
   symbols of their own and the conditions checked to hold nothing else before anything of them evaluates, so that a
   value a name has in the session plays no part. *)
conditionsCoverQ[conditions_List, names_List, naturals_List, integers_List, bounds_List] := With[
	{variables = Table[Unique[coveredArgument], Length[names]], quantified = MapThread[Or, {naturals, integers}]},
	With[
		{renamed = ReplaceAll[
			Replace[Join @@ conditions, HoldComplete[parts___] :> HoldComplete[Or[parts]]],
			MapThread[Function[{name, variable}, Replace[name, HoldComplete[symbol_] :> (HoldPattern[symbol] -> variable)]], {names, variables}]
		]},
		TrueQ[And[
			MemberQ[quantified, True],
			SubsetQ[Join[HoldComplete /@ Pick[variables, quantified], $coverableHeads], Cases[renamed, symbol_Symbol :> HoldComplete[symbol], {0, Infinity}, Heads -> True]],
			Quiet[TimeConstrained[
				Resolve[
					ForAll[
						Evaluate[Pick[variables, quantified]],
						Implies[And @@ Pick[MapThread[Function[{variable, bound}, variable >= bound], {variables, bounds}], naturals], ReleaseHold[ReplaceAll[renamed, Join[$signTests, $parityTests]]]]
					],
					Integers
				],
				1,
				$Failed
			]]
		]]
	]
]

$signTests = {
	HoldPattern[Positive[x_]] :> x > 0, HoldPattern[Negative[x_]] :> x < 0,
	HoldPattern[NonNegative[x_]] :> x >= 0, HoldPattern[NonPositive[x_]] :> x <= 0
}

(* the parity of an integer as its remainder by 2, which Resolve decides over the integers with the comparisons *)
$parityTests = {HoldPattern[EvenQ[x_]] :> Mod[x, 2] == 0, HoldPattern[OddQ[x_]] :> Mod[x, 2] == 1}

$coverableHeads = HoldComplete /@ Unevaluated[{
	HoldComplete, Or, And, Not, Equal, Unequal, Less, LessEqual, Greater, GreaterEqual, Plus, Times, Subtract, Minus,
	Positive, Negative, NonNegative, NonPositive, EvenQ, OddQ, Mod, True, False
}]

(* whether a clause gives an argument the measure depends on the head Integer, with no literal, no test NonNegative or
   Positive and no condition that bounds it from below by a natural number, as n_Integer /; n >= 2 does *)
integerMeasureQ[analysis_Association] := AnyTrue[
	analysis["Clauses"],
	Function[clause, AnyTrue[
		analysis["Positions"],
		Function[position, With[{pattern = clause["Patterns"][position]},
			pattern["Integer"] && pattern["Literal"] === None && ! MemberQ[{HoldComplete[NonNegative], HoldComplete[Positive]}, pattern["Test"]] &&
				! measureBoundedQ[clause["Condition"], pattern["Name"]]
		]]
	]]
]

(* whether a held condition, or a conjunct of it, bounds the held name from below by a natural number: x >= c or c <= x
   of c >= 0, x > c or c < x of c >= -1, Positive[x] or NonNegative[x] *)
measureBoundedQ[HoldComplete[And[conditions___]], name_HoldComplete] := AnyTrue[heldParts[HoldComplete[conditions]], Function[condition, measureBoundedQ[condition, name]]]
measureBoundedQ[HoldComplete[GreaterEqual[x_Symbol, c_Integer] | LessEqual[c_Integer, x_Symbol]], HoldComplete[x_Symbol]] := c >= 0
measureBoundedQ[HoldComplete[Greater[x_Symbol, c_Integer] | Less[c_Integer, x_Symbol]], HoldComplete[x_Symbol]] := c >= -1
measureBoundedQ[HoldComplete[(Positive | NonNegative)[x_Symbol]], HoldComplete[x_Symbol]] := True
measureBoundedQ[_, _] := False

(* a symbol no other names, removed when nothing refers to it *)
fuelSymbol[] := With[{fuel = Unique[fuelFunction]}, HoldComplete[fuel]]

(* the name of each position, from the last clause that names it, or None *)
fuelNames[clauses_List] := Map[
	Function[position, FirstCase[Reverse[clauses], clause_ /; clause["Patterns"][position]["Name"] =!= None :> clause["Patterns"][position]["Name"], None]],
	Range[Length[First[clauses]["Patterns"]]]
]

(* the pattern is applied, not written, as a pattern of the name written on the right of := draws a message *)
fuelPattern[HoldComplete[name_Symbol], natural_, integer_] := With[{blank = If[natural || integer, Blank[Integer], Blank[]]},
	With[{pattern = Pattern @@ HoldComplete[name, blank]},
		If[natural, HoldComplete[PatternTest[pattern, NonNegative]], HoldComplete[pattern]]
	]
]

(* the statements of the chain of cases, the value at 0 the first value of the chain that does not call; None where no
   clause matches every argument or each value calls *)
fuelStatementsOf[_, _, {}] := None
fuelStatementsOf[fuel_HoldComplete, patterns_List, cases_List] := Replace[
	{
		fuel,
		$fuelCountPattern,
		Join @@ Prepend[patterns, HoldComplete[]],
		FirstCase[Catenate[Map[Function[case, bodyLeaves[case["Body"]]], cases]], leaf_ /; fuelFreeQ[leaf, fuel], None],
		fuelChain[cases]
	},
	{
		{HoldComplete[f_], HoldComplete[count_], HoldComplete[arguments___], HoldComplete[base_], HoldComplete[chain_]} :> {
			fuel,
			{HoldComplete[SetDelayed[HoldPattern[f[0, arguments]], base]], HoldComplete[SetDelayed[HoldPattern[f[count, arguments]], chain]]}
		},
		_ -> None
	}
]

(* the pattern of the fuel's argument at a value k + 1 *)
$fuelCountPattern = HoldComplete[PatternTest[Pattern[fuelCount, Blank[Integer]], Positive]]

fuelFreeQ[held_, HoldComplete[fuel_]] := FreeQ[held, HoldPattern[fuel]]

(* the values a body may take, the branches of its If and Which *)
bodyLeaves[HoldComplete[If[_, then_, otherwise_]]] := Join[bodyLeaves[HoldComplete[then]], bodyLeaves[HoldComplete[otherwise]]]
bodyLeaves[HoldComplete[If[_, then_]]] := bodyLeaves[HoldComplete[then]]
bodyLeaves[HoldComplete[Which[cases___]]] := Catenate[Map[Function[pair, bodyLeaves[Last[pair]]], Partition[List @@ (HoldComplete /@ HoldComplete[cases]), 2]]]
bodyLeaves[held_HoldComplete] := {held}

(* If[c1, v1, If[c2, v2, ... vn]], the last case's condition None *)
fuelChain[cases_List] := Fold[
	Function[{rest, case}, Replace[{case["Condition"], case["Body"], rest}, {HoldComplete[c_], HoldComplete[v_], HoldComplete[r_]} :> HoldComplete[If[c, v, r]]]],
	Last[cases]["Body"],
	Reverse[Most[cases]]
]

(* A clause as a case of the chain: its condition, None where it matches every argument the fuel's patterns take, and
   its body, each with the fuel's names and each call the fuel at k - 1; Nothing where a literal of it is no natural
   number at a position that is one, $Failed where it tests a head the fuel's pattern does not *)
fuelCase[clause_Association, names_List, naturals_List, integers_List, held_HoldComplete, fuel_HoldComplete] := With[
	{
		renaming = Association[KeyValueMap[Function[{name, position}, name -> Extract[names, position]], clause["Positions"]]],
		parts = Map[
			Function[position, fuelPatternCondition[clause["Patterns"][position], Extract[names, position], Extract[naturals, position], Extract[integers, position]]],
			Range[Length[names]]
		]
	},
	Which[
		MemberQ[parts, $Failed],
			$Failed,
		MemberQ[parts, "Never"],
			Nothing,
		True,
			<|
				"Condition" -> fuelConjunction[Join[Catenate[parts], If[clause["Condition"] === None, {}, {fuelBody[clause["Condition"], held, fuel, renaming]}]]],
				"Body" -> fuelBody[clause["Body"], held, fuel, renaming]
			|>
	]
]

(* the conditions an argument pattern sets at a position of the fuel, "Never" where no natural number at a position
   that is one matches it, $Failed where it tests a head the fuel's pattern does not *)
fuelPatternCondition[pattern_Association, name_HoldComplete, natural_, integer_] := Which[
	IntegerQ[pattern["Literal"]] && natural && Negative[pattern["Literal"]],
		"Never",
	IntegerQ[pattern["Literal"]],
		With[{literal = pattern["Literal"]}, {Replace[name, HoldComplete[x_] :> HoldComplete[x == literal]]}],
	pattern["Integer"] && ! integer,
		$Failed,
	pattern["Test"] === None || MemberQ[If[natural, {HoldComplete[NonNegative], HoldComplete[IntegerQ]}, If[integer, {HoldComplete[IntegerQ]}, {}]], pattern["Test"]],
		{},
	True,
		{Replace[{pattern["Test"], name}, {HoldComplete[test_], HoldComplete[x_]} :> HoldComplete[test[x]]]}
]

fuelConjunction[{}] := None
fuelConjunction[{condition_HoldComplete}] := condition
fuelConjunction[conditions_List] := Replace[Join @@ conditions, HoldComplete[parts___] :> HoldComplete[And[parts]]]

(* held with each name renamed and each call of the symbol the fuel at k - 1, taken apart so that nothing of it
   evaluates *)
fuelBody[held_HoldComplete, heldSymbol : HoldComplete[symbol_Symbol], fuel_HoldComplete, renaming_Association] := Replace[held, {
	HoldComplete[symbol[arguments___]] :> Replace[
		{fuel, fuelBodies[HoldComplete[arguments], heldSymbol, fuel, renaming]},
		{HoldComplete[f_], HoldComplete[parts___]} :> HoldComplete[f[fuelCount - 1, parts]]
	],
	HoldComplete[head_[arguments___]] :> Replace[
		{fuelBody[HoldComplete[head], heldSymbol, fuel, renaming], fuelBodies[HoldComplete[arguments], heldSymbol, fuel, renaming]},
		{HoldComplete[h_], HoldComplete[parts___]} :> HoldComplete[h[parts]]
	],
	name : HoldComplete[_Symbol] :> Lookup[renaming, name, name]
}]

fuelBodies[HoldComplete[arguments___], heldSymbol_HoldComplete, fuel_HoldComplete, renaming_Association] := Join @@ Prepend[
	Map[Function[argument, fuelBody[argument, heldSymbol, fuel, renaming]], List @@ (HoldComplete /@ HoldComplete[arguments])],
	HoldComplete[]
]

(* The fuel read by the readings of the symbol's own definitions, inlined at x_m + 1 and checked, with the declarations
   it calls; None where the fuel is no definition, or the inlined value has another form or does not type *)
fuelDefinitions[environment_, held_, type_, fuel_HoldComplete, statements_List, measure_Integer] := Replace[
	lowerStatements[statements],
	{
		_Failure -> None,
		program_ :> Replace[
			Block[{$formalizing = Append[$formalizing, fuel]},
				formalizeProgram[environment, fuel, fuelType[type], Cases[Lookup[First[program], fullName @@ fuel, {}], coreForm["Definition"][___]]]
			],
			{
				{declarations___, definition_TypeTheoryDefinition} /; declarationName[definition] === fuel :> Replace[
					fuelInlined[definitionValue[definition], measure],
					value_HoldComplete :> With[{inlined = definitionOf[held, value, type]},
						If[ FailureQ[Quiet[TypeTheoryEnvironment[TypeTheoryEnvironment[environment, {declarations}], {inlined}]]], None, {declarations, inlined} ]
					]
				],
				_ -> None
			}
		]
	}
]

fuelType[None] := None
fuelType[HoldComplete[type_]] := HoldComplete[NonNegativeIntegers -> type]

SetAttributes[definitionValue, HoldAllComplete]
definitionValue[TypeTheoryDefinition[_, Typed[value_, _], ___]] := HoldComplete[value]
definitionValue[TypeTheoryDefinition[_, value_, ___]] := HoldComplete[value]

(* The definition's value from the fuel's, Function[{k, x1, ..., xn}, recursor[..., k][x1, ..., xn]], or the recursor
   at k where the other arguments stay: the recursor at x_m + 1, k occurring nowhere else; None for another form *)
fuelInlined[HoldComplete[Function[{Typed[count_Symbol, _] | count_Symbol, binders___}, body_]], measure_Integer] := Replace[
	{HoldComplete[body], fuelMeasureTerm[HoldComplete[binders], measure]},
	{
		{HoldComplete[(recursor : InductiveRecursor[NonNegativeIntegers])[motive_, zero_, step_, count][arguments___]], HoldComplete[term_]} /;
			FreeQ[HoldComplete[motive, zero, step, arguments], HoldPattern[count]] :>
			HoldComplete[Function[{binders}, recursor[motive, zero, step, term][arguments]]],
		{HoldComplete[(recursor : InductiveRecursor[NonNegativeIntegers])[motive_, zero_, step_, count]], HoldComplete[term_]} /;
			FreeQ[HoldComplete[motive, zero, step], HoldPattern[count]] :>
			HoldComplete[Function[{binders}, recursor[motive, zero, step, term]]],
		_ -> None
	}
]
fuelInlined[_, _] := None

(* x_m + 1, from the binder of the measure's position *)
fuelMeasureTerm[binders_HoldComplete, measure_Integer] := Replace[
	Extract[binders, {measure}, HoldComplete],
	{HoldComplete[Typed[x_Symbol, _]] | HoldComplete[x_Symbol] :> HoldComplete[x + 1], _ -> None}
]


(* ::Subsection:: *)
(*Loops with a condition*)


(* A While that runs no count, Module[{locals}, While[test, body]; result], as Euclid's
   Module[{x = a, y = b}, While[y != 0, {x, y} = {y, Mod[x, y]}]; x] or a sum of digits, is the recursion on its locals
   loop[x_, y_] := If[test, loop[x', y'], result], with x' and y' the locals after a step as updatedValues gives them,
   and the arguments of the definition that the loop reads as further arguments that stay. It is read through fuel, as
   a recursion by a decreasing argument is, where TypeTheoryTermination's analysis proves that a local falls at every
   step while the test holds, and the definition applies its value to the initial values and those arguments. A local
   is a natural number of the recursion where its initial value is one and its updates keep it one while the test
   holds, and an integer otherwise. A loop that the fuel does not read, or whose reading needs declarations of its own, stays, as every loop
   does where $fuelReadings is False. The statements with each loop read written Inactive[loopApplied][name, values],
   and the values by the names of their recursions, <|name -> HoldComplete[value]|> *)
conditionalLoopsRead[environment_, statements_List] := If[ TrueQ[$fuelReadings],
	Replace[
		Reap[Map[Function[statement, conditionalLoopsIn[environment, statement]], statements], loopValue],
		{{read_List, {values_List}} :> {read, Association[values]}, {read_List, _} :> {read, <||>}}
	],
	{statements, <||>}
]

conditionalLoopsIn[environment_, statement : HoldComplete[SetDelayed[lhs_, _]]] := ReplaceAll[
	statement,
	Map[
		Function[loop, Replace[{loop, conditionalLoop[environment, loop, HoldComplete[lhs], DeleteDuplicates[Cases[HoldComplete[lhs], Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]] :> HoldComplete[symbol], {0, Infinity}]]]}, {
			{HoldComplete[old_], HoldComplete[new_]} :> (HoldPattern[Verbatim[old]] :> new),
			_ -> Nothing
		}]],
		DeleteDuplicates[Cases[statement, loop : HoldPattern[Module[{__}, CompoundExpression[___, _While, _]]] :> HoldComplete[loop], {0, Infinity}]]
	]
]
conditionalLoopsIn[_, statement_] := statement

(* the loop read, HoldComplete[Inactive[loopApplied][name, values]], or $Failed: its locals given initial values free
   of the locals and of assignments, a While that is no loop over a counter (loopCount, of the names of the left side
   that take integers), a result that assigns nothing, and neither the loop nor the result binds a local again *)
conditionalLoop[environment_, HoldComplete[Module[{specifications__}, CompoundExpression[statements__]]], lhs_HoldComplete, integers_List] := With[
	{parts = heldParts[HoldComplete[statements]]},
	Replace[
		initializedLocals[Map[localSpecification, heldParts[HoldComplete[specifications]]], Drop[parts, -2]],
		{
			initials : {{_HoldComplete, _HoldComplete} ..} /; With[{names = Map[localPattern, Map[First, initials]]},
				And[
					DuplicateFreeQ[names],
					FreeQ[Map[Last, initials], Alternatives @@ names | $assignment],
					FreeQ[Last[parts], $assignment],
					FreeQ[Take[parts, -2], construct_ /; IntersectingQ[boundNames[HoldComplete[construct]], names]],
					loopCount[Last[Most[parts]], Map[First, initials], Map[Last, initials], integers] === None
				]
			] :> conditionalLoopValue[environment, Map[First, initials], Map[Last, initials], Last[Most[parts]], Last[parts], lhs],
			_ -> $Failed
		}
	]
]

conditionalLoopValue[environment_, locals_List, initials_List, HoldComplete[While[test_, body_]], HoldComplete[result_], lhs_HoldComplete] /;
	FreeQ[HoldComplete[test], $assignment] := Replace[
	updatedValues[HoldComplete[body], AssociationThread[locals, locals]],
	after_Association :> With[
		{
			bounds = argumentLowerBounds[lhs],
			steps = Map[Function[local, Lookup[after, Key[local]]], locals]
		},
		With[
			{
				others = Map[
					Function[argument, {First[argument], loopArgumentPiece[argument, bounds]}],
					Select[
						DeleteCases[Map[argumentPattern, lhsArguments[lhs]], None],
						Function[argument, ! MemberQ[locals, First[argument]] && ! FreeQ[{HoldComplete[test], Values[after], HoldComplete[result]}, Replace[First[argument], HoldComplete[name_] :> HoldPattern[name]]]]
					]
				]
			},
			FirstCase[
				Prepend[
					Map[Function[counter, boundedLoop[locals, initials, steps, HoldComplete[test], counter]], boundedCounters[locals, initials, steps, HoldComplete[test], bounds]],
					{locals, initials, steps, HoldComplete[test]}
				],
				{loopLocals_, loopInitials_, loopSteps_, loopTest_} :> With[
					{value = loopRecursionApplied[environment, loopLocals, loopInitials, loopSteps, loopTest, others, HoldComplete[result], Keys[Select[bounds, NonNegative]], Keys[Select[bounds, Positive]]]},
					value /; value =!= $Failed
				],
				$Failed
			]
		]
	]
]
conditionalLoopValue[___] := $Failed

(* the loop read as the recursion of its locals and of the arguments it names, with the tests loopConditions gives,
   HoldComplete[Inactive[loopApplied][name, values]], or $Failed where no decrease is proved *)
loopRecursionApplied[environment_, locals_List, initials_List, steps_List, test_HoldComplete, others_List, result_HoldComplete, naturalArguments_List, positiveArguments_List] := With[
	{
		naturals = naturalLocals[locals, initials, steps, naturalArguments, test],
		loop = Unique[whileLoop]
	},
	Replace[
		{
			Join @@ Join[Map[Function[local, localPatternPiece[local, MemberQ[naturals, local]]], locals], Map[Last, others]],
			Join @@ Join[steps, Map[First, others]],
			Join @@ Join[initials, Map[First, others]]
		},
		{HoldComplete[patterns___], HoldComplete[calls___], HoldComplete[values___]} :> Replace[
			firstLoopRecursionValue[
				environment,
				HoldComplete[loop],
				loopConditions[positiveLocals[locals, initials, steps, positiveArguments, Join[naturalArguments, naturals], test], test],
				HoldComplete[loop[patterns]],
				HoldComplete[loop[calls]],
				result
			],
			{
				value_HoldComplete :> With[{name = fullName[loop]}, Sow[name -> value, loopValue]; HoldComplete[Inactive[loopApplied][name, values]]],
				_ -> $Failed
			}
		]
	]
]

(* {counter, bound, start} of each local that every step moves up by 1 from a positive literal start, with each name of
   the left side, at least start by argumentLowerBounds, where a conjunct of the loop's test fails at counter = name
   (stopsAtQ): the counter is at most the name on every state of a run, as p of While[Mod[n, p] != 0, p++] from 2 for
   n_Integer /; n >= 2, though nothing in the loop decreases *)
boundedCounters[locals_List, initials_List, steps_List, test_HoldComplete, bounds_Association] := Catenate[MapThread[
	Function[{local, initial, step}, Replace[{initial, step}, {
		{HoldComplete[start_Integer], HoldComplete[Plus[counter_Symbol, 1] | Plus[1, counter_Symbol]]} /; start >= 1 && local === HoldComplete[counter] :> Map[
			Function[name, {local, name, start}],
			Select[Keys[bounds], Function[name, bounds[name] >= start && ! MemberQ[locals, name] && stopsAtQ[test, local, name]]]
		],
		_ -> {}
	}]],
	{locals, initials, steps}
]]

(* whether a conjunct of a loop's test is false where the counter equals the name, whatever the other locals are:
   Mod[n, p] != 0, Mod[n, p] > 0, Mod[n, p] >= 1, ! Divisible[n, p], p != n and p < n at p = n *)
stopsAtQ[test_HoldComplete, HoldComplete[counter_Symbol], HoldComplete[name_Symbol]] := AnyTrue[
	conjuncts[test],
	Function[conjunct, MatchQ[conjunct, HoldComplete[
		Unequal[Mod[name, counter], 0] | Greater[Mod[name, counter], 0] | GreaterEqual[Mod[name, counter], 1] | Not[Divisible[name, counter]] |
			Unequal[counter, name] | Unequal[name, counter] | Less[counter, name] | Greater[name, counter]
	]]]
]

(* the loop with a new local that counts down from the bound as the counter counts up, so that it is start plus the
   bound less the counter, and the test that asks it to be more than start: a measure that decreases at every step.
   The two tests agree on every state of a run, since the counter starts at most the bound, stays so while the test
   holds and the test fails where they are equal; the new local is a natural number, its step bounded below by the
   test *)
boundedLoop[locals_List, initials_List, steps_List, HoldComplete[test_], {_, bound_HoldComplete, start_Integer}] := With[
	{remaining = Unique[remainingSteps]},
	{
		Append[locals, HoldComplete[remaining]],
		Append[initials, bound],
		Append[steps, HoldComplete[remaining - 1]],
		HoldComplete[remaining > start && test]
	}
]

(* the value of the loop's recursion read through fuel with the first of the tests given whose decrease is proved, or
   None *)
firstLoopRecursionValue[environment_, held_HoldComplete, conditions_List, head_HoldComplete, recursive_HoldComplete, result_HoldComplete] := Fold[
	Function[{found, condition}, If[found =!= None, found, loopRecursionValue[environment, held, loopStatement[head, condition, recursive, result]]]],
	None,
	conditions
]

(* the loop's recursion head := If[condition, recursive, result], held, built with an inert head, since a rule renames
   the pattern names of a SetDelayed on its right side *)
loopStatement[HoldComplete[head_], HoldComplete[condition_], HoldComplete[recursive_], HoldComplete[result_]] :=
	ReplaceAll[HoldComplete[loopDefinition[head, If[condition, recursive, result]]], loopDefinition -> SetDelayed]

(* the tests to read a loop's recursion with: its own, and where some locals stay positive, the test with each of them
   at least 1 before it. The two agree on every state a run reaches, and the second gives the analysis the hypothesis
   that a quotient of such a local is smaller, which halving by EvenQ[m], m = Quotient[m, 2], needs, since at 0 it
   would never end *)
loopConditions[{}, test_HoldComplete] := {test}
loopConditions[positives_List, HoldComplete[test_]] := {
	HoldComplete[test],
	Replace[Join @@ Map[Function[local, Replace[local, HoldComplete[name_] :> HoldComplete[name >= 1]]], positives], HoldComplete[bounds__] :> HoldComplete[And[bounds, test]]]
}

(* the locals that stay positive: those among the natural names whose initial values are positive where the positive
   arguments are, less each whose value after a step is not where the locals still taken are and the loop's test
   holds, until none is *)
positiveLocals[locals_List, initials_List, steps_List, positiveArguments_List, naturalNames_List, test_HoldComplete] := With[
	{candidates = Pick[locals, MapThread[Function[{local, initial}, MemberQ[naturalNames, local] && Block[{$positiveNames = positiveArguments, $naturalNames = naturalNames}, positiveExpressionQ[initial]]], {locals, initials}]]},
	FixedPoint[
		Function[taken, Pick[locals, MapThread[Function[{local, step}, MemberQ[taken, local] && guardedPositiveQ[step, test, Join[positiveArguments, taken], naturalNames]], {locals, steps}]]],
		candidates
	]
]

(* whether a step is a positive integer where the names given are positive, the natural names natural and the test
   holds: Quotient[x, k] of a positive x where the test says that k divides x, as EvenQ[x], Divisible[x, k] or
   Mod[x, k] == 0 do, or bounds x below by a positive literal k; otherwise positiveExpressionQ *)
guardedPositiveQ[HoldComplete[Quotient[x_Symbol, divisor_Integer]], test_HoldComplete, positives_List, naturalNames_List] /;
	MemberQ[positives, HoldComplete[x]] && MemberQ[conditionDivisors[test, True, naturalNames], {HoldComplete[x], divisor}] := True
guardedPositiveQ[HoldComplete[Quotient[x_Symbol, divisor_Integer]], test_HoldComplete, _List, _List] /;
	divisor >= 1 && AnyTrue[conjuncts[test], Function[conjunct, boundedBelowQ[conjunct, HoldComplete[x], HoldComplete[divisor]]]] := True
guardedPositiveQ[step_HoldComplete, _HoldComplete, positives_List, naturalNames_List] := Block[{$positiveNames = positives, $naturalNames = naturalNames}, positiveExpressionQ[step]]

(* the value of the loop's recursion read through fuel, HoldComplete[Function[{x1, ...}, ...]], or None where no
   decrease is proved, the fuel is not read, or its reading needs declarations of its own *)
loopRecursionValue[environment_, held_HoldComplete, statement_HoldComplete] := Block[{$fuelReadings = False},
	Replace[
		Block[{$superfunctionDeadline = Min[$superfunctionDeadline, AbsoluteTime[] + budgetScaled[$fuelAnalysisTime]]},
			Quiet[decreasingArgument[held, idiomsRewritten[{statement}], environment, {"Naturals"}]]
		],
		{
			analysis_Association :> Replace[fuelStatements[held, analysis, environment], {
				{fuel_HoldComplete, statements_List} :> Replace[fuelDefinitions[environment, held, None, fuel, statements, analysis["Measure"]], {
					{definition_TypeTheoryDefinition} :> definitionValue[definition],
					_ -> None
				}],
				_ -> None
			}],
			_ -> None
		}
	]
]

(* the argument patterns of a definition's left side, each held, through HoldPattern and Condition *)
lhsArguments[HoldComplete[Verbatim[HoldPattern][lhs_]]] := lhsArguments[HoldComplete[lhs]]
lhsArguments[HoldComplete[Verbatim[Condition][lhs_, _]]] := lhsArguments[HoldComplete[lhs]]
lhsArguments[HoldComplete[_[arguments___]]] := heldParts[HoldComplete[arguments]]
lhsArguments[_] := {}

(* {HoldComplete[name], HoldComplete[pattern]} of an argument pattern of the definition with a name, or None; an integer
   pattern with a condition, n_Integer /; n >= 2, is the pattern without it, argumentLowerBounds reading the condition *)
argumentPattern[piece : HoldComplete[Verbatim[Pattern][name_Symbol, _] | Verbatim[PatternTest][Verbatim[Pattern][name_Symbol, _], _]]] := {HoldComplete[name], piece}
argumentPattern[HoldComplete[Verbatim[Condition][piece : Verbatim[Pattern][name_Symbol, Verbatim[Blank][Integer]], _]]] := {HoldComplete[name], HoldComplete[piece]}
argumentPattern[_] := None

(* the least integer each name of the left side that takes integers alone takes, HoldComplete[name] -> k: 1 for
   n_Integer?Positive, 0 for n_Integer?NonNegative, and the greatest a conjunct of a condition on the argument or on
   the whole left side gives, n >= k, n > k, Positive[n] or NonNegative[n] of a literal k, so that n_Integer /; n >= 2
   takes 2. A name with no such bound has none *)
argumentLowerBounds[lhs_HoldComplete] := With[
	{integers = DeleteDuplicates[Cases[lhs, Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]] :> HoldComplete[symbol], {0, Infinity}]]},
	Merge[
		Select[
			Join[
				Cases[lhs, Verbatim[PatternTest][Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]], Positive] :> (HoldComplete[symbol] -> 1), {0, Infinity}],
				Cases[lhs, Verbatim[PatternTest][Verbatim[Pattern][symbol_Symbol, Verbatim[Blank][Integer]], NonNegative] :> (HoldComplete[symbol] -> 0), {0, Infinity}],
				Map[conjunctLowerBound, Catenate[Map[conjuncts, Cases[lhs, Verbatim[Condition][_, condition_] :> HoldComplete[condition], {0, Infinity}]]]]
			],
			Function[bound, MemberQ[integers, Keys[bound]]]
		],
		Max
	]
]

(* HoldComplete[name] -> k of a conjunct that says that a name is at least the integer k, or Nothing *)
conjunctLowerBound[HoldComplete[GreaterEqual[name_Symbol, bound_Integer] | LessEqual[bound_Integer, name_Symbol]]] := HoldComplete[name] -> bound
conjunctLowerBound[HoldComplete[Greater[name_Symbol, bound_Integer] | Less[bound_Integer, name_Symbol]]] := HoldComplete[name] -> bound + 1
conjunctLowerBound[HoldComplete[Positive[name_Symbol]]] := HoldComplete[name] -> 1
conjunctLowerBound[HoldComplete[NonNegative[name_Symbol]]] := HoldComplete[name] -> 0
conjunctLowerBound[_] := Nothing

(* the pattern of an argument in the loop's recursion: its own, and x_Integer?NonNegative for an integer pattern that a
   condition bounds below by 0 or more, so that n of n_Integer /; n >= 2 is a natural number there *)
loopArgumentPiece[{name_HoldComplete, HoldComplete[Verbatim[Pattern][_Symbol, Verbatim[Blank][Integer]]]}, bounds_Association] /; Lookup[bounds, Key[name], -1] >= 0 :=
	localPatternPiece[name, True]
loopArgumentPiece[{_, piece_HoldComplete}, _] := piece

(* the pattern of a local in the loop's recursion, x_Integer?NonNegative for a natural number and x_Integer otherwise,
   built with an inert head, since a Pattern of the definition's own pattern name is no right side *)
localPatternPiece[HoldComplete[local_Symbol], natural_] := ReplaceAll[
	If[natural, HoldComplete[PatternTest[patternOf[local, Blank[Integer]], NonNegative]], HoldComplete[patternOf[local, Blank[Integer]]]],
	patternOf -> Pattern
]

(* the locals that are natural numbers: those whose initial values are, less each whose value after a step is not where
   the locals still taken and the natural arguments are and the loop's test holds, until none is *)
naturalLocals[locals_List, initials_List, steps_List, naturalArguments_List, test_HoldComplete] := FixedPoint[
	Function[taken, Pick[locals, MapThread[Function[{local, step}, MemberQ[taken, local] && guardedNaturalQ[step, test, Join[naturalArguments, taken]]], {locals, steps}]]],
	Pick[locals, Map[Function[initial, naturalExpressionQ[initial, naturalArguments]], initials]]
]

(* whether a step is a natural number where the names given are and the test holds: a difference x - e of such a name
   and a natural e where a conjunct of the test bounds x below by e (boundedBelowQ), as While[m >= 3, m -= 3] steps m;
   otherwise naturalExpressionQ *)
guardedNaturalQ[HoldComplete[Plus[x_Symbol, negated_]], test_HoldComplete, naturals_List] /; MemberQ[naturals, HoldComplete[x]] && subtrahend[HoldComplete[negated]] =!= None :=
	With[{subtracted = subtrahend[HoldComplete[negated]]},
		naturalExpressionQ[subtracted, naturals] && AnyTrue[conjuncts[test], Function[conjunct, boundedBelowQ[conjunct, HoldComplete[x], subtracted]]]
	]
guardedNaturalQ[step_HoldComplete, _, naturals_List] := naturalExpressionQ[step, naturals]

(* e of the negated term -e of a difference, held, or None *)
subtrahend[HoldComplete[number_Integer?Negative]] := With[{positive = -number}, HoldComplete[positive]]
subtrahend[HoldComplete[Times[-1, subtracted_]]] := HoldComplete[subtracted]
subtrahend[_] := None

(* the conjuncts of a held test *)
conjuncts[HoldComplete[And[parts__]]] := Catenate[Map[conjuncts, heldParts[HoldComplete[parts]]]]
conjuncts[held_HoldComplete] := {held}

(* whether a conjunct of a test says that x is at least e: x >= c or x > c of literals, or x >= e or x > e *)
boundedBelowQ[HoldComplete[GreaterEqual[x_, bound_Integer] | LessEqual[bound_Integer, x_]], HoldComplete[x_], HoldComplete[subtracted_Integer]] := bound >= subtracted
boundedBelowQ[HoldComplete[Greater[x_, bound_Integer] | Less[bound_Integer, x_]], HoldComplete[x_], HoldComplete[subtracted_Integer]] := bound >= subtracted - 1
boundedBelowQ[HoldComplete[GreaterEqual[x_, subtracted_] | LessEqual[subtracted_, x_] | Greater[x_, subtracted_] | Less[subtracted_, x_]], HoldComplete[x_], HoldComplete[subtracted_]] := True
boundedBelowQ[___] := False

(* whether a held Wolfram Language expression is a natural number where the names given are: a natural literal, such a
   name, sums, products, Max, Min, Quotient, Factorial, Binomial, GCD, LCM and If of those, a power of one to a natural
   literal, or to a natural exponent where the base or the exponent is positive (positiveExpressionQ), since 0^0 is
   Indeterminate, the number of digits of one in a base of at least 2, Mod by one, and Abs *)
naturalExpressionQ[held_HoldComplete, naturals_List] := Replace[held, {
	HoldComplete[number_Integer] :> number >= 0,
	HoldComplete[name_Symbol] :> MemberQ[naturals, HoldComplete[name]],
	HoldComplete[(Plus | Times | Max | Min | Quotient | Factorial | Binomial | GCD | LCM)[arguments__]] :> AllTrue[heldParts[HoldComplete[arguments]], Function[argument, naturalExpressionQ[argument, naturals]]],
	HoldComplete[Power[base_, _Integer?NonNegative]] :> naturalExpressionQ[HoldComplete[base], naturals],
	HoldComplete[Power[base_, exponent_]] :> naturalExpressionQ[HoldComplete[base], naturals] && naturalExpressionQ[HoldComplete[exponent], naturals] &&
		(positiveExpressionQ[HoldComplete[base]] || positiveExpressionQ[HoldComplete[exponent]]),
	HoldComplete[IntegerLength[number_] | IntegerLength[number_, base_Integer /; base >= 2]] :> naturalExpressionQ[HoldComplete[number], naturals],
	HoldComplete[Mod[_, modulus_]] :> naturalExpressionQ[HoldComplete[modulus], naturals],
	HoldComplete[If[_, then_, else_]] :> naturalExpressionQ[HoldComplete[then], naturals] && naturalExpressionQ[HoldComplete[else], naturals],
	HoldComplete[Abs[_]] -> True,
	_ -> False
}]


(* ::Subsection:: *)
(*Translating definitions*)


(* A reading of a symbol's definitions: {"Values", {HoldComplete[value], ...}, {HoldComplete[called], ...}}, the values
   to try in order, or a recursion, {"NaturalRecursion" | "ListRecursion", parts, calls}; None where no reading applies,
   and notRead with the reason where one applies and fails. One definition: its arguments bound by plain, head-typed or
   tested patterns, its body with a counterpart, or an If on whether a natural number argument is 0 that recurs on it *)
translatedDefinitions[held_, {definition_}] := Replace[conditionalRecursionTranslation[held, definition], None :> singleTranslation[definition, None]]
(* several: definitions that call none of them, as a chain of conditions, each literal argument the condition that the
   argument is that value; then a recursion on a list, then on a natural number, then on the values before a natural
   number, then on a natural number with literal arguments, then a chain of conditions; the reason of the first that
   applies where none reads *)
translatedDefinitions[held_, definitions : {_, __}] := With[
	{
		cases = If[ recurringDefinitionsQ[definitions], None, chainOrCatchAllTranslation[literalArgumentsAsConditions[definitions]] ],
		list = listRecursionTranslation[held, definitions]
	},
	Which[
		readingQ[cases],
		cases,
		readingQ[list],
		list,
		True,
		With[{natural = naturalRecursionTranslation[held, definitions]},
			If[ readingQ[natural],
				natural,
				With[{previous = previousValuesTranslation[held, definitions]},
					If[ readingQ[previous],
						previous,
						With[{literal = literalCasesTranslation[held, definitions]},
							If[ readingQ[literal],
								literal,
								With[{chain = If[cases === None, chainOrCatchAllTranslation[definitions], None]},
									If[ readingQ[chain],
										chain,
										With[{covered = If[cases === None, None, chainOrCatchAllTranslation[literalArgumentsAsConditions[definitions], True]]},
											If[readingQ[covered], covered,
												FirstCase[{covered, cases, list, natural, previous, literal, chain}, _notRead, notRead["Definitions", "Its definitions are no recursion on a list or a natural number, and no chain of conditions."]]
											]
										]
									]
								]
							]
						]
					]
				]
			]
		]
	]
]

readingQ[reading_] := MatchQ[reading, {"Values", _List, _List} | {"NaturalRecursion" | "PreviousValuesRecursion" | "ListRecursion", _Association, _List}]

definitionInstructions[coreForm["Definition"][_, coreForm["Program"][instructions_List], ___]] := instructions
definitionBody[coreForm["Definition"][_, _, body_, ___]] := body

(* a definition for any arguments, f[___] := value, after the others: the value where no condition of theirs holds *)
catchAllQ[definition_] := MatchQ[definitionInstructions[definition], {coreForm["MinLength"][{}, 0]}]

chainOrCatchAllTranslation[definitions_List, cover_ : False] := If[ catchAllQ[Last[definitions]],
	Replace[Catch[translatedCore[definitionBody[Last[definitions]], <||>], untranslatable, Function[{value, tag}, value]], {
		otherwise_HoldComplete :> If[ Length[definitions] == 2,
			singleTranslation[First[definitions], otherwise],
			(* Once the full reading has failed, try the fixed clauses on their shared domain.
			   The coverage check must show there is no argument left for the catch-all. *)
			If[TrueQ[cover], chainTranslation[Most[definitions], None, True], chainTranslation[Most[definitions], otherwise]]
		],
		reason_ :> reason
	}],
	chainTranslation[definitions, None, cover]
]

(* whether a value of the definitions calls or names the symbol they define *)
recurringDefinitionsQ[definitions_List] := AnyTrue[definitions, Function[definition,
	! FreeQ[definitionBody[definition], coreForm["Call"][First[definition], _] | coreForm["Global"][First[definition]]]
]]

(* The definitions as a chain of conditions reads them: each integer or string literal c at the position q of an
   argument the argument bound there, of the head the last definition but a catch-all gives it, under the condition
   that it is c, and each argument of no name bound to the name argumentq. smallName[1] := "one"; smallName[_Integer] :=
   "many" is If[argument1 == 1, "one", "many"] *)
literalArgumentsAsConditions[definitions_List] := With[
	{reference = definitionInstructions[SelectFirst[Reverse[definitions], Function[definition, ! catchAllQ[definition]], Last[definitions]]]},
	With[
		{
			heads = Association[Cases[reference, coreForm["HeadIs"][{position_Integer}, head_String] :> position -> head]],
			tested = Association[Cases[reference, coreForm["Bind"][None, local_String, {position_Integer}] :> local -> position]]
		},
		Map[
			Function[definition, literalsAsConditionsIn[
				definition,
				heads,
				Cases[reference, coreForm["Guard"][coreForm["Call"]["System`NonNegative", {coreForm["Local"][local_String /; KeyExistsQ[tested, local]]}]] :> tested[local]]
			]],
			definitions
		]
	]
]

(* a literal at a position where the last definition tests NonNegative is tested so too, so that both give the argument
   the natural numbers *)
literalsAsConditionsIn[definition : coreForm["Definition"][name_, coreForm["Program"][instructions_List], rest___], heads_Association, naturals_List] := With[
	{
		arity = FirstCase[instructions, coreForm["Length"][{}, n_Integer] :> n, None],
		conditioned = Replace[
			instructions,
			coreForm["Same"][{q_Integer}, HoldComplete[value_]] /; IntegerQ[value] || StringQ[value] :> Sequence[
				coreForm["Bind"][unnamedArgumentSource[q], "literal" <> IntegerString[q], {q}],
				If[KeyExistsQ[heads, q], coreForm["HeadIs"][{q}, heads[q]], Nothing],
				Sequence @@ If[ MemberQ[naturals, q],
					{
						coreForm["Bind"][None, "literalTested" <> IntegerString[q], {q}],
						coreForm["Guard"][coreForm["Call"]["System`NonNegative", {coreForm["Local"]["literalTested" <> IntegerString[q]]}]]
					},
					{}
				],
				coreForm["Guard"][coreForm["Call"]["System`Equal", {coreForm["Local"]["literal" <> IntegerString[q]], coreForm["Constant"][value]}]]
			],
			{1}
		]
	},
	If[ arity === None,
		definition,
		coreForm["Definition"][
			name,
			coreForm["Program"][Join[
				conditioned,
				Map[
					Function[q, coreForm["Bind"][unnamedArgumentSource[q], "argument" <> IntegerString[q], {q}]],
					Complement[Range[arity], Cases[conditioned, coreForm["Bind"][_String, _, {q_Integer}] :> q]]
				]
			]],
			rest
		]
	]
]
literalsAsConditionsIn[definition_, _, _] := definition

(* the name of an argument with no name, a symbol of this context that no value names *)
unnamedArgumentSource[q_Integer] := Context[naturalArgument] <> "argument" <> IntegerString[q]

(* One definition, with the value otherwise of a catch-all after it or None. Where it has conditions, a pattern test
   among them, its value where they hold is its body; where they do not, the catch-all's value, or, with no catch-all,
   false for a predicate, which the first value is, and the body itself for any other function, which the second is:
   the conditions are then the domain it is read on, which the definition does not keep *)
singleTranslation[definition_, otherwise_] := Catch[
	With[{clause = withGuardedTypes[clauseParts[definitionInstructions[definition]]]},
		With[{binders = subtypeBinders[chainBinders[{clause}], clause]},
			Replace[
				Reap[
					Block[{$binderTypes = Association[Map[Function[binder, binder["Symbol"] -> binder["Type"]], binders]]}, With[{locals = clauseLocals[clause, binders]},
						With[{body = translatedUnder[If[clause["Guard"] === None, {}, {guardCondition[clause, locals]}], definitionBody[definition], locals]},
							Which[
								clause["Guard"] === None, {body},
								otherwise =!= None, {conditional[translatedCore[clause["Guard"], locals], body, otherwise]},
								True, {conditional[translatedCore[clause["Guard"], locals], body, HoldComplete[False]], body}
							]
						]
					]],
					untranslatedCall
				],
				{values_List, calls_} :> {"Values", functionOfBinders[binders] /@ values, Catenate[calls]}
			]
		]
	],
	untranslatable,
	Function[{value, tag}, value]
]

(* The types the conditions of a definition alone give, with a catch-all after it or none. A conjunct that bounds an
   integer argument from below by 0, NonNegative[x], x >= 0 or x > -1, makes it a natural number and says nothing
   more. One that bounds it by 1 or more, Positive[x], x > k for k >= 0 or x >= k for k >= 1, makes it an element of
   the subtype of the natural numbers the conjunct gives: m_Integer?Positive is m ∶ {m ∶ ℕ /; m > 0}, and
   FermatPseudoprimeQ's n > 1 is n ∶ {n ∶ ℕ /; n > 1}, whose natural number n - 1 is the exponent. Those conjuncts leave
   the conditions, in "Conditions" by position, and what is left is the guard. A chain of conditions keeps its integers,
   whose later definitions take those. *)
withGuardedTypes[clause_Association] := With[
	{
		positions = Association[KeyValueMap[Function[{position, local}, local -> position], clause["Locals"]]],
		parts = conjuncts[clause["Guard"]]
	},
	With[
		{
			bounds = Map[
				Function[part, Replace[lowerBound[part], {
					{local_, bound_} /; bound >= 0 && Lookup[clause["Heads"], Lookup[positions, local, None], None] === "System`Integer" :> {positions[local], bound},
					_ -> None
				}]],
				parts
			]
		},
		Join[clause, <|
			"Naturals" -> Union[clause["Naturals"], Cases[bounds, {position_, _} :> position]],
			"Conditions" -> GroupBy[
				Select[Transpose[{parts, bounds}], Function[pair, MatchQ[Last[pair], {_, _?Positive}]]],
				Function[pair, First[Last[pair]]] -> First
			],
			"Guard" -> Replace[Pick[parts, Map[Function[bound, bound === None], bounds]], {{} -> None, {guard_} :> guard, all_ :> coreForm["Call"]["System`And", all]}]
		|>]
	]
]

(* the conjuncts of a condition: a && b in a condition is lowered to If[a, b, False, residual], as it evaluates, the
   residual its value where a test is neither True nor False, which leaves the condition unmet as False does *)
conjuncts[None] := {}
conjuncts[coreForm["Call"]["System`And", parts_List]] := Catenate[Map[conjuncts, parts]]
conjuncts[coreForm["If"][first_, second_, coreForm["Global"]["System`False"], ___]] := Join[conjuncts[first], conjuncts[second]]
conjuncts[coreForm["Level"][_, condition_]] := conjuncts[condition]
conjuncts[condition_] := {condition}

(* {local, k} for a condition that requires the local to be at least the integer k, or None *)
lowerBound[coreForm["Call"]["System`Positive", {coreForm["Local"][local_String]}]] := {local, 1}
lowerBound[coreForm["Call"]["System`NonNegative", {coreForm["Local"][local_String]}]] := {local, 0}
lowerBound[coreForm["Call"]["System`Greater", {coreForm["Local"][local_String], coreForm["Constant"][k_Integer]}]] := {local, k + 1}
lowerBound[coreForm["Call"]["System`GreaterEqual", {coreForm["Local"][local_String], coreForm["Constant"][k_Integer]}]] := {local, k}
lowerBound[coreForm["Call"]["System`Less", {coreForm["Constant"][k_Integer], coreForm["Local"][local_String]}]] := {local, k + 1}
lowerBound[coreForm["Call"]["System`LessEqual", {coreForm["Constant"][k_Integer], coreForm["Local"][local_String]}]] := {local, k}
lowerBound[_] := None

(* the binders with the subtypes their conditions give, each condition read with the binder's own name, as the
   variable of its predicate *)
subtypeBinders[binders_List, clause_Association] := MapIndexed[
	Function[{binder, index}, Replace[Lookup[clause["Conditions"], First[index], None], {
		None -> binder,
		conditions_List :> Append[binder, {
			"Type" -> subtypeOf[binder["Symbol"], Map[Function[condition, translatedCore[condition, <|clause["Locals"][First[index]] -> binder["Symbol"]|>]], conditions]],
			"Element" -> elementOf[binder["Symbol"]]
		}]
	}]],
	binders
]

subtypeOf[HoldComplete[symbol_], conditions_List] := Replace[
	Join @@ conditions,
	{HoldComplete[condition_] :> HoldComplete[Subtype[Function[{Typed[symbol, NonNegativeIntegers]}, condition]]], HoldComplete[all__] :> HoldComplete[Subtype[Function[{Typed[symbol, NonNegativeIntegers]}, And[all]]]]}
]

(* the natural number an element of a subtype holds, its part m[["m"]] named by its predicate's variable, written and
   shown as a part, m〚"m"〛, as a machine number's m[["integer"]] is *)
elementOf[HoldComplete[symbol_]] := With[{name = SymbolName[Unevaluated[symbol]]}, HoldComplete[symbol[[name]]]]

functionOfBinders[{}][term_HoldComplete] := term
functionOfBinders[binders_List][HoldComplete[term_]] :=
	Replace[Join @@ (binderSyntax /@ binders), HoldComplete[parameters___] :> HoldComplete[Function[{parameters}, term]]]

(* the locals of a clause's arguments as the binders name them, or as the natural number an element of a subtype holds *)
clauseLocals[clause_Association, binders_List] := Association[MapThread[Rule, {Values[clause["Locals"]], Map[Function[binder, Lookup[binder, "Element", binder["Symbol"]]], binders]}]]

(* If[condition, a, b], as the condition where a is true and b false, a conjunction where b is false, a disjunction
   where a is true, and a negation where a is false and b true: how && and || lower, and how a predicate's conditions
   read *)
conditional[HoldComplete[condition_], HoldComplete[True], HoldComplete[False]] := HoldComplete[condition]
conditional[HoldComplete[condition_], HoldComplete[then_], HoldComplete[False]] := HoldComplete[condition && then]
conditional[HoldComplete[condition_], HoldComplete[True], HoldComplete[otherwise_]] := HoldComplete[condition || otherwise]
conditional[HoldComplete[condition_], HoldComplete[False], HoldComplete[True]] := HoldComplete[! condition]
conditional[HoldComplete[condition_], HoldComplete[then_], HoldComplete[otherwise_]] := (
	Sow[HoldComplete[If], untranslatedCall];
	HoldComplete[If[condition, then, otherwise]]
)
(* two definitions by structural recursion on a list, f[{}] and f[{x_, rest___}], whose body calls f only on {rest}:
   {"ListRecursion", <|"Empty" -> HoldComplete[value], "Prepend" -> HoldComplete[value], "Head" -> HoldComplete[x],
   "Rest" -> HoldComplete[rest]|>, calls}, the prepend case's value naming the recursion's result recursionResult *)

(* two definitions by recursion on a natural number, f[..., 0, ...] and f[..., n_, ...], the second calling f only on n - 1,
   perhaps with n an _Integer and a condition that every n >= 1 meets (see successorGuardQ): {"NaturalRecursion", <|"Zero"
   -> HoldComplete[value], "Successor" -> HoldComplete[value], "Binders" -> {binder, ...}, "Position" -> p, "Varying" ->
   varying|>, calls}, the successor case's value of predecessor, n being predecessor + 1, and of recursionResult, the value
   at predecessor; the other arguments are the binders, by their names in the second. varying is False where the calls
   keep the other arguments as they are, and True where one changes them, as Pascal's rule b[n - 1, k - 1], the
   recursionResult then a function of the other arguments *)
naturalRecursionTranslation[_, Except[{_, _}]] := None
naturalRecursionTranslation[held_, definitions : {_, _}] := Catch[
	Replace[SortBy[definitions, Function[definition, zeroPosition[definition] === None]], {
		{zero_, successor_} /; IntegerQ[zeroPosition[zero]] && zeroPosition[successor] === None :> With[
			{
				position = zeroPosition[zero],
				zeroParts = clauseParts[DeleteCases[definitionInstructions[zero], coreForm["Same"][_, _]]],
				instructions = definitionInstructions[successor]
			},
			With[{successorParts = clauseParts[DeleteCases[instructions, coreForm["Guard"][test_ /; ! otherNaturalTestQ[test, instructions, position]]]]},
				If[ zeroParts["Arity"] =!= successorParts["Arity"] || Keys[zeroParts["Locals"]] =!= DeleteCases[Range[successorParts["Arity"]], position] ||
						! AllTrue[
							Cases[instructions, coreForm["Guard"][test_] :> test],
							Function[test, successorGuardQ[test, positionLocals[instructions, position], 1] || otherNaturalTestQ[test, instructions, position]]
						],
					Throw[naturalRecursionReason, untranslatable]
				];
				naturalRecursionReading[held, position, successorParts, definitionBody[zero], zeroParts["Locals"], definitionBody[successor]]
			]
		],
		_ :> offsetRecursionTranslation[held, definitions]
	}],
	untranslatable,
	Function[{value, tag}, value]
]

(* A single base at m > 0 and a predecessor step from m + 1, with the same domains for the other arguments.
   The recursion runs on n - m and reads n at each step as predecessor + m + 1. *)
offsetRecursionTranslation::usage = "offsetRecursionTranslation[held, definitions] reads a predecessor recursion with a positive base, or gives None."

offsetRecursionTranslation[held_, definitions_List] := Replace[
	SortBy[definitions, Function[definition, literalArgument[definition] === None]],
	{
		{base_, step_} /; MatchQ[literalArgument[base], {_Integer, _Integer?Positive}] && literalArgument[step] === None :>
			Replace[literalArgument[base], {position_, offset_} :> offsetRecursionReading[held, base, step, position, offset]],
		_ -> None
	}
]

offsetRecursionReading::usage = "offsetRecursionReading[held, base, step, position, offset] reads a predecessor recursion starting at offset in the argument at position."

offsetRecursionReading[held_, base_, step_, position_Integer, offset_Integer] := With[
	{
		baseParts = withGuardedTypes[clauseParts[DeleteCases[definitionInstructions[base], coreForm["Same"][{position}, _]]]],
		stepParts = withGuardedTypes[clauseParts[definitionInstructions[step]]]
	},
	With[{others = DeleteCases[Range[stepParts["Arity"]], position], stepBounds = recursionLowerBounds[stepParts]},
		If[ baseParts["Guard"] =!= None || stepParts["Guard"] =!= None || baseParts["Arity"] =!= stepParts["Arity"] ||
				Keys[baseParts["Locals"]] =!= others || Lookup[stepParts["Heads"], position, None] =!= "System`Integer" ||
				Lookup[stepBounds, position, None] =!= offset + 1 ||
				KeyTake[baseParts["Heads"], others] =!= KeyTake[stepParts["Heads"], others] ||
				Intersection[baseParts["Naturals"], others] =!= Intersection[stepParts["Naturals"], others] ||
				KeySort[recursionLowerBounds[baseParts]] =!= KeySort[KeyTake[stepBounds, others]],
			Throw[naturalRecursionReason, untranslatable]
		];
		With[
			{
				binders = recursionBinders[stepParts, position, naturalRecursionReason],
				domain = HoldComplete[Subtype[Function[{Typed[naturalArgument, NonNegativeIntegers]}, offset <= naturalArgument]]]
			},
			With[{typed = AssociationThread[Range[stepParts["Arity"]], subtypeBinders[Values[binders], stepParts]]},
				Replace[
					naturalRecursionReading[held, position, stepParts, definitionBody[base], baseParts["Locals"], definitionBody[step],
						KeySort[Append[typed, position -> <|"Symbol" -> HoldComplete[naturalArgument], "Type" -> domain|>]], offset
					],
					{"NaturalRecursion", parts_Association, _} /; TrueQ[parts["Varying"]] :> Throw[naturalRecursionReason, untranslatable]
				]
			]
		]
	]
]

(* The strongest lower bound of each argument constrained to a subtype, independent of the clause's local names. *)
recursionLowerBounds::usage = "recursionLowerBounds[parts] gives the greatest lower bound on each argument constrained by the clause in parts."

recursionLowerBounds[parts_Association] := Map[Function[conditions, Max[Map[Last @* lowerBound, conditions]]], parts["Conditions"]]

(* One definition whose body is an If on whether its natural number argument n is 0, f[n_] := If[n == 0, a, b], b
   calling f only on n - 1 with its other arguments as they are: the recursion that f[0] := a and f[n_] := b are. The test
   may be n == 0, n === 0, n <= 0 or n < 1, or n > 0, n != 0, n >= 1 or Positive[n] with the branches the other way; n an
   _Integer where a pattern test NonNegative or the condition n >= 0 makes it a natural number, and the If the value of
   f[n] = If[...], which remembers it. n in a is 0. None where the body is no such If or does not call f, the reason
   where it is one that does not translate *)
conditionalRecursionTranslation[held_, definition_] := With[{body = levelStripped[rememberedValue[definitionBody[definition], fullName @@ held]], instructions = definitionInstructions[definition]},
	Replace[{body, FreeQ[body, coreForm["Call" | "Continue"][fullName @@ held, _]]}, {
		{coreForm["If"][condition_, then_, otherwise_, ___], False} :> Replace[zeroTest[levelStripped[condition]], {
			{local_String, sense_String} :> Catch[
				With[{position = FirstCase[Normal[clauseParts[DeleteCases[instructions, coreForm["Guard"][_]]]["Locals"]], Verbatim[Rule][q_, local] :> q, Throw[naturalRecursionReason, untranslatable]]},
					With[{parts = clauseParts[DeleteCases[instructions, coreForm["Guard"][test_ /; ! otherNaturalTestQ[test, instructions, position]]]]},
						If[ ! AllTrue[
								Cases[instructions, coreForm["Guard"][test_] :> test],
								Function[test, naturalGuardQ[test, positionLocals[instructions, position]] || otherNaturalTestQ[test, instructions, position]]
							],
							Throw[naturalRecursionReason, untranslatable]
						];
						If[ sense === "Zero",
							naturalRecursionReading[held, position, parts, then, parts["Locals"], otherwise],
							naturalRecursionReading[held, position, parts, otherwise, parts["Locals"], then]
						]
					]
				],
				untranslatable,
				Function[{value, tag}, value]
			],
			None -> None
		}],
		_ -> None
	}]
]

(* the local an If's condition tests and whether the condition holds at 0, "Zero", or at every number above it,
   "Positive"; None for any other condition *)
zeroTest[coreForm["Call"]["System`Equal" | "System`SameQ" | "System`LessEqual", {coreForm["Local"][local_String], coreForm["Constant"][0]}]] := {local, "Zero"}
zeroTest[coreForm["Call"]["System`Equal" | "System`SameQ", {coreForm["Constant"][0], coreForm["Local"][local_String]}]] := {local, "Zero"}
zeroTest[coreForm["Call"]["System`Less", {coreForm["Local"][local_String], coreForm["Constant"][1]}]] := {local, "Zero"}
zeroTest[coreForm["Call"]["System`Greater" | "System`Unequal" | "System`UnsameQ", {coreForm["Local"][local_String], coreForm["Constant"][0]}]] := {local, "Positive"}
zeroTest[coreForm["Call"]["System`GreaterEqual", {coreForm["Local"][local_String], coreForm["Constant"][1]}]] := {local, "Positive"}
zeroTest[coreForm["Call"]["System`Positive", {coreForm["Local"][local_String]}]] := {local, "Positive"}
zeroTest[_] := None

(* the reading of a recursion on the natural number at a position: the zero case's value, its other arguments the
   locals zeroLocals gives by position and the one at the position, where it has one, 0; and the successor case's,
   under the recursion. Every argument is named, the one recurred on of no head or the head Integer *)
naturalRecursionReading[held_, position_Integer, parts_Association, zeroBody_, zeroLocals_Association, successorBody_] :=
	naturalRecursionReading[held, position, parts, zeroBody, zeroLocals, successorBody, recursionBinders[parts, position, naturalRecursionReason], 0]
naturalRecursionReading[held_, position_Integer, parts_Association, zeroBody_, zeroLocals_Association, successorBody_, binders_Association, offset_Integer] := With[
	{others = DeleteCases[Range[parts["Arity"]], position]},
	Replace[
		{
			Reap[
				translatedCore[zeroBody, Association[KeyValueMap[Function[{q, local}, local -> If[q === position, HoldComplete[offset], recursionBinderValue[binders[q]]]], zeroLocals]]],
				untranslatedCall
			],
			successorReading[held, parts, position, others, binders, successorBody, offset]
		},
		{{zeroValue_HoldComplete, zeroCalls_}, {successorValue_HoldComplete, successorCalls_, varying_}} :> {
			"NaturalRecursion",
			<|
				"Zero" -> zeroValue, "Successor" -> successorValue, "Binders" -> Values[binders],
				"Position" -> position, "Varying" -> TrueQ[varying], "History" -> (varying === "History"), "Offset" -> offset
			|>,
			Join[Catenate[zeroCalls], Catenate[successorCalls]]
		}
	]
]

(* A subtype binder supplies its underlying natural number to the Wolfram body. *)
recursionBinderValue::usage = "recursionBinderValue[binder] gives the binder's underlying element or its symbol if the binder gives no element."

recursionBinderValue[binder_Association] := Lookup[binder, "Element", binder["Symbol"]]

(* the successor case's value, its calls, and whether the recursion's result is a function of the other arguments: it
   is where the case calls f on n - 1 with other arguments that are not as they are, as Pascal's rule calls b[n - 1, k - 1],
   and then each call f[n - 1, e] is its value at e *)
successorReading[held_, parts_Association, position_Integer, others_List, binder_Association, successorBody_, offset_Integer] := With[
	{
		reading = Function[varying, Block[
			{$naturalRecursion = <|
				"Self" -> fullName @@ held, "Local" -> parts["Locals"][position], "Position" -> position,
				"Others" -> KeyTake[parts["Locals"], others], "Varying" -> varying, "Offset" -> offset
			|>},
			Append[Reap[translatedCore[successorBody, Association[Function[q, parts["Locals"][q] -> recursionBinderValue[binder[q]]] /@ others]], untranslatedCall], varying]
		]]
	},
	With[{fixed = reading[False]},
		Which[
			! MemberQ[Catenate[Extract[fixed, 2]], held], fixed,
			others =!= {}, reading[True],
			offset === 0, Replace[historySuccessorReading[held, parts["Locals"][position], levelStripped[successorBody]], None -> fixed],
			True, fixed
		]
	]
]

(* In a sum or product through n - 1, every recursive argument must select an earlier value.
   The normalized indices 0, j, n - 1 - j and n - 1 all lie in the recorded history. *)
historySuccessorReading::usage = "historySuccessorReading[held, local, core] reads a unary recurrence over a sum or product of earlier values."

historySuccessorReading[
	HoldComplete[self_Symbol], local_String,
	coreForm["Interpret"][HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, start : 0 | 1, upper_}]], bindings_List, ___]
] := With[
	{iterator = HoldComplete[index]},
	If[ iterator === HoldComplete[predecessor] || MemberQ[reboundNames[HoldComplete[body]], iterator] ||
			! FreeQ[HoldComplete[body, upper], HoldPattern[recursionHistory]],
		None,
		With[{substitutions = interpretedSubstitutions[bindings, <|local -> HoldComplete[predecessor + 1]|>]},
			If[ boundedRecursiveIndex[ReplaceAll[HoldComplete[upper - start], substitutions], iterator] === HoldComplete[predecessor],
				With[{summand = historySummand[
					If[start === 0, HoldComplete[body], ReplaceAll[HoldComplete[body], HoldPattern[index] :> index + 1]],
					HoldComplete[self], iterator, substitutions
				]},
					If[ ! FreeQ[summand, HoldPattern[self]] || FreeQ[summand, HoldPattern[recursionHistory]],
						None,
						Append[Reap[Block[
							{$binderTypes = Append[$binderTypes, iterator -> HoldComplete[NonNegativeIntegers]],
								$iterationDepth = $iterationDepth + 1},
							iteratedRecursion[operation, iterator, 0, termOfBody[summand, {HoldComplete[recursionHistory]}],
								HoldComplete[predecessor], HoldComplete[NonNegativeIntegers]]
						], untranslatedCall], "History"]
					]
				],
				None
			]
		]
	]
]
historySuccessorReading[_, _, _] := None

(* Build concrete rules outside HoldComplete, keeping unresolved recursive calls for the caller to reject. *)
historySummand::usage = "historySummand[body, self, iterator, substitutions] replaces calls at earlier indices with lookups into the recursion's history."

historySummand[body_HoldComplete, HoldComplete[self_Symbol], iterator_HoldComplete, substitutions_List] := With[
	{written = ReplaceAll[body, substitutions]},
	ReplaceAll[written, Map[
		Function[held, Replace[held,
			HoldComplete[self[argument_]] :> Replace[boundedRecursiveIndex[HoldComplete[argument], iterator], {
				HoldComplete[position_] :> (HoldPattern[Verbatim[self[argument]]] :> recursionHistory[position]),
				None -> Nothing
			}]
		]],
		DeleteDuplicates[Cases[written, call : HoldPattern[self[_]] :> HoldComplete[call], {0, Infinity}]]
	]]
]

(* Normalize a small held integer polynomial with only the predecessor and the current iterator as variables.
   Fresh symbols keep the arithmetic normalization independent of user values and definitions. *)
boundedRecursiveIndex::usage = "boundedRecursiveIndex[held, iterator] recognizes an index between zero and the predecessor throughout the range."

boundedRecursiveIndex[held_HoldComplete, iterator : HoldComplete[index_Symbol]] /;
	LeafCount[held] <= 32 && FreeQ[held, Power] && integerPolynomialQ[held, {HoldComplete[predecessor], iterator}] :=
	With[{limit = Unique[historyLimit], element = Unique[historyElement]},
		With[{
			normalized = Expand[ReleaseHold[ReplaceAll[held, {HoldPattern[predecessor] :> limit, HoldPattern[index] :> element}]]],
			complement = limit - element
		},
			Replace[normalized, {
				0 :> HoldComplete[0], limit :> HoldComplete[predecessor], element :> iterator,
				Verbatim[complement] :> HoldComplete[Subtract[predecessor, index]],
				_ -> None
			}]
		]
	]
boundedRecursiveIndex[_, _] := None

(* the binders of a recursion on the natural number at a position, by position: that argument the natural number
   naturalArgument, the others by their names and the types of their heads, or the natural numbers where a pattern test
   NonNegative of an integer gives them. Every argument is named, the one recurred on of no head or the head Integer; the
   reason given where not *)
recursionBinders[parts_Association, position_Integer, reason_notRead] := (
	If[ Keys[parts["Locals"]] =!= Range[parts["Arity"]] || ! MemberQ[{None, "System`Integer"}, Lookup[parts["Heads"], position, None]],
		Throw[reason, untranslatable]
	];
	Association[Function[q, q -> If[ q === position,
		<|"Symbol" -> HoldComplete[naturalArgument], "Type" -> HoldComplete[NonNegativeIntegers]|>,
		<|
			"Symbol" -> ToExpression[parts["Sources"][q], InputForm, HoldComplete],
			"Type" -> If[MemberQ[Lookup[parts, "Naturals", {}], q], HoldComplete[NonNegativeIntegers], headType[Lookup[parts["Heads"], q, None]]]
		|>
	]] /@ Range[parts["Arity"]]]
)

(* a pattern test NonNegative of an integer argument at a position other than the recursion's, as b_Integer?NonNegative
   in gcdFuel[k_Integer?Positive, a_Integer?NonNegative, b_Integer?NonNegative]: it gives that argument the natural
   numbers, the type of its binder *)
otherNaturalTestQ[coreForm["Call"]["System`NonNegative", {coreForm["Local"][local_String]}], instructions_List, position_Integer] := AnyTrue[
	Cases[instructions, coreForm["Bind"][None, local, {q_Integer}] :> q],
	Function[q, q =!= position && MemberQ[instructions, coreForm["HeadIs"][{q}, "System`Integer"]]]
]
otherNaturalTestQ[_, _, _] := False

(* Definitions f[0], ..., f[c - 1] of c >= 2 values and f[n_] calling f only on n - 1, ..., n - c with its other
   arguments as they are, as the Fibonacci numbers are defined: {"PreviousValuesRecursion", <|"Initial" ->
   {HoldComplete[value], ...}, "Successor" -> HoldComplete[value], "Binders" -> {binder, ...}, "Position" -> p, "Count" ->
   c|>, calls}, the successor case's value of predecessor, n being predecessor + c, and of previousValues, the c values
   before n as nested pairs, f[n - j] its part c - j. None where the definitions are not values at 0, ..., c - 1 and one
   more, the reason where they are and do not translate *)
previousValuesTranslation[held_, definitions : {_, _, __}] := With[
	{
		initial = SortBy[Select[definitions, Function[definition, literalArgument[definition] =!= None]], Function[definition, Last[literalArgument[definition]]]],
		general = Select[definitions, Function[definition, literalArgument[definition] === None]]
	},
	If[ Length[general] =!= 1 || Length[Union[Map[Function[definition, First[literalArgument[definition]]], initial]]] =!= 1 ||
			Map[Function[definition, Last[literalArgument[definition]]], initial] =!= Range[0, Length[initial] - 1],
		None,
		Catch[
			previousValuesReading[held, First[literalArgument[First[initial]]], initial, First[general]],
			untranslatable,
			Function[{value, tag}, value]
		]
	]
]
previousValuesTranslation[_, _] := None

previousValuesReading[held_, position_Integer, initial_List, general_] := With[
	{
		count = Length[initial],
		instructions = definitionInstructions[general],
		initialParts = Map[Function[definition, clauseParts[DeleteCases[definitionInstructions[definition], coreForm["Same"][_, _]]]], initial]
	},
	With[{parts = clauseParts[DeleteCases[instructions, coreForm["Guard"][_]]]},
		If[ ! AllTrue[initialParts, Function[initialPart, initialPart["Arity"] === parts["Arity"] && Keys[initialPart["Locals"]] === DeleteCases[Range[parts["Arity"]], position]]] ||
				! AllTrue[Cases[instructions, coreForm["Guard"][test_] :> test], Function[test, successorGuardQ[test, positionLocals[instructions, position], count]]],
			Throw[previousValuesReason, untranslatable]
		];
		With[{binder = recursionBinders[parts, position, previousValuesReason], others = DeleteCases[Range[parts["Arity"]], position]},
			Replace[
				{
					MapThread[
						Function[{definition, initialPart}, Reap[translatedCore[definitionBody[definition], Association[KeyValueMap[Function[{q, local}, local -> binder[q]["Symbol"]], initialPart["Locals"]]]], untranslatedCall]],
						{initial, initialParts}
					],
					Block[{$previousValues = <|"Self" -> fullName @@ held, "Local" -> parts["Locals"][position], "Position" -> position, "Others" -> KeyTake[parts["Locals"], others], "Count" -> count|>},
						Reap[translatedCore[definitionBody[general], Association[Function[q, parts["Locals"][q] -> binder[q]["Symbol"]] /@ others]], untranslatedCall]
					]
				},
				{initialValues : {{_HoldComplete, _} ..}, {successorValue_HoldComplete, successorCalls_}} :> {
					"PreviousValuesRecursion",
					<|"Initial" -> Map[First, initialValues], "Successor" -> successorValue, "Binders" -> Values[binder], "Position" -> position, "Count" -> count|>,
					Join[Catenate[Map[Function[value, Catenate[Last[value]]], initialValues]], Catenate[successorCalls]]
				}
			]
		]
	]
]

previousValuesReason = notRead[
	"Recursion",
	"Its definitions give values at 0, ..., c - 1 and recur on a natural number, but other than f[n] calling f on n - 1, ..., n - c with its other arguments as they are."
]

(* the position and the value of a definition's one literal integer argument, or None *)
literalArgument[definition_] := Replace[
	Cases[definitionInstructions[definition], coreForm["Same"][{position_Integer}, HoldComplete[value_Integer]] :> {position, value}],
	{{argument_} :> argument, _ -> None}
]

$previousValues = <||>

(* the c - j of a call on n - j, 1 <= j <= c, at the recursion's position, its other arguments as they are, which is
   the part of the values before n that it is; None for any other call *)
previousValueIndex[arguments_List] := Replace[
	Extract[arguments, $previousValues["Position"]],
	{
		coreForm["Call"]["System`Plus", {coreForm["Local"][local_String], coreForm["Constant"][back_Integer]}] /; And[
			local === $previousValues["Local"],
			-$previousValues["Count"] <= back <= -1,
			Length[arguments] === Length[$previousValues["Others"]] + 1,
			AllTrue[Normal[$previousValues["Others"]], Function[other, MatchQ[Extract[arguments, First[other]], coreForm["Local"][Last[other]] | coreForm["Evaluated"][coreForm["Local"][Last[other]]]]]]
		] :> $previousValues["Count"] + back,
		_ -> None
	}
]

(* the part of index i, from 0, of count values as nested pairs: the first of the second i times, the last the second
   count - 1 times *)
previousValuePart[count_Integer, index_Integer] := Fold[
	Function[{held, key}, Replace[held, HoldComplete[tuple_] :> HoldComplete[tuple[key]]]],
	HoldComplete[previousValues],
	Join[ConstantArray["second", index], If[index < count - 1, {"first"}, {}]]
]

(* x1, ..., xk as nested pairs, head[x1, head[x2, ..., head[x(k-1), xk]]], each held *)
nestedPairs[{last_HoldComplete}, _] := last
nestedPairs[{HoldComplete[first_], rest__HoldComplete}, head_] := Replace[nestedPairs[{rest}, head], HoldComplete[tail_] :> HoldComplete[head[first, tail]]]

(* the candidate values of a recursion on the values before, of the type "Type" gives, its argument at the recursion's
   position NonNegativeIntegers, or of the type of its value at 0, and then of the integers where that is the natural
   numbers (integerResultCandidates) *)
previousValuesCandidates[_, type_HoldComplete, parts_] := Replace[curriedParts[type, Length[parts["Binders"]]], {
	{domains_List, resultType_HoldComplete} /; Extract[domains, parts["Position"]] === HoldComplete[NonNegativeIntegers] :> {previousValuesValue[parts, resultType]},
	_ :> {}
}]
previousValuesCandidates[environment_, None, parts_] := Replace[Quiet[TypeTheoryType[Evaluate[TypeTheoryTerm @@ Append[First[parts["Initial"]], environment]]]], {
	TypeTheoryTerm[resultType_, ___] :> Prepend[
		integerResultCandidates[environment, Function[result, previousValuesValue[parts, result]], HoldComplete[resultType]],
		previousValuesValue[parts, HoldComplete[resultType]]
	],
	_ :> {}
}]

(* the recursion of the c values from m on, f[m], ..., f[m + c - 1], as nested pairs: at 0 the values given, and at
   m + 1 the values from m but the first, then the successor case's; f[n] the first of the values from n *)
previousValuesValue[parts_, resultTypeHeld_HoldComplete] := Replace[
	{
		nestedPairs[ConstantArray[resultTypeHeld, parts["Count"]], CartesianProductType],
		nestedPairs[parts["Initial"], "pair"],
		nestedPairs[Append[Map[Function[index, previousValuePart[parts["Count"], index]], Range[parts["Count"] - 1]], parts["Successor"]], "pair"],
		Join @@ (binderSyntax /@ parts["Binders"])
	},
	{HoldComplete[tupleType_], HoldComplete[initialValues_], HoldComplete[step_], HoldComplete[binders___]} :> HoldComplete[
		Function[{binders},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[number, NonNegativeIntegers]}, tupleType],
				initialValues,
				Function[{Typed[predecessor, NonNegativeIntegers], Typed[previousValues, tupleType]}, step],
				naturalArgument
			]["first"]
		]
	]
]

(* Definitions by recursion on a natural number at a position p with literal arguments, as Pascal's rule is commonly
   written, b[n_, 0] := 1; b[0, k_] := 0; b[n_, k_] := b[n - 1, k - 1] + b[n - 1, k]. Each definition is a case at 0, with
   0 at p, or a case of every n, with a pattern at p, or of every n >= 1 where a condition successorGuardQ accepts says
   so; an integer literal c at another position q is the condition that the argument is c. At 0 the cases at 0 and of
   every n apply in order, each where its conditions hold, and at n >= 1 the cases of every n and of n >= 1: b[0, k] is
   If[k == 0, 1, 0] and b[n, k] is If[k == 0, 1, b[n - 1, k - 1] + b[n - 1, k]], read as the recursion that
   naturalRecursionReading reads, by the names of the last definition, which has a pattern at each position. None where
   no definition has a literal at a position but p, which the readings before take *)
literalCasesTranslation[held_, definitions : {_, __}] := With[
	{
		literals = Cases[Map[definitionInstructions, definitions], coreForm["Same"][{position_Integer}, HoldComplete[value_]] :> {position, value}, {2}]
	},
	With[{positions = Union[Cases[literals, {position_, 0} :> position]]},
		If[ positions === {} || ! AllTrue[literals, Function[literal, IntegerQ[Last[literal]]]] || ! AnyTrue[positions, Function[position, AnyTrue[literals, Function[literal, First[literal] =!= position]]]],
			None,
			With[{readings = Map[Function[position, Catch[literalCasesReading[held, position, definitions], untranslatable, Function[{value, tag}, value]]], positions]},
				SelectFirst[readings, readingQ, First[readings]]
			]
		]
	]
]
literalCasesTranslation[_, _] := None

literalCasesReading[held_, position_Integer, definitions_List] := With[
	{general = definitionInstructions[Last[definitions]]},
	If[ ! FreeQ[general, coreForm["Same"]] || ! AllTrue[Cases[general, coreForm["Guard"][test_] :> test], Function[test, successorGuardQ[test, positionLocals[general, position], 1]]],
		Throw[literalCasesReason, untranslatable]
	];
	With[{parts = clauseParts[DeleteCases[general, coreForm["Guard"][_]]]},
		With[{cases = Map[Function[definition, literalCase[definition, position, parts]], definitions]},
			naturalRecursionReading[
				held, position, parts,
				casesChain[Select[cases, Function[case, MemberQ[{"Zero", "Every"}, case["Kind"]]]]],
				parts["Locals"],
				casesChain[Select[cases, Function[case, MemberQ[{"Every", "Successor"}, case["Kind"]]]]]
			]
		]
	]
]

literalCasesReason = notRead[
	"Recursion",
	"Its definitions recur on a natural number with literal arguments, but other than cases at 0 and cases of every n, the last with a pattern at each argument, calling f only on n - 1."
]

(* a definition as a case of the recursion on the natural number at a position: "Kind", "Zero" with 0 there, "Every"
   or "Successor" with a pattern, "Successor" where a condition of it holds only from 1; its "Condition", its other
   conditions and that each other literal argument is its value, or None; and its "Body"; each local renamed to the
   local of the general definition's parts at its position, a literal argument's at its position too *)
literalCase[definition_, position_Integer, parts_Association] := With[
	{
		zeroQ = MemberQ[definitionInstructions[definition], coreForm["Same"][{position}, HoldComplete[0]]],
		instructions = Replace[
			DeleteCases[definitionInstructions[definition], coreForm["Same"][{position}, HoldComplete[0]]],
			coreForm["Same"][{q_Integer}, HoldComplete[value_Integer]] /; q =!= position :> Sequence[
				coreForm["Bind"]["literal", "literal" <> IntegerString[q], {q}],
				coreForm["Guard"][coreForm["Call"]["System`Equal", {coreForm["Local"]["literal" <> IntegerString[q]], coreForm["Constant"][value]}]]
			],
			{1}
		]
	},
	With[{clause = clauseParts[instructions]},
		If[ clause["Arity"] =!= parts["Arity"] || Keys[clause["Locals"]] =!= If[zeroQ, DeleteCases[Range[parts["Arity"]], position], Range[parts["Arity"]]],
			Throw[literalCasesReason, untranslatable]
		];
		With[
			{
				renaming = Association[KeyValueMap[Function[{q, local}, local -> parts["Locals"][q]], clause["Locals"]]],
				tests = conjuncts[clause["Guard"]],
				recursionLocals = If[ zeroQ, {}, {clause["Locals"][position]} ]
			},
			With[
				{
					renamed = Function[core, ReplaceAll[core, coreForm["Local"][local_String] /; KeyExistsQ[renaming, local] :> coreForm["Local"][renaming[local]]]],
					successorTests = Select[tests, Function[test, successorGuardQ[test, recursionLocals, 1]]],
					naturalTests = Select[tests, Function[test, naturalGuardQ[test, recursionLocals]]]
				},
				<|
					"Kind" -> Which[zeroQ, "Zero", Complement[successorTests, naturalTests] =!= {}, "Successor", True, "Every"],
					"Condition" -> Replace[Map[renamed, Complement[tests, successorTests]], {{} -> None, {test_} :> test, all_ :> coreForm["Call"]["System`And", all]}],
					"Body" -> renamed[definitionBody[definition]]
				|>
			]
		]
	]
]

(* the cases that apply, in order, as one body: If[condition, body, ...] up to the first case with no condition *)
casesChain[cases_List] := Replace[FirstPosition[Map[Function[case, case["Condition"] === None], cases], True, None], {
	None :> Throw[literalCasesReason, untranslatable],
	{last_Integer} :> Fold[
		Function[{rest, case}, coreForm["If"][case["Condition"], case["Body"], rest]],
		Extract[cases, last]["Body"],
		Reverse[Take[cases, last - 1]]
	]
}]

(* the locals bound to the argument at a position: its name's, and a pattern test's *)
positionLocals[instructions_List, position_Integer] := Cases[instructions, coreForm["Bind"][_, local_String, {position}] :> local]

(* a condition on an argument, one of the locals given, that makes it a natural number: NonNegative, x >= 0, x > -1 *)
naturalGuardQ[test_, locals_List] := MatchQ[test, Alternatives[
	coreForm["Call"]["System`NonNegative", {coreForm["Local"][Alternatives @@ locals]}],
	coreForm["Call"]["System`GreaterEqual", {coreForm["Local"][Alternatives @@ locals], coreForm["Constant"][0]}],
	coreForm["Call"]["System`Greater", {coreForm["Local"][Alternatives @@ locals], coreForm["Constant"][-1]}]
]]

(* a condition of the recursive case that every n >= count meets, the cases below count being tried first: n > k for
   k < count, n >= k for k <= count, n != k for 0 <= k < count, Positive[n], and one that makes n a natural number *)
successorGuardQ[test_, locals_List, count_Integer] := naturalGuardQ[test, locals] || MatchQ[test, Alternatives[
	coreForm["Call"]["System`Greater", {coreForm["Local"][Alternatives @@ locals], coreForm["Constant"][k_Integer /; -1 <= k < count]}],
	coreForm["Call"]["System`GreaterEqual", {coreForm["Local"][Alternatives @@ locals], coreForm["Constant"][k_Integer /; 0 <= k <= count]}],
	coreForm["Call"]["System`Unequal", {coreForm["Local"][Alternatives @@ locals], coreForm["Constant"][k_Integer /; 0 <= k < count]}],
	coreForm["Call"]["System`Positive", {coreForm["Local"][Alternatives @@ locals]}]
]]

naturalRecursionReason = notRead[
	"Recursion",
	"Its definitions recur on a natural number, but other than f[0] and f[n] calling f only on n - 1."
]

(* the position whose argument a definition's pattern gives as 0, or None *)
zeroPosition[coreForm["Definition"][_, coreForm["Program"][instructions_List], ___]] := Replace[
	Cases[instructions, coreForm["Same"][{position_Integer}, HoldComplete[0]] :> position],
	{{position_} :> position, _ -> None}
]
zeroPosition[_] := None

$naturalRecursion = <||>

(* the candidate values of a definition by recursion on a natural number, of the type "Type" gives, its argument at the
   recursion's position NonNegativeIntegers, or of the type of its zero case, where that has no other argument, and then
   of the integers where that is the natural numbers (integerResultCandidates). Where the
   recursion's result is a function of the other arguments, its type is K1 -> ... -> B of the type given, the other
   arguments of the types it gives them, or else the type of the zero case as a function of the other arguments, each
   of which has a type: its head's, or the integers where the environment has them, on which Wolfram's arithmetic is
   the integers' *)
naturalRecursionCandidates[_, type_HoldComplete, parts_] /; TrueQ[parts["Varying"]] := Replace[curriedParts[type, Length[parts["Binders"]]], {
	{domains_List, resultType_HoldComplete} /; Extract[domains, parts["Position"]] === HoldComplete[NonNegativeIntegers] :> With[
		{otherDomains = Delete[domains, parts["Position"]]},
		{varyingRecursionValue[
			parts,
			Join @@ MapThread[typedBinder, {Delete[parts["Binders"], parts["Position"]], otherDomains}],
			Fold[Function[{codomain, domain}, Replace[{domain, codomain}, {HoldComplete[a_], HoldComplete[b_]} :> HoldComplete[a -> b]]], resultType, Reverse[otherDomains]]
		]}
	],
	_ :> {}
}]
naturalRecursionCandidates[environment_, None, parts_] /; TrueQ[parts["Varying"]] := With[
	{
		typed = Append[parts, "Binders" -> MapIndexed[
			Function[{binder, index}, If[ First[index] =!= parts["Position"] && binder["Type"] === None && constantDeclaredQ[environment, HoldComplete[Integers]], Append[binder, "Type" -> HoldComplete[Integers]], binder ]],
			parts["Binders"]
		]]
	},
	With[{others = Delete[typed["Binders"], typed["Position"]]},
		If[ AnyTrue[others, Function[binder, binder["Type"] === None]],
			{},
			With[{inner = Join @@ (binderSyntax /@ others)},
				(* held, as TypeTheoryType elaborates the function it is given; a TypeTheoryTerm evaluated first is read as elaborated *)
				Replace[{inner, typed["Zero"]}, {HoldComplete[binders___], HoldComplete[zero_]} :> Replace[Quiet[TypeTheoryType[TypeTheoryTerm[Function[{binders}, zero], environment]]], {
					TypeTheoryTerm[motiveType_, ___] :> {varyingRecursionValue[typed, inner, HoldComplete[motiveType]]},
					_ :> {}
				}]]
			]
		]
	]
]
naturalRecursionCandidates[_, type_HoldComplete, parts_] := Replace[curriedParts[type, Length[parts["Binders"]]], {
	{domains_List, resultType_HoldComplete} /; Extract[domains, parts["Position"]] === Extract[parts["Binders"], parts["Position"]]["Type"] :>
		{naturalRecursionValue[parts, resultType]},
	_ :> {}
}]
naturalRecursionCandidates[environment_, None, parts_] := Replace[Quiet[TypeTheoryType[Evaluate[TypeTheoryTerm @@ Append[parts["Zero"], environment]]]], {
	TypeTheoryTerm[resultType_, ___] :> Prepend[
		integerResultCandidates[environment, Function[result, naturalRecursionValue[parts, result]], HoldComplete[resultType]],
		naturalRecursionValue[parts, HoldComplete[resultType]]
	],
	_ :> {}
}]

(* the recursion of results in the integers, by the function that gives the value of a result type, after the one in the
   natural numbers where its value at 0 is one, and where the environment has the integers: a step that subtracts, as
   Sylvester's s^2 - s + 1 or 4 a(n - 1) - a(n - 2), is an integer where the results before are natural numbers, and
   the same step types where they are integers *)
integerResultCandidates[environment_, value_, HoldComplete[NonNegativeIntegers]] /; constantDeclaredQ[environment, HoldComplete[Integers]] :=
	{value[HoldComplete[Integers]]}
integerResultCandidates[_, _, _] := {}

(* A single typed parameter can also be written without a list of
   parameters. Compare the same domain in either notation. *)
readingDomain::usage = "readingDomain[domain] puts the typed parameter of a subtype in a list for comparison with the patterns being read."

readingDomain[HoldComplete[Subtype[Function[parameter_Typed, property_]]]] := HoldComplete[Subtype[Function[{parameter}, property]]]
readingDomain[domain_] := domain

(* the domains and the result of a type of arity arguments, A1 -> ... -> An -> B, each held; None where it has fewer *)
curriedParts[type_HoldComplete, 0] := {{}, type}
curriedParts[HoldComplete[domain_ -> codomain_], arity_Integer] := Replace[curriedParts[HoldComplete[codomain], arity - 1], {
	{domains_List, result_} :> {Prepend[domains, readingDomain[HoldComplete[domain]]], result},
	_ -> None
}]
curriedParts[_, _] := None

(* The recursor keeps all values at indices at most its current step, as a function updated at one index per step. *)
naturalRecursionValue[parts_, resultTypeHeld_HoldComplete] /; TrueQ[parts["History"]] := Replace[
	{parts["Zero"], parts["Successor"], resultTypeHeld, Join @@ (binderSyntax /@ parts["Binders"])},
	{HoldComplete[zero_], HoldComplete[successor_], HoldComplete[result_], HoldComplete[binders___]} :> HoldComplete[
		Function[{binders},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[number, NonNegativeIntegers]}, NonNegativeIntegers -> result],
				Function[{Typed[historyIndex, NonNegativeIntegers]}, zero],
				Function[{Typed[predecessor, NonNegativeIntegers], Typed[recursionHistory, NonNegativeIntegers -> result]},
					Function[{Typed[historyIndex, NonNegativeIntegers]},
						InductiveRecursor[Booleans][
							Function[{Typed[updated, Booleans]}, result],
							recursionHistory[historyIndex], successor, "equal"[historyIndex, predecessor + 1]
						]
					]
				],
				naturalArgument
			][naturalArgument]
		]
	]
]
naturalRecursionValue[parts_, resultTypeHeld_HoldComplete] := Replace[
	{parts["Zero"], parts["Successor"], resultTypeHeld, Join @@ (binderSyntax /@ parts["Binders"]), naturalRecursionArgument[parts["Offset"]]},
	{HoldComplete[zero_], HoldComplete[successor_], HoldComplete[b_], HoldComplete[binders___], HoldComplete[argument_]} :> HoldComplete[
		Function[{binders},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[number, NonNegativeIntegers]}, b],
				zero,
				Function[{Typed[predecessor, NonNegativeIntegers], Typed[recursionResult, b]}, successor],
				argument
			]
		]
	]
]

(* A recursion whose first defined input is m takes the underlying natural number less m as its step count. *)
naturalRecursionArgument::usage = "naturalRecursionArgument[offset] gives the held natural recursion argument reduced by its starting offset."

naturalRecursionArgument[0] := HoldComplete[naturalArgument]
naturalRecursionArgument[offset_Integer] := Replace[
	elementOf[HoldComplete[naturalArgument]],
	HoldComplete[value_] :> HoldComplete[Subtract[value, offset]]
]

(* the value of a recursion on a natural number whose result is a function of the other arguments, of the type
   motiveType: at 0 the zero case as a function of them, at predecessor + 1 the successor case, and f at n and k... the
   result at n applied to k... *)
varyingRecursionValue[parts_, otherBinders_HoldComplete, motiveType_HoldComplete] := Replace[
	{
		parts["Zero"], parts["Successor"], motiveType, Join @@ (binderSyntax /@ parts["Binders"]), otherBinders,
		Join @@ Map[Function[binder, binder["Symbol"]], Delete[parts["Binders"], parts["Position"]]]
	},
	{HoldComplete[zero_], HoldComplete[successor_], HoldComplete[m_], HoldComplete[binders___], HoldComplete[inner___], HoldComplete[arguments___]} :> HoldComplete[
		Function[{binders},
			InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[number, NonNegativeIntegers]}, m],
				Function[{inner}, zero],
				Function[{Typed[predecessor, NonNegativeIntegers], Typed[recursionResult, m]}, Function[{inner}, successor]],
				naturalArgument
			][arguments]
		]
	]
]

(* a binder's name with a type *)
typedBinder[binder_Association, HoldComplete[type_]] := Replace[binder["Symbol"], HoldComplete[symbol_] :> HoldComplete[Typed[symbol, type]]]

listRecursionTranslation[_, Except[{_, _}]] := None
listRecursionTranslation[held_, definitions : {_, _}] := Catch[
	Replace[SortBy[definitions, Function[definition, ! emptyListDefinitionQ[definition]]], {
		{empty_?emptyListDefinitionQ, prepend : coreForm["Definition"][_, coreForm["Program"][instructions_List], body_, ___]} :> With[
			{
				head = FirstCase[instructions, coreForm["Bind"][source_String, local_String, {1, 1}] :> {source, local}, Throw[listRecursionReason, untranslatable]],
				rest = FirstCase[instructions, coreForm["BindSequence"][source_String, local_String, {1}, 2, 0] :> {source, local}, Throw[listRecursionReason, untranslatable]]
			},
			If[ Sort[instructions[[All, 0]]] =!= Sort[coreForm /@ {"Length", "MinLength", "HeadIs", "Bind", "BindSequence"}] ||
					! MemberQ[instructions, coreForm["HeadIs"][{1}, "System`List"]],
				Throw[listRecursionReason, untranslatable]
			];
			Replace[
				{
					Reap[translatedCore[empty[[3]], <||>], untranslatedCall],
					Block[{$recursion = <|"Self" -> fullName @@ held, "Rest" -> Last[rest], "RestSymbol" -> ToExpression[First[rest], InputForm, HoldComplete]|>},
						Reap[translatedCore[body, <|Last[head] -> ToExpression[First[head], InputForm, HoldComplete]|>], untranslatedCall]
					]
				},
				{{emptyValue_HoldComplete, emptyCalls_}, {prependValue_HoldComplete, prependCalls_}} :> {
					"ListRecursion",
					<|"Empty" -> emptyValue, "Prepend" -> prependValue, "Head" -> ToExpression[First[head], InputForm, HoldComplete], "Rest" -> ToExpression[First[rest], InputForm, HoldComplete]|>,
					Join[Catenate[emptyCalls], Catenate[prependCalls]]
				}
			]
		],
		_ :> None
	}],
	untranslatable,
	Function[{value, tag}, value]
]
translatedDefinitions[_, _] := None

listRecursionReason = notRead["Recursion", "Its definitions recur on a list, but other than f[{}] and f[{x_, rest___}] calling f on {rest}."]

(* Definitions whose arguments are bound alike, each before the last with a condition, read as nested Ifs.
   The last clause is either unguarded, followed by a catch-all, or covers the remaining shared domain. *)
chainTranslation[definitions_List, otherwise_, cover_ : False] := Catch[
	With[{clauses = Map[clauseParts, Map[definitionInstructions, definitions]]},
		If[ ! AllTrue[Most[clauses], guardedQ] ||
				Length[Union[Map[Function[clause, clause["Arity"]], clauses]]] != 1,
			Throw[notRead["Definitions", "Its definitions must take the same number of arguments and each before the last needs a condition."], untranslatable]
		];
		With[{covered = guardedQ[Last[clauses]] && otherwise === None},
			If[covered && ! TrueQ[cover], Throw[notRead["Definitions", "Its last clause has a guard."], untranslatable]];
			With[{binders = If[covered, coveredChainBinders[clauses], chainBinders[clauses]]},
				Block[{$binderTypes = If[covered, Association[Map[Function[binder, binder["Symbol"] -> binder["Type"]], binders]], $binderTypes]},
					With[{guards = Map[Function[clause, guardCondition[clause, clauseLocals[clause, binders]]], Most[clauses]]},
						Replace[
							Reap[
								Fold[
									Function[{rest, entry}, Replace[entry, {clause_, body_, conditions_} :> With[{locals = clauseLocals[clause, binders]},
										conditional[translatedCore[clause["Guard"], locals], translatedUnder[conditions, body, locals], rest]
									]]],
									Block[{$branchConditions = Join[$branchConditions, Map[negatedCondition, guards]]},
										With[{last = Last[clauses], body = definitionBody[Last[definitions]]}, If[
											covered,
											With[{locals = clauseLocals[last, binders]}, translatedUnder[{guardCondition[last, locals]}, body, locals]],
											lastValue[last, body, binders, otherwise]
										]]
									],
									Reverse[Transpose[{
										Most[clauses],
										Map[definitionBody, Most[definitions]],
										Map[Function[position, Join[Map[negatedCondition, Take[guards, position - 1]], Take[guards, {position}]]], Range[Length[guards]]]
									}]]
								],
								untranslatedCall
							],
							{value_HoldComplete, calls_} :> {"Values", {functionOfBinders[binders][value]}, Catenate[calls]}
						]
					]
				]
			]
		]
	],
	untranslatable,
	Function[{value, tag}, value]
]

guardedQ[clause_Association] := clause["Guard"] =!= None

(* An exhaustive chain may end in a guarded clause. Use its common integer lower bounds as the domain and
   check the disjunction of its guards there before making the last clause the default. *)
coveredChainBinders::usage = "coveredChainBinders[clauses] reads the shared domain of a guarded chain when its clauses cover that domain."

coveredChainBinders[clauses_List] := With[
	{binders = chainBinders[Map[Function[clause, Append[clause, "Naturals" -> {}]], clauses]]},
	With[{names = Lookup[binders, "Symbol"], integers = Map[MatchQ[HoldComplete[Integers]], Lookup[binders, "Type"]]},
		With[{bounds = MapThread[Function[{position, integer}, If[integer, coveredPositionBound[clauses, position], None]], {Range[Length[names]], integers}]},
			If[ ! AllTrue[Union @@ Lookup[clauses, "Naturals"], Function[position, IntegerQ[Extract[bounds, {position}]]]] ||
				! conditionsCoverQ[
					Map[Function[clause, guardCondition[clause, clauseLocals[clause, binders]]], clauses],
					names,
					Map[IntegerQ, bounds],
					integers,
					Replace[bounds, None -> 0, {1}]
				],
				Throw[notRead["Definitions", "Its guarded clauses do not cover the shared argument types."], untranslatable]
			];
			MapThread[Function[{binder, bound}, Replace[bound, {
				None -> binder,
				0 :> Append[binder, "Type" -> HoldComplete[NonNegativeIntegers]],
				k_Integer?Positive :> Replace[binder["Symbol"], name : HoldComplete[symbol_] :> Append[binder, {
					"Type" -> subtypeOf[name, {HoldComplete[symbol >= k]}],
					"Element" -> elementOf[name]
				}]]
			}]], {binders, bounds}]
		]
	]
]

coveredPositionBound::usage = "coveredPositionBound[clauses, position] gives the strongest nonnegative lower bound shared by all clauses."

coveredPositionBound[clauses_List, position_Integer] := With[
	{bounds = Map[Function[clause, With[{local = clause["Locals"][position]},
		Max[Join[
			{If[MemberQ[clause["Naturals"], position], 0, -Infinity]},
			Cases[Map[clauseLowerBound, conjuncts[clause["Guard"]]], {name_String, k_Integer} /; name === local :> k]
		]]
	]], clauses]},
	Replace[Min[bounds], {k_Integer?NonNegative :> k, _ -> None}]
]

clauseLowerBound::usage = "clauseLowerBound[test] reads a lower bound from a guard or a literal match."

clauseLowerBound[coreForm["Call"]["System`Equal", {coreForm["Local"][local_String], coreForm["Constant"][k_Integer]}]] := {local, k}
clauseLowerBound[test_] := lowerBound[test]

(* the last definition's value, under its condition where a catch-all's value follows it *)
lastValue[clause_, body_, binders_, otherwise_] := With[{locals = clauseLocals[clause, binders]},
	If[ guardedQ[clause],
		conditional[translatedCore[clause["Guard"], locals], translatedUnder[{guardCondition[clause, locals]}, body, locals], otherwise],
		translatedCore[body, locals]
	]
]

(* The compiler tests a list pattern v : {___Integer} at the path of a single argument.
   A minimum length of one is a subtype. A sequence after a fixed prefix
   has a different starting position and does not have either type. *)
clauseParts[{
	before___, coreForm["MinLength"][{position_Integer}, minimum : 0 | 1], coreForm["HeadIs"][{position_Integer}, "System`List"],
	coreForm["Sequence"][{position_Integer}, 1, 0, "System`Integer"], after___
}] := With[{parts = clauseParts[{before, after}]},
	Append[parts, "Heads" -> Append[parts["Heads"], position -> {"System`Integer", minimum}]]
]

(* The parts of a definition's match program: its arity, the local of each argument by position, the name of each, the
   head that types it, the positions a pattern test NonNegative of an integer gives the natural numbers, and its
   conditions joined by And, or None; anything else does not translate. A pattern test x_?test binds its argument once
   more, as a local of no name, and is the condition test[x] *)
clauseParts[instructions_List] := With[
	{
		arity = FirstCase[instructions, coreForm["Length"][{}, n_Integer] :> n, Throw[notRead["Pattern", "It has a definition for any number of arguments."], untranslatable]],
		locals = KeySort[Association[Cases[instructions, coreForm["Bind"][_String, local_String, {position_Integer}] :> position -> local]]],
		heads = Association[Cases[instructions, coreForm["HeadIs"][{position_Integer}, head_String] :> position -> head]],
		tested = Association[Cases[instructions, coreForm["Bind"][None, local_String, {position_Integer}] :> local -> position]]
	},
	Replace[SelectFirst[instructions, Function[instruction, ! MatchQ[instruction, $clauseInstruction]], None], {
		None -> Null,
		instruction_ :> Throw[notRead["Pattern", "Its arguments are matched by " <> instructionDescription[instruction] <> ", which the reading does not translate."], untranslatable]
	}];
	With[{tests = Cases[instructions, coreForm["Guard"][test_] :> test]},
		With[
			{
				guards = ReplaceAll[
					Select[tests, Function[test, ! naturalTestQ[test, tested, heads]]],
					coreForm["Local"][local_String] /; KeyExistsQ[tested, local] :>
						coreForm["Local"][Lookup[locals, tested[local], Throw[notRead["Pattern", "A pattern test tests an argument with no name."], untranslatable]]]
				]
			},
			<|
				"Arity" -> arity,
				"Locals" -> locals,
				"Sources" -> Association[Cases[instructions, coreForm["Bind"][source_String, _, {position_Integer}] :> position -> source]],
				"Heads" -> heads,
				"Naturals" -> Map[Function[test, testedPosition[test, tested]], Select[tests, Function[test, naturalTestQ[test, tested, heads]]]],
				"Guard" -> Replace[guards, {{} -> None, {guard_} :> guard, all_ :> coreForm["Call"]["System`And", all]}]
			|>
		]
	]
]

(* a pattern test NonNegative of an argument whose head is Integer, which gives it the natural numbers *)
naturalTestQ[test_, tested_Association, heads_Association] := MatchQ[
	test,
	coreForm["Call"]["System`NonNegative", {coreForm["Local"][local_String /; KeyExistsQ[tested, local] && Lookup[heads, tested[local], None] === "System`Integer"]}]
]

testedPosition[coreForm["Call"][_, {coreForm["Local"][local_String]}], tested_Association] := tested[local]

$clauseInstruction = coreForm["Length"][{}, _] | coreForm["Bind"][_String | None, _String, {_Integer}] | coreForm["HeadIs"][{_Integer}, _String] | coreForm["Guard"][_]

instructionDescription[coreForm["BindSequence"][___]] := "a sequence pattern"
instructionDescription[coreForm["MinLength"][___]] := "a pattern of any number of arguments"
instructionDescription[coreForm["Same"][___]] := "a literal argument"
instructionDescription[coreForm["Bind"][_, _, position_List]] := "a pattern inside an argument, at " <> ToString[position]
instructionDescription[coreForm["HeadIs"][position_List, head_String]] := "the head " <> Last[StringSplit[head, "`"]] <> " inside an argument, at " <> ToString[position]
instructionDescription[coreForm["Kernel" | "Choose"][___]] := "a pattern the Wolfram Language searches"
instructionDescription[coreForm[name_String][___]] := "the match instruction " <> name
instructionDescription[_] := "an unknown match instruction"

(* the binders of a chain: the last definition's names, each argument typed by the head every definition gives it,
   or by the natural numbers where a pattern test NonNegative of each gives them *)
chainBinders[clauses_List] := With[{last = Last[clauses]},
	If[ ! AllTrue[clauses, Function[clause, Keys[clause["Locals"]] === Range[last["Arity"]]]],
		Throw[notRead["Pattern", "An argument of its definitions has a pattern with no name, or one named twice."], untranslatable]
	];
	Function[position, With[
		{
			heads = Union[Map[Function[clause, Lookup[clause["Heads"], position, None]], clauses]],
			naturals = Union[Map[Function[clause, MemberQ[clause["Naturals"], position]], clauses]]
		},
		If[ Length[heads] != 1 || Length[naturals] != 1,
			Throw[notRead["Pattern", "Its definitions type argument " <> IntegerString[position] <> " differently."], untranslatable]
		];
		argumentBinder[ToExpression[last["Sources"][position], InputForm, HoldComplete], First[heads], First[naturals]]
	]] /@ Range[last["Arity"]]
]

argumentBinder::usage = "argumentBinder[symbol, head, natural] gives the type and the bound value of an argument, including a nonempty integer list."

argumentBinder[name : HoldComplete[symbol_], {"System`Integer", 1}, False] := <|
	"Symbol" -> name,
	"Type" -> HoldComplete[Subtype[Function[{Typed[symbol, {Integers}]}, Length[symbol] > 0]]],
	"Element" -> elementOf[name]
|>
argumentBinder[name_, head_, natural_] := <|
	"Symbol" -> name,
	"Type" -> If[natural, HoldComplete[NonNegativeIntegers], headType[head]]
|>

emptyListDefinitionQ[coreForm["Definition"][_, coreForm["Program"][{coreForm["Length"][{}, 1], coreForm["Same"][{1}, HoldComplete[{}]]}], ___]] := True
emptyListDefinitionQ[_] := False

(* the recursion a prepend case is translated under: the symbol itself, and the rest of the list, bound as a sequence *)
$recursion = <||>

(* the candidate values of a definition by recursion on a list: its types from "Type" where given, {a} -> b, and
   otherwise of the type the empty case has, its elements of any type first and of that type then *)
listRecursionCandidates[environment_, HoldComplete[{elementType_} -> resultType_], parts_] :=
	{listRecursionValue[parts, HoldComplete[], HoldComplete[elementType], HoldComplete[resultType]]}
listRecursionCandidates[_, HoldComplete[_], _] := {}
listRecursionCandidates[environment_, None, parts_] := Replace[Quiet[TypeTheoryType[Evaluate[TypeTheoryTerm @@ Append[parts["Empty"], environment]]]], {
	TypeTheoryTerm[resultType_, ___] :> {
		listRecursionValue[parts, HoldComplete[TypedImplicit[elementType, TypeUniverse[u + 1]]], HoldComplete[elementType], HoldComplete[resultType]],
		listRecursionValue[parts, HoldComplete[], HoldComplete[resultType], HoldComplete[resultType]]
	},
	_ :> {}
}]

listRecursionValue[parts_, elementBinders_HoldComplete, elementTypeHeld_HoldComplete, resultTypeHeld_HoldComplete] := Replace[
	{parts["Empty"], parts["Prepend"], parts["Head"], parts["Rest"], elementBinders, elementTypeHeld, resultTypeHeld},
	{HoldComplete[empty_], HoldComplete[prepend_], HoldComplete[head_], HoldComplete[rest_], HoldComplete[binders___], HoldComplete[a_], HoldComplete[b_]} :> HoldComplete[
		Function[{binders, Typed[listArgument, {a}]},
			InductiveRecursor[List][
				Function[{Typed[list, {a}]}, b],
				empty,
				Function[{Typed[head, a], Typed[rest, {a}], Typed[recursionResult, b]}, prepend],
				listArgument
			]
		]
	]
]

headType[None] := None
headType["System`Integer"] := HoldComplete[Integers]
headType[{"System`Integer", 0}] := HoldComplete[{Integers}]
headType["System`Rational"] := HoldComplete[Rationals]
headType["System`String"] := HoldComplete[Strings]
headType["System`List"] := HoldComplete[{Expressions}]
headType[head_String] := Throw[
	notRead["Pattern", "An argument of head " <> Last[StringSplit[head, "`"]] <> " has no type the reading gives: give the type with \"Type\"."],
	untranslatable
]

binderSyntax[binder_] := Replace[{binder["Symbol"], binder["Type"]}, {
	{HoldComplete[symbol_], None} :> HoldComplete[symbol],
	{HoldComplete[symbol_], HoldComplete[type_]} :> HoldComplete[Typed[symbol, type]]
}]

(* the heads a body may call that TypeTheory reads itself: its arithmetic, overloaded, and list literals *)
$surfaceHeads = {"System`Plus", "System`Times", "System`Power", "System`Subtract", "System`Minus", "System`Equal", "System`Unequal", "System`Less",
	"System`LessEqual", "System`Greater", "System`GreaterEqual", "System`And", "System`Or", "System`Not", "System`List"}

(* Differences. Wolfram's a - b is the integers', negative where b > a, and the natural numbers' subtraction stops at
   0. A difference of natural numbers is read as theirs where a >= b is known: b is 0, a is a sum with a number at
   least b in it, or a condition that holds where the difference is says so, as y - x where x <= y, n - 1 after
   f[0], or m - 1 for an m of the subtype m > 0. Where a >= b is not known it is read in the integers, as Wolfram
   computes it, and it is not read where the environment declares no integers. A difference with a variable of the
   integers or the rationals, or a number other than an integer, is left as it is: elaboration reads it in their
   arithmetic *)

(* the held conditions that hold where the term being translated is: the guard of its definition, those of the
   definitions before it negated, and the condition of each If around it, negated in its second branch *)
$branchConditions = {}

(* a core term translated where held conditions hold, besides those around it *)
translatedUnder[conditions_List, core_, locals_] := Block[{$branchConditions = Join[$branchConditions, conditions]}, translatedCore[core, locals]]

negatedCondition[HoldComplete[condition_]] := HoldComplete[! condition]

(* the condition a definition's guard reads as, to read its body under; the calls in it are reaped where the guard
   is read as part of the value *)
guardCondition[clause_Association, locals_] := First[Reap[translatedCore[clause["Guard"], locals], untranslatedCall]]

(* a + -k, a + -1 b and a + -k b, as Wolfram parses a - k, a - b and a - k b, and Subtract[a, b] *)
translatedCore[coreForm["Call"][callee : "System`Plus" | "System`Subtract", arguments : {_, __}], locals_] := differenceRead[
	Replace[
		Join @@ Map[Function[argument, translatedCore[argument, locals]], arguments],
		HoldComplete[parts___] :> If[callee === "System`Plus", HoldComplete[Plus[parts]], HoldComplete[Subtract[parts]]]
	]
]

differenceRead[held : HoldComplete[Subtract[minuend_, subtrahend_]]] := differenceOf[held, HoldComplete[minuend], HoldComplete[subtrahend]]
differenceRead[held : HoldComplete[Plus[parts__]]] := With[
	{
		subtracted = Apply[Join, Prepend[Map[subtractedTerm, Cases[HoldComplete[parts], part : $subtractedPart :> HoldComplete[part], {1}]], HoldComplete[]]],
		added = DeleteCases[HoldComplete[parts], $subtractedPart, {1}]
	},
	If[ subtracted === HoldComplete[] || added === HoldComplete[],
		held,
		differenceOf[held, heldSum[added], heldSum[subtracted]]
	]
]
differenceRead[held_HoldComplete] := held

(* a part of a sum that subtracts: a negative number, or a product whose number is negative *)
$subtractedPart = (k_Integer /; k < 0) | HoldPattern[Times[k_Integer /; k < 0, __]]

(* what a part of a sum subtracts *)
subtractedTerm[HoldComplete[k_Integer]] := With[{amount = -k}, HoldComplete[amount]]
subtractedTerm[HoldComplete[Times[-1, factor_]]] := HoldComplete[factor]
subtractedTerm[HoldComplete[Times[-1, factors__]]] := HoldComplete[Times[factors]]
subtractedTerm[HoldComplete[Times[k_Integer, factors__]]] := With[{amount = -k}, HoldComplete[Times[amount, factors]]]

heldSum[HoldComplete[term_]] := HoldComplete[term]
heldSum[HoldComplete[terms__]] := HoldComplete[Plus[terms]]

differenceOf[held_HoldComplete, minuend_HoldComplete, subtrahend_HoldComplete] := Which[
	! naturalDifferenceQ[held] || knownAtLeastQ[minuend, subtrahend], held,
	TrueQ[$integerDifferences], Replace[{minuend, subtrahend}, {HoldComplete[a_], HoldComplete[b_]} :> HoldComplete["integerSubtraction"[a, b]]],
	True, Throw[
		notRead["Form", "It subtracts natural numbers where the difference may be negative, which the natural numbers' subtraction would make 0, and the environment declares no integers, in which Wolfram's difference is."],
		untranslatable
	]
]

(* whether a difference may be one of natural numbers: no variable in it a binder of the integers or the rationals,
   and no number but an integer *)
naturalDifferenceQ[held_HoldComplete] := FreeQ[held, _Rational | _Real | Divide] && NoneTrue[
	Cases[held, symbol_Symbol /; ! systemSymbolQ[symbol] :> HoldComplete[symbol], {1, Infinity}, Heads -> False],
	Function[variable, MatchQ[Lookup[$binderTypes, Key[variable], None], HoldComplete[Integers | Rationals]]]
]

(* whether a bound of a sum or a product is a natural number: a natural term, or a difference of natural terms whose
   minuend is known at least its subtrahend, as n - 1 of an n tested Positive, which the natural numbers' subtraction
   then reads as Wolfram's *)
(* Dividing a known natural difference by a positive literal
   keeps a sum or product bound in the natural numbers. *)
naturalBoundQ[HoldComplete[Quotient[numerator_, d_Integer]], iterator_HoldComplete] /; IntegerQ[Unevaluated[d]] && d > 0 :=
	naturalBoundQ[HoldComplete[numerator], iterator]

naturalBoundQ[held_HoldComplete, iterator_HoldComplete] := naturalTermQ[held, iterator] || knownNaturalDifferenceQ[held, iterator]

knownNaturalDifferenceQ[HoldComplete[Plus[parts__]], iterator_HoldComplete] := With[
	{
		subtracted = Apply[Join, Prepend[Map[subtractedTerm, Cases[HoldComplete[parts], part : $subtractedPart :> HoldComplete[part], {1}]], HoldComplete[]]],
		added = DeleteCases[HoldComplete[parts], $subtractedPart, {1}]
	},
	subtracted =!= HoldComplete[] && added =!= HoldComplete[] &&
		naturalTermQ[heldSum[added], iterator] && naturalTermQ[heldSum[subtracted], iterator] && knownAtLeastQ[heldSum[added], heldSum[subtracted]]
]
knownNaturalDifferenceQ[_HoldComplete, _HoldComplete] := False

(* whether a >= b is known where a - b is read *)
knownAtLeastQ[_HoldComplete, HoldComplete[0]] := True
knownAtLeastQ[HoldComplete[j_Integer], HoldComplete[k_Integer]] := j >= k
knownAtLeastQ[HoldComplete[Plus[___, j_Integer, ___]], HoldComplete[k_Integer]] /; j >= k := True
knownAtLeastQ[minuend_HoldComplete, HoldComplete[1]] /; positiveTermQ[minuend] := True
(* The sum includes the positive number itself. This tests that
   the same expression is subtracted, with exponent exactly one. *)
knownAtLeastQ[HoldComplete[DivisorSigma[1, x_]], HoldComplete[x_]] /;
	MemberQ[$countingConstants, HoldComplete[DivisorSigma]] && positiveTermQ[HoldComplete[x]] := True

knownAtLeastQ[minuend_HoldComplete, subtrahend_HoldComplete] := boundedAtLeastQ[minuend, subtrahend]

(* whether a >= b is known by a bound of the conditions where a - b is read or of the subtype of a's binder *)
boundedAtLeastQ[minuend_HoldComplete, subtrahend_HoldComplete] := AnyTrue[
	Join[Catenate[Map[differenceBounds, Catenate[Map[conditionBounds, $branchConditions]]]], subtypeBounds[minuend]],
	Function[bound, boundSaysQ[bound, minuend, subtrahend]]
]

(* whether a translated natural term is known positive: a positive literal, a power of a positive term to a natural
   exponent, a product of positive terms, a sum of natural terms one of which is positive, a factorial, and a term
   that the bounds say is at least 1 (boundedAtLeastQ), as m〚"m"〛 of the subtype m > 0; so 2^n - 1 of a natural n is
   the natural numbers' difference *)
positiveTermQ[HoldComplete[k_Integer]] := k >= 1
positiveTermQ[HoldComplete[Power[base_, exponent_]]] :=
	positiveTermQ[HoldComplete[base]] && ! MatchQ[HoldComplete[exponent], HoldComplete[_Integer?Negative]] && FreeQ[HoldComplete[exponent], "integerSubtraction" | "integerNegation" | _Rational]
positiveTermQ[HoldComplete[Times[factors__]]] := AllTrue[heldParts[HoldComplete[factors]], positiveTermQ]
positiveTermQ[HoldComplete[Plus[terms__]]] := FreeQ[HoldComplete[terms], $subtractedPart, {1}] && AnyTrue[heldParts[HoldComplete[terms]], positiveTermQ]
positiveTermQ[HoldComplete[_Factorial]] := True
positiveTermQ[HoldComplete[IntegerLength[number_, base_]]] :=
	MemberQ[$countingConstants, HoldComplete[IntegerLength]] && positiveTermQ[HoldComplete[number]] && knownAtLeastQ[HoldComplete[base], HoldComplete[2]]
positiveTermQ[held_HoldComplete] := boundedAtLeastQ[held, HoldComplete[1]]

(* a bound and what it says of a difference read in the integers: x - k >= c says x >= k + c, and x - y >= c for
   c >= 0 says x >= y, as the else branch of Max[n - 3, 0], If[n - 3 <= 0, 0, n - 3], has n >= 4 *)
differenceBounds[bound : {HoldComplete["integerSubtraction"[x_, k_Integer]], HoldComplete[c_Integer]}] := With[{sum = k + c}, {bound, {HoldComplete[x], HoldComplete[sum]}}]
differenceBounds[bound : {HoldComplete["integerSubtraction"[x_, y_]], HoldComplete[c_Integer]}] /; c >= 0 := {bound, {HoldComplete[x], HoldComplete[y]}}
differenceBounds[bound_List] := {bound}

(* {x, y} for each x >= y a held condition says, its conjuncts' too; x != 0 says x >= 1, as x is a natural number
   where a bound is asked *)
conditionBounds[HoldComplete[And[conditions__]]] := Catenate[Map[conditionBounds, List @@ Map[HoldComplete, HoldComplete[conditions]]]]
conditionBounds[HoldComplete[GreaterEqual[x_, y_]]] := {{HoldComplete[x], HoldComplete[y]}}
conditionBounds[HoldComplete[LessEqual[y_, x_]]] := {{HoldComplete[x], HoldComplete[y]}}
conditionBounds[HoldComplete[Greater[x_, y_]]] := {{HoldComplete[x], successorBound[HoldComplete[y]]}}
conditionBounds[HoldComplete[Less[y_, x_]]] := {{HoldComplete[x], successorBound[HoldComplete[y]]}}
conditionBounds[HoldComplete[Equal[x_, k_Integer]]] := {{HoldComplete[x], HoldComplete[k]}}
conditionBounds[HoldComplete[Equal[k_Integer, x_]]] := {{HoldComplete[x], HoldComplete[k]}}
conditionBounds[HoldComplete[Not[Less[x_, y_]]]] := conditionBounds[HoldComplete[GreaterEqual[x, y]]]
conditionBounds[HoldComplete[Not[LessEqual[x_, y_]]]] := conditionBounds[HoldComplete[Greater[x, y]]]
conditionBounds[HoldComplete[Not[Greater[x_, y_]]]] := conditionBounds[HoldComplete[LessEqual[x, y]]]
conditionBounds[HoldComplete[Not[GreaterEqual[x_, y_]]]] := conditionBounds[HoldComplete[Less[x, y]]]
conditionBounds[HoldComplete[Not[Equal[x_, 0] | Equal[0, x_]] | Unequal[x_, 0] | Unequal[0, x_]]] := {{HoldComplete[x], HoldComplete[1]}}
conditionBounds[HoldComplete[Positive[x_]]] := {{HoldComplete[x], HoldComplete[1]}}
conditionBounds[_HoldComplete] := {}

(* x > y as a bound: x >= k + 1 for a number k, x >= y for any other y *)
successorBound[HoldComplete[k_Integer]] := With[{next = k + 1}, HoldComplete[next]]
successorBound[held_HoldComplete] := held

(* the bounds the subtype of a binder gives the natural number its element holds, as m〚"m"〛 >= 1 for
   m ∶ {m ∶ ℕ /; m > 0} *)
subtypeBounds[element : HoldComplete[Part[symbol_Symbol, _String]]] := Replace[Lookup[$binderTypes, Key[HoldComplete[symbol]], None], {
	HoldComplete[Subtype[Function[{Typed[variable_Symbol, NonNegativeIntegers]}, condition_]]] :>
		Cases[conditionBounds[HoldComplete[condition]], {HoldComplete[variable], bound_} :> {element, bound}],
	_ -> {}
}]
subtypeBounds[_HoldComplete] := {}

(* whether a bound x >= y says a >= b: x is a, and y is b or a number at least b *)
boundSaysQ[{bounded_HoldComplete, bound_HoldComplete}, minuend_HoldComplete, subtrahend_HoldComplete] :=
	bounded === minuend && (bound === subtrahend || MatchQ[{bound, subtrahend}, {HoldComplete[j_Integer], HoldComplete[k_Integer]} /; j >= k])

(* under a recursion on a list, f[{rest}] is the recursion's result and {rest} the rest of the list; rest alone is a
   sequence, which has no counterpart *)
translatedCore[coreForm["Call"][self_String, {coreForm["Call"]["System`List", {coreForm["Local"][rest_String]}]}], _] /; self === $recursion["Self"] && rest === $recursion["Rest"] :=
	HoldComplete[recursionResult]
translatedCore[coreForm["Call"]["System`List", {coreForm["Local"][rest_String]}], _] /; rest === $recursion["Rest"] := $recursion["RestSymbol"]
(* under a recursion on a natural number n, f[n - 1] is the recursion's result and n is predecessor + 1 *)
translatedCore[coreForm["Call"][self_String, arguments_List], _] /; self === $naturalRecursion["Self"] && naturalRecursiveCallQ[arguments] := HoldComplete[recursionResult]
(* where the result is a function of the other arguments, f[n - 1, e] is its value at e *)
translatedCore[coreForm["Call"][self_String, arguments_List], locals_] /; self === $naturalRecursion["Self"] && TrueQ[$naturalRecursion["Varying"]] && predecessorCallQ[arguments] :=
	Replace[
		Join @@ Map[Function[argument, translatedCore[argument, locals]], Delete[arguments, $naturalRecursion["Position"]]],
		HoldComplete[values___] :> HoldComplete[recursionResult[values]]
	]
translatedCore[coreForm["Local"][local_String], _] /; local === $naturalRecursion["Local"] :=
	With[{increment = $naturalRecursion["Offset"] + 1}, HoldComplete[predecessor + increment]]
(* under a recursion on the c values before n, f[n - j] is their part c - j and n is predecessor + c *)
translatedCore[coreForm["Call"][self_String, arguments_List], _] /; self === $previousValues["Self"] && IntegerQ[previousValueIndex[arguments]] :=
	previousValuePart[$previousValues["Count"], previousValueIndex[arguments]]
translatedCore[coreForm["Local"][local_String], _] /; local === $previousValues["Local"] := With[{count = $previousValues["Count"]}, HoldComplete[predecessor + count]]

(* a call on n - 1 at the recursion's position, and on each other argument as it is *)
naturalRecursiveCallQ[arguments_List] := And[
	! TrueQ[$naturalRecursion["Varying"]],
	predecessorCallQ[arguments],
	AllTrue[Normal[$naturalRecursion["Others"]], Function[other, MatchQ[levelStripped[Extract[arguments, First[other]]], coreForm["Local"][Last[other]] | coreForm["Evaluated"][coreForm["Local"][Last[other]]]]]]
]

(* a call on n - 1 at the recursion's position, with as many arguments as f takes; a call in last position has its
   arguments at a level *)
predecessorCallQ[arguments_List] := And[
	Length[arguments] === Length[$naturalRecursion["Others"]] + 1,
	MatchQ[levelStripped[Extract[arguments, $naturalRecursion["Position"]]], coreForm["Call"]["System`Plus", {coreForm["Local"][$naturalRecursion["Local"]], coreForm["Constant"][-1]}]]
]

(* an If whose condition is True is its first branch: Which[c1, v1, ..., True, v] lowers to Ifs whose last has the
   condition True and the branch Null, which is never taken *)
translatedCore[coreForm["If"][condition_, then_, _, ___], locals_] /; MatchQ[levelStripped[condition], coreForm["Global"]["System`True"] | coreForm["Constant"][True]] :=
	translatedCore[then, locals]
(* Max and Min of two values are the If that picks one, of more the first two's then the next, and Abs is the If on the
   sign: definitions by cases, which the prover splits, where Wolfram computed them and the kernel never did *)
translatedCore[coreForm["Call"]["System`Max", {first_, second_}], locals_] /; $branchingCallsAsCases :=
	translatedCore[coreForm["If"][coreForm["Call"]["System`LessEqual", {first, second}], second, first], locals]
translatedCore[coreForm["Call"]["System`Min", {first_, second_}], locals_] /; $branchingCallsAsCases :=
	translatedCore[coreForm["If"][coreForm["Call"]["System`LessEqual", {first, second}], first, second], locals]
translatedCore[coreForm["Call"][extremum : "System`Max" | "System`Min", {first_, second_, rest__}], locals_] /; $branchingCallsAsCases :=
	translatedCore[coreForm["Call"][extremum, {coreForm["Call"][extremum, {first, second}], rest}], locals]
translatedCore[coreForm["Call"]["System`Abs", {value_}], locals_] /; $branchingCallsAsCases :=
	translatedCore[coreForm["If"][coreForm["Call"]["System`GreaterEqual", {value, coreForm["Constant"][0]}], value, coreForm["Call"]["System`Minus", {value}]], locals]
(* If in a body, its branches the last value of their steps; && and || lower to it, with True and False as branches.
   Each branch is read where it is taken, the first where the condition holds and the second where it does not, which
   a difference in it may need *)
translatedCore[coreForm["If"][condition_, then_, otherwise_, ___], locals_] := With[{test = translatedCore[condition, locals]},
	conditional[test, translatedUnder[{test}, then, locals], translatedUnder[{negatedCondition[test]}, otherwise, locals]]
]
translatedCore[coreForm["Global"]["System`True"], _] := HoldComplete[True]
translatedCore[coreForm["Global"]["System`False"], _] := HoldComplete[False]
translatedCore[coreForm["Constant"][value : True | False], _] := HoldComplete[value]
(* a call in last position, which the compiler lowers apart, is a call *)
translatedCore[coreForm["Continue"][callee_String, arguments_List], locals_] := translatedCore[coreForm["Call"][callee, arguments], locals]
(* the sameness of two values of the types a definition gives is their equality *)
translatedCore[coreForm["Call"]["System`SameQ", {left_, right_}], locals_] := translatedCore[coreForm["Call"]["System`Equal", {left, right}], locals]
translatedCore[coreForm["Call"]["System`UnsameQ", {left_, right_}], locals_] := translatedCore[coreForm["Call"]["System`Unequal", {left, right}], locals]
(* the signs as comparisons with 0, as the patterns x_?Positive and x_?NonNegative test them *)
translatedCore[coreForm["Call"]["System`Positive", {x_}], locals_] := translatedCore[coreForm["Call"]["System`Greater", {x, coreForm["Constant"][0]}], locals]
translatedCore[coreForm["Call"]["System`NonNegative", {x_}], locals_] := translatedCore[coreForm["Call"]["System`GreaterEqual", {x, coreForm["Constant"][0]}], locals]
translatedCore[coreForm["Call"]["System`Negative", {x_}], locals_] := translatedCore[coreForm["Call"]["System`Less", {x, coreForm["Constant"][0]}], locals]
translatedCore[coreForm["Call"]["System`NonPositive", {x_}], locals_] := translatedCore[coreForm["Call"]["System`LessEqual", {x, coreForm["Constant"][0]}], locals]
translatedCore[coreForm["Steps"][{coreForm["Rewritten"][] ..., last_}], locals_] := translatedCore[last, locals]
translatedCore[coreForm["Evaluated"][core_], locals_] := translatedCore[core, locals]

(* A sequence of first assignments to compiler locals can be read by substituting each value in the steps after it.
   The reader still visits every right-hand side, even where no later step reads its local. *)
translatedCore[coreForm["Steps"][steps : {_, __}], locals_] :=
	translatedCore[Last[steps], Fold[Function[{bound, step}, bindingStep[levelStripped[step], bound]], locals, Most[steps]]]

bindingStep::usage = "bindingStep[step, locals] updates the translated locals for one pure binding step."

bindingStep[coreForm["Rewritten"][], locals_Association] := locals
bindingStep[coreForm["SetLocal"][name_String, coreForm["FreshSymbol"][_, "Unread"]], locals_Association] /; ! KeyExistsQ[locals, name] := locals
bindingStep[coreForm["SetLocal"][name_String, value_], locals_Association] /; ! KeyExistsQ[locals, name] :=
	Append[locals, name -> translatedCore[value, locals]]
bindingStep[step_, _] :=
	Throw[notRead["Form", "Its body has a compiler step that is not a first binding of a local: " <> formDescription[step] <> "."], untranslatable]

(* f[n] = value in a definition of f, which remembers the value it gives: the value *)
translatedCore[form : coreForm["Let"][___], locals_] /; $formalizing =!= {} && rememberedValue[form, fullName @@ Last[$formalizing]] =!= form :=
	translatedCore[rememberedValue[form, fullName @@ Last[$formalizing]], locals]

(* Let evaluates its value in the outer scope and passes that value to the body under its local name. *)
translatedCore[form : coreForm["Let"][name_String, value_, body_], locals_] /;
	$formalizing === {} || rememberedValue[form, fullName @@ Last[$formalizing]] === form :=
	translatedCore[body, Append[locals, name -> translatedCore[value, locals]]]

(* the value of the body f[n] = value of the function self, or the body as it is *)
rememberedValue[coreForm["Let"][assigned_String, value_, coreForm["Let"][_String, _, coreForm["Associate"][self_String, _, coreForm["Local"][assigned_String], ___]]], self_String] := value
rememberedValue[body_, _] := body
translatedCore[coreForm["Local"][local_String], locals_] := Lookup[locals, local, Throw[notRead["Form", "Its body uses a variable that its patterns do not bind."], untranslatable]]
translatedCore[coreForm["Constant"][constant_Integer], _] := HoldComplete[constant]
translatedCore[coreForm["Constant"][constant_Rational], _] := HoldComplete[constant]
(* a string literal: the list of its character codes where strings are that, as in TypeTheoryEnvironment["WolframLanguage"],
   and otherwise a constant of the type Strings named by its InputForm *)
translatedCore[coreForm["Constant"][text_String], _] /; TrueQ[$codedStrings] := Replace[ToCharacterCode[text, "Unicode"], {
	{} :> HoldComplete["string"[Typed[{}, {NonNegativeIntegers}]]],
	codes_ :> HoldComplete @@ {"string"[codes]}
}]
translatedCore[coreForm["Constant"][text_String], _] := With[{literal = ToString[text, InputForm]}, Sow[HoldComplete[literal], untranslatedCall]; HoldComplete[literal]]
translatedCore[coreForm["Level"][_, core_], locals_] := translatedCore[core, locals]
(* TypeHint[e, type] is e, as it evaluates: its type is the compiler's, which says how e is stored, not what it is *)
translatedCore[coreForm["Call"]["System`TypeHint", {expression_, _}], locals_] := translatedCore[expression, locals]
(* ExtendedGCD's nested pair can be read by its structural projections. *)
translatedCore[coreForm["Call"]["System`Part", {value_, index_, rest___}], locals_] /;
	extendedGCDSourceQ[value, locals] && MatchQ[Map[levelStripped, {index, rest}],
		{coreForm["Constant"][1 | 2]} | {coreForm["Constant"][2], coreForm["Constant"][1 | 2]}
	] := Fold[
		Function[{part, operation}, Replace[{part, levelStripped[operation]},
			{HoldComplete[term_], coreForm["Constant"][position_]} :> HoldComplete[term[[position]]]
		]],
		translatedCore[value, locals],
		{index, rest}
	]

extendedGCDSourceQ::usage = "extendedGCDSourceQ[core, locals] tests whether a structural projection starts at an ExtendedGCD pair."

extendedGCDSourceQ[coreForm["Call"]["System`ExtendedGCD", {_, _}], _] := True
extendedGCDSourceQ[coreForm["Call"]["System`Part", {term_, index_}], locals_] /;
	MatchQ[levelStripped[index], coreForm["Constant"][2]] := extendedGCDSourceQ[term, locals]
extendedGCDSourceQ[coreForm["Local"][local_String], locals_] := MatchQ[
	Lookup[locals, local, None],
	HoldComplete[ExtendedGCD[_, _] | Part[ExtendedGCD[_, _], 2]]
]
extendedGCDSourceQ[(coreForm["Level"][_, body_] | coreForm["Evaluated"][body_]), locals_] := extendedGCDSourceQ[body, locals]
extendedGCDSourceQ[_, _] := False

translatedCore[coreForm["Call"][callee : "System`MultiplicativeOrder" | "System`ModularInverse", {a_, m_}], locals_] := Replace[
	{translatedCore[a, locals], translatedCore[m, locals]},
	{first : HoldComplete[base_], second : HoldComplete[modulus_]} :> With[
		{operation = If[callee === "System`MultiplicativeOrder", MultiplicativeOrder, ModularInverse]},
		If[ positiveTermQ[second] && coprimeArgumentsQ[first, second],
			Sow[HoldComplete[operation], untranslatedCall]; HoldComplete[operation[base, modulus]],
			Throw[notRead["Domain", "Its body calls " <> Last[StringSplit[callee, "`"]] <> " outside a known positive modulus and coprime arguments."], untranslatable]
		]
	]
]

(* ChineseRemainder[{r1, ..., rk}, {m1, ..., mk}] of k >= 1 listed residues and as many listed moduli, as the library's,
   where Wolfram's has a value: where every modulus is known positive and every two known coprime, so that any residues
   have a solution, or where all are literals for which Wolfram's evaluates to an integer. Elsewhere Wolfram's may stay
   unevaluated, where the library's is 0, and so may any other form of the call *)
translatedCore[coreForm["Call"]["System`ChineseRemainder", {residues_, moduli_}], locals_] := Replace[
	{translatedCore[residues, locals], translatedCore[moduli, locals]},
	{
		{first : HoldComplete[{residueTerms__}], second : HoldComplete[{moduliTerms__}]} /;
			Length[heldParts[HoldComplete[residueTerms]]] === Length[heldParts[HoldComplete[moduliTerms]]] && solvableCongruencesQ[first, second] :> (
			Sow[HoldComplete[ChineseRemainder], untranslatedCall];
			HoldComplete[ChineseRemainder[{residueTerms}, {moduliTerms}]]
		),
		_ :> Throw[notRead["Domain", $chineseRemainderRefusal], untranslatable]
	}
]
translatedCore[coreForm["Call"]["System`ChineseRemainder", _], _] := Throw[notRead["Domain", $chineseRemainderRefusal], untranslatable]

$chineseRemainderRefusal = "Its body calls ChineseRemainder where its congruences are not known to have a solution."

solvableCongruencesQ::usage = "solvableCongruencesQ[residues, moduli] tests whether held lists of congruences are known to have a solution where they occur."

solvableCongruencesQ[HoldComplete[residues : {__Integer}], HoldComplete[moduli : {__Integer}]] /; IntegerQ[Quiet[ChineseRemainder[residues, moduli]]] := True
solvableCongruencesQ[_HoldComplete, HoldComplete[{moduli__}]] := With[{terms = heldParts[HoldComplete[moduli]]},
	AllTrue[terms, positiveTermQ] && AllTrue[Subsets[terms, {2}], Apply[coprimeArgumentsQ]]
]

coprimeArgumentsQ::usage = "coprimeArgumentsQ[a, m] tests whether held integers are known coprime where their call occurs."

coprimeArgumentsQ[HoldComplete[a_Integer], HoldComplete[m_Integer]] := CoprimeQ[a, m]
coprimeArgumentsQ[HoldComplete[a_], HoldComplete[m_]] := AnyTrue[
	$branchConditions,
	MatchQ[HoldComplete[Equal[GCD[a, m] | GCD[m, a], 1] | Equal[1, GCD[a, m] | GCD[m, a]]]]
]

(* The singleton step returns its entry. At a longer list, compare it
   with the best of the remaining entries. The empty branch is never
   compared with an entry and the subtype excludes the empty input. *)
listReduction::usage = "listReduction[operation, numbers, list] gives the total, total absolute value, minimum or maximum of a list of integers or rationals."

listReduction[operation : integerListMinimum | integerListMaximum, numbers_, HoldComplete[list_]] := With[
	{preferred = If[operation === integerListMaximum, Greater, Less]},
	HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {numbers}]}, numbers], 0,
			Function[{Typed[item, numbers], Typed[tail, {numbers}], Typed[best, numbers]},
				If[Length[tail] == 0, item, If[preferred[item, best], item, best]]
			], list
		]
	]
]
listReduction[operation : integerListTotal | integerListAbsoluteTotal, numbers_, HoldComplete[list_]] := Replace[
	{If[numbers === Integers, HoldComplete["integerOfNatural"[0], "integerAddition"], HoldComplete[Typed[0, Rationals], Plus]],
		If[operation === integerListAbsoluteTotal, HoldComplete[Abs[item]], HoldComplete[item]]},
	{HoldComplete[zero_, plus_], HoldComplete[entry_]} :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {numbers}]}, numbers], zero,
			Function[{Typed[item, numbers], Typed[tail, {numbers}], Typed[total, numbers]}, plus[entry, total]],
			list
		]
	]
]

translatedCore[coreForm["CallDynamic"][head_, {argument_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[
		integerListMinimum | integerListMaximum | integerListTotal | integerListAbsoluteTotal]], ___]] :=
	Replace[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[operation_]], ___] :>
		listReduction[operation, Integers, translatedCore[argument, locals]]]

(* Count each entry at its last occurrence. Equality of exact integers gives
   the same classes as SameQ in DeleteDuplicates. *)
distinctIntegerCount::usage = "distinctIntegerCount[list] counts the entries of an integer list that do not occur later."

distinctIntegerCount[HoldComplete[list_]] := Replace[
	membershipTerm[HoldComplete[following], HoldComplete[candidate], Integers],
	HoldComplete[repeated_] :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {Integers}]}, NonNegativeIntegers],
			0,
			Function[{Typed[candidate, Integers], Typed[following, {Integers}], Typed[count, NonNegativeIntegers]},
				If[repeated, count, count + 1]
			],
			list
		]
	]
]

translatedCore[coreForm["CallDynamic"][head_, {argument_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerListDistinctCount]], ___]] :=
	distinctIntegerCount[translatedCore[argument, locals]]

(* An increasing progression of length k needs at least k entries.
   For a candidate first pair x < y, check the terms with indices
   2 through k - 1 by membership in the original list. *)
progressionTerms::usage = "progressionTerms[list, count] tests for the remaining terms of the progression beginning with x and y."

progressionTerms[list_HoldComplete, HoldComplete[size_]] := Replace[
	membershipTerm[list, HoldComplete[x + "integerOfNatural"[index + 2] (y - x)], Integers],
	HoldComplete[present_] :> HoldComplete[
		InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[index, NonNegativeIntegers]}, NonNegativeIntegers], 1,
			Function[{Typed[index, NonNegativeIntegers], Typed[previous, NonNegativeIntegers]},
				If[previous == 0, 0, If[present, 1, 0]]
			],
			size - 2
		] == 1
	]
]

translatedCore[coreForm["CallDynamic"][head_, {list_, count_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[progressionOccurs]], ___]] :=
	With[{items = translatedCore[list, locals], size = translatedCore[count, locals]},
		Replace[{items, size, progressionTerms[items, size]},
			{HoldComplete[values_], HoldComplete[length_], HoldComplete[allPresent_]} :> HoldComplete[
				If[length > Length[values], 0,
					InductiveRecursor[List][
						Function[{Typed[l, {Integers}]}, NonNegativeIntegers], 0,
						Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[first, NonNegativeIntegers]},
							InductiveRecursor[List][
								Function[{Typed[l, {Integers}]}, NonNegativeIntegers], first,
								Function[{Typed[y, Integers], Typed[ys, {Integers}], Typed[second, NonNegativeIntegers]},
									If[x < y, If[allPresent, 1, second], second]
								], values
							]
						], values
					]
				] == 1
			]
		]
	]

(* Each recursive value compares the remaining left sequence with
   an arbitrary right sequence. Inspect its head only if it exists. *)
translatedCore[coreForm["CallDynamic"][head_, {first_, second_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[sequenceOrder]], ___]] :=
	Replace[{translatedCore[first, locals], translatedCore[second, locals]}, {
		{HoldComplete[left_], HoldComplete[right_]} :> HoldComplete[
			InductiveRecursor[List][
				Function[{Typed[l, {Integers}]}, {Integers} -> Integers],
				Function[{Typed[other, {Integers}]}, If[Length[other] == 0, Typed[0, Integers], -1]],
				Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[previous, {Integers} -> Integers], Typed[other, {Integers}]},
					InductiveRecursor[List][
						Function[{Typed[l, {Integers}]}, Integers], Typed[1, Integers],
						Function[{Typed[y, Integers], Typed[ys, {Integers}], Typed[unused, Integers]},
							If[x == y, previous[ys], If[x < y, Typed[1, Integers], -1]]
						], other
					]
				], left
			][right]
		]
	}]

integerListPositions::usage = "integerListPositions marks the integers from zero up to the length of a list less one."

(* The ordinal of the first entry is zero. Recursion over the length
   builds the ordinals in descending order. An empty list gives {}. *)
translatedCore[coreForm["CallDynamic"][head_, {list_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerListPositions]], ___]] :=
	Replace[translatedCore[list, locals], HoldComplete[items_] :> HoldComplete[
		Reverse[InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[step, NonNegativeIntegers]}, {Integers}], {},
			Function[{Typed[step, NonNegativeIntegers], Typed[earlier, {Integers}]},
				Prepend[Typed[step, Integers]][earlier]
			],
			Length[items]
		]]
	]]

residueClassCount::usage = "residueClassCount marks the number of distinct residues of a list of integers at a positive modulus."
missingPrimeResidues::usage = "missingPrimeResidues marks a test for a missing residue at every prime up to a bound."

(* Each residue modulo a positive integer k is between 0 and k - 1.
   Fewer than k classes means at least one of the classes is missing. *)
residueCountTerm::usage = "residueCountTerm[list, modulus] counts the distinct residues of the entries of list."

residueCountTerm[HoldComplete[list_], HoldComplete[modulus_]] := distinctIntegerCount[HoldComplete[
	Map[Function[{Typed[entry, Integers]}, "integerMod"[entry, "integerOfNatural"[modulus]]], list]
]]

translatedCore[coreForm["CallDynamic"][head_, {argument_, modulus_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[residueClassCount]], ___]] :=
	residueCountTerm[translatedCore[argument, locals], translatedCore[modulus, locals]]

translatedCore[coreForm["CallDynamic"][head_, {argument_, limit_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[missingPrimeResidues]], ___]] :=
	Replace[{residueCountTerm[translatedCore[argument, locals], HoldComplete[prime]], translatedCore[limit, locals]},
		{HoldComplete[count_], HoldComplete[bound_]} :> HoldComplete[
			ForAll[{Typed[prime, NonNegativeIntegers]}, Implies[1 <= prime && prime <= bound, ! PrimeQ[prime] || count < prime]]
		]
	]

(* The recursive value takes the previous entry and a flag which is zero
   at the first entry alone. The square is nonnegative, so the first part
   of its normal pair is its value as a natural number. *)
translatedCore[coreForm["CallDynamic"][head_, {argument_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerListVariation]], ___]] :=
	Replace[translatedCore[argument, locals], HoldComplete[list_] :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {Integers}]}, Integers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[previous, Integers], Typed[seen, NonNegativeIntegers]}, 0],
			Function[{Typed[item, Integers], Typed[tail, {Integers}], Typed[rest, Integers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[previous, Integers], Typed[seen, NonNegativeIntegers]},
					If[seen == 0, 0, "integerNormalPair"["integerPower"["integerSubtraction"[item, previous], 2]]["first"]] + rest[item, 1]
				]
			],
			list
		][0, 0]
	]]

translatedCore[coreForm["CallDynamic"][head_, {argument_, exponent_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerListPowerSum]], ___]] :=
	Replace[{translatedCore[argument, locals], translatedCore[exponent, locals]}, {HoldComplete[list_], HoldComplete[k_]} :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {Integers}]}, Integers],
			"integerOfNatural"[0],
			Function[{Typed[item, Integers], Typed[tail, {Integers}], Typed[total, Integers]},
				"integerAddition"["integerPower"[item, k], total]
			],
			list
		]
	]]

(* Inserting one value leaves equal entries in place. Otherwise insert
   before the first larger entry, or at the end if there is none. *)
insertInOrder::usage = "insertInOrder[value, list] gives the term inserting an integer in an increasing list of distinct integers."

insertInOrder[HoldComplete[value_], HoldComplete[list_]] := HoldComplete[
	InductiveRecursor[List][
		Function[{Typed[items, {Integers}]}, {Integers}],
		{value},
		Function[{Typed[item, Integers], Typed[tail, {Integers}], Typed[inserted, {Integers}]},
			If[value < item, Prepend[value][Prepend[item][tail]], If[value == item, Prepend[item][tail], Prepend[item][inserted]]]
		],
		list
	]
]

translatedCore[coreForm["CallDynamic"][head_, {argument_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerListUnion]], ___]] :=
	Replace[{translatedCore[argument, locals], insertInOrder[HoldComplete[next], HoldComplete[sorted]]}, {
		{HoldComplete[list_], HoldComplete[step_]} :> HoldComplete[
			InductiveRecursor[List][
				Function[{Typed[items, {Integers}]}, {Integers}], {},
				Function[{Typed[next, Integers], Typed[tail, {Integers}], Typed[sorted, {Integers}]}, step],
				list
			]
		]
	}]

translatedCore[coreForm["CallDynamic"][head_, {first_, second_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerPairSums]], ___]] :=
	integerSumset[translatedCore[first, locals], translatedCore[second, locals]]

integerSumset::usage = "integerSumset[first, second] gives the sorted set of pairwise sums of two lists of integers."

integerSumset[first_HoldComplete, second_HoldComplete] :=
	Replace[{first, second, insertInOrder[HoldComplete[x + y], HoldComplete[sums]]}, {
		{HoldComplete[a_], HoldComplete[b_], HoldComplete[step_]} :> HoldComplete[
			InductiveRecursor[List][
				Function[{Typed[items, {Integers}]}, {Integers}], {},
				Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[prior, {Integers}]},
					InductiveRecursor[List][
						Function[{Typed[items, {Integers}]}, {Integers}], prior,
						Function[{Typed[y, Integers], Typed[ys, {Integers}], Typed[sums, {Integers}]}, step],
						b
					]
				],
				a
			]
		]
	}]

(* The sum of zero terms is zero. Each step adds one member
   of the input to each sum and retains each resulting value once. *)
iteratedSums::usage = "iteratedSums[items, count] gives the sorted set of sums of count elements with repetition."

iteratedSums[items_HoldComplete, HoldComplete[k_]] := Replace[
	integerSumset[items, HoldComplete[smaller]], HoldComplete[step_] :> HoldComplete[
		InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[i, NonNegativeIntegers]}, {Integers}], {Typed[0, Integers]},
			Function[{Typed[i, NonNegativeIntegers], Typed[smaller, {Integers}]}, step],
			k
		]
	]
]

(* The sums are distinct exactly when the number of different
   sums equals the number of multisets, even for an empty input. *)
translatedCore[coreForm["CallDynamic"][head_, {list_, count_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[distinctSums]], ___]] :=
	With[{items = translatedCore[list, locals], size = translatedCore[count, locals]},
		Replace[{distinctIntegerCount[items], size, iteratedSums[items, size]},
			{HoldComplete[distinct_], HoldComplete[k_], HoldComplete[sums_]} :> HoldComplete[
				Length[sums] == Binomial[distinct + k - 1, k]
			]
		]
	]

(* Union leaves existence unchanged, even after reducing modulo m.
   Congruence of x + y and z depends only on the three residue classes. *)
translatedCore[coreForm["CallDynamic"][head_, {list_, modulus___}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[sumOccurs]], ___]] :=
	Replace[{translatedCore[list, locals], Map[Function[term, translatedCore[term, locals]], {modulus}]}, {
		{HoldComplete[items_], {}} :> additionInList[HoldComplete[items], HoldComplete[x + y == z]],
		{HoldComplete[items_], {HoldComplete[m_]}} :> additionInList[HoldComplete[items], HoldComplete[Mod[x + y, m] == Mod[z, m]]]
	}]

additionInList::usage = "additionInList[items, test] gives the existence of three entries satisfying the indicated equation."

additionInList[HoldComplete[items_], HoldComplete[test_]] := HoldComplete[
	InductiveRecursor[List][
		Function[{Typed[l, {Integers}]}, NonNegativeIntegers], 0,
		Function[{Typed[x, Integers], Typed[xs, {Integers}], Typed[first, NonNegativeIntegers]},
			InductiveRecursor[List][
				Function[{Typed[l, {Integers}]}, NonNegativeIntegers], first,
				Function[{Typed[y, Integers], Typed[ys, {Integers}], Typed[second, NonNegativeIntegers]},
					InductiveRecursor[List][
						Function[{Typed[l, {Integers}]}, NonNegativeIntegers], second,
						Function[{Typed[z, Integers], Typed[zs, {Integers}], Typed[third, NonNegativeIntegers]}, If[test, 1, third]],
						items
					]
				],
				items
			]
		],
		items
	] == 1
]

triangularFactor::usage = "triangularFactor[index] gives the signed coefficient in a triangular transform."

triangularFactor[1] := HoldComplete["integerOfNatural"[Binomial[rowIndex, columnIndex]]]
triangularFactor[2] := HoldComplete["integerOfNatural"[StirlingS2[rowIndex, columnIndex]]]
triangularFactor[3] := HoldComplete[StirlingS1[rowIndex, columnIndex]]
triangularFactor[4] := HoldComplete["integerMultiplication"["integerPower"[-1, rowIndex - columnIndex], "integerOfNatural"[Binomial[rowIndex, columnIndex]]]]

(* The outer recursion visits one row per entry. The inner one
   stops after column i of row i, so the sign in the inverse
   binomial transform always has a natural exponent. *)
integerTriangle::usage = "integerTriangle marks the table of triangular sums of an integer list."

translatedCore[coreForm["CallDynamic"][head_, {function_, argument_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerTriangle]], ___]] &&
	MatchQ[levelStripped[function], coreForm["Constant"][1 | 2 | 3 | 4]] :=
	Replace[{triangularFactor[First[levelStripped[function]]], translatedCore[argument, locals]},
		{HoldComplete[coefficient_], HoldComplete[values_]} :> HoldComplete[
			InductiveRecursor[List][
				Function[{Typed[items, {Integers}]}, NonNegativeIntegers -> {Integers}],
				Function[{Typed[index, NonNegativeIntegers]}, Typed[{}, {Integers}]],
				Function[{Typed[entry, Integers], Typed[tail, {Integers}], Typed[rows, NonNegativeIntegers -> {Integers}]},
					Function[{Typed[rowIndex, NonNegativeIntegers]}, Prepend[
						InductiveRecursor[List][
							Function[{Typed[remaining, {Integers}]}, NonNegativeIntegers -> Integers],
							Function[{Typed[index, NonNegativeIntegers]}, Typed[0, Integers]],
							Function[{Typed[item, Integers], Typed[others, {Integers}], Typed[terms, NonNegativeIntegers -> Integers]},
								Function[{Typed[columnIndex, NonNegativeIntegers]},
									"integerAddition"["integerMultiplication"[coefficient, item], If[columnIndex < rowIndex, terms[columnIndex + 1], 0]]
								]
							],
							values
						][0]
					][rows[rowIndex + 1]]]
				],
				values
			][0]
		]
	]

(* Store 1 when an equal entry is found. The list pins the element type
   so the comparison uses equality at that type. *)
listMembership::usage = "listMembership[list, element, type, locals] reads membership of an integer or a natural number by recursion on the list."

listMembership[list_, element_, type_, locals_] :=
	membershipTerm[translatedCore[levelStripped[list], locals], translatedCore[levelStripped[element], locals], type]

membershipTerm::usage = "membershipTerm[list, element, type] gives the term testing for the element in the list."

membershipTerm[HoldComplete[items_], HoldComplete[value_], type_] := HoldComplete[
	InductiveRecursor[List][
		Function[{Typed[remaining, {type}]}, NonNegativeIntegers],
		0,
		Function[{Typed[item, type], Typed[tail, {type}], Typed[found, NonNegativeIntegers]},
			If[value == item, 1, found]
		],
		items
	] == 1
]

translatedCore[coreForm["CallDynamic"][head_, {list_, element_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[integerListMember]], ___]] :=
	listMembership[list, element, Integers, locals]
translatedCore[coreForm["CallDynamic"][head_, {list_, element_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[naturalListMember]], ___]] :=
	listMembership[list, element, NonNegativeIntegers, locals]

digitPeriod::usage = "digitPeriod marks the order of the base modulo the remaining denominator, or zero when that denominator is one."

(* The fixed point is positive and coprime to the base. Consequently
   the order exists whenever the remaining denominator exceeds one. *)
translatedCore[coreForm["CallDynamic"][head_, {argument_, radix_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[digitPeriod]], ___]] :=
	Replace[{translatedCore[argument, locals], translatedCore[radix, locals]},
		{HoldComplete[value_], HoldComplete[base_]} :> HoldComplete[
			With[{remaining = InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[step, NonNegativeIntegers]}, NonNegativeIntegers],
				Denominator[value],
				Function[{Typed[step, NonNegativeIntegers], Typed[current, NonNegativeIntegers]},
					Quotient[current, GCD[current, base]]
				],
				IntegerLength[Denominator[value], 2]
			]},
				If[remaining == 1, 0, MultiplicativeOrder[base, remaining]]
			]
		]
	]

distinctOrbit::usage = "distinctOrbit marks the values through the first zero or repeated value, up to a given number of steps."

(* At most count applications, retaining the initial value and the
   first zero or repetition. The step function is applied only to
   positive natural numbers. Earlier entries can be kept in either
   order since only membership matters. *)
translatedCore[coreForm["CallDynamic"][head_, {function_, initial_, steps_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[distinctOrbit]], ___]] :=
	Replace[{appliedFunction[levelStripped[function], locals, 1, "NestWhileList"],
		translatedCore[initial, locals], translatedCore[steps, locals]},
		{{{variable_HoldComplete}, body_HoldComplete}, HoldComplete[start_], HoldComplete[count_]} :>
			Replace[{
				substitutedBody[termOfBody[body], {variable -> positiveNatural[HoldComplete[current]]}],
				membershipTerm[HoldComplete[seen], HoldComplete[current], NonNegativeIntegers]
			},
				{HoldComplete[value_], HoldComplete[repeated_]} :> HoldComplete[
					InductiveRecursor[NonNegativeIntegers][
						Function[{Typed[step, NonNegativeIntegers]}, {NonNegativeIntegers} -> NonNegativeIntegers -> {NonNegativeIntegers}],
						Function[{Typed[seen, {NonNegativeIntegers}], Typed[current, NonNegativeIntegers]}, {current}],
						Function[{Typed[step, NonNegativeIntegers], Typed[more, {NonNegativeIntegers} -> NonNegativeIntegers -> {NonNegativeIntegers}]},
							Function[{Typed[seen, {NonNegativeIntegers}], Typed[current, NonNegativeIntegers]},
								If[current == 0 || repeated, {current}, Prepend[current][more[Prepend[current][seen], value]]]
							]
						],
						count
					][{}, start]
				]
			]
	]

(* A table maps the function to an increasing list. Build the indices
   from the front so each step adds one entry in constant time. *)
tabulation::usage = "tabulation marks a Table over a range beginning at zero or one."

tabulatedValues::usage = "tabulatedValues[index, value, start, count] maps a function over consecutive natural numbers."

tabulatedValues[HoldComplete[index_], HoldComplete[value_], lower_, HoldComplete[count_]] := HoldComplete[
	Map[Function[{Typed[index, NonNegativeIntegers]}, value], InductiveRecursor[NonNegativeIntegers][
		Function[{Typed[step, NonNegativeIntegers]}, NonNegativeIntegers -> {NonNegativeIntegers}],
		Function[{Typed[position, NonNegativeIntegers]}, Typed[{}, {NonNegativeIntegers}]],
		Function[{Typed[step, NonNegativeIntegers], Typed[next, NonNegativeIntegers -> {NonNegativeIntegers}]},
			Function[{Typed[position, NonNegativeIntegers]}, Prepend[position][next[position + 1]]]
		],
		count
	][lower]]
]

translatedCore[coreForm["CallDynamic"][head_, {function_, start_, end_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[tabulation]], ___]] :=
	Replace[{appliedFunction[levelStripped[function], locals, 1, "Table"], translatedCore[start, locals], translatedCore[end, locals]},
		{{{HoldComplete[index_]}, body_HoldComplete}, HoldComplete[lower : 0 | 1], HoldComplete[count_]} :>
			tabulatedValues[HoldComplete[index], tableEntry[body, HoldComplete[index], lower, HoldComplete[count]], lower, HoldComplete[count]]
	]

(* A polynomial in a natural index can be negative even when the
   entire entry is positive. Read the inner differences first, retaining
   natural subtraction only where the iterator bounds justify it. *)
tableEntry::usage = "tableEntry[body, index, lower, count] reads the entry of a table using the bounds of the index."

tableEntry[body_HoldComplete, HoldComplete[index_], lower_, HoldComplete[count_]] := With[
	{upper = Replace[{lower, HoldComplete[count]}, {
		{0, HoldComplete[Plus[n_, 1]]} :> HoldComplete[index <= n],
		_ :> HoldComplete[index <= count]
	}]},
	Block[{$branchConditions = Join[$branchConditions, {HoldComplete[lower <= index], upper}]},
		tableDifferences[termOfBody[body]]
	]
]

tableDifferences::usage = "tableDifferences[held] reads each subtraction of a polynomial in the integers where it can be negative."

tableDifferences[HoldComplete[(head : Plus | Times | Subtract | Minus | Power)[terms__]]] :=
	Replace[Join @@ Map[tableDifferences, heldParts[HoldComplete[terms]]],
		HoldComplete[parts__] :> differenceRead[HoldComplete[head[parts]]]
	]
tableDifferences[held_HoldComplete] := held

(* Reading the digits from the right, state 0 or 1 is the parity of the
   still open run. State 2 records a finished odd run. *)
evenDigitRuns::usage = "evenDigitRuns marks the test that every run of a given digit has even length."

translatedCore[coreForm["CallDynamic"][head_, {digits_, digit_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[evenDigitRuns]], ___]] :=
	Replace[{translatedCore[digits, locals], translatedCore[digit, locals]}, {HoldComplete[list_], HoldComplete[target_]} :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {NonNegativeIntegers}]}, NonNegativeIntegers],
			0,
			Function[{Typed[item, NonNegativeIntegers], Typed[tail, {NonNegativeIntegers}], Typed[state, NonNegativeIntegers]},
				If[state == 2, 2, If[item == target, If[state == 0, 1, 0], If[state == 0, 0, 2]]]
			],
			list
		] == 0
	]]

(* If x = k + r > 0 with k integral and 0 <= r < 1, then
   2 Floor[x] + 1 - x = k + 1 - r > 0. No inverse of zero is taken. *)
rationalSuccessors::usage = "rationalSuccessors marks a list starting at one with successor 1/(2 Floor[x] + 1 - x)."

translatedCore[coreForm["CallDynamic"][head_, {length_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[rationalSuccessors]], ___]] :=
	Replace[translatedCore[length, locals], HoldComplete[n_] :> HoldComplete[
		InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[step, NonNegativeIntegers]}, Rationals -> {Rationals}],
			Function[{Typed[value, Rationals]}, {value}],
			Function[{Typed[step, NonNegativeIntegers], Typed[next, Rationals -> {Rationals}]}, Function[{Typed[value, Rationals]},
				Prepend[value][next[Typed[1, Rationals] / (Typed[2 Floor[value] + 1, Rationals] - value)]]
			]],
			NaturalNumberPredecessor[n]
		][Typed[1, Rationals]]
	]]

(* The row {1} is nonempty. The list of partial sums starting with the
   previous row's last entry is nonempty too. *)
partialSumRows::usage = "partialSumRows marks successive lists of partial sums starting with the last entry of the row before."

translatedCore[coreForm["CallDynamic"][head_, {length_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[partialSumRows]], ___]] :=
	Replace[translatedCore[length, locals], HoldComplete[n_] :> HoldComplete[
		InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[step, NonNegativeIntegers]}, {NonNegativeIntegers} -> {{NonNegativeIntegers}}],
			Function[{Typed[row, {NonNegativeIntegers}]}, {row}],
			Function[{Typed[step, NonNegativeIntegers], Typed[next, {NonNegativeIntegers} -> {{NonNegativeIntegers}}]},
				Function[{Typed[row, {NonNegativeIntegers}]}, Prepend[row][next[
					InductiveRecursor[List][
						Function[{Typed[items, {NonNegativeIntegers}]}, NonNegativeIntegers -> {NonNegativeIntegers}],
						Function[{Typed[sum, NonNegativeIntegers]}, {sum}],
						Function[{Typed[x, NonNegativeIntegers], Typed[tail, {NonNegativeIntegers}], Typed[rest, NonNegativeIntegers -> {NonNegativeIntegers}]},
							Function[{Typed[sum, NonNegativeIntegers]}, Prepend[sum][rest[sum + x]]]
						],
						row
					][InductiveRecursor[List][
						Function[{Typed[items, {NonNegativeIntegers}]}, NonNegativeIntegers],
						0,
						Function[{Typed[x, NonNegativeIntegers], Typed[tail, {NonNegativeIntegers}], Typed[last, NonNegativeIntegers]},
							If[Length[tail] == 0, x, last]
						],
						row
					]]
				]]]
			],
			NaturalNumberPredecessor[n]
		][{1}]
	]]

(* The maximum of an empty intersection is not a positive integer.
   Starting with zero gives the right test against a positive literal
   for both an empty intersection and one containing zero. *)
translatedCore[coreForm["CallDynamic"][head_, arguments : {_, _, _}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[commonMaximum]], ___]] :=
	Apply[commonMaximum, Map[Function[argument, translatedCore[levelStripped[argument], locals]], arguments]]

commonMaximum::usage = "commonMaximum[first, second, maximum] tests whether maximum is the largest common member of two lists of naturals."

commonMaximum[HoldComplete[items_], others_HoldComplete, HoldComplete[maximum_]] := Replace[
	membershipTerm[others, HoldComplete[candidate], NonNegativeIntegers],
	HoldComplete[member_] :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[remaining, {NonNegativeIntegers}]}, NonNegativeIntegers],
			0,
			Function[{Typed[candidate, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[best, NonNegativeIntegers]},
				If[best < candidate && member, candidate, best]
			],
			items
		] == maximum
	]
]

(* The predicate of a selection can arrive as held syntax instead of
   compiler calls. Expand the same test there, inside the held term. *)
commonMaximumTests::usage = "commonMaximumTests[held] reads the maximum of an intersection in a held predicate."

commonMaximumTests[held_HoldComplete] := If[ FreeQ[held, Inactive[commonMaximum]],
	held,
	ReplaceAll[held, DeleteDuplicates[Cases[held,
		call : HoldPattern[Inactive[commonMaximum][first_, second_, maximum_]] :> Replace[
			commonMaximum[HoldComplete[first], HoldComplete[second], HoldComplete[maximum]],
			HoldComplete[result_] :> (HoldPattern[call] :> result)
		],
		{1, Infinity}
	]]]
]

(* Unitize replaces each nonzero integer by 1. Count such entries
   only in a list whose integer element type the pattern supplies. *)
translatedCore[coreForm["CallDynamic"][head_, {values_}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[nonzeroIntegerEntries]], ___]] :=
	Replace[translatedCore[levelStripped[values], locals], HoldComplete[list_] :> HoldComplete[
		InductiveRecursor[List][
			Function[{Typed[items, {Integers}]}, NonNegativeIntegers],
			0,
			Function[{Typed[item, Integers], Typed[tail, {Integers}], Typed[count, NonNegativeIntegers]},
				If[item == 0, count, count + 1]
			],
			list
		]
	]]

translatedCore[coreForm["Call"][callee_String, arguments_List], locals_] := With[{head = ToExpression[callee, InputForm, HoldComplete]},
	If[! MemberQ[$surfaceHeads, callee], Sow[head, untranslatedCall]];
	Replace[Join @@ Prepend[Map[Function[argument, translatedCore[argument, locals]], arguments], head],
		HoldComplete[function_, parts___] :> HoldComplete[function[parts]]
	]
]
(* Sum[body, {k, 0, m}], Sum[body, {k, 1, m}] or Sum[body, {k, m}], which the compiler leaves to the evaluator, is the
   recursion on m that adds body at each k, as the sum is defined: its value at 0 is body at k = 0, or 0 where k starts
   at 1, and at j + 1 the value at j plus body at k = j + 1; Product likewise, with 1 and times. The sum is one of
   natural numbers where m and every variable of body is one and body subtracts nothing, and else one of the integers.
   A bound m of the integers, each of its variables an integer, is the recursion at max(m, 0), the natural number
   "integerNormalPair"[m][[1]], where m >= 0, and the empty sum or product, 0 or 1, below 0, as Wolfram's are; a bound
   that subtracts is natural where its minuend is known at least its subtrahend (naturalBoundQ), as n - 1 of an n
   tested Positive; any other bound is not read *)
translatedCore[coreForm["Interpret"][HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, bound_}]], rest___], locals_] :=
	translatedCore[coreForm["Interpret"][HoldComplete[operation[body, {index, 1, bound}]], rest], locals]
translatedCore[coreForm["Interpret"][HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, start : 0 | 1, bound_}]], bindings_List, ___], locals_] := With[
	{substitutions = interpretedSubstitutions[bindings, locals]},
	iteratedTerm[operation, HoldComplete[index], start, ReplaceAll[HoldComplete[body], substitutions], ReplaceAll[HoldComplete[bound], substitutions]]
]

(* the recursion of a sum or product over start <= k <= m, start 0 or 1, of a held body and bound whose variables are
   the reading's: the body is read with k a natural number, as it is wherever the recursion takes it, and a sum or
   product inside it one level deeper, whose recursion's binders are its own (recursionNames); the bound is read as a
   term too, outside the scope of k, so that a library constant in it, Floor[Sqrt[n]] as "integerSquareRoot"[n], is
   called *)
iteratedTerm[operation_, iterator_HoldComplete, start_Integer, body_HoldComplete, written_HoldComplete] := With[
	{
		summand = Block[
			{$binderTypes = Append[$binderTypes, iterator -> HoldComplete[NonNegativeIntegers]], $iterationDepth = $iterationDepth + 1},
			termOfBody[body]
		],
		upper = termOfBody[written]
	},
	If[ ! naturalBoundQ[upper, iterator] && ! integerBoundQ[upper],
		Throw[notRead["Form", "Its body has a " <> SymbolName[operation] <> " whose bound is no natural number."], untranslatable]
	];
	With[{type = If[If[start === 1, naturalFromOneQ[summand, iterator], naturalTermQ[summand, iterator]], HoldComplete[NonNegativeIntegers], HoldComplete[Integers]]},
		If[ naturalBoundQ[upper, iterator],
			iteratedRecursion[operation, iterator, start, summand, upper, type],
			integerBoundedRecursion[operation, iterator, start, summand, upper, type]
		]
	]
]

(* the number of the sums and products the body being read is inside *)
$iterationDepth = 0

(* whether a summand is a natural number at every k >= 1, where a sum from 1 takes it: natural as it is, or at k + 1
   with (k + 1) - 1 written k (successorFolded), as the body (k - 1)! of Sum[k!, {k, 0, n - 1}] is, read as the sum from
   1 of the body at k - 1 *)
naturalFromOneQ[summand_HoldComplete, iterator : HoldComplete[index_]] := naturalTermQ[summand, iterator] ||
	naturalTermQ[successorFolded[ReplaceAll[summand, HoldPattern[index] :> index + 1], iterator], iterator]

(* a held term at j + 1 with each (j + 1) - 1 written j *)
successorFolded[held_HoldComplete, HoldComplete[index_]] := ReplaceAll[held, HoldPattern[Plus[Plus[index, 1], -1]] :> index]

(* the binders of the recursion of a sum or product at a depth, the number, the index and the partial value: sumNumber,
   sumIndex and partialSum outermost, and below them the same names with the depth after them, so that the recursion
   of an inner sum binds none of the names of an outer one, whose index the outer puts into the inner's body *)
recursionNames[0] := {HoldComplete[sumNumber], HoldComplete[sumIndex], HoldComplete[partialSum]}
recursionNames[depth_Integer] := Map[
	Function[name, ToExpression[Context[sumIndex] <> name <> IntegerString[depth], InputForm, HoldComplete]],
	{"sumNumber", "sumIndex", "partialSum"}
]
(* AllTrue[Range[l, m], predicate], which the reading gives the compiler inactive, is the proposition that every k with
   l <= k <= m has the predicate, AnyTrue that some k has it and NoneTrue that none has, with l = 1 for Range[m]; k is a
   natural number where l, m and the predicate's other variables are and nothing subtracts, and an integer otherwise *)
translatedCore[coreForm["CallDynamic"][head_, arguments : {_, _}], locals_] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[AllTrue | AnyTrue | NoneTrue]], ___]] :=
	rangeQuantifier[levelStripped[head], Map[levelStripped, arguments], locals]
(* Nest[f, x, n], which the reading gives the compiler inactive, is the recursion on n whose value at 0 is x and at k + 1
   is f of the value at k; Fold[f, x, Range[n]] the recursion whose value at k + 1 is f of the value at k and of k + 1,
   the element it folds in, or of k for Range[0, n], whose n + 1 elements start at 0 *)
translatedCore[coreForm["CallDynamic"][head_, arguments : {_, _, _}], locals_] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[Nest | Fold]], ___]] :=
	iteration[levelStripped[head], Map[levelStripped, arguments], locals]
translatedCore[coreForm["CallDynamic"][head_, arguments : {_, _, _}], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[digitPowerOrbit]], ___]] :=
	Apply[digitPowerOrbit, Map[Function[argument, translatedCore[levelStripped[argument], locals]], arguments]]

(* For a d-digit number in base b, the sum of k-th powers is at most d (b - 1)^k.
   If d >= 2 k + 2 this is below b^(d - 1), since d <= 2^(d - 1 - k).
   Below that length the image has fewer than 2 k + 2 digits. Thus after
   the first step the positive values stay in 1 through
   (IntegerLength[n, b] + 2 k + 2) b^k. The two iterates at i and 2 i + 1 meet
   within that many steps: after the initial segment they agree when i + 1
   is a multiple of the period. Their common value is 1 exactly when 1 is visited. *)
digitPowerOrbit::usage = "digitPowerOrbit[number, base, exponent] gives the test for reaching one by summing powers of digits until a value repeats."

digitPowerOrbit[HoldComplete[number_], HoldComplete[base_], HoldComplete[exponent_]] := HoldComplete[
	Function[{Typed[advance, NonNegativeIntegers -> NonNegativeIntegers]},
		InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[steps, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[slow, NonNegativeIntegers], Typed[fast, NonNegativeIntegers]}, slow],
			Function[{Typed[index, NonNegativeIntegers], Typed[rest, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers]},
				Function[{Typed[slow, NonNegativeIntegers], Typed[fast, NonNegativeIntegers]},
					If[slow == fast, slow, rest[advance[slow], advance[advance[fast]]]]
				]
			],
			(IntegerLength[number, base] + 2 exponent + 2) base^exponent
		][number, advance[number]] == 1
	][Function[{Typed[value, NonNegativeIntegers]},
		InductiveRecursor[List][
			Function[{Typed[digits, {NonNegativeIntegers}]}, NonNegativeIntegers], 0,
			Function[{Typed[digit, NonNegativeIntegers], Typed[tail, {NonNegativeIntegers}], Typed[total, NonNegativeIntegers]},
				digit^exponent + total
			],
			IntegerDigits[value, base]
		]
	]]
]

(* the initial values of a loop over several locals, which the reading gives the compiler inactive, as nested pairs, and
   the loop's result, a function of the tuple after the loop, read at that tuple *)
translatedCore[coreForm["CallDynamic"][head_, arguments : {_, __}], locals_] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[localsTuple]], ___]] :=
	nestedPairs[Map[Function[argument, translatedCore[levelStripped[argument], locals]], arguments], "pair"]
translatedCore[coreForm["CallDynamic"][head_, {function_, tuple_}], locals_] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[localsResult]], ___]] :=
	Replace[appliedFunction[levelStripped[function], locals, 1, "loop"], {
		{{variable_HoldComplete}, body_HoldComplete} :> substitutedBody[termOfBody[body], {variable -> translatedCore[levelStripped[tuple], locals]}],
		_ :> Throw[notRead["Form", "Its body has a loop whose result is no function of its locals."], untranslatable]
	}]
(* a loop with a condition, read through fuel before the compiler lowered the definitions (conditionalLoopsRead): the
   value of its recursion, a function of the locals and of the arguments the loop reads, applied to their initial values *)
translatedCore[coreForm["CallDynamic"][head_, {name_, arguments__}], locals_] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[loopApplied]], ___]] :=
	Replace[
		{levelStripped[name], Map[Function[argument, translatedCore[levelStripped[argument], locals]], {arguments}]},
		{
			{coreForm["Constant"][key_String], values_List} /; KeyExistsQ[$loopValues, key] :> Replace[
				{$loopValues[key], Join @@ values},
				{HoldComplete[function_], HoldComplete[applied___]} :> HoldComplete[function[applied]]
			],
			_ :> Throw[notRead["Form", "Its body has a loop whose reading is not at hand."], untranslatable]
		}
	]
(* Library calls sent to the compiler inactive include string keys such as "integerSquareRoot"
   and the two polynomial overloads. Other inactive symbols have their own translation rules. *)
translatedCore[coreForm["CallDynamic"][head_, arguments_List], locals_] /;
	MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[_String | fibonacciPolynomial | lucasPolynomial]], ___]] :=
	Replace[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[name : _String | fibonacciPolynomial | lucasPolynomial]], ___] :> (
		Sow[HoldComplete[name], untranslatedCall];
		Replace[Join @@ Prepend[Map[Function[argument, translatedCore[argument, locals]], arguments], HoldComplete[]],
			HoldComplete[parts___] :> HoldComplete[name[parts]]
		]
	)]
(* DivisorSigma[k, n] of a k not known natural or an n not known positive, which the reading gives the compiler
   inactive: the library's DivisorSigma takes natural numbers, and its value at 0 is 0, where Wolfram leaves it
   unevaluated *)
translatedCore[coreForm["CallDynamic"][head_, _], _] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[DivisorSigma]], ___]] :=
	Throw[notRead["Call", $divisorSigmaRefusal], untranslatable]

translatedCore[coreForm["CallDynamic"][head_, _], _] /; MatchQ[levelStripped[head], coreForm["Interpret"][HoldComplete[Inactive[DigitSum | IntegerDigits]], ___]] :=
	Throw[notRead["Domain", "Its digit base is not known to be at least 2. Give the base an integer pattern with that lower bound."], untranslatable]

$divisorSigmaRefusal = "It calls DivisorSigma[k, n] of a k not known natural or an n not known positive, where the library's DivisorSigma is not Wolfram's."
translatedCore[form_, _] := Throw[notRead["Form", "Its body has " <> formDescription[form] <> ", which the reading does not translate."], untranslatable]

(* the rules that write each pattern variable of an interpreted expression as its local translates, n as the binder n
   or, under a recursion on n, predecessor + 1 *)
interpretedSubstitutions[bindings_List, locals_] := Map[
	Function[binding, Replace[
		{ToExpression[First[binding], InputForm, HoldComplete], translatedCore[Last[binding], locals]},
		{HoldComplete[symbol_], HoldComplete[term_]} :> (HoldPattern[symbol] :> term)
	]],
	bindings
]

(* whether a held term is a natural number: its variables, the iterator aside, binders of natural numbers, elements of
   binders of a subtype of them, as n〚"n"〛 of n_Integer?Positive, or a recursion's predecessor, and no subtraction,
   division or negative number in it, the integers' subtraction that a difference may read as among them, nor a function
   whose values are integers below 0 too, as MoebiusMu, StirlingS1, RamanujanTau or RudinShapiro, so that a sum of
   MoebiusMu[k] is a sum of integers *)
naturalTermQ[held_HoldComplete, HoldComplete[iterator_]] := With[
	{
		elementsTaken = ReplaceAll[held, HoldPattern[Part[symbol_Symbol, _String]] /; naturalSubtypeBinderQ[HoldComplete[symbol]] :> 0],
		(* the variables that a quantifier inside binds to the natural numbers, Exists[{Typed[b, NonNegativeIntegers]}, ...] *)
		naturalBound = Cases[held, Typed[symbol_Symbol, NonNegativeIntegers] :> HoldComplete[symbol], {0, Infinity}]
	},
	And[
		FreeQ[
			elementsTaken,
			Subtract | Minus | Divide | "integerSubtraction" | MoebiusMu | LiouvilleLambda | JacobiSymbol | KroneckerSymbol | StirlingS1 | RamanujanTau | EulerE |
				RudinShapiro | PolygonalNumber | BitNot | _Rational | _Real | _Integer?Negative
		],
		AllTrue[
			Cases[elementsTaken, symbol_Symbol /; ! systemSymbolQ[symbol] :> HoldComplete[symbol], {1, Infinity}, Heads -> False],
			Function[variable, Or[
				variable === HoldComplete[iterator],
				variable === HoldComplete[predecessor],
				MemberQ[naturalBound, variable],
				Lookup[$binderTypes, Key[variable], None] === HoldComplete[NonNegativeIntegers]
			]]
		]
	]
]

(* whether a binder's type is a subtype of the natural numbers, whose element is a natural number *)
naturalSubtypeBinderQ[name_HoldComplete] := MatchQ[Lookup[$binderTypes, Key[name], None], HoldComplete[Subtype[Function[{Typed[_Symbol, NonNegativeIntegers]}, _]]]]

(* whether a held bound is an integer: it has variables, each a binder of the integers, and no division or number but
   an integer, so that its arithmetic is the integers', where a subtraction of natural numbers would stop at 0 *)
integerBoundQ[held_HoldComplete] := With[
	{variables = Cases[held, symbol_Symbol /; ! systemSymbolQ[symbol] :> HoldComplete[symbol], {1, Infinity}, Heads -> False]},
	FreeQ[held, Divide | _Rational | _Real] && variables =!= {} &&
		AllTrue[variables, Function[variable, Lookup[$binderTypes, Key[variable], None] === HoldComplete[Integers]]]
]

(* the recursion of a sum or product at the natural number max(m, 0) of an integer bound m, under If[0 <= m, ...,
   empty] where it starts at 0; from 1 its value at 0 is the empty one already *)
integerBoundedRecursion[operation_, iterator_HoldComplete, start_Integer, summand_HoldComplete, HoldComplete[bound_], type_HoldComplete] := With[
	{recursion = iteratedRecursion[operation, iterator, start, summand, HoldComplete["integerNormalPair"[bound][[1]]], type]},
	If[ start === 1,
		recursion,
		Replace[{recursion, If[operation === Sum, HoldComplete[0], HoldComplete[1]]}, {HoldComplete[value_], HoldComplete[empty_]} :> HoldComplete[If[0 <= bound, value, empty]]]
	]
]

(* the binders' types of the clause being translated, <|HoldComplete[symbol] -> HoldComplete[type]|> *)
$binderTypes = <||>

(* the functions a held term calls that the surface does not read itself, as Binomial in Binomial[n, k] a^k; the natural
   number of an element of a subtype, n〚"n"〛, and a part of a tuple of a loop's locals, s〚"second"〛〚"first"〛, are parts
   elaboration writes, no calls *)
(* a held body of the Wolfram Language that the reading takes as a term, a summand, a predicate or a step, with its calls
   sown for calledDeclaration: a library constant given the compiler inactive by its name, Inactive["integerSquareRoot"][e],
   is called by it; DivisorSigma given it inactive is refused, as translatedCore refuses it *)
termOfBody[held_HoldComplete, localHeads_List : {}] := (
	If[! FreeQ[held, Inactive[DivisorSigma]], Throw[notRead["Call", $divisorSigmaRefusal], untranslatable]];
	With[{quantified = heldRangeQuantifiers[held]},
		Scan[
			Function[call, Sow[call, untranslatedCall]],
			Join[
				DeleteCases[calledHeads[ReplaceAll[quantified, readPart[_] -> True]], Alternatives @@ localHeads],
				DeleteDuplicates[Cases[held, Inactive[name : _String | fibonacciPolynomial | lucasPolynomial] :> HoldComplete[name], {0, Infinity}, Heads -> True]]
			]
		];
		commonMaximumTests[ReplaceAll[quantified, {readPart[part_] :> part, Inactive[name : _String | fibonacciPolynomial | lucasPolynomial] :> name}]]
	]
)

calledHeads[held_HoldComplete] := DeleteDuplicates[Cases[
	ReplaceAll[held, part : HoldPattern[Part[_, _String]] /; namedPartQ[HoldComplete[part]] -> 0],
	(head_Symbol)[___] /; ! MemberQ[$surfaceHeads, fullName[head]] :> HoldComplete[head],
	{1, Infinity}
]]

(* whether a held term is a symbol's part named by strings, n〚"n"〛 or s〚"second"〛〚"first"〛 *)
namedPartQ[HoldComplete[Part[inner_, _String]]] := namedPartQ[HoldComplete[inner]]
namedPartQ[HoldComplete[_Symbol]] := True
namedPartQ[_] := False

(* the recursion on the natural numbers whose value at 0 is the summand at 0, or the empty sum or product where the
   iterator starts at 1, and at j + 1 the value at j plus, or times, the summand at j + 1 (successorFolded), with the
   binders of its depth (recursionNames), its functions built with an inert head, as a Function in a right side would
   rename its variables *)
iteratedRecursion[operation_, HoldComplete[iterator_], start_Integer, summand_HoldComplete, upper_HoldComplete, type_HoldComplete] := Replace[
	recursionNames[$iterationDepth],
	{HoldComplete[number_], HoldComplete[index_], HoldComplete[partial_]} :> Replace[
		{
			If[ start === 0, ReplaceAll[summand, HoldPattern[iterator] -> 0], If[operation === Sum, HoldComplete[0], HoldComplete[1]]],
			successorFolded[ReplaceAll[summand, HoldPattern[iterator] :> index + 1], HoldComplete[index]],
			upper,
			type,
			If[operation === Sum, HoldComplete[Plus], HoldComplete[Times]]
		},
		{HoldComplete[first_], HoldComplete[next_], HoldComplete[bound_], HoldComplete[result_], HoldComplete[combined_]} :> ReplaceAll[
			HoldComplete[InductiveRecursor[NonNegativeIntegers][
				recursionFunction[{Typed[number, NonNegativeIntegers]}, result],
				first,
				recursionFunction[{Typed[index, NonNegativeIntegers], Typed[partial, result]}, combined[partial, next]],
				bound
			]],
			recursionFunction -> Function
		]
	]
]

(* A range with a nonzero integer step visits the points of an interval
   congruent to its starting point. For a descending range the anchor
   stays at the upper end even when the lower end is off the progression. *)
steppedQuantifier::usage = "steppedQuantifier[quantifier, variable, first, last, step, body] restricts a bounded quantifier to the residue class of first."

steppedQuantifier[quantifier_, variable : HoldComplete[index_], first : HoldComplete[start_], last_, HoldComplete[step_Integer], HoldComplete[body_]] /;
	step =!= 0 && FreeQ[{first, last}, HoldPattern[index]] := With[
	{stride = Abs[step]},
	rangeQuantifierProposition[
		quantifier, variable, If[step > 0, first, last], If[step > 0, last, first],
		If[ quantifier === AllTrue,
			HoldComplete[Mod[index, stride] != Mod[start, stride] || body],
			HoldComplete[Mod[index, stride] == Mod[start, stride] && body]
		]
	]
]
steppedQuantifier[quantifier_, _, _, _, _, _] :=
	Throw[notRead["Form", "Its body has " <> SymbolName[quantifier] <> " over a Range without a fixed nonzero integer step or with a bound naming the iterator."], untranslatable]

rangeQuantifier[coreForm["Interpret"][HoldComplete[Inactive[quantifier_]], ___], {coreForm["Call"]["System`Range", {lower_, upper_, step_}], predicate_}, locals_] :=
	Replace[appliedPredicate[predicate, locals, SymbolName[quantifier]], {variable_HoldComplete, body_HoldComplete} :>
		steppedQuantifier[quantifier, variable, translatedCore[lower, locals], translatedCore[upper, locals], translatedCore[step, locals], body]
	]

rangeQuantifier[coreForm["Interpret"][HoldComplete[Inactive[quantifier_]], ___], {coreForm["Call"]["System`Range", bounds : {_} | {_, _}], predicate_}, locals_] := Replace[
	{
		Map[Function[bound, translatedCore[bound, locals]], If[Length[bounds] === 1, Prepend[bounds, coreForm["Constant"][1]], bounds]],
		appliedPredicate[predicate, locals, SymbolName[quantifier]]
	},
	{{lower_HoldComplete, upper_HoldComplete}, {variable_HoldComplete, predicateBody_HoldComplete}} :> rangeQuantifierProposition[quantifier, variable, lower, upper, predicateBody]
]
rangeQuantifier[coreForm["Interpret"][HoldComplete[Inactive[quantifier_]], ___], _, _] :=
	Throw[notRead["Form", "Its body has " <> SymbolName[quantifier] <> " over a Range whose bounds or step the reading cannot use."], untranslatable]

(* a part of Core without the levels the compiler gives it, which the reading has no use for *)
levelStripped[coreForm["Level"][_, core_]] := levelStripped[core]
levelStripped[core_] := core

(* {HoldComplete[k], HoldComplete[body]}, a predicate applied to its variable k: Function[d, body] or Function[{d}, body]
   at d, which names k, a pure function with # at rangeElement, and a function's name f at rangeElement, as the call
   f[rangeElement] reads *)
appliedPredicate[coreForm["Interpret"][HoldComplete[Function[variable_Symbol | {variable_Symbol}, body_]], bindings_List, ___], locals_, _] :=
	{HoldComplete[variable], ReplaceAll[HoldComplete[body], Select[interpretedSubstitutions[bindings, locals], Function[rule, First[rule] =!= HoldPattern[variable]]]]}
appliedPredicate[coreForm["Interpret"][HoldComplete[Function[body_]], bindings_List, ___], locals_, _] /; FreeQ[HoldComplete[body], Function] :=
	{HoldComplete[rangeElement], ReplaceAll[ReplaceAll[HoldComplete[body], interpretedSubstitutions[bindings, locals]], Slot[1] -> rangeElement]}
appliedPredicate[coreForm["Global"][name_String], locals_, _] :=
	{HoldComplete[rangeElement], translatedCore[coreForm["Call"][name, {coreForm["Local"]["rangeElement"]}], Append[locals, "rangeElement" -> HoldComplete[rangeElement]]]}
(* a predicate that names no local, as Function[d, d >= 1 || d == 1], the compiler quotes rather than interprets *)
appliedPredicate[coreForm["Quote"][held_HoldComplete], locals_, quantifier_String] := appliedPredicate[coreForm["Interpret"][held, {}], locals, quantifier]
appliedPredicate[_, _, quantifier_String] := Throw[notRead["Form", "Its body has " <> quantifier <> " of a predicate that is no function of one variable."], untranslatable]

(* the proposition of a quantifier over l <= k <= m whose predicate has the body body: k is a natural number where l, m
   and the body are natural terms, and an integer otherwise. Where l and m are natural the body is read with k a natural
   number, and again with k an integer where the body is not natural, so that a quantifier inside the body, which is read
   with it (heldRangeQuantifiers), sees k as it is *)
rangeQuantifierProposition[quantifier_, variable_HoldComplete, lower_HoldComplete, upper_HoldComplete, predicateBody_HoldComplete] := Replace[
	If[ naturalBoundQ[lower, variable] && naturalBoundQ[upper, variable],
		Block[{$binderTypes = Append[$binderTypes, variable -> HoldComplete[NonNegativeIntegers]]}, termOfBody[predicateBody]],
		None
	],
	{
		body_HoldComplete /; naturalRangePredicateQ[body, variable] :> rangeProposition[quantifier, variable, HoldComplete[NonNegativeIntegers], lower, upper, body],
		_ :> rangeProposition[quantifier, variable, HoldComplete[Integers], lower, upper, Block[{$binderTypes = KeyDrop[$binderTypes, {variable}]}, termOfBody[predicateBody]]]
	}
]

(* A nonnegative difference may appear inside a natural predicate, such as the dividend p - 1 in an exact quotient. *)
naturalRangePredicateQ::usage = "naturalRangePredicateQ[body, variable] tests whether a held range predicate uses natural terms, including differences known nonnegative."

naturalRangePredicateQ[body_HoldComplete, variable_HoldComplete] := naturalTermQ[
	ReplaceAll[body, difference : HoldPattern[Plus[__]] /; knownNaturalDifferenceQ[HoldComplete[difference], variable] :> 0],
	variable
]

(* the range quantifiers, sums and products of a held body as their propositions and recursions: the compiler leaves a
   predicate or a summand that names a local to the evaluator, so a quantifier inside it, as AnyTrue[Range[n],
   Function[b, a^2 + b^2 == n]] inside the predicate of a quantifier over a, comes held: active, since
   rangeQuantifiersInactive does not look inside the predicate it made inactive, and inactive inside a sum; and a sum
   inside a sum, as Sum[Sum[i j, {j, 1, i}], {i, 1, n}], comes as it is written. The outermost ones are replaced, each
   read with those inside it, and marked readPart, since its calls were sown as its body was read and its binders are
   no calls *)
heldRangeQuantifiers[held_HoldComplete] := With[
	{positions = Position[held, Inactive[AllTrue | AnyTrue | NoneTrue][___] | (AllTrue | AnyTrue | NoneTrue)[_Range, _] | (Sum | Product)[_, {_Symbol, __}]]},
	ReplaceAll[held, Map[
		Function[quantified, Replace[{quantified, heldRangeQuantifier[quantified]}, {HoldComplete[old_], HoldComplete[new_]} :> (HoldPattern[Verbatim[old]] :> readPart[new])]],
		DeleteDuplicates[Map[
			Function[position, Extract[held, position, HoldComplete]],
			Select[positions, Function[position, NoneTrue[positions, Function[other, Length[other] < Length[position] && Take[position, Length[other]] === other]]]]
		]]
	]]
]

(* A range quantifier inside another predicate is still held. Read its
   bounds as terms and use the same test for a step as in the outer call. *)
heldRangeQuantifier[HoldComplete[(quantifier : AllTrue | AnyTrue | NoneTrue)[range_Range, predicate_]]] := heldRangeQuantifier[HoldComplete[Inactive[quantifier][range, predicate]]]
heldRangeQuantifier[HoldComplete[Inactive[quantifier_][Range[upper_], predicate_]]] := heldRangeQuantifier[HoldComplete[Inactive[quantifier][Range[1, upper], predicate]]]
heldRangeQuantifier[HoldComplete[Inactive[quantifier_][Range[lower_, upper_], Function[variable_Symbol | {variable_Symbol}, body_]]]] :=
	rangeQuantifierProposition[quantifier, HoldComplete[variable], termOfBody[HoldComplete[lower]], termOfBody[HoldComplete[upper]], HoldComplete[body]]
heldRangeQuantifier[HoldComplete[Inactive[quantifier_][Range[lower_, upper_, step_], Function[variable_Symbol | {variable_Symbol}, body_]]]] :=
	steppedQuantifier[quantifier, HoldComplete[variable], termOfBody[HoldComplete[lower]], termOfBody[HoldComplete[upper]], HoldComplete[step], HoldComplete[body]]

heldRangeQuantifier[HoldComplete[Inactive[quantifier_][Range[_, _, __], _]]] :=
	Throw[notRead["Form", "Its body has " <> SymbolName[quantifier] <> " over a Range whose bounds or step the reading cannot use."], untranslatable]
heldRangeQuantifier[HoldComplete[Inactive[quantifier_][___]]] :=
	Throw[notRead["Form", "Its body has " <> SymbolName[quantifier] <> " of a predicate that is no function of one variable."], untranslatable]
(* a held sum or product over {k, m} from 1, or over {k, start, m} from 0 or 1, as its recursion (iteratedTerm); one
   from elsewhere is not read *)
heldRangeQuantifier[HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, bound_}]]] := heldRangeQuantifier[HoldComplete[operation[body, {index, 1, bound}]]]
heldRangeQuantifier[HoldComplete[(operation : Sum | Product)[body_, {index_Symbol, start : 0 | 1, bound_}]]] :=
	iteratedTerm[operation, HoldComplete[index], start, HoldComplete[body], HoldComplete[bound]]
heldRangeQuantifier[HoldComplete[(operation : Sum | Product)[___]]] :=
	Throw[notRead["Form", "Its body has a " <> SymbolName[operation] <> " inside another expression whose iterator starts at neither 0 nor 1."], untranslatable]

(* For integral n >= 0, Range[0, n - 1] has n entries, including the empty
   range at zero. The caller still checks that the count is natural. *)
countFromZero::usage = "countFromZero[upper] gives the number of integers from 0 through the upper bound."

countFromZero[HoldComplete[Plus[value_, -1] | Subtract[value_, 1] | "integerSubtraction"[value_, 1]]] := HoldComplete[value]
countFromZero[HoldComplete[upper_]] := HoldComplete[upper + 1]

(* The iteration's recursion, InductiveRecursor at the count of a step of iterationIndex and iteratedValue, the value
   before it. Its values are natural numbers where the initial value is one, and the step is one where the value
   before it is, and else integers; a count that is no natural number is not read *)
iteration[coreForm["Interpret"][HoldComplete[Inactive[Nest]], ___], {function_, initial_, count_}, locals_] := Replace[
	appliedFunction[function, locals, 1, "Nest"],
	{{variable_HoldComplete}, body_HoldComplete} :>
		iteratedApplication["Nest", translatedCore[initial, locals], translatedCore[count, locals], substitutedBody[body, {variable -> HoldComplete[iteratedValue]}]]
]
iteration[coreForm["Interpret"][HoldComplete[Inactive[Fold]], ___], {function_, initial_, coreForm["Call"]["System`Range", bounds : {_} | {_, _}]}, locals_] := Replace[
	{appliedFunction[function, locals, 2, "Fold"], Map[Function[bound, translatedCore[bound, locals]], bounds]},
	{
		{{{value_HoldComplete, element_HoldComplete}, body_HoldComplete}, {upper_HoldComplete} | {HoldComplete[1], upper_HoldComplete}} :>
			iteratedApplication["Fold", translatedCore[initial, locals], upper, substitutedBody[body, {value -> HoldComplete[iteratedValue], element -> HoldComplete[iterationIndex + 1]}]],
		{{{value_HoldComplete, element_HoldComplete}, body_HoldComplete}, {HoldComplete[0], HoldComplete[upper_]}} :>
			iteratedApplication["Fold", translatedCore[initial, locals], countFromZero[HoldComplete[upper]], substitutedBody[body, {value -> HoldComplete[iteratedValue], element -> HoldComplete[iterationIndex]}]],
		_ :> Throw[notRead["Form", "Its body has a Fold over a Range that starts at neither 0 nor 1."], untranslatable]
	}
]
iteration[coreForm["Interpret"][HoldComplete[Inactive[operation_]], ___], _, _] :=
	Throw[notRead["Form", "Its body has a " <> SymbolName[operation] <> " that is not over a Range."], untranslatable]

iteratedApplication[name_String, start_HoldComplete, bound_HoldComplete, step_HoldComplete] := (
	If[ ! naturalBoundQ[bound, HoldComplete[iteratedValue]],
		Throw[notRead["Form", "Its body has a " <> name <> " whose count is no natural number."], untranslatable]
	];
	With[{term = termOfBody[step]}, Replace[
		{
			start,
			term,
			bound,
			iteratedType[start, term]
		},
		{HoldComplete[first_], HoldComplete[next_], HoldComplete[count_], HoldComplete[type_]} :> HoldComplete[InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[iterationNumber, NonNegativeIntegers]}, type],
			first,
			Function[{Typed[iterationIndex, NonNegativeIntegers], Typed[iteratedValue, type]}, next],
			count
		]]
	]]
)

(* The type of an iteration's values: the natural numbers where the initial value is one and the step is one where the
   value before it is, and else the integers. Of nested pairs, as a loop over several locals has them, the pairs of the
   types of their parts, each the natural numbers where its initial value is one and its step is one where the parts
   taken as natural numbers are: the most parts that can be, from all those whose initial values are natural numbers *)
iteratedType[HoldComplete[{}], HoldComplete[If[_, Append[iteratedValue,
	iterationIndex | Plus[iterationIndex, 1] | Subtract[
		Prime[Plus[Plus[iterationIndex, 1], 1] | Plus[iterationIndex, 1, 1] | Plus[iterationIndex, 2]],
		Prime[Plus[iterationIndex, 1]]
	]], iteratedValue]]] :=
	HoldComplete[{NonNegativeIntegers}]
iteratedType[start_HoldComplete, step_HoldComplete] := With[{starts = pairParts[start], steps = pairParts[step]},
	If[ Length[starts] >= 2 && Length[starts] === Length[steps],
		nestedPairs[Map[Function[natural, If[natural, HoldComplete[NonNegativeIntegers], HoldComplete[Integers]]], naturalParts[starts, steps]], CartesianProductType],
		If[ naturalTermQ[start, HoldComplete[iteratedValue]] && naturalTermQ[ReplaceAll[step, HoldPattern[iterationIndex] -> 0], HoldComplete[iteratedValue]],
			HoldComplete[NonNegativeIntegers],
			HoldComplete[Integers]
		]
	]
]

(* the parts of nested pairs "pair"[x1, "pair"[x2, ...]], each held; a term that is no pair is its one part *)
pairParts[HoldComplete["pair"[first_, rest_]]] := Prepend[pairParts[HoldComplete[rest]], HoldComplete[first]]
pairParts[held_HoldComplete] := {held}

(* for each part of a tuple, whether it is a natural number: dropped from the parts whose initial values are, a part
   whose step is no natural number where the parts still taken as natural numbers are, until none is *)
naturalParts[starts_List, steps_List] := FixedPoint[
	Function[naturals, MapThread[
		Function[{natural, stepPart}, natural && naturalTermQ[ReplaceAll[stepPart, partsTaken[naturals]], HoldComplete[iterationIndex]]],
		{naturals, steps}
	]],
	Map[Function[startPart, naturalTermQ[startPart, HoldComplete[iterationIndex]]], starts]
]

(* the rules that write each part of the value before a step as 0 where it is taken as a natural number and as -1
   where it is not, so that naturalTermQ reads what the parts are; the value itself, left, is no natural number *)
partsTaken[naturals_List] := MapIndexed[
	Function[{natural, position}, Replace[
		tupleProjection[HoldComplete[iteratedValue], Length[naturals], First[position]],
		HoldComplete[part_] :> (HoldPattern[part] -> If[natural, 0, -1])
	]],
	naturals
]

(* the body with each variable written as the term given for it, which nothing evaluates *)
substitutedBody[body_HoldComplete, substitutions_List] := ReplaceAll[
	body,
	Map[Function[substitution, Replace[substitution, (HoldComplete[variable_] -> HoldComplete[term_]) :> (HoldPattern[variable] :> term)]], substitutions]
]

(* {{HoldComplete[x1], ...}, HoldComplete[body]}, a function of a number of variables applied to them:
   Function[{x1, ...}, body], closed (Quote) or with the values of its locals (Interpret), a pure function with #1, #2
   at iteratedValue and iterationElement, and a function's name f, as the call f[iteratedValue, ...] reads *)
appliedFunction[coreForm["Quote"][held_HoldComplete], locals_, arity_Integer, name_String] := appliedFunction[coreForm["Interpret"][held, {}], locals, arity, name]
appliedFunction[coreForm["Interpret"][HoldComplete[Function[variable_Symbol, body_]], bindings_List, ___], locals_, 1, _] :=
	appliedFunction[coreForm["Interpret"][HoldComplete[Function[{variable}, body]], bindings], locals, 1, ""]
appliedFunction[coreForm["Interpret"][HoldComplete[Function[variables : {__Symbol}, body_]], bindings_List, ___], locals_, arity_Integer, _] /; Length[Unevaluated[variables]] === arity := With[
	{names = Map[HoldComplete, Unevaluated[variables]]},
	{names, ReplaceAll[HoldComplete[body], Select[interpretedSubstitutions[bindings, locals], Function[rule, ! MemberQ[Map[Function[held, Replace[held, HoldComplete[symbol_] :> HoldPattern[symbol]]], names], First[rule]]]]]}
]
appliedFunction[coreForm["Interpret"][HoldComplete[Function[body_]], bindings_List, ___], locals_, arity_Integer, _] /; FreeQ[HoldComplete[body], Function] := {
	Take[{HoldComplete[iteratedValue], HoldComplete[iterationElement]}, arity],
	ReplaceAll[ReplaceAll[HoldComplete[body], interpretedSubstitutions[bindings, locals]], {Slot[1] -> iteratedValue, Slot[2] -> iterationElement}]
}
appliedFunction[coreForm["Global"][name : _String | _Symbol], locals_, arity_Integer, _] := With[
	{callee = Replace[name, symbol_Symbol :> Context[symbol] <> SymbolName[symbol]], names = Take[{"iteratedValue", "iterationElement"}, arity]},
	{
		Take[{HoldComplete[iteratedValue], HoldComplete[iterationElement]}, arity],
		translatedCore[coreForm["Call"][callee, Map[coreForm["Local"], names]], Join[locals, AssociationThread[names, Take[{HoldComplete[iteratedValue], HoldComplete[iterationElement]}, arity]]]]
	}
]
appliedFunction[_, _, arity_Integer, name_String] :=
	Throw[notRead["Form", "Its body has a " <> name <> " of a function that is no function of " <> If[arity === 1, "one variable", "two variables"] <> "."], untranslatable]

rangeProposition[quantifier_, HoldComplete[k_], HoldComplete[type_], HoldComplete[l_], HoldComplete[m_], HoldComplete[body_]] := Replace[quantifier, {
	AllTrue :> HoldComplete[ForAll[{Typed[k, type]}, Implies[l <= k && k <= m, body]]],
	AnyTrue :> HoldComplete[Exists[{Typed[k, type]}, l <= k && k <= m && body]],
	NoneTrue :> HoldComplete[ForAll[{Typed[k, type]}, Implies[l <= k && k <= m, ! body]]]
}]

formDescription::usage = "formDescription[form] describes the part of a definition that stopped the reading, keeping a predicate held."

formDescription[coreForm["Global"][name_String]] := "the symbol " <> Last[StringSplit[name, "`"]]
(* Substitute the predicate inside Unevaluated. A function can have a
   body with effects, and a symbol can have a value of its own. *)
formDescription[coreForm["Interpret"][HoldComplete[Verbatim[PatternTest][_, test_]], ___]] :=
	"an unevaluated pattern test using " <> StringTrim[ToString[Unevaluated[test], InputForm]]
formDescription[coreForm["Interpret"][___]] := "code that the compiler leaves to the evaluator"
formDescription[coreForm["Constant"][constant_]] := "the constant " <> ToString[constant, InputForm]
formDescription[coreForm[name_String][___]] := "the form " <> name <> " of the compiler's Core"
formDescription[_] := "a part that is no form of the compiler's Core"


(* ::Subsection:: *)
(*Signatures of built-ins*)


(* Expressions, the type of any Wolfram Language expression, into which the numbers of the environment go by coercions *)
(* none where the environment has Expressions already, as TypeTheoryEnvironment["WolframLanguage"] does, with its coercion *)
(* Strings, the type of the strings, where the environment does not have it, as TypeTheoryEnvironment["WolframLanguage"]
   does, with the string literals the expressions they are *)
stringsDeclarations[environment_] /; constantDeclaredQ[environment, HoldComplete[Strings]] := {}
stringsDeclarations[_] := {TypeTheoryAxiom[Strings, TypeUniverse[1]]}

expressionsDeclarations[environment_] /; constantDeclaredQ[environment, HoldComplete[Expressions]] := {}
expressionsDeclarations[environment_] := Join[
	{
		TypeTheoryAxiom[Expressions, TypeUniverse[1]],
		TypeTheoryAxiom["expressionOfNatural", NonNegativeIntegers -> Expressions, "Implementation" -> Identity],
		TypeTheoryDefinition["ExpressionOfNaturalCoercion", Function[{Typed[n, NonNegativeIntegers]}, "expressionOfNatural"[n]], "Coercion" -> True]
	},
	If[ constantDeclaredQ[environment, HoldComplete[Integers]],
		{
			TypeTheoryAxiom["expressionOfInteger", Integers -> Expressions, "Implementation" -> Identity],
			TypeTheoryDefinition["ExpressionOfIntegerCoercion", Function[{Typed[n, Integers]}, "expressionOfInteger"[n]], "Coercion" -> True]
		},
		{}
	],
	If[ constantDeclaredQ[environment, HoldComplete[Rationals]],
		{
			TypeTheoryAxiom["expressionOfRational", Rationals -> Expressions, "Implementation" -> Identity],
			TypeTheoryDefinition["ExpressionOfRationalCoercion", Function[{Typed[q, Rationals]}, "expressionOfRational"[q]], "Coercion" -> True]
		},
		{}
	]
]

(* the symbols as the parts of a Sequence, which one symbol alone also has, as Unevaluated[symbol] would not *)
signatures[HoldComplete[symbols__], HoldComplete[signature_]] :=
	Association[Replace[Unevaluated[Sequence[symbols]], symbol_ :> (HoldComplete[symbol] -> TypeTheoryAxiom[symbol, signature, "Implementation" -> symbol]), 1]]

(* precise where the built-in allows, over Expressions otherwise; Wolfram computes each, the kernel never does, but for If,
   which the prelude declares, and which an environment without it gets as $ifDeclaration, read when it is needed *)
$wolframSignatures = Join[
	<|HoldComplete[If] :> $ifDeclaration|>,
	signatures[HoldComplete[Simplify, FullSimplify, Expand, ExpandAll, Factor, Together, Apart, Cancel], HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, A -> A]]],
	signatures[HoldComplete[SameQ, UnsameQ], HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, A -> A -> Booleans]]],
	signatures[
		HoldComplete[ListQ, IntegerQ, AtomQ, NumericQ, NumberQ, BooleanQ, TrueQ, StringQ, AssociationQ, VectorQ, MatrixQ, MissingQ],
		HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, A -> Booleans]]
	],
	signatures[HoldComplete[D, ReplaceAll, Dot, Solve, Integrate, Coefficient, Limit, Series], HoldComplete[Expressions -> Expressions -> Expressions]],
	signatures[HoldComplete[Sqrt, Exp, Log, Sin, Cos, Tan, Abs, N, Det, Transpose, Normal, Inverse, Tr], HoldComplete[Expressions -> Expressions]],
	(* total on lists, so typed by their elements *)
	signatures[HoldComplete[Range], HoldComplete[NonNegativeIntegers -> {NonNegativeIntegers}]],
	signatures[HoldComplete[Sort, DeleteDuplicates], HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, {A} -> {A}]]],
	signatures[HoldComplete[MemberQ], HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, {A} -> A -> Booleans]]],
	signatures[HoldComplete[AllTrue, AnyTrue, NoneTrue], HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, {A} -> (A -> Booleans) -> Booleans]]],
	signatures[HoldComplete[Select], HoldComplete[ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, {A} -> (A -> Booleans) -> {A}]]],
	signatures[HoldComplete[Total], HoldComplete[{Expressions} -> Expressions]],
	(* the strings *)
	signatures[HoldComplete[StringReverse, ToUpperCase, ToLowerCase, StringTrim, Capitalize], HoldComplete[Strings -> Strings]],
	signatures[HoldComplete[StringJoin], HoldComplete[Strings -> Strings -> Strings]],
	signatures[HoldComplete[StringLength], HoldComplete[Strings -> NonNegativeIntegers]],
	signatures[HoldComplete[StringTake, StringDrop, StringRepeat], HoldComplete[Strings -> NonNegativeIntegers -> Strings]],
	signatures[HoldComplete[StringContainsQ, StringStartsQ, StringEndsQ, StringMatchQ], HoldComplete[Strings -> Strings -> Booleans]],
	signatures[HoldComplete[Characters, StringSplit], HoldComplete[Strings -> {Strings}]],
	signatures[HoldComplete[ToString, TextString], HoldComplete[Expressions -> Strings]],
	(* partial, as First of an empty list, or of any expression, so over Expressions *)
	signatures[HoldComplete[First, Last, Rest, Most, Flatten, Missing, Association, Head, Keys, Values], HoldComplete[Expressions -> Expressions]],
	signatures[HoldComplete[Part, Extract, Apply, Rule, Lookup, KeyExistsQ, FreeQ, Count, Take, Drop, Coefficient, Mod, Quotient], HoldComplete[Expressions -> Expressions -> Expressions]]
]
