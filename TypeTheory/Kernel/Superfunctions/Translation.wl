(* ::Package:: *)

(*
Between the kernel's core terms and the Wolfram Language's expressions over the natural numbers, the integers and
the rationals: a core proposition as a condition Reduce and Resolve can work with, a condition back as a core
proposition, and the search of instances that evaluates a universal statement at small values, each constant named by a
function of the language called by that name. Untrusted: the kernel decides each instance the search keeps.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[coreExprToWolfram]
PackageScoped[corePropToWolfram]
PackageScoped[domainLessCore]
PackageScoped[domainLessEqualCore]
PackageScoped[domainTypeCore]
PackageScoped[elementView]
PackageScoped[elementsRestored]
PackageScoped[instanceLiteral]
PackageScoped[instanceSearch]
PackageScoped[guardedConclusion]
PackageScoped[instanceTruth]
PackageScoped[instanceFunction]
PackageScoped[instanceTuples]
PackageScoped[namedCall]
PackageScoped[$namedCalls]
PackageScoped[numberDomainExtended]
PackageScoped[stripDomainGuards]
PackageScoped[wlCondToCoreIn]
PackageScoped[wlExprToCoreIn]
PackageScoped[wolframCondToCore]


(* ::Section:: *)
(*Usage Messages*)


coreExprToWolfram::usage = "coreExprToWolfram[environment, context, varMap, term] gives the Wolfram Language expression of the core number term, its free variables named by varMap, or $Failed."
corePropToWolfram::usage = "corePropToWolfram[environment, context, varMap, proposition] gives the Wolfram Language condition of the core proposition, its free variables named by varMap, id -> symbol, or $Failed. Where $namedCalls is True, a constant named by a function of the language is a namedCall."
domainLessCore::usage = "domainLessCore[domain, a, b] gives the core proposition a < b over domain."
domainLessEqualCore::usage = "domainLessEqualCore[domain, a, b] gives the core proposition a <= b over domain."
domainTypeCore::usage = "domainTypeCore[domain] gives the core type of NonNegativeIntegers, Integers or Rationals."
instanceLiteral::usage = "instanceLiteral[domain, value] gives the core literal of an exact number or a list of exact numbers in domain."
elementView::usage = "elementView[environment, context, ids, body] gives <|\"Context\", \"Body\", \"Subtypes\"|>, the statement over the variables ids as the searches of the Wolfram Language read it: each variable of a subtype {x ∶ A /; p} of type A, its element the variable itself and its guard a premise of the body; \"Subtypes\" the ids of those variables."
elementsRestored::usage = "elementsRestored[term, ids] gives the term of an element view with each variable of ids, a variable of a subtype, as its element again."
instanceSearch::usage = "instanceSearch[environment, coreStatement, count, timeLimit] evaluates the universal statement at up to about count small values within timeLimit seconds, over natural numbers, integers, rationals, lists of these numbers and subtypes, and gives <|\"Domains\", \"Counterexamples\" -> at most three value tuples, \"Checked\" -> the instances found true, \"Bound\", \"Literals\"|>, with \"MaximumLength\" for a list, \"Literals\" the function that gives the core values of a tuple, $Failed for a guard not decided. instanceSearch[environment, context, ids, body, conditions, count, timeLimit] tests the body only at values that meet the conditions."
instanceTruth::usage = "instanceTruth[body, variables, values] gives the value of the Wolfram Language condition body with the variables replaced by the values and each namedCall made: True, False, or what it gives otherwise."
instanceTuples::usage = "instanceTuples[domains, count] gives about count tuples of values of the number and list domains, the smallest first."
namedCall::usage = "namedCall[HoldComplete[f]][arguments] stands for the call f[arguments], made once instanceTruth puts numbers in."
$namedCalls::usage = "$namedCalls is True where a search evaluates instances: corePropToWolfram then translates a constant named by a function of the Wolfram Language, as PrimeQ, to a namedCall of it."
numberDomainExtended::usage = "numberDomainExtended[environment, context, type] gives NonNegativeIntegers, Integers or Rationals for a type of those numbers, None for any other."
stripDomainGuards::usage = "stripDomainGuards[condition, variables, domains] gives the condition from Reduce without the guards the domains imply, as 0 <= n of a natural number n."
wlCondToCoreIn::usage = "wlCondToCoreIn[environment, revVarMap, domain, condition] gives the core proposition of the Wolfram Language condition over domain, NonNegativeIntegers, Integers or Rationals, or $Failed."
wlExprToCoreIn::usage = "wlExprToCoreIn[environment, revVarMap, domain, expression] gives the core term of the Wolfram Language number expression over domain, or $Failed."
wolframCondToCore::usage = "wolframCondToCore[environment, context, revVarMap, domains, condition] gives the core proposition of the Wolfram Language condition, its symbols mapped back by revVarMap, symbol -> id, in the widest of the domains, or $Failed."


(* ::Section:: *)
(*Function Definitions*)


numberDomainExtended[environment_, context_, type_] := Which[
	naturalNumberTypeQ[environment, context, type], NonNegativeIntegers,
	integerTypeQ[environment, type], Integers,
	rationalTypeQ[environment, type], Rationals,
	True, None
]

stripDomainGuards[expr_, wlVars_List, domains_List] := stripDomainGuardsStep[expr, Pick[wlVars, domains, NonNegativeIntegers]]

stripDomainGuardsStep[And[parts__], natVars_List] := With[
	{kept = Select[stripDomainGuardsStep[#, natVars] & /@ {parts}, Function[p, p =!= True && ! redundantNatGuardQ[p, natVars]]]},
	Replace[kept, {{} -> True, {one_} :> one, many_ :> And @@ many}]
]

stripDomainGuardsStep[Or[parts__], natVars_List] := Or @@ (stripDomainGuardsStep[#, natVars] & /@ {parts})
stripDomainGuardsStep[Inequality[0, LessEqual, v_, LessEqual, hi_], natVars_List] /; MemberQ[natVars, v] := (v <= hi)
stripDomainGuardsStep[Inequality[0, LessEqual, v_, Less, hi_], natVars_List] /; MemberQ[natVars, v] := (v < hi)
stripDomainGuardsStep[Inequality[lo_, LessEqual, v_, LessEqual, hi_], _] := (lo <= v && v <= hi)
stripDomainGuardsStep[Inequality[lo_, Less, v_, LessEqual, hi_], _] := (lo < v && v <= hi)
stripDomainGuardsStep[Inequality[lo_, LessEqual, v_, Less, hi_], _] := (lo <= v && v < hi)
stripDomainGuardsStep[Inequality[lo_, Less, v_, Less, hi_], _] := (lo < v && v < hi)
stripDomainGuardsStep[other_, natVars_List] := If[redundantNatGuardQ[other, natVars], True, other]

redundantNatGuardQ[v_ >= 0, natVars_List] := MemberQ[natVars, v]
redundantNatGuardQ[0 <= v_, natVars_List] := MemberQ[natVars, v]
redundantNatGuardQ[Element[_, Integers | Reals], _] := True
redundantNatGuardQ[_, _] := False

(* Core proposition -> Wolfram Language expression (extended over N, Z, Q) *)
corePropToWolfram[environment_, context_, varMap_Association, term_] := Replace[term, {
	application[application[application[constantReference[HoldComplete[Equal], _], type_], l_], r_] /; numberDomainExtended[environment, context, type] =!= None :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL == wlR]
		],
	application[application[constantReference[HoldComplete[LessEqual], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL <= wlR]
		],
	application[application[constantReference[HoldComplete[Less], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL < wlR]
		],
	application[application[constantReference[HoldComplete[rel : "integerLessEqual" | "integerLess" | "integerGreaterEqual" | "integerGreater" | "rationalLessEqual" | "rationalLess" | "rationalGreaterEqual" | "rationalGreater"], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[rel, {
					"integerLessEqual" | "rationalLessEqual" :> wlL <= wlR,
					"integerLess" | "rationalLess" :> wlL < wlR,
					"integerGreaterEqual" | "rationalGreaterEqual" :> wlL >= wlR,
					"integerGreater" | "rationalGreater" :> wlL > wlR
				}]
			]
		],
	application[application[constantReference[HoldComplete[And], _], l_], r_] :>
		With[{wlL = corePropToWolfram[environment, context, varMap, l], wlR = corePropToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL && wlR]
		],
	application[application[constantReference[HoldComplete[Or], _], l_], r_] :>
		With[{wlL = corePropToWolfram[environment, context, varMap, l], wlR = corePropToWolfram[environment, context, varMap, r]},
			If[wlL === $Failed || wlR === $Failed, $Failed, wlL || wlR]
		],
	constantReference[HoldComplete[True], _] :> True,
	constantReference[HoldComplete[False], _] :> False,
	dependentFunctionType[_, premise_, constantReference[HoldComplete[False], _], _] :>
		With[{wlP = corePropToWolfram[environment, context, varMap, premise]},
			If[wlP === $Failed, $Failed, Not[wlP]]
		],
	dependentFunctionType[_, premise_, codomain_, _] /; looseBoundRange[codomain] == 0 :>
		With[{wlP = corePropToWolfram[environment, context, varMap, premise], wlC = corePropToWolfram[environment, context, varMap, codomain]},
			If[wlP === $Failed || wlC === $Failed, $Failed, Implies[wlP, wlC]]
		],
	(* where a search evaluates instances, a predicate named by a function of the language, as PrimeQ, by its name *)
	other_ /; TrueQ[$namedCalls] && namedCallQ[other] :> namedCallOf[environment, context, varMap, other],
	other_ :> With[{reduced = weakHeadNormalForm[environment, context, other]},
		If[reduced =!= other, corePropToWolfram[environment, context, varMap, reduced], $Failed]
	]
}]

coreExprToWolfram[environment_, context_, varMap_Association, term_] := Replace[term, {
	freeVariable[id_] /; KeyExistsQ[varMap, id] :> varMap[id],
	constantReference[name_, _] /; KeyExistsQ[varMap, name] :> varMap[name],
	naturalLiteral[n_Integer] :> n,
	constantReference[HoldComplete["zero"], _] :> 0,
	application[constantReference[HoldComplete["successor"], _], a_] :>
		With[{w = coreExprToWolfram[environment, context, varMap, a]}, If[w === $Failed, $Failed, w + 1]],
	application[application[constantReference[HoldComplete[op : Plus | Times | Power | Subtract], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[op, {Plus :> wlL + wlR, Times :> wlL * wlR, Power :> wlL ^ wlR, Subtract :> Max[wlL - wlR, 0]}]
			]
		],
	application[application[constantReference[HoldComplete[op : "integerAddition" | "integerMultiplication" | "integerSubtraction" | "integerPower" | "rationalAddition" | "rationalMultiplication" | "rationalSubtraction" | "rationalDivision" | "rationalPower"], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[op, {
					"integerAddition" | "rationalAddition" :> wlL + wlR,
					"integerMultiplication" | "rationalMultiplication" :> wlL * wlR,
					"integerSubtraction" | "rationalSubtraction" :> wlL - wlR,
					"integerPower" | "rationalPower" :> wlL ^ wlR,
					"rationalDivision" :> If[TrueQ[$namedCalls], rationalQuotientOf[wlL, wlR], wlL / wlR]
				}]
			]
		],
	application[constantReference[HoldComplete["integerNegation" | "rationalNegation"], _], a_] :>
		With[{w = coreExprToWolfram[environment, context, varMap, a]}, If[w === $Failed, $Failed, -w]],
	application[constantReference[HoldComplete["integerOfNatural" | "rationalOfInteger"], _], a_] :>
		coreExprToWolfram[environment, context, varMap, a],
	application[constantReference[HoldComplete["rationalInverse"], _], a_] /; TrueQ[$namedCalls] :>
		With[{w = coreExprToWolfram[environment, context, varMap, a]}, If[w === $Failed, $Failed, rationalQuotientOf[1, w]]],
	application[constantReference[HoldComplete["rationalOfPair"], _], pair_] :> Replace[applicationSpine[pair], {
		{constantReference[HoldComplete["pair"], _], {_, _, numerator_, naturalLiteral[offset_Integer?NonNegative]}} :>
			Replace[coreExprToWolfram[environment, context, varMap, numerator], {n_Integer :> n / (offset + 1), _ -> $Failed}],
		_ -> $Failed
	}],
	(* the remainder, the quotient and the modular power, of natural numbers or integers, as the libraries define them
	   at a divisor 0: Mod[n, 0] is n, Quotient[n, 0] is 0 *)
	application[application[constantReference[HoldComplete[op : Mod | Quotient | "integerMod" | "integerQuotient"], _], l_], r_] :>
		With[{wlL = coreExprToWolfram[environment, context, varMap, l], wlR = coreExprToWolfram[environment, context, varMap, r]},
			If[ wlL === $Failed || wlR === $Failed,
				$Failed,
				Replace[op, {Mod | "integerMod" :> remainderOf[wlL, wlR], Quotient | "integerQuotient" :> quotientOf[wlL, wlR]}]
			]
		],
	application[application[application[constantReference[HoldComplete[PowerMod | "integerPowerMod"], _], a_], n_], m_] :>
		With[{wlA = coreExprToWolfram[environment, context, varMap, a], wlN = coreExprToWolfram[environment, context, varMap, n], wlM = coreExprToWolfram[environment, context, varMap, m]},
			If[MemberQ[{wlA, wlN, wlM}, $Failed], $Failed, powerModOf[wlA, wlN, wlM]]
		],
	(* where a search evaluates instances, a function of the language by its name, and a definition by its value *)
	other_ /; TrueQ[$namedCalls] :> instanceExpression[environment, context, varMap, other],
	_ :> $Failed
}]

(* the libraries' remainder, quotient and modular power, which differ from the Wolfram Language's at a divisor 0 only:
   Mod and the others where the divisor is a number other than 0, and inert where it is a variable, so that an instance
   search's divisor 0, put in after the translation, still gets the libraries' value *)
rationalQuotientOf::usage = "rationalQuotientOf[n, d] gives n divided by d, with value zero at a zero divisor, after both arguments have received values."

rationalQuotientOf[n : _Integer | _Rational, d : _Integer | _Rational] := If[d === 0, 0, n / d]

remainderOf[n_, 0] := n
remainderOf[n_, m_Integer] := Mod[n, m]

quotientOf[_, 0] := 0
quotientOf[n_, m_Integer] := Quotient[n, m]

powerModOf[a_, n_, 0] := a^n
powerModOf[a_Integer, n_Integer, m_Integer] := PowerMod[a, n, m]

(* Named calls, made where instanceSearch sets $namedCalls: a constant named by a function of the Wolfram Language that
   computes on numbers, a built-in of $evaluatedByName or a symbol with definitions of its own, as PureMath's CongruentQ,
   is namedCall[HoldComplete[f]][arguments], which stays as it is until the search puts numbers in and calls f. So a
   search tests a constant by the function it is named by, the conformance the plan asks for, and the kernel decides
   each instance it keeps. The built-ins whose meaning in the libraries differs at an edge, as Mod at a divisor 0, are
   translated by their meaning above instead. *)
$namedCalls = False

$evaluatedByName = HoldComplete /@ Unevaluated[{
	PrimeQ, EvenQ, OddQ, GCD, LCM, Factorial, Binomial, EulerPhi, PrimePi, Fibonacci, LucasL, CoprimeQ, SquareFreeQ,
	PrimeNu, PrimeOmega, MoebiusMu, JacobiSymbol, KroneckerSymbol, CatalanNumber, Factorial2, Prime, NextPrime,
	PartitionsP, PartitionsQ, PrimePowerQ, CompositeQ, BitLength, BitAnd, BitOr, BitXor, BitFlip, IntegerDigits,
	IntegerLength, DigitSum, PerfectNumberQ, Subfactorial, StirlingS1, StirlingS2, BellB, CarmichaelLambda,
	Abs, Sign, Divisors, DivisorSigma, IntegerExponent, FactorInteger, QuotientRemainder, LiouvilleLambda,
	Floor, Ceiling, Round, IntegerPart, FractionalPart, Numerator, Denominator, NumeratorDenominator, ContinuedFraction
}]

evaluatedByNameQ[HoldComplete[symbol_Symbol]] := MemberQ[$evaluatedByName, HoldComplete[symbol]] ||
	(Context[Unevaluated[symbol]] =!= "System`" && DownValues[Unevaluated[symbol]] =!= {})

evaluatedByNameQ[_] := False

(* The integer meanings have string names in the library. Use only the known correspondences with
   the Wolfram Language on all integer inputs. A user-supplied string is never parsed as code. *)
instanceFunction::usage = "instanceFunction[name] gives the held function for testing a library constant on concrete inputs."
instanceFunction[HoldComplete["integerDigitsOfInteger" | "integerDigitsInBase" | "integerDigitsInBaseOfInteger" |
	"integerDigitsPadded" | "integerDigitsPaddedOfInteger"]] := HoldComplete[IntegerDigits]
instanceFunction[HoldComplete["integerLengthOfInteger"]] := HoldComplete[IntegerLength]
instanceFunction[HoldComplete["digitSumInBase" | "digitSumOfDigits" | "integerDigitSum" | "integerDigitSumInBase" | "integerDigitSumOfDigits"]] := HoldComplete[DigitSum]
instanceFunction[HoldComplete["integerBitFlip"]] := HoldComplete[BitFlip]
instanceFunction[HoldComplete["integerPerfectNumber"]] := HoldComplete[PerfectNumberQ]
instanceFunction[HoldComplete["integerAbs" | "rationalAbs"]] := HoldComplete[Abs]
instanceFunction[HoldComplete["integerSign" | "rationalSign"]] := HoldComplete[Sign]
instanceFunction[HoldComplete["integerPrime"]] := HoldComplete[PrimeQ]
instanceFunction[HoldComplete["integerPrimePi"]] := HoldComplete[PrimePi]
instanceFunction[HoldComplete["integerPrimePower"]] := HoldComplete[PrimePowerQ]
instanceFunction[HoldComplete["integerSquareFree"]] := HoldComplete[SquareFreeQ]
instanceFunction[HoldComplete["integerComposite"]] := HoldComplete[CompositeQ]
instanceFunction[HoldComplete["integerEulerPhi"]] := HoldComplete[EulerPhi]
instanceFunction[HoldComplete["integerMoebiusMu"]] := HoldComplete[MoebiusMu]
instanceFunction[HoldComplete["integerCoprime"]] := HoldComplete[CoprimeQ]
instanceFunction[HoldComplete["integerGCD"]] := HoldComplete[GCD]
instanceFunction[HoldComplete["integerLCM"]] := HoldComplete[LCM]
instanceFunction[HoldComplete["integerFibonacci"]] := HoldComplete[Fibonacci]
instanceFunction[HoldComplete["integerLucasL"]] := HoldComplete[LucasL]
instanceFunction[HoldComplete["integerBinomial"]] := HoldComplete[Binomial]
instanceFunction[HoldComplete["integerDivisors"]] := HoldComplete[Divisors]
instanceFunction[HoldComplete["integerDivisorSigma"]] := HoldComplete[DivisorSigma]
instanceFunction[HoldComplete["integerExponentOfInteger"]] := HoldComplete[IntegerExponent]
instanceFunction[HoldComplete["integerQuotientRemainder"]] := HoldComplete[QuotientRemainder]
instanceFunction[HoldComplete["integerPrimeNu"]] := HoldComplete[PrimeNu]
instanceFunction[HoldComplete["integerPrimeOmega"]] := HoldComplete[PrimeOmega]
instanceFunction[HoldComplete["integerCarmichaelLambda"]] := HoldComplete[CarmichaelLambda]
instanceFunction[HoldComplete["integerLiouvilleLambda"]] := HoldComplete[LiouvilleLambda]

instanceFunction[name_] := name

namedCallQ[term_] := MatchQ[applicationSpine[term], {constantReference[name_HoldComplete, _], {__}} /; evaluatedByNameQ[instanceFunction[name]]]

namedCallOf[environment_, context_, varMap_, term_] := Replace[applicationSpine[term], {
	{constantReference[name_HoldComplete, _], arguments_List} :> instanceOperation[environment, context, varMap, instanceFunction[name], arguments],
	_ -> $Failed
}]

(* A concrete subtype argument such as the positive bound 1 is represented by its
   element and a proof. The Wolfram Language function takes the element alone.
   The original typed application, including that proof, is kept for verification. *)
instanceExpression[environment_, context_, varMap_, application[application[application[application[
	constantReference[HoldComplete["subtype"], _], _], _], element_], _]] :=
	coreExprToWolfram[environment, context, varMap, element]

(* A list is built from its entries. Skip the implicit type and keep list operations inert during
   translation. Applying Length to an uninstantiated variable would give zero. *)
instanceExpression[_, _, _, application[constantReference[HoldComplete["{}"], _], _]] := {}
instanceExpression[environment_, context_, varMap_, application[application[application[
	constantReference[HoldComplete["Prepend"], _], _], element_], rest_]] :=
	instanceOperation[environment, context, varMap, HoldComplete[Prepend], {rest, element}]
instanceExpression[environment_, context_, varMap_, application[application[constantReference[HoldComplete[head : Length | Reverse], _], _], list_]] :=
	instanceOperation[environment, context, varMap, HoldComplete[head], {list}]
instanceExpression[environment_, context_, varMap_, application[application[application[constantReference[HoldComplete[head : Join | Append], _], _], list_], item_]] :=
	instanceOperation[environment, context, varMap, HoldComplete[head], {list, item}]

instanceOperation::usage = "instanceOperation[environment, context, variables, name, arguments] translates the explicit arguments of an operation and delays its evaluation."
instanceOperation[environment_, context_, varMap_, name_, arguments_List] := With[
	{values = Map[Function[argument, coreExprToWolfram[environment, context, varMap, argument]], arguments]},
	If[MemberQ[values, $Failed], $Failed, namedCall[name] @@ values]
]

(* a term of a search's instance: a named call, or the value of a definition, one step of reduction at a time *)
instanceExpression[environment_, context_, varMap_, term_] := If[ namedCallQ[term],
	namedCallOf[environment, context, varMap, term],
	With[{reduced = weakHeadNormalForm[environment, context, term]},
		If[reduced =!= term, coreExprToWolfram[environment, context, varMap, reduced], $Failed]
	]
]

(* Wolfram Language condition -> core TypeTheory proposition *)
wolframCondToCore[environment_, context_, revVarMap_Association, domains_Association, cond_] := Module[{primaryDomain},
	primaryDomain = If[ MemberQ[Values[domains], Rationals],
		Rationals,
		If[MemberQ[Values[domains], Integers], Integers, NonNegativeIntegers]
	];
	wlCondToCoreIn[environment, revVarMap, primaryDomain, cond]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, True] := coreTrue[]
wlCondToCoreIn[environment_, revVarMap_, domain_, False] := coreFalse[]
wlCondToCoreIn[environment_, revVarMap_, domain_, Not[p_]] := With[{cp = wlCondToCoreIn[environment, revVarMap, domain, p]},
	If[cp === $Failed, $Failed, coreNegation[environment, cp]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, And[a_, b__]] := With[
	{parts = wlCondToCoreIn[environment, revVarMap, domain, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreConjunction, parts]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, Or[a_, b__]] := With[
	{parts = wlCondToCoreIn[environment, revVarMap, domain, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreDisjunction, parts]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, Equal[a_, b_]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, domain, a], cb = wlExprToCoreIn[environment, revVarMap, domain, b]},
	If[ca === $Failed || cb === $Failed, $Failed, coreEquality[domainTypeCore[domain], ca, cb, {1}]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, Unequal[a_, b_]] := With[
	{eq = wlCondToCoreIn[environment, revVarMap, domain, Equal[a, b]]},
	If[eq === $Failed, $Failed, coreNegation[environment, eq]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, LessEqual[a_, b_]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, domain, a], cb = wlExprToCoreIn[environment, revVarMap, domain, b]},
	If[ca === $Failed || cb === $Failed, $Failed, domainLessEqualCore[domain, ca, cb]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, GreaterEqual[a_, b_]] := wlCondToCoreIn[environment, revVarMap, domain, LessEqual[b, a]]
wlCondToCoreIn[environment_, revVarMap_, domain_, Less[a_, b_]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, domain, a], cb = wlExprToCoreIn[environment, revVarMap, domain, b]},
	If[ca === $Failed || cb === $Failed, $Failed, domainLessCore[domain, ca, cb]]
]

wlCondToCoreIn[environment_, revVarMap_, domain_, Greater[a_, b_]] := wlCondToCoreIn[environment, revVarMap, domain, Less[b, a]]
wlCondToCoreIn[_, _, _, _] := $Failed

domainTypeCore[NonNegativeIntegers] := coreNaturals[]
domainTypeCore[Integers] := coreIntegers[]
domainTypeCore[Rationals] := coreRationals[]

domainLessEqualCore[NonNegativeIntegers, a_, b_] := coreNaturalLessEqual[a, b]
domainLessEqualCore[Integers, a_, b_] := coreIntegerLessEqual[a, b]
domainLessEqualCore[Rationals, a_, b_] := makeApplication[coreConstant[HoldComplete["rationalLessEqual"]], {a, b}]

domainLessCore[NonNegativeIntegers, a_, b_] := coreNaturalLessEqual[coreNaturalPlus[a, naturalLiteral[1]], b]
domainLessCore[Integers, a_, b_] := coreIntegerLess[a, b]
domainLessCore[Rationals, a_, b_] := makeApplication[coreConstant[HoldComplete["rationalLess"]], {a, b}]

wlExprToCoreIn[environment_, revVarMap_Association, domain_, v_] /; KeyExistsQ[revVarMap, v] := Replace[revVarMap[v], {
	id_Integer :> freeVariable[id],
	name_HoldComplete :> coreConstant[name]
}]

wlExprToCoreIn[_, _, NonNegativeIntegers, n_Integer?NonNegative] := naturalLiteral[n]
wlExprToCoreIn[_, _, Integers, n_Integer] := coreIntegerLiteral[n]
wlExprToCoreIn[_, _, Rationals, n_Integer] := Construct[application, coreConstant[HoldComplete["rationalOfInteger"]], coreIntegerLiteral[n]]
wlExprToCoreIn[environment_, revVarMap_, NonNegativeIntegers, Plus[a_, b__]] := Module[{terms, pos, neg},
	terms = {a, b};
	If[ AllTrue[terms, ! MatchQ[#, _Integer?Negative | Times[_Integer?Negative, __]] &],
		With[{parts = wlExprToCoreIn[environment, revVarMap, NonNegativeIntegers, #] & /@ terms},
			If[MemberQ[parts, $Failed], $Failed, Fold[coreNaturalPlus, parts]]
		],
		$Failed
	]
]

wlExprToCoreIn[environment_, revVarMap_, Integers, Plus[a_, b__]] := With[
	{parts = wlExprToCoreIn[environment, revVarMap, Integers, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreIntegerAddition, parts]]
]

wlExprToCoreIn[environment_, revVarMap_, NonNegativeIntegers, Times[a_, b__]] := With[
	{parts = wlExprToCoreIn[environment, revVarMap, NonNegativeIntegers, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreNaturalTimes, parts]]
]

wlExprToCoreIn[environment_, revVarMap_, Integers, Times[-1, x_]] := With[
	{cx = wlExprToCoreIn[environment, revVarMap, Integers, x]},
	If[cx === $Failed, $Failed, coreIntegerNegation[cx]]
]

wlExprToCoreIn[environment_, revVarMap_, Integers, Times[a_, b__]] := With[
	{parts = wlExprToCoreIn[environment, revVarMap, Integers, #] & /@ {a, b}},
	If[MemberQ[parts, $Failed], $Failed, Fold[coreIntegerMultiplication, parts]]
]

wlExprToCoreIn[environment_, revVarMap_, NonNegativeIntegers, Power[a_, k_Integer?NonNegative]] := With[
	{ca = wlExprToCoreIn[environment, revVarMap, NonNegativeIntegers, a]},
	If[ca === $Failed, $Failed, coreNaturalPower[ca, naturalLiteral[k]]]
]

(* the remainder by a number, where the environment declares it: Mod of natural numbers, "integerMod" of integers *)
wlExprToCoreIn[environment_, revVarMap_, domain : NonNegativeIntegers | Integers, Mod[a_, m_Integer?Positive]] := With[
	{
		ca = wlExprToCoreIn[environment, revVarMap, domain, a],
		cm = wlExprToCoreIn[environment, revVarMap, domain, m],
		name = If[domain === NonNegativeIntegers, HoldComplete[Mod], HoldComplete["integerMod"]]
	},
	If[ca === $Failed || cm === $Failed || ! constantDeclaredQ[environment, name], $Failed, makeApplication[coreConstant[name], {ca, cm}]]
]

wlExprToCoreIn[_, _, _, _] := $Failed

(* A tuple supplies evidence only where all the premises of the statement and any extra guards hold.
   Keep a negation as the conclusion, even in a library that writes it as an implication of False. Do not
   unfold a predicate to look for more premises: its own definition may well be an implication. *)
guardedConclusion::usage = "guardedConclusion[statement, guards] gives the conclusion and guards with the statement's premises added."
guardedConclusion[dependentFunctionType[_, premise_, conclusion_, _], guards_List] /;
	conclusion =!= coreFalse[] && looseBoundRange[conclusion] === 0 :=
	guardedConclusion[conclusion, Append[guards, premise]]
guardedConclusion[statement_, guards_List] := {statement, guards}

(* For the leading binders of a universal statement, try small numbers or short lists of numbers
   and evaluate the body, each constant named by a
   function of the language called by that name (instanceTruth). The instances it finds false are counterexamples to
   try in the kernel, at most three. Only instances satisfying the premises count as evidence. A binder of a subtype {x ∶ A /; p} of
   a number type takes the numbers of A where p holds, its element in the body being the number;
   "Literals" gives the core values of a tuple, a subtype's element with the proof of its guard by computation. The
   search ends at the time limit, at the third counterexample, or at the third instance in a row that takes longer than
   an instance may. "Bound" is the greatest absolute value of a number tried, including list entries, and
   "MaximumLength" gives the longest list in the supporting examples. The kernel checks each counterexample
   independently. The samples alone prove nothing. *)
instanceSearch[environment_, coreStmt_, count_Integer, timeLimit_] := With[{unpacked = peelLeadingDataBinders[environment, <||>, coreStmt]},
	instanceSearch[environment, unpacked["Context"], unpacked["VariableIds"], unpacked["Body"], {}, count, timeLimit]
]

instanceSearch[environment_, variableContext_Association, ids_List, statement_, conditions_List, count_Integer, timeLimit_] := Module[
	{subtypes, context, domains, variables, conclusion, premises, body, guards},
	{conclusion, premises} = guardedConclusion[statement, conditions];
	subtypes = instanceSubtypes[environment, variableContext, ids];
	context = Association[KeyValueMap[Function[{id, entry}, id -> If[KeyExistsQ[subtypes, id], Append[entry, "Type" -> subtypes[id]["Base"]], entry]], variableContext]];
	domains = Map[Function[id, instanceDomain[environment, context, context[id]["Type"]]], ids];
	variables = Table[Subscript[\[FormalX], k], {k, Length[ids]}];
	{body, guards} = If[ ids === {} || ! AllTrue[domains, MatchQ[NonNegativeIntegers | Integers | Rationals | {NonNegativeIntegers | Integers | Rationals}]],
		{$Failed, {}},
		Block[{$namedCalls = True}, With[{variableMap = AssociationThread[ids, variables]},
			{
				corePropToWolfram[environment, context, variableMap, elementsAsNumbers[conclusion, Keys[subtypes]]],
				Map[
					Function[condition, corePropToWolfram[environment, context, variableMap, elementsAsNumbers[condition, Keys[subtypes]]]],
					Join[instanceGuards[subtypes], premises]
				]
			}
		]]
	];
	If[ body === $Failed || MemberQ[guards, $Failed],
		<|"Domains" -> domains, "Counterexamples" -> {}, "Checked" -> 0, "Bound" -> 0, "Literals" -> instanceLiterals[environment, ids, domains, subtypes]|>,
		(* Test the guards with each instance, inside its time limit. A tuple outside the domain supplies
		   no evidence, and no guard on a later tuple is run after the third counterexample. *)
		With[{test = With[{result = body}, If[And @@ guards, result, None]]},
			Module[{counterexamples = {}, checked = 0, bound = 0, maximumLength = 0, lists = AnyTrue[domains, ListQ], abortedInARow = 0},
				TimeConstrained[
					Catch[Scan[
						Function[values, Replace[instanceTruth[test, variables, values], {
							False :> (
								abortedInARow = 0;
								bound = Max[bound, Abs[Flatten[values]]];
								AppendTo[counterexamples, values];
								If[Length[counterexamples] >= 3, Throw[Null, instanceSearch]]
							),
							True :> (
								abortedInARow = 0;
								bound = Max[bound, Abs[Flatten[values]]];
								If[lists, maximumLength = Max[maximumLength, Cases[values, list_List :> Length[list]]]];
								checked++
							),
							(* the values come smallest first, so three instances in a row that take longer than an instance
							   may end the search: the ones after them compute more, as a definition by recursion on the two
							   values before, which the Wolfram Language computes in time exponential in n *)
							$Aborted :> (abortedInARow++; If[abortedInARow >= 3, Throw[Null, instanceSearch]]),
							_ :> Null
						}]],
						instanceTuples[domains, count]
					], instanceSearch],
					timeLimit
				];
				Join[
					<|"Domains" -> domains, "Counterexamples" -> counterexamples, "Checked" -> checked,
						"Bound" -> bound, "Literals" -> instanceLiterals[environment, ids, domains, subtypes]|>,
					If[lists, <|"MaximumLength" -> maximumLength|>, <||>]
				]
			]
		]
	]
]

(* Unfold aliases for lists and subtypes, but stop at the named number
   domains. Unfolding Integers itself would expose its quotient and lose
   the information needed to enumerate signed values. *)
instanceType::usage = "instanceType[environment, context, type] unfolds aliases of a type used by the instance search."

instanceType[environment_, context_, name_constantReference] := FixedPoint[
	Function[type, If[ MatchQ[type, constantReference[Except[HoldComplete[NonNegativeIntegers | Integers | Rationals]], _]],
		reduceHead[environment, context, type],
		type
	]],
	name
]
instanceType[_, _, type_] := type

instanceSubtypes::usage = "instanceSubtypes[environment, context, ids] gives the subtypes of the indicated variables by identifier."

instanceSubtypes[environment_, context_, ids_List] := Select[
	AssociationMap[Function[id, subtypeParts[instanceType[environment, context, context[id]["Type"]]]], ids],
	AssociationQ
]

instanceDomain::usage = "instanceDomain[environment, context, type] gives the number domain of a binder or of the elements of a list binder."

instanceDomain[environment_, context_, type_] := Replace[instanceType[environment, context, type], {
	application[constantReference[HoldComplete[List], _], element_] :> {numberDomainExtended[environment, context, instanceType[environment, context, element]]},
	domain_ :> numberDomainExtended[environment, context, domain]
}]

(* <|"Levels", "Base", "Predicate"|> of a subtype {x ∶ A /; p}, the universe levels, A and p, or None for another type *)
subtypeParts[application[application[constantReference[HoldComplete[Subtype], levels_List], base_], predicate_]] := <|"Levels" -> levels, "Base" -> base, "Predicate" -> predicate|>
subtypeParts[_] := None

(* the body with the element of each subtype variable among ids as the variable itself, of the subtype's base type *)
elementsAsNumbers[body_, ids_List] := ReplaceAll[body, projection[HoldComplete[Subtype], 0, freeVariable[id_ /; MemberQ[ids, id]]] :> freeVariable[id]]

(* Read the guards in binder order. A bound on a later value can involve the
   element of an earlier subtype variable. *)
instanceGuards::usage = "instanceGuards[subtypes] gives the predicates on the values of subtype variables, with earlier subtype elements replaced by their values."

instanceGuards[subtypes_Association] := KeyValueMap[
	Function[{id, parts}, elementsAsNumbers[betaNormalize[Construct[application, parts["Predicate"], freeVariable[id]]], Keys[subtypes]]],
	subtypes
]

(* The statement as the searches of the Wolfram Language read it: a variable of a subtype {x ∶ ℕ /; p} a natural number,
   its element the variable itself and its guard a premise of the body, so that ∀ m ∶ {m ∶ ℕ /; m > 0}, congruentQ[a^m, a, m]
   is ∀ m ∶ ℕ, m > 0 ⇒ congruentQ[a^m, a, m], the call evaluated at the number m *)
elementView[environment_, context_Association, ids_List, body_] := With[
	{subtypes = instanceSubtypes[environment, context, ids]},
	<|
		"Context" -> Association[KeyValueMap[Function[{id, entry}, id -> If[KeyExistsQ[subtypes, id], Append[entry, "Type" -> subtypes[id]["Base"]], entry]], context]],
		"Body" -> Fold[
			Function[{conclusion, guard}, coreImplication[guard, conclusion]],
			elementsAsNumbers[body, Keys[subtypes]],
			Reverse[instanceGuards[subtypes]]
		],
		"Subtypes" -> Keys[subtypes]
	|>
]

(* a term of the element view with each of the subtype variables ids as its element again, m〚element〛 *)
elementsRestored[term_, ids_List] := ReplaceAll[term, freeVariable[id_ /; MemberQ[ids, id]] :> projection[HoldComplete[Subtype], 0, freeVariable[id]]]

(* Read each value as a literal in its domain. For a subtype, prove
   the guard by computation. A later guard can mention earlier values,
   so substitute their closed terms, including any proofs of bounds. *)
instanceLiterals[environment_, ids_List, domains_List, subtypes_Association] := Function[values, Values[Fold[
	Function[{earlier, entry}, With[
		{id = First[entry], literal = Apply[instanceLiteral, Rest[entry]]},
		Append[earlier, id -> If[ KeyExistsQ[subtypes, id],
			subtypeLiteral[environment, ReplaceAll[subtypes[id], freeVariable[key_] /; KeyExistsQ[earlier, key] :> earlier[key]], literal],
			literal
		]]
	]],
	<||>,
	MapThread[List, {ids, domains, values}]
]]]

subtypeLiteral[environment_, parts_Association, literal_] := Replace[
	proveFromCore[environment, betaNormalize[Construct[application, parts["Predicate"], literal]], {}, {TypeTheoryTactic["Decide"]}],
	{
		proof_TypeTheoryProof :> makeApplication[constantReference[HoldComplete["subtype"], parts["Levels"]], {parts["Base"], parts["Predicate"], literal, completedProofTerm[proof]}],
		_ -> $Failed
	}
]

(* Replacing the head reaches nested calls too. Evaluate only the branches that the instance takes.
   If a call stays unevaluated or gives a failure, even a surrounding predicate like PrimeQ must not
   turn it into evidence. An instance with no value is neither confirmed nor a counterexample. *)
instanceTruth[body_, variables_List, values_List] := Quiet[TimeConstrained[
	Catch[ReplaceAll[ReplaceAll[body, Thread[variables -> values]], namedCall -> instanceCall], instanceTruth],
	0.5,
	$Aborted
]]

instanceCall::usage = "instanceCall[held][arguments] computes a named call on concrete data or skips this instance."
(* Test digits by the Wolfram Language only where its base agrees with the library. *)
instanceCall[HoldComplete[IntegerDigits | IntegerLength | DigitSum]][_, base_Integer, ___] /; base < 2 := Throw[$Failed, instanceTruth]
(* Skip inputs on which the library has a total value but the evaluator
   has no corresponding integer or list of integers. *)
instanceCall[HoldComplete[IntegerExponent]][x_Integer, b_Integer] /; x == 0 || b < 2 := Throw[$Failed, instanceTruth]
instanceCall[HoldComplete[Divisors]][0] := Throw[$Failed, instanceTruth]
instanceCall[HoldComplete[DivisorSigma | QuotientRemainder]][_, 0] := Throw[$Failed, instanceTruth]

instanceCall[HoldComplete[function_Symbol]][arguments___] := If[ AllTrue[{arguments}, instanceValueQ],
	With[{value = function[arguments]}, If[instanceValueQ[value], value, Throw[$Failed, instanceTruth]]],
	Throw[$Failed, instanceTruth]
]

instanceValueQ::usage = "instanceValueQ[value] tests for exact data that can be passed to another call in an instance."
instanceValueQ[True | False | _Integer | _Rational | _String] := True
instanceValueQ[values_List] := AllTrue[values, instanceValueQ]
instanceValueQ[_] := False

(* Even two values per variable give 2^k tuples for k variables. When this
   exceeds the sample count, enumerate only the first requested subsets of
   positions to change. These start with the empty subset, then singletons.
   The first two values are 0 and 1 for a number, {} and {0} for a list. *)
instanceTuples[domains_List, count_Integer] := Which[
	count <= 0, {},
	domains === {}, {{}},
	Length[domains] >= IntegerLength[count, 2], sparseInstances[domains, count],
	True, instanceProduct[domains, Floor[count^(1 / Length[domains])]]
]

sparseInstances::usage = "sparseInstances[domains, count] varies the fewest arguments first, without forming the whole product of their first two values."

sparseInstances[domains_List, count_Integer] := With[
	{
		first = Map[Function[domain, If[ListQ[domain], {}, 0]], domains],
		changes = MapIndexed[Function[{domain, index}, First[index] -> If[ListQ[domain], {0}, 1]], domains]
	},
	Map[Function[parts, ReplacePart[first, parts]], Subsets[changes, All, count]]
]

(* The positive Calkin-Wilf sequence contains each positive rational once.
   Include both signs and zero. Small fractions occur from the start. *)
instanceNumbers::usage = "instanceNumbers[domain, size] gives small exact values in the number domain."

instanceNumbers[NonNegativeIntegers, size_Integer] := Range[0, size - 1]
instanceNumbers[Integers, size_Integer] := Take[Prepend[Riffle[Range[size], -Range[size]], 0], size]
instanceNumbers[Rationals, size_Integer] := With[
	{positive = NestList[Function[x, 1 / (2 Floor[x] + 1 - x)], 1, Max[0, Quotient[size, 2] - 1]]},
	Take[Prepend[Riffle[positive, -positive], 0], size]
]

instanceMagnitude::usage = "instanceMagnitude[value] orders a fraction by the larger of its absolute numerator and denominator."

instanceMagnitude[value_Integer] := Abs[value]
instanceMagnitude[value_Rational] := Max[Abs[Numerator[value]], Denominator[value]]

(* In the complete product, use at most size values per variable. *)
instanceProduct::usage = "instanceProduct[domains, size] gives the product of the samples of each domain, smallest tuples first."

instanceProduct[domains_List, size_Integer] := SortBy[
	Tuples[Map[Function[domain, instanceNumbers[domain, size]], domains]],
	Function[tuple, With[{sizes = Map[instanceMagnitude, tuple]}, {Max[sizes], Total[sizes], Count[tuple, _?Negative]}]]
]

(* A single list binder. Try short lists first, including the empty list and negative integer
   entries. The fixed length limit keeps the number of tuples independent of large input bounds. *)
instanceTuples[{{domain : NonNegativeIntegers | Integers | Rationals}}, count_Integer?Positive] := With[
	{alphabet = instanceNumbers[domain, If[domain === NonNegativeIntegers, 4, If[domain === Rationals, 7, 5]]]},
	Map[List, Take[Catenate[Table[Tuples[alphabet, size], {size, 0, 4}]], UpTo[count]]]
]

(* Both the length and the entries of a list contribute to the order of the tuples. *)
instanceProduct[domains_List, size_Integer] /; AnyTrue[domains, ListQ] := SortBy[
	Tuples[Map[Function[domain, Map[First, instanceTuples[{domain}, size]]], domains]],
	Function[tuple, With[{entries = Flatten[tuple], lengths = Cases[tuple, list_List :> Length[list]]},
		With[{sizes = Map[instanceMagnitude, entries]},
			{Max[0, sizes, lengths], Total[sizes] + Total[lengths], Count[entries, _?Negative]}
		]
	]]
]

(* the core literal of a value in its domain *)
instanceLiteral[NonNegativeIntegers, value_Integer] := naturalLiteral[value]
instanceLiteral[Integers, value_Integer] := coreIntegerLiteral[value]
instanceLiteral[Rationals, value_Integer] := Construct[application, coreConstant[HoldComplete["rationalOfInteger"]], coreIntegerLiteral[value]]
instanceLiteral[Rationals, value_Rational] := Construct[application, coreConstant[HoldComplete["rationalOfPair"]],
	makeApplication[coreConstant[HoldComplete["pair"], {0, 0}], {
		coreIntegers[], coreNaturals[], coreIntegerLiteral[Numerator[value]], naturalLiteral[Denominator[value] - 1]
	}]
]
instanceLiteral[{domain : NonNegativeIntegers | Integers | Rationals}, values_List] := With[{type = domainTypeCore[domain]},
	Fold[
		Function[{tail, value}, makeApplication[coreConstant[HoldComplete["Prepend"], {0}], {type, instanceLiteral[domain, value], tail}]],
		Construct[application, coreConstant[HoldComplete["{}"], {0}], type],
		Reverse[values]
	]
]
