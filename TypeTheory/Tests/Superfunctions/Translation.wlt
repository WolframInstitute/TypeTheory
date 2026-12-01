(* ::Package:: *)

(* Tests for Superfunctions/Translation.wl: the translation between core terms and the Wolfram Language and the search of instances. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]


(* a congruence of the number-theory environment, written as PureMath's CongruentQ reads *)
congruences = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]
}]


(* a predicate named by a function of the language stays a named call on a variable, so that PrimeQ of a symbol, which
   the language takes as False, is never evaluated; a search calls it on numbers only *)
VerificationTest[
	With[{x = Subscript[\[FormalX], 1]},
		Block[{WolframInstitute`TypeTheory`PackageScope`$namedCalls = True},
			With[{translated = WolframInstitute`TypeTheory`PackageScope`corePropToWolfram[
				congruences,
				<||>,
				<|"x" -> x|>,
				WolframInstitute`TypeTheory`PackageScope`application[
					WolframInstitute`TypeTheory`PackageScope`constantReference[HoldComplete[PrimeQ], {}],
					WolframInstitute`TypeTheory`PackageScope`freeVariable["x"]
				]
			]},
				{
					MatchQ[translated, WolframInstitute`TypeTheory`PackageScope`namedCall[HoldComplete[PrimeQ]][x]],
					WolframInstitute`TypeTheory`PackageScope`instanceTruth[translated, {x}, {7}],
					WolframInstitute`TypeTheory`PackageScope`instanceTruth[translated, {x}, {9}]
				}
			]
		]
	],
	{True, True, False},
	TestID -> "A-named-call-stays-inert-on-a-variable-and-computes-on-numbers"
]
