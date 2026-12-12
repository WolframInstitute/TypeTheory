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

(* PrimeQ would give False on an unevaluated call. Its argument must be the value of Fibonacci. *)
VerificationTest[
	With[{statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
		ForAll[{Typed[n, Naturals]}, ! PrimeQ[Fibonacci[n]]], congruences
	]},
		KeyTake[
			WolframInstitute`TypeTheory`PackageScope`instanceSearch[congruences, statement["CoreStatement"], 8, 5],
			{"Counterexamples", "Checked", "Bound"}
		]
	],
	<|"Counterexamples" -> {{3}, {4}, {5}}, "Checked" -> 3, "Bound" -> 5|>,
	TestID -> "An-instance-evaluates-a-named-function-inside-a-named-predicate"
]

(* The library uses separate constants for the integer meanings. In particular Fibonacci[-4] is -3,
   which is prime in the integers. *)
VerificationTest[
	With[{statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
		ForAll[{Typed[n, Integers]}, n < 0 \[Implies] ! PrimeQ[Fibonacci[n]]], congruences
	]},
		WolframInstitute`TypeTheory`PackageScope`instanceSearch[congruences, statement["CoreStatement"], 12, 5]["Counterexamples"]
	],
	{{-3}, {-4}, {-5}},
	TestID -> "The-integer-meanings-of-primality-and-Fibonacci-are-tested-at-signed-values"
]

(* The mathematical definition is total, but the Wolfram implementation computes only one of the
   inputs. PrimeQ must not count an unevaluated call or a Failure as evidence of compositeness. *)
VerificationTest[
	Module[{partial, environment, statement, result},
		partial[1] := 7;
		partial[2] := Failure["Outside", <||>];
		environment = TypeTheoryEnvironment[congruences, {
			TypeTheoryDefinition[partial, Function[{Typed[n, Naturals]}, 7]]
		}];
		statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Naturals]}, PrimeQ[partial[n]]], environment
		];
		result = WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, statement["CoreStatement"], 6, 5];
		{result["Counterexamples"], result["Checked"]}
	],
	{{}, 1},
	TestID -> "An-uncomputed-argument-gives-no-evidence-for-a-surrounding-predicate"
]

(* A universal implication holds vacuously outside its premises. Those inputs supply no evidence
   for the conclusion. Only 3, 5 and 7 meet both premises. A final negation is the conclusion. *)
VerificationTest[
	Module[{visits = {}, belowTen, environment, statement, result, vacuous, empty},
		belowTen[value_Integer] := (AppendTo[visits, value]; value < 10);
		environment = TypeTheoryEnvironment[congruences, {TypeTheoryDefinition[belowTen, Function[{Typed[n, Naturals]}, n < 10]]}];
		statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Naturals]}, Implies[2 < n, Implies[PrimeQ[n], belowTen[n]]]], environment
		];
		result = WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, statement["CoreStatement"], 10, 5];
		vacuous = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Naturals]}, Implies[10 <= n, ! belowTen[n]]], environment
		];
		empty = WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, vacuous["CoreStatement"], 10, 5];
		{result["Checked"], result["Bound"], empty["Checked"], empty["Bound"], visits}
	],
	{3, 7, 0, 0, {3, 5, 7}},
	TestID -> "Only-instances-that-meet-every-premise-count-as-evidence-for-a-conclusion"
]

(* Test a guard only as far as the search goes. Its values at 0 and 1 supply no evidence. *)
VerificationTest[
	Module[{visits = 0, aboveOne, environment, statement, result},
		aboveOne[value_Integer] := (visits++; value > 1);
		environment = TypeTheoryEnvironment[congruences, {
			TypeTheoryDefinition[aboveOne, Function[{Typed[n, Naturals]}, n > 1]]
		}];
		statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Subtype[Function[{Typed[k, Naturals]}, aboveOne[k]]]]}, n["element"] < 3], environment
		];
		result = WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, statement["CoreStatement"], 100, 5];
		{result["Counterexamples"], result["Checked"], result["Bound"], visits}
	],
	{{{3}, {4}, {5}}, 1, 5, 6},
	TestID -> "Only-instances-reached-by-the-search-test-their-subtype-guard"
]
