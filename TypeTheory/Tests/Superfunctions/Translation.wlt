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

(* Pass the natural value of a literal with a positive guard to the function.
   Keep the guard of the variable separate from the proof on the literal. *)
VerificationTest[
	Module[{positiveSum, environment, statement},
		positiveSum[n_Integer?Positive, k_Integer?Positive] := n + k;
		environment = TypeTheoryEnvironment[congruences, {
			TypeTheoryDefinition[positiveSum, Function[{
				Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]],
				Typed[k, Subtype[Function[{Typed[v, Naturals]}, v > 0]]]
			}, n["element"] + k["element"]]]
		}];
		statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u > 0]]]}, positiveSum[n, 1] == 2], environment
		];
		KeyTake[
			WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, statement["CoreStatement"], 8, 5],
			{"Counterexamples", "Checked", "Bound"}
		]
	],
	<|"Counterexamples" -> {{2}, {3}, {4}}, "Checked" -> 1, "Bound" -> 4|>,
	TestID -> "An-instance-passes-the-element-of-a-constant-subtype-argument"
]

(* A list is one argument. At this bound the empty list, the four one-element lists and
   the first three two-element lists are tried. Length must wait for the instance too. *)
VerificationTest[
	With[{statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
		ForAll[{Typed[word, {Naturals}]}, Length[Append[Reverse[word], 1]] == Length[word] + 1], congruences
	]},
		KeyTake[
			WolframInstitute`TypeTheory`PackageScope`instanceSearch[congruences, statement["CoreStatement"], 8, 5],
			{"Counterexamples", "Checked", "Bound", "MaximumLength"}
		]
	],
	<|"Counterexamples" -> {}, "Checked" -> 8, "Bound" -> 3, "MaximumLength" -> 2|>,
	TestID -> "Instances-of-a-list-include-the-empty-list-and-record-the-largest-length-checked"
]

VerificationTest[
	With[{statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
		ForAll[{Typed[n, Naturals]}, Length[Join[{n, 0}, IntegerDigits[n]]] == 3], congruences
	]},
		WolframInstitute`TypeTheory`PackageScope`instanceSearch[congruences, statement["CoreStatement"], 18, 5]["Counterexamples"]
	],
	{{10}, {11}, {12}},
	TestID -> "Lengths-of-list-literals-and-lists-returned-by-named-calls-use-the-concrete-arguments"
]

(* Two lists and a number paired with a list each get a bounded product of samples.
   Only tuples satisfying the premise have a bearing on the conclusion. *)
VerificationTest[
	With[{
		joined = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[left, {Integers}], Typed[right, {Integers}]}, Length[Join[left, right]] == Length[left] + Length[right]],
			congruences
		],
		appended = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Integers], Typed[values, {Integers}]}, Implies[n > 0, Length[Append[values, n]] >= 1]],
			congruences
		]
	},
		Map[Function[statement, KeyTake[
			WolframInstitute`TypeTheory`PackageScope`instanceSearch[congruences, statement["CoreStatement"], 9, 5],
			{"Counterexamples", "Checked", "Bound", "MaximumLength"}
		]], {joined, appended}]
	],
	{
		<|"Counterexamples" -> {}, "Checked" -> 9, "Bound" -> 1, "MaximumLength" -> 1|>,
		<|"Counterexamples" -> {}, "Checked" -> 3, "Bound" -> 1, "MaximumLength" -> 1|>
	},
	TestID -> "Instances-of-several-variables-can-combine-two-lists-or-a-list-and-an-integer"
]

(* Only bases 2 through 4 give observations here. A signed argument and a
   signed digit count use their own meanings of the same operations. *)
VerificationTest[
	With[{
		bases = WolframInstitute`TypeTheory`PackageScope`resolveProposition[ForAll[{Typed[b, Naturals]}, DigitSum[10, b] >= 0], congruences],
		last = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Integers]}, Implies[n < 0, DigitSum[n, 10, -1] == -n]], congruences
		],
		digits = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Integers]}, Length[IntegerDigits[n, 2, 4]] == 4], congruences
		],
		bits = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Integers]}, BitFlip[BitFlip[n, 2], 2] == n], congruences
		]
	},
		MapThread[Function[{statement, count}, Lookup[
			WolframInstitute`TypeTheory`PackageScope`instanceSearch[congruences, statement["CoreStatement"], count, 5],
			{"Counterexamples", "Checked", "Bound"}
		]], {{bases, last, digits, bits}, {5, 13, 11, 10}}]
	],
	{{{}, 3, 4}, {{}, 6, 6}, {{}, 11, 5}, {{}, 10, 5}},
	TestID -> "Digit-and-bit-tests-use-the-signed-meanings-and-skip-invalid-bases"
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

(* A named copy of the integers is still sampled as signed integers. At
   zero the number-theory environment totalizes Divisors and QuotientRemainder
   but the Wolfram Language has no list to compare. Count neither instance. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment[congruences, {
		TypeTheoryDefinition["signedDomain", Typed[Integers, TypeUniverse[1]]]
	}]},
		With[{
			divisors = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
				ForAll[{Typed[n, "signedDomain"]}, Length[Divisors[n]] == DivisorSigma[0, n]], environment
			],
			remainder = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
				ForAll[{Typed[n, Integers]}, Length[QuotientRemainder[13, n]] == 2], environment
			],
			bases = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
				ForAll[{Typed[b, Naturals]}, IntegerExponent[1, b] == 0], environment
			],
			factors = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
				ForAll[{Typed[n, Naturals]}, Length[FactorInteger[n]] >= 1], environment
			]
		},
			Map[Function[statement, Lookup[
				WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, statement["CoreStatement"], 11, 5],
				{"Counterexamples", "Checked", "Bound"}
			]], {divisors, remainder, bases, factors}]
		]
	],
	{{{}, 10, 5}, {{}, 10, 5}, {{}, 9, 10}, {{}, 11, 10}},
	TestID -> "Named-integer-types-remain-signed-and-divisor-searches-skip-undefined-inputs"
]

(* Even two samples per variable would give 4096 tuples here. A small
   request still reaches each variable and stops at the requested count. *)
VerificationTest[
	With[{
		numbers = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals], Typed[d, Naturals],
				Typed[e, Naturals], Typed[f, Naturals], Typed[g, Naturals], Typed[h, Naturals],
				Typed[i, Naturals], Typed[j, Naturals], Typed[k, Naturals], Typed[l, Naturals]},
				a + b + c + d + e + f + g + h + i + j + k + l <= 1], congruences
		],
		mixed = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[items, {Integers}], Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals],
				Typed[d, Naturals], Typed[e, Naturals], Typed[f, Naturals], Typed[g, Naturals]},
				Length[items] + a + b + c + d + e + f + g <= 1], congruences
		]
	},
		With[{sample = WolframInstitute`TypeTheory`PackageScope`instanceSearch},
			{
				Lookup[sample[congruences, numbers["CoreStatement"], 13, 5], {"Counterexamples", "Checked", "Bound"}],
				Lookup[sample[congruences, mixed["CoreStatement"], 9, 5], {"Counterexamples", "Checked", "Bound", "MaximumLength"}],
				Lookup[sample[congruences, mixed["CoreStatement"], 1, 5], {"Checked", "MaximumLength"}]
			}
		]
	],
	{{{}, 13, 1}, {{}, 9, 1, 1}, {1, 0}},
	TestID -> "Many-binders-do-not-expand-the-product-beyond-the-instance-budget"
]

(* A fraction is tried only at a rational binder or as a rational list
   entry. The bound is an absolute value, including the fractional part. *)
VerificationTest[
	With[{
		halves = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[x, Rationals]}, 2 x != 1], congruences
		],
		integers = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[x, Integers]}, 2 x != 1], congruences
		],
		proper = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[x, Rationals]}, Implies[0 < x && x < 1, Denominator[x] > 1]], congruences
		],
		lists = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[x, {Rationals}]}, Length[x] <= 1], congruences
		]
	},
		With[{sample = WolframInstitute`TypeTheory`PackageScope`instanceSearch},
			{
				sample[congruences, halves["CoreStatement"], 7, 5]["Counterexamples"],
				Lookup[sample[congruences, integers["CoreStatement"], 7, 5], {"Counterexamples", "Checked"}],
				Lookup[sample[congruences, proper["CoreStatement"], 7, 5], {"Counterexamples", "Checked", "Bound"}],
				Lookup[sample[congruences, lists["CoreStatement"], 9, 5], {"Counterexamples", "Checked", "MaximumLength"}]
			}
		]
	],
	{{{1/2}}, {{}, 7}, {{}, 1, 1/2}, {{{{0, 0}}}, 8, 1}},
	TestID -> "Small-fractions-are-kept-exact-and-domain-tests-precede-the-evidence-count"
]

(* The library defines the inverse of zero as zero. Sampling x/x before
   replacing x by a number would reduce that expression to one. *)
VerificationTest[
	With[{
		division = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[x, Rationals]}, x/x == 1], congruences
		],
		halves = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[x, Rationals]}, x^2 >= x], congruences
		]
	},
		With[{sample = WolframInstitute`TypeTheory`PackageScope`instanceSearch},
			{
				sample[congruences, division["CoreStatement"], 7, 5]["Counterexamples"],
				sample[congruences, halves["CoreStatement"], 7, 5]["Counterexamples"]
			}
		]
	],
	{{{0}}, {{1/2}}},
	TestID -> "Rational-division-at-zero-and-squares-between-zero-and-one-are-tested-at-the-given-fractions"
]
