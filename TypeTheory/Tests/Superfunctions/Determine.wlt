(* ::Package:: *)

(* Tests for Superfunctions/Determine.wl: TypeTheoryDetermine. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]
constructive = TypeTheoryEnvironment["Constructive"]
integers = TypeTheoryEnvironment["Integers"]

(* Helper verifying that a returned proof is accepted as a real TypeTheoryTheorem by the trusted kernel *)
theoremAcceptedQ[env_, proof_TypeTheoryProof] :=
	! FailureQ[TypeTheoryEnvironment[env, {TypeTheoryTheorem["checkedSuperfunctionTheorem", proof]}]]
theoremAcceptedQ[___] := False


(* a congruence of the number-theory environment, written as PureMath's CongruentQ reads *)
congruences = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]
}]


VerificationTest[
	With[
		{
			rTrue = TypeTheoryDetermine[2 + 2 == 4, prelude],
			rFalse = TypeTheoryDetermine[2 + 2 == 5, prelude]
		},
		{
			rTrue["Status"], rTrue["ComputationallyDecidable"], rTrue["Method"], theoremAcceptedQ[prelude, rTrue["Proof"]],
			rFalse["Status"], rFalse["ComputationallyDecidable"], rFalse["Method"], theoremAcceptedQ[prelude, rFalse["Proof"]]
		}
	],
	{"Proved", True, "Decide", True, "Refuted", True, "Decide", True},
	TestID -> "Determine-decides-closed-decidable-propositions-with-kernel-proofs"
]

VerificationTest[
	With[{r = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, n^2 <= 2^n], prelude]},
		{r["Status"], r["ComputationallyDecidable"], r["Counterexample"], r["Method"], theoremAcceptedQ[prelude, r["Proof"]]}
	],
	{"Refuted", False, <|"n" -> 3|>, "Counterexample", True},
	TestID -> "Determine-refutes-false-universal-conjecture-with-counterexample"
]

VerificationTest[
	With[
		{
			rInd = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude],
			rInt = TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, x <= y + 1]], integers]
		},
		{
			rInd["Status"], rInd["ComputationallyDecidable"], theoremAcceptedQ[prelude, rInd["Proof"]],
			rInt["Status"], theoremAcceptedQ[integers, rInt["Proof"]]
		}
	],
	{"Proved", False, True, "Proved", True},
	TestID -> "Determine-proves-inductive-natural-and-integer-linear-theorems"
]

VerificationTest[
	With[{r = TypeTheoryDetermine[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[Not[Not[p]], p]], constructive]},
		{
			r["Status"], r["ComputationallyDecidable"],
			r["Details"]["ClassicallyProvable"],
			Length[r["Details"]["RequiredAxioms"]] > 0,
			theoremAcceptedQ[prelude, r["Details"]["ClassicalProof"]]
		}
	],
	{"Undetermined", False, True, True, True},
	TestID -> "Determine-reports-Undetermined-and-classical-axiom-gap-in-Constructive"
]

(* A proof of reflexivity at each type does not itself register a decision for the quantified
   statement. Declare that instance and search for it at a different universe parameter. *)
VerificationTest[
	With[{
		extended = TypeTheoryEnvironment[prelude, {
			TypeTheoryDefinition["reflexiveDecision", Typed[
				"decidableTrue"[Function[{Typed[a, TypeUniverse[u]], Typed[x, a]}, "equalityReflexivity"[x]]],
				Decidable[ForAll[{Typed[a, TypeUniverse[u]], Typed[x, a]}, x == x]]
			], "Instance" -> True]
		}],
		proposition = WolframInstitute`TypeTheory`PackageScope`resolveProposition[ForAll[{Typed[a, TypeUniverse[v]], Typed[x, a]}, x == x], prelude]
	},
		{
			Length[proposition["UniverseParameters"]],
			Map[Function[environment, WolframInstitute`TypeTheory`PackageScope`decidableInstanceQ[
				environment, proposition["CoreStatement"], proposition["UniverseParameters"]
			]], {prelude, extended}]
		}
	],
	{1, {False, True}},
	TestID -> "Determine-looks-for-an-instance-at-the-universe-parameters-of-the-statement"
]

VerificationTest[
	With[{envF = TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[opaqueInv, NonNegativeIntegers -> NonNegativeIntegers]}]},
		With[{r = TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers]}, opaqueInv[opaqueInv[x]] == x], envF]},
			{
				r["Status"],
				r["Method"],
				theoremAcceptedQ[envF, r["Models"]["TrueModel"]["Proof"]],
				theoremAcceptedQ[envF, r["Models"]["FalseModel"]["Proof"]]
			}
		]
	],
	{"Independent", "CertifiedModelIndependence", True, True},
	TestID -> "Determine-certifies-independence-via-kernel-checked-models-for-opaque-function"
]

(* a model must satisfy every propositional axiom on the opaque symbols, which only a scan of the whole environment
   finds: an environment too large to scan gives no verdict of independence *)
VerificationTest[
	With[{envF = TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[opaqueInv, NonNegativeIntegers -> NonNegativeIntegers]}]},
		Block[{WolframInstitute`TypeTheory`PackageScope`smallEnvironmentQ = Function[environment, False]},
			Lookup[TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers]}, opaqueInv[opaqueInv[x]] == x], envF, TimeConstraint -> 10, ProgressReporting -> False], {"Status", "Method"}]
		]
	],
	{Except["Independent"], Except["CertifiedModelIndependence"]},
	SameTest -> MatchQ,
	TestID -> "Determine-gives-no-model-independence-in-an-environment-too-large-to-scan"
]

VerificationTest[
	With[
		{
			envMagma = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom[magmaCarrier, TypeUniverse[1]],
				TypeTheoryAxiom[magmaOp, magmaCarrier -> magmaCarrier -> magmaCarrier]
			}]
		},
		With[{r = TypeTheoryDetermine[ForAll[{Typed[x, magmaCarrier], Typed[y, magmaCarrier]}, magmaOp[x, y] == magmaOp[y, x]], envMagma]},
			{
				r["Status"],
				r["Method"],
				theoremAcceptedQ[envMagma, r["Models"]["TrueModel"]["Proof"]],
				theoremAcceptedQ[envMagma, r["Models"]["FalseModel"]["Proof"]]
			}
		]
	],
	{"Independent", "CertifiedModelIndependence", True, True},
	TestID -> "Determine-certifies-independence-over-opaque-carrier-via-finite-models"
]

VerificationTest[
	With[{term = TypeTheoryTerm[2 + 3 == 5, prelude]},
		TypeTheoryDetermine[term]["Status"]
	],
	"Proved",
	TestID -> "Determine-accepts-a-TypeTheoryTerm-in-its-own-environment"
]

(* the naive conjecture that every modulus behaves as a prime is refuted at its smallest counterexample, by an instance
   the search finds false and the kernel decides, premise by premise; the refutation is a theorem *)
VerificationTest[
	With[{result = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[1 <= n, "congruent"[a^n, a, n]]], congruences, ProgressReporting -> False]},
		{result["Status"], result["Counterexample"], result["Method"], theoremAcceptedQ[congruences, result["Proof"]]}
	],
	{"Refuted", <|"n" -> 4, "a" -> 2|>, "InstanceSearch", True},
	TestID -> "Determine-refutes-the-naive-Fermat-conjecture-at-4-by-instance-search"
]

(* a guard too weak is refuted too: the odd moduli fail at 9 *)
VerificationTest[
	TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[n >= 3 && OddQ[n], "congruent"[a^n, a, n]]], congruences, ProgressReporting -> False]["Counterexample"],
	<|"n" -> 9, "a" -> 2|>,
	TestID -> "Determine-refutes-the-odd-guard-at-9"
]

(* A prime test of a computed argument. The search must actually compute the inner call before testing
   primality, and the refutation must still check against both definitions. *)
VerificationTest[
	With[{result = TypeTheoryDetermine[
		ForAll[{Typed[n, Naturals]}, n >= 5 \[Implies] ! PrimeQ[Fibonacci[n]]],
		congruences, ProgressReporting -> False, TimeConstraint -> 30
	]},
		{result["Status"], result["Counterexample"], theoremAcceptedQ[congruences, result["Proof"]]}
	],
	{"Refuted", <|"n" -> 5|>, True},
	TestID -> "Determine-checks-the-refutation-of-a-predicate-on-a-computed-value"
]

(* Multiset coefficients are integers because the upper argument of Binomial can be -1. A prime
   test of such a result uses the integer predicate, even if both inputs were natural numbers. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{multisets, read, result},
			multisets[n_Integer?NonNegative, k_Integer?NonNegative] := Binomial[n + k - 1, k];
			read = TypeTheoryEnvironment[congruences, TypeTheoryFormalize[multisets, congruences]];
			result = TypeTheoryDetermine[
				ForAll[{Typed[n, Naturals]}, n >= 3 \[Implies] ! PrimeQ[multisets[n, 1]]],
				read, ProgressReporting -> False, TimeConstraint -> 30
			];
			{result["Status"], result["Counterexample"], theoremAcceptedQ[read, result["Proof"]]}
		]
	],
	True | {"Refuted", <|"n" -> 3|>, True},
	SameTest -> MatchQ,
	TestID -> "Determine-checks-primality-of-a-formalized-integer-result"
]

(* Both arguments are subtypes. One receives a variable and the other a positive
   literal. Up to 2 there is just one prime. Up to 3 there are two. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{fewFactors, read, result},
			fewFactors[n_Integer /; n >= 2, k_Integer?Positive] := Select[Range[2, n], PrimeOmega[#] <= k &];
			read = TypeTheoryEnvironment[congruences, TypeTheoryFormalize[fewFactors, congruences]];
			result = TypeTheoryDetermine[
				ForAll[{Typed[n, Subtype[Function[{Typed[u, Naturals]}, u >= 2]]]}, Length[fewFactors[n, 1]] == 1],
				read, ProgressReporting -> False, TimeConstraint -> 30
			];
			{result["Status"], result["Counterexample"], theoremAcceptedQ[read, result["Proof"]]}
		]
	],
	True | {"Refuted", <|"n" -> 3|>, True},
	SameTest -> MatchQ,
	TestID -> "Instances-of-a-list-valued-function-pass-concrete-subtype-arguments-as-numbers"
]

(* A short word can refute a universal claim. Its entries and the empty list are recovered
   from the proof term. The conjecture on the first entry first fails at {-1}. *)
VerificationTest[
	Module[{firstOrZero, environment, negative, empty},
		firstOrZero[values_List] := First[Append[values, 0]];
		environment = TypeTheoryEnvironment[congruences, {
			TypeTheoryDefinition[firstOrZero, Function[{Typed[word, {Integers}]}, InductiveRecursor[List][
				Function[{Typed[items, {Integers}]}, Integers],
				0,
				Function[{Typed[value, Integers], Typed[tail, {Integers}], Typed[result, Integers]}, value],
				word
			]]]
		}];
		negative = TypeTheoryDetermine[
			ForAll[{Typed[word, {Integers}]}, firstOrZero[word] >= 0],
			environment, ProgressReporting -> False, TimeConstraint -> 30
		];
		empty = TypeTheoryDetermine[
			ForAll[{Typed[items, {Naturals}]}, 0 < Length[items]],
			environment, ProgressReporting -> False, TimeConstraint -> 30
		];
		Map[Function[result, {result["Status"], result["Counterexample"], theoremAcceptedQ[environment, result["Proof"]]}], {negative, empty}]
	],
	{{"Refuted", <|"word" -> {-1}|>, True}, {"Refuted", <|"items" -> {}|>, True}},
	TestID -> "Determine-checks-short-list-counterexamples-and-recovers-them-from-the-proof"
]

(* A witness is read back from the checked term. This includes the empty
   list and the element of a named subtype. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment[congruences, {
		TypeTheoryDefinition["integerWord", Typed[{Integers}, TypeUniverse[1]]],
		TypeTheoryDefinition["shortWord", Subtype[Function[{Typed[v, {Integers}]}, Length[v] == 1]]],
		TypeTheoryDefinition["wordAlias", "shortWord"]
	}]},
		With[{
			empty = TypeTheoryDetermine[
				Exists[{Typed[v, "integerWord"]}, Length[v] == 0], environment, ProgressReporting -> False, TimeConstraint -> 30
			],
			single = TypeTheoryDetermine[
				Exists[{Typed[v, "wordAlias"]}, Length[v["element"]] == 1], environment, ProgressReporting -> False, TimeConstraint -> 30
			],
			counter = TypeTheoryDetermine[
				ForAll[{Typed[v, "wordAlias"]}, Length[v["element"]] > 1], environment, ProgressReporting -> False, TimeConstraint -> 30
			]
		},
			{
				{empty["Status"], empty["Witness"], theoremAcceptedQ[environment, empty["Proof"]]},
				{single["Status"], single["Witness"], theoremAcceptedQ[environment, single["Proof"]]},
				{counter["Status"], counter["Counterexample"], theoremAcceptedQ[environment, counter["Proof"]]}
			}
		]
	],
	{{"Proved", <|"v" -> {}|>, True}, {"Proved", <|"v" -> {0}|>, True}, {"Refuted", <|"v" -> {0}|>, True}},
	TestID -> "Determine-recovers-lists-and-elements-of-named-subtypes-from-the-checked-proof"
]

(* The evaluator disagrees with each definition at the first two samples.
   It may propose a value, but only a proof at that value can settle the goal. *)
VerificationTest[
	Module[{atTwo, belowThree, reading, witness, counter},
		atTwo[_Integer] := True;
		belowThree[_Integer] := False;
		reading = TypeTheoryEnvironment[congruences, {
			TypeTheoryDefinition[atTwo, Function[{Typed[n, Naturals]}, n == 2]],
			TypeTheoryDefinition[belowThree, Function[{Typed[n, Naturals]}, n < 3]]
		}];
		witness = TypeTheoryDetermine[
			Exists[{Typed[n, Naturals]}, atTwo[n]], reading, TimeConstraint -> 30, ProgressReporting -> False
		];
		counter = TypeTheoryDetermine[
			ForAll[{Typed[n, Subtype[Typed[u, Naturals] |-> u > 0]]}, belowThree[n["element"]]], reading, TimeConstraint -> 30, ProgressReporting -> False
		];
		With[{positiveProof = witness["Proof"], negativeProof = counter["Proof"]},
			{
				{witness["Method"], witness["Witness"], Head[TypeTheoryEnvironment[reading, {
					TypeTheoryTheorem["someNumber", Exists[{Typed[n, Naturals]}, atTwo[n]], positiveProof]
				}]] === TypeTheoryEnvironment},
				{counter["Method"], counter["Counterexample"], Head[TypeTheoryEnvironment[reading, {
					TypeTheoryTheorem["notEveryNumber", Not[ForAll[{Typed[n, Subtype[Typed[u, Naturals] |-> u > 0]]}, belowThree[n["element"]]]], negativeProof]
				}]] === TypeTheoryEnvironment}
			}
		]
	],
	{{"InstanceSearch", <|"n" -> 2|>, True}, {"InstanceSearch", <|"n" -> 3|>, True}},
	TestID -> "The-third-proposed-witness-or-counterexample-can-be-the-first-that-checks"
]

(* The second guard depends on the first subtype value. Substituting
   only the second argument would leave the first one free in its proof. *)
VerificationTest[
	With[{
		witness = TypeTheoryDetermine[
			Exists[{Typed[n, Subtype[Typed[u, Naturals] |-> u > 0]], Typed[m, Subtype[Typed[v, Naturals] |-> v > n["element"]]]},
				n["element"] == 1 && m["element"] == 2],
			congruences, ProgressReporting -> False, TimeConstraint -> 30
		],
		counter = TypeTheoryDetermine[
			ForAll[{Typed[n, Subtype[Typed[u, Naturals] |-> u > 0]], Typed[m, Subtype[Typed[v, Naturals] |-> v > n["element"]]]},
				m["element"] > n["element"] + 1],
			congruences, ProgressReporting -> False, TimeConstraint -> 30
		]
	},
		{
			{witness["Status"], witness["Witness"], theoremAcceptedQ[congruences, witness["Proof"]]},
			{counter["Status"], counter["Counterexample"], theoremAcceptedQ[congruences, counter["Proof"]]}
		}
	],
	{{"Proved", <|"n" -> 1, "m" -> 2|>, True}, {"Refuted", <|"n" -> 1, "m" -> 2|>, True}},
	TestID -> "A-later-subtype-guard-can-depend-on-an-earlier-subtype-element"
]

(* A count increases by zero or one at each entry. Induction uses the
   actual step, so doubling that count must not yield the same bound. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{weight, doubled, declarations, environment},
			weight[word : {___Integer}] := Total[Unitize[word]];
			doubled[word : {___Integer}] := 2 Total[Unitize[word]];
			declarations = Join[TypeTheoryFormalize[weight, congruences], TypeTheoryFormalize[doubled, congruences]];
			environment = TypeTheoryEnvironment[congruences, declarations];
			MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
			With[{
				direct = TypeTheoryDetermine[ForAll[{Typed[word, {Integers}]}, weight[word] <= Length[word]],
					environment, TimeConstraint -> 30, ProgressReporting -> False],
				reversed = TypeTheoryProofReport[ForAll[{Typed[word, {Integers}]}, Length[Reverse[word]] >= weight[word]],
					environment, TimeConstraint -> 30, ProgressReporting -> False],
				changed = TypeTheoryDetermine[ForAll[{Typed[word, {Integers}]}, doubled[word] <= Length[word]],
					environment, TimeConstraint -> 30, ProgressReporting -> False],
				other = TypeTheoryDetermine[ForAll[{Typed[word, {Integers}], Typed[second, {Integers}]}, weight[word] <= Length[second]],
					environment, TimeConstraint -> 30, ProgressReporting -> False]
			},
				{directProof = direct["Proof"], reversedProof = reversed["Proof"]},
				{direct["Status"], reversed["Status"], changed["Status"], other["Status"]} === {"Proved", "Proved", "Refuted", "Refuted"} &&
				Head[TypeTheoryEnvironment[environment, {
					TypeTheoryTheorem["weightBound", ForAll[{Typed[word, {Integers}]}, weight[word] <= Length[word]], directProof],
					TypeTheoryTheorem["reversedWeightBound", ForAll[{Typed[word, {Integers}]}, Length[Reverse[word]] >= weight[word]], reversedProof]
				}]] === TypeTheoryEnvironment &&
				FailureQ[TypeTheoryEnvironment[environment, {
					TypeTheoryTheorem["falseBound", ForAll[{Typed[word, {Integers}]}, doubled[word] <= Length[word]], directProof]
				}]] &&
				theoremAcceptedQ[environment, changed["Proof"]] && theoremAcceptedQ[environment, other["Proof"]]
			]
		]
	],
	True,
	TestID -> "Induction-bounds-a-count-by-the-length-of-the-same-list-or-its-reverse"
]

(* A mixed tuple must be replayed as one list and one integer, with the
   proof of every premise required for the proposed counterexample. *)
VerificationTest[
	Block[{wordWeight, environment, append, join, primeDigit, perfect},
		wordWeight[word : {___Integer}] := Total[Unitize[word]];
		environment = TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[wordWeight, "NumberTheory"]];
		append = TypeTheoryDetermine[
			ForAll[{Typed[v, {Integers}], Typed[j, Integers]}, Implies[j < 0, wordWeight[Append[v, j]] == wordWeight[v]]],
			environment, ProgressReporting -> False, TimeConstraint -> 30
		];
		join = TypeTheoryDetermine[
			ForAll[{Typed[v, {Integers}], Typed[w, {Integers}]}, wordWeight[Join[v, w]] == wordWeight[v]],
			environment, ProgressReporting -> False, TimeConstraint -> 30
		];
		primeDigit = TypeTheoryDetermine[
			ForAll[{Typed[n, Integers]}, Implies[n < 0, ! PrimeQ[DigitSum[n, 10, -2]]]],
			environment, ProgressReporting -> False, TimeConstraint -> 30
		];
		perfect = TypeTheoryDetermine[
			ForAll[{Typed[n, Integers]}, ! PerfectNumberQ[n]],
			environment, ProgressReporting -> False, TimeConstraint -> 30
		];
		Map[Function[result, {result["Status"], result["Counterexample"], theoremAcceptedQ[environment, result["Proof"]]}], {append, join, primeDigit, perfect}]
	],
	{
		{"Refuted", <|"v" -> {}, "j" -> -1|>, True},
		{"Refuted", <|"v" -> {}, "w" -> {1}|>, True},
		{"Refuted", <|"n" -> -2|>, True},
		{"Refuted", <|"n" -> 6|>, True}
	},
	TestID -> "Determine-rechecks-list-and-integer-examples-including-a-negative-digit-sum-argument"
]

(* Fermat's little theorem, out of the heuristics' reach, is undetermined with the evidence of the instances it holds on,
   PrimeQ evaluated by its name *)
(* A live predicate can have an opaque formal meaning. Here it confirms the first instance
   but fails on the next three. None of those computations certifies a refutation. *)
VerificationTest[
	Block[{onlyZero, environment, statement, core, samples, attempt},
		onlyZero[n_Integer] := n == 0;
		environment = TypeTheoryEnvironment[prelude, {TypeTheoryAxiom[onlyZero, Naturals -> TypeUniverse[0]]}];
		statement = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[n, Naturals]}, onlyZero[n]], environment
		];
		core = statement["CoreStatement"];
		samples = WolframInstitute`TypeTheory`PackageScope`instanceSearch[environment, core, 10, 3];
		attempt = WolframInstitute`TypeTheory`PackageScope`tryNumericCounterexample[
			environment, core, WolframInstitute`TypeTheory`PackageScope`coreNegation[environment, core], {}, 3
		];
		{samples["Checked"], samples["Counterexamples"], attempt["Proof"], attempt["Evidence"]}
	],
	{1, {{1}, {2}, {3}}, None, None},
	TestID -> "Uncertified-counterexamples-leave-neither-a-refutation-nor-supporting-evidence"
]

VerificationTest[
	With[{result = TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], "congruent"[a^p, a, p]]], congruences, ProgressReporting -> False]},
		{result["Status"], Lookup[Lookup[result["Details"], "Evidence", <||>], "Checked", 0] > 100}
	],
	{"Undetermined", True},
	TestID -> "Determine-leaves-Fermat's-theorem-undetermined-with-evidence"
]

(* the libraries' remainder at a divisor 0 is the dividend, also where the search puts the 0 in after translating: the
   bound on the remainder fails at s == 0 *)
VerificationTest[
	KeyTake[TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Mod[n, s] < s], congruences, ProgressReporting -> False], {"Status", "Counterexample"}],
	<|"Status" -> "Refuted", "Counterexample" -> <|"n" -> 0, "s" -> 0|>|>,
	TestID -> "Determine-refutes-the-remainder-bound-at-a-divisor-0"
]

VerificationTest[
	(* the integers' order finds no lemmas forward, yet is found backward, takes the theorems a hypothesis is a premise
	   of and is bridged modulo the ring: x z <= y z from 0 <= y z - x z, which is 0 <= (y - x) z of the nonnegative
	   product, 0 <= y - x coming from x <= y *)
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		Map[
			Function[result, {result["Status"], theoremAcceptedQ[numberTheory, result["Proof"]]}],
			{
				TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, Implies[x <= y && 0 <= z, x z <= y z]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[0 <= x && 0 <= y, 0 <= x y + x]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]
			}
		]
	],
	{{"Proved", True}, {"Proved", True}},
	TestID -> "Determine-proves-the-integers'-order-as-an-ordered-ring"
]

VerificationTest[
	(* "integerProductZero" is found at the hypothesis x y == 0, whose equation has no subterm of a lemma's head, and its
	   case y == 0 meets the hypothesis that refutes it *)
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		With[{result = TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[Not[y == 0], Implies[x y == 0, x == 0]]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]},
			{result["Status"], theoremAcceptedQ[numberTheory, result["Proof"]]}
		]
	],
	{"Proved", True},
	TestID -> "Determine-cancels-a-nonzero-factor-of-the-integers-by-cases"
]

VerificationTest[
	(* a hypothesis whose sides differ by a product is factored for "integerProductZero": x y == x z is x (y - z) == 0,
	   x^2 == 0 is x x == 0 *)
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		Map[
			Function[result, {result["Status"], theoremAcceptedQ[numberTheory, result["Proof"]]}],
			{
				TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, Implies[x y == x z && Not[x == 0], y == z]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, Implies[x^2 == 0, x == 0]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				(* of the natural numbers by the cancellation tactic, the conjunction split first *)
				TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, Implies[a b == a c && Not[a == 0], b == c]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]
			}
		]
	],
	{{"Proved", True}, {"Proved", True}, {"Proved", True}},
	TestID -> "Determine-factors-a-hypothesis-to-cancel-a-factor-of-the-integers"
]

VerificationTest[
	(* AllTrue and AnyTrue over a Range read as quantifiers bounded by closed terms, decided by the cases of the variable:
	   trial division at 7 by the values 2, ..., 6 of an integer, at 8 refuted by the counterexample 2, a square root of 8
	   refuted by the values of the witness; an integer range from a negative bound *)
	Block[{trialPrime, perfectSquare},
		trialPrime[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]];
		perfectSquare[n_Integer?NonNegative] := AnyTrue[Range[0, n], #^2 == n &];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["Integers", Join[TypeTheoryFormalize[trialPrime, "Integers"], TypeTheoryFormalize[perfectSquare, "Integers"]]]},
				Map[
					Function[result, {result["Status"], theoremAcceptedQ[read, result["Proof"]]}],
					{
						TypeTheoryDetermine[trialPrime[7], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[trialPrime[8], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[perfectSquare[8], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[d, Integers]}, Implies[-3 <= d && d <= 3, d^2 <= 9]], read, TimeConstraint -> 30, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Refuted", True}, {"Refuted", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-decides-a-quantifier-bounded-by-closed-terms-by-its-cases"
]

VerificationTest[
	(* a variable of a subtype, {k ∶ ℕ /; k > 1}, is a natural number with its guard as a hypothesis: the proof takes the
	   variable apart into the element and the proof of the guard, and the instance search tries the elements that satisfy
	   the guard, each a value of the subtype with the guard decided, and gives the counterexample as the element *)
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[prelude, result["Proof"]], Lookup[result, "Counterexample", None]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]]}, 1 <= m["element"]], prelude, TimeConstraint -> 20, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 1]]]}, m["element"]^2 > m["element"]], prelude, TimeConstraint -> 20, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 0]]]}, m["element"] <= 5], prelude, TimeConstraint -> 20, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[m, Subtype[Function[{Typed[k, NonNegativeIntegers]}, k > 2]]]}, m["element"] != 3], prelude, TimeConstraint -> 20, ProgressReporting -> False]
		}
	],
	{{"Proved", True, None}, {"Proved", True, None}, {"Refuted", True, <|"m" -> 6|>}, {"Refuted", True, <|"m" -> 3|>}},
	TestID -> "Determine-decides-a-statement-about-a-variable-of-a-subtype-by-its-element"
]

VerificationTest[
	(* an If whose condition the statement leaves open is split into its cases, the definition whose body it is unfolded
	   first: where Not[x <= 3], which the prover holds as the reverse order 3 < x by the order's totality, clampAtThree[x]
	   is 3, and where x <= 3 it is x; the If of largerOf[y, x] in a case of largerOf[x, y] is split again. A hypothesis
	   that denies an order is its reverse in any statement, the prelude's too, and one of the integers' order, x >= 0
	   unfolded to 0 <= x, by the library's "integerLessEqualTotality". *)
	Block[{clampAtThree, largerOf, absoluteValue},
		clampAtThree[x_Integer?NonNegative] := If[x <= 3, x, 3];
		largerOf[x_Integer?NonNegative, y_Integer?NonNegative] := If[x <= y, y, x];
		absoluteValue[x_Integer] := If[x >= 0, x, -x];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", Join[TypeTheoryFormalize[clampAtThree, "NumberTheory"], TypeTheoryFormalize[largerOf, "NumberTheory"], TypeTheoryFormalize[absoluteValue, "NumberTheory"]]]},
				Map[
					Function[{result}, {result["Status"], theoremAcceptedQ[First[result["Proof"]]["Environment"], result["Proof"]]}],
					{
						TypeTheoryDetermine[ForAll[{x}, clampAtThree[x] <= 3], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x}, clampAtThree[x] <= x], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x, y}, largerOf[x, y] == largerOf[y, x]], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x}, clampAtThree[x] <= 2], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x}, Implies[Not[x <= 3], 3 <= x]], prelude, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, 0 <= absoluteValue[x]], read, TimeConstraint -> 30, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Proved", True}, {"Proved", True}, {"Refuted", True}, {"Proved", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-a-statement-about-a-definition-by-If-by-its-cases"
]

VerificationTest[
	(* the If may sit inside arithmetic, 1 + If[x <= 3, x, 3], where the definition is unfolded to the sum that holds it;
	   Which, Max and Min read as the Ifs they choose by, so a statement about them is split the same way *)
	Block[{shiftedClamp, signByWhich, largerByMax, smallerByMin},
		shiftedClamp[x_Integer?NonNegative] := 1 + If[x <= 3, x, 3];
		signByWhich[x_Integer] := Which[x < 0, -1, x == 0, 0, True, 1];
		largerByMax[x_Integer?NonNegative, y_Integer?NonNegative] := Max[x, y];
		smallerByMin[x_Integer?NonNegative, y_Integer?NonNegative] := Min[x, y];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", Join @@ Map[Function[f, TypeTheoryFormalize[f, "NumberTheory"]], {shiftedClamp, signByWhich, largerByMax, smallerByMin}]]},
				Map[
					Function[{result}, {result["Status"], theoremAcceptedQ[First[result["Proof"]]["Environment"], result["Proof"]]}],
					{
						TypeTheoryDetermine[ForAll[{x}, shiftedClamp[x] <= 4], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, signByWhich[x] <= 1], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x, y}, x <= largerByMax[x, y]], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x, y}, smallerByMin[x, y] <= largerByMax[x, y]], read, TimeConstraint -> 30, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Proved", True}, {"Proved", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-splits-an-If-inside-arithmetic-and-the-If-that-Which-Max-and-Min-read-as"
]

VerificationTest[
	(* an equation under orders is its two orders, by the order's antisymmetry: where 0 <= -x and 0 <= x, -x <= x and
	   x <= -x by the integers' arithmetic, so -x == x by "integerLessEqualAntisymmetry"; hypotheses that contradict,
	   -x < 0 and x < 0, give False, 1 <= 0 by the arithmetic against its decision. A case of an If whose hypotheses
	   contradict is proved so before the whole prover, and the split comes first, so that the cases of
	   absoluteValue[-x] == absoluteValue[x] two splits deep have the time, 60 s for a loaded machine, where it took 6.3 s
	   alone; distanceOf's case x <= y and y <= x is the natural numbers' antisymmetry *)
	Block[{absoluteValue, distanceOf},
		absoluteValue[x_Integer] := If[x >= 0, x, -x];
		distanceOf[x_Integer?NonNegative, y_Integer?NonNegative] := If[x <= y, y - x, x - y];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", Join[TypeTheoryFormalize[absoluteValue, "NumberTheory"], TypeTheoryFormalize[distanceOf, "NumberTheory"]]]},
				Map[
					Function[{result}, {result["Status"], theoremAcceptedQ[First[result["Proof"]]["Environment"], result["Proof"]]}],
					{
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, Implies[0 <= -x, Implies[0 <= x, -x == x]]], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, Implies[-x < 0, Implies[x < 0, False]]], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, absoluteValue[-x] == absoluteValue[x]], read, TimeConstraint -> 60, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{x, y}, distanceOf[x, y] == distanceOf[y, x]], read, TimeConstraint -> 30, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Proved", True}, {"Proved", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-an-equation-under-orders-by-antisymmetry-and-a-case-by-contradicting-hypotheses"
]

VerificationTest[
	(* the outermost open If is split first, so that x < 0 of Which[x < 0, -1, x == 0, 0, True, 1] leaves the case -1 with
	   no If, and an application that holds an If already, as the integers' order and product of If[...] x, stays folded,
	   which the arithmetic reads *)
	Block[{signOfWhich, absoluteOfIf},
		signOfWhich[x_Integer] := Which[x < 0, -1, x == 0, 0, True, 1];
		absoluteOfIf[x_Integer] := If[x >= 0, x, -x];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", Join[TypeTheoryFormalize[signOfWhich, "NumberTheory"], TypeTheoryFormalize[absoluteOfIf, "NumberTheory"]]]},
				Map[
					Function[{result}, {result["Status"], theoremAcceptedQ[First[result["Proof"]]["Environment"], result["Proof"]]}],
					{
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, 0 <= signOfWhich[x] x], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[x, Integers]}, signOfWhich[x] absoluteOfIf[x] == x], read, TimeConstraint -> 30, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-splits-the-outermost-If-first-and-keeps-an-application-that-holds-an-If-folded"
]

VerificationTest[
	(* Euclid's algorithm read through fuel is by computation the GCD of "NumberTheory", and a factorial by its recursion
	   is Factorial: a statement about either is proved with the library's name in its place, where the library's
	   theorems meet it, as "gcdDividesFirst" meets Divisible[a, euclideanOf[a, b]] *)
	Block[{euclideanOf, factorialByRecursion},
		euclideanOf[a_, 0] := a;
		euclideanOf[a_, b_] := euclideanOf[b, Mod[a, b]];
		factorialByRecursion[0] = 1;
		factorialByRecursion[n_Integer?NonNegative] := n factorialByRecursion[n - 1];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", Join[TypeTheoryFormalize[euclideanOf, "NumberTheory"], TypeTheoryFormalize[factorialByRecursion, "NumberTheory"]]]},
				Map[
					Function[{result}, {result["Status"], theoremAcceptedQ[First[result["Proof"]]["Environment"], result["Proof"]]}],
					{
						TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, euclideanOf[a, b] == GCD[a, b]], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[a, euclideanOf[a, b]]], read, TimeConstraint -> 30, ProgressReporting -> False],
						TypeTheoryDetermine[
							ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Implies[Divisible[a, d] && Divisible[b, d], Divisible[euclideanOf[a, b], d]]],
							read,
							TimeConstraint -> 30,
							ProgressReporting -> False
						],
						TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, factorialByRecursion[n + 1] == (n + 1) Factorial[n]], read, TimeConstraint -> 30, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Proved", True}, {"Proved", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-a-statement-about-a-definition-equal-to-the-library's-with-the-library's-name"
]

(* an equation that a first-order prover's completion proves and the saturation cannot: in a group given by a left
   identity, left inverses and associativity, the identity is also a right identity, whose proof needs instances at
   terms the goal does not show *)
VerificationTest[
	With[
		{
			groups = TypeTheoryEnvironment[{
				TypeTheoryAxiom[groupElement, TypeUniverse[1]],
				TypeTheoryAxiom[groupProduct, TypeSpecifier[{groupElement, groupElement} -> groupElement]],
				TypeTheoryAxiom[groupUnit, groupElement],
				TypeTheoryAxiom[groupInverse, TypeSpecifier[{groupElement} -> groupElement]],
				TypeTheoryAxiom[groupAssociativity, ForAll[{Typed[a, groupElement], Typed[b, groupElement], Typed[c, groupElement]}, groupProduct[groupProduct[a, b], c] == groupProduct[a, groupProduct[b, c]]]],
				TypeTheoryAxiom[groupLeftUnit, ForAll[{Typed[a, groupElement]}, groupProduct[groupUnit, a] == a]],
				TypeTheoryAxiom[groupLeftInverse, ForAll[{Typed[a, groupElement]}, groupProduct[groupInverse[a], a] == groupUnit]]
			}]
		},
		With[{result = TypeTheoryDetermine[ForAll[{Typed[a, groupElement]}, groupProduct[a, groupUnit] == a], groups, TimeConstraint -> 30, ProgressReporting -> False]},
			{result["Status"], theoremAcceptedQ[groups, result["Proof"]]}
		]
	],
	{"Proved", True},
	TestID -> "Determine-proves-a-group's-right-identity-by-a-first-order-prover's-completion"
]

(* A list and eleven natural numbers have more binary tuples than the
   search budget. The first list of length one suffices in both directions. *)
VerificationTest[
	With[{
		witness = TypeTheoryProofReport[
			Exists[{Typed[items, {Integers}], Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals],
				Typed[d, Naturals], Typed[e, Naturals], Typed[f, Naturals], Typed[g, Naturals],
				Typed[h, Naturals], Typed[i, Naturals], Typed[j, Naturals], Typed[k, Naturals]},
				Length[items] > a + b + c + d + e + f + g + h + i + j + k],
			integers, ProgressReporting -> False, TimeConstraint -> 30
		],
		negative = TypeTheoryDetermine[
			ForAll[{Typed[items, {Integers}], Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals],
				Typed[d, Naturals], Typed[e, Naturals], Typed[f, Naturals], Typed[g, Naturals],
				Typed[h, Naturals], Typed[i, Naturals], Typed[j, Naturals], Typed[k, Naturals]},
				Length[items] <= a + b + c + d + e + f + g + h + i + j + k],
			integers, ProgressReporting -> False, TimeConstraint -> 30
		]
	},
		{
			{witness["Status"], witness["Method"], Lookup[witness["Witness"], "items"], theoremAcceptedQ[integers, witness["Proof"]]},
			{negative["Status"], negative["Method"], Lookup[negative["Counterexample"], "items"], theoremAcceptedQ[integers, negative["Proof"]]}
		}
	],
	{{"Proved", "InstanceSearch", {0}, True}, {"Refuted", "InstanceSearch", {0}, True}},
	TestID -> "Many-numeric-binders-admit-checked-list-witnesses-and-counterexamples"
]

(* The signs and absolute values are Wolfram's at negative arguments.
   Each value must be recovered from a proof admitted in NumberTheory. *)
VerificationTest[
	With[{
		yes = TypeTheoryDetermine[
			Exists[{Typed[n, Integers]}, Sign[n] < 0 && PrimeQ[Abs[n]]],
			congruences, ProgressReporting -> False, TimeConstraint -> 30
		],
		no = TypeTheoryDetermine[
			ForAll[{Typed[n, Integers]}, Sign[n] == 1 || Abs[n] == 0],
			congruences, ProgressReporting -> False, TimeConstraint -> 30
		]
	},
		{
			{yes["Status"], yes["Witness"], theoremAcceptedQ[congruences, yes["Proof"]]},
			{no["Status"], no["Counterexample"], theoremAcceptedQ[congruences, no["Proof"]]}
		}
	],
	{{"Proved", <|"n" -> -2|>, True}, {"Refuted", <|"n" -> -1|>, True}},
	TestID -> "A-negative-prime-magnitude-can-be-witnessed-by-an-integer"
]

VerificationTest[
	With[{witness = TypeTheoryDetermine[
		Exists[{Typed[x, Rationals]}, Sign[x] < 0 && 2 Abs[x] == 1],
		congruences, ProgressReporting -> False, TimeConstraint -> 30
	]},
		{witness["Status"], witness["Witness"], theoremAcceptedQ[congruences, witness["Proof"]]}
	],
	{"Proved", <|"x" -> -1/2|>, True},
	TestID -> "The-sign-and-absolute-value-of-a-fraction-give-a-negative-witness"
]

(* The two sides of an equation of expressions can be told apart by
   what a Boolean function computes on them. Check the original
   proposition as well as its negation for every returned proof. *)
VerificationTest[
	Block[{firstArgument, $TypeTheoryEnvironment},
		firstArgument[x_, y_] := x;
		SetTypeTheoryEnvironment["Prelude"];
		With[{environment = SetTypeTheoryEnvironment[TypeTheoryFormalize[firstArgument, "Meaning" -> "Rules"]]},
			Map[Function[statement, Replace[statement, HoldComplete[claim_] :> With[
				{report = TypeTheoryProofReport[claim, ProgressReporting -> False, TimeConstraint -> 15]},
				{proof = report["Proof"]},
				{
					report["Status"], Replace[report["Counterexample"], row_Association :> Values[row]],
					report["Axioms"],
					Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["asStated", claim, proof]}]] === TypeTheoryEnvironment,
					Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["opposite", ! claim, proof]}]] === TypeTheoryEnvironment
				}
			]]], {
				HoldComplete[ForAll[{Typed[x, Expressions]}, x == Unevaluated[0]]],
				HoldComplete[ForAll[{Typed[x, Expressions], Typed[y, Expressions]},
					"DownValues[firstArgument]"[Construct[Unevaluated[firstArgument], x, y]] == "some"[x]]],
				HoldComplete[ForAll[{Typed[x, Expressions], Typed[y, Expressions]},
					"DownValues[firstArgument]"[Construct[Unevaluated[firstArgument], x, y]] == "some"[y]]],
				HoldComplete[ForAll[{Typed[x, Expressions], Typed[y, Expressions]},
					"DownValues[firstArgument]"[Construct[Unevaluated[firstArgument], x, y]] == Typed["none", OptionType[Expressions]]]],
				HoldComplete[ForAll[{Typed[x, Expressions]},
					"DownValues[firstArgument]"[Construct[Unevaluated[firstArgument], x]] == "some"[x]]],
				HoldComplete[Unevaluated[g[0]] == Unevaluated[g[1]]]
			}]
		]
	],
	{
		{"Refuted", {1}, <||>, False, True},
		{"Proved", None, <||>, True, False},
		{"Refuted", {0, 1}, <||>, False, True},
		{"Refuted", {0, 1}, <||>, False, True},
		{"Refuted", {0}, <||>, False, True},
		{"Refuted", None, <||>, False, True}
	},
	TestID -> "Quoted-results-and-absent-rewrites-have-checked-counterexamples"
]

(* Quoted integers all miss a list pattern. Recover the empty list from
   the proof by inspecting its term, without evaluating the rule. *)
VerificationTest[
	Block[{listOrDefault, $TypeTheoryEnvironment, evaluations = 0},
		listOrDefault[v_List] := (evaluations++; 7);
		listOrDefault[_] := 0;
		SetTypeTheoryEnvironment["Prelude"];
		With[{environment = SetTypeTheoryEnvironment[TypeTheoryFormalize[listOrDefault, "Meaning" -> "Rules"]]},
			{report = TypeTheoryProofReport[ForAll[{Typed[x, Expressions]},
				"DownValues[listOrDefault]"[Construct[Unevaluated[listOrDefault], x]] == "some"[Unevaluated[0]]],
				ProgressReporting -> False, TimeConstraint -> 30]},
			{proof = report["Proof"]},
			{
				report["Status"], report["Counterexample"], report["Axioms"],
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["noDefaultOnLists",
					! ForAll[{Typed[x, Expressions]},
						"DownValues[listOrDefault]"[Construct[Unevaluated[listOrDefault], x]] == "some"[Unevaluated[0]]], proof
				]}]],
				FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["alwaysDefault",
					ForAll[{Typed[x, Expressions]},
						"DownValues[listOrDefault]"[Construct[Unevaluated[listOrDefault], x]] == "some"[Unevaluated[0]]], proof
				]}]],
				evaluations
			}
		]
	],
	{"Refuted", <|"x" -> {}|>, <||>, TypeTheoryEnvironment, True, 0},
	TestID -> "An-empty-list-distinguishes-a-quoted-list-rule-from-its-default"
]

(* The unknown first argument could match the pattern. In either
   case one step must return the same expression. *)
VerificationTest[
	Block[{marksZero, $TypeTheoryEnvironment},
		marksZero[___, 0, ___] := 1;
		SetTypeTheoryEnvironment["Prelude"];
		With[{environment = SetTypeTheoryEnvironment[TypeTheoryFormalize[marksZero, "Meaning" -> "Rules"]]},
			{report = TypeTheoryProofReport[ForAll[{Typed[x, Expressions]},
				"DownValues[marksZero]"[Construct[Unevaluated[marksZero], x, Unevaluated[0]]] == "some"[Unevaluated[1]]],
				TimeConstraint -> 20, ProgressReporting -> False]},
			{proof = report["Proof"]},
			{
				report["Status"], report["Axioms"], proof["Goals"],
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["zeroAtTheEnd",
					ForAll[{Typed[x, Expressions]},
						"DownValues[marksZero]"[Construct[Unevaluated[marksZero], x, Unevaluated[0]]] == "some"[Unevaluated[1]]], proof
				]}]],
				FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["zeroAtAnUnknownPosition",
					ForAll[{Typed[x, Expressions]},
						"DownValues[marksZero]"[Construct[Unevaluated[marksZero], x]] == "some"[Unevaluated[1]]], proof
				]}]]
			}
		]
	],
	{"Proved", <||>, {}, TypeTheoryEnvironment, True},
	TestID -> "Both-possible-matches-give-the-same-result-for-every-quoted-first-argument"
]

VerificationTest[
	Block[{integerFlag, $TypeTheoryEnvironment},
		integerFlag[_Integer] := 1;
		integerFlag[_] := 0;
		SetTypeTheoryEnvironment["Prelude"];
		With[{environment = SetTypeTheoryEnvironment[TypeTheoryFormalize[integerFlag, "Meaning" -> "Rules"]]},
			{report = TypeTheoryProofReport[ForAll[{Typed[x, Expressions]},
				"DownValues[integerFlag]"[Construct[Unevaluated[integerFlag], x]] == "some"[Unevaluated[0]]],
				TimeConstraint -> 20, ProgressReporting -> False]},
			{proof = report["Proof"]},
			{
				report["Status"], report["Counterexample"], report["Axioms"],
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["integerChangesTheResult",
					! ForAll[{Typed[x, Expressions]},
						"DownValues[integerFlag]"[Construct[Unevaluated[integerFlag], x]] == "some"[Unevaluated[0]]], proof
				]}]]
			}
		]
	],
	{"Refuted", <|"x" -> 0|>, <||>, TypeTheoryEnvironment},
	TestID -> "A-match-with-different-branches-still-admits-an-integer-counterexample"
]

(* Apply a general theorem before opening its implication. The result
   must still have the exact requested statement, with the smaller bound. *)
VerificationTest[
	Block[{AllValuesBounded, InitialValueBounded, BoundAtZero},
		With[{environment = TypeTheoryEnvironment["Prelude", {
			TypeTheoryDefinition[AllValuesBounded,
				{Typed[f, Naturals -> Naturals], Typed[b, Naturals]} |-> ForAll[{Typed[n, Naturals]}, f[n] <= b]
			],
			TypeTheoryDefinition[InitialValueBounded,
				{Typed[f, Naturals -> Naturals], Typed[b, Naturals]} |-> f[0] <= b
			],
			TypeTheoryTheorem[BoundAtZero,
				ForAll[{Typed[f, Naturals -> Naturals], Typed[b, Naturals]},
					AllValuesBounded[f, b] \[Implies] InitialValueBounded[f, b]],
				{f, b, bounded} |-> bounded[0]
			]
		}]},
			With[{result = TypeTheoryDetermine[
				ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]],
				environment, ProgressReporting -> False, TimeConstraint -> 12
			]},
				result["Status"] === "Proved" && result["Proof"]["Goals"] === {} &&
				result["Details"]["UsedPremises"] === {HoldForm[BoundAtZero]} &&
				With[{proof = result["Proof"]},
					Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["exactBound",
						ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 2]], proof
					]}]] === TypeTheoryEnvironment &&
					FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["differentBound",
						ForAll[{Typed[f, Naturals -> Naturals]}, AllValuesBounded[f, 2] \[Implies] InitialValueBounded[f, 1]], proof
					]}]]
				]
			]
		]
	],
	True,
	TestID -> "A-theorem-about-functions-specializes-before-the-implication-is-opened"
]

(* If x is the first marker, removing it leaves the marker at
   the end. Otherwise removing that last marker leaves x. *)
VerificationTest[
	Block[{withoutMarker, marker, joined, $TypeTheoryEnvironment},
		withoutMarker[before___, marker, after___] := joined[before, after];
		SetTypeTheoryEnvironment["Prelude"];
		With[{environment = SetTypeTheoryEnvironment[TypeTheoryFormalize[withoutMarker, "Meaning" -> "Rules"]]},
			{report = TypeTheoryProofReport[ForAll[{Typed[x, Expressions]},
				"DownValues[withoutMarker]"[Construct[Unevaluated[withoutMarker], x, Unevaluated[marker]]] ==
					"some"[Construct[Unevaluated[joined], x]]],
				TimeConstraint -> 30, ProgressReporting -> False]},
			{proof = report["Proof"]},
			{
				report["Status"], report["Axioms"], proof["Goals"],
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["removeOneMarker",
					ForAll[{Typed[x, Expressions]},
						"DownValues[withoutMarker]"[Construct[Unevaluated[withoutMarker], x, Unevaluated[marker]]] ==
							"some"[Construct[Unevaluated[joined], x]]], proof
				]}]],
				FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["keepOnlyMarker",
					ForAll[{Typed[x, Expressions]},
						"DownValues[withoutMarker]"[Construct[Unevaluated[withoutMarker], x, Unevaluated[marker]]] ==
							"some"[Unevaluated[joined[marker]]]], proof
				]}]]
			}
		]
	],
	{"Proved", <||>, {}, TypeTheoryEnvironment, True},
	TestID -> "Deleting-an-earlier-copy-of-a-quoted-symbol-preserves-an-equal-argument"
]
