(* ::Package:: *)

(* Tests for Superfunctions/Saturation.wl: the saturation by the environment's theorems, through TypeTheoryDetermine. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

(* Helper verifying that a returned proof is accepted as a real TypeTheoryTheorem by the trusted kernel *)
theoremAcceptedQ[env_, proof_TypeTheoryProof] :=
	! FailureQ[TypeTheoryEnvironment[env, {TypeTheoryTheorem["checkedSuperfunctionTheorem", proof]}]]
theoremAcceptedQ[___] := False


(* a congruence of the number-theory environment, written as PureMath's CongruentQ reads *)
congruences = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]
}]

(* A premise already proving a disjunct supplies the corresponding introduction
   even in an environment without excluded middle. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Constructive", {
		TypeTheoryAxiom["leftClaim", TypeUniverse[0]],
		TypeTheoryAxiom["rightClaim", TypeUniverse[0]]
	}]},
		Map[
			Function[goal, theoremAcceptedQ[environment,
				WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[environment, goal["CoreStatement"], goal["UniverseParameters"]]
			]],
			{
				WolframInstitute`TypeTheory`PackageScope`resolveProposition[Implies["leftClaim", "leftClaim" || "rightClaim"], environment],
				WolframInstitute`TypeTheory`PackageScope`resolveProposition[Implies["rightClaim", "leftClaim" || "rightClaim"], environment],
				WolframInstitute`TypeTheory`PackageScope`resolveProposition["leftClaim" || "rightClaim", environment],
				WolframInstitute`TypeTheory`PackageScope`resolveProposition[Implies["leftClaim", "rightClaim" || "rightClaim"], environment]
			}
		]
	],
	{True, True, False, False},
	TestID -> "Saturation-can-introduce-either-disjunct-from-an-assumption-without-excluded-middle"
]

(* The statements compare the same operands inside different predicates.
   The two strict orders are incompatible and exhaust just the unequal case. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment[congruences, {
		TypeTheoryDefinition["moreDivisors", Function[{Typed[n, Naturals]}, DivisorSigma[0, n] > 2]],
		TypeTheoryDefinition["fewerDivisors", Function[{Typed[n, Naturals]}, DivisorSigma[0, n] < 2]]
	}]},
		Map[Function[result, {result["Status"], theoremAcceptedQ[environment, result["Proof"]]}], {
			TypeTheoryDetermine[ForAll[{Typed[n, Naturals]}, ! ("moreDivisors"[n] && "fewerDivisors"[n])],
				environment, ProgressReporting -> False, TimeConstraint -> 30],
			TypeTheoryDetermine[ForAll[{Typed[n, Naturals]}, Implies[DivisorSigma[0, n] != 2, "moreDivisors"[n] || "fewerDivisors"[n]]],
				environment, ProgressReporting -> False, TimeConstraint -> 30],
			TypeTheoryDetermine[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[! (x == y), x < y || x > y]],
				environment, ProgressReporting -> False, TimeConstraint -> 30],
			TypeTheoryDetermine[ForAll[{Typed[x, Naturals], Typed[y, Naturals]}, Implies[x != 1, x < y || x > y]],
				environment, ProgressReporting -> False, TimeConstraint -> 30],
			TypeTheoryDetermine[ForAll[{Typed[x, Naturals], Typed[y, Naturals]}, Implies[x != y, x < y || x < y]],
				environment, ProgressReporting -> False, TimeConstraint -> 30]
		}]
	],
	{{"Proved", True}, {"Proved", True}, {"Proved", True}, {"Refuted", True}, {"Refuted", True}},
	TestID -> "Determine-checks-opposite-strict-orders-against-the-same-terms-and-the-same-disequality"
]

(* Fermat's little theorem as an outline of statements, each proved by Determine from those before it, which the
   environment assumes: Pascal's rule for the partial sums of (a + 1)^n, the binomial theorem, the sums below a prime,
   the freshman's dream and Fermat's little theorem; the library has the Binomial identities and the cancellation of a
   unit by a prime, by which a prime divides C(p, k + 1). The freshman's dream splits the prime into q + 1, and the
   binomial theorem rewrites (a + 1)^q (a + 1), the one form of (a + 1)^(q + 1), before the remainder of a product
   splits it; Binomial[q + 1, q + 1] == 1 reduces before Pascal's rule expands it. *)
fermatVocabulary = TypeTheoryEnvironment["NumberTheory", {
	TypeTheoryDefinition["binomialSum", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
			Binomial[n, 0] a^0,
			Function[{Typed[j, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + Binomial[n, j + 1] a^(j + 1)],
			m
		]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]]
}]

(* the steps of Fermat's little theorem in order, each environment with the steps before one and not that one itself,
   so that a step is proved from those before it *)
fermatSums = TypeTheoryEnvironment[fermatVocabulary, {
	TypeTheoryTheorem["binomialSumSuccessor", TypeTheoryProof[
		ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "binomialSum"[n, a, m + 1] == "binomialSum"[n, a, m] + Binomial[n, m + 1] a^(m + 1)],
		fermatVocabulary,
		{"Introduce"[n, a, m], "Reflexivity"}
	]],
	TypeTheoryAxiom["binomialSumPascal", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, "binomialSum"[n + 1, a, m + 1] == "binomialSum"[n, a, m + 1] + a "binomialSum"[n, a, m]]],
	TypeTheoryAxiom["binomialTheorem", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, (a + 1)^n == "binomialSum"[n, a, n]]]
}]

fermatDivides = TypeTheoryEnvironment[fermatSums, {
	TypeTheoryAxiom["primeDividesBinomial", ForAll[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[k + 1 < p, Mod[Binomial[p, k + 1], p] == 0]]]]
}]

fermatBelowPrime = TypeTheoryEnvironment[fermatDivides, {
	TypeTheoryAxiom["binomialSumBelowPrime", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[m < p, Mod["binomialSum"[p, a, m], p] == 1]]]]
}]

fermatSteps = TypeTheoryEnvironment[fermatBelowPrime, {
	TypeTheoryAxiom["freshmansDream", ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[(a + 1)^p, p] == Mod[a^p + 1, p]]]]
}]

(* induction for every value of another variable, with a split in its step: choose[n, k], Pascal's rule by recursion on
   k first, is 0 above n, by induction on n for every k, at k the cases 0 and j + 1 and the hypothesis at j and j + 1;
   and choose[n, 1] == n, where Pascal's rule choose[n + 1, k + 1] matches choose[n + 1, 1] with k == 0 *)
chooseDefined = TypeTheoryEnvironment["Integers", {
	TypeTheoryDefinition["choose", Typed[
		Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
			Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
			Function[{Typed[j, NonNegativeIntegers]}, 1],
			Function[{Typed[i, NonNegativeIntegers], Typed[c, NonNegativeIntegers -> NonNegativeIntegers]}, Function[{Typed[j, NonNegativeIntegers]},
				InductiveRecursor[NonNegativeIntegers][Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers], 0, Function[{Typed[m, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, c[m] + r], j]
			]],
			k
		][n]],
		NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers
	]]
}]

chooseRules = TypeTheoryEnvironment[chooseDefined, {
	TypeTheoryTheorem["chooseZero", TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, "choose"[n, 0] == 1], chooseDefined, {"Introduce"[n], "Reflexivity"}]],
	TypeTheoryTheorem["chooseZeroSuccessor", TypeTheoryProof[ForAll[{Typed[k, NonNegativeIntegers]}, "choose"[0, k + 1] == 0], chooseDefined, {"Introduce"[k], "Reflexivity"}]],
	TypeTheoryTheorem["choosePascal", TypeTheoryProof[
		ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, "choose"[n + 1, k + 1] == "choose"[n, k] + "choose"[n, k + 1]],
		chooseDefined,
		{"Introduce"[n, k], "Reflexivity"}
	]]
}]


(* the prover takes instances of the environment's theorems at the statement's subterms as hypotheses: the remainder of
   a sum, Mod[a + c, s] == Mod[Mod[a, s] + Mod[c, s], s] of "remainderAddition", proves that a congruence respects sums,
   and the proof is a theorem of the environment; the integers' environment, which has no theorem about Mod, proves it
   from the equations by which the definition of Mod recurses, which the prover reads off itself *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		{
			With[
				{result = TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a + c, s] == Mod[b + c, s]]]], congruences, ProgressReporting -> False]},
				{result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}
			],
			With[
				{result = TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a + c, s] == Mod[b + c, s]]]], integers, ProgressReporting -> False]},
				{result["Status"], theoremAcceptedQ[integers, result["Proof"]]}
			]
		}
	],
	{{"Proved", True}, {"Proved", True}},
	TestID -> "Determine-proves-that-a-congruence-respects-sums-from-the-environment's-theorems"
]

(* backward: the conclusion Mod[n, s] == r of "remainderUnique" matches the target, and the quotient q, which no subterm
   shows, is solved from its premise n == s q + r: Quotient[n, s] + 1 for Mod[n + s, s], b + Quotient[a, s] for
   Mod[a + s b, s]; of "quotientUnique" the remainder Mod[n, s] *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[n + s, s] == Mod[n, s]]], congruences, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a + s b, s] == Mod[a, s]]], congruences, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Quotient[n + s, s] == Quotient[n, s] + 1]], congruences, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 3],
	TestID -> "Determine-proves-remainders-and-quotients-by-uniqueness-with-the-quotient-solved"
]

(* induction with the environment's theorems: in the step of the exponent, a^(n + 1) is a^n a, and the remainder of
   products with the induction hypothesis closes it; the power law also rewrites by "remainderIdempotent" at
   Mod[Mod[a, s], s], which only an instance's right side shows; TimeConstraint scales the proof's slice *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a^n, s] == Mod[b^n, s]]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a^n, s] == Mod[Mod[a, s]^n, s]]], congruences, TimeConstraint -> 45, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 2],
	TestID -> "Determine-proves-the-power-laws-of-Mod-by-induction-with-the-environment's-theorems"
]

(* the congruence as PureMath writes CongruentQ, m > 0 && Divisible[a - b, m], is an equivalence and respects sums,
   products and powers: its conjunctions split, the casts of x + z folded into one, "equalRemaindersOfDivisible" at the
   hypothesis and "divisibleOfEqualRemainders" backward at the target, whose premise of remainders the prover proves
   again, by induction for the power *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[congruences, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[y, x, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], Implies["congruent"[y, z, m], "congruent"[x, z, m]]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[x + z, y + z, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[x z, y z, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies["congruent"[x, y, m], "congruent"[x^n, y^n, m]]], congruences, TimeConstraint -> 45, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 5],
	TestID -> "Determine-proves-that-CongruentQ-is-a-congruence"
]

VerificationTest[
	Map[
		Function[pair, With[{result = Last[pair]}, {result["Status"], theoremAcceptedQ[First[pair], result["Proof"]]}]],
		{
			{fermatSums, TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[k + 1 < p, Mod[Binomial[p, k + 1], p] == 0]]], fermatSums, TimeConstraint -> 120, ProgressReporting -> False]},
			{fermatDivides, TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[m < p, Mod["binomialSum"[p, a, m], p] == 1]]], fermatDivides, TimeConstraint -> 120, ProgressReporting -> False]},
			{fermatBelowPrime, TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[(a + 1)^p, p] == Mod[a^p + 1, p]]], fermatBelowPrime, TimeConstraint -> 120, ProgressReporting -> False]},
			{fermatSteps, TypeTheoryDetermine[ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers]}, Implies[PrimeQ[p], Mod[a^p, p] == Mod[a, p]]], fermatSteps, TimeConstraint -> 120, ProgressReporting -> False]}
		}
	],
	ConstantArray[{"Proved", True}, 4],
	TestID -> "Determine-proves-each-step-of-Fermat's-little-theorem-from-those-before"
]

(* by contradiction: a negated target is a hypothesis with False as the target, and an instance's conclusion meets the
   negation of a hypothesis, or its disjuncts each do, as Euclid's lemma's against Not[Mod[a, p] == 0] and
   Not[Mod[b, p] == 0]; an order by its totality, the other case refuted so, as k <= n where Binomial[n, k] is not 0, since
   n < k makes it 0 by "binomialVanishes" *)
VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[TypeTheoryEnvironment["NumberTheory"], result["Proof"]]}],
		{
			TypeTheoryDetermine[
				ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[Not[Mod[a, p] == 0], Implies[Not[Mod[b, p] == 0], Not[Mod[a b, p] == 0]]]]],
				"NumberTheory",
				TimeConstraint -> 30,
				ProgressReporting -> False
			],
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[Not[Binomial[n, k] == 0], k <= n]], "NumberTheory", TimeConstraint -> 30, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 2],
	TestID -> "Determine-proves-by-contradiction-and-by-the-totality-of-an-order"
]

VerificationTest[
	Map[
		Function[result, {result["Status"], theoremAcceptedQ[chooseRules, result["Proof"]]}],
		{
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[n < k, "choose"[n, k] == 0]], chooseRules, TimeConstraint -> 60, ProgressReporting -> False],
			TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, "choose"[n, 1] == n], chooseRules, TimeConstraint -> 60, ProgressReporting -> False]
		}
	],
	ConstantArray[{"Proved", True}, 2],
	TestID -> "Determine-proves-by-induction-for-every-k-with-a-split-and-matches-a-number-as-a-successor"
]

VerificationTest[
	(* the remainder's theorems assume 1 <= s: a divisor splits into 0, where "remainderZero" computes, and q + 1; a
	   variable the target compares with 0 splits too; Divisible unfolds to the remainder it is *)
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		Map[
			Function[result, {result["Status"], theoremAcceptedQ[numberTheory, result["Proof"]]}],
			{
				TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Mod[a b, s] == Mod[Mod[a, s] Mod[b, s], s]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, Divisible[n, n]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Implies[Divisible[a, d], Divisible[a b, d]]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a b == 0, a == 0 || b == 0]], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]
			}
		]
	],
	{{"Proved", True}, {"Proved", True}, {"Proved", True}, {"Proved", True}},
	TestID -> "Determine-splits-a-divisor-at-0-and-unfolds-divisibility"
]

VerificationTest[
	(* The division identity writes c as b times its quotient by b.
	   A divisor of b divides this product. *)
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		With[{result = TypeTheoryDetermine[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, Implies[Divisible[b, a] && Divisible[c, b], Divisible[c, a]]], numberTheory, TimeConstraint -> 120, ProgressReporting -> False]},
			{result["Status"], theoremAcceptedQ[numberTheory, result["Proof"]]}
		]
	],
	{"Proved", True},
	TestID -> "Determine-proves-divisibility-transitive-by-the-known-remainders"
]

VerificationTest[
	(* the induction hypothesis Mod[k^2 + k, 2] == 0 rewrites the compound k^2 + k inside (k + 1)^2 + (k + 1) as a
	   polynomial, so that the quotient of the step is Quotient[k^2 + k, 2] + k + 1 *)
	With[{numberTheory = TypeTheoryEnvironment["NumberTheory"]},
		Map[
			Function[result, {result["Status"], theoremAcceptedQ[numberTheory, result["Proof"]]}],
			{
				TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, Mod[n^2 + n, 2] == 0], numberTheory, TimeConstraint -> 60, ProgressReporting -> False],
				TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, Mod[n^3 + 2 n, 3] == 0], numberTheory, TimeConstraint -> 60, ProgressReporting -> False]
			}
		]
	],
	{{"Proved", True}, {"Proved", True}},
	TestID -> "Determine-proves-divisibility-of-a-polynomial-by-induction-with-a-compound-remainder"
]

VerificationTest[
	(* a definition by recursion gives the prover its equations, squares[0] == 0 and squares[m + 1] == squares[m] +
	   (m + 1)^2, as theorems no one stated: the sum of the squares by induction, its proof checked in the environment,
	   which does not declare them *)
	With[{squared = TypeTheoryEnvironment["Integers", {
		TypeTheoryDefinition["squares", Typed[
			Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
				Function[{Typed[t, NonNegativeIntegers]}, NonNegativeIntegers],
				0,
				Function[{Typed[j, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, s + (j + 1)^2],
				n
			]],
			NonNegativeIntegers -> NonNegativeIntegers
		]]
	}]},
		With[{result = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, 6 "squares"[n] == n (n + 1) (2 n + 1)], squared, TimeConstraint -> 60, ProgressReporting -> False]},
			{result["Status"], theoremAcceptedQ[squared, result["Proof"]], WolframInstitute`TypeTheory`PackageScope`constantDeclaredQ[squared, HoldComplete["squaresAtSuccessor"]]}
		]
	],
	{"Proved", True, False},
	TestID -> "Determine-proves-a-sum-by-induction-with-its-definition's-equations"
]

(* A failed induction can be tried again after generalizing the
   other entries of the context. Count attempts without relying on
   the time a particular machine takes to search. *)
VerificationTest[
	Block[{attempts = {}, base = TypeTheoryEnvironment["Prelude"]},
		Block[{WolframInstitute`TypeTheory`Superfunctions`Prover`Private`runInductionOnVar =
			Function[{proof, variable, generalized}, AppendTo[attempts, generalized]; Failure["InductionFailed", <||>]]},
			WolframInstitute`TypeTheory`Superfunctions`Prover`Private`tryInductionProof[
				TypeTheoryProof[ForAll[{Typed[n, Naturals]}, n == n + 1], base]
			];
			With[{one = attempts},
				attempts = {};
				WolframInstitute`TypeTheory`Superfunctions`Prover`Private`tryInductionProof[
					TypeTheoryProof[ForAll[{Typed[m, Naturals], Typed[n, Naturals]}, m == n], base]
				];
				{one, attempts}
			]
		]
	],
	{{False}, {False, False, True, True}},
	TestID -> "Induction-retries-a-variable-only-when-another-entry-can-be-generalized"
]

VerificationTest[
	(* the step of 4 cubes[n] == (2 triangle[n])^2 needs triangle's closed form, which no one stated: the polynomial through
	   triangle's values, 2 triangle[n] == n^2 + n, is conjectured, proved with its equations, and a theorem of the search
	   again; the proof is checked in the environment, which declares neither *)
	Block[{cubesTo, triangleTo},
		cubesTo[n_Integer?NonNegative] := Sum[k^3, {k, 0, n}];
		triangleTo[n_Integer?NonNegative] := Sum[k, {k, 1, n}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{sums = TypeTheoryEnvironment["NumberTheory", Join[TypeTheoryFormalize[cubesTo, "NumberTheory"], TypeTheoryFormalize[triangleTo, "NumberTheory"]]]},
				With[{result = TypeTheoryDetermine[ForAll[{n}, 4 cubesTo[n] == (2 triangleTo[n])^2], sums, TimeConstraint -> 60, ProgressReporting -> False]},
					{result["Status"], theoremAcceptedQ[sums, result["Proof"]]}
				]
			]
		]
	],
	True | {"Proved", True},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-a-statement-of-two-sums-with-a-conjectured-closed-form"
]

(* a recursion on the values before, which TypeTheoryFormalize reads as a recursion on tuples of consecutive values,
   gives the prover its values at the first numbers and its recurrence, fib[m + 2] == fib[m + 1] + fib[m]: the order of
   the Fibonacci numbers and a bound by a power are proved with it, and tribonacci[n] <= tribonacci[n + 1], whose step
   needs the recurrence at m + 3, with the statement at n + 1 too; the proofs are checked in the environment, which
   declares no equation *)
VerificationTest[
	Block[{fibonacciNumber, tribonacciNumber},
		fibonacciNumber[0] = 0;
		fibonacciNumber[1] = 1;
		fibonacciNumber[n_Integer /; n > 1] := fibonacciNumber[n - 1] + fibonacciNumber[n - 2];
		tribonacciNumber[0] = 0;
		tribonacciNumber[1] = 0;
		tribonacciNumber[2] = 1;
		tribonacciNumber[n_Integer?Positive] := n + tribonacciNumber[n - 1] + tribonacciNumber[n - 2] + tribonacciNumber[n - 3];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", Join[TypeTheoryFormalize[fibonacciNumber, "NumberTheory"], TypeTheoryFormalize[tribonacciNumber, "NumberTheory"]]]},
				Map[
					Function[result, {result["Status"], theoremAcceptedQ[read, result["Proof"]]}],
					{
						TypeTheoryDetermine[ForAll[{n}, fibonacciNumber[n] <= fibonacciNumber[n + 1]], read, TimeConstraint -> 60, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{n}, fibonacciNumber[n + 1] <= 2^n], read, TimeConstraint -> 60, ProgressReporting -> False],
						TypeTheoryDetermine[ForAll[{n}, tribonacciNumber[n] <= tribonacciNumber[n + 1]], read, TimeConstraint -> 60, ProgressReporting -> False]
					}
				]
			]
		]
	],
	True | {{"Proved", True}, {"Proved", True}, {"Proved", True}},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-statements-of-a-recursion-on-the-values-before-with-its-recurrence"
]

VerificationTest[
	(* a Wolfram Language function keeps its equations where a theorem is about it: Pascal's rule for the partial binomial
	   sums is no rule of their recursion, and the binomial theorem needs the sums at 0 and at m + 1 *)
	Block[{binomialPartial},
		binomialPartial[n_Integer?NonNegative, a_Integer?NonNegative, m_Integer?NonNegative] := Sum[Binomial[n, k] a^k, {k, 0, m}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[binomialPartial, "NumberTheory"]]},
				With[{pascal = TypeTheoryEnvironment[read, {
					TypeTheoryAxiom["binomialPartialPascal", ForAll[{Typed[n, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[m, NonNegativeIntegers]},
						binomialPartial[n + 1, a, m + 1] == binomialPartial[n, a, m + 1] + a binomialPartial[n, a, m]
					]]
				}]},
					With[{result = TypeTheoryDetermine[ForAll[{n, a}, (a + 1)^n == binomialPartial[n, a, n]], pascal, TimeConstraint -> 60, ProgressReporting -> False]},
						{result["Status"], theoremAcceptedQ[pascal, result["Proof"]]}
					]
				]
			]
		]
	],
	True | {"Proved", True},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-the-binomial-theorem-with-the-equations-of-a-sum-that-a-theorem-is-about"
]

VerificationTest[
	(* the step of n <= factorialOf[n] is k + 1 <= factorialOf[k + 1], which the rule at the successor rewrites to
	   k + 1 <= (k + 1) factorialOf[k], and then the conjectured bound 1 <= factorialOf[k] at its subterm and arithmetic
	   close; no rule or bound is stated *)
	Block[{factorialOf},
		factorialOf[0] = 1;
		factorialOf[n_Integer] := n factorialOf[n - 1];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment["NumberTheory", TypeTheoryFormalize[factorialOf, "NumberTheory"]]},
				With[{result = TypeTheoryDetermine[ForAll[{Typed[n, NonNegativeIntegers]}, n <= factorialOf[n]], read, TimeConstraint -> 30, ProgressReporting -> False]},
					{result["Status"], theoremAcceptedQ[read, result["Proof"]]}
				]
			]
		]
	],
	True | {"Proved", True},
	SameTest -> MatchQ,
	TestID -> "Determine-proves-an-order-by-induction-whose-step-the-rule-at-the-successor-rewrites"
]

(* the saturation given the premises it may use, as a proof another prover found cites them: "remainderAddition" alone
   proves again that a congruence respects sums, and no theorem, or "remainderUnique" alone, does not; a closed theorem
   named, 3 <= "limit", which no subterm finds and the saturation of all the theorems leaves out, is a hypothesis *)
VerificationTest[
	With[
		{
			sums = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
				ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Implies[Mod[a, s] == Mod[b, s], Mod[a + c, s] == Mod[b + c, s]]]],
				congruences
			],
			limits = TypeTheoryEnvironment["NumberTheory", {TypeTheoryAxiom["limit", NonNegativeIntegers], TypeTheoryAxiom["limitBound", 3 <= "limit"]}]
		},
		With[{bound = WolframInstitute`TypeTheory`PackageScope`resolveProposition[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n == "limit", 3 <= n]], limits]},
			{
				theoremAcceptedQ[congruences, WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[sums["Environment"], sums["CoreStatement"], sums["UniverseParameters"], {"remainderAddition"}]],
				FailureQ[WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[sums["Environment"], sums["CoreStatement"], sums["UniverseParameters"], {}]],
				FailureQ[WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[sums["Environment"], sums["CoreStatement"], sums["UniverseParameters"], {"remainderUnique"}]],
				FailureQ[WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[bound["Environment"], bound["CoreStatement"], bound["UniverseParameters"]]],
				theoremAcceptedQ[limits, WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[bound["Environment"], bound["CoreStatement"], bound["UniverseParameters"], {"limitBound"}]]
			}
		]
	],
	{True, True, True, True, True},
	TestID -> "The-saturation-given-its-premises-proves-with-those-alone-and-takes-a-closed-one-as-a-hypothesis"
]


(* The points along a chain can themselves be expressions. Conjuncts
   need not occur in path order, and a cycle adds no facts. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["NumberTheory"]},
		Map[Function[statement, Replace[statement, HoldComplete[claim_] :> With[
			{report = TypeTheoryProofReport[claim, environment, TimeConstraint -> 30, ProgressReporting -> False]},
			{proof = report["Proof"]},
			{
				report["Status"], Keys[report["Axioms"]],
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["checkedChain", claim, proof]}]] === TypeTheoryEnvironment,
				Head[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["reversedChain", ! claim, proof]}]] === TypeTheoryEnvironment
			}
		]]], {
			HoldComplete[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals], Typed[d, Naturals]},
				Implies[Divisible[d, c] && Divisible[b, a] && Divisible[c, b], Divisible[d, a]]]],
			HoldComplete[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals]},
				Implies[Mod[c, b] == 0, Implies[Divisible[b, a], Mod[c, a] == 0]]]],
			HoldComplete[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals]},
				Implies[Divisible[b, c] && Divisible[c, b] && Divisible[b, a], Divisible[c, a]]]],
			HoldComplete[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals]},
				Implies[Divisible[c + 1, 2 b] && Divisible[2 b, a], Divisible[c + 1, a]]]],
			HoldComplete[ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals]},
				Implies[Divisible[b, a] && Divisible[b, c], Divisible[c, a]]]]
		}]
	],
	Append[ConstantArray[{"Proved", {}, True, False}, 4], {"Refuted", {}, False, True}],
	TestID -> "Only-a-directed-chain-of-divisibilities-and-zero-remainders-proves-the-result"
]

(* Chaining uses the division identity and the theorem on multiples.
   The empty premise list makes neither theorem available. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["NumberTheory"]},
		With[{goal = WolframInstitute`TypeTheory`PackageScope`resolveProposition[
			ForAll[{Typed[a, Naturals], Typed[b, Naturals], Typed[c, Naturals]},
				Implies[Divisible[b, a] && Divisible[c, b], Divisible[c, a]]], environment]},
			FailureQ[WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof[
				environment, goal["CoreStatement"], goal["UniverseParameters"], {}
			]]
		]
	],
	True,
	TestID -> "Divisibility-chains-respect-the-selected-premises"
]
