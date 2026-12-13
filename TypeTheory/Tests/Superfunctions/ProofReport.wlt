(* ::Package:: *)

PacletDirectoryLoad[Directory[]]
Needs["WolframInstitute`TypeTheory`"]

VerificationTest[
	Module[{report, revised, retry},
		report = TypeTheoryProofReport[ForAll[{Typed[n, NonNegativeIntegers]}, n < 2 n], ProgressReporting -> False];
		revised = TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[0 < n, n < 2 n]], report["Environment"]];
		retry = TypeTheoryProofReport[report, revised, TimeConstraint -> 30, "DetailedTimings" -> True];
		{report["Status"], report["Counterexample"], retry["Status"], retry["Environment"] === report["Environment"],
			retry["SearchOptions"][TimeConstraint], KeyExistsQ[retry["Timings"], "FinalCheckSeconds"]}
	],
	{"Refuted", <|"n" -> 0|>, "Proved", True, 30, True},
	TestID -> "ProofReport-retries-a-guarded-statement-with-a-fresh-budget"
]

VerificationTest[
	Module[{report, retry},
		report = TypeTheoryProofReport[ForAll[{Typed[n, NonNegativeIntegers]}, n == n],
			"Search" -> "FindProof", Method -> "FindEquationalProof", "DetailedTimings" -> True];
		retry = TypeTheoryProofReport[report, "Search" -> "Determine", Method -> Automatic];
		{report["Status"], report["Premises"], report["UsedPremises"], retry["Status"],
			retry["Statement"] === report["Statement"], KeyExistsQ[retry["Timings"], "TotalSeconds"]}
	],
	{"Proved", {}, {}, "Proved", True, True},
	TestID -> "ProofReport-records-find-proof-and-retries-with-another-search"
]

VerificationTest[
	Module[{report},
		report = TypeTheoryProofReport[2 + 2 == 5, "Search" -> "FindProof", "Premises" -> "invalid"];
		{report["Status"], report["Proof"], First[report["Failure"]], MatchQ[report["Statement"], _TypeTheoryTerm]}
	],
	{"Undetermined", None, "InvalidPremises", True},
	TestID -> "ProofReport-retains-the-statement-and-diagnostic-after-failed-search"
]

VerificationTest[
	Module[{environment, report},
		environment = TypeTheoryEnvironment["NumberTheory"];
		reportCongruentQ[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m];
		reportCongruentQ[___] := False;
		environment = TypeTheoryEnvironment[environment, TypeTheoryFormalize[reportCongruentQ, environment]];
		report = TypeTheoryProofReport[
			ForAll[{Typed[n, Subtype[n |-> n > 0]], Typed[a, Naturals]}, reportCongruentQ[a^n, a, n]],
			environment, TimeConstraint -> 30, ProgressReporting -> False
		];
		{report["Status"], report["Counterexample"],
			! FailureQ[TypeTheoryEnvironment[environment, {TypeTheoryTheorem["reportRefutation", report["Proof"]]}]]}
	],
	{"Refuted", <|"n" -> 4, "a" -> 2|>, True},
	TestID -> "ProofReport-keeps-a-checked-counterexample-to-the-unrestricted-congruence"
]

VerificationTest[
	Module[{report, wrong},
		report = TypeTheoryProofReport[
			Exists[{Typed[x, Integers], Typed[y, Integers]}, 35 x + 64 y == 1],
			"Integers", ProgressReporting -> False
		];
		wrong = TypeTheoryProof[
			Exists[{Typed[x, Integers], Typed[y, Integers]}, 35 x + 64 y == 1],
			TypeTheoryEnvironment["Integers"], {TypeTheoryTactic["Witness", 0, 0]}
		];
		{report["Status"], 35 report["Witness"]["x"] + 64 report["Witness"]["y"],
			MatchQ[report["Proof"], _TypeTheoryProof], FailureQ[wrong] || wrong["Goals"] =!= {}}
	],
	{"Proved", 1, True, True},
	TestID -> "ProofReport-replays-Bezout-coefficients-and-rejects-a-false-witness"
]

VerificationTest[
	Module[{report, witness, environment = TypeTheoryEnvironment["Integers"]},
		report = TypeTheoryProofReport[
			Exists[{Typed[x, Integers], Typed[y, Integers], Typed[z, Integers]}, 30 x + 42 y + 20 == 70 z + 6],
			environment, ProgressReporting -> False
		];
		witness = report["Witness"];
		{report["Status"], 30 witness["x"] + 42 witness["y"] - 70 witness["z"],
			Head[Append[environment, TypeTheoryTheorem["scaledBezout", report["Proof"]]]],
			First[TypeTheoryProof[Exists[{Typed[x, Integers], Typed[y, Integers]}, 6 x + 10 y == 3], environment, {"Witness"}]]}
	],
	{"Proved", -14, TypeTheoryEnvironment, "NoWitness"},
	TestID -> "ProofReport-checks-scaled-integer-witnesses-and-rejects-an-indivisible-target"
]

(* A retry keeps its own input, answer and replay outcome. Disable the independent saturation proof so that a
   certificate for a different conjecture leaves the goal open. *)
VerificationTest[
	Module[{text, answer, input, report, rejected, gaveUp, plain, evidence},
		text = ReadString[FileNameJoin[{"TypeTheory", "Tests", "Proofs", "Fixtures", "DivisibleMultiple.tstp"}]];
		answer = <|"Status" -> "Theorem", "UsedAxioms" -> {"definition_divisible", "divisionIdentity", "remainderMultiplication"}, "TPTP" -> text|>;
		Block[
			{
				WolframInstitute`TypeTheory`PackageScope`$theoremProver = None,
				WolframInstitute`TypeTheory`PackageScope`lemmaSaturationProof = Function[Null, Failure["SaturationUnused", <||>]],
				WolframInstitute`TypeTheory`PackageScope`$clausalProver = Function[{problem, specs, option}, input = Last[problem]; answer]
			},
			report = TypeTheoryProofReport[
				ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers], Typed[q, NonNegativeIntegers]},
					Implies[Divisible[n, m], Divisible[n q, m]]],
				"NumberTheory", "Search" -> "FindProof", "Premises" -> {Divisible, "divisionIdentity", "remainderMultiplication"},
				"IncludeProverEvidence" -> True, TimeConstraint -> 7
			];
			evidence = First[report["ProverEvidence"]];
			answer["TPTP"] = StringReplace[text, "divisible($product(X0, X2), X1)" -> "divisible($product(X0, X2), X0)"];
			rejected = TypeTheoryProofReport[report, TimeConstraint -> 9];
			answer = <|"Status" -> "GaveUp"|>;
			gaveUp = TypeTheoryProofReport[report];
			plain = TypeTheoryProofReport[report, "IncludeProverEvidence" -> False]
		];
		{
			report["Status"], evidence["Problem"] === input, evidence["Answer"]["TPTP"] === text,
			evidence["TimeConstraint"], evidence["Replay"], rejected["Status"], Length[rejected["ProverEvidence"]],
			First[rejected["ProverEvidence"]]["TimeConstraint"], FailureQ[First[rejected["ProverEvidence"]]["Replay"]],
			gaveUp["Status"], First[gaveUp["ProverEvidence"]]["Answer"], First[gaveUp["ProverEvidence"]]["Replay"],
			KeyExistsQ[plain, "ProverEvidence"]
		}
	],
	{"Proved", True, True, 7, "Checked", "Undetermined", 1, 9, True, "Undetermined", <|"Status" -> "GaveUp"|>, None, False},
	TestID -> "ProofReport-distinguishes-a-prover-answer-from-checked-replay-on-each-retry"
]

(* Check both directions against the actual statements. A different
   proposition cannot use the proof just because the witness has its type. *)
VerificationTest[
	With[{congruences = TypeTheoryEnvironment["NumberTheory"]},
		{
			witness = TypeTheoryProofReport[
				Exists[{Typed[n, Integers]}, n < 0 && IntegerExponent[n, 2] == 1],
				congruences, TimeConstraint -> 30, ProgressReporting -> False
			],
			counter = TypeTheoryProofReport[
				ForAll[{Typed[n, Integers]}, Implies[n < 0, Length[Divisors[n]] == 1]],
				congruences, TimeConstraint -> 30, ProgressReporting -> False
			]
		},
		{positiveProof = witness["Proof"], negativeProof = counter["Proof"]},
		{
			witness["Status"], witness["Witness"], counter["Status"], counter["Counterexample"],
			Head[TypeTheoryEnvironment[congruences, {
				TypeTheoryTheorem["signedWitness", Exists[{Typed[n, Integers]}, n < 0 && IntegerExponent[n, 2] == 1], positiveProof],
				TypeTheoryTheorem["multipleDivisors", ! ForAll[{Typed[n, Integers]}, Implies[n < 0, Length[Divisors[n]] == 1]], negativeProof]
			}]],
			FailureQ[TypeTheoryEnvironment[congruences, {
				TypeTheoryTheorem["changedWitness", Exists[{Typed[n, Integers]}, n < 0 && IntegerExponent[n, 2] == 2], positiveProof]
			}]]
		}
	],
	{"Proved", <|"n" -> -2|>, "Refuted", <|"n" -> -2|>, TypeTheoryEnvironment, True},
	TestID -> "Reports-read-negative-witnesses-and-counterexamples-back-from-checked-proofs"
]

(* A selected theorem can itself rest on axioms. The report must use
   the proof term even when the prover lists only that theorem. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["Prelude", {
		TypeTheoryAxiom["endomorphism", Naturals -> Naturals],
		TypeTheoryAxiom["fixesEach", ForAll[{Typed[n, Naturals]}, "endomorphism"[n] == n]],
		TypeTheoryTheorem["fixesTwice", ForAll[{Typed[n, Naturals]}, "endomorphism"["endomorphism"[n]] == n],
			Function[{Typed[n, Naturals]}, "equalityTransitivity"["fixesEach"["endomorphism"[n]], "fixesEach"[n]]]]
	}]},
		{report = TypeTheoryProofReport[
			ForAll[{Typed[n, Naturals]}, "endomorphism"["endomorphism"["endomorphism"["endomorphism"[n]]]] == n],
			environment, "Search" -> "FindProof", Method -> "FindEquationalProof", "Premises" -> {"fixesTwice"}
		]},
		{
			report["Status"], report["UsedPremises"], Sort[Keys[report["Axioms"]]],
			report["Axioms"] === TypeTheoryAxiomClosure[report["Proof"]]
		}
	],
	{"Proved", {"fixesTwice"}, {"endomorphism", "fixesEach"}, True},
	TestID -> "ProofReport-shows-the-axioms-behind-a-premise-used-by-FindProof"
]

(* An unfinished proof has no closure. Do not mistake this for an
   axiom-free proof. *)
VerificationTest[
	With[{
		open = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, n == n], TypeTheoryEnvironment["Prelude"]],
		invalid = TypeTheoryProofReport[2 + 2 == 5, "Search" -> "FindProof", "Premises" -> "invalid"]
	},
		{
			Lookup[WolframInstitute`TypeTheory`PackageScope`proofAxiomSummary[open], {"Axioms", "Constructive"}],
			Lookup[invalid, {"Status", "Axioms", "Constructive"}]
		}
	],
	{{None, None}, {"Undetermined", None, None}},
	TestID -> "Incomplete-proofs-and-unsuccessful-searches-claim-no-axiom-summary"
]

(* Exact fractions and their signs must survive the round trip from
   a sample through the proof term. Both signed solutions are unique. *)
VerificationTest[
	With[{environment = TypeTheoryEnvironment["NumberTheory"]},
		{
			witness = TypeTheoryProofReport[
				Exists[{Typed[x, Rationals]}, 2 x == -1],
				environment, TimeConstraint -> 30, ProgressReporting -> False
			],
			counter = TypeTheoryProofReport[
				ForAll[{Typed[x, Rationals]}, 2 x != 1],
				environment, TimeConstraint -> 30, ProgressReporting -> False
			]
		},
		{positive = witness["Proof"], negative = counter["Proof"]},
		{
			witness["Status"], witness["Witness"], counter["Status"], counter["Counterexample"],
			Head[TypeTheoryEnvironment[environment, {
				TypeTheoryTheorem["negativeHalf", Exists[{Typed[x, Rationals]}, 2 x == -1], positive],
				TypeTheoryTheorem["positiveHalf", ! ForAll[{Typed[x, Rationals]}, 2 x != 1], negative]
			}]] === TypeTheoryEnvironment,
			FailureQ[TypeTheoryEnvironment[environment, {
				TypeTheoryTheorem["oppositeSign", Exists[{Typed[x, Rationals]}, 2 x == 1], positive]
			}]]
		}
	],
	{"Proved", <|"x" -> -1/2|>, "Refuted", <|"x" -> 1/2|>, True, True},
	TestID -> "Rational-witnesses-and-counterexamples-preserve-the-numerators-and-denominators"
]
