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
