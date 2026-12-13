(* ::Package:: *)

PackageExported[TypeTheoryProofReport]

PackageScoped[timeProofReportStage]
PackageScoped[$proofReportTimings]
PackageScoped[beginClausalReport]
PackageScoped[recordClausalEvidence]

TypeTheoryProofReport::usage = "TypeTheoryProofReport[statement, environment] gives the typed statement, environment and evidence returned by TypeTheoryDetermine, or by TypeTheoryFindProof with \"Search\" -> \"FindProof\". The environment can be omitted.\n\
TypeTheoryProofReport[report, options] retries the report's statement in its environment, with new options overriding the previous ones.\n\
TypeTheoryProofReport[report, revisedStatement, options] searches a revised TypeTheoryTerm in the report's environment.\n\
With \"IncludeProverEvidence\" -> True the report keeps each clausal problem, the prover's answer and the outcome of checking its derivation."

$proofReportTimings::usage = "$proofReportTimings holds elapsed seconds by stage during a reported proof search."
timeProofReportStage::usage = "timeProofReportStage[stage, expression] evaluates expression and accumulates its time when a proof report is recording timings."
beginClausalReport::usage = "beginClausalReport[seconds] starts a record of a clausal search when requested and gives its index, or None."
recordClausalEvidence::usage = "recordClausalEvidence[index, rules] adds the rules to the record of a clausal search."
$clausalEvidence::usage = "$clausalEvidence holds the clausal searches of the current proof report in order, or None."
proofReportExpressionQ::usage = "proofReportExpressionQ[expression] tells whether the held expression is a proof report or a symbol with a proof report as its value."
proofReportQ::usage = "proofReportQ[report] tells whether report contains the statement, environment and options needed to retry it."
makeProofReport::usage = "makeProofReport[HoldComplete[statement], environment, options] searches the held statement and records the result."
retryProofReport::usage = "retryProofReport[report, revision, options] searches the original statement or a revision in the report's environment."
proofReportResult::usage = "proofReportResult[result, search] gives the search result, with the axiom closure of a completed proof or a diagnostic on failure."

Options[TypeTheoryProofReport] = {
	"Search" -> "Determine", "DetailedTimings" -> False, "IncludeProverEvidence" -> False,
	Method -> Automatic, TimeConstraint -> Automatic, ProgressReporting -> Automatic,
	"Premises" -> Automatic, "MaxPremises" -> 16
}

SetAttributes[{TypeTheoryProofReport, proofReportExpressionQ}, HoldFirst]
SetAttributes[timeProofReportStage, HoldRest]

$proofReportTimings = None
$clausalEvidence = None

(* A time slice can end inside the solver or inside replay. Keep the input and answer as each becomes available. *)
beginClausalReport[seconds_] := If[ AssociationQ[$clausalEvidence],
	With[{index = Length[$clausalEvidence] + 1},
		$clausalEvidence[index] = <|"TimeConstraint" -> seconds, "Answer" -> Missing["Incomplete"], "Replay" -> None|>;
		index
	],
	None
]

recordClausalEvidence[index_Integer, rules__Rule] := ($clausalEvidence[index] = Join[$clausalEvidence[index], <|rules|>])
recordClausalEvidence[None, ___] := Null

timeProofReportStage[stage_String, expression_] := If[ AssociationQ[$proofReportTimings],
	With[{timed = AbsoluteTiming[expression]},
		$proofReportTimings[stage] = Lookup[$proofReportTimings, stage, 0] + First[timed];
		Last[timed]
	],
	expression
]

proofReportQ[report_Association] := MatchQ[report, KeyValuePattern[{
	"Statement" -> _TypeTheoryTerm, "Environment" -> _TypeTheoryEnvironment, "SearchOptions" -> _Association
}]]
proofReportQ[_] := False

proofReportExpressionQ[report_Association] := proofReportQ[report]
proofReportExpressionQ[symbol_Symbol] := MatchQ[OwnValues[symbol], {Verbatim[RuleDelayed][_, report_Association] /; proofReportQ[report]}]
proofReportExpressionQ[_] := False

TypeTheoryProofReport[report_, opts : OptionsPattern[]] /; proofReportExpressionQ[report] :=
	retryProofReport[report, Automatic, Association[{opts}]]

TypeTheoryProofReport[report_, revisedStatement_TypeTheoryTerm, opts : OptionsPattern[]] /; proofReportExpressionQ[report] :=
	retryProofReport[report, revisedStatement, Association[{opts}]]

TypeTheoryProofReport[statement_, opts : OptionsPattern[]] /; ! proofReportExpressionQ[statement] && statementQ[Unevaluated[statement]] :=
	makeProofReport[HoldComplete[statement], Automatic, Association[{opts}]]

TypeTheoryProofReport[statement_, environment : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] /;
	! proofReportExpressionQ[statement] && statementQ[Unevaluated[statement]] :=
	makeProofReport[HoldComplete[statement], environment, Association[{opts}]]

retryProofReport[report_Association, revision_, options_Association] := With[
	{statement = Replace[revision, Automatic :> report["Statement"]]},
	makeProofReport[HoldComplete[statement], report["Environment"], Join[report["SearchOptions"], options]]
]

makeProofReport[HoldComplete[statement_], environmentSpecification_, options_Association] := Block[
	{
		$proofReportTimings = If[TrueQ[Lookup[options, "DetailedTimings", False]], <||>, None],
		$clausalEvidence = If[TrueQ[Lookup[options, "IncludeProverEvidence", False]], <||>, None]
	},
	Module[{search = Lookup[options, "Search", "Determine"], timed, resolved, environment, typed, rules, result},
		timed = AbsoluteTiming[
			resolved = timeProofReportStage["ElaborationSeconds", catchKernelFailure[resolveProposition[statement, environmentSpecification]]];
			If[ FailureQ[resolved],
				resolved,
				environment = resolved["Environment"];
				typed = resolved["SurfaceTerm"];
				rules = DeleteCases[Normal[options], HoldPattern[TimeConstraint -> Automatic]];
				result = catchKernelFailure[Switch[search,
					"Determine", determineResolvedProposition[resolved, Hold @@ FilterRules[rules, Options[TypeTheoryDetermine]]],
					"FindProof", findResolvedProof[resolved, FilterRules[rules, Options[TypeTheoryFindProof]]],
					_, Failure["UnknownProofSearch", <|"MessageTemplate" -> "Unknown proof search `1`.", "MessageParameters" -> {search}|>]
				]];
				If[ MatchQ[result, Failure["UnknownProofSearch", _]], result,
					Join[proofReportResult[result, search], <|"Statement" -> typed, "Environment" -> environment,
						"Search" -> search, "SearchOptions" -> options|>]
				]
			]
		];
		If[ AssociationQ[Last[timed]],
			Join[Last[timed],
				If[AssociationQ[$proofReportTimings], <|"Timings" -> Append[$proofReportTimings, "TotalSeconds" -> First[timed]]|>, <||>],
				If[AssociationQ[$clausalEvidence], <|"ProverEvidence" -> Values[$clausalEvidence]|>, <||>]
			],
			Last[timed]
		]
	]
]

proofReportResult[result_Failure, _] := <|
	"Status" -> "Undetermined", "Proof" -> None, "Failure" -> result,
	"Premises" -> Lookup[Last[result], "Premises", {}], "UsedPremises" -> {},
	"Axioms" -> None, "Constructive" -> None
|>
proofReportResult[result_Association, "FindProof"] := With[{proof = Lookup[result, "Proof", None]},
	If[ MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {},
		Join[result, <|"Status" -> "Proved"|>, proofAxiomSummary[proof]],
		proofReportResult[Failure["ProofIncomplete", <|
			"MessageTemplate" -> "The prover did not return a finished proof.",
			"Premises" -> Lookup[result, "Premises", {}]
		|>], "FindProof"]
	]
]
proofReportResult[result_Association, "Determine"] := result
