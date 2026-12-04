(* ::Package:: *)

(*
Termination of a recursion on several arguments by an argument that decreases. The clauses of the definitions are
taken in the order Wolfram tries them, each call in a clause with the conditions of the If and Which that lead to it,
the clause's tests and condition, its arguments' conditions among them, and the negation of the clauses before it. An
argument is a measure where at every call it is a natural number below its value at the caller. Each such obligation,
and that the arguments the measure depends on stay natural numbers, is stated over the natural numbers, or over the
integers where the patterns make those arguments integers, and proved by TypeTheoryDetermine. A condition whose
reading in those numbers may differ from Wolfram's, as a subtraction of natural numbers, which stops at 0, is left out
of the hypotheses, which only makes an obligation stronger. Euclid's algorithm decreases its second argument,
Mod[a, b] < b where b != 0, and repeated squaring its exponent. For the reading through fuel, callsWithinBounds proves
in the same way that every call keeps its arguments at the bounds from below that the patterns set, as
n_Integer?Positive sets 1.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[decreasingArgumentTermination]
PackageScoped[decreasingArgument]
PackageScoped[callsWithinBounds]


(* ::Section:: *)
(*Usage Messages*)


decreasingArgumentTermination::usage = "decreasingArgumentTermination[HoldComplete[f], definitions, environment] gives the termination result of f's definitions by an argument, a natural number, that every call of f in them decreases, each decrease proved by TypeTheoryDetermine in environment, or None."
decreasingArgument::usage = "decreasingArgument[HoldComplete[f], definitions, environment, modes] gives the analysis of decreasingArgumentTermination, <|\"Result\" -> result, \"Clauses\" -> clauses, \"Measure\" -> position, \"Positions\" -> positions, \"Mode\" -> mode|>, the positions modeled in the first of modes, \"Integers\" or \"Naturals\", that proves the decrease, or None."
callsWithinBounds::usage = "callsWithinBounds[analysis, bounds, positions, environment] gives True where every call of the recursion that analysis, from decreasingArgument, takes apart keeps its argument at each position of bounds, an Association of positions to integers, at least the position's bound: under the call's hypotheses, with the names at positions natural numbers, each such obligation is refuted by no sample and proved by TypeTheoryDetermine in environment; False otherwise."


(* ::Section:: *)
(*Function Definitions*)


(* ::Subsection:: *)
(*The search*)


(* None where the definitions take a form outside the model, or no argument's decrease is proved. The first build of
   "NumberTheory" in a kernel, 29 s on wl-build4 beside 0.7 s for Euclid's analysis, is not counted in the time budget:
   the budget is the analysis's *)
decreasingArgumentTermination[heldSymbol_HoldComplete, definitions_List, environmentSpec_] := Replace[
	decreasingArgument[heldSymbol, definitions, environmentSpec, {"Integers", "Naturals"}],
	analysis_Association :> analysis["Result"]
]

(* The analysis, with the clauses, the measure's position, the positions it depends on and the numbers they are
   modeled in, by which the fuel reading of TypeTheoryFormalize takes the recursion apart *)
decreasingArgument[heldSymbol : HoldComplete[symbol_Symbol], definitions_List, environmentSpec_, modes_List] := With[
	{clauses = recursionClauses[heldSymbol, unwrapHeldDefinition /@ definitions]},
	If[ ! ListQ[clauses] || ! AnyTrue[clauses, Function[clause, clause["Calls"] =!= {}]],
		None,

		reportProgress["Searching for an argument every call decreases...", 0.5];
		With[{loaded = AbsoluteTiming[If[environmentSpec === Automatic, TypeTheoryEnvironment["NumberTheory"], resolveEnvironmentArg[environmentSpec]]]},
			If[ FailureQ[Last[loaded]],
				None,

				Block[{$superfunctionDeadline = $superfunctionDeadline + First[loaded]},
					FirstCase[
						Range[Length[First[clauses]["Patterns"]]],
						measure_ :> With[{result = measureResult[heldSymbol, clauses, measure, modes, Last[loaded]]}, result /; AssociationQ[result]],
						None
					]
				]
			]
		]
	]
]

(* The analysis of the measure at position measure: the positions it depends on, then the numbers of modes they are
   stated in, the integers only where every recursive clause types them as integers *)
measureResult[heldSymbol_HoldComplete, clauses_List, measure_Integer, modes_List, environment_] := With[
	{
		recursive = Select[clauses, Function[clause, clause["Calls"] =!= {}]],
		positions = dependedPositions[clauses, measure]
	},
	FirstCase[
		If[ AllTrue[recursive, Function[clause, AllTrue[positions, Function[position, clause["Patterns"][position]["Integer"]]]]],
			modes,
			DeleteCases[modes, "Integers"]
		],
		mode_ :> With[{result = modeResult[heldSymbol, clauses, recursive, measure, positions, mode, environment]}, result /; AssociationQ[result]],
		None
	]
]

(* The positions the arguments at positions depend on through the calls: positions closed under the positions of the
   pattern names that a call's argument at one of them mentions *)
dependedPositions[clauses_List, measure_Integer] := FixedPoint[
	Function[positions, Union[positions, Catenate[Map[
		Function[clause, Catenate[Map[
			Function[call, Catenate[Map[Function[position, mentionedPositions[clause, call["Arguments"][position]]], positions]]],
			clause["Calls"]
		]]],
		clauses
	]]]],
	{measure}
]

mentionedPositions[clause_Association, held_HoldComplete] := Lookup[
	clause["Positions"],
	Cases[held, symbol_Symbol :> HoldComplete[symbol], {0, Infinity}, Heads -> True],
	Nothing
]

(* The analysis in mode, with the result: the obligations of every recursive clause, none refuted by a sample, each
   proved; None where one cannot be stated, a sample refutes one, or one is not proved *)
modeResult[HoldComplete[symbol_Symbol], clauses_List, recursive_List, measure_Integer, positions_List, mode_String, environment_] := With[
	{
		obligations = Map[
			Function[clause, clauseObligations[clause, Take[clauses, clause["Index"] - 1], measure, positions, mode]],
			recursive
		]
	},
	If[ MemberQ[obligations, $Failed] || AnyTrue[Catenate[obligations], Function[obligation, refutedObligationQ[obligation, mode]]],
		None,

		reportProgress["Proving that argument " <> IntegerString[measure] <> " decreases...", 0.6];
		With[{results = provedObligations[Catenate[obligations], mode, environment]},
			If[ results === $Failed,
				None,

				With[{preconditions = If[mode === "Naturals", naturalPreconditions[recursive, positions], {}]},
					<|"Result" -> Join[
						<|
							"Status" -> If[preconditions === {}, "Terminating", "ConditionallyTerminating"],
							"Target" -> HoldForm[symbol],
							"Measure" -> positionDisplayName[recursive, measure]
						|>,
						If[preconditions === {}, <||>, <|"Precondition" -> StringRiffle[preconditions, " && "]|>],
						<|
							"Statements" -> Map[Function[result, result["Statement"]], results],
							"Proofs" -> Map[Function[result, result["Proof"]], results],
							"Method" -> "DecreasingArgument",
							"Verified" -> True
						|>
					], "Clauses" -> clauses, "Measure" -> measure, "Positions" -> positions, "Mode" -> mode|>
				]
			]
		]
	]
]

(* Each position whose patterns in the recursive clauses do not make it a natural number needs one at the first call;
   the obligations keep it one at every call after *)
naturalPreconditions[recursive_List, positions_List] := Map[
	Function[position, With[{name = positionDisplayName[recursive, position]},
		If[ AllTrue[recursive, Function[clause, clause["Patterns"][position]["Integer"]]],
			"0 <= " <> name,
			"Element[" <> name <> ", NonNegativeIntegers]"
		]
	]],
	Select[positions, Function[position, ! AllTrue[recursive, Function[clause, naturalPatternQ[clause["Patterns"][position]]]]]]
]

naturalPatternQ[pattern_Association] := Or[
	IntegerQ[pattern["Literal"]] && NonNegative[pattern["Literal"]],
	pattern["Integer"] && MemberQ[{HoldComplete[NonNegative], HoldComplete[Positive]}, pattern["Test"]]
]

(* The name of the argument at position in the last recursive clause that names it, without the $ and number that
   Module gives a pattern name, b$ in a definition made inside it *)
positionDisplayName[recursive_List, position_Integer] := Replace[
	FirstCase[Reverse[recursive], clause_ /; clause["Patterns"][position]["Name"] =!= None :> clause["Patterns"][position]["Name"], None],
	{
		name_HoldComplete :> StringReplace[nameToKey[name], "$" ~~ DigitCharacter ... ~~ EndOfString -> ""],
		None :> "#" <> IntegerString[position]
	}
]


(* ::Subsection:: *)
(*The clauses*)


(* The clauses of symbol's definitions in the order Wolfram tries them, each with its argument patterns by position,
   the positions of its pattern names, its condition, with those of its arguments, and the calls of its body; $Failed
   where symbol's attributes or values change how a call evaluates, a definition takes a form outside the model, or two
   take different numbers of arguments *)
recursionClauses[heldSymbol : HoldComplete[symbol_Symbol], definitions_List] := If[
	Or[
		IntersectingQ[Attributes[symbol], {HoldFirst, HoldRest, HoldAll, HoldAllComplete, Listable, Orderless, Flat, OneIdentity}],
		OwnValues[symbol] =!= {},
		UpValues[symbol] =!= {}
	],
	$Failed,

	With[{clauses = MapIndexed[Function[{definition, index}, recursionClause[heldSymbol, definition, First[index]]], definitions]},
		If[ MemberQ[clauses, $Failed] || Length[DeleteDuplicates[Map[Function[clause, Length[clause["Patterns"]]], clauses]]] =!= 1,
			$Failed,
			clauses
		]
	]
]

recursionClause[heldSymbol : HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[Verbatim[Condition][symbol_[patterns___], condition_], body_]], index_Integer] :=
	recursionClauseOf[heldSymbol, HoldComplete[patterns], HoldComplete[condition], HoldComplete[body], index]

recursionClause[heldSymbol : HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[symbol_[patterns___], Verbatim[Condition][body_, condition_]]], index_Integer] :=
	recursionClauseOf[heldSymbol, HoldComplete[patterns], HoldComplete[condition], HoldComplete[body], index]

recursionClause[heldSymbol : HoldComplete[symbol_Symbol], HoldComplete[SetDelayed[symbol_[patterns___], body_]], index_Integer] :=
	recursionClauseOf[heldSymbol, HoldComplete[patterns], None, HoldComplete[body], index]

recursionClause[_, _, _] := $Failed

recursionClauseOf[heldSymbol_HoldComplete, HoldComplete[patterns___], clauseCondition_, body_HoldComplete, index_Integer] := With[
	{stripped = Map[argumentWithoutConditions, List @@ (HoldComplete /@ HoldComplete[patterns])]},
	With[{argumentPatterns = Map[recursionArgumentPattern, Map[First, stripped]]},
		If[ MemberQ[argumentPatterns, $Failed] || ! conditionsBeforeLaterNamesQ[stripped, argumentPatterns],
			$Failed,

			With[
				{
					names = DeleteCases[Lookup[argumentPatterns, "Name"], None],
					positions = Association[Cases[
						MapIndexed[Function[{pattern, position}, pattern["Name"] -> First[position]], argumentPatterns],
						(name_HoldComplete -> position_) :> (name -> position)
					]],
					condition = joinedConditions[Join[Catenate[Map[Last, stripped]], If[clauseCondition === None, {}, {clauseCondition}]]]
				},
				With[{calls = recursionCalls[heldSymbol, body, {}, Length[argumentPatterns], names]},
					If[ ! DuplicateFreeQ[names] || calls === $Failed || (condition =!= None && ! callFreeOperationsQ[heldSymbol, condition, names]),
						$Failed,
						<|
							"Index" -> index,
							"Patterns" -> AssociationThread[Range[Length[argumentPatterns]], argumentPatterns],
							"Positions" -> positions,
							"Condition" -> condition,
							"Body" -> body,
							"Calls" -> calls
						|>
					]
				]
			]
		]
	]
]

(* An argument's pattern without its conditions and the conditions, innermost first, {HoldComplete[pattern],
   {HoldComplete[condition], ...}}: n_Integer /; n >= 2 of Stern's sequence is n_Integer with n >= 2, a condition of the
   clause, as Wolfram tests it once the argument's pattern matches *)
argumentWithoutConditions[HoldComplete[Verbatim[Condition][pattern_, condition_]]] := Replace[
	argumentWithoutConditions[HoldComplete[pattern]],
	{inner_HoldComplete, conditions_List} :> {inner, Append[conditions, HoldComplete[condition]]}
]
argumentWithoutConditions[held_HoldComplete] := {held, {}}

(* whether each argument's conditions name no argument after it, which Wolfram has not bound when it tests them, so
   that the conditions are the clause's *)
conditionsBeforeLaterNamesQ[stripped_List, argumentPatterns_List] := And @@ MapIndexed[
	Function[{argument, position}, NoneTrue[
		DeleteCases[Lookup[Drop[argumentPatterns, First[position]], "Name"], None],
		Function[name, ! FreeQ[Last[argument], Replace[name, HoldComplete[symbol_] :> HoldPattern[symbol]]]]
	]],
	stripped
]

(* the held conditions as one, their And, or None where there is none *)
joinedConditions[conditions_List] := Replace[Flatten[HoldComplete @@ conditions, 1, HoldComplete], {
	HoldComplete[] -> None,
	HoldComplete[single_] :> HoldComplete[single],
	HoldComplete[several__] :> HoldComplete[And[several]]
}]

(* The argument patterns of the model: an integer literal, x_ or x_Integer, named or not, with a test of
   $recursionArgumentTests or none *)
recursionArgumentPattern[HoldComplete[literal_Integer]] := <|"Name" -> None, "Literal" -> literal, "Integer" -> True, "Test" -> None|>
recursionArgumentPattern[HoldComplete[Verbatim[Pattern][name_Symbol, Verbatim[Blank][]]]] := <|"Name" -> HoldComplete[name], "Literal" -> None, "Integer" -> False, "Test" -> None|>
recursionArgumentPattern[HoldComplete[Verbatim[Pattern][name_Symbol, Verbatim[Blank][Integer]]]] := <|"Name" -> HoldComplete[name], "Literal" -> None, "Integer" -> True, "Test" -> None|>
recursionArgumentPattern[HoldComplete[Verbatim[Blank][]]] := <|"Name" -> None, "Literal" -> None, "Integer" -> False, "Test" -> None|>
recursionArgumentPattern[HoldComplete[Verbatim[Blank][Integer]]] := <|"Name" -> None, "Literal" -> None, "Integer" -> True, "Test" -> None|>
recursionArgumentPattern[HoldComplete[Verbatim[PatternTest][pattern_, test_Symbol]]] /; MemberQ[$recursionArgumentTests, HoldComplete[test]] := Replace[
	recursionArgumentPattern[HoldComplete[pattern]],
	tested_Association /; tested["Literal"] === None && tested["Test"] === None :> Append[tested, "Test" -> HoldComplete[test]]
]
recursionArgumentPattern[_] := $Failed

$recursionArgumentTests = HoldComplete /@ {NonNegative, Positive, Negative, NonPositive, EvenQ, OddQ, IntegerQ, PrimeQ}

(* The operations a clause's body may apply: each evaluates its arguments, calls no code but its own and stops; If and
   Which, which choose what they evaluate, are taken apart by recursionCalls. The functions of number theory on the
   second line stop on every integer too, computing a value or staying unevaluated, as Prime[0] does, so that a loop
   whose body calls one, as the sum of the digits to the power IntegerLength[n], is analyzed as any other *)
$recursionOperations = HoldComplete /@ {
	And, Or, Not, Xor, Equal, Unequal, Less, LessEqual, Greater, GreaterEqual, SameQ, UnsameQ,
	EvenQ, OddQ, IntegerQ, PrimeQ, Positive, Negative, NonNegative, NonPositive, Divisible, CoprimeQ,
	Plus, Times, Power, Subtract, Minus, Divide, Mod, Quotient, Max, Min, Abs, Sign, Floor, Ceiling, Round,
	GCD, LCM, PowerMod, Binomial, Factorial, Boole, Sqrt, List,
	IntegerLength, IntegerExponent, IntegerReverse, PrimePi, Prime, EulerPhi, DivisorSigma, PrimeNu, PrimeOmega, MoebiusMu,
	CarmichaelLambda, SquareFreeQ, PrimePowerQ, Fibonacci, LucasL, CatalanNumber, Factorial2, StirlingS2, BellB
}

(* The calls of symbol in held, each with its arguments by position and the conditions of the If and Which under which
   it is made; $Failed where held applies an operation outside $recursionOperations, has a symbol other than a pattern
   name or a System one, a call inside a call or a condition, or a call of another number of arguments *)
recursionCalls[heldSymbol : HoldComplete[symbol_Symbol], held_HoldComplete, path_List, arity_Integer, names_List] := Replace[held, {
	HoldComplete[symbol[arguments___]] :> If[ Length[HoldComplete[arguments]] === arity && callFreeOperationsQ[heldSymbol, HoldComplete[arguments], names],
		{<|"Arguments" -> AssociationThread[Range[arity], List @@ (HoldComplete /@ HoldComplete[arguments])], "Path" -> path|>},
		$Failed
	],
	HoldComplete[If[condition_, then_, else_]] :> If[ callFreeOperationsQ[heldSymbol, HoldComplete[condition], names],
		joinedCalls[{
			recursionCalls[heldSymbol, HoldComplete[then], Append[path, HoldComplete[condition]], arity, names],
			recursionCalls[heldSymbol, HoldComplete[else], Append[path, HoldComplete[Not[condition]]], arity, names]
		}],
		$Failed
	],
	HoldComplete[If[condition_, then_]] :> If[ callFreeOperationsQ[heldSymbol, HoldComplete[condition], names],
		recursionCalls[heldSymbol, HoldComplete[then], Append[path, HoldComplete[condition]], arity, names],
		$Failed
	],
	HoldComplete[Which[cases___]] :> whichCalls[heldSymbol, HoldComplete[cases], path, arity, names],
	HoldComplete[head_Symbol[arguments___]] /; MemberQ[$recursionOperations, HoldComplete[head]] :> joinedCalls[Map[
		Function[argument, recursionCalls[heldSymbol, argument, path, arity, names]],
		List @@ (HoldComplete /@ HoldComplete[arguments])
	]],
	HoldComplete[_Integer | _String | _Rational | _Real] :> {},
	HoldComplete[name_Symbol] /; MemberQ[names, HoldComplete[name]] || Context[Unevaluated[name]] === "System`" :> {},
	_ :> $Failed
}]

whichCalls[heldSymbol_HoldComplete, HoldComplete[condition_, value_, rest___], path_List, arity_Integer, names_List] := If[
	callFreeOperationsQ[heldSymbol, HoldComplete[condition], names],
	joinedCalls[{
		recursionCalls[heldSymbol, HoldComplete[value], Append[path, HoldComplete[condition]], arity, names],
		whichCalls[heldSymbol, HoldComplete[rest], Append[path, HoldComplete[Not[condition]]], arity, names]
	}],
	$Failed
]
whichCalls[_, HoldComplete[], _, _, _] := {}
whichCalls[_, _, _, _, _] := $Failed

joinedCalls[calls_List] := If[MemberQ[calls, $Failed], $Failed, Catenate[calls]]

(* held calls no symbol, applies only operations of $recursionOperations, If and Which, and has no symbol but pattern
   names and System ones *)
callFreeOperationsQ[HoldComplete[symbol_Symbol], held_HoldComplete, names_List] := And[
	FreeQ[held, HoldPattern[symbol]],
	AllTrue[
		Cases[held, (head_)[___] :> HoldComplete[head], {1, Infinity}],
		Function[head, MemberQ[$recursionOperations, head] || MatchQ[head, HoldComplete[If | Which]]]
	],
	AllTrue[
		Cases[held, leaf_Symbol :> HoldComplete[leaf], {1, Infinity}, Heads -> False],
		Function[leaf, MemberQ[names, leaf] || MatchQ[leaf, HoldComplete[s_Symbol] /; Context[Unevaluated[s]] === "System`"]]
	]
]


(* ::Subsection:: *)
(*The obligations*)


(* The obligations of clause for the measure at position measure in mode, the clauses before it given: at each call,
   that the measure's argument is below its value at the caller, with the integers that this value is at least 0, and
   with the natural numbers that each argument at positions stays one: its subtraction does not stop at 0 and each of
   its divisors is at least 1. The hypotheses are the clause's tests and condition, the negation of each clause
   before it, and the conditions of the call; an obligation that is a hypothesis is dropped, and so are all where
   one is False. $Failed where an argument cannot be stated in mode or the measure is neither named nor a literal. *)
clauseObligations[clause_Association, before_List, measure_Integer, positions_List, mode_String] := With[
	{
		variables = DeleteCases[Map[Function[position, clause["Patterns"][position]["Name"]], positions], None],
		caller = Replace[clause["Patterns"][measure], {
			pattern_ /; pattern["Name"] =!= None :> pattern["Name"],
			pattern_ /; IntegerQ[pattern["Literal"]] :> With[{literal = pattern["Literal"]}, HoldComplete[literal]],
			_ -> None
		}]
	},
	With[
		{
			base = Join[
				Catenate[Map[Function[position, testHypotheses[clause["Patterns"][position], variables, mode]], positions]],
				If[clause["Condition"] === None, {}, hypothesesOf[clause["Condition"], variables, mode]],
				Catenate[Map[Function[earlier, exclusionHypotheses[earlier, clause, positions, variables, mode]], before]]
			]
		},
		If[ caller === None,
			$Failed,

			joinedCalls[Map[Function[call, callObligations[call, base, caller, measure, positions, variables, mode]], clause["Calls"]]]
		]
	]
]

testHypotheses[pattern_Association, variables_List, mode_String] := If[ pattern["Test"] === None || pattern["Name"] === None,
	{},
	hypothesesOf[Replace[{pattern["Test"], pattern["Name"]}, {HoldComplete[test_], HoldComplete[name_]} :> HoldComplete[test[name]]], variables, mode]
]

callObligations[call_Association, base_List, caller_HoldComplete, measure_Integer, positions_List, variables_List, mode_String] := With[
	{
		hypotheses = DeleteDuplicates[Join[base, Catenate[Map[Function[condition, hypothesesOf[condition, variables, mode]], call["Path"]]]]],
		arguments = AssociationMap[Function[position, callArgument[call["Arguments"][position], variables, mode]], positions]
	},
	Which[
		MemberQ[arguments, None],
			$Failed,

		MemberQ[hypotheses, HoldComplete[False]],
			{},

		True,
			Map[
				Function[conclusion, <|
					"Variables" -> Select[variables, Function[variable, ! FreeQ[{hypotheses, conclusion}, Replace[variable, HoldComplete[name_] :> HoldPattern[name]]]]],
					"Hypotheses" -> hypotheses,
					"Conclusion" -> conclusion
				|>],
				DeleteCases[
					DeleteDuplicates[Join[
						{decreaseConclusion[arguments[measure], caller]},
						If[mode === "Integers" && ! MatchQ[caller, HoldComplete[_Integer]], {Replace[caller, HoldComplete[value_] :> HoldComplete[0 <= value]]}, {}],
						Catenate[Map[naturalConclusions, Values[arguments]]]
					]],
					Alternatives @@ Append[hypotheses, HoldComplete[True]]
				]
			]
	]
]

(* Whether every call stays where the clauses take their arguments, as far as bounds from below say it: oddPart[n_Integer?Positive]
   := If[OddQ[n], n, oddPart[Quotient[n, 2]]] calls itself at Quotient[n, 2], at least 1 where n is at least 1 and not
   odd. The hypotheses are those of the decrease, the clause's tests and condition, the negation of each clause before
   it and the conditions of the call, the names at positions natural numbers; each obligation, that the argument is at
   least its bound and, as for the decrease, that its subtraction does not stop at 0 and its divisors are at least 1, is
   refuted by no sample and proved. A call the bounds do not hold of would leave Wolfram's value unevaluated, where a
   reading that takes the bounds for the domain would give a value. False where an argument cannot be stated. *)
callsWithinBounds[analysis_Association, bounds_Association, positions_List, environment_] := With[
	{
		obligations = Map[
			Function[clause, boundObligations[clause, Take[analysis["Clauses"], clause["Index"] - 1], bounds, positions]],
			Select[analysis["Clauses"], Function[clause, clause["Calls"] =!= {}]]
		],
		resolved = If[environment === Automatic, TypeTheoryEnvironment["NumberTheory"], resolveEnvironmentArg[environment]]
	},
	And[
		! MemberQ[obligations, $Failed],
		! FailureQ[resolved],
		! AnyTrue[Catenate[obligations], Function[obligation, refutedObligationQ[obligation, "Naturals"]]],
		provedObligations[Catenate[obligations], "Naturals", resolved] =!= $Failed
	]
]

boundObligations[clause_Association, before_List, bounds_Association, positions_List] := With[
	{variables = DeleteCases[Map[Function[position, clause["Patterns"][position]["Name"]], positions], None]},
	With[
		{
			base = Join[
				Catenate[Map[Function[position, testHypotheses[clause["Patterns"][position], variables, "Naturals"]], positions]],
				If[clause["Condition"] === None, {}, hypothesesOf[clause["Condition"], variables, "Naturals"]],
				Catenate[Map[Function[earlier, exclusionHypotheses[earlier, clause, positions, variables, "Naturals"]], before]]
			]
		},
		joinedCalls[Map[Function[call, callBoundObligations[call, base, bounds, variables]], clause["Calls"]]]
	]
]

callBoundObligations[call_Association, base_List, bounds_Association, variables_List] := With[
	{
		hypotheses = strengthenedHypotheses[DeleteDuplicates[Join[base, Catenate[Map[Function[condition, hypothesesOf[condition, variables, "Naturals"]], call["Path"]]]]]],
		arguments = AssociationMap[Function[position, callArgument[call["Arguments"][position], variables, "Naturals"]], Keys[bounds]]
	},
	Which[
		MemberQ[arguments, None],
			$Failed,

		MemberQ[hypotheses, HoldComplete[False]],
			{},

		True,
			Map[
				Function[conclusion, <|
					"Variables" -> Select[variables, Function[variable, ! FreeQ[{hypotheses, conclusion}, Replace[variable, HoldComplete[name_] :> HoldPattern[name]]]]],
					"Hypotheses" -> hypotheses,
					"Conclusion" -> conclusion
				|>],
				DeleteCases[
					DeleteDuplicates[Join[
						KeyValueMap[Function[{position, bound}, boundConclusion[arguments[position], bound]], bounds],
						Catenate[Map[naturalConclusions, Values[arguments]]]
					]],
					Alternatives @@ Append[hypotheses, HoldComplete[True]]
				]
			]
	]
]

(* The hypotheses with each pair b <= x and x != b, of an integer b, as b + 1 <= x, until no pair is left: the clause
   before n_Integer?Positive that takes 1 leaves 1 <= n and n != 1, which are 2 <= n, and TypeTheoryDetermine proves an
   obligation from the one inequality in a third of the time it takes for the two *)
strengthenedHypotheses[hypotheses_List] := FixedPoint[strengthenedOnce, hypotheses]

strengthenedOnce[hypotheses_List] := Replace[
	FirstCase[
		hypotheses,
		lower : HoldComplete[LessEqual[bound_Integer, x_]] /; MemberQ[hypotheses, HoldComplete[Unequal[x, bound] | Unequal[bound, x]]] :> {lower, HoldComplete[x], bound},
		None
	],
	{
		None -> hypotheses,
		{lower_, HoldComplete[x_], bound_} :> With[{next = bound + 1},
			Append[DeleteCases[hypotheses, lower | HoldComplete[Unequal[x, bound] | Unequal[bound, x]]], HoldComplete[LessEqual[next, x]]]
		]
	}
]

(* The argument Positive - Negative at least bound: bound + Negative <= Positive, and a quotient by a positive literal
   k, Quotient[t, k], at least bound where bound k <= t, as the floor of t/k is, which states no quotient *)
boundConclusion[argument_Association, bound_Integer] := Replace[{argument["Positive"], argument["Negative"]}, {
	{HoldComplete[Quotient[dividend_, divisor_Integer /; divisor >= 1]], None} :> With[{product = bound divisor}, HoldComplete[product <= dividend]],
	{HoldComplete[positive_], None} :> HoldComplete[bound <= positive],
	{HoldComplete[positive_], HoldComplete[negative_]} :> HoldComplete[bound + negative <= positive]
}]

(* the argument Positive - Negative below the caller's value: Positive < value + Negative, so that no subtraction of
   natural numbers is stated *)
decreaseConclusion[argument_Association, caller_HoldComplete] := Replace[{argument["Positive"], argument["Negative"], caller}, {
	{HoldComplete[positive_], None, HoldComplete[value_]} :> HoldComplete[positive < value],
	{HoldComplete[positive_], HoldComplete[negative_], HoldComplete[value_]} :> HoldComplete[positive < value + negative]
}]

(* the argument a natural number: its subtraction does not stop at 0, each divisor at least 1 *)
naturalConclusions[argument_Association] := Join[
	Replace[{argument["Positive"], argument["Negative"]}, {
		{_, None} -> {},
		{HoldComplete[positive_], HoldComplete[negative_]} :> {HoldComplete[negative <= positive]}
	}],
	Map[Function[divisor, Replace[divisor, HoldComplete[value_] :> HoldComplete[1 <= value]]], argument["Divisors"]]
]

(* The argument of a call as Positive - Negative, a subtraction only at the top with the natural numbers, each divisor
   that is no positive literal listed; None where the argument cannot be stated in mode *)
callArgument[HoldComplete[argument_], variables_List, "Naturals"] := With[
	{
		parts = Replace[HoldComplete[argument], {
			HoldComplete[Plus[terms___]] :> List @@ (HoldComplete /@ HoldComplete[terms]),
			other_ :> {other}
		}]
	},
	With[
		{
			negatives = Join[
				Cases[parts, HoldComplete[literal_Integer /; literal < 0] :> With[{magnitude = -literal}, HoldComplete[magnitude]]],
				Cases[
					parts,
					HoldComplete[Times[coefficient_Integer /; coefficient < 0, factors__]] :> If[ coefficient === -1,
						Replace[HoldComplete[factors], {HoldComplete[single_] :> HoldComplete[single], HoldComplete[several__] :> HoldComplete[Times[several]]}],
						With[{magnitude = -coefficient}, HoldComplete[Times[magnitude, factors]]]
					]
				]
			],
			positives = DeleteCases[parts, HoldComplete[_Integer?Negative] | HoldComplete[Times[_Integer?Negative, __]]]
		},
		With[
			{
				translated = Reap[{
					joinedTerm[Plus, Map[Function[part, modeledTerm[part, variables, "Naturals"]], positives]],
					joinedTerm[Plus, Map[Function[part, modeledTerm[part, variables, "Naturals"]], negatives]]
				}, "Divisor"]
			},
			Replace[translated, {
				{{_, None}, _} | {{None, _}, _} -> None,
				{{positive_HoldComplete, negative_HoldComplete}, divisors_} :> <|
					"Positive" -> Replace[positive, HoldComplete[Plus[]] -> HoldComplete[0]],
					"Negative" -> If[negatives === {}, None, negative],
					"Divisors" -> DeleteDuplicates[Catenate[divisors]]
				|>
			}]
		]
	]
]

callArgument[held_HoldComplete, variables_List, "Integers"] := Replace[Reap[modeledTerm[held, variables, "Integers"], "Divisor"], {
	{term_HoldComplete, {}} :> <|"Positive" -> term, "Negative" -> None, "Divisors" -> {}|>,
	_ -> None
}]

(* The hypotheses a held condition gives in mode: its conjuncts, each in the form the obligations state it, those whose
   reading may differ from Wolfram's left out, and those that hold *)
hypothesesOf[held_HoldComplete, variables_List, mode_String] := DeleteCases[
	Map[Function[conjunct, modeledCondition[conjunct, variables, mode]], heldConjuncts[held]],
	None | HoldComplete[True]
]

heldConjuncts[HoldComplete[And[conditions___]]] := Catenate[Map[heldConjuncts, List @@ (HoldComplete /@ HoldComplete[conditions])]]
heldConjuncts[HoldComplete[Not[Or[conditions___]]]] := Catenate[Map[
	Function[condition, heldConjuncts[Replace[condition, HoldComplete[c_] :> HoldComplete[Not[c]]]]],
	List @@ (HoldComplete /@ HoldComplete[conditions])
]]
heldConjuncts[HoldComplete[Not[Not[condition_]]]] := heldConjuncts[HoldComplete[condition]]
heldConjuncts[held_HoldComplete] := {held}

(* The hypothesis that the clause earlier did not match, in the names of clause: the negation of the conjunction of its
   literals, tests and condition; none where a part of it cannot be stated, or the earlier clause cannot have matched,
   and False where it matches whatever clause matches *)
exclusionHypotheses[earlier_Association, clause_Association, positions_List, variables_List, mode_String] := With[
	{
		parts = Append[
			Map[
				Function[position, matchCondition[earlier["Patterns"][position], clause["Patterns"][position], MemberQ[positions, position], variables, mode]],
				Keys[earlier["Patterns"]]
			],
			If[ earlier["Condition"] === None,
				HoldComplete[True],
				modeledCondition[ReplaceAll[earlier["Condition"], renamingRules[earlier, clause]], variables, mode]
			]
		]
	},
	Which[
		MemberQ[parts, None | HoldComplete[False]],
			{},

		DeleteCases[parts, HoldComplete[True]] === {},
			{HoldComplete[False]},

		True,
			hypothesesOf[
				Replace[Flatten[HoldComplete @@ DeleteCases[parts, HoldComplete[True]], 1, HoldComplete], {
					HoldComplete[single_] :> HoldComplete[Not[single]],
					HoldComplete[several__] :> HoldComplete[Not[And[several]]]
				}],
				variables,
				mode
			]
	]
]

(* The condition that pattern earlier matched the argument at a position where clause has pattern current, in the
   names of clause: modeled marks a position whose argument the obligations take for a natural number or an integer.
   None where it cannot be stated. *)
matchCondition[earlier_Association, current_Association, modeled_, variables_List, mode_String] := With[
	{integer = modeled || current["Integer"]},
	Which[
		IntegerQ[earlier["Literal"]],
			Which[
				current["Name"] =!= None, modeledCondition[Replace[current["Name"], HoldComplete[name_] :> With[{literal = earlier["Literal"]}, HoldComplete[name == literal]]], variables, mode],
				IntegerQ[current["Literal"]], HoldComplete @@ {current["Literal"] === earlier["Literal"]},
				True, None
			],

		earlier["Integer"] && ! integer,
			None,

		earlier["Test"] === None,
			HoldComplete[True],

		! integer,
			None,

		current["Name"] =!= None,
			modeledCondition[Replace[{earlier["Test"], current["Name"]}, {HoldComplete[test_], HoldComplete[name_]} :> HoldComplete[test[name]]], variables, mode],

		IntegerQ[current["Literal"]],
			HoldComplete @@ {TrueQ[Replace[earlier["Test"], HoldComplete[test_] :> test[current["Literal"]]]]},

		True,
			None
	]
]

(* The names of clause earlier as those of clause: a name at a position where clause has a literal is the literal, and
   one where clause has no name is Missing, which no obligation states *)
renamingRules[earlier_Association, clause_Association] := KeyValueMap[
	Function[{name, position}, With[{current = clause["Patterns"][position]},
		Replace[{name, Which[current["Name"] =!= None, current["Name"], IntegerQ[current["Literal"]], HoldComplete @@ {current["Literal"]}, True, HoldComplete[Missing["Unnamed"]]]},
			{HoldComplete[old_], HoldComplete[new_]} :> (HoldPattern[old] :> new)
		]
	]],
	earlier["Positions"]
]

(* The condition in the form the obligations state it, or None where its reading in mode may differ from Wolfram's:
   no subtraction, and a remainder or quotient only by a positive literal, with the natural numbers. With them 0 <= t
   holds, and 0 < t and t != 0 are 1 <= t, the form of the lemma "remainderLess". *)
modeledCondition[held_HoldComplete, variables_List, mode_String] := Replace[Reap[modeledConditionOf[held, variables, mode], "Divisor"], {
	{condition_HoldComplete, {}} :> condition,
	_ -> None
}]

modeledConditionOf[held_HoldComplete, variables_List, mode_String] := Replace[held, {
	HoldComplete[True] -> HoldComplete[True],
	HoldComplete[False] -> HoldComplete[False],
	HoldComplete[(connective : And | Or)[parts___]] :> Replace[
		Map[Function[part, modeledConditionOf[part, variables, mode]], List @@ (HoldComplete /@ HoldComplete[parts])],
		{
			translated_ /; MemberQ[translated, None] -> None,
			translated_ :> joinedConnective[connective, translated]
		}
	],
	HoldComplete[Not[Equal[a_, b_]]] :> modeledConditionOf[HoldComplete[Unequal[a, b]], variables, mode],
	HoldComplete[Not[Unequal[a_, b_]]] :> modeledConditionOf[HoldComplete[Equal[a, b]], variables, mode],
	HoldComplete[Not[Less[a_, b_]]] :> modeledConditionOf[HoldComplete[LessEqual[b, a]], variables, mode],
	HoldComplete[Not[LessEqual[a_, b_]]] :> modeledConditionOf[HoldComplete[Less[b, a]], variables, mode],
	HoldComplete[Not[Greater[a_, b_]]] :> modeledConditionOf[HoldComplete[LessEqual[a, b]], variables, mode],
	HoldComplete[Not[GreaterEqual[a_, b_]]] :> modeledConditionOf[HoldComplete[Less[a, b]], variables, mode],
	HoldComplete[Not[part_]] :> Replace[modeledConditionOf[HoldComplete[part], variables, mode], {
		HoldComplete[True] -> HoldComplete[False],
		HoldComplete[False] -> HoldComplete[True],
		HoldComplete[condition_] :> HoldComplete[Not[condition]]
	}],
	HoldComplete[Greater[a_, b_]] :> modeledConditionOf[HoldComplete[Less[b, a]], variables, mode],
	HoldComplete[GreaterEqual[a_, b_]] :> modeledConditionOf[HoldComplete[LessEqual[b, a]], variables, mode],
	HoldComplete[SameQ[a_, b_]] :> modeledConditionOf[HoldComplete[Equal[a, b]], variables, mode],
	HoldComplete[UnsameQ[a_, b_]] :> modeledConditionOf[HoldComplete[Unequal[a, b]], variables, mode],
	HoldComplete[(relation : Equal | Unequal | Less | LessEqual)[a_, b_]] :> modeledComparison[
		relation,
		modeledTerm[HoldComplete[a], variables, mode],
		modeledTerm[HoldComplete[b], variables, mode],
		mode
	],
	HoldComplete[Positive[a_]] :> modeledConditionOf[HoldComplete[Less[0, a]], variables, mode],
	HoldComplete[NonNegative[a_]] :> modeledConditionOf[HoldComplete[LessEqual[0, a]], variables, mode],
	HoldComplete[Negative[a_]] :> modeledConditionOf[HoldComplete[Less[a, 0]], variables, mode],
	HoldComplete[NonPositive[a_]] :> modeledConditionOf[HoldComplete[LessEqual[a, 0]], variables, mode],
	HoldComplete[EvenQ[a_]] /; mode === "Naturals" :> modeledConditionOf[HoldComplete[Mod[a, 2] == 0], variables, mode],
	HoldComplete[OddQ[a_]] /; mode === "Naturals" :> modeledConditionOf[HoldComplete[Mod[a, 2] == 1], variables, mode],
	HoldComplete[IntegerQ[a_]] :> Replace[modeledTerm[HoldComplete[a], variables, mode], _HoldComplete -> HoldComplete[True]],
	_ -> None
}]

(* And without its True parts, False if one is; Or without its False parts, True if one is *)
joinedConnective[And, parts_List] := If[ MemberQ[parts, HoldComplete[False]],
	HoldComplete[False],
	Replace[Flatten[HoldComplete @@ DeleteCases[parts, HoldComplete[True]], 1, HoldComplete], {
		HoldComplete[] -> HoldComplete[True],
		HoldComplete[single_] :> HoldComplete[single],
		HoldComplete[terms__] :> HoldComplete[And[terms]]
	}]
]
joinedConnective[Or, parts_List] := If[ MemberQ[parts, HoldComplete[True]],
	HoldComplete[True],
	Replace[Flatten[HoldComplete @@ DeleteCases[parts, HoldComplete[False]], 1, HoldComplete], {
		HoldComplete[] -> HoldComplete[False],
		HoldComplete[single_] :> HoldComplete[single],
		HoldComplete[terms__] :> HoldComplete[Or[terms]]
	}]
]

modeledComparison[_, None, _, _] := None
modeledComparison[_, _, None, _] := None
modeledComparison[relation_, HoldComplete[x_Integer], HoldComplete[y_Integer], _] := HoldComplete @@ {TrueQ[relation[x, y]]}
modeledComparison[relation_, a_HoldComplete, b_HoldComplete, "Naturals"] := Replace[{relation, a, b}, {
	{LessEqual, HoldComplete[0], _} -> HoldComplete[True],
	{Less, _, HoldComplete[0]} -> HoldComplete[False],
	{Less, HoldComplete[0], HoldComplete[t_]} :> HoldComplete[1 <= t],
	{Unequal, HoldComplete[t_], HoldComplete[0]} | {Unequal, HoldComplete[0], HoldComplete[t_]} :> HoldComplete[1 <= t],
	{_, HoldComplete[x_], HoldComplete[y_]} :> HoldComplete[relation[x, y]]
}]
modeledComparison[relation_, HoldComplete[x_], HoldComplete[y_], "Integers"] := HoldComplete[relation[x, y]]

(* The term in the form the obligations state it, or None: integer literals, natural with the natural numbers, the
   variables, sums, products, powers by positive literals and, with the natural numbers, remainders and quotients,
   whose divisor is sown with the tag "Divisor" where it is no positive literal; with the integers, subtraction *)
modeledTerm[held_HoldComplete, variables_List, mode_String] := Replace[held, {
	HoldComplete[literal_Integer] :> If[mode === "Naturals" && literal < 0, None, held],
	HoldComplete[name_Symbol] /; MemberQ[variables, HoldComplete[name]] :> held,
	HoldComplete[(operation : Plus | Times)[parts___]] :> joinedTerm[operation, Map[Function[part, modeledTerm[part, variables, mode]], List @@ (HoldComplete /@ HoldComplete[parts])]],
	HoldComplete[Power[base_, exponent_Integer]] /; exponent >= 1 :> Replace[modeledTerm[HoldComplete[base], variables, mode], HoldComplete[b_] :> HoldComplete[Power[b, exponent]]],
	HoldComplete[(operation : Mod | Quotient)[dividend_, divisor_]] /; mode === "Naturals" :> Replace[
		{modeledTerm[HoldComplete[dividend], variables, mode], modeledTerm[HoldComplete[divisor], variables, mode]},
		{
			{HoldComplete[d_], HoldComplete[s_Integer /; s >= 1]} :> HoldComplete[operation[d, s]],
			{HoldComplete[d_], HoldComplete[s_]} :> (Sow[HoldComplete[s], "Divisor"]; HoldComplete[operation[d, s]]),
			_ -> None
		}
	],
	HoldComplete[(operation : Subtract)[a_, b_]] /; mode === "Integers" :> joinedTerm[operation, {modeledTerm[HoldComplete[a], variables, mode], modeledTerm[HoldComplete[b], variables, mode]}],
	HoldComplete[(operation : Minus)[a_]] /; mode === "Integers" :> joinedTerm[operation, {modeledTerm[HoldComplete[a], variables, mode]}],
	_ -> None
}]

joinedTerm[operation_, parts_List] := If[ MemberQ[parts, None],
	None,
	Replace[Flatten[HoldComplete @@ parts, 1, HoldComplete], {
		HoldComplete[single_] /; MatchQ[operation, Plus | Times] :> HoldComplete[single],
		HoldComplete[terms___] :> HoldComplete[operation[terms]]
	}]
]


(* ::Subsection:: *)
(*Samples and proofs*)


(* An obligation a sample refutes: its hypotheses hold at values of its variables, natural numbers 0 to 6 or integers
   -4 to 4, and its conclusion fails, each evaluated by Wolfram as the definitions are; a sure refutation, since the
   forms agree with Wolfram's, which saves the proof that would fail *)
refutedObligationQ[obligation_Association, mode_String] := AnyTrue[
	sampleAssignments[obligation["Variables"], If[mode === "Naturals", Range[0, 6], Range[-4, 4]]],
	Function[assignment, And[
		AllTrue[obligation["Hypotheses"], Function[hypothesis, evaluatedCondition[hypothesis, assignment] === True]],
		evaluatedCondition[obligation["Conclusion"], assignment] === False
	]]
]

sampleAssignments[variables_List, values_List] := Map[
	Function[tuple, MapThread[Function[{variable, value}, Replace[variable, HoldComplete[name_] :> (HoldPattern[name] -> value)]], {variables, tuple}]],
	If[ Length[values] ^ Length[variables] <= 512,
		Tuples[values, Length[variables]],
		BlockRandom[RandomChoice[values, {256, Length[variables]}], RandomSeeding -> 7]
	]
]

evaluatedCondition[held_HoldComplete, assignment_List] := Replace[ReplaceAll[held, assignment], HoldComplete[condition_] :> Quiet[TimeConstrained[condition, 0.2, $Failed]]]

(* The results of TypeTheoryDetermine on the obligations in turn, each Proved, or $Failed at the first that is not *)
provedObligations[obligations_List, mode_String, environment_] := Module[{results = {}, remaining = obligations, result},
	While[ remaining =!= {} && results =!= $Failed,
		result = provedObligation[First[remaining], mode, environment];
		If[ AssociationQ[result] && result["Status"] === "Proved" && MatchQ[result["Proof"], _TypeTheoryProof],
			AppendTo[results, result];
			remaining = Rest[remaining],

			results = $Failed
		]
	];
	results
]

provedObligation[obligation_Association, mode_String, environment_] := Replace[
	obligationStatement[obligation, If[mode === "Naturals", HoldComplete[NonNegativeIntegers], HoldComplete[Integers]]],
	HoldComplete[statement_] :> Quiet[TypeTheoryDetermine[statement, environment, TimeConstraint -> remainingBudget[budgetScaled[10]], ProgressReporting -> False]]
]

(* ForAll[{Typed[x, domain], ...}, Implies[hypotheses, conclusion]], held *)
obligationStatement[obligation_Association, HoldComplete[domain_]] := With[
	{
		binders = Flatten[HoldComplete @@ Map[Function[variable, Replace[variable, HoldComplete[name_] :> HoldComplete[Typed[name, domain]]]], obligation["Variables"]], 1, HoldComplete],
		body = Replace[{Flatten[HoldComplete @@ obligation["Hypotheses"], 1, HoldComplete], obligation["Conclusion"]}, {
			{HoldComplete[], conclusion_} :> conclusion,
			{HoldComplete[hypothesis_], HoldComplete[conclusion_]} :> HoldComplete[Implies[hypothesis, conclusion]],
			{HoldComplete[hypotheses__], HoldComplete[conclusion_]} :> HoldComplete[Implies[And[hypotheses], conclusion]]
		}]
	},
	Replace[{binders, body}, {
		{HoldComplete[], statement_} :> statement,
		{HoldComplete[bound__], HoldComplete[statement_]} :> HoldComplete[ForAll[{bound}, statement]]
	}]
]
