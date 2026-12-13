(* ::Package:: *)

(* Tests for Elaboration/WolframRules.wl: the rules of a symbol as a definition of type Expressions -> Option[Expressions]
   in the prelude, translated from their patterns. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

(* the rules of a symbol, in the environment of expressions; atoms are data, so nothing else is declared *)
rulesEnvironment[rules_List] := TypeTheoryEnvironment[rules]

(* the rules compute in the kernel: f[x_, y_, z___] rewrites f[a, b] to {a, b}, by the lengths, the parts, the sequence
   and the heads it compares, and leaves f[a] as it is *)
VerificationTest[
	Block[{listed},
		listed[x_, y_, z___] := {x, y, z};
		With[{environment = rulesEnvironment[TypeTheoryFormalize[listed, "Meaning" -> "Rules"]]},
			{
				TypeTheoryType["DownValues[listed]", environment],
				DefinitionallyEqualQ[TypeTheoryTerm["DownValues[listed]"[Unevaluated[listed[a, b]]], environment], TypeTheoryTerm["some"[Unevaluated[{a, b}]], environment]],
				DefinitionallyEqualQ[TypeTheoryTerm["DownValues[listed]"[Unevaluated[listed[a]]], environment], TypeTheoryTerm[Typed["none", Option[Expressions]], environment]]
			}
		]
	],
	{TypeTheoryTerm[Expressions -> Option[Expressions], _], True, True},
	SameTest -> MatchQ,
	TestID -> "The-rules-of-a-symbol-rewrite-an-expression-and-leave-one-no-rule-matches"
]

(* the first rule that matches is the one that applies, in the order the Wolfram Language tries them *)
VerificationTest[
	Block[{first, other},
		first[x_, y_] := x;
		first[x_, ___] := other;
		With[{environment = rulesEnvironment[TypeTheoryFormalize[first, "Meaning" -> "Rules"]]},
			{
				DefinitionallyEqualQ[TypeTheoryTerm["DownValues[first]"[Unevaluated[first[a, b]]], environment], TypeTheoryTerm[Typed["some"[a], Option[Expressions]], environment]],
				DefinitionallyEqualQ[TypeTheoryTerm["DownValues[first]"[Unevaluated[first[a, b, a]]], environment], TypeTheoryTerm[Typed["some"[other], Option[Expressions]], environment]]
			}
		]
	],
	{True, True},
	TestID -> "The-first-rule-that-matches-applies"
]

(* heads, literals, repeated names, alternatives, exceptions and conditions translate, to tests the Wolfram Language
   computes, and check *)
VerificationTest[
	Block[{headed, listHead, literal, repeated, either, except, tested, conditioned, last},
		headed[x_Integer, y_] := x + y;
		listHead[{a_, b___}] := g[a, b];
		literal[x_, 0] := x;
		literal[x_, "s"] := -1;
		repeated[h_[x_, x_]] := h;
		either[x : (_Integer | _Real)] := x;
		except[Except[0, x_]] := x;
		tested[x_?EvenQ] := x;
		conditioned[x_] := x^2 /; x < 3;
		last[x___, y_] := y;
		If[ PacletFind["Wolfram/KernelCompiler"] === {},
			True,
			Map[
				Function[held, Replace[held, HoldComplete[symbol_] :> With[{rules = TypeTheoryFormalize[symbol, "Meaning" -> "Rules"]},
					ListQ[rules] && Head[TypeTheoryEnvironment[rules]] === TypeTheoryEnvironment
				]]],
				HoldComplete /@ Unevaluated[{headed, listHead, literal, repeated, either, except, tested, conditioned, last}]
			] === ConstantArray[True, 9]
		]
	],
	True,
	TestID -> "Heads-literals-repeated-names-alternatives-and-conditions-translate"
]

(* A symbol's rewrite matches the outer head, including when both expressions have no arguments.
   A pattern named for the entire expression binds it once, independently of its arity. *)
VerificationTest[
	Block[{pairItem, unitTag, containerHead, other},
		pairItem[x_, y_] := x;
		unitTag[] := 1;
		entry_containerHead := Hold[entry];
		With[{environment = rulesEnvironment[Join[
			TypeTheoryFormalize[pairItem, "Meaning" -> "Rules"],
			TypeTheoryFormalize[unitTag, "Meaning" -> "Rules"],
			TypeTheoryFormalize[containerHead, "Meaning" -> "Rules"]
		]]},
			With[{none = TypeTheoryTerm[Typed["none", Option[Expressions]], environment]},
				DefinitionallyEqualQ[TypeTheoryTerm["DownValues[pairItem]"[Unevaluated[pairItem[a, b]]], environment], TypeTheoryTerm[Typed["some"[a], Option[Expressions]], environment]] &&
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[pairItem]"[Unevaluated[other[a, b]]], environment], none] &&
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[unitTag]"[Unevaluated[other[]]], environment], none] &&
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[containerHead]"[Unevaluated[containerHead[a]]], environment],
						TypeTheoryTerm["some"[Unevaluated[Hold[containerHead[a]]]], environment]]
			]
		]
	],
	True,
	TestID -> "Rules-reject-a-different-head-and-bind-a-pattern-for-the-whole-expression"
]

(* A property call matches the whole head, including its arguments, and the property.
   A symbol with both kinds of rules keeps its ordinary DownValues reading. *)
VerificationTest[
	Block[{polygon, otherShape, mixed, points, field, plain},
		polygon[points_List]["Vertices"] := points;
		polygon[points_List]["Pair", field_] := {points, field};
		mixed[0] := plain;
		mixed[points_List]["Vertices"] := points;
		With[{environment = rulesEnvironment[Join[
			TypeTheoryFormalize[polygon, "Meaning" -> "Rules"],
			TypeTheoryFormalize[mixed, "Meaning" -> "Rules"]
		]]},
			With[{none = TypeTheoryTerm[Typed["none", Option[Expressions]], environment]},
				And[
					DefinitionallyEqualQ[TypeTheoryTerm["SubValues[polygon]"[Unevaluated[polygon[{a, b}]["Vertices"]]], environment],
						TypeTheoryTerm["some"[Unevaluated[{a, b}]], environment]],
					DefinitionallyEqualQ[TypeTheoryTerm["SubValues[polygon]"[Unevaluated[polygon[{a}]["Pair", b]]], environment],
						TypeTheoryTerm["some"[Unevaluated[{{a}, b}]], environment]],
					DefinitionallyEqualQ[TypeTheoryTerm["SubValues[polygon]"[Unevaluated[otherShape[{a}]["Vertices"]]], environment], none],
					DefinitionallyEqualQ[TypeTheoryTerm["SubValues[polygon]"[Unevaluated[polygon[a]["Vertices"]]], environment], none],
					DefinitionallyEqualQ[TypeTheoryTerm["SubValues[polygon]"[Unevaluated[polygon[{a}]["Area"]]], environment], none],
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[mixed]"[Unevaluated[mixed[0]]], environment],
						TypeTheoryTerm["some"[Unevaluated[plain]], environment]]
				]
			]
		]
	],
	True,
	TestID -> "Property-rules-match-the-head-of-a-call-and-ordinary-rules-keep-precedence"
]

(* The same guard can go on either side of SetDelayed. Keep the head fixed so the three match terms
   agree, including the test of the expression's head. *)
VerificationTest[
	Block[{guardedPattern, left, right, held},
		guardedPattern[n_Integer, b_Integer] /; n >= 1 && b >= 2 := IntegerLength[n, b];
		left = TypeTheoryFormalize[guardedPattern, "Meaning" -> "Rules"];
		Clear[guardedPattern];
		guardedPattern[n_Integer, b_Integer] := IntegerLength[n, b] /; n >= 1 && b >= 2;
		right = TypeTheoryFormalize[guardedPattern, "Meaning" -> "Rules"];
		Clear[guardedPattern];
		HoldPattern[guardedPattern[n_Integer, b_Integer]] /; n >= 1 && b >= 2 := IntegerLength[n, b];
		held = TypeTheoryFormalize[guardedPattern, "Meaning" -> "Rules"];
		left === right === held && MatchQ[left, {___, _TypeTheoryDefinition}] && ! FreeQ[left, ExpressionEvaluate]
	],
	True,
	TestID -> "A-condition-on-the-whole-call-tests-the-bound-arguments"
]

(* A test of every element has the same reading as a repeated tested blank. The evaluator is
   needed for a nonempty test, but the kernel alone knows whether an empty sequence matches. *)
VerificationTest[
	Block[{numericEntries, tested, repeated, allowEmpty, read},
		numericEntries[x : {__?NumericQ}] := x;
		tested = TypeTheoryFormalize[numericEntries, "Meaning" -> "Rules"];
		Clear[numericEntries];
		numericEntries[x : {(_?NumericQ) ..}] := x;
		repeated = TypeTheoryFormalize[numericEntries, "Meaning" -> "Rules"];
		allowEmpty[x___Integer?EvenQ] := {x};
		read = rulesEnvironment[Join[tested, TypeTheoryFormalize[allowEmpty, "Meaning" -> "Rules"]]];
		MatchQ[tested, {___, _TypeTheoryDefinition}] && tested === repeated && ! FreeQ[tested, ExpressionEvaluate] &&
			DefinitionallyEqualQ[TypeTheoryTerm["DownValues[numericEntries]"[Unevaluated[numericEntries[{}]]], read],
				TypeTheoryTerm[Typed["none", Option[Expressions]], read]] &&
			DefinitionallyEqualQ[TypeTheoryTerm["DownValues[allowEmpty]"[Unevaluated[allowEmpty[]]], read],
				TypeTheoryTerm["some"[Unevaluated[{}]], read]]
	],
	True,
	TestID -> "PatternTest-matches-every-member-of-a-sequence-and-preserves-the-minimum-length"
]

(* a pattern inside an association, an atom, an environment without matches, as the constructive one, and another meaning
   are Failures; a search translates *)
VerificationTest[
	Block[{searched, keyed},
		searched[x__, y__] := {x};
		keyed[KeyValuePattern["a" -> x_]] := x;
		{
			MatchQ[TypeTheoryFormalize[searched, "Meaning" -> "Rules"], {___, _TypeTheoryDefinition}],
			First[TypeTheoryFormalize[keyed, "Meaning" -> "Rules"]],
			First[TypeTheoryFormalize[searched, TypeTheoryEnvironment["Constructive"], "Meaning" -> "Rules"]],
			First[TypeTheoryFormalize[searched, "Meaning" -> "Everything"]]
		}
	],
	{True, "Untranslatable", "RulesEnvironment", "InvalidOption"},
	TestID -> "A-search-translates-and-an-association-another-environment-and-another-meaning-are-Failures"
]

(* A well formed rule can still be rejected by the target environment. *)
VerificationTest[
	Block[{listed, environment, failure},
		listed[x_] := {x};
		environment = rulesEnvironment[TypeTheoryFormalize[listed, "Meaning" -> "Rules"]];
		failure = TypeTheoryFormalize[listed, environment, "Meaning" -> "Rules"];
		{First[failure], First[failure["Cause"]], StringContainsQ[failure["Message"], "DownValues[listed]"]}
	],
	{"Unformalizable", "AlreadyDeclared", True},
	TestID -> "Rejected-rules-retain-the-cause-of-the-failed-declaration"
]

(* the declarations TypeTheoryFormalize gives show in the environment they were made for: the constants of matches and
   Expressions are bold, with their types on mouseover *)
VerificationTest[
	Block[{listed, WolframInstitute`TypeTheory`PackageScope`$displayTooltips = True},
		listed[x_, y_] := {y, x};
		With[{boxes = ToBoxes[Last[TypeTheoryFormalize[listed, "Meaning" -> "Rules"]]]},
			{
				MemberQ[Cases[boxes, StyleBox[name_String, ___, Bold, ___] :> name, Infinity], "MatchFirst"],
				! FreeQ[boxes, TooltipBox[StyleBox["Expressions", ___], _]]
			}
		]
	],
	{True, True},
	TestID -> "Formalized-declarations-show-in-their-environment"
]

(* The pattern binds a sequence of arguments. An Apply on the right is
   syntax, even with a literal list and even when it occurs inside Hold. *)
VerificationTest[
	Block[{assemble, spread, arrange, twice, pieces, tries = 0, tag, collected, a, b, c},
		pieces[x_] := (++tries; {x, x});
		assemble[x_, rest___] := collected[Sequence @@ pieces[x], rest];
		spread[x_] := Hold[x, Sequence @@ x];
		arrange[x_] := tag[Unevaluated @@ x];
		twice[x_] := collected[Sequence @@ {x, x}];
		With[{environment = rulesEnvironment[Join[
			TypeTheoryFormalize[assemble, "Meaning" -> "Rules"], TypeTheoryFormalize[spread, "Meaning" -> "Rules"],
			TypeTheoryFormalize[arrange, "Meaning" -> "Rules"], TypeTheoryFormalize[twice, "Meaning" -> "Rules"]
		]]},
			Block[{$TypeTheoryEnvironment = environment},
				{
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[assemble]"[Unevaluated[assemble[a, b, c]]]],
						TypeTheoryTerm["some"[Construct[Unevaluated[collected],
							Construct[Unevaluated[Apply], Unevaluated[Sequence], Unevaluated[pieces[a]]], Unevaluated[b], Unevaluated[c]]]]],
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[assemble]"[Unevaluated[assemble[a]]]],
						TypeTheoryTerm["some"[Construct[Unevaluated[collected],
							Construct[Unevaluated[Apply], Unevaluated[Sequence], Unevaluated[pieces[a]]]]]]],
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[spread]"[Unevaluated[spread[a]]]],
						TypeTheoryTerm["some"[Construct[Unevaluated[Hold], Unevaluated[a],
							Construct[Unevaluated[Apply], Unevaluated[Sequence], Unevaluated[a]]]]]],
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[arrange]"[Unevaluated[arrange[a]]]],
						TypeTheoryTerm["some"[Construct[Unevaluated[tag],
							Construct[Unevaluated[Apply], Unevaluated[Unevaluated], Unevaluated[a]]]]]],
					DefinitionallyEqualQ[TypeTheoryTerm["DownValues[twice]"[Unevaluated[twice[a]]]],
						TypeTheoryTerm["some"[Unevaluated[collected[a, a]]]]],
					tries
				}
			]
		]
	],
	{True, True, True, True, False, 0},
	TestID -> "Quoted-Apply-preserves-the-call-and-only-pattern-sequences-are-spliced"
]

(* A symbol's own delayed rule is quoted, including its side effect.
   An upvalue matches the entire call, including the surrounding head. *)
VerificationTest[
	Block[{delayed, hits = 0, tagged, combine, other, red, mixed},
		delayed := (++hits; red[3]);
		tagged /: combine[tagged, x_] := red[x];
		mixed /: combine[mixed, x_] := red[x];
		mixed[x_] := red[x];
		With[{
			own = TypeTheoryFormalize[delayed, "Meaning" -> "Rules"],
			up = TypeTheoryFormalize[tagged, "Meaning" -> "Rules"],
			both = TypeTheoryFormalize[mixed, "Meaning" -> "Rules"]
		},
			MatchQ[own, {TypeTheoryDefinition["OwnValues[delayed]", _]}] &&
			MatchQ[up, {TypeTheoryDefinition["UpValues[tagged]", _]}] &&
			MatchQ[both, {TypeTheoryDefinition["DownValues[mixed]", _]}] &&
			FreeQ[{own, up, both}, ExpressionEvaluate | _TypeTheoryAxiom] &&
			With[{environment = rulesEnvironment[Join[own, up, both]]},
				TypeTheoryProof[
					"OwnValues[delayed]"[Unevaluated[delayed]] == "some"[Unevaluated[(++hits; red[3])]],
					environment, {"Reflexivity"}
				]["Goals"] === {} &&
				TypeTheoryProof[
					"UpValues[tagged]"[Unevaluated[combine[tagged, 2]]] == "some"[Unevaluated[red[2]]],
					environment, {"Reflexivity"}
				]["Goals"] === {} &&
				TypeTheoryProof[
					"UpValues[tagged]"[Unevaluated[other[tagged, 2]]] == Typed["none", Option[Expressions]],
					environment, {"Reflexivity"}
				]["Goals"] === {} &&
				TypeTheoryProof[
					"DownValues[mixed]"[Unevaluated[combine[mixed, 2]]] == Typed["none", Option[Expressions]],
					environment, {"Reflexivity"}
				]["Goals"] === {} && hits === 0
			]
		]
	],
	True,
	TestID -> "OwnValues-and-UpValues-supply-held-rules-when-a-symbol-has-no-call-rules"
]

(* Test the integer constructors, including zero and the negative integer
   whose stored magnitude is zero. Keep the evaluator for any other test. *)
VerificationTest[
	Block[{aboveZero, atLeastZero, belowZero, atMostZero, unrestricted, guarded, customSign, hits = 0},
		aboveZero[n_Integer?Positive] := n;
		atLeastZero[n_Integer?NonNegative] := n;
		belowZero[n_Integer?Negative] := n;
		atMostZero[n_Integer?NonPositive] := n;
		unrestricted[n_?Positive] := n;
		customSign[n_] := (hits++; Positive[n]);
		guarded[n_Integer?customSign] := n;
		With[{declarations = Join[
			TypeTheoryFormalize[aboveZero, "Meaning" -> "Rules"], TypeTheoryFormalize[atLeastZero, "Meaning" -> "Rules"],
			TypeTheoryFormalize[belowZero, "Meaning" -> "Rules"], TypeTheoryFormalize[atMostZero, "Meaning" -> "Rules"]
		]},
			MatchQ[declarations, {__TypeTheoryDefinition}] && FreeQ[declarations, ExpressionEvaluate] &&
			! FreeQ[TypeTheoryFormalize[unrestricted, "Meaning" -> "Rules"], ExpressionEvaluate] &&
			! FreeQ[TypeTheoryFormalize[guarded, "Meaning" -> "Rules"], ExpressionEvaluate] &&
			Block[{$TypeTheoryEnvironment = rulesEnvironment[declarations]},
				With[{miss = TypeTheoryTerm[Typed["none", Option[Expressions]]]},
					And[
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[aboveZero]"[Unevaluated[aboveZero[1]]]], TypeTheoryTerm["some"[Unevaluated[1]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[aboveZero]"[Unevaluated[aboveZero[0]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[aboveZero]"[Unevaluated[aboveZero[-1]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[atLeastZero]"[Unevaluated[atLeastZero[0]]]], TypeTheoryTerm["some"[Unevaluated[0]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[atLeastZero]"[Unevaluated[atLeastZero[-1]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[belowZero]"[Unevaluated[belowZero[-1]]]], TypeTheoryTerm["some"[Unevaluated[-1]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[belowZero]"[Unevaluated[belowZero[0]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[atMostZero]"[Unevaluated[atMostZero[0]]]], TypeTheoryTerm["some"[Unevaluated[0]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[atMostZero]"[Unevaluated[atMostZero[-1]]]], TypeTheoryTerm["some"[Unevaluated[-1]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[atMostZero]"[Unevaluated[atMostZero[1]]]], miss],
						hits === 0
					]
				]
			]
		]
	],
	True,
	TestID -> "Sign-tests-on-integer-blanks-compute-on-the-two-integer-constructors"
]

VerificationTest[
	Block[{positiveRun, allowEmpty, arbitrary, mark},
		positiveRun[n__Integer?Positive] := mark[n];
		allowEmpty[n___Integer?NonNegative] := mark[n];
		arbitrary[n__?Positive] := mark[n];
		With[{declarations = Join[
			TypeTheoryFormalize[positiveRun, "Meaning" -> "Rules"], TypeTheoryFormalize[allowEmpty, "Meaning" -> "Rules"]
		]},
			FreeQ[declarations, ExpressionEvaluate] &&
			! FreeQ[TypeTheoryFormalize[arbitrary, "Meaning" -> "Rules"], ExpressionEvaluate] &&
			Block[{$TypeTheoryEnvironment = rulesEnvironment[declarations]},
				With[{miss = TypeTheoryTerm[Typed["none", Option[Expressions]]]},
					And[
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[positiveRun]"[Unevaluated[positiveRun[1, 2]]]], TypeTheoryTerm["some"[Unevaluated[mark[1, 2]]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[positiveRun]"[Unevaluated[positiveRun[1, 0]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[positiveRun]"[Unevaluated[positiveRun["2"]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[positiveRun]"[Unevaluated[positiveRun[]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[allowEmpty]"[Unevaluated[allowEmpty[]]]], TypeTheoryTerm["some"[Unevaluated[mark[]]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[allowEmpty]"[Unevaluated[allowEmpty[0, 3]]]], TypeTheoryTerm["some"[Unevaluated[mark[0, 3]]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[allowEmpty]"[Unevaluated[allowEmpty[1, -2]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm[Replace[mark[-2], mark[n_Integer?Negative] :> n]], TypeTheoryTerm[Unevaluated[-2]]]
					]
				]
			]
		]
	],
	True,
	TestID -> "A-sign-test-on-an-integer-sequence-checks-every-member-and-keeps-the-minimum-length"
]

(* The magnitude of a negative expression atom is one more than its
   stored index. These tests decide the magnitude only on integer blanks
   and only with the corresponding decisions in the environment. *)
VerificationTest[
	Block[{primeEntry, primePowerEntry, evenEntry, oddEntry, primeSequence, untypedPrime, $TypeTheoryEnvironment},
		primeEntry[n_Integer?PrimeQ] := n;
		primePowerEntry[n_Integer?PrimePowerQ] := n;
		evenEntry[n_Integer?EvenQ] := n;
		oddEntry[n_Integer?OddQ] := n;
		primeSequence[values__Integer?PrimeQ] := {values};
		untypedPrime[n_?PrimeQ] := n;
		SetTypeTheoryEnvironment["NumberTheory"];
		With[{declarations = Join[
			TypeTheoryFormalize[primeEntry, "Meaning" -> "Rules"],
			TypeTheoryFormalize[primePowerEntry, "Meaning" -> "Rules"],
			TypeTheoryFormalize[evenEntry, "Meaning" -> "Rules"],
			TypeTheoryFormalize[oddEntry, "Meaning" -> "Rules"],
			TypeTheoryFormalize[primeSequence, "Meaning" -> "Rules"]
		]},
			MatchQ[declarations, {__TypeTheoryDefinition}] && FreeQ[declarations, ExpressionEvaluate] &&
			! FreeQ[TypeTheoryFormalize[primeEntry, "Prelude", "Meaning" -> "Rules"], ExpressionEvaluate] &&
			! FreeQ[TypeTheoryFormalize[primeSequence, "Prelude", "Meaning" -> "Rules"], ExpressionEvaluate] &&
			! FreeQ[TypeTheoryFormalize[untypedPrime, "Meaning" -> "Rules"], ExpressionEvaluate] &&
			With[{read = SetTypeTheoryEnvironment[declarations]},
				Head[read] === TypeTheoryEnvironment && With[{miss = TypeTheoryTerm[Typed["none", Option[Expressions]]]},
					And[
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primeEntry]"[Unevaluated[primeEntry[-3]]]], TypeTheoryTerm["some"[Unevaluated[-3]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primeEntry]"[Unevaluated[primeEntry[4]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primePowerEntry]"[Unevaluated[primePowerEntry[-9]]]], TypeTheoryTerm["some"[Unevaluated[-9]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primePowerEntry]"[Unevaluated[primePowerEntry[1]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[evenEntry]"[Unevaluated[evenEntry[0]]]], TypeTheoryTerm["some"[Unevaluated[0]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[evenEntry]"[Unevaluated[evenEntry[-1]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[oddEntry]"[Unevaluated[oddEntry[-1]]]], TypeTheoryTerm["some"[Unevaluated[-1]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[oddEntry]"[Unevaluated[oddEntry[-2]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primeSequence]"[Unevaluated[primeSequence[2, -3, 5]]]], TypeTheoryTerm["some"[Unevaluated[{2, -3, 5}]]]],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primeSequence]"[Unevaluated[primeSequence[2, 4]]]], miss],
						DefinitionallyEqualQ[TypeTheoryTerm["DownValues[primeSequence]"[Unevaluated[primeSequence[]]]], miss]
					]
				]
			]
		]
	],
	True,
	TestID -> "Prime-prime-power-and-parity-tests-on-integer-atoms-use-the-decisions-of-NumberTheory"
]
