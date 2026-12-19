(* ::Package:: *)

(* Tests for Elaboration/WolframDefinitions.wl: reading a symbol's definitions through the compiler, or a Failure that
   names how to install it. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

(* with the compiler a Core`Program with a definition for each of the symbol's; without it a Failure whose message
   names the paclet Wolfram/Kernel and ends in how to install it *)
VerificationTest[
	Block[{size},
		size[{}] = 0;
		size[{x_, rest___}] := 1 + size[{rest}];
		Replace[WolframInstitute`TypeTheory`PackageScope`lowerDefinitions[HoldComplete[size]], {
			failure : Failure["KernelCompilerMissing", KeyValuePattern["MessageParameters" -> {_, install_String}]] :>
				StringContainsQ[failure["Message"], "the paclet Wolfram/Kernel 0.1."] && install =!= "" && StringEndsQ[failure["Message"], install],
			program_ :> Length[Catenate[Values[First[program]]]] >= 2
		}]
	],
	True,
	TestID -> "Definitions-are-lowered-by-the-compiler-or-its-install-is-named"
]

(* the tests of this file that need the compiler ask kernelCompilerInstalledQ, which holds for either name of the
   paclet, the current one and the one it had before, so they run where only one of the two is installed *)
VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
	PacletFind["Wolfram/Kernel"] =!= {} || PacletFind["Wolfram/KernelCompiler"] =!= {},
	TestID -> "The-compiler-is-installed-under-either-name-of-its-paclet"
]

(* the compiler is loaded from one paclet, Wolfram/Kernel where both are installed in a version of 0.1: its functions
   are in that paclet's context, and the definitions of the program read, taken out of it as a reader takes them, have
   no form left in the Core or Match context of either paclet, each being coreForm[name]; without a paclet nothing is
   loaded *)
VerificationTest[
	Block[{successor},
		successor[x_Integer] := x + 1;
		With[
			{
				program = WolframInstitute`TypeTheory`PackageScope`lowerDefinitions[HoldComplete[successor]],
				supportedQ = Function[name, AnyTrue[PacletFind[name], Function[paclet, StringStartsQ[paclet["Version"], "0.1."]]]]
			},
			MatchQ[
				{
					WolframInstitute`TypeTheory`PackageScope`kernelCompilerPaclet[],
					Replace[WolframInstitute`TypeTheory`PackageScope`kernelCompilerSymbol["ToCore"], {None -> None, toCore_Symbol :> Context[toCore]}],
					FailureQ[program],
					Count[
						If[FailureQ[program], {}, Values[First[program]]],
						form_Symbol /; MemberQ[{"Wolfram`Kernel`Core`", "Wolfram`Kernel`Match`", "Wolfram`KernelCompiler`Core`", "Wolfram`KernelCompiler`Match`"}, Context[form]],
						{0, Infinity},
						Heads -> True
					]
				},
				Which[
					supportedQ["Wolfram/Kernel"], {"Wolfram/Kernel", "Wolfram`Kernel`", False, 0},
					supportedQ["Wolfram/KernelCompiler"], {"Wolfram/KernelCompiler", "Wolfram`KernelCompiler`" | "Compiler`", False, 0},
					True, {None, None, True, 0}
				]
			]
		]
	],
	True,
	TestID -> "The-compiler-is-loaded-from-one-paclet-the-current-name-first"
]

(* with the compiler: a definition that translates is typed by elaboration, the symbols it calls formalized first and
   the built-ins it calls declared by their signatures, the string functions over Strings and each string literal the
   string of its character codes; one that does not, as one of Style, is an axiom Wolfram computes, of the type
   "Type" gives or over Expressions, whose annotation says why. Without it, an axiom of the type "Type" gives. *)
VerificationTest[
	Block[{$TypeTheoryEnvironment = TypeTheoryEnvironment["Rationals"], square, next, simplified, styled, reversed, greeting},
		square[x_Integer] := x^2 + 1;
		next[x_Integer] := square[x] + 1;
		simplified[x_Integer] := Simplify[x + 1];
		styled[x_] := Style[x, Bold];
		reversed[s_] := StringReverse[s];
		greeting[s_] := StringJoin["Hello, ", s];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			MatchQ[
				TypeTheoryFormalize[styled, "Type" -> Integers -> Integers],
				{TypeTheoryAxiom[styled, Integers -> Integers, "Implementation" -> styled, "Annotation" -> KeyValuePattern["NotRead" -> "Lowering"]]}
			],
			{
				TypeTheoryFormalize[square] === {TypeTheoryDefinition[square, Function[{Typed[x, Integers]}, x^2 + 1]]},
				First[TypeTheoryType[TypeTheoryTerm[next, TypeTheoryEnvironment[$TypeTheoryEnvironment, TypeTheoryFormalize[next]]]]] === (Integers -> Integers),
				TypeTheoryFormalize[simplified][[All, 1]] === {Simplify, simplified},
				MatchQ[
					Last[TypeTheoryFormalize[styled]],
					TypeTheoryAxiom[styled, Expressions -> Expressions, "Implementation" -> styled, "Annotation" -> KeyValuePattern[{"NotRead" -> "Form", "Message" -> _?(StringContainsQ["Bold"])}]]
				],
				Last[TypeTheoryFormalize[reversed]] === TypeTheoryDefinition[reversed, Function[{s}, StringReverse[s]]],
				MatchQ[
					TypeTheoryFormalize[styled, "Type" -> Integers -> Integers],
					{TypeTheoryAxiom[styled, Integers -> Integers, "Implementation" -> styled, "Annotation" -> KeyValuePattern["NotRead" -> "Form"]]}
				],
				MatchQ[Last[TypeTheoryFormalize[greeting]], HoldPattern[TypeTheoryDefinition[greeting, Function[{s}, StringJoin["string"[{72, 101, 108, 108, 111, 44, 32}], s]]]]],
				First[TypeTheoryType[TypeTheoryTerm[greeting, TypeTheoryEnvironment[$TypeTheoryEnvironment, TypeTheoryFormalize[greeting]]]]] === (Strings -> Strings)
			} === {True, True, True, True, True, True, True, True}
		]
	],
	True,
	TestID -> "A-symbol-is-formalized-as-a-definition-where-it-translates-and-as-an-axiom-Wolfram-computes-otherwise"
]

(* reading definitions leaves the context path as it was, so the compiler's names shadow none of TypeTheory's *)
VerificationTest[
	With[{path = $ContextPath},
		Block[{shadowed}, shadowed[x_] := x; WolframInstitute`TypeTheory`PackageScope`lowerDefinitions[HoldComplete[shadowed]]];
		{$ContextPath === path, Context[TypeTheoryCheck]}
	],
	{True, "WolframInstitute`TypeTheory`"},
	TestID -> "Reading-definitions-puts-nothing-on-the-context-path"
]

(* A rule can bind the whole expression. It has DownValues even though it has no fixed call
   pattern from which the mathematical reader could infer an arity. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{container, accessor, missing, environment = TypeTheoryEnvironment["Prelude"]},
			entry_container /; Length[Unevaluated[entry]] > 0 := Hold[entry];
			accessor[data_]["Field"] := data;
			With[{bound = TypeTheoryFormalize[container, environment], nested = TypeTheoryFormalize[accessor, environment],
				absent = TypeTheoryFormalize[missing, environment]},
				MatchQ[bound, Failure["Unformalizable", _]] && StringContainsQ[bound["Message"], "DownValues"] &&
					MatchQ[nested, Failure["Unformalizable", _]] && StringContainsQ[nested["Message"], "SubValues"] &&
					MatchQ[absent, Failure["Unformalizable", _]] && StringContainsQ[absent["Message"], "has no definitions"]
			]
		]
	],
	True,
	TestID -> "Missing-compiler-entries-distinguish-whole-expression-rules-from-missing-definitions"
]

(* A predicate may be decided by the shape of an unevaluated expression.
   Its patterns must give True and its last clause must give False. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{cell, cellQ, heldTest, guardedQ, partialQ, attempts = 0, prelude = TypeTheoryEnvironment["Prelude"]},
			cellQ[cell[_Integer, _]] := True;
			cellQ[cell[0]] := True;
			cellQ[___] := False;
			heldTest[x_] := (attempts++; True);
			guardedQ[cell[x_?heldTest]] := True;
			guardedQ[___] := False;
			partialQ[cell[_String]] := True;
			With[{declarations = TypeTheoryFormalize[cellQ, prelude]},
				MatchQ[declarations, {_TypeTheoryDefinition}] && FreeQ[declarations, ExpressionEvaluate] &&
					MatchQ[TypeTheoryFormalize[cellQ, prelude, "Arity" -> 1], {_TypeTheoryDefinition}] &&
					FailureQ[TypeTheoryFormalize[cellQ, prelude, "Arity" -> 2]] &&
					! MatchQ[TypeTheoryFormalize[guardedQ, prelude], {_TypeTheoryDefinition}] && attempts === 0 &&
					! MatchQ[TypeTheoryFormalize[partialQ, prelude], {_TypeTheoryDefinition}] &&
					With[{environment = TypeTheoryEnvironment[prelude, declarations]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[cellQ[Unevaluated[cell[0]]]], environment],
							TypeTheoryTerm[DecideProposition[cellQ[Unevaluated[cell[1, z]]]], environment],
							TypeTheoryTerm[DecideProposition[! cellQ[Unevaluated[cell["a", z]]]], environment],
							TypeTheoryTerm[DecideProposition[! cellQ[Unevaluated[other[1, z]]]], environment],
							TypeTheoryTerm[DecideProposition[! cellQ[Unevaluated[cell[]]]], environment]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "Total-structural-predicates-recognize-held-expressions-without-running-pattern-tests"
]

(* A sequence within a list is a single argument. Its type includes the empty list only for ___.
   The helper for the weight is inferred from its body, just as when called through another symbol. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{nonzeroCount, weight, appendWords, countItems, stringIdentity, nonempty, prefix, integers = TypeTheoryEnvironment["Integers"]},
			nonzeroCount[v_] := Total[Unitize[v]];
			weight[word : {___Integer}] := nonzeroCount[word];
			appendWords[v : {___Integer}, w : {___Integer}] := Join[v, w];
			countItems[v_List] := Length[v];
			stringIdentity[s_String] := s;
			nonempty[v : {__Integer}] := Length[v];
			prefix[{first_Integer, rest___Integer}] := first;
			With[{declarations = Join[
				TypeTheoryFormalize[weight, integers], TypeTheoryFormalize[appendWords, integers],
				TypeTheoryFormalize[countItems, integers], TypeTheoryFormalize[stringIdentity, integers]
			]},
				MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {5}]}] &&
					MatchQ[TypeTheoryFormalize[nonempty, integers], {_TypeTheoryDefinition}] &&
					MatchQ[TypeTheoryFormalize[prefix, integers], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[integers, declarations]},
						First[TypeTheoryType[TypeTheoryTerm[weight, read]]] === ({Integers} -> NonNegativeIntegers) &&
							First[TypeTheoryType[TypeTheoryTerm[countItems, read]]] === ({Expressions} -> NonNegativeIntegers) &&
							First[TypeTheoryType[TypeTheoryTerm[stringIdentity, read]]] === (Strings -> Strings) &&
							First[NormalForm[TypeTheoryTerm[weight[{}], read]]] === 0 &&
							First[NormalForm[TypeTheoryTerm[weight[{-3, 0, 0, 7}], read]]] === 2 &&
							First[NormalForm[TypeTheoryTerm[weight[appendWords[{0, -1}, {2, 1}]], read]]] === 3 &&
							FailureQ[TypeTheoryType[TypeTheoryTerm[weight[{1, "two"}], read]]]
					]
			]
		]
	],
	True,
	TestID -> "String-and-list-patterns-and-nonzero-counts-have-computing-definitions"
]

(* A nonzero count does not give an unrestricted argument an
   integer list type. The caller or a supplied type may do so. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{count, unknown, scalar, other, base = TypeTheoryEnvironment["Integers"]},
			count[items_] := Total[Unitize[items]];
			unknown[items_] := count[items];
			scalar[n_Integer] := count[n];
			other[items : {___Integer}, value_] := count[value];
			With[{declarations = TypeTheoryFormalize[count, base, "Type" -> {Integers} -> Naturals]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				AllTrue[{count, unknown, scalar, other}, Function[symbol, ! MatchQ[TypeTheoryFormalize[symbol, base], {__TypeTheoryDefinition}]]] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[count[{}] == 0 && count[{-2, 0, 7}] == 2, read, {"Decide"}]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Counting-nonzero-entries-needs-an-integer-list-domain"
]

(* A minimum or maximum needs a nonempty argument. Zero in the unreachable empty case
   must not influence the answer for a singleton or for an all-negative list. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{leastEntry, greatestEntry, spread, unrestricted, declarations, integers = TypeTheoryEnvironment["Integers"]},
			leastEntry[v : {__Integer}] := Min[v];
			greatestEntry[v : {__Integer}] := Max[v];
			spread[v : {__Integer}] := Max[v] - Min[v];
			unrestricted[v : {___Integer}] := Max[v];
			declarations = Join[
				TypeTheoryFormalize[leastEntry, integers], TypeTheoryFormalize[greatestEntry, integers],
				TypeTheoryFormalize[spread, integers]
			];
			MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {3}]}] &&
				MatchQ[TypeTheoryFormalize[unrestricted, integers], {___, _TypeTheoryAxiom}] &&
				MatchQ[TypeTheoryFormalize[leastEntry, integers, "Type" -> {Integers} -> Integers], {___, _TypeTheoryAxiom}] &&
				With[{environment = TypeTheoryEnvironment[integers, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[spread[{}], environment]]] &&
						AllTrue[{
							TypeTheoryProof[leastEntry[{5}] == 5, environment, {"Decide"}],
							TypeTheoryProof[greatestEntry[{-4, -2, -5}] == -2, environment, {"Decide"}],
							TypeTheoryProof[spread[{2, -4, 1}] == 6, environment, {"Decide"}]
						}, Function[proof, MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {}]]
				]
		]
	],
	True,
	TestID -> "Minima-and-maxima-of-integer-lists-need-a-nonempty-pattern"
]

(* Only an explicit number type restricts NumericQ. A list with a required first
   member cannot acquire a definition on the empty list from the next clause. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{numberScore, lowerValue, present, declarations, integers = TypeTheoryEnvironment["Integers"]},
			numberScore[x_?NumericQ] := x^2 + 1;
			lowerValue[v : {__?NumericQ}] := Min[v];
			lowerValue[_String] := 0;
			present[v : {___?NumericQ}] := Length[v];
			declarations = Join[
				TypeTheoryFormalize[numberScore, integers, "Type" -> Integers -> Integers],
				TypeTheoryFormalize[lowerValue, integers, "Type" -> Subtype[Function[{Typed[u, {Integers}]}, Length[u] > 0]] -> Integers],
				TypeTheoryFormalize[present, integers, "Type" -> {Integers} -> NonNegativeIntegers]
			];
			MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {3}]}] &&
				MatchQ[TypeTheoryFormalize[lowerValue, integers, "Type" -> {Integers} -> Integers], {___, _TypeTheoryAxiom}] &&
				! MatchQ[TypeTheoryFormalize[numberScore, integers], {__TypeTheoryDefinition}] &&
				With[{environment = TypeTheoryEnvironment[integers, declarations]},
					AllTrue[{
						TypeTheoryProof[numberScore[-3] == 10, environment, {"Decide"}],
						TypeTheoryProof[lowerValue[{2, -3, 5}] == -3, environment, {"Decide"}],
						TypeTheoryProof[present[{}] == 0, environment, {"Decide"}]
					}, Function[proof, MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {}]]
				]
		]
	],
	True,
	TestID -> "A-type-can-restrict-NumericQ-to-exact-numbers-and-preserves-list-bounds"
]

(* Count distinct entries, sum squared differences and take power sums by recursion.
   A zero exponent at a zero entry does not define an integer. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{distinctCount, variation, powers, allPowers, declarations, integers = TypeTheoryEnvironment["Integers"]},
			distinctCount[v : {___Integer}] := Length[DeleteDuplicates[v]];
			variation[v : {___Integer}] := Total[Differences[v]^2];
			powers[k_Integer?Positive, v : {__Integer}] := Total[v^k];
			allPowers[k_Integer?NonNegative, v : {___Integer}] := Total[v^k];
			declarations = Join[
				TypeTheoryFormalize[distinctCount, integers], TypeTheoryFormalize[variation, integers],
				TypeTheoryFormalize[powers, integers]
			];
			MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {3}]}] &&
				MatchQ[TypeTheoryFormalize[allPowers, integers], {___, _TypeTheoryAxiom}] &&
				With[{environment = TypeTheoryEnvironment[integers, declarations]},
					AllTrue[{
						TypeTheoryProof[distinctCount[{}] == 0, environment, {"Decide"}],
						TypeTheoryProof[distinctCount[{-4, 2, -4, -1, 2}] == 3, environment, {"Decide"}],
						TypeTheoryProof[variation[{}] == 0, environment, {"Decide"}],
						TypeTheoryProof[variation[{-5}] == 0, environment, {"Decide"}],
						TypeTheoryProof[variation[{2, -5, -2}] == 58, environment, {"Decide"}],
						TypeTheoryProof[powers[3, {-4, 2, 0}] == -56, environment, {"Decide"}],
						TypeTheoryProof[powers[4, {1, -2}] == 17, environment, {"Decide"}]
					}, Function[proof, MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {}]]
				]
		]
	],
	True,
	TestID -> "Integer-list-aggregates-compute-with-repetitions-signs-and-boundary-lengths"
]

(* The type is the caller's choice of domain. It can supply the exponent of the divisor
   sum or the element type of a list. A broader exponent does not acquire a natural type. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{sums, count, weight, environment = TypeTheoryEnvironment["NumberTheory"]},
			sums[k_, n_Integer?Positive] := Sum[DivisorSigma[k, m], {m, 1, n}];
			weight[word_List] := Total[Unitize[word]];
			count[word_List] := Length[word];
			With[{declarations = Join[
				TypeTheoryFormalize[sums, environment, "Type" -> Naturals -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals],
				TypeTheoryFormalize[weight, environment, "Type" -> {Integers} -> Naturals],
				TypeTheoryFormalize[count, environment, "Type" -> {Integers} -> Naturals]
			]},
				MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {3}]}] &&
					AllTrue[{
						TypeTheoryFormalize[sums, environment],
						TypeTheoryFormalize[sums, environment, "Type" -> Integers -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals],
						TypeTheoryFormalize[count, environment, "Type" -> Integers -> Integers]
					}, MatchQ[{___, _TypeTheoryAxiom}]] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						First[NormalForm[TypeTheoryTerm[sums[0, 6], read]]] === 14 &&
							First[NormalForm[TypeTheoryTerm[sums[1, 6], read]]] === 33 &&
							First[NormalForm[TypeTheoryTerm[sums[2, 4], read]]] === 37 &&
							First[NormalForm[TypeTheoryTerm[weight[{0, -1, 2}], read]]] === 2 &&
							First[NormalForm[TypeTheoryTerm[count[{}], read]]] === 0 &&
							FailureQ[TypeTheoryType[TypeTheoryTerm[sums[-1, 4], read]]]
					]
			]
		]
	],
	True,
	TestID -> "An-explicit-type-can-restrict-the-reading-to-natural-exponents-and-integer-lists"
]

(* Only a first clause that covers the entire requested domain makes later clauses
   irrelevant. A literal exception must survive, as must a guard on the right. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{signed, exception, guarded, repeated, environment = TypeTheoryEnvironment["Integers"]},
			signed[n_Integer] := n + 2;
			signed[n_Rational] := -1;
			exception[0] := 19;
			exception[n_Integer] := n + 1;
			guarded[n_Integer] := n + 1 /; n > 0;
			guarded[n_] := 2;
			repeated[n_Integer, n_Integer] := n;
			repeated[n_, k_] := 7;
			With[{declarations = Join[
				TypeTheoryFormalize[signed, environment, "Type" -> Integers -> Integers],
				TypeTheoryFormalize[exception, environment, "Type" -> Integers -> Integers],
				TypeTheoryFormalize[guarded, environment, "Type" -> Integers -> Integers]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
					MatchQ[TypeTheoryFormalize[repeated, environment, "Type" -> Integers -> Integers -> Integers], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[signed[-4] == -2], read],
							TypeTheoryTerm[DecideProposition[exception[0] == 19], read],
							TypeTheoryTerm[DecideProposition[exception[2] == 3], read],
							TypeTheoryTerm[DecideProposition[guarded[-4] == 2], read],
							TypeTheoryTerm[DecideProposition[guarded[0] == 2], read],
							TypeTheoryTerm[DecideProposition[guarded[3] == 4], read]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "The-first-of-several-clauses-must-cover-the-requested-type-before-the-others-can-be-ignored"
]

(* A digit base can be tested by its own predicate, a condition, or a pure function. In each case
   the integer bound is part of the type and the digit sum computes without an auxiliary axiom. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{validRadixQ, divisibleByDigitsQ, digitsIn, digitsByTest, decimalSum, fewFactorsQ, environment = TypeTheoryEnvironment["NumberTheory"]},
			validRadixQ[b_] := IntegerQ[b] && b >= 2;
			divisibleByDigitsQ[n_Integer?Positive] := divisibleByDigitsQ[n, 10];
			divisibleByDigitsQ[n_Integer?Positive, b_?validRadixQ] := Divisible[n, DigitSum[n, b]];
			divisibleByDigitsQ[___] := False;
			digitsIn[n_Integer, b_Integer /; b >= 2] := Total[IntegerDigits[n, b]];
			digitsByTest[n_Integer?NonNegative, b_Integer?(# > 1 &)] := Plus @@ IntegerDigits[n, b];
			decimalSum[n_?IntegerQ] := DigitSum[n];
			fewFactorsQ[n_Integer /; n >= 2, k_Integer?Positive] := PrimeOmega[n] <= k;
			fewFactorsQ[___] := False;
			With[{declarations = Join[
				TypeTheoryFormalize[divisibleByDigitsQ, environment], TypeTheoryFormalize[digitsIn, environment],
				TypeTheoryFormalize[digitsByTest, environment], TypeTheoryFormalize[decimalSum, environment], TypeTheoryFormalize[fewFactorsQ, environment]
			]},
				MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {5}]}] && With[{read = TypeTheoryEnvironment[environment, declarations]},
					Head[read] === TypeTheoryEnvironment && AllTrue[{
						TypeTheoryTerm[DecideProposition[divisibleByDigitsQ[12, 10]], read],
						TypeTheoryTerm[DecideProposition[! divisibleByDigitsQ[13, 10]], read],
						TypeTheoryTerm[DecideProposition[digitsIn[-13, 2] == 3], read],
						TypeTheoryTerm[DecideProposition[digitsIn[0, 3] == 0], read],
						TypeTheoryTerm[DecideProposition[digitsByTest[17, 3] == 5], read],
						TypeTheoryTerm[DecideProposition[decimalSum[-42] == 6], read],
						TypeTheoryTerm[DecideProposition[fewFactorsQ[6, 2]], read],
						TypeTheoryTerm[DecideProposition[! fewFactorsQ[8, 2]], read]
					}, Function[term, First[NormalForm[term]] === "true"]]
				]
			]
		]
	],
	True,
	TestID -> "Integer-tests-supply-the-domain-of-digit-bases-and-prime-factor-counts"
]

(* Neither a comparison on its own nor the success of one clause proves a base is an integer at least 2.
   The reader inspects held definitions and must never try the predicate on sample inputs. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{weakQ, ambiguousQ, observedQ, observed = False, weak, ambiguous, observedBase, zeroPossible, environment = TypeTheoryEnvironment["NumberTheory"]},
			weakQ[x_] := x >= 2;
			ambiguousQ[1] := True;
			ambiguousQ[x_] := IntegerQ[x] && x >= 2;
			observedQ[x_] := (observed = True; IntegerQ[x] && x >= 2);
			weak[n_Integer, b_?weakQ] := DigitSum[n, b];
			ambiguous[n_Integer, b_?ambiguousQ] := DigitSum[n, b];
			observedBase[n_Integer, b_?observedQ] := DigitSum[n, b];
			zeroPossible[n_Integer?NonNegative] := PrimeOmega[n];
			AllTrue[{
				TypeTheoryFormalize[weak, environment], TypeTheoryFormalize[ambiguous, environment],
				TypeTheoryFormalize[observedBase, environment], TypeTheoryFormalize[zeroPossible, environment]
			}, MatchQ[{___, _TypeTheoryAxiom}]] && ! observed
		]
	],
	True,
	TestID -> "A-digit-base-needs-an-integer-bound-in-one-unconditional-test"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{sequentialBindings, nestedBindings, globalAssignment, saved, mixedArity, usesMixedArity, usesBoth, prelude = TypeTheoryEnvironment["Prelude"]},
			sequentialBindings[n_Integer?NonNegative] := Module[{successor = n + 1, product}, product = successor successor; product + successor];
			nestedBindings[n_Integer?NonNegative] := With[{b = n + 2}, With[{c = b^2}, b + c]];
			globalAssignment[n_Integer?NonNegative] := (saved = n; n + 1);
			mixedArity[n_Integer?NonNegative] := n + 1;
			mixedArity[n_Integer?NonNegative, k_Integer?NonNegative] := n k;
			usesMixedArity[n_Integer?NonNegative] := Module[{m = n + 1}, mixedArity[m]];
			usesBoth[n_Integer?NonNegative] := mixedArity[n] + mixedArity[n, 2];
			With[{
				local = TypeTheoryFormalize[sequentialBindings, prelude], nested = TypeTheoryFormalize[nestedBindings, prelude],
				direct = TypeTheoryFormalize[usesMixedArity, prelude]
			},
				MatchQ[Last[local], _TypeTheoryDefinition] && MatchQ[Last[nested], _TypeTheoryDefinition] &&
					MatchQ[Last[TypeTheoryFormalize[globalAssignment, prelude]], _TypeTheoryAxiom] &&
					MatchQ[direct, {TypeTheoryDefinition[mixedArity, _], TypeTheoryDefinition[usesMixedArity, _]}] &&
					MatchQ[Last[TypeTheoryFormalize[usesBoth, prelude]],
						TypeTheoryAxiom[usesBoth, __, "Annotation" -> KeyValuePattern[{"NotRead" -> "Call", "Message" -> _?(StringContainsQ["mixedArity"])}]]
					] &&
					With[{environment = TypeTheoryEnvironment[prelude, Join[local, nested, direct]]},
						First[NormalForm[TypeTheoryTerm[usesMixedArity[3], environment]]] === 5 &&
						First[NormalForm[TypeTheoryTerm[sequentialBindings[5], environment]]] === 42 &&
							First[NormalForm[TypeTheoryTerm[nestedBindings[2], environment]]] === 20
					]
			]
		]
	],
	True,
	TestID -> "Compiler-local-bindings-translate-without-discarding-a-global-assignment"
]

(* The compiler of the paclet Wolfram/KernelCompiler gives a definition whose argument is x_Rational | x_Integer no test
   of its count of arguments: it sees only the binary clauses' length until the reader combines the alternatives of the
   unary pattern, and if a single definition still cannot cover both arities, the reading keeps the original
   two-argument axiom. The compiler of the paclet Wolfram/Kernel tests the count of every definition whose patterns take
   one argument each, alternatives among them: both counts are fixed as written, neither is the original one, and the
   reading is the failure that lists them. Under either, both counts are listed and no definition is evaluated. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{expansion, numericInput, visits = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			numericInput[x_] := NumericQ[x];
			expansion[x_Rational | x_Integer] /; 0 < x <= 1 := Denominator[x];
			expansion[x_?numericInput, n_Integer?Positive] /; 0 < x <= 1 := n;
			expansion[x_?numericInput, n_Integer?Positive] /; ! (0 < x <= 1) := Null /; (visits++; False);
			expansion[x_Rational | x_Integer] /; ! (0 < x <= 1) := Null /; (visits++; False);
			With[{read = TypeTheoryFormalize[expansion, base]},
				If[ WolframInstitute`TypeTheory`PackageScope`kernelCompilerPaclet[] === "Wolfram/Kernel",
					MatchQ[read, Failure["Unformalizable", _]] && read["FixedArities"] === {1, 2},
					MatchQ[read, {___, TypeTheoryAxiom[expansion, Expressions -> Expressions -> Expressions, __,
						"Annotation" -> KeyValuePattern["NotRead" -> "Pattern"]]}] &&
						Head[TypeTheoryEnvironment[base, read]] === TypeTheoryEnvironment
				] &&
					TypeTheoryFormalize[expansion, base, "Arity" -> 3]["FixedArities"] === {1, 2} &&
					visits === 0
			]
		]
	],
	True,
	TestID -> "An-alternative-on-one-argument-preserves-the-opaque-two-argument-reading"
]

(* Each count selects one definition under either compiler. Without a choice, the reading is the two-argument axiom
   under Wolfram/KernelCompiler and the failure that lists both counts under Wolfram/Kernel, as in the test before. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{choice, ordinary, base = TypeTheoryEnvironment["NumberTheory"]},
			choice[x_Integer | x_Rational] := Denominator[x];
			choice[n_Integer?NonNegative, k_Integer?NonNegative] := n + k;
			ordinary[x_Rational] := Denominator[x];
			ordinary[n_Integer?NonNegative, k_Integer?NonNegative] := n + k;
			With[{
				one = TypeTheoryFormalize[choice, base, "Arity" -> 1],
				two = TypeTheoryFormalize[choice, base, "Arity" -> 2],
				ambiguous = TypeTheoryFormalize[ordinary, base]
			},
				With[{automatic = TypeTheoryFormalize[choice, base]},
					If[ WolframInstitute`TypeTheory`PackageScope`kernelCompilerPaclet[] === "Wolfram/Kernel",
						MatchQ[automatic, Failure["Unformalizable", _]] && automatic["FixedArities"] === {1, 2},
						MatchQ[automatic, {___, TypeTheoryAxiom[choice, Expressions -> Expressions -> Expressions, ___]}]
					]
				] &&
					MatchQ[ambiguous, Failure["Unformalizable", _]] && ambiguous["FixedArities"] === {1, 2} &&
					AllTrue[{one, two}, MatchQ[#, {_TypeTheoryDefinition}] &] &&
					First[NormalForm[TypeTheoryTerm[choice[1/3], TypeTheoryEnvironment[base, one]]]] === 3 &&
					First[NormalForm[TypeTheoryTerm[choice[4, 5], TypeTheoryEnvironment[base, two]]]] === 9
			]
		]
	],
	True,
	TestID -> "Both-fixed-argument-counts-remain-selectable-after-combining-rational-alternatives"
]

(* A helper with a variable pattern and one fixed arity is still opaque at that arity.
   Its caller can use the axiom, with the original annotation. An explicit selection
   must not silently drop a variable pattern, nor select another fixed arity instead. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{classified, usesClassified, otherArity, prelude = TypeTheoryEnvironment["Prelude"]},
			classified[x_Integer] := x;
			classified[_, __] := False;
			usesClassified[x_] := ListQ[classified[x]];
			otherArity[x_] := ListQ[classified[x, x]];
			With[{declarations = TypeTheoryFormalize[usesClassified, prelude]},
				MatchQ[declarations, {___, TypeTheoryAxiom[classified, Expressions -> Expressions, __,
					"Annotation" -> KeyValuePattern["NotRead" -> "Pattern"]], ___, TypeTheoryDefinition[usesClassified, _]}] &&
					Head[TypeTheoryEnvironment[prelude, declarations]] === TypeTheoryEnvironment &&
					MatchQ[TypeTheoryFormalize[classified, prelude, "Arity" -> 1], Failure["AmbiguousArity", _]] &&
					TypeTheoryFormalize[classified, prelude, "Arity" -> 3]["FixedArities"] === {} &&
					MatchQ[Last[TypeTheoryFormalize[otherArity, prelude]], TypeTheoryAxiom[otherArity, __,
						"Annotation" -> KeyValuePattern["NotRead" -> "Call"]]]
			]
		]
	],
	True,
	TestID -> "Calling-an-opaque-helper-keeps-its-annotation-without-removing-a-variable-pattern"
]

(* A short default rule leaves a full-arity reading, and a requested arity selects independent clauses. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{arithmeticDefault, byArity, prelude = TypeTheoryEnvironment["Prelude"]},
			arithmeticDefault[n_Integer?NonNegative] := arithmeticDefault[n, 10];
			arithmeticDefault[n_Integer?NonNegative, b_Integer?NonNegative] := n + b;
			byArity[] := 7;
			byArity[n_Integer?NonNegative] := n + 1;
			byArity[n_Integer?NonNegative, m_Integer?NonNegative] := n m;
			With[{
				default = TypeTheoryFormalize[arithmeticDefault, prelude],
				ambiguous = TypeTheoryFormalize[byArity, prelude],
				absent = TypeTheoryFormalize[byArity, prelude, "Arity" -> 3],
				zero = TypeTheoryFormalize[byArity, prelude, "Arity" -> 0],
				one = TypeTheoryFormalize[byArity, prelude, "Arity" -> 1],
				two = TypeTheoryFormalize[byArity, prelude, "Arity" -> 2]
			},
				And[
					AllTrue[{default, zero, one, two}, MatchQ[{___, _TypeTheoryDefinition}]],
					MatchQ[ambiguous, Failure["Unformalizable", _]] && ambiguous["FixedArities"] === {0, 1, 2},
					StringContainsQ[ambiguous["Message"], "Arity"],
					MatchQ[TypeTheoryFormalize[byArity, prelude, "Arity" -> -1], Failure["InvalidOption", _]],
					MatchQ[absent, Failure["NoFixedArity", _]] && absent["FixedArities"] === {0, 1, 2},
					First[NormalForm[TypeTheoryTerm[arithmeticDefault[5, 10], TypeTheoryEnvironment[prelude, default]]]] === 15,
					First[NormalForm[TypeTheoryTerm[byArity[], TypeTheoryEnvironment[prelude, zero]]]] === 7,
					First[NormalForm[TypeTheoryTerm[byArity[5], TypeTheoryEnvironment[prelude, one]]]] === 6,
					First[NormalForm[TypeTheoryTerm[byArity[5, 2], TypeTheoryEnvironment[prelude, two]]]] === 10
				]
			]
		]
	],
	True,
	TestID -> "Fixed-arity-readings-select-rules-and-recognize-literal-default-forwarding"
]

(* A one-argument form can supply a literal to a definition with a subtype in either position.
   Applying the full function checks that literal. It cannot turn a call outside the subtype into
   a value or silently widen the domain of the shorter rule. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{inBase, decimalDigits, byFactor, outside, wider, numbers = TypeTheoryEnvironment["NumberTheory"]},
			inBase[n_Integer?Positive] := inBase[n, 10];
			inBase[n_Integer?Positive, b_Integer /; b >= 2] := DigitSum[n, b];
			decimalDigits[n_Integer?Positive] := inBase[n];
			byFactor[n_Integer] := byFactor[3, n];
			byFactor[k_Integer, n_Integer] := k n;
			outside[n_Integer] := outside[n, 0];
			outside[n_Integer, b_Integer /; b >= 2] := n + b;
			wider[n_Integer] := wider[n, 2];
			wider[n_Integer?Positive, b_Integer] := n + b;
			With[{
				direct = TypeTheoryFormalize[inBase, numbers, "Arity" -> 1],
				called = TypeTheoryFormalize[decimalDigits, numbers],
				prefix = TypeTheoryFormalize[byFactor, numbers, "Arity" -> 1]
			},
				MatchQ[direct, {_TypeTheoryDefinition}] && MatchQ[called, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
					MatchQ[prefix, {_TypeTheoryDefinition}] &&
					MatchQ[TypeTheoryFormalize[outside, numbers, "Arity" -> 1], {___, _TypeTheoryAxiom}] &&
					MatchQ[TypeTheoryFormalize[wider, numbers, "Arity" -> 1], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[numbers, Join[called, prefix]]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[inBase[123] == 6], read],
							TypeTheoryTerm[DecideProposition[decimalDigits[19] == 10], read],
							TypeTheoryTerm[DecideProposition[byFactor[-2] == -6], read]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "A-short-form-applies-the-full-definition-and-checks-the-default-argument"
]

(* Read the full form or just the arguments supplied by the caller. The two shorter forms use
   different suffixes of defaults, which can occur in the guards as well as the value. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{affine, guarded, usesDefault, leading, environment = TypeTheoryEnvironment["Integers"]},
			affine[n_Integer, k_Integer : 2, b_Integer : 3] := k n + b;
			guarded[n_Integer, k_Integer : 2] /; k >= 2 := n + k;
			usesDefault[n_Integer] := affine[n];
			leading[n_Integer] := leading[3, n];
			leading[k_Integer, n_Integer] := k n;
			With[{
				full = TypeTheoryFormalize[affine, environment],
				two = TypeTheoryFormalize[affine, environment, "Arity" -> 2],
				one = TypeTheoryFormalize[affine, environment, "Arity" -> 1],
				called = TypeTheoryFormalize[usesDefault, environment],
				tested = TypeTheoryFormalize[guarded, environment, "Arity" -> 1],
				prefix = TypeTheoryFormalize[leading, environment]
			},
				AllTrue[{full, two, one, called, tested, prefix}, MatchQ[{__TypeTheoryDefinition}]] &&
					AllTrue[{
						TypeTheoryTerm[DecideProposition[affine[4, 5, 6] == 26], TypeTheoryEnvironment[environment, full]],
						TypeTheoryTerm[DecideProposition[affine[4, 5] == 23], TypeTheoryEnvironment[environment, two]],
						TypeTheoryTerm[DecideProposition[affine[4] == 11], TypeTheoryEnvironment[environment, one]],
						TypeTheoryTerm[DecideProposition[usesDefault[4] == 11], TypeTheoryEnvironment[environment, called]],
						TypeTheoryTerm[DecideProposition[guarded[4] == 6], TypeTheoryEnvironment[environment, tested]],
						TypeTheoryTerm[DecideProposition[leading[4, 5] == 20], TypeTheoryEnvironment[environment, prefix]]
					}, Function[term, First[NormalForm[term]] === "true"]]
			]
		]
	],
	True,
	TestID -> "A-fixed-call-supplies-only-its-omitted-literal-defaults"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{computed, dynamicDefault, misplaced, reordered, repeated, ran = False, environment = TypeTheoryEnvironment["Integers"]},
			(* Define the default's code after installation of the pattern. Otherwise SetDelayed
			   itself evaluates the default while it sets up the left side. *)
			computed[n_Integer, k_Integer : dynamicDefault[]] := n + k;
			dynamicDefault[] := (ran = True; 2);
			misplaced[k_Integer : 2, n_Integer] := n + k;
			reordered[n_Integer, m_Integer] := reordered[m, 2, n];
			reordered[n_Integer, k_Integer, m_Integer] := n k + m;
			repeated[n_Integer] := repeated[n, n];
			repeated[m_Integer, n_Integer] := m n;
			AllTrue[{
				TypeTheoryFormalize[computed, environment, "Arity" -> 1],
				TypeTheoryFormalize[misplaced, environment, "Arity" -> 1],
				TypeTheoryFormalize[reordered, environment],
				TypeTheoryFormalize[repeated, environment]
			}, FailureQ] && ! ran
		]
	],
	True,
	TestID -> "Computed-defaults-and-rearranged-arguments-do-not-select-a-fixed-form"
]

(* Rebuilding an expression with no arguments must keep the entire statement held. A nested call
   can have a value of its own. Reading its caller must not run it, even in a branch of a condition. *)
VerificationTest[
	Block[{ran = False, event, withEmptyArguments},
		event[] := (ran = True; 1);
		withEmptyArguments[n_Integer] := If[n > 0, {event[], {}}, {}];
		With[{source = WolframInstitute`TypeTheory`PackageScope`definitionStatements[withEmptyArguments]},
			WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[source] === source && ! ran
		]
	],
	True,
	TestID -> "Reading-empty-lists-and-calls-without-arguments-preserves-holding"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{one, increment, singleton, environment = TypeTheoryEnvironment["Prelude"]},
			one[] := 1;
			increment[n_Integer?NonNegative] := n + one[];
			singleton[n_Integer?NonNegative] := If[n == 0, {}, {n}];
			With[{
				step = TypeTheoryFormalize[increment, environment],
				list = TypeTheoryFormalize[singleton, environment, "Type" -> (Naturals -> {Naturals})]
			},
				MatchQ[step, {_TypeTheoryDefinition, _TypeTheoryDefinition}] && MatchQ[list, {_TypeTheoryDefinition}] &&
					With[{read = TypeTheoryEnvironment[environment, Join[step, list]]},
						First[NormalForm[TypeTheoryTerm[increment[4], read]]] === 5 &&
							DefinitionallyEqualQ[TypeTheoryTerm[singleton[0], read], TypeTheoryTerm[Typed[{}, {Naturals}], read]] &&
							DefinitionallyEqualQ[TypeTheoryTerm[singleton[4], read], TypeTheoryTerm[{4}, read]]
					]
			]
		]
	],
	True,
	TestID -> "A-call-without-arguments-and-an-empty-list-in-a-branch-reach-the-compiler"
]

(* The cases must cover the common domain, which can include a lower bound shared by every branch. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{byPositiveTail, byPositiveDomain, byOneHole, rootDigit, integers = TypeTheoryEnvironment["Integers"]},
			byPositiveTail[0] := 3;
			byPositiveTail[n_Integer?Positive] := 2 n;
			byPositiveDomain[1] := 1;
			byPositiveDomain[n_Integer?Positive] := n + 4;
			byOneHole[0] := 3;
			byOneHole[n_Integer /; n >= 2] := n + 5;
			rootDigit[n_Integer?NonNegative] := rootDigit[n, 10];
			rootDigit[0, b_Integer] /; b >= 2 := 0;
			rootDigit[n_Integer?Positive, b_Integer] /; b >= 2 := 1 + Mod[n - 1, b - 1];
			With[{readings = Function[symbol, TypeTheoryFormalize[symbol, integers]] /@ {byPositiveTail, byPositiveDomain, rootDigit}},
				AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] &&
					MatchQ[Last[TypeTheoryFormalize[byOneHole, integers]], TypeTheoryAxiom[byOneHole, __,
						"Annotation" -> KeyValuePattern["NotRead" -> "Definitions"]
					]] &&
					With[{environment = TypeTheoryEnvironment[integers, Catenate[readings]]},
						{
							First[NormalForm[TypeTheoryTerm[byPositiveTail[0], environment]]],
							First[NormalForm[TypeTheoryTerm[byPositiveTail[3], environment]]],
							First[NormalForm[TypeTheoryTerm[byPositiveDomain[1], environment]]],
							First[NormalForm[TypeTheoryTerm[byPositiveDomain[3], environment]]],
							First[NormalForm[TypeTheoryTerm[rootDigit[0, 10], environment]]],
							First[NormalForm[TypeTheoryTerm[rootDigit[103, 10], environment]]]
						} === {3, 6, 1, 7, 0, 4} && FailureQ[TypeTheoryType[TypeTheoryTerm[rootDigit[0, 1], environment]]]
					]
			]
		]
	],
	True,
	TestID -> "Guarded-clauses-can-cover-their-shared-lower-bounds"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{ceilingLogExample, numbers = TypeTheoryEnvironment["NumberTheory"]},
			ceilingLogExample[n_Integer, b_Integer] /; n >= 1 && b >= 2 := With[{k = IntegerLength[n, b] - 1}, If[b^k === n, k, k + 1]];
			With[{read = TypeTheoryFormalize[ceilingLogExample, numbers]},
				MatchQ[read, {_TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
					{
						First[NormalForm[TypeTheoryTerm[ceilingLogExample[1, 2], environment]]],
						First[NormalForm[TypeTheoryTerm[ceilingLogExample[9, 2], environment]]]
					} === {0, 4}
				]
			]
		]
	],
	True,
	TestID -> "IntegerLength-of-a-positive-integer-can-supply-a-natural-exponent"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{primeFactors, smoothCandidate, fermatCandidate, pierpontCandidate, numbers = TypeTheoryEnvironment["NumberTheory"]},
			primeFactors[1] := {};
			primeFactors[n_Integer?Positive] := FactorInteger[n][[All, 1]];
			smoothCandidate[n_Integer?NonNegative, b_Integer?Positive] := n > 0 && AllTrue[primeFactors[n], # <= b &];
			smoothCandidate[___] := False;
			fermatCandidate[p_Integer?Positive] := PrimeQ[p] && OddQ[p] && smoothCandidate[p - 1, 2];
			fermatCandidate[___] := False;
			pierpontCandidate[p_Integer?Positive] := PrimeQ[p] && smoothCandidate[p - 1, 3];
			pierpontCandidate[___] := False;
			With[{smooth = TypeTheoryFormalize[smoothCandidate, numbers]},
				MatchQ[smooth, {_TypeTheoryDefinition}] && With[{withSmooth = TypeTheoryEnvironment[numbers, smooth]},
					With[{readings = Function[symbol, TypeTheoryFormalize[symbol, withSmooth]] /@ {fermatCandidate, pierpontCandidate}},
						AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] && With[{environment = TypeTheoryEnvironment[withSmooth, Catenate[readings]]},
							{
								First[NormalForm[TypeTheoryTerm[DecideProposition[smoothCandidate[0, 3]], environment]]],
								First[NormalForm[TypeTheoryTerm[DecideProposition[smoothCandidate[1, 3]], environment]]],
								First[NormalForm[TypeTheoryTerm[DecideProposition[fermatCandidate[5]], environment]]],
								First[NormalForm[TypeTheoryTerm[DecideProposition[pierpontCandidate[2]], environment]]],
								First[NormalForm[TypeTheoryTerm[DecideProposition[pierpontCandidate[11]], environment]]]
							} === {"false", "true", "true", "true", "false"}
						]
					]
				]
			]
		]
	],
	True,
	TestID -> "A-positivity-guard-in-a-body-allows-factor-projections-on-natural-arguments"
]

(* two definitions by structural recursion on a list, f[{}] and f[{x_, rest___}], are a definition by the recursor of
   lists, which computes: the type of its empty case gives its result, its elements of any type where they can be *)
VerificationTest[
	Block[{size, total, integers = TypeTheoryEnvironment["Integers"]},
		size[{}] = 0;
		size[{x_, rest___}] := 1 + size[{rest}];
		total[{}] = 0;
		total[{x_, rest___}] := x + total[{rest}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{sized = TypeTheoryEnvironment[integers, TypeTheoryFormalize[size, integers]]},
				{
					MatchQ[TypeTheoryType[TypeTheoryTerm[size, sized]], TypeTheoryTerm[HoldPattern[ForAll[{TypedImplicit[_, _]}, {_} -> NonNegativeIntegers]], _]],
					WeakHeadNormalForm[TypeTheoryTerm[size[{4, 5, 6}], sized]] === TypeTheoryTerm[3, sized],
					MatchQ[TypeTheoryFormalize[total, integers, "Type" -> {Integers} -> Integers], {TypeTheoryDefinition[total, Typed[_, {Integers} -> Integers]]}]
				} === {True, True, True}
			]
		]
	],
	True,
	TestID -> "Structural-recursion-on-a-list-is-a-definition-by-the-recursor-of-lists"
]

(* conditions: definitions each but the last with one, and If in a body, are If by the decision of the condition,
   which elaboration finds as an instance of Decidable, and which computes; a type given decides the arguments, also
   where the patterns' heads say _Integer *)
VerificationTest[
	Block[{sign, clamp, prelude = TypeTheoryEnvironment["Prelude"]},
		sign[n_Integer /; n == 0] := 0;
		sign[n_Integer] := 1;
		clamp[x_Integer] := If[x <= 3, x, 3];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					signed = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[sign, prelude, "Type" -> NonNegativeIntegers -> NonNegativeIntegers]],
					clamped = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[clamp, prelude, "Type" -> NonNegativeIntegers -> NonNegativeIntegers]]
				},
				{
					MatchQ[signed[sign], TypeTheoryDefinition[sign, Typed[Function[{_}, HoldPattern[If[_, 0, 1]]], _]]],
					WeakHeadNormalForm[TypeTheoryTerm[sign[0], signed]] === TypeTheoryTerm[0, signed],
					WeakHeadNormalForm[TypeTheoryTerm[sign[7], signed]] === TypeTheoryTerm[1, signed],
					WeakHeadNormalForm[TypeTheoryTerm[clamp[5], clamped]] === TypeTheoryTerm[3, clamped],
					WeakHeadNormalForm[TypeTheoryTerm[clamp[2], clamped]] === TypeTheoryTerm[2, clamped]
				} === {True, True, True, True, True}
			]
		]
	],
	True,
	TestID -> "Conditions-and-If-are-If-by-the-decision-of-the-condition"
]

(* recursion on a natural number, f[0] and f[n_] calling f only on n - 1, perhaps with n an _Integer and n > 0 and with
   other arguments passed on as they are, is a definition by the recursor of the natural numbers, which computes *)
VerificationTest[
	Block[{fact, double, power, prelude = TypeTheoryEnvironment["Prelude"]},
		fact[0] = 1;
		fact[n_] := n fact[n - 1];
		double[0] = 0;
		double[n_Integer /; n > 0] := double[n - 1] + 2;
		power[x_, 0] = 1;
		power[x_, n_] := x power[x, n - 1];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					facts = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[fact, prelude]],
					doubles = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[double, prelude]]
				},
				{
					MatchQ[TypeTheoryType[TypeTheoryTerm[fact, facts]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> NonNegativeIntegers], _]],
					WeakHeadNormalForm[TypeTheoryTerm[fact[5], facts]] === TypeTheoryTerm[120, facts],
					WeakHeadNormalForm[TypeTheoryTerm[double[4], doubles]] === TypeTheoryTerm[8, doubles],
					With[{powers = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[power, prelude]]}, WeakHeadNormalForm[TypeTheoryTerm[power[2, 10], powers]] === TypeTheoryTerm[1024, powers]]
				} === {True, True, True, True}
			]
		]
	],
	True,
	TestID -> "Recursion-on-a-natural-number-is-a-definition-by-the-recursor-of-the-natural-numbers"
]

(* recursion on a natural number in its other forms: f[n_Integer?Positive] after f[0], one definition whose body is an
   If on whether n is 0, either way round, and f[n] = value, which remembers the value; each computes as its definitions
   do. An If on n == 0 where a pattern test Positive leaves out 0 is no recursion the reading translates *)
VerificationTest[
	Block[{factorial, power, triangle, remembered, positiveOnly, prelude = TypeTheoryEnvironment["Prelude"]},
		factorial[0] := 1;
		factorial[n_Integer?Positive] := n factorial[n - 1];
		power[x_, n_Integer?NonNegative] := If[n == 0, 1, x power[x, n - 1]];
		triangle[n_] := If[n > 0, n + triangle[n - 1], 0];
		remembered[n_Integer?NonNegative] := remembered[n] = If[n == 0, 0, n + remembered[n - 1]];
		positiveOnly[n_Integer?Positive] := If[n == 0, 1, n positiveOnly[n - 1]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					factorials = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[factorial, prelude]],
					powers = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[power, prelude]],
					triangles = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[triangle, prelude]],
					rememberedValues = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[remembered, prelude]]
				},
				{
					WeakHeadNormalForm[TypeTheoryTerm[factorial[5], factorials]] === TypeTheoryTerm[120, factorials],
					WeakHeadNormalForm[TypeTheoryTerm[power[3, 4], powers]] === TypeTheoryTerm[81, powers],
					WeakHeadNormalForm[TypeTheoryTerm[triangle[10], triangles]] === TypeTheoryTerm[55, triangles],
					WeakHeadNormalForm[TypeTheoryTerm[remembered[10], rememberedValues]] === TypeTheoryTerm[55, rememberedValues],
					Replace[Last[TypeTheoryFormalize[positiveOnly, prelude]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation["NotRead"], _ -> None}]
				}
			]
		]
	],
	True | {True, True, True, True, "Recursion"},
	SameTest -> MatchQ,
	TestID -> "Recursion-on-a-natural-number-reads-from-pattern-tests-an-If-on-zero-and-remembered-values"
]

(* values at 0, ..., c - 1 and a definition calling f on n - 1, ..., n - c are the recursion of the c values before n
   as nested pairs: the Fibonacci numbers compute, f[n + 2] is f[n + 1] + f[n] by definition, and a recursion on three
   values before, whose body has n, computes as Wolfram does *)
VerificationTest[
	Block[{fibonacci, tribonacci, prelude = TypeTheoryEnvironment["Prelude"]},
		fibonacci[0] = 0;
		fibonacci[1] = 1;
		fibonacci[n_Integer /; n > 1] := fibonacci[n - 1] + fibonacci[n - 2];
		tribonacci[0] = 0;
		tribonacci[1] = 0;
		tribonacci[2] = 1;
		tribonacci[n_Integer?Positive] := n + tribonacci[n - 1] + tribonacci[n - 2] + tribonacci[n - 3];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					fibonaccis = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[fibonacci, prelude]],
					tribonaccis = TypeTheoryEnvironment[prelude, TypeTheoryFormalize[tribonacci, prelude]],
					computed = tribonacci[12]
				},
				{
					MatchQ[TypeTheoryType[TypeTheoryTerm[fibonacci, fibonaccis]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> NonNegativeIntegers], _]],
					NormalForm[TypeTheoryTerm[fibonacci[30], fibonaccis]] === TypeTheoryTerm[832040, fibonaccis],
					DefinitionallyEqualQ[
						TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, fibonacci[n + 2]], fibonaccis],
						TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, fibonacci[n + 1] + fibonacci[n]], fibonaccis]
					],
					NormalForm[TypeTheoryTerm[tribonacci[12], tribonaccis]] === TypeTheoryTerm[computed, tribonaccis]
				}
			]
		]
	],
	True | {True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "Values-at-the-first-numbers-and-a-recursion-on-the-values-before-read-as-a-recursion-on-pairs"
]

(* a recursion on n whose calls change the other arguments, as Pascal's rule calls b[n - 1, k - 1], is the recursion
   whose result is a function of the other arguments: each computes as Wolfram does, Pascal's rule by definition, a call
   in last position as an accumulator does, and a call nested in another's argument; an integer is compared by If, as
   equal integers may be different pairs *)
VerificationTest[
	Block[{pascalRule, shiftedBy, doubledBy, nestedCall, integers = TypeTheoryEnvironment["Integers"]},
		pascalRule[0, k_Integer] := If[k == 0, 1, 0];
		pascalRule[n_Integer, k_Integer] /; n > 0 := pascalRule[n - 1, k - 1] + pascalRule[n - 1, k];
		shiftedBy[n_Integer?NonNegative, k_Integer] := If[n == 0, k, shiftedBy[n - 1, k + 1]];
		doubledBy[a_Integer, 0] := a;
		doubledBy[a_Integer, n_Integer?Positive] := doubledBy[2 a, n - 1];
		nestedCall[0, k_Integer] := k;
		nestedCall[n_Integer?Positive, k_Integer] := nestedCall[n - 1, nestedCall[n - 1, k] + 1];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					pascals = TypeTheoryEnvironment[integers, TypeTheoryFormalize[pascalRule, integers]],
					shifts = TypeTheoryEnvironment[integers, TypeTheoryFormalize[shiftedBy, integers]],
					doublings = TypeTheoryEnvironment[integers, TypeTheoryFormalize[doubledBy, integers]],
					nesteds = TypeTheoryEnvironment[integers, TypeTheoryFormalize[nestedCall, integers]]
				},
				{
					MatchQ[TypeTheoryType[TypeTheoryTerm[pascalRule, pascals]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> Integers -> NonNegativeIntegers], _]],
					Table[pascalRule[n, k], {n, 0, 5}, {k, -1, 6}] === Table[With[{n = n, k = k}, Replace[NormalForm[TypeTheoryTerm[pascalRule[n, k], pascals]], TypeTheoryTerm[value_, _] :> value]], {n, 0, 5}, {k, -1, 6}],
					DefinitionallyEqualQ[
						TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers], Typed[k, Integers]}, pascalRule[n + 1, k]], pascals],
						TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers], Typed[k, Integers]}, pascalRule[n, k - 1] + pascalRule[n, k]], pascals]
					],
					NormalForm[TypeTheoryTerm[If[shiftedBy[5, -2] == 3, 1, 0], shifts]] === TypeTheoryTerm[1, shifts],
					NormalForm[TypeTheoryTerm[If[doubledBy[3, 4] == 48, 1, 0], doublings]] === TypeTheoryTerm[1, doublings],
					NormalForm[TypeTheoryTerm[If[nestedCall[3, 0] == 7, 1, 0], nesteds]] === TypeTheoryTerm[1, nesteds]
				}
			]
		]
	],
	True | {True, True, True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "Recursion-on-a-natural-number-whose-calls-change-the-other-arguments-is-a-recursion-on-functions"
]

(* a recursion on n written with literal arguments: Pascal's rule as it is commonly written, b[n_, 0] := 1 before
   b[0, k_] := 0 and the rule, is at 0 If[k == 0, 1, 0] and above If[k == 0, 1, ...], k of no head an integer, and a
   literal 1 is the condition k == 1; each computes as Wolfram does *)
VerificationTest[
	Block[{textbookBinomial, withOne, integers = TypeTheoryEnvironment["Integers"]},
		textbookBinomial[n_, 0] := 1;
		textbookBinomial[0, k_] := 0;
		textbookBinomial[n_, k_] := textbookBinomial[n - 1, k - 1] + textbookBinomial[n - 1, k];
		withOne[0, k_Integer] := k;
		withOne[n_Integer, 1] := 10;
		withOne[n_Integer?Positive, k_Integer] := withOne[n - 1, k + 1];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					binomials = TypeTheoryEnvironment[integers, TypeTheoryFormalize[textbookBinomial, integers]],
					withOnes = TypeTheoryEnvironment[integers, TypeTheoryFormalize[withOne, integers]]
				},
				{
					MatchQ[TypeTheoryType[TypeTheoryTerm[textbookBinomial, binomials]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> Integers -> NonNegativeIntegers], _]],
					Table[textbookBinomial[n, k], {n, 0, 5}, {k, -1, 6}] === Table[With[{n = n, k = k}, Replace[NormalForm[TypeTheoryTerm[textbookBinomial[n, k], binomials]], TypeTheoryTerm[value_, _] :> value]], {n, 0, 5}, {k, -1, 6}],
					AllTrue[
						Flatten[Table[With[{n = n, k = k, expected = withOne[n, k]}, NormalForm[TypeTheoryTerm[If[withOne[n, k] == expected, 1, 0], withOnes]]], {n, 0, 4}, {k, -2, 3}]],
						Function[value, value === TypeTheoryTerm[1, withOnes]]
					]
				}
			]
		]
	],
	True | {True, True, True},
	SameTest -> MatchQ,
	TestID -> "Literal-arguments-of-a-recursion-on-a-natural-number-are-conditions-of-its-cases"
]

(* branching as Wolfram code writes it: Which with a last condition True is the Ifs it lowers to, the last its value,
   Max and Min of two values or more the If that picks one, and Abs the If on the sign, each computing as Wolfram does,
   an integer's value compared by the If on the equation, since equal integers are different pairs; Abs of an expression,
   which has no order, stays the call *)
VerificationTest[
	Block[{signByWhich, largestOfThree, smallerByMin, magnitudeByAbs, expressionMagnitude, integers = TypeTheoryEnvironment["Integers"]},
		signByWhich[x_Integer] := Which[x < 0, -1, x == 0, 0, True, 1];
		largestOfThree[x_Integer?NonNegative, y_Integer?NonNegative, z_Integer?NonNegative] := Max[x, y, z];
		smallerByMin[x_Integer?NonNegative, y_Integer?NonNegative] := Min[x, y];
		magnitudeByAbs[x_Integer] := Abs[x];
		expressionMagnitude[x_] := Abs[x];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					read = TypeTheoryEnvironment[integers, Join[
						TypeTheoryFormalize[signByWhich, integers], TypeTheoryFormalize[largestOfThree, integers],
						TypeTheoryFormalize[smallerByMin, integers], TypeTheoryFormalize[magnitudeByAbs, integers]
					]]
				},
				{
					MatchQ[TypeTheoryType[TypeTheoryTerm[signByWhich, read]], TypeTheoryTerm[HoldPattern[Integers -> Integers], _]],
					MatchQ[TypeTheoryType[TypeTheoryTerm[largestOfThree, read]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers], _]],
					Table[largestOfThree[x, y, z], {x, 0, 2}, {y, 0, 2}, {z, 0, 2}] === Table[With[{x = x, y = y, z = z}, Replace[NormalForm[TypeTheoryTerm[largestOfThree[x, y, z], read]], TypeTheoryTerm[value_, _] :> value]], {x, 0, 2}, {y, 0, 2}, {z, 0, 2}],
					Table[smallerByMin[x, y], {x, 0, 3}, {y, 0, 3}] === Table[With[{x = x, y = y}, Replace[NormalForm[TypeTheoryTerm[smallerByMin[x, y], read]], TypeTheoryTerm[value_, _] :> value]], {x, 0, 3}, {y, 0, 3}],
					AllTrue[
						Flatten[Table[With[{x = x, sign = signByWhich[x], magnitude = magnitudeByAbs[x]}, NormalForm[TypeTheoryTerm[If[signByWhich[x] == sign, If[magnitudeByAbs[x] == magnitude, 1, 0], 0], read]]], {x, -3, 3}]],
						Function[value, value === TypeTheoryTerm[1, read]]
					],
					MatchQ[TypeTheoryFormalize[expressionMagnitude, "Prelude"], {___, TypeTheoryDefinition[_, HoldPattern[Function[{x}, Abs[x]]]]}]
				}
			]
		]
	],
	True | {True, True, True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "Which-Max-Min-and-Abs-are-definitions-by-cases"
]

(* definitions that call none of them are a chain of conditions, a literal c at an argument the condition that the
   argument is c, and an argument of no name, as _Integer, gets one; a predicate's values True and False are its
   condition, a proposition, and a literal where the last definition has the pattern test NonNegative an argument of
   the natural numbers too. Literals with no definition for the other arguments define no function. An integer's
   value is compared by the If on the equation, since equal integers are different pairs, and a string's as a typed
   literal *)
VerificationTest[
	Block[{addOrKeep, zeroQ, smallName, signName, partialOf, addOrKeepNatural, integers = TypeTheoryEnvironment["Integers"]},
		addOrKeep[x_Integer, 0] := x;
		addOrKeep[x_Integer, y_Integer] := x + y;
		zeroQ[0] := True;
		zeroQ[_Integer] := False;
		smallName[1] := "one";
		smallName[2] := "two";
		smallName[_Integer] := "many";
		signName[_Integer?Positive] := "positive";
		signName[0] := "neutral";
		signName[_Integer] := "negative";
		partialOf[0] := 1;
		partialOf[1] := 2;
		addOrKeepNatural[x_Integer?NonNegative, 0] := x;
		addOrKeepNatural[x_Integer?NonNegative, y_Integer?NonNegative] := x + y;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					read = TypeTheoryEnvironment[integers, Join[
						TypeTheoryFormalize[addOrKeep, integers], TypeTheoryFormalize[zeroQ, integers],
						TypeTheoryFormalize[smallName, integers], TypeTheoryFormalize[signName, integers]
					]]
				},
				{
					MatchQ[TypeTheoryFormalize[addOrKeep, integers], {TypeTheoryDefinition[addOrKeep, HoldPattern[Function[{Typed[x_, Integers], Typed[y_, Integers]}, If[y_ == 0, x_, x_ + y_]]]]}],
					MatchQ[TypeTheoryFormalize[zeroQ, integers], {TypeTheoryDefinition[zeroQ, HoldPattern[Function[{Typed[argument_, Integers]}, argument_ == 0]]]}],
					AllTrue[
						Flatten[Table[With[{x = x, y = y, value = addOrKeep[x, y]}, NormalForm[TypeTheoryTerm[If[addOrKeep[x, y] == value, 1, 0], read]]], {x, -2, 2}, {y, -2, 2}]],
						Function[value, value === TypeTheoryTerm[1, read]]
					],
					AllTrue[
						Flatten[Table[
							With[{x = x, small = smallName[x], sign = signName[x]}, {
								NormalForm[TypeTheoryTerm[smallName[x], read]] === NormalForm[TypeTheoryTerm[Typed[small, Strings], read]],
								NormalForm[TypeTheoryTerm[signName[x], read]] === NormalForm[TypeTheoryTerm[Typed[sign, Strings], read]]
							}],
							{x, -3, 3}
						]],
						TrueQ
					],
					Replace[Last[TypeTheoryFormalize[partialOf, integers]], TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> Lookup[annotation, "NotRead"]],
					MatchQ[TypeTheoryFormalize[addOrKeepNatural, integers], {TypeTheoryDefinition[addOrKeepNatural, HoldPattern[Function[{Typed[_, NonNegativeIntegers], Typed[_, NonNegativeIntegers]}, _If]]]}]
				}
			]
		]
	],
	True | {True, True, True, True, "Definitions", True},
	SameTest -> MatchQ,
	TestID -> "Definitions-calling-none-of-them-with-literal-arguments-are-a-chain-of-conditions"
]

(* a built-in that is total on lists has a signature over their elements, Range : NonNegativeIntegers -> {...},
   and one that is partial, as First, a signature over Expressions *)
VerificationTest[
	Block[{upTo, firstOf, prelude = TypeTheoryEnvironment["Prelude"]},
		upTo[n_] := Range[n];
		firstOf[l_] := First[l];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			{
				MatchQ[TypeTheoryType[TypeTheoryTerm[upTo, TypeTheoryEnvironment[prelude, TypeTheoryFormalize[upTo, prelude]]]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> {NonNegativeIntegers}], _]],
				MatchQ[Last[TypeTheoryFormalize[firstOf, prelude]], TypeTheoryDefinition[firstOf, _Function]]
			} === {True, True}
		]
	],
	True,
	TestID -> "Built-ins-total-on-lists-have-signatures-over-their-elements"
]

(* an axiom that stands for definitions the reading does not translate says why in its annotation, by a tag that groups
   the reasons and a sentence, which Information[environment, "Annotations"] lists *)
VerificationTest[
	Block[{framed, symbolic, euclid, summed, integers = TypeTheoryEnvironment["Integers"]},
		framed[x_] := Framed[x];
		symbolic[s_Symbol] := s;
		euclid[a_, 0] := a;
		euclid[a_, b_] := euclid[b, Mod[a, b]];
		summed[n_Integer?NonNegative, m_Integer?NonNegative] := Sum[k, {k, 0, n - m}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reasons = Map[Function[symbol, Last[TypeTheoryFormalize[symbol, integers]], HoldFirst], Unevaluated[{framed, symbolic, euclid, summed}]]},
				{
					Map[Function[axiom, Replace[axiom, TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> Lookup[annotation, "NotRead"]]], reasons],
					AllTrue[reasons, Function[axiom, MatchQ[axiom, TypeTheoryAxiom[___, "Annotation" -> KeyValuePattern["Message" -> _String], ___]]]],
					Values[Information[TypeTheoryEnvironment[integers, TypeTheoryFormalize[framed, integers]], "Annotations"]] ===
						{Replace[First[reasons], TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation]}
				}
			]
		]
	],
	True | {{"Call", "Pattern", "Recursion", "Form"}, True, True},
	SameTest -> MatchQ,
	TestID -> "An-axiom-for-definitions-not-read-says-why"
]

(* a predicate's conditions and pattern tests, with a catch-all f[___] := False after them or none, read as the
   conjunction of the conditions and its body; && and || as the connectives, === on the values as equality, a call of
   a formalized predicate as a call. In a definition alone, a condition that bounds an integer from below is its type:
   by 0 the natural numbers, by 1 or more the subtype of them where it holds, whose natural number the body reads, and
   the catch-all is outside the types; other conditions stay. A closed instance computes, a literal of the subtype
   being its element with the decision of the condition *)
VerificationTest[
	Block[{tested, conditioned, mixed, shifted, predecessor, joined, either, same, divides, congruent, square, integers = TypeTheoryEnvironment["Integers"]},
		tested[n_Integer?Positive] := Mod[n, 3] == 1;
		tested[___] := False;
		conditioned[a_Integer, m_Integer] /; m > 0 := Mod[a, m] == 0;
		mixed[n_Integer, k_Integer] /; n > 1 && k < n := Mod[k, 2] == 0;
		mixed[___] := False;
		shifted[n_Integer] /; n >= 0 := n + 1;
		predecessor[n_Integer?Positive] := n - 1;
		joined[n_Integer] := n > 1 && Mod[n, 2] == 1;
		either[n_Integer] := n > 5 || n < -5;
		same[a_Integer, b_Integer] := Mod[a - b, 7] === 0;
		divides[d_Integer, n_Integer] := Mod[n, d] == 0;
		congruent[a_Integer, b_Integer, m_Integer] := divides[m, a - b];
		square[n_Integer?NonNegative] := n^2;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{formalized = TypeTheoryEnvironment[integers, TypeTheoryFormalize[tested, integers]]},
				{
					Last[TypeTheoryFormalize[tested, integers]] === TypeTheoryDefinition[tested, Function[{Typed[n, Subtype[Function[{Typed[n, NonNegativeIntegers]}, n > 0]]]}, Mod[n[["n"]], 3] == 1]],
					Last[TypeTheoryFormalize[conditioned, integers]] === TypeTheoryDefinition[conditioned, Function[{Typed[a, Integers], Typed[m, Subtype[Function[{Typed[m, NonNegativeIntegers]}, m > 0]]]}, Mod[a, m[["m"]]] == 0]],
					Last[TypeTheoryFormalize[mixed, integers]] === TypeTheoryDefinition[mixed, Function[{Typed[n, Subtype[Function[{Typed[n, NonNegativeIntegers]}, n > 1]]], Typed[k, Integers]}, k < n[["n"]] && Mod[k, 2] == 0]],
					Last[TypeTheoryFormalize[shifted, integers]] === TypeTheoryDefinition[shifted, Function[{Typed[n, NonNegativeIntegers]}, n + 1]],
					Last[TypeTheoryFormalize[predecessor, integers]] === TypeTheoryDefinition[predecessor, Function[{Typed[n, Subtype[Function[{Typed[n, NonNegativeIntegers]}, n > 0]]]}, n[["n"]] - 1]],
					! FailureQ[TypeTheoryEnvironment[integers, TypeTheoryFormalize[mixed, integers]]],
					Last[TypeTheoryFormalize[joined, integers]] === TypeTheoryDefinition[joined, Function[{Typed[n, Integers]}, n > 1 && Mod[n, 2] == 1]],
					Last[TypeTheoryFormalize[either, integers]] === TypeTheoryDefinition[either, Function[{Typed[n, Integers]}, n > 5 || n < -5]],
					Last[TypeTheoryFormalize[same, integers]] === TypeTheoryDefinition[same, Function[{Typed[a, Integers], Typed[b, Integers]}, Mod[a - b, 7] == 0]],
					TypeTheoryFormalize[congruent, integers] === {
						TypeTheoryDefinition[divides, Function[{Typed[d, Integers], Typed[n, Integers]}, Mod[n, d] == 0]],
						TypeTheoryDefinition[congruent, Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, Integers]}, divides[m, a - b]]]
					},
					Last[TypeTheoryFormalize[square, integers]] === TypeTheoryDefinition[square, Function[{Typed[n, NonNegativeIntegers]}, n^2]],
					TypeTheoryProof[tested[4], formalized, {"Decide"}]["Goals"],
					TypeTheoryProof[Not[tested[3]], formalized, {"Decide"}]["Goals"]
				}
			]
		]
	],
	True | {True, True, True, True, True, True, True, True, True, True, True, {}, {}},
	SameTest -> MatchQ,
	TestID -> "Conditions-connectives-and-calls-of-predicates-read-as-propositions"
]

(* Sum and Product over k from 0 or 1 to a natural number, which the compiler leaves to the evaluator, read as the
   recursion on the bound that adds or multiplies the body at each k, as they are defined, and compute; a sum is one of
   natural numbers where its variables are and it subtracts nothing, and else one of the integers. A bound of the
   integers is the recursion at max(m, 0), and the empty sum below 0, as Wolfram's; a bound n - 1 of a natural n is the
   sum from 1 of the body at k - 1, natural where the body is, and a bound that subtracts a variable, whose subtraction
   would stop at 0, is not read *)
VerificationTest[
	Block[{squares, partialBinomials, factorial, alternating, naturalBelow, differenceBelow, integerSquares, integerBelow, numbers = TypeTheoryEnvironment["NumberTheory"]},
		squares[n_Integer?NonNegative] := Sum[k^2, {k, 0, n}];
		partialBinomials[n_Integer?NonNegative, a_Integer?NonNegative, m_Integer?NonNegative] := Sum[Binomial[n, k] a^k, {k, 0, m}];
		factorial[n_Integer?NonNegative] := Product[k, {k, n}];
		alternating[n_Integer?NonNegative] := Sum[(-1)^k, {k, 0, n}];
		naturalBelow[n_Integer?NonNegative] := Sum[k, {k, 0, n - 1}];
		differenceBelow[n_Integer?NonNegative, m_Integer?NonNegative] := Sum[k, {k, 0, n - m}];
		integerSquares[n_Integer] := Sum[k^2, {k, 0, n}];
		integerBelow[n_Integer] := Product[k + 1, {k, 1, n - 1}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment[numbers, Join @@ Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {squares, partialBinomials, factorial, alternating, naturalBelow, integerSquares, integerBelow}]]},
				{
					WeakHeadNormalForm[TypeTheoryTerm[squares[3], read]] === TypeTheoryTerm[14, read],
					WeakHeadNormalForm[TypeTheoryTerm[partialBinomials[3, 2, 3], read]] === TypeTheoryTerm[27, read],
					WeakHeadNormalForm[TypeTheoryTerm[factorial[5], read]] === TypeTheoryTerm[120, read],
					MatchQ[TypeTheoryType[TypeTheoryTerm[alternating, read]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> Integers], _]],
					MatchQ[TypeTheoryType[TypeTheoryTerm[naturalBelow, read]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> NonNegativeIntegers], _]],
					Map[Function[n, WeakHeadNormalForm[TypeTheoryTerm[naturalBelow[n], read]]], {0, 1, 4}] === Map[Function[value, TypeTheoryTerm[value, read]], {0, 0, 6}],
					MatchQ[TypeTheoryFormalize[differenceBelow, numbers], {TypeTheoryAxiom[differenceBelow, __, "Annotation" -> KeyValuePattern["NotRead" -> "Form"]]}],
					AllTrue[
						Flatten[Table[
							With[{n = n, square = integerSquares[n], below = integerBelow[n]}, {
								NormalForm[TypeTheoryTerm[If[integerSquares[n] == square, 1, 0], read]],
								NormalForm[TypeTheoryTerm[If[integerBelow[n] == below, 1, 0], read]]
							}],
							{n, -2, 4}
						]],
						Function[value, value === TypeTheoryTerm[1, read]]
					]
				}
			]
		]
	],
	True | {True, True, True, True, True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "Sum-and-Product-over-a-natural-range-read-as-recursions"
]

(* a sum or product from a literal l >= 2 is the one from 0 of If[k >= l, body, 0], or of 1 for a product, so that the
   body is read where k >= l, as (k - 2)! from 2 is; one to n - c of a natural n, c a literal, is the one from c of the
   body at k - c, a sum of natural numbers where the body at k - c is one, as the left factorial Sum[k!, {k, 0, n - 1}]
   is; each computes as Wolfram does, empty where the bound is below the start *)
VerificationTest[
	Block[{leftFactorialOf, squaresFromTwo, factorialsFromTwo, productFromTwo, sumBelowTwo, numbers = TypeTheoryEnvironment["NumberTheory"]},
		leftFactorialOf[n_Integer?NonNegative] := Sum[k!, {k, 0, n - 1}];
		squaresFromTwo[n_Integer?NonNegative] := Sum[k^2, {k, 2, n}];
		factorialsFromTwo[n_Integer?NonNegative] := Sum[(k - 2)!, {k, 2, n}];
		productFromTwo[n_Integer?NonNegative] := Product[k, {k, 2, n}];
		sumBelowTwo[n_Integer?NonNegative] := Sum[k, {k, 0, n - 2}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {leftFactorialOf, squaresFromTwo, factorialsFromTwo, productFromTwo, sumBelowTwo}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
						{
							Map[Function[definitions, MatchQ[definitions, {___, _TypeTheoryDefinition}]], reads],
							MatchQ[TypeTheoryType[TypeTheoryTerm[leftFactorialOf, read]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> NonNegativeIntegers], _]],
							AllTrue[Tuples[{symbols, {0, 1, 2, 5}}], Apply[Function[{function, argument}, With[{value = function[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
							]]]]
						}
					]
				]
			]
		]
	],
	True | {{True, True, True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "Sums-from-a-literal-above-1-or-to-n-minus-a-literal-read-from-0-or-1"
]

(* a condition on an argument that names an argument before it, k_Integer /; 1 <= k <= n after n_, is a condition of
   the whole definition, as Wolfram tests it with both names bound; a chain of comparisons, 1 <= k <= n or 1 < n <= 10,
   is the conjunction of its neighbors' comparisons; the conditions of the left side bound its names in the right side,
   as the conditions of an If bound them in its branches, so that n!/k! is Quotient[n!, k!] where k <= n, as in the Lah
   numbers Binomial[n - 1, k - 1] n!/k!; each decides as Wolfram computes it, and a condition that names an argument
   after it, which Wolfram tests with that name unbound, stays as it is written, the function an axiom *)
VerificationTest[
	Block[{lahNumber, binomialByChain, quotientWhereBounded, withinTen, laterArgument, numbers = TypeTheoryEnvironment["NumberTheory"]},
		lahNumber[n_Integer?Positive, k_Integer /; 1 <= k <= n] := Binomial[n - 1, k - 1] n!/k!;
		binomialByChain[n_Integer?NonNegative, k_Integer /; 0 <= k <= n] := n!/(k! (n - k)!);
		quotientWhereBounded[n_Integer?NonNegative, k_Integer?NonNegative] := If[k <= n, n!/k!, 0];
		withinTen[n_Integer] := 1 < n <= 10;
		laterArgument[k_Integer /; k <= n, n_Integer?NonNegative] := k;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {lahNumber, binomialByChain, quotientWhereBounded, withinTen}]},
				With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
					{
						Map[Function[definitions, MatchQ[definitions, {___, _TypeTheoryDefinition}]], reads],
						AllTrue[
							Join[
								Tuples[{{lahNumber}, {{1, 1}, {4, 2}, {5, 3}, {6, 6}}}],
								Tuples[{{binomialByChain}, {{0, 0}, {4, 2}, {6, 6}}}],
								Tuples[{{quotientWhereBounded}, {{0, 0}, {4, 2}, {2, 4}}}]
							],
							Apply[Function[{function, arguments}, With[{value = Apply[function, arguments]},
								Replace[arguments, {parts___} :> First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts] == value], read]]] === "true"]
							]]]
						],
						Map[Function[n, First[NormalForm[TypeTheoryTerm[DecideProposition[withinTen[n]], read]]]], {-1, 1, 2, 10, 11}],
						MatchQ[Last[TypeTheoryFormalize[laterArgument, numbers]], _TypeTheoryAxiom]
					}
				]
			]
		]
	],
	True | {{True, True, True, True}, True, {"false", "false", "true", "true", "false"}, True},
	SameTest -> MatchQ,
	TestID -> "Conditions-naming-arguments-before-them-and-chains-of-comparisons-bound-the-right-side"
]

(* a sum or product inside the body of another, as the number of the pairs i, j <= n with GCD[i, j] == 1, and one over
   several iterators, which is the one over the first of the one over the others, read as nested recursions, the inner
   bound naming the outer iterator, a natural number; Min of natural numbers in a bound, which the compiler leaves to
   the evaluator with the sum, is the If that picks one, as Delannoy's numbers sum to Min[m, n]; each computes as
   Wolfram does *)
VerificationTest[
	Block[{coprimePairsOf, nestedCoprimePairs, triangleProducts, productOfTriangles, delannoyNumber, numbers = TypeTheoryEnvironment["NumberTheory"]},
		coprimePairsOf[n_Integer?Positive] := Sum[If[GCD[i, j] == 1, 1, 0], {i, 1, n}, {j, 1, n}];
		nestedCoprimePairs[n_Integer?Positive] := Sum[Sum[If[GCD[i, j] == 1, 1, 0], {j, 1, n}], {i, 1, n}];
		triangleProducts[n_Integer?NonNegative] := Sum[i j, {i, 1, n}, {j, 1, i}];
		productOfTriangles[n_Integer?NonNegative] := Product[Sum[j, {j, 1, i}], {i, 1, n}];
		delannoyNumber[m_Integer?NonNegative, n_Integer?NonNegative] := Sum[Binomial[m, k] Binomial[n, k] 2^k, {k, 0, Min[m, n]}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {coprimePairsOf, nestedCoprimePairs, triangleProducts, productOfTriangles, delannoyNumber}]},
				With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
					{
						Map[Function[definitions, MatchQ[definitions, {___, _TypeTheoryDefinition}]], reads],
						MatchQ[TypeTheoryType[TypeTheoryTerm[triangleProducts, read]], TypeTheoryTerm[HoldPattern[NonNegativeIntegers -> NonNegativeIntegers], _]],
						AllTrue[
							Join[
								Tuples[{{coprimePairsOf, nestedCoprimePairs}, {{1}, {2}, {4}, {6}}}],
								Tuples[{{triangleProducts, productOfTriangles}, {{0}, {1}, {3}, {5}}}],
								Map[Function[arguments, {delannoyNumber, arguments}], {{0, 0}, {2, 3}, {3, 3}, {4, 1}}]
							],
							Apply[Function[{function, arguments}, With[{value = Apply[function, arguments]},
								Replace[arguments, {parts___} :> First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts] == value], read]]] === "true"]
							]]]
						]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "Sums-inside-sums-and-over-several-iterators-read-as-nested-recursions"
]

(* AllTrue, AnyTrue and NoneTrue of a predicate over a Range, which the compiler lowers to a loop, read as the
   propositions that every, some or no number of the range has it: a pure function's variable names the quantifier's,
   a function's name is called, the numbers are natural where the range and the predicate are, a predicate that names
   no local reads as one that does, and a variable step or a list other than Range stays opaque *)
VerificationTest[
	Block[{trialPrimeQ, squareQ, noSmallFactorQ, positivesQ, steppedQ, listedQ, closedQ, closedSlotQ, integers = TypeTheoryEnvironment["Integers"]},
		trialPrimeQ[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]];
		squareQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], #^2 == n &];
		noSmallFactorQ[n_Integer] := NoneTrue[Range[2, 5], Function[{d}, Mod[n, d] == 0]];
		positivesQ[l_Integer] := AllTrue[Range[l], Positive];
		steppedQ[n_Integer, step_Integer] := AllTrue[Range[0, n, step], EvenQ];
		listedQ[n_Integer] := AllTrue[{1, 2, n}, Function[d, d > 0]];
		closedQ[l_Integer] := AllTrue[Range[l], Function[d, d >= 1 || d == 1]];
		closedSlotQ[l_Integer] := NoneTrue[Range[l], # < 1 &];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			{
				TypeTheoryFormalize[trialPrimeQ, integers] === {TypeTheoryDefinition[trialPrimeQ, Function[{Typed[n, Integers]}, n > 1 && ForAll[{Typed[d, Integers]}, Implies[2 <= d && d <= n - 1, Mod[n, d] != 0]]]]},
				MatchQ[TypeTheoryFormalize[squareQ, integers], {TypeTheoryDefinition[squareQ, Function[{Typed[n, NonNegativeIntegers]}, Exists[{Typed[k_, NonNegativeIntegers]}, 0 <= k_ && k_ <= n && k_^2 == n]]]}],
				TypeTheoryFormalize[noSmallFactorQ, integers] === {TypeTheoryDefinition[noSmallFactorQ, Function[{Typed[n, Integers]}, ForAll[{Typed[d, Integers]}, Implies[2 <= d && d <= 5, ! Mod[n, d] == 0]]]]},
				MatchQ[TypeTheoryFormalize[positivesQ, integers], {TypeTheoryDefinition[positivesQ, Function[{Typed[l, Integers]}, ForAll[{Typed[k_, Integers]}, Implies[1 <= k_ && k_ <= l, k_ > 0]]]]}],
				MatchQ[TypeTheoryFormalize[steppedQ, integers], {___, TypeTheoryAxiom[steppedQ, __, "Annotation" -> KeyValuePattern["NotRead" -> "Form"]]}],
				MatchQ[TypeTheoryFormalize[listedQ, integers], {___, TypeTheoryAxiom[listedQ, __, "Annotation" -> KeyValuePattern["NotRead" -> "Form"]]}],
				MatchQ[TypeTheoryFormalize[closedQ, integers], {TypeTheoryDefinition[closedQ, Function[{Typed[l, Integers]}, ForAll[{Typed[d, _]}, Implies[1 <= d && d <= l, d >= 1 || d == 1]]]]}],
				MatchQ[TypeTheoryFormalize[closedSlotQ, integers], {TypeTheoryDefinition[closedSlotQ, Function[{Typed[l, Integers]}, ForAll[{Typed[k_, _]}, Implies[1 <= k_ && k_ <= l, ! k_ < 1]]]]}]
			}
		]
	],
	True | {True, True, True, True, True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "AllTrue-AnyTrue-and-NoneTrue-over-a-Range-read-as-quantified-propositions"
]

(* a quantifier over a Range inside the predicate of another reads as a proposition inside the other's: the inner
   variable is natural where its range and its predicate are, the outer variable counted natural where the outer
   quantifier is, so that two sums of squares from 0 are natural throughout, a range to n - 1 makes both integers, and
   an inner quantifier whose predicate names an outer integer is one too *)
VerificationTest[
	Block[{twoSquaresQ, noProductQ, offsetQ, integers = TypeTheoryEnvironment["Integers"]},
		twoSquaresQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], Function[a, AnyTrue[Range[a, n], Function[b, a^2 + b^2 == n]]]];
		noProductQ[n_Integer] := AllTrue[Range[2, n - 1], Function[d, AllTrue[Range[2, n - 1], Function[e, d e != n]]]];
		offsetQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], Function[a, a - 1 == 0 || NoneTrue[Range[n], Function[b, a b == n]]]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			{
				TypeTheoryFormalize[twoSquaresQ, integers] === {TypeTheoryDefinition[twoSquaresQ, Function[{Typed[n, NonNegativeIntegers]},
					Exists[{Typed[a, NonNegativeIntegers]}, 0 <= a && a <= n && Exists[{Typed[b, NonNegativeIntegers]}, a <= b && b <= n && a^2 + b^2 == n]]
				]]},
				TypeTheoryFormalize[noProductQ, integers] === {TypeTheoryDefinition[noProductQ, Function[{Typed[n, Integers]},
					ForAll[{Typed[d, Integers]}, Implies[2 <= d && d <= n - 1, ForAll[{Typed[e, Integers]}, Implies[2 <= e && e <= n - 1, d e != n]]]]
				]]},
				TypeTheoryFormalize[offsetQ, integers] === {TypeTheoryDefinition[offsetQ, Function[{Typed[n, NonNegativeIntegers]},
					Exists[{Typed[a, Integers]}, 0 <= a && a <= n && (a - 1 == 0 || ForAll[{Typed[b, Integers]}, Implies[1 <= b && b <= n, ! a b == n]])]
				]]}
			}
		]
	],
	True | {True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-range-quantifier-inside-another's-predicate-reads-as-a-proposition-inside-the-other's"
]

(* the readings of AllTrue, AnyTrue and NoneTrue over a Range are decided where their predicates are, by the instances
   of TypeTheoryEnvironment["NumberTheory"] that decide a statement over a range of natural numbers or of integers, so
   that DecideProposition computes each as Wolfram does: a predicate named by its symbol, a quantifier inside another's predicate,
   a bound that is the integer square root, and trial division and the quadratic residues, whose variables are
   integers; the arguments of each call are put into the held DecideProposition *)
VerificationTest[
	Block[{squareDivisorQ, squareFreeUpToQ, noDivisorQ, twoSquaresBelowRootQ, trialDivisionQ, quadraticResidueQ, numbers = TypeTheoryEnvironment["NumberTheory"]},
		squareDivisorQ[n_Integer?NonNegative] := AnyTrue[Range[2, n], Function[d, Divisible[n, d^2]]];
		squareFreeUpToQ[n_Integer?NonNegative] := AllTrue[Range[1, n], SquareFreeQ];
		noDivisorQ[n_Integer?NonNegative] := NoneTrue[Range[2, n], Function[d, Divisible[n + 1, d]]];
		twoSquaresBelowRootQ[n_Integer?NonNegative] := AnyTrue[Range[0, Floor[Sqrt[n]]], IntegerQ[Sqrt[n - #^2]] &];
		trialDivisionQ[n_Integer] := n > 1 && AllTrue[Range[2, n - 1], Function[d, Mod[n, d] != 0]];
		quadraticResidueQ[a_Integer?NonNegative, p_Integer?Positive] := AnyTrue[Range[0, p - 1], Function[x, Mod[x^2, p] == Mod[a, p]]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[entry, With[{function = First[entry]}, With[{environment = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[function, numbers]]},
					Map[
						Function[arguments, Replace[arguments, {parts___} :>
							First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts]], environment]]] === If[function[parts], "true", "false"]
						]],
						Last[entry]
					]
				]]],
				{
					{squareDivisorQ, {{6}, {8}, {12}}},
					{squareFreeUpToQ, {{3}, {4}}},
					{noDivisorQ, {{4}, {6}, {8}}},
					{twoSquaresBelowRootQ, {{3}, {5}, {13}, {21}}},
					{trialDivisionQ, {{-3}, {1}, {7}, {9}}},
					{quadraticResidueQ, {{2, 7}, {3, 7}, {4, 11}}}
				}
			]
		]
	],
	True | {{True, True, True}, {True, True}, {True, True, True}, {True, True, True, True}, {True, True, True, True}, {True, True, True}},
	SameTest -> MatchQ,
	TestID -> "AllTrue-AnyTrue-and-NoneTrue-readings-are-decided-in-NumberTheory"
]

(* Naturals, the exported name of NonNegativeIntegers, gives the same reading in a type given to TypeTheoryFormalize: a
   recursion on a natural number, where the type naming Naturals once made it an axiom *)
VerificationTest[
	Module[{naturalsTyped},
		naturalsTyped[0] = 0;
		naturalsTyped[n_Integer] := n + naturalsTyped[n - 1];
		{
			Head /@ TypeTheoryFormalize[naturalsTyped, "Machine", "Meaning" -> "Function", "Type" -> (Naturals -> Naturals)],
			Head /@ TypeTheoryFormalize[Typed[naturalsTyped, Naturals -> Naturals], "Machine", "Meaning" -> "Function"],
			TypeTheoryFormalize[naturalsTyped, "Machine", "Meaning" -> "Function", "Type" -> (Naturals -> Naturals)] ===
				TypeTheoryFormalize[naturalsTyped, "Machine", "Meaning" -> "Function", "Type" -> (NonNegativeIntegers -> NonNegativeIntegers)]
		}
	],
	{{TypeTheoryDefinition}, {TypeTheoryDefinition}, True},
	TestID -> "A-type-given-with-Naturals-reads-as-with-NonNegativeIntegers"
]

(* a recursion that no reading translates, whose argument every call decreases as TypeTheoryTermination proves in the
   environment, is read through fuel: the recursion on a natural number k whose value at k + 1 is the clauses with each
   call the value at k, at x + 1 for the decreasing argument x, which never runs out. Euclid's algorithm, repeated
   squaring and halving compute as Wolfram does; trapped, whose decrease is not proved as n - 5 == 0 is no hypothesis
   of natural numbers, stays an axiom; countdown, whose decrease is proved, computes as Wolfram does too, its n - 5
   read in the integers, where the natural numbers' subtraction would stop at 0 *)
VerificationTest[
	Block[{euclidean, squaring, halving, trapped, countdown, numbers = TypeTheoryEnvironment["NumberTheory"]},
		euclidean[a_, 0] := a;
		euclidean[a_, b_] := euclidean[b, Mod[a, b]];
		squaring[a_, 0, m_] := Mod[1, m];
		squaring[a_, n_, m_] := If[EvenQ[n], Mod[squaring[a, Quotient[n, 2], m]^2, m], Mod[a squaring[a, n - 1, m], m]];
		halving[n_] := If[n <= 1, 0, halving[Quotient[n, 2]] + 1];
		trapped[n_] := If[n - 5 == 0, 0, trapped[n - 1]];
		countdown[n_] := If[n - 5 == 0, 0, If[n == 0, 1, countdown[n - 1]]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{euclideanRead = TypeTheoryFormalize[euclidean, numbers]},
				With[
					{
						euclideans = TypeTheoryEnvironment[numbers, euclideanRead],
						squarings = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[squaring, numbers]],
						halvings = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[halving, numbers]],
						countdowns = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[countdown, numbers]]
					},
					{
						MatchQ[euclideanRead, {___, TypeTheoryDefinition[euclidean, HoldPattern[Function[{Typed[_, NonNegativeIntegers], Typed[_, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][_, _, _, _ + 1][_, _]]]]}],
						{TypeTheoryType[TypeTheoryTerm[euclidean, euclideans]], TypeTheoryType[TypeTheoryTerm[squaring, squarings]]} ===
							{TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers, euclideans], TypeTheoryTerm[Integers -> NonNegativeIntegers -> Integers -> Integers, squarings]},
						Table[euclidean[x, y], {x, {0, 3, 12, 35}}, {y, {0, 4, 18, 21}}] ===
							Table[With[{x = x, y = y}, Replace[NormalForm[TypeTheoryTerm[euclidean[x, y], euclideans]], TypeTheoryTerm[value_, _] :> value]], {x, {0, 3, 12, 35}}, {y, {0, 4, 18, 21}}],
						AllTrue[
							Flatten[Table[With[{x = x, y = y, z = z, value = squaring[x, y, z]}, NormalForm[TypeTheoryTerm[If[squaring[x, y, z] == value, 1, 0], squarings]]], {x, {2, 3}}, {y, {0, 5, 6, 9}}, {z, {7, 10}}]],
							Function[value, value === TypeTheoryTerm[1, squarings]]
						],
						Table[halving[x], {x, 0, 9}] === Table[With[{x = x}, Replace[NormalForm[TypeTheoryTerm[halving[x], halvings]], TypeTheoryTerm[value_, _] :> value]], {x, 0, 9}],
						Replace[Last[TypeTheoryFormalize[trapped, numbers]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation["NotRead"], _ -> None}],
						Table[countdown[x], {x, 0, 8}] === Table[With[{x = x}, Replace[NormalForm[TypeTheoryTerm[countdown[x], countdowns]], TypeTheoryTerm[value_, _] :> value]], {x, 0, 8}]
					}
				]
			]
		]
	],
	True | {True, True, True, True, True, "Recursion", True},
	SameTest -> MatchQ,
	TestID -> "A-recursion-by-a-decreasing-argument-is-read-through-fuel"
]


(* a difference of natural numbers that may be negative is read in the integers, as Wolfram computes it: fiveAway's
   n - 5 == 0 is false at 3, where the natural numbers' subtraction would give 0 == 0. A difference known not to be
   negative stays the natural numbers': y - x where x <= y, n - 1 after below[0] and m - 1 for m_Integer?Positive, so
   that the values stay natural numbers; where the environment declares no integers, a difference that may be
   negative is not read *)
VerificationTest[
	Block[{fiveAway, gap, below, decrement, numbers = TypeTheoryEnvironment["NumberTheory"]},
		fiveAway[n_Integer?NonNegative] := If[n - 5 == 0, 0, 1];
		gap[x_Integer?NonNegative, y_Integer?NonNegative] := If[x <= y, y - x, x - y];
		below[0] := 0;
		below[n_Integer?NonNegative] := n - 1;
		decrement[m_Integer?Positive] := m - 1;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryEnvironment[numbers, Join @@ Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {fiveAway, gap, below, decrement}]]},
				{
					Table[fiveAway[n], {n, 0, 7}] === Table[With[{n = n}, Replace[NormalForm[TypeTheoryTerm[fiveAway[n], read]], TypeTheoryTerm[value_, _] :> value]], {n, 0, 7}],
					Table[gap[x, y], {x, 0, 3}, {y, 0, 3}] === Table[With[{x = x, y = y}, Replace[NormalForm[TypeTheoryTerm[gap[x, y], read]], TypeTheoryTerm[value_, _] :> value]], {x, 0, 3}, {y, 0, 3}],
					Table[below[n], {n, 0, 4}] === Table[With[{n = n}, Replace[NormalForm[TypeTheoryTerm[below[n], read]], TypeTheoryTerm[value_, _] :> value]], {n, 0, 4}],
					Map[Function[symbol, TypeTheoryType[TypeTheoryTerm[symbol, read]]], {fiveAway, gap, below}] ===
						Map[Function[type, TypeTheoryTerm[type, read]], {NonNegativeIntegers -> NonNegativeIntegers, NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers, NonNegativeIntegers -> NonNegativeIntegers}],
					MatchQ[TypeTheoryType[TypeTheoryTerm[decrement, read]], TypeTheoryTerm[HoldPattern[Subtype[_] -> NonNegativeIntegers], _]],
					Replace[Last[TypeTheoryFormalize[fiveAway, "Prelude"]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation["NotRead"], _ -> None}]
				}
			]
		]
	],
	True | {True, True, True, True, True, "Form"},
	SameTest -> MatchQ,
	TestID -> "A-difference-of-natural-numbers-that-may-be-negative-is-read-in-the-integers"
]

(* clauses none of which matches every argument but whose conditions cover the natural numbers read through fuel: the
   sum of the decimal digits and the binary length after a literal 0 and n_Integer?Positive, repeated squaring whose base
   every clause tests NonNegative, a natural number of the fuel, and Pascal's rule in three clauses, its n - 1 and k - 1
   read under Positive[n] && Positive[k]; each computes as Wolfram does. A chain whose conditions leave 6 and above to no
   clause stays an axiom. *)
VerificationTest[
	Block[{digitsAdded, bitsCounted, squaredPower, pascalClauses, uncovered, numbers = TypeTheoryEnvironment["NumberTheory"]},
		digitsAdded[0] = 0;
		digitsAdded[n_Integer?Positive] := Mod[n, 10] + digitsAdded[Quotient[n, 10]];
		bitsCounted[0] = 0;
		bitsCounted[n_Integer?Positive] := 1 + bitsCounted[Quotient[n, 2]];
		squaredPower[a_Integer?NonNegative, 0] := 1;
		squaredPower[a_Integer?NonNegative, n_Integer?Positive] := If[EvenQ[n], squaredPower[a, Quotient[n, 2]]^2, a squaredPower[a, n - 1]];
		pascalClauses[n_Integer?NonNegative, 0] := 1;
		pascalClauses[0, k_Integer?Positive] := 0;
		pascalClauses[n_Integer?Positive, k_Integer?Positive] := pascalClauses[n - 1, k - 1] + pascalClauses[n - 1, k];
		uncovered[0] = 0;
		uncovered[n_Integer /; 1 <= n <= 5] := uncovered[n - 1] + 1;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					digits = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[digitsAdded, numbers]],
					bits = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[bitsCounted, numbers]],
					powers = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[squaredPower, numbers]],
					pascals = TypeTheoryEnvironment[numbers, TypeTheoryFormalize[pascalClauses, numbers]]
				},
				{
					Map[Function[n, digitsAdded[n]], {0, 7, 99, 1234}] ===
						Map[Function[argument, With[{n = argument}, Replace[NormalForm[TypeTheoryTerm[digitsAdded[n], digits]], TypeTheoryTerm[value_, _] :> value]]], {0, 7, 99, 1234}],
					Map[Function[n, bitsCounted[n]], {0, 1, 8, 255}] ===
						Map[Function[argument, With[{n = argument}, Replace[NormalForm[TypeTheoryTerm[bitsCounted[n], bits]], TypeTheoryTerm[value_, _] :> value]]], {0, 1, 8, 255}],
					Table[squaredPower[a, n], {a, {0, 2, 3}}, {n, {0, 1, 5, 8}}] ===
						Table[With[{a = a, n = n}, Replace[NormalForm[TypeTheoryTerm[squaredPower[a, n], powers]], TypeTheoryTerm[value_, _] :> value]], {a, {0, 2, 3}}, {n, {0, 1, 5, 8}}],
					Table[pascalClauses[n, k], {n, {0, 1, 4, 6}}, {k, {0, 1, 2, 5, 7}}] ===
						Table[With[{n = n, k = k}, Replace[NormalForm[TypeTheoryTerm[pascalClauses[n, k], pascals]], TypeTheoryTerm[value_, _] :> value]], {n, {0, 1, 4, 6}}, {k, {0, 1, 2, 5, 7}}],
					{TypeTheoryType[TypeTheoryTerm[squaredPower, powers]], TypeTheoryType[TypeTheoryTerm[pascalClauses, pascals]]} ===
						{TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers, powers], TypeTheoryTerm[NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers, pascals]},
					Replace[Last[TypeTheoryFormalize[uncovered, numbers]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation["NotRead"], _ -> None}]
				}
			]
		]
	],
	True | {True, True, True, True, True, "Recursion"},
	SameTest -> MatchQ,
	TestID -> "Clauses-whose-conditions-cover-the-natural-numbers-are-read-through-fuel"
]

(* the natural number of an element of a subtype, n〚"n"〛 of n_Integer?Positive, is a natural number, so a sum up to it
   is a recursion on it, and the part is no call: the sum of the divisors computes. A call of a function whose parameter
   is of the same subtype passes the element itself, so that a perfect number is one whose divisors sum to twice it; a
   call of one on a smaller subtype, n > 1, has no value that types *)
VerificationTest[
	Block[{divisorTotal, perfectNumberQ, squaresFromOne, belowTwo, callsBelowTwo, numbers = TypeTheoryEnvironment["NumberTheory"]},
		divisorTotal[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, 1, n}];
		perfectNumberQ[n_Integer?Positive] := divisorTotal[n] == 2 n;
		squaresFromOne[n_Integer?Positive] := Sum[k^2, {k, 1, n}];
		belowTwo[n_Integer /; n > 1] := n - 1;
		callsBelowTwo[n_Integer?Positive] := belowTwo[n];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{declarations = DeleteDuplicates[Join @@ Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {perfectNumberQ, squaresFromOne}]]},
				With[{read = TypeTheoryEnvironment[numbers, declarations]},
					{
						FreeQ[declarations, _TypeTheoryAxiom],
						Map[Function[argument, With[{n = argument}, NormalForm[TypeTheoryTerm[divisorTotal[n], read]]]], {1, 6, 12}] === Map[Function[value, TypeTheoryTerm[value, read]], {1, 12, 28}],
						NormalForm[TypeTheoryTerm[squaresFromOne[4], read]] === TypeTheoryTerm[30, read],
						Map[Function[argument, With[{n = argument}, TypeTheoryDetermine[perfectNumberQ[n], read, ProgressReporting -> False]["Status"]]], {6, 12}],
						MatchQ[Last[TypeTheoryFormalize[callsBelowTwo, numbers]], TypeTheoryAxiom[callsBelowTwo, __, "Annotation" -> KeyValuePattern["NotRead" -> "Type"]]]
					}
				]
			]
		]
	],
	True | {True, True, True, {"Proved", "Refuted"}, True},
	SameTest -> MatchQ,
	TestID -> "A-sum-up-to-an-element-of-a-subtype-is-read-and-the-element-is-passed-to-a-function-on-the-subtype"
]

(* idioms of counting and rounding are read as the forms they equal on the integers: Boole[c] as If[c, 1, 0],
   Floor[n/2] as Quotient[n, 2], Ceiling[n/2] as Quotient[n + 1, 2], Total[Table[...]] as a Sum, and the number of the
   elements of a Range with a property, by Length[Select[...]] with a named or a pure function or by Count, as a sum of
   If[..., 1, 0]; a recursion on Floor[n/2] is read through fuel, and each computes as Wolfram does. Ceiling[x/2] of a
   real number is no quotient of integers, and stays *)
VerificationTest[
	Block[{divisorCountByBoole, divisorCountBySelect, divisorCountBySlot, divisorCountByCount, halfDown, halfUp, cubesTotal, binaryDigits, realHalfUp, numbers = TypeTheoryEnvironment["NumberTheory"]},
		divisorCountByBoole[n_Integer?Positive] := Sum[Boole[Divisible[n, d]], {d, 1, n}];
		divisorCountBySelect[n_Integer?Positive] := Length[Select[Range[n], Function[d, Divisible[n, d]]]];
		divisorCountBySlot[n_Integer?Positive] := Length[Select[Range[n], Divisible[n, #] &]];
		divisorCountByCount[n_Integer?Positive] := Count[Range[n], d_ /; Divisible[n, d]];
		halfDown[n_Integer?NonNegative] := Floor[n/2];
		halfUp[n_Integer?NonNegative] := Ceiling[n/2];
		cubesTotal[n_Integer?NonNegative] := Total[Table[k^3, {k, n}]];
		binaryDigits[0] = 0;
		binaryDigits[n_Integer?Positive] := 1 + binaryDigits[Floor[n/2]];
		realHalfUp[x_Real] := Ceiling[x/2];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {divisorCountByBoole, divisorCountBySelect, divisorCountBySlot, divisorCountByCount, halfDown, halfUp, cubesTotal, binaryDigits}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {1, 7, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]}, NormalForm[TypeTheoryTerm[function[argument], read]] === TypeTheoryTerm[value, read]]]]
							]
						],
						FreeQ[WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[WolframInstitute`TypeTheory`PackageScope`definitionStatements[realHalfUp]], Quotient]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True, True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "Idioms-of-counting-and-rounding-read-as-the-sums-and-quotients-they-equal"
]

(* Nest[f, x, n] is the recursion on n of f from x, and Fold[f, x, Range[n]] the one that folds in 1, ..., n, or 0, ..., n
   for Range[0, n]; f is a named or a pure function or a name, as Times. Each computes as Wolfram does, of the natural
   numbers where its parts are and else of the integers; a Fold over a Range from 2 is not read *)
VerificationTest[
	Block[{powerByNest, mersenneByNest, factorialByFold, squaresByFold, triangleFromZero, productFromTwo, numbers = TypeTheoryEnvironment["NumberTheory"]},
		powerByNest[a_Integer, n_Integer?NonNegative] := Nest[Function[x, a x], 1, n];
		mersenneByNest[n_Integer?NonNegative] := Nest[2 # + 1 &, 0, n];
		factorialByFold[n_Integer?NonNegative] := Fold[Times, 1, Range[n]];
		squaresByFold[n_Integer?NonNegative] := Fold[Function[{acc, k}, acc + k^2], 0, Range[n]];
		triangleFromZero[n_Integer?NonNegative] := Fold[#1 + #2 &, 0, Range[0, n]];
		productFromTwo[n_Integer?NonNegative] := Fold[Times, 1, Range[2, n]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {powerByNest, mersenneByNest, factorialByFold, squaresByFold, triangleFromZero}]},
				With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
					{
						Map[Function[declarations, MatchQ[Last[declarations], _TypeTheoryDefinition]], reads],
						MatchQ[TypeTheoryType[TypeTheoryTerm[powerByNest, read]], TypeTheoryTerm[HoldPattern[Integers -> NonNegativeIntegers -> Integers], _]],
						NormalForm[TypeTheoryTerm[If[powerByNest[-2, 3] == -8, 1, 0], read]] === TypeTheoryTerm[1, read],
						Map[Function[symbol, With[{value = symbol[5]}, NormalForm[TypeTheoryTerm[symbol[5], read]] === TypeTheoryTerm[value, read]]], {mersenneByNest, factorialByFold, squaresByFold, triangleFromZero}],
						MatchQ[TypeTheoryFormalize[productFromTwo, numbers], {___, TypeTheoryAxiom[productFromTwo, __, "Annotation" -> KeyValuePattern["NotRead" -> "Form"]]}]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True}, True, True, {True, True, True, True}, True},
	SameTest -> MatchQ,
	TestID -> "Nest-and-Fold-over-a-Range-read-as-recursions"
]

(* an exact quotient, x/k where the conditions it is under say that k divides x, is read as Quotient[x, k], which it
   equals there: n/2 under EvenQ[n] and where OddQ[n] fails, (n - 1)/2 where OddQ[n] holds, n/3 under Divisible[n, 3],
   and a recursion on n/2 under EvenQ, read through fuel; each computes as Wolfram does, which Decide of the equation
   checks, as halvesByWhich is read in the integers, where n - 1 is, and an integer's normal form is no literal. n/2
   under no condition, and x/2 of a real number x where OddQ[x] fails, are no quotients of integers, and stay *)
VerificationTest[
	Block[{collatzStep, collatzByOddQ, halvesByWhich, thirdOfMultiple, halvingSteps, halfOfAny, realHalf, numbers = TypeTheoryEnvironment["NumberTheory"]},
		collatzStep[n_Integer?Positive] := If[EvenQ[n], n/2, 3 n + 1];
		collatzByOddQ[n_Integer?Positive] := If[OddQ[n], 3 n + 1, n/2];
		halvesByWhich[n_Integer?NonNegative] := Which[OddQ[n], (n - 1)/2, True, n/2];
		thirdOfMultiple[n_Integer?NonNegative] := If[Divisible[n, 3], n/3, n];
		halvingSteps[0] = 0;
		halvingSteps[n_Integer?Positive] := If[EvenQ[n], 1 + halvingSteps[n/2], 1 + halvingSteps[n - 1]];
		halfOfAny[n_Integer] := n/2;
		realHalf[x_Real] := If[OddQ[x], 0, x/2];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {collatzStep, collatzByOddQ, halvesByWhich, thirdOfMultiple, halvingSteps}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {1, 6, 7, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]}, First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"]]]
							]
						],
						Map[
							Function[symbol, FreeQ[WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]], Quotient]],
							{halfOfAny, realHalf}
						]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True}, True, {True, True}},
	SameTest -> MatchQ,
	TestID -> "An-exact-quotient-reads-as-the-quotient-of-integers-it-equals-under-its-conditions"
]

(* a polynomial of integers over a literal k that divides it at every integer, as k does at every tuple of residues,
   is read as the quotient under no condition: the triangular numbers, the sums of the squares, the pairs of n, an
   integer, (n^3 - n)/6 and a b (a + b)/2 of two integers, and the triangular numbers summed over an iterator from 1,
   which is an integer inside its sum; with powers of literals to natural exponents, Jacobsthal's numbers
   (2^n - (-1)^n)/3 and the repunits (10^n - 1)/9 of a natural n; Floor and Ceiling of a product over a literal,
   Floor[3 n/4], held 3 (n/4), and Ceiling[2 n/3], read by its factors too; each computes as Wolfram does.
   n (n + 2)/2, odd at 1, a quotient of a real number, (4^n - 1)/3 of an integer n, a rational where n < 0, and
   (2^n + 1)/3, 5/3 at 2, stay *)
VerificationTest[
	Block[{triangularNumber, squaresSummed, pairsOf, cubeLessSelf, pairProduct, tetrahedralNumber, jacobsthalNumber, repunitNumber, threeQuartersDown, twoThirdsUp, notAlwaysEven, realTriangular, integerExponentThirds, notAlwaysThirds, numbers = TypeTheoryEnvironment["NumberTheory"]},
		triangularNumber[n_Integer?NonNegative] := n (n + 1)/2;
		squaresSummed[n_Integer?NonNegative] := n (n + 1) (2 n + 1)/6;
		pairsOf[n_Integer] := n (n - 1)/2;
		cubeLessSelf[n_Integer] := (n^3 - n)/6;
		pairProduct[a_Integer, b_Integer] := a b (a + b)/2;
		tetrahedralNumber[n_Integer?NonNegative] := Sum[k (k + 1)/2, {k, n}];
		jacobsthalNumber[n_Integer?NonNegative] := (2^n - (-1)^n)/3;
		repunitNumber[n_Integer?NonNegative] := (10^n - 1)/9;
		threeQuartersDown[n_Integer?NonNegative] := Floor[3 n/4];
		twoThirdsUp[n_Integer?NonNegative] := Ceiling[2 n/3];
		notAlwaysEven[n_Integer] := n (n + 2)/2;
		realTriangular[x_Real] := x (x + 1)/2;
		integerExponentThirds[n_Integer] := (4^n - 1)/3;
		notAlwaysThirds[n_Integer?NonNegative] := (2^n + 1)/3;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					cases = {
						{triangularNumber, {{0}, {1}, {7}, {12}}},
						{squaresSummed, {{0}, {1}, {7}, {12}}},
						{pairsOf, {{-3}, {0}, {1}, {8}}},
						{cubeLessSelf, {{-4}, {0}, {5}, {11}}},
						{pairProduct, {{-3, 5}, {1, 1}, {2, 7}, {6, -6}}},
						{tetrahedralNumber, {{0}, {1}, {4}, {9}}},
						{jacobsthalNumber, {{0}, {1}, {5}, {10}}},
						{repunitNumber, {{0}, {1}, {4}, {7}}},
						{threeQuartersDown, {{0}, {3}, {7}, {13}}},
						{twoThirdsUp, {{0}, {1}, {5}, {12}}}
					}
				},
				With[{reads = Map[Function[entry, With[{symbol = First[entry]}, TypeTheoryFormalize[symbol, numbers]]], cases]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition] && ! FreeQ[read, Quotient]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							Map[
								Apply[Function[{function, argumentsList},
									AllTrue[argumentsList, Function[arguments,
										With[{value = function @@ arguments},
											Replace[arguments, {parts___} :> First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts] == value], read]]]] === "true"
										]
									]]
								]],
								cases
							]
						],
						Map[
							Function[symbol, FreeQ[WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]], Quotient]],
							{notAlwaysEven, realTriangular, integerExponentThirds, notAlwaysThirds}
						]
					}
				]
			]
		]
	],
	True | {ConstantArray[True, 10], ConstantArray[True, 10], ConstantArray[True, 4]},
	SameTest -> MatchQ,
	TestID -> "A-polynomial-over-a-literal-that-divides-it-at-every-integer-reads-as-a-quotient"
]

(* a Do loop that accumulates the one local of a Module is read as the Fold or Nest it computes: s += k, s *= k and a
   conditional s++ over {k, n}, {k, 1, n} or {k, 0, n}, s = 2 s + 1 over {n} with a result s + 1, and an update with
   idioms of its own, Boole and an exact quotient; each computes as Wolfram does. A loop over a list, one that assigns
   another name, one whose result binds the local again, and one over a bound of no integer, stay *)
VerificationTest[
	Block[{sumByDo, factorialByDo, divisorCountByDo, doublingByDo, halvesByDo, listByDo, otherByDo, rebindByDo, realByDo, numbers = TypeTheoryEnvironment["NumberTheory"]},
		sumByDo[n_Integer?NonNegative] := Module[{s = 0}, Do[s += k, {k, n}]; s];
		factorialByDo[n_Integer?NonNegative] := Module[{s}, s = 1; Do[s *= k, {k, 1, n}]; s];
		divisorCountByDo[n_Integer?Positive] := Module[{s = 0}, Do[If[Divisible[n, k], s++], {k, n}]; s];
		doublingByDo[n_Integer?NonNegative] := Module[{s = 1}, Do[s = 2 s + 1, {n}]; s + 1];
		halvesByDo[n_Integer?NonNegative] := Module[{s = 0}, Do[If[EvenQ[k], s += k/2, s += Boole[k > 2]], {k, 0, n}]; s];
		listByDo[n_Integer] := Module[{s = 0}, Do[s += k, {k, {1, 2, n}}]; s];
		otherByDo[n_Integer] := Module[{s = 0}, Do[t = k; s += t, {k, n}]; s];
		rebindByDo[n_Integer] := Module[{s = 0}, Do[s += k, {k, n}]; Table[s, {s, 2}]];
		realByDo[x_Real] := Module[{s = 0}, Do[s += k, {k, x}]; s];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {sumByDo, factorialByDo, divisorCountByDo, doublingByDo, halvesByDo}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {1, 6, 7, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]}, NormalForm[TypeTheoryTerm[function[argument], read]] === TypeTheoryTerm[value, read]]]]
							]
						],
						Map[
							Function[symbol, ! FreeQ[WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]], Do]],
							{listByDo, otherByDo, rebindByDo, realByDo}
						]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True}, True, {True, True, True, True}},
	SameTest -> MatchQ,
	TestID -> "A-loop-that-accumulates-a-local-reads-as-the-Fold-or-Nest-it-computes"
]

(* a loop that updates several locals is read as the Nest or Fold of the tuple of their values: {a, b} = {b, a + b} of
   the values before it, b = a + b; a = b - a in order, three locals, a conditional update of two that makes one
   negative, and a While over a counter that one statement steps by 1, before or after the others: k < n from 0, k <= n
   from 1, and i > 0 from n down; each computes as Wolfram does, compared by DecideProposition since a reading in the integers has no literal normal
   form. A loop that prints, a While whose test is no counter, Euclid's, and one whose counter steps by 2 stay *)
VerificationTest[
	Block[{fibonacciByDo, fibonacciByWhile, fibonacciBySteps, tribonacciByDo, evenExcessByDo, countUpByWhile, squaresByWhile, countDownByWhile, printingByDo, euclidByWhile, evenSumByWhile, numbers = TypeTheoryEnvironment["NumberTheory"]},
		fibonacciByDo[n_Integer?NonNegative] := Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}, {n}]; a];
		fibonacciByWhile[n_Integer?NonNegative] := Module[{a = 0, b = 1, k = 0}, While[k < n, {a, b} = {b, a + b}; k++]; a];
		fibonacciBySteps[n_Integer?NonNegative] := Module[{a, b}, a = 0; b = 1; Do[b = a + b; a = b - a, {n}]; a];
		tribonacciByDo[n_Integer?NonNegative] := Module[{a = 0, b = 0, c = 1}, Do[{a, b, c} = {b, c, a + b + c}, {n}]; a];
		evenExcessByDo[n_Integer?NonNegative] := Module[{s = 0, c = 0}, Do[If[EvenQ[k], s += k; c++, c--], {k, n}]; c - s];
		countUpByWhile[n_Integer?NonNegative] := Module[{s = 0, k = 0}, While[k < n, k++; s += k]; s];
		squaresByWhile[n_Integer?NonNegative] := Module[{k = 1, s = 0}, While[k <= n, s += k^2; k = k + 1]; s];
		countDownByWhile[n_Integer?NonNegative] := Module[{i = n, s = 0}, While[i > 0, s += i; i--]; s];
		printingByDo[n_Integer?NonNegative] := Module[{a = 0, b = 1}, Do[{a, b} = {b, a + b}; Print[a], {n}]; a];
		euclidByWhile[x0_Integer?NonNegative, y0_Integer?NonNegative] := Module[{x = x0, y = y0}, While[y != 0, {x, y} = {y, Mod[x, y]}]; x];
		evenSumByWhile[n_Integer?NonNegative] := Module[{s = 0, k = 0}, While[k < n, s += k; k += 2]; s];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {fibonacciByDo, fibonacciByWhile, fibonacciBySteps, tribonacciByDo, evenExcessByDo, countUpByWhile, squaresByWhile, countDownByWhile}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {0, 1, 7, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
								]]]
							]
						],
						Map[
							Function[symbol, ! FreeQ[WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]], Do | While]],
							{printingByDo, euclidByWhile, evenSumByWhile}
						]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True, True, True, True}, True, {True, True, True}},
	SameTest -> MatchQ,
	TestID -> "A-loop-that-updates-several-locals-reads-as-the-Nest-or-Fold-of-their-tuple"
]

(* a While loop whose test is no counter is the recursion on its locals that steps them while the test holds and gives
   the result after, read through fuel where a natural number of them decreases at each step: the digit sum and the
   reversed digits step m to Quotient[m, 10] while m > 0, Euclid's {x, y} = {y, Mod[x, y]} while y != 0, the leading
   digit while m > 9, the remainder and the quotient by subtraction m -= 3 while m >= 3 and m -= d while m >= d, where
   the test keeps m a natural number, and the sum of the negated digits takes a local below 0, which an integer holds;
   each computes as Wolfram does. A loop that never ends stays *)
VerificationTest[
	Block[{digitSumByLoop, euclidByLoop, reversedDigitsByLoop, leadingDigitByLoop, remainderByLoop, quotientByLoop, negatedDigitSumByLoop, climbingByLoop, numbers = TypeTheoryEnvironment["NumberTheory"]},
		digitSumByLoop[n_Integer?NonNegative] := Module[{m = n, s = 0}, While[m > 0, s += Mod[m, 10]; m = Quotient[m, 10]]; s];
		euclidByLoop[a_Integer?NonNegative, b_Integer?NonNegative] := Module[{x = a, y = b}, While[y != 0, {x, y} = {y, Mod[x, y]}]; x];
		reversedDigitsByLoop[n_Integer?NonNegative] := Module[{m = n, r = 0}, While[m > 0, r = 10 r + Mod[m, 10]; m = Quotient[m, 10]]; r];
		leadingDigitByLoop[n_Integer?NonNegative] := Module[{m = n}, While[m > 9, m = Quotient[m, 10]]; m];
		remainderByLoop[n_Integer?NonNegative] := Module[{m = n}, While[m >= 3, m -= 3]; m];
		quotientByLoop[n_Integer?NonNegative, d_Integer?Positive] := Module[{m = n, q = 0}, While[m >= d, m -= d; q++]; q];
		negatedDigitSumByLoop[n_Integer?NonNegative] := Module[{m = n, s = 0}, While[m > 0, s -= Mod[m, 10]; m = Quotient[m, 10]]; s];
		climbingByLoop[n_Integer?NonNegative] := Module[{m = n}, While[m > 0, m = m + 1]; m];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {digitSumByLoop, euclidByLoop, reversedDigitsByLoop, leadingDigitByLoop, remainderByLoop, quotientByLoop, negatedDigitSumByLoop}]},
				{
					Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
					With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
						And[
							AllTrue[
								Join[Tuples[{{digitSumByLoop, reversedDigitsByLoop, leadingDigitByLoop, negatedDigitSumByLoop}, {0, 7, 38, 1234}}], Tuples[{{remainderByLoop}, {0, 2, 3, 17}}]],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
								]]]
							],
							AllTrue[
								Join[Map[Prepend[euclidByLoop], {{12, 18}, {7, 5}, {9, 0}, {0, 4}}], Map[Prepend[quotientByLoop], {{17, 5}, {4, 7}, {0, 3}, {12, 1}}]],
								Apply[Function[{function, first, second}, With[{value = function[first, second]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[first, second] == value], read]]] === "true"
								]]]
							]
						]
					],
					MatchQ[Last[TypeTheoryFormalize[climbingByLoop, numbers]], _TypeTheoryAxiom]
				}
			]
		]
	],
	True | {{True, True, True, True, True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "A-While-loop-with-a-condition-reads-as-the-recursion-on-its-locals-through-fuel"
]

(* the digits of a natural number are read as the loop that takes them from the last, which ends as the remaining
   number decreases: their sum in base 10 and in base 2, their product, 0 at 0, their number, 1 at 0, and
   IntegerLength, 0 at 0, here the environment's own, the number reversed, the leading and the greatest digit, the exponent of 10 in a positive
   number, and the digit sum as a divisor, Harshad's numbers; each computes as Wolfram does. The digits of an integer
   not known natural, and the exponent of a number that may be 0, stay *)
VerificationTest[
	Block[{digitTotalOfDigits, binaryWeightOfDigits, digitProductOfDigits, digitNumberOfDigits, lengthOfInteger, reverseOfInteger, leadingOfDigits, greatestOfDigits, trailingZerosOf, harshadByDigits, digitsOfAnInteger, exponentOfANatural, numbers = TypeTheoryEnvironment["NumberTheory"]},
		digitTotalOfDigits[n_Integer?NonNegative] := Total[IntegerDigits[n]];
		binaryWeightOfDigits[n_Integer?NonNegative] := Plus @@ IntegerDigits[n, 2];
		digitProductOfDigits[n_Integer?NonNegative] := Times @@ IntegerDigits[n];
		digitNumberOfDigits[n_Integer?NonNegative] := Length[IntegerDigits[n]];
		lengthOfInteger[n_Integer?NonNegative] := IntegerLength[n];
		reverseOfInteger[n_Integer?NonNegative] := IntegerReverse[n];
		leadingOfDigits[n_Integer?NonNegative] := First[IntegerDigits[n]];
		greatestOfDigits[n_Integer?NonNegative] := Max[IntegerDigits[n]];
		trailingZerosOf[n_Integer?Positive] := IntegerExponent[n];
		harshadByDigits[n_Integer?Positive] := Divisible[n, Total[IntegerDigits[n]]];
		digitsOfAnInteger[n_Integer] := Total[IntegerDigits[n]];
		exponentOfANatural[n_Integer?NonNegative] := IntegerExponent[n, 2];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[
				{
					naturals = {digitTotalOfDigits, binaryWeightOfDigits, digitProductOfDigits, digitNumberOfDigits, lengthOfInteger, reverseOfInteger, leadingOfDigits, greatestOfDigits},
					positives = {trailingZerosOf, harshadByDigits}
				},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], Join[naturals, positives]]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Join[Tuples[{naturals, {0, 7, 38, 1200}}], Tuples[{positives, {1, 11, 40, 1200}}]],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									If[ BooleanQ[value],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument]], read]]] === If[value, "true", "false"],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
									]
								]]]
							]
						],
						Map[Function[symbol, MatchQ[Last[TypeTheoryFormalize[symbol, numbers]], _TypeTheoryAxiom]], {digitsOfAnInteger, exponentOfANatural}]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True, True, True, True, True, True}, True, {True, True}},
	SameTest -> MatchQ,
	TestID -> "The-digits-of-a-natural-number-read-as-the-loop-that-takes-them-from-the-last"
]

(* the number of the digits that are a digit d, DigitCount[n, b, d] and Count[IntegerDigits[n, b], d], 1 of d = 0 at 0,
   and the sum of the k-th powers of the digits, Total[IntegerDigits[n, b]^k], read as loops too: the binary weight,
   the zeros, the binary zeros, the sum of the squares of the digits, the Thue-Morse sequence, the sum of the cubes of
   the ternary digits and the evil numbers compute as Wolfram does. DigitCount of a digit no base has or of a base not
   known, and the digits of an integer not known natural, stay *)
VerificationTest[
	Block[{binaryOnes, zeroDigits, binaryZeros, digitSquares, thueMorseTerm, ternaryCubes, evilNumberQ, outOfRangeDigit, anyBaseOnes, integerSquares, numbers = TypeTheoryEnvironment["NumberTheory"]},
		binaryOnes[n_Integer?NonNegative] := DigitCount[n, 2, 1];
		zeroDigits[n_Integer?NonNegative] := Count[IntegerDigits[n], 0];
		binaryZeros[n_Integer?NonNegative] := DigitCount[n, 2, 0];
		digitSquares[n_Integer?NonNegative] := Total[IntegerDigits[n]^2];
		thueMorseTerm[n_Integer?NonNegative] := Mod[DigitCount[n, 2, 1], 2];
		ternaryCubes[n_Integer?NonNegative] := Total[IntegerDigits[n, 3]^3];
		evilNumberQ[n_Integer?NonNegative] := EvenQ[DigitCount[n, 2, 1]];
		outOfRangeDigit[n_Integer?NonNegative] := DigitCount[n, 10, 12];
		anyBaseOnes[n_Integer?NonNegative, b_Integer?NonNegative] := DigitCount[n, b, 1];
		integerSquares[x_Integer] := Total[IntegerDigits[x]^2];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {binaryOnes, zeroDigits, binaryZeros, digitSquares, thueMorseTerm, ternaryCubes, evilNumberQ}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {0, 7, 38, 255, 1200}}],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									If[ BooleanQ[value],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument]], read]]] === If[value, "true", "false"],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
									]
								]]]
							]
						],
						Map[Function[symbol, MatchQ[Last[TypeTheoryFormalize[symbol, numbers]], _TypeTheoryAxiom]], {outOfRangeDigit, anyBaseOnes, integerSquares}]
					}
				]
			]
		]
	],
	True | {ConstantArray[True, 7], True, {True, True, True}},
	SameTest -> MatchQ,
	TestID -> "The-number-of-a-digit-and-the-sum-of-powers-of-the-digits-read-as-loops"
]

(* a function of one variable summed or multiplied over the digits, Total[f /@ IntegerDigits[n, b]], Plus @@ and
   Times @@, f[0] at 0, whose digits are {0}, the least digit, Min[IntegerDigits[n, b]], 0 at 0, and the palindromes,
   PalindromeQ[n], which Wolfram defines as IntegerReverse[n] == n, PalindromeQ[IntegerDigits[n, b]] and
   IntegerDigits[n, b] == Reverse[IntegerDigits[n, b]], read as loops: the factorions, the sum of the factorials of the
   digits, the product of the digits plus 1, the least digit, the decimal and binary palindromes and the palindromes in
   both compute as Wolfram does. The palindrome of an integer not known natural stays *)
VerificationTest[
	Block[{factorionQ, digitFactorials, digitSuccessorProduct, binaryOddTotal, leastDigit, palindromeNumberQ, binaryPalindromeQ, ternaryMirrorQ, doublePalindromeQ, integerPalindromeQ, numbers = TypeTheoryEnvironment["NumberTheory"]},
		factorionQ[n_Integer?Positive] := Total[Factorial /@ IntegerDigits[n]] == n;
		digitFactorials[n_Integer?NonNegative] := Total[Map[Factorial, IntegerDigits[n]]];
		digitSuccessorProduct[n_Integer?NonNegative] := Times @@ (# + 1 & /@ IntegerDigits[n]);
		binaryOddTotal[n_Integer?NonNegative] := Plus @@ Map[Function[d, 2 d + 1], IntegerDigits[n, 2]];
		leastDigit[n_Integer?NonNegative] := Min[IntegerDigits[n]];
		palindromeNumberQ[n_Integer?NonNegative] := PalindromeQ[n];
		binaryPalindromeQ[n_Integer?NonNegative] := PalindromeQ[IntegerDigits[n, 2]];
		ternaryMirrorQ[n_Integer?NonNegative] := Reverse[IntegerDigits[n, 3]] === IntegerDigits[n, 3];
		doublePalindromeQ[n_Integer?NonNegative] := PalindromeQ[n] && IntegerDigits[n, 2] == Reverse[IntegerDigits[n, 2]];
		integerPalindromeQ[x_Integer] := PalindromeQ[x];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {factorionQ, digitFactorials, digitSuccessorProduct, binaryOddTotal, leastDigit, palindromeNumberQ, binaryPalindromeQ, ternaryMirrorQ, doublePalindromeQ}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Join[Tuples[{{factorionQ}, {1, 2, 10, 145, 146}}], Tuples[{Rest[symbols], {0, 7, 10, 121, 145, 585, 2026}}]],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									If[ BooleanQ[value],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument]], read]]] === If[value, "true", "false"],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
									]
								]]]
							]
						],
						MatchQ[Last[TypeTheoryFormalize[integerPalindromeQ, numbers]], _TypeTheoryAxiom]
					}
				]
			]
		]
	],
	True | {ConstantArray[True, 9], True, True},
	SameTest -> MatchQ,
	TestID -> "Functions-over-the-digits-the-least-digit-and-palindromes-read-as-loops"
]

(* a sum, a product or a count over the divisors of a positive n, Sum[body, {d, Divisors[n]}], Product, DivisorSum with
   and without a condition, Total[f /@ Divisors[n]], Length[Select[Divisors[n], p]] and Count[Divisors[n], ...], is read
   as the one over 1 <= d <= n where d divides n, and a sum of d^k, as Total[Divisors[n]^k] is, as DivisorSigma[k, n]:
   each computes as Wolfram does. A count of the divisors of a natural n over 1 <= d <= n stays the sum, 0 at 0, and is
   read as one. The divisors of an integer not known positive stay *)
VerificationTest[
	Block[{divisorSquaresBySum, totientsOverDivisors, divisorProduct, oddDivisorCount, primeDivisorCount, oddTotalByDivisorSum, totientsMapped, divisorTotalByDivisorSum, divisorsOfAnInteger, divisorCountOfNatural, numbers = TypeTheoryEnvironment["NumberTheory"]},
		divisorSquaresBySum[n_Integer?Positive] := Sum[d^2, {d, Divisors[n]}];
		totientsOverDivisors[n_Integer?Positive] := Sum[EulerPhi[d], {d, Divisors[n]}];
		divisorProduct[n_Integer?Positive] := Product[d, {d, Divisors[n]}];
		oddDivisorCount[n_Integer?Positive] := Length[Select[Divisors[n], OddQ]];
		primeDivisorCount[n_Integer?Positive] := Count[Divisors[n], _?PrimeQ];
		oddTotalByDivisorSum[n_Integer?Positive] := DivisorSum[n, # &, OddQ];
		totientsMapped[n_Integer?Positive] := Total[EulerPhi /@ Divisors[n]];
		divisorTotalByDivisorSum[n_Integer?Positive] := DivisorSum[n, Function[d, d]];
		divisorsOfAnInteger[m_Integer] := Sum[d, {d, Divisors[m]}];
		divisorCountOfNatural[n_Integer?NonNegative] := Sum[If[Divisible[n, d], 1, 0], {d, n}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {divisorSquaresBySum, totientsOverDivisors, divisorProduct, oddDivisorCount, primeDivisorCount, oddTotalByDivisorSum, totientsMapped, divisorTotalByDivisorSum}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						Map[Function[read, ! FreeQ[Last[read], DivisorSigma]], {First[reads], Last[reads]}],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {1, 6, 12, 30}}],
								Apply[Function[{function, argument}, With[{value = function[argument]}, First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"]]]
							]
						],
						MatchQ[Last[TypeTheoryFormalize[divisorsOfAnInteger, numbers]], _TypeTheoryAxiom],
						With[{read = TypeTheoryFormalize[divisorCountOfNatural, numbers]},
							MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
								AllTrue[{0, 1, 12}, Function[argument, With[{value = divisorCountOfNatural[argument]}, First[NormalForm[TypeTheoryTerm[DecideProposition[divisorCountOfNatural[argument] == value], environment]]] === "true"]]]
							]
						]
					}
				]
			]
		]
	],
	True | {ConstantArray[True, 8], {True, True}, True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-sum-a-product-or-a-count-over-the-divisors-reads-as-one-over-the-range"
]

(* IntegerExponent[e, b] of an expression positive where the names are, as 2 n or n (n + 1) of a positive n, reads as
   the loop that counts the last digits that are 0, and the least common multiple and the greatest common divisor of a
   range or a table, LCM @@ Range[n] and GCD @@ Table[body, {k, ...}], as the Fold of LCM or GCD over the range from 1
   or 0: each computes as Wolfram does, at 0 too. IntegerExponent of a natural number, Infinity at 0, LCM of a range that
   may be empty, as Wolfram's LCM[] does not evaluate, and LCM of a range with a step stay *)
VerificationTest[
	Block[{rulerOfDouble, tensOfProduct, lcmUpTo, lcmFromZero, lcmOfOdds, gcdOfPronics, gcdUpTo, twosOfNatural, lcmOfNatural, lcmOfStep, numbers = TypeTheoryEnvironment["NumberTheory"]},
		rulerOfDouble[n_Integer?Positive] := IntegerExponent[2 n, 2];
		tensOfProduct[n_Integer?Positive] := IntegerExponent[n (n + 1)];
		lcmUpTo[n_Integer?Positive] := LCM @@ Range[n];
		lcmFromZero[n_Integer?NonNegative] := LCM @@ Range[0, n];
		lcmOfOdds[n_Integer?NonNegative] := LCM @@ Table[2 k + 1, {k, 0, n}];
		gcdOfPronics[n_Integer?Positive] := GCD @@ Table[k (k + 1), {k, n}];
		gcdUpTo[n_Integer?NonNegative] := GCD @@ Range[n];
		twosOfNatural[n_Integer?NonNegative] := IntegerExponent[n, 2];
		lcmOfNatural[n_Integer?NonNegative] := LCM @@ Range[n];
		lcmOfStep[n_Integer?Positive] := LCM @@ Range[1, n, 2];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {rulerOfDouble, tensOfProduct, lcmUpTo, lcmFromZero, lcmOfOdds, gcdOfPronics, gcdUpTo}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Join[Tuples[{symbols, {1, 4, 10}}], Tuples[{{lcmFromZero, lcmOfOdds, gcdUpTo}, {0}}]],
								Apply[Function[{function, argument}, With[{value = function[argument]}, First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"]]]
							]
						],
						Map[Function[symbol, MatchQ[Last[TypeTheoryFormalize[symbol, numbers]], _TypeTheoryAxiom]], {twosOfNatural, lcmOfNatural, lcmOfStep}]
					}
				]
			]
		]
	],
	True | {ConstantArray[True, 7], True, {True, True, True}},
	SameTest -> MatchQ,
	TestID -> "IntegerExponent-of-a-positive-expression-and-LCM-and-GCD-of-a-range-or-a-table-read"
]

(* the integer square root of a natural number, Floor[Sqrt[n]], is read as a call of "NumberTheory"'s
   "integerSquareRoot", and whether n is a square, IntegerQ[Sqrt[n]], as whether that root squared is n; each computes
   as Wolfram does, the root of 2026 the literal 45. Trial division up to the root reads as the proposition with the
   root as its bound, neither Floor nor Sqrt left. The root of an integer not known natural stays. In "Integers", which
   has no such constant, the root is read as Newton's loop, and computes the same *)
VerificationTest[
	Block[{rootOfNatural, squareByRoot, primeUpToRoot, rootOfAnInteger, numbers = TypeTheoryEnvironment["NumberTheory"]},
		rootOfNatural[n_Integer?NonNegative] := Floor[Sqrt[n]];
		squareByRoot[n_Integer?NonNegative] := IntegerQ[Sqrt[n]];
		primeUpToRoot[n_Integer?Positive] := n > 1 && AllTrue[Range[2, Floor[Sqrt[n]]], Function[d, Mod[n, d] != 0]];
		rootOfAnInteger[n_Integer] := Floor[Sqrt[n]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {rootOfNatural, squareByRoot, primeUpToRoot}]},
				{
					Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition] && FreeQ[read, Sqrt | Floor] && ! FreeQ[read, "integerSquareRoot"]], reads],
					With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
						{
							AllTrue[
								Tuples[{{rootOfNatural, squareByRoot}, {0, 1, 2, 15, 16, 99, 10000}}],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									If[ BooleanQ[value],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument]], read]]] === If[value, "true", "false"],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
									]
								]]]
							],
							First[NormalForm[TypeTheoryTerm[rootOfNatural[2026], read]]]
						}
					],
					MatchQ[Last[TypeTheoryFormalize[rootOfAnInteger, numbers]], _TypeTheoryAxiom],
					With[{integers = TypeTheoryEnvironment["Integers"]},
						With[{read = TypeTheoryFormalize[rootOfNatural, integers]},
							{
								MatchQ[Last[read], _TypeTheoryDefinition] && FreeQ[read, "integerSquareRoot"],
								First[NormalForm[TypeTheoryTerm[rootOfNatural[2026], TypeTheoryEnvironment[integers, read]]]]
							}
						]
					]
				}
			]
		]
	],
	True | {{True, True, True}, {True, 45}, True, {True, 45}},
	SameTest -> MatchQ,
	TestID -> "The-integer-square-root-reads-as-a-call-of-the-library-constant"
]

(* the integer square root of n - k^2 where k is at most Floor[Sqrt[n]], by the iterator of a sum, is the root of a
   natural number: the lattice points of the disc of radius Sqrt[n] in a quadrant and in all, by Gauss's count
   1 + 4 Floor[Sqrt[n]] + 4 Sum[Floor[Sqrt[n - k^2]], {k, 1, Floor[Sqrt[n]]}], compute as Wolfram does. A sum whose k
   passes the root, where Wolfram's root of n - k^2 is complex, stays *)
VerificationTest[
	Block[{quadrantPoints, discPoints, pastTheRoot, numbers = TypeTheoryEnvironment["NumberTheory"]},
		quadrantPoints[n_Integer?NonNegative] := Sum[Floor[Sqrt[n - k^2]], {k, 0, Floor[Sqrt[n]]}];
		discPoints[n_Integer?NonNegative] := 1 + 4 Floor[Sqrt[n]] + 4 Sum[Floor[Sqrt[n - k^2]], {k, 1, Floor[Sqrt[n]]}];
		pastTheRoot[n_Integer?NonNegative] := Sum[Floor[Sqrt[n - k^2]], {k, 0, n}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], {quadrantPoints, discPoints}]},
				{
					Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition] && FreeQ[read, Sqrt | Floor]], reads],
					With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
						AllTrue[Tuples[{{quadrantPoints, discPoints}, {0, 1, 2, 5, 10, 25}}], Apply[Function[{function, argument}, With[{value = function[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
						]]]]
					],
					MatchQ[Last[TypeTheoryFormalize[pastTheRoot, numbers]], _TypeTheoryAxiom]
				}
			]
		]
	],
	True | {{True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "The-root-of-n-minus-k-squared-under-k-at-most-the-root-of-n-reads-as-one-of-a-natural-number"
]

(* whether a difference of natural numbers is a square, IntegerQ[Sqrt[x - y]], reads as whether some r <= x has
   r^2 + y == x, a quantifier over natural numbers that subtracts nothing: whether n is a sum of two squares, where
   n - a^2 is negative past the root, is natural throughout, with the bound a^2 <= n and without it *)
VerificationTest[
	Block[{squarePlusSquareQ, boundedSquarePlusSquareQ, numbers = TypeTheoryEnvironment["NumberTheory"]},
		squarePlusSquareQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], Function[a, IntegerQ[Sqrt[n - a^2]]]];
		boundedSquarePlusSquareQ[n_Integer?NonNegative] := AnyTrue[Range[0, n], Function[a, a^2 <= n && IntegerQ[Sqrt[n - a^2]]]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			{
				MatchQ[TypeTheoryFormalize[squarePlusSquareQ, numbers], {TypeTheoryDefinition[squarePlusSquareQ, Function[{Typed[n, NonNegativeIntegers]},
					Exists[{Typed[a, NonNegativeIntegers]}, 0 <= a && a <= n && Exists[{Typed[r_, NonNegativeIntegers]}, 0 <= r_ && r_ <= n && r_^2 + a^2 == n]]
				]]}],
				MatchQ[TypeTheoryFormalize[boundedSquarePlusSquareQ, numbers], {TypeTheoryDefinition[boundedSquarePlusSquareQ, Function[{Typed[n, NonNegativeIntegers]},
					Exists[{Typed[a, NonNegativeIntegers]}, 0 <= a && a <= n && (a^2 <= n && Exists[{Typed[r_, NonNegativeIntegers]}, 0 <= r_ && r_ <= n && r_^2 + a^2 == n])]
				]]}]
			}
		]
	],
	True | {True, True},
	SameTest -> MatchQ,
	TestID -> "Whether-a-difference-of-natural-numbers-is-a-square-reads-as-a-quantifier-that-subtracts-nothing"
]

(* a quantifier's predicate written with #, as AnyTrue[Range[0, Floor[Sqrt[n]]], IntegerQ[Sqrt[n - #^2]] &], whether n
   is a sum of two squares, reads as the pure function of rangeElement, so that the idioms of its body see the variable
   natural where the range is: whether n - k^2 is a square is whether some r <= n has r^2 + k^2 == n, a quantifier that
   subtracts nothing *)
VerificationTest[
	Block[{twoSquaresBySlot, numbers = TypeTheoryEnvironment["NumberTheory"]},
		twoSquaresBySlot[n_Integer?NonNegative] := AnyTrue[Range[0, Floor[Sqrt[n]]], IntegerQ[Sqrt[n - #^2]] &];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{read = TypeTheoryFormalize[twoSquaresBySlot, numbers]},
				MatchQ[read, {___, TypeTheoryDefinition[twoSquaresBySlot, Function[{Typed[n, NonNegativeIntegers]},
					Exists[{Typed[k_, NonNegativeIntegers]}, 0 <= k_ && k_ <= _ && Exists[{Typed[r_, NonNegativeIntegers]}, 0 <= r_ && r_ <= n && r_^2 + k_^2 == n]]
				]]}]
			]
		]
	],
	True,
	TestID -> "A-quantifier-of-a-predicate-written-with-#-reads-as-one-of-a-named-variable"
]

(* NestWhile[f, x, test], and the number and the last of the values of NestWhileList[f, x, test], read as the While
   loops that compute them, through fuel where the value falls at every step: the number of decimal digits, the number
   of halvings to 1, the remainder by threes and the last value of a halving above 5 compute as Wolfram does *)
VerificationTest[
	Block[{decimalLength, halvings, remainderByThrees, lastHalving, numbers = TypeTheoryEnvironment["NumberTheory"]},
		decimalLength[n_Integer?Positive] := Length[NestWhileList[Quotient[#, 10] &, n, # > 0 &]] - 1;
		halvings[n_Integer?Positive] := Length[NestWhileList[Quotient[#, 2] &, n, # > 1 &]];
		remainderByThrees[n_Integer?NonNegative] := NestWhile[# - 3 &, n, # >= 3 &];
		lastHalving[n_Integer?NonNegative] := Last[NestWhileList[Function[m, Quotient[m, 2]], n, Function[m, m > 5]]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{1, 2, 7, 10, 64, 99, 1000}, Function[argument, With[{value = symbol[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
						]]]
					]
				]],
				{decimalLength, halvings, remainderByThrees, lastHalving}
			]
		]
	],
	True | {True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "NestWhile-and-the-number-and-last-of-the-values-of-NestWhileList-read-as-the-loops-that-compute-them"
]

(* a loop that ends only where its local stays positive, as halving while EvenQ[m], which at 0 never ends, reads
   through fuel where the local starts positive and its step keeps it so while the test holds, m = m/2 and m /= 2 under
   EvenQ[m] or Quotient[m, 3] under Divisible[m, 3]: the odd part, the part free of 3 and the exponent of 2 compute as
   Wolfram does. The odd part of a natural number, which never ends at 0, and the part free of a positive p, which
   never ends at p = 1, stay axioms *)
VerificationTest[
	Block[{oddPartByHalves, oddPartByDivision, threeFreePart, twoExponent, factorFreePart, oddPartOfNatural, numbers = TypeTheoryEnvironment["NumberTheory"]},
		oddPartByHalves[n_Integer?Positive] := Module[{m = n}, While[EvenQ[m], m = m/2]; m];
		oddPartByDivision[n_Integer?Positive] := Module[{m = n}, While[EvenQ[m], m /= 2]; m];
		threeFreePart[n_Integer?Positive] := Module[{m = n}, While[Divisible[m, 3], m = Quotient[m, 3]]; m];
		twoExponent[n_Integer?Positive] := Module[{m = n, e = 0}, While[EvenQ[m], m = m/2; e++]; e];
		factorFreePart[n_Integer?Positive, p_Integer?Positive] := Module[{m = n}, While[Divisible[m, p], m = Quotient[m, p]]; m];
		oddPartOfNatural[n_Integer?NonNegative] := NestWhile[Quotient[#, 2] &, n, EvenQ];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Join[
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 2, 7, 12, 96, 1000}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{oddPartByHalves, oddPartByDivision, threeFreePart, twoExponent}
				],
				Map[
					Function[symbol, MatchQ[Last[TypeTheoryFormalize[symbol, numbers]], _TypeTheoryAxiom]],
					{factorFreePart, oddPartOfNatural}
				]
			]
		]
	],
	True | {True, True, True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-loop-that-ends-where-its-local-stays-positive-reads-through-fuel-with-the-local-positive-in-its-test"
]

(* a search whose counter counts up by 1 from a literal to a name that a condition bounds below by it, and whose test
   fails where the counter is the name, as the smallest factor While[Mod[n, p] != 0, p++] from 2 of n_Integer /; n >= 2,
   reads through fuel with a local that counts down from the name, though nothing in the loop decreases: by Mod with the
   condition on the argument, by ! Divisible with the condition on the left side and with p < n in the test, the
   smallest factor computes as Wolfram does. From 2 for a positive n, where Wolfram's loop never ends at n = 1, it stays
   an axiom *)
VerificationTest[
	Block[{smallestFactor, smallestFactorByDivisible, smallestFactorBelow, smallestFactorOfPositive, numbers = TypeTheoryEnvironment["NumberTheory"]},
		smallestFactor[n_Integer /; n >= 2] := Module[{p = 2}, While[Mod[n, p] != 0, p++]; p];
		smallestFactorByDivisible[n_Integer] /; n > 1 := Module[{p = 2}, While[! Divisible[n, p], p++]; p];
		smallestFactorBelow[n_Integer /; n >= 2] := Module[{p = 2}, While[p < n && Mod[n, p] > 0, p += 1]; p];
		smallestFactorOfPositive[n_Integer?Positive] := Module[{p = 2}, While[Mod[n, p] != 0, p++]; p];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Append[
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{2, 3, 4, 9, 35, 49}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{smallestFactor, smallestFactorByDivisible, smallestFactorBelow}
				],
				MatchQ[Last[TypeTheoryFormalize[smallestFactorOfPositive, numbers]], _TypeTheoryAxiom]
			]
		]
	],
	True | {True, True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-search-up-to-a-name-its-test-stops-at-reads-through-fuel-with-a-local-that-counts-down"
]

(* a predicate by its name in Select or in a pattern test of Count, as the number of primes up to n,
   Length[Select[Range[n], PrimeQ]] or Count[Range[n], _?PrimeQ], is a sum of If[p[k], 1, 0], and CoprimeQ[a, b] is
   GCD[a, b] == 1, so Euler's totient as the number of k <= n coprime to n computes as Wolfram does *)
VerificationTest[
	Block[{primeCountBySelect, primeCountByCount, totientByCoprime, numbers = TypeTheoryEnvironment["NumberTheory"]},
		primeCountBySelect[n_Integer?NonNegative] := Length[Select[Range[n], PrimeQ]];
		primeCountByCount[n_Integer?NonNegative] := Count[Range[n], _?PrimeQ];
		totientByCoprime[n_Integer?Positive] := Length[Select[Range[n], CoprimeQ[#, n] &]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{1, 2, 10, 12, 30}, Function[argument, With[{value = symbol[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
						]]]
					]
				]],
				{primeCountBySelect, primeCountByCount, totientByCoprime}
			]
		]
	],
	True | {True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-predicate-by-its-name-in-Select-or-Count-and-CoprimeQ-read-as-sums-and-the-greatest-common-divisor"
]

(* a sum or a product up to n - 1 of an n tested Positive has a natural bound, as n >= 1: the sum of the proper divisors
   and the product of the numbers below n compute as Wolfram does, and 6 and 28 are perfect, 1 and 12 not *)
VerificationTest[
	Block[{properDivisorSum, productBelow, perfectByProperDivisors, numbers = TypeTheoryEnvironment["NumberTheory"]},
		properDivisorSum[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, n - 1}];
		productBelow[n_Integer?Positive] := Product[k, {k, 1, n - 1}];
		perfectByProperDivisors[n_Integer?Positive] := Sum[If[Divisible[n, d], d, 0], {d, 1, n - 1}] == n;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Append[
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 2, 6, 12}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{properDivisorSum, productBelow}
				],
				With[{read = TypeTheoryFormalize[perfectByProperDivisors, numbers]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						Map[Function[argument, First[NormalForm[TypeTheoryTerm[DecideProposition[perfectByProperDivisors[argument]], environment]]]], {1, 6, 12, 28}] === {"false", "true", "false", "true"}
					]
				]
			]
		]
	],
	True | {True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-sum-or-product-up-to-n-minus-1-of-a-positive-n-has-a-natural-bound"
]

(* the environment's LCM is Wolfram's at every pair of natural numbers, LCM[0, 0] == 0 too, and a b / GCD[a, b], in any
   order of its factors, of natural numbers one of which is positive reads as it; where both may be 0, as Wolfram's
   0/0 is Indeterminate, it stays an axiom *)
VerificationTest[
	Block[{lcmByGcd, lcmByProduct, lcmOfNatural, ratioOfNaturals, numbers = TypeTheoryEnvironment["NumberTheory"]},
		lcmByGcd[a_Integer?Positive, b_Integer?Positive] := a b / GCD[a, b];
		lcmByProduct[a_Integer?Positive, b_Integer?Positive] := a*b/GCD[b, a];
		lcmOfNatural[a_Integer?NonNegative, b_Integer?Positive] := a b / GCD[a, b];
		ratioOfNaturals[a_Integer?NonNegative, b_Integer?NonNegative] := a b / GCD[a, b];
		{
			Apply[
				Function[{a, b}, With[{value = LCM[a, b]}, First[NormalForm[TypeTheoryTerm[DecideProposition[LCM[a, b] == value], numbers]]]]],
				{{0, 0}, {0, 5}, {4, 6}, {12, 18}, {7, 5}},
				{1}
			],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				Append[
					Apply[
						Function[{symbol, pairs}, With[{read = TypeTheoryFormalize[symbol, numbers]},
							MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
								AllTrue[pairs, Apply[Function[{a, b}, With[{value = symbol[a, b]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[a, b] == value], environment]]] === "true"
								]]]]
							]
						]],
						{{lcmByGcd, {{1, 1}, {4, 6}, {12, 18}, {7, 5}}}, {lcmByProduct, {{4, 6}, {12, 18}}}, {lcmOfNatural, {{0, 3}, {4, 6}}}},
						{1}
					],
					MatchQ[Last[TypeTheoryFormalize[ratioOfNaturals, numbers]], _TypeTheoryAxiom]
				]
			]
		}
	],
	{{"true", "true", "true", "true", "true"}, True | {True, True, True, True}},
	SameTest -> MatchQ,
	TestID -> "LCM-is-Wolfram-s-on-the-natural-numbers-and-a-product-over-the-greatest-common-divisor-reads-as-it"
]

(* n!/(k! (n - k)!) of natural numbers, under k <= n or alone, in any order of the factors of its divisor or as two
   quotients, is the environment's Binomial[n, k], whose value it is at every pair: where k > n, Wolfram's (n - k)! is
   ComplexInfinity and the quotient 0 *)
VerificationTest[
	Block[{binomialByFactorials, chooseByFactorials, chooseInSteps, numbers = TypeTheoryEnvironment["NumberTheory"]},
		binomialByFactorials[n_Integer?NonNegative, k_Integer?NonNegative] := If[k <= n, n!/(k! (n - k)!), 0];
		chooseByFactorials[n_Integer?NonNegative, k_Integer?NonNegative] := n!/((n - k)! k!);
		chooseInSteps[n_Integer?NonNegative, k_Integer?NonNegative] := n!/k!/(n - k)!;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{{0, 0}, {5, 2}, {6, 0}, {6, 6}, {3, 5}, {10, 4}}, Apply[Function[{n, k}, With[{value = symbol[n, k]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[n, k] == value], environment]]] === "true"
						]]]]
					]
				]],
				{binomialByFactorials, chooseByFactorials, chooseInSteps}
			]
		]
	],
	True | {True, True, True},
	SameTest -> MatchQ,
	TestID -> "A-quotient-of-factorials-of-natural-numbers-reads-as-Binomial"
]

(* a count of the primes up to n, or of the k <= n coprime to n, however it is written, with Select, Count, Boole or
   Sum, is a call of the environment's PrimePi[n] or EulerPhi[n], with Wolfram's values; a count of the coprime k from
   0 is not EulerPhi, as GCD[0, 1] is 1, and stays a sum *)
VerificationTest[
	Block[{primesBySelect, primesFromTwo, primesByBoole, totientBySelectedCoprimes, totientByCountedGcd, coprimesFromZero, numbers = TypeTheoryEnvironment["NumberTheory"]},
		primesBySelect[n_Integer?NonNegative] := Length[Select[Range[n], PrimeQ]];
		primesFromTwo[n_Integer?NonNegative] := Count[Range[2, n], _?PrimeQ];
		primesByBoole[n_Integer?NonNegative] := Sum[Boole[PrimeQ[k]], {k, n}];
		totientBySelectedCoprimes[n_Integer?Positive] := Length[Select[Range[n], CoprimeQ[#, n] &]];
		totientByCountedGcd[n_Integer?Positive] := Count[Range[n], k_ /; GCD[n, k] == 1];
		coprimesFromZero[n_Integer?Positive] := Count[Range[0, n], k_ /; GCD[k, n] == 1];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Apply[
				Function[{symbol, constant, calls}, With[{read = TypeTheoryFormalize[symbol, numbers]},
					{
						MatchQ[read, {___, _TypeTheoryDefinition}] && (! FreeQ[read, constant]) === calls,
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 2, 7, 12, 30}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					}
				]],
				{
					{primesBySelect, PrimePi, True}, {primesFromTwo, PrimePi, True}, {primesByBoole, PrimePi, True},
					{totientBySelectedCoprimes, EulerPhi, True}, {totientByCountedGcd, EulerPhi, True}, {coprimesFromZero, EulerPhi, False}
				},
				{1}
			]
		]
	],
	True | ConstantArray[{True, True}, 6],
	SameTest -> MatchQ,
	TestID -> "A-count-of-primes-or-of-coprime-numbers-reads-as-PrimePi-or-EulerPhi"
]

(* a count of the prime divisors of a positive n, Count[Divisors[n], _?PrimeQ], Length[Select[Divisors[n], PrimeQ]] or
   the number of the k <= n that divide n and are prime, is a call of the environment's PrimeNu[n], with Wolfram's
   values *)
VerificationTest[
	Block[{primeDivisorsByCount, primeDivisorsBySelect, primeDivisorsBySum, numbers = TypeTheoryEnvironment["NumberTheory"]},
		primeDivisorsByCount[n_Integer?Positive] := Count[Divisors[n], _?PrimeQ];
		primeDivisorsBySelect[n_Integer?Positive] := Length[Select[Divisors[n], PrimeQ]];
		primeDivisorsBySum[n_Integer?Positive] := Sum[If[Mod[n, k] == 0 && PrimeQ[k], 1, 0], {k, n}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
					{
						MatchQ[read, {___, _TypeTheoryDefinition}] && ! FreeQ[read, PrimeNu],
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 2, 12, 30}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					}
				]],
				{primeDivisorsByCount, primeDivisorsBySelect, primeDivisorsBySum}
			]
		]
	],
	True | ConstantArray[{True, True}, 3],
	SameTest -> MatchQ,
	TestID -> "A-count-of-the-prime-divisors-of-a-positive-number-reads-as-PrimeNu"
]

(* the idioms of FactorInteger of a positive n compute as Wolfram's, 1 at n = 1, where FactorInteger[1] is {{1, 1}}: the
   product of the primes, Times @@ First /@ FactorInteger[n] or Times @@ FactorInteger[n][[All, 1]]; their number,
   Length, which calls PrimeNu; the sum of the exponents, Total[Last /@ FactorInteger[n]], which calls PrimeOmega; and the
   greatest and the least prime, FactorInteger[n][[-1, 1]] and First[First[FactorInteger[n]]]. The factorization of a
   natural n stays, as FactorInteger[0] is {{0, 1}} *)
VerificationTest[
	Block[{radicalOf, radicalByParts, distinctPrimesOf, primeFactorsOf, greatestPrimeOf, leastPrimeOf, radicalOfNatural, numbers = TypeTheoryEnvironment["NumberTheory"]},
		radicalOf[n_Integer?Positive] := Times @@ First /@ FactorInteger[n];
		radicalByParts[n_Integer?Positive] := Times @@ FactorInteger[n][[All, 1]];
		distinctPrimesOf[n_Integer?Positive] := Length[FactorInteger[n]];
		primeFactorsOf[n_Integer?Positive] := Total[Last /@ FactorInteger[n]];
		greatestPrimeOf[n_Integer?Positive] := FactorInteger[n][[-1, 1]];
		leastPrimeOf[n_Integer?Positive] := First[First[FactorInteger[n]]];
		radicalOfNatural[n_Integer?NonNegative] := Times @@ First /@ FactorInteger[n];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Join[
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 2, 12, 30, 49}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{radicalOf, radicalByParts, distinctPrimesOf, primeFactorsOf, greatestPrimeOf, leastPrimeOf}
				],
				{
					! FreeQ[TypeTheoryFormalize[distinctPrimesOf, numbers], PrimeNu] && ! FreeQ[TypeTheoryFormalize[primeFactorsOf, numbers], PrimeOmega],
					MatchQ[Last[TypeTheoryFormalize[radicalOfNatural, numbers]], _TypeTheoryAxiom]
				}
			]
		]
	],
	True | ConstantArray[True, 8],
	SameTest -> MatchQ,
	TestID -> "The-idioms-of-FactorInteger-of-a-positive-number-read-with-Wolfram-s-values"
]

(* the product and the sum of the elements of a range with a property, a sum or a product over such a selection or over
   the divisors with a property, the part free of a base by IntegerExponent, and the sum of the primes of FactorInteger,
   compute as Wolfram's: the primorial of n, Times @@ Select[Range[n], PrimeQ], the sum of the primes up to n, the sum of
   the odd squares, the radical as the product over the prime divisors, the odd part n/2^IntegerExponent[n, 2], and
   Total[First /@ FactorInteger[n]], 1 at n = 1 as Wolfram's *)
VerificationTest[
	Block[{primorialOf, primeSumOf, oddSquareSum, radicalOverPrimeDivisors, oddPartByExponent, primeFactorSum, numbers = TypeTheoryEnvironment["NumberTheory"]},
		primorialOf[n_Integer?NonNegative] := Times @@ Select[Range[n], PrimeQ];
		primeSumOf[n_Integer?NonNegative] := Total[Select[Range[n], PrimeQ]];
		oddSquareSum[n_Integer?NonNegative] := Sum[k^2, {k, Select[Range[n], OddQ]}];
		radicalOverPrimeDivisors[n_Integer?Positive] := Product[p, {p, Select[Divisors[n], PrimeQ]}];
		oddPartByExponent[n_Integer?Positive] := n/2^IntegerExponent[n, 2];
		primeFactorSum[n_Integer?Positive] := Total[First /@ FactorInteger[n]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{1, 2, 6, 10, 12}, Function[argument, With[{value = symbol[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
						]]]
					]
				]],
				{primorialOf, primeSumOf, oddSquareSum, radicalOverPrimeDivisors, oddPartByExponent, primeFactorSum}
			]
		]
	],
	True | ConstantArray[True, 6],
	SameTest -> MatchQ,
	TestID -> "Sums-and-products-over-a-selection-the-part-free-of-a-base-and-the-sum-of-the-primes-read"
]

(* Test each prime against the divisors of the product of earlier prime powers.
   At 20 the prime 5 follows 4 and passes. At 10 it follows 2 and fails.
   A gap in the fixed clauses cannot be discarded with the catch-all. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{prefixesQ, gapQ, environment = TypeTheoryEnvironment["NumberTheory"]},
			prefixesQ[1] := True;
			prefixesQ[n_Integer?Positive] := With[{factors = FactorInteger[n]},
				And @@ MapThread[#1 <= 1 + DivisorSigma[1, #2] &, {First /@ factors, Most[FoldList[Times, 1, Power @@@ factors]]}]
			];
			prefixesQ[___] := False;
			gapQ[1] := True;
			gapQ[n_Integer /; n >= 3] := Fold[Plus, 0, Range[n]] > 0;
			gapQ[___] := False;
			With[{declarations = TypeTheoryFormalize[prefixesQ, environment]},
				MatchQ[declarations, {_TypeTheoryDefinition}] && MatchQ[TypeTheoryFormalize[gapQ, environment], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[prefixesQ[1]], read],
							TypeTheoryTerm[DecideProposition[! prefixesQ[9]], read],
							TypeTheoryTerm[DecideProposition[! prefixesQ[10]], read],
							TypeTheoryTerm[DecideProposition[prefixesQ[20]], read]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "Prime-factors-can-be-tested-against-the-product-of-earlier-prime-powers"
]

(* The divisors of GCD[n, q] are exactly the positive divisors of q that divide n,
   including all of them at n = 0. Without a positive argument the GCD can vanish. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{commonSum, commonProduct, unbounded, environment = TypeTheoryEnvironment["NumberTheory"]},
			commonSum[q_Integer?Positive, n_Integer] := Sum[d MoebiusMu[q/d], {d, Divisors[GCD[n, q]]}];
			commonProduct[q_Integer?Positive, n_Integer] := Product[d, {d, Divisors[GCD[q, n]]}];
			unbounded[n_Integer, q_Integer] := Sum[d, {d, Divisors[GCD[n, q]]}];
			With[{declarations = Join[TypeTheoryFormalize[commonSum, environment], TypeTheoryFormalize[commonProduct, environment]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] && MatchQ[TypeTheoryFormalize[unbounded, environment], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[commonSum[2, -1] == -1], read],
							TypeTheoryTerm[DecideProposition[commonSum[3, 0] == 2], read],
							TypeTheoryTerm[DecideProposition[commonSum[4, 2] == -2], read],
							TypeTheoryTerm[DecideProposition[commonProduct[6, -6] == 36], read]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "A-sum-or-product-over-common-divisors-needs-a-positive-bound"
]

(* The excluded heads are disjoint from the specified integer domain.
   Factoring preserves a polynomial there. A quotient can have a pole. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{centeredNumber, excludesIntegers, pole, environment = TypeTheoryEnvironment["NumberTheory"]},
			centeredNumber[r_Integer /; r >= 3, n_ /; ! MatchQ[n, _Real | _Complex | _Rational | _String]] := Factor[r n (n - 1)/2 + 1];
			excludesIntegers[n_ /; ! MatchQ[n, _Integer | _String]] := Factor[n^2 + 1];
			pole[n_Integer] := Factor[n/n];
			With[{declarations = TypeTheoryFormalize[centeredNumber, environment,
				"Type" -> Subtype[Function[{Typed[u, Naturals]}, u >= 3]] -> Integers -> Integers]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
					AllTrue[{TypeTheoryFormalize[centeredNumber, environment], TypeTheoryFormalize[pole, environment],
						TypeTheoryFormalize[excludesIntegers, environment, "Type" -> Naturals -> Naturals]}, MatchQ[{___, _TypeTheoryAxiom}]] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						First[NormalForm[TypeTheoryTerm[DecideProposition[centeredNumber[4, -2] == 13], read]]] === "true" &&
							First[NormalForm[TypeTheoryTerm[DecideProposition[centeredNumber[5, 2] == 6], read]]] === "true"
					]
			]
		]
	],
	True,
	TestID -> "An-explicit-integer-domain-can-exclude-incompatible-heads-and-factor-a-polynomial"
]

(* A test on the whole orbit asks whether the iteration ever reaches one. In base 3
   the orbit of 2 alternates with 4. In base 10 the sum of the cubes fixes 153. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{reachesOneQ, decimalQ, cubesQ, partialQ, zeroPowerQ, shortTestQ, environment = TypeTheoryEnvironment["NumberTheory"]},
			reachesOneQ[n_Integer?Positive] := reachesOneQ[n, 10];
			reachesOneQ[n_Integer?Positive, b_Integer /; b >= 2] := MemberQ[NestWhileList[Total[IntegerDigits[#, b]^2] &, n, UnsameQ, All], 1];
			reachesOneQ[___] := False;
			decimalQ[n_Integer?NonNegative] := MemberQ[NestWhileList[Total[IntegerDigits[#]^2] &, n, UnsameQ, All], 1];
			cubesQ[n_Integer?Positive, b_Integer /; b >= 2] := MemberQ[NestWhileList[Total[IntegerDigits[#, b]^3] &, n, UnsameQ, All], 1];
			partialQ[n_Integer?NonNegative, b_Integer] := MemberQ[NestWhileList[Total[IntegerDigits[#, b]^2] &, n, UnsameQ, All], 1];
			zeroPowerQ[n_Integer?NonNegative] := MemberQ[NestWhileList[Total[IntegerDigits[#]^0] &, n, UnsameQ, All], 1];
			shortTestQ[n_Integer?NonNegative] := MemberQ[NestWhileList[Total[IntegerDigits[#]^2] &, n, UnsameQ, 2], 1];
			With[{
				ordinary = Join[TypeTheoryFormalize[reachesOneQ, environment], TypeTheoryFormalize[decimalQ, environment], TypeTheoryFormalize[cubesQ, environment]],
				short = TypeTheoryFormalize[reachesOneQ, environment, "Arity" -> 1]
			},
				MatchQ[ordinary, {Repeated[_TypeTheoryDefinition, {3}]}] && MatchQ[short, {_TypeTheoryDefinition}] &&
					AllTrue[{TypeTheoryFormalize[partialQ, environment], TypeTheoryFormalize[zeroPowerQ, environment], TypeTheoryFormalize[shortTestQ, environment]},
						MatchQ[{___, _TypeTheoryAxiom}]] &&
					With[{read = TypeTheoryEnvironment[environment, ordinary], forwarded = TypeTheoryEnvironment[environment, short]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[reachesOneQ[2, 2]], read],
							TypeTheoryTerm[DecideProposition[! reachesOneQ[2, 3]], read],
							TypeTheoryTerm[DecideProposition[! decimalQ[0]], read],
							TypeTheoryTerm[DecideProposition[decimalQ[1]], read],
							TypeTheoryTerm[DecideProposition[! cubesQ[153, 10]], read],
							TypeTheoryTerm[DecideProposition[reachesOneQ[13]], forwarded],
							TypeTheoryTerm[DecideProposition[! reachesOneQ[4]], forwarded]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "Reaching-one-in-a-digit-power-orbit-needs-a-valid-base-and-the-first-repeated-value"
]

(* Proper divisors, each used at most once. At 1 there are none. At 6 and 12 a subset exists,
   and at 4 the proper divisors sum only to 3. Calling the predicate passes the positive binder. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{subsetTotalQ, noSubsetQ, smallerLimitQ, environment = TypeTheoryEnvironment["NumberTheory"]},
			subsetTotalQ[n_Integer?Positive] := MemberQ[Fold[Union[#1, Select[#1 + #2, # <= n &]] &, {0}, Most[Divisors[n]]], n];
			subsetTotalQ[___] := False;
			noSubsetQ[n_Integer?Positive] := ! subsetTotalQ[n];
			smallerLimitQ[n_Integer?Positive] := MemberQ[Fold[Union[#1, Select[#1 + #2, # < n &]] &, {0}, Most[Divisors[n]]], n];
			With[{declarations = TypeTheoryFormalize[noSubsetQ, environment]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
					MatchQ[TypeTheoryFormalize[smallerLimitQ, environment], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[noSubsetQ[1]], read],
							TypeTheoryTerm[DecideProposition[noSubsetQ[4]], read],
							TypeTheoryTerm[DecideProposition[subsetTotalQ[6]], read],
							TypeTheoryTerm[DecideProposition[subsetTotalQ[12]], read]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "Bounded-subset-sums-of-proper-divisors-test-membership-by-their-bits"
]

(* A selection returns the elements themselves in order, even when the range starts above 1.
   In a divisor predicate, the quotient by the selected element is exact. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{fewFactors, unitary, evenFromZero, environment = TypeTheoryEnvironment["NumberTheory"]},
			fewFactors[n_Integer /; n >= 2, k_Integer?Positive] := Select[Range[2, n], PrimeOmega[#] <= k &];
			unitary[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
			evenFromZero[n_Integer?NonNegative] := Select[Range[0, n], EvenQ];
			With[{declarations = Join[
				TypeTheoryFormalize[fewFactors, environment], TypeTheoryFormalize[unitary, environment],
				TypeTheoryFormalize[evenFromZero, environment]
			]},
				MatchQ[declarations, {Repeated[_TypeTheoryDefinition, {3}]}] && With[{read = TypeTheoryEnvironment[environment, declarations]},
					AllTrue[{
						{TypeTheoryTerm[fewFactors[8, 1], read], TypeTheoryTerm[{2, 3, 5, 7}, read]},
						{TypeTheoryTerm[fewFactors[6, 2], read], TypeTheoryTerm[{2, 3, 4, 5, 6}, read]},
						{TypeTheoryTerm[unitary[1], read], TypeTheoryTerm[{1}, read]},
						{TypeTheoryTerm[unitary[12], read], TypeTheoryTerm[{1, 3, 4, 12}, read]},
						{TypeTheoryTerm[evenFromZero[0], read], TypeTheoryTerm[{0}, read]},
						{TypeTheoryTerm[evenFromZero[5], read], TypeTheoryTerm[{0, 2, 4}, read]}
					}, Function[pair, TrueQ[DefinitionallyEqualQ @@ pair]]]
				]
			]
		]
	],
	True,
	TestID -> "Selection-from-a-range-or-the-divisors-of-a-positive-number-gives-an-ordered-list"
]

(* The stopping inequality is essential. For example, from x = 1 at n = 3 a tolerance of 2
   returns 2 rather than the integer square root 1. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{wholeRoot, loose, unsafe, environment = TypeTheoryEnvironment["NumberTheory"]},
			wholeRoot[0] := 0;
			wholeRoot[n_Integer?Positive] :=
				IntegerPart[NestWhile[(# + n/#)/2 &, 2^Quotient[IntegerLength[n, 2] + 1, 2], Abs[#2 - #1] >= 1 &, 2]];
			loose[n_Integer?Positive] := IntegerPart[NestWhile[(# + n/#)/2 &, 1, Abs[#2 - #1] >= 2 &, 2]];
			unsafe[n_Integer?Positive] := IntegerPart[NestWhile[(# + n/#)/2 &, 0, Abs[#2 - #1] >= 1 &, 2]];
			With[{declarations = TypeTheoryFormalize[wholeRoot, environment]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
					MatchQ[TypeTheoryFormalize[loose, environment], {___, _TypeTheoryAxiom}] &&
					MatchQ[TypeTheoryFormalize[unsafe, environment], {___, _TypeTheoryAxiom}] &&
					With[{read = TypeTheoryEnvironment[environment, declarations]},
						AllTrue[{0, 1, 2, 3, 4, 8, 9, 15, 16, 17}, Function[value,
							First[NormalForm[TypeTheoryTerm[wholeRoot[value], read]]] === wholeRoot[value]
						]]
					]
			]
		]
	],
	True,
	TestID -> "Integer-part-of-exact-Newton-iteration-stopping-within-one-is-the-integer-square-root"
]

(* A product can divide the accumulator first because every prime in the list occurs only once.
   At 1, the raw list has a factor 1. A separate clause at 1 has priority over the product. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{primeProduct, scaledProduct, wrongList, zeroPossible, modularProductQ, numbers = TypeTheoryEnvironment["NumberTheory"]},
			primeProduct[1] := 1;
			primeProduct[n_Integer?Positive] := n Times @@ ((1 + 1/#) & /@ FactorInteger[n][[All, 1]]);
			scaledProduct[n_Integer?Positive] := n Times @@ ((1 + 2/#) & /@ (First /@ FactorInteger[n]));
			wrongList[n_Integer?Positive] := n Times @@ ((1 + 1/#) & /@ (Last /@ FactorInteger[n]));
			zeroPossible[n_Integer?NonNegative] := n Times @@ ((1 + 1/#) & /@ (First /@ FactorInteger[n]));
			modularProductQ[p_Integer] /; p > 1 && PrimeQ[p] := Fold[Mod[#1 #2, p^2] &, 1, Range[p - 1]] == p^2 - 1;
			modularProductQ[___] := False;
			With[{readings = Function[symbol, TypeTheoryFormalize[symbol, numbers]] /@ {primeProduct, scaledProduct, modularProductQ}},
				AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] &&
					AllTrue[{TypeTheoryFormalize[wrongList, numbers], TypeTheoryFormalize[zeroPossible, numbers]}, MatchQ[{___, _TypeTheoryAxiom}]] &&
					With[{environment = TypeTheoryEnvironment[numbers, Catenate[readings]]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[primeProduct[1] == 1], environment],
							TypeTheoryTerm[DecideProposition[primeProduct[4] == 6], environment],
							TypeTheoryTerm[DecideProposition[primeProduct[12] == 24], environment],
							TypeTheoryTerm[DecideProposition[scaledProduct[1] == 3], environment],
							TypeTheoryTerm[DecideProposition[scaledProduct[12] == 40], environment],
							TypeTheoryTerm[DecideProposition[! modularProductQ[3]], environment],
							TypeTheoryTerm[DecideProposition[! modularProductQ[4]], environment],
							TypeTheoryTerm[DecideProposition[modularProductQ[5]], environment]
						}, Function[term, First[NormalForm[term]] === "true"]]
					]
			]
		]
	],
	True,
	TestID -> "Products-over-distinct-prime-divisors-and-fold-counts-with-known-lower-bounds"
]

(* A supplied natural type restricts a power in a product or a range bound.
   The product over the row at 1 gives 0 unless a separate clause supplies its value. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{totientProduct, rawProduct, latticeCount, numbers = TypeTheoryEnvironment["NumberTheory"]},
			totientProduct[k_, 1] := 1;
			totientProduct[k_, n_Integer?Positive] := n^k Times @@ ((1 - #^(-k)) & /@ (First /@ FactorInteger[n]));
			rawProduct[k_Integer?NonNegative, n_Integer?Positive] := n^k Times @@ ((1 - #^(-k)) & /@ (First /@ FactorInteger[n]));
			latticeCount[d_Integer?Positive, r_?NonNegative] := Sum[SquaresR[d, k], {k, 0, Floor[r^2]}];
			With[{declarations = Join[
				TypeTheoryFormalize[totientProduct, numbers, "Type" -> Naturals -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals],
				TypeTheoryFormalize[rawProduct, numbers],
				TypeTheoryFormalize[latticeCount, numbers, "Type" -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> Naturals -> Naturals]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
					With[{environment = TypeTheoryEnvironment[numbers, declarations]},
						AllTrue[{
							TypeTheoryTerm[DecideProposition[totientProduct[0, 1] == 1], environment],
							TypeTheoryTerm[DecideProposition[rawProduct[0, 1] == 0], environment],
							TypeTheoryTerm[DecideProposition[totientProduct[0, 6] == 0], environment],
							TypeTheoryTerm[DecideProposition[rawProduct[1, 6] == 2], environment],
							TypeTheoryTerm[DecideProposition[totientProduct[2, 12] == 96], environment],
							TypeTheoryTerm[DecideProposition[latticeCount[2, 0] == 1], environment],
							TypeTheoryTerm[DecideProposition[latticeCount[2, 2] == 13], environment]
						}, Function[term, First[NormalForm[term]] === "true"]] &&
							FailureQ[TypeTheoryType[TypeTheoryTerm[totientProduct[-1, 6], environment]]]
					]
			]
		]
	],
	True,
	TestID -> "Natural-exponents-and-squared-radius-bounds-read-at-an-explicit-type"
]

(* Integer switches preserve the first matching case, and indexed prime products include the empty product. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{byIntegerCase, missingCase, indexedPrimeProduct, mappedPrimeProduct, numbers = TypeTheoryEnvironment["NumberTheory"]},
			byIntegerCase[n_Integer?NonNegative, k_Integer] := Switch[k, -1, n + 4, 2, n n, 2, n + 9, _, n + 1];
			missingCase[n_Integer] := Switch[n, 0, 1, 1, 2];
			indexedPrimeProduct[n_Integer?NonNegative] := Times @@ Prime[Range[PrimePi[n]]];
			mappedPrimeProduct[n_Integer?NonNegative] := Times @@ (Prime /@ Range[PrimePi[n]]);
			With[{readings = Function[symbol, TypeTheoryFormalize[symbol, numbers]] /@ {byIntegerCase, indexedPrimeProduct, mappedPrimeProduct}},
				AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] &&
					MatchQ[TypeTheoryFormalize[missingCase, numbers], {___, _TypeTheoryAxiom}] &&
					With[{environment = TypeTheoryEnvironment[numbers, Catenate[readings]]},
						{
							First[NormalForm[TypeTheoryTerm[byIntegerCase[3, -1], environment]]],
							First[NormalForm[TypeTheoryTerm[byIntegerCase[3, 2], environment]]],
							First[NormalForm[TypeTheoryTerm[byIntegerCase[3, 5], environment]]],
							First[NormalForm[TypeTheoryTerm[indexedPrimeProduct[0], environment]]],
							First[NormalForm[TypeTheoryTerm[indexedPrimeProduct[6], environment]]],
							First[NormalForm[TypeTheoryTerm[mappedPrimeProduct[6], environment]]]
						} === {7, 9, 4, 1, 30, 30}
					]
			]
		]
	],
	True,
	TestID -> "Integer-switches-and-products-over-prime-indices-read"
]

(* the digits of a natural number in one base read in another, FromDigits[IntegerDigits[n, b], c], as the loop that takes
   them from the last with the place value of each, computes as Wolfram's: the binary digits read as a decimal number, 0
   at 0, whose digits are {0}, and the ternary digits read in base 5; read in their own base they are n itself, with no
   loop *)
VerificationTest[
	Block[{binaryAsDecimal, ternaryInFive, septenaryInSeven, numbers = TypeTheoryEnvironment["NumberTheory"]},
		binaryAsDecimal[n_Integer?NonNegative] := FromDigits[IntegerDigits[n, 2]];
		ternaryInFive[n_Integer?NonNegative] := FromDigits[IntegerDigits[n, 3], 5];
		septenaryInSeven[n_Integer?NonNegative] := FromDigits[IntegerDigits[n, 7], 7];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Append[
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{0, 1, 2, 5, 10, 13}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{binaryAsDecimal, ternaryInFive, septenaryInSeven}
				],
				FreeQ[TypeTheoryFormalize[septenaryInSeven, numbers], _TypeTheoryAxiom | InductiveRecursor]
			]
		]
	],
	True | ConstantArray[True, 4],
	SameTest -> MatchQ,
	TestID -> "The-digits-in-one-base-read-in-another-compute-as-Wolfram-s"
]

(* a total, a product, the greatest or the least of what a function takes of each pair {p, x} of FactorInteger[n] of a
   positive n reads as the sum, the product or the fold over the primes p <= n that divide n of the function at p and
   IntegerExponent[n, p], and at (1, 1) for n = 1, and computes as Wolfram's: the sum of the prime factors with their
   multiplicity, the greatest, the least and the product of the exponents, the sum of the prime powers p^x, and a pure
   function of the pair; of a natural n, where Wolfram's FactorInteger[0] is {{0, 1}}, it stays an axiom *)
VerificationTest[
	Block[
		{
			primeFactorTotal, greatestExponentOf, leastExponentOf, exponentProductOf, primePowerTotal, weightedExponentTotal, primeFactorTotalOfNatural,
			numbers = TypeTheoryEnvironment["NumberTheory"]
		},
		primeFactorTotal[n_Integer?Positive] := Total[Times @@@ FactorInteger[n]];
		greatestExponentOf[n_Integer?Positive] := Max[Last /@ FactorInteger[n]];
		leastExponentOf[n_Integer?Positive] := Min[Last /@ FactorInteger[n]];
		exponentProductOf[n_Integer?Positive] := Times @@ Last /@ FactorInteger[n];
		primePowerTotal[n_Integer?Positive] := Total[Power @@@ FactorInteger[n]];
		weightedExponentTotal[n_Integer?Positive] := Total[Map[(#[[1]] + 1) #[[2]] &, FactorInteger[n]]];
		primeFactorTotalOfNatural[n_Integer?NonNegative] := Total[Times @@@ FactorInteger[n]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Append[
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[read, {___, _TypeTheoryDefinition}] && ! FreeQ[read, IntegerExponent] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 2, 12, 30, 49}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{primeFactorTotal, greatestExponentOf, leastExponentOf, exponentProductOf, primePowerTotal, weightedExponentTotal}
				],
				MatchQ[Last[TypeTheoryFormalize[primeFactorTotalOfNatural, numbers]], _TypeTheoryAxiom]
			]
		]
	],
	True | ConstantArray[True, 7],
	SameTest -> MatchQ,
	TestID -> "Totals-products-and-extremes-over-the-pairs-of-FactorInteger-read-with-IntegerExponent"
]

(* the reason an axiom keeps writes the term a type message names on one line, in InputForm without contexts, and a
   string as it is (failureSentence, private to the reading): a power's exponent stays beside its base, where the
   message's OutputForm wrote it on a line of spaces before the term and its boxes in quotes, and a name of the
   reading's own context, as recursionResult, reads as its short name *)
VerificationTest[
	With[{private = "WolframInstitute`TypeTheory`Elaboration`WolframDefinitions`Private`"},
		Symbol[private <> "failureSentence"][Failure["TypeMismatch", <|
			"MessageTemplate" -> "`1` has type `2`, but the expected type is `3`.",
			"MessageParameters" -> {HoldForm @@ ToExpression[private <> "recursionResult^2 + 1", InputForm, HoldComplete], HoldForm["ℤ"], "natural numbers"}
		|>]]
	],
	"recursionResult^2 + 1 has type ℤ, but the expected type is natural numbers.",
	TestID -> "The-reason-an-axiom-keeps-names-its-term-on-one-line-without-contexts"
]

(* A positive argument and a computed positive argument can occur in the
   same expression. The second call requires its own strict inequality. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{properSum, amicableQ, declarations, environment},
			properSum[n_Integer?Positive] := DivisorSigma[1, n] - n;
			amicableQ[n_Integer?Positive] := With[{m = properSum[n]}, m =!= n && m > 0 && properSum[m] === n];
			amicableQ[___] := False;
			declarations = TypeTheoryFormalize[amicableQ, "NumberTheory"];
			MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] && (
				environment = TypeTheoryEnvironment["NumberTheory", declarations];
				AllTrue[{
					TypeTheoryProof[! amicableQ[1], environment, {"Decide"}],
					TypeTheoryProof[! amicableQ[6], environment, {"Decide"}],
					TypeTheoryProof[amicableQ[220], environment, {"Decide"}],
					TypeTheoryProof[amicableQ[284], environment, {"Decide"}]
				}, Function[proof, MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {}]]
			)
		]
	],
	True,
	TestID -> "A-positive-value-computed-by-a-function-can-be-passed-back-to-it-under-a-guard"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{offset, successor, branch, alternative, weak, negative, other, reversed, read},
			offset[n_Integer?Positive] := n - 2;
			successor[m_Integer?Positive] := m + 1;
			branch[n_Integer?Positive] := With[{m = offset[n]}, If[m > 0, successor[m], 0]];
			alternative[n_Integer?Positive] := With[{m = offset[n]}, m <= 0 || successor[m] > 1];
			weak[n_Integer?Positive] := With[{m = offset[n]}, If[m >= 0, successor[m], 0]];
			negative[n_Integer?Positive] := With[{m = offset[n]}, m != 0 && successor[m] > 0];
			other[n_Integer?Positive] := With[{m = offset[n]}, m > 0 && successor[offset[n + 1]] > 0];
			reversed[n_Integer?Positive] := With[{m = offset[n]}, If[m > 0, 0, successor[m]]];
			read = Map[Function[name, TypeTheoryFormalize[name, "NumberTheory"]], {branch, alternative, weak, negative, other, reversed}];
			AllTrue[Take[read, 2], MatchQ[{__TypeTheoryDefinition}]] && AllTrue[Drop[read, 2], MatchQ[{___, _TypeTheoryAxiom}]] &&
				With[{environment = TypeTheoryEnvironment["NumberTheory", First[read]]},
					AllTrue[{
						TypeTheoryProof[branch[1] == 0, environment, {"Decide"}],
						TypeTheoryProof[branch[2] == 0, environment, {"Decide"}],
						TypeTheoryProof[branch[3] == 2, environment, {"Decide"}]
					}, Function[proof, MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {}]]
				]
		]
	],
	True,
	TestID -> "A-sign-bound-is-local-to-the-tested-call-and-to-the-branch-where-it-holds"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{primeDifferences, descending, declarations},
			primeDifferences[m_Integer?Positive, n_Integer?Positive] /; m <= n := Differences[Prime[Range[m, n]]];
			descending[n_Integer?Positive] := Fold[Function[{v, i}, If[i < n, Append[v, Subtract[Prime[i], Prime[i + 1]]], v]], {}, Range[n]];
			declarations = TypeTheoryFormalize[primeDifferences, "NumberTheory"];
			MatchQ[declarations, {_TypeTheoryDefinition}] &&
				MatchQ[TypeTheoryFormalize[descending, "NumberTheory"], {___, _TypeTheoryAxiom}] &&
				With[{environment = TypeTheoryEnvironment["NumberTheory", declarations]},
					AllTrue[{
						TypeTheoryProof[primeDifferences[1, 1] == {}, environment, {"Reflexivity"}],
						TypeTheoryProof[primeDifferences[1, 4] == {1, 2, 2}, environment, {"Reflexivity"}],
						TypeTheoryProof[primeDifferences[2, 5] == {2, 2, 4}, environment, {"Reflexivity"}]
					}, Function[proof, MatchQ[proof, _TypeTheoryProof] && proof["Goals"] === {}]]
				]
		]
	],
	True,
	TestID -> "Differences-of-consecutive-primes-have-the-indices-of-the-smaller-primes"
]

(* a recursion on a natural number whose step subtracts, of a value at 0 that is a natural number, reads with results in
   the integers, where in the natural numbers its step would not type, and computes as Wolfram's: Sylvester's sequence
   s(n) = s(n - 1)^2 - s(n - 1) + 1 from 2, by two definitions and by an If, a recursion that goes below 0,
   a(n) = a(n - 1) - n from 5, and the recurrences on the two values before, 4 a(n - 1) - a(n - 2) and
   2 a(n - 1) - a(n - 2) + 1 *)
VerificationTest[
	Block[{sylvesterNumber, sylvesterByIf, droppingBelowZero, fourTimesLess, twiceLessPlusOne, numbers = TypeTheoryEnvironment["NumberTheory"]},
		sylvesterNumber[0] = 2;
		sylvesterNumber[n_Integer?Positive] := sylvesterNumber[n - 1]^2 - sylvesterNumber[n - 1] + 1;
		sylvesterByIf[n_Integer?NonNegative] := If[n == 0, 2, sylvesterByIf[n - 1]^2 - sylvesterByIf[n - 1] + 1];
		droppingBelowZero[0] = 5;
		droppingBelowZero[n_Integer?Positive] := droppingBelowZero[n - 1] - n;
		fourTimesLess[0] = 0;
		fourTimesLess[1] = 1;
		fourTimesLess[n_Integer /; n >= 2] := 4 fourTimesLess[n - 1] - fourTimesLess[n - 2];
		twiceLessPlusOne[0] = 1;
		twiceLessPlusOne[1] = 2;
		twiceLessPlusOne[n_Integer /; n >= 2] := 2 twiceLessPlusOne[n - 1] - twiceLessPlusOne[n - 2] + 1;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			Map[
				Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[Range[0, 5], Function[argument, With[{value = symbol[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
						]]]
					]
				]],
				{sylvesterNumber, sylvesterByIf, droppingBelowZero, fourTimesLess, twiceLessPlusOne}
			]
		]
	],
	True | ConstantArray[True, 5],
	SameTest -> MatchQ,
	TestID -> "A-recursion-whose-step-subtracts-reads-with-results-in-the-integers"
]

(* the sum and the product of a range or a table, Plus @@ Range[n], Times @@ Range[n], Total[Range[n]] and
   Plus @@ Table[k^2, {k, n}], are the Sum and Product over it, and the sums of the powers of the divisors of a positive
   n, Total[Divisors[n]], Length[Divisors[n]], DivisorSigma[2, n] and DivisorSigma[1, n + 1] of a natural n, calls of
   the library's DivisorSigma; each computes as Wolfram does. Divisors of an n not known positive stay, since
   Divisors[0] does not evaluate, and DivisorSigma of one is not read, since the library's is 0 at 0 *)
VerificationTest[
	Block[{triangularByApply, factorialByApply, triangularByTotal, squaresByApply, divisorSumByDivisors, divisorCountByDivisors, divisorSquaresBySigma, sigmaOfSuccessor, divisorSumOfInteger, sigmaOfNatural, numbers = TypeTheoryEnvironment["NumberTheory"]},
		triangularByApply[n_Integer?NonNegative] := Plus @@ Range[n];
		factorialByApply[n_Integer?NonNegative] := Times @@ Range[n];
		triangularByTotal[n_Integer?NonNegative] := Total[Range[n]];
		squaresByApply[n_Integer?NonNegative] := Plus @@ Table[k^2, {k, n}];
		divisorSumByDivisors[n_Integer?Positive] := Total[Divisors[n]];
		divisorCountByDivisors[n_Integer?Positive] := Length[Divisors[n]];
		divisorSquaresBySigma[n_Integer?Positive] := DivisorSigma[2, n];
		sigmaOfSuccessor[n_Integer?NonNegative] := DivisorSigma[1, n + 1];
		divisorSumOfInteger[n_Integer] := Total[Divisors[n]];
		sigmaOfNatural[n_Integer?NonNegative] := DivisorSigma[1, n];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {triangularByApply, factorialByApply, triangularByTotal, squaresByApply, divisorSumByDivisors, divisorCountByDivisors, divisorSquaresBySigma, sigmaOfSuccessor}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {1, 6, 7, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
								]]]
							]
						],
						! FreeQ[WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[WolframInstitute`TypeTheory`PackageScope`definitionStatements[divisorSumOfInteger]], Divisors],
						Map[Function[read, ! FreeQ[Last[read], DivisorSigma]], Take[reads, -4]],
						Replace[TypeTheoryFormalize[sigmaOfNatural, numbers], {{___, TypeTheoryAxiom[___, "Annotation" -> annotation_, ___]} :> Lookup[annotation, "NotRead"], other_ :> other}]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True, True, True, True}, True, True, {True, True, True, True}, "Call"},
	SameTest -> MatchQ,
	TestID -> "Sums-and-products-of-ranges-and-divisors-read-as-Sum-and-Product"
]

(* the iterators of sums, products, tables and quantifiers over a Range are natural numbers from a natural lower bound
   and positive ones from a positive bound, so that the idioms of divisors and of the square root read inside them: the
   sums of DivisorSigma[1, k] and of the number of divisors over 1 <= k <= n and of Floor[Sqrt[k]] over 0 <= k <= n,
   each as Wolfram computes it. DivisorSigma of an iterator from 0 is refused, and so is DivisorSigma of an iterator
   named as an argument of the left side. The variable of a predicate over Range[n] is positive too, in a predicate that
   names no local, which the compiler quotes *)
VerificationTest[
	Block[{sigmaSummatory, divisorCountSummatory, rootSummatory, sigmaFromZero, shadowedIterator, sigmaAboveItself, numbers = TypeTheoryEnvironment["NumberTheory"]},
		sigmaSummatory[n_Integer?NonNegative] := Sum[DivisorSigma[1, k], {k, 1, n}];
		divisorCountSummatory[n_Integer?NonNegative] := Sum[Length[Divisors[k]], {k, n}];
		rootSummatory[n_Integer?NonNegative] := Sum[Floor[Sqrt[k]], {k, 0, n}];
		sigmaFromZero[n_Integer?NonNegative] := Sum[DivisorSigma[1, k], {k, 0, n}];
		shadowedIterator[k_Integer?NonNegative] := Sum[DivisorSigma[1, k], {k, 1, 3}];
		sigmaAboveItself[n_Integer?Positive] := AllTrue[Range[n], Function[d, DivisorSigma[1, d] >= d + 1 || d == 1]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {sigmaSummatory, divisorCountSummatory, rootSummatory}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {0, 1, 5, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"
								]]]
							]
						],
						Map[
							Function[symbol, Replace[TypeTheoryFormalize[symbol, numbers], {{___, TypeTheoryAxiom[___, "Annotation" -> annotation_, ___]} :> Lookup[annotation, "NotRead"], other_ :> other}]],
							{sigmaFromZero, shadowedIterator}
						],
						MatchQ[Last[TypeTheoryFormalize[sigmaAboveItself, numbers]], _TypeTheoryDefinition]
					}
				]
			]
		]
	],
	True | {{True, True, True}, True, {"Call", "Call"}, True},
	SameTest -> MatchQ,
	TestID -> "Idioms-of-an-iterator-read-inside-sums-from-its-lower-bound"
]

(* a recursion whose clauses take only the arguments their patterns bound from below, n_Integer?Positive at 1 and a
   literal by itself, reads through fuel where every call keeps its arguments there: the odd part and the 2-adic
   valuation call themselves at Quotient[n, 2] where n is even, at least 1, and the binary length from 1 where n is not
   1; each computes as Wolfram does. stepDown reaches stepDown[0], which no clause takes and Wolfram leaves
   unevaluated, so it is no definition. The analyses have four times their time limits, which are of the wall clock,
   since a loaded machine at a fraction of a CPU missed them (wl-build4 at 0.4 CPU, 2026-12-04) *)
VerificationTest[
	Block[
		{oddPart, twoAdicValuation, binaryLengthFromOne, stepDown, numbers = TypeTheoryEnvironment["NumberTheory"], WolframInstitute`TypeTheory`PackageScope`$superfunctionScale = 4},
		oddPart[n_Integer?Positive] := If[OddQ[n], n, oddPart[Quotient[n, 2]]];
		twoAdicValuation[n_Integer?Positive] := If[OddQ[n], 0, 1 + twoAdicValuation[Quotient[n, 2]]];
		binaryLengthFromOne[1] = 1;
		binaryLengthFromOne[n_Integer?Positive] := 1 + binaryLengthFromOne[Quotient[n, 2]];
		stepDown[n_Integer?Positive] := If[n == 1, 0, 1 + stepDown[n - 2]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {oddPart, twoAdicValuation, binaryLengthFromOne}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {1, 6, 7, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]}, First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"]]]
							]
						],
						MatchQ[Last[TypeTheoryFormalize[stepDown, numbers]], _TypeTheoryAxiom]
					}
				]
			]
		]
	],
	True | {{True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "A-recursion-whose-calls-stay-at-the-bounds-of-its-patterns-reads-through-fuel"
]

(* Stern's diatomic sequence, s(0) = 0, s(1) = 1, s(2 m) = s(m) and s(2 m + 1) = s(m) + s(m + 1), reads through fuel by
   the decrease of its argument, as literal cases and conditions on the argument or as an If: the conditions of the left
   side, n_Integer /; n >= 2 && EvenQ[n] or n_Integer?OddQ /; n >= 2, make n/2, (n - 1)/2 and (n + 1)/2 the quotients by
   2 they equal, Quotient[n, 2] and Quotient[n, 2] + 1, an argument's condition is its clause's, and n == 0, n == 1 and
   EvenQ and OddQ of an n >= 2 cover the natural numbers; each computes as Wolfram does. Without its case at 1, which
   the calls reach and Wolfram leaves unevaluated, it stays an axiom. The analyses have four times their time limits, as
   the If's three decreases take most of its own at 0.4 CPU *)
VerificationTest[
	Block[
		{sternByLiterals, sternByTests, sternByIf, sternWithoutOne, numbers = TypeTheoryEnvironment["NumberTheory"], WolframInstitute`TypeTheory`PackageScope`$superfunctionScale = 4},
		sternByLiterals[0] = 0;
		sternByLiterals[1] = 1;
		sternByLiterals[n_Integer /; n >= 2 && EvenQ[n]] := sternByLiterals[n/2];
		sternByLiterals[n_Integer /; n >= 2 && OddQ[n]] := sternByLiterals[(n - 1)/2] + sternByLiterals[(n + 1)/2];
		sternByTests[0] = 0;
		sternByTests[1] = 1;
		sternByTests[n_Integer?EvenQ /; n >= 2] := sternByTests[n/2];
		sternByTests[n_Integer?OddQ /; n >= 2] := sternByTests[(n - 1)/2] + sternByTests[(n + 1)/2];
		sternByIf[n_Integer?NonNegative] := If[n < 2, n, If[EvenQ[n], sternByIf[n/2], sternByIf[(n - 1)/2] + sternByIf[(n + 1)/2]]];
		sternWithoutOne[0] = 0;
		sternWithoutOne[n_Integer /; n >= 2 && EvenQ[n]] := sternWithoutOne[n/2];
		sternWithoutOne[n_Integer /; n >= 2 && OddQ[n]] := sternWithoutOne[(n - 1)/2] + sternWithoutOne[(n + 1)/2];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {sternByLiterals, sternByTests, sternByIf}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[Last[read], _TypeTheoryDefinition]], reads],
						With[{read = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[
								Tuples[{symbols, {0, 1, 2, 5, 9, 12}}],
								Apply[Function[{function, argument}, With[{value = function[argument]}, First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], read]]] === "true"]]]
							]
						],
						MatchQ[Last[TypeTheoryFormalize[sternWithoutOne, numbers]], _TypeTheoryAxiom]
					}
				]
			]
		]
	],
	True | {{True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "Stern-s-sequence-by-literal-cases-and-conditions-on-its-argument-reads-through-fuel"
]

(* Six calls can use the general membership declaration. With
   both arguments unknown or an untyped input to the residue
   test, the compiler needs a type for the function itself. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{inPair, hasZero, fromRange, hasPair, arbitrary, reduced, entry, natural, signed,
			residues, base = TypeTheoryEnvironment["NumberTheory"]},
			residues[m_Integer?Positive] := Union[PowerMod[Range[0, m/2], 2, m]];
			inPair[x_] := MemberQ[{0, 1}, x];
			hasZero[x_] := MemberQ[x, 0];
			fromRange[x_] := MemberQ[Range[5], x];
			hasPair[x_] := MemberQ[x, {1, 2}];
			arbitrary[x_, a_] := MemberQ[x, a];
			reduced[a_, m_Integer?Positive] := MemberQ[residues[m], Mod[a, m]];
			entry[a_, m_Integer?Positive] := MemberQ[residues[m], a];
			natural[x_, a_Integer?NonNegative] := MemberQ[x, a];
			signed[v_, a_Integer] := MemberQ[v, a];
			AllTrue[{inPair, hasZero, fromRange, hasPair, natural, signed}, Function[symbol,
				With[{read = TypeTheoryFormalize[symbol, base]},
					MatchQ[read, {___, _TypeTheoryDefinition}] && ! FreeQ[read, MemberQ] &&
					(symbol =!= fromRange || ! FreeQ[read, Range])
				]
			]] &&
			AllTrue[{arbitrary, reduced, entry}, Function[symbol, MatchQ[TypeTheoryFormalize[symbol, base], {___, _TypeTheoryAxiom}]]]
		]
	],
	True,
	TestID -> "Unrestricted-membership-keeps-the-general-declaration-or-asks-for-a-type"
]

(* Reading a second caller in the original environment must not
   reuse a type inferred for a different declaration. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{weight, firstCaller, joined, secondCaller, typed, base = TypeTheoryEnvironment["NumberTheory"]},
			weight[x_] := Total[Unitize[x]];
			firstCaller[x_] := weight[x];
			joined[x_] := weight[Join[x, x]];
			typed[x : {___Integer}] := weight[x];
			secondCaller[x_] := weight[x];
			With[{before = TypeTheoryFormalize[firstCaller, base]},
				MatchQ[before, {_TypeTheoryAxiom, _TypeTheoryDefinition}] && ! FreeQ[before, weight] &&
				MatchQ[TypeTheoryFormalize[weight, base], {___, _TypeTheoryAxiom}] &&
				MatchQ[TypeTheoryFormalize[joined, base], {___, _TypeTheoryAxiom}] &&
				MatchQ[TypeTheoryFormalize[typed, base], {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{after = TypeTheoryFormalize[secondCaller, base]},
					MatchQ[after, {_TypeTheoryAxiom, _TypeTheoryDefinition}] && ! FreeQ[after, weight]
				]
			]
		]
	],
	True,
	TestID -> "An-unrestricted-count-and-its-callers-keep-their-original-axiom-readings"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{literal, call, pair, unitary, base = TypeTheoryEnvironment["NumberTheory"]},
			unitary[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
			literal[x_] := Max[Intersection[x, {1, 2}]] === 1;
			call[x_] := Max[Intersection[unitary[x], unitary[8]]] === 1;
			pair[x_, y_] := Max[Intersection[x, y]] === 1;
			AllTrue[{literal, call, pair}, Function[symbol, MatchQ[TypeTheoryFormalize[symbol, base], {___, _TypeTheoryAxiom}]]]
		]
	],
	True,
	TestID -> "An-unknown-list-or-an-unknown-argument-keeps-the-maximum-of-an-intersection-opaque"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{count, select, base = TypeTheoryEnvironment["NumberTheory"]},
			count[x_, n_Integer?Positive] := Count[Range[n], _?(# == x &)];
			select[x_, n_Integer?Positive] := Select[Range[n], # == x &];
			AllTrue[{count, select}, Function[symbol, MatchQ[TypeTheoryFormalize[symbol, base], {___, _TypeTheoryAxiom}]]]
		]
	],
	True,
	TestID -> "A-range-does-not-give-the-captured-value-in-a-count-or-selection-a-type"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{residues, optional, scale, base = TypeTheoryEnvironment["NumberTheory"]},
			residues[m_Integer?Positive] := Union[PowerMod[Range[0, m/2], 2, m]];
			optional[x_, n_ : 2] := MemberQ[residues[n], x];
			scale[x_, n_ : 2] := n x;
			With[{
				full = TypeTheoryFormalize[scale, base, "Type" -> Integers -> Integers -> Integers],
				short = TypeTheoryFormalize[scale, base, "Type" -> Integers -> Integers, "Arity" -> 1]
			},
				MatchQ[TypeTheoryFormalize[optional, base], Failure["Unformalizable", _]] &&
				ListQ[TypeTheoryFormalize[optional, base, "Arity" -> 1]] &&
				MatchQ[full, {_TypeTheoryDefinition}] && MatchQ[short, {_TypeTheoryDefinition}] &&
				TypeTheoryProof[scale[-3, 4] == -12, TypeTheoryEnvironment[base, full], {"Decide"}]["Goals"] === {} &&
				TypeTheoryProof[scale[-3] == -6, TypeTheoryEnvironment[base, short], {"Decide"}]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "An-integer-default-alone-does-not-select-the-domain-of-an-unrestricted-pattern"
]

(* Known domains allow each of the six readings without any axiom. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{residues, reduced, natural, signed, weight, direct, delegated, unitary, common,
			base = TypeTheoryEnvironment["NumberTheory"]},
			residues[m_Integer?Positive] := Union[PowerMod[Range[0, m/2], 2, m]];
			reduced[a_Integer, m_Integer?Positive] := MemberQ[residues[m], Mod[a, m]];
			natural[a_Integer?NonNegative, m_Integer?Positive] := MemberQ[residues[m], a];
			signed[v : {___Integer}, a_Integer] := MemberQ[v, a];
			weight[v_] := Total[Unitize[v]];
			direct[x : {___Integer}] := Total[Unitize[x]];
			delegated[x : {___Integer}] := weight[x];
			unitary[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
			common[x_Integer?Positive] := Max[Intersection[unitary[x], unitary[8]]] === 1;
			AllTrue[{reduced, natural, signed, direct, delegated, common}, Function[symbol,
				MatchQ[TypeTheoryFormalize[symbol, base], {__TypeTheoryDefinition}]
			]]
		]
	],
	True,
	TestID -> "Typed-membership-nonzero-counts-and-common-unitary-divisors-need-no-axioms"
]

(* The result of a modular power is natural. An unrestricted name
   or a pattern in the same position can mean something else. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{residues, contains, literal, arbitrary, untyped, unknown, unrestricted, modulus, base = TypeTheoryEnvironment["NumberTheory"]},
			residues[m_Integer?Positive] := Union[PowerMod[Range[0, m/2], 2, m]];
			contains[a_Integer?NonNegative, m_Integer?Positive] := MemberQ[residues[m], a];
			literal[m_Integer?Positive] := MemberQ[residues[m], 0];
			arbitrary[items_, entry_] := MemberQ[items, entry];
			untyped[a_, m_Integer?Positive] := MemberQ[residues[m], Mod[a, m]];
			unknown[items_, a_Integer?NonNegative] := MemberQ[items, a];
			unrestricted[items : {___Integer}, a_] := MemberQ[items, a];
			modulus[a_Integer, m_] := MemberQ[residues[m], Mod[a, m]];
			With[{declarations = TypeTheoryFormalize[contains, base]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				MatchQ[TypeTheoryFormalize[literal, base], {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! FreeQ[TypeTheoryFormalize[unknown, base], MemberQ] &&
				MatchQ[TypeTheoryFormalize[unrestricted, base], {TypeTheoryAxiom[unrestricted, _, __,
					"Annotation" -> KeyValuePattern["NotRead" -> "Pattern"]]}] &&
				MatchQ[TypeTheoryFormalize[modulus, base], {TypeTheoryAxiom[modulus, _, __,
					"Annotation" -> KeyValuePattern[{"NotRead" -> "Type", "Message" -> _String?(StringContainsQ[#, "modulus"] &)}]]}] &&
				AllTrue[{untyped, arbitrary}, Function[symbol, MatchQ[TypeTheoryFormalize[symbol, base], {___, _TypeTheoryAxiom}]]] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[contains[4, 5], read, {"Decide"}]["Goals"] === {} &&
					TypeTheoryProof[! contains[2, 5], read, {"Decide"}]["Goals"] === {} &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[contains[0, 0], read]]]
				]
			]
		]
	],
	True,
	TestID -> "Membership-of-a-natural-residue-needs-both-the-list-and-the-entry-types"
]

(* Compute a list in ascending order with no repetitions, then test a signed
   value modulo m against the computed list. Missing 0 would break m = 1. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{squares, member, cubes, unknownSign, unrestricted, pattern, environment = TypeTheoryEnvironment["NumberTheory"]},
			squares[m_Integer?Positive] := Union[PowerMod[Range[0, m/2], 2, m]];
			member[a_Integer, m_Integer?Positive] := MemberQ[squares[m], Mod[a, m]];
			member[___] := False;
			cubes[m_Integer?Positive] := Union[PowerMod[Range[0, m/3], 3, m]];
			unknownSign[m_Integer] := Union[PowerMod[Range[0, m/2], 2, m]];
			unrestricted[m_Integer?NonNegative] := Union[PowerMod[Range[0, m/2], 2, m]];
			pattern[m_Integer?Positive] := MemberQ[squares[m], _Integer];
			With[{declarations = Join[TypeTheoryFormalize[member, environment], TypeTheoryFormalize[cubes, environment]]},
				MatchQ[declarations, {__TypeTheoryDefinition}] &&
				AllTrue[{unknownSign, unrestricted, pattern}, Function[symbol,
					! MatchQ[TypeTheoryFormalize[symbol, environment], {__TypeTheoryDefinition}]
				]] && With[{read = TypeTheoryEnvironment[environment, declarations]},
					AllTrue[{1, 2, 3, 5, 6, 8}, Function[m, With[{sq = squares[m], cb = cubes[m]},
						DefinitionallyEqualQ[TypeTheoryTerm[squares[m], read], TypeTheoryTerm[sq, read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[cubes[m], read], TypeTheoryTerm[cb, read]]
					]]] &&
					First[NormalForm[TypeTheoryTerm[DecideProposition[member[-1, 5]], read]]] === "true" &&
					First[NormalForm[TypeTheoryTerm[DecideProposition[member[-1, 3]], read]]] === "false" &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[member[0, 0], read]]]
				]
			]
		]
	],
	True,
	TestID -> "Modular-powers-are-listed-once-in-order-and-membership-compares-the-signed-remainder"
]

(* The number of indices in 0 through n - 1 is n, also at n = 0. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{evens, unbounded, environment = TypeTheoryEnvironment["NumberTheory"]},
			evens[n_Integer?NonNegative] := Select[Range[0, n - 1], EvenQ];
			unbounded[n_Integer] := Select[Range[0, n - 1], EvenQ];
			With[{declarations = TypeTheoryFormalize[evens, environment]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unbounded, environment], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[environment, declarations]},
					DefinitionallyEqualQ[TypeTheoryTerm[evens[0], read], TypeTheoryTerm[Typed[{}, {Naturals}], read]] &&
					DefinitionallyEqualQ[TypeTheoryTerm[evens[1], read], TypeTheoryTerm[{0}, read]] &&
					DefinitionallyEqualQ[TypeTheoryTerm[evens[7], read], TypeTheoryTerm[{0, 2, 4, 6}, read]]
				]
			]
		]
	],
	True,
	TestID -> "Selection-from-zero-through-a-natural-predecessor-also-works-for-the-empty-range"
]

(* Only the chosen branches know that the division is exact. A fact about
   one argument cannot justify dividing another. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{quarter, either, opposite, otherArgument, wrongBranch, environment = TypeTheoryEnvironment["NumberTheory"]},
			quarter[n_Integer] := Mod[n, 4] == 0 && SquareFreeQ[n/4] && MemberQ[{2, 3}, Mod[n/4, 4]];
			either[n_Integer] := Mod[n, 4] != 0 || SquareFreeQ[n/4];
			opposite[n_Integer] := Mod[n, 4] != 0 && SquareFreeQ[n/4];
			otherArgument[n_Integer, k_Integer] := Mod[n, 4] == 0 && SquareFreeQ[k/4];
			wrongBranch[n_Integer] := Mod[n, 4] == 0 || SquareFreeQ[n/4];
			With[{declarations = Join[TypeTheoryFormalize[quarter, environment], TypeTheoryFormalize[either, environment]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				AllTrue[{opposite, otherArgument, wrongBranch}, Function[symbol,
					! MatchQ[TypeTheoryFormalize[symbol, environment], {__TypeTheoryDefinition}]
				]] && With[{read = TypeTheoryEnvironment[environment, declarations]},
					AllTrue[{-12, -8, -4, -3, 0, 1, 2, 4, 5, 8, 12, 16, 24, 28}, Function[n,
						First[NormalForm[TypeTheoryTerm[DecideProposition[quarter[n]], read]]] === If[quarter[n], "true", "false"] &&
						First[NormalForm[TypeTheoryTerm[DecideProposition[either[n]], read]]] === If[either[n], "true", "false"]
					]]
				]
			]
		]
	],
	True,
	TestID -> "Earlier-conjuncts-and-negated-disjuncts-justify-only-their-own-exact-quotients"
]

(* The first two primes are 2 and 3. A list of primes through 2 has no gaps. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{sift, largest, mayBeEmpty, environment = TypeTheoryEnvironment["NumberTheory"]},
			sift[n_Integer /; n >= 2] := Prime[Range[PrimePi[n]]];
			sift[{a_Integer, b_Integer}] /; 2 <= a <= b := Prime[Range[PrimePi[a - 1] + 1, PrimePi[b]]];
			largest[n_Integer?Positive] /; PrimePi[n] >= 2 := Max[Differences[Prime[Range[PrimePi[n]]]]];
			mayBeEmpty[n_Integer?Positive] := Max[Differences[Prime[Range[PrimePi[n]]]]];
			With[{declarations = Join[
				TypeTheoryFormalize[sift, environment, "Type" -> Subtype[Typed[u, Naturals] |-> u >= 2] -> {Naturals}],
				TypeTheoryFormalize[largest, environment]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[mayBeEmpty, environment], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[sift, environment, "Type" -> Subtype[Typed[u, Naturals] |-> u >= 1] -> {Naturals}],
					{__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[environment, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[largest[2], read]]] &&
					DefinitionallyEqualQ[TypeTheoryTerm[sift[2], read], TypeTheoryTerm[{2}, read]] &&
					AllTrue[{3, 4, 5, 7, 10, 12, 17}, Function[n, With[{values = sift[n], gap = largest[n]},
						TypeTheoryProof[largest[n] == gap, read, {"Decide"}]["Goals"] === {} &&
						DefinitionallyEqualQ[TypeTheoryTerm[sift[n], read], TypeTheoryTerm[values, read]]
					]]]
				]
			]
		]
	],
	True,
	TestID -> "Prime-indices-through-a-bound-and-their-largest-gap-respect-their-minimum-bounds"
]

(* A tighter predicate can select the first clause, but the body
   still needs the lower bound written in the pattern. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{primesThrough, base = TypeTheoryEnvironment["NumberTheory"]},
			primesThrough[n_Integer /; n >= 2] := Prime[Range[PrimePi[n]]];
			primesThrough[{a_Integer, b_Integer}] /; 2 <= a <= b := Prime[Range[PrimePi[a - 1] + 1, PrimePi[b]]];
			With[{
				inside = TypeTheoryFormalize[primesThrough, base, "Type" -> Subtype[Typed[u, Naturals] |-> u > 2] -> {Naturals}],
				outside = TypeTheoryFormalize[primesThrough, base, "Type" -> Subtype[Typed[u, Naturals] |-> u >= 1] -> {Naturals}]
			},
				MatchQ[inside, {_TypeTheoryDefinition}] && ! MatchQ[outside, {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, inside]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[primesThrough[2], read]]] &&
					DefinitionallyEqualQ[TypeTheoryTerm[primesThrough[3], read], TypeTheoryTerm[{2, 3}, read]] &&
					DefinitionallyEqualQ[TypeTheoryTerm[primesThrough[5], read], TypeTheoryTerm[{2, 3, 5}, read]]
				]
			]
		]
	],
	True,
	TestID -> "A-stricter-natural-domain-keeps-the-lower-bound-of-the-guarded-clause"
]

(* A positive argument needs only the normal pair of its integer.
   The caller can live in Integers without the number theory library. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{equalsThree, guarded, unsafe, base = TypeTheoryEnvironment["Integers"]},
			equalsThree[n_Integer?Positive] := n == 3;
			guarded[n_Integer] := n > 0 && equalsThree[n];
			unsafe[n_Integer] := n >= 0 && equalsThree[n];
			With[{declarations = TypeTheoryFormalize[guarded, base]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unsafe, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[guarded[3] && ! guarded[1] && ! guarded[0] && ! guarded[-3], read, {"Decide"}]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Passing-a-positive-integer-to-a-guarded-helper-needs-only-the-integers"
]

(* The position of zero in the index range determines whether an empty table or a
   singleton is produced. Check the entries of a rational table through both projections. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{squares, fromZero, initialNumbers, records, invalidPower, negativeBound, base = TypeTheoryEnvironment["NumberTheory"]},
			squares[n_Integer?NonNegative] := Table[j^2, {j, n}];
			fromZero[n_Integer?NonNegative] := Table[j^2, {j, 0, n - 1}];
			initialNumbers[n_Integer?NonNegative] := Table[BernoulliB[k], {k, 0, n}];
			records[n_Integer?NonNegative] := Table[IntegerDigits[k], {k, 1, n}];
			invalidPower[n_Integer?NonNegative] := Table[j^0, {j, 0, n}];
			negativeBound[n_Integer] := Table[j^2, {j, 0, n}];
			With[{declarations = Join[
				TypeTheoryFormalize[squares, base], TypeTheoryFormalize[fromZero, base],
				TypeTheoryFormalize[initialNumbers, base], TypeTheoryFormalize[records, base]
			]},
				Length[declarations] === 4 && MatchQ[declarations, {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[invalidPower, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[negativeBound, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					AllTrue[{0, 1, 2, 4}, Function[n, With[{
						atOne = squares[n], atZero = fromZero[n], digits = records[n],
						above = Numerator /@ initialNumbers[n], below = Denominator /@ initialNumbers[n]
					},
						DefinitionallyEqualQ[TypeTheoryTerm[squares[n], read], TypeTheoryTerm[Typed[atOne, {Naturals}], read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[fromZero[n], read], TypeTheoryTerm[Typed[atZero, {Naturals}], read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[records[n], read], TypeTheoryTerm[Typed[digits, {{Naturals}}], read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[Map[Numerator, initialNumbers[n]], read], TypeTheoryTerm[Typed[above, {Integers}], read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[Map[Denominator, initialNumbers[n]], read], TypeTheoryTerm[below, read]]
					]]]
				]
			]
		]
	],
	True,
	TestID -> "Tables-beginning-at-zero-or-one-preserve-the-number-and-order-of-the-entries"
]

(* An odd run in the middle cannot be repaired by an even run at the end.
   These include zero, no runs, a run at either end, and an interior run. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{evenZeroes, evenOnes, other, unrestricted, base = TypeTheoryEnvironment["NumberTheory"]},
			evenZeroes[0] := 1;
			evenZeroes[n_Integer?Positive] := Boole[AllTrue[Cases[Split[IntegerDigits[n, 2]], r : {0 ..} :> Length[r]], EvenQ]];
			evenOnes[n_Integer?NonNegative, b_Integer] /; b >= 2 :=
				Boole[AllTrue[Cases[Split[IntegerDigits[n, b]], r : {1 ..} :> Length[r]], EvenQ]];
			other[n_Integer?NonNegative] := Boole[AllTrue[Cases[Split[IntegerDigits[n, 2]], r : {0 ..} :> Length[r] + 1], EvenQ]];
			unrestricted[n_Integer?NonNegative, b_Integer] :=
				Boole[AllTrue[Cases[Split[IntegerDigits[n, b]], r : {1 ..} :> Length[r]], EvenQ]];
			With[{declarations = Join[TypeTheoryFormalize[evenZeroes, base], TypeTheoryFormalize[evenOnes, base]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[other, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unrestricted, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					AllTrue[{0, 1, 2, 3, 4, 8, 9, 17, 20, 36, 65, 81}, Function[n,
						First[NormalForm[TypeTheoryTerm[evenZeroes[n], read]]] === evenZeroes[n] &&
						First[NormalForm[TypeTheoryTerm[evenOnes[n, 3], read]]] === evenOnes[n, 3]
					]] &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[evenOnes[2, 1], read]]]
				]
			]
		]
	],
	True,
	TestID -> "Even-lengths-of-equal-digit-runs-check-the-endpoints-and-every-completed-run"
]

(* NestList includes the initial value and takes one fewer step than the
   requested length. Both the positive length and the initial value matter. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{rows, fractions, possiblyEmpty, fromZero, base = TypeTheoryEnvironment["NumberTheory"]},
			rows[n_Integer?Positive] := NestList[Function[row, FoldList[Plus, Last[row], row]], {1}, n - 1];
			fractions[n_Integer?Positive] := NestList[1/(2 Floor[#] + 1 - #) &, 1, n - 1];
			possiblyEmpty[n_Integer?NonNegative] := NestList[Function[row, FoldList[Plus, Last[row], row]], {1}, n - 1];
			fromZero[n_Integer?Positive] := NestList[1/(2 Floor[#] + 1 - #) &, 0, n - 1];
			With[{declarations = Join[TypeTheoryFormalize[rows, base], TypeTheoryFormalize[fractions, base]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[possiblyEmpty, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[fromZero, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					AllTrue[{1, 2, 3, 5}, Function[n, With[{
						triangle = rows[n], above = Numerator /@ fractions[n], below = Denominator /@ fractions[n]
					},
						DefinitionallyEqualQ[TypeTheoryTerm[rows[n], read], TypeTheoryTerm[triangle, read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[Map[Numerator, fractions[n]], read], TypeTheoryTerm[Typed[above, {Integers}], read]] &&
						DefinitionallyEqualQ[TypeTheoryTerm[Map[Denominator, fractions[n]], read], TypeTheoryTerm[below, read]]
					]]] &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[rows[0], read]]]
				]
			]
		]
	],
	True,
	TestID -> "Lists-of-positive-rational-successors-and-partial-sum-rows-include-their-initial-value"
]

(* k - 1 is negative at the first index. Even in a square, reading
   the subtraction as natural subtraction would change its value. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{shift, square, through, after, base = TypeTheoryEnvironment["NumberTheory"]},
			shift[n_Integer?NonNegative] := Table[k - 1, {k, 0, n}];
			square[n_Integer?NonNegative] := Table[(k - 1)^2, {k, 0, n}];
			through[n_Integer?NonNegative] := Table[n - k, {k, 0, n}];
			after[n_Integer?NonNegative] := Table[k - 1, {k, 1, n}];
			With[{declarations = Join[
				TypeTheoryFormalize[shift, base], TypeTheoryFormalize[square, base],
				TypeTheoryFormalize[through, base], TypeTheoryFormalize[after, base]
			]},
				Length[declarations] === 4 && MatchQ[declarations, {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						shift[0] == {-1} && shift[4] == {-1, 0, 1, 2, 3} &&
						square[4] == Typed[{1, 0, 1, 4, 9}, {Integers}] &&
						through[3] == Typed[{3, 2, 1, 0}, {Naturals}] &&
						after[3] == Typed[{0, 1, 2}, {Naturals}],
						read, {"Decide"}
					]["Goals"] === {} &&
					FailureQ[TypeTheoryProof[square[0] == Typed[{0}, {Integers}], read, {"Decide"}]]
				]
			]
		]
	],
	True,
	TestID -> "Tables-retain-the-sign-of-intermediate-differences"
]

(* Compare signed entries by integer equality. A wildcard in MemberQ
   is a pattern and cannot be substituted for an integer value. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{balance, occurs, point, hasInteger, environment = TypeTheoryEnvironment["NumberTheory"]},
			balance[v : {___Integer}] := Total[v];
			occurs[a_Integer, v : {___Integer}] := MemberQ[v, a];
			point[a_, v_List] := If[MemberQ[v, a], 1, 0];
			point[a_, v_Interval] := If[IntervalMemberQ[v, a], 1, 0];
			hasInteger[v : {___Integer}] := MemberQ[v, _Integer];
			With[{declarations = Join[
				TypeTheoryFormalize[balance, environment], TypeTheoryFormalize[occurs, environment],
				TypeTheoryFormalize[point, environment, "Type" -> Integers -> {Integers} -> Naturals]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[hasInteger, environment], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[environment, declarations]},
					TypeTheoryProof[
						balance[{}] == 0 && balance[{-2, 1, -3}] == -4 &&
						occurs[-1, {2, -1, -1}] && ! occurs[1, {-1}] && ! occurs[1, {}] &&
						point[-1, {-1, 2}] == 1 && point[0, {}] == 0 && point[0, {3, 5}] == 0,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Total-and-MemberQ-on-integers-compute-with-an-empty-list-and-with-negative-entries"
]

(* The test of entries must accept every exact integer. Check the
   guard in held form, even when the helper would have side effects. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{realEntry, vector, distribution, unit, positives, restrictive, calls = 0, touched, unknown,
			environment = TypeTheoryEnvironment["NumberTheory"]},
			realEntry[x_] := TrueQ[Head[x] =!= Complex && NumericQ[x] && Im[x] == 0];
			vector[v_] := VectorQ[v, realEntry];
			distribution[v_ /; vector[v]] := TrueQ[Min[v] >= 0 && Total[v] == 1];
			distribution[___] := False;
			unit[v_?VectorQ] := TrueQ[Total[v] == 1];
			positives[v_] := VectorQ[v, Positive];
			restrictive[v_?positives] := Total[v];
			touched[v_] := (calls++; True);
			unknown[v_?touched] := Total[v];
			Replace[HoldComplete[Subtype[Typed[u, {Integers}] |-> Length[u] > 0]], HoldComplete[domain_] :> With[
				{declarations = Join[
					TypeTheoryFormalize[distribution, environment, "Type" -> domain -> TypeUniverse[0]],
					TypeTheoryFormalize[unit, environment, "Type" -> domain -> TypeUniverse[0]]
				]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[restrictive, environment, "Type" -> domain -> Integers], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unknown, environment, "Type" -> domain -> Integers], {__TypeTheoryDefinition}] &&
				calls === 0 &&
				With[{read = TypeTheoryEnvironment[environment, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[distribution[{}], read]]] &&
					TypeTheoryProof[
						distribution[{0, 1}] && ! distribution[{-1, 2}] && ! distribution[{1, 1}] && unit[{-1, 2}],
						read, {"Decide"}
					]["Goals"] === {}
				]
			]]
		]
	],
	True,
	TestID -> "An-explicit-vector-domain-requires-coverage-of-all-its-entries-without-calling-the-guard"
]

(* The sum of absolute values uses integer addition, including the
   empty sum. The second clause cannot apply on the vector domain. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{size, sizeOfVector, base = TypeTheoryEnvironment["NumberTheory"]},
			size[v : {___Integer}] := Total[Abs[v]];
			sizeOfVector[v_?VectorQ] := Total[Abs[v]];
			sizeOfVector[m_?MatrixQ] := Max[Total[Abs[m], {2}]];
			With[{declarations = Join[
				TypeTheoryFormalize[size, base],
				TypeTheoryFormalize[sizeOfVector, base, "Type" -> Subtype[Typed[u, {Integers}] |-> Length[u] > 0] -> Integers]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						size[{}] == 0 && size[{0, 0}] == 0 && size[{-1, 2, -3}] == 6 &&
						sizeOfVector[{-2, 2, 0}] == 4 && sizeOfVector[{-5}] - 7 == -2,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "The-sum-of-absolute-values-uses-the-integer-meaning-on-an-integer-vector"
]

(* Knowing the sign of a result such as Abs[x] does not give
   an unrestricted x a number type. The same applies to the
   function used as a selection predicate. *)
VerificationTest[
	Block[{gaps, residues, selected, edges},
		gaps[n_] := Differences[Prime[Range[1, Abs[n]]]];
		residues[n_] := Differences[Prime[Range[1, Mod[n, 5]]]];
		selected[n_Integer?Positive, test_] := Select[Divisors[n], test];
		edges[n_] := EdgeCount[TuranGraph[If[n > 0, n, 1], 2]];
		AllTrue[{gaps, residues, selected, edges}, Function[symbol,
			With[{source = WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]},
				(* Prime is always held inactive until its argument has a type. *)
				WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[source] === (source /. Prime -> Inactive[Prime])
			]
		]]
	],
	True,
	TestID -> "Numerical-heads-do-not-supply-types-for-unrestricted-arguments"
]

(* The test and the range each need their own types. The numeric
   predicate does not supply a type for the upper bound. *)
VerificationTest[
	Block[{count, select, captured, shifted, named},
		count[n_] := Count[Range[n], _?(EvenQ[#] &)];
		select[n_] := Select[Range[2, n], OddQ];
		captured[k_, n_Integer?Positive] := Count[Range[n], _?(# == k &)];
		shifted[n_] := Select[Range[0, n - 1], EvenQ];
		named[test_, n_Integer?Positive] := Select[Range[n], test];
		AllTrue[{count, select, captured, shifted, named}, Function[symbol,
			With[{source = WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]},
				WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[source] === source
			]
		]]
	],
	True,
	TestID -> "Counting-and-selecting-retain-their-heads-at-unknown-bounds-or-with-untyped-arguments"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{count, countWithTest, namedTest, visits = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			count[values_List] := Count[Range[Length[values]], _?(EvenQ[#] &)];
			countWithTest[values_List] := Count[Range[Length[values]], _?((visits++; EvenQ[#]) &)];
			namedTest := (visits++; EvenQ);
			MatchQ[TypeTheoryFormalize[count, base], {___, TypeTheoryAxiom[count, _, __,
				"Annotation" -> KeyValuePattern[{
					"NotRead" -> "Form", "Message" -> _String?(StringContainsQ[#, "pattern test using EvenQ"] &)
				}]
			]}] &&
			MatchQ[TypeTheoryFormalize[countWithTest, base], {___, TypeTheoryAxiom[countWithTest, _, __,
				"Annotation" -> KeyValuePattern[{
					"NotRead" -> "Form", "Message" -> _String?(StringContainsQ[#, "visits"] && StringContainsQ[#, "EvenQ"] &)
				}]
			]}] &&
			WolframInstitute`TypeTheory`Elaboration`WolframDefinitions`Private`formDescription[
				WolframInstitute`TypeTheory`PackageScope`coreForm["Interpret"][HoldComplete[_?namedTest], {}]
			] === "an unevaluated pattern test using namedTest" &&
			visits === 0
		]
	],
	True,
	{},
	TestID -> "An-unevaluated-pattern-test-identifies-its-predicate-in-the-annotation"
]

(* An intersection need not contain natural numbers. Check the
   helper's definition without ever evaluating it. *)
VerificationTest[
	Block[{common, unitary, argument, visited = False, unknown, mixed},
		common[first_, second_] := Max[Intersection[first, second]] === 1;
		unitary[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
		argument[n_] := Max[Intersection[unitary[n], unitary[8]]] === 1;
		unknown[_] := (visited = True; {1});
		mixed[n_Integer?Positive] := Max[Intersection[unknown[n], unknown[8]]] === 1;
		AllTrue[{common, argument, mixed}, Function[symbol,
			With[{source = WolframInstitute`TypeTheory`PackageScope`definitionStatements[symbol]},
				WolframInstitute`TypeTheory`PackageScope`idiomsRewritten[source] === source
			]
		]] && ! visited
	],
	True,
	TestID -> "A-maximum-of-an-intersection-requires-two-known-lists-of-naturals"
]

(* A positive argument without an integer pattern can be restricted
   explicitly. Count applies its test to each element of the range. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{count, residues, base = TypeTheoryEnvironment["NumberTheory"]},
			count[x_?Positive] := Count[Range[Floor[x]], _?(EvenQ[#] &)];
			residues[n_Integer?NonNegative] := Count[Range[n], _?(Mod[#, 3] == 1 &)];
			With[{declarations = Join[
				TypeTheoryFormalize[count, base, "Type" -> Subtype[Typed[x, Naturals] |-> x > 0] -> Naturals],
				TypeTheoryFormalize[residues, base]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[count[0], read]]] &&
					TypeTheoryProof[
						count[1] == 0 && count[10] == 5 && residues[0] == 0 && residues[10] == 4,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Counting-matches-of-a-pure-test-in-a-range-respects-the-specified-domain"
]

(* Both factors of a positive integer are positive. This matters when
   the selection calls a function whose parameter is a subtype. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{unitary, common, twice, unsafe, zero, base = TypeTheoryEnvironment["NumberTheory"]},
			unitary[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
			common[n_Integer?Positive] := Max[Intersection[unitary[n], unitary[8]]] === 1;
			twice[n_Integer?Positive] := Select[Divisors[n], Max[Intersection[unitary[#], unitary[n/#]]] === 1 &];
			unsafe[n_Integer?Positive] := Select[Range[n + 1], Length[unitary[Quotient[n, #]]] == 1 &];
			zero[n_Integer?Positive] := Max[Intersection[unitary[n], unitary[8]]] === 0;
			With[{declarations = TypeTheoryFormalize[twice, base]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unsafe, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[zero, base], {__TypeTheoryDefinition}] &&
				With[{withFactors = TypeTheoryEnvironment[base, declarations]},
					{next = TypeTheoryFormalize[common, withFactors]},
					MatchQ[next, {_TypeTheoryDefinition}] &&
					With[{read = TypeTheoryEnvironment[withFactors, next]},
						TypeTheoryProof[common[6] && ! common[8], read, {"Decide"}]["Goals"] === {} &&
						AllTrue[{1, 2, 4, 6, 12, 16}, Function[n, With[{expected = twice[n]},
							DefinitionallyEqualQ[TypeTheoryTerm[twice[n], read], TypeTheoryTerm[expected, read]]
						]]]
					]
				]
			]
		]
	],
	True,
	TestID -> "The-two-divisors-in-a-selection-reach-a-positive-parameter-only-at-a-valid-index"
]

(* A local name is temporary. Giving it a threading attribute also
   changes how it applies, so the ordinary helper rule no longer fits. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{unitary, shared, base = TypeTheoryEnvironment["NumberTheory"]},
			unitary[n_Integer?Positive] := Select[Divisors[n], CoprimeQ[#, n/#] &];
			shared[n_Integer?Positive] := Max[Intersection[unitary[n], unitary[8]]] === 1;
			With[{reading = TypeTheoryFormalize[shared, base], attributes = Attributes[unitary]},
				SetAttributes[unitary, Listable];
				MemberQ[attributes, Temporary] &&
				MatchQ[reading, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				MatchQ[TypeTheoryFormalize[shared, base], {___, _TypeTheoryAxiom}]
			]
		]
	],
	True,
	TestID -> "A-local-divisor-helper-can-be-temporary-but-cannot-be-listable"
]

(* Removing common factors of the base leaves either one or a
   denominator coprime to the base. Both orders of alternatives cover
   exactly the rationals. A change to the order calculation matters. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{period, reversed, unguarded, swapped, base = TypeTheoryEnvironment["NumberTheory"]},
			period[x_Rational | x_Integer, b_Integer] /; b >= 2 := With[
				{c = FixedPoint[#/GCD[#, b] &, Denominator[x]]},
				If[c === 1, 0, MultiplicativeOrder[b, c]]
			];
			reversed[x_Integer | x_Rational] := Denominator[x];
			unguarded[x_Rational | x_Integer, b_Integer] := With[
				{c = FixedPoint[#/GCD[#, b] &, Denominator[x]]},
				If[c === 1, 0, MultiplicativeOrder[b, c]]
			];
			swapped[x_Rational | x_Integer, b_Integer] /; b >= 2 := With[
				{c = FixedPoint[#/GCD[#, b] &, Denominator[x]]},
				If[c === 1, 0, MultiplicativeOrder[c, b]]
			];
			With[{declarations = Join[TypeTheoryFormalize[period, base], TypeTheoryFormalize[reversed, base]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unguarded, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[swapped, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[period[1/3, 1], read]]] &&
					TypeTheoryProof[
						period[0, 10] == 0 && period[1/2, 2] == 0 && period[1/2, 3] == 1 &&
						period[23/56, 6] == 2 && period[-5/7, 8] == 1 && period[1/27, 10] == 3 &&
						reversed[-2] == 1 && reversed[3/5] == 5,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Periods-of-rational-expansions-use-the-coprime-denominator-and-the-given-base"
]

(* A positive integer is one of its own divisors. Only the sum
   with exponent one and this same subtrahend has the stated bound. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{properSum, fewer, different, base = TypeTheoryEnvironment["NumberTheory"]},
			properSum[n_Integer?Positive] := DivisorSigma[1, n] - n;
			fewer[n_Integer?Positive] := DivisorSigma[0, n] - n;
			different[n_Integer?Positive, m_Integer?Positive] := DivisorSigma[1, n] - m;
			With[{declarations = Join[
				TypeTheoryFormalize[properSum, base],
				TypeTheoryFormalize[fewer, base],
				TypeTheoryFormalize[different, base]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						Typed[properSum[1], Naturals] == 0 && properSum[12] == 16 &&
						fewer[5] == -3 && different[3, 5] == -1,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Only-the-sum-of-the-divisors-has-the-number-itself-as-a-lower-bound"
]

(* The final test sees the entire list. A repeated value or zero
   belongs to the result, but the next value must never be taken. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{properSum, walk, endless, different, base = TypeTheoryEnvironment["NumberTheory"]},
			properSum[n_Integer?Positive] := DivisorSigma[1, n] - n;
			walk[n_Integer?Positive, k : (_Integer?NonNegative | Infinity)] :=
				NestWhileList[properSum, n, (Last[{##}] =!= 0 && UnsameQ[##]) &, All, k];
			endless[n_Integer?Positive] := NestWhileList[properSum, n, (Last[{##}] =!= 0 && UnsameQ[##]) &, All];
			different[n_Integer?Positive, k_Integer?NonNegative] := NestWhileList[properSum, n, UnsameQ, All, k];
			With[{declarations = TypeTheoryFormalize[walk, base, "Arity" -> 2,
				"Type" -> Subtype[Typed[u, Naturals] |-> u > 0] -> Naturals -> {Naturals}
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[walk, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[endless, base], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[different, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[walk[0, 3], read]]] &&
					TypeTheoryProof[
						walk[1, 0] == {1} && walk[1, 5] == {1, 0} && walk[6, 5] == {6, 6} &&
						walk[12, 3] == {12, 16, 15, 9} && walk[8, 4] == {8, 7, 1, 0},
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Finite-orbits-include-the-first-zero-or-repeat-and-respect-the-step-limit"
]

(* Union and DeleteDuplicates count the same integer entries.
   With a positive modulus, compare the residues as integers. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{entries, different, classes, unrestricted, base = TypeTheoryEnvironment["NumberTheory"]},
			entries[v : {___Integer}] := Length[Union[v]];
			different[v : {___Integer}] := DuplicateFreeQ[v];
			classes[v : {___Integer}, m_Integer?Positive] := Length[Union[Mod[v, m]]];
			unrestricted[v : {___Integer}, m_Integer] := Length[Union[Mod[v, m]]];
			With[{declarations = Join[
				TypeTheoryFormalize[entries, base],
				TypeTheoryFormalize[different, base],
				TypeTheoryFormalize[classes, base]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unrestricted, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						entries[{}] == 0 && entries[{-1, 2, -1, 2}] == 2 &&
						different[{}] && different[{-1, 1}] && ! different[{1, -2, 1}] &&
						classes[{}, 2] == 0 && classes[{-1, 2, -3, 0}, 3] == 2 && classes[{-1, 1}, 1] == 1,
						read, {"Decide"}
					]["Goals"] === {} && FailureQ[TypeTheoryType[TypeTheoryTerm[classes[{0}, 0], read]]]
				]
			]
		]
	],
	True,
	TestID -> "Duplicate-tests-and-residue-counts-compare-negative-entries-as-integers"
]

(* A distinct tuple of length k misses a residue at every prime
   greater than k. Test the smaller primes including k itself. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Module[{admissible, altered, base = TypeTheoryEnvironment["NumberTheory"]},
			admissible[v : {__Integer}] /; DuplicateFreeQ[v] :=
				AllTrue[Prime[Range[PrimePi[Length[v]]]], Length[Union[Mod[v, #]]] < # &];
			admissible[___] := False;
			altered[v : {__Integer}] /; DuplicateFreeQ[Reverse[v]] := True;
			altered[___] := False;
			With[{declarations = TypeTheoryFormalize[admissible, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[altered, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						admissible[{-2}] && admissible[{0, 2}] && admissible[{0, -2, -6}] &&
						! admissible[{0, 1}] && ! admissible[{0, 2, 4}] && ! admissible[{1, 1}],
						read, {"Decide"}
					]["Goals"] === {} && FailureQ[TypeTheoryType[TypeTheoryTerm[admissible[{}], read]]]
				]
			]
		]
	],
	True,
	TestID -> "A-guarded-prime-tuple-misses-a-residue-at-each-prime-up-to-its-length"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{held, label, request, hits = 0, environment = TypeTheoryEnvironment["Prelude"]},
			held := (++hits; 3);
			label /: request[label, x_] := x;
			With[{own = TypeTheoryFormalize[held, environment], up = TypeTheoryFormalize[label, environment]},
				MatchQ[own, Failure["Unformalizable", _]] && StringContainsQ[own["Message"], "OwnValues"] &&
				MatchQ[up, Failure["Unformalizable", _]] && StringContainsQ[up["Message"], "UpValues"] && hits === 0
			]
		]
	],
	True,
	TestID -> "The-default-reading-points-to-the-rule-table-without-evaluating-an-own-value"
]

(* The pairwise sums have the order of Union. Empty lists, repeated
   sums and negative entries exercise the base and insertion cases. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{inOrder, pairSums, vector, sortedVector, base = TypeTheoryEnvironment["NumberTheory"]},
			inOrder[v : {___Integer}] := Union[v];
			pairSums[v : {___Integer}, w : {___Integer}] := Union[Flatten[Outer[Plus, v, w]]];
			vector[v_] := VectorQ[v, NumericQ];
			sortedVector[v_?vector] := Union[v];
			With[{declarations = Join[
				TypeTheoryFormalize[inOrder, base],
				TypeTheoryFormalize[pairSums, base],
				TypeTheoryFormalize[Typed[sortedVector, {Integers} -> {Integers}], base]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						inOrder[{3, -2, 1, -2}] == {-2, 1, 3} &&
						pairSums[{}, {1}] == Typed[{}, {Integers}] &&
						pairSums[{1}, {}] == Typed[{}, {Integers}] &&
						pairSums[{-2, -2, 2}, {1, 0}] == {-2, -1, 2, 3} &&
						sortedVector[{}] == Typed[{}, {Integers}],
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Unions-and-pairwise-sums-of-integer-lists-are-sorted-and-have-no-repetitions"
]

(* Both operands of a sum can be the same entry. Congruence of the sum
   and the third entry has the same truth value on representatives. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{noSum, noResidue, unguarded, base = TypeTheoryEnvironment["NumberTheory"]},
			noSum[v : {___Integer}] := With[{s = Union[v]},
				! IntersectingQ[Union[Flatten[Outer[Plus, s, s]]], s]];
			noResidue[v : {___Integer}, m_Integer?Positive] := With[{s = Union[Mod[v, m]]},
				! IntersectingQ[Union[Mod[Flatten[Outer[Plus, s, s]], m]], s]];
			unguarded[v : {___Integer}, m_Integer] := With[{s = Union[Mod[v, m]]},
				! IntersectingQ[Union[Mod[Flatten[Outer[Plus, s, s]], m]], s]];
			With[{declarations = Join[TypeTheoryFormalize[noSum, base], TypeTheoryFormalize[noResidue, base]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[unguarded, base], {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[noResidue[{1}, 0], read]]] &&
					TypeTheoryProof[
						noSum[{}] && noSum[{-1, 1}] && ! noSum[{1, 2}] && ! noSum[{0}] &&
						noResidue[{1, 1}, 2] && ! noResidue[{-1, 1}, 3] && ! noResidue[{1}, 1],
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "A-sum-back-in-the-set-can-use-one-entry-twice-also-modulo-a-positive-integer"
]

(* A condition on a computed integer can refine its domain. The same
   syntax around an opaque expression cannot provide a natural number.
   A repeated call should be considered only once and never evaluated. *)
VerificationTest[
	Module[{numberAt, objectAt, hits = 0},
		With[{
			environment = TypeTheoryEnvironment["NumberTheory", {
				TypeTheoryAxiom[numberAt, Integers -> Integers],
				TypeTheoryAxiom[objectAt, Expressions -> Expressions]
			}],
			calls = Symbol["WolframInstitute`TypeTheory`Elaboration`WolframDefinitions`Private`guardedCalls"]
		},
			numberAt[n_] := (hits++; n);
			objectAt[n_] := (hits++; n);
			calls[environment, HoldComplete[objectAt[n] > 0 && numberAt[n] > 0 && numberAt[n] == 3]] ===
				{HoldComplete[numberAt[n]]} &&
				calls[environment, HoldComplete[If[Positive[numberAt[n]], 1, 0]]] === {HoldComplete[numberAt[n]]} &&
				calls[environment, HoldComplete[If[Positive[objectAt[n]], 1, 0]]] === {} && hits === 0
		]
	],
	True,
	TestID -> "Only-a-call-returning-an-integer-or-natural-can-be-refined-by-a-sign-test"
]

(* A one-argument clause may feed the same data to both arguments of
   a helper of the same name. The binary reading must apply throughout
   the specified domain. A third clause with a count cannot match two
   lists, whereas one taking a particular list can. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{integerListQ, sums, narrower, square, wrong, base = TypeTheoryEnvironment["NumberTheory"]},
			integerListQ[v_] := VectorQ[v, IntegerQ];
			sums[x_?integerListQ] := sums[x, x];
			sums[x_?integerListQ, y_?integerListQ] := Union[Flatten[Outer[Plus, x, y]]];
			sums[x_?integerListQ, k_Integer?Positive] := k;
			square[n_Integer] := square[n, n];
			square[n_Integer, m_Integer] := n m;
			narrower[n_Integer] := narrower[n, n];
			narrower[n_Integer?Positive, m_Integer?Positive] := n m;
			wrong[x_?integerListQ] := wrong[x, x];
			wrong[x_?integerListQ, y_?integerListQ] := Union[Flatten[Outer[Plus, x, y]]];
			wrong[x_?integerListQ, {0}] := {1};
			With[{declarations = Join[
				TypeTheoryFormalize[sums, base, "Type" -> {Integers} -> {Integers}, "Arity" -> 1],
				TypeTheoryFormalize[square, base, "Type" -> Integers -> Integers, "Arity" -> 1]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				AllTrue[{
					TypeTheoryFormalize[narrower, base, "Type" -> Integers -> Integers, "Arity" -> 1],
					TypeTheoryFormalize[wrong, base, "Type" -> {Integers} -> {Integers}, "Arity" -> 1]
				}, Function[reading, ! MatchQ[reading, {___, _TypeTheoryDefinition}]]] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						sums[{}] == Typed[{}, {Integers}] && sums[{1, -2, 1}] == {-4, -1, 2} &&
							square[-3] == 9 && square[0] == 0,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "A-call-repeating-the-same-argument-needs-a-binary-clause-on-the-whole-domain"
]

(* A finite table contributes its literal entries and only its actual keys.
   The signed entries have a common type even when the first is positive. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{byPosition, byKey, values = {1, 4, 14}, sparse = <|5 -> {3, -1}, 1 -> {2}|>, base = TypeTheoryEnvironment["Integers"]},
			byPosition[n_Integer] /; 1 <= n <= Length[values] := values[[n]];
			byKey[n_Integer?Positive] /; KeyExistsQ[sparse, n] := sparse[n];
			byKey[n_Integer?Positive] /; ! KeyExistsQ[sparse, n] && Message[byKey::missing, n] := Null;
			With[{declarations = Join[TypeTheoryFormalize[byPosition, base], TypeTheoryFormalize[byKey, base]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[byPosition[1] == 1 && byPosition[3] == 14 && byKey[5] == {3, -1} && byKey[1] == {2}, read, {"Decide"}]["Goals"] === {} &&
					AllTrue[{
						TypeTheoryTerm[byPosition[0], read], TypeTheoryTerm[byPosition[4], read], TypeTheoryTerm[byKey[2], read]
					}, Function[term, FailureQ[TypeTheoryType[term]]]]
				]
			]
		]
	],
	True,
	TestID -> "Tables-of-integers-and-integer-lists-have-only-the-keys-in-their-guards"
]

(* The guard must describe the same table as the body. The reader never
   computes a value to turn a delayed entry into a literal. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{unevaluatedKey, otherTable, mixed, overlapping, calls = 0,
			index = <|1 -> 7|>, values = <|2 -> 8|>, table, base = TypeTheoryEnvironment["Integers"]},
			table = <|1 :> (calls++; 7)|>;
			unevaluatedKey[n_Integer?Positive] /; KeyExistsQ[table, n] := table[n];
			otherTable[n_Integer?Positive] /; KeyExistsQ[index, n] := values[n];
			mixed[n_Integer?Positive] /; KeyExistsQ[index, n] := index[n];
			mixed[n_Integer, "Square"] := n^2;
			overlapping[n_Integer?Positive] /; KeyExistsQ[index, n] := index[n];
			overlapping[n_Integer?Positive, k_:1] := n k;
			AllTrue[{
				TypeTheoryFormalize[unevaluatedKey, base], TypeTheoryFormalize[otherTable, base],
				TypeTheoryFormalize[mixed, base], TypeTheoryFormalize[overlapping, base, "Arity" -> 1]
			}, Function[reading, ! MatchQ[reading, {___, _TypeTheoryDefinition}]]] && calls === 0 &&
				MatchQ[TypeTheoryFormalize[mixed, base, "Arity" -> 1], {_TypeTheoryDefinition}]
		]
	],
	True,
	TestID -> "A-selected-key-cannot-evaluate-a-delayed-entry-or-ignore-another-applicable-rule"
]

(* A negative step keeps the residue of the first point. Empty ranges
   and steps beyond the other end are determined by the bounds alone. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{ascending, backward, reachesOrigin, noOddPosition, positiveIndex, zeroStep, variableStep, shadows,
			base = TypeTheoryEnvironment["NumberTheory"]},
			ascending[n_Integer] := AllTrue[Range[0, n, 2], EvenQ];
			backward[n_Integer] := AllTrue[Range[5, n, -2], OddQ];
			reachesOrigin[n_Integer] := AnyTrue[Range[-4, n, 2], # == 0 &];
			noOddPosition[n_Integer?NonNegative] := AllTrue[Range[0, n], Function[h,
				NoneTrue[Range[2, h, 2], Function[t, t == 1]]
			]];
			positiveIndex[n_Integer] := AnyTrue[Range[2, n - 3, 2], Divisible[Numerator[BernoulliB[#]], n] &];
			zeroStep[n_Integer] := AllTrue[Range[0, n, 0], EvenQ];
			variableStep[n_Integer, k_Integer] := AllTrue[Range[1, n, k], OddQ];
			shadows[n_Integer] := AllTrue[Range[0, n, 2], Function[n, n == 2]];
			With[{declarations = Join[
				TypeTheoryFormalize[ascending, base], TypeTheoryFormalize[backward, base],
				TypeTheoryFormalize[reachesOrigin, base], TypeTheoryFormalize[noOddPosition, base],
				TypeTheoryFormalize[positiveIndex, base]
			]},
				MatchQ[declarations, {__TypeTheoryDefinition}] && Length[declarations] === 5 &&
				AllTrue[{
					TypeTheoryFormalize[zeroStep, base], TypeTheoryFormalize[variableStep, base],
					TypeTheoryFormalize[shadows, base]
				}, Function[reading, ! MatchQ[reading, {___, _TypeTheoryDefinition}]]] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					TypeTheoryProof[
						ascending[-1] && ascending[7] && backward[6] && backward[0] && backward[-2] &&
							! reachesOrigin[-1] && reachesOrigin[0] && noOddPosition[5] &&
							! positiveIndex[3] && ! positiveIndex[5],
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Stepped-quantifiers-use-the-residue-of-the-start-in-both-directions"
]

(* Strip only distinct primes to their full powers. An occurrence in a
   local initializer preserves the argument's lower bound. *)
VerificationTest[
	Block[{smallPrime, afterTwo, afterSix, afterFour, duplicate, otherNumber, unguarded, shadowed},
		smallPrime[p_Integer?Positive] := p < 7;
		afterTwo[n_Integer] /; n >= 3 := With[{m = n/2^IntegerExponent[n, 2]},
			m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && smallPrime[First[#]] &]
		];
		afterTwo[___] := False;
		afterSix[n_Integer?Positive] := With[{m = n/(2^IntegerExponent[n, 2] 3^IntegerExponent[n, 3])},
			m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && smallPrime[First[#]] &]
		];
		afterFour[n_Integer?Positive] := With[{m = n/4^IntegerExponent[n, 4]},
			m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && smallPrime[First[#]] &]
		];
		duplicate[n_Integer?Positive] := With[{m = n/(2^IntegerExponent[n, 2] 2^IntegerExponent[n, 2])},
			m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && smallPrime[First[#]] &]
		];
		otherNumber[n_Integer?Positive] := With[{m = n/2^IntegerExponent[n, 2]},
			m === 1 || AllTrue[FactorInteger[n], Last[#] === 1 && smallPrime[First[#]] &]
		];
		unguarded[n_Integer] := With[{m = n/2^IntegerExponent[n, 2]},
			m === 1 || AllTrue[FactorInteger[m], Last[#] === 1 && smallPrime[First[#]] &]
		];
		shadowed[n_Integer] /; n >= 3 := With[{n = n/2^IntegerExponent[n, 2]},
			n === 1 || AllTrue[FactorInteger[n], Last[#] === 1 && smallPrime[First[#]] &]
		];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{base = TypeTheoryEnvironment["NumberTheory"]},
				{first = TypeTheoryFormalize[afterTwo, base]},
				{second = TypeTheoryFormalize[afterSix, TypeTheoryEnvironment[base, first]]},
				{read = TypeTheoryEnvironment[base, Join[first, second]]},
				MatchQ[first, {_TypeTheoryDefinition, _TypeTheoryDefinition}] && MatchQ[second, {_TypeTheoryDefinition}] &&
				AllTrue[{afterFour, duplicate, otherNumber, unguarded, shadowed},
					Function[head, ! MatchQ[TypeTheoryFormalize[head, base], {___, _TypeTheoryDefinition}]]
				] &&
				MatchQ[TypeTheoryProof[afterTwo[2], read, {"Decide"}], Failure["TypeMismatch", _]] &&
				TypeTheoryProof[afterTwo[3] && afterTwo[4] && ! afterTwo[7] && ! afterTwo[9] &&
					afterSix[1] && ! afterSix[7] && afterSix[9] && afterSix[10], read, {"Decide"}]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Prime-factors-left-after-removing-full-powers-of-distinct-primes"
]

(* Triangular sums use exactly k + 1 as the list position. The
   first row has one term. Check each inverse in both orders. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{transform, forward, backward, powers, differences, base = TypeTheoryEnvironment["NumberTheory"]},
			transform[f_, a_List] := With[{m = Length[a]},
				Table[Sum[f[n, k] a[[k + 1]], {k, 0, n}], {n, 0, m - 1}]
			];
			forward[a_?VectorQ] := transform[Binomial, a];
			backward[a_?VectorQ] := transform[(-1)^(#1 - #2) Binomial[#1, #2] &, a];
			powers[a_?VectorQ] := transform[StirlingS2, a];
			differences[a_?VectorQ] := transform[StirlingS1, a];
			With[{declarations = Map[
				Function[name, TypeTheoryFormalize[name, base, "Type" -> {Integers} -> {Integers}]],
				{forward, backward, powers, differences}
			]},
				MatchQ[declarations, {{_TypeTheoryDefinition} ..}] &&
				With[{environment = TypeTheoryEnvironment[base, Flatten[declarations]]},
					AllTrue[{
						HoldComplete[forward[{}] == Typed[{}, {Integers}]],
						HoldComplete[forward[{1, 2, -1}] == Typed[{1, 3, 4}, {Integers}]],
						HoldComplete[powers[{1, 2, -1}] == Typed[{1, 2, 1}, {Integers}]],
						HoldComplete[backward[forward[{1, 2, -1}]] == Typed[{1, 2, -1}, {Integers}]],
						HoldComplete[forward[backward[{1, 2, -1}]] == Typed[{1, 2, -1}, {Integers}]],
						HoldComplete[differences[powers[{1, 2, -1}]] == Typed[{1, 2, -1}, {Integers}]],
						HoldComplete[powers[differences[{1, 2, -1}]] == Typed[{1, 2, -1}, {Integers}]]
					}, Function[statement, Replace[statement, HoldComplete[claim_] :>
						TypeTheoryProof[claim, environment, {"Decide"}]["Goals"] === {}
					]]]
				]
			]
		]
	],
	True,
	TestID -> "Triangular-sums-of-integer-lists-use-the-signed-binomial-and-Stirling-inverses"
]

(* Neither the helper nor a proposed coefficient is called. A
   different index, rectangle or shadowed binder changes the sum. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{transform, rectangle, shifted, shadowed, impure, changedBounds, changedPosition, changedBinder,
			changedHelper, changedFunction, touched = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			transform[f_, a_List] := With[{m = Length[a]}, Table[Sum[f[n, k] a[[k + 1]], {k, 0, n}], {n, 0, m - 1}]];
			rectangle[f_, a_List] := With[{m = Length[a]}, Table[Sum[f[n, k] a[[k + 1]], {k, 0, m - 1}], {n, 0, m - 1}]];
			shifted[f_, a_List] := With[{m = Length[a]}, Table[Sum[f[n, k] a[[k]], {k, 0, n}], {n, 0, m - 1}]];
			shadowed[f_, a_List] := With[{m = Length[a]}, Table[Sum[f[n, n] a[[n + 1]], {n, 0, n}], {n, 0, m - 1}]];
			impure[f_, a_List] := (touched++; transform[f, a]);
			changedBounds[a_?VectorQ] := rectangle[Binomial, a];
			changedPosition[a_?VectorQ] := shifted[StirlingS1, a];
			changedBinder[a_?VectorQ] := shadowed[Binomial, a];
			changedHelper[a_?VectorQ] := impure[Binomial, a];
			changedFunction[a_?VectorQ] := transform[(touched++; Binomial[#1, #2]) &, a];
			AllTrue[{changedBounds, changedPosition, changedBinder, changedHelper, changedFunction}, Function[name,
				! MatchQ[TypeTheoryFormalize[name, base, "Type" -> {Integers} -> {Integers}], {___, _TypeTheoryDefinition}]
			]] && touched === 0
		]
	],
	True,
	TestID -> "Only-a-known-coefficient-and-the-exact-triangular-helper-are-read"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{knownLimits, openLimits, pairBounds, base = TypeTheoryEnvironment["NumberTheory"]},
			knownLimits = <|{2, 4} -> 6, {3, 5} -> 11|>;
			openLimits = <|{2, 4} -> {4, 8}, {4, 6} -> {7, 17}|>;
			pairBounds[r_Integer?Positive, s_Integer?Positive] := With[{key = Sort[{r, s}]},
				Which[
					First[key] === 1, {1, 1},
					KeyExistsQ[knownLimits, key], {knownLimits[key], knownLimits[key]},
					KeyExistsQ[openLimits, key], openLimits[key],
					True, {First[key], Last[key]}
				]
			];
			With[{declarations = TypeTheoryFormalize[pairBounds, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					Head[read] === TypeTheoryEnvironment &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[pairBounds[0, 3], read]]] &&
					TypeTheoryProof[
						pairBounds[1, 6] == {1, 1} && pairBounds[4, 2] == {6, 6} && pairBounds[2, 4] == {6, 6} &&
						pairBounds[3, 5] == {11, 11} && pairBounds[6, 4] == {7, 17} && pairBounds[5, 2] == {2, 5},
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Fixed-pair-tables-sort-the-key-and-keep-the-first-hit-and-final-formula"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{pairValues, otherValues, delayed, malformed, missingCase, changed, indirect, strange, shadow,
			visits = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			pairValues = <|{3, 5} -> 11|>;
			otherValues = <|{3, 5} -> 6|>;
			delayed = <|{3, 5} :> (visits++; 4)|>;
			malformed := Association[{3, 5} -> Integer[(visits++; 7)]];
			missingCase[x_Integer?Positive, y_Integer?Positive] := With[{key = Sort[{x, y}]},
				Which[KeyExistsQ[pairValues, key], pairValues[key]]
			];
			changed[x_Integer?Positive, y_Integer?Positive] := With[{key = Sort[{x, y}]},
				Which[KeyExistsQ[pairValues, key], otherValues[key], True, 0]
			];
			indirect[x_Integer?Positive, y_Integer?Positive] := With[{key = Sort[{x, y}]},
				Which[KeyExistsQ[delayed, key], delayed[key], True, 0]
			];
			strange[x_Integer?Positive, y_Integer?Positive] := With[{key = Sort[{x, y}]},
				Which[KeyExistsQ[malformed, key], malformed[key], True, 0]
			];
			shadow[x_Integer?Positive, y_Integer?Positive] := With[{pairValues = Sort[{x, y}]},
				Which[KeyExistsQ[pairValues, pairValues], pairValues[pairValues], True, 0]
			];
			AllTrue[{missingCase, changed, indirect, strange, shadow}, Function[name,
				! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]
			]] && visits === 0
		]
	],
	True,
	TestID -> "A-sorted-lookup-needs-the-same-literal-table-and-a-default"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{numbered, aligned, shorter, base = TypeTheoryEnvironment["NumberTheory"]},
			numbered[x : {___Integer}] := x === Range[0, Length[x] - 1];
			aligned[x : {___Integer}, y : {___Integer}] := Range[0, Length[y] - 1] == x;
			shorter[x : {___Integer}] := x === Range[0, Length[x] - 2];
			With[{declarations = Join[TypeTheoryFormalize[numbered, base], TypeTheoryFormalize[aligned, base]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[shorter, base], {__TypeTheoryDefinition}] &&
				TypeTheoryProof[
					numbered[{}] && numbered[{0, 1}] && ! numbered[{-1}] &&
					aligned[{}, {}] && aligned[{0, 1}, {-3, 5}] &&
					! aligned[{1, 0}, {-3, 5}] && ! aligned[{0}, {1, 2}],
					TypeTheoryEnvironment[base, declarations], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Zero-based-positions-of-an-integer-list-include-the-empty-list"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{primeDivisors, initialDigits, cycleSize, divisionSteps, changedPeriod, wrongCount, otherStart,
				calls = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			primeDivisors[1] = {};
			primeDivisors[n_Integer?Positive] := First /@ FactorInteger[n];
			initialDigits[q_Integer, b_Integer] := Max[0, Ceiling[IntegerExponent[q, #]/IntegerExponent[b, #]] & /@ primeDivisors[GCD[q, b]]];
			cycleSize[x_Rational | x_Integer, b_Integer] /; b >= 2 := With[{c = FixedPoint[#/GCD[#, b] &, Denominator[x]]},
				If[c === 1, 0, MultiplicativeOrder[b, c]]
			];
			divisionSteps[p_Integer?NonNegative, q_Integer?Positive, b_Integer] /; b >= 2 := With[{reduced = Denominator[p/q]},
				NestList[Mod[b #, q] &, Mod[p, q], initialDigits[reduced, b] + cycleSize[p/q, b]]
			];
			changedPeriod[x_, b_] := (calls++; cycleSize[x, b] + 1);
			wrongCount[p_Integer?NonNegative, q_Integer?Positive, b_Integer] /; b >= 2 := With[{reduced = Denominator[p/q]},
				NestList[Mod[b #, q] &, Mod[p, q], initialDigits[reduced, b] + changedPeriod[p/q, b]]
			];
			otherStart[p_Integer?NonNegative, q_Integer?Positive, b_Integer] /; b >= 2 := With[{reduced = Denominator[p/q]},
				NestList[Mod[b #, q] &, Mod[p + 1, q], initialDigits[reduced, b] + cycleSize[p/q, b]]
			];
			With[{declarations = TypeTheoryFormalize[divisionSteps, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				AllTrue[{wrongCount, otherStart}, Function[name,
					! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]
				]] && calls === 0 &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[divisionSteps[1, 3, 1], read]]] &&
					TypeTheoryProof[
						divisionSteps[0, 3, 2] == {0} && divisionSteps[6, 3, 10] == {0} &&
						divisionSteps[1, 4, 10] == {1, 2, 0} && divisionSteps[1, 6, 10] == {1, 4, 4} &&
						divisionSteps[2, 6, 2] == {2, 4, 2},
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Remainders-in-long-division-end-at-the-first-zero-or-repetition"
]

(* Replacing an integer parameter by a rational one must retain the
   distinction between successful and unsuccessful pattern matches. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{belowThree, outside, bare, wrong, base = TypeTheoryEnvironment["NumberTheory"]},
			belowThree[n_Integer] := n < 3;
			belowThree[___] := False;
			outside[n_Integer] := n == 3;
			outside[___] := True;
			bare[n_Integer] := n < 3;
			wrong[n_Integer] := n < 3;
			wrong[___] := "other";
			With[{declarations = Catenate[Map[Function[name,
				TypeTheoryFormalize[name, base, "Type" -> Rationals -> TypeUniverse[0]]
			], {belowThree, outside}]]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				AllTrue[{bare, wrong}, Function[name,
					MatchQ[TypeTheoryFormalize[name, base, "Type" -> Rationals -> TypeUniverse[0]], {___, _TypeTheoryAxiom}]
				]] &&
				TypeTheoryProof[
					belowThree[-1] && ! belowThree[1/2] && belowThree[2] && ! belowThree[3] &&
					outside[1/2] && outside[3] && ! outside[2],
					TypeTheoryEnvironment[base, declarations], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "At-a-rational-domain-an-integer-pattern-keeps-the-Boolean-default-on-fractions"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{fewFactors, evenNatural, boundedPair, base = TypeTheoryEnvironment["NumberTheory"]},
			fewFactors[n_Integer /; n >= 2, k_Integer?Positive] := PrimeOmega[n] <= k;
			fewFactors[___] := False;
			evenNatural[n_Integer?NonNegative] := EvenQ[n];
			evenNatural[___] := False;
			boundedPair[x_Integer?NonNegative, y_Integer] := x < y;
			boundedPair[___] := False;
			With[{declarations = Join[
				TypeTheoryFormalize[fewFactors, base, "Type" -> Integers -> Integers -> TypeUniverse[0]],
				TypeTheoryFormalize[evenNatural, base, "Type" -> Rationals -> TypeUniverse[0]],
				TypeTheoryFormalize[boundedPair, base, "Type" -> Integers -> Rationals -> TypeUniverse[0]]
			]},
				MatchQ[declarations, {_TypeTheoryDefinition, _TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				TypeTheoryProof[
					! fewFactors[1, 2] && ! fewFactors[2, 0] && fewFactors[6, 2] && ! fewFactors[-5, 1] &&
					evenNatural[0] && ! evenNatural[-2] && ! evenNatural[2/3] &&
					! boundedPair[1, 3/2] && ! boundedPair[-1, 2] && boundedPair[1, 2],
					TypeTheoryEnvironment[base, declarations], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "An-explicit-domain-keeps-the-guards-of-a-multivariate-integer-predicate"
]

(* The list blank rules out other kinds of array. Each supported
   spelling of the test means that the entries are integers. *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{integerEntries, sumAll, squaredLength, asList, bySlots, base = TypeTheoryEnvironment["NumberTheory"]},
			integerEntries[v_] := VectorQ[v, IntegerQ];
			sumAll[v_List?integerEntries] := Total[v];
			squaredLength[v_List?(Function[a, VectorQ[a, IntegerQ]])] := Total[v^2];
			asList[v_List?(Function[{a}, VectorQ[a, IntegerQ]])] := Length[v];
			bySlots[v_List?(VectorQ[#, IntegerQ] &)] := Total[v];
			With[{declarations = Catenate[Map[Function[name, TypeTheoryFormalize[name, base]],
				{sumAll, squaredLength, asList, bySlots}]]},
				MatchQ[declarations, {__TypeTheoryDefinition}] && Length[declarations] === 4 &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					Head[read] === TypeTheoryEnvironment &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[sumAll[{1/2}], read]]] &&
					TypeTheoryProof[
						sumAll[{}] == 0 && sumAll[{-3, 5, -4}] == -2 &&
						squaredLength[{-2, 1, 2}] == 9 && asList[{-1, 2}] == 2 &&
						bySlots[{-1, 2, 0}] == 1, read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Integer-vector-tests-on-a-list-blank-give-lists-of-integers"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{integersOnly, broad, array, changed, count = 0, visits, base = TypeTheoryEnvironment["NumberTheory"]},
			integersOnly[v_] := VectorQ[v, IntegerQ];
			visits[v_] := (count++; VectorQ[v, IntegerQ]);
			broad[v_List?(VectorQ[#, NumericQ] &)] := Total[v];
			array[v_?integersOnly] := Total[v];
			changed[v_List?visits] := Total[v];
			AllTrue[{broad, array, changed}, Function[name,
				! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]
			]] && count === 0
		]
	],
	True,
	TestID -> "A-broader-vector-test-or-an-extra-computation-does-not-give-the-integer-list-domain"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{numericVectorQ, progressionFreeQ, base = TypeTheoryEnvironment["NumberTheory"]},
			numericVectorQ[v_] := VectorQ[v, NumericQ];
			progressionFreeQ[v_?numericVectorQ] := progressionFreeQ[v, 3];
			progressionFreeQ[v_?numericVectorQ, k_Integer /; k >= 3] := With[{s = Union[v]},
				NoneTrue[Subsets[s, {2}], Function[pair,
					AllTrue[Range[2, k - 1], MemberQ[s, First[pair] + # (Last[pair] - First[pair])] &]
				]]
			];
			With[{
				triples = TypeTheoryFormalize[progressionFreeQ, base, "Arity" -> 1, "Type" -> {Integers} -> TypeUniverse[0]],
				longer = TypeTheoryFormalize[progressionFreeQ, base, "Type" ->
					{Integers} -> Subtype[Function[{Typed[u, Naturals]}, u >= 3]] -> TypeUniverse[0]]
			},
				MatchQ[triples, {_TypeTheoryDefinition}] && MatchQ[longer, {_TypeTheoryDefinition}] &&
				TypeTheoryProof[
					progressionFreeQ[{}] && progressionFreeQ[{1, 1, 1}] &&
					! progressionFreeQ[{3, 1, 2}] && ! progressionFreeQ[{-3, -1, 1}],
					TypeTheoryEnvironment[base, triples], {"Decide"}
				]["Goals"] === {} &&
				TypeTheoryProof[
					progressionFreeQ[{0, 1, 2}, 4] && ! progressionFreeQ[{3, 2, 1, 0}, 4] &&
					progressionFreeQ[{1, 2}, 10000],
					TypeTheoryEnvironment[base, longer], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "A-progression-in-an-integer-vector-can-be-checked-at-an-explicit-length-or-its-default"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{numeric, positive, good, tooSmall, different, extra, guarded, base = TypeTheoryEnvironment["NumberTheory"]},
			numeric[v_] := VectorQ[v, NumericQ];
			positive[v_] := VectorQ[v, Positive];
			good[v_?numeric] := good[v, 3];
			good[v_?numeric, n_Integer /; n >= 3] := Total[v] + n;
			tooSmall[v_?numeric] := tooSmall[v, 2];
			tooSmall[v_?numeric, n_Integer /; n >= 3] := Total[v] + n;
			different[v_?numeric] := different[v, 3];
			different[v_?positive, n_Integer /; n >= 3] := Total[v] + n;
			extra[v_?numeric] := extra[v, 3];
			extra[v_?numeric, 3] := 0;
			extra[v_?positive, n_Integer /; n >= 3] := Total[v] + n;
			guarded[v_?numeric] := guarded[v, 3];
			guarded[v_?numeric, n_Integer /; n >= 3] := Total[v] + n /; Length[v] > 4;
			With[{declarations = TypeTheoryFormalize[good, base, "Type" -> {Integers} -> Integers, "Arity" -> 1]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				AllTrue[{tooSmall, different, extra, guarded}, Function[name,
					! MatchQ[TypeTheoryFormalize[name, base, "Type" -> {Integers} -> Integers, "Arity" -> 1], {__TypeTheoryDefinition}]
				]] &&
				TypeTheoryProof[good[{-2, 1}] == 2, TypeTheoryEnvironment[base, declarations], {"Decide"}]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Forwarding-a-list-needs-a-common-pattern-and-a-default-in-the-full-domain"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{ballVolume, packingBound, coveringBound, base = TypeTheoryEnvironment["NumberTheory"]},
			ballVolume[n_, radius_, q_] := Sum[Binomial[n, i] (q - 1)^i, {i, 0, radius}];
			packingBound[n_Integer, d_Integer, q_Integer : 2] :=
				Floor[q^n/ballVolume[n, Floor[(d - 1)/2], q]] /; n >= 1 && d >= 1 && q >= 2;
			coveringBound[n_Integer, d_Integer, q_Integer : 2] :=
				Ceiling[q^n/ballVolume[n, d - 1, q]] /; n >= 1 && d >= 1 && q >= 2;
			With[{
				ordinary = Join[TypeTheoryFormalize[packingBound, base], TypeTheoryFormalize[coveringBound, base]],
				binary = Join[TypeTheoryFormalize[packingBound, base, "Arity" -> 2], TypeTheoryFormalize[coveringBound, base, "Arity" -> 2]]
			},
				MatchQ[ordinary, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				MatchQ[binary, {_TypeTheoryDefinition, _TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, ordinary]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[packingBound[4, 2, 1], read]]] &&
					TypeTheoryProof[
						packingBound[3, 1, 2] == 8 && packingBound[7, 3, 2] == 16 &&
						packingBound[4, 2, 3] == 81 && packingBound[4, 4, 3] == 9 &&
						coveringBound[4, 2, 3] == 9 && coveringBound[2, 10, 3] == 1,
						read, {"Decide"}
					]["Goals"] === {}
				] &&
				TypeTheoryProof[
					packingBound[7, 3] == 16 && coveringBound[7, 3] == 5,
					TypeTheoryEnvironment[base, binary], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Rounded-quotients-by-a-positive-binomial-sum-retain-their-inner-and-outer-rounding"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{volume, changed, wrongStart, small, nested, missingTerm, other, hits = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			volume[n_, t_, q_] := Sum[Binomial[n, i] (q - 1)^i, {i, 0, t}];
			changed[n_, t_, q_] := (hits++; volume[n, t, q]);
			wrongStart[n_, t_, q_] := Sum[Binomial[n, i] (q - 1)^i, {i, 1, t}];
			small[n_Integer?Positive, d_Integer?Positive, q_Integer?Positive] := Floor[q^n/volume[n, d - 1, q]];
			nested[n_Integer, d_Integer, q_Integer] :=
				Floor[q^n/volume[n, d - 1, q]] /; n >= 1 && d >= 1 && (q >= 2 || q == 1);
			missingTerm[n_Integer?Positive, d_Integer?Positive] := Floor[2^n/wrongStart[n, d - 1, 2]];
			other[n_Integer?Positive, d_Integer?Positive] := Floor[2^n/changed[n, d - 1, 2]];
			AllTrue[{small, nested, missingTerm, other}, Function[name,
				! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]
			]] && hits === 0
		]
	],
	True,
	TestID -> "The-alphabet-size-and-the-first-summand-justify-the-positive-denominator"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{distinctPrimes, primeProduct, weightedBound, includesOne, changedProduct, wrong,
				base = TypeTheoryEnvironment["NumberTheory"]},
			distinctPrimes[1] = {};
			distinctPrimes[n_] := First /@ FactorInteger[n];
			primeProduct[n_] := n Times @@ ((1 + 1/# &) /@ distinctPrimes[n]);
			weightedBound[k_Integer?Positive, n_Integer?Positive] := Floor[k primeProduct[n]/12];
			includesOne[n_] := First /@ FactorInteger[n];
			changedProduct[n_] := n Times @@ ((1 + 1/# &) /@ includesOne[n]);
			wrong[k_Integer?Positive, n_Integer?Positive] := Floor[k changedProduct[n]/12];
			With[{declarations = TypeTheoryFormalize[weightedBound, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[wrong, base], {__TypeTheoryDefinition}] &&
				TypeTheoryProof[
					weightedBound[1, 1] == 0 && weightedBound[12, 1] == 1 &&
					weightedBound[12, 2] == 3 && weightedBound[4, 6] == 4 && weightedBound[6, 5] == 3,
					TypeTheoryEnvironment[base, declarations], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "A-weighted-product-over-the-prime-divisors-uses-the-empty-product-at-one"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{integerSequenceQ, distinctSumsQ, missing, changed, base = TypeTheoryEnvironment["NumberTheory"]},
			integerSequenceQ[v_] := VectorQ[v, IntegerQ];
			distinctSumsQ[v_List?integerSequenceQ, h_Integer?Positive] := With[{s = Union[v]},
				DuplicateFreeQ[Total[s[[# - Range[0, h - 1]]]] & /@
					Subsets[Range[Length[s] + h - 1], {h}]]
			];
			distinctSumsQ[v_List?integerSequenceQ] := distinctSumsQ[v, 2];
			distinctSumsQ[___] := False;
			missing[v_List?integerSequenceQ, h_Integer?Positive] := With[{s = Union[v]},
				DuplicateFreeQ[Total[s[[# - Range[0, h - 1]]]] & /@ Subsets[Range[Length[s] + h - 2], {h}]]
			];
			changed[v_List?integerSequenceQ, h_Integer?Positive] := With[{s = Union[v]},
				DuplicateFreeQ[Total[s[[# - Range[1, h]]]] & /@ Subsets[Range[Length[s] + h - 1], {h}]]
			];
			With[{
				pairs = TypeTheoryFormalize[distinctSumsQ, base, "Arity" -> 1],
				many = TypeTheoryFormalize[distinctSumsQ, base, "Arity" -> 2]
			},
				MatchQ[pairs, {_TypeTheoryDefinition}] && MatchQ[many, {_TypeTheoryDefinition}] &&
				AllTrue[{missing, changed}, Function[name, ! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]]] &&
				TypeTheoryProof[
					distinctSumsQ[{}] && distinctSumsQ[{1, 1, 2}] && ! distinctSumsQ[{-1, 0, 1}],
					TypeTheoryEnvironment[base, pairs], {"Decide"}
				]["Goals"] === {} &&
				TypeTheoryProof[
					distinctSumsQ[{1, 2, 3}, 1] && distinctSumsQ[{-1, 2}, 3] && ! distinctSumsQ[{0, 1, 2}, 3],
					TypeTheoryEnvironment[base, many], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Equal-sums-are-counted-on-multisets-of-distinct-values"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{numbersInVectorQ, repeatedSums, reversed, outside, base = TypeTheoryEnvironment["NumberTheory"]},
			numbersInVectorQ[v_] := VectorQ[v, NumericQ];
			repeatedSums[v_?numbersInVectorQ, w_?numbersInVectorQ] := Union[Flatten[Outer[Plus, v, w]]];
			repeatedSums[v_?numbersInVectorQ] := repeatedSums[v, v];
			repeatedSums[v_?numbersInVectorQ, h_Integer?Positive] :=
				Nest[repeatedSums[#, v] &, Union[v], h - 1];
			reversed[v_?numbersInVectorQ, w_?numbersInVectorQ] := Union[Flatten[Outer[Subtract, v, w]]];
			reversed[v_?numbersInVectorQ] := reversed[v, v];
			reversed[v_?numbersInVectorQ, h_Integer?Positive] := Nest[reversed[#, v] &, Union[v], h - 1];
			outside[v_?numbersInVectorQ, w_?numbersInVectorQ] := Union[Flatten[Outer[Plus, v, w]]];
			outside[v_?numbersInVectorQ] := outside[v, v];
			outside[v_?numbersInVectorQ, h_Integer?Positive] := Nest[outside[#, v] &, Union[v], h - 1];
			outside[v_?numbersInVectorQ, 2] := {};
			With[{domain = {Integers} -> Subtype[Function[{Typed[u, Naturals]}, u > 0]] -> {Integers}},
				{many = TypeTheoryFormalize[repeatedSums, base, "Type" -> domain, "Arity" -> 2]},
				MatchQ[many, {_TypeTheoryDefinition}] &&
				AllTrue[{reversed, outside}, Function[name, ! MatchQ[
					TypeTheoryFormalize[name, base, "Type" -> domain, "Arity" -> 2], {__TypeTheoryDefinition}
				]]] &&
				With[{read = TypeTheoryEnvironment[base, many]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[repeatedSums[{1}, 0], read]]] &&
					TypeTheoryProof[
						repeatedSums[{}, 3] == Typed[{}, {Integers}] && repeatedSums[{2, 1, 2}, 1] == Typed[{1, 2}, {Integers}] &&
						repeatedSums[{-1, 2}, 3] == Typed[{-3, 0, 3, 6}, {Integers}], read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "The-count-argument-of-an-iterated-sumset-selects-only-the-count-clause"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{boundedCount, base = TypeTheoryEnvironment["NumberTheory"]},
			boundedCount[n_Integer /; 3 <= n <= 6] := 2^(n - 2) + 1;
			boundedCount[n_Integer /; n >= 7] := Missing["Unknown"];
			boundedCount[___] := Missing["OutsideDomain"];
			With[{
				inside = TypeTheoryFormalize[boundedCount, base, "Type" ->
					Subtype[Function[{Typed[u, Naturals]}, u >= 3 && u <= 6]] -> Naturals],
				extra = TypeTheoryFormalize[boundedCount, base, "Type" ->
					Subtype[Function[{Typed[u, Naturals]}, u >= 3 && u <= 7]] -> Naturals]
			},
				MatchQ[inside, {_TypeTheoryDefinition}] && ! MatchQ[extra, {__TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, inside]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[boundedCount[2], read]]] &&
					FailureQ[TypeTheoryType[TypeTheoryTerm[boundedCount[7], read]]] &&
					TypeTheoryProof[boundedCount[3] == 3 && boundedCount[6] == 17, read, {"Decide"}]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "An-explicit-interval-must-match-the-entire-condition-of-the-first-clause"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{discriminantQ, discriminantValue, impostorQ, trap, visits = 0, base = TypeTheoryEnvironment["NumberTheory"]},
			discriminantQ[n_Integer] := n =!= 0 && n =!= 1 && SquareFreeQ[n];
			discriminantValue[n_Integer?discriminantQ] := If[Mod[n, 4] == 1, n, 4 n];
			discriminantValue[_String] := Missing["Unknown"];
			impostorQ[n_Integer] := (visits++; n =!= 0 && n =!= 1 && SquareFreeQ[n]);
			trap[n_Integer?impostorQ] := n;
			trap[_String] := Missing["Unknown"];
			With[{domain = Subtype[Function[{Typed[u, Integers]}, u != 0 && u != 1 && SquareFreeQ[u]]] -> Integers},
				{inside = TypeTheoryFormalize[discriminantValue, base, "Type" -> domain]},
				MatchQ[inside, {_TypeTheoryDefinition}] && ! MatchQ[TypeTheoryFormalize[trap, base, "Type" -> domain], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[discriminantValue, base, "Type" ->
					Subtype[Function[{Typed[u, Integers]}, SquareFreeQ[u]]] -> Integers], {__TypeTheoryDefinition}] &&
				visits === 0 && TypeTheoryProof[
					discriminantValue["subtype"[Typed[-1, Integers], "decideSoundness"["equalityReflexivity"["true"]]]] == -4,
					TypeTheoryEnvironment[base, inside], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "An-integer-guard-can-be-the-predicate-of-the-supplied-subtype"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{realNumberQ, nonnegativeRealQ, positiveRealQ, capped, open, base = TypeTheoryEnvironment["NumberTheory"]},
			realNumberQ[x_] := NumericQ[x] && Im[x] == 0;
			nonnegativeRealQ[x_] := realNumberQ[x] && x >= 0;
			positiveRealQ[x_] := realNumberQ[x] && x > 0;
			capped[x_?nonnegativeRealQ] := Min[1 + x/8, 2];
			open[x_?positiveRealQ] := Min[1 + x/8, 2];
			With[{domain = Subtype[Function[{Typed[u, Rationals]}, u >= 0]] -> Rationals},
				{inside = TypeTheoryFormalize[capped, base, "Type" -> domain]},
				MatchQ[inside, {_TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[capped, base, "Type" -> Rationals -> Rationals], {__TypeTheoryDefinition}] &&
				! MatchQ[TypeTheoryFormalize[open, base, "Type" -> domain], {__TypeTheoryDefinition}] &&
				TypeTheoryProof[
					capped["subtype"[Typed[8/3, Rationals], "decideSoundness"["equalityReflexivity"["true"]]]] == 4/3,
					TypeTheoryEnvironment[base, inside], {"Decide"}
				]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "The-nonnegative-rationals-fit-a-nonnegative-real-guard-including-the-endpoint"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{nextValue, twiceNext, $TypeTheoryEnvironment = TypeTheoryEnvironment["NumberTheory"]},
			nextValue[n_Integer?NonNegative] := n + 1;
			twiceNext[n_Integer?NonNegative] := nextValue[n] + nextValue[n];
			With[{tag = WolframInstitute`TypeTheory`Checking`Environment`Private`$storeTag},
				With[{
					function = Reap[TypeTheoryFormalize[twiceNext], tag],
					rules = Reap[TypeTheoryFormalize[nextValue, $TypeTheoryEnvironment, "Meaning" -> "Rules"], tag]
				},
					MatchQ[function, {{_TypeTheoryDefinition, _TypeTheoryDefinition}, {}}] &&
						MatchQ[rules, {{_TypeTheoryDefinition}, {}}] &&
						With[{environment = TypeTheoryEnvironment[$TypeTheoryEnvironment, First[function]]},
							MatchQ[TypeTheoryEnvironment[$TypeTheoryEnvironment, First[rules]], _TypeTheoryEnvironment] &&
								TypeTheoryProof[twiceNext[2] == 6, environment, {"Decide"}]["Goals"] === {}
						]
				]
			]
		]
	],
	True,
	TestID -> "Formalizing-a-function-and-its-rules-leaves-only-the-caller-s-environment"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{integerWordQ, extensionOrder, base = TypeTheoryEnvironment["NumberTheory"]},
			integerWordQ[s_List] := VectorQ[s, IntegerQ];
			integerWordQ[_] := False;
			extensionOrder[s_?integerWordQ, t_?integerWordQ] :=
				With[{i = SelectFirst[Range[Min[Length[s], Length[t]]], s[[#]] =!= t[[#]] &, None]},
					Which[
						i =!= None, If[s[[i]] < t[[i]], 1, -1],
						Length[s] > Length[t], 1,
						Length[s] < Length[t], -1,
						True, 0
					]
				];
			With[{declarations = TypeTheoryFormalize[extensionOrder, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
				With[{read = TypeTheoryEnvironment[base, declarations]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[extensionOrder[{1/2}, {}], read]]] &&
					TypeTheoryProof[
						extensionOrder[{}, {}] == 0 && extensionOrder[{0}, {}] == 1 && extensionOrder[{}, {1}] == -1 &&
						extensionOrder[{-2, 1}, {-2, 1}] == 0 && extensionOrder[{0, 3}, {0, 3, 5}] == -1 &&
						extensionOrder[{0, -1}, {0, 1}] == 1 && extensionOrder[{1, -1}, {0}] == -1,
						read, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "The-first-different-entries-order-integer-lists-and-an-extension-precedes-its-prefix"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{integerWordQ, prefixFirst, broader, lengthOf, base = TypeTheoryEnvironment["NumberTheory"]},
			integerWordQ[s_List] := VectorQ[s, IntegerQ];
			integerWordQ[_] := False;
			broader[s_List] := VectorQ[s, IntegerQ];
			broader[_] := True;
			lengthOf[s_?broader] := Length[s];
			prefixFirst[s_?integerWordQ, t_?integerWordQ] :=
				With[{i = SelectFirst[Range[Min[Length[s], Length[t]]], s[[#]] =!= t[[#]] &, None]},
					Which[
						i =!= None, If[s[[i]] < t[[i]], 1, -1],
						Length[s] > Length[t], -1,
						Length[s] < Length[t], 1,
						True, 0
					]
				];
			AllTrue[{prefixFirst, lengthOf}, Function[name,
				! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]
			]]
		]
	],
	True,
	TestID -> "The-order-of-prefixes-and-the-default-of-the-vector-test-both-matter"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{periodicOffset, differentOffset, periodicProducts, different, shorter, base = TypeTheoryEnvironment["NumberTheory"]},
			periodicOffset[x_] := If[IntegerQ[x], 0, x - Floor[x] - 1/2];
			differentOffset[x_] := If[IntegerQ[x], 1, x - Floor[x] - 1/2];
			periodicProducts[d_Integer, m_Integer?Positive] := Sum[periodicOffset[k/m] periodicOffset[k d/m], {k, 1, m - 1}];
			different[d_Integer, m_Integer?Positive] := Sum[differentOffset[k/m] differentOffset[k d/m], {k, 1, m - 1}];
			shorter[d_Integer, m_Integer?Positive] := Sum[periodicOffset[k/m] periodicOffset[k d/m], {k, 1, m - 2}];
			With[{declarations = TypeTheoryFormalize[periodicProducts, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
					AllTrue[{different, shorter}, Function[name, ! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]]] &&
					With[{environment = TypeTheoryEnvironment[base, declarations]},
						FailureQ[TypeTheoryType[TypeTheoryTerm[periodicProducts[1, 0], environment]]] &&
						TypeTheoryProof[periodicProducts[0, 5] == 0 && periodicProducts[2, 1] == 0 &&
							periodicProducts[1, 3] == 1/18 && periodicProducts[-1, 3] == -1/18 &&
							periodicProducts[4, 6] == -1/18, environment, {"Decide"}]["Goals"] === {}
					]
			]
		]
	],
	True,
	TestID -> "A-sum-of-periodic-products-uses-zero-at-a-whole-number-even-for-a-composite-period"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{ratioOfVolumes, doubleStep, unevenStep, unrestricted, base = TypeTheoryEnvironment["NumberTheory"]},
			ratioOfVolumes[n_?NumericQ] /; TrueQ[n >= 1] := Simplify[Gamma[n + 1] Gamma[n/2]/(2 Gamma[3 n/2])];
			doubleStep[n_Integer?Positive] := Simplify[Gamma[n + 1] Gamma[n/3]/(5 Gamma[7 n/3])];
			unevenStep[n_Integer?Positive] := Simplify[Gamma[n + 1] Gamma[n/3]/(5 Gamma[2 n/3])];
			unrestricted[n_Integer] := Simplify[Gamma[n + 1] Gamma[n/2]/(2 Gamma[3 n/2])];
			With[{
				first = TypeTheoryFormalize[ratioOfVolumes, base, "Type" -> Subtype[Typed[u, Naturals] |-> u > 0] -> Rationals],
				second = TypeTheoryFormalize[doubleStep, base]
			},
				MatchQ[{first, second}, {{_TypeTheoryDefinition}, {_TypeTheoryDefinition}}] &&
				AllTrue[{ratioOfVolumes, unevenStep, unrestricted}, Function[name,
					! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]
				]] && With[{environment = TypeTheoryEnvironment[base, Join[first, second]]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[ratioOfVolumes[0], environment]]] &&
					TypeTheoryProof[ratioOfVolumes[1] == 1 && ratioOfVolumes[3] == 8/35 && ratioOfVolumes[4] == 1/10 &&
						doubleStep[1] == 9/20 && doubleStep[2] == 81/2200, environment, {"Decide"}]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "Ratios-of-gamma-values-have-a-finite-product-at-positive-integer-shifts"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{inverseResidues, cubes, noCondition, base = TypeTheoryEnvironment["NumberTheory"]},
			inverseResidues[p_Integer?Positive, q_Integer] /; CoprimeQ[p, q] :=
				With[{r = PowerMod[q, -1, p]}, Table[Mod[-i^2 r/p, 1], {i, 0, Floor[p/2]}]];
			cubes[p_Integer?Positive, q_Integer] /; CoprimeQ[p, q] :=
				With[{r = PowerMod[q, -1, p]}, Table[Mod[-i^3 r/p, 1], {i, 0, Floor[p/3]}]];
			noCondition[p_Integer?Positive, q_Integer] :=
				With[{r = PowerMod[q, -1, p]}, Table[Mod[-i^2 r/p, 1], {i, 0, Floor[p/2]}]];
			With[{squares = TypeTheoryFormalize[inverseResidues, base], powers = TypeTheoryFormalize[cubes, base]},
				MatchQ[{squares, powers}, {{_TypeTheoryDefinition}, {_TypeTheoryDefinition}}] &&
				! MatchQ[TypeTheoryFormalize[noCondition, base], {__TypeTheoryDefinition}] &&
				With[{environment = TypeTheoryEnvironment[base, Join[squares, powers]]},
					FailureQ[TypeTheoryType[TypeTheoryTerm[inverseResidues[4,
						"subtype"[Typed[2, Integers], "decideSoundness"["equalityReflexivity"["true"]]]], environment]]] &&
					TypeTheoryProof[
						inverseResidues[5, "subtype"[Typed[-2, Integers], "decideSoundness"["equalityReflexivity"["true"]]]] ==
							Typed[{0, 3/5, 2/5}, {Rationals}] &&
						cubes[7, "subtype"[Typed[3, Integers], "decideSoundness"["equalityReflexivity"["true"]]]] ==
							Typed[{0, 2/7, 2/7}, {Rationals}],
						environment, {"Decide"}
					]["Goals"] === {}
				]
			]
		]
	],
	True,
	TestID -> "A-table-of-modular-fractions-keeps-the-second-argument-coprime-to-the-first"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{cliqueBound, balancedEdges, emptyParts, zeroVertices, base = TypeTheoryEnvironment["NumberTheory"]},
			cliqueBound[n_Integer?Positive, r_Integer] /; r >= 2 := EdgeCount[TuranGraph[n, r - 1]];
			balancedEdges[n_Integer?Positive, k_Integer?Positive] := EdgeCount[TuranGraph[n, k]];
			emptyParts[n_Integer?Positive, k_Integer?NonNegative] := EdgeCount[TuranGraph[n, k]];
			zeroVertices[n_Integer?NonNegative, k_Integer?Positive] := EdgeCount[TuranGraph[n, k]];
			With[{first = TypeTheoryFormalize[cliqueBound, base], second = TypeTheoryFormalize[balancedEdges, base]},
				MatchQ[{first, second}, {{_TypeTheoryDefinition}, {_TypeTheoryDefinition}}] &&
					AllTrue[{emptyParts, zeroVertices}, Function[name, ! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]]] &&
					With[{environment = TypeTheoryEnvironment[base, Join[first, second]]},
						FailureQ[TypeTheoryType[TypeTheoryTerm[cliqueBound[4, 1], environment]]] &&
						FailureQ[TypeTheoryType[TypeTheoryTerm[cliqueBound[0, 3], environment]]] &&
						TypeTheoryProof[cliqueBound[5, 3] == 6 && cliqueBound[6, 4] == 12 && cliqueBound[3, 5] == 3 &&
							balancedEdges[5, 1] == 0 && balancedEdges[7, 4] == 18, environment, {"Decide"}]["Goals"] === {}
					]
			]
		]
	],
	True,
	TestID -> "Edge-counts-of-balanced-complete-multipartite-graphs-require-positive-arguments"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{rationalEntryQ, scaledHeight, omittedScale, base = TypeTheoryEnvironment["NumberTheory"]},
			rationalEntryQ[x_] := MatchQ[x, _Integer | _Rational];
			scaledHeight[v : {__?rationalEntryQ}] := With[{d = LCM @@ (Denominator /@ v)}, Max[Abs /@ Append[d v, d]]];
			scaledHeight[x_?rationalEntryQ] := scaledHeight[{x}];
			omittedScale[v : {__?rationalEntryQ}] := With[{d = LCM @@ (Denominator /@ v)}, Max[Abs /@ (d v)]];
			omittedScale[x_?rationalEntryQ] := omittedScale[{x}];
			With[{
				number = TypeTheoryFormalize[scaledHeight, base, "Type" -> Rationals -> Integers],
				coordinates = TypeTheoryFormalize[scaledHeight, base,
					"Type" -> Subtype[Typed[u, {Rationals}] |-> Length[u] > 0] -> Integers]
			},
				MatchQ[{number, coordinates}, {{_TypeTheoryDefinition}, {_TypeTheoryDefinition}}] &&
					! MatchQ[TypeTheoryFormalize[scaledHeight, base], {__TypeTheoryDefinition}] &&
					! MatchQ[TypeTheoryFormalize[omittedScale, base, "Type" -> Rationals -> Integers], {__TypeTheoryDefinition}] &&
					With[{scalar = TypeTheoryEnvironment[base, number], vector = TypeTheoryEnvironment[base, coordinates]},
						FailureQ[TypeTheoryType[TypeTheoryTerm[scaledHeight[{}], vector]]] &&
						FailureQ[TypeTheoryType[TypeTheoryTerm[scaledHeight[{1}], scalar]]] &&
						TypeTheoryProof[scaledHeight[-1/5] == 5 && scaledHeight[-5] == 5 && scaledHeight[0] == 1, scalar, {"Decide"}]["Goals"] === {} &&
						TypeTheoryProof[scaledHeight[{2, -4}] == 4 &&
							scaledHeight[{3/2, 5/3}] == 10,
							vector, {"Decide"}]["Goals"] === {}
					]
			]
		]
	],
	True,
	TestID -> "Clearing-denominators-for-the-height-of-rational-coordinates-includes-the-scale"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{signedEntry, signedList, integerList, fractionalMass, signedMass, vectorNorm,
			smallestValue, largestValue, onlyIntegers, base = TypeTheoryEnvironment["NumberTheory"]},
			signedEntry[x_] := TrueQ[Head[x] =!= Complex && NumericQ[x] && Im[x] == 0];
			signedList[v_] := VectorQ[v, signedEntry];
			integerList[v_] := VectorQ[v, IntegerQ];
			fractionalMass[v_ /; signedList[v]] := TrueQ[Min[v] >= 0 && Total[v] == 1];
			fractionalMass[_] := False;
			signedMass[v_ /; signedList[v]] := TrueQ[Total[v] == 1];
			vectorNorm[v_ /; signedList[v]] := Total[Abs[v]];
			onlyIntegers[v_ /; integerList[v]] := Total[Abs[v]];
			smallestValue[v : {__?NumericQ}] := Min[v];
			largestValue[v_List] := Max[v];
			With[{domain = Subtype[Typed[u, {Rationals}] |-> Length[u] > 0]},
				With[{
					predicates = Map[Function[name, TypeTheoryFormalize[name, base, "Type" -> domain -> TypeUniverse[0]]],
						{fractionalMass, signedMass}],
					functions = Map[Function[name, TypeTheoryFormalize[name, base, "Type" -> domain -> Rationals]],
						{vectorNorm, smallestValue, largestValue}]
				},
					AllTrue[Join[predicates, functions], MatchQ[{_TypeTheoryDefinition}]] &&
						! MatchQ[TypeTheoryFormalize[onlyIntegers, base, "Type" -> domain -> Rationals], {__TypeTheoryDefinition}] &&
						! MatchQ[TypeTheoryFormalize[smallestValue, base, "Type" -> {Rationals} -> Rationals], {__TypeTheoryDefinition}] &&
						With[{environment = TypeTheoryEnvironment[base, Catenate[Join[predicates, functions]]]},
							FailureQ[TypeTheoryType[TypeTheoryTerm[vectorNorm[{}], environment]]] &&
								TypeTheoryProof[
									! fractionalMass[{-1/2, 3/2}] && signedMass[{-1/2, 3/2}] &&
										vectorNorm[{-1/2, 3/2}] == 2 && smallestValue[{-1/2, 3/2}] == -1/2 &&
										largestValue[{-1/2, 3/2}] == 3/2, environment, {"Decide"}
								]["Goals"] === {}
						]
				]
			]
		]
	],
	True,
	TestID -> "Rational-vector-reductions-use-the-specified-nonempty-domain-and-check-the-entry-test"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{binaryWordQ, wordSigns, overlaps, shifted, oppositeOverlapsQ, different, early, base = TypeTheoryEnvironment["NumberTheory"]},
			binaryWordQ[v_List] := v =!= {} && (MatchQ[v, {(0 | 1) ..}] || MatchQ[v, {(1 | -1) ..}]);
			binaryWordQ[_] := False;
			wordSigns[v_List] := If[FreeQ[v, 0], v, (-1)^v];
			overlaps[v_List] := With[{n = Length[v]},
				Table[Take[v, n - j] . Drop[v, j], {j, 1, n - 1}]];
			oppositeOverlapsQ[a_List?binaryWordQ, b_List?binaryWordQ] /; Length[a] == Length[b] :=
				AllTrue[overlaps[wordSigns[a]] + overlaps[wordSigns[b]], # == 0 &];
			oppositeOverlapsQ[___] := False;
			shifted[v_List] := With[{n = Length[v]}, Table[Take[v, n - j] . Drop[v, j], {j, 1, n - 2}]];
			early[a_List?binaryWordQ, b_List?binaryWordQ] /; Length[a] == Length[b] :=
				AllTrue[shifted[wordSigns[a]] + shifted[wordSigns[b]], # == 0 &];
			early[___] := False;
			different[a_List?binaryWordQ, b_List?binaryWordQ] /; Length[a] == Length[b] :=
				AllTrue[overlaps[wordSigns[a]] + overlaps[wordSigns[b]], # == 0 &];
			different[___] := True;
			With[{declarations = TypeTheoryFormalize[oppositeOverlapsQ, base]},
				MatchQ[declarations, {_TypeTheoryDefinition}] &&
					AllTrue[{early, different}, Function[name, ! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]]] &&
					With[{environment = TypeTheoryEnvironment[base, declarations]},
						TypeTheoryProof[oppositeOverlapsQ[{1, 1}, {1, -1}] && oppositeOverlapsQ[{0, 1}, {1, 1}] &&
							! oppositeOverlapsQ[{1, -1}, {1, -1}] && ! oppositeOverlapsQ[{}, {}] &&
							! oppositeOverlapsQ[{0, -1}, {1, 1}] && ! oppositeOverlapsQ[{1}, {1, 1}],
							environment, {"Decide"}]["Goals"] === {}
					]
			]
		]
	],
	True,
	TestID -> "Cancellation-at-every-shift-counts-agreements-on-each-binary-alphabet"
]

VerificationTest[
	Block[{lengthsFit, ternaryLengths, strictLengths, singletonBase},
		With[{base = TypeTheoryEnvironment["NumberTheory"]},
			lengthsFit[v_List] := TrueQ[VectorQ[v, (IntegerQ[#] && # >= 0) &] && Total[2^(-v)] <= 1];
			lengthsFit[___] := False;
			ternaryLengths[v_List] := TrueQ[VectorQ[v, (IntegerQ[#] && # >= 0) &] && Total[3^(-v)] <= 1];
			ternaryLengths[___] := False;
			strictLengths[v_List] := TrueQ[VectorQ[v, (IntegerQ[#] && # >= 0) &] && Total[2^(-v)] < 1];
			strictLengths[___] := False;
			singletonBase[v_List] := TrueQ[VectorQ[v, (IntegerQ[#] && # >= 0) &] && Total[1^(-v)] <= 1];
			singletonBase[___] := False;
			With[{first = TypeTheoryFormalize[lengthsFit, base], second = TypeTheoryFormalize[ternaryLengths, base]},
				AllTrue[{first, second}, MatchQ[{_TypeTheoryDefinition}]] &&
					AllTrue[{strictLengths, singletonBase}, Function[name, ! MatchQ[TypeTheoryFormalize[name, base], {__TypeTheoryDefinition}]]] &&
					TypeTheoryProof[lengthsFit[{}] && lengthsFit[{0}] && lengthsFit[{1, 2, 2}] &&
						! lengthsFit[{0, 1}] && ! lengthsFit[{-1, 2}] && ! lengthsFit[{1, 1, 1}] && ternaryLengths[{1, 1, 1}],
						TypeTheoryEnvironment[base, Join[first, second]], {"Decide"}
					]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Lengths-of-codewords-must-be-nonnegative-and-their-inverse-powers-must-fit-in-one"
]

VerificationTest[
	Block[{onInterval, elsewhere},
		With[{base = TypeTheoryEnvironment["NumberTheory"]},
			onInterval[a : {__?NumericQ}, b : {__?NumericQ}, c : {__?NumericQ}] /;
				Length[a] === Length[b] && Length[b] === Length[c] :=
				If[a === c, b === a, TrueQ[RegionMember[Line[{a, c}], b]]];
			onInterval[___] := False;
			elsewhere[a : {__?NumericQ}, b : {__?NumericQ}, c : {__?NumericQ}] /;
				Length[a] === Length[b] && Length[b] === Length[c] :=
				If[a === c, b === a, TrueQ[RegionMember[Line[{a, b}], c]]];
			elsewhere[___] := False;
			With[{type = {Rationals} -> {Rationals} -> {Rationals} -> TypeUniverse[0]},
				{read = TypeTheoryFormalize[onInterval, base, "Type" -> type]},
				MatchQ[read, {_TypeTheoryDefinition}] &&
					! MatchQ[TypeTheoryFormalize[elsewhere, base, "Type" -> type], {__TypeTheoryDefinition}] &&
					TypeTheoryProof[onInterval[{0}, {1/2}, {1}] && onInterval[{1}, {1}, {1}] &&
						! onInterval[{0}, {2}, {1}] && ! onInterval[{0, 0}, {1, 0}, {2, 2}] &&
						! onInterval[{0}, {0, 0}, {0}] && ! onInterval[{}, {}, {}],
						TypeTheoryEnvironment[base, read], {"Decide"}
					]["Goals"] === {}
			]
		]
	],
	True,
	TestID -> "Membership-of-the-middle-point-in-a-segment-uses-the-sign-and-the-square"
]

VerificationTest[
	Block[{orderAtPrime, storedInteger, unitInverseModulo, hasExactValue, nonzeroExactValue, $TypeTheoryEnvironment},
		orderAtPrime[0, p_Integer?PrimeQ] := Infinity;
		orderAtPrime[n_Integer, p_Integer?PrimeQ] := IntegerExponent[n, p];
		orderAtPrime[q_Rational, p_Integer?PrimeQ] :=
			IntegerExponent[Numerator[q], p] - IntegerExponent[Denominator[q], p];
		orderAtPrime[storedInteger[p_, v_]] /; v >= 0 := v;
		hasExactValue[x_] := IntegerQ[x] || MatchQ[x, _Rational];
		nonzeroExactValue[x_] := hasExactValue[x] && x != 0;
		unitInverseModulo[x_?nonzeroExactValue, q_Integer /; q >= 2 && PrimePowerQ[q]] :=
			With[{p = First[First[FactorInteger[q]]]},
				With[{u = x/p^orderAtPrime[x, p]},
					Mod[PowerMod[Numerator[u], -1, q] Denominator[u], q]]];
		SetTypeTheoryEnvironment["NumberTheory"];
		With[{
			order = TypeTheoryFormalize[orderAtPrime,
				"Type" -> Subtype[Typed[r, Rationals] |-> r != 0] -> Subtype[Typed[p, Naturals] |-> PrimeQ[p]] -> Integers],
			inverse = TypeTheoryFormalize[unitInverseModulo,
				"Type" -> Subtype[Typed[r, Rationals] |-> r != 0] -> Subtype[Typed[m, Naturals] |-> m >= 2 && PrimePowerQ[m]] -> Naturals]
		},
			MatchQ[{order, inverse}, {{_TypeTheoryDefinition}, {_TypeTheoryDefinition}}] &&
			Head[SetTypeTheoryEnvironment[Join[order, inverse]]] === TypeTheoryEnvironment &&
			TypeTheoryProof[orderAtPrime[-12, 2] == 2 && orderAtPrime[2/9, 3] == -2 &&
				unitInverseModulo[6, 9] == 5 && unitInverseModulo[-6/5, 9] == 2 &&
				unitInverseModulo[1/2, 8] == 1, {"Decide"}]["Goals"] === {} &&
			AllTrue[{TypeTheoryTerm[orderAtPrime[0, 3]], TypeTheoryTerm[orderAtPrime[4, 6]],
				TypeTheoryTerm[unitInverseModulo[1, 6]]}, Function[term, FailureQ[TypeTheoryType[term]]]]
		]
	],
	True,
	TestID -> "On-nonzero-fractions-the-valuation-and-the-inverse-unit-use-both-prime-exponents"
]

VerificationTest[
	Block[{orderAtPrime, unitInverseModulo, hasExactValue, nonzeroExactValue, $TypeTheoryEnvironment},
		orderAtPrime[0, p_Integer?PrimeQ] := Infinity;
		orderAtPrime[n_Integer, p_Integer?PrimeQ] := IntegerExponent[n, p];
		orderAtPrime[q_Rational, p_Integer?PrimeQ] :=
			IntegerExponent[Numerator[q], p] - IntegerExponent[Denominator[q], p];
		hasExactValue[x_] := IntegerQ[x] || MatchQ[x, _Rational];
		nonzeroExactValue[x_] := hasExactValue[x] && x != 0;
		unitInverseModulo[x_?nonzeroExactValue, q_Integer /; q >= 2 && PrimePowerQ[q]] :=
			With[{p = First[First[FactorInteger[q]]]},
				With[{u = x/p^orderAtPrime[x, p]},
					Mod[PowerMod[Numerator[u], -1, q] Denominator[u], q]]];
		SetTypeTheoryEnvironment["NumberTheory"];
		With[{unrestricted = TypeTheoryFormalize[unitInverseModulo,
			"Type" -> Rationals ->
				Subtype[Typed[m, Naturals] |-> m >= 2 && PrimePowerQ[m]] -> Naturals],
			composite = TypeTheoryFormalize[unitInverseModulo,
				"Type" -> Subtype[Typed[r, Rationals] |-> r != 0] -> Naturals -> Naturals]},
			orderAtPrime[args__] /; Length[{args}] === 2 := 0;
			AllTrue[{unrestricted, composite,
				TypeTheoryFormalize[orderAtPrime,
					"Type" -> Subtype[Typed[r, Rationals] |-> r != 0] -> Subtype[Typed[p, Naturals] |-> PrimeQ[p]] -> Integers],
				TypeTheoryFormalize[unitInverseModulo,
					"Type" -> Subtype[Typed[r, Rationals] |-> r != 0] ->
						Subtype[Typed[m, Naturals] |-> m >= 2 && PrimePowerQ[m]] -> Naturals]},
				! MatchQ[#, {__TypeTheoryDefinition}] &
			]
		]
	],
	True,
	TestID -> "A-broader-domain-or-an-extra-sequence-clause-does-not-give-the-unit-formula"
]
