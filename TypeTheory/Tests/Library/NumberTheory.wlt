(* ::Package:: *)

(* Tests for Library/NumberTheory.wl: the meanings of Divisible, EvenQ, OddQ, PrimeQ, PowerMod, Binomial, Factorial, GCD,
   LCM, DivisorSigma, EulerPhi, PrimePi, Fibonacci, LucasL, MultiplicativeOrder, ModularInverse, ChineseRemainder, LiouvilleLambda, DigitCount, PrimeNu, PrimeOmega, SquareFreeQ, PrimePowerQ, MoebiusMu, JacobiSymbol, KroneckerSymbol, CatalanNumber, Factorial2, Prime, NextPrime, PartitionsP, PartitionsQ, CompositeQ, BitLength, BitAnd, BitOr, BitXor, Subfactorial, StirlingS1, StirlingS2, BellB, CarmichaelLambda, IntegerExponent and IntegerLength, CoprimeQ, MersennePrimeExponentQ, PrimitiveRoot, NumberDigit, IntegerReverse, PolygonalNumber, RamanujanTau, BitNot, BitShiftLeft, BitShiftRight, BitGet, BitSet, BitClear, ThueMorse, RudinShapiro, IntegerDigits, FromDigits, Divisors, DivisorSum, FactorInteger, QuotientRemainder, PrimitiveRootList, IntegerPartitions, PowersRepresentations, FrobeniusSolve, EulerE, HarmonicNumber, BernoulliB, FromContinuedFraction, FareySequence, NumberDecompose, Floor, Ceiling, Round, IntegerPart, FractionalPart, Numerator, Denominator, ContinuedFraction, the meanings of all of them for integers, the integer square root and the Fibonacci, Lucas and Bell polynomials, the decisions of statements over a range, no axiom of their own, their closed instances decided as the Wolfram Language computes them, a forged proof still rejected, and the
   functions PureMath writes with them read as definitions. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

numbers = TypeTheoryEnvironment["NumberTheory"]

(* A bare operation lists definitions in declaration order. The exact keys select one definition each,
   including the first one, whose internal name is the operation itself. *)
VerificationTest[
	With[{keys = Cases[Keys[numbers], Typed[_Symbol, _]]},
		{
			Length[keys],
			DuplicateFreeQ[keys],
			AllTrue[keys, Function[key, KeyExistsQ[numbers, key] && numbers[key]["Name"] === key]],
			AllTrue[GatherBy[keys, First], Function[group,
				With[{operation = First[First[group]]}, (#["Name"] & /@ numbers[operation]) === group]
			]]
		}
	],
	{185, True, True, True},
	TestID -> "All-number-theory-overloads-have-distinct-retrievable-typed-keys-in-declaration-order"
]

VerificationTest[
	{
		Length[numbers[Abs]],
		numbers[Typed[Abs, Integers -> Integers]]["Name"],
		! KeyExistsQ[numbers, Typed[Abs, Integers -> Rationals]],
		MissingQ[numbers[Typed[Abs, Integers -> Rationals]]],
		! KeyExistsQ[numbers, "integerAbs"],
		TypeTheorySignature[numbers, Typed[Abs, Integers -> Integers]] ===
			TypeTheorySignature[numbers, WolframInstitute`TypeTheory`PackageScope`integerAbs],
		FailureQ[TypeTheoryEnvironment[numbers, {
			TypeTheoryDefinition["wrongAbsoluteValue", Typed[WolframInstitute`TypeTheory`PackageScope`integerAbs, Rationals -> Rationals]]
		}]]
	},
	{3, Typed[Abs, Integers -> Integers], True, True, True, True, True},
	TestID -> "An-exact-arithmetic-key-cannot-coerce-its-domain-or-forge-a-definition"
]

VerificationTest[
	With[{extended = TypeTheoryEnvironment[numbers, {TypeTheoryDefinition["integerAbs", 7]}]},
		{
			extended["integerAbs"]["Name"],
			Length[extended[Abs]],
			TypeTheoryExpression[TypeTheoryTerm[Typed["integerAbs", Strings], extended], HoldComplete],
			TypeTheoryExpression[TypeTheoryTerm[WolframInstitute`TypeTheory`PackageScope`integerAbs[-3], extended], HoldComplete],
			MemberQ[TypeTheoryTerm[Abs[-3], extended]["Constants"], Typed[Abs, Integers -> Integers]],
			MemberQ[TypeTheoryTerm[Typed[BellB, Naturals -> Naturals -> Naturals][3], extended]["Constants"], Typed[BellB, Naturals -> Naturals -> Naturals]]
		}
	],
	{"integerAbs", 3, HoldComplete["integerAbs"], HoldComplete[Abs[-3]], True, True},
	TestID -> "Arithmetic-overloads-keep-their-types-and-leave-user-strings-alone"
]

VerificationTest[
	With[{shift = numbers[BitShiftLeft], abs = TypeTheoryTerm[WolframInstitute`TypeTheory`PackageScope`integerAbs, numbers],
		partial = TypeTheoryTerm[WolframInstitute`TypeTheory`PackageScope`fibonacciPolynomial[3], numbers]},
		With[{shown = ToBoxes[{abs, partial, shift}, StandardForm] //. InterpretationBox[visible_, ___] :> visible},
			{
				Length[shift],
				! FreeQ[shown, "Abs"],
				! FreeQ[shown, "Fibonacci"],
				! FreeQ[shown, "BitShiftLeft"],
				FreeQ[shown, "integerAbs" | "fibonacciPolynomial" | "integerBitShiftLeft"]
			}
		]
	],
	{4, True, True, True, True},
	TestID -> "Arithmetic-declarations-bare-operations-and-partial-applications-display-public-heads"
]

(* True or False as "Decide" proves the statement or its negation, None where it proves neither *)
SetAttributes[decidedValue, HoldFirst]
decidedValue[statement_] := Which[
	TypeTheoryProof[statement, numbers, {"Decide"}]["Goals"] === {}, True,
	TypeTheoryProof[Not[statement], numbers, {"Decide"}]["Goals"] === {}, False,
	True, None
]


VerificationTest[
	{Information[numbers, "Axioms"] === Information[TypeTheoryEnvironment["Rationals"], "Axioms"], MatchQ[TypeTheoryCheck[numbers], _Success]},
	{True, True},
	TestID -> "The-number-theory-environment-declares-no-axiom-of-its-own"
]

(* each closed instance is decided by computation, and as the Wolfram Language's function computes it: Divisible of
   natural numbers, and of integers, which the overloaded name takes by the arguments' types *)
VerificationTest[
	{
		Flatten[Table[With[{n = n, m = m}, decidedValue[Divisible[n, m]] === Divisible[n, m]], {n, 0, 20}, {m, 1, 6}]],
		Flatten[Table[With[{x = x, y = y}, decidedValue[Divisible[x, y]] === Divisible[x, y]], {x, -8, 8}, {y, {-3, 2, 5}}]]
	},
	{ConstantArray[True, 21 * 6], ConstantArray[True, 17 * 3]},
	TestID -> "Divisibility-of-closed-instances-is-decided-as-the-Wolfram-Language-computes-it"
]

VerificationTest[
	{
		Table[With[{x = x}, {decidedValue[EvenQ[x]], decidedValue[OddQ[x]]}], {x, -5, 5}] === Table[{EvenQ[x], OddQ[x]}, {x, -5, 5}],
		Flatten[Table[
			With[{a = a, n = n, m = m}, WeakHeadNormalForm[TypeTheoryTerm[PowerMod[a, n, m], numbers]] === TypeTheoryTerm @@ {PowerMod[a, n, m], numbers}],
			{a, 0, 6}, {n, 0, 5}, {m, 1, 7}
		]] === ConstantArray[True, 7 * 6 * 7],
		decidedValue[Divisible[0, 0]],
		decidedValue[Divisible[5, 0]]
	},
	{True, True, True, False},
	TestID -> "Parity-and-modular-powers-compute-and-0-divides-only-0"
]

VerificationTest[
	{
		First[TypeTheoryType[TypeTheoryTerm[PrimeQ, numbers]]],
		First[TypeTheoryType[TypeTheoryTerm[PowerMod, numbers]]],
		Sort[Keys[TypeTheoryAxiomClosure[TypeTheoryTerm[PrimeQ, numbers]]]]
	},
	{NonNegativeIntegers -> TypeUniverse[0], NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers -> NonNegativeIntegers, {}},
	TestID -> "PrimeQ-and-PowerMod-are-definitions-of-natural-numbers"
]

VerificationTest[
	{
		decidedValue[PrimeQ[-7]],
		decidedValue[PrimeQ[-9]],
		First[NormalForm[TypeTheoryTerm[GCD[-14, 21], numbers]]],
		First[NormalForm[TypeTheoryTerm[SquaresR[0, 0], numbers]]],
		First[NormalForm[TypeTheoryTerm[SquaresR[2, 0], numbers]]],
		First[NormalForm[TypeTheoryTerm[SquaresR[2, 5], numbers]]],
		First[NormalForm[TypeTheoryTerm[SquaresR[3, 5], numbers]]],
		First[NormalForm[TypeTheoryTerm[MultiplicativeOrder[-2, 5], numbers]]],
		First[NormalForm[TypeTheoryTerm[MultiplicativeOrder[0, 1], numbers]]],
		First[NormalForm[TypeTheoryTerm[ModularInverse[-2, 5], numbers]]],
		First[NormalForm[TypeTheoryTerm[ModularInverse[2, 1], numbers]]]
	},
	{True, False, 7, 0, 1, 8, 24, 4, 1, 2, 0},
	TestID -> "Integer-primality-square-representations-and-modular-units-compute"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{twoSquaresQ, primitiveOrderQ, inverseOrZero, unrestrictedOrder},
			twoSquaresQ[n_Integer?NonNegative] := SquaresR[2, n] > 0;
			primitiveOrderQ[g_Integer, m_Integer?Positive] := CoprimeQ[g, m] && MultiplicativeOrder[g, m] === EulerPhi[m];
			primitiveOrderQ[___] := False;
			inverseOrZero[g_Integer, m_Integer?Positive] := If[CoprimeQ[g, m], ModularInverse[g, m], 0];
			unrestrictedOrder[g_Integer, m_Integer?Positive] := MultiplicativeOrder[g, m];
			With[{readings = Function[symbol, TypeTheoryFormalize[symbol, numbers]] /@ {twoSquaresQ, primitiveOrderQ, inverseOrZero}},
				AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] &&
					MatchQ[Last[TypeTheoryFormalize[unrestrictedOrder, numbers]],
						TypeTheoryAxiom[unrestrictedOrder, __, "Annotation" -> KeyValuePattern["NotRead" -> "Domain"]]
					] &&
					With[{environment = TypeTheoryEnvironment[numbers, Catenate[readings]]},
						{
							First[NormalForm[TypeTheoryTerm[DecideProposition[twoSquaresQ[5]], environment]]],
							First[NormalForm[TypeTheoryTerm[DecideProposition[twoSquaresQ[3]], environment]]],
							First[NormalForm[TypeTheoryTerm[DecideProposition[primitiveOrderQ[2, 5]], environment]]],
							First[NormalForm[TypeTheoryTerm[DecideProposition[primitiveOrderQ[2, 6]], environment]]],
							First[NormalForm[TypeTheoryTerm[inverseOrZero[-2, 5], environment]]],
							First[NormalForm[TypeTheoryTerm[inverseOrZero[2, 6], environment]]]
						} === {"true", "false", "true", "false", 2, 0}
					]
			]
		]
	],
	True,
	TestID -> "Square-counts-and-guarded-order-and-inverse-calls-read"
]

VerificationTest[
	AllTrue[{{0, 0}, {0, 5}, {-5, 0}, {5, 5}, {5, -5}, {3, 5}, {5, 3}, {21, 14}, {-21, 14}, {14, -21}},
		Function[inputs, With[{x = First[inputs], y = Last[inputs], output = ExtendedGCD @@ inputs},
			With[{divisor = First[output], left = First[Last[output]], right = Last[Last[output]]},
				decidedValue[ExtendedGCD[x, y][[1]] == divisor && ExtendedGCD[x, y][[2]][[1]] == Typed[left, Integers] &&
					ExtendedGCD[x, y][[2]][[2]] == Typed[right, Integers]]
			]
		]]
	],
	True,
	TestID -> "ExtendedGCD-matches-Wolfram-on-signed-and-zero-arguments"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{firstCoefficient, secondCoefficient, coefficientFromPair},
			firstCoefficient[x_Integer, y_Integer] := ExtendedGCD[x, y][[2, 1]];
			secondCoefficient[x_Integer, y_Integer] := With[{extended = ExtendedGCD[x, y]}, extended[[2, 2]]];
			coefficientFromPair[x_Integer, y_Integer] := With[{coefficients = ExtendedGCD[x, y][[2]]}, coefficients[[1]]];
			With[{readings = Function[symbol, TypeTheoryFormalize[symbol, numbers]] /@ {firstCoefficient, secondCoefficient, coefficientFromPair}},
				AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] && With[{environment = TypeTheoryEnvironment[numbers, Catenate[readings]]},
					First[NormalForm[TypeTheoryTerm[DecideProposition[
						firstCoefficient[3, 5] == Typed[2, Integers] && secondCoefficient[3, 5] == Typed[-1, Integers] &&
							coefficientFromPair[3, 5] == firstCoefficient[3, 5]
					], environment]]] === "true"
				]
			]
		]
	],
	True,
	TestID -> "ExtendedGCD-subexpressions-read-as-pair-projections"
]

(* ChineseRemainder is Wolfram's wherever Wolfram's has a value, with signed residues and compatible moduli that are not
   coprime, and 0 where Wolfram's stays unevaluated or is refused: conflicting congruences, empty lists, a modulus 0 and
   lists of different lengths *)
VerificationTest[
	Map[
		Function[congruences, With[{residues = First[congruences], moduli = Last[congruences], wolfram = Quiet[ChineseRemainder @@ congruences]},
			First[NormalForm[TypeTheoryTerm[ChineseRemainder[residues, moduli], numbers]]] === If[IntegerQ[wolfram], wolfram, 0]
		]],
		{
			{{2, 3, 2}, {3, 5, 7}}, {{2, 3, 5}, {3, 5, 7}}, {{2, 4}, {4, 6}}, {{0, 0}, {4, 6}}, {{-1, 3}, {5, 7}}, {{-7}, {5}},
			{{1}, {1}}, {{2, 3}, {4, 6}}, {{1, 2, 3}, {4, 6, 9}}, {{}, {}}, {{2}, {0}}, {{1, 2}, {3}}
		}
	],
	ConstantArray[True, 12],
	TestID -> "ChineseRemainder-is-Wolfram-s-with-signed-residues-and-noncoprime-moduli"
]

(* a call of ChineseRemainder reads as the library's where its congruences are known to have a solution: listed moduli
   that are positive and coprime, a modulus coprime to the other by a condition, or literals Wolfram solves; and not
   elsewhere, where Wolfram's may stay unevaluated *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{remainderOfThreeFive, remainderUnderCoprimality, remainderOfLiterals, remainderOfAnyModuli},
			remainderOfThreeFive[a_Integer, b_Integer] := ChineseRemainder[{a, b}, {3, 5}];
			remainderUnderCoprimality[a_Integer, m_Integer?Positive] := If[CoprimeQ[m, 7], ChineseRemainder[{a, 2}, {m, 7}], 0];
			remainderOfLiterals[a_Integer] := a + ChineseRemainder[{2, 4}, {4, 6}];
			remainderOfAnyModuli[a_Integer, m_Integer?Positive] := ChineseRemainder[{a, 2}, {m, 6}];
			With[{readings = Function[symbol, TypeTheoryFormalize[symbol, numbers]] /@ {remainderOfThreeFive, remainderUnderCoprimality, remainderOfLiterals}},
				AllTrue[readings, MatchQ[{_TypeTheoryDefinition}]] &&
					MatchQ[Last[TypeTheoryFormalize[remainderOfAnyModuli, numbers]],
						TypeTheoryAxiom[remainderOfAnyModuli, __, "Annotation" -> KeyValuePattern["NotRead" -> "Domain"]]
					] &&
					With[{environment = TypeTheoryEnvironment[numbers, Catenate[readings]]},
						AllTrue[
							{
								HoldComplete[remainderOfThreeFive[-4, 9]], HoldComplete[remainderOfThreeFive[2, 3]],
								HoldComplete[remainderUnderCoprimality[5, 4]], HoldComplete[remainderUnderCoprimality[3, 14]],
								HoldComplete[remainderOfLiterals[-3]]
							},
							Function[call, Replace[call, HoldComplete[expression_] :> With[{value = ReleaseHold[call]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[expression == value], environment]]] === "true"
							]]]
						]
					]
			]
		]
	],
	True,
	TestID -> "ChineseRemainder-calls-read-where-their-congruences-have-a-solution"
]

(* the second meanings of the functions of number theory show as the functions, as Fibonacci[n, x] is elaborated as
   the polynomial by its second argument, and GCD of integers as theirs *)
VerificationTest[
	Map[
		Function[term, ToString[term, OutputForm]],
		{
			TypeTheoryTerm[Fibonacci[5, 2], numbers], TypeTheoryTerm[LucasL[4, 2], numbers], TypeTheoryTerm[GCD[-14, 21], numbers],
			TypeTheoryTerm[Divisible[-6, 3], numbers], TypeTheoryTerm[PrimeQ[-7], numbers], TypeTheoryTerm[PowerMod[-2, 3, 5], numbers]
		}
	],
	{"Fibonacci[5, 2]", "LucasL[4, 2]", "GCD[-14, 21]", "Divisible[-6, 3]", "PrimeQ[-7]", "PowerMod[-2, 3, 5]"},
	TestID -> "Second-meanings-of-number-theory-functions-show-as-the-functions"
]

(* a proof that does not prove its statement is refused, and so is a decision of a false instance *)
VerificationTest[
	{
		FailureQ[TypeTheoryEnvironment[numbers, {TypeTheoryTheorem["forgedDivisibility", Divisible[7, 2], "equalityReflexivity"[0]]}]],
		TypeTheoryProof[Divisible[7, 2], numbers, {"Decide"}]["Goals"] =!= {},
		FailureQ[TypeTheoryEnvironment[numbers, {TypeTheoryTheorem["forgedPrimality", PrimeQ[4], "equalityReflexivity"[0]]}]]
	},
	{True, True, True},
	TestID -> "A-forged-proof-of-a-divisibility-is-still-refused"
]

(* PureMath's CongruentQ and FermatPseudoprimeQ, as PureMath writes them, read as definitions in this environment, the
   modulus m_Integer?Positive and the number n > 1 elements of subtypes of the natural numbers, and their closed instances
   are decided, each literal given the proof of its condition: 341 is a pseudoprime to the base 2 *)
VerificationTest[
	Block[{CongruentQ, FermatPseudoprimeQ},
		CongruentQ[a_Integer, b_Integer, m_Integer?Positive] := Divisible[a - b, m];
		CongruentQ[___] := False;
		FermatPseudoprimeQ[n_Integer, a_Integer] := (PowerMod[a, n - 1, n] === 1) /; n > 1;
		FermatPseudoprimeQ[___] := False;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{formalized = TypeTheoryEnvironment[numbers, Join[TypeTheoryFormalize[CongruentQ, numbers], TypeTheoryFormalize[FermatPseudoprimeQ, numbers]]]},
				{
					TypeTheoryFormalize[CongruentQ, numbers] === {TypeTheoryDefinition[CongruentQ, Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, Subtype[Function[{Typed[m, NonNegativeIntegers]}, m > 0]]]}, Divisible[a - b, m[["m"]]]]]},
					TypeTheoryFormalize[FermatPseudoprimeQ, numbers] === {TypeTheoryDefinition[FermatPseudoprimeQ, Function[{Typed[n, Subtype[Function[{Typed[n, NonNegativeIntegers]}, n > 1]]], Typed[a, Integers]}, PowerMod[a, n[["n"]] - 1, n[["n"]]] == 1]]},
					TypeTheoryProof[CongruentQ[2^7, 2, 7], formalized, {"Decide"}]["Goals"],
					TypeTheoryProof[Not[CongruentQ[2^4, 2, 4]], formalized, {"Decide"}]["Goals"],
					TypeTheoryProof[FermatPseudoprimeQ[341, 2], formalized, {"Decide"}]["Goals"]
				}
			]
		]
	],
	True | {True, True, {}, {}, {}},
	SameTest -> MatchQ,
	TestID -> "PureMath's-CongruentQ-and-FermatPseudoprimeQ-read-as-definitions"
]

(* a function Wolfram calls with any integer is no definition of the natural numbers alone: f[x_Integer] := x!, whose body
   takes x as a natural number, Factorial having no meaning for integers, stays an axiom whose reason says how to write
   one, by the pattern test NonNegative or the type given, and is one with either; of two arguments the reason names the
   one the body takes as a natural number, not y of x! > y, which elaboration would also make one untyped *)
VerificationTest[
	Block[{factorialOfAnInteger, factorialOfANatural, factorialAbove},
		factorialOfAnInteger[x_Integer] := x!;
		factorialOfANatural[x_Integer?NonNegative] := x!;
		factorialAbove[x_Integer, y_Integer] := x! > y;
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			{
				Replace[Last[TypeTheoryFormalize[factorialOfAnInteger, numbers]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation, other_ :> other}],
				TypeTheoryFormalize[factorialOfANatural, numbers],
				TypeTheoryFormalize[factorialOfAnInteger, numbers, "Type" -> NonNegativeIntegers -> NonNegativeIntegers],
				Replace[Last[TypeTheoryFormalize[factorialAbove, numbers]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> annotation, other_ :> other}]
			}
		]
	],
	True | {
		<|"NotRead" -> "Type", "Message" -> "x is an integer (x_Integer), and the body takes it as a natural number: write x_Integer?NonNegative, or give \"Type\" -> NonNegativeIntegers -> NonNegativeIntegers."|>,
		{TypeTheoryDefinition[factorialOfANatural, Function[{Typed[x, NonNegativeIntegers]}, x!]]},
		{TypeTheoryDefinition[factorialOfAnInteger, Typed[Function[{x}, x!], NonNegativeIntegers -> NonNegativeIntegers]]},
		<|"NotRead" -> "Type", "Message" -> "x is an integer (x_Integer), and the body takes it as a natural number: write x_Integer?NonNegative, or give \"Type\" -> NonNegativeIntegers -> Integers -> TypeUniverse[0]."|>
	},
	SameTest -> MatchQ,
	TestID -> "A-function-of-an-integer-whose-body-takes-a-natural-number-stays-an-axiom-that-says-how-to-read-it"
]

(* a predicate of an integer whose condition bounds it below by a natural number before a call that takes natural
   numbers, as n >= 0 && IntegerQ[Sqrt[n]], is a definition of the integers whose call takes the integer's natural part,
   and decides as Wolfram does at negative integers too; a condition after the call, or one that bounds no integer, as
   n != 0, leaves the axiom of the narrowing. PrimePowerQ has a meaning for integers, so p > 2 && PrimePowerQ[p], the If
   of q > 1 and PrimePowerQ[p] && p > 2 are definitions of the integers in any order *)
VerificationTest[
	Block[{oddPrimePowerGuarded, perfectSquareGuarded, paleyOrderGuarded, primePowerOrNegative, primePowerThenGuarded, primePowerOfNonzero, squareThenGuarded, squareOfNonzero},
		oddPrimePowerGuarded[p_Integer] := p > 2 && PrimePowerQ[p];
		perfectSquareGuarded[n_Integer] := n >= 0 && IntegerQ[Sqrt[n]];
		paleyOrderGuarded[q_Integer] := If[q > 1, PrimePowerQ[q] && Mod[q, 4] == 1, False];
		primePowerOrNegative[p_Integer] := p < 0 || PrimePowerQ[p];
		primePowerThenGuarded[p_Integer] := PrimePowerQ[p] && p > 2;
		primePowerOfNonzero[p_Integer] := p != 0 && PrimePowerQ[p];
		squareThenGuarded[n_Integer] := IntegerQ[Sqrt[n]] && n >= 0;
		squareOfNonzero[n_Integer] := n != 0 && IntegerQ[Sqrt[n]];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {oddPrimePowerGuarded, perfectSquareGuarded, paleyOrderGuarded, primePowerOrNegative, primePowerThenGuarded, primePowerOfNonzero}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[read, {___, _TypeTheoryDefinition}]], reads],
						With[{environment = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[Tuples[{symbols, {-9, -4, -1, 0, 1, 2, 3, 4, 5, 9, 13}}], Apply[Function[{function, argument},
								First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument]], environment]]] === If[function[argument], "true", "false"]
							]]]
						],
						Map[
							Function[symbol, Replace[Last[TypeTheoryFormalize[symbol, numbers]], {TypeTheoryAxiom[___, "Annotation" -> annotation_, ___] :> Lookup[annotation, "NotRead"], other_ :> other}]],
							{squareThenGuarded, squareOfNonzero}
						]
					}
				]
			]
		]
	],
	True | {{True, True, True, True, True, True}, True, {"Type", "Type"}},
	SameTest -> MatchQ,
	TestID -> "A-predicate-of-an-integer-whose-condition-makes-it-natural-before-a-call-is-a-definition-of-the-integers"
]

(* MemberQ of a list of integer literals and an integer by its form, a polynomial of integer arguments or Mod of one by a
   literal, is a disjunction of equalities, which decides as Wolfram's MemberQ does, at negative integers and under a
   condition too; of an argument of no type it stays MemberQ *)
VerificationTest[
	Block[{discriminantGuarded, residueListed, negativeListed, anyListed},
		discriminantGuarded[d_Integer] := d > 0 && MemberQ[{0, 1}, Mod[d, 4]] && ! IntegerQ[Sqrt[d]];
		residueListed[n_Integer] := MemberQ[{1, 3}, Mod[n, 8]];
		negativeListed[n_Integer] := MemberQ[{-2, 0, 7}, 2 n - 4];
		anyListed[x_] := MemberQ[{0, 1}, x];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {discriminantGuarded, residueListed, negativeListed}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[read, {___, _TypeTheoryDefinition}] && FreeQ[read, MemberQ]], reads],
						With[{environment = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[Tuples[{symbols, {-9, -7, -1, 0, 1, 2, 3, 5, 8, 9, 12, 13}}], Apply[Function[{function, argument},
								First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument]], environment]]] === If[function[argument], "true", "false"]
							]]]
						],
						! FreeQ[TypeTheoryFormalize[anyListed, numbers], MemberQ]
					}
				]
			]
		]
	],
	True | {{True, True, True}, True, True},
	SameTest -> MatchQ,
	TestID -> "MemberQ-of-integer-literals-and-an-integer-is-a-disjunction-of-equalities"
]

(* a sum of factorial quotients: n!/k! over an iterator k up to n is Quotient[n!, k!], as in the numbers of the
   arrangements and of the derangements, the second a sum of integers, also under 1 + ..., and the term of the
   involutions n!/(k! (n - 2 k)! 2^k) a binomial coefficient times a quotient; each decides as Wolfram computes it; past
   the bound, and under a With that names k again, n!/k! stays a quotient of rational numbers, and the function an
   axiom *)
VerificationTest[
	Block[{arrangementsOf, derangementsOf, involutionsOf, arrangementsAndOne, pastTheBound, shadowedIterator},
		arrangementsOf[n_Integer?NonNegative] := Sum[n!/k!, {k, 0, n}];
		derangementsOf[n_Integer?NonNegative] := Sum[(-1)^k n!/k!, {k, 0, n}];
		involutionsOf[n_Integer?NonNegative] := Sum[n!/(k! (n - 2 k)! 2^k), {k, 0, Floor[n/2]}];
		arrangementsAndOne[n_Integer?NonNegative] := 1 + Sum[n!/k!, {k, 0, n}];
		pastTheBound[n_Integer?NonNegative] := Sum[n!/k!, {k, 0, n + 1}];
		shadowedIterator[n_Integer?NonNegative] := Sum[With[{k = n + 1}, n!/k!], {k, 0, n}];
		If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
			True,
			With[{symbols = {arrangementsOf, derangementsOf, involutionsOf, arrangementsAndOne}},
				With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
					{
						Map[Function[read, MatchQ[read, {___, _TypeTheoryDefinition}]], reads],
						With[{environment = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
							AllTrue[Tuples[{symbols, Range[0, 7]}], Apply[Function[{function, argument}, With[{value = function[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], environment]]] === "true"
							]]]]
						],
						Map[Function[symbol, MatchQ[Last[TypeTheoryFormalize[symbol, numbers]], _TypeTheoryAxiom]], {pastTheBound, shadowedIterator}]
					}
				]
			]
		]
	],
	True | {{True, True, True, True}, True, {True, True}},
	SameTest -> MatchQ,
	TestID -> "Sums-of-factorial-quotients-are-read-as-quotients-of-natural-numbers"
]

(* division with remainder: the division identity, and the remainder below a divisor other than 0, theorems resting on
   the prelude's axioms at most *)
VerificationTest[
	{
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["divisionIdentity", numbers]],
			TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, n == s Quotient[n, s] + Mod[n, s]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["remainderLess", numbers]],
			TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[n, s] < s]], numbers]
		],
		SubsetQ[{"choice", "propositionalExtensionality", "quotientSoundness"}, Keys[TypeTheoryAxiomClosure[TypeTheoryTerm["divisionIdentity", numbers]]]],
		SubsetQ[{"choice", "propositionalExtensionality", "quotientSoundness"}, Keys[TypeTheoryAxiomClosure[TypeTheoryTerm["remainderLess", numbers]]]]
	},
	{True, True, True, True},
	TestID -> "Division-with-remainder-is-proved"
]

(* the quotient and the remainder are unique, and the remainder of a sum or a product is that of the sum or product of
   the remainders, each resting on the prelude's axioms at most *)
VerificationTest[
	{
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["remainderUnique", numbers]],
			TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers], Typed[q, NonNegativeIntegers], Typed[r, NonNegativeIntegers]}, Implies[r < s, Implies[n == s q + r, Mod[n, s] == r]]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["remainderMultiplication", numbers]],
			TypeTheoryTerm[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[a b, s] == Mod[Mod[a, s] Mod[b, s], s]]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["remainderIdempotent", numbers]],
			TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers], Typed[s, NonNegativeIntegers]}, Implies[1 <= s, Mod[Mod[n, s], s] == Mod[n, s]]], numbers]
		],
		AllTrue[{"quotientUnique", "remainderUnique", "remainderAddition", "remainderMultiplication", "remainderIdempotent"}, Function[name,
			SubsetQ[{"choice", "propositionalExtensionality", "quotientSoundness"}, Keys[TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, numbers}]]]
		]]
	},
	{True, True, True, True},
	TestID -> "Quotient-and-remainder-are-unique-and-the-remainder-respects-sums-and-products"
]

VerificationTest[
	{
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["remainderZero", numbers]],
			TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Mod[n, 0] == n], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["quotientZero", numbers]],
			TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, Quotient[n, 0] == 0], numbers]
		]
	},
	{True, True},
	TestID -> "By-the-divisor-0-the-remainder-is-the-dividend-and-the-quotient-0"
]

VerificationTest[
	{
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["integerNonnegativeMultiplication", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[0 <= x, Implies[0 <= y, 0 <= x y]]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["integerDifferenceOfLessEqual", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, 0 <= y - x]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["integerLessEqualTotality", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, Integers], Typed[y, Integers]}, x <= y || y < x], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["integerLessEqualAntisymmetry", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x <= y, Implies[y <= x, x == y]]], numbers]
		]
	},
	{True, True, True, True},
	TestID -> "Products-of-nonnegative-integers-and-differences-of-ordered-integers-are-nonnegative-and-the-order-is-total-and-antisymmetric"
]

VerificationTest[
	{
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["productZero", numbers]],
			TypeTheoryTerm[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a b == 0, a == 0 || b == 0]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["integerProductZero", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, Integers], Typed[y, Integers]}, Implies[x y == 0, x == 0 || y == 0]], numbers]
		]
	},
	{True, True},
	TestID -> "Natural-numbers-and-integers-have-no-zero-divisors"
]

(* the bridge: for natural numbers and 1 <= m, m divides x - y in the integers exactly where Mod[x, m] == Mod[y, m],
   both directions resting on the prelude's axioms at most; a congruence written as PureMath writes CongruentQ follows
   from equal remainders *)
VerificationTest[
	{
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["divisibleOfEqualRemainders", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[1 <= m, Implies[Mod[x, m] == Mod[y, m], Divisible["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[m]]]]], numbers]
		],
		DefinitionallyEqualQ[
			TypeTheoryType[TypeTheoryTerm["equalRemaindersOfDivisible", numbers]],
			TypeTheoryTerm[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[1 <= m, Implies[Divisible["integerOfNatural"[x] - "integerOfNatural"[y], "integerOfNatural"[m]], Mod[x, m] == Mod[y, m]]]], numbers]
		],
		AllTrue[{"integerCases", "integerDivisibleMultiple", "divisibleOfEqualRemainders", "equalRemaindersOfDivisible", "remainderAddMultiple"}, Function[name,
			SubsetQ[{"choice", "propositionalExtensionality", "quotientSoundness"}, Keys[TypeTheoryAxiomClosure[TypeTheoryTerm @@ {name, numbers}]]]
		]],
		With[{congruences = TypeTheoryEnvironment[numbers, {TypeTheoryDefinition["congruent", Function[{Typed[a, Integers], Typed[b, Integers], Typed[m, NonNegativeIntegers]}, m > 0 && Divisible[a - b, m]]]}]},
			TypeTheoryProof[
				ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[1 <= m, Implies[Mod[x, m] == Mod[y, m], "congruent"[x, y, m]]]],
				congruences,
				{"Introduce"[x, y, m, positive, same], "Exact"["andIntroduction"[positive, "divisibleOfEqualRemainders"[x, y, m, positive, same]]]}
			]["Goals"]
		]
	},
	{True, True, True, {}},
	TestID -> "Divisibility-of-a-difference-is-equality-of-remainders"
]

(* the Binomial identities and the primes' laws the provers take, theorems by script, each the statement written here,
   and Binomial computes as the Wolfram Language's *)
VerificationTest[
	{
		Map[
			Function[proof, proof["Goals"]],
			{
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, Implies[n < k, Binomial[n, k] == 0]], numbers, {"Exact"["binomialVanishes"]}],
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Binomial[n, n] == 1], numbers, {"Exact"["binomialDiagonal"]}],
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Binomial[n, 1] == n], numbers, {"Exact"["binomialOne"]}],
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, (k + 1) Binomial[n + 1, k + 1] == (n + 1) Binomial[n, k]], numbers, {"Exact"["binomialAbsorption"]}],
				TypeTheoryProof[
					ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[1 <= a, Implies[a < p, Implies[Mod[a b, p] == 0, Mod[b, p] == 0]]]]],
					numbers,
					{"Exact"["primeCancellation"]}
				],
				TypeTheoryProof[
					ForAll[{Typed[p, NonNegativeIntegers], Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[PrimeQ[p], Implies[Mod[a b, p] == 0, Mod[a, p] == 0 || Mod[b, p] == 0]]],
					numbers,
					{"Exact"["euclidLemma"]}
				]
			}
		],
		Union[Flatten[Table[With[{n = n, k = k, value = Binomial[n, k]}, decidedValue[Binomial[n, k] == value]], {n, 0, 6}, {k, 0, 7}]]]
	},
	{ConstantArray[{}, 6], {True}},
	TestID -> "The-Binomial-identities-and-Euclid's-lemma-are-theorems"
]

(* a positive m divides the sum of two integers it divides, and the sum of two even integers is even; the prover then
   proves the parity of a sum *)
VerificationTest[
	{
		Map[
			Function[proof, proof["Goals"]],
			{
				TypeTheoryProof[
					ForAll[{Typed[k, NonNegativeIntegers], Typed[x, Integers], Typed[y, Integers]}, Implies[Divisible[x, "integerOfNatural"[k + 1]], Implies[Divisible[y, "integerOfNatural"[k + 1]], Divisible[x + y, "integerOfNatural"[k + 1]]]]],
					numbers,
					{"Exact"["integerDivisibleAddition"]}
				],
				TypeTheoryProof[ForAll[{Typed[a, Integers], Typed[b, Integers]}, Implies[EvenQ[a], Implies[EvenQ[b], EvenQ[a + b]]]], numbers, {"Exact"["evenAddition"]}]
			}
		],
		TypeTheoryDetermine[ForAll[{Typed[a, Integers], Typed[b, Integers], Typed[c, Integers]}, Implies[EvenQ[a] && EvenQ[b] && EvenQ[c], EvenQ[a + b + c]]], numbers, TimeConstraint -> 30, ProgressReporting -> False]["Status"]
	},
	{{{}, {}}, "Proved"},
	TestID -> "The-sum-of-two-integers-a-positive-number-divides-is-divisible-by-it"
]

(* Factorial by its recursion and GCD by Euclid's algorithm with fuel: their equations are theorems, each the statement
   written here, their closed instances are decided as the Wolfram Language computes them, and the prover proves
   n <= n! and the algorithm's step; a function that calls GCD on natural numbers reads as a definition *)
VerificationTest[
	{
		Map[
			Function[proof, proof["Goals"]],
			{
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Factorial[n + 1] == (n + 1) Factorial[n]], numbers, {"Exact"["factorialSuccessor"]}],
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 1 <= Factorial[n]], numbers, {"Exact"["factorialPositive"]}],
				TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers]}, GCD[a, 0] == a], numbers, {"Exact"["gcdZero"]}],
				TypeTheoryProof[
					ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[1 <= b, GCD[a, b] == GCD[b, Mod[a, b]]]],
					numbers,
					{"Exact"["gcdStep"]}
				]
			}
		],
		Union[Flatten[Table[With[{a = a, b = b, value = GCD[a, b]}, decidedValue[GCD[a, b] == value]], {a, 0, 12, 3}, {b, {0, 1, 4, 8, 9}}]]],
		Union[Table[With[{n = n, value = n!}, decidedValue[Factorial[n] == value]], {n, 0, 6}]],
		Map[
			Function[statement, TypeTheoryDetermine[statement, numbers, TimeConstraint -> 30, ProgressReporting -> False]["Status"], HoldFirst],
			Unevaluated[{
				ForAll[{Typed[n, NonNegativeIntegers]}, n <= Factorial[n]],
				ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[1 <= b, GCD[a, b] == GCD[b, Mod[a, b]]]]
			}]
		],
		Block[{reducedNumerator},
			reducedNumerator[a_Integer?NonNegative, b_Integer?NonNegative] := Quotient[a, GCD[a, b]];
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				MatchQ[TypeTheoryFormalize[reducedNumerator, numbers], {___, _TypeTheoryDefinition}]
			]
		]
	},
	{ConstantArray[{}, 4], {True}, {True}, {"Proved", "Proved"}, True},
	TestID -> "Factorial-and-GCD-are-definitions-whose-equations-are-theorems"
]

(* DivisorSigma[k, n], the sum of the k-th powers of the divisors of n, decides Wolfram's value at a positive n, and is
   0 at 0, where Wolfram leaves it unevaluated, by "divisorSigmaZero" *)
VerificationTest[
	{
		Union[Flatten[Table[With[{k = k, n = n, value = DivisorSigma[k, n]}, decidedValue[DivisorSigma[k, n] == value]], {k, 0, 2}, {n, {1, 2, 6, 7, 12, 28}}]]],
		TypeTheoryProof[ForAll[{Typed[k, NonNegativeIntegers]}, DivisorSigma[k, 0] == 0], numbers, {"Exact"["divisorSigmaZero"]}]["Goals"],
		decidedValue[DivisorSigma[1, 0] == 0]
	},
	{{True}, {}, True},
	TestID -> "DivisorSigma-is-the-sum-of-the-powers-of-the-divisors-and-0-at-0"
]

(* EulerPhi[n], the number of 1 <= d <= n coprime to n, and PrimePi[n], the number of primes up to n, decide Wolfram's
   values at every natural number, 0 at 0, and so does LCM, 0 where an argument is 0 *)
VerificationTest[
	{
		Union[Table[With[{n = n, value = EulerPhi[n]}, decidedValue[EulerPhi[n] == value]], {n, {0, 1, 2, 7, 12, 30, 97}}]],
		Union[Table[With[{n = n, value = PrimePi[n]}, decidedValue[PrimePi[n] == value]], {n, {0, 1, 2, 3, 10, 30}}]],
		Union[Flatten[Table[With[{a = a, b = b, value = LCM[a, b]}, decidedValue[LCM[a, b] == value]], {a, {0, 1, 4, 12}}, {b, {0, 6, 18}}]]]
	},
	{{True}, {True}, {True}},
	TestID -> "EulerPhi-PrimePi-and-LCM-are-Wolfram-s-at-every-natural-number"
]

(* Fibonacci[n] and LucasL[n] decide Wolfram's values at every natural number, and each recurrence, F(n + 2) ==
   F(n + 1) + F(n), is a theorem; a function that calls them is read with them and computes as Wolfram's *)
VerificationTest[
	Block[{fibonacciProduct},
		fibonacciProduct[n_Integer?NonNegative] := Fibonacci[n] LucasL[n];
		{
			Union[Table[With[{n = n, value = Fibonacci[n]}, decidedValue[Fibonacci[n] == value]], {n, {0, 1, 2, 3, 10, 30, 90}}]],
			Union[Table[With[{n = n, value = LucasL[n]}, decidedValue[LucasL[n] == value]], {n, {0, 1, 2, 3, 10, 30}}]],
			Map[Function[name, KeyExistsQ[numbers, name]], {"fibonacciRecurrence", "lucasRecurrence"}],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				With[{read = TypeTheoryFormalize[fibonacciProduct, numbers]},
					MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{0, 1, 7, 20}, Function[argument, With[{value = fibonacciProduct[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[fibonacciProduct[argument] == value], environment]]] === "true"
						]]]
					]
				]
			]
		}
	],
	{{True}, {True}, {True, True}, True},
	TestID -> "Fibonacci-and-LucasL-are-Wolfram-s-at-every-natural-number-and-their-recurrences-are-theorems"
]

(* Fibonacci[n, x] and LucasL[n, x], the second meanings of Fibonacci and LucasL, decide Wolfram's at natural
   numbers, at x = 1 the Fibonacci numbers by a theorem; a function that calls Fibonacci[n, 2], the Pell numbers, or
   LucasL[n, x] of natural numbers reads as a call of them and computes as Wolfram's *)
VerificationTest[
	Block[{pellNumber, lucasPolynomialValue},
		pellNumber[n_Integer?NonNegative] := Fibonacci[n, 2];
		lucasPolynomialValue[n_Integer?NonNegative, x_Integer?NonNegative] := LucasL[n, x];
		{
			Union[Flatten[Table[With[{n = n, x = x, value = Fibonacci[n, x]}, decidedValue[Fibonacci[n, x] == value]], {n, {0, 1, 2, 3, 10}}, {x, {0, 1, 2, 5}}]]],
			Union[Flatten[Table[With[{n = n, x = x, value = LucasL[n, x]}, decidedValue[LucasL[n, x] == value]], {n, {0, 1, 2, 3, 10}}, {x, {0, 1, 2, 5}}]]],
			KeyExistsQ[numbers, "fibonacciPolynomialOne"],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				{
					With[{read = TypeTheoryFormalize[pellNumber, numbers]},
						MatchQ[Last[read], _TypeTheoryDefinition] && ! FreeQ[read, WolframInstitute`TypeTheory`PackageScope`fibonacciPolynomial] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{0, 1, 2, 7, 20}, Function[argument, With[{value = pellNumber[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[pellNumber[argument] == value], environment]]] === "true"
							]]]
						]
					],
					With[{read = TypeTheoryFormalize[lucasPolynomialValue, numbers]},
						MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{{0, 3}, {4, 0}, {5, 3}}, Apply[Function[{n, x}, With[{value = lucasPolynomialValue[n, x]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[lucasPolynomialValue[n, x] == value], environment]]] === "true"
							]]]]
						]
					]
				}
			]
		}
	],
	{{True}, {True}, True, True | {True, True}},
	SameTest -> MatchQ,
	TestID -> "Fibonacci-and-Lucas-polynomials-are-Wolfram-s-at-natural-numbers-and-calls-read-as-them"
]

(* PrimeNu[n] and PrimeOmega[n] decide Wolfram's values at a positive n, SquareFreeQ[n] and MoebiusMu[n] at every natural
   number, 0 included, and CatalanNumber[n] too; the Catalan quotients Binomial[2 n, n]/(n + 1) and (2 n)!/(n! (n + 1)!)
   are read as CatalanNumber and MoebiusMu with it, each computing as Wolfram's, and PrimeNu of a natural n, which
   Wolfram leaves unevaluated at 0, stays *)
VerificationTest[
	Block[{catalanByBinomial, catalanByFactorials, moebiusOf, distinctPrimes, distinctPrimesOfNatural},
		catalanByBinomial[n_Integer?NonNegative] := Binomial[2 n, n]/(n + 1);
		catalanByFactorials[n_Integer?NonNegative] := (2 n)!/(n! (n + 1)!);
		moebiusOf[n_Integer?NonNegative] := MoebiusMu[n];
		distinctPrimes[n_Integer?Positive] := PrimeNu[n];
		distinctPrimesOfNatural[n_Integer?NonNegative] := PrimeNu[n];
		{
			Union[Table[With[{n = n, value = PrimeNu[n]}, decidedValue[PrimeNu[n] == value]], {n, {1, 2, 12, 30, 97, 360}}]],
			Union[Table[With[{n = n, value = PrimeOmega[n]}, decidedValue[PrimeOmega[n] == value]], {n, {1, 2, 12, 64, 97, 360}}]],
			Table[With[{n = n}, decidedValue[SquareFreeQ[n]]], {n, {0, 1, 2, 12, 30, 49, 105}}] === Map[SquareFreeQ, {0, 1, 2, 12, 30, 49, 105}],
			Union[Table[With[{n = n, value = MoebiusMu[n]}, decidedValue[MoebiusMu[n] == value]], {n, {0, 1, 2, 4, 6, 12, 30, 105}}]],
			Union[Table[With[{n = n, value = CatalanNumber[n]}, decidedValue[CatalanNumber[n] == value]], {n, {0, 1, 2, 5, 10}}]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				With[{symbols = {catalanByBinomial, catalanByFactorials, moebiusOf, distinctPrimes}},
					With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
						AllTrue[reads, Function[read, MatchQ[Last[read], _TypeTheoryDefinition]]] &&
							AllTrue[Take[reads, 2], Function[read, ! FreeQ[Last[read], CatalanNumber]]] &&
							With[{environment = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
								AllTrue[Tuples[{symbols, {1, 6, 12, 30}}], Apply[Function[{function, argument}, With[{value = function[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], environment]]] === "true"
								]]]]
							] &&
							MatchQ[Last[TypeTheoryFormalize[distinctPrimesOfNatural, numbers]], _TypeTheoryAxiom]
					]
				]
			]
		}
	],
	{{True}, {True}, True, {True}, {True}, True},
	TestID -> "PrimeNu-PrimeOmega-SquareFreeQ-MoebiusMu-and-CatalanNumber-are-Wolfram-s-and-calls-and-quotients-read-as-them"
]

(* Factorial2[n] decides Wolfram's n!! at every natural number and Prime[n] the n-th prime at a positive n; n!! and
   Prime[n] of a positive n read as them and compute as Wolfram's, and Prime of a natural n, which Wolfram leaves
   unevaluated at 0, stays *)
VerificationTest[
	Block[{doubleFactorialOf, nthPrime, nthPrimeOfNatural},
		doubleFactorialOf[n_Integer?NonNegative] := n!!;
		nthPrime[n_Integer?Positive] := Prime[n];
		nthPrimeOfNatural[n_Integer?NonNegative] := Prime[n];
		{
			Union[Table[With[{n = n, value = Factorial2[n]}, decidedValue[Factorial2[n] == value]], {n, {0, 1, 2, 5, 10, 21}}]],
			Union[Table[With[{n = n, value = Prime[n]}, decidedValue[Prime[n] == value]], {n, {1, 2, 3, 10}}]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				With[{symbols = {doubleFactorialOf, nthPrime}},
					With[{reads = Map[Function[symbol, TypeTheoryFormalize[symbol, numbers]], symbols]},
						AllTrue[reads, Function[read, MatchQ[Last[read], _TypeTheoryDefinition]]] &&
							With[{environment = TypeTheoryEnvironment[numbers, DeleteDuplicates[Catenate[reads]]]},
								AllTrue[Tuples[{symbols, {1, 4, 9}}], Apply[Function[{function, argument}, With[{value = function[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[argument] == value], environment]]] === "true"
								]]]]
							] &&
							MatchQ[Last[TypeTheoryFormalize[nthPrimeOfNatural, numbers]], _TypeTheoryAxiom]
					]
				]
			]
		}
	],
	{{True}, {True}, True},
	TestID -> "Factorial2-and-Prime-are-Wolfram-s-and-calls-read-as-them"
]

(* PartitionsP[n] decides Wolfram's number of partitions at every natural number, and a function that calls it reads
   and computes as Wolfram's *)
VerificationTest[
	Block[{partitionsOf},
		partitionsOf[n_Integer?NonNegative] := PartitionsP[n];
		{
			Union[Table[With[{n = n, value = PartitionsP[n]}, decidedValue[PartitionsP[n] == value]], {n, {0, 1, 2, 5, 8, 12}}]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				With[{read = TypeTheoryFormalize[partitionsOf, numbers]},
					MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{0, 4, 9}, Function[argument, With[{value = partitionsOf[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[partitionsOf[argument] == value], environment]]] === "true"
						]]]
					]
				]
			]
		}
	],
	{{True}, True},
	TestID -> "PartitionsP-is-Wolfram-s-and-a-call-reads-as-it"
]

(* CompositeQ[n], BitLength[n], Subfactorial[n] and PartitionsQ[n] decide Wolfram's values at every natural number
   tried; functions that call them, the integer logarithms Floor[Log[b, n]], Floor[Log2[n]] and Floor[Log10[n]] of a
   positive n, Josephus' survivor by the greatest power of 2 at most n, the trailing zeros of n!, Multinomial of natural
   numbers and the sums of MoebiusMu over a range and over the divisors read as definitions and compute as Wolfram's *)
VerificationTest[
	Block[
		{
			compositeOf, bitsOf, logTwoOf, logTenOf, logThreeOf, survivorOf, factorialZerosOf, derangementsOf, distinctPartitionsOf,
			multinomialOf, mertensOf, moebiusDivisorSumOf
		},
		compositeOf[n_Integer?NonNegative] := CompositeQ[n];
		bitsOf[n_Integer?NonNegative] := BitLength[n];
		logTwoOf[n_Integer?Positive] := Floor[Log2[n]];
		logTenOf[n_Integer?Positive] := Floor[Log10[n]];
		logThreeOf[n_Integer?Positive] := Floor[Log[3, n]];
		survivorOf[n_Integer?Positive] := 2 (n - 2^Floor[Log2[n]]) + 1;
		factorialZerosOf[n_Integer?NonNegative] := IntegerExponent[n!, 10];
		derangementsOf[n_Integer?NonNegative] := Subfactorial[n];
		distinctPartitionsOf[n_Integer?NonNegative] := PartitionsQ[n];
		multinomialOf[a_Integer?NonNegative, b_Integer?NonNegative, c_Integer?NonNegative] := Multinomial[a, b, c];
		mertensOf[n_Integer?Positive] := Sum[MoebiusMu[k], {k, 1, n}];
		moebiusDivisorSumOf[n_Integer?Positive] := Sum[MoebiusMu[d], {d, Divisors[n]}];
		{
			Union[Table[With[{n = n}, decidedValue[CompositeQ[n]] === CompositeQ[n]], {n, 0, 12}]],
			Union[Table[With[{n = n, value = BitLength[n]}, decidedValue[BitLength[n] == value]], {n, {0, 1, 2, 7, 8, 100}}]],
			Union[Table[With[{n = n, value = Subfactorial[n]}, decidedValue[Subfactorial[n] == value]], {n, {0, 1, 2, 3, 6, 9}}]],
			Union[Table[With[{n = n, value = PartitionsQ[n]}, decidedValue[PartitionsQ[n] == value]], {n, {0, 1, 2, 5, 8, 12}}]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				Map[
					Function[entry, With[{function = First[entry]}, With[{read = TypeTheoryFormalize[function, numbers]},
						MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[Last[entry], Function[arguments, Replace[arguments, {parts___} :> With[{value = function[parts]},
								If[ BooleanQ[value],
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts]], environment]]] === If[value, "true", "false"],
									First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts] == value], environment]]] === "true"
								]
							]]]]
						]
					]]],
					{
						{compositeOf, {{0}, {1}, {4}, {7}, {9}}},
						{bitsOf, {{0}, {5}, {8}}},
						{logTwoOf, {{1}, {7}, {8}, {100}}},
						{logTenOf, {{1}, {9}, {10}, {999}}},
						{logThreeOf, {{2}, {3}, {26}, {27}}},
						{survivorOf, {{1}, {6}, {41}}},
						{factorialZerosOf, {{0}, {5}, {12}}},
						{derangementsOf, {{0}, {4}}},
						{distinctPartitionsOf, {{0}, {7}}},
						{multinomialOf, {{0, 0, 0}, {1, 2, 3}, {2, 2, 2}}},
						{mertensOf, {{1}, {10}, {13}}},
						{moebiusDivisorSumOf, {{1}, {6}, {12}}}
					}
				]
			]
		}
	],
	{{True}, {True}, {True}, {True}, True | {True, True, True, True, True, True, True, True, True, True, True, True}},
	SameTest -> MatchQ,
	TestID -> "CompositeQ-BitLength-Subfactorial-PartitionsQ-and-the-integer-logarithms-are-Wolfram-s-and-calls-read-as-them"
]

(* BitAnd, BitOr and BitXor of natural numbers decide Wolfram's values; the Gray code BitXor[n, BitShiftRight[n]], the
   lowest bit BitAnd[n, 1] and the shifts BitShiftRight[n, k] and BitShiftLeft[n, k] read as definitions and compute as
   Wolfram's *)
VerificationTest[
	Block[{grayCodeOf, lowestBitOf, halvedOf, shiftedOf},
		grayCodeOf[n_Integer?NonNegative] := BitXor[n, BitShiftRight[n]];
		lowestBitOf[n_Integer?NonNegative] := BitAnd[n, 1];
		halvedOf[n_Integer?NonNegative, k_Integer?NonNegative] := BitShiftRight[n, k];
		shiftedOf[n_Integer?NonNegative, k_Integer?NonNegative] := BitOr[BitShiftLeft[n, k], 1];
		{
			Union[Flatten[Table[
				With[{a = a, b = b, andValue = BitAnd[a, b], orValue = BitOr[a, b], xorValue = BitXor[a, b]},
					{decidedValue[BitAnd[a, b] == andValue], decidedValue[BitOr[a, b] == orValue], decidedValue[BitXor[a, b] == xorValue]}
				],
				{a, {0, 1, 6, 13}},
				{b, {0, 3, 10}}
			]]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				Map[
					Function[entry, With[{function = First[entry]}, With[{read = TypeTheoryFormalize[function, numbers]},
						MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[Last[entry], Function[arguments, Replace[arguments, {parts___} :> With[{value = function[parts]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts] == value], environment]]] === "true"
							]]]]
						]
					]]],
					{
						{grayCodeOf, {{0}, {5}, {12}}},
						{lowestBitOf, {{0}, {7}, {10}}},
						{halvedOf, {{13, 2}, {5, 0}}},
						{shiftedOf, {{3, 2}, {0, 4}}}
					}
				]
			]
		}
	],
	{{True}, True | {True, True, True, True}},
	SameTest -> MatchQ,
	TestID -> "BitAnd-BitOr-and-BitXor-are-Wolfram-s-and-the-Gray-code-and-shifts-read-as-them"
]

(* NextPrime of a natural number, StirlingS1 of natural numbers, and JacobiSymbol and KroneckerSymbol of integers decide
   Wolfram's values, Jacobi's at even, zero and negative moduli too; the Jacobi symbol modulo an odd number, whether a
   positive number is a perfect power by the GCD of its exponents, the LCM of the exponents, the Mersenne numbers
   2^n - 1 and whether one is prime, the Lah numbers (n - 1) n!/2 and Binomial[n - 1, 1] n!/2 of a positive n and
   (n - 1)!/2 of an n >= 3 read as definitions and compute as Wolfram's, and 2^n - 1 is read as a difference of natural
   numbers *)
VerificationTest[
	Block[{oddJacobiOf, perfectPowerQ, exponentsLCMOf, mersenneNumberOf, mersennePrimeQ, lahOf, lahBinomialOf, roundTablesOf},
		oddJacobiOf[a_Integer?NonNegative, n_Integer?NonNegative] := JacobiSymbol[a, 2 n + 1];
		perfectPowerQ[n_Integer?Positive] := n > 1 && GCD @@ FactorInteger[n][[All, 2]] > 1;
		exponentsLCMOf[n_Integer?Positive] := LCM @@ (Last /@ FactorInteger[n]);
		mersenneNumberOf[n_Integer?NonNegative] := 2^n - 1;
		mersennePrimeQ[n_Integer?Positive] := PrimeQ[2^n - 1];
		lahOf[n_Integer?Positive] := (n - 1) n!/2;
		lahBinomialOf[n_Integer?Positive] := Binomial[n - 1, 1] n!/2;
		roundTablesOf[n_Integer /; n >= 3] := (n - 1)!/2;
		{
			Union[Table[With[{n = n, value = NextPrime[n]}, decidedValue[NextPrime[n] == value]], {n, {0, 1, 2, 7, 13, 20}}]],
			Union[Flatten[Table[With[{n = n, k = k, value = StirlingS1[n, k]}, decidedValue[StirlingS1[n, k] == value]], {n, {0, 3, 5}}, {k, {0, 1, 2, 5}}]]],
			Union[Flatten[{
				Table[With[{a = a, n = n, value = JacobiSymbol[a, n]}, decidedValue[JacobiSymbol[a, n] == value]], {a, {-3, -1, 0, 2, 7}}, {n, {-5, 0, 2, 6, 15}}],
				Table[With[{a = First[pair], n = Last[pair], value = KroneckerSymbol @@ pair}, decidedValue[KroneckerSymbol[a, n] == value]], {pair, {{-1, -3}, {5, 8}, {6, 9}}}]
			}]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				Append[
					Map[
						Function[entry, With[{function = First[entry]}, With[{read = TypeTheoryFormalize[function, numbers]},
							MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
								AllTrue[Last[entry], Function[arguments, Replace[arguments, {parts___} :> With[{value = function[parts]},
									If[ BooleanQ[value],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts]], environment]]] === If[value, "true", "false"],
										First[NormalForm[TypeTheoryTerm[DecideProposition[function[parts] == value], environment]]] === "true"
									]
								]]]]
							]
						]]],
						{
							{oddJacobiOf, {{0, 1}, {2, 3}, {5, 6}, {7, 10}}},
							{perfectPowerQ, {{1}, {7}, {8}, {12}, {36}}},
							{exponentsLCMOf, {{1}, {12}, {72}}},
							{mersenneNumberOf, {{0}, {1}, {5}}},
							{mersennePrimeQ, {{1}, {2}, {7}, {11}}},
							{lahOf, {{1}, {2}, {5}}},
							{lahBinomialOf, {{1}, {4}}},
							{roundTablesOf, {{3}, {6}}}
						}
					],
					FreeQ[TypeTheoryFormalize[mersenneNumberOf, numbers], "integerSubtraction"]
				]
			]
		}
	],
	{{True}, {True}, {True}, True | {True, True, True, True, True, True, True, True, True}},
	SameTest -> MatchQ,
	TestID -> "NextPrime-StirlingS1-and-JacobiSymbol-are-Wolfram-s-and-perfect-powers-Mersenne-and-Lah-numbers-read-as-them"
]

(* PrimePowerQ[n] decides Wolfram's value at every natural number, false at 0 and 1, and a function that calls it, as
   the exponential of Mangoldt's function by If[PrimePowerQ[n], FactorInteger[n][[1, 1]], 1], reads and computes as
   Wolfram's *)
VerificationTest[
	Block[{mangoldtExponential},
		mangoldtExponential[n_Integer?Positive] := If[PrimePowerQ[n], FactorInteger[n][[1, 1]], 1];
		{
			Table[With[{n = n}, decidedValue[PrimePowerQ[n]]], {n, {0, 1, 2, 4, 6, 8, 12, 25, 27, 30}}] === Map[PrimePowerQ, {0, 1, 2, 4, 6, 8, 12, 25, 27, 30}],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				With[{read = TypeTheoryFormalize[mangoldtExponential, numbers]},
					MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
						AllTrue[{1, 4, 6, 9}, Function[argument, With[{value = mangoldtExponential[argument]},
							First[NormalForm[TypeTheoryTerm[DecideProposition[mangoldtExponential[argument] == value], environment]]] === "true"
						]]]
					]
				]
			]
		}
	],
	{True, True},
	TestID -> "PrimePowerQ-is-Wolfram-s-and-a-call-reads-as-it"
]

(* IntegerExponent[n, b] decides Wolfram's value at every positive n and base b of at least 2, and a function that takes
   it of a positive expression and a literal base reads as a call of it and computes as Wolfram's; of a natural number,
   whose Wolfram's is Infinity at 0, or of a base that may be 1, where Wolfram's does not evaluate, it stays an axiom *)
VerificationTest[
	Block[{twosOfPositive, zerosOfDouble, twosOfNaturalNumber, exponentInBase},
		twosOfPositive[n_Integer?Positive] := IntegerExponent[n, 2];
		zerosOfDouble[n_Integer?Positive] := IntegerExponent[2 n];
		twosOfNaturalNumber[n_Integer?NonNegative] := IntegerExponent[n, 2];
		exponentInBase[n_Integer?Positive, b_Integer?Positive] := IntegerExponent[n, b];
		{
			Union[Flatten[Table[With[{n = n, b = b, value = IntegerExponent[n, b]}, decidedValue[IntegerExponent[n, b] == value]], {n, {1, 2, 12, 40, 81, 1000, 1024}}, {b, {2, 3, 10}}]]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				{
					Map[
						Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
							MatchQ[Last[read], _TypeTheoryDefinition] && ! FreeQ[read, IntegerExponent] && With[{environment = TypeTheoryEnvironment[numbers, read]},
								AllTrue[{1, 8, 12, 96, 500}, Function[argument, With[{value = symbol[argument]},
									First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
								]]]
							]
						]],
						{twosOfPositive, zerosOfDouble}
					],
					Map[Function[symbol, MatchQ[Last[TypeTheoryFormalize[symbol, numbers]], _TypeTheoryAxiom]], {twosOfNaturalNumber, exponentInBase}]
				}
			]
		}
	],
	{{True}, True | {{True, True}, {True, True}}},
	SameTest -> MatchQ,
	TestID -> "IntegerExponent-is-Wolfram-s-and-a-call-of-a-positive-number-reads-as-it"
]

(* IntegerLength[n, b] decides Wolfram's number of digits at every natural n and base b of at least 2, 0 at 0, and a
   function that takes it of a natural number reads as a call of it and computes as Wolfram's, inside a loop's body too:
   the sum of the digits to the power of their number, whose fixed points, as 153, 370 and 1634, are the Armstrong
   numbers; of an integer, whose sign Wolfram's ignores, it is the meaning for integers *)
VerificationTest[
	Block[{decimalLength, binaryLength, armstrongTotal, armstrongQ, integerLength},
		decimalLength[n_Integer?NonNegative] := IntegerLength[n];
		binaryLength[n_Integer?NonNegative] := IntegerLength[n, 2];
		armstrongTotal[n_Integer?Positive] := Total[IntegerDigits[n]^IntegerLength[n]];
		armstrongQ[n_Integer?Positive] := Total[IntegerDigits[n]^IntegerLength[n]] == n;
		integerLength[x_Integer] := IntegerLength[x];
		{
			Union[Flatten[Table[With[{n = n, b = b, value = IntegerLength[n, b]}, decidedValue[IntegerLength[n, b] == value]], {n, {0, 1, 2, 9, 10, 99, 100, 1023, 1024}}, {b, {2, 3, 10}}]]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				{
					Map[
						Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
							MatchQ[Last[read], _TypeTheoryDefinition] && ! FreeQ[read, IntegerLength] && With[{environment = TypeTheoryEnvironment[numbers, read]},
								AllTrue[{1, 9, 10, 153, 370, 371, 1634}, Function[argument, With[{value = symbol[argument]},
									If[ BooleanQ[value],
										First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument]], environment]]] === If[value, "true", "false"],
										First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
									]
								]]]
							]
						]],
						{decimalLength, binaryLength, armstrongTotal, armstrongQ}
					],
					With[{read = TypeTheoryFormalize[integerLength, numbers]},
						MatchQ[Last[read], _TypeTheoryDefinition] &&
							First[NormalForm[TypeTheoryTerm[DecideProposition[integerLength[-123] == 3], TypeTheoryEnvironment[numbers, read]]]] === "true"
					]
				}
			]
		}
	],
	{{True}, True | {{True, True, True, True}, True}},
	SameTest -> MatchQ,
	TestID -> "IntegerLength-is-Wolfram-s-and-a-call-of-a-natural-number-reads-as-it"
]

(* StirlingS2[n, k] and BellB[n] decide Wolfram's numbers of the partitions of n things into k blocks and in all at
   every pair of natural numbers, 0 above n, and CarmichaelLambda[n] Wolfram's exponent of the units modulo n at every
   natural number, 0 at 0; functions that call them read and compute as Wolfram's *)
VerificationTest[
	Block[{setPartitionsOf, partitionsInThreeBlocks, unitExponent},
		setPartitionsOf[n_Integer?NonNegative] := BellB[n];
		partitionsInThreeBlocks[n_Integer?NonNegative] := StirlingS2[n, 3];
		unitExponent[n_Integer?Positive] := CarmichaelLambda[n];
		{
			Union[Flatten[{
				Table[With[{n = n, k = k, value = StirlingS2[n, k]}, decidedValue[StirlingS2[n, k] == value]], {n, 0, 6}, {k, 0, 7}],
				Table[With[{n = n, value = BellB[n]}, decidedValue[BellB[n] == value]], {n, 0, 7}],
				Table[With[{n = n, value = CarmichaelLambda[n]}, decidedValue[CarmichaelLambda[n] == value]], {n, {0, 1, 2, 8, 9, 15, 16, 24, 35}}]
			}]],
			If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
				True,
				Map[
					Function[symbol, With[{read = TypeTheoryFormalize[symbol, numbers]},
						MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
							AllTrue[{1, 4, 6}, Function[argument, With[{value = symbol[argument]},
								First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[argument] == value], environment]]] === "true"
							]]]
						]
					]],
					{setPartitionsOf, partitionsInThreeBlocks, unitExponent}
				]
			]
		}
	],
	{{True}, True | {True, True, True}},
	SameTest -> MatchQ,
	TestID -> "StirlingS2-BellB-and-CarmichaelLambda-are-Wolfram-s-and-calls-read-as-them"
]

(* "integerSquareRoot"[n] decides Floor[Sqrt[n]], 0 at 0, and its neighbours at the squares *)
VerificationTest[
	Union[Table[With[{n = n, value = Floor[Sqrt[n]]}, decidedValue["integerSquareRoot"[n] == value]], {n, {0, 1, 2, 3, 4, 15, 16, 17, 99, 100, 2026, 10000}}]],
	{True},
	TestID -> "The-integer-square-root-is-the-floor-of-the-square-root"
]

(* Compare closed instances of a formalized definition with the original Wolfram function. *)
formalizedValuesAgreeQ::usage = "formalizedValuesAgreeQ[symbol, inputs] tests whether symbol formalizes to a definition that agrees with Wolfram on the given argument lists."

formalizedValuesAgreeQ[symbol_Symbol, inputs_List] := With[{read = TypeTheoryFormalize[symbol, numbers]},
	MatchQ[Last[read], _TypeTheoryDefinition] && With[{environment = TypeTheoryEnvironment[numbers, read]},
		AllTrue[inputs, Function[arguments, With[{value = symbol @@ arguments},
			Replace[arguments, {parts___} :> If[ BooleanQ[value],
				First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[parts]], environment]]] === If[value, "true", "false"],
				First[NormalForm[TypeTheoryTerm[DecideProposition[symbol[parts] == value], environment]]] === "true"
			]]
		]]]
	]
]

VerificationTest[
	And[
		AllTrue[{1, 2, 4, 8, 12, 16}, Function[argument, With[{n = argument, value = LiouvilleLambda[argument]}, decidedValue[LiouvilleLambda[n] == value]]]],
		And @@ Flatten[Table[With[{n = n, degree = degree, value = Floor[n^(1/degree)]}, decidedValue["integerRoot"[n, degree] == value]],
			{n, {0, 1, 8, 26, 27, 28, 243, 244, 4095, 4096}}, {degree, {1, 2, 3, 5}}]],
		And @@ Flatten[Table[With[{n = n, base = base, digit = digit, value = DigitCount[n, base, digit]}, decidedValue[DigitCount[n, base, digit] == value]],
			{n, {0, 1, 10, 101}}, {base, {2, 3, 10}}, {digit, {0, 1}}]]
	],
	True,
	TestID -> "Liouville-values-integer-roots-and-counts-of-digits-compute"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{liouvilleSum, liouvilleAtZero, cubeRoot, fifthRoot, onesUpTo, nonzeroDigitProduct},
			liouvilleSum[n_Integer?Positive] := Sum[LiouvilleLambda[k], {k, 1, n}];
			liouvilleAtZero[n_Integer?NonNegative] := LiouvilleLambda[n];
			cubeRoot[n_Integer?NonNegative] := Floor[n^(1/3)];
			fifthRoot[n_Integer?NonNegative] := Floor[n^(1/5)];
			onesUpTo[n_Integer?NonNegative] := Sum[DigitCount[k, 2, 1], {k, 0, n}];
			nonzeroDigitProduct[n_Integer?NonNegative] := Times @@ DeleteCases[IntegerDigits[n], 0];
			And[
				formalizedValuesAgreeQ[liouvilleSum, {{1}, {2}, {6}, {12}}],
				MatchQ[Last[TypeTheoryFormalize[liouvilleAtZero, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[cubeRoot, {{0}, {1}, {7}, {8}, {26}, {27}, {28}}],
				formalizedValuesAgreeQ[fifthRoot, {{31}, {32}, {33}}],
				formalizedValuesAgreeQ[onesUpTo, {{0}, {1}, {2}, {7}, {10}}],
				formalizedValuesAgreeQ[nonzeroDigitProduct, {{0}, {1}, {10}, {203}, {2050}}]
			]
		]
	],
	True,
	TestID -> "Liouville-sums-floor-of-exact-roots-and-digit-operations-read-on-their-domains"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{divisorCofactorSum, factorExponentsAllOneQ, factorExponentsAnyTwoQ, factorExponentsNoneTwoQ, factorExponentProduct, highlyCompositeQ},
			divisorCofactorSum[n_Integer?Positive] := DivisorSum[n, MoebiusMu[#]^2 n/# &];
			factorExponentsAllOneQ[n_Integer?Positive] := AllTrue[Last /@ FactorInteger[n], # == 1 &];
			factorExponentsAnyTwoQ[n_Integer?Positive] := AnyTrue[FactorInteger[n][[All, 2]], # == 2 &];
			factorExponentsNoneTwoQ[n_Integer?Positive] := NoneTrue[FactorInteger[n][[All, 2]], # == 2 &];
			factorExponentProduct[n_Integer?Positive] := Times @@ (Last /@ FactorInteger[n] + 1);
			highlyCompositeQ[n_Integer?Positive] := AllTrue[Range[n - 1], DivisorSigma[0, #] < DivisorSigma[0, n] &];
			AllTrue[
				{divisorCofactorSum, factorExponentsAllOneQ, factorExponentsAnyTwoQ, factorExponentsNoneTwoQ, factorExponentProduct, highlyCompositeQ},
				Function[symbol, formalizedValuesAgreeQ[symbol, {{1}, {2}, {6}, {12}, {19}}]]
			]
		]
	],
	True,
	TestID -> "Divisor-cofactors-factorization-quantifiers-and-shifted-exponents-read"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{josephusSurvivor},
			josephusSurvivor[1, k_Integer?Positive] := 0;
			josephusSurvivor[n_Integer /; n > 1, k_Integer?Positive] := Mod[josephusSurvivor[n - 1, k] + k, n];
			formalizedValuesAgreeQ[josephusSurvivor, {{1, 3}, {2, 3}, {7, 3}, {10, 2}, {5, 1}}]
		]
	],
	True,
	TestID -> "A-predecessor-recursion-with-a-positive-base-reads-on-its-subtype"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{catalanByConvolution, outOfRangeRecursion, rotationOrbits, primitiveRootCriterion},
			catalanByConvolution[0] := 1;
			catalanByConvolution[n_Integer?Positive] := Sum[catalanByConvolution[k] catalanByConvolution[n - 1 - k], {k, 0, n - 1}];
			outOfRangeRecursion[0] := 1;
			outOfRangeRecursion[n_Integer?Positive] := Sum[outOfRangeRecursion[k], {k, 0, n}];
			rotationOrbits[n_Integer?Positive, a_Integer?Positive] := Sum[EulerPhi[d] a^(n/d), {d, Divisors[n]}]/n;
			primitiveRootCriterion[g_Integer?Positive, p_Integer /; p > 2] := AllTrue[FactorInteger[p - 1][[All, 1]], PowerMod[g, (p - 1)/#, p] != 1 &];
			And[
				formalizedValuesAgreeQ[catalanByConvolution, {{0}, {1}, {2}, {4}, {6}}],
				MatchQ[Last[TypeTheoryFormalize[outOfRangeRecursion, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[rotationOrbits, {{1, 2}, {2, 1}, {5, 2}, {6, 3}}],
				formalizedValuesAgreeQ[primitiveRootCriterion, {{2, 5}, {2, 7}, {3, 7}, {5, 23}}]
			]
		]
	],
	True,
	TestID -> "Earlier-recursive-values-rotation-orbits-and-prime-factors-of-a-positive-difference-read"
]

VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{factorPrimes, factorExponents, roughByFactorsQ, powerfulByFactorsQ, radicalByFactors, exponentTotal},
			factorPrimes[1] := {};
			factorPrimes[n_Integer?Positive] := FactorInteger[n][[All, 1]];
			factorExponents[1] := {};
			factorExponents[n_Integer?Positive] := FactorInteger[n][[All, 2]];
			roughByFactorsQ[n_Integer?Positive] := AllTrue[factorPrimes[n], # >= 2 &];
			powerfulByFactorsQ[n_Integer?Positive] := AllTrue[factorExponents[n], # >= 2 &];
			radicalByFactors[n_Integer?Positive] := Times @@ factorPrimes[n];
			exponentTotal[n_Integer?Positive] := Total[factorExponents[n]];
			AllTrue[
				{roughByFactorsQ, powerfulByFactorsQ, radicalByFactors, exponentTotal},
				Function[symbol, formalizedValuesAgreeQ[symbol, {{1}, {2}, {8}, {12}}]]
			]
		]
	],
	True,
	TestID -> "Factor-projection-helpers-keep-the-empty-list-at-one"
]

(* GCD divides both its arguments and every common divisor divides it, theorems with the divisibility of natural numbers
   they rest on; the prover proves both from them, and a product's divisibility by GCD through a multiple *)
VerificationTest[
	{
		Map[
			Function[proof, proof["Goals"]],
			{
				TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[a, GCD[a, b]]], numbers, {"Exact"["gcdDividesFirst"]}],
				TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[b, GCD[a, b]]], numbers, {"Exact"["gcdDividesSecond"]}],
				TypeTheoryProof[
					ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Implies[Divisible[a, d], Implies[Divisible[b, d], Divisible[GCD[a, b], d]]]],
					numbers,
					{"Exact"["gcdGreatest"]}
				],
				TypeTheoryProof[
					ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[Divisible[x + y, m], Implies[Divisible[x, m], Divisible[y, m]]]],
					numbers,
					{"Exact"["divisibleCancellation"]}
				]
			}
		],
		Map[
			Function[statement, TypeTheoryDetermine[statement, numbers, TimeConstraint -> 30, ProgressReporting -> False]["Status"], HoldFirst],
			Unevaluated[{
				ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[a, GCD[a, b]]],
				ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Implies[Divisible[a, d] && Divisible[b, d], Divisible[GCD[a, b], d]]],
				ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Divisible[a b, GCD[a, b]]]
			}]
		]
	},
	{ConstantArray[{}, 4], {"Proved", "Proved", "Proved"}},
	TestID -> "GCD-divides-its-arguments-and-every-common-divisor-divides-it"
]

(* whether a number is prime is decided by its divisors below its square root, as PrimeQ computes it: "primeDecidable"
   is an instance, whose computation proves a prime prime and proves nothing of a composite, and
   "boundedForAllDecidable", the decision of a statement about every number below a bound it uses, is one any
   decidable property has *)
VerificationTest[
	{
		Table[With[{p = p}, decidedValue[PrimeQ[p]]], {p, 0, 30}] === Table[PrimeQ[p], {p, 0, 30}],
		{decidedValue[PrimeQ[97]], decidedValue[PrimeQ[91]], decidedValue[PrimeQ[7919]], decidedValue[PrimeQ[7917]]},
		FailureQ[TypeTheoryEnvironment[numbers, {TypeTheoryTheorem["primality", PrimeQ[97], Construct["decideSoundness", PrimeQ[97], "primeDecidable"[97], "equalityReflexivity"["true"]]]}]],
		FailureQ[TypeTheoryEnvironment[numbers, {TypeTheoryTheorem["forgedPrimality", PrimeQ[91], Construct["decideSoundness", PrimeQ[91], "primeDecidable"[91], "equalityReflexivity"["true"]]]}]],
		Map[
			Function[bound, First[NormalForm[TypeTheoryTerm[
				Construct[
					DecideProposition,
					ForAll[{Typed[k, NonNegativeIntegers]}, Implies[k < bound, k k < 40]],
					"boundedForAllDecidable"[Function[{Typed[k, NonNegativeIntegers]}, k k < 40], Function[{Typed[k, NonNegativeIntegers]}, "lessEqualDecidable"[k k + 1, 40]], bound]
				],
				numbers
			]]]],
			{0, 7, 8}
		]
	},
	{True, {True, False, True, False}, False, True, {"true", "true", "false"}},
	TestID -> "Primality-of-closed-instances-is-decided-by-the-divisors-below-the-square-root"
]

(* that every or some number k with l <= k <= m has a property is decided where the property is at each number:
   "rangeForAllDecidable" and "rangeExistsDecidable" are instances, which take the decision of the property under the
   binder of k, so that a statement over a range inside the property of another is decided too, as whether n is a sum
   of two squares; a property with no decision gives none *)
VerificationTest[
	{
		decidedValue[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[0 <= k && k <= 3, k <= 5]]],
		decidedValue[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[2 <= k && k <= 6, k <= 5]]],
		decidedValue[Exists[{Typed[k, NonNegativeIntegers]}, 2 <= k && k <= 6 && k k == 16]],
		decidedValue[Exists[{Typed[k, NonNegativeIntegers]}, 2 <= k && k <= 6 && k k == 17]],
		decidedValue[ForAll[{Typed[d, NonNegativeIntegers]}, Implies[2 <= d && d <= 12, ! Divisible[13, d]]]],
		decidedValue[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[2 <= k && k <= 7, PrimeQ[k]]]],
		Table[
			With[{n = n}, decidedValue[Exists[{Typed[a, NonNegativeIntegers]}, 0 <= a && a <= n && Exists[{Typed[b, NonNegativeIntegers]}, a <= b && b <= n && a^2 + b^2 == n]]]],
			{n, 0, 10}
		],
		First @ TypeTheoryType[TypeTheoryTerm[DecideProposition[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[0 <= k && k <= 3, Exists[{Typed[j, NonNegativeIntegers]}, j k == 7]]]], numbers]]
	},
	{True, False, True, False, True, False, {True, True, True, False, True, True, False, False, True, True, True}, "NoInstance"},
	TestID -> "Statements-over-a-range-are-decided-where-their-property-is"
]

(* the integers between two integers are decided too, "integerRangeForAllDecidable" and "integerRangeExistsDecidable",
   and each range by the natural numbers up to its width, so that an empty range makes a ForAll true and an Exists
   false, and a range near 10^6 takes four steps, not a million *)
VerificationTest[
	{
		decidedValue[ForAll[{Typed[d, Integers]}, Implies[2 <= d && d <= 6, Mod[13, d] != 0]]],
		decidedValue[ForAll[{Typed[d, Integers]}, Implies[2 <= d && d <= 6, Mod[12, d] != 0]]],
		decidedValue[Exists[{Typed[x, Integers]}, -3 <= x && x <= 3 && x x == 4]],
		decidedValue[Exists[{Typed[x, Integers]}, -3 <= x && x <= 3 && x x == 5]],
		decidedValue[ForAll[{Typed[d, Integers]}, Implies[5 <= d && d <= 2, d == 0]]],
		decidedValue[Exists[{Typed[d, Integers]}, 5 <= d && d <= 2 && d == d]],
		decidedValue[ForAll[{Typed[k, NonNegativeIntegers]}, Implies[5 <= k && k <= 2, k == 0]]],
		decidedValue[Exists[{Typed[k, NonNegativeIntegers]}, 5 <= k && k <= 2 && k == k]],
		TimeConstrained[decidedValue[Exists[{Typed[k, NonNegativeIntegers]}, 1000000 <= k && k <= 1000003 && k == 1000002]], 60, $TimedOut],
		TimeConstrained[decidedValue[ForAll[{Typed[d, Integers]}, Implies[1000000 <= d && d <= 1000003, d != 999999]]], 60, $TimedOut]
	},
	{True, False, True, False, True, False, True, False, True, True},
	TestID -> "Statements-over-a-range-of-integers-and-far-ranges-are-decided-by-the-width"
]

(* more functions of number theory by their Wolfram Language names, each Wolfram's wherever Wolfram's has a value:
   CoprimeQ of natural numbers and of integers, MersennePrimeExponentQ, PrimitiveRoot[n] and PrimitiveRoot[n, k],
   NumberDigit, IntegerReverse in its three forms, PolygonalNumber in its two, RamanujanTau, BitNot, BitShiftLeft and
   BitShiftRight in their two forms, BitGet, BitSet, BitClear, ThueMorse, RudinShapiro, NextPrime[n, k] and BellB[n, x];
   PrimitiveRoot is 0 where Wolfram's stays unevaluated *)
VerificationTest[
	Select[
		{
			HoldComplete[CoprimeQ[0, 1]], HoldComplete[CoprimeQ[0, 0]], HoldComplete[CoprimeQ[1, 1]], HoldComplete[CoprimeQ[6, 35]],
			HoldComplete[CoprimeQ[6, 15]], HoldComplete[CoprimeQ[-3, 6]], HoldComplete[CoprimeQ[-3, 4]], HoldComplete[CoprimeQ[0, -1]],
			HoldComplete[MersennePrimeExponentQ[0]], HoldComplete[MersennePrimeExponentQ[1]], HoldComplete[MersennePrimeExponentQ[2]],
			HoldComplete[MersennePrimeExponentQ[5]], HoldComplete[MersennePrimeExponentQ[11]], HoldComplete[MersennePrimeExponentQ[13]],
			HoldComplete[PrimitiveRoot[2]], HoldComplete[PrimitiveRoot[4]], HoldComplete[PrimitiveRoot[6]], HoldComplete[PrimitiveRoot[7]],
			HoldComplete[PrimitiveRoot[9]], HoldComplete[PrimitiveRoot[10]], HoldComplete[PrimitiveRoot[14]], HoldComplete[PrimitiveRoot[18]],
			HoldComplete[PrimitiveRoot[25]], HoldComplete[PrimitiveRoot[50]],
			HoldComplete[PrimitiveRoot[50, 1]], HoldComplete[PrimitiveRoot[9, 3]], HoldComplete[PrimitiveRoot[25, 4]], HoldComplete[PrimitiveRoot[7, 4]],
			HoldComplete[PrimitiveRoot[2, 1]], HoldComplete[PrimitiveRoot[4, 1]],
			HoldComplete[NumberDigit[1234, 0]], HoldComplete[NumberDigit[1234, 2]], HoldComplete[NumberDigit[1234, 5]], HoldComplete[NumberDigit[0, 0]],
			HoldComplete[NumberDigit[255, 3, 2]], HoldComplete[NumberDigit[255, 8, 2]],
			HoldComplete[IntegerReverse[1230]], HoldComplete[IntegerReverse[0]], HoldComplete[IntegerReverse[6, 2]], HoldComplete[IntegerReverse[123, 10, 5]],
			HoldComplete[IntegerReverse[123, 10, 2]],
			HoldComplete[PolygonalNumber[0]], HoldComplete[PolygonalNumber[4]], HoldComplete[PolygonalNumber[-3]], HoldComplete[PolygonalNumber[5, 3]],
			HoldComplete[PolygonalNumber[0, 3]], HoldComplete[PolygonalNumber[-1, 4]], HoldComplete[PolygonalNumber[3, -2]],
			HoldComplete[RamanujanTau[0]], HoldComplete[RamanujanTau[1]], HoldComplete[RamanujanTau[2]], HoldComplete[RamanujanTau[3]],
			HoldComplete[RamanujanTau[5]], HoldComplete[RamanujanTau[6]],
			HoldComplete[BitNot[0]], HoldComplete[BitNot[5]], HoldComplete[BitNot[-6]],
			HoldComplete[BitShiftLeft[5]], HoldComplete[BitShiftLeft[5, 3]], HoldComplete[BitShiftRight[5]], HoldComplete[BitShiftRight[5, 2]],
			HoldComplete[BitShiftRight[5, 10]], HoldComplete[BitGet[5, 0]], HoldComplete[BitGet[5, 1]], HoldComplete[BitGet[5, 10]],
			HoldComplete[BitSet[5, 1]], HoldComplete[BitSet[5, 0]], HoldComplete[BitClear[5, 0]], HoldComplete[BitClear[5, 1]],
			HoldComplete[ThueMorse[0]], HoldComplete[ThueMorse[7]], HoldComplete[ThueMorse[11]], HoldComplete[ThueMorse[16]],
			HoldComplete[RudinShapiro[0]], HoldComplete[RudinShapiro[3]], HoldComplete[RudinShapiro[7]], HoldComplete[RudinShapiro[11]],
			HoldComplete[RudinShapiro[14]], HoldComplete[RudinShapiro[15]],
			HoldComplete[NextPrime[10, 1]], HoldComplete[NextPrime[10, 2]], HoldComplete[NextPrime[0, 1]], HoldComplete[NextPrime[1, 3]],
			HoldComplete[BellB[3, 2]], HoldComplete[BellB[4, 1]], HoldComplete[BellB[0, 0]], HoldComplete[BellB[3, 0]]
		},
		Function[call, Replace[call, HoldComplete[expression_] :> With[{value = ReleaseHold[call]},
			If[BooleanQ[value], decidedValue[expression] =!= value, decidedValue[expression == value] =!= True]
		]]]
	],
	{},
	TestID -> "More-number-theory-functions-compute-as-Wolfram-s"
]

VerificationTest[
	Map[Function[n, decidedValue[PrimitiveRoot[n] == 0]], {0, 1, 8, 12, 15}],
	{True, True, True, True, True},
	TestID -> "PrimitiveRoot-is-0-where-there-is-none"
]

VerificationTest[
	Map[
		Function[term, ToString[term, OutputForm]],
		{
			TypeTheoryTerm[CoprimeQ[-3, 4], numbers], TypeTheoryTerm[PrimitiveRoot[50, 1], numbers], TypeTheoryTerm[NextPrime[10, 2], numbers],
			TypeTheoryTerm[NumberDigit[255, 3, 2], numbers], TypeTheoryTerm[IntegerReverse[6, 2], numbers], TypeTheoryTerm[IntegerReverse[123, 10, 5], numbers],
			TypeTheoryTerm[PolygonalNumber[5, 3], numbers], TypeTheoryTerm[BitShiftLeft[5], numbers], TypeTheoryTerm[BitShiftRight[5], numbers],
			TypeTheoryTerm[BellB[3, 2], numbers]
		}
	],
	{
		"CoprimeQ[-3, 4]", "PrimitiveRoot[50, 1]", "NextPrime[10, 2]", "NumberDigit[255, 3, 2]", "IntegerReverse[6, 2]", "IntegerReverse[123, 10, 5]",
		"PolygonalNumber[5, 3]", "BitShiftLeft[5]", "BitShiftRight[5]", "BellB[3, 2]"
	},
	TestID -> "Forms-of-other-arities-show-as-the-functions"
]

(* TypeTheoryFormalize reads the new functions where Wolfram's has a value: PrimitiveRoot of a literal, NextPrime[n, k] of
   a positive k, IntegerReverse and NumberDigit of a base of at least 2; elsewhere it gives an axiom *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[{rootOfFifty, rootOfAny, primeAfter, primeAfterAny, binaryReverse, reverseInAnyBase, coprimeCount, tauSum, thueMorseSum, rudinShapiroSum},
			rootOfFifty[n_Integer?NonNegative] := n + PrimitiveRoot[50];
			rootOfAny[n_Integer?Positive] := PrimitiveRoot[n];
			primeAfter[n_Integer?NonNegative] := NextPrime[n, 2];
			primeAfterAny[n_Integer?NonNegative, k_Integer?NonNegative] := NextPrime[n, k];
			binaryReverse[n_Integer?NonNegative] := IntegerReverse[n, 2];
			reverseInAnyBase[n_Integer?NonNegative, b_Integer?NonNegative] := IntegerReverse[n, b];
			coprimeCount[n_Integer?Positive] := Count[Range[n], k_ /; CoprimeQ[k, n]];
			tauSum[n_Integer?NonNegative] := Sum[RamanujanTau[k], {k, 1, n}];
			thueMorseSum[n_Integer?NonNegative] := Sum[ThueMorse[k], {k, 0, n}];
			rudinShapiroSum[n_Integer?NonNegative] := Sum[RudinShapiro[k], {k, 0, n}];
			{
				formalizedValuesAgreeQ[rootOfFifty, {{0}, {3}}],
				MatchQ[Last[TypeTheoryFormalize[rootOfAny, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[primeAfter, {{0}, {10}, {13}}],
				MatchQ[Last[TypeTheoryFormalize[primeAfterAny, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[binaryReverse, {{0}, {6}, {13}}],
				MatchQ[Last[TypeTheoryFormalize[reverseInAnyBase, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[coprimeCount, {{1}, {6}, {10}}],
				formalizedValuesAgreeQ[tauSum, {{0}, {1}, {3}}],
				formalizedValuesAgreeQ[thueMorseSum, {{0}, {5}, {12}}],
				formalizedValuesAgreeQ[rudinShapiroSum, {{0}, {5}, {12}}]
			}
		]
	],
	True | ConstantArray[True, 10],
	SameTest -> MatchQ,
	TestID -> "More-number-theory-functions-read-where-Wolfram-s-has-a-value"
]

(* the functions of number theory whose values are lists, each Wolfram's wherever Wolfram's has a value, compared as the
   expressions their normal forms are: IntegerDigits in its three forms, FromDigits in its two, the counts of each digit
   DigitCount[n] and DigitCount[n, b], Divisors, DivisorSum, FactorInteger, QuotientRemainder, PrimitiveRootList,
   IntegerPartitions[n] and IntegerPartitions[n, k], PowersRepresentations and FrobeniusSolve *)
VerificationTest[
	Select[
		{
			HoldComplete[IntegerDigits[0]], HoldComplete[IntegerDigits[1230]], HoldComplete[IntegerDigits[6, 2]], HoldComplete[IntegerDigits[0, 2]],
			HoldComplete[IntegerDigits[123, 10, 5]], HoldComplete[IntegerDigits[123, 10, 2]], HoldComplete[IntegerDigits[5, 10, 0]],
			HoldComplete[FromDigits[{}]], HoldComplete[FromDigits[{1, 2, 3}]], HoldComplete[FromDigits[{1, 12}]], HoldComplete[FromDigits[{1, 0, 1}, 2]],
			HoldComplete[FromDigits[{1, 2}, 0]], HoldComplete[DigitCount[1223]], HoldComplete[DigitCount[0]], HoldComplete[DigitCount[5, 2]],
			HoldComplete[DigitCount[10, 3]], HoldComplete[Divisors[1]], HoldComplete[Divisors[12]], HoldComplete[Divisors[7]],
			HoldComplete[DivisorSum[12, Function[{Typed[d, NonNegativeIntegers]}, d]]], HoldComplete[DivisorSum[1, Function[{Typed[d, NonNegativeIntegers]}, d^2]]],
			HoldComplete[FactorInteger[0]], HoldComplete[FactorInteger[1]], HoldComplete[FactorInteger[12]], HoldComplete[FactorInteger[360]],
			HoldComplete[QuotientRemainder[7, 3]], HoldComplete[QuotientRemainder[0, 3]], HoldComplete[QuotientRemainder[-7, 3]],
			HoldComplete[PrimitiveRootList[0]], HoldComplete[PrimitiveRootList[2]], HoldComplete[PrimitiveRootList[4]], HoldComplete[PrimitiveRootList[8]],
			HoldComplete[PrimitiveRootList[18]], HoldComplete[IntegerPartitions[0]], HoldComplete[IntegerPartitions[1]], HoldComplete[IntegerPartitions[5]],
			HoldComplete[IntegerPartitions[5, 2]], HoldComplete[IntegerPartitions[0, 2]], HoldComplete[IntegerPartitions[5, 0]],
			HoldComplete[PowersRepresentations[25, 2, 2]], HoldComplete[PowersRepresentations[0, 2, 2]], HoldComplete[PowersRepresentations[50, 2, 2]],
			HoldComplete[PowersRepresentations[9, 3, 2]], HoldComplete[PowersRepresentations[5, 1, 2]], HoldComplete[PowersRepresentations[0, 0, 2]],
			HoldComplete[PowersRepresentations[4, 2, 1]], HoldComplete[FrobeniusSolve[{2, 3}, 12]], HoldComplete[FrobeniusSolve[{2, 3}, 1]],
			HoldComplete[FrobeniusSolve[{1, 2, 3}, 4]], HoldComplete[FrobeniusSolve[{2, 3}, 0]], HoldComplete[FrobeniusSolve[{3}, 6]]
		},
		Function[call, Replace[call, HoldComplete[expression_] :>
			TypeTheoryExpression[NormalForm[TypeTheoryTerm[expression, numbers]]] =!= ReleaseHold[call /. Typed[variable_Symbol, _] :> variable]
		]]
	],
	{},
	TestID -> "List-valued-number-theory-functions-compute-as-Wolfram-s"
]

(* EulerE and DivisorSum of a function with integer values, as MoebiusMu, take integer values *)
VerificationTest[
	{
		Table[With[{n = n, value = EulerE[n]}, decidedValue[EulerE[n] == value]], {n, 0, 12}],
		decidedValue[DivisorSum[12, MoebiusMu] == 0],
		decidedValue[DivisorSum[1, MoebiusMu] == 1]
	},
	{ConstantArray[True, 13], True, True},
	TestID -> "EulerE-and-integer-divisor-sums-compute-as-Wolfram-s"
]

VerificationTest[
	Map[
		Function[term, ToString[term, OutputForm]],
		{
			TypeTheoryTerm[IntegerDigits[6, 2], numbers], TypeTheoryTerm[IntegerDigits[123, 10, 5], numbers], TypeTheoryTerm[FromDigits[{1, 0, 1}, 2], numbers],
			TypeTheoryTerm[DigitCount[1223], numbers], TypeTheoryTerm[DigitCount[5, 2], numbers], TypeTheoryTerm[DivisorSum[12, MoebiusMu], numbers],
			TypeTheoryTerm[QuotientRemainder[-7, 3], numbers], TypeTheoryTerm[IntegerPartitions[5, 2], numbers]
		}
	],
	{
		"IntegerDigits[6, 2]", "IntegerDigits[123, 10, 5]", "FromDigits[{1, 0, 1}, 2]", "DigitCount[1223]", "DigitCount[5, 2]", "DivisorSum[12, MoebiusMu]",
		"QuotientRemainder[-7, 3]", "IntegerPartitions[5, 2]"
	},
	TestID -> "List-forms-of-other-arities-show-as-the-functions"
]

(* TypeTheoryFormalize reads the functions whose values are lists where Wolfram's has a value, and elsewhere gives an
   axiom: IntegerDigits and DigitCount of a base of at least 2, Divisors of a positive n, QuotientRemainder of a divisor
   other than 0, FrobeniusSolve of positive coefficients and PowersRepresentations of a positive power *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[
			{
				paddedBinary, paddedInAnyBase, binaryDigitKinds, digitKindsInAnyBase, divisorCount, divisorCountOfAny, divisorTotalOfAny, tensSplit,
				splitByAny, coinWays, coinWaysWithZero, squareWays, powerWays, partitionCount, primeFactorCount, eulerOfDouble
			},
			paddedBinary[n_Integer?NonNegative] := FromDigits[IntegerDigits[n, 2, 8]];
			paddedInAnyBase[n_Integer?NonNegative, b_Integer?NonNegative] := FromDigits[IntegerDigits[n, b, 8]];
			binaryDigitKinds[n_Integer?NonNegative] := Length[DigitCount[n, 2]];
			digitKindsInAnyBase[n_Integer?NonNegative, b_Integer?NonNegative] := Length[DigitCount[n, b]];
			divisorCount[n_Integer?Positive] := Length[Reverse[Divisors[n]]];
			divisorCountOfAny[n_Integer?NonNegative] := Length[Reverse[Divisors[n]]];
			divisorTotalOfAny[n_Integer?NonNegative] := DivisorSum[n, # &];
			tensSplit[n_Integer?NonNegative] := FromDigits[QuotientRemainder[n, 10]];
			splitByAny[n_Integer?NonNegative, m_Integer?NonNegative] := FromDigits[QuotientRemainder[n, m]];
			coinWays[n_Integer?NonNegative] := Length[FrobeniusSolve[{2, 3}, n]];
			coinWaysWithZero[n_Integer?NonNegative] := Length[FrobeniusSolve[{0, 3}, n]];
			squareWays[n_Integer?NonNegative] := Length[PowersRepresentations[n, 2, 2]];
			powerWays[n_Integer?NonNegative, p_Integer?NonNegative] := Length[PowersRepresentations[n, 2, p]];
			partitionCount[n_Integer?NonNegative] := Length[IntegerPartitions[n]];
			primeFactorCount[n_Integer?NonNegative] := Length[FactorInteger[n]];
			eulerOfDouble[n_Integer?NonNegative] := EulerE[2 n];
			{
				formalizedValuesAgreeQ[paddedBinary, {{0}, {5}, {300}}],
				MatchQ[Last[TypeTheoryFormalize[paddedInAnyBase, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[binaryDigitKinds, {{0}, {9}}],
				MatchQ[Last[TypeTheoryFormalize[digitKindsInAnyBase, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[divisorCount, {{1}, {12}}],
				MatchQ[Last[TypeTheoryFormalize[divisorCountOfAny, numbers]], _TypeTheoryAxiom],
				MatchQ[Last[TypeTheoryFormalize[divisorTotalOfAny, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[tensSplit, {{0}, {7}, {123}}],
				MatchQ[Last[TypeTheoryFormalize[splitByAny, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[coinWays, {{0}, {1}, {12}}],
				MatchQ[Last[TypeTheoryFormalize[coinWaysWithZero, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[squareWays, {{0}, {25}}],
				MatchQ[Last[TypeTheoryFormalize[powerWays, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[partitionCount, {{0}, {5}}],
				formalizedValuesAgreeQ[primeFactorCount, {{1}, {12}}],
				formalizedValuesAgreeQ[eulerOfDouble, {{0}, {3}}]
			}
		]
	],
	True | ConstantArray[True, 16],
	SameTest -> MatchQ,
	TestID -> "List-valued-functions-read-where-Wolfram-s-has-a-value"
]

(* the functions whose values are rationals, in the environment of the rationals, each Wolfram's wherever Wolfram's value
   is a rational: HarmonicNumber in its two forms, BernoulliB of numbers and of polynomials, FromContinuedFraction,
   FareySequence in its two forms and NumberDecompose of natural numbers and integers; a rational compared by "Decide", a
   list of rationals as the expression its normal form is *)
VerificationTest[
	{
		Select[
			{
				HoldComplete[HarmonicNumber[0]], HoldComplete[HarmonicNumber[1]], HoldComplete[HarmonicNumber[4]], HoldComplete[HarmonicNumber[6]],
				HoldComplete[HarmonicNumber[3, 2]], HoldComplete[HarmonicNumber[4, 0]], HoldComplete[HarmonicNumber[0, 3]],
				HoldComplete[BernoulliB[0]], HoldComplete[BernoulliB[1]], HoldComplete[BernoulliB[2]], HoldComplete[BernoulliB[3]], HoldComplete[BernoulliB[4]],
				HoldComplete[BernoulliB[6]], HoldComplete[BernoulliB[10]], HoldComplete[BernoulliB[2, 1/2]], HoldComplete[BernoulliB[3, 2]],
				HoldComplete[BernoulliB[1, 0]], HoldComplete[FromContinuedFraction[{2, 3}]], HoldComplete[FromContinuedFraction[{0, 2}]],
				HoldComplete[FromContinuedFraction[{5}]], HoldComplete[FromContinuedFraction[{-2, -3}]], HoldComplete[FromContinuedFraction[{3, 1, 1, -1, 1}]],
				HoldComplete[FromContinuedFraction[{1, 2, 2, 2}]], HoldComplete[FareySequence[5, 3]], HoldComplete[FareySequence[5, 1]],
				HoldComplete[FareySequence[5, 11]]
			},
			Function[call, Replace[call, HoldComplete[expression_] :> With[{value = ReleaseHold[call]}, decidedValue[expression == value] =!= True]]]
		],
		Select[
			{
				HoldComplete[FareySequence[1]], HoldComplete[FareySequence[2]], HoldComplete[FareySequence[5]], HoldComplete[NumberDecompose[10, {3, 2, 1}]],
				HoldComplete[NumberDecompose[17, {5, 3}]], HoldComplete[NumberDecompose[0, {2}]], HoldComplete[NumberDecompose[10, {}]],
				HoldComplete[NumberDecompose[10, {4}]], HoldComplete[NumberDecompose[-17, {5, 3}]], HoldComplete[NumberDecompose[-7, {3, 1}]]
			},
			Function[call, Replace[call, HoldComplete[expression_] :> TypeTheoryExpression[NormalForm[TypeTheoryTerm[expression, numbers]]] =!= ReleaseHold[call]]]
		]
	},
	{{}, {}},
	TestID -> "Rational-valued-number-theory-functions-compute-as-Wolfram-s"
]

VerificationTest[
	Map[
		Function[term, ToString[term, OutputForm]],
		{
			TypeTheoryTerm[HarmonicNumber[3, 2], numbers], TypeTheoryTerm[BernoulliB[3, 2], numbers], TypeTheoryTerm[FareySequence[5, 3], numbers],
			TypeTheoryTerm[NumberDecompose[-17, {5, 3}], numbers]
		}
	],
	{"HarmonicNumber[3, 2]", "BernoulliB[3, 2]", "FareySequence[5, 3]", "NumberDecompose[-17, {5, 3}]"},
	TestID -> "Rational-forms-of-other-arities-show-as-the-functions"
]

(* TypeTheoryFormalize reads the functions whose values are rationals where Wolfram's value is a rational, and quotients
   as rationals: FromContinuedFraction of terms after the first known positive, FareySequence of a positive order,
   NumberDecompose of decreasing positive units; elsewhere it gives an axiom *)
VerificationTest[
	If[ ! WolframInstitute`TypeTheory`PackageScope`kernelCompilerInstalledQ[],
		True,
		Block[
			{
				harmonicPlusOne, fareyCount, fareyCountOfAny, convergentOf, convergentOfAny, decomposeCount, decomposeCountWithIncreasingUnits,
				bernoulliOfDouble, halfOf
			},
			harmonicPlusOne[n_Integer?NonNegative] := HarmonicNumber[n] + 1;
			fareyCount[n_Integer?Positive] := Length[FareySequence[n]];
			fareyCountOfAny[n_Integer?NonNegative] := Length[FareySequence[n]];
			convergentOf[n_Integer?NonNegative] := FromContinuedFraction[{n, 2, 3}];
			convergentOfAny[n_Integer?NonNegative, m_Integer?NonNegative] := FromContinuedFraction[{1, n, m}];
			decomposeCount[n_Integer?NonNegative] := Length[NumberDecompose[n, {5, 3}]];
			decomposeCountWithIncreasingUnits[n_Integer?NonNegative] := Length[NumberDecompose[n, {3, 5}]];
			bernoulliOfDouble[n_Integer?NonNegative] := BernoulliB[2 n];
			halfOf[n_Integer?NonNegative] := n/2;
			{
				formalizedValuesAgreeQ[harmonicPlusOne, {{0}, {4}}],
				formalizedValuesAgreeQ[fareyCount, {{1}, {5}}],
				MatchQ[Last[TypeTheoryFormalize[fareyCountOfAny, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[convergentOf, {{0}, {2}}],
				MatchQ[Last[TypeTheoryFormalize[convergentOfAny, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[decomposeCount, {{0}, {17}}],
				MatchQ[Last[TypeTheoryFormalize[decomposeCountWithIncreasingUnits, numbers]], _TypeTheoryAxiom],
				formalizedValuesAgreeQ[bernoulliOfDouble, {{0}, {2}}],
				formalizedValuesAgreeQ[halfOf, {{0}, {3}}]
			}
		]
	],
	True | ConstantArray[True, 9],
	SameTest -> MatchQ,
	TestID -> "Rational-valued-functions-read-where-Wolfram-s-is-a-rational"
]

(* the rounding of rationals, each Wolfram's at every rational: Floor lifted from the integers' quotient of a pair,
   Ceiling, IntegerPart toward 0, FractionalPart, and Round to the nearest integer, a half to the even one; a claim
   Wolfram's value refutes is decided false *)
VerificationTest[
	{
		Select[
			Tuples[{{Floor, Ceiling, IntegerPart, FractionalPart, Round}, {-7/3, -5/2, -3/2, -1/2, -1/3, 0, 1/3, 1/2, 3/2, 5/2, 7/3, 7/2, 4, -4, 22/7}}],
			Apply[Function[{function, rational}, With[{value = function[rational]}, decidedValue[function[Typed[rational, Rationals]] == value] =!= True]]]
		],
		Map[Function[claim, decidedValue[claim]], {Round[Typed[5/2, Rationals]] == 3, Round[Typed[3/2, Rationals]] == 1, Floor[Typed[-1/2, Rationals]] == 0}],
		TypeTheoryExpression[NormalForm[TypeTheoryTerm[{Floor[-7/3], Round[5/2], Ceiling[1/3]}, numbers]]]
	},
	{{}, {False, False, False}, {-3, 2, 1}},
	TestID -> "Rounding-of-rationals-is-Wolfram-s"
]

(* a rational in lowest terms and its continued fraction, each Wolfram's at every rational: Numerator and Denominator
   lifted from a pair over the greatest common divisor of its parts, and ContinuedFraction by Euclid's algorithm on the
   rationals, all its terms or the first n, the terms of a negative rational negated *)
VerificationTest[
	With[{rationals = {-7/3, 6/4, -10/4, 0, 5, -3, 22/7, 355/113, 1/2, -1/2, 100/7}},
		{
			Select[
				Tuples[{{Numerator, Denominator}, rationals}],
				Apply[Function[{function, rational}, With[{value = function[rational]}, decidedValue[function[Typed[rational, Rationals]] == value] =!= True]]]
			],
			Select[rationals, Function[rational, TypeTheoryExpression[NormalForm[TypeTheoryTerm[ContinuedFraction[Typed[rational, Rationals]], numbers]]] =!= ContinuedFraction[rational]]],
			Map[
				Apply[Function[{rational, count}, TypeTheoryExpression[NormalForm[TypeTheoryTerm[ContinuedFraction[Typed[rational, Rationals], count], numbers]]]]],
				{{355/113, 2}, {-7/3, 1}, {22/7, 10}}
			],
			decidedValue[FromContinuedFraction[ContinuedFraction[Typed[355/113, Rationals]]] == 355/113],
			With[{shown = ToString[TypeTheoryTerm[ContinuedFraction[Typed[7/3, Rationals], 2], numbers], OutputForm]},
				StringContainsQ[shown, "ContinuedFraction["] && ! StringContainsQ[shown, "continuedFractionUpTo"]
			]
		}
	],
	{{}, {}, {{3, 7}, {-2}, {3, 7}}, True, True},
	TestID -> "Numerator-Denominator-and-ContinuedFraction-are-Wolfram-s"
]

(* the greedy decomposition of a rational by rational units is Wolfram's, and an integer that the integers' and the
   rationals' decompositions both take is decomposed by the integers', the first of the two *)
VerificationTest[
	{
		Map[
			Apply[Function[{number, units}, TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumberDecompose[number, units], numbers]]] === NumberDecompose[number, units]]],
			{{22/7, {1, 1/10, 1/100}}, {-17/2, {5, 3, 1}}, {1/3, {1/2, 1/4}}, {5, {3/2, 1/2}}}
		],
		TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumberDecompose[-17, {5, 3, 1}], numbers]]],
		TypeTheoryExpression[TypeTheoryType[TypeTheoryTerm[NumberDecompose[-17, {5, 3, 1}], numbers]]]
	},
	{{True, True, True, True}, {-3, 0, -2}, {Rationals}},
	TestID -> "NumberDecompose-of-rationals-is-Wolfram-s"
]

(* the meanings for integers: each Wolfram's at negative arguments, whether by the absolute value, as 0 or {} below 0, or
   by a rule of its own, a value read from its normal form and a proposition decided both ways *)
VerificationTest[
	Select[
		List @@ Map[
			Function[expression, With[{wolfram = expression}, {
				HoldForm[expression],
				If[BooleanQ[wolfram], decidedValue[expression], TypeTheoryExpression[NormalForm[TypeTheoryTerm[expression, numbers]]]] === wolfram
			}], HoldAll],
			Hold[
				LCM[-4, 6], LCM[0, -3], EulerPhi[-12], CarmichaelLambda[-12], PrimeNu[-12], PrimeOmega[-12], MoebiusMu[-6], LiouvilleLambda[-12], ThueMorse[-11],
				DivisorSigma[1, -12], IntegerExponent[-12, 2], IntegerLength[-123, 2], DigitCount[-1223, 10, 2], DigitCount[-1223], DigitCount[-1223, 10],
				NumberDigit[-123, 0], NumberDigit[-123, 1, 2], IntegerReverse[-123], IntegerReverse[-123, 2], IntegerReverse[-123, 10, 5],
				IntegerDigits[-25], IntegerDigits[-25, 2], IntegerDigits[-25, 2, 3], Divisors[-12], PrimitiveRootList[-7],
				SquareFreeQ[-6], SquareFreeQ[-4], PrimePowerQ[-8], PrimePowerQ[-1], CompositeQ[-6], CompositeQ[-7], MersennePrimeExponentQ[-3],
				PrimePi[-5], PartitionsP[-1], PartitionsQ[-1], SquaresR[2, -1], RamanujanTau[-1], IntegerPartitions[-1], IntegerPartitions[-1, 2], PowersRepresentations[-1, 2, 2],
				Fibonacci[-5], Fibonacci[-4], LucasL[-5], LucasL[-4], CatalanNumber[-1], CatalanNumber[-3],
				Binomial[-3, 2], Binomial[5, -1], Binomial[-3, -5], Binomial[-3, -4], Binomial[-1, -1], Binomial[-2, 3], Binomial[-5, -2],
				NextPrime[-5], NextPrime[-2], NextPrime[-1], NextPrime[-10, 3], NextPrime[5, -1], NextPrime[3, -2], NextPrime[-5, -1],
				FactorInteger[-12], FactorInteger[-1], FromDigits[{1, -2}], FromDigits[{1, -2}, 2],
				BitLength[-5], BitLength[-1], BitAnd[-3, 5], BitOr[-3, 5], BitXor[-3, 5], BitAnd[-3, -5], BitOr[-3, -5], BitXor[-3, -5], BitOr[6, -3],
				BitGet[-6, 1], BitGet[-6, 10], BitSet[-6, 0], BitClear[-6, 1], BitShiftLeft[-3, 2], BitShiftRight[-13, 2], BitShiftLeft[-3], BitShiftRight[-3]
			]
		],
		Function[result, Last[result] =!= True]
	],
	{},
	TestID -> "The-meanings-for-integers-are-Wolfram-s"
]

(* the natural meaning stays where the arguments are natural, numerals or variables, and a variable of integers takes the
   meaning for integers, which shows as the function; a natural value of the meaning for integers is coerced where an
   integer is expected, as GCD of integers in a sum of integers *)
VerificationTest[
	{
		TypeTheoryExpression[TypeTheoryType[TypeTheoryTerm[EulerPhi[12], numbers]]],
		TypeTheoryExpression[TypeTheoryType[TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, Binomial[n, 2]], numbers]]],
		TypeTheoryExpression[TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Integers]}, Binomial[x, 2]], numbers]]],
		TypeTheoryExpression[TypeTheoryTerm[Function[{Typed[x, Integers]}, {EulerPhi[x], BitShiftLeft[x]}], numbers]],
		TypeTheoryExpression[TypeTheoryType[TypeTheoryTerm[Function[{Typed[x, Integers]}, x + GCD[x, 4] + EulerPhi[x]], numbers]]],
		TypeTheoryExpression[NormalForm[TypeTheoryTerm[{Fibonacci[-5], EulerPhi[-12]}, numbers]]]
	},
	{NonNegativeIntegers, NonNegativeIntegers -> NonNegativeIntegers, Integers -> Integers, Function[{x}, {EulerPhi[x], BitShiftLeft[x]}], Integers -> Integers, {5, 4}},
	TestID -> "Integer-arguments-take-the-meanings-for-integers"
]

(* the digit sums, the expansions by the powers of the base and their compositions, the flipped bits, the falling
   factorials and hyperfactorials, the multinomial coefficients, the perfect numbers and the counts of abelian groups
   of integer arguments: each
   Wolfram's, a value read from its normal form and a proposition decided both ways *)
VerificationTest[
	Select[
		List @@ Map[
			Function[expression, With[{wolfram = expression}, {
				HoldForm[expression],
				If[BooleanQ[wolfram], decidedValue[expression], TypeTheoryExpression[NormalForm[TypeTheoryTerm[expression, numbers]]]] === wolfram
			}], HoldAll],
			Hold[
				DigitSum[1234], DigitSum[-1234], DigitSum[0], DigitSum[255, 2], DigitSum[-255, 16], DigitSum[123456, 10, 2], DigitSum[123456, 10, -2],
				DigitSum[12, 10, 5], DigitSum[12, 10, -5], DigitSum[0, 10, 3], DigitSum[-123456, 10, 2], DigitSum[123456, 10, 0], DigitSum[1234, 10, -10], DigitSum[6, 2, 1],
				NumberExpand[14379], NumberExpand[-14379], NumberExpand[0], NumberExpand[14379, 2], NumberExpand[255, 16], NumberExpand[-5, 2],
				NumberExpand[14379, 10, 7], NumberExpand[14379, 10, 3], NumberExpand[0, 10, 3], NumberExpand[-14379, 10, 2],
				NumberCompose[{1, 2, 3}, {100, 10, 1}], NumberCompose[{2, 3}, {100, 10, 1}], NumberCompose[{-1, 2}, {7, 1}],
				BitFlip[5, 0], BitFlip[5, 1], BitFlip[0, 4], BitFlip[-5, 0], BitFlip[-5, 3], BitFlip[-1, 0],
				FactorialPower[5, 2], FactorialPower[5, 0], FactorialPower[5, 7], FactorialPower[0, 0], FactorialPower[-3, 2], FactorialPower[10, 3, 2],
				FactorialPower[10, 3, -2], FactorialPower[5, 2, 0], FactorialPower[-3, -2], FactorialPower[5, -1],
				Hyperfactorial[0], Hyperfactorial[1], Hyperfactorial[2], Hyperfactorial[5], Hyperfactorial[-1], Hyperfactorial[-2], Hyperfactorial[-3], Hyperfactorial[-4],
				PerfectNumberQ[6], PerfectNumberQ[28], PerfectNumberQ[496], PerfectNumberQ[12], PerfectNumberQ[1], PerfectNumberQ[0], PerfectNumberQ[-6],
				FiniteAbelianGroupCount[0], FiniteAbelianGroupCount[1], FiniteAbelianGroupCount[8], FiniteAbelianGroupCount[16], FiniteAbelianGroupCount[72],
				Multinomial[3], Multinomial[2, 3], Multinomial[1, 2, 3], Multinomial[0, 0], Multinomial[-1, 2], Multinomial[2, -3, 4], Multinomial[-2, -3],
				Multinomial[-1], Multinomial[-1, -1], Multinomial[5, -1], Multinomial[0, -1], Multinomial[-3, 1]
			]
		],
		Function[result, Last[result] =!= True]
	],
	{},
	TestID -> "Digit-sums-expansions-factorial-powers-and-perfect-numbers-are-Wolfram-s"
]

(* the convergents of a rational and of a list of integer or rational terms, the numerator and the denominator together,
   the falling factorials of rationals, at a negative count and with a rational step, and the expansions of rationals by
   place values, whose last term is the rest: each Wolfram's, which at more
   terms than the rational has gives them all with the message ContinuedFraction::incomp *)
VerificationTest[
	{
		Map[
			Function[x, {
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[Convergents[x], numbers]]],
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumeratorDenominator[x], numbers]]]
			} === {Convergents[x], NumeratorDenominator[x]}],
			{355/113, -7/3, -10/4, 5, -5, 0}
		],
		Map[
			Function[terms, TypeTheoryExpression[NormalForm[TypeTheoryTerm[Convergents[terms], numbers]]] === Convergents[terms]],
			{{3, 7, 16}, {1, -2, 3}, {0}, {1/2, 3}}
		],
		Map[
			Apply[Function[{x, count},
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[Convergents[x, count], numbers]]] === Quiet[Convergents[x, count], ContinuedFraction::incomp]
			]],
			{{355/113, 2}, {355/113, 10}}
		],
		Map[
			Apply[Function[{x, k, step}, TypeTheoryExpression[NormalForm[TypeTheoryTerm[FactorialPower[x, k, step], numbers]]] === FactorialPower[x, k, step]]],
			{{1/2, 3, 1}, {5, 2, 1/2}, {-3, -2, 1}, {5, -1, 1}, {7/2, -2, 1/3}}
		],
		Map[
			Apply[Function[{x, k}, TypeTheoryExpression[NormalForm[TypeTheoryTerm[FactorialPower[x, k], numbers]]] === FactorialPower[x, k]]],
			{{1/2, 3}, {-1/2, -2}}
		],
		Map[
			Function[x, TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumberExpand[x], numbers]]] === NumberExpand[x]],
			{5/4, -5/4, 123/10, 1/3, -22/7}
		],
		Map[
			Function[arguments, TypeTheoryExpression[NormalForm[TypeTheoryTerm[NumberExpand @@ arguments, numbers]]] === NumberExpand @@ arguments],
			{{1/8, 2}, {5/4, 2}, {5/4, 10, 3}, {5/4, 10, 5}, {1/3, 10, 3}, {123/10, 10, 4}, {1/8, 2, 4}, {3/8, 2, 2}, {22/7, 10, 2}, {1/100, 10, 4}, {-5/4, 10, 3}, {1/3, 3, 2}}
		]
	},
	{
		{True, True, True, True, True, True}, {True, True, True, True}, {True, True}, {True, True, True, True, True}, {True, True},
		{True, True, True, True, True}, {True, True, True, True, True, True, True, True, True, True, True, True}
	},
	TestID -> "Convergents-NumeratorDenominator-and-rational-factorial-powers-are-Wolfram-s"
]

(* a variable of the integers takes the meanings for integers, whose types are those of Wolfram's values, and every
   meaning shows as the function it is a meaning of, with no name of a meaning *)
VerificationTest[
	{
		Map[
			Function[term, TypeTheoryExpression[TypeTheoryType[term]]],
			{
				TypeTheoryTerm[Function[{Typed[x, Integers]}, DigitSum[x, 10, -2]], numbers],
				TypeTheoryTerm[Function[{Typed[x, Integers]}, FactorialPower[x, 3]], numbers],
				TypeTheoryTerm[Function[{Typed[x, Integers]}, Hyperfactorial[x]], numbers],
				TypeTheoryTerm[Function[{Typed[x, Integers]}, NumberExpand[x, 2]], numbers],
				TypeTheoryTerm[Function[{Typed[x, Rationals]}, Convergents[x, 3]], numbers]
			}
		],
		With[
			{
				shown = StringRiffle[Map[Function[term, ToString[term, OutputForm]], {
					TypeTheoryTerm[Function[{Typed[x, Integers]}, DigitSum[x, 2]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Integers]}, NumberExpand[x, 10, 3]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Integers]}, BitFlip[x, 1]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Integers]}, FactorialPower[x, 2, 3]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Integers]}, NumberCompose[{x}, {x}]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Rationals]}, Convergents[x, 3]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Rationals]}, NumberExpand[x, 10, 3]], numbers],
					TypeTheoryTerm[Function[{Typed[x, Integers]}, Multinomial[x, 2]], numbers]
				}], " "]
			},
			{
				AllTrue[{"DigitSum[", "NumberExpand[", "BitFlip[", "FactorialPower[", "NumberCompose[", "Convergents[", "Multinomial["}, Function[name, StringContainsQ[shown, name]]],
				StringContainsQ[shown, "integer" | "digitSum" | "numberExpand" | "rational" | "convergents"]
			}
		]
	},
	{
		{Integers -> NonNegativeIntegers, Integers -> Integers, Integers -> Integers, Integers -> {Integers}, Rationals -> {Rationals}},
		{True, False}
	},
	TestID -> "Integer-arguments-of-the-new-functions-take-their-meanings-for-integers"
]

(* Abs and Sign of natural numbers, integers and rationals, each Wolfram's: Abs of an integer is an integer, so Abs[-3] - 5
   is -2 as in Wolfram, not a natural difference stopped at 0, and Sign of a rational is an integer. A statement over the
   integers that takes Abs elaborates, its instances are decided, and the meanings show as Abs and Sign *)
VerificationTest[
	{
		Map[
			Function[x, {TypeTheoryExpression[NormalForm[TypeTheoryTerm[Abs[x], numbers]]] === Abs[x], TypeTheoryExpression[NormalForm[TypeTheoryTerm[Sign[x], numbers]]] === Sign[x]}],
			{0, 7, -1, -7}
		],
		Map[
			Function[x, {
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[Abs[Typed[x, Integers]], numbers]]] === Abs[x],
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[Sign[Typed[x, Integers]], numbers]]] === Sign[x]
			}],
			{-12, 0, 5}
		],
		Map[
			Function[x, {
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[Abs[Typed[x, Rationals]], numbers]]] === Abs[x],
				TypeTheoryExpression[NormalForm[TypeTheoryTerm[Sign[Typed[x, Rationals]], numbers]]] === Sign[x]
			}],
			{-5/2, 0, 3/4, 7}
		],
		TypeTheoryExpression[NormalForm[TypeTheoryTerm[Abs[-3] - 5, numbers]]],
		Map[
			Function[term, TypeTheoryExpression[TypeTheoryType[term]]],
			{
				TypeTheoryTerm[Function[{Typed[n, NonNegativeIntegers]}, Abs[n] + Sign[n]], numbers],
				TypeTheoryTerm[Function[{Typed[x, Integers]}, Abs[x]], numbers],
				TypeTheoryTerm[Function[{Typed[q, Rationals]}, Abs[q]], numbers],
				TypeTheoryTerm[Function[{Typed[q, Rationals]}, Sign[q]], numbers]
			}
		],
		FailureQ[TypeTheoryTerm[Exists[{Typed[n, Integers]}, n < 0 && PrimeQ[Abs[n]]], numbers]],
		{decidedValue[-3 < 0 && PrimeQ[Abs[-3]]], decidedValue[-4 < 0 && PrimeQ[Abs[-4]]]},
		With[
			{shown = ToString[TypeTheoryTerm[Function[{Typed[x, Integers], Typed[q, Rationals]}, Abs[x] + Sign[q] + Sign[x] + Floor[Abs[q]]], numbers], OutputForm]},
			{StringContainsQ[shown, "Abs["] && StringContainsQ[shown, "Sign["], StringContainsQ[shown, "integer" | "rational"]}
		]
	},
	{
		ConstantArray[{True, True}, 4],
		ConstantArray[{True, True}, 3],
		ConstantArray[{True, True}, 4],
		-2,
		{NonNegativeIntegers -> NonNegativeIntegers, Integers -> Integers, Rationals -> Rationals, Rationals -> Integers},
		False,
		{True, False},
		{True, False}
	},
	TestID -> "Abs-and-Sign-of-natural-numbers-integers-and-rationals-are-Wolfram-s"
]
