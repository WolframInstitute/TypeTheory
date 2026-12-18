(* ::Package:: *)

(* Tests for Checking/CompiledKernel.wl: the compiled kernel, with which TypeTheoryCheck checks an environment, and
   which checks a list of declarations at once with Method -> "Compiled". It is the algorithm of TypeChecking.wl, so
   each test asks both kernels and expects the same answer. Where the paclet has no library for this platform and
   version (scripts/compile_kernel.wls builds it), Method -> "Compiled" is answered by the kernel of TypeChecking.wl
   in these tests. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

available = WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ[]

compiledMethod = If[available, "Compiled", "Symbolic"]

constantReference = Symbol["WolframInstitute`TypeTheory`PackageScope`constantReference"]
naturalLiteral = Symbol["WolframInstitute`TypeTheory`PackageScope`naturalLiteral"]

(* a copy of the environment's store with one record changed by hand *)
forge[TypeTheoryEnvironment[store_Symbol], name_HoldComplete, change_] := Module[{copy},
	DownValues[copy] = DownValues[store] /. store -> copy;
	copy["Records"] = MapAt[change, copy["Records"], Key[name]];
	TypeTheoryEnvironment[copy]
]

(* the tag TypeTheoryCheck gives with each kernel *)
bothKernels[environment_] := {First @ TypeTheoryCheck[environment, Method -> "Symbolic"], First @ TypeTheoryCheck[environment, Method -> compiledMethod]}


VerificationTest[
	bothKernels /@ {prelude, TypeTheoryEnvironment["Integers"], TypeTheoryEnvironment["Rationals"]},
	ConstantArray[{"EnvironmentChecked", "EnvironmentChecked"}, 3],
	TestID -> "Both-kernels-check-the-library-environments"
]

VerificationTest[
	{
		bothKernels[forge[prelude, HoldComplete["falseElimination"], Function[record, Association[record, "Type" -> constantReference[HoldComplete[False], {}]]]]],
		bothKernels[forge[prelude, HoldComplete["additionZeroLeft"], Function[record, Association[record, "Value" -> naturalLiteral[0]]]]]
	},
	{{"TypeMismatch", "TypeMismatch"}, {"TypeMismatch", "TypeMismatch"}},
	TestID -> "Both-kernels-catch-a-forged-statement-and-a-forged-proof"
]

(* The compiled kernel gives up the nodes the declarations make once they fill half its room, and the next declaration
   makes its own in their place; every cell that names one carries the epoch that wrote it. A 13th setting of 1 gives
   them up after every declaration. The free variables of scratchFirst and scratchSecond are then made at the same
   places, and the forged type of scratchSecond, Booleans -> NonNegativeIntegers, would check only with the type
   scratchFirst gave its free variable. *)
scratchEnvironment = TypeTheoryEnvironment[prelude, {
	TypeTheoryDefinition["scratchOther", Typed[Function[{Typed[x, Booleans]}, 0], Booleans -> NonNegativeIntegers]],
	TypeTheoryDefinition["scratchFirst", Typed[Function[{Typed[x, NonNegativeIntegers]}, x], NonNegativeIntegers -> NonNegativeIntegers]],
	TypeTheoryDefinition["scratchSecond", Typed[Function[{Typed[x, Booleans]}, x], Booleans -> Booleans]]
}]

scratchForged = forge[scratchEnvironment, HoldComplete["scratchSecond"], Function[record,
	ReplacePart[record, Key["Type"] -> First[scratchEnvironment]["Records"][HoldComplete["scratchOther"]]["Type"]]
]]

VerificationTest[
	{bothKernels[scratchEnvironment], bothKernels[scratchForged]},
	{{"EnvironmentChecked", "EnvironmentChecked"}, {"TypeMismatch", "TypeMismatch"}},
	TestID -> "A-declaration-never-reads-what-the-one-before-learned-of-its-scratch-nodes"
]

(* the same with the region given up after every declaration, the program called on each input itself *)
VerificationTest[
	With[
		{
			private = Function[name, Symbol["WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`" <> name]]
		},
		With[{run = Function[environment, With[{input = private["environmentInput"][environment, 0, 0, 1]},
			Replace[
				private["compiledCheckWith"][private["compiledKernelFunction"][], Append[input, "Settings" -> Developer`ToPackedArray[Append[Normal[input["Settings"]], 1]]], 1],
				{_Success -> "accepted", failure_Failure :> First[failure]}
			]
		]]},
			If[available, {run[scratchEnvironment], run[scratchForged]}, {"accepted", "TypeMismatch"}]
		]
	],
	{"accepted", "TypeMismatch"},
	TestID -> "Given-up-after-every-declaration-the-scratch-nodes-are-never-read-again"
]

(* The matrix of forged records. From 0.16.0 to 0.42.1 TypeTheoryCheck accepted a record of a theorem, an opaque
   constant or a definition without its value: the compiled program takes 0 for no value and then checks nothing of the
   constant, so a theorem without a proof was declared, of a falsehood as well. Here each kind of record has each of
   its fields that holds a term forged in each way: the field absent, a number in its place, a part of it that is no
   term, a loose bound variable, a constant that is not declared, and another term that is well formed. Every forgery
   is refused by Automatic, by "Compiled" and by "Symbolic", but one that is none: an axiom with another well-formed
   statement is another axiom. Where the compiled kernel does not take the environment, asked for it alone the check
   says so, and Automatic gives the answer of the kernel of TypeChecking.wl. A record that an inductive type's
   declaration makes and the compiled kernel refuses is compared with the one made first, as the kernel of
   TypeChecking.wl compares it, so a recursor's type or rule with a loose bound variable is a mismatch to every method.
   The two kernels name one refusal differently, a loose bound variable in a constructor's type, which the compiled
   kernel refuses as a constructor whose parameters do not match.

   A value is replaced in its place: Append would move its key to the end, and records are compared with the order of
   their keys, so a record with nothing wrong but that order is a mismatch to the kernel of TypeChecking.wl. *)
application = Symbol["WolframInstitute`TypeTheory`PackageScope`application"]
boundVariable = Symbol["WolframInstitute`TypeTheory`PackageScope`boundVariable"]

matrixEnvironment = TypeTheoryEnvironment[prelude, {
	TypeTheoryAxiom["assumed", 1 + 1 == 2],
	TypeTheoryAxiom["falsehood", 2 + 2 == 5],
	TypeTheoryDefinition["two", Typed[2, NonNegativeIntegers]],
	TypeTheoryTheorem["honest", 2 + 2 == 4, "equalityReflexivity"[4]],
	TypeTheoryDefinition["secret", Typed[5, NonNegativeIntegers], "Opaque" -> True],
	TypeTheoryTheorem["usesTwo", "two" == 2, "equalityReflexivity"[2]]
}, Method -> "Symbolic"]

matrixRecords = First[matrixEnvironment]["Records"]

(* the forgeries of a field that holds a term, each a function of the term the record has, or None for the field absent *)
termForgeries[wrong_] := {
	None,
	Function[old, 0],
	Function[old, -1],
	Function[old, application[old, 0]],
	Function[old, boundVariable[7]],
	Function[old, constantReference[HoldComplete["nowhere"], {}]],
	Function[old, wrong]
}

fieldForged[field_String, None] := Function[record, KeyDrop[record, field]]
fieldForged[field_String, change_] := Function[record, Association[record, field -> change[record[field]]]]

(* the right-hand side of a recursor's first rule *)
ruleForged[None] := Function[record, Association[record, "Rules" -> MapAt[Function[rule, KeyDrop[rule, "RightHandSide"]], record["Rules"], 1]]]
ruleForged[change_] := Function[record, Association[record, "Rules" -> MapAt[Function[rule, Association[rule, "RightHandSide" -> change[rule["RightHandSide"]]]], record["Rules"], 1]]]

(* the tags of TypeTheoryCheck by Automatic, by the compiled kernel alone and by the kernel of TypeChecking.wl *)
threeMethods[environment_] := Function[method, First @ TypeTheoryCheck[environment, Method -> method]] /@ {Automatic, compiledMethod, "Symbolic"}

matrixRow[name_HoldComplete, field_String, wrong_] := Function[change,
	threeMethods[forge[matrixEnvironment, name, If[field === "Rule", ruleForged[change], fieldForged[field, change]]]]
] /@ termForgeries[wrong]

(* what a row of the matrix gives where the compiled kernel has its library: the compiled kernel does not take a record
   whose field is absent, a number, has a part that is no term or names an undeclared constant, and it refuses a loose
   bound variable and a wrong term itself; without the library all three methods are the kernel of TypeChecking.wl *)
refusals[wrong_String] := refusals[wrong, "LooseBoundVariable", "LooseBoundVariable"]
refusals[wrong_String, looseCompiled_String, looseSymbolic_String] := With[{declined = "CompiledKernelUnavailable"},
	{
		{"IllFormedTerm", declined, "IllFormedTerm"},
		{"IllFormedTerm", declined, "IllFormedTerm"},
		{"IllFormedTerm", declined, "IllFormedTerm"},
		{"FunctionExpected", declined, "FunctionExpected"},
		{looseCompiled, looseCompiled, looseSymbolic},
		{"UnknownConstant", declined, "UnknownConstant"},
		{wrong, wrong, wrong}
	}
]

mismatches[] := With[{declined = "CompiledKernelUnavailable", mismatch = "DeclarationMismatch"},
	{
		{mismatch, declined, mismatch},
		{mismatch, declined, mismatch},
		{mismatch, declined, mismatch},
		{mismatch, declined, mismatch},
		{mismatch, mismatch, mismatch},
		{mismatch, declined, mismatch},
		{mismatch, mismatch, mismatch}
	}
]

withoutLibrary[rows_List] := Map[Function[cell, ConstantArray[Last[cell], 3]], rows, {2}]

VerificationTest[
	With[
		{
			falsehood = matrixRecords[HoldComplete["falsehood"]]["Type"],
			false = constantReference[HoldComplete[False], {}],
			constructor = First[matrixRecords[HoldComplete[Or]]["Constructors"]]
		},
		{
			threeMethods[matrixEnvironment],
			matrixRow[HoldComplete["assumed"], "Type", falsehood],
			matrixRow[HoldComplete["two"], "Type", false],
			matrixRow[HoldComplete["two"], "Value", naturalLiteral[3]],
			matrixRow[HoldComplete["honest"], "Type", falsehood],
			matrixRow[HoldComplete["honest"], "Value", naturalLiteral[0]],
			matrixRow[HoldComplete["secret"], "Type", false],
			matrixRow[HoldComplete["secret"], "Value", false],
			matrixRow[HoldComplete[Or], "Type", false],
			matrixRow[constructor, "Type", false],
			matrixRow[HoldComplete[InductiveRecursor[Or]], "Type", false],
			matrixRow[HoldComplete[InductiveRecursor[Or]], "Rule", naturalLiteral[0]]
		}
	],
	Prepend[
		If[available, Identity, withoutLibrary][{
			refusals["EnvironmentChecked"],
			refusals["TypeMismatch"],
			refusals["TypeMismatch"],
			refusals["TypeMismatch"],
			refusals["TypeMismatch"],
			refusals["TypeMismatch"],
			refusals["TypeMismatch"],
			refusals["InductiveParameters"],
			refusals["ConstructorParameters", "ConstructorParameters", "LooseBoundVariable"],
			mismatches[],
			mismatches[]
		}],
		{"EnvironmentChecked", "EnvironmentChecked", "EnvironmentChecked"}
	],
	TimeConstraint -> 3600,
	TestID -> "Every-forged-field-of-every-kind-of-record-is-refused-by-the-three-methods"
]

(* The rows of an input forged one reference at a time. The compiled program is run only on an input that programInputQ
   takes, at the one place that calls it: a part of a term that is 0, negative, past the end, the term itself or a row
   after it, a constant or a level that is none, an unknown tag or kind, a type, a value or universe parameters that
   are no rows, a rule with no right-hand side or no constructor, an entry of the order or of the flat table out of
   range, each is answered None without the program, for which the other kernel checks the environment. A theorem that
   the order takes as given may have no value, and is the one row with a 0 that goes to the program. *)
compiledPrivate[name_String] := Symbol["WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`" <> name]

forgedInputs[input_] := Module[
	{
		nodes = Normal[input["Nodes"]], levels = Normal[input["Levels"]], constants = Normal[input["Constants"]], flat = Normal[input["Flat"]], order = Normal[input["Order"]],
		settings = Normal[input["Settings"]], with, at, last, first, nodeCount, levelCount, constantCount, flatCount, applied, named, sort, projected, variable, successor, pair,
		theorem, definition, axiom, recursor, inductive, ruleStart, constructorStart
	},
	{nodeCount, levelCount, constantCount, flatCount} = Length /@ {nodes, levels, constants, flat};
	with[key_String, value_] := Append[input, key -> Developer`ToPackedArray[value]];
	at[name_] := First[FirstPosition[input["Names"], name]];
	last[rows_, tag_] := Last[Flatten[Position[rows[[All, 1]], tag]]];
	first[rows_, tag_] := First[Flatten[Position[rows[[All, 1]], tag]]];
	applied = last[nodes, 4]; named = last[nodes, 3]; sort = last[nodes, 2]; projected = last[nodes, 9]; variable = first[nodes, 1];
	successor = first[levels, 3]; pair = first[levels, 6];
	theorem = at[HoldComplete["honest"]]; definition = at[HoldComplete["two"]]; axiom = at[HoldComplete["assumed"]];
	recursor = at[HoldComplete[InductiveRecursor[Or]]]; inductive = at[HoldComplete[Or]];
	ruleStart = constants[[recursor, 16]]; constructorStart = constants[[inductive, 11]];
	Join[
		Function[value, {"an application's function", value} -> with["Nodes", ReplacePart[nodes, {applied, 2} -> value]]] /@ {0, -1, nodeCount + 1, applied, applied + 1},
		Function[value, {"an application's argument", value} -> with["Nodes", ReplacePart[nodes, {applied, 3} -> value]]] /@ {0, -1, nodeCount + 1},
		Function[value, {"a constant's number", value} -> with["Nodes", ReplacePart[nodes, {named, 2} -> value]]] /@ {0, -1, constantCount + 1},
		Function[value, {"a constant's levels", value} -> with["Nodes", ReplacePart[nodes, {named, 3} -> value]]] /@ {0, -1, levelCount + 1},
		Function[value, {"a sort's level", value} -> with["Nodes", ReplacePart[nodes, {sort, 2} -> value]]] /@ {0, -1, levelCount + 1},
		Function[value, {"a node's tag", value} -> with["Nodes", ReplacePart[nodes, {applied, 1} -> value]]] /@ {0, -1, 10, 12},
		Function[value, {"a projection's term", value} -> with["Nodes", ReplacePart[nodes, {projected, 4} -> value]]] /@ {0, nodeCount + 1},
		Function[value, {"a projection's structure", value} -> with["Nodes", ReplacePart[nodes, {projected, 2} -> value]]] /@ {0, constantCount + 1},
		{{"a bound variable's index", -1} -> with["Nodes", ReplacePart[nodes, {variable, 2} -> -1]]},
		Function[value, {"a level successor's level", value} -> with["Levels", ReplacePart[levels, {successor, 2} -> value]]] /@ {0, levelCount + 1, successor},
		Function[value, {"a list of levels' rest", value} -> with["Levels", ReplacePart[levels, {pair, 3} -> value]]] /@ {0, levelCount + 1},
		{{"a level's tag", 9} -> with["Levels", ReplacePart[levels, {1, 1} -> 9]]},
		Function[value, {"a theorem's type", value} -> with["Constants", ReplacePart[constants, {theorem, 2} -> value]]] /@ {0, -1, nodeCount + 1},
		Function[value, {"a theorem's value", value} -> with["Constants", ReplacePart[constants, {theorem, 3} -> value]]] /@ {0, -1, nodeCount + 1},
		Function[value, {"a definition's value", value} -> with["Constants", ReplacePart[constants, {definition, 3} -> value]]] /@ {0, -1, nodeCount + 1},
		Function[value, {"an axiom's value", value} -> with["Constants", ReplacePart[constants, {axiom, 3} -> value]]] /@ {-1, 1, nodeCount + 1},
		{{"a given definition's value", 0} -> Append[with["Constants", ReplacePart[constants, {definition, 3} -> 0]], "Order" -> Developer`ToPackedArray[order /. definition -> -definition]]},
		Function[value, {"a constant's universe parameters", value} -> with["Constants", ReplacePart[constants, {theorem, 4} -> value]]] /@ {0, levelCount + 1},
		Function[value, {"a constant's kind", value} -> with["Constants", ReplacePart[constants, {theorem, 1} -> value]]] /@ {0, 10},
		Function[value, {"a rule's right-hand side", value} -> with["Flat", ReplacePart[flat, ruleStart + 3 -> value]]] /@ {0, 5, -(nodeCount + 1)},
		Function[value, {"a rule's constructor", value} -> with["Flat", ReplacePart[flat, ruleStart -> value]]] /@ {0, constantCount + 1},
		{{"a recursor's rules start", flatCount} -> with["Constants", ReplacePart[constants, {recursor, 16} -> flatCount]]},
		Function[value, {"a recursor's type", value} -> with["Constants", ReplacePart[constants, {recursor, 8} -> value]]] /@ {0, constantCount + 1},
		Function[value, {"an inductive type's constructor", value} -> with["Flat", ReplacePart[flat, constructorStart -> value]]] /@ {0, constantCount + 1},
		Function[value, {"an entry of the order", value} -> with["Order", ReplacePart[order, 5 -> value]]] /@ {0, constantCount + 1, -(constantCount + 1)},
		(* a constant named twice, and so another left out, which would be neither checked nor declared *)
		{{"an entry of the order", "the entry after it"} -> with["Order", ReplacePart[order, 5 -> Extract[order, 6]]]},
		{{"the mark at the end of the flat table", 1} -> with["Flat", ReplacePart[flat, flatCount -> 1]]},
		{{"the natural numbers' type", constantCount + 1} -> with["Settings", ReplacePart[settings, 4 -> constantCount + 1]]},
		{{"a negative entry of the flat table", -(nodeCount + 1)} -> with["Flat", ReplacePart[flat, flatCount -> -(nodeCount + 1)]]},
		(* a field that the kind of a row does not use *)
		{
			{"an application's third number", 1} -> with["Nodes", ReplacePart[nodes, {applied, 4} -> 1]],
			{"a constant's third number", 1} -> with["Nodes", ReplacePart[nodes, {named, 4} -> 1]],
			{"a bound variable's second number", 1} -> with["Nodes", ReplacePart[nodes, {variable, 3} -> 1]],
			{"a sort's second number", 1} -> with["Nodes", ReplacePart[nodes, {sort, 3} -> 1]],
			{"a level number's second number", 1} -> with["Levels", ReplacePart[levels, {first[levels, 1], 3} -> 1]],
			{"a theorem's height", 1} -> with["Constants", ReplacePart[constants, {theorem, 6} -> 1]],
			{"a theorem's column of an inductive type", 1} -> with["Constants", ReplacePart[constants, {theorem, 9} -> 1]],
			{"a theorem's mark as declared", 1} -> with["Constants", ReplacePart[constants, {theorem, 20} -> 1]],
			{"a Boolean of a constant that compares nothing", 1} -> with["Constants", ReplacePart[constants, {theorem, 18} -> 1]],
			{"a recursor's flag", 2} -> with["Constants", ReplacePart[constants, {recursor, 13} -> 2]]
		}
	]
]

(* the nodes as a list that is no packed array: the guard does not take it, and the compiled function packs it, so it
   is no forgery of what the program reads *)
unpackedInput[input_] := Append[input, "Nodes" -> Developer`FromPackedArray[input["Nodes"]]]

givenWithoutValue[input_, name_HoldComplete] := With[{position = First[FirstPosition[input["Names"], name]]},
	Append[input, {
		"Constants" -> Developer`ToPackedArray[ReplacePart[Normal[input["Constants"]], {position, 3} -> 0]],
		"Order" -> Developer`ToPackedArray[Normal[input["Order"]] /. position -> -position]
	}]
]

VerificationTest[
	With[
		{
			input = compiledPrivate["environmentInput"][matrixEnvironment, 0, 0, 1],
			guard = compiledPrivate["programInputQ"],
			check = Function[forged, Replace[compiledPrivate["compiledCheckWith"][compiledPrivate["compiledKernelFunction"][], forged, 1], _Success -> "accepted"]]
		},
		{
			guard[input],
			If[available, check[input], "accepted"],
			Length[forgedInputs[input]],
			DeleteCases[KeyValueMap[Function[{label, forged}, {label, guard[forged], check[forged]}], Association[forgedInputs[input]]], {_, False, None}],
			guard[givenWithoutValue[input, HoldComplete["honest"]]],
			If[available, check[givenWithoutValue[input, HoldComplete["honest"]]], "accepted"],
			{guard[unpackedInput[input]], check[unpackedInput[input]]}
		}
	],
	{True, "accepted", 76, {}, True, "accepted", {False, None}},
	TestID -> "The-compiled-program-is-not-run-on-an-input-with-a-reference-that-is-none"
]

(* The program's own refusals: the compiled function called with the six arrays, with no guard before it. Where the
   paclet has no library for this platform there is no program to call, and the tests say so by their values.

   Every forged input ends with a status: no node is a failure where it is first met, a declaration is refused where
   a column it needs is absent, a constant is declared only on a success that its check returns, and the loader reads
   every row as the guard does. So the guard is a second line, and the program does not rest on it. *)
programStatus[input_] := Replace[
	compiledPrivate["compiledKernelFunction"][][input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"], input["Settings"]],
	{{status_Integer, ___} :> status, _ -> "declined"}
]

VerificationTest[
	If[ available,
		With[{input = compiledPrivate["environmentInput"][matrixEnvironment, 0, 0, 1]},
			{
				programStatus[input],
				programStatus[givenWithoutValue[input, HoldComplete["honest"]]],
				Keys[Select[Association[Function[case, First[case] -> programStatus[Last[case]]] /@ forgedInputs[input]], Function[status, status === 0]]]
			}
		],
		{0, 0, {}}
	],
	{0, 0, {}},
	TestID -> "The-compiled-program-itself-refuses-each-forged-input"
]

(* Capacities too small for the pass, the nodes', the levels', the depth, the stack and the contexts', at 0 and at 1:
   each ends with a status and the kernel goes on. Settings 1, 2, 3, 10 and 11 hold them. *)
VerificationTest[
	If[ available,
		With[{input = compiledPrivate["environmentInput"][matrixEnvironment, 0, 0, 1]},
			Function[setting, Function[value, programStatus[Append[input, "Settings" -> Developer`ToPackedArray[ReplacePart[Normal[input["Settings"]], setting -> value]]]] =!= 0] /@ {0, 1}] /@ {1, 2, 3, 10, 11}
		],
		ConstantArray[True, {5, 2}]
	],
	ConstantArray[True, {5, 2}],
	TestID -> "A-capacity-too-small-ends-the-pass-with-a-status"
]

(* Single cells changed, 150 of them drawn with a seed from the nodes, the levels, the constants, the flat table and
   the order: the program accepts none that the guard refuses. What both take is another input and not a forgery of
   this one: an entry of the order made "given", which is the caller's statement, and a column of a generated record,
   which the replay of the inductive types refuses (the test of the two kernels on records, below). *)
cellChanged[input_] := With[{key = RandomChoice[{4, 1, 3, 1, 1} -> {"Nodes", "Levels", "Constants", "Flat", "Order"}]},
	With[{array = Normal[input[key]]},
		With[{position = If[ArrayDepth[array] == 2, {RandomInteger[{1, Length[array]}], RandomInteger[{1, Last[Dimensions[array]]}]}, {RandomInteger[{1, Length[array]}]}]},
			With[{old = Extract[array, position]},
				{key, position, old} -> Append[input, key -> Developer`ToPackedArray[ReplacePart[array, position -> RandomChoice[{0, -1, old + 1, old - 1, RandomInteger[{1, 300}], RandomInteger[{1, 6000}], 10^6, -old}]]]]
			]
		]
	]
]

VerificationTest[
	If[ available,
		With[{input = compiledPrivate["environmentInput"][matrixEnvironment, 0, 0, 1], guard = compiledPrivate["programInputQ"]},
			BlockRandom[
				SeedRandom[20261112];
				Cases[Table[cellChanged[input], {150}], (label_ -> changed_) /; ! guard[changed] && programStatus[changed] === 0 :> label]
			]
		],
		{}
	],
	{},
	TestID -> "The-compiled-program-accepts-no-changed-cell-that-the-guard-refuses"
]

(* a definition's height and hint are the kernel's to give: the compiled kernel works them out from the value too *)
VerificationTest[
	{
		bothKernels[forge[prelude, HoldComplete[Plus], Function[record, Association[record, "Height" -> 7]]]],
		bothKernels[forge[prelude, HoldComplete[Plus], Function[record, Association[record, "Hint" -> "Abbreviation"]]]]
	},
	{{"DeclarationMismatch", "DeclarationMismatch"}, {"DeclarationMismatch", "DeclarationMismatch"}},
	TestID -> "Both-kernels-catch-a-forged-height-and-hint"
]

(* An opaque definition never contributes the height of its value to a later definition. *)
VerificationTest[
	With[
		{
			nat = constantReference[HoldComplete[NonNegativeIntegers], {}],
			zero = naturalLiteral[0],
			baseRef = constantReference[HoldComplete["walkBase"], {}],
			nextRef = constantReference[HoldComplete["walkNext"], {}],
			hiddenRef = constantReference[HoldComplete["walkHidden"], {}]
		},
		With[{declarations = {
			TypeTheoryDefinition["walkBase", Typed[zero, nat], "UniverseParameters" -> {}],
			TypeTheoryDefinition["walkNext", Typed[baseRef, nat], "UniverseParameters" -> {}],
			TypeTheoryDefinition["walkHidden", Typed[nextRef, nat], "UniverseParameters" -> {}, "Opaque" -> True],
			TypeTheoryDefinition["walkAfter", Typed[hiddenRef, nat], "UniverseParameters" -> {}]
		}},
			With[{sequential = TypeTheoryEnvironment[prelude, declarations], batch = TypeTheoryEnvironment[prelude, declarations, Method -> compiledMethod]},
				With[{records = First[batch]["Records"]},
					{
						records === First[sequential]["Records"],
						records[HoldComplete["walkBase"]]["Height"],
						records[HoldComplete["walkNext"]]["Height"],
						KeyExistsQ[records[HoldComplete["walkHidden"]], "Height"],
						records[HoldComplete["walkAfter"]]["Height"],
						bothKernels[forge[batch, HoldComplete["walkNext"], Function[record, Association[record, "Height" -> 1]]]]
					}
				]
			]
		]
	],
	{True, 1, 2, False, 1, {"DeclarationMismatch", "DeclarationMismatch"}},
	TestID -> "Definition-heights-stop-at-opaque-values-and-both-kernels-reject-a-forged-height"
]

(* The old stack and the bounded traversal must give the same six arrays, including their row order.
   The first leaf of a parent follows any composite sibling. The two sides of the diamond share a
   subtree that crosses the handoff to the stack. These artificial terms test packing only. *)
VerificationTest[
	With[
		{
			encode = compiledPrivate["environmentInput"],
			stackRow = compiledPrivate["termRow"],
			projection = WolframInstitute`TypeTheory`PackageScope`projection,
			localDefinition = WolframInstitute`TypeTheory`PackageScope`localDefinition,
			owner = HoldComplete[InductiveRecursor[Or]]
		},
		Module[{sameRows, diamond, mixed, alteredType, alteredRule},
			sameRows[environment_] := Module[
				{direct = encode[environment, 0, 0, 1], stack, calls = 0, fields = {"Nodes", "Levels", "Constants", "Flat", "Order", "Settings"}},
				stack = Block[{
					WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`recursorRootRow = Function[term, calls++; stackRow[term]]
				}, encode[environment, 0, 0, 1]];
				calls > 0 && AssociationQ[direct] && AssociationQ[stack] && AllTrue[fields, Function[field,
					Developer`PackedArrayQ[direct[field]] && direct[field] === stack[field]
				]]
			];
			diamond = Nest[Function[child, Construct[application, child, child]], naturalLiteral[10301], 40];
			mixed = localDefinition[HoldComplete["x"], naturalLiteral[10302],
				application[naturalLiteral[10303], projection[HoldComplete[Or], 1, diamond]], diamond];
			alteredType = forge[matrixEnvironment, owner, fieldForged["Type", Function[old, mixed]]];
			alteredRule = forge[matrixEnvironment, owner, ruleForged[Function[old, mixed]]];
			{sameRows[matrixEnvironment], sameRows[alteredType], sameRows[alteredRule]}
		]
	],
	{True, True, True},
	TestID -> "Recursor-types-and-rules-keep-all-six-packed-arrays-through-the-stack-handoff"
]

(* Neither a malformed composite nor an unknown projection can acquire a row. A well-formed
   application with the wrong rule is encodable but fails the check of the declaration. *)
VerificationTest[
	With[
		{
			encode = compiledPrivate["environmentInput"],
			projection = WolframInstitute`TypeTheory`PackageScope`projection,
			owner = HoldComplete[InductiveRecursor[Or]]
		},
		Module[{malformed, unknown, altered},
			malformed = forge[matrixEnvironment, owner, fieldForged["Type", Function[old, application[old]]]];
			unknown = forge[matrixEnvironment, owner, ruleForged[Function[old, projection[HoldComplete["absent"], 1, old]]]];
			altered = forge[matrixEnvironment, owner, ruleForged[Function[old, application[naturalLiteral[0], old]]]];
			{
				encode[malformed, 0, 0, 1] === None,
				encode[unknown, 0, 0, 1] === None,
				AssociationQ[encode[altered, 0, 0, 1]],
				bothKernels[altered]
			}
		]
	],
	{True, True, True, {"DeclarationMismatch", "DeclarationMismatch"}},
	TestID -> "Recursor-packing-declines-malformed-children-and-both-kernels-reject-a-changed-rule"
]

(* the compiled kernel takes a recursor as it is, and the inductive types are declared again after it *)
VerificationTest[
	bothKernels[forge[prelude, HoldComplete[InductiveRecursor[Or]], Function[record, Association[record, "EliminationUniverse" -> True]]]],
	{"DeclarationMismatch", "DeclarationMismatch"},
	TestID -> "Both-kernels-catch-a-forged-recursor"
]

(* rules without Prop are not the compiled kernel's: TypeTheoryCheck checks with the other kernel, unless asked for this one *)
VerificationTest[
	With[{homotopy = TypeTheoryEnvironment["HomotopyTypeTheory"]},
		{First @ TypeTheoryCheck[homotopy], If[available, First @ TypeTheoryCheck[homotopy, Method -> "Compiled"], "CompiledKernelUnavailable"]}
	],
	{"EnvironmentChecked", "CompiledKernelUnavailable"},
	TestID -> "An-environment-the-compiled-kernel-does-not-handle-is-checked-by-the-other"
]

(* a literal of 2^62 or more is the compiled kernel's up to 1024 limbs of 30 bits, and past them a constant made for its
   value: either way the theorem that it is itself is checked by the compiled kernel alone *)
VerificationTest[
	Function[large, {
		First @ TypeTheoryCheck[Append[prelude, TypeTheoryTheorem[Large, large == large, "equalityReflexivity"[large]]], Method -> Automatic],
		WolframInstitute`TypeTheory`PackageScope`$recheckedConstants
	}] /@ {2^70 + 1, 2^2500 + 1, 2^31000 + 1},
	ConstantArray[{"EnvironmentChecked", {}}, 3],
	TestID -> "A-large-literal-is-checked-by-the-compiled-kernel-within-its-limbs-and-past-them"
]

VerificationTest[
	With[
		{
			declarations = {
				TypeTheoryDefinition[Twice, Function[{Typed[n, NonNegativeIntegers]}, n + n]],
				TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]],
				TypeTheoryTheorem[TwiceTwo, Twice[2] == 4, "equalityReflexivity"[4]]
			}
		},
		With[{sequential = TypeTheoryEnvironment[prelude, declarations], batch = TypeTheoryEnvironment[prelude, declarations, Method -> compiledMethod]},
			{Keys[batch] === Keys[sequential], AllTrue[Keys[sequential], Function[name, First[batch]["Records"][HoldComplete @@ {name}] === First[sequential]["Records"][HoldComplete @@ {name}]]]}
		]
	],
	{True, True},
	TestID -> "A-batch-of-declarations-checked-at-once-gives-the-same-environment"
]

VerificationTest[
	With[{declarations = {TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]], TypeTheoryTheorem[TwoPlusTwoFive, 2 + 2 == 5, "equalityReflexivity"[4]]}},
		{First @ TypeTheoryEnvironment[prelude, declarations], First @ TypeTheoryEnvironment[prelude, declarations, Method -> compiledMethod]}
	],
	{"TypeMismatch", "TypeMismatch"},
	TestID -> "A-batch-with-a-declaration-that-does-not-check-fails-at-it"
]

(* inductive types in a batch: the compiled kernel checks that each constructor takes its type's parameters first and
   that its fields live in universes no larger than its type's *)
inductiveDeclarations = {
	TypeTheoryInductiveType[
		PolymorphicList,
		ForAll[{Typed[A, TypeUniverse[u + 1]]}, TypeUniverse[u + 1]],
		{
			PolymorphicEmpty -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]]}, PolymorphicList[A]],
			PolymorphicCons -> ForAll[{TypedImplicit[A, TypeUniverse[u + 1]], Typed[h, A], Typed[t, PolymorphicList[A]]}, PolymorphicList[A]]
		}
	],
	TypeTheoryInductiveType[
		NaturalVector,
		ForAll[{Typed[n, NonNegativeIntegers]}, TypeUniverse[1]],
		{VectorEmpty -> NaturalVector[0], VectorCons -> ForAll[{TypedImplicit[n, NonNegativeIntegers], Typed[h, NonNegativeIntegers], Typed[t, NaturalVector[n]]}, NaturalVector[n + 1]]}
	],
	TypeTheoryInductiveType[Box, TypeUniverse[2], {BoxIntroduction -> ForAll[{Typed[t, TypeUniverse[1]]}, Box]}]
}

VerificationTest[
	With[{sequential = TypeTheoryEnvironment[prelude, inductiveDeclarations], batch = TypeTheoryEnvironment[prelude, inductiveDeclarations, Method -> compiledMethod]},
		{Keys[batch] === Keys[sequential], First[batch]["Records"] === First[sequential]["Records"]}
	],
	{True, True},
	TestID -> "A-batch-of-inductive-types-gives-the-same-environment"
]

VerificationTest[
	With[{declarations = {TypeTheoryInductiveType[Big, TypeUniverse[1], {BigIntroduction -> ForAll[{Typed[t, TypeUniverse[1]]}, Big]}]}},
		{First @ TypeTheoryEnvironment[prelude, declarations], First @ TypeTheoryEnvironment[prelude, declarations, Method -> compiledMethod]}
	],
	{"UniverseTooLarge", "UniverseTooLarge"},
	TestID -> "A-batch-with-a-field-in-a-larger-universe-fails-at-it"
]

(* Box made a type of the smaller universe its field's type lives in, its record otherwise as it was, keys in order *)
VerificationTest[
	With[{boxes = Append[prelude, Last[inductiveDeclarations]], smaller = Append[prelude, TypeTheoryInductiveType[Box, TypeUniverse[1], {BoxIntroduction -> Box}]]},
		bothKernels[forge[boxes, HoldComplete[Box], Function[record, ReplacePart[record, Key["Type"] -> First[smaller]["Records"][HoldComplete[Box]]["Type"]]]]]
	],
	{"UniverseTooLarge", "UniverseTooLarge"},
	TestID -> "Both-kernels-catch-a-forged-universe-of-an-inductive-type"
]

(* A natural number literal of 2^62 or more is a chain of limbs of 30 bits in the compiled kernel, up to 1024 limbs, below
   2^30720. Past them it is an opaque constant there, one for each distinct value, and a record that the compiled kernel
   then does not accept is checked by the kernel of TypeChecking.wl; so is a record on which a result passes 1024 limbs.
   Each case is a batch of declarations given as core terms, as an import gives them: a theorem left == right proved by
   the reflexivity of right, which holds where left computes to right. A case gives what the batch gives with the
   compiled kernel, the constants it left to the other kernel, and what the declarations give one at a time, which is
   the same verdict in every case. The cases of literals within the limbs are the tests after the rechecks'. *)
application = Symbol["WolframInstitute`TypeTheory`PackageScope`application"]

literalBase = TypeTheoryEnvironment[prelude, {
	TypeTheoryDefinition["doubled", Function[{Typed[n, NonNegativeIntegers]}, n + n]],
	TypeTheoryDefinition["squared", Function[{Typed[n, NonNegativeIntegers]}, n n]],
	TypeTheoryDefinition["powerOfTwo", Function[{Typed[n, NonNegativeIntegers]}, 2^n]],
	TypeTheoryDefinition["difference", Function[{Typed[n, NonNegativeIntegers], Typed[k, NonNegativeIntegers]}, n - k]]
}, Method -> "Symbolic"]

(* the statement is an axiom's type and the proof an honest theorem's value, taken from their records *)
SetAttributes[claim, HoldRest]
claim[name_String, left_, right_] := claimOver[literalBase, name, left, right]

(* the same over an environment that declares what the statement names *)
SetAttributes[claimOver, HoldRest]
claimOver[base_, name_String, left_, right_] := With[
	{records = First[TypeTheoryEnvironment[base, {
		TypeTheoryAxiom["claimed", left == right],
		TypeTheoryTheorem["honest", right == right, "equalityReflexivity"[right]]
	}, Method -> "Symbolic"]]["Records"]},
	TypeTheoryTheorem[name, #1, #2, "UniverseParameters" -> {}] &[records[HoldComplete["claimed"]]["Type"], records[HoldComplete["honest"]]["Value"]]
]

SetAttributes[namedNumber, HoldRest]
namedNumber[name_String, value_] := With[
	{record = First[TypeTheoryEnvironment[literalBase, {TypeTheoryDefinition["defined", Typed[value, NonNegativeIntegers]]}, Method -> "Symbolic"]]["Records"][HoldComplete["defined"]]},
	TypeTheoryDefinition[name, Typed[#1, #2], "UniverseParameters" -> {}] &[record["Value"], record["Type"]]
]

literalVerdict[result_] := Which[FailureQ[result], First[result], Head[result] === TypeTheoryEnvironment, "accepted", True, result]

(* without a library for this platform the other kernel answers the batch, and no record is left to it *)
literalBatch[declarations_List] := With[{compiled = TypeTheoryEnvironment[literalBase, declarations, Method -> compiledMethod]},
	{
		literalVerdict[compiled],
		If[available, Function[name, First[name]] /@ WolframInstitute`TypeTheory`PackageScope`$recheckedConstants, "no library"],
		literalVerdict[TypeTheoryEnvironment[literalBase, declarations, Method -> "Symbolic"]]
	}
]

rechecked[names___String] := If[available, {names}, "no library"]

VerificationTest[
	With[{big = 2^30750, other = 2^30750 + 1},
		{
			literalBatch[{namedNumber["big", big], claim["t", "big", "big"]}],
			literalBatch[{claim["t", big, big]}],
			literalBatch[{claim["t", big, other]}]
		}
	],
	{{"accepted", rechecked[], "accepted"}, {"accepted", rechecked[], "accepted"}, {"TypeMismatch", rechecked["t"], "TypeMismatch"}},
	TestID -> "A-large-literal-is-an-opaque-constant-of-the-compiled-kernel-one-for-each-value"
]

VerificationTest[
	With[{big = 2^30750, other = 2^30750 + 1, limit = 2^30750, half = 2^30749, root = 2^15375},
		{
			literalBatch[{claim["t", "squared"[root], big]}],
			literalBatch[{claim["t", "squared"[root], other]}],
			literalBatch[{claim["t", "doubled"[half], limit]}],
			literalBatch[{claim["t", "powerOfTwo"[30750], big]}],
			literalBatch[{claim["t", "difference"[big, big], 0]}],
			literalBatch[{claim["t", "difference"[big, other], 1]}]
		}
	],
	{
		{"accepted", rechecked["t"], "accepted"},
		{"TypeMismatch", rechecked["t"], "TypeMismatch"},
		{"accepted", rechecked["t"], "accepted"},
		{"accepted", rechecked["t"], "accepted"},
		{"accepted", rechecked["t"], "accepted"},
		{"TypeMismatch", rechecked["t"], "TypeMismatch"}
	},
	TestID -> "A-record-that-needs-the-value-of-a-large-literal-is-checked-by-the-other-kernel"
]

(* A forged proof about a made-up constant past the limit is refused alike on both paths: the constant is 2^30750, and
   the theorem says it is 2^30750 + 1, with the reflexivity of 2^30750 + 1 for its proof. The compiled kernel leaves the record
   undecided, the kernel of TypeChecking.wl refuses it, and the failure a batch reports is the one the declarations give
   one at a time, by its tag and by its message. *)
VerificationTest[
	With[{made = 2^30750, wrong = 2^30750 + 1},
		With[{withMade = TypeTheoryEnvironment[literalBase, {namedNumber["madeUp", made]}, Method -> "Symbolic"]},
			With[{declarations = {namedNumber["madeUp", made], claimOver[withMade, "forged", "madeUp", wrong]}},
				With[{compiled = TypeTheoryEnvironment[literalBase, declarations, Method -> compiledMethod]},
					With[{left = If[available, Function[name, First[name]] /@ WolframInstitute`TypeTheory`PackageScope`$recheckedConstants, "no library"]},
						With[{single = TypeTheoryEnvironment[literalBase, declarations, Method -> "Symbolic"]},
							{
								Head[withMade],
								literalVerdict[compiled],
								left,
								literalVerdict[single],
								FailureQ[compiled] && FailureQ[single] && ToString[compiled["Message"]] === ToString[single["Message"]]
							}
						]
					]
				]
			]
		]
	],
	{TypeTheoryEnvironment, "TypeMismatch", rechecked["forged"], "TypeMismatch", True},
	TestID -> "A-forged-proof-about-a-made-up-large-constant-is-refused-alike-on-both-paths"
]

(* The compiled kernel computes no literal past 1024 limbs and never wraps: 2^30718 + 2^30718, 2^15359 2^15359 and 2^30719 are
   computed and are not 0; 2^30719 doubled, 2^15360 squared and 2^30720 are past the limit, where 1024 limbs would give 0.
   Such a record is left to the other kernel in any batch; with a constant past the limit in the batch, so is a record
   the compiled kernel refuses, since it may need the constant's value. *)
VerificationTest[
	With[{big = 2^30750, half = 2^30718, most = 2^30719, root = 2^15359, larger = 2^15360},
		{
			literalBatch[{namedNumber["big", big], claim["t", "doubled"[half], 0]}],
			literalBatch[{namedNumber["big", big], claim["t", "doubled"[most], 0]}],
			literalBatch[{namedNumber["big", big], claim["t", "squared"[root], 0]}],
			literalBatch[{namedNumber["big", big], claim["t", "squared"[larger], 0]}],
			literalBatch[{namedNumber["big", big], claim["t", "powerOfTwo"[30719], 0]}],
			literalBatch[{namedNumber["big", big], claim["t", "powerOfTwo"[30720], 0]}],
			literalBatch[{namedNumber["big", big], claim["t", "difference"[3, 5], 1]}],
			literalBatch[{claim["t", "doubled"[half], 0]}],
			literalBatch[{claim["t", "doubled"[most], 0]}],
			literalBatch[{claim["t", "squared"[larger], 0]}],
			literalBatch[{claim["t", "powerOfTwo"[30720], 0]}],
			literalBatch[{claim["t", "difference"[3, 5], 1]}]
		}
	],
	Join[
		ConstantArray[{"TypeMismatch", rechecked["t"], "TypeMismatch"}, 7],
		{
			{"TypeMismatch", rechecked[], "TypeMismatch"},
			{"TypeMismatch", rechecked["t"], "TypeMismatch"},
			{"TypeMismatch", rechecked["t"], "TypeMismatch"},
			{"TypeMismatch", rechecked["t"], "TypeMismatch"},
			{"TypeMismatch", rechecked[], "TypeMismatch"}
		}
	],
	TestID -> "The-compiled-kernel-does-not-wrap-a-literal-past-its-limit"
]

(* The other kernel is asked about a record only where the compiled kernel cannot decide it: a record on which a
   literal passes 1024 limbs, and in an environment with a constant made for a literal past them, a record the compiled
   kernel does not accept. Otherwise such a record is refused by the compiled kernel, and a result past 2^62 within the
   limbs is computed. The compiled kernel goes on after a record checked by the other kernel: a later theorem is
   accepted or refused on its own, and two records may be checked. *)
VerificationTest[
	With[{big = 2^30750, root = 2^15375, over = 2^30719 + 1, within = 2^61 + 1, wide = 2^2500},
		{
			literalBatch[{claim["t", "doubled"[3], 6]}],
			literalBatch[{claim["t", "doubled"[3], 7]}],
			literalBatch[{claim["t", "difference"["doubled"[within], "doubled"[within]], 0]}],
			literalBatch[{claim["t", "difference"["doubled"[within], "doubled"[within]], 1]}],
			literalBatch[{claim["t", "doubled"[wide], 2 wide]}],
			literalBatch[{claim["t", "doubled"[wide], 2 wide + 1]}],
			literalBatch[{claim["t", "difference"["doubled"[over], "doubled"[over]], 0]}],
			literalBatch[{claim["t", "squared"[root], big], claim["u", "doubled"[2], 4]}],
			literalBatch[{claim["t", "squared"[root], big], claim["u", "doubled"[2], 5]}],
			literalBatch[{claim["t", "squared"[root], big], claim["u", "powerOfTwo"[30750], big], claim["v", "doubled"[2], 4]}]
		}
	],
	{
		{"accepted", rechecked[], "accepted"},
		{"TypeMismatch", rechecked[], "TypeMismatch"},
		{"accepted", rechecked[], "accepted"},
		{"TypeMismatch", rechecked[], "TypeMismatch"},
		{"accepted", rechecked[], "accepted"},
		{"TypeMismatch", rechecked[], "TypeMismatch"},
		{"accepted", rechecked["t"], "accepted"},
		{"accepted", rechecked["t"], "accepted"},
		{"TypeMismatch", rechecked["t", "u"], "TypeMismatch"},
		{"accepted", rechecked["t", "u"], "accepted"}
	},
	TestID -> "Only-a-record-the-compiled-kernel-cannot-decide-is-checked-by-the-other-kernel"
]

(* Without a recheck the compiled kernel answers None where it leaves a record undecided, and the other kernel checks
   the environment. The rules of a recursor are checked after every declaration, which a pass that ends at an undecided
   record does not reach: with a recheck that accepts that record alone, a recursor before it whose rule is forged is
   still caught, where taking every constant before the record as it is would have let it pass. *)
VerificationTest[
	If[ ! available,
		{True, None, True},
		With[{big = 2^30750, root = 2^15375},
			{
				named = TypeTheoryEnvironment[literalBase, {namedNumber["big", big], claim["t", "big", "big"]}, Method -> "Symbolic"],
				valued = TypeTheoryEnvironment[literalBase, {claim["t", "squared"[root], big]}, Method -> "Symbolic"]
			},
			With[
				{
					check = WolframInstitute`TypeTheory`PackageScope`compiledKernelCheck,
					position = Length[valued],
					forged = forge[valued, HoldComplete[InductiveRecursor[Or]], Function[record,
						ReplacePart[record, {Key["Rules"], 1, Key["RightHandSide"]} -> application[naturalLiteral[0], naturalLiteral[0]]]
					]]
				},
				{
					MatchQ[check[named], _Success],
					check[valued],
					And[
						MatchQ[check[valued, 0, 0, Function[at, If[at === position, at, Failure["NotTheRecord", <|"Position" -> at|>]]]], _Success],
						FailureQ[check[forged, 0, 0, Function[at, If[at === position, at, Failure["NotTheRecord", <|"Position" -> at|>]]]]]
					]
				}
			]
		]
	],
	{True, None, True},
	TestID -> "An-undecided-record-without-a-recheck-is-None-and-a-recursor-before-it-stays-checked"
]


(* The seed an import gives, a table of terms with the rows their codes and parts make, is used only where each of its
   composite terms is the term its row describes. A theorem of 2 + 2 == 4 declared by the batch path at core level with
   the proof of 5 == 5 is refused under a seed that gives that proof the row of the proof of 4 == 4, as without a seed:
   a message names the seed's position that does not match, 5, and the records' terms are read instead. The honest
   theorem is taken under the honest seed, which passes. Where the paclet has no library there is no program to give
   the seed to, and the test gives the message the program's input gives. *)
seedMismatch = compiledPrivate["seedMismatch"]

VerificationTest[
	Module[{honest, record, proofOfFour, proofOfFive, function, literal, seedOf, declared},
		honest = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["honest", 2 + 2 == 4, "equalityReflexivity"[4]]}];
		record = First[honest]["Records"][HoldComplete["honest"]];
		proofOfFour = record["Value"];
		proofOfFive = proofOfFour /. naturalLiteral[4] -> naturalLiteral[5];
		function = First[proofOfFour];
		literal = Last[proofOfFour];
		seedOf[proof_] := <|
			"Terms" -> {First[function], Last[function], literal, function, proof},
			"Codes" -> {0, 0, 0, 4, 4},
			"Parts" -> {{0, 0, 0}, {0, 0, 0}, {0, 0, 0}, {1, 2, 0}, {4, 3, 0}},
			"Starts" -> {1, 3},
			"Roots" -> {5}
		|>;
		(* the declaration holds its arguments, so the core terms are put in with With *)
		declared[proof_, seed_] := With[{statement = record["Type"]}, Block[{WolframInstitute`TypeTheory`PackageScope`$compiledKernelSeed = seed},
			Replace[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["seeded", statement, proof, "UniverseParameters" -> {}]}, Method -> "Compiled"], {
				failure_Failure :> failure["Tag"],
				_ -> "accepted"
			}]
		]];
		If[! available, Message[WolframInstitute`TypeTheory`PackageScope`$compiledKernelSeed::mismatch, 5]];
		{
			declared[proofOfFive, None],
			declared[proofOfFive, seedOf[proofOfFive]],
			declared[proofOfFour, seedOf[proofOfFour]],
			seedMismatch[seedOf[proofOfFive]],
			seedMismatch[seedOf[proofOfFour]]
		}
	],
	{"TypeMismatch", "TypeMismatch", "accepted", 5, None},
	{WolframInstitute`TypeTheory`PackageScope`$compiledKernelSeed::mismatch},
	TestID -> "A-seed-whose-row-describes-another-term-is-named-and-not-used"
]


(* TypeTheoryCheck rechecks a record the compiled program leaves undecided, as the batch path does: the records before
   it are declared again as the replay declares them, each compared whole, and the record itself with every check of
   the kernel of TypeChecking.wl; the program then goes on after it. Each case gives TypeTheoryCheck's verdict, the
   constants rechecked, and the verdict of the kernel of TypeChecking.wl alone:
   - two records that need the value of a large literal, each rechecked, and the environment checked;
   - a forged proof just after an undecided record: the program leaves it undecided too, as it does every record it
     does not accept in an environment with a large literal, and its recheck refuses it;
   - a definition just before an undecided record with a flag turned, which the program does not read: the recheck
     declares it again and compares it whole, and refuses it. *)
recheckBase[declarations_List] := TypeTheoryEnvironment[literalBase, declarations, Method -> "Symbolic"]

recheckVerdict[result_] := If[MatchQ[result, _Success], "accepted", First[result]]

checkedAndRechecked[environment_] := {
	recheckVerdict[TypeTheoryCheck[environment]],
	If[available, Function[name, First[name]] /@ WolframInstitute`TypeTheory`PackageScope`$recheckedConstants, "no library"],
	recheckVerdict[TypeTheoryCheck[environment, Method -> "Symbolic"]]
}

VerificationTest[
	With[{big = 2^30750, limit = 2^30750, half = 2^30749, root = 2^15375},
		With[
			{
				honest = recheckBase[{claim["t", "squared"[root], big], claim["u", "doubled"[half], limit]}],
				after = recheckBase[{claim["t", "squared"[root], big], claim["w", "doubled"[2], 4]}],
				before = recheckBase[{namedNumber["v", 5], claim["t", "squared"[root], big]}]
			},
			{
				checkedAndRechecked[honest],
				(* w's proof made t's, a proof of another statement *)
				checkedAndRechecked[forge[after, HoldComplete["w"], Function[record, Association[record, "Value" -> First[after]["Records"][HoldComplete["t"]]["Value"]]]]],
				(* v's flag "Instance" turned off where a declaration gives none *)
				checkedAndRechecked[forge[before, HoldComplete["v"], Function[record, Association[record, "Instance" -> False]]]]
			}
		]
	],
	{
		{"accepted", rechecked["t", "u"], "accepted"},
		{"TypeMismatch", rechecked["t"], "TypeMismatch"},
		{"DeclarationMismatch", rechecked[], "DeclarationMismatch"}
	},
	TestID -> "TypeTheoryCheck-rechecks-a-record-left-undecided-and-the-records-on-both-sides-of-it"
]

(* What the rechecks declare is kept from one to the next, and leaves what declaring the records one at a time leaves:
   the store after the rechecks of t and u is the one the replay with full checks makes through u. *)
queriesPrivate[name_String] := Symbol["WolframInstitute`TypeTheory`Checking`Queries`Private`" <> name]

recheckStore[TypeTheoryEnvironment[store_Symbol]] := Function[key, store[key]] /@ {"Records", "Names", "NaturalNumbers", "RewriteRuleIndex", "OverloadIndex", "Library"}

VerificationTest[
	With[{environment = recheckBase[{claim["t", "squared"[2^32], 2^64], claim["u", "doubled"[2^61], 2^62]}]},
		With[
			{
				names = WolframInstitute`TypeTheory`PackageScope`environmentNames[environment],
				empty = WolframInstitute`TypeTheory`PackageScope`emptyEnvironmentOf[WolframInstitute`TypeTheory`PackageScope`environmentRules[environment]]
			},
			With[{t = First[FirstPosition[names, HoldComplete["t"]]], u = First[FirstPosition[names, HoldComplete["u"]]]},
				WolframInstitute`TypeTheory`PackageScope`withStoreCleanup[SameQ[
					recheckStore[queriesPrivate["recheckedPrefix"][environment, queriesPrivate["recheckedPrefix"][environment, empty, 0, t], t, u]],
					recheckStore[queriesPrivate["replayNames"][environment, Take[names, u], Function[{partial, name, record}, queriesPrivate["replayDeclaration"][environment, partial, name -> record]]]]
				]]
			]
		]
	],
	True,
	TestID -> "The-rechecks-leave-what-declaring-the-records-one-at-a-time-leaves"
]


(* Large literals in the compiled program: a literal of 2^62 or more is a chain of limbs of 30 bits there, and every role
   computes on limbs, exactly. Each case is a batch claiming role[x, y] == value, decided by the compiled kernel alone,
   with no record left to the other kernel, and its value plus one, refused by both; past 64 limbs a result is left to
   the other kernel. The roles the libraries do not register are given to axioms, as a registration may. *)
bigBase = TypeTheoryEnvironment[TypeTheoryEnvironment["Integers"], {
	TypeTheoryAxiom["gcdOf", TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryAxiom["log2Of", TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryAxiom["andOf", TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryAxiom["orOf", TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryAxiom["xorOf", TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryAxiom["shiftLeftOf", TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryAxiom["shiftRightOf", TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]],
	TypeTheoryNaturalNumbers[NonNegativeIntegers, "zero", "successor", <|
		"GCD" -> "gcdOf", "Log2" -> "log2Of", "BitAnd" -> "andOf", "BitOr" -> "orOf", "BitXor" -> "xorOf", "ShiftLeft" -> "shiftLeftOf", "ShiftRight" -> "shiftRightOf"
	|>]
}, Method -> "Symbolic"]

bigVerdicts[declarations_List] := {
	literalVerdict[TypeTheoryEnvironment[bigBase, declarations, Method -> compiledMethod]],
	If[available, Function[name, First[name]] /@ WolframInstitute`TypeTheory`PackageScope`$recheckedConstants, "no library"],
	literalVerdict[TypeTheoryEnvironment[bigBase, declarations, Method -> "Symbolic"]]
}

(* the claim of an operation on literals, written with the operation's own head, and its value from Wolfram's integers *)
SetAttributes[bigClaim, HoldFirst]
bigClaim[left_, right_] := claimOver[bigBase, "t", left, right]

bigValues = {0, 1, 2^30 - 1, 2^30, 2^60 + 7, 2^62 - 1, 2^62, 2^62 + 1, 2^64, 2^64 + 3, 3^50, 2^120 - 1, 2^200 + 12345, 10^100}

bigPairs = BlockRandom[SeedRandom[20261113]; RandomChoice[bigValues, {12, 2}]]

(* each case: {name of the operation, its claim of the true value, its claim of the value plus one} *)
bigCases = Join[
	Catenate[Function[pair, With[{x = First[pair], y = Last[pair]},
		{
			{"Plus", bigClaim[x + y, x + y], bigClaim[x + y, x + y + 1]},
			{"Subtract", bigClaim[Subtract[x, y], Max[x - y, 0]], bigClaim[Subtract[x, y], Max[x - y, 0] + 1]},
			{"Times", bigClaim[x y, x y], bigClaim[x y, x y + 1]},
			{"Quotient", bigClaim[Quotient[x, y], If[y == 0, 0, Quotient[x, y]]], bigClaim[Quotient[x, y], If[y == 0, 0, Quotient[x, y]] + 1]},
			{"Mod", bigClaim[Mod[x, y], If[y == 0, x, Mod[x, y]]], bigClaim[Mod[x, y], If[y == 0, x, Mod[x, y]] + 1]},
			{"gcdOf", bigClaim["gcdOf"[x, y], GCD[x, y]], bigClaim["gcdOf"[x, y], GCD[x, y] + 1]},
			{"andOf", bigClaim["andOf"[x, y], BitAnd[x, y]], bigClaim["andOf"[x, y], BitAnd[x, y] + 1]},
			{"orOf", bigClaim["orOf"[x, y], BitOr[x, y]], bigClaim["orOf"[x, y], BitOr[x, y] + 1]},
			{"xorOf", bigClaim["xorOf"[x, y], BitXor[x, y]], bigClaim["xorOf"[x, y], BitXor[x, y] + 1]}
		}
	]] /@ bigPairs],
	Function[x, {"log2Of", bigClaim["log2Of"[x], If[x == 0, 0, BitLength[x] - 1]], bigClaim["log2Of"[x], If[x == 0, 0, BitLength[x] - 1] + 1]}] /@ bigValues,
	Function[pair, With[{x = First[pair], y = Last[pair]}, {"Power", bigClaim[x^y, x^y], bigClaim[x^y, x^y + 1]}]] /@ {{2, 64}, {3, 100}, {2^64, 2}, {10, 100}, {2^62 - 1, 2}},
	Function[pair, With[{x = First[pair], y = Last[pair]}, {"shiftLeftOf", bigClaim["shiftLeftOf"[x, y], x 2^y], bigClaim["shiftLeftOf"[x, y], x 2^y + 1]}]] /@ {{2^62 - 1, 1}, {1, 64}, {3^50, 70}, {2^64, 1800}},
	Function[pair, With[{x = First[pair], y = Last[pair]}, {"shiftRightOf", bigClaim["shiftRightOf"[x, y], Quotient[x, 2^y]], bigClaim["shiftRightOf"[x, y], Quotient[x, 2^y] + 1]}]] /@ {{2^64, 1}, {10^100, 200}, {2^200 + 12345, 199}, {2^62, 70}}
]

VerificationTest[
	Select[
		Function[case, {First[case], bigVerdicts[{Extract[case, 2]}], bigVerdicts[{Last[case]}]}] /@ bigCases,
		Function[result, Rest[result] =!= {{"accepted", If[available, {}, "no library"], "accepted"}, {"TypeMismatch", If[available, {}, "no library"], "TypeMismatch"}}]
	],
	{},
	TimeConstraint -> 3600,
	TestID -> "Every-role-on-large-literals-is-decided-by-the-compiled-kernel-alone"
]

(* past 1024 limbs a result is no literal of the program: the record is left to the other kernel, which decides it *)
VerificationTest[
	With[{power = 2^30750, shifted = 2^30764, square = 2^30800, half = 2^15400, big = 2^64, mid = 2^2500, midRoot = 2^1250},
		{
			bigVerdicts[{bigClaim[2^2500, mid]}],
			bigVerdicts[{bigClaim[midRoot midRoot, mid]}],
			bigVerdicts[{bigClaim[midRoot midRoot, mid + 1]}],
			bigVerdicts[{bigClaim[2^30750, power]}],
			bigVerdicts[{bigClaim["shiftLeftOf"[big, 30700], shifted]}],
			bigVerdicts[{bigClaim[half half, square]}]
		}
	],
	Join[
		{
			{"accepted", If[available, {}, "no library"], "accepted"},
			{"accepted", If[available, {}, "no library"], "accepted"},
			{"TypeMismatch", If[available, {}, "no library"], "TypeMismatch"}
		},
		ConstantArray[{"accepted", If[available, {"t"}, "no library"], "accepted"}, 3]
	],
	TestID -> "A-result-past-1024-limbs-is-left-to-the-other-kernel"
]

(* forged chain rows, refused by the guard before the program and by the program alone: a limb of 2^30, a top chain row
   whose limbs are both 0, a large literal of value below 2^62, and a chain row as a part of a term *)
VerificationTest[
	If[ available,
		(* the literals go in as values: claim holds its arguments, and 2^64 written there is a power, not a literal *)
		With[{input = With[{root = 2^32, big = 2^64}, compiledPrivate["environmentInput"][recheckBase[{claim["t", "squared"[root], big]}], 0, 0, 1]]},
			With[
				{
					nodes = Normal[input["Nodes"]],
					big = First[FirstPosition[Normal[input["Nodes"]][[All, 1]], 11]],
					top = First[FirstPosition[Normal[input["Nodes"]], {12, _, _, 0}, {0}, {1}]],
					limb = First[FirstPosition[Normal[input["Nodes"]][[All, 1]], 12]]
				},
				Function[forgedNodes, With[{forged = Append[input, "Nodes" -> Developer`ToPackedArray[forgedNodes]]}, {compiledPrivate["programInputQ"][forged], programStatus[forged]}]] /@ {
					(* a limb of 2^30 *)
					ReplacePart[nodes, {limb, 2} -> 2^30],
					(* a top chain row whose limbs are both 0 *)
					ReplacePart[nodes, {{top, 2} -> 0, {top, 3} -> 0}],
					(* a large literal over a chain of one row, of value below 2^62 *)
					ReplacePart[nodes, {big, 2} -> top],
					(* a chain row as the argument of an application after it *)
					ReplacePart[nodes, {First[Select[Flatten[Position[nodes[[All, 1]], 4]], Function[row, row > limb]]], 3} -> limb]
				}
			]
		],
		ConstantArray[{False, 12}, 4]
	],
	ConstantArray[{False, 12}, 4],
	TestID -> "A-forged-chain-of-limbs-is-refused-by-the-guard-and-by-the-program"
]


(* The theorems and opaque constants a check takes as given enter the compiled kernel's input without their values. The
   program reads a theorem's or an opaque constant's value only where it checks that constant, and refuses one without a
   value there; a given one it declares as it is. Each row it reads of a checked constant is the one it reads with the
   values in, its terms read back from the rows; every row keeps its kind; a given theorem or opaque constant has 0 for
   its value, where it has its proof with the values in; and the program accepts both inputs. *)
givenBase = TypeTheoryEnvironment[prelude, {
	TypeTheoryAxiom["assumed", 1 + 1 == 2],
	TypeTheoryTheorem["given", 2 + 2 == 4, "equalityReflexivity"[4]],
	TypeTheoryTheorem["onAxiom", 1 + 1 == 2, "assumed"],
	TypeTheoryDefinition["secret", Typed[5, NonNegativeIntegers], "Opaque" -> True],
	TypeTheoryDefinition["two", Typed[2, NonNegativeIntegers]]
}, Method -> "Symbolic"]

givenBatch = {
	TypeTheoryTheorem["usesGiven", 2 + 2 == 4, "given"],
	TypeTheoryTheorem["usesAxiom", 1 + 1 == 2, "onAxiom"],
	TypeTheoryTheorem["unfolds", "two" == 2, "equalityReflexivity"[2]]
}

givenInput[omit_] := Block[{WolframInstitute`TypeTheory`PackageScope`$omitGivenProofs = omit},
	compiledPrivate["environmentInput"][
		TypeTheoryEnvironment[givenBase, givenBatch, Method -> "Symbolic"],
		Length[givenBase],
		Symbol["WolframInstitute`TypeTheory`Checking`Declarations`Private`registrationCount"][givenBase],
		1
	]
]

(* a row's term or level read back from the rows, the rows' own numbers left out *)
inputLevel[levels_, row_Integer] := With[{level = levels[[row]]}, Switch[First[level],
	3, {3, inputLevel[levels, level[[2]]], level[[3]]},
	4 | 5 | 6, {First[level], inputLevel[levels, level[[2]]], inputLevel[levels, level[[3]]]},
	_, level
]]
inputTerm[_, _, 0] := 0
inputTerm[nodes_, levels_, row_Integer] := With[{node = nodes[[row]]}, Switch[First[node],
	2, {2, inputLevel[levels, node[[2]]]},
	3, {3, node[[2]], inputLevel[levels, node[[3]]]},
	4 | 5 | 6, {First[node], inputTerm[nodes, levels, node[[2]]], inputTerm[nodes, levels, node[[3]]]},
	7, {7, inputTerm[nodes, levels, node[[2]]], inputTerm[nodes, levels, node[[3]]], inputTerm[nodes, levels, node[[4]]]},
	9 | 12, {First[node], node[[2]], node[[3]], inputTerm[nodes, levels, node[[4]]]},
	11, {11, inputTerm[nodes, levels, node[[2]]]},
	_, node
]]

(* a checked constant's row with its type, value and universe parameters read back *)
checkedRow[input_, position_Integer] := With[{nodes = Normal[input["Nodes"]], levels = Normal[input["Levels"]], row = Normal[input["Constants"]][[position]]},
	ReplacePart[row, {2 -> inputTerm[nodes, levels, row[[2]]], 3 -> inputTerm[nodes, levels, row[[3]]], 4 -> inputLevel[levels, row[[4]]]}]
]

VerificationTest[
	With[{on = givenInput[True], off = givenInput[False]},
		With[
			{
				checked = Select[Normal[on["Order"]], Positive],
				provedGiven = Select[-Select[Normal[on["Order"]], Negative], Function[position, MemberQ[{3, 4}, Normal[on["Constants"]][[position, 1]]]]]
			},
			{
				TrueQ[WolframInstitute`TypeTheory`PackageScope`$omitGivenProofs],
				Length[on["Nodes"]] < Length[off["Nodes"]],
				on["Order"] === off["Order"] && on["Names"] === off["Names"],
				Normal[on["Constants"]][[All, 1]] === Normal[off["Constants"]][[All, 1]],
				Function[position, checkedRow[on, position]] /@ checked === Function[position, checkedRow[off, position]] /@ checked,
				Length[provedGiven] > 3 && Union[Normal[on["Constants"]][[provedGiven, 3]]] === {0} && Min[Normal[off["Constants"]][[provedGiven, 3]]] > 0,
				If[available, {programStatus[on], programStatus[off]}, {0, 0}]
			}
		]
	],
	{True, True, True, True, True, True, {0, 0}},
	TestID -> "The-given-proofs-are-left-out-of-the-compiled-kernel's-input"
]

(* A batch on constants taken as given: it gives the records it gives with the values in and with the other kernel, and
   so the axioms each of its constants depends on; a forged proof in it is refused, and a theorem that needs the value
   of a given opaque constant is refused, as before, on every path. *)
givenVerdict[result_] := Which[FailureQ[result], First[result], Head[result] === TypeTheoryEnvironment, "accepted", True, result]

VerificationTest[
	With[
		{
			omitted = TypeTheoryEnvironment[givenBase, givenBatch, Method -> compiledMethod],
			kept = Block[{WolframInstitute`TypeTheory`PackageScope`$omitGivenProofs = False}, TypeTheoryEnvironment[givenBase, givenBatch, Method -> compiledMethod]],
			symbolic = TypeTheoryEnvironment[givenBase, givenBatch, Method -> "Symbolic"]
		},
		{
			First[omitted]["Records"] === First[kept]["Records"] === First[symbolic]["Records"],
			Function[environment, Block[{$TypeTheoryEnvironment = environment}, Keys[TypeTheoryAxiomClosure[TypeTheoryTerm["usesAxiom"]]]]] /@ {omitted, kept, symbolic},
			Function[method, givenVerdict[TypeTheoryEnvironment[givenBase, {TypeTheoryTheorem["wrong", 2 + 2 == 5, "given"]}, Method -> method]]] /@ {compiledMethod, "Symbolic"},
			Function[method, givenVerdict[TypeTheoryEnvironment[givenBase, {TypeTheoryTheorem["opened", "secret" == 5, "equalityReflexivity"[5]]}, Method -> method]]] /@ {compiledMethod, "Symbolic"}
		}
	],
	{True, ConstantArray[{"assumed"}, 3], {"TypeMismatch", "TypeMismatch"}, {"TypeMismatch", "TypeMismatch"}},
	TestID -> "A-batch-on-given-constants-gives-the-records-and-axioms-it-gives-with-their-proofs"
]

(* eta for a proposition's structure whose fields are all proofs, as in TypeChecking.wlt: both kernels check that the
   decoder through the proof a theorem gives is the identity, and both refuse the statement forged to another value *)
VerificationTest[
	With[
		{
			both = TypeTheoryEnvironment["Prelude", {
				TypeTheoryInductiveType["Both", ForAll[{Typed["P", TypeUniverse[0]], Typed["Q", TypeUniverse[0]]}, TypeUniverse[0]], {
					"bothIntroduction" -> ForAll[{Typed["P", TypeUniverse[0]], Typed["Q", TypeUniverse[0]], Typed["l", "P"], Typed["r", "Q"]}, Construct["Both", "P", "Q"]]
				}, "Parameters" -> 2],
				TypeTheoryInductiveType["R", TypeUniverse[1], {"rMake" -> ForAll[{Typed[n, NonNegativeIntegers], Typed[p, Construct["Both", n == n, n == n]]}, "R"]}],
				TypeTheoryTheorem["rProof", ForAll[{Typed[n, NonNegativeIntegers]}, Construct["Both", n == n, n == n]],
					Function[{Typed[n, NonNegativeIntegers]}, "bothIntroduction"[n == n, n == n, "equalityReflexivity"[n], "equalityReflexivity"[n]]]
				],
				TypeTheoryDefinition["rDecode", Typed[
					Function[{Typed[x, "R"]}, InductiveRecursor["R"][
						Function[{Typed[t, "R"]}, "R"],
						Function[{Typed[n, NonNegativeIntegers], Typed[p, Construct["Both", n == n, n == n]]},
							InductiveRecursor["Both"][n == n, n == n, Function[{Typed[t, Construct["Both", n == n, n == n]]}, "R"],
								Function[{Typed[l, n == n], Typed[r, n == n]}, "rMake"[n, "bothIntroduction"[n == n, n == n, l, r]]],
								"rProof"[n]
							]
						],
						x
					]],
					"R" -> "R"
				]],
				TypeTheoryTheorem["rDecodeInverse", ForAll[{Typed[x, "R"]}, "rDecode"[x] == x], Function[{Typed[x, "R"]}, "equalityReflexivity"[x]]]
			}]
		},
		{
			bothKernels[both],
			First @ TypeTheoryEnvironment[both, {TypeTheoryTheorem["rDecodeForged", ForAll[{Typed[x, "R"]}, "rDecode"[x] == "rMake"[0, "rProof"[0]]], Function[{Typed[x, "R"]}, "equalityReflexivity"[x]]]}],
			First @ TypeTheoryEnvironment[both, {TypeTheoryTheorem["rDecodeForged", ForAll[{Typed[x, "R"]}, "rDecode"[x] == "rMake"[0, "rProof"[0]]], Function[{Typed[x, "R"]}, "equalityReflexivity"[x]]]}, Method -> compiledMethod]
		}
	],
	{{"EnvironmentChecked", "EnvironmentChecked"}, "TypeMismatch", "TypeMismatch"},
	TestID -> "Both-kernels-compute-a-match-on-a-proof-of-a-conjunction-that-a-theorem-gives"
]

(* no eta for a proposition with a data field, nor for an indexed and recursive family of proofs, as in
   TypeChecking.wlt: both kernels check the environment, and both refuse the statement that the family's match on the
   proof a theorem gives unrolls to its case *)
VerificationTest[
	With[
		{
			others = TypeTheoryEnvironment["Prelude", {
				TypeTheoryInductiveType["Some", TypeUniverse[0], {"someIntroduction" -> ForAll[{Typed[n, NonNegativeIntegers], Typed[h, n == n]}, "Some"]}],
				TypeTheoryTheorem["someProof", "Some", "someIntroduction"[0, "equalityReflexivity"[0]]],
				TypeTheoryInductiveType["Accessible", ForAll[{Typed[x, NonNegativeIntegers]}, TypeUniverse[0]], {
					"accessibleIntroduction" -> ForAll[{Typed[x, NonNegativeIntegers], Typed[h, ForAll[{Typed[y, NonNegativeIntegers], Typed[f, False]}, Construct["Accessible", y]]]}, Construct["Accessible", x]]
				}, "Parameters" -> 0],
				TypeTheoryTheorem["accessibleZero", Construct["Accessible", 0],
					"accessibleIntroduction"[0, Function[{Typed[y, NonNegativeIntegers], Typed[f, False]}, InductiveRecursor[False][Function[{Typed[t, False]}, Construct["Accessible", y]], f]]]
				]
			}]
		},
		{
			bothKernels[others],
			First @ TypeTheoryEnvironment[others, {TypeTheoryTheorem["accessibleUnrolls", InductiveRecursor["Accessible"][
					Function[{Typed[x, NonNegativeIntegers], Typed[a, Construct["Accessible", x]]}, NonNegativeIntegers],
					Function[{Typed[x, NonNegativeIntegers], Typed[h, ForAll[{Typed[y, NonNegativeIntegers], Typed[f, False]}, Construct["Accessible", y]]], Typed[r, ForAll[{Typed[y, NonNegativeIntegers], Typed[f, False]}, NonNegativeIntegers]]}, 7],
					0,
					"accessibleZero"
				] == 7, "equalityReflexivity"[7]]}],
			First @ TypeTheoryEnvironment[others, {TypeTheoryTheorem["accessibleUnrolls", InductiveRecursor["Accessible"][
					Function[{Typed[x, NonNegativeIntegers], Typed[a, Construct["Accessible", x]]}, NonNegativeIntegers],
					Function[{Typed[x, NonNegativeIntegers], Typed[h, ForAll[{Typed[y, NonNegativeIntegers], Typed[f, False]}, Construct["Accessible", y]]], Typed[r, ForAll[{Typed[y, NonNegativeIntegers], Typed[f, False]}, NonNegativeIntegers]]}, 7],
					0,
					"accessibleZero"
				] == 7, "equalityReflexivity"[7]]}, Method -> compiledMethod]
		}
	],
	{{"EnvironmentChecked", "EnvironmentChecked"}, "TypeMismatch", "TypeMismatch"},
	TestID -> "Both-kernels-leave-a-match-on-a-proposition-with-data-or-on-an-indexed-recursive-family-alone"
]

(* Check the thresholds without allocating large inputs. Force the two extreme table sizes on the
   same small environment and check that a retry preserves the selected size. *)
VerificationTest[
	Module[
		{
			exponent = compiledPrivate["universeCacheExponent"], encode = compiledPrivate["environmentInput"],
			check = compiledPrivate["compiledCheckWith"], settingsFor = compiledPrivate["compiledRunSettings"],
			honest, forged, extended, sized, retryPreservesSize, checkProof
		},
		honest = encode[prelude, 0, 0, 1];
		forged = encode[forge[prelude, HoldComplete["additionZeroLeft"], Function[record, Association[record, "Value" -> naturalLiteral[0]]]], 0, 0, 1];
		extended = Developer`ToPackedArray[Join[ReplacePart[Normal[honest["Settings"]], 8 -> 21], {17, 500}]];
		sized[input_, bits_] := Append[input, "Settings" -> Developer`ToPackedArray[ReplacePart[Normal[input["Settings"]], 8 -> bits]]];
		checkProof[input_] := check[compiledPrivate["compiledKernelFunction"][], input, 1];
		retryPreservesSize[input_, bits_] := Module[{calls = {}, retry, verdict},
			retry[_, _, _, _, _, settings_] := (
				AppendTo[calls, settings[[8]]];
				If[Length[calls] == 1, {22, 1, 0, 0, 0, 0}, {0, 0, 0, 0, 0, 0}]
			);
			verdict = check[retry, input, 1];
			MatchQ[verdict, _Success] && calls === {bits, bits}
		];
		And[
			exponent /@ {2^20, 2^20 + 1, 2^21, 2^21 + 1, 2^24} === {20, 21, 21, 22, 22},
			honest["Settings"][[8]] === 20,
			settingsFor[Append[honest, "Settings" -> extended]] === extended,
			AllTrue[{20, 22}, Function[bits,
				retryPreservesSize[sized[honest, bits], bits] && (! available || (
					MatchQ[checkProof[sized[honest, bits]], Success["EnvironmentChecked", _]] &&
					MatchQ[checkProof[sized[forged, bits]], Failure["TypeMismatch", _]]
				))
			]]
		]
	],
	True,
	TestID -> "Universe-cache-sizing-preserves-explicit-settings-retries-and-proof-checks"
]

(* an eCapacity retry keeps Settings packed so programInputQ accepts the retried input instead of returning None,
   scales capacities by 2 and memoBits by +1 (capped at 25), and still refuses failures on the retried run *)
VerificationTest[
	With[
		{
			input = WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`environmentInput[matrixEnvironment, 0, 0, 1],
			checkWith = WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`compiledCheckWith
		},
		Module[{calls = {}, mockAccept, mockReject, accepted, rejected},
			mockAccept[_, _, _, _, _, settings_] := (
				AppendTo[calls, {Developer`PackedArrayQ[settings, Integer, 1], settings[[{1, 2, 10, 11}]], settings[[7]]}];
				If[Length[calls] == 1, {22, 1, 0, 0, 0, 0}, {0, 0, 0, 0, 0, 0}]
			);
			mockReject[_, _, _, _, _, settings_] := If[settings[[1]] == input["Settings"][[1]], {22, 1, 0, 0, 0, 0}, {1, 1, 0, 0, 0, 0}];
			accepted = checkWith[mockAccept, input, 1];
			rejected = checkWith[mockReject, input, 1];
			{
				MatchQ[accepted, Success["EnvironmentChecked", _]],
				Length[calls],
				calls[[2, 1]],
				calls[[2, 2]] === 2 calls[[1, 2]],
				calls[[2, 3]] === Min[calls[[1, 3]] + 1, 25],
				MatchQ[rejected, Failure["TypeMismatch", _]]
			}
		]
	],
	{True, 2, True, True, True, True},
	TestID -> "A-capacity-retry-keeps-settings-packed-and-still-refuses-failures"
]

(* A pass out of room has declared the constants of a prefix of the order: the pass again with twice the room takes them
   as they are, but for the recursors, whose rules are checked after every declaration, and checks the rest. A proof
   forged after the prefix is refused by the pass again as by the kernel of TypeChecking.wl. *)
VerificationTest[
	If[ ! available,
		{True, True, 2, True, True, True, 2, "TypeMismatch"},
		Module[
			{
				function = compiledPrivate["compiledKernelFunction"][], input = compiledPrivate["environmentInput"][matrixEnvironment, 0, 0, 1],
				orders = {}, recording, roomed, room, declared, verdict, calls, first, second, recursors, forged, forgedVerdict, forgedCalls
			},
			recording[nodes_, levels_, constants_, flat_, order_, settings_] := (AppendTo[orders, Normal[order]]; function[nodes, levels, constants, flat, order, settings]);
			roomed[given_, nodes_] := Append[given, "Settings" -> Developer`ToPackedArray[ReplacePart[Normal[given["Settings"]], 1 -> nodes]]];
			declared[given_] := Replace[function[given["Nodes"], given["Levels"], given["Constants"], given["Flat"], given["Order"], compiledPrivate["compiledRunSettings"][given]], {
				{status_, _, _, _, _, _, _, _, _, _, count_, ___} :> {status, count}}];
			room = SelectFirst[Length[input["Nodes"]] + {50, 100, 200, 500}, Function[nodes, MatchQ[declared[roomed[input, nodes]], {22 | 23 | 24 | 25, count_ /; 0 < count < Length[input["Order"]]}]], 0];
			verdict = compiledPrivate["compiledCheckWith"][recording, roomed[input, room], 1];
			calls = Length[orders];
			{first, second} = Take[PadRight[orders, 2, {{}}], 2];
			recursors = compiledPrivate["recursorPositions"][input];
			forged = compiledPrivate["environmentInput"][forge[matrixEnvironment, HoldComplete["usesTwo"], Function[record,
				Association[record, "Value" -> Replace[record["Value"], naturalLiteral[2] -> naturalLiteral[3], {0, Infinity}]]]], 0, 0, 1];
			orders = {};
			forgedVerdict = compiledPrivate["compiledCheckWith"][recording, roomed[forged, room], 1];
			forgedCalls = Length[orders];
			With[{count = Last[declared[roomed[input, room]]]},
				{
					room > 0,
					MatchQ[verdict, Success["EnvironmentChecked", _]],
					calls,
					Abs[second] === first && Drop[second, count] === Drop[first, count],
					Select[Take[second, count], Positive] === Select[Take[first, count], Function[index, KeyExistsQ[recursors, index]]],
					Select[Take[second, count], Positive] =!= {},
					forgedCalls,
					forgedVerdict["Tag"]
				}
			]
		]
	],
	{True, True, 2, True, True, True, 2, "TypeMismatch"},
	TestID -> "A-capacity-retry-takes-the-declared-prefix-as-it-is-and-checks-the-rest"
]

(* Batched lambda, dependent-function and chained local-definition telescopes:
   - a 60-binder dependent lambda telescope (lam (x_0 : Nat) (p_0 : x_0 == x_0) ... ) exercises arenaLambdaType,
     arenaAbstractFVars and arenaFunctionTypeSort; both kernels accept the honest term and reject a forged body;
   - a 40-binder chained let telescope where each v_j refers to x_{j-1} exercises arenaLocalDefinitionType and
     lazy recursive arenaSubstFVars (so no dangling fvar escapes into the returned type); both accept honest and reject forged;
   - a 160-binder nested lambda where the same inner bound variable occurs across 160 depths verifies memo hash scattering. *)
lambdaAbstraction = Symbol["WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction"]
dependentFunctionType = Symbol["WolframInstitute`TypeTheory`PackageScope`dependentFunctionType"]
localDefinition = Symbol["WolframInstitute`TypeTheory`PackageScope`localDefinition"]

VerificationTest[
	Module[
		{
			nat = constantReference[HoldComplete[NonNegativeIntegers], {}],
			eq = constantReference[HoldComplete[Equal], {1}],
			refl = constantReference[HoldComplete["equalityReflexivity"], {1}],
			plus = constantReference[HoldComplete[Plus], {}],
			eqApp, reflApp, addApp, lamType, lamBody, lamWrong, letType, letBody, letWrong, deepLamType, deepLamBody,
			honestEnv, forgedLamEnv, forgedLetEnv
		},
		eqApp[a_, b_] := Construct[application, Construct[application, Construct[application, eq, nat], a], b];
		reflApp[a_] := Construct[application, Construct[application, refl, nat], a];
		addApp[a_, b_] := Construct[application, Construct[application, plus, a], b];
		(* 30 pairs of (x_i : Nat, p_i : x_i == x_i) = 60 consecutive dependent binders; body returns p_0 : x_0 == x_0 *)
		lamType = Fold[
			Function[{acc, idx},
				Construct[dependentFunctionType, HoldComplete["x"], nat,
					Construct[dependentFunctionType, HoldComplete["p"], eqApp[boundVariable[0], boundVariable[0]], acc, "Explicit"],
					"Explicit"
				]
			],
			eqApp[boundVariable[59], boundVariable[59]],
			Range[30]
		];
		lamBody = Fold[
			Function[{acc, idx},
				Construct[lambdaAbstraction, HoldComplete["x"], nat,
					Construct[lambdaAbstraction, HoldComplete["p"], eqApp[boundVariable[0], boundVariable[0]], acc, "Explicit"],
					"Explicit"
				]
			],
			boundVariable[58],
			Range[30]
		];
		lamWrong = Fold[
			Function[{acc, idx},
				Construct[lambdaAbstraction, HoldComplete["x"], nat,
					Construct[lambdaAbstraction, HoldComplete["p"], eqApp[boundVariable[0], boundVariable[0]], acc, "Explicit"],
					"Explicit"
				]
			],
			boundVariable[0],
			Range[30]
		];
		(* 40 chained local definitions: x_0 := 1, x_j := x_{j-1} + 1; body has dependent type x_39 == 40 *)
		letType = eqApp[naturalLiteral[40], naturalLiteral[40]];
		letBody = Construct[localDefinition, HoldComplete["z"], nat, naturalLiteral[1],
			Nest[
				Function[inner, Construct[localDefinition, HoldComplete["z"], nat, addApp[boundVariable[0], naturalLiteral[1]], inner]],
				reflApp[boundVariable[0]],
				39
			]
		];
		letWrong = Construct[localDefinition, HoldComplete["z"], nat, naturalLiteral[1],
			Nest[
				Function[inner, Construct[localDefinition, HoldComplete["z"], nat, addApp[boundVariable[0], naturalLiteral[1]], inner]],
				reflApp[naturalLiteral[41]],
				39
			]
		];
		(* 160 nested lambdas where the inner body references bound variables across 160 distinct depths *)
		deepLamType = Nest[
			Function[inner, Construct[dependentFunctionType, HoldComplete["d"], nat, inner, "Explicit"]],
			nat,
			160
		];
		deepLamBody = Nest[
			Function[inner, Construct[lambdaAbstraction, HoldComplete["d"], nat, inner, "Explicit"]],
			Fold[addApp, boundVariable[159], boundVariable /@ Range[0, 158]],
			160
		];
		honestEnv = TypeTheoryEnvironment[prelude, {
			TypeTheoryTheorem["deepLamTelescope", #1, #2, "UniverseParameters" -> {}] &[lamType, lamBody],
			TypeTheoryTheorem["chainedLetTelescope", #1, #2, "UniverseParameters" -> {}] &[letType, letBody],
			TypeTheoryDefinition["deepBVarScatter", Typed[#2, #1], "UniverseParameters" -> {}] &[deepLamType, deepLamBody]
		}, Method -> compiledMethod];
		forgedLamEnv = TypeTheoryEnvironment[prelude, {
			TypeTheoryTheorem["forgedLamTelescope", #1, #2, "UniverseParameters" -> {}] &[lamType, lamWrong]
		}, Method -> compiledMethod];
		forgedLetEnv = TypeTheoryEnvironment[prelude, {
			TypeTheoryTheorem["forgedLetTelescope", #1, #2, "UniverseParameters" -> {}] &[letType, letWrong]
		}, Method -> compiledMethod];
		{
			If[Head[honestEnv] === TypeTheoryEnvironment, bothKernels[honestEnv], honestEnv],
			First[forgedLamEnv],
			First[forgedLetEnv]
		}
	],
	{{"EnvironmentChecked", "EnvironmentChecked"}, "TypeMismatch", "TypeMismatch"},
	TestID -> "Batched-lambda-pi-and-chained-let-telescopes-check-and-reject-forgeries"
]

(* Memo overflow returns eCapacity cleanly instead of hanging, and compiledCheckWith retries with a larger memo table *)
VerificationTest[
	If[ ! available,
		{True, True},
		With[{input = compiledPrivate["environmentInput"][matrixEnvironment, 0, 0, 1]},
			With[{tinyMemo = Append[input, "Settings" -> Developer`ToPackedArray[ReplacePart[Normal[input["Settings"]], 7 -> 5]]]},
				{
					programStatus[tinyMemo] === 22,
					MatchQ[compiledPrivate["compiledCheckWith"][compiledPrivate["compiledKernelFunction"][], tinyMemo, 1], Success["EnvironmentChecked", _]]
				}
			]
		]
	],
	{True, True},
	TestID -> "Memo-overflow-returns-eCapacity-and-succeeds-on-retry"
]

(* Forced intra-declaration scratch compaction (settings[[14]] = 200):
   - a recursive natural-number definition allocates >1,000 scratch nodes inside arenaWhnfCore so settings[[14]] = 200
     triggers multiple intra-declaration compactions (epoch >= 4);
   - >2^62 big-literal arithmetic and universe-polymorphic scratch levels created before compaction (TypeUniverse[u + 2])
     survive compaction and still hash-cons identically in hLevelTableBase afterwards;
   - forged proofs of both the arithmetic and polymorphic statements are still rejected after compaction. *)
VerificationTest[
	If[ ! available,
		{True, True, True, True, True},
		Module[
			{
				compEnv, forgedArith, forgedPoly, runCompact, resHonest, resArith, resPoly
			},
			compEnv = TypeTheoryEnvironment[literalBase, {
				TypeTheoryDefinition["polyId", Typed[Function[{Typed[A, TypeUniverse[u + 1]], Typed[x, A]}, x], ForAll[{Typed[A, TypeUniverse[u + 1]]}, A -> A]]],
				TypeTheoryDefinition["stepSum", Typed[
					Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
						Function[{Typed[k, NonNegativeIntegers]}, NonNegativeIntegers],
						2^70,
						Function[{Typed[k, NonNegativeIntegers], Typed[acc, NonNegativeIntegers]}, acc + 1],
						n
					]],
					NonNegativeIntegers -> NonNegativeIntegers
				]],
				TypeTheoryTheorem["compactBig", "stepSum"[150] == 2^70 + 150, "equalityReflexivity"[2^70 + 150]],
				TypeTheoryTheorem["compactPoly",
					ForAll[{Typed[A, TypeUniverse[u + 2]], Typed[x, A]}, "stepSum"[150] == 2^70 + 150 && "polyId"[A, x] == x],
					Function[{Typed[A, TypeUniverse[u + 2]], Typed[x, A]}, "andIntroduction"["equalityReflexivity"[2^70 + 150], "equalityReflexivity"[x]]]
				]
			}, Method -> "Symbolic"];
			forgedArith = forge[compEnv, HoldComplete["compactBig"], Function[record,
				Association[record, "Value" -> First[TypeTheoryEnvironment[literalBase, {TypeTheoryTheorem["w", 2^70 + 151 == 2^70 + 151, "equalityReflexivity"[2^70 + 151]]}, Method -> "Symbolic"]]["Records"][HoldComplete["w"]]["Value"]]
			]];
			forgedPoly = forge[compEnv, HoldComplete["compactPoly"], Function[record,
				Association[record, "Value" -> First[compEnv]["Records"][HoldComplete["compactBig"]]["Value"]]
			]];
			runCompact[env_] := With[{input = compiledPrivate["environmentInput"][env, 0, 0, 1]},
				compiledPrivate["compiledKernelFunction"][][
					input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"],
					Developer`ToPackedArray[Join[Normal[input["Settings"]], {0, 200}]]
				]
			];
			resHonest = runCompact[compEnv];
			resArith = runCompact[forgedArith];
			resPoly = runCompact[forgedPoly];
			{
				resHonest[[1]] === 0,
				resHonest[[15]] >= 4,
				resArith[[1]] =!= 0,
				resPoly[[1]] =!= 0,
				bothKernels[compEnv] === {"EnvironmentChecked", "EnvironmentChecked"}
			}
		]
	],
	{True, True, True, True, True},
	TestID -> "Intra-declaration-scratch-compaction-preserves-levels-big-literals-and-rejects-forgeries"
]

(* Zero-root scratch rollback across sibling arguments in arenaSpineType (settings[[14]] = 1):
   sibling 1 allocates fvar 1 with type NonNegativeIntegers (or let-value 3) and rolls back hLctx to 0;
   sibling 2 reuses fvar 1 with type Booleans (or let-value 4). The honest declaration passes across rollback,
   while forged second siblings that could only check with sibling 1's stale fvar type or let-value are rejected. *)
VerificationTest[
	If[ ! available,
		{True, True, True, True, True},
		Module[
			{
				nat = constantReference[HoldComplete[NonNegativeIntegers], {}],
				bool = constantReference[HoldComplete[Booleans], {}],
				eq = constantReference[HoldComplete[Equal], {1}],
				refl = constantReference[HoldComplete["equalityReflexivity"], {1}],
				eqApp, reflApp, letSib1, letSib2Honest, letSib2Forged,
				rollBase, rollHonest, rollForgedType, rollForgedLet, runRoll, resH, resFT, resFL
			},
			eqApp[a_, b_] := Construct[application, Construct[application, Construct[application, eq, nat], a], b];
			reflApp[a_] := Construct[application, Construct[application, refl, nat], a];
			letSib1 = Construct[localDefinition, HoldComplete["z"], nat, naturalLiteral[3], reflApp[boundVariable[0]]];
			letSib2Honest = Construct[localDefinition, HoldComplete["z"], nat, naturalLiteral[4], reflApp[boundVariable[0]]];
			letSib2Forged = Construct[localDefinition, HoldComplete["z"], nat, naturalLiteral[4], reflApp[boundVariable[0]]];
			rollBase = TypeTheoryEnvironment[prelude, {
				TypeTheoryAxiom["pairTypes", TypeSpecifier[{NonNegativeIntegers -> NonNegativeIntegers, Booleans -> Booleans} -> NonNegativeIntegers]],
				TypeTheoryAxiom["pairTypesWrong", TypeSpecifier[{NonNegativeIntegers -> NonNegativeIntegers, Booleans -> NonNegativeIntegers} -> NonNegativeIntegers]],
				TypeTheoryAxiom["pairLets", TypeSpecifier[{3 == 3, 4 == 4} -> NonNegativeIntegers]],
				TypeTheoryAxiom["pairLetsWrong", TypeSpecifier[{3 == 3, 3 == 3} -> NonNegativeIntegers]]
			}, Method -> "Symbolic"];
			rollHonest = TypeTheoryEnvironment[rollBase, {
				TypeTheoryDefinition["sibTypesOk", Typed[
					"pairTypes"[Function[{Typed[x, NonNegativeIntegers]}, x], Function[{Typed[y, Booleans]}, y]],
					NonNegativeIntegers
				]],
				TypeTheoryDefinition["sibLetsOk", Typed[#1, #2], "UniverseParameters" -> {}] &[
					Construct[application, Construct[application, constantReference[HoldComplete["pairLets"], {}], letSib1], letSib2Honest],
					nat
				]
			}, Method -> "Symbolic"];
			rollForgedType = forge[rollHonest, HoldComplete["sibTypesOk"], Function[record,
				Association[record, "Value" -> (record["Value"] /. HoldComplete["pairTypes"] -> HoldComplete["pairTypesWrong"])]
			]];
			rollForgedLet = forge[rollHonest, HoldComplete["sibLetsOk"], Function[record,
				Association[record, "Value" -> Construct[application, Construct[application, constantReference[HoldComplete["pairLetsWrong"], {}], letSib1], letSib2Forged]]
			]];
			runRoll[env_] := With[{input = compiledPrivate["environmentInput"][env, Length[rollBase], 0, 1]},
				compiledPrivate["compiledKernelFunction"][][
					input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"],
					Developer`ToPackedArray[Join[Normal[input["Settings"]], {0, 1}]]
				]
			];
			resH = runRoll[rollHonest];
			resFT = runRoll[rollForgedType];
			resFL = runRoll[rollForgedLet];
			{
				resH[[1]] === 0,
				resH[[15]] >= 2,
				resFT[[1]] === 1,
				resFL[[1]] === 1,
				bothKernels[rollHonest] === {"EnvironmentChecked", "EnvironmentChecked"}
			}
		]
	],
	{True, True, True, True, True},
	TestID -> "Scratch-rollback-across-sibling-arguments-reuses-fvar-ids-without-stale-leakage"
]

(* Cache preservation across forced intra-declaration compaction (settings[[14]] = 500):
   a Pascal's-triangle binomial function relies on hWhnfBase memoization for overlapping subproblems.
   Re-stamping surviving scratch whnf/core/infer entries <= baseNodes keeps evaluation fast even when
   compaction fires repeatedly, while forged wrong values are still rejected. *)
VerificationTest[
	If[ ! available,
		{True, True, True, True, True},
		Module[
			{
				dagEnv, forgedDag, runCompact, resH, resF
			},
			dagEnv = TypeTheoryEnvironment[literalBase, {
				TypeTheoryDefinition["pascal", Typed[
					Function[{Typed[n, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
						Function[{Typed[i, NonNegativeIntegers]}, NonNegativeIntegers -> NonNegativeIntegers],
						Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
							Function[{Typed[j, NonNegativeIntegers]}, NonNegativeIntegers],
							1,
							Function[{Typed[j, NonNegativeIntegers], Typed[acc, NonNegativeIntegers]}, 0],
							k
						]],
						Function[{Typed[i, NonNegativeIntegers], Typed[prev, NonNegativeIntegers -> NonNegativeIntegers]},
							Function[{Typed[k, NonNegativeIntegers]}, InductiveRecursor[NonNegativeIntegers][
								Function[{Typed[j, NonNegativeIntegers]}, NonNegativeIntegers],
								1,
								Function[{Typed[j, NonNegativeIntegers], Typed[acc, NonNegativeIntegers]}, prev[j] + prev[j + 1]],
								k
							]]
						],
						n
					]],
					NonNegativeIntegers -> (NonNegativeIntegers -> NonNegativeIntegers)
				]],
				TypeTheoryTheorem["pascalOk", "pascal"[14][7] == 3432, "equalityReflexivity"[3432]]
			}, Method -> "Symbolic"];
			forgedDag = forge[dagEnv, HoldComplete["pascalOk"], Function[record,
				Association[record, "Value" -> First[TypeTheoryEnvironment[literalBase, {TypeTheoryTheorem["w", 3433 == 3433, "equalityReflexivity"[3433]]}, Method -> "Symbolic"]]["Records"][HoldComplete["w"]]["Value"]]
			]];
			runCompact[env_] := With[{input = compiledPrivate["environmentInput"][env, Length[literalBase], 0, 1]},
				compiledPrivate["compiledKernelFunction"][][
					input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"],
					Developer`ToPackedArray[Join[Normal[input["Settings"]], {0, 500}]]
				]
			];
			resH = runCompact[dagEnv];
			resF = runCompact[forgedDag];
			{
				resH[[1]] === 0,
				resH[[15]] >= 2,
				resH[[8]] < 200000,
				resF[[1]] === 1,
				bothKernels[dagEnv] === {"EnvironmentChecked", "EnvironmentChecked"}
			}
		]
	],
	{True, True, True, True, True},
	TestID -> "Forced-compaction-preserves-surviving-whnf-cache-and-rejects-forgeries"
]

(* Open large-literal products inside registered Nat operations:
   - with unfold == 0, arenaReduceConstant does not force delta unfolding on Nat.add arguments before same-head comparison;
   - with unfold == 1 (recursor major premise ((x + 1) * 10^9) + 1), evaluating the second argument before the first in
     arenaLiteralOperation breaks the Nat.mul -> Nat.add unfolding chain at depth 1 instead of recursing 10^9 times;
   - forged unequal statements with open large-literal products are still rejected with eMismatch. *)
VerificationTest[
	If[ ! available,
		{True, True, True, True},
		Module[
			{
				natEnv, forgedNat, runDefault, resH, resF
			},
			natEnv = TypeTheoryEnvironment[literalBase, {
				TypeTheoryTheorem["openMulAddSameHead",
					ForAll[{Typed[x, NonNegativeIntegers]}, (Function[{Typed[z, NonNegativeIntegers]}, z][x + 1] * 1000000000) + (x + 1) == ((x + 1) * 1000000000) + (x + 1)],
					Function[{Typed[x, NonNegativeIntegers]}, "equalityReflexivity"[((x + 1) * 1000000000) + (x + 1)]]
				],
				TypeTheoryTheorem["openMulAddWhnf",
					ForAll[{Typed[x, NonNegativeIntegers]},
						InductiveRecursor[NonNegativeIntegers][
							Function[{Typed[k, NonNegativeIntegers]}, NonNegativeIntegers],
							0,
							Function[{Typed[k, NonNegativeIntegers], Typed[acc, NonNegativeIntegers]}, 42],
							((x + 1) * 1000000000) + 1
						] == 42
					],
					Function[{Typed[x, NonNegativeIntegers]}, "equalityReflexivity"[42]]
				]
			}, Method -> "Symbolic"];
			forgedNat = forge[natEnv, HoldComplete["openMulAddWhnf"], Function[record,
				Association[record, "Type" -> First[TypeTheoryEnvironment[literalBase, {
					TypeTheoryAxiom["badType", ForAll[{Typed[x, NonNegativeIntegers]},
						InductiveRecursor[NonNegativeIntegers][
							Function[{Typed[k, NonNegativeIntegers]}, NonNegativeIntegers],
							0,
							Function[{Typed[k, NonNegativeIntegers], Typed[acc, NonNegativeIntegers]}, 42],
							((x + 1) * 1000000000) + 1
						] == 43
					]]
				}, Method -> "Symbolic"]]["Records"][HoldComplete["badType"]]["Type"]]
			]];
			runDefault[env_] := With[{input = compiledPrivate["environmentInput"][env, Length[literalBase], 0, 1]},
				compiledPrivate["compiledKernelFunction"][][
					input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"], input["Settings"]
				]
			];
			resH = runDefault[natEnv];
			resF = runDefault[forgedNat];
			{
				resH[[1]] === 0,
				resH[[5]] < 200,
				resF[[1]] === 1,
				bothKernels[natEnv] === {"EnvironmentChecked", "EnvironmentChecked"}
			}
		]
	],
	{True, True, True, True},
	TestID -> "Open-large-literal-product-avoids-unfolding-cascade-and-rejects-forgeries"
]

(* Failure unwinding on a deep shared DAG: hitting eCapacity mid-walk (arenaInst / arenaAbstMany on a
   40-deep / 2^40-leaf binary DAG) must short-circuit immediately in arenaEnter rather than unrolling
   the remaining DAG branches unmemoized; normal capacity succeeds and a forged proof is still rejected. *)
VerificationTest[
	If[ ! available,
		{True, True, True, True},
		Module[
			{
				app = WolframInstitute`TypeTheory`PackageScope`application,
				lam = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
				pi = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType,
				cref = WolframInstitute`TypeTheory`PackageScope`constantReference,
				bvar = WolframInstitute`TypeTheory`PackageScope`boundVariable,
				base, baseCount, elemRef, fRef, eqRef, reflRef, dag, stmtType, goodProof, badStmt,
				dagEnv, forgedDag, input, tightSettings, tightRes, fullRes, forgedInput, forgedRes, t0, elapsed
			},
			base = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
				TypeTheoryAxiom["DagElem", TypeUniverse[1]],
				TypeTheoryAxiom["dagBinOp", TypeSpecifier[{"DagElem", "DagElem"} -> "DagElem"]],
				TypeTheoryAxiom["dagEq", ForAll[{Typed[a, "DagElem"], Typed[b, "DagElem"]}, TypeUniverse[0]]],
				TypeTheoryAxiom["dagRefl", ForAll[{Typed[a, "DagElem"]}, "dagEq"[a, a]]]
			}, Method -> "Symbolic"];
			elemRef = Construct[cref, HoldComplete["DagElem"], {}];
			fRef = Construct[cref, HoldComplete["dagBinOp"], {}];
			eqRef = Construct[cref, HoldComplete["dagEq"], {}];
			reflRef = Construct[cref, HoldComplete["dagRefl"], {}];
			dag = Nest[Construct[app, Construct[app, fRef, #], #] &, Construct[bvar, 0], 40];
			stmtType = Construct[pi, HoldComplete["x"], elemRef, Construct[pi, HoldComplete["y"], elemRef, Construct[app, Construct[app, eqRef, dag], dag], "Explicit"], "Explicit"];
			goodProof = Construct[lam, HoldComplete["x"], elemRef, Construct[lam, HoldComplete["y"], elemRef, Construct[app, reflRef, dag], "Explicit"], "Explicit"];
			badStmt = Construct[pi, HoldComplete["x"], elemRef, Construct[pi, HoldComplete["y"], elemRef, Construct[app, Construct[app, eqRef, dag], Construct[bvar, 1]], "Explicit"], "Explicit"];
			dagEnv = Block[{WolframInstitute`TypeTheory`PackageScope`$deferKernelChecks = True},
				WolframInstitute`TypeTheory`PackageScope`declareTheorem[base, HoldComplete["dagCapOk"], {}, stmtType, goodProof]
			];
			forgedDag = Block[{WolframInstitute`TypeTheory`PackageScope`$deferKernelChecks = True},
				WolframInstitute`TypeTheory`PackageScope`declareTheorem[base, HoldComplete["dagCapBad"], {}, badStmt, goodProof]
			];
			baseCount = Length[Information[base, "Constants"]];
			input = compiledPrivate["environmentInput"][dagEnv, baseCount, 0, 1];
			tightSettings = Developer`ToPackedArray[ReplacePart[Normal[input["Settings"]], 1 -> Length[input["Nodes"]] + 25]];
			t0 = AbsoluteTime[];
			tightRes = TimeConstrained[
				compiledPrivate["compiledKernelFunction"][][
					input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"], tightSettings
				],
				10,
				{999}
			];
			elapsed = AbsoluteTime[] - t0;
			fullRes = compiledPrivate["compiledKernelFunction"][][
				input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"], input["Settings"]
			];
			forgedInput = compiledPrivate["environmentInput"][forgedDag, baseCount, 0, 1];
			forgedRes = compiledPrivate["compiledKernelFunction"][][
				forgedInput["Nodes"], forgedInput["Levels"], forgedInput["Constants"], forgedInput["Flat"], forgedInput["Order"], forgedInput["Settings"]
			];
			{
				tightRes[[1]] === 22,
				elapsed < 5,
				fullRes[[1]] === 0,
				forgedRes[[1]] === 1
			}
		]
	],
	{True, True, True, True},
	TestID -> "Shared-DAG-capacity-failure-unwinds-immediately-without-exponential-spin"
]

(* Amortized compaction/rollback threshold in compiledRunSettings: default 12-element settings get
   settings[[14]] = Max[200000, Quotient[hCap - numNodes, 2]] so arenaReinsertScratch never rehashes
   more surviving scratch nodes than it reclaims, explicit 14-element settings pass through unchanged,
   and forged proofs are still rejected. *)
VerificationTest[
	If[ ! available,
		{True, True, True, True},
		Module[
			{
				honestEnv, forgedEnv, input, runSettings, customInput, customSettings, forgedCheck
			},
			honestEnv = TypeTheoryEnvironment[literalBase, {
				TypeTheoryTheorem["amortOk", "squared"[7] == 49, "equalityReflexivity"[49]]
			}, Method -> "Symbolic"];
			forgedEnv = forge[honestEnv, HoldComplete["amortOk"], Function[record,
				Association[record, "Value" -> First[TypeTheoryEnvironment[literalBase, {TypeTheoryTheorem["w", 50 == 50, "equalityReflexivity"[50]]}, Method -> "Symbolic"]]["Records"][HoldComplete["w"]]["Value"]]
			]];
			input = compiledPrivate["environmentInput"][honestEnv, Length[literalBase], 0, 1];
			runSettings = Normal[compiledPrivate["compiledRunSettings"][input]];
			customInput = Append[input, "Settings" -> Developer`ToPackedArray[Join[Normal[input["Settings"]], {0, 500}]]];
			customSettings = Normal[compiledPrivate["compiledRunSettings"][customInput]];
			forgedCheck = compiledPrivate["compiledCheckWith"][compiledPrivate["compiledKernelFunction"][], compiledPrivate["environmentInput"][forgedEnv, Length[literalBase], 0, 1], 1];
			{
				Length[runSettings] === 14 && runSettings[[14]] === Max[200000, Quotient[input["Settings"][[1]] - Length[input["Nodes"]], 2]],
				customSettings[[14]] === 500,
				MatchQ[compiledPrivate["compiledCheckWith"][compiledPrivate["compiledKernelFunction"][], input, 1], _Success],
				FailureQ[forgedCheck] && forgedCheck["Tag"] === "TypeMismatch"
			}
		]
	],
	{True, True, True, True},
	TestID -> "Amortized-compaction-threshold-scales-with-scratch-room-and-rejects-forgeries"
]


(* === projections out of recursive types (kernel item #65) === *)

(* A projection is taken out of a type of one constructor and no indices, recursive or not: each field is definable by
   the type's recursor, which ignores the induction hypotheses, so a projection proves nothing the recursor does not.
   RecursiveSet has the shape of Mathlib's PSet, a carrier and a function from it to the type itself. Descent and Chain
   are recursive propositions, Descent with a proof of itself, then a field that is data and a proof about it, and Chain
   with proofs only, so that Chain eliminates into every universe. Out of a proof the kernels take no field past one
   that is data where the fields after it depend on it, so Descent's proof of itself comes first. IndexedBox has one
   constructor and an index, EitherDatum two constructors. Eta stays with the types that are not recursive, as FlatSet,
   whose function goes to another type.

   Surface syntax gives no projection of a recursive type, so each declaration is written with axioms in place of its
   projections, elaborated, and the axioms replaced by the projections in its core terms. It is declared with the
   checks deferred, as an import declares, and each kernel checks the environment on its own: TypeChecking.wl through
   TypeTheoryCheck, and the compiled program called on the environment's input, with nothing after it. *)
projectionScope[name_String] := Symbol["WolframInstitute`TypeTheory`PackageScope`" <> name]

coreApplication = projectionScope["application"]

coreProjection = projectionScope["projection"]

projectionBase = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
	TypeTheoryAxiom["Datum", TypeUniverse[1]],
	TypeTheoryAxiom["datum", "Datum"],
	TypeTheoryAxiom["Holds", TypeSpecifier[{"Datum"} -> TypeUniverse[0]]],
	TypeTheoryInductiveType[RecursiveSet, TypeUniverse[2], {RecursiveSetIntroduction -> ForAll[{Typed[a, TypeUniverse[1]], Typed[f, TypeSpecifier[{a} -> RecursiveSet]]}, RecursiveSet]}],
	TypeTheoryInductiveType[FlatSet, TypeUniverse[2], {FlatSetIntroduction -> ForAll[{Typed[a, TypeUniverse[1]], Typed[f, TypeSpecifier[{a} -> "Datum"]]}, FlatSet]}],
	TypeTheoryInductiveType[Descent, TypeUniverse[0], {DescentIntroduction -> ForAll[{Typed[next, Descent], Typed[d, "Datum"], Typed[h, "Holds"[d]]}, Descent]}],
	TypeTheoryInductiveType[Chain, TypeUniverse[0], {ChainIntroduction -> ForAll[{Typed[h, "Holds"["datum"]], Typed[next, Chain]}, Chain]}],
	TypeTheoryInductiveType[IndexedBox, ForAll[{Typed[d, "Datum"]}, TypeUniverse[1]], {IndexedBoxIntroduction -> ForAll[{Typed[d, "Datum"]}, IndexedBox["datum"]]}],
	TypeTheoryInductiveType[EitherDatum, TypeUniverse[1], {EitherLeft -> ForAll[{Typed[d, "Datum"]}, EitherDatum], EitherRight -> ForAll[{Typed[d, "Datum"]}, EitherDatum]}],
	TypeTheoryAxiom["pointSet", RecursiveSet],
	TypeTheoryAxiom["SetFamily", TypeSpecifier[{RecursiveSet} -> TypeUniverse[1]]],
	TypeTheoryAxiom["familyAt", ForAll[{Typed[s, RecursiveSet]}, "SetFamily"[s]]],
	TypeTheoryAxiom["FlatFamily", TypeSpecifier[{FlatSet} -> TypeUniverse[1]]],
	TypeTheoryAxiom["flatFamilyAt", ForAll[{Typed[s, FlatSet]}, "FlatFamily"[s]]],
	TypeTheoryAxiom["DatumFamily", TypeSpecifier[{"Datum"} -> TypeUniverse[1]]],
	TypeTheoryAxiom["datumFamilyAt", "DatumFamily"["datum"]],
	(* the axioms that stand for projections *)
	TypeTheoryAxiom["setCarrier", TypeSpecifier[{RecursiveSet} -> TypeUniverse[1]]],
	TypeTheoryAxiom["setMembers", ForAll[{Typed[s, RecursiveSet]}, TypeSpecifier[{"setCarrier"[s]} -> RecursiveSet]]],
	TypeTheoryAxiom["flatCarrier", TypeSpecifier[{FlatSet} -> TypeUniverse[1]]],
	TypeTheoryAxiom["flatMembers", ForAll[{Typed[s, FlatSet]}, TypeSpecifier[{"flatCarrier"[s]} -> "Datum"]]],
	TypeTheoryAxiom["descentDatum", TypeSpecifier[{Descent} -> "Datum"]],
	TypeTheoryAxiom["descentHolds", ForAll[{Typed[e, Descent]}, "Holds"["descentDatum"[e]]]],
	TypeTheoryAxiom["descentNext", Implies[Descent, Descent]],
	TypeTheoryAxiom["chainHolds", Implies[Chain, "Holds"["datum"]]],
	TypeTheoryAxiom["chainNext", Implies[Chain, Chain]],
	TypeTheoryAxiom["boxDatum", ForAll[{Typed[d, "Datum"]}, TypeSpecifier[{IndexedBox[d]} -> "Datum"]]],
	TypeTheoryAxiom["eitherDatum", TypeSpecifier[{EitherDatum} -> "Datum"]]
}]

(* {name, structure, index, count}: the axiom name applied to count arguments and then to a term stands for that
   projection of the term *)
projectionRule[{name_String, structure_, index_Integer, count_Integer}] := With[
	{
		head = Nest[Function[function, coreApplication[function, _]], constantReference[HoldComplete[name], {}], count],
		application = coreApplication,
		projection = coreProjection
	},
	HoldPattern[application[head, term_]] :> Construct[projection, HoldComplete[structure], index, term]
]

(* the core term of a closed surface term of projectionBase, with the axioms of rules replaced by their projections *)
projectedCore[HoldComplete[term_], rules_List] := ReplaceAll[
	First[projectionScope["elaborateClosedTerm"][projectionBase, HoldComplete[term], None, {}]],
	projectionRule /@ rules
]

(* projectionBase with a definition or theorem of core terms, declared with the checks deferred *)
projectionDeclared[kind_String, name_String, type_, value_] := Block[{WolframInstitute`TypeTheory`PackageScope`$deferKernelChecks = True},
	projectionScope[Replace[kind, {"Definition" -> "declareDefinition", "Theorem" -> "declareTheorem"}]][projectionBase, HoldComplete[name], {}, type, value]
]

(* the verdict of the kernel of TypeChecking.wl and that of the compiled program alone *)
projectionVerdicts[environment_] := With[{symbolic = First[TypeTheoryCheck[environment, Method -> "Symbolic"]]},
	{
		symbolic,
		If[ available,
			Replace[
				compiledPrivate["compiledCheckWith"][compiledPrivate["compiledKernelFunction"][], compiledPrivate["environmentInput"][environment, 0, 0, 1], 1],
				{_Success -> "EnvironmentChecked", failure_Failure :> First[failure], other_ :> {"NotRun", other}}
			],
			symbolic
		]
	}
]

recursiveSetValue = projectedCore[HoldComplete[RecursiveSetIntroduction["Datum", Function[{Typed[x, "Datum"]}, "pointSet"]]], {}]

carrierFunction[index_Integer] := projectedCore[HoldComplete[Function[{Typed[s, RecursiveSet]}, "setCarrier"[s]]], {{"setCarrier", RecursiveSet, index, 0}}]

carrierAt[index_Integer] := projectionDeclared["Definition", "carrierAt", projectedCore[HoldComplete[TypeSpecifier[{RecursiveSet} -> TypeUniverse[1]]], {}], carrierFunction[index]]

(* the types are what they stand for: {parameters, indices, constructors, recursive} *)
VerificationTest[
	Map[
		Function[name, With[{record = projectionScope["constantStatementRecord"][projectionBase, name]},
			Append[Lookup[record, {"NumberOfParameters", "NumberOfIndices"}], Length[record["Constructors"]]] -> TrueQ[record["Recursive"]]
		]],
		HoldComplete /@ Unevaluated[{RecursiveSet, FlatSet, Descent, Chain, IndexedBox, EitherDatum}]
	],
	{{0, 0, 1} -> True, {0, 0, 1} -> False, {0, 0, 1} -> True, {0, 0, 1} -> True, {0, 1, 1} -> False, {0, 0, 2} -> False},
	TestID -> "The-types-of-the-projection-tests-have-their-shapes"
]

VerificationTest[
	projectionVerdicts /@ {
		(* the carrier and the members of a RecursiveSet, the type of the members given by the carrier *)
		carrierAt[0],
		projectionDeclared[
			"Definition",
			"membersOf",
			projectedCore[HoldComplete[ForAll[{Typed[s, RecursiveSet]}, TypeSpecifier[{"setCarrier"[s]} -> RecursiveSet]]], {{"setCarrier", RecursiveSet, 0, 0}}],
			projectedCore[HoldComplete[Function[{Typed[s, RecursiveSet]}, "setMembers"[s]]], {{"setMembers", RecursiveSet, 1, 0}}]
		],
		(* each reduces on the constructor: the carrier of the set over Datum is Datum, also where the function that
		   projects it is applied to the set, and the set's member at datum is pointSet *)
		projectionDeclared["Definition", "carrierReduced", Construct[coreProjection, HoldComplete[RecursiveSet], 0, recursiveSetValue], constantReference[HoldComplete["datum"], {}]],
		projectionDeclared["Definition", "carrierApplied", Construct[coreApplication, carrierFunction[0], recursiveSetValue], constantReference[HoldComplete["datum"], {}]],
		projectionDeclared[
			"Definition",
			"memberReduced",
			Construct[
				coreApplication,
				constantReference[HoldComplete["SetFamily"], {}],
				Construct[coreApplication, Construct[coreProjection, HoldComplete[RecursiveSet], 1, recursiveSetValue], constantReference[HoldComplete["datum"], {}]]
			],
			projectedCore[HoldComplete["familyAt"["pointSet"]], {}]
		],
		(* proofs out of proofs of recursive propositions *)
		projectionDeclared["Theorem", "descentNextOf", projectedCore[HoldComplete[Implies[Descent, Descent]], {}], projectedCore[HoldComplete[Function[{Typed[e, Descent]}, "descentNext"[e]]], {{"descentNext", Descent, 0, 0}}]],
		projectionDeclared["Theorem", "chainHoldsOf", projectedCore[HoldComplete[Implies[Chain, "Holds"["datum"]]], {}], projectedCore[HoldComplete[Function[{Typed[c, Chain]}, "chainHolds"[c]]], {{"chainHolds", Chain, 0, 0}}]],
		projectionDeclared["Theorem", "chainNextOf", projectedCore[HoldComplete[Implies[Chain, Chain]], {}], projectedCore[HoldComplete[Function[{Typed[c, Chain]}, "chainNext"[c]]], {{"chainNext", Chain, 1, 0}}]]
	},
	ConstantArray[{"EnvironmentChecked", "EnvironmentChecked"}, 8],
	TestID -> "Both-kernels-type-and-reduce-projections-out-of-recursive-types"
]

VerificationTest[
	projectionVerdicts /@ {
		(* data, and a proof whose type depends on data, out of a proof of a recursive proposition *)
		projectionDeclared["Definition", "descentDatumOf", projectedCore[HoldComplete[TypeSpecifier[{Descent} -> "Datum"]], {}], projectedCore[HoldComplete[Function[{Typed[e, Descent]}, "descentDatum"[e]]], {{"descentDatum", Descent, 1, 0}}]],
		projectionDeclared["Theorem", "descentHoldsOf", projectedCore[HoldComplete[Implies[Descent, "Holds"["datum"]]], {}], projectedCore[HoldComplete[Function[{Typed[e, Descent]}, "descentHolds"[e]]], {{"descentHolds", Descent, 2, 0}}]],
		(* an indexed type of one constructor, and a type of two *)
		projectionDeclared[
			"Definition",
			"boxDatumOf",
			projectedCore[HoldComplete[ForAll[{Typed[d, "Datum"]}, TypeSpecifier[{IndexedBox[d]} -> "Datum"]]], {}],
			projectedCore[HoldComplete[Function[{Typed[d, "Datum"], Typed[b, IndexedBox[d]]}, "boxDatum"[d, b]]], {{"boxDatum", IndexedBox, 0, 1}}]
		],
		projectionDeclared["Definition", "eitherDatumOf", projectedCore[HoldComplete[TypeSpecifier[{EitherDatum} -> "Datum"]], {}], projectedCore[HoldComplete[Function[{Typed[x, EitherDatum]}, "eitherDatum"[x]]], {{"eitherDatum", EitherDatum, 0, 0}}]],
		(* fields that RecursiveSet does not have *)
		carrierAt[2],
		carrierAt[7]
	},
	{
		{"ProjectionFromProof", "ProjectionFromProof"},
		{"ProjectionFromProof", "ProjectionFromProof"},
		{"ProjectionType", "ProjectionType"},
		{"ProjectionType", "ProjectionType"},
		{"ProjectionIndex", "ProjectionIndex"},
		{"ProjectionIndex", "ProjectionIndex"}
	},
	TestID -> "Both-kernels-refuse-projections-out-of-proofs-indexed-types-types-of-two-constructors-and-of-missing-fields"
]

(* A negative field index is no term: the kernel of TypeChecking.wl types projections of natural indices only, and
   the compiled program refuses the row where it reads its input, before any check, even called without the guard
   that comes before it (programStatus). The typing of a projection in the program refuses such an index again, and
   one past the fields, as the test above shows of the indices 2 and 7. *)
VerificationTest[
	With[{environment = carrierAt[-1]},
		{
			First[TypeTheoryCheck[environment, Method -> "Symbolic"]],
			If[available, programStatus[compiledPrivate["environmentInput"][environment, 0, 0, 1]], 12]
		}
	],
	{"IllFormedTerm", 12},
	TestID -> "A-negative-field-index-is-no-term-to-either-kernel"
]

(* the kernel of TypeChecking.wl reduces a projection of the constructor only to a field the constructor has: one of a
   negative index or past the fields stays as it is, where the index -1 once reduced to the first field *)
VerificationTest[
	Map[
		Function[index, With[{term = Construct[coreProjection, HoldComplete[RecursiveSet], index, recursiveSetValue]},
			Replace[projectionScope["weakHeadNormalForm"][projectionBase, <||>, term], {term -> "unreduced"}]
		]],
		{-1, 0, 2, 7}
	],
	{"unreduced", constantReference[HoldComplete["Datum"], {}], "unreduced", "unreduced"},
	TestID -> "A-projection-reduces-only-to-a-field-the-constructor-has"
]

(* Eta stays with the types that are not recursive, in both kernels: a recursor applied to a variable of FlatSet
   reduces, and one applied to a variable of RecursiveSet or of Chain does not, though Chain eliminates into every
   universe; the constructor applied to the projections of a variable is the variable for FlatSet, not for
   RecursiveSet. *)
VerificationTest[
	projectionVerdicts /@ {
		projectionDeclared[
			"Definition",
			"flatRecursor",
			projectedCore[HoldComplete[ForAll[{Typed[s, FlatSet]}, "DatumFamily"[InductiveRecursor[FlatSet][
				Function[{Typed[t, FlatSet]}, "Datum"],
				Function[{Typed[a, TypeUniverse[1]], Typed[f, TypeSpecifier[{a} -> "Datum"]]}, "datum"],
				s
			]]]], {}],
			projectedCore[HoldComplete[Function[{Typed[s, FlatSet]}, "datumFamilyAt"]], {}]
		],
		projectionDeclared[
			"Definition",
			"setRecursor",
			projectedCore[HoldComplete[ForAll[{Typed[s, RecursiveSet]}, "DatumFamily"[InductiveRecursor[RecursiveSet][
				Function[{Typed[t, RecursiveSet]}, "Datum"],
				Function[{Typed[a, TypeUniverse[1]], Typed[f, TypeSpecifier[{a} -> RecursiveSet]], Typed[ih, TypeSpecifier[{a} -> "Datum"]]}, "datum"],
				s
			]]]], {}],
			projectedCore[HoldComplete[Function[{Typed[s, RecursiveSet]}, "datumFamilyAt"]], {}]
		],
		projectionDeclared[
			"Definition",
			"chainRecursor",
			projectedCore[HoldComplete[ForAll[{Typed[c, Chain]}, "DatumFamily"[InductiveRecursor[Chain][
				Function[{Typed[t, Chain]}, "Datum"],
				Function[{Typed[h, "Holds"["datum"]], Typed[next, Chain], Typed[ih, "Datum"]}, "datum"],
				c
			]]]], {}],
			projectedCore[HoldComplete[Function[{Typed[c, Chain]}, "datumFamilyAt"]], {}]
		],
		projectionDeclared[
			"Definition",
			"flatEta",
			projectedCore[HoldComplete[ForAll[{Typed[s, FlatSet]}, "FlatFamily"[FlatSetIntroduction["flatCarrier"[s], "flatMembers"[s]]]]], {{"flatCarrier", FlatSet, 0, 0}, {"flatMembers", FlatSet, 1, 0}}],
			projectedCore[HoldComplete[Function[{Typed[s, FlatSet]}, "flatFamilyAt"[s]]], {}]
		],
		projectionDeclared[
			"Definition",
			"setEta",
			projectedCore[HoldComplete[ForAll[{Typed[s, RecursiveSet]}, "SetFamily"[RecursiveSetIntroduction["setCarrier"[s], "setMembers"[s]]]]], {{"setCarrier", RecursiveSet, 0, 0}, {"setMembers", RecursiveSet, 1, 0}}],
			projectedCore[HoldComplete[Function[{Typed[s, RecursiveSet]}, "familyAt"[s]]], {}]
		]
	},
	{
		{"EnvironmentChecked", "EnvironmentChecked"},
		{"TypeMismatch", "TypeMismatch"},
		{"TypeMismatch", "TypeMismatch"},
		{"EnvironmentChecked", "EnvironmentChecked"},
		{"TypeMismatch", "TypeMismatch"}
	},
	TestID -> "Eta-stays-with-the-types-that-are-not-recursive-in-both-kernels"
]

(* the projections widen what the kernel accepts and take back nothing it accepted, so saved environments of the
   soundness epoch 1 read without a check as before *)
VerificationTest[
	WolframInstitute`TypeTheory`PackageScope`$soundnessEpoch,
	1,
	TestID -> "Projections-out-of-recursive-types-keep-the-soundness-epoch"
]
