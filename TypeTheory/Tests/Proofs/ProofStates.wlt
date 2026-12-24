(* ::Package:: *)

(* Tests for Proofs/ProofStates.wl: proof states, the tactics, and the acceptance examples n + 0 == n by
   computation and 0 + n == n by induction. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

zeroLeft = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, {
	TypeTheoryTactic["Introduce", n],
	TypeTheoryTactic["Induction", n],
	TypeTheoryTactic["Reflexivity"],
	TypeTheoryTactic["Introduce", k, ih],
	TypeTheoryTactic["Exact", "equalityCongruence"["successor", ih]]
}]


VerificationTest[
	TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]["Goals"],
	{TypeTheoryTerm[RightTee[{}, ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]], prelude]},
	TestID -> "A-proof-starts-with-its-statement-as-the-goal"
]

VerificationTest[
	TypeTheoryProof[TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]]["Goals"],
	{TypeTheoryTerm[RightTee[{}, ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]], prelude]},
	TestID -> "A-proof-of-a-TypeTheoryTerm-takes-its-environment"
]

(* A tactic holds one expression. Names with values stay unevaluated both in a proof script
   and when a tactic is constructed on its own. *)
VerificationTest[
	Block[{n = 5, k = 6, ih = 7},
		{
			TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {"Introduce"[n], "Reflexivity"}]["Goals"],
			TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, {
				"Introduce"[n], "Induction"[n], "Reflexivity", "Introduce"[k, ih], "Exact"["equalityCongruence"["successor", ih]]
			}]["Term"] === zeroLeft["Term"],
			TypeTheoryTactic["Introduce"[n, k]],
			With[{steps = {"Introduce"[m], "Reflexivity"}}, TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m + 0 == m], steps]["Goals"]],
			TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m + 0 == m], {TypeTheoryTactic["Introduce"[m]], TypeTheoryTactic["Reflexivity"]}]["Goals"]
		}
	],
	{{}, True, HoldForm[TypeTheoryTactic["Introduce"[n, k]]], {}, {}},
	SameTest -> Function[{actual, expected}, MapAt[HoldForm, actual, 3] === expected],
	TestID -> "A-tactic-is-written-as-its-name-applied-to-its-arguments"
]

VerificationTest[
	{
		FailureQ[TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m + 0 == m], prelude, {"Introduce"[m]}, 5]],
		MatchQ[TypeTheoryProof[_Association], _TypeTheoryProof]
	},
	{True, True},
	TestID -> "TypeTheoryProof-refuses-arguments-out-of-order-and-a-pattern-starts-no-proof"
]

(* a proof records the tactics applied to it, each as it was given, its arguments held; a term in place of a tactic is
   recorded as "Exact" takes it, a tactic that fails records nothing, and the record proves the statement again. Automatic
   records itself, not the tactics of its portfolio. proof[property] and Information[proof, property] agree *)
VerificationTest[
	Block[{n = 7},
		With[
			{
				steps = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {"Introduce"[n], TypeTheoryTactic["Reflexivity"]}],
				exact = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {"Introduce"[n], "equalityReflexivity"[n]}],
				open = TypeTheoryTactic["Introduce", n][TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]],
				automatic = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, Automatic]
			},
			{
				HoldForm @@ {steps["Tactics"]},
				HoldForm @@ {exact["Tactics"]},
				HoldForm @@ {open["Tactics"]},
				FailureQ[TypeTheoryTactic["Exact", "trueIntroduction"][open]] && Length[open["Tactics"]] == 1,
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]["Tactics"],
				HoldForm @@ {automatic["Tactics"]},
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, automatic["Tactics"]]["Term"] === automatic["Term"],
				steps["Properties"] === Information[steps, "Properties"],
				AllTrue[steps["Properties"], Function[property, steps[property] === Information[steps, property]]]
			}
		]
	],
	{
		HoldForm[{TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Reflexivity"]}],
		HoldForm[{TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Exact", "equalityReflexivity"[n]]}],
		HoldForm[{TypeTheoryTactic["Introduce", n]}],
		True,
		{},
		HoldForm[{TypeTheoryTactic[Automatic]}],
		True,
		True,
		True
	},
	TestID -> "A-proof-records-its-tactics-and-gives-its-properties-both-ways"
]

(* A call stays held across construction and inspection. Old replay records still have
   the same inert representation, including in an environment saved before this syntax. *)
VerificationTest[
	Block[{n = 8, k = 10},
		With[{step = TypeTheoryTactic["Introduce"[n, k]], initial = TypeTheoryProof[ForAll[{n, k}, n + k == k + n], prelude]},
			{
				Length[step],
				HoldComplete @@ {step},
				step["Name"],
				Information[step, "Arguments"],
				step["Properties"] === Information[step, "Properties"],
				step[initial]["Tactics"],
				ToBoxes[step] === ToBoxes[TypeTheoryTactic["Introduce", n, k]],
				TypeTheoryTactic["Exact"["additionCommutativity"[n, k]]][step[initial]]["Goals"]
			}
		]
	],
	{1, HoldComplete[TypeTheoryTactic["Introduce"[n, k]]], "Introduce", HoldComplete[n, k], True, {TypeTheoryTactic["Introduce", n, k]}, True, {}},
	TestID -> "A-tactic-call-keeps-its-arguments-on-the-held-name"
]

(* Programs that translate proofs build and match the records by position. A tactic with separate arguments stays as
   written, and a step written with its arguments on the name leaves the same records in the proof, in the theorem and
   in the declarations read back. *)
VerificationTest[
	Block[{term = 7, n = 8},
		With[
			{
				separate = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Exact", "equalityReflexivity"[n]]}],
				onName = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {TypeTheoryTactic["Introduce"[n]], TypeTheoryTactic["Exact"["equalityReflexivity"[n]]]}]
			},
			With[{theorems = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["zeroRight", onName]}]},
				{
					HoldComplete @@ {TypeTheoryTactic["Refine", term, {}, "Origin" -> "simp"]},
					onName["Goals"],
					onName["Tactics"],
					onName["Tactics"] === separate["Tactics"],
					theorems["zeroRight"]["Tactics"] === onName["Tactics"],
					Cases[Normal[theorems], HoldPattern[TypeTheoryTheorem["zeroRight", __, "Tactics" -> tactics_]] :> (tactics === onName["Tactics"])]
				}
			]
		]
	],
	{
		HoldComplete[TypeTheoryTactic["Refine", term, {}, "Origin" -> "simp"]], {},
		{TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Exact", "equalityReflexivity"[n]]}, True, True, {True}
	},
	TestID -> "A-step-with-its-arguments-on-the-name-leaves-the-records-that-translators-match"
]

VerificationTest[
	Module[{byHypothesis, state, proved, steps, declarations},
		byHypothesis[p_] := Replace[First[p["Goals"]], {
			HoldPattern[TypeTheoryTerm[RightTee[{___, Typed[h_, proposition_]}, proposition_], _]] :>
				TypeTheoryTactic["Exact"[h]],
			_ :> Failure["NoMatch", <||>]
		}];
		state = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, Implies[n == 0, n == 0]], prelude, {"Introduce"[n, h]}];
		proved = TypeTheoryTactic[byHypothesis][state];
		steps = proved["Tactics"];
		declarations = Append[prelude, TypeTheoryTheorem[ByHypothesis, proved]];
		{
			proved["Goals"],
			Map[Function[step, step["Name"]], steps],
			FreeQ[steps, byHypothesis],
			With[{statement = proved["Statement"]}, TypeTheoryProof[statement, steps]["Goals"]],
			Head[declarations],
			declarations[ByHypothesis]["Tactics"] === steps,
			MatchQ[TypeTheoryTactic[byHypothesis][TypeTheoryProof[False, prelude]], Failure["NoMatch", _]]
		}
	],
	{{}, {"Introduce", "Exact"}, True, {}, TypeTheoryEnvironment, True, True},
	TestID -> "A-custom-tactic-matches-a-held-goal-and-only-its-built-in-steps-are-replayed"
]

VerificationTest[
	Module[{introduce, calls = 0, step, applied, closed, failed, malformed, original},
		introduce[count_][p_] := (calls++; ConstantArray[TypeTheoryTactic["Introduce"], count]);
		step = TypeTheoryTactic[introduce[2]];
		original = TypeTheoryProof[ForAll[{Typed[n, Naturals], Typed[m, Naturals]}, n + m == n + m], prelude];
		applied = step[original];
		closed = TypeTheoryTactic[Function[p, TypeTheoryTactic["Reflexivity"][p]]][applied];
		failed = Failure["FirstFailure", <||>];
		malformed = TypeTheoryTactic[Function[p, 42]][original];
		{
			closed["Goals"], Length[closed["Tactics"]],
			step[failed] === failed,
			MatchQ[step[closed], Failure["NoGoals", _]],
			calls,
			MatchQ[malformed, Failure["InvalidTacticResult", _]],
			MatchQ[TypeTheoryTactic[Function[p, TypeTheoryProof[True, prelude]]][original], Failure["InvalidTacticResult", _]],
			Length[original["Tactics"]]
		}
	],
	{{}, 3, True, True, 1, True, True, 0},
	TestID -> "A-parameterized-tactic-runs-once-only-on-an-open-proof-and-cannot-switch-the-statement"
]

VerificationTest[
	Module[{closeEquation, solved},
		closeEquation[p_] := Replace[First[p["Goals"]], {
			HoldPattern[TypeTheoryTerm[RightTee[_, Equal[left_, _]], env_]] :> TypeTheoryTerm["equalityReflexivity"[left], env],
			_ :> Failure["EquationExpected", <||>]
		}];
		solved = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, n + 0 == n], prelude, {"Introduce"[n], TypeTheoryTactic[closeEquation]}];
		{
			solved["Goals"],
			FailureQ[TypeTheoryProof[2 == 3, prelude, {TypeTheoryTactic[closeEquation]}]],
			MatchQ[TypeTheoryProof[True, prelude, {TypeTheoryTactic[closeEquation]}], Failure["EquationExpected", _]],
			Head[Append[prelude, TypeTheoryTheorem[ComputedRightIdentity, solved]]],
			MatchQ[TypeTheoryTactic[Function[p, TypeTheoryTerm["trueIntroduction", "Constructive"]]][TypeTheoryProof[True, prelude]], Failure["TacticEnvironmentMismatch", _]]
		}
	],
	{{}, True, True, TypeTheoryEnvironment, True},
	TestID -> "A-proof-term-built-by-matching-the-left-side-must-have-the-goal-type"
]

(* a tactic gives its name and its arguments, held, both ways *)
VerificationTest[
	Block[{n = 7},
		With[{tactic = TypeTheoryTactic["Introduce", n, k]},
			{
				tactic["Properties"] === Information[tactic, "Properties"],
				AllTrue[tactic["Properties"], Function[property, tactic[property] === Information[tactic, property]]],
				tactic["Name"],
				HoldForm @@ {tactic["Arguments"]},
				TypeTheoryTactic[Automatic]["Name"]
			}
		]
	],
	{True, True, "Introduce", HoldForm[HoldComplete[n, k]], Automatic},
	TestID -> "A-tactic-gives-its-name-and-arguments-both-ways"
]

VerificationTest[
	TypeTheoryTactic["Introduce", n][TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]]["Goals"],
	{TypeTheoryTerm[RightTee[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude]},
	TestID -> "Introduce-moves-a-variable-into-the-hypotheses"
]

VerificationTest[
	With[
		{
			proved = Append[prelude, TypeTheoryTheorem[
				ZeroRightIdentity,
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Reflexivity"]}]
			]]
		},
		TypeTheoryType[TypeTheoryTerm[ZeroRightIdentity, proved]] === TypeTheoryTerm[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], proved]
	],
	True,
	TestID -> "n-plus-zero-is-n-by-computation"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Reflexivity"]}]["Goals"],
	{},
	TestID -> "A-proof-without-an-environment-is-in-the-prelude"
]

VerificationTest[
	First @ TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Reflexivity"]}],
	"NotReflexive",
	TestID -> "zero-plus-n-is-not-n-by-computation"
]

VerificationTest[
	With[
		{
			equations = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
				TypeTheoryInductiveType["Unit", TypeUniverse[1], {"Unit.unit" -> "Unit"}],
				TypeTheoryInductiveType[
					"Eq",
					ForAll[{TypedImplicit[A, TypeUniverse[u]], Typed[x, A], Typed[y, A]}, TypeUniverse[0]],
					{"Eq.refl" -> ForAll[{TypedImplicit[A, TypeUniverse[u]], Typed[x, A]}, "Eq"[x, x]]}
				]
			}]
		},
		{
			TypeTheoryProof[TypeTheoryTerm["Eq"["Unit.unit", "Unit.unit"], equations], {TypeTheoryTactic["Reflexivity"]}]["Goals"],
			First @ TypeTheoryProof[TypeTheoryTerm["Unit", equations], {TypeTheoryTactic["Reflexivity"]}]
		}
	],
	{{}, "EquationExpected"},
	TestID -> "Reflexivity-solves-an-equation-of-another-type-of-equations"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 0 + n == n], prelude, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Induction", n]}]["Goals"],
	With[{n = WolframInstitute`TypeTheory`Library`Prelude`Private`n},
		{
			TypeTheoryTerm[RightTee[{}, 0 + "zero" == "zero"], prelude],
			TypeTheoryTerm[RightTee[{}, ForAll[{Typed[n, NonNegativeIntegers]}, Implies[0 + n == n, 0 + "successor"[n] == "successor"[n]]]], prelude]
		}
	],
	TestID -> "Induction-gives-a-goal-per-constructor"
]

VerificationTest[
	zeroLeft["Goals"],
	{},
	TestID -> "zero-plus-n-is-n-by-induction"
]

VerificationTest[
	With[
		{
			proved = TypeTheoryEnvironment[prelude, {
				TypeTheoryTheorem[ZeroLeftIdentity, zeroLeft],
				TypeTheoryTheorem[ZeroLeftIdentityAgain, ForAll[{Typed[m, NonNegativeIntegers]}, 0 + m == m], zeroLeft]
			}]
		},
		{
			MatchQ[TypeTheoryCheck[TypeTheoryTerm[ZeroLeftIdentity[7], proved], TypeTheoryTerm[0 + 7 == 7]], _Success],
			TypeTheoryType[TypeTheoryTerm[ZeroLeftIdentityAgain, proved]] === TypeTheoryTerm[ForAll[{Typed[m, NonNegativeIntegers]}, 0 + m == m], proved],
			MatchQ[TypeTheoryCheck[proved], _Success]
		}
	],
	{True, True, True},
	TestID -> "A-finished-proof-is-declared-and-used"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]]}, Implies[a, Implies[b, And[a, b]]]], prelude, {
		TypeTheoryTactic["Introduce", a, b, ha, hb],
		TypeTheoryTactic["Apply", "andIntroduction"],
		TypeTheoryTactic["Assumption"],
		TypeTheoryTactic["Exact", hb]
	}]["Term"],
	TypeTheoryTerm[Function[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[ha, a], Typed[hb, b]}, "andIntroduction"[ha, hb]], prelude],
	TestID -> "Apply-leaves-a-goal-per-argument"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[z, NonNegativeIntegers]}, Implies[x == y, Implies[y == z, x == z]]], prelude, {
		TypeTheoryTactic["Introduce", x, y, z, h1, h2],
		TypeTheoryTactic["Apply", "equalityTransitivity"],
		TypeTheoryTactic["Exact", h1],
		TypeTheoryTactic["Exact", h2]
	}]["Goals"],
	{},
	TestID -> "Solving-a-goal-can-solve-another-goal-it-mentions"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, Not[Not[p]]]], prelude, {
		TypeTheoryTactic["Introduce", p, hp, hnp],
		TypeTheoryTactic["Exact", hnp[hp]]
	}]["Goals"],
	{},
	TestID -> "Introduce-unfolds-Not"
]

VerificationTest[
	First /@ {
		TypeTheoryTactic["Introduce", x][TypeTheoryProof[2 + 2 == 4, prelude]],
		TypeTheoryTactic["Bogus"][TypeTheoryProof[2 + 2 == 4, prelude]],
		TypeTheoryTactic["Exact", "equalityReflexivity"[5]][TypeTheoryProof[2 + 2 == 4, prelude]],
		TypeTheoryTactic["Reflexivity"][TypeTheoryProof[2 + 2 == 5, prelude]],
		TypeTheoryTactic["Reflexivity"][TypeTheoryTactic["Reflexivity"][TypeTheoryProof[2 + 2 == 4, prelude]]]
	},
	{"NothingToIntroduce", "UnknownTactic", "TypeMismatch", "NotReflexive", "NoGoals"},
	TestID -> "A-tactic-that-does-not-apply-gives-a-Failure"
]

(* a tactic applied to a failed proof gives its Failure, so a theorem declared from it reports the first cause, and the
   Failure prints: the tactic left around the Failure made a message whose template filled the inner Failure's slot
   again without end, which crashed W15 (exit 139); the recursion limit here is far below that depth *)
VerificationTest[
	With[{failed = TypeTheoryProof["undeclaredStatement", prelude, {"Introduce"[a]}]},
		With[{declared = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[TheoremOfAFailedProof, TypeTheoryTactic["Exact", "undeclaredTerm"[a]][failed]]}]},
			{
				First[failed],
				TypeTheoryTactic["Exact", "undeclaredTerm"[a]][failed] === failed,
				First[declared],
				StringQ[Block[{$RecursionLimit = 400}, TimeConstrained[ToString[declared, StandardForm], 60]]]
			}
		]
	],
	{"ElaborationFailed", True, "ElaborationFailed", True},
	TestID -> "A-tactic-applied-to-a-failed-proof-gives-its-Failure-and-the-theorem-reports-the-first-cause"
]

(* "Refine" solves a goal with a core term whose hole sits under the term's binders: the hole is the function of the goal's
   binders, lifted out and applied to them, the goal has them as hypotheses, as CoreGoals reads them back, the tactic keeps
   its origin, and the theorem is checked again when it is declared *)
VerificationTest[
	With[
		{
			lambdaAbstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
			application = WolframInstitute`TypeTheory`PackageScope`application,
			boundVariable = WolframInstitute`TypeTheory`PackageScope`boundVariable,
			metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable,
			dependentFunctionType = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType
		},
		With[{introduced = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Implies[p, q], Implies[p, q]]], prelude, {"Introduce"[p, q]}]},
			Replace[First[introduced["CoreGoals"]]["Type"], dependentFunctionType[_, function_, dependentFunctionType[_, argument_, _, _], _] :> With[
				{
					term = lambdaAbstraction[HoldComplete["f"], function, lambdaAbstraction[HoldComplete["x"], argument,
						application[boundVariable[1], application[application[metavariable[1], boundVariable[1]], boundVariable[0]]], "Explicit"], "Explicit"],
					goals = {<|"Id" -> "g", "Context" -> {<|"Name" -> "f", "Type" -> function|>, <|"Name" -> "x", "Type" -> argument|>}, "Type" -> boundVariable[3]|>}
				},
				With[{refined = TypeTheoryTactic["Refine", term, goals, "Origin" -> "{\"kind\":\"refine\"}"][introduced]},
					With[{proved = TypeTheoryTactic["Assumption"][refined]},
						{
							Lookup[First[refined["CoreGoals"]], {"Id", "Case", "Type"}],
							Lookup[First[refined["CoreGoals"]]["Context"], "Name"],
							MatchQ[Last[refined["Tactics"]], TypeTheoryTactic["Refine", _, _, "Origin" -> "{\"kind\":\"refine\"}"]],
							proved["CoreGoals"],
							Head[Append[prelude, TypeTheoryTheorem[RefinedUnderBinders, proved]]]
						}
					]
				]
			]]
		]
	],
	{
		{"g", None, WolframInstitute`TypeTheory`PackageScope`boundVariable[3]},
		{HoldComplete[p], HoldComplete[q], HoldComplete["f"], HoldComplete["x"]},
		True,
		{},
		TypeTheoryEnvironment
	},
	TestID -> "Refine-solves-a-goal-with-a-core-term-whose-hole-under-its-binders-is-a-goal-with-them-as-hypotheses"
]

(* a goal of "Refine" keeps a local definition among its binders: the hole is applied to the other binders alone, the
   goal has the definition with its value, and the theorem declared takes it in as a local definition *)
VerificationTest[
	With[
		{
			lambdaAbstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
			localDefinition = WolframInstitute`TypeTheory`PackageScope`localDefinition,
			application = WolframInstitute`TypeTheory`PackageScope`application,
			boundVariable = WolframInstitute`TypeTheory`PackageScope`boundVariable,
			metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable,
			dependentFunctionType = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType
		},
		With[{introduced = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Implies[p, q], Implies[p, q]]], prelude, {"Introduce"[p, q]}]},
			Replace[First[introduced["CoreGoals"]]["Type"], dependentFunctionType[_, function_, dependentFunctionType[_, argument_, _, _], _] :> With[
				{
					term = lambdaAbstraction[HoldComplete["f"], function, lambdaAbstraction[HoldComplete["x"], argument,
						localDefinition[HoldComplete["y"], boundVariable[3], boundVariable[0],
							application[boundVariable[2], application[application[metavariable[1], boundVariable[2]], boundVariable[1]]]], "Explicit"], "Explicit"],
					goals = {<|
						"Id" -> "g",
						"Context" -> {<|"Name" -> "f", "Type" -> function|>, <|"Name" -> "x", "Type" -> argument|>, <|"Name" -> "y", "Type" -> boundVariable[3], "Value" -> boundVariable[0]|>},
						"Type" -> boundVariable[4]
					|>}
				},
				With[{refined = TypeTheoryTactic["Refine", term, goals][introduced]},
					With[{proved = TypeTheoryTactic["Exact", "y"][refined]},
						{
							Lookup[Last[First[refined["CoreGoals"]]["Context"]], {"Name", "Type", "Value"}],
							proved["CoreGoals"],
							Head[Append[prelude, TypeTheoryTheorem[RefinedWithDefinition, proved]]]
						}
					]
				]
			]]
		]
	],
	{
		{HoldComplete["y"], WolframInstitute`TypeTheory`PackageScope`boundVariable[3], WolframInstitute`TypeTheory`PackageScope`boundVariable[0]},
		{},
		TypeTheoryEnvironment
	},
	TestID -> "A-goal-of-Refine-keeps-a-local-definition-among-its-binders"
]

(* The local definition v is a sibling hole, or uses one lifted over x.
   A step using v must see the same value as CoreGoals after that hole closes. The finished proof term and the types of
   the holes are core terms through and through: localDefinition holds its parts, so one built with unevaluated parts
   kept the hypothesis it was built from, an association, and calls of abstractFreeVariables in the proof (the raw
   assignments keep a context in pendingAbstraction by design, so the finished term is what is checked) *)
VerificationTest[
	With[{
		application = WolframInstitute`TypeTheory`PackageScope`application,
		metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable,
		naturalLiteral = WolframInstitute`TypeTheory`PackageScope`naturalLiteral,
		start = TypeTheoryProof[1 == 1, prelude]
	},
		With[{type = First[start["CoreGoals"]]["Type"]}, {nat = type[[1, 1, 2]]},
			Table[
				With[{
					witness = If[lift, {<|"Name" -> "x", "Type" -> nat|>}, {}],
					value = If[lift, application[metavariable[1], naturalLiteral[1]], metavariable[1]]
				}, {
					refined = TypeTheoryTactic["Refine", metavariable[2], {
						<|"Id" -> "w", "Context" -> witness, "Type" -> nat|>,
						<|"Id" -> "goal", "Context" -> {<|"Name" -> "v", "Type" -> nat, "Value" -> value|>}, "Type" -> type|>
					}][start]
				}, {
					given = If[lift, TypeTheoryTactic["Exact", "x"][refined], TypeTheoryTactic["Exact", 1][refined]],
					other = TypeTheoryTactic["Exact", 0][refined]
				}, {proved = TypeTheoryTactic["Exact", "equalityReflexivity"["v"]][given]},
					{
						proved["CoreGoals"],
						Head[Append[prelude, TypeTheoryTheorem[RefinedSiblingValue, proved]]],
						FailureQ[TypeTheoryTactic["Exact", "equalityReflexivity"["v"]][other]],
						FreeQ[WolframInstitute`TypeTheory`PackageScope`completedProofTerm[proved], _Association | WolframInstitute`TypeTheory`PackageScope`abstractFreeVariables],
						FreeQ[Lookup[Values[First[proved]["Metavariables"]], "Type"], _Association]
					}
				],
				{lift, {False, True}}
			]
		]
	],
	ConstantArray[{{}, TypeTheoryEnvironment, True, True, True}, 2],
	TestID -> "Refine-substitutes-a-solved-sibling-in-the-value-of-a-local-definition"
]

(* A finished proof takes in each hole Refine lifted out of binders at once, and gets the term that testing each hole's
   proof to be whole gets. In a chain of such holes, each in the goal of the one before, as the steps of a proof by blocks
   make, the work grows with the chain as the term does, where testing each hole again doubled it at every hole: the calls
   of the test, counted, and the size of the term each grow by the same amount at each step. Each term is admitted by the
   kernel. A proof with a goal open is not finished, also where one goal's type uses another's hole; and a finished state
   whose innermost goal lost its assignment keeps a metavariable, which is not admitted *)
VerificationTest[
	With[
		{
			lambdaAbstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
			application = WolframInstitute`TypeTheory`PackageScope`application,
			boundVariable = WolframInstitute`TypeTheory`PackageScope`boundVariable,
			metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable,
			naturalLiteral = WolframInstitute`TypeTheory`PackageScope`naturalLiteral,
			dependentFunctionType = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType,
			completed = WolframInstitute`TypeTheory`PackageScope`completedProofTerm,
			instantiate = WolframInstitute`TypeTheory`PackageScope`instantiateProofTerm,
			catch = WolframInstitute`TypeTheory`PackageScope`catchKernelFailure,
			filled = WolframInstitute`TypeTheory`Proofs`ProofStates`Private`delayedHoleFilledQ
		},
		With[
			{
				(* p -> ... -> p with depth + 1 p, held, after Introduce[p] *)
				start = Function[depth, Replace[
					Nest[Function[held, Replace[held, HoldComplete[term_] :> HoldComplete[Implies[p, term]]]], HoldComplete[p], depth],
					HoldComplete[statement_] :> TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, statement], prelude, {"Introduce"[p]}]
				]],
				(* the goal argument -> body solved by fun x => ?1 x, ?1 a goal of type body with x a hypothesis; the goals have no
				   id, which the goal refined, still open, would repeat *)
				step = Function[proof, Replace[First[proof["CoreGoals"]]["Type"], dependentFunctionType[_, argument_, body_, _] :> TypeTheoryTactic[
					"Refine",
					lambdaAbstraction[HoldComplete["x"], argument, application[metavariable[1], boundVariable[0]], "Explicit"],
					{<|"Context" -> {<|"Name" -> "x", "Type" -> argument|>}, "Type" -> body|>}
				][proof]]],
				(* the calls of the test while expression evaluates *)
				counted = Function[expression, Internal`InheritedBlock[{filled}, Module[{count = 0},
					DownValues[filled] = Prepend[DownValues[filled], HoldPattern[filled[___]] :> Null /; (count++; False)];
					expression;
					count
				]], HoldFirst],
				uniform = Function[values, Min[values] > 0 && Union[Differences[values, 2]] === {0}]
			},
			With[{chains = Map[Function[depth, Nest[step, start[depth], depth]], Range[5]]},
				With[{proofs = Map[TypeTheoryTactic["Assumption"], chains]},
					{
						Map[Function[proof, completed[proof] === instantiate[First[proof], metavariable[First[proof]["Root"]]]], proofs],
						MapIndexed[Function[{proof, index}, With[{name = "nestedLiftedHoles" <> ToString[First[index]]}, Head[Append[prelude, TypeTheoryTheorem[name, proof]]]]], proofs],
						uniform[Map[Function[proof, counted[completed[proof]]], proofs]],
						uniform[Map[Function[proof, LeafCount[completed[proof]]], proofs]],
						catch[completed[Last[chains]]]["Tag"],
						With[{initial = TypeTheoryProof[1 == 1, prelude]},
							With[{type = First[initial["CoreGoals"]]["Type"]}, {nat = type[[1, 1, 2]]},
								Table[
									With[{
										witness = If[lift, {<|"Name" -> "x", "Type" -> nat|>}, {}],
										value = If[lift, application[metavariable[1], naturalLiteral[1]], metavariable[1]]
									}, {
										refined = TypeTheoryTactic["Refine", metavariable[2], {
											<|"Id" -> "w", "Context" -> witness, "Type" -> nat|>,
											<|"Id" -> "goal", "Context" -> {<|"Name" -> "v", "Type" -> nat, "Value" -> value|>}, "Type" -> type|>
										}][initial]
									}, {given = If[lift, TypeTheoryTactic["Exact", "x"][refined], TypeTheoryTactic["Exact", 1][refined]]},
									{proved = TypeTheoryTactic["Exact", "equalityReflexivity"["v"]][given]},
										{
											catch[completed[refined]]["Tag"],
											catch[completed[given]]["Tag"],
											completed[proved] === instantiate[First[proved], metavariable[First[proved]["Root"]]]
										}
									],
									{lift, {False, True}}
								]
							]
						],
						With[{state = First[proofs[[3]]]},
							With[{innermost = SelectFirst[Lookup[Values[state["DelayedHoles"]], "Goal"], Function[goal, FreeQ[state["Assignments"][goal], _metavariable]]]},
								With[{forgedState = Append[state, "Assignments" -> KeyDrop[state["Assignments"], {innermost}]]},
									With[{forged = TypeTheoryProof[forgedState]},
										{
											forgedState["Goals"],
											! FreeQ[completed[forged], _metavariable],
											FailureQ[Append[prelude, TypeTheoryTheorem["missingInnermostAssignment", forged]]]
										}
									]
								]
							]
						]
					}
				]
			]
		]
	],
	{
		ConstantArray[True, 5],
		ConstantArray[TypeTheoryEnvironment, 5],
		True,
		True,
		"ProofIncomplete",
		ConstantArray[{"ProofIncomplete", "ProofIncomplete", True}, 2],
		{{}, True, True}
	},
	TestID -> "A-finished-proof-takes-in-a-chain-of-lifted-holes-in-linear-work-the-same-term-admitted"
]

(* a goal's type may mention another goal's hole, as a premise mentions its witness, listed before it or after it;
   "Focus" takes a goal by its id; solving the premise solves the witness by unification, and a witness given first
   leaves the premise about it *)
VerificationTest[
	With[
		{
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable
		},
		With[{introduced = TypeTheoryProof[ForAll[{Typed[P, TypeSpecifier[{NonNegativeIntegers} -> TypeUniverse[0]]], Typed[h, P[0]]}, Exists[{Typed[x, NonNegativeIntegers]}, P[x]]], prelude, {"Introduce"[P, h]}]},
			Replace[First[introduced["CoreGoals"]]["Type"], application[application[constantReference[HoldComplete[Exists], levels_], domain_], predicate_] :> With[
				{
					term = application[application[application[application[constantReference[HoldComplete["existsIntroduction"], levels], domain], predicate], metavariable[1]], metavariable[2]],
					goals = {<|"Id" -> "witness", "Type" -> domain|>, <|"Id" -> "premise", "Type" -> application[predicate, metavariable[1]], "Case" -> "intro"|>}
				},
				With[
					{
						refined = TypeTheoryTactic["Refine", term, goals][introduced],
						premiseFirst = TypeTheoryTactic[
							"Refine",
							application[application[application[application[constantReference[HoldComplete["existsIntroduction"], levels], domain], predicate], metavariable[2]], metavariable[1]],
							{<|"Id" -> "premise", "Type" -> application[predicate, metavariable[2]]|>, <|"Id" -> "witness", "Type" -> domain|>}
						][introduced]
					},
					With[
						{
							focused = TypeTheoryTactic["Focus", "premise"][refined],
							witnessGiven = TypeTheoryTactic["Exact", 0][TypeTheoryTactic["Focus", "witness"][premiseFirst]]
						},
						With[{proved = TypeTheoryTactic["Exact", h][focused], provedAgain = TypeTheoryTactic["Exact", h][witnessGiven]},
							{
								Lookup[refined["CoreGoals"], "Id"],
								Last[refined["CoreGoals"]]["Type"] === application[predicate, metavariable["witness"]],
								Last[refined["CoreGoals"]]["Case"],
								Lookup[focused["CoreGoals"], "Id"],
								First[TypeTheoryTactic["Focus", "nothing"][refined]],
								proved["CoreGoals"],
								Head[Append[prelude, TypeTheoryTheorem[RefinedWitness, proved]]],
								First[premiseFirst["CoreGoals"]]["Type"] === application[predicate, metavariable["witness"]],
								Lookup[witnessGiven["CoreGoals"], "Id"],
								provedAgain["CoreGoals"],
								Head[Append[prelude, TypeTheoryTheorem[RefinedWitnessFirst, provedAgain]]]
							}
						]
					]
				]
			]]
		]
	],
	{{"witness", "premise"}, True, HoldComplete["intro"], {"premise", "witness"}, "GoalUnknown", {}, TypeTheoryEnvironment, True, {"premise"}, {}, TypeTheoryEnvironment},
	TestID -> "A-goal-of-Refine-may-mention-another-goals-hole-and-Focus-takes-a-goal-by-its-id"
]

(* "Focus", k puts the kth open goal first, counted from the last for a negative k, so that a goal no "Refine" named, as
   those "Constructor" leaves, can be chosen; the others keep their order, and a position beyond the goals is refused *)
VerificationTest[
	With[{split = TypeTheoryProof[1 == 1 && 2 == 2, prelude, {TypeTheoryTactic["Constructor"]}]},
		With[
			{
				second = TypeTheoryTactic["Exact", "equalityReflexivity"[2]][TypeTheoryTactic["Focus", 2][split]],
				last = TypeTheoryTactic["Exact", "equalityReflexivity"[2]][TypeTheoryTactic["Focus", -1][split]]
			},
			{
				Lookup[split["CoreGoals"], "Id"],
				FailureQ[TypeTheoryTactic["Exact", "equalityReflexivity"[2]][split]],
				Length[second["CoreGoals"]],
				Length[last["CoreGoals"]],
				Head[Append[prelude, TypeTheoryTheorem[FocusedSecondGoal, TypeTheoryTactic["Exact", "equalityReflexivity"[1]][second]]]],
				TypeTheoryTactic["Focus", 1][split]["CoreGoals"] === split["CoreGoals"],
				Map[Function[position, First[TypeTheoryTactic["Focus", position][split]]], {3, -3, 0}]
			}
		]
	],
	{{None, None}, True, 1, 1, TypeTheoryEnvironment, True, {"GoalUnknown", "GoalUnknown", "GoalUnknown"}},
	TestID -> "Focus-takes-the-kth-open-goal-counted-from-the-last-for-a-negative-k"
]

(* "Clear" removes hypotheses nothing left depends on, so that "Assumption" no longer sees them, and refuses one the goal,
   another hypothesis or an unknown name needs *)
VerificationTest[
	With[
		{
			pair = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, m == m], prelude, {"Introduce"[n, m]}],
			guarded = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n == 0, True]], prelude, {"Introduce"[n, h]}],
			assumed = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], prelude, {"Introduce"[p, h]}]
		},
		With[{cleared = TypeTheoryTactic["Clear", n][pair]},
			{
				Lookup[First[cleared["CoreGoals"]]["Context"], "Name"],
				Head[Append[prelude, TypeTheoryTheorem[ClearedUnused, TypeTheoryTactic["Reflexivity"][cleared]]]],
				First[TypeTheoryTactic["Clear", m][pair]],
				First[TypeTheoryTactic["Clear", n][guarded]],
				First[TypeTheoryTactic["Clear", h, n][guarded]["CoreGoals"]]["Context"],
				TypeTheoryTactic["Assumption"][assumed]["CoreGoals"],
				FailureQ[TypeTheoryTactic["Assumption"][TypeTheoryTactic["Clear", h][assumed]]],
				First[TypeTheoryTactic["Clear", p][assumed]],
				First[TypeTheoryTactic["Clear", k][assumed]]
			}
		]
	],
	{
		{HoldComplete[m]}, TypeTheoryEnvironment, "HypothesisInUse", "HypothesisInUse", {}, {}, True, "HypothesisInUse",
		"UnknownHypothesis"
	},
	TestID -> "Clear-removes-hypotheses-nothing-left-depends-on"
]

(* "Clear" takes a hypothesis by its position among the goal's hypotheses as well, counted from the last for a negative
   position, so that it reaches one a later hypothesis of the same name shadows, which the name gives not *)
VerificationTest[
	With[{shadowed = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, m == m], prelude, {"Introduce"[n, n]}]},
		With[{cleared = TypeTheoryTactic["Clear", 1][shadowed]},
			{
				Lookup[First[shadowed["CoreGoals"]]["Context"], "Name"],
				Lookup[First[cleared["CoreGoals"]]["Context"], "Name"],
				Head[Append[prelude, TypeTheoryTheorem[ClearedShadowed, TypeTheoryTactic["Reflexivity"][cleared]]]],
				First[TypeTheoryTactic["Clear", n][shadowed]],
				First[TypeTheoryTactic["Clear", -1][shadowed]],
				Length[First[TypeTheoryTactic["Clear", -2][shadowed]["CoreGoals"]]["Context"]],
				Map[Function[position, First[TypeTheoryTactic["Clear", position][shadowed]]], {3, -3, 0}]
			}
		]
	],
	{
		{HoldComplete[n], HoldComplete[n]}, {HoldComplete[n]}, TypeTheoryEnvironment, "HypothesisInUse", "HypothesisInUse", 1,
		{"UnknownHypothesis", "UnknownHypothesis", "UnknownHypothesis"}
	},
	TestID -> "Clear-takes-a-hypothesis-by-its-position-which-reaches-one-a-later-name-shadows"
]

(* a goal of "Refine" cleared keeps its id and case; a hypothesis the hole of another goal may use is not cleared from a
   goal whose type mentions that hole, as the premise mentions its witness *)
VerificationTest[
	With[
		{
			application = WolframInstitute`TypeTheory`PackageScope`application,
			constantReference = WolframInstitute`TypeTheory`PackageScope`constantReference,
			metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable
		},
		With[{introduced = TypeTheoryProof[ForAll[{Typed[P, TypeSpecifier[{NonNegativeIntegers} -> TypeUniverse[0]]], Typed[h, P[0]]}, Exists[{Typed[x, NonNegativeIntegers]}, P[x]]], prelude, {"Introduce"[P, h]}]},
			Replace[First[introduced["CoreGoals"]]["Type"], application[application[constantReference[HoldComplete[Exists], levels_], domain_], predicate_] :> With[
				{
					term = application[application[application[application[constantReference[HoldComplete["existsIntroduction"], levels], domain], predicate], metavariable[1]], metavariable[2]],
					goals = {<|"Id" -> "witness", "Type" -> domain|>, <|"Id" -> "premise", "Type" -> application[predicate, metavariable[1]], "Case" -> "intro"|>}
				},
				With[{refined = TypeTheoryTactic["Refine", term, goals][introduced]},
					With[{cleared = TypeTheoryTactic["Clear", h][refined]},
						With[{proved = TypeTheoryTactic["Exact", h][TypeTheoryTactic["Exact", 0][cleared]]},
							{
								Lookup[cleared["CoreGoals"], "Id"],
								Lookup[First[cleared["CoreGoals"]]["Context"], "Name"],
								First[TypeTheoryTactic["Clear", h][TypeTheoryTactic["Focus", "premise"][refined]]],
								Lookup[First[TypeTheoryTactic["Clear", h][TypeTheoryTactic["Focus", "premise"][TypeTheoryTactic["Exact", 0][refined]]]["CoreGoals"]], {"Id", "Case"}],
								proved["CoreGoals"],
								Head[Append[prelude, TypeTheoryTheorem[ClearedWitness, proved]]]
							}
						]
					]
				]
			]]
		]
	],
	{{"witness", "premise"}, {HoldComplete[P]}, "HypothesisInUse", {"premise", HoldComplete["intro"]}, {}, TypeTheoryEnvironment},
	TestID -> "A-goal-of-Refine-cleared-keeps-its-id-and-a-hypothesis-a-mentioned-hole-may-use-stays"
]

(* a closed core term, with no goals listed, solves the goal as "Exact" does *)
VerificationTest[
	With[
		{
			lambdaAbstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
			boundVariable = WolframInstitute`TypeTheory`PackageScope`boundVariable
		},
		With[{introduced = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], prelude, {"Introduce"[p]}]},
			With[{proved = TypeTheoryTactic["Refine", lambdaAbstraction[HoldComplete["x"], boundVariable[0], boundVariable[0], "Explicit"], {}][introduced]},
				{proved["CoreGoals"], Head[Append[prelude, TypeTheoryTheorem[RefinedClosed, proved]]]}
			]
		]
	],
	{{}, TypeTheoryEnvironment},
	TestID -> "A-closed-core-term-with-no-goals-listed-solves-the-goal"
]

(* "Refine" refuses at once a hole of the wrong type, a hole that names no goal, a variable beyond the hypotheses, goals
   whose types mention one another in a cycle, an id an open goal has, and arguments that would evaluate, which it never
   evaluates *)
VerificationTest[
	With[
		{
			lambdaAbstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction,
			application = WolframInstitute`TypeTheory`PackageScope`application,
			boundVariable = WolframInstitute`TypeTheory`PackageScope`boundVariable,
			metavariable = WolframInstitute`TypeTheory`PackageScope`metavariable,
			dependentFunctionType = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType
		},
		With[{introduced = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Implies[p, q], Implies[p, q]]], prelude, {"Introduce"[p, q]}]},
			Replace[First[introduced["CoreGoals"]]["Type"], dependentFunctionType[_, function_, dependentFunctionType[_, argument_, _, _], _] :> With[
				{
					term = lambdaAbstraction[HoldComplete["f"], function, lambdaAbstraction[HoldComplete["x"], argument,
						application[boundVariable[1], application[application[metavariable[1], boundVariable[1]], boundVariable[0]]], "Explicit"], "Explicit"],
					binders = {<|"Name" -> "f", "Type" -> function|>, <|"Name" -> "x", "Type" -> argument|>}
				},
				{
					FailureQ[TypeTheoryTactic["Refine", term, {<|"Context" -> binders, "Type" -> boundVariable[2]|>}][introduced]],
					First[TypeTheoryTactic["Refine", application[metavariable[2], boundVariable[0]], {<|"Type" -> boundVariable[0]|>}][introduced]],
					First[TypeTheoryTactic["Refine", boundVariable[7], {}][introduced]],
					First[TypeTheoryTactic["Refine", metavariable[1], {<|"Type" -> metavariable[2]|>, <|"Type" -> metavariable[1]|>}][introduced]],
					First[TypeTheoryTactic["Refine", metavariable[1], {<|"Id" -> "a", "Type" -> boundVariable[0]|>, <|"Id" -> "a", "Type" -> boundVariable[0]|>}][introduced]],
					First[TypeTheoryTactic["Refine", $refinementEvaluated = True, {}][introduced]],
					ValueQ[$refinementEvaluated]
				}
			]]
		]
	],
	{True, "RefinementHole", "RefinementUnbound", "RefinementCyclic", "RefinementInvalid", "RefinementInvalid", False},
	TestID -> "Refine-refuses-a-wrong-hole-type-an-unknown-hole-an-unbound-variable-a-cycle-a-repeated-id-and-arguments-that-evaluate"
]

(* a term in place of a tactic proves the goal as "Exact" does: a theorem applied, a hypothesis, a hypothesis applied, a
   constant alone; a name that is neither a tactic, nor a constant, nor a hypothesis is an unknown tactic *)
VerificationTest[
	{
		Lookup[First[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, n + m == m + n], prelude,
			{"Introduce"[n, m], "additionCommutativity"[n, m]}]], "Goals"],
		Lookup[First[TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Implies[p, q], Implies[p, q]]], prelude,
			{"Introduce"[p, q, f, x], f[x]}]], "Goals"],
		Lookup[First[TypeTheoryProof[True, prelude, {"trueIntroduction"}]], "Goals"],
		First[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n], prelude, {"Introduce"[n], "Reflexivty"}]],
		First[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n], prelude, {"Introdce"[n], "Reflexivity"}]]
	},
	{{}, {}, {}, "UnknownTactic", "UnknownTactic"},
	TestID -> "A-term-in-place-of-a-tactic-proves-the-goal-and-a-misspelled-tactic-is-unknown"
]

VerificationTest[
	First @ Append[prelude, TypeTheoryTheorem[Absurd, TypeTheoryProof[False, prelude]]],
	"ProofIncomplete",
	TestID -> "An-unfinished-proof-cannot-be-declared"
]

VerificationTest[
	(* the display holds the proof itself, so the cell turned to InputForm is the proof *)
	{
		MatchQ[ToBoxes[zeroLeft], InterpretationBox[_FrameBox, proof_ /; proof === zeroLeft]],
		MatchQ[ToBoxes[TypeTheoryProof[2 + 2 == 4, prelude]], InterpretationBox[_FrameBox, _TypeTheoryProof]],
		ToExpression[ToBoxes[zeroLeft], StandardForm] === zeroLeft
	},
	{True, True, True},
	TestID -> "A-proof-displays-its-goals"
]

VerificationTest[
	ToExpression[ToBoxes[zeroLeft]] === zeroLeft,
	True,
	TestID -> "A-proof-display-is-interpreted-as-the-proof"
]

VerificationTest[
	(* a finished proof reads Proof complete in the colors of a proof with goals, Proof in bold and complete in gray *)
	With[{boxes = ToBoxes[TypeTheoryProof[2 + 2 == 4, prelude, {"Decide"}]]},
		{! FreeQ[boxes, "\"Proof\""] && ! FreeQ[boxes, "\" complete\""], FreeQ[boxes, StandardGreen]}
	],
	{True, True},
	TestID -> "A-finished-proof-reads-Proof-complete-in-no-green"
]

VerificationTest[
	{
		TypeTheoryCheck[TypeTheoryTerm["equalityReflexivity"[4], prelude], TypeTheoryTerm[2 + 2 == 4]][[1]],
		TypeTheoryCheck[TypeTheoryEnvironment[{TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]}]][[1]]
	},
	{"TypeChecked", "EnvironmentChecked"},
	TestID -> "A-check-that-passes-gives-a-Success"
]

(* Rewrite, Constructor, Cases, Generalize, and induction on families and with dependent hypotheses *)

rewritten = TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x == y, y + 1 == x + 1]], prelude, {
	TypeTheoryTactic["Introduce", x, y, h],
	TypeTheoryTactic["Rewrite", h, "RightToLeft"]
}]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x == y, x + 0 == y]], prelude, {
		TypeTheoryTactic["Introduce", x, y, h],
		TypeTheoryTactic["Rewrite", h]
	}]["Goals"],
	{TypeTheoryTerm[RightTee[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[h, x == y]}, y + 0 == y], prelude]},
	TestID -> "Rewrite-replaces-the-left-side-of-an-equation"
]

VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, a + b + c == b + a + c], prelude, {
			TypeTheoryTactic["Introduce", a, b, c],
			TypeTheoryTactic["Rewrite", "additionCommutativity"]
		}]["Goals"],
		rewritten["Goals"]
	},
	{{}, {}},
	TestID -> "Rewrite-finds-an-instance-of-a-lemma-and-closes-a-goal-it-makes-reflexive"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x == y, Exists[{Typed[k, NonNegativeIntegers]}, k + x == k + y]]], prelude, {
		TypeTheoryTactic["Introduce", x, y, h],
		TypeTheoryTactic["Rewrite", h]
	}]["Goals"],
	{TypeTheoryTerm[RightTee[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers], Typed[h, x == y]}, Exists[{Typed[k, NonNegativeIntegers]}, k + y == k + y]], prelude]},
	TestID -> "Rewrite-reaches-under-binders"
]

VerificationTest[
	{
		First @ TypeTheoryProof[ForAll[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, Implies[x == y, 1 == 1 + 0]], prelude, {
			TypeTheoryTactic["Introduce", x, y, h],
			TypeTheoryTactic["Rewrite", h]
		}],
		First @ TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], prelude, {
			TypeTheoryTactic["Introduce", p, hp],
			TypeTheoryTactic["Rewrite", hp]
		}]
	},
	{"NoInstance", "EquationExpected"},
	TestID -> "Rewrite-without-an-instance-or-an-equation-gives-a-Failure"
]

VerificationTest[
	MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[SuccessorRespectsEquality, rewritten]}]], _Success],
	True,
	TestID -> "A-proof-by-Rewrite-is-a-theorem"
]

VerificationTest[
	{
		TypeTheoryProof[And[True, True], prelude, {TypeTheoryTactic["Constructor"], TypeTheoryTactic["Constructor"], TypeTheoryTactic["Constructor"]}]["Goals"],
		TypeTheoryProof[Exists[{Typed[k, NonNegativeIntegers]}, k == 2], prelude, {TypeTheoryTactic["Constructor"], TypeTheoryTactic["Exact", "equalityReflexivity"[2]]}]["Goals"],
		First @ TypeTheoryProof[False, prelude, {TypeTheoryTactic["Constructor"]}],
		First @ TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[p, p]], prelude, {TypeTheoryTactic["Constructor"]}]
	},
	{{}, {}, "NoConstructorApplies", "InductiveTypeExpected"},
	TestID -> "Constructor-applies-the-first-constructor-that-fits"
]

VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[And[p, q], And[q, p]]], prelude, {
			TypeTheoryTactic["Introduce", p, q, h],
			TypeTheoryTactic["Cases", h],
			TypeTheoryTactic["Introduce", hp, hq],
			TypeTheoryTactic["Constructor"],
			TypeTheoryTactic["Exact", hq],
			TypeTheoryTactic["Exact", hp]
		}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]], Typed[q, TypeUniverse[0]]}, Implies[Or[p, q], Or[q, p]]], prelude, {
			TypeTheoryTactic["Introduce", p, q, h],
			TypeTheoryTactic["Cases", h],
			TypeTheoryTactic["Introduce", hp],
			TypeTheoryTactic["Apply", "orIntroductionRight"],
			TypeTheoryTactic["Exact", hp],
			TypeTheoryTactic["Introduce", hq],
			TypeTheoryTactic["Apply", "orIntroductionLeft"],
			TypeTheoryTactic["Exact", hq]
		}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, Implies[False, p]], prelude, {TypeTheoryTactic["Introduce", p, h], TypeTheoryTactic["Cases", h]}]["Goals"]
	},
	{{}, {}, {}},
	TestID -> "Cases-splits-a-hypothesis-of-a-connective"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Or[n == 0, Exists[{Typed[k, NonNegativeIntegers]}, n == k + 1]]], prelude, {
		TypeTheoryTactic["Introduce", n],
		TypeTheoryTactic["Cases", n]
	}]["Goals"],
	With[{n = WolframInstitute`TypeTheory`Library`Prelude`Private`n},
		{
			TypeTheoryTerm[RightTee[{}, Or["zero" == 0, Exists[{Typed[k, NonNegativeIntegers]}, "zero" == k + 1]]], prelude],
			TypeTheoryTerm[RightTee[{}, ForAll[{Typed[n, NonNegativeIntegers]}, Or["successor"[n] == 0, Exists[{Typed[k, NonNegativeIntegers]}, "successor"[n] == k + 1]]]], prelude]
		}
	],
	TestID -> "Cases-gives-the-fields-without-induction-hypotheses"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[h, n + 0 == n]}, 0 + n == n], prelude, {
		TypeTheoryTactic["Introduce", n, h],
		TypeTheoryTactic["Induction", n]
	}]["Goals"],
	With[{n = WolframInstitute`TypeTheory`Library`Prelude`Private`n},
		{
			TypeTheoryTerm[RightTee[{}, Implies["zero" + 0 == "zero", 0 + "zero" == "zero"]], prelude],
			TypeTheoryTerm[RightTee[{}, ForAll[{Typed[n, NonNegativeIntegers]}, Implies[
				Implies[n + 0 == n, 0 + n == n],
				Implies["successor"[n] + 0 == "successor"[n], 0 + "successor"[n] == "successor"[n]]
			]]], prelude]
		}
	],
	TestID -> "Induction-generalizes-the-hypotheses-that-depend-on-the-variable"
]

VerificationTest[
	With[
		{
			proof = TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a <= b, a <= b + 1]], prelude, {
				TypeTheoryTactic["Introduce", a, b, h],
				TypeTheoryTactic["Induction", h],
				TypeTheoryTactic["Apply", "lessEqualStep"],
				TypeTheoryTactic["Apply", "lessEqualReflexivity"],
				TypeTheoryTactic["Introduce", m, hm, ih],
				TypeTheoryTactic["Apply", "lessEqualStep"],
				TypeTheoryTactic["Exact", ih]
			}]
		},
		{proof["Goals"], MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[LessEqualSuccessorRight, proof]}]], _Success]}
	],
	{{}, True},
	TestID -> "Induction-on-an-inductive-family-whose-index-is-a-variable"
]

VerificationTest[
	First @ TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a <= b + 1, a <= b + 2]], prelude, {
		TypeTheoryTactic["Introduce", a, b, h],
		TypeTheoryTactic["Induction", h]
	}],
	"IndexNotVariable",
	TestID -> "Induction-on-a-family-whose-index-is-not-a-variable-gives-a-Failure"
]

VerificationTest[
	TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n == m, m == n]], prelude, {
		TypeTheoryTactic["Introduce", n, m, h],
		TypeTheoryTactic["Generalize", m]
	}]["Goals"],
	{TypeTheoryTerm[RightTee[{Typed[n, NonNegativeIntegers]}, ForAll[{Typed[m, NonNegativeIntegers]}, Implies[n == m, m == n]]], prelude]},
	TestID -> "Generalize-moves-a-hypothesis-and-those-that-depend-on-it-back-into-the-goal"
]

(* Change, RewriteRepeated and Decide, and laws of lists proved with tactics alone *)

joinEmpty = TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[l, {\[Alpha]}]}, Join[l, {}] == l], prelude, {
	TypeTheoryTactic["Introduce", \[Alpha], l],
	TypeTheoryTactic["Induction", l],
	TypeTheoryTactic["Reflexivity"],
	TypeTheoryTactic["Introduce", x, rest, ih],
	TypeTheoryTactic["Change", Prepend[x][Join[rest, {}]] == Prepend[x][rest]],
	TypeTheoryTactic["Rewrite", ih]
}]

reverseTwice = TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[l, {\[Alpha]}]}, Reverse[Reverse[l]] == l], prelude, {
	TypeTheoryTactic["Introduce", \[Alpha], l],
	TypeTheoryTactic["Induction", l],
	TypeTheoryTactic["Reflexivity"],
	TypeTheoryTactic["Introduce", x, rest, ih],
	TypeTheoryTactic["Change", Reverse[Join[Reverse[rest], Prepend[x][{}]]] == Prepend[x][rest]],
	TypeTheoryTactic["Rewrite", "reverseJoin"],
	TypeTheoryTactic["Rewrite", ih],
	TypeTheoryTactic["Reflexivity"]
}]

VerificationTest[
	{
		joinEmpty["Goals"],
		reverseTwice["Goals"],
		MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[JoinEmptyAgain, joinEmpty], TypeTheoryTheorem[ReverseTwice, reverseTwice]}]], _Success]
	},
	{{}, {}, True},
	TestID -> "Laws-of-lists-are-proved-with-tactics"
]

VerificationTest[
	First @ TypeTheoryProof[2 + 2 == 4, prelude, {TypeTheoryTactic["Change", 2 + 2 == 5]}],
	"NotDefinitionallyEqual",
	TestID -> "Change-needs-a-statement-equal-by-computation"
]

VerificationTest[
	{
		TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}], Typed[b, {\[Alpha]}]}, Length[Reverse[Join[a, b]]] == Length[a] + Length[b]], prelude, {
			TypeTheoryTactic["Introduce", \[Alpha], a, b],
			TypeTheoryTactic["RewriteRepeated", {"lengthReverse", "lengthJoin"}]
		}]["Goals"],
		TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}], Typed[b, {\[Alpha]}]}, Length[Reverse[Join[a, b]]] == Length[b] + Length[a]], prelude, {
			TypeTheoryTactic["Introduce", \[Alpha], a, b],
			TypeTheoryTactic["RewriteRepeated", "lengthReverse", "lengthJoin"]
		}]["Goals"]
	},
	{
		{},
		{TypeTheoryTerm[RightTee[{Typed[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}], Typed[b, {\[Alpha]}]}, Length[a] + Length[b] == Length[b] + Length[a]], prelude]}
	},
	TestID -> "RewriteRepeated-rewrites-with-the-lemmas-and-closes-what-becomes-reflexive"
]

VerificationTest[
	First @ TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m == m + 1], prelude, {
		TypeTheoryTactic["Introduce", m],
		TypeTheoryTactic["RewriteRepeated", "additionCommutativity"]
	}],
	"NoProgress",
	TestID -> "RewriteRepeated-that-leaves-the-goal-as-it-is-gives-a-Failure"
]

(* the tactic was named "Simplify", which is a function of the Wolfram Language that does something else: the old name
   is a Failure that names the new one *)
VerificationTest[
	With[{failure = TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m + 0 == m], prelude, {TypeTheoryTactic["Introduce", m], TypeTheoryTactic["Simplify", {"additionZeroRight"}]}]},
		{First[failure], StringContainsQ[ToString[failure["Message"]], "RewriteRepeated"]}
	],
	{"UnknownTactic", True},
	TestID -> "The-tactic-Simplify-is-named-RewriteRepeated"
]

VerificationTest[
	{
		TypeTheoryProof[And[3 + 4 == 7, Or[5 <= 2, Not[2 == 3]]], prelude, {TypeTheoryTactic["Decide"]}]["Goals"],
		TypeTheoryProof[2 < 5, prelude, {TypeTheoryTactic["Decide"]}]["Goals"],
		TypeTheoryProof[2 != 3, prelude, {TypeTheoryTactic["Decide"]}]["Goals"],
		First @ TypeTheoryProof[2 + 2 == 5, prelude, {TypeTheoryTactic["Decide"]}],
		First @ TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n <= n + 1], prelude, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Decide"]}]
	},
	{{}, {}, {}, "DecidedFalse", "NotDecided"},
	TestID -> "Decide-proves-closed-statements-by-computing-their-decision"
]

VerificationTest[
	First @ TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers]}, ForAll[{Typed[y, NonNegativeIntegers]}, y == x]], prelude, {
		TypeTheoryTactic["Constructor"],
		TypeTheoryTactic["Introduce", y],
		TypeTheoryTactic["Exact", "equalityReflexivity"[y]]
	}],
	"TypeMismatch",
	TestID -> "A-goal-is-not-solved-with-a-hypothesis-it-does-not-have"
]

(* RewriteRepeated unfolds a definition it is given where the definition computes, and Rewrite reaches into hypotheses *)

joinAssociativity = TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}], Typed[b, {\[Alpha]}], Typed[c, {\[Alpha]}]}, Join[Join[a, b], c] == Join[a, Join[b, c]]], prelude, {
	TypeTheoryTactic["Introduce", \[Alpha], a, b, c],
	TypeTheoryTactic["Induction", a],
	TypeTheoryTactic["RewriteRepeated", Join],
	TypeTheoryTactic["Introduce", x, rest, ih],
	TypeTheoryTactic["RewriteRepeated", Join, ih]
}]

lengthJoin = TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}], Typed[b, {\[Alpha]}]}, Length[Join[a, b]] == Length[a] + Length[b]], prelude, {
	TypeTheoryTactic["Introduce", \[Alpha], a, b],
	TypeTheoryTactic["Induction", a],
	TypeTheoryTactic["RewriteRepeated", Join, Length, "additionZeroLeft"],
	TypeTheoryTactic["Introduce", x, rest, ih],
	TypeTheoryTactic["RewriteRepeated", Join, Length, ih, "additionSuccessorLeft"]
}]

reverseJoin = TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}], Typed[b, {\[Alpha]}]}, Reverse[Join[a, b]] == Join[Reverse[b], Reverse[a]]], prelude, {
	TypeTheoryTactic["Introduce", \[Alpha], a, b],
	TypeTheoryTactic["Induction", a],
	TypeTheoryTactic["RewriteRepeated", Join, Reverse, "joinEmptyRight"],
	TypeTheoryTactic["Introduce", x, rest, ih],
	TypeTheoryTactic["RewriteRepeated", Join, Reverse, ih, Append, "joinAssociativity"]
}]

VerificationTest[
	{
		joinAssociativity["Goals"],
		lengthJoin["Goals"],
		reverseJoin["Goals"],
		MatchQ[
			TypeTheoryCheck[TypeTheoryEnvironment[prelude, {
				TypeTheoryTheorem[JoinAssociativityAgain, joinAssociativity],
				TypeTheoryTheorem[LengthJoinAgain, lengthJoin],
				TypeTheoryTheorem[ReverseJoinAgain, reverseJoin]
			}]],
			_Success
		]
	},
	{{}, {}, {}, True},
	TestID -> "RewriteRepeated-unfolds-a-definition-by-recursion-where-it-computes"
]

VerificationTest[
	{
		TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]], Typed[a, {\[Alpha]}]}, Reverse[Prepend[x][a]] == Append[Reverse[a], x]], prelude, {
			TypeTheoryTactic["Introduce", \[Alpha], x, a],
			TypeTheoryTactic["RewriteRepeated", Reverse]
		}]["Goals"],
		TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[x, \[Alpha]], Typed[a, {\[Alpha]}]}, Append[a, x] == Join[a, Prepend[x][{}]]], prelude, {
			TypeTheoryTactic["Introduce", \[Alpha], x, a],
			TypeTheoryTactic["RewriteRepeated", Append]
		}]["Goals"],
		First @ TypeTheoryProof[ForAll[{TypedImplicit[\[Alpha], TypeUniverse[u + 1]], Typed[a, {\[Alpha]}]}, Join[a, {}] == a], prelude, {
			TypeTheoryTactic["Introduce", \[Alpha], a],
			TypeTheoryTactic["RewriteRepeated", Join]
		}]
	},
	{{}, {}, "NoProgress"},
	TestID -> "RewriteRepeated-folds-recursive-calls-back-and-leaves-a-definition-that-does-not-compute"
]

VerificationTest[
	With[
		{
			forward = TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a == b, Implies[a + 1 == 3, b + 1 == 3]]], prelude, {
				TypeTheoryTactic["Introduce", a, b, h, k],
				TypeTheoryTactic["Rewrite", h, "At" -> k]
			}],
			backward = TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, Implies[a == b, Implies[b + 1 == 3, a + 1 == 3]]], prelude, {
				TypeTheoryTactic["Introduce", a, b, h, k],
				TypeTheoryTactic["Rewrite", h, "RightToLeft", "At" -> k],
				TypeTheoryTactic["Exact", k]
			}]
		},
		{
			forward["Goals"],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[prelude, {
					TypeTheoryTheorem[RewrittenHypothesis, TypeTheoryTactic["Exact", k][forward]],
					TypeTheoryTheorem[RewrittenHypothesisBack, backward]
				}]],
				_Success
			]
		}
	],
	{
		{TypeTheoryTerm[RightTee[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[h, a == b], Typed[k, b + 1 == 3]}, b + 1 == 3], prelude]},
		True
	},
	TestID -> "Rewrite-at-a-hypothesis-replaces-it-with-the-rewritten-one"
]

(* Wolfram finds, the kernel checks *)

VerificationTest[
	With[
		{
			pythagorean = TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, And[x^2 + y^2 == 25, x < y, 0 < x]], prelude, {TypeTheoryTactic["FindInstance"]}],
			taxicab = TypeTheoryProof[Exists[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers]}, And[a^3 + b^3 == c^3 + 1, 1 < a, a < b]], prelude, {
				TypeTheoryTactic["FindInstance"]
			}]
		},
		{
			pythagorean["Goals"],
			pythagorean["Term"],
			taxicab["Goals"],
			MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[PythagoreanPair, pythagorean], TypeTheoryTheorem[Taxicab, taxicab]}]], _Success]
		}
	],
	{
		{},
		TypeTheoryTerm[
			Typed[
				"existsIntroduction"[3, "existsIntroduction"[4, "decideSoundness"["equalityReflexivity"["true"]]]],
				Exists[{Typed[x, NonNegativeIntegers]}, Exists[{Typed[y, NonNegativeIntegers]}, x^2 + y^2 == 25 && (x < y && 0 < x)]]
			],
			prelude
		],
		{},
		True
	},
	TestID -> "FindInstance-finds-witnesses-that-the-kernel-checks-by-computing"
]

VerificationTest[
	First /@ {
		TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n * n == 143], prelude, {TypeTheoryTactic["FindInstance"]}],
		TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, Exists[{Typed[n, NonNegativeIntegers]}, n == m + 1]], prelude, {TypeTheoryTactic["Introduce", m], TypeTheoryTactic["FindInstance"]}],
		TypeTheoryProof[2 + 2 == 4, prelude, {TypeTheoryTactic["FindInstance"]}]
	},
	{"NoInstance", "NotTranslatable", "ExistentialExpected"},
	TestID -> "FindInstance-fails-without-an-instance-or-on-what-it-cannot-translate"
]

(* the side of an equation may meet its instance only by computation: m 2 is m (1 + 1), so the rewrite takes it,
   where it used to leave the goal unchanged without a word; a side with no instance at all still fails *)
VerificationTest[
	With[
		{
			rewritten = TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m * 2 == m + m], {
				TypeTheoryTactic["Introduce", m],
				TypeTheoryTactic["Rewrite", "multiplicationSuccessorRight"[m, 1]]
			}]
		},
		{
			MatchQ[rewritten["Goals"], {TypeTheoryTerm[_ \[RightTee] m * 1 + m == m + m, _]}],
			TypeTheoryTactic["Rewrite", "multiplicationOneRight"[m]][rewritten]["Goals"],
			First @ TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m * 2 == m + m], {TypeTheoryTactic["Introduce", m], TypeTheoryTactic["Rewrite", "additionCommutativity"[m, 5]]}]
		}
	],
	{True, {}, "NoInstance"},
	TestID -> "Rewrite-takes-an-instance-equal-to-the-side-by-computation"
]

(* Rewrite compares its candidates without unfolding a definition:
   (2 + 2) + 1 is an instance of 4 + 1 by arithmetic on literals, but Doubled[2] + 1 is none, equal to it only once
   Doubled unfolds *)
VerificationTest[
	With[{doubled = TypeTheoryEnvironment[{TypeTheoryDefinition[Doubled, Function[{Typed[n, NonNegativeIntegers]}, n + n]]}]},
		{
			MatchQ[TypeTheoryProof[(2 + 2) + 1 == 5, doubled, {TypeTheoryTactic["Rewrite", "additionCommutativity"[4, 1]]}]["Goals"], {TypeTheoryTerm[_ \[RightTee] 1 + 4 == 5, _]}],
			First @ TypeTheoryProof[Doubled[2] + 1 == 5, doubled, {TypeTheoryTactic["Rewrite", "additionCommutativity"[4, 1]]}]
		}
	],
	{True, "NoInstance"},
	TestID -> "Rewrite-takes-no-instance-that-needs-a-definition-unfolded"
]

(* a premise P[x] whose P the goal fixes as a function is beta reduced in the new goal, not left as a redex *)
VerificationTest[
	With[{applied = TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers]}, x + 1 == 3], {TypeTheoryTactic["Apply", "existsIntroduction"]}]},
		{FreeQ[applied["Goals"], Function], TypeTheoryTactic["Exact", "equalityReflexivity"[3]][applied]["Goals"]}
	],
	{True, {}},
	TestID -> "Apply-states-its-new-goals-beta-reduced"
]

(* classical propositional logic by a truth table: each atom split by "excludedMiddle", the hypotheses that are propositions
   used, and an atom any proposition no connective builds *)
VerificationTest[
	With[
		{
			peirce = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]]}, Implies[Implies[Implies[a, b], a], a]], prelude,
				{TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Classical"]}],
			doubleNegation = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]]}, Implies[Not[Not[a]], a]], prelude,
				{TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Classical"]}],
			syllogism = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]]}, Implies[Or[a, b], Implies[Not[a], b]]], prelude,
				{TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Classical"]}]
		},
		{
			peirce["Goals"], Head[Append[prelude, TypeTheoryTheorem[ClassicalPeirce, peirce]]],
			doubleNegation["Goals"], Head[Append[prelude, TypeTheoryTheorem[ClassicalDoubleNegation, doubleNegation]]],
			syllogism["Goals"], Head[Append[prelude, TypeTheoryTheorem[ClassicalSyllogism, syllogism]]],
			TypeTheoryProof[Or[2 + 2 == 4, Not[2 + 2 == 4]], prelude, {TypeTheoryTactic["Classical"]}]["Goals"]
		}
	],
	{{}, TypeTheoryEnvironment, {}, TypeTheoryEnvironment, {}, TypeTheoryEnvironment, {}},
	TestID -> "Classical-proves-the-tautologies-of-classical-propositional-logic"
]

VerificationTest[
	First @ TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]]}, Implies[a, b]], prelude,
		{TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Introduce"], TypeTheoryTactic["Classical"]}],
	"NotATautology",
	TestID -> "Classical-refuses-a-goal-its-hypotheses-do-not-imply"
]

(* intuitionistic propositional logic by a search that always ends: the proof uses the hypotheses and the rules of the
   connectives alone, so its closure has no axiom; a statement that needs the excluded middle is refused, and Automatic
   tries "Intuitionistic" before "Classical", so it proves S, which held only classically before, with no axiom *)
VerificationTest[
	With[
		{
			s = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[c, TypeUniverse[0]]},
				Implies[Implies[a, Implies[b, c]], Implies[Implies[a, b], Implies[a, c]]]], prelude, {"Introduce"[a, b, c], "Intuitionistic"}],
			excludedMiddle = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]]}, Not[Not[Or[a, Not[a]]]]], prelude, {"Introduce"[a], "Intuitionistic"}],
			distributivity = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[c, TypeUniverse[0]]},
				Implies[And[a, Or[b, c]], Or[And[a, b], And[a, c]]]], prelude, {"Introduce"[a, b, c], "Intuitionistic"}],
			peirce = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]]}, Implies[Implies[Implies[a, b], a], a]], prelude,
				{"Introduce"[a, b], "Intuitionistic"}],
			automatic = TypeTheoryProof[ForAll[{Typed[a, TypeUniverse[0]], Typed[b, TypeUniverse[0]], Typed[c, TypeUniverse[0]]},
				Implies[Implies[a, Implies[b, c]], Implies[Implies[a, b], Implies[a, c]]]], prelude, Automatic]
		},
		{
			TypeTheoryAxiomClosure[s], Head[Append[prelude, TypeTheoryTheorem[IntuitionisticS, s]]],
			TypeTheoryAxiomClosure[excludedMiddle], TypeTheoryAxiomClosure[distributivity],
			First[peirce], TypeTheoryAxiomClosure[automatic]
		}
	],
	{<||>, TypeTheoryEnvironment, <||>, <||>, "NotIntuitionistic", <||>},
	TestID -> "Intuitionistic-proves-with-no-axiom-and-refuses-what-needs-the-excluded-middle"
]

(* "RewriteRepeated" unfolds a definition applied to another before the outer one, so the inner one's recursive call folds back
   too: total[Join[Prepend[x][l], m]] is x + total[Join[l, m]], where the induction hypothesis applies *)
VerificationTest[
	Module[{total, environment},
		environment = TypeTheoryEnvironment[{TypeTheoryDefinition[total, Function[{Typed[l, {NonNegativeIntegers}]},
			InductiveRecursor[List][Function[{Typed[t, {NonNegativeIntegers}]}, NonNegativeIntegers], 0, Function[{Typed[x, NonNegativeIntegers], Typed[rest, {NonNegativeIntegers}], Typed[r, NonNegativeIntegers]}, x + r], l]
		]]}];
		TypeTheoryProof[
			ForAll[{Typed[a, {NonNegativeIntegers}], Typed[b, {NonNegativeIntegers}]}, total[Join[a, b]] == total[a] + total[b]],
			environment,
			{"Introduce"[a, b], "Induction"[a], "RewriteRepeated"[total, Join], "Ring", "Introduce"[x, rest, ih], "RewriteRepeated"[total, Join, ih], "Ring"}
		]["Goals"]
	],
	{},
	TestID -> "RewriteRepeated-unfolds-an-inner-definition-first-so-its-recursive-call-folds-back"
]

(* a statement may hold the patterns of a rule, as a statement about rewriting does, and is no pattern itself; a proof
   with no environment that names what only the Wolfram Language environment declares is in it; a negative integer
   where an expression is expected is its atom *)
VerificationTest[
	{
		TypeTheoryProof[Replace[f[5], f[x_] :> x] == 5, {"Reflexivity"}]["Goals"],
		TypeTheoryProof[Head[f[x]] == f, {"Reflexivity"}]["Goals"],
		MatchQ[TypeTheoryProof[_Association], Verbatim[TypeTheoryProof][Verbatim[_Association]]],
		TypeTheoryProof[Construct[f, -2] == f[-2], {"Reflexivity"}]["Goals"]
	},
	{{}, {}, True, {}},
	TestID -> "A-statement-about-rules-proves-and-negative-integers-are-expressions"
]

(* "NonlinearArithmetic" multiplies each inequality among the hypotheses by each side of each, so a product of
   inequalities follows linearly, where "LinearArithmetic" finds no combination *)
VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n <= m, n n <= m m]], {"Introduce"[n, m, h], "NonlinearArithmetic"}]["Goals"],
		TypeTheoryProof[
			ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Implies[a <= b, Implies[c <= d, a c <= b d]]],
			{"Introduce"[a, b, c, d, h1, h2], "NonlinearArithmetic"}
		]["Goals"],
		First[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n <= m, n n <= m m]], {"Introduce"[n, m, h], "LinearArithmetic"}]]
	},
	{{}, {}, "NoLinearCombination"},
	TestID -> "NonlinearArithmetic-proves-products-of-inequalities"
]

(* "NonlinearArithmetic" with large literals: the products of the hypothesis are scaled by literals near the bound, and
   the kernel checks the proof without unfolding a product by a literal; the bound of a 64-bit multiplication,
   n (n + 1) <= 2^63 - 1 below 3037000499, in well under a second *)
VerificationTest[
	{
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 32, n n <= 1024]], {"Introduce"[n, h], "NonlinearArithmetic"}]["Goals"],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 1000, n n <= 1000000]], {"Introduce"[n, h], "NonlinearArithmetic"}]["Goals"],
		With[{timed = AbsoluteTiming[TypeTheoryProof[
			ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 3037000499, n (n + 1) <= 9223372036854775807]],
			{"Introduce"[n, h], "NonlinearArithmetic"}
		]]},
			{Last[timed]["Goals"], First[timed] < 10}
		]
	},
	{{}, {}, {{}, True}},
	TestID -> "NonlinearArithmetic-proves-bounds-with-large-literals"
]

(* The term of a proof by "LinearArithmetic", written out and read again, checks against the statement, as the term of
   any finished proof does. Its certificate carries a proof along an equation, large + c == small, by the recursor of
   equations, whose motive is an argument the term shows; by the theorem "equalitySubstitution", whose predicate is an
   implicit argument, the term read back left the predicate out, and no elaboration finds it again. An equation among
   the hypotheses, an equation as the goal, False as the goal and products of inequalities go the same way, and so do
   the three proofs with large literals of the test before this one, whose terms have the kernel compare t 2082 + 0 with
   t 2082, which the offset rule decides at once. *)
VerificationTest[
	Function[proof, {proof["Goals"], MatchQ[TypeTheoryCheck[ToExpression[ToString[proof["Term"], InputForm]], proof["Statement"]], _Success]}] /@ {
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n >= 1, 2 n >= 2]], {"Introduce"[n, "h1"], "LinearArithmetic"}],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n == m, n <= m + 1]], {"Introduce"[n, m, h], "LinearArithmetic"}],
		TypeTheoryProof[
			ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n <= m, Implies[m <= n, n == m]]],
			{"Introduce"[n, m, h, k], "LinearArithmetic"}
		],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n + 1 <= n, False]], {"Introduce"[n, h], "LinearArithmetic"}],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n <= m, n n <= m m]], {"Introduce"[n, m, h], "NonlinearArithmetic"}],
		TypeTheoryProof[
			ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers], Typed[c, NonNegativeIntegers], Typed[d, NonNegativeIntegers]}, Implies[a <= b, Implies[c <= d, a c <= b d]]],
			{"Introduce"[a, b, c, d, h1, h2], "NonlinearArithmetic"}
		],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 32, n n <= 1024]], {"Introduce"[n, h], "NonlinearArithmetic"}],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 1000, n n <= 1000000]], {"Introduce"[n, h], "NonlinearArithmetic"}],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 3037000499, n (n + 1) <= 9223372036854775807]], {"Introduce"[n, h], "NonlinearArithmetic"}]
	},
	ConstantArray[{{}, True}, 9],
	TestID -> "The-term-of-a-proof-by-linear-arithmetic-checks-against-its-statement"
]


(* the term of an unfinished proof has a hole for each open goal, numbered as the goals are listed, whatever ids the
   proof keeps: ?1 and ?2 after the induction, and ?1, the step, once the base case is closed *)
VerificationTest[
	With[{proof = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, 0 + n == n], {"Introduce"[n], "Induction"[n]}]},
		{
			Cases[proof["Term"], Placeholder[hole_String, ___] :> hole, {0, Infinity}, Heads -> True],
			Cases[TypeTheoryTactic["Reflexivity"][proof]["Term"], Placeholder[hole_String, ___] :> hole, {0, Infinity}, Heads -> True],
			(* each hole carries its goal, which it shows on mouseover: the base case, and the step under its hypothesis *)
			Cases[proof["Term"], Placeholder[_String, goal_] :> HoldComplete[goal], {0, Infinity}, Heads -> True] === Map[Function[goal, Replace[goal, TypeTheoryTerm[sequent_, ___] :> HoldComplete[sequent]]], proof["Goals"]],
			With[{boxes = Block[{WolframInstitute`TypeTheory`PackageScope`$displayTooltips = True}, ToBoxes[proof["Term"]]]},
				Map[
					Function[hole, Count[boxes, TooltipBox[box_ /; ! FreeQ[box, text_String /; StringContainsQ[text, hole]] && FreeQ[box, _TooltipBox], tip_ /; tip =!= "", ___], {0, Infinity}]],
					{"?1", "?2"}
				]
			]
		}
	],
	{{"?1", "?2"}, {"?1"}, True, {1, 1}},
	TestID -> "The-holes-of-an-unfinished-proof's-term-are-numbered-as-its-goals"
]


(* the term of an unfinished proof is open: a query that needs its core term, its check, its axioms, its holes or its
   constants, says so and names its holes, where it said that a hole is no term *)
VerificationTest[
	With[{term = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, 0 + n == n], {"Introduce"[n], "Induction"[n]}]["Term"]},
		Function[result, {result["Tag"], result["MessageParameters"]}] /@ {
			TypeTheoryCheck[term],
			TypeTheoryAxiomClosure[term],
			Information[term, "Holes"],
			Information[term, "Constants"]
		}
	],
	ConstantArray[{"OpenTerm", {{"?1", "?2"}}}, 4],
	TestID -> "A-query-on-an-unfinished-proof's-term-says-it-is-open-and-names-its-holes"
]


(* the proof tree of an unfinished proof is the tree of the term built so far, each open goal a leaf whose rule is the
   hole's name and whose claim is the goal: after the induction, the elimination with the base case and the step open *)
VerificationTest[
	With[{proof = TypeTheoryProof[ForAll[{Typed[n, Naturals]}, 0 + n == n], {"Introduce"[n], "Induction"[n]}]},
		With[{tree = TypeTheoryProofTree[proof]},
			{
				Head[tree],
				Cases[tree, TypeTheoryProofTree[rule_String /; StringStartsQ[rule, "?"], claim_, {}] :> {rule, claim}, {0, Infinity}] === Transpose[{{"?1", "?2"}, proof["Goals"]}],
				Head[TypeTheoryProofTree[TypeTheoryTactic["Reflexivity"][proof]]]
			}
		]
	],
	{TypeTheoryProofTree, True, TypeTheoryProofTree},
	TestID -> "The-proof-tree-of-an-unfinished-proof-has-its-open-goals-as-leaves"
]

(* A definition by recursion unfolds at x + 1 as at successor[x], which shows alike, and recurses on x as it is written;
   at x + 2 it unfolds twice. A recursion that gives a function, the recursor applied further to the definition's last
   variables, unfolds too, its recursive call folded back into the definition. And a rewrite finds f[k + 1] where the
   goal has f[successor[k]]. Each goal is closed by the reflexivity that ends the rewrite. *)
VerificationTest[
	With[
		{
			unfolding = TypeTheoryEnvironment[{
				TypeTheoryDefinition[UnfoldingSum, n |-> InductiveRecursor[Naturals][Naturals &, 0, {k, r} |-> (k + 1) + r, n]],
				TypeTheoryDefinition[UnfoldingAdd, {n, m} |-> InductiveRecursor[Naturals][(Naturals -> Naturals) &, x |-> x, {k, r} |-> (x |-> r[x + 1]), n][m]]
			}]
		},
		{
			TypeTheoryProof[ForAll[{a}, UnfoldingSum[a + 1] == (a + 1) + UnfoldingSum[a]], unfolding, {"Introduce"[a], "RewriteRepeated"[UnfoldingSum]}]["Goals"],
			TypeTheoryProof[ForAll[{a}, UnfoldingSum[a + 2] == (a + 1 + 1) + ((a + 1) + UnfoldingSum[a])], unfolding, {"Introduce"[a], "RewriteRepeated"[UnfoldingSum]}]["Goals"],
			TypeTheoryProof[ForAll[{a, b}, UnfoldingAdd[a + 1, b] == UnfoldingAdd[a, b + 1]], unfolding, {"Introduce"[a, b], "RewriteRepeated"[UnfoldingAdd]}]["Goals"],
			NormalForm[TypeTheoryTerm[UnfoldingAdd[3, 4], unfolding]],
			TypeTheoryProof[ForAll[{Typed[f, Naturals -> Naturals], Typed[k, Naturals]}, Implies[f[k + 1] == 0, f["successor"[k]] == 0]], {"Introduce"[f, k, h], "Rewrite"[h]}]["Goals"],
			(* a variable for the argument: nothing unfolds, and the goal that no lemma changes is a failure *)
			Replace[TypeTheoryProof[ForAll[{a}, UnfoldingSum[a] == 0], unfolding, {"Introduce"[a], "RewriteRepeated"[UnfoldingSum]}], failure_Failure :> failure["Tag"]]
		}
	],
	{{}, {}, {}, TypeTheoryTerm[7, _], {}, "NoProgress"},
	SameTest -> MatchQ,
	TestID -> "A-recursion-unfolds-at-a-sum-with-a-literal-and-where-it-gives-a-function"
]

(* "Cases" and "Induction" split on a term that is no hypothesis: every copy of it in the goal becomes a variable, which
   is split, and each case is stated with the recursors that meet a constructor computed. The proof they give is checked
   by the kernel as any other. A term the goal does not have is refused, and a hypothesis is still split by its name. *)
VerificationTest[
	Module[{statement, split, finished, sum},
		split = TypeTheoryProof[
			ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]},
				InductiveRecursor[Booleans][Function[{Typed[b, Booleans]}, NonNegativeIntegers], n, n + 1, DecideProposition[m == 0]] <= n + 1
			],
			prelude,
			{"Introduce"[n, m], "Cases"[DecideProposition[m == 0]]}
		];
		finished = TypeTheoryTactic["LinearArithmetic"][TypeTheoryTactic["LinearArithmetic"][split]];
		sum = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, 0 + (n + m) == n + m], prelude,
			{"Introduce"[n, m], "Induction"[n + m], "Reflexivity", "Introduce"[k, ih], "Exact"["equalityCongruence"["successor", ih]]}
		];
		{
			split["Goals"],
			finished["Goals"],
			Head[TypeTheoryEnvironment[prelude, TypeTheoryTheorem["splitOnADecision", finished]]],
			sum["Goals"],
			Head[TypeTheoryEnvironment[prelude, TypeTheoryTheorem["inductionOnASum", sum]]],
			TypeTheoryTactic["Cases", DecideProposition[m == 1]][
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, n + m == n + m], prelude, {"Introduce"[n, m]}]
			],
			Length[TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n], prelude, {"Introduce"[n], "Cases"[n]}]["Goals"]]
		}
	],
	{
		{
			TypeTheoryTerm[RightTee[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, n <= n + 1], _],
			TypeTheoryTerm[RightTee[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, n + 1 <= n + 1], _]
		},
		{},
		TypeTheoryEnvironment,
		{},
		TypeTheoryEnvironment,
		Failure["NoInstance", _],
		2
	},
	SameTest -> MatchQ,
	TestID -> "Cases-and-Induction-split-on-a-term-of-the-goal"
]

(* A tactic's comparison remembers its steps, as a kernel check does. Quotient[k + 12, 12] and Quotient[k, 12] + 1 are
   not equal by computation, and saying so took three times as long for each unit of the divisor, half an hour at 12,
   while the comparison repeated its parts; "Change" and "Assumption" compare the same way. *)
VerificationTest[
	With[{integers = TypeTheoryEnvironment["Integers"]},
		TimeConstrained[
			{
				TypeTheoryProof[ForAll[{Typed[k, NonNegativeIntegers]}, Quotient[k + 12, 12] == Quotient[k, 12] + 1], integers, {"Introduce"[k], "Reflexivity"}],
				TypeTheoryProof[ForAll[{Typed[k, NonNegativeIntegers]}, Quotient[k + 12, 12] == Quotient[k, 12] + 1], integers,
					{"Introduce"[k], "Change"[Quotient[k, 12] + 1 == Quotient[k + 12, 12]]}],
				TypeTheoryProof[
					ForAll[{Typed[k, NonNegativeIntegers]}, Implies[Quotient[k, 12] + 1 == Quotient[k + 12, 12], Quotient[k + 12, 12] == Quotient[k, 12] + 1]],
					integers,
					{"Introduce"[k, h], "Assumption"}
				]
			},
			60,
			"TimedOut"
		]
	],
	{Failure["NotReflexive", _], Failure["NotDefinitionallyEqual", _], Failure["NoAssumption", _]},
	SameTest -> MatchQ,
	TestID -> "A-tactic-that-compares-two-terms-answers-in-time"
]

(* Outside the kernel's own files every comparison by definitionallyEqualQ runs with the kernel's caches: it is written
   inside withKernelCaches, or inside withCheckedTerms, which has them. The sources are read held, in a context of their
   own, and each call is looked for under one of the two; a caller that is under neither is listed, by its file. *)
VerificationTest[
	Module[{kernelFiles, files, named, uncachedCalls},
		kernelFiles = {
			"CoreTerms.wl", "TypeChecking.wl", "InductiveTypes.wl", "NaturalNumbers.wl", "Quotients.wl", "Quantities.wl", "Cubical.wl", "Environment.wl",
			"Declarations.wl", "CompiledKernel.wl"
		};
		files = Select[FileNames["*.wl", FileNameJoin[{Directory[], "TypeTheory", "Kernel"}], Infinity], Function[file, ! MemberQ[kernelFiles, FileNameTake[file]]]];
		named[held_, position_, names_] := Replace[
			Extract[held, Append[position, 0], HoldComplete],
			{HoldComplete[head_Symbol] :> MemberQ[names, SymbolName[Unevaluated[head]]], _ -> False}
		];
		uncachedCalls[file_] := Block[{$Context = "TypeTheoryCallerScan`", $ContextPath = {"System`"}},
			With[{held = ReadList[file, HoldComplete[Expression]]},
				Count[
					Position[held, call_ /; named[HoldComplete[call], {1}, {"definitionallyEqualQ"}], {2, Infinity}],
					position_ /; NoneTrue[Range[Length[position] - 1], Function[depth, named[held, Take[position, depth], {"withKernelCaches", "withCheckedTerms"}]]]
				]
			]
		];
		{
			Length[files] > 20,
			Select[Map[Function[file, {FileNameTake[file], uncachedCalls[file]}], files], Function[entry, Last[entry] > 0]]
		}
	],
	{True, {}},
	TestID -> "Every-comparison-outside-the-kernel-runs-with-the-kernels-caches"
]

(* "Have" makes a statement a goal of its own, the first, and the goal goes on with it as a hypothesis: the proof is the
   function of the hypothesis applied to the proof of the statement, which the kernel checks when it is declared; what
   is no statement is refused *)
VerificationTest[
	With[
		{
			stated = TypeTheoryProof[
				ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, (m + n) + 0 == n + m],
				prelude,
				{"Introduce"[m, n], "Have"[e, (m + n) + 0 == m + n]}
			],
			proved = TypeTheoryProof[
				ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, (m + n) + 0 == n + m],
				prelude,
				{"Introduce"[m, n], "Have"[e, (m + n) + 0 == m + n], "Ring", "Rewrite"[e], "Ring"}
			]
		},
		{
			Length[stated["Goals"]],
			MatchQ[First[stated["Goals"]], TypeTheoryTerm[_ \[RightTee] (m + n) + 0 == m + n, _]],
			MatchQ[Last[stated["Goals"]], TypeTheoryTerm[RightTee[{___, Typed[e, _]}, _], _]],
			proved["Goals"],
			Head[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["sumWithZero", proved]}]],
			First @ TypeTheoryProof[ForAll[{Typed[m, NonNegativeIntegers]}, m == m], prelude, {"Introduce"[m], "Have"[e, m + 1]}]
		}
	],
	{2, True, True, {}, TypeTheoryEnvironment, "StatementExpected"},
	TestID -> "Have-proves-a-statement-first-and-the-goal-goes-on-with-it"
]

(* "Cases" splits a proof though the goal has no copy of it: a fact is used for its cases. A term that is no proof and
   has no copy in the goal is refused as before *)
VerificationTest[
	With[
		{
			split = TypeTheoryProof[
				ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, Or[m <= n, n <= m]],
				prelude,
				{"Introduce"[m, n], "Cases"["lessEqualTotality"[m, n]]}
			],
			proved = TypeTheoryProof[
				ForAll[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, Or[m <= n, n <= m]],
				prelude,
				{
					"Introduce"[m, n], "Cases"["lessEqualTotality"[m, n]],
					"Introduce"[h], "Exact"["orIntroductionLeft"[h]],
					"Introduce"[h], "Apply"["orIntroductionRight"], "LinearArithmetic"
				}
			]
		},
		{
			Length[split["Goals"]],
			proved["Goals"],
			Head[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["eitherOrder", proved]}]],
			First @ TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n == n], prelude, {"Introduce"[n], "Cases"[n + 1]}]
		}
	],
	{2, {}, TypeTheoryEnvironment, "NoInstance"},
	TestID -> "Cases-splits-a-fact-the-goal-has-no-copy-of"
]


(* "Witness": values that Wolfram finds for an existential statement over the natural numbers or the integers, by
   FindInstance or smallest first, the instance decided by the kernel; values given are decided the same way, and a
   value that makes the instance false is refused *)
VerificationTest[
	With[
		{
			pythagorean = TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, And[x^2 + y^2 == 25, x < y, 0 < x]], prelude, {"Witness"}],
			negative = TypeTheoryProof[Exists[{Typed[x, Integers]}, x + 5 == 2], TypeTheoryEnvironment["Integers"], {"Witness"}]
		},
		{
			pythagorean["Goals"],
			pythagorean["Term"],
			Head[Append[prelude, TypeTheoryTheorem[WitnessedPythagoreanPair, pythagorean]]],
			negative["Goals"],
			Head[Append[TypeTheoryEnvironment["Integers"], TypeTheoryTheorem[WitnessedNegativeInteger, negative]]],
			TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, And[x^2 + y^2 == 25, x < y, 0 < x]], prelude, {"Witness"[3, 4]}]["Goals"],
			First @ TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, And[x^2 + y^2 == 25, x < y, 0 < x]], prelude, {"Witness"[4, 3]}]
		}
	],
	{
		{},
		TypeTheoryTerm[
			Typed[
				"existsIntroduction"[3, "existsIntroduction"[4, "decideSoundness"["equalityReflexivity"["true"]]]],
				Exists[{Typed[x, NonNegativeIntegers]}, Exists[{Typed[y, NonNegativeIntegers]}, x^2 + y^2 == 25 && (x < y && 0 < x)]]
			],
			prelude
		],
		TypeTheoryEnvironment,
		{},
		TypeTheoryEnvironment,
		{},
		"InstanceRejected"
	},
	TestID -> "Witness-proves-an-existential-statement-with-values-the-kernel-decides"
]

VerificationTest[
	First /@ {
		TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n * n == 2], prelude, {"Witness"}],
		TypeTheoryProof[2 + 2 == 4, prelude, {"Witness"}],
		TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n * n == 4], prelude, {"Witness"[-2]}]
	},
	{"NoWitness", "ExistentialExpected", "ValuesOutsideDomains"},
	TestID -> "Witness-fails-where-it-finds-no-values-or-the-goal-is-no-existential-statement"
]

(* "Witness" with terms: any term of its variable's type is a witness, a hypothesis among them; the instance is the new
   goal, decided where its decision computes; fewer terms than variables leave an existential statement *)
VerificationTest[
	With[
		{
			generalization = TypeTheoryProof[
				ForAll[{Typed[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[m, NonNegativeIntegers]}, property[m] \[Implies] Exists[{Typed[n, NonNegativeIntegers]}, property[n]]],
				prelude,
				{"Introduce"[property, m, instance], "Witness"[m], "Exact"[instance]}
			],
			pending = TypeTheoryProof[
				ForAll[{Typed[property, NonNegativeIntegers -> TypeUniverse[0]], Typed[m, NonNegativeIntegers]}, property[m] \[Implies] Exists[{Typed[n, NonNegativeIntegers]}, property[n]]],
				prelude,
				{"Introduce"[property, m, instance], "Witness"[m]}
			]
		},
		{
			generalization["Goals"],
			Head[Append[prelude, TypeTheoryTheorem[TermWitnessGeneralization, generalization]]],
			Length[pending["Goals"]],
			FailureQ[Append[prelude, TypeTheoryTheorem[TermWitnessPending, pending]]],
			TypeTheoryProof[Exists[{Typed[b, Booleans]}, b == "not"["false"]], prelude, {"Witness"["true"]}]["Goals"],
			TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n + n == 6], prelude, {"Witness"[1 + 2]}]["Goals"],
			TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers], Typed[y, NonNegativeIntegers]}, x + y == 5 && x == 2], prelude, {"Witness"[1 + 1], "Witness"[3]}]["Goals"]
		}
	],
	{{}, TypeTheoryEnvironment, 1, True, {}, {}, {}},
	TestID -> "Witness-with-terms-proves-an-existential-statement-over-any-type-and-leaves-the-instance-as-the-goal"
]

VerificationTest[
	{
		First @ TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n == 1], prelude, {"Witness"[0 + 1, 0 + 1]}],
		FailureQ @ TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n == 1], prelude, {"Witness"["true"]}],
		First @ TypeTheoryProof[Exists[{Typed[n, NonNegativeIntegers]}, n + n == 6], prelude, {"Witness"[1 + 1]}]
	},
	{"ExistentialExpected", True, "InstanceRejected"},
	TestID -> "Witness-with-terms-refuses-more-terms-than-variables-a-term-of-another-type-and-a-false-instance"
]

(* "Counterexample": the negation of a universal statement, from values at which the statement fails that Wolfram finds,
   smallest first, or values given; a condition on the variables is a premise that the values make true, so the
   counterexample of n + 1 <= n^2 among the numbers at least 1 is 1, not 0 *)
VerificationTest[
	With[
		{
			refuted = TypeTheoryProof[Not[ForAll[{Typed[n, NonNegativeIntegers]}, 2 n <= n^2]], prelude, {"Counterexample"}],
			conditional = TypeTheoryProof[Not[ForAll[{Typed[n, NonNegativeIntegers]}, 1 <= n, n + 1 <= n^2]], prelude, {"Counterexample"}]
		},
		{
			refuted["Goals"],
			Head[Append[prelude, TypeTheoryTheorem[DoubleNotAlwaysBelowSquare, refuted]]],
			conditional["Goals"],
			Head[Append[prelude, TypeTheoryTheorem[SuccessorNotAlwaysBelowSquare, conditional]]],
			TypeTheoryProof[Not[ForAll[{Typed[n, NonNegativeIntegers]}, 2 n <= n^2]], prelude, {"Counterexample"[1]}]["Goals"],
			First @ TypeTheoryProof[Not[ForAll[{Typed[n, NonNegativeIntegers]}, 2 n <= n^2]], prelude, {"Counterexample"[3]}]
		}
	],
	{{}, TypeTheoryEnvironment, {}, TypeTheoryEnvironment, {}, "InstanceRejected"},
	TestID -> "Counterexample-refutes-a-universal-statement-at-values-where-it-fails"
]

(* no counterexample of a statement that holds, which is no evidence that it holds; a universal statement that is not
   negated is no goal of "Counterexample" *)
VerificationTest[
	First /@ {
		TypeTheoryProof[Not[ForAll[{Typed[n, NonNegativeIntegers]}, n <= n^2]], prelude, {"Counterexample"}],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, 2 n <= n^2], prelude, {"Counterexample"}]
	},
	{"NoCounterexample", "NegatedUniversalExpected"},
	TestID -> "Counterexample-finds-none-for-a-true-statement-and-takes-only-a-negated-universal-statement"
]

(* Automatic: the tactics of a portfolio tried in turn, on the goal as stated and once its variables and hypotheses are
   introduced, until one closes it: "Reflexivity", "Ring", "LinearArithmetic", "Witness" and "Counterexample" here, each
   proof one the kernel accepts *)
VerificationTest[
	With[
		{
			byComputation = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, Automatic],
			byRing = TypeTheoryProof[ForAll[{Typed[a, NonNegativeIntegers], Typed[b, NonNegativeIntegers]}, (a + b)^2 == a^2 + 2 a b + b^2], prelude, Automatic],
			byLinearArithmetic = TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n <= m, n <= m + 1]], prelude, Automatic],
			byWitness = TypeTheoryProof[Exists[{Typed[x, NonNegativeIntegers]}, x^2 == 49], prelude, Automatic],
			byCounterexample = TypeTheoryProof[Not[ForAll[{Typed[n, NonNegativeIntegers]}, 2 n <= n^2]], prelude, Automatic]
		},
		{
			byComputation["Goals"],
			byRing["Goals"],
			byLinearArithmetic["Goals"],
			byWitness["Goals"],
			byCounterexample["Goals"],
			Head[TypeTheoryEnvironment[prelude, {
				TypeTheoryTheorem[AutomaticSquareOfSum, byRing],
				TypeTheoryTheorem[AutomaticBound, byLinearArithmetic],
				TypeTheoryTheorem[AutomaticSquareRoot, byWitness],
				TypeTheoryTheorem[AutomaticRefutation, byCounterexample]
			}]]
		}
	],
	{{}, {}, {}, {}, {}, TypeTheoryEnvironment},
	TestID -> "Automatic-proves-a-statement-by-the-first-tactic-of-its-portfolio-that-closes-it"
]

(* a statement no tactic of the portfolio proves gives a Failure, whose "Tried" gives what each tactic gave, on the goal
   as stated and on the goal with its variable introduced *)
VerificationTest[
	With[{failure = TypeTheoryProof[ForAll[{Typed[p, TypeUniverse[0]]}, p], prelude, Automatic]},
		{First[failure], Length[failure["Tried"]], Keys /@ Values[failure["Tried"]]}
	],
	{
		"NoProofFound",
		2,
		{
			{"Assumption", "Decide", "Counterexample", "Intuitionistic", "Classical"},
			{"Reflexivity", "Assumption", "Decide", "Ring", "LinearArithmetic", "NonlinearArithmetic", "PolynomialReduce", "SumOfSquares", "FindEquationalProof", "Witness", "Intuitionistic", "Classical"}
		}
	},
	TestID -> "Automatic-gives-what-each-tactic-gave-when-none-proves-the-goal"
]

(* Automatic in a list of tactics works on the first goal, as every tactic does *)
VerificationTest[
	TypeTheoryProof[
		And[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], Exists[{Typed[x, NonNegativeIntegers]}, x^2 == 49]],
		prelude,
		{"Constructor", Automatic, Automatic}
	]["Goals"],
	{},
	TestID -> "Automatic-is-a-tactic-on-the-first-goal"
]


(* The term of a proof by "LinearArithmetic" or "NonlinearArithmetic" names its binders by plain names: the binders of
   the certificate, symbols of a private context of TypeTheory where the tactic builds them, are strings, numbered where
   a variable in scope shows the same name, as the user's hypothesis "h1" does. The environment the term names is the
   only private symbol in it. *)
VerificationTest[
	With[
		{
			privateNames = Function[term, DeleteCases[
				DeleteDuplicates[Cases[term, symbol_Symbol /; StringContainsQ[Context[Unevaluated[symbol]], "Private`"] :> SymbolName[Unevaluated[symbol]], {0, Infinity}, Heads -> True]],
				name_ /; StringStartsQ[name, "store$"]
			]],
			proofs = {
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n >= 1, 2 n >= 2]], {"Introduce"[n, "h1"], "LinearArithmetic"}],
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers], Typed[m, NonNegativeIntegers]}, Implies[n == m, n <= m + 1]], {"Introduce"[n, m, h], "LinearArithmetic"}],
				TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, Implies[n <= 32, n n <= 1024]], {"Introduce"[n, "h1"], "NonlinearArithmetic"}]
			}
		},
		Function[proof, {privateNames[proof["Term"]], MatchQ[TypeTheoryCheck[ToExpression[ToString[proof["Term"], InputForm]], proof["Statement"]], _Success]}] /@ proofs
	],
	ConstantArray[{{}, True}, 3],
	TestID -> "The-term-of-an-arithmetic-proof-names-nothing-private"
]
