(* ::Package:: *)

(* Tests for Proofs/Equational.wl: the tactic "FindEquationalProof" replays the proofs that Wolfram's
   FindEquationalProof finds, critical pairs, substitutions and the conclusion, as proofs from the
   equational hypotheses, which the kernel checks again when they are declared. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

prelude = TypeTheoryEnvironment["Prelude"]

(* a group from a left identity and left inverses, the goal and the variables introduced *)
SetAttributes[groupProof, HoldAll]
groupProof[goal_, variables_List] := With[{introduce = TypeTheoryTactic @@ Join[{"Introduce", G, op, e, inv, associativity, identity, inverse}, variables]},
	TypeTheoryProof[
		ForAll[
			{Typed[G, TypeUniverse[1]], Typed[op, TypeSpecifier[{G, G} -> G]], Typed[e, G], Typed[inv, TypeSpecifier[{G} -> G]]},
			Implies[ForAll[{Typed[a, G], Typed[b, G], Typed[c, G]}, op[op[a, b], c] == op[a, op[b, c]]],
				Implies[ForAll[{Typed[a, G]}, op[e, a] == a],
					Implies[ForAll[{Typed[a, G]}, op[inv[a], a] == e], goal]]]
		],
		prelude,
		{introduce, TypeTheoryTactic["FindEquationalProof"]}
	]
]


VerificationTest[
	With[
		{
			rightIdentity = groupProof[ForAll[{Typed[x, G]}, op[x, e] == x], {x}],
			rightInverse = groupProof[ForAll[{Typed[x, G]}, op[x, inv[x]] == e], {x}],
			inverseOfProduct = groupProof[ForAll[{Typed[x, G], Typed[y, G]}, inv[op[x, y]] == op[inv[y], inv[x]]], {x, y}],
			cancellation = groupProof[ForAll[{Typed[x, G], Typed[y, G], Typed[z, G]}, Implies[op[x, y] == op[x, z], y == z]], {x, y, z, h}]
		},
		{
			rightIdentity["Goals"],
			rightInverse["Goals"],
			inverseOfProduct["Goals"],
			cancellation["Goals"],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[prelude, {
					TypeTheoryTheorem[GroupRightIdentity, rightIdentity],
					TypeTheoryTheorem[GroupRightInverse, rightInverse],
					TypeTheoryTheorem[GroupInverseOfProduct, inverseOfProduct],
					TypeTheoryTheorem[GroupCancellation, cancellation]
				}]],
				_Success
			]
		}
	],
	{{}, {}, {}, {}, True},
	TestID -> "FindEquationalProof-proves-group-laws-from-the-axioms"
]

VerificationTest[
	With[
		{
			involution = TypeTheoryProof[
				ForAll[{Typed[n, NonNegativeIntegers], Typed[f, TypeSpecifier[{NonNegativeIntegers} -> NonNegativeIntegers]]}, Implies[ForAll[{Typed[a, NonNegativeIntegers]}, f[f[a]] == a], f[f[f[f[n]]]] == n]],
				prelude,
				{TypeTheoryTactic["Introduce", n, f, h], TypeTheoryTactic["FindEquationalProof"]}
			]
		},
		{involution["Goals"], MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[FourfoldInvolution, involution]}]], _Success]}
	],
	{{}, True},
	TestID -> "FindEquationalProof-works-in-any-type"
]

(* a ring: commutativity of add is an equation the completion leaves unoriented, a rule l <-> r, and its proofs
   derive equations as mul[zero, zero] == mul[zero, x], with a variable on one side only *)
SetAttributes[ringProof, HoldAll]
ringProof[goal_, variables_List] := With[{introduce = TypeTheoryTactic @@ Join[{"Introduce", R, add, mul, neg, zero, h1, h2, h3, h4, h5, h6, h7}, variables]},
	TypeTheoryProof[
		ForAll[
			{Typed[R, TypeUniverse[1]], Typed[add, TypeSpecifier[{R, R} -> R]], Typed[mul, TypeSpecifier[{R, R} -> R]], Typed[neg, TypeSpecifier[{R} -> R]], Typed[zero, R]},
			Implies[ForAll[{Typed[a, R], Typed[b, R], Typed[c, R]}, add[add[a, b], c] == add[a, add[b, c]]],
				Implies[ForAll[{Typed[a, R], Typed[b, R]}, add[a, b] == add[b, a]],
					Implies[ForAll[{Typed[a, R]}, add[zero, a] == a],
						Implies[ForAll[{Typed[a, R]}, add[neg[a], a] == zero],
							Implies[ForAll[{Typed[a, R], Typed[b, R], Typed[c, R]}, mul[mul[a, b], c] == mul[a, mul[b, c]]],
								Implies[ForAll[{Typed[a, R], Typed[b, R], Typed[c, R]}, mul[a, add[b, c]] == add[mul[a, b], mul[a, c]]],
									Implies[ForAll[{Typed[a, R], Typed[b, R], Typed[c, R]}, mul[add[a, b], c] == add[mul[a, c], mul[b, c]]], goal]]]]]]]
		],
		prelude,
		{introduce, TypeTheoryTactic["FindEquationalProof"]}
	]
]

VerificationTest[
	With[
		{
			timesZero = ringProof[ForAll[{Typed[x, R]}, mul[x, zero] == zero], {x}],
			negationTimes = ringProof[ForAll[{Typed[x, R], Typed[y, R]}, mul[neg[x], y] == neg[mul[x, y]]], {x, y}]
		},
		{
			timesZero["Goals"],
			negationTimes["Goals"],
			MatchQ[
				TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[RingTimesZero, timesZero], TypeTheoryTheorem[RingNegationTimes, negationTimes]}]],
				_Success
			]
		}
	],
	{{}, {}, True},
	TestID -> "FindEquationalProof-replays-unoriented-equations"
]

VerificationTest[
	First /@ {
		TypeTheoryProof[ForAll[{Typed[G, TypeUniverse[1]], Typed[f, TypeSpecifier[{G} -> G]], Typed[g, TypeSpecifier[{G} -> G]], Typed[x, G]}, f[x] == g[x]], prelude, {
			TypeTheoryTactic["Introduce", G, f, g, x],
			TypeTheoryTactic["FindEquationalProof"]
		}],
		TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n <= n], prelude, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["FindEquationalProof"]}]
	},
	{"NoEquationalHypotheses", "EquationExpected"},
	TestID -> "FindEquationalProof-needs-equational-hypotheses-and-an-equation"
]


(* A saved certificate supplies the entire proof. Its assumptions are local hypotheses.
   Applying the recorded tactics to its statement needs no search. *)
VerificationTest[
	Block[{f, e, a, object, proof, again},
		object = FindEquationalProof[f[f[e, e], e] == e, ForAll[a, f[a, e] == a]];
		proof = TypeTheoryProof[object];
		again = With[{statement = proof["Statement"], tactics = proof["Tactics"]}, TypeTheoryProof[statement, tactics]];
		{
			proof["Goals"], proof["Tactics"], again["Goals"],
			MatchQ[TypeTheoryCheck[TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[TwiceRightIdentity, again]}]], _Success]
		}
	],
	{
		{},
		{
			TypeTheoryTactic["Introduce", "U", f, e, "law1"],
			TypeTheoryTactic["Rewrite", "law1"[f[e, e]]],
			TypeTheoryTactic["Rewrite", "law1"[e]]
		},
		{}, True
	},
	TestID -> "An-equational-certificate-replays-as-two-rewrites-without-search"
]

(* The recorded steps can also be written with the arguments on the tactic's name, as a notebook displays them. The
   parameters have values here, which rebuilding and running the steps never evaluates. *)
VerificationTest[
	With[{proof = Block[{f, e, a}, TypeTheoryProof[FindEquationalProof[f[f[e, e], e] == e, ForAll[a, f[a, e] == a]]]]},
		Block[{e = 7},
			With[
				{
					statement = proof["Statement"],
					steps = Map[
						Function[tactic, With[{name = tactic["Name"]}, Replace[tactic["Arguments"], HoldComplete[arguments___] :> TypeTheoryTactic[name[arguments]]]]],
						proof["Tactics"]
					]
				},
				{
					Map[Length, steps],
					Map[ToBoxes, steps] === Map[ToBoxes, proof["Tactics"]],
					Map[Function[step, step["Arguments"]], steps] === Map[Function[step, step["Arguments"]], proof["Tactics"]],
					With[{again = TypeTheoryProof[statement, steps]}, {again["Goals"], again["Tactics"] === proof["Tactics"], again["Term"] === proof["Term"]}]
				}
			]
		]
	],
	{{1, 1, 1}, True, True, {{}, True, True}},
	TestID -> "A-replayed-certificate-runs-again-from-steps-with-arguments-on-the-name"
]

VerificationTest[
	Block[{a, b, c, object, proof},
		object = FindEquationalProof[a == c, {a == b, b == c}];
		proof = TypeTheoryProof[object];
		{
			Function[tactic, tactic["Name"]] /@ proof["Tactics"],
			With[{statement = proof["Statement"], tactics = proof["Tactics"]}, TypeTheoryProof[statement, tactics]["Goals"]]
		}
	],
	{{"Introduce", "Have", "Exact", "Rewrite"}, {}},
	TestID -> "Transitivity-reuses-the-derived-equation-as-a-local-lemma"
]

VerificationTest[
	Block[{g, inv, e, x, a, b, c, object, proof},
		object = FindEquationalProof[ForAll[x, g[e, x] == x], {
			ForAll[{a, b, c}, g[a, g[b, c]] == g[g[a, b], c]],
			ForAll[a, g[a, e] == a],
			ForAll[a, g[a, inv[a]] == e]
		}];
		proof = TypeTheoryProof[object];
		{
			! FreeQ[proof["Tactics"], TypeTheoryTactic["Have", "criticalPair1", _]],
			With[{statement = proof["Statement"], tactics = proof["Tactics"]}, TypeTheoryProof[statement, tactics]["Goals"]]
		}
	],
	{True, {}},
	TestID -> "Critical-pairs-of-the-group-laws-are-replayable-have-steps"
]

VerificationTest[
	With[{proof = TypeTheoryProof[FindEquationalProof["Absorption", "BooleanAxioms"]]},
		With[{statement = proof["Statement"], tactics = proof["Tactics"]}, TypeTheoryProof[statement, tactics]["Goals"]]
	],
	{},
	TestID -> "A-right-side-of-a-rewrite-can-mention-a-fixed-parameter-of-the-goal"
]

VerificationTest[
	Block[{a, b, c, object, changed, missing},
		object = FindEquationalProof[a == c, {a == b, b == c}];
		changed = ReplacePart[object, 3 -> {a == b}];
		missing = ReplacePart[object, 2 -> (c == b)];
		{FailureQ[TypeTheoryProof[changed]], FailureQ[TypeTheoryProof[missing]]}
	],
	{True, True},
	TestID -> "Removing-an-axiom-or-changing-the-goal-invalidates-the-equational-certificate"
]

VerificationTest[
	Block[{a, b, c, object, rows, missing, dangling},
		object = FindEquationalProof[a == c, {a == b, b == c}];
		rows = Last[object]["Proof"];
		missing = ReplacePart[object, 4 -> Append[Last[object], "Proof" -> DeleteCases[rows, HoldPattern[{"Hypothesis", _} -> _]]]];
		dangling = MapAt[Function[{"Hypothesis", 99}], object, {4, Key["Proof"], -1, 2, Key["Proof"], Key["Input"]}];
		{MatchQ[TypeTheoryProof[missing], Failure["EquationalProof", _]], MatchQ[TypeTheoryProof[dangling], Failure["EquationalProof", _]]}
	],
	{True, True},
	TestID -> "A-certificate-without-a-hypothesis-or-with-a-dangling-input-fails-without-messages"
]
