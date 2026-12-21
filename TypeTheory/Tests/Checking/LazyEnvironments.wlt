(* ::Package:: *)

(* Tests for TTE (.tte) single-file seekable lazy environments: round-trip parity with WXF files,
   zero proof I/O on statement/type/signature/overlay queries, all 11 constant kinds + cubical systems,
   statement-only cuts, streaming batch writer with multi-block chunking, FD pool & on-disk change guards,
   and trust-boundary forgery/tampering rejections.
   Run with: wolframscript -f scripts/run_tests.wls TypeTheory/Tests/Checking/LazyEnvironments.wlt *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

directory = CreateDirectory[]
tteFile[name_String] := FileNameJoin[{directory, name <> ".tte"}]
wxfFile[name_String] := FileNameJoin[{directory, name <> ".wxf"}]

pkg = "WolframInstitute`TypeTheory`PackageScope`";
sym[name_String] := Symbol[pkg <> name]

prelude = TypeTheoryEnvironment["Prelude"]
arithmetic = Append[prelude, TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]]

(* Helper to rewrite a TTE file's section/meta/manifest with valid SHA-256s for forgery tests *)
rewriteTTEFile[srcFile_String, dstFile_String, transform_] := Module[
	{
		raw = Normal[ReadByteArray[srcFile]], fileSize, headerBytes, header,
		metaBytes, meta, manBytes, manifest, dirBytes, sectionDir,
		readRaw, newState, outStream, newMeta, newSecDir, newManifest, newFlags,
		newStmtCount, newProofCount, newLeafCount, newLabelCount,
		secBytes, off, dig, newMetaBytes, newMetaOff, newMetaDig,
		newDirBytes, newDirOff, newManBytes, newManOff, newManDig, newHeader
	},
	fileSize = Length[raw];
	headerBytes = ByteArray[Take[raw, {fileSize - 255, fileSize}]];
	header = sym["decodeTTEHeader"][headerBytes, srcFile];
	readRaw = Function[{o, l}, ByteArray[Take[raw, {o + 1, o + l}]]];
	meta = BinaryDeserialize[readRaw[header["MetaOffset"], header["MetaLength"]]];
	manifest = BinaryDeserialize[readRaw[header["ManifestOffset"], header["ManifestLength"]]];
	sectionDir = BinaryDeserialize[readRaw[header["SectionDirOffset"], header["SectionDirLength"]]];
	newState = transform[<|"Raw" -> raw, "Header" -> header, "Meta" -> meta, "SectionDirectory" -> sectionDir, "Manifest" -> manifest, "ReadRaw" -> readRaw|>];
	outStream = OpenWrite[dstFile, BinaryFormat -> True];
	BinaryWrite[outStream, ByteArray[{84, 84, 69, 51, 0, 0, 0, 3}]];
	newSecDir = <||>;
	newManifest = <||>;
	KeyValueMap[
		Function[{secName, entries},
			If[ ListQ[entries] && Length[entries] == 2 && AllTrue[entries, IntegerQ],
				secBytes = Lookup[newState, Key[{"Override", secName}], readRaw[First[entries], Last[entries]]];
				off = StreamPosition[outStream];
				BinaryWrite[outStream, secBytes];
				newSecDir[secName] = {off, Length[secBytes]};
				newManifest[secName] = sym["sha256Bytes"][secBytes],
				Block[{ranges = {}, digests = {}},
					Do[
						secBytes = Lookup[newState, Key[{"Override", secName, i}], readRaw[entries[[i, 1]], entries[[i, 2]]]];
						off = StreamPosition[outStream];
						BinaryWrite[outStream, secBytes];
						AppendTo[ranges, {off, Length[secBytes]}];
						AppendTo[digests, sym["sha256Bytes"][secBytes]],
						{i, Length[entries]}
					];
					newSecDir[secName] = Developer`ToPackedArray[ranges];
					newManifest[secName] = ByteArray[Catenate[Normal /@ digests]]
				]
			]
		],
		newState["SectionDirectory"]
	];
	newMetaBytes = Lookup[newState, "RawMetaBytes", BinarySerialize[newState["Meta"], PerformanceGoal -> "Size"]];
	newMetaOff = StreamPosition[outStream];
	newMetaDig = sym["sha256Bytes"][newMetaBytes];
	BinaryWrite[outStream, newMetaBytes];
	newDirBytes = Lookup[newState, "RawSectionDirBytes", BinarySerialize[newSecDir, PerformanceGoal -> "Size"]];
	newDirOff = StreamPosition[outStream];
	If[TrueQ[Lookup[newState, "KeepLeafDigests", False]], newManifest["LeafBlocks"] = manifest["LeafBlocks"]];
	newManifest["SectionDirectory"] = sym["sha256Bytes"][newDirBytes];
	BinaryWrite[outStream, newDirBytes];
	newManBytes = Lookup[newState, "RawManifestBytes", BinarySerialize[newManifest, PerformanceGoal -> "Size"]];
	newManOff = StreamPosition[outStream];
	newManDig = sym["sha256Bytes"][newManBytes];
	BinaryWrite[outStream, newManBytes];
	newHeader = sym["encodeTTEHeader"][Join[newState["Header"], <|
		"SectionDirOffset" -> newDirOff,
		"SectionDirLength" -> Length[newDirBytes],
		"MetaOffset" -> newMetaOff,
		"MetaLength" -> Length[newMetaBytes],
		"ManifestOffset" -> newManOff,
		"ManifestLength" -> Length[newManBytes],
		"MetaSha256" -> newMetaDig,
		"ManifestSha256" -> newManDig
	|>]];
	BinaryWrite[outStream, newHeader];
	Close[outStream];
	dstFile
]


(* ::Section:: *)
(*Round-Trip, WXF Hash Parity, and Auto-Detection*)


VerificationTest[
	{
		Export[tteFile["arith"], arithmetic],
		Export[tteFile["arith_standalone"], arithmetic, "Standalone" -> True],
		Export[wxfFile["arith_f3"], arithmetic, "FormatVersion" -> 3]
	},
	(* through the TTE format of Import and Export, Export gives the file name, as it does for every format *)
	{tteFile["arith"], tteFile["arith_standalone"], wxfFile["arith_f3"]},
	TestID -> "Export-writes-TTE-by-extension-and-FormatVersion-option"
]

VerificationTest[
	Module[{l1, l2, l3, hOrig = sym["environmentContentHash"][arithmetic]},
		l1 = TypeTheoryEnvironment[File[tteFile["arith"]]];
		l2 = TypeTheoryEnvironment[File[tteFile["arith_standalone"]]];
		l3 = TypeTheoryEnvironment[File[wxfFile["arith_f3"]]];
		{
			sym["environmentContentHash"][l1] === hOrig,
			sym["environmentContentHash"][l2] === hOrig,
			sym["environmentContentHash"][l3] === hOrig,
			Information[l1, "Provenance"]["FormatVersion"],
			Information[l3, "Provenance"]["FormatVersion"],
			Information[l1, "Provenance"]["Checked"],
			Keys[l1] === Keys[arithmetic],
			Keys[l2] === Keys[arithmetic],
			Length[l2] === Length[arithmetic],
			Normal[l2] === Normal[arithmetic],
			Information[l2, "Kinds"] === Information[arithmetic, "Kinds"],
			Information[l2, "Axioms"] === Information[arithmetic, "Axioms"],
			Information[l2, "NaturalNumbers"] === Information[arithmetic, "NaturalNumbers"]
		}
	],
	{True, True, True, 3, 3, False, True, True, True, True, True, True, True},
	TestID -> "TTE-matches-WXF-content-hash-and-all-queries-with-magic-auto-detect"
]

VerificationTest[
	Module[{l1, l2, lChecked},
		l1 = TypeTheoryEnvironment[File[tteFile["arith"]]];
		l2 = TypeTheoryEnvironment[File[tteFile["arith_standalone"]]];
		lChecked = TypeTheoryEnvironment[File[tteFile["arith_standalone"]], "Check" -> True];
		{
			MatchQ[TypeTheoryCheck[l1], _Success],
			MatchQ[TypeTheoryCheck[l2], _Success],
			MatchQ[TypeTheoryCheck[l1, Method -> "Symbolic"], _Success],
			Information[lChecked, "Provenance"]["Checked"]
		}
	],
	{True, True, True, True},
	TestID -> "TypeTheoryCheck-verifies-TTE-environments-compiled-and-symbolic"
]


(* ::Section:: *)
(*Zero Proof I/O and Overlay Extension*)


VerificationTest[
	Module[{loaded, ext, box, r1, r2, r3, r4, r5, declMatch},
		loaded = TypeTheoryEnvironment[File[tteFile["arith_standalone"]]];
		WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount = 0;
		(* All of these must touch zero ProofNodeBlocks *)
		{Length[loaded], KeyExistsQ[loaded, TwoPlusTwo], KeyExistsQ[loaded, MissingConstantXYZ]};
		Information[loaded, "Kinds"];
		Information[loaded, "Axioms"];
		Information[loaded, "Theorems"];
		TypeTheoryType[TwoPlusTwo, loaded];
		box = MakeBoxes[loaded, StandardForm];
		r1 = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		Information[loaded, "Signature"];
		r2 = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		(* Overlay extension + compiled kernel cone check must touch zero ProofNodeBlocks *)
		ext = Append[loaded, TypeTheoryTheorem[ThreePlusThree, 3 + 3 == 6, "equalityReflexivity"[6]]];
		r3 = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		(* AxiomClosure uses CSR DepBlocks and touches zero ProofNodeBlocks *)
		TypeTheoryAxiomClosure[TypeTheoryTerm[TwoPlusTwo, loaded]];
		r4 = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		(* Explicitly requesting the theorem declaration decodes its proof on demand *)
		declMatch = (loaded[TwoPlusTwo] === arithmetic[TwoPlusTwo]);
		r5 = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		{
			r1, r2, r3, r4, r5 > 0, declMatch,
			Length[ext] === Length[loaded] + 1,
			KeyExistsQ[ext, ThreePlusThree],
			Information[ext, "Kinds"]["Theorem"] === Information[loaded, "Kinds"]["Theorem"] + 1,
			MatchQ[TypeTheoryCheck[TypeTheoryTerm[ThreePlusThree, ext], TypeTheoryTerm[3 + 3 == 6, ext]], _Success],
			MatchQ[box, _String | _InterpretationBox | _TemplateBox]
		}
	],
	{0, 0, 0, 0, True, True, True, True, True, True, True},
	TestID -> "Normal-queries-signature-axiom-closure-and-overlay-extension-read-zero-proof-blocks"
]


(* ::Section:: *)
(*All Kinds: Cubical, RewriteRules, Overloads, Holes, Annotations*)


VerificationTest[
	Module[{cub = TypeTheoryEnvironment["Cubical"], file = tteFile["cubical"], loaded},
		Export[file, cub, "Standalone" -> True];
		loaded = TypeTheoryEnvironment[File[file]];
		{
			sym["environmentContentHash"][loaded] === sym["environmentContentHash"][cub],
			Normal[loaded] === Normal[cub],
			MatchQ[TypeTheoryCheck[loaded], _Success]
		}
	],
	{True, True, True},
	TestID -> "TTE-round-trips-cubical-systems-with-matching-hash-and-check"
]

VerificationTest[
	Module[{rwRules, file = tteFile["allkinds"], loaded, rwEnv},
		rwRules = TypeTheoryRules["CalculusOfInductiveConstructions", "RewriteRules" -> True];
		rwEnv = TypeTheoryEnvironment[rwRules, {
			TypeTheoryAxiom[MyType, TypeUniverse[1]],
			TypeTheoryAxiom[MyProp, TypeUniverse[0]],
			TypeTheoryAxiom[myZero, MyType],
			TypeTheoryAxiom[myOp, MyType -> MyType],
			TypeTheoryRewriteRule[myRule, ForAll[{Typed[x, MyType]}, myOp[myOp[x]] -> x]],
			TypeTheoryDefinition[myId, Function[Typed[x, MyType], x], "Annotation" -> <|"Note" -> "test", "Expr" -> HoldForm[1 + 1]|>],
			TypeTheoryTheorem[myThm, MyProp -> MyProp, Function[Typed[x, MyProp], x]]
		}];
		Export[file, rwEnv, "Standalone" -> True];
		loaded = TypeTheoryEnvironment[File[file]];
		{
			sym["environmentContentHash"][loaded] === sym["environmentContentHash"][rwEnv],
			Normal[loaded] === Normal[rwEnv],
			Information[loaded, "RewriteRules"] === Information[rwEnv, "RewriteRules"],
			Information[loaded, "Annotations"] === Information[rwEnv, "Annotations"],
			DefinitionallyEqualQ[TypeTheoryTerm[myOp[myOp[myZero]], loaded], TypeTheoryTerm[myZero, loaded]],
			MatchQ[TypeTheoryCheck[loaded], _Success]
		}
	],
	{True, True, True, True, True, True},
	TestID -> "TTE-round-trips-rewrite-rules-and-annotations-cleanly"
]


(* ::Section:: *)
(*Statement-Only Cut (IncludeProofs -> False and Zero-Decode Cut)*)


VerificationTest[
	Module[{fFull = tteFile["arith_standalone"], fOptCut = tteFile["opt_cut"], fZeroCut = tteFile["zero_cut"], loadedOpt, loadedZero, extCut},
		Export[fOptCut, arithmetic, "Standalone" -> True, "IncludeProofs" -> False];
		sym["cutTTEStatementFile"][fFull, fZeroCut];
		loadedOpt = TypeTheoryEnvironment[File[fOptCut]];
		loadedZero = TypeTheoryEnvironment[File[fZeroCut]];
		(* Overlay on statement-only cut uses preserved CSR DepBlocks for O(cone) CompiledKernel check *)
		extCut = Append[loadedZero, TypeTheoryTheorem[CutExtThm, 1 + 1 == 2, "equalityReflexivity"[2]]];
		{
			Information[loadedOpt, "Signature"] === Information[arithmetic, "Signature"],
			Information[loadedZero, "Signature"] === Information[arithmetic, "Signature"],
			Lookup[Information[loadedOpt, "Kinds"], "Theorem", 0],
			Lookup[Information[loadedZero, "Kinds"], "Theorem", 0],
			sym["lazyHasDepsQ"][First[loadedZero]["LazySource"]],
			Head[extCut] === TypeTheoryEnvironment,
			TypeTheoryAxiomClosure[TypeTheoryTerm[TwoPlusTwo, loadedOpt]],
			TypeTheoryAxiomClosure[TypeTheoryTerm[TwoPlusTwo, loadedZero]],
			MatchQ[TypeTheoryCheck[loadedOpt], _Success],
			MatchQ[TypeTheoryCheck[loadedZero], _Success],
			FileByteCount[fZeroCut] < FileByteCount[fFull]
		}
	],
	{True, True, 0, 0, True, True, <|TwoPlusTwo -> "Proposition"|>, <|TwoPlusTwo -> "Proposition"|>, True, True, True},
	TestID -> "Statement-only-cuts-preserve-signature-and-statement-DepBlocks-and-check"
]

(* The tactics that proved a theorem are no part of its statement: the signature reads the theorem as an axiom without
   them, in the environment, in its full file and in the statement-only files written from it and cut from that file,
   all four of which once read a theorem as an axiom by a copy of their own, and only the writer dropped the tactics.
   An annotation and the statement still count. *)
VerificationTest[
	Module[
		{
			withTactics, withoutTactics, annotated, otherStatement, recordHash,
			fFull = tteFile["tactics_full"], fOptCut = tteFile["tactics_opt_cut"], fZeroCut = tteFile["tactics_zero_cut"], loadedFull
		},
		withTactics = Append[prelude, TypeTheoryTheorem[ZeroRight, TypeTheoryProof[ForAll[{Typed[n, Naturals]}, n + 0 == n], {"Introduce"[n], "Ring"}]]];
		withoutTactics = With[{term = withTactics[ZeroRight]["Term"]}, Append[prelude, TypeTheoryTheorem[ZeroRight, ForAll[{Typed[n, Naturals]}, n + 0 == n], term]]];
		annotated = With[{term = withTactics[ZeroRight]["Term"]}, Append[prelude, TypeTheoryTheorem[ZeroRight, ForAll[{Typed[n, Naturals]}, n + 0 == n], term, "Annotation" -> "added"]]];
		otherStatement = Append[prelude, TypeTheoryTheorem[ZeroRight, TypeTheoryProof[ForAll[{Typed[n, Naturals]}, 0 + n == n], {"Introduce"[n], "Ring"}]]];
		recordHash = Function[environment, Information[environment, "Signature"]["Records"][HoldComplete[ZeroRight]]];
		Export[fFull, withTactics, "Standalone" -> True];
		Export[fOptCut, withTactics, "Standalone" -> True, "IncludeProofs" -> False];
		sym["cutTTEStatementFile"][fFull, fZeroCut];
		loadedFull = TypeTheoryEnvironment[File[fFull]];
		{
			Length[withTactics[ZeroRight]["Tactics"]],
			withoutTactics[ZeroRight]["Tactics"],
			Information[withTactics, "Signature"] === Information[withoutTactics, "Signature"],
			loadedFull[ZeroRight]["Tactics"] === withTactics[ZeroRight]["Tactics"],
			Information[loadedFull, "Signature"] === Information[withoutTactics, "Signature"],
			Information[TypeTheoryEnvironment[File[fOptCut]], "Signature"] === Information[withoutTactics, "Signature"],
			Information[TypeTheoryEnvironment[File[fZeroCut]], "Signature"] === Information[withoutTactics, "Signature"],
			recordHash[annotated] === recordHash[withoutTactics],
			recordHash[otherStatement] === recordHash[withTactics]
		}
	],
	{2, {}, True, True, True, True, True, False, False},
	TestID -> "Signature-reads-a-theorem-without-its-tactics-in-environments-files-and-cuts"
]

(* Mutual inductive blocks and Quotients carry complete CSR DepBlocks for CompiledKernel cone extraction *)
VerificationTest[
	Module[{base, mutual, file = tteFile["mutual_quot"], loaded, extMutual, extQuot, proofReads},
		base = TypeTheoryEnvironment["Integers"];
		mutual = TypeTheoryEnvironment[base, {
			TypeTheoryInductiveType[
				{EvenNum -> TypeUniverse[1], OddNum -> TypeUniverse[1]},
				{
					evenZero -> EvenNum,
					evenSucc -> (OddNum -> EvenNum),
					oddSucc -> (EvenNum -> OddNum)
				}
			]
		}];
		Export[file, mutual, "Standalone" -> True];
		loaded = TypeTheoryEnvironment[File[file]];
		WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount = 0;
		(* Overlay referencing only EvenNum must pull OddNum sibling via Block deps; overlay on Integers pulls Quotient deps *)
		extMutual = TypeTheoryEnvironment[loaded, {
			TypeTheoryDefinition[twoEven, evenSucc[oddSucc[evenZero]]],
			TypeTheoryTheorem[twoEvenEq, twoEven == evenSucc[oddSucc[evenZero]], "equalityReflexivity"[twoEven]]
		}, Method -> "Compiled"];
		extQuot = TypeTheoryEnvironment[loaded, {
			TypeTheoryTheorem[intRefl, Typed[0, Integers] == Typed[0, Integers], "equalityReflexivity"[Typed[0, Integers]]]
		}, Method -> "Compiled"];
		proofReads = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		{
			Head[extMutual] === TypeTheoryEnvironment,
			Head[extQuot] === TypeTheoryEnvironment,
			proofReads,
			MatchQ[TypeTheoryCheck[loaded], _Success]
		}
	],
	{True, True, 0, True},
	TestID -> "Mutual-inductive-blocks-and-quotients-have-complete-DepBlocks-for-compiled-cone-checks"
]


(* ::Section:: *)
(*Streaming Batch Writer with Multi-Block Chunking*)


VerificationTest[
	Module[
		{
			file = tteFile["streamed"], smallBlocks, writer, allNames, batchChunks, loaded, proofReads
		},
		smallBlocks = <|
			"StmtNode" -> 16, "ProofNode" -> 16, "Leaf" -> 8, "Label" -> 8,
			"RecordMeta" -> 7, "RecordDir" -> 11, "NameBucket" -> 9, "Cubical" -> 8
		|>;
		writer = sym["openTTEWriter"][file,
			"Rules" -> Information[arithmetic, "Rules"],
			"Base" -> None,
			"NaturalNumbers" -> First[arithmetic]["NaturalNumbers"],
			"BlockSizes" -> smallBlocks,
			"MaxDedupeNodes" -> 32
		];
		allNames = sym["environmentNames"][arithmetic];
		batchChunks = Partition[allNames, UpTo[23]];
		Do[
			sym["writeTTEBatch"][writer, AssociationMap[Function[n, sym["constantRecord"][arithmetic, n]], chunk]],
			{chunk, batchChunks}
		];
		sym["closeTTEWriter"][writer];
		loaded = TypeTheoryEnvironment[File[file]];
		WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount = 0;
		TypeTheoryType[TwoPlusTwo, loaded];
		proofReads = WolframInstitute`TypeTheory`PackageScope`$lazyProofBlockReadCount;
		{
			sym["environmentContentHash"][loaded] === sym["environmentContentHash"][arithmetic],
			Keys[loaded] === Keys[arithmetic],
			Normal[loaded] === Normal[arithmetic],
			Information[loaded, "Signature"] === Information[arithmetic, "Signature"],
			proofReads,
			MatchQ[TypeTheoryCheck[loaded], _Success]
		}
	],
	{True, True, True, True, 0, True},
	TestID -> "Streaming-batch-writer-with-small-blocks-round-trips-and-matches-WXF-hash"
]


(* ::Section:: *)
(*Blocks validated once, as they enter the cache*)


(* A block whose digest is right and whose contents are not is refused, leaves no cache entry, and is read and refused
   again on the next fetch through the same handle *)
VerificationTest[
	Module[{bad = tteFile["malformed_leaf_blocks"], loaded, source, attempt},
		rewriteTTEFile[tteFile["streamed"], bad, Function[st,
			Join[st, Association[MapIndexed[
				Function[{entry, index}, {"Override", "LeafBlocks", First[index]} ->
					BinarySerialize[ReplacePart[BinaryDeserialize[Apply[st["ReadRaw"], entry]], 1 -> {"no leaf"}], PerformanceGoal -> "Size"]
				],
				st["SectionDirectory"]["LeafBlocks"]
			]]]
		]];
		loaded = TypeTheoryEnvironment[File[bad]];
		source = First[loaded]["LazySource"];
		attempt = Function[With[{before = WolframInstitute`TypeTheory`PackageScope`$lazyBlockReadCount},
			{
				sym["catchKernelFailure"][sym["constantStatementRecord"][loaded, HoldComplete[TwoPlusTwo]]]["Tag"],
				WolframInstitute`TypeTheory`PackageScope`$lazyBlockReadCount > before
			}
		]];
		{Head[loaded], attempt[], attempt[], FreeQ[Keys[source["BlockCache"]], {"LeafBlocks", _}]}
	],
	{TypeTheoryEnvironment, {"SavedEnvironmentInvalid", True}, {"SavedEnvironmentInvalid", True}, True},
	TestID -> "A-block-whose-digest-is-right-and-whose-contents-are-not-is-refused-on-every-read-and-never-cached"
]

(* A block's bytes must match its position in this file's manifest. Swap two blocks
   while keeping the original digests. Both positions must be rejected. *)
VerificationTest[
	Module[{bad = tteFile["swapped_leaves"], source, read = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`readLeafBlock},
		rewriteTTEFile[tteFile["streamed"], bad, Function[state,
			With[{ranges = state["SectionDirectory"]["LeafBlocks"]},
				Join[state, <|
					"KeepLeafDigests" -> True,
					{"Override", "LeafBlocks", 1} -> Apply[state["ReadRaw"], First[Rest[ranges]]],
					{"Override", "LeafBlocks", 2} -> Apply[state["ReadRaw"], First[ranges]]
				|>]
			]
		]];
		source = First[TypeTheoryEnvironment[File[bad]]]["LazySource"];
		{
			sym["catchKernelFailure"][read[source, 1]]["Tag"],
			sym["catchKernelFailure"][read[source, 2]]["Tag"],
			FreeQ[Keys[source["BlockCache"]], {"LeafBlocks", _}]
		}
	],
	{"SavedEnvironmentInvalid", "SavedEnvironmentInvalid", True},
	TestID -> "Reordered-leaf-blocks-are-rejected-at-both-positions-before-caching"
]

(* The digest in this file covers exactly the surviving bytes of the truncated
   block. Deserialization must still fail, including on the next attempt. *)
VerificationTest[
	Module[{bad = tteFile["truncated_leaves"], source, read = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`readLeafBlock},
		rewriteTTEFile[tteFile["streamed"], bad, Function[state,
			With[{bytes = Apply[state["ReadRaw"], First[state["SectionDirectory"]["LeafBlocks"]]]},
				Append[state, {"Override", "LeafBlocks", 1} -> ByteArray[Take[Normal[bytes], 2]]]
			]
		]];
		source = First[TypeTheoryEnvironment[File[bad]]]["LazySource"];
		{
			sym["catchKernelFailure"][read[source, 1]]["Tag"],
			sym["catchKernelFailure"][read[source, 1]]["Tag"],
			FreeQ[Keys[source["BlockCache"]], {"LeafBlocks", _}]
		}
	],
	{"SavedEnvironmentInvalid", "SavedEnvironmentInvalid", True},
	TestID -> "A-truncated-block-with-its-own-valid-digest-is-refused-twice"
]

(* A matching section and index in a different environment cannot reuse the
   warmed block. Replay the donor's bytes under the recipient's manifest. *)
VerificationTest[
	Module[
		{
			file = tteFile["donor"], bad = tteFile["replayed_leaves"], donor, recipient, warm, bytes,
			read = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`readLeafBlock
		},
		Export[file, prelude, "Standalone" -> True];
		donor = First[TypeTheoryEnvironment[File[file]]]["LazySource"];
		warm = read[donor, 1];
		bytes = Apply[Function[{offset, size}, ByteArray[Take[Normal[ReadByteArray[file]], {offset + 1, offset + size}]]],
			First[donor["SectionDirectory"]["LeafBlocks"]]];
		rewriteTTEFile[tteFile["streamed"], bad, Function[state,
			Join[state, <|"KeepLeafDigests" -> True, {"Override", "LeafBlocks", 1} -> bytes|>]
		]];
		recipient = First[TypeTheoryEnvironment[File[bad]]]["LazySource"];
		{
			KeyExistsQ[donor["BlockCache"], {"LeafBlocks", 1}],
			sym["catchKernelFailure"][read[recipient, 1]]["Tag"],
			FreeQ[Keys[recipient["BlockCache"]], {"LeafBlocks", _}],
			read[donor, 1] === warm
		}
	],
	{True, "SavedEnvironmentInvalid", True, True},
	TestID -> "Replaying-a-warm-block-in-another-environment-does-not-share-the-cache-or-its-digest"
]

(* An evicted block is read and validated again, and gives the same value *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`$lazyBlockCacheLimit = 4},
		Module[
			{
				source = First[TypeTheoryEnvironment[File[tteFile["streamed"]]]]["LazySource"],
				fetch = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`fetchLeaf,
				first, evicted, before, again
			},
			first = fetch[source, 1];
			Scan[Function[leafId, fetch[source, leafId]], Range[9, 49, 8]];
			evicted = ! KeyExistsQ[source["BlockCache"], {"LeafBlocks", 1}];
			before = WolframInstitute`TypeTheory`PackageScope`$lazyBlockReadCount;
			again = fetch[source, 1];
			{
				source["LeafCount"] >= 49, sym["leafTermQ"][first], evicted, again === first,
				WolframInstitute`TypeTheory`PackageScope`$lazyBlockReadCount - before,
				KeyExistsQ[source["BlockCache"], {"LeafBlocks", 1}], Length[source["BlockCache"]] <= 4
			}
		]
	],
	{True, True, True, True, 1, True, True},
	TestID -> "An-evicted-block-is-read-and-validated-again-and-gives-the-same-value"
]

(* A label is tested for its role on every fetch, also from a cached block: a binder where a name is wanted, or a name
   where a binder is, is refused *)
VerificationTest[
	Module[
		{
			source = First[TypeTheoryEnvironment[File[tteFile["streamed"]]]]["LazySource"],
			fetch = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`fetchLabel,
			cachedQ, labels, binderId, nameId, warmedBinder, warmedName
		},
		cachedQ = Function[labelId, KeyExistsQ[source["BlockCache"], {"LabelBlocks", Quotient[labelId - 1, source["Header"]["LabelBlockSize"]] + 1}]];
		labels = Map[Function[labelId, fetch[source, labelId, Function[label, True]]], Range[source["LabelCount"]]];
		binderId = First[FirstPosition[labels, label_ /; sym["binderQ"][Unevaluated[label]], {0}, {1}, Heads -> False]];
		nameId = First[FirstPosition[labels, label_ /; sym["nameQ"][Unevaluated[label]], {0}, {1}, Heads -> False]];
		warmedBinder = sym["binderQ"][fetch[source, binderId, sym["binderQ"]]] && cachedQ[binderId];
		warmedName = sym["nameQ"][fetch[source, nameId, sym["nameQ"]]] && cachedQ[nameId];
		{
			binderId > 0 && nameId > 0, warmedBinder,
			sym["catchKernelFailure"][fetch[source, binderId, sym["nameQ"]]]["Tag"],
			warmedName,
			sym["catchKernelFailure"][fetch[source, nameId, sym["binderQ"]]]["Tag"]
		}
	],
	{True, True, "SavedEnvironmentInvalid", True, "SavedEnvironmentInvalid"},
	TestID -> "A-label-is-tested-for-its-role-on-every-fetch-also-from-a-cached-block"
]

(* A cached proof block does not open proof rows to a statement read *)
VerificationTest[
	Module[
		{
			source = First[TypeTheoryEnvironment[File[tteFile["streamed"]]]]["LazySource"],
			fetchRow = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`fetchNodeRow,
			decode = WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`decodeLazyPart,
			row
		},
		row = source["StmtNodeCount"] + 1;
		{
			source["ProofNodeCount"] > 0,
			VectorQ[fetchRow[source, row, True], IntegerQ] && KeyExistsQ[source["BlockCache"], {"ProofNodeBlocks", 1}],
			sym["catchKernelFailure"][fetchRow[source, row, False]]["Tag"],
			sym["catchKernelFailure"][decode[source, row, False]]["Tag"]
		}
	],
	{True, True, "SavedEnvironmentInvalid", "SavedEnvironmentInvalid"},
	TestID -> "A-cached-proof-block-does-not-open-proof-rows-to-a-statement-read"
]


(* ::Section:: *)
(*Depth of shared subterms*)


(* Replace the first few rows of the small-block fixture, retaining its checked
   leaves and recomputing the block digest. A negative reference names a leaf. *)
nodeSource::usage = "nodeSource[name, rows] opens a new lazy source with rows at the start of its statement table."
nodeSource[name_String, rows_List] := Module[{file = tteFile[name]},
	rewriteTTEFile[tteFile["streamed"], file, Function[state,
		With[{block = BinaryDeserialize[Apply[state["ReadRaw"], First[state["SectionDirectory"]["NodeBlocks"]]]]},
			Append[state, {"Override", "NodeBlocks", 1} ->
				BinarySerialize[Developer`ToPackedArray[Join[rows, Drop[block, Length[rows]]]], PerformanceGoal -> "Size"]]
		]
	]];
	First[TypeTheoryEnvironment[File[file]]]["LazySource"]
]

(* Row 2 has height two. In row 4 it occurs first at depth two, then
   at depth three through row 3. Only the second path exceeds three. *)
sharedRows = {
	{1, -1, -1, 0, 0},
	{1, 1, -1, 0, 0},
	{1, 2, -1, 0, 0},
	{1, 2, 3, 0, 0}
}

(* Bind the decoder's limit inside the catch so the evaluator keeps its usual stack. *)
decodeAtLimit::usage = "decodeAtLimit[source, row, limit] reads a statement at a given node depth limit."
decodeAtLimit[source_, row_, limit_] := sym["catchKernelFailure"][
	Block[{WolframInstitute`TypeTheory`PackageScope`$kernelRecursionLimit = limit},
		WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`decodeLazyPart[source, row, False]
	]
]

VerificationTest[
	With[{source = nodeSource["depth_limit", sharedRows]},
		{
			WolframInstitute`TypeTheory`PackageScope`$kernelRecursionLimit,
			Head[decodeAtLimit[source, 3, 3]] === sym["application"],
			decodeAtLimit[source, 3, 2]["Tag"]
		}
	],
	{8000, True, "SavedEnvironmentInvalid"},
	TestID -> "The-lazy-decoder-uses-the-kernel-limit-and-accepts-the-exact-node-depth"
]

VerificationTest[
	With[{source = nodeSource["shared_depth", sharedRows]},
		{
			decodeAtLimit[source, 4, 3]["Tag"],
			Head[decodeAtLimit[source, 4, 4]] === sym["application"]
		}
	],
	{"SavedEnvironmentInvalid", True},
	TestID -> "A-subtree-first-built-shallow-must-fit-the-deeper-path-in-the-same-root"
]


(* ::Section:: *)
(*Deep DAG & Shared Subterms*)


VerificationTest[
	Module[
		{
			base, oneRecord, app = sym["application"], cref = sym["constantReference"], addRecs = sym["addConstantRecords"],
			fRef, aRef, gRef, deepTerm, dagTerm, deepEnv, file = tteFile["deep_dag"], loaded
		},
		base = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
			TypeTheoryAxiom["T", TypeUniverse[1]],
			TypeTheoryAxiom["a", "T"],
			TypeTheoryAxiom["f", "T" -> "T"],
			TypeTheoryAxiom["g", "T" -> "T" -> "T"],
			TypeTheoryDefinition["one", "f"["a"]]
		}];
		oneRecord = First[base]["Records"][HoldComplete["one"]];
		fRef = cref[HoldComplete["f"], {}];
		aRef = cref[HoldComplete["a"], {}];
		gRef = cref[HoldComplete["g"], {}];
		deepTerm = Nest[Function[t, Construct[app, fRef, t]], aRef, 1600];
		dagTerm = Nest[Function[t, Construct[app, Construct[app, gRef, t], t]], aRef, 12];
		deepEnv = addRecs[base, <|
			HoldComplete["deep"] -> Association[oneRecord, "Value" -> deepTerm],
			HoldComplete["dag"] -> Association[oneRecord, "Value" -> dagTerm]
		|>];
		Export[file, deepEnv, "Standalone" -> True];
		loaded = TypeTheoryEnvironment[File[file]];
		{
			sym["constantRecord"][loaded, HoldComplete["deep"]]["Value"] === deepTerm,
			sym["constantRecord"][loaded, HoldComplete["dag"]]["Value"] === dagTerm,
			Information[loaded, "Signature"] === Information[deepEnv, "Signature"]
		}
	],
	{True, True, True},
	TestID -> "TTE-decodes-deep-terms-and-shared-DAGs-without-hitting-RecursionLimit"
]


(* ::Section:: *)
(*Trust Boundary: Tampering, Code Execution, DAG Forgery, Index Forgery, FD Pool*)


(* 1. Flip a byte inside the trailing footer -> rejected on open *)
VerificationTest[
	Module[{bytes = Normal[ReadByteArray[tteFile["arith"]]], bad = tteFile["bad_header"]},
		bytes[[-20]] = BitXor[bytes[[-20]], 255];
		BinaryWrite[bad, ByteArray[bytes]];
		Close[bad];
		TypeTheoryEnvironment[File[bad]]["Tag"]
	],
	"SavedEnvironmentInvalid",
	TestID -> "Tampered-TTE-header-is-refused-on-open"
]

(* 2. Flip a byte inside a lazily loaded ProofNodeBlock -> opens fine, fails on first proof touch *)
VerificationTest[
	Module[{src = tteFile["arith_standalone"], bad = tteFile["bad_proof_block"], raw, fileSize, header, sectionDir, pOff, pLen, loaded, typeOK, err},
		raw = Normal[ReadByteArray[src]];
		fileSize = Length[raw];
		header = sym["decodeTTEHeader"][ByteArray[Take[raw, {fileSize - 255, fileSize}]], src];
		sectionDir = BinaryDeserialize[ByteArray[Take[raw, {header["SectionDirOffset"] + 1, header["SectionDirOffset"] + header["SectionDirLength"]}]]];
		{pOff, pLen} = First[sectionDir["ProofNodeBlocks"]];
		raw[[pOff + Quotient[pLen, 2]]] = BitXor[raw[[pOff + Quotient[pLen, 2]]], 1];
		BinaryWrite[bad, ByteArray[raw]];
		Close[bad];
		loaded = TypeTheoryEnvironment[File[bad]];
		typeOK = MatchQ[TypeTheoryType[TwoPlusTwo, loaded], _TypeTheoryTerm];
		err = sym["catchKernelFailure"][sym["constantRecord"][loaded, HoldComplete[TwoPlusTwo]]];
		{typeOK, FailureQ[err], err["Tag"]}
	],
	{True, True, "SavedEnvironmentInvalid"},
	TestID -> "Tampered-ProofNodeBlock-fails-SHA-256-verification-on-first-touch"
]

(* 3. Crafted Meta with unevaluated call (even with valid SHA-256!) -> refused without running code *)
VerificationTest[
	Module[{bad = tteFile["bad_code_meta"], calls = {}, res},
		Block[{evilCall},
			SetAttributes[evilCall, HoldAll];
			evilCall[x_] := AppendTo[calls, x];
			rewriteTTEFile[tteFile["arith"], bad, Function[st,
				Append[st, "RawMetaBytes" -> BinarySerialize[Unevaluated[Association[
					"Format" -> "TypeTheoryEnvironment", "FormatVersion" -> 3, "KernelHash" -> "",
					"Rules" -> evilCall[1], "Base" -> None, "NaturalNumbers" -> None,
					"RewriteRuleIndex" -> Association[evilCall[2] -> {}], "OverloadIndex" -> Association[],
					"KindCounts" -> Association[], "BlockSizes" -> Association[], "Hash" -> ""
				]]]]
			]];
			res = TypeTheoryEnvironment[File[bad]];
			{FailureQ[res], res["Tag"], calls}
		]
	],
	{True, "SavedEnvironmentInvalid", {}},
	TestID -> "Crafted-TTE-Meta-carrying-code-is-refused-without-evaluating-it"
]

(* 4. Crafted SectionDirectory carrying code in key (even with valid SHA-256!) -> refused without running code *)
VerificationTest[
	Module[{bad = tteFile["bad_code_secdir"], calls = {}, res},
		Block[{evilDirCall},
			SetAttributes[evilDirCall, HoldAll];
			evilDirCall[x_] := AppendTo[calls, x];
			rewriteTTEFile[tteFile["arith"], bad, Function[st,
				Append[st, "RawSectionDirBytes" -> BinarySerialize[Unevaluated[Association[evilDirCall[99] -> {8, 8}]]]]
			]];
			res = TypeTheoryEnvironment[File[bad]];
			{FailureQ[res], res["Tag"], calls}
		]
	],
	{True, "SavedEnvironmentInvalid", {}},
	TestID -> "Crafted-TTE-SectionDirectory-carrying-code-is-refused-without-evaluating-it"
]

(* 4b. Crafted Manifest carrying unevaluated compound ByteArray[evilCall[...]] (even with valid SHA-256!) -> refused without running code *)
VerificationTest[
	Module[{bad = tteFile["bad_compound_bytearray"], calls = {}, res},
		Block[{evilManCall},
			SetAttributes[evilManCall, HoldAll];
			evilManCall[x_] := AppendTo[calls, x];
			rewriteTTEFile[tteFile["arith"], bad, Function[st,
				Append[st, "RawManifestBytes" -> BinarySerialize[Unevaluated[Association["SectionDirectory" -> ByteArray[evilManCall[42]]]]]]
			]];
			res = TypeTheoryEnvironment[File[bad]];
			{FailureQ[res], res["Tag"], calls}
		]
	],
	{True, "SavedEnvironmentInvalid", {}},
	TestID -> "Crafted-TTE-Manifest-with-unevaluated-compound-ByteArray-is-refused-without-evaluating-it"
]

(* 5. Forged DAG cycle / self-reference in NodeBlock (with valid SHA-256!) -> rejected by lazy DAG decoder *)
VerificationTest[
	Module[{bad = tteFile["bad_dag_cycle"], loaded, err},
		rewriteTTEFile[tteFile["arith"], bad, Function[st,
			Module[{entries = st["SectionDirectory"]["NodeBlocks"], mat},
				mat = Normal[BinaryDeserialize[st["ReadRaw"][entries[[1, 1]], entries[[1, 2]]]]];
				(* Make row 1 reference itself (row 1 -> row 1 cycle!) *)
				mat[[1]] = {1, 1, 1, 0, 0};
				Append[st, {"Override", "NodeBlocks", 1} -> BinarySerialize[Developer`ToPackedArray[mat], PerformanceGoal -> "Size"]]
			]
		]];
		loaded = TypeTheoryEnvironment[File[bad]];
		err = sym["catchKernelFailure"][sym["constantRecord"][loaded, HoldComplete[TwoPlusTwo]]];
		{FailureQ[err], err["Tag"]}
	],
	{True, "SavedEnvironmentInvalid"},
	TestID -> "Forged-DAG-cycle-in-NodeBlock-is-rejected-by-lazy-decoder"
]

(* 6. Forged RewriteRuleIndex pointing to non-RewriteRule constant (valid SHA-256!) -> rejected on fetch and check *)
VerificationTest[
	Module[{bad = tteFile["bad_rw_index"], loaded, fetchErr, checkErr},
		rewriteTTEFile[tteFile["arith"], bad, Function[st,
			Append[st, "Meta" -> Append[st["Meta"], "RewriteRuleIndex" -> <|HoldComplete[TwoPlusTwo] -> {HoldComplete[TwoPlusTwo]}|>]]
		]];
		loaded = TypeTheoryEnvironment[File[bad]];
		fetchErr = sym["catchKernelFailure"][sym["rewriteRuleRecords"][loaded, HoldComplete[TwoPlusTwo]]];
		checkErr = TypeTheoryCheck[loaded];
		{FailureQ[fetchErr], fetchErr["Tag"], FailureQ[checkErr], checkErr["Tag"]}
	],
	{True, "SavedEnvironmentInvalid", True, "DeclarationMismatch"},
	TestID -> "Forged-RewriteRuleIndex-is-rejected-on-fetch-and-by-TypeTheoryCheck"
]

(* 7. Forged OverloadIndex pointing to constant without Overloads (valid SHA-256!) -> rejected on fetch and check *)
VerificationTest[
	Module[{bad = tteFile["bad_overload_index"], loaded, fetchErr, checkErr},
		rewriteTTEFile[tteFile["arith"], bad, Function[st,
			Append[st, "Meta" -> Append[st["Meta"], "OverloadIndex" -> <|HoldComplete[Plus] -> {HoldComplete[TwoPlusTwo]}|>]]
		]];
		loaded = TypeTheoryEnvironment[File[bad]];
		fetchErr = sym["catchKernelFailure"][sym["overloadingConstants"][loaded, HoldComplete[Plus]]];
		checkErr = TypeTheoryCheck[loaded];
		{FailureQ[fetchErr], fetchErr["Tag"], FailureQ[checkErr], checkErr["Tag"]}
	],
	{True, "SavedEnvironmentInvalid", True, "DeclarationMismatch"},
	TestID -> "Forged-OverloadIndex-is-rejected-on-fetch-and-by-TypeTheoryCheck"
]

(* 8. Forged CSR DepBlocks omitting a dependency (valid SHA-256!) -> rejected by TypeTheoryCheck *)
VerificationTest[
	Module[{bad = tteFile["bad_deps"], loaded, checkErr},
		rewriteTTEFile[tteFile["arith"], bad, Function[st,
			Module[{entries = st["SectionDirectory"]["DepBlocks"], dep},
				dep = BinaryDeserialize[st["ReadRaw"][entries[[1, 1]], entries[[1, 2]]]];
				dep["StmtOffsets"] = Developer`ToPackedArray[ConstantArray[1, Length[dep["StmtOffsets"]]]];
				dep["StmtTargets"] = Developer`ToPackedArray[{}];
				dep["ProofOffsets"] = Developer`ToPackedArray[ConstantArray[1, Length[dep["ProofOffsets"]]]];
				dep["ProofTargets"] = Developer`ToPackedArray[{}];
				Append[st, {"Override", "DepBlocks", 1} -> BinarySerialize[dep, PerformanceGoal -> "Size"]]
			]
		]];
		loaded = TypeTheoryEnvironment[File[bad]];
		checkErr = TypeTheoryCheck[loaded];
		{FailureQ[checkErr], checkErr["Tag"]}
	],
	{True, "DeclarationMismatch"},
	TestID -> "Forged-DepBlocks-omitting-dependencies-is-rejected-by-TypeTheoryCheck"
]

(* 9. A file saved before epochs by a kernel no list knows is refused on Check -> False, accepted on Check -> True *)
VerificationTest[
	Module[{bad = tteFile["other_kernel"], errUnchecked, okChecked},
		rewriteTTEFile[tteFile["arith"], bad, Function[st,
			Append[st, "Meta" -> Append[KeyDrop[st["Meta"], "SoundnessEpoch"], "KernelHash" -> "0000000000000000000000000000000000000000000000000000000000000000"]]
		]];
		errUnchecked = TypeTheoryEnvironment[File[bad]];
		okChecked = TypeTheoryEnvironment[File[bad], "Check" -> True];
		{FailureQ[errUnchecked], errUnchecked["Tag"], Head[okChecked], Information[okChecked, "Provenance"]["Checked"]}
	],
	{True, "SavedByAnotherKernel", TypeTheoryEnvironment, True},
	TestID -> "A-file-before-epochs-of-an-unknown-kernel-is-refused-unless-Check-is-True"
]

(* 9a. The soundness epoch decides, the kernel hash is for the record: a file of this epoch saved by another kernel of it
   reads without a check, as does one saved before epochs by a kernel of this epoch; one of another epoch reads only
   with a check, and an epoch that is no count makes the file no saved environment *)
VerificationTest[
	Module[{metaFile, unchecked},
		metaFile = Function[{name, change}, With[{file = tteFile[name]}, rewriteTTEFile[tteFile["arith"], file, Function[st, Append[st, "Meta" -> change[st["Meta"]]]]]; file]];
		unchecked = Function[file, With[{loaded = TypeTheoryEnvironment[File[file]]}, If[FailureQ[loaded], loaded["Tag"], {Keys[loaded] === Keys[arithmetic], Lookup[Information[loaded, "Provenance"], "Checked", False]}]]];
		{
			First[TypeTheoryEnvironment[File[tteFile["arith"]]]]["LazySource"]["Meta"]["SoundnessEpoch"],
			unchecked[metaFile["epoch1_other_kernel", Function[meta, Append[meta, "KernelHash" -> StringRepeat["0", 64]]]]],
			unchecked[metaFile["legacy_481509d2", Function[meta, Append[KeyDrop[meta, "SoundnessEpoch"], "KernelHash" -> "481509d2e7106ae8ff7c4cd91c5e89cc36ed768057f5cadd9941d18adf190967"]]]],
			unchecked[metaFile["legacy_a3ac13e2", Function[meta, Append[KeyDrop[meta, "SoundnessEpoch"], "KernelHash" -> "a3ac13e21c0e91f9244517ecedb865790e2f074589ef384d7bce094f75b06cfc"]]]],
			unchecked[metaFile["epoch0", Function[meta, Append[meta, "SoundnessEpoch" -> 0]]]],
			Information[TypeTheoryEnvironment[File[tteFile["epoch0"]], "Check" -> True], "Provenance"]["Checked"],
			unchecked[metaFile["epoch_string", Function[meta, Append[meta, "SoundnessEpoch" -> "1"]]]]
		}
	],
	{1, {True, False}, {True, False}, {True, False}, "SavedByAnotherKernel", True, "SavedEnvironmentInvalid"},
	TestID -> "The-soundness-epoch-decides-whether-a-TTE-file-reads-without-a-check"
]

(* 9b. The epoch is no signature: a forged index in a file of this epoch saved by another kernel is caught on fetch and
   by TypeTheoryCheck, as in a file of this kernel *)
VerificationTest[
	Module[{bad = tteFile["bad_rw_index_epoch"], loaded, fetchErr, checkErr},
		rewriteTTEFile[tteFile["arith"], bad, Function[st,
			Append[st, "Meta" -> Append[st["Meta"], {"KernelHash" -> StringRepeat["0", 64], "RewriteRuleIndex" -> <|HoldComplete[TwoPlusTwo] -> {HoldComplete[TwoPlusTwo]}|>}]]
		]];
		loaded = TypeTheoryEnvironment[File[bad]];
		fetchErr = sym["catchKernelFailure"][sym["rewriteRuleRecords"][loaded, HoldComplete[TwoPlusTwo]]];
		checkErr = TypeTheoryCheck[loaded];
		{Head[loaded], fetchErr["Tag"], checkErr["Tag"]}
	],
	{TypeTheoryEnvironment, "SavedEnvironmentInvalid", "DeclarationMismatch"},
	TestID -> "A-forged-TTE-file-of-this-soundness-epoch-is-caught-on-fetch-and-by-TypeTheoryCheck"
]

(* 9c. A statement-only file cut from a file keeps the kernel and the epoch its source records, whose records it copies:
   cut from a file saved before epochs or from one of this epoch by another kernel, it reads without a check *)
VerificationTest[
	Module[{cutMeta},
		(* the theorems the cut leaves out: TwoPlusTwo, the one theorem beyond the prelude's, is an axiom of its statement *)
		cutMeta = Function[{source, cut},
			sym["cutTTEStatementFile"][tteFile[source], tteFile[cut]];
			With[{loaded = TypeTheoryEnvironment[File[tteFile[cut]]]},
				{
					KeyTake[First[loaded]["LazySource"]["Meta"], {"KernelHash", "SoundnessEpoch"}],
					Lookup[Information[TypeTheoryEnvironment[File[tteFile[source]]], "Kinds"], "Theorem", 0] - Lookup[Information[loaded, "Kinds"], "Theorem", 0],
					MatchQ[TypeTheoryCheck[loaded], _Success]
				}
			]
		];
		{cutMeta["legacy_a3ac13e2", "legacy_a3ac13e2_cut"], cutMeta["epoch1_other_kernel", "epoch1_other_kernel_cut"]}
	],
	{
		{<|"KernelHash" -> "a3ac13e21c0e91f9244517ecedb865790e2f074589ef384d7bce094f75b06cfc"|>, 1, True},
		{<|"KernelHash" -> StringRepeat["0", 64], "SoundnessEpoch" -> 1|>, 1, True}
	},
	TestID -> "A-statement-only-cut-keeps-its-sources-kernel-and-epoch-and-reads-without-a-check"
]

(* 10. File modified on disk after open -> detected on next lazy block read *)
VerificationTest[
	Module[{mutFile = tteFile["mutated"], loaded, err},
		CopyFile[tteFile["arith_standalone"], mutFile, OverwriteTarget -> True];
		loaded = TypeTheoryEnvironment[File[mutFile]];
		(* Append 1 extra byte to modify FileByteCount on disk *)
		With[{s = OpenAppend[mutFile, BinaryFormat -> True]}, BinaryWrite[s, ByteArray[{0}]]; Close[s]];
		err = sym["catchKernelFailure"][sym["constantRecord"][loaded, HoldComplete[TwoPlusTwo]]];
		{FailureQ[err], err["Tag"]}
	],
	{True, "SavedEnvironmentChangedOnDisk"},
	TestID -> "File-modified-on-disk-after-open-is-detected-on-lazy-read"
]

(* 11. Global bounded LRU stream pool never leaks FDs past $lazyStreamPoolLimit, and default mode keeps 0 open FDs *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`PackageScope`$lazyStreamPoolLimit = 4, files, envs, maxPool = 0, afterClose, defaultPool},
		sym["closeLazyStreams"][];
		files = Table[CopyFile[tteFile["arith"], tteFile["pool_" <> ToString[i]], OverwriteTarget -> True], {i, 12}];
		envs = Map[Function[f, TypeTheoryEnvironment[File[f]]], files];
		Do[
			TypeTheoryType[TwoPlusTwo, env];
			maxPool = Max[maxPool, sym["lazyStreamPoolCount"][]],
			{env, envs}
		];
		sym["closeLazyStreams"][];
		afterClose = sym["lazyStreamPoolCount"][];
		Block[{WolframInstitute`TypeTheory`PackageScope`$lazyStreamPoolLimit = 0},
			TypeTheoryType[TwoPlusTwo, TypeTheoryEnvironment[File[First[files]]]];
			defaultPool = sym["lazyStreamPoolCount"][]
		];
		{maxPool <= 4, maxPool >= 1, afterClose, defaultPool}
	],
	{True, True, 0, 0},
	TestID -> "Global-LRU-stream-pool-bounds-open-file-descriptors-and-closes-cleanly"
]

(* 12. Elaboration coercion/instance lookup never scans a lazy archive with more than $premiseScanLimit constants,
   while still discovering coercions declared in the overlay on top of it *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`PackageScope`$premiseScanLimit = 10, loaded, overlaid, reads, term},
		loaded = TypeTheoryEnvironment[File[tteFile["arith_standalone"]]];
		overlaid = TypeTheoryEnvironment[loaded, {
			TypeTheoryAxiom["LazyBoxA", TypeUniverse[1]],
			TypeTheoryAxiom["LazyBoxB", TypeUniverse[1]],
			TypeTheoryAxiom["lazyBoxA0", "LazyBoxA"],
			TypeTheoryAxiom["lazyBoxMap", TypeSpecifier[{"LazyBoxA"} -> "LazyBoxB"]],
			TypeTheoryDefinition["lazyBoxToB", Function[{Typed[x, "LazyBoxA"]}, "lazyBoxMap"[x]], "Coercion" -> True],
			TypeTheoryAxiom["lazyUseB", TypeSpecifier[{"LazyBoxB"} -> TypeUniverse[0]]]
		}];
		sym["$lazyBlockReadCount"] = 0;
		term = TypeTheoryTerm["lazyUseB"["lazyBoxA0"], overlaid];
		reads = sym["$lazyBlockReadCount"];
		{
			! FailureQ[term],
			DefinitionallyEqualQ[term, TypeTheoryTerm["lazyUseB"["lazyBoxToB"["lazyBoxA0"]], overlaid]],
			reads == 0
		}
	],
	{True, True, True},
	TestID -> "Elaboration-does-not-scan-large-lazy-archives-for-coercions-or-instances"
]

sym["closeLazyStreams"][]
DeleteDirectory[directory, DeleteContents -> True]
