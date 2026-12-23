(* ::Package:: *)

(* Tests for saved environments: Export["file.wxf", environment] writes an environment, and
   TypeTheoryEnvironment[File["file.wxf"]] reads it back without checking its declarations again.
   Run with: TestReport["TypeTheory/Tests/Checking/SavedEnvironments.wlt"] from the repository root. *)

PacletDirectoryLoad[Directory[]]

Needs["WolframInstitute`TypeTheory`"]

directory = CreateDirectory[]

savedFile[name_String] := FileNameJoin[{directory, name <> ".wxf"}]

prelude = TypeTheoryEnvironment["Prelude"]

arithmetic = Append[prelude, TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]]

savedData[name_String] := First[BinaryDeserialize[ReadByteArray[savedFile[name]], HoldComplete]]


VerificationTest[
	Export[savedFile["arithmetic"], arithmetic],
	File[savedFile["arithmetic"]],
	TestID -> "Export-writes-an-environment-to-a-WXF-file"
]

VerificationTest[
	With[{loaded = TypeTheoryEnvironment[File[savedFile["arithmetic"]]]},
		{Keys[loaded] === Keys[arithmetic], Normal[loaded] === Normal[arithmetic], Information[loaded, "NaturalNumbers"] === Information[arithmetic, "NaturalNumbers"]}
	],
	{True, True, True},
	TestID -> "A-saved-environment-reads-back-with-the-same-declarations"
]

VerificationTest[
	With[{loaded = TypeTheoryEnvironment[File[savedFile["arithmetic"]]]},
		MatchQ[TypeTheoryCheck[TypeTheoryTerm[TwoPlusTwo, loaded], TypeTheoryTerm[2 + 2 == 4, loaded]], _Success]
	],
	True,
	TestID -> "A-theorem-of-a-saved-environment-can-be-used"
]

VerificationTest[
	With[{data = savedData["arithmetic"]},
		{data["Base"]["Name"], data["Names"], data["KernelHash"] === WolframInstitute`TypeTheory`PackageScope`$kernelHash}
	],
	{"Prelude", {HoldComplete[TwoPlusTwo]}, True},
	TestID -> "A-file-holds-only-the-constants-beyond-the-library-environment-it-extends"
]

(* a row's parts, by its code: {1, f, a, 0, 0}, {2 | 3, name, domain, body, binder}, {4, name, type, value, body} and
   {5, structure, index, term, 0}, each part an earlier row, or a leaf negated *)
rowParts[row_List] := row[[Replace[First[row], {1 -> {2, 3}, 2 | 3 -> {3, 4}, 4 -> {3, 4, 5}, 5 -> {4}}]]]

VerificationTest[
	With[{data = savedData["arithmetic"]},
		{
			data["FormatVersion"],
			Developer`PackedArrayQ[data["Table"], Integer, 2],
			AllTrue[Range[Length[data["Table"]]], Function[row, AllTrue[rowParts[data["Table"][[row]]], Function[part, part < row && part != 0 && part >= -Length[data["Leaves"]]]]]]
		}
	],
	{2, True, True},
	TestID -> "Each-row-of-a-file-names-only-rows-before-it"
]

VerificationTest[
	{
		Information[TypeTheoryEnvironment[File[savedFile["arithmetic"]]], "Provenance"]["Checked"],
		Information[TypeTheoryEnvironment[File[savedFile["arithmetic"]], "Check" -> True], "Provenance"]["Checked"],
		Information[arithmetic, "Provenance"]["Checked"]
	},
	{False, True, True},
	TestID -> "Reading-a-file-is-not-checking-it-unless-asked"
]

VerificationTest[
	Export[savedFile["integers"], TypeTheoryEnvironment["Integers"]];
	With[{loaded = TypeTheoryEnvironment[File[savedFile["integers"]]], integers = TypeTheoryEnvironment["Integers"]},
		{Keys[loaded] === Keys[integers], AllTrue[Keys[integers], Function[name, loaded[name] === integers[name]]]}
	],
	{True, True},
	TestID -> "A-library-environment-saves-over-the-one-it-extends"
]

changedFile[data_Association] := With[{changed = savedFile["changed"]},
	BinaryWrite[changed, BinarySerialize[data]];
	Close[changed];
	{FailureQ[TypeTheoryEnvironment[File[changed]]], TypeTheoryEnvironment[File[changed]]["Tag"]}
]

VerificationTest[
	Module[{data = savedData["arithmetic"]},
		data["Table"] = Developer`ToPackedArray[Append[data["Table"], {1, Length[data["Table"]] + 5, 1, 0, 0}]];
		data["Depths"] = Developer`ToPackedArray[Append[data["Depths"], Max[data["Depths"]] + 1]];
		changedFile[data]
	],
	{True, "SavedEnvironmentInvalid"},
	TestID -> "A-file-whose-rows-were-changed-is-refused"
]

(* the rows are built a depth at a time, so a row must be deeper than each row it names *)
VerificationTest[
	Module[{data = savedData["arithmetic"]},
		data["Depths"] = Developer`ToPackedArray[ConstantArray[1, Length[data["Depths"]]]];
		changedFile[data]
	],
	{True, "SavedEnvironmentInvalid"},
	TestID -> "A-file-whose-depths-were-changed-is-refused"
]

VerificationTest[
	Module[{data = savedData["integers"]},
		data["Labels"] = ReplacePart[data["Labels"], First[FirstPosition[data["Labels"], HoldComplete[_], None, {1}]] -> 1];
		changedFile[data]
	],
	{True, "SavedEnvironmentInvalid"},
	TestID -> "A-file-whose-names-were-changed-is-refused"
]

(* a cubical system's row has a form of its own, which only the format of rows holds *)
VerificationTest[
	Export[savedFile["cubical"], TypeTheoryEnvironment["Cubical"]];
	With[{data = savedData["cubical"], loaded = TypeTheoryEnvironment[File[savedFile["cubical"]]]},
		{data["FormatVersion"], Count[data["Nodes"], {"c", _}] > 0, Normal[loaded] === Normal[TypeTheoryEnvironment["Cubical"]]}
	],
	{1, True, True},
	TestID -> "An-environment-with-cubical-systems-is-written-in-rows"
]

VerificationTest[
	Module[{data = savedData["cubical"]},
		data["Nodes"] = Append[data["Nodes"], {"a", WolframInstitute`TypeTheory`PackageScope`termRef[Length[data["Nodes"]] + 5], WolframInstitute`TypeTheory`PackageScope`termRef[1]}];
		changedFile[data]
	],
	{True, "SavedEnvironmentInvalid"},
	TestID -> "A-file-of-rows-whose-rows-were-changed-is-refused"
]

(* a file written from an unevaluated expression, with calls in a value and in a key: taking the data out of
   HoldComplete would make the calls, so reading the file must refuse it before *)
VerificationTest[
	Module[{carrying = savedFile["carrying"], calls = {}},
		Block[{carriedCall},
			SetAttributes[carriedCall, HoldAll];
			carriedCall[argument_] := AppendTo[calls, argument];
			BinaryWrite[carrying, BinarySerialize[Unevaluated[Association[
				"Format" -> "TypeTheoryEnvironment", "FormatVersion" -> 1, "KernelHash" -> "", "Rules" -> carriedCall[1], "Base" -> None,
				"Nodes" -> {}, "Names" -> {}, "Records" -> Association[carriedCall[2] -> 1], "NaturalNumbers" -> None, "RewriteRuleIndex" -> Association[], "Hash" -> ""
			]]]];
			Close[carrying];
			{TypeTheoryEnvironment[File[carrying]]["Tag"], calls}
		]
	],
	{"SavedEnvironmentInvalid", {}},
	TestID -> "A-file-that-carries-code-is-refused-without-running-it"
]

(* an annotation may hold a computation, as the evidence of a check, and reading it back runs nothing: not even an
   association it holds that is not made yet *)
VerificationTest[
	Module[{annotated = savedFile["annotated"], printed = {}, loaded},
		Export[annotated, Append[prelude, TypeTheoryTheorem[Annotated, 1 == 1, "equalityReflexivity"[1], "Annotation" -> <|"Check" -> HoldForm[Association[Print["evaluated while reading"]]]|>]]];
		Block[{Print = Function[Null, AppendTo[printed, {##}], HoldAll]},
			loaded = TypeTheoryEnvironment[File[annotated]]
		];
		{printed, Head[loaded], Information[TypeTheoryTerm[Annotated, loaded], "Annotation"]}
	],
	{{}, TypeTheoryEnvironment, <|"Check" -> HoldForm[Association[Print["evaluated while reading"]]]|>},
	TestID -> "A-computation-an-annotation-holds-does-not-run-when-the-file-is-read"
]

VerificationTest[
	Module[{again = Append[prelude, TypeTheoryTheorem[TwoPlusTwo, 2 + 2 == 4, "equalityReflexivity"[4]]]},
		Export[savedFile["again"], again];
		savedData["again"]["Hash"] === savedData["arithmetic"]["Hash"]
	],
	True,
	TestID -> "The-content-hash-is-the-same-for-the-same-declarations"
]

(* the data of the arithmetic file with its metadata changed, written to a file of its own *)
rewrittenFile[name_String, change_] := With[{file = savedFile[name]},
	BinaryWrite[file, BinarySerialize[change[savedData["arithmetic"]]]];
	Close[file];
	file
]

(* A file records the soundness epoch of the kernel that wrote it, and the kernel's hash for the record: a file of this
   epoch reads without a check whatever kernel of it saved the file, so an edit of a trusted source that moves no epoch
   keeps every saved file readable *)
VerificationTest[
	Module[{data = savedData["arithmetic"], loaded},
		loaded = TypeTheoryEnvironment[File[rewrittenFile["otherKernel", Function[old, Append[old, "KernelHash" -> StringRepeat["0", 64]]]]]];
		{
			data["SoundnessEpoch"],
			data["PacletSourcesHash"] === WolframInstitute`TypeTheory`PackageScope`$pacletSourcesHash,
			Keys[loaded] === Keys[arithmetic],
			Lookup[Information[loaded, "Provenance"], "Checked", False]
		}
	],
	{1, True, True, False},
	TestID -> "A-file-of-this-soundness-epoch-reads-without-a-check-whatever-kernel-of-it-saved-it"
]

(* a file saved before files recorded their epoch is of the epoch of its kernel in the list of those kernels, and one of
   a kernel the list does not know reads only with a check *)
VerificationTest[
	Module[{beforeEpochs},
		beforeEpochs = Function[{name, hash}, rewrittenFile[name, Function[old, Append[KeyDrop[old, {"SoundnessEpoch", "PacletSourcesHash"}], "KernelHash" -> hash]]]];
		{
			Head[TypeTheoryEnvironment[File[beforeEpochs["kernel481509d2", "481509d2e7106ae8ff7c4cd91c5e89cc36ed768057f5cadd9941d18adf190967"]]]],
			Head[TypeTheoryEnvironment[File[beforeEpochs["kernela3ac13e2", "a3ac13e21c0e91f9244517ecedb865790e2f074589ef384d7bce094f75b06cfc"]]]],
			TypeTheoryEnvironment[File[beforeEpochs["unknownKernel", "another kernel"]]]["Tag"],
			StringContainsQ[TypeTheoryEnvironment[File[savedFile["unknownKernel"]]]["Message"], "a kernel this one does not know"],
			Keys[TypeTheoryEnvironment[File[savedFile["unknownKernel"]], "Check" -> True]] === Keys[arithmetic]
		}
	],
	{TypeTheoryEnvironment, TypeTheoryEnvironment, "SavedByAnotherKernel", True, True},
	TestID -> "A-file-saved-before-epochs-reads-by-its-kernels-epoch-and-an-unknown-kernels-only-with-a-check"
]

(* a file of another epoch reads only with a check, and an epoch that is no count makes the file no saved environment *)
VerificationTest[
	Module[{epochFile = Function[{name, epoch}, rewrittenFile[name, Function[old, Append[old, "SoundnessEpoch" -> epoch]]]]},
		epochFile["epoch0", 0];
		epochFile["epoch2", 2];
		{
			TypeTheoryEnvironment[File[savedFile["epoch0"]]]["Tag"],
			StringContainsQ[TypeTheoryEnvironment[File[savedFile["epoch0"]]]["Message"], "soundness epoch 0"],
			TypeTheoryEnvironment[File[savedFile["epoch2"]]]["Tag"],
			Keys[TypeTheoryEnvironment[File[savedFile["epoch0"]], "Check" -> True]] === Keys[arithmetic],
			TypeTheoryEnvironment[File[epochFile["epochString", "1"]]]["Tag"],
			TypeTheoryEnvironment[File[epochFile["epochNegative", -1]]]["Tag"]
		}
	],
	{"SavedByAnotherKernel", True, "SavedByAnotherKernel", True, "SavedEnvironmentInvalid", "SavedEnvironmentInvalid"},
	TestID -> "A-file-of-another-soundness-epoch-reads-only-with-a-check"
]

(* The epoch is no signature: a file of this epoch whose declarations were forged, each theorem given the other's
   statement, fails its content hash when read without a check and its declarations when read with one *)
VerificationTest[
	Module[{forged = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem[ForgedFour, 2 + 2 == 4, "equalityReflexivity"[4]], TypeTheoryTheorem[ForgedThree, 3 == 3, "equalityReflexivity"[3]]}], data, file = savedFile["forged"]},
		Export[savedFile["forgedSource"], forged];
		data = First[BinaryDeserialize[ReadByteArray[savedFile["forgedSource"]], HoldComplete]];
		data["Records"] = Association[
			HoldComplete[ForgedFour] -> Append[data["Records"][HoldComplete[ForgedFour]], "Type" -> data["Records"][HoldComplete[ForgedThree]]["Type"]],
			HoldComplete[ForgedThree] -> Append[data["Records"][HoldComplete[ForgedThree]], "Type" -> data["Records"][HoldComplete[ForgedFour]]["Type"]]
		];
		data["KernelHash"] = StringRepeat["0", 64];
		BinaryWrite[file, BinarySerialize[data]];
		Close[file];
		{data["SoundnessEpoch"], TypeTheoryEnvironment[File[file]]["Tag"], FailureQ[TypeTheoryEnvironment[File[file], "Check" -> True]]}
	],
	{1, "SavedEnvironmentInvalid", True},
	TestID -> "A-forged-file-of-this-soundness-epoch-is-refused-and-caught-by-a-check"
]

(* The epoch and the kernels before epochs are pinned: moving the epoch is an edit a review sees *)
VerificationTest[
	{WolframInstitute`TypeTheory`PackageScope`$soundnessEpoch, WolframInstitute`TypeTheory`PackageScope`$legacyKernelHashes},
	{
		1,
		<|
			"481509d2e7106ae8ff7c4cd91c5e89cc36ed768057f5cadd9941d18adf190967" -> 1,
			"a3ac13e21c0e91f9244517ecedb865790e2f074589ef384d7bce094f75b06cfc" -> 1
		|>
	},
	TestID -> "The-soundness-epoch-and-the-kernels-before-epochs-are-pinned"
]

(* A library environment the release saved is read only by the kernel and the sources that saved it: a library changed
   under the same kernel is built again, where its old file was once read as it was *)
VerificationTest[
	Module[{paclet = CreateDirectory[], libraryFile, libraryData, readLibrary, results},
		(* made before the paclet's directory is changed: each is kept once made *)
		WolframInstitute`TypeTheory`PackageScope`$kernelHash;
		WolframInstitute`TypeTheory`PackageScope`$pacletSourcesHash;
		libraryFile = FileNameJoin[{CreateDirectory[FileNameJoin[{paclet, "Environments"}]], "Constructive.wxf"}];
		Export[libraryFile, TypeTheoryEnvironment["Constructive"]];
		libraryData = First[BinaryDeserialize[ReadByteArray[libraryFile], HoldComplete]];
		readLibrary = Function[change,
			DeleteFile[libraryFile];
			BinaryWrite[libraryFile, BinarySerialize[change[libraryData]]];
			Close[libraryFile];
			Block[{WolframInstitute`TypeTheory`PackageScope`$pacletDirectory = paclet},
				Head[WolframInstitute`TypeTheory`PackageScope`savedLibraryEnvironment["Constructive", WolframInstitute`TypeTheory`PackageScope`$emptyEnvironment]]
			]
		];
		results = {
			readLibrary[Identity],
			readLibrary[Function[data, Append[data, "PacletSourcesHash" -> StringRepeat["0", 64]]]],
			readLibrary[Function[data, KeyDrop[data, "PacletSourcesHash"]]],
			readLibrary[Function[data, Append[data, "KernelHash" -> StringRepeat["0", 64]]]]
		};
		DeleteDirectory[paclet, DeleteContents -> True];
		results
	],
	{TypeTheoryEnvironment, Symbol, Symbol, Symbol},
	TestID -> "A-saved-library-is-read-only-by-the-kernel-and-the-sources-that-saved-it"
]

(* a library whose build fails gives the failure, which is no environment to mark with the library's name *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`PackageScope`savedLibraryEnvironment},
		WolframInstitute`TypeTheory`PackageScope`savedLibraryEnvironment[___] := None;
		WolframInstitute`TypeTheory`PackageScope`libraryEnvironment["Broken", WolframInstitute`TypeTheory`PackageScope`$emptyEnvironment, Failure["BuildFailed", <||>]]
	],
	Failure["BuildFailed", <||>],
	TestID -> "A-library-whose-build-fails-gives-the-failure-unmarked"
]

(* whether a quotient is trusted is decided where the axiom closure asks, by its equations in the environment, so the
   closure is the same for an environment built, saved and read back, and read back with its declarations checked
   again: a projection registered as the quotient fails its equations and is named *)
VerificationTest[
	With[
		{
			lied = TypeTheoryEnvironment[prelude, {
				TypeTheoryDefinition[
					FirstNumber,
					Typed[Function[{Typed[m, NonNegativeIntegers], Typed[n, NonNegativeIntegers]}, m], TypeSpecifier[{NonNegativeIntegers, NonNegativeIntegers} -> NonNegativeIntegers]]
				],
				TypeTheoryNaturalNumbers[NonNegativeIntegers, "zero", "successor", <|"Quotient" -> FirstNumber|>]
			}]
		},
		Export[savedFile["lied"], lied];
		Map[
			Function[environment, TypeTheoryAxiomClosure[TypeTheoryTerm[Typed["equalityReflexivity"[FirstNumber[2, 3]], FirstNumber[2, 3] == 0], environment]]],
			{lied, TypeTheoryEnvironment[File[savedFile["lied"]]], TypeTheoryEnvironment[File[savedFile["lied"]], "Check" -> True]}
		]
	],
	ConstantArray[<|FirstNumber -> "Registration"|>, 3],
	TestID -> "A-trusted-quotient-is-named-alike-before-and-after-saving"
]

(* A file records the content hash of the base it was saved over, and is read without a check only over a base with the
   same declarations: a change in the base, here the recorded hash made another, refuses it, and a check reads it *)
VerificationTest[
	Module[{over = TypeTheoryEnvironment["Prelude", {TypeTheoryDefinition[BaseCheckNumber, Typed[2, NonNegativeIntegers]]}], data, changed = savedFile["changedBase"]},
		Export[savedFile["overPrelude"], over];
		data = savedData["overPrelude"];
		data["Base"] = Append[data["Base"], "Hash" -> StringRepeat["0", 64]];
		BinaryWrite[changed, BinarySerialize[data]];
		Close[changed];
		{
			Head[TypeTheoryEnvironment[File[savedFile["overPrelude"]]]],
			data["Base"]["Name"],
			TypeTheoryEnvironment[File[changed]]["Tag"],
			Head[TypeTheoryEnvironment[File[changed], "Check" -> True]]
		}
	],
	{TypeTheoryEnvironment, "Prelude", "SavedEnvironmentBaseChanged", TypeTheoryEnvironment},
	TestID -> "A-file-over-a-base-whose-declarations-changed-reads-only-with-a-check"
]

(* An environment read from a file keeps the file's table, and so does one extended from it: saving it writes the
   table again and makes rows only of the records added. Its content hash, made from the records' hashes, is that of the
   same declarations built without a file, and the file it writes reads back with them. *)
VerificationTest[
	Module[{read = TypeTheoryEnvironment[File[savedFile["arithmetic"]]], extended, built},
		extended = TypeTheoryEnvironment[read, {TypeTheoryTheorem[ThreePlusThree, 3 + 3 == 6, "equalityReflexivity"[6]]}];
		built = TypeTheoryEnvironment[arithmetic, {TypeTheoryTheorem[ThreePlusThree, 3 + 3 == 6, "equalityReflexivity"[6]]}];
		Export[savedFile["extended"], extended];
		Export[savedFile["built"], built];
		{
			AssociationQ[First[read]["SavedTable"]],
			AssociationQ[First[extended]["SavedTable"]],
			savedData["extended"]["Hash"] === savedData["built"]["Hash"],
			Keys[TypeTheoryEnvironment[File[savedFile["extended"]]]] === Keys[built]
		}
	],
	{True, True, True, True},
	TestID -> "An-environment-read-and-extended-is-written-from-its-table-with-the-hash-of-one-built"
]

(* A record changed in the store after it was read from a file is not the record its kept table holds, and a table
   changed in the store no longer gives the records' hashes: either way the environment is not written *)
VerificationTest[
	Module[{changedRecord = TypeTheoryEnvironment[File[savedFile["arithmetic"]]], changedTable = TypeTheoryEnvironment[File[savedFile["arithmetic"]]]},
		With[{store = First[changedRecord], name = Last[First[changedRecord]["Names"]]},
			store["Records"] = Append[store["Records"], name -> Append[store["Records"][name], "Value" -> store["Records"][name]["Type"]]]
		];
		With[{store = First[changedTable]},
			store["SavedTable"] = Append[store["SavedTable"], "Leaves" -> ReplacePart[store["SavedTable"]["Leaves"], 1 -> WolframInstitute`TypeTheory`PackageScope`naturalLiteral[12345]]]
		];
		{Export[savedFile["changedRecord"], changedRecord]["Tag"], Export[savedFile["changedTable"], changedTable]["Tag"]}
	],
	{"SavedTableChanged", "SavedTableChanged"},
	TestID -> "A-record-or-a-kept-table-changed-after-reading-is-not-written"
]

(* A file whose records do not give the content hash it records is refused, and read with a check *)
VerificationTest[
	Module[{data = savedData["arithmetic"], other = savedFile["otherHash"]},
		data["Hash"] = StringRepeat["0", 64];
		BinaryWrite[other, BinarySerialize[data]];
		Close[other];
		{TypeTheoryEnvironment[File[other]]["Tag"], Keys[TypeTheoryEnvironment[File[other], "Check" -> True]] === Keys[arithmetic]}
	],
	{"SavedEnvironmentInvalid", True},
	TestID -> "A-file-whose-records-do-not-give-its-hash-reads-only-with-a-check"
]

DeleteDirectory[directory, DeleteContents -> True]

(* The kernel hash is of the trusted sources alone, the trust boundary listed once: every file of Checking is among them,
   nothing of the library, the proofs or elaboration, so a changed library lemma or tactic keeps saved environments
   readable, and the hash is the one made from those files *)
VerificationTest[
	With[{trusted = WolframInstitute`TypeTheory`PackageScope`$trustedSources, kernel = FileNameJoin[{Directory[], "TypeTheory", "Kernel"}]},
		{
			Complement[Map[StringJoin["Checking/", FileNameTake[#]] &, FileNames["*.wl", FileNameJoin[{kernel, "Checking"}]]], trusted],
			Select[trusted, StringStartsQ[#, "Library/" | "Proofs/" | "Elaboration/"] &],
			AllTrue[trusted, FileExistsQ[FileNameJoin[Prepend[StringSplit[#, "/"], kernel]]] &],
			WolframInstitute`TypeTheory`PackageScope`$kernelHash ===
				WolframInstitute`TypeTheory`PackageScope`kernelSourcesHash["format 2", Map[{#, FileHash[FileNameJoin[Prepend[StringSplit[#, "/"], kernel]], "SHA256", All, "HexString"]} &, trusted]]
		}
	],
	{{}, {}, True, True},
	TestID -> "The-kernel-hash-is-of-the-trusted-sources-alone-every-file-of-Checking-among-them"
]

(* The hash that names the kernel which saved a file is of bytes, the version and a line for each source file, so every
   engine gives the same string for the same sources, where the hash of an expression is each engine's own: the value
   for a fixed input is pinned, whatever order the files are given in, and it is the SHA-256 of the text written out. *)
VerificationTest[
	{
		WolframInstitute`TypeTheory`PackageScope`kernelSourcesHash["1.2.3", {{"C.wl", "aa11"}, {"A/b.wl", "00ff"}}],
		WolframInstitute`TypeTheory`PackageScope`kernelSourcesHash["1.2.3", {{"A/b.wl", "00ff"}, {"C.wl", "aa11"}}],
		Hash[ByteArray[ToCharacterCode["1.2.3\n00ff A/b.wl\naa11 C.wl", "UTF-8"]], "SHA256", "HexString"],
		StringMatchQ[WolframInstitute`TypeTheory`PackageScope`$kernelHash, Repeated[HexadecimalCharacter, {64}]]
	},
	{
		"bba502f332594f612197512b36f7413d8db656c2c2704ee6b8a0869ab447ec4c",
		"bba502f332594f612197512b36f7413d8db656c2c2704ee6b8a0869ab447ec4c",
		"bba502f332594f612197512b36f7413d8db656c2c2704ee6b8a0869ab447ec4c",
		True
	},
	TestID -> "The-hash-of-the-kernels-sources-is-of-bytes-the-same-on-every-engine"
]

(* the archive carries every library environment the release saves (pacletpage.wl), each an asset of the paclet:
   one left out is built from its declarations in every session, as the machine reals were from 0.40.0 to 0.47.0 *)
VerificationTest[
	Module[{pacletInfo = Get[FileNameJoin[{Directory[], "TypeTheory", "PacletInfo.wl"}]], saved},
		saved = First[StringCases[ReadString[FileNameJoin[{Directory[], "pacletpage.wl"}]], "$libraryEnvironmentNames = " ~~ list : ("{" ~~ Shortest[__] ~~ "}") :> ToExpression[list]]];
		{
			Sort[Map[First, Catenate[Cases[First[pacletInfo]["Extensions"], {"Asset", ___, "Root" -> "Environments", ___, "Assets" -> assets_, ___} :> assets]]]],
			Sort[saved]
		}
	],
	{
		Sort[{"Constructive", "Prelude", "Integers", "Rationals", "Machine", "MachineReals", "HomotopyTypeTheory", "Cubical", "Wolfram23", "ZFC", "NumberTheory", "HigherOrderLogic"}],
		Sort[{"Constructive", "Prelude", "Integers", "Rationals", "Machine", "MachineReals", "HomotopyTypeTheory", "Cubical", "Wolfram23", "ZFC", "NumberTheory", "HigherOrderLogic"}]
	},
	TestID -> "Every-library-environment-the-release-saves-is-an-asset-of-the-paclet"
]

(* The compiled checker erases binder names. The signature must preserve them and reflect a
   change to one leaf at every ancestor, including a subtree shared by two children. *)
VerificationTest[
	Module[{
		records, original, changed, renamed, packed = WolframInstitute`TypeTheory`PackageScope`signatureFingerprints,
		ordinary = WolframInstitute`TypeTheory`PackageScope`recordFingerprints
	},
		records = Function[{number, binder}, Module[{leaf, fixed, shared, abstraction, product, local, projected},
			leaf = WolframInstitute`TypeTheory`PackageScope`naturalLiteral[number];
			fixed = WolframInstitute`TypeTheory`PackageScope`universeSort[0];
			shared = WolframInstitute`TypeTheory`PackageScope`application[fixed, leaf];
			abstraction = WolframInstitute`TypeTheory`PackageScope`lambdaAbstraction[binder, fixed, shared, "Explicit"];
			product = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType[HoldComplete[y], shared, abstraction, "Implicit"];
			local = WolframInstitute`TypeTheory`PackageScope`localDefinition[HoldComplete[z], shared, abstraction, product];
			projected = WolframInstitute`TypeTheory`PackageScope`projection[HoldComplete[structure], 1, local];
			AssociationThread[Range[6], Map[Function[type, <|"Kind" -> "Axiom", "Type" -> type|>],
				{leaf, shared, abstraction, product, local, projected}]]
		]];
		original = records[7, HoldComplete[x]];
		changed = records[8, HoldComplete[x]];
		renamed = records[7, HoldComplete[w]];
		{
			AllTrue[{original, changed, renamed}, Function[set, packed[set] === ordinary[set]]],
			MapThread[UnsameQ, {Values[packed[original]], Values[packed[changed]]}],
			MapThread[UnsameQ, {Values[packed[original]], Values[packed[renamed]]}]
		}
	],
	{True, {True, True, True, True, True, True}, {False, False, True, True, True, True}},
	TestID -> "Packed-signatures-preserve-binder-labels-and-propagate-a-leaf-change-through-every-row-kind"
]

(* Iterative nodeRow: a term deeper than $RecursionLimit (1,600 nested applications) and a DAG with shared composite
   subterms (application[x, x] nested 12 times = 4,096 tree leaves, 24 distinct DAG nodes) save, fingerprint, and
   reload without hitting $RecursionLimit or duplicating shared rows. *)
VerificationTest[
	Module[
		{
			base, oneRecord, app = WolframInstitute`TypeTheory`PackageScope`application,
			cref = WolframInstitute`TypeTheory`PackageScope`constantReference,
			addRecs = WolframInstitute`TypeTheory`PackageScope`addConstantRecords,
			fRef, aRef, gRef, deepTerm, dagTerm, deepEnv, dir, file, raw, reloaded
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
		dir = CreateDirectory[];
		file = FileNameJoin[{dir, "deep.wxf"}];
		Export[file, deepEnv];
		raw = First[BinaryDeserialize[ReadByteArray[file], HoldComplete]];
		reloaded = TypeTheoryEnvironment[File[file]];
		DeleteDirectory[dir, DeleteContents -> True];
		{
			Head[reloaded],
			Max[raw["Depths"]],
			(* 1 + 1600 + 24 + type rows <= 1650, proving DAG sharing is preserved (naive tree would be > 8000 rows) *)
			Length[raw["Table"]] < 1650,
			First[reloaded]["Records"][HoldComplete["deep"]]["Value"] === deepTerm,
			First[reloaded]["Records"][HoldComplete["dag"]]["Value"] === dagTerm,
			Information[reloaded, "Signature"] === Information[deepEnv, "Signature"]
		}
	],
	{TypeTheoryEnvironment, 1600, True, True, True, True},
	TestID -> "Deep-terms-and-shared-DAG-subterms-save-and-reload-without-hitting-RecursionLimit"
]

(* Cross-record pointer duplication between a constructor (original pointers) and its kernel-generated
   recursor (rebuilt pointers): a 35-deep (2^35-leaf) shared-DAG parameterized inductive type must
   compute Signature, export/reload .wxf and .tte with identical content hashes,
   and encode unseeded CompiledKernel environmentInput without exponential SameQ fallback. *)
VerificationTest[
	Block[{WolframInstitute`TypeTheory`PackageScope`$hashConsMode = "Adaptive"},
	(* a test of hash-consing itself, in the mode it is for, whatever TYPETHEORY_HASHCONS a run sets *)
	Module[
		{
			base, u1, app, depFn, cref, bv, pairRef, buildDiamond, indType, f1, f2, ctorType,
			env, sig, dir, wxfFile, tteFile, rawWxf, envWxf, envTte, envInput, inp
		},
		base = TypeTheoryEnvironment[TypeTheoryEnvironment[], {
			TypeTheoryAxiom["PairType", TypeSpecifier[{TypeUniverse[1], TypeUniverse[1]} -> TypeUniverse[1]]]
		}];
		u1 = WolframInstitute`TypeTheory`PackageScope`universeSort[1];
		app = WolframInstitute`TypeTheory`PackageScope`application;
		depFn = WolframInstitute`TypeTheory`PackageScope`dependentFunctionType;
		cref = WolframInstitute`TypeTheory`PackageScope`constantReference;
		bv = WolframInstitute`TypeTheory`PackageScope`boundVariable;
		pairRef = cref[HoldComplete["PairType"], {}];
		buildDiamond = Nest[Construct[app, Construct[app, pairRef, #], #] &, #1, #2] &;
		indType = Construct[depFn, HoldComplete[A], u1, u1, "Explicit"];
		f1 = buildDiamond[bv[0], 35];
		f2 = buildDiamond[bv[1], 35];
		ctorType = Construct[depFn, HoldComplete[A], u1,
			Construct[depFn, HoldComplete[x1], f1,
				Construct[depFn, HoldComplete[x2], f2,
					Construct[app, cref[HoldComplete["CrossRecDiamond"], {}], bv[2]],
					"Explicit"
				],
				"Explicit"
			],
			"Explicit"
		];
		env = Block[{WolframInstitute`TypeTheory`PackageScope`$deferKernelChecks = True},
			WolframInstitute`TypeTheory`PackageScope`declareInductiveType[
				base, HoldComplete["CrossRecDiamond"], {}, 1, indType,
				{HoldComplete["CrossRecDiamondMake"] -> ctorType}
			]
		];
		dir = CreateDirectory[];
		wxfFile = FileNameJoin[{dir, "cross.wxf"}];
		tteFile = FileNameJoin[{dir, "cross.tte"}];
		envInput = WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`environmentInput;
		{sig, inp} = TimeConstrained[
			{
				Information[env, "Signature"],
				envInput[env, 0, 0, 1]
			},
			10,
			{$Failed, $Failed}
		];
		TimeConstrained[
			Export[wxfFile, env];
			Export[tteFile, env],
			10,
			$Failed
		];
		rawWxf = First[BinaryDeserialize[ReadByteArray[wxfFile], HoldComplete]];
		envWxf = TypeTheoryEnvironment[File[wxfFile]];
		envTte = TypeTheoryEnvironment[File[tteFile]];
		With[
			{
				result = {
					AssociationQ[sig] && KeyExistsQ[sig["Records"], HoldComplete[InductiveRecursor["CrossRecDiamond"]]],
					AssociationQ[inp] && Length[inp["Nodes"]] < 1000,
					Length[rawWxf["Table"]] < 1000,
					Information[envWxf, "Hash"] === Information[env, "Hash"],
					Information[envTte, "Hash"] === Information[env, "Hash"],
					Information[envTte, "Signature"] === sig
				}
			},
			DeleteDirectory[dir, DeleteContents -> True];
			result
		]
	]],
	{True, True, True, True, True, True},
	TestID -> "Cross-record-constructor-and-recursor-shared-DAG-encodes-without-SameQ-explosion"
]

(* the tactics a theorem keeps are saved with it: a .wxf and a whole .tte read them back, and a .tte of the statements
   alone leaves them out with the proofs, its theorems axioms *)
VerificationTest[
	Module[{dir = CreateDirectory[], theorems, result},
		theorems = TypeTheoryEnvironment[prelude, {TypeTheoryTheorem["zeroRight", TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], {"Introduce"[n], "Ring"}]]}];
		result = {
			TypeTheoryEnvironment[File[First[Export[FileNameJoin[{dir, "theorems.wxf"}], theorems]]]]["zeroRight"]["Tactics"],
			Import[Export[FileNameJoin[{dir, "theorems.tte"}], theorems], "TTE"]["zeroRight"]["Tactics"],
			Head[Import[Export[FileNameJoin[{dir, "statements.tte"}], theorems, "IncludeProofs" -> False], "TTE"]["zeroRight"]]
		};
		DeleteDirectory[dir, DeleteContents -> True];
		result
	],
	{{TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Ring"]}, {TypeTheoryTactic["Introduce", n], TypeTheoryTactic["Ring"]}, TypeTheoryAxiom},
	TestID -> "A-theorems-tactics-are-saved-with-it-and-left-out-with-its-proof"
]

(* a saved theorem's tactics are TypeTheoryTactic objects named by an atomic string or Automatic, or nothing: a file
   whose "Tactics" holds anything else, a tactic named by a symbol or by a compound String[...] among them, which
   would evaluate as it is read, is refused, a .wxf and a .tte alike. A tactic holds its arguments completely, Evaluate
   too, so reading a theorem's tactics evaluates nothing. *)
savedSideEffects = 0
savedSideEffect := (savedSideEffects++; 0)

VerificationTest[
	With[
		{
			wxfRecordQ = Symbol["WolframInstitute`TypeTheory`Checking`SavedEnvironments`Private`recordQ"],
			tteRecordQ = Symbol["WolframInstitute`TypeTheory`Checking`LazyEnvironments`Private`tteRecordMetaQ"]
		},
		{
			Function[recordQ, {
				recordQ[<|"Kind" -> "Theorem", "Tactics" -> HoldComplete[{TypeTheoryTactic["Ring"], TypeTheoryTactic[Automatic]}]|>, 10],
				recordQ[<|"Kind" -> "Theorem", "Tactics" -> HoldComplete[{Print[1]}]|>, 10],
				recordQ[<|"Kind" -> "Theorem", "Tactics" -> HoldComplete[{TypeTheoryTactic[savedSideEffect]}]|>, 10],
				recordQ[<|"Kind" -> "Theorem", "Tactics" -> HoldComplete[{TypeTheoryTactic[String[savedSideEffect]]}]|>, 10]
			}] /@ {wxfRecordQ, tteRecordQ},
			ReleaseHold[HoldComplete[{TypeTheoryTactic["Exact", Evaluate[savedSideEffect]]}]] === {TypeTheoryTactic["Exact", Evaluate[savedSideEffect]]},
			savedSideEffects
		}
	],
	{{{True, False, False, False}, {True, False, False, False}}, True, 0},
	TestID -> "A-saved-theorems-tactics-are-tactics-or-the-file-is-refused"
]

(* A custom tactic leaves only built-in steps in a saved theorem. With the function gone, both formats give those steps
   back with their arguments held, and the steps prove the statement again. *)
VerificationTest[
	Module[{dir = CreateDirectory[], reflexive, environment, files, results, statement = HoldComplete[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n]]},
		reflexive[proof_] := Replace[First[proof["Goals"]], {
			HoldPattern[TypeTheoryTerm[RightTee[_, Equal[left_, _]], goalEnvironment_]] :> TypeTheoryTerm["equalityReflexivity"[left], goalEnvironment],
			_ :> Failure["EquationExpected", <||>]
		}];
		environment = Append[prelude, TypeTheoryTheorem["operatorZeroRight", TypeTheoryProof[ForAll[{Typed[n, NonNegativeIntegers]}, n + 0 == n], prelude, {"Introduce"[n], TypeTheoryTactic[reflexive]}]]];
		files = Map[Function[name, FileNameJoin[{dir, name}]], {"operator.wxf", "operator.tte"}];
		Map[Function[file, Export[file, environment]], files];
		ClearAll[reflexive];
		results = Block[{n = 8},
			Map[
				Function[file, With[{loaded = TypeTheoryEnvironment[File[file]]},
					With[{steps = loaded["operatorZeroRight"]["Tactics"]},
						{
							Map[Function[step, step["Name"]], steps],
							First[steps]["Arguments"],
							steps === environment["operatorZeroRight"]["Tactics"],
							Replace[statement, HoldComplete[held_] :> TypeTheoryProof[held, loaded, steps]["Goals"]],
							Head[TypeTheoryCheck[loaded]]
						}
					]
				]],
				files
			]
		];
		DeleteDirectory[dir, DeleteContents -> True];
		results
	],
	ConstantArray[{{"Introduce", "Exact"}, HoldComplete[n], True, {}, Success}, 2],
	TestID -> "A-theorem-proved-by-a-custom-tactic-replays-from-a-saved-file-without-the-function"
]
