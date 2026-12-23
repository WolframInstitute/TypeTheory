(* ::Package:: *)

(* pacletpage.wl - what build_docs.wls and release.wls share: loading PacletPage
   (WolframInstitute/PacletPage) and the options TypeTheory is built and published with, kept
   in one place so the two scripts cannot drift apart. *)

$repoDirectory = DirectoryName[$InputFileName]

$pacletDirectory = FileNameJoin[{$repoDirectory, "TypeTheory"}]

$docsDirectory = FileNameJoin[{$repoDirectory, "docs", "paclet", "en"}]

(* The documentation site, and the paclet resource it is built around, belong to this account.
   PacletPage refuses to publish from a kernel connected as any other, and never connects by itself. *)

$siteAccount = "wolframinstitute@wolframinstitute.org"

(* the PacletPage the site is built with, exactly this version: each PacletPage release installs itself on this machine,
   and loading the newest would change the version in the middle of a build *)
$pacletPageVersion = "0.4.0"

$pacletPageResource = "https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/PacletPage"


(* The library environments, saved where the paclet reads them from: built here from this checkout, so that the
   files name this checkout's kernel and the archive carries them. TypeTheoryEnvironment is named in full: this
   file is read before TypeTheory is loaded. *)

$libraryEnvironmentNames = {"Constructive", "Prelude", "Integers", "Rationals", "Machine", "MachineReals", "HomotopyTypeTheory", "Cubical", "Wolfram23", "ZFC", "NumberTheory", "HigherOrderLogic"}

saveLibraryEnvironments[] := Module[{directory = FileNameJoin[{$pacletDirectory, "Environments"}]},
	(* the files saved before go first, before the paclet loads: a library environment is read from its saved file
	   wherever that file's kernel hash is this kernel's, so a library whose source changed under the same kernel was
	   saved again from its old file, as 0.66.0's NumberTheory was, without Binomial *)
	If[DirectoryQ[directory], Scan[DeleteFile, FileNames["*.wxf", directory]]];
	PacletDirectoryLoad[$pacletDirectory];
	Needs["WolframInstitute`TypeTheory`"];
	If[! DirectoryQ[directory], CreateDirectory[directory]];
	Scan[
		Function[name, With[{file = Export[FileNameJoin[{directory, name <> ".wxf"}], WolframInstitute`TypeTheory`TypeTheoryEnvironment[name]]},
			If[! MatchQ[file, File[_String]], Print["FATAL: ", name, " was not saved: ", file]; Exit[1]];
			Print[name, ": ", Round[FileByteCount[First[file]] / 1024.], " KB"]
		]],
		$libraryEnvironmentNames
	]
]

(* The compiled kernel's library for this platform, engine and version, built from this checkout unless the paclet has
   one whose hash is the program's, so that the archive carries it; on other platforms TypeTheoryCheck uses the kernel
   written in Wolfram Language. Building takes about five minutes and six gigabytes of memory. *)

ensureCompiledKernel[] := (
	PacletDirectoryLoad[$pacletDirectory];
	Needs["WolframInstitute`TypeTheory`"];
	If[ WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ[],
		Print["compiled kernel: up to date"],
		With[{library = WolframInstitute`TypeTheory`PackageScope`compileKernelLibrary[]},
			If[! MatchQ[library, File[_String]], Print["FATAL: the compiled kernel was not built: ", library]; Exit[1]];
			Print["compiled kernel: ", FileNameTake[First[library]]]
		]
	]
)

(* PacletPage $pacletPageVersion, loaded from its own directory, so that a newer one installed meanwhile is not
   loaded instead; or the newest of a checkout named by PACLETPAGE_DIR, whatever its version. Nothing is installed: a
   missing PacletPage stops the script with the line that installs the current release. *)

loadPacletPage[] := Module[{directory = Environment["PACLETPAGE_DIR"], paclet},
	If[ StringQ[directory],
		If[! DirectoryQ[directory], Print["FATAL: PACLETPAGE_DIR is not a directory: ", directory]; Exit[1]];
		PacletDirectoryLoad[directory];
		paclet = SelectFirst[PacletFind["WolframInstitute/PacletPage"], Function[item, ExpandFileName[item["Location"]] === ExpandFileName[directory]], None];
		If[paclet === None, Print["FATAL: no PacletPage at ", directory]; Exit[1]],
		paclet = First[PacletFind[{"WolframInstitute/PacletPage", $pacletPageVersion}], None];
		If[ paclet === None,
			Print["FATAL: PacletPage ", $pacletPageVersion, " is needed; this machine has ", Replace[Through[PacletFind["WolframInstitute/PacletPage"]["Version"]], {} -> "none"], ". Install it with"];
			Print["    PacletInstall[ResourceObject[\"", $pacletPageResource, "\"]]"];
			Print["or set PACLETPAGE_DIR to a PacletPage checkout."];
			Exit[1]
		]
	];
	$loadedPacletPage = paclet["Location"];
	Get[FileNameJoin[{$loadedPacletPage, "Kernel", "PacletPage.wl"}]];
	paclet["Version"]
]

(* The original 0.4.0 landing page showed authoring controls on versioned resources.
   Until the next pin use PACLETPAGE_DIR at PacletPage commit 17da52296144676d9de21e2de8ff9615c1a1770d. *)
checkVersionHistory[] := With[{
	page = FileNameJoin[{$loadedPacletPage, "Assets", "Web", "page.html"}],
	script = FileNameJoin[{$loadedPacletPage, "Assets", "Web", "site.js"}]
},
	If[ ! MemberQ[Options[WolframInstitute`PacletPage`PublishPacletPage], "VersionHistory" -> _] ||
		($pacletPageVersion === "0.4.0" && ! TrueQ[
			FileHash[page, "SHA256", "HexString"] === "925763e64c7d7ad4ab9927ca1c4b3a9522d0a5f33261117dcba8cd1b60a1f40b" &&
			FileHash[script, "SHA256", "HexString"] === "94e39805fd4f2db877c797fc030ffc44f66008b3acf4c4976fa6b52927ce9489"
		]),
		Print["FATAL: version history requires the corrected PacletPage landing page. Set PACLETPAGE_DIR to the checkout at 17da5229."];
		Exit[1]
	]
]

(* as many parallel kernels as PACLETPAGE_PARALLEL says when it is set, a small count on a machine other builds share;
   after a complete build, the notebooks of pages whose markdown is gone are pruned, as an earlier build left 162 of them,
   387 MB, one of them 358 MB, for the archive and the site to carry; the build cache does not count the
   paclet version, so a version bump alone rebuilds no page *)
$buildOptions = {
	"Source" -> $docsDirectory,
	"Prune" -> True,
	"CacheVersion" -> False,
	"Parallel" -> Replace[Environment["PACLETPAGE_PARALLEL"], {count_String /; StringMatchQ[count, DigitCharacter ..] && FromDigits[count] > 0 :> FromDigits[count], _ -> Automatic}]
}

(* The tutorial Mathlib in TypeTheory runs LeanLink: the checkout next to this one when there is one,
   as LeanLink's scripts run this checkout, and otherwise LeanLink as installed. A git worktree is not next to it: its
   .git file names the main checkout's .git, beside which LeanLink's checkout is. An installed LeanLink older than
   TypeTheory refuses Mathlib's natural numbers, as the 0.53.0 build from a worktree did. *)

$mainCheckoutDirectory = Replace[
	Quiet[ReadString[FileNameJoin[{$repoDirectory, ".git"}]]],
	{text_String /; StringStartsQ[text, "gitdir: "] :> FileNameDrop[StringTrim[StringDrop[text, 8]], -3], _ :> $repoDirectory}
]

$leanLinkDirectory = FileNameJoin[{ParentDirectory[$mainCheckoutDirectory], "LeanLink", "LeanLink"}]

loadLeanLink[] := If[DirectoryQ[$leanLinkDirectory], PacletDirectoryLoad[$leanLinkDirectory]]

(* A build is good when every page converted and no section reads a name that only an earlier section
   gave a value. PacletPage keeps such a page out of its cache, so every build reports it until it is fixed. *)

checkBuild[result_] := Module[{unevaluated},
	If[! AssociationQ[result], Print["FATAL: BuildPacletDocumentation gave ", Short[result, 2]]; Exit[1]];
	Print["pages: ", Length[result["Notebooks"]], " (", Length[result["Evaluated"]], " evaluated, ", Length[result["Cached"]], " cached)   definition: ", result["Definition"]];
	If[ result["Failed"] =!= {},
		Print["FAILED: ", result["Failed"]];
		Exit[1]
	];
	unevaluated = Lookup[result, "Unevaluated", <||>];
	If[ Length[unevaluated] > 0,
		KeyValueMap[
			Function[{file, reports}, Print["UNEVALUATED ", FileNameTake[file], ": ", StringRiffle[Function[report, report["Heading"] <> " reads " <> StringRiffle[ToString /@ report["Symbols"], ", "]] /@ reports, "; "]]],
			unevaluated
		];
		Exit[1]
	]
]

(* The function is named in full: this file is read before PacletPage is loaded. *)

(* A whole build evaluates every page in parallel kernels and takes over 4 GB. On a machine short of memory, --chunk i/n
   builds every n-th page from the i-th alone, in this kernel: eight chunks, each in a kernel of its own, stay near 1 GB
   each, and the whole build that follows finds their pages in the cache. The tutorial that runs LeanLink over Mathlib
   takes 3 GB by itself: it is in no chunk, and the whole build evaluates it alone. A chunk prunes nothing. *)
$heavyPages = {"MathlibInTypeTheory.md"}

chunkOption[] := Replace[SequenceCases[$ScriptCommandLine, {"--chunk", chunk_String} :> chunk, 1], {
	{chunk_} /; StringMatchQ[chunk, DigitCharacter .. ~~ "/" ~~ DigitCharacter ..] :> chunkFiles @@ (FromDigits /@ StringSplit[chunk, "/"]),
	{chunk_} :> (Print["FATAL: --chunk takes i/n, the i-th of n chunks, not ", chunk]; Exit[1]),
	_ -> None
}]

chunkFiles[index_Integer, count_Integer] := With[
	{pages = Select[Sort[FileNames["*.md", $docsDirectory, Infinity]], Function[file, ! MemberQ[$heavyPages, FileNameTake[file]]]]},
	If[ ! (1 <= index <= count <= Length[pages]),
		Print["FATAL: chunk ", index, " of ", count, " is none of ", Length[pages], " pages"];
		Exit[1]
	];
	Take[pages, {index, -1, count}]
]

(* the notebooks show terms as a front end does, with the types of constants on mouseover, in this kernel and the ones
   it starts; the options of a chunk come first, since the first of two settings of an option is the one taken. The
   paclet's directory is loaded before LeanLink's, as release.wls has it after saving the library environments:
   PacletPage keys every page on the directories loaded, in their order, and a release finds the pages a build of
   build_docs.wls evaluated only where the two loaded the same. *)
buildDocumentation[] := (
	SetEnvironment["TYPETHEORY_NOTEBOOK_BOXES" -> "True"];
	PacletDirectoryLoad[$pacletDirectory];
	loadLeanLink[];
	checkBuild[WolframInstitute`PacletPage`BuildPacletDocumentation[
		$pacletDirectory,
		Sequence @@ Replace[chunkOption[], {None -> {}, files_List :> {"Files" -> files, "Parallel" -> 1}}],
		Sequence @@ $buildOptions,
		Sequence @@ If[MemberQ[$ScriptCommandLine, "--no-cache"], {"UseCache" -> False}, {}]
	]]
)

(* the archive also as wolframinstitute/Paclets/WolframInstitute__TypeTheory-<version>.paclet, and the latest as
   Paclets/WolframInstitute__TypeTheory.paclet: URLs that name the paclet, which the pages' install code uses, beside the
   resource's own Resources/<id>/download/<version>/PacletArchive.paclet; as PureMath publishes its archive *)
$resourceOptions = {"Archive" -> "Paclets"}

(* Feedback sent through the site's form is readable by the site's owner, by signed-in
   wolframinstitute.org accounts, and by the readers listed. The site shows the paclet's version
   under its name, and PacletPage's footer. *)
$siteOptions = {
	"FeedbackOptions" -> {"Domains" -> {"wolframinstitute.org"}, "Readers" -> {"nikm@wolfram.com"}},
	"VersionLabel" -> True,
	"Footer" -> True,
	(* the symbols on the right; their A-Z index is PacletPage's default, off until a reader turns it on with its button *)
	"SymbolsRail" -> True
}
