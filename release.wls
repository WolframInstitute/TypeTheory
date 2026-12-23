#!/usr/bin/env wolframscript
(* Publish TypeTheory's documentation site with PacletPage, in one run: save the library environments (as
   scripts/save_environments.wls does), build the compiled kernel's library for this platform where it is missing or
   stale (as scripts/compile_kernel.wls does), build the documentation (as build_docs.wls does), build the paclet
   archive and check that it loads alone in a fresh kernel,
   deploy the paclet resource, publish the site around it with its feedback form, and check the site as
   an anonymous reader sees it:

       https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory

   Publishing needs a kernel connected as $siteAccount (see pacletpage.wl). WOLFRAM_ID /
   WOLFRAM_PASSWORD connect it explicitly; otherwise the cached login is used, and the script stops
   before building anything if that is another account. A dry run deploys nothing and runs under any
   login, or none.

       wolframscript -f release.wls [--no-cache]   build, deploy and publish
       wolframscript -f release.wls --dry-run      build and check the documentation and the archive; deploy nothing
       wolframscript -f release.wls --republish    replace the deployed release of this same version
       wolframscript -f release.wls --docs-built   publish the notebooks build_docs.wls built, building none

   --docs-built leaves the documentation to an earlier build_docs.wls, on a machine that can evaluate every page: on a
   pod, the tutorial that imports Mathlib has no Mathlib, so the Mac builds the documentation and the pod publishes it
   (scripts/release_on_pod.sh).
*)

Get[FileNameJoin[{DirectoryName[$InputFileName], "pacletpage.wl"}]]

dryRun = MemberQ[$ScriptCommandLine, "--dry-run"]

pageVersion = loadPacletPage[]
If[! dryRun, checkVersionHistory[]]

With[{id = Environment["WOLFRAM_ID"], password = Environment["WOLFRAM_PASSWORD"]},
	If[StringQ[id] && id =!= $WolframID, CloudDisconnect[]];
	If[ ! TrueQ[$CloudConnected] && (StringQ[id] || ! dryRun),
		If[StringQ[id] && StringQ[password], CloudConnect[id, password], If[StringQ[id], CloudConnect[id], CloudConnect[]]]
	]
]

Print["PacletPage ", pageVersion, If[dryRun, ", dry run", ", publishing as " <> ToString[$WolframID]]]

If[ ! dryRun && $WolframID =!= $siteAccount,
	Print["FATAL: publishing needs a kernel connected as ", $siteAccount, " (WOLFRAM_ID / WOLFRAM_PASSWORD); this one is connected as ", $WolframID, ". Nothing was built or published."];
	Exit[1]
]

saveLibraryEnvironments[]

ensureCompiledKernel[]

If[MemberQ[$ScriptCommandLine, "--docs-built"], Print["documentation: as built before, none built here"], buildDocumentation[]]

result = WolframInstitute`PacletPage`PublishPacletPage[$pacletDirectory, "TypeTheory",
	"Build" -> False,
	"VersionHistory" -> True,
	"DryRun" -> dryRun,
	"Account" -> $siteAccount,
	"ResourceOptions" -> If[MemberQ[$ScriptCommandLine, "--republish"], Append[$resourceOptions, "Republish" -> True], $resourceOptions],
	"SiteOptions" -> $siteOptions,
	"Monitor" -> True
]

If[ ! AssociationQ[result],
	Print["FATAL: PublishPacletPage failed", If[FailureQ[result], ": " <> result["Message"], ""]];
	Exit[1]
]

With[{resource = result["Resource"]},
	Print["archive: ", resource["Archive"], " (", resource["ArchiveSize"], "), loads alone: ", TrueQ[resource["Load", "OK"]]];
	Print["resource: ", resource["Resource"], If[dryRun, " (dry run: not deployed)", ""]];
	If[! TrueQ[resource["Load", "OK"]], Exit[1]]
]

If[AssociationQ[result["Site"]], Print["site: ", result["Site", "Site"]]]

If[ AssociationQ[result["Check"]],
	Print["check: ", If[TrueQ[result["Check", "OK"]], "OK", "FAILED " <> ToString[Lookup[result["Check"], "Failed", {}], InputForm]]];
	If[! TrueQ[result["Check", "OK"]], Exit[1]]
]

Print["done"]
