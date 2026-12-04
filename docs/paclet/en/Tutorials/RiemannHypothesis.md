---
Template: TechNote
Name: RiemannHypothesis
Title: 20. The Riemann Hypothesis in TypeTheory
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/RiemannHypothesis
Keywords: [Riemann Hypothesis, Lean, Mathlib, lazy environment, TTE, tte, proof checking, overlay, large library]
RelatedGuides: [TypeTheory]
RelatedTutorials: [MathlibInTypeTheory, TypeTheoryIntroduction, ThePrelude]
---

[TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheory) checks and queries large formal mathematical libraries. A single seekable `.tte` file holds the statement and definition environment of Levent Alpöge's Lean 4 claimed proof of the Riemann Hypothesis (1,484,705 declared constants, covering 1,246,092 theorem statements together with every definition, inductive type, constructor, recursor and quotient they depend on). Opening the file reads only its header, metadata, section directory, coarse two-level name index and per-block SHA-256 manifest, without decoding term graphs or materializing constant names. Every block read on demand is checked against the manifest before its terms are decoded.

This tutorial downloads the statement-only `.tte` archive once, opens it lazily with [Import]() using the `"TTE"` format, inspects `riemannHypothesis` and its Mathlib definition `RiemannHypothesis`, and proves a new theorem on top of the archive without copying or loading the rest of the library into memory.

The archive `rh-statements-a3ac13e2.tte` was saved after the kernel of TypeTheory 0.73.0, whose hash `a3ac13e2` names the file, had checked every constant of the library again: an archive is never stamped with a kernel that did not check it. A release reads a saved file without checking it again when the file belongs to the release's soundness epoch, which changes only when the kernel comes to accept less or stored records come to mean something else. This archive belongs to epoch 1, so later releases keep reading it as it is; reading it with `"Check" -> True` checks the whole library again.

## Downloading the Archive

The statement-only archive `rh-statements-a3ac13e2.tte` keeps every definition, inductive type, constructor, recursor, quotient and theorem statement in `riemannHypothesis`'s dependency cone, together with a compressed CSR dependency index, while omitting proof bodies so the file stays small enough for interactive use. Download it once into a local cache directory; a copy of another size, as a download cut short, is fetched again:

```wl
rhDirectory = FileNameJoin[{$UserBaseDirectory, "ApplicationData", "TypeTheory"}];
If[! DirectoryQ[rhDirectory], CreateDirectory[rhDirectory]];
rhFile = FileNameJoin[{rhDirectory, "rh-statements-a3ac13e2.tte"}];
rhURL = "https://www.wolframcloud.com/obj/wolframinstitute/TypeTheoryData/rh-statements-a3ac13e2.tte";
If[! FileExistsQ[rhFile] || FileByteCount[rhFile] =!= 693856376, URLDownload[rhURL, rhFile]];
FileByteCount[rhFile]
```

<!-- => 693856376 -->

## Opening the Environment Lazily

[Import]() with the `"TTE"` format opens a `.tte` archive lazily, verifying the header, metadata and SHA-256 manifest without decoding term blocks:

```wl
{openTime, rh} = AbsoluteTiming[Import[rhFile, "TTE"]];
rh
```

<!-- => TypeTheoryEnvironment summary box: 1484705 constants -->

Opening the entire 1.48-million-constant library takes a fraction of a second:

```wl
Quantity[Round[openTime, 0.001], "Seconds"]
```

<!-- => Quantity[0.185, "Seconds"] -->

## Metadata and Constant Lookup

[Length]() reads the constant count directly from the archive metadata:

```wl
Length[rh]
```

<!-- => 1484705 -->

[Information]() returns the precomputed counts by declaration kind without decoding term blocks:

```wl
Information[rh, "Kinds"]
```

<!-- => <|"InductiveType" -> 7970, "Constructor" -> 8342, "Recursor" -> 7972, "Quotient" -> 4, "Definition" -> 214231, "Axiom" -> 1246186|> -->

No theorem is among the kinds, and the summary above shows none: the archive holds statements only, so each of the development's 1,246,092 theorems is saved without its proof and is read as an axiom of its statement. The other 94 axioms are the development's own axioms and its opaque constants, which lose their values the same way. Every one of the theorems was checked with its proof before its proof was left out (see the last section).

[KeyExistsQ]() checks membership through the two-level on-disk name index:

```wl
KeyExistsQ[rh, "riemannHypothesis"]
```

<!-- => True -->

Mathlib's own statement of the hypothesis is declared in the same archive:

```wl
KeyExistsQ[rh, "RiemannHypothesis"]
```

<!-- => True -->

The Riemann zeta function is declared alongside it:

```wl
KeyExistsQ[rh, "riemannZeta"]
```

<!-- => True -->

## Inspecting the Statement of the Riemann Hypothesis

[SetTypeTheoryEnvironment]() makes the archive the default environment, so the terms below need not name it:

```wl
SetTypeTheoryEnvironment[rh]
```

<!-- => TypeTheoryEnvironment summary box: 1484705 constants -->

[TypeTheoryType]() decodes only the block holding the requested constant's type, leaving the remaining constants on disk:

```wl
TypeTheoryType["riemannHypothesis"]
```

<!-- => TypeTheoryTerm["RiemannHypothesis", rh] -->

Mathlib's `RiemannHypothesis` itself is a proposition (`TypeUniverse[0]`):

```wl
TypeTheoryType["RiemannHypothesis"]
```

<!-- => TypeTheoryTerm[TypeUniverse[0], rh] -->

And `riemannZeta` has type `Complex -> Complex`:

```wl
TypeTheoryType["riemannZeta"]
```

<!-- => TypeTheoryTerm["Complex" -> "Complex", rh] -->

## Proving `RiemannHypothesis` from the Archive's Lemmas

Extending a lazy [TypeTheoryEnvironment]() with a new declaration creates an overlay without copying or materializing the base archive. When the kernel checks the new theorem, it reads only the transitive statement cone of the constants the new proof mentions.

In Levent Alpöge's development, the top-level proof chain finishes with `UpperTheory.FinalTheorems.everyCharacter` and `allChi` (which both have type `UpperTheory.EveryCharacter`, the generalized Riemann hypothesis for all Dirichlet characters), followed by `rhOfAll`, which deduces `RiemannHypothesis` from `allChi`, and `riemannHypothesis`, whose outermost proof step is `rhOfAll`. Inspecting those lemma statements decodes only their blocks:

```wl
TypeTheoryType["allChi"]
```

<!-- => TypeTheoryTerm["UpperTheory.EveryCharacter", rh] -->

And `rhOfAll` has type `RiemannHypothesis`:

```wl
TypeTheoryType["rhOfAll"]
```

<!-- => TypeTheoryTerm["RiemannHypothesis", rh] -->

In the statement-only archive, `rhOfAll` is recorded as an axiom of `RiemannHypothesis`. Declaring `riemannHypothesisFromLemmas` on top of the archive with `rhOfAll` as its proof term checks the outermost step of `riemannHypothesis`'s real proof directly in the kernel without loading the rest of the 1.48-million-constant archive. [SetTypeTheoryEnvironment]() extends the default with it:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryTheorem["riemannHypothesisFromLemmas", "RiemannHypothesis", "rhOfAll"]
}]
```

<!-- => TypeTheoryEnvironment summary box: 1484706 constants -->

The new theorem is checked by the kernel and has type `RiemannHypothesis`:

```wl
TypeTheoryType["riemannHypothesisFromLemmas"]
```

<!-- => RiemannHypothesis -->

Inspect the constants referenced by the proof term:

```wl
Information[TypeTheoryTerm["rhOfAll"], "Constants"]
```

<!-- => {"RiemannHypothesis"} -->

[SetTypeTheoryEnvironment]() makes the prelude the default again:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 276 constants -->

## How the Archive Was Made

To inspect or build on the verified Riemann Hypothesis library, you do not need Lean, `LeanLink` or the command line: `Import[rhFile, "TTE"]` loads the archive directly in Wolfram Language using `` WolframInstitute`TypeTheory` `` alone.

Reproducing the archive from scratch starts from a public `lean4export` kernel stream (such as `solution.ndjson.zst` for the original release, with 1,065,214,335 expression DAG nodes, or `readable-solution.ndjson.zst` at [math.mit.edu/~drew/shortgrh](https://math.mit.edu/~drew/shortgrh/) for `grh-lean`). Using [LeanLink](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink)'s in-process export library (available in LeanLink development builds past 1.3.0), the entire pipeline runs inside Wolfram Language with no Lean executable, no shell commands and no external `zstd` binary:

1. **Index the `lean4export` stream and cut self-contained `.wxf` shards.** For a small export, `LeanToTypeTheory[File[exportPath], "riemannHypothesis"]` indexes and checks in one call. For a large multi-shard library, build a reusable on-disk index with `LeanExportIndex`, extract the dependency cone of `riemannHypothesis` with `LeanExportCone`, and cut each batch of ~2,000 target theorems into a `.wxf` shard file (`shards/reg-000.wxf`, a serialized Wolfram Language `Association` holding one slice's transitive dependency cone with proof terms attached only to its `"ProofsFor"` targets and earlier theorems kept as axioms via `"AxiomatizeTheorems" -> True`):

```wl
#| eval: false
Needs["Wolfram`LeanLink`"];
Needs["WolframInstitute`TypeTheory`"];

index = LeanExportIndex["solution.ndjson.zst", "tables"];
cone = LeanExportCone[index, "riemannHypothesis"];
theorems = Cases[cone, KeyValuePattern[{"Name" -> name_, "Kind" -> "theorem"}] :> name];
batch = Take[theorems, UpTo[2000]];
shard = LeanExportSlice[index, batch, "shards/reg-000.wxf",
	"AxiomatizeTheorems" -> True, "ProofsFor" -> batch];
```

2. **Check each `.wxf` shard in TypeTheory's compiled kernel.** `LeanToTypeTheory[shard]` imports the `File` returned by `LeanExportSlice` directly into TypeTheory's compiled kernel (`Method -> "Compiled"` is supplied internally whenever the native library is available) without loading Lean, verifies zero holes and zero rewrite rules, and computes the shard's structural [TypeTheorySignature]() receipt. Across all 649 shards of the original release (1,246,092 theorems), checking and fingerprinting took 86.82 CPU-hours on Linux x86-64 with a peak single-shard memory of 14.28 GiB:

```wl
#| eval: false
env = LeanToTypeTheory[shard];
Information[env, "Holes"]        (* <||> *)
Information[env, "RewriteRules"] (* {}   *)
sig = TypeTheorySignature[env];
```

3. **Stitch receipts and save the statement-only `.tte` archive.** A standalone stitcher checks that all 1,246,092 theorems are proved with zero fingerprint mismatches, zero topological order violations and only `{Classical.choice, Quot.sound, propext}` remaining as root axioms. Finally, the statement-only archive is written in `.tte` format with proof bodies omitted (661.7 MB on disk) so it opens lazily in a fraction of a second inside a standard desktop kernel. The first archive, `rh-statements-481509d2.tte`, was saved under the kernel of TypeTheory 0.65.0; when TypeTheory 0.73.0 changed its kernel, every constant was checked again under the new one, and this archive was saved from that check:

```wl
#| eval: false
Export["rh-statements-a3ac13e2.tte", env, "TTE", "IncludeProofs" -> False]
```

## Progression of Public Proofs

Since Levent Alpöge's original Lean 4 release on November 20, 2026 (15,531,759 non-blank code lines across 175,187 files; 17,374,215 lines including blanks), condensed formalizations have been published in [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead10`, November 25, 2026; verification exports at [math.mit.edu/~drew/shortgrh](https://math.mit.edu/~drew/shortgrh/)) in two editions: a "readable" edition (`grh/`, 299,902 non-blank, non-comment code lines; 477,124 lines total) and a "compact" edition (`grh-compact/`, 76,149 code lines; 112,827 lines total). Checking all three editions independently through TypeTheory's compiled kernel tracks how proof compression affects size, checking time and memory:

| Edition | Code lines (non-blank, non-comment) | Unique constants | Theorems checked | Worker CPU-hours | Peak shard RAM | `riemannHypothesis` fingerprint |
| --- | --- | --- | --- | --- | --- | --- |
| Original (`alpo.ge`, Nov 20) | 15,531,759 (175,187 files) | 1,484,705 | 1,246,092 / 1,246,092 (100%) | 86.82 | 14.28 GiB | `1130860710,790290930,425220180,1184700563` |
| `grh-lean` readable (Nov 25) | 299,902 (803 files) | 222,109 | 177,369 / 177,369 (100%) | 6.63 | 4.46 GiB | `1130860710,790290930,425220180,1184700563` |
| `grh-lean` compact (Nov 25) | 76,149 (794 files) | 209,630 | 165,578 / 165,581 (99.998%) | 5.24 | 5.04 GiB | `1130860710,790290930,425220180,1184700563` |

Across all three editions, the structural fingerprint of `riemannHypothesis`, <code>[TypeTheorySignature]()[*env*, "riemannHypothesis"]</code>, is identical bit-for-bit, confirming that every edition proves the same Mathlib statement `RiemannHypothesis`. Both the original release and the `readable` edition are verified at 100% with zero holes, zero rewrite rules, zero fingerprint mismatches and only `{Classical.choice, Quot.sound, propext}` as root axioms; compressing to `readable` cuts constant count by 6.7x, worker CPU-hours by 13.1x and peak memory by 3.2x. In the `compact` edition, 165,578 of 165,581 theorems (including `riemannHypothesis`) pass under `TypeTheory 0.65.0` in 5.24 CPU-hours, with three isolated single-theorem shards remaining under investigation.

## Verification and Trust Boundary

Every one of the 1,246,092 theorems in the exported Lean 4 development of Levent Alpöge's claimed proof (`solution.ndjson.zst`, produced with `lean4export`) type-checked in TypeTheory's compiled Calculus of Inductive Constructions kernel across 649 cones (1,484,705 unique constants fingerprinted), with no Lean code in the checking path, zero holes, zero rewrite rules, zero fingerprint mismatches and zero order violations, resting only on Lean's three standard classical axioms:

- `Classical.choice`
- `Quot.sound`
- `propext`

Because a statement-only `.tte` omits proof bodies, it marks stripped theorems as axioms while preserving the exact structural signature of every constant, as [TypeTheorySignature]() gives it, so each theorem's statement fingerprint matches the full proof-checked receipts bit-for-bit.
