# AGENTS.md

Guidance for any AI agent or automated contributor working in this repository. It is plain Markdown,
not specific to one tool.

## What this repo is

`WolframInstitute/TypeTheory` is a proof engine for the Calculus of Inductive Constructions
written in Wolfram Language. A native library compiled from Wolfram Language can check whole
environments. Kernel code lives in `TypeTheory/Kernel/<Area>/<File>.wl`,
tests in `TypeTheory/Tests/<Area>/<File>.wlt` (the same layout), design notes in `docs/notes/`, the
design document in `docs/research/`, and the documentation pages in `docs/paclet/en/`.
[README.md](README.md) is the overview.

The paclet has one public context, `` WolframInstitute`TypeTheory` ``, through StructuredPackageFormat: the
umbrella file `TypeTheory/Kernel/TypeTheory.wl` calls `PackageInitialize`, and each feature file declares
`PackageExported` and `PackageScoped` symbols. Scoped symbols live in
`` WolframInstitute`TypeTheory`PackageScope` ``; tests refer to them by their full names.

## Rules

- Follow [GUIDE.md](GUIDE.md), the Wolfram Language style guide shared with PureMath: complete English
  words in names, tabs, no trailing `;` on definitions, `Failure` objects instead of messages, no
  `Return`, no `Part`, usage messages for every function.
- **The kernel is the trust boundary.** [`$trustedSources`](TypeTheory/Kernel/Checking/SavedEnvironments.wl)
  lists the sources that decide what is accepted, including the compiled checker and the code for saved
  and lazy environments. Add any new source that decides acceptance to that list. A change to a trusted
  source needs a test that a forged proof or declaration is still rejected. Elaboration and tactics are
  untrusted. The kernel checks the terms they produce.
- A saved environment records the kernel hash and soundness epoch. The epoch governs compatibility
  for replay-free loading, with a hash lookup for pre-epoch files. Bundled libraries also require the
  paclet source hash to match. Use `TypeTheoryCheck[env]` to replay the declarations.
- **Terms must stay held.** Surface terms are built from built-in symbols that evaluate (`ForAll`,
  `Equal`, `Plus`); never let one evaluate. Functions that take surface terms have `Hold*` attributes,
  and names are kept as `HoldComplete[name]`. A pattern such as `TypeTheoryProof[_Association]` must not
  start a proof; `statementQ` in `Proofs/ProofStates.wl` guards against it.
- Kernel functions report failure with `kernelFailure`, a tagged `Throw` that `catchKernelFailure` turns
  into a `Failure` at each exported function.
- An environment is a handle to a store, a symbol whose DownValues hold the constants. Stores are never
  mutated after they are built; code that builds environments in steps runs inside `withStoreCleanup`,
  which removes the stores of the steps in between.
- This paclet does not depend on Lean or LeanLink, and no symbol here is named after Lean. A Lean bridge
  belongs in LeanLink.

## Documentation

Every exported symbol has a page in `docs/paclet/en/Symbols/`, written to
[docs/paclet/en/DOC_GUIDE.md](docs/paclet/en/DOC_GUIDE.md). A new exported symbol gets its page, and a
change in behavior updates the examples it touches. `wolframscript -f build_docs.wls` evaluates every page; read the
outputs back and compare them with the `<!-- => ... -->` hints, which nothing checks automatically. A whole build takes
over 4 GB; where memory is short, `--chunk i/n` builds every n-th page in a kernel near 1 GB, and a whole build after
the chunks finds their pages in the cache (the header of `build_docs.wls` has the loop).
`release.wls` publishes the site and the paclet resource as wolframinstitute.

[CHANGELOG.md](CHANGELOG.md) gathers the changes by ISO week, newest first. A release adds what it changes
to its week's entry, under Added, Changed, Fixed, Performance or Documentation, as a summary of the feature
and not a line per commit, and extends the entry's range of released versions; the first release of a week opens
the entry.

## Testing

```bash
wolframscript -f scripts/run_tests.wls                                   # every file
wolframscript -f scripts/run_tests.wls TypeTheory/Tests/Proofs/ProofStates.wlt
```

Use Wolfram Language 15.0 or later. Run from the repository root. The runner loads the checkout
before any test calls `Needs` and enables notebook boxes for formatting tests. For the full suite,
install [the compiler paclet](README.md#loading). Record the provider name and version when reporting
formalization results because the two providers can report the same version and give different readings.

A test builds the environments it needs, usually from `TypeTheoryEnvironment["Prelude"]`.
Environments are immutable. A test that sets the default environment does it inside `Block[{$TypeTheoryEnvironment}, ...]`,
since the files share one kernel, so files do not depend on one another.

### Writing Wolfram context names in Markdown

A context name ends in a backtick, which closes a single-backtick code span early. Any code span whose
content contains a backtick uses double-backtick delimiters with a space inside each end:
``` `` WolframInstitute`TypeTheory` `` ```. This applies to every Markdown an agent writes, including
commit messages and prompts.
