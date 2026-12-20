---
Template: Symbol
Name: TypeTheorySignature
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/TypeTheorySignature
Keywords: [signature, fingerprint, structural hash, statement, compare environments, statement-only, cut, sharded checking, same theorem]
SeeAlso: [TypeTheoryEnvironment, TypeTheoryTheorem, TypeTheoryAxiom, TypeTheoryAxiomClosure, TypeTheoryCheck]
RelatedGuides: [CheckingAndComputing, TypeTheory]
RelatedTutorials: [RiemannHypothesis]
---

## Usage

<code>[TypeTheorySignature]()[*env*]</code> gives the signature of the [TypeTheoryEnvironment]() *env*: its rules, its natural numbers and the structural hash of each of its constants, in the order they were declared.

<code>[TypeTheorySignature]()[*env*, *name*]</code> gives the structural hash of the constant *name* of *env*, a list of four integers.

## Details & Options

- The signature is <code><\|"Rules" -> *rules*, "NaturalNumbers" -> *numbers*, "Records" -> <\|[HoldComplete]()[*name*] -> *hash*, ...\|>\|></code>, as <code>[Information]()[*env*, "Signature"]</code> gives it.
- A theorem's hash is that of an axiom of its statement: its proof is left out. The kernel never unfolds a theorem, so its proof changes no check of what comes after it, and a theorem and an axiom of the same statement have the same hash.
- Two environments whose signatures agree, name by name and in order, state the same constants with the same rules. A development too large to check at once can be checked in environments cut from it in its order, each compared with it by its signature: a proof that checks in a cut is a proof of the development's statement.
- A statement-only file, written with <code>[Export]()[*file*, *env*, "IncludeProofs" -> [False]()]</code>, has the signature of *env*.
- The hashes are structural: they are computed from the constants' records, so they show that an environment cut by TypeTheory is the development's, not that one made elsewhere is.
- For an overloaded arithmetic function in `"NumberTheory"`, use the key from [Keys](), such as `Typed[Abs, Integers -> Integers]`. The bare symbol [Abs]() selects the original natural-number definition. The records retain distinct internal names for exact comparisons.
- *name* is held, as a declaration's name is, and may be a string or a symbol. A name *env* does not declare gives a [Failure]() tagged `"UnknownConstant"`.

## Basic Examples

The hash of a constant of the prelude:

```wl
TypeTheorySignature[$TypeTheoryEnvironment, "equalityReflexivity"]
```

<!-- => {61066689, 1778907734, 578114703, 1577668133} -->

---

The parts of a signature:

```wl
Keys[TypeTheorySignature[$TypeTheoryEnvironment]]
```

<!-- => {"Rules", "NaturalNumbers", "Records"} -->

It has a hash for each constant:

```wl
Length[TypeTheorySignature[$TypeTheoryEnvironment]["Records"]] == Length[$TypeTheoryEnvironment]
```

<!-- => True -->

## Scope

A theorem and an axiom of the same statement:

```wl
signatureTheorem = TypeTheoryEnvironment[{TypeTheoryTheorem["twoTwo", 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

```wl
signatureAxiom = TypeTheoryEnvironment[{TypeTheoryAxiom["twoTwo", 2 + 2 == 4]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

They have the same hash, as the proof of the theorem is left out:

```wl
TypeTheorySignature[signatureTheorem, "twoTwo"] === TypeTheorySignature[signatureAxiom, "twoTwo"]
```

<!-- => True -->

An axiom of another statement has another hash:

```wl
TypeTheorySignature[TypeTheoryEnvironment[{TypeTheoryAxiom["twoTwo", 2 + 3 == 5]}], "twoTwo"] === TypeTheorySignature[signatureAxiom, "twoTwo"]
```

<!-- => False -->

---

A name the environment does not declare:

```wl
TypeTheorySignature[$TypeTheoryEnvironment, "noSuchConstant"]
```

<!-- => Failure["UnknownConstant", ...] -->

## Applications

The three editions of the Riemann Hypothesis compared in the tutorial [Riemann Hypothesis](paclet:WolframInstitute/TypeTheory/tutorial/RiemannHypothesis) state the same theorem: the hash of `riemannHypothesis` is the same in each environment translated from them. In the statement-only archive the tutorial loads, it is:

```wl
#| eval: false
TypeTheorySignature[TypeTheoryEnvironment[File["rh-statements-481509d2.tte"]], "riemannHypothesis"]
```

<!-- => {1130860710, 790290930, 425220180, 1184700563} -->

## Properties & Relations

[TypeTheorySignature]() gives what [Information]() gives:

```wl
TypeTheorySignature[$TypeTheoryEnvironment] === Information[$TypeTheoryEnvironment, "Signature"]
```

<!-- => True -->

---

A statement-only file of an environment has its signature. An environment with a theorem:

```wl
signatureTwoTwo = TypeTheoryEnvironment[{TypeTheoryTheorem["twoTwo", 2 + 2 == 4, "equalityReflexivity"[4]]}]
```

<!-- => TypeTheoryEnvironment summary box: 279 constants -->

Its statement-only file, which leaves the proof out:

```wl
signatureFile = Export[FileNameJoin[{$TemporaryDirectory, "signatureStatements.tte"}], signatureTwoTwo, "IncludeProofs" -> False];
TypeTheorySignature[TypeTheoryEnvironment[File[signatureFile]]] === TypeTheorySignature[signatureTwoTwo]
```

<!-- => True -->
