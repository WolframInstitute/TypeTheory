---
Template: TechNote
Name: MathlibInTypeTheory
Title: 19. Mathlib in TypeTheory
Context: WolframInstitute`TypeTheory`
ContextPath: [Wolfram`LeanLink`]
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/MathlibInTypeTheory
Keywords: [Mathlib, Lean, LeanLink, TTE, lazy environment, import, export, natural numbers, divisibility, notation, tactics, induction, proof checking]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TypeTheoryIntroduction, ThePrelude, RiemannHypothesis]
---

[Mathlib](https://github.com/leanprover-community/mathlib4) is the mathematical library of [Lean 4](https://lean-lang.org/). A local copy of its statement archive opens directly in TypeTheory and needs only the TypeTheory paclet. [LeanLink](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink) also imports selected constants from a live Lean environment. TypeTheory rechecks the imported proofs, and LeanLink can send proofs written in TypeTheory back to Lean’s kernel.

## Opening Full Mathlib Lazily

The [Mathlib v4.36.0 statement archive](https://www.wolframcloud.com/obj/wolframinstitute/TypeTheoryData/mathlib-v4.36.0-statements-52d5bc3f.tte) holds 626,995 declarations and a dependency index in a 240 MiB file. Download it to a local cache directory. A file of a different size is fetched again.

```wl
mathlibDirectory = FileNameJoin[{$UserBaseDirectory, "ApplicationData", "TypeTheory"}];
If[! DirectoryQ[mathlibDirectory], CreateDirectory[mathlibDirectory]];
mathlibFile = FileNameJoin[{mathlibDirectory, "mathlib-v4.36.0-statements-52d5bc3f.tte"}];
mathlibURL = "https://www.wolframcloud.com/obj/wolframinstitute/TypeTheoryData/mathlib-v4.36.0-statements-52d5bc3f.tte";
If[! FileExistsQ[mathlibFile] || FileByteCount[mathlibFile] =!= 251682450, URLDownload[mathlibURL, mathlibFile]];
FileByteCount[mathlibFile]
```

<!-- => 251682450 -->

[Import]() with the `"TTE"` format opens the archive lazily. It reads the header, metadata and SHA-256 manifest, then verifies each block when it reads it.

```wl
{openTime, fullMathlib} = AbsoluteTiming[Import[mathlibFile, "TTE"]];
fullMathlib
```

<!-- => TypeTheoryEnvironment summary box: 626995 constants -->

The measured time is for opening the local file. It excludes the download.

```wl
Quantity[Round[openTime, 0.001], "Seconds"]
```

<!-- => Quantity[..., "Seconds"] -->

[Information]() reads the precomputed declaration counts directly from the archive metadata. The archive stores theorem statements as axioms and retains the bodies of definitions.

```wl
Information[fullMathlib, "Kinds"]
```

<!-- => <|"InductiveType" -> 6840, "Constructor" -> 9587, "Recursor" -> 6958, "Definition" -> 78626, "Axiom" -> 524980, "Quotient" -> 4|> -->

[KeyExistsQ]() checks whether a constant is declared through the archive’s on-disk name index.

```wl
KeyExistsQ[fullMathlib, #] & /@ {"Nat.sq_sub_sq", "Real.sqrt_nonneg", "Nat.gcd"}
```

<!-- => {True, True, True} -->

The archive registers Lean’s natural number operations for literal computation. [WeakHeadNormalForm]() computes the greatest common divisor directly in the lazy environment.

```wl
WeakHeadNormalForm[TypeTheoryTerm["Nat.gcd"[1071, 462], fullMathlib]]
```

<!-- => 21 -->

## Importing from a Live Lean Environment

The remaining examples use LeanLink and a Mathlib checkout with compiled modules. Set `mathlibDir` to your checkout. The default below is `~/src/mathlib4`.

```wl
mathlibDir = FileNameJoin[{$HomeDirectory, "src", "mathlib4"}];
mathlibReady = DirectoryQ[FileNameJoin[{mathlibDir, ".lake", "build"}]]
```

<!-- => True (when Mathlib is built) -->

`Mathlib.Data.Nat.Init` holds the first facts Mathlib proves about the natural numbers, before its algebra. [LeanImport](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#ref/LeanImport) loads it, with every module it imports:

```wl
lean = If[mathlibReady, LeanImport["ProjectDir" -> mathlibDir, "Imports" -> {"Mathlib.Data.Nat.Init"}], <||>]
```

<!-- => LeanEnvironment summary box: 99788 constants -->

This is one of its theorems, as Lean writes it:

```wl
lean["Nat.sq_sub_sq"]["TypeForm"]
```

<!-- => "∀ (a b : ℕ), a ^ 2 - b ^ 2 = (a + b) * (a - b)" -->

## Importing Theorems

[LeanToTypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#ref/LeanToTypeTheory) imports selected constants and their dependencies with their proofs. TypeTheory checks each declaration in dependency order. This example imports theorems about natural numbers and the definition of greatest common divisor.

```wl
mathlib = LeanToTypeTheory[lean, {"Nat.sq_sub_sq", "Nat.dvd_add_self_right", "Nat.dvd_add", "Nat.dvd_mul_left", "Nat.gcd"}]
```

<!-- => TypeTheoryEnvironment summary box: 387 constants -->

What it holds, by kind:

```wl
Information[mathlib, "Kinds"]
```

<!-- => <|"InductiveType" -> 31, "Constructor" -> 35, "Recursor" -> 31, "Definition" -> 175, "Theorem" -> 114, "Axiom" -> 1|> -->

The theorems rest on one axiom, propositional extensionality, which Lean assumes too:

```wl
Information[mathlib, "Axioms"]
```

<!-- => {"propext"} -->

[SetTypeTheoryEnvironment]() makes it the default environment, so the terms and proofs below need not name it:

```wl
SetTypeTheoryEnvironment[mathlib]
```

<!-- => TypeTheoryEnvironment summary box: 387 constants -->

A constant keeps its Lean name, as a string. The statement of `Nat.sq_sub_sq`, as TypeTheory has checked it:

```wl
TypeTheoryType["Nat.sq_sub_sq"]
```

<!-- => ∀_a∶Nat ∀_b∶Nat a^2 - b^2 == (a + b) (a - b) -->

## Notation

LeanLink shows a term imported from Lean in the Wolfram Language's notation while [`$LeanNotation`](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#ref/$LeanNotation) is [True](), as it is unless set otherwise. Underneath, a term is a constant applied to its explicit arguments, and to an implicit one only where elaboration could not find it again. Lean's `a + b` is `HAdd.hAdd` applied to two implicit types, an implicit result type, an instance that says how to add, and `a` and `b`. Elaboration finds the types again from `a` and `b`, but not the instance, since the import does not declare Lean's instances as instances of the environment, so without the notation `a + b` shows as `HAdd.hAdd[a, b, self → instHAdd[inst → instAddNat]]`, with the instance as a named argument:

```wl
$LeanNotation = False;
TypeTheoryType["Nat.sq_sub_sq"]
```

<!-- => ∀_a∶Nat ∀_b∶Nat Eq[HSub.hSub[HPow.hPow[a, OfNat.ofNat[2, self → instOfNatNat[2]], self → instHPow[inst → instPowNat[...]]], ...], HMul.hMul[...]] -->

The notation covers Lean's arithmetic, orders and logic. A definition of [MakeBoxes]() gives another operator its notation, here divisibility, with `___` for the instance after the operator's explicit arguments; the notation holds wherever a term shows, as in this theorem:

```wl
$LeanNotation = True;
MakeBoxes["Dvd.dvd"[a_, b_, ___], form_] := MakeBoxes[a \[VerticalBar] b, form];
TypeTheoryType["Nat.dvd_add_self_right"]
```

<!-- => ∀_{m ∶ Nat} ∀_{n ∶ Nat} (m | n + m ⧦ m | n) -->

## Computing

A theorem applies to arguments like a function. Applied to 7 and 3, `Nat.sq_sub_sq` proves an equation of numbers:

```wl
TypeTheoryType["Nat.sq_sub_sq"[7, 3]]
```

<!-- => 7^2 - 3^2 == (7 + 3) (7 - 3) -->

Both sides compute to 40, so the same proof proves $40 = 40$:

```wl
TypeTheoryCheck[TypeTheoryTerm["Nat.sq_sub_sq"[7, 3]], TypeTheoryTerm["Eq"[40, 40]]]
```

<!-- => Success["TypeChecked", ...] -->

The import registers Lean's natural numbers as those of the environment, with the operations Lean's kernel computes on literals, so TypeTheory's kernel computes them too, with the Wolfram Language's integers. Here is Lean's greatest common divisor of Euclid's example:

```wl
WeakHeadNormalForm[TypeTheoryTerm["Nat.gcd"[1071, 462]]]
```

<!-- => 21 -->

## Proving with Mathlib's Theorems

A statement that uses Lean's notation needs Lean's elaborator to find its instances, so it is written in Lean and imported. [LeanImportString](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#ref/LeanImportString) compiles a list of sources joined with newlines, here an import and two statements, the second about a function defined by recursion:

```wl
statements = "def DividesShift : Prop := ∀ a b : ℕ, a ∣ b → a ∣ b + a ∧ a ∣ b + 2 * a

def double : ℕ → ℕ
  | 0 => 0
  | n + 1 => double n + 2

def DoubleIsTwice : Prop := ∀ n : ℕ, double n = 2 * n";
stated = If[mathlibReady, LeanImportString[{"import Mathlib.Data.Nat.Init", statements}, "ProjectDir" -> mathlibDir], <||>]
```

<!-- => LeanEnvironment summary box: 3 constants -->

With the option `"Environment"`, [LeanToTypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#ref/LeanToTypeTheory) adds them, and `congrArg` for later, to the environment of Mathlib's theorems, which becomes the default:

```wl
SetTypeTheoryEnvironment[LeanToTypeTheory[stated, {"DividesShift", "DoubleIsTwice", "congrArg"}, "Environment" -> mathlib]]
```

<!-- => TypeTheoryEnvironment summary box: 392 constants -->

`DividesShift` is a definition, and [TypeTheoryTactic]() `"Introduce"` unfolds it to find what to introduce. `"Apply"` with `And.intro` splits the conjunction into two goals:

```wl
proof = TypeTheoryProof["DividesShift", {
    "Introduce"[a, b, h],
    "Apply"["And.intro"]
}]
```

<!-- => Proof, 2 goals: a ∶ Nat, b ∶ Nat, h ∶ a | b ⊢ a | b + a; a ∶ Nat, b ∶ Nat, h ∶ a | b ⊢ a | b + 2 a -->

The first goal is `Nat.dvd_add_self_right` read from right to left, which `Iff.mpr` does. Its numbers are implicit, and unification finds them in the goal:

```wl
proof = TypeTheoryTactic["Exact", "Iff.mpr"["Nat.dvd_add_self_right", h]][proof]
```

<!-- => Proof, 1 goal: a ∶ Nat, b ∶ Nat, h ∶ a | b ⊢ a | b + 2 a -->

A number that divides two numbers divides their sum, by `Nat.dvd_add`, and $a$ divides $2 a$ by `Nat.dvd_mul_left`:

```wl
proof = TypeTheoryTactic["Exact", "Nat.dvd_add"[h, "Nat.dvd_mul_left"[a, 2]]][proof]
```

<!-- => Proof complete -->

## Induction

`"Induction"` splits on a variable of Lean's natural numbers as on the prelude's, with the recursor TypeTheory generated for them:

```wl
induction = TypeTheoryProof["DoubleIsTwice", {
    "Introduce"[n],
    "Induction"[n]
}]
```

<!-- => Proof, 2 goals: case Nat.zero ⊢ double[0] == 2 0; case Nat.succ ⊢ ∀_n∶Nat double[n] == 2 n ⇒ double[n + 1] == 2 (n + 1) -->

Both sides of the first goal compute to 0. In the second, `double[k + 1]` computes to `double[k] + 2` and $2 (k + 1)$ to $2 k + 2$, and adding 2 is applying the successor twice, so `congrArg` applies it twice to the induction hypothesis:

```wl
induction = TypeTheoryProof["DoubleIsTwice", {
    "Introduce"[n],
    "Induction"[n],
    "Reflexivity",
    "Introduce"[k, ih],
    "Exact"["congrArg"["Nat.succ", "congrArg"["Nat.succ", ih]]]
}]
```

<!-- => Proof complete -->

## Back to Lean

The finished proofs are declared as theorems, under names of TypeTheory's own, in the default environment:

```wl
proved = TypeTheoryEnvironment[{TypeTheoryTheorem[DividesShiftProof, proof], TypeTheoryTheorem[DoubleIsTwiceProof, induction]}]
```

<!-- => TypeTheoryEnvironment summary box: 394 constants -->

The theorem proved by induction:

```wl
proved[DoubleIsTwiceProof]
```

<!-- => theorem DoubleIsTwiceProof : DoubleIsTwice -->

LeanLink's [TypeTheoryToLean](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#ref/TypeTheoryToLean) writes them as Lean source, with every argument explicit. The constants that came from Lean keep their names, and the theorems are declared under the namespace `TypeTheory`:

```wl
source = TypeTheoryToLean[proved, {DividesShiftProof, DoubleIsTwiceProof}]
```

<!-- => "-- Generated by LeanLink's TypeTheoryToLean: TypeTheory declarations, for Lean's kernel to check.\n\ntheorem TypeTheory.DividesShiftProof : @DividesShift :=\n  (@fun (a : @Nat) (b : @Nat) (h : ...) => ...)\n\ntheorem TypeTheory.DoubleIsTwiceProof : @DoubleIsTwice :=\n  ..." -->

Lean compiles the source after the statements, and its kernel checks the proofs, independently of TypeTheory's:

```wl
checked = If[mathlibReady, LeanImportString[{"import Mathlib.Data.Nat.Init", statements, source}, "ProjectDir" -> mathlibDir], <||>]
```

<!-- => LeanEnvironment summary box: 5 constants -->

In Lean, the theorem has the statement it had in TypeTheory:

```wl
checked["TypeTheory.DoubleIsTwiceProof"]["TypeForm"]
```

<!-- => "DoubleIsTwice" -->

The prelude is the default again with [SetTypeTheoryEnvironment]():

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 276 constants -->

## Full Mathlib Verification and How the Archive Was Made

The verification used Mathlib v4.36.0 (commit `fc4f59e`) with Lean v4.36.0. TypeTheory checked 524,579 of 524,582 theorems across 365 shards on Linux x86-64. The run fingerprinted 662,117 distinct constants, with zero fingerprint mismatches between shard receipts. Kernel checking took 11.47 CPU-hours, and peak memory for a single shard was 3.14 GiB.

The checked shards contained no holes or rewrite rules. Their four remaining root axioms were `Classical.choice`, `Quot.sound`, `propext`, and one quarantined Batteries helper. The batch run quarantined a ProofWidgets proof whose unfolded term is over 2.6 million levels deep and two Batteries character proofs that hit the 8,000-call reduction guard.

The build started with a `lean4export` stream from LeanLink’s `InstallMathlib[]` installation. Each shard carried proofs for its target theorems and their prerequisite declarations in dependency order. TypeTheory checked the target proofs and recorded their structural fingerprints with [TypeTheorySignature](). A separate packing pass streamed the declarations into the statement archive with proof bodies omitted and dependency information retained. The archive was written with TypeTheory kernel hash `52d5bc3f` and belongs to soundness epoch 1.

LeanLink’s tutorial [Checking Mathlib with TypeTheory](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink#tutorial/CheckingMathlib) steps through a smaller verification.
