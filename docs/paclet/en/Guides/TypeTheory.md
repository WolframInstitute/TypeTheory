---
Template: Guide
Name: TypeTheory
Title: TypeTheory Proof Engine
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/TypeTheory
Description: A proof engine for the Calculus of Inductive Constructions, written in the Wolfram Language with its own symbols.
Keywords: [type theory, dependent types, Calculus of Inductive Constructions, proof assistant, proof checking, kernel, inductive types, tactics, classical logic, Booleans, decidability, lists, instances, type classes, coercions]
RelatedTutorials: [TypeTheoryIntroduction, ThePrelude, Elaboration, InstancesAndCoercions, ProgramsAndProofs, TheIntegers, TheRationals, TheWolframLanguage, PatternsAndRewriting, WolframLanguageTheorems, AutomatedAnalysisAndDiscovery, DeterminingFermatsLittleTheorem, Foundations, Paradoxes, Quantities, HomotopyTypeTheory, CubicalTypeTheory, ZermeloFraenkelSetTheory, MathlibInTypeTheory, RiemannHypothesis, Wolfram23Universality, NumberTheory, InfiniteObjects, CompilerCorrectness, LogicsInsideTypeTheory, RulesOfInference, MathematicsAcrossFoundations, IntroductionToQuotients, TensorKernels]
Links: ["[LeanLink, whose LeanToTypeTheory and TypeTheoryToLean exchange proofs with Lean](https://www.wolframcloud.com/obj/wolframinstitute/LeanLink)"]
RelatedGuides: [TermsAndEnvironments, CheckingAndComputing, Proofs, Prelude, IntegersAndRationals, HomotopyAndCubicalTypeTheory]
---

## Abstract

<code>WolframInstitute\`TypeTheory\`</code> is a proof engine for the Calculus of Inductive Constructions, written in the Wolfram Language. Its terms are ordinary expressions built from the language's own symbols - [Function](), [Typed](), [ForAll](), [Implies](), [Equal](), [Plus]() - held in a [TypeTheoryTerm](). Declarations are constructors, such as [TypeTheoryTheorem]() and [TypeTheoryInductiveType](), that a [TypeTheoryEnvironment]() checks with a small kernel; terms, proofs and declarations that name no environment are in the default environment, the prelude of classical logic, equality, the natural numbers, the Booleans, decisions, quotients, pairs, sums, options and lists, unless [SetTypeTheoryEnvironment]() sets another; the integers are a quotient in an environment of their own. [True](), [And]() and the other connectives are propositions or Booleans, as their types decide, and elaboration fills in instances and inserts coercions. The rules the kernel checks by are a value, [TypeTheoryRules](): the HoTT environment follows Martin-Löf type theory, without Prop, with univalence and the circle, the cubical environment follows cubical type theory, where univalence computes, and rules with quantities erase variables or use them at most once, as affine type theories do. [TypeTheoryProof]() and [TypeTheoryTactic]() build proofs step by step, and nothing a tactic does is trusted: the kernel checks the finished proof.

## Functions

### [Terms and Environments](paclet:WolframInstitute/TypeTheory/guide/TermsAndEnvironments)

### [Checking and Computing](paclet:WolframInstitute/TypeTheory/guide/CheckingAndComputing)

### [Proofs](paclet:WolframInstitute/TypeTheory/guide/Proofs)

### [The Prelude](paclet:WolframInstitute/TypeTheory/guide/Prelude)

### [Integers, Rationals and Machine Integers](paclet:WolframInstitute/TypeTheory/guide/IntegersAndRationals)

### [Homotopy and Cubical Type Theory](paclet:WolframInstitute/TypeTheory/guide/HomotopyAndCubicalTypeTheory)
