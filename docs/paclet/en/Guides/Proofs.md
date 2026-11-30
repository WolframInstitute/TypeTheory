---
Template: Guide
Name: Proofs
Title: Proofs
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/Proofs
Description: Proofs built with tactics, and the superfunctions that decide propositions, find the assumptions they are missing and their consequences, and analyze termination
RelatedGuides: [TypeTheory, TermsAndEnvironments, CheckingAndComputing, Prelude, IntegersAndRationals, HomotopyAndCubicalTypeTheory]
---

## Abstract

Proofs built with tactics, and the superfunctions that decide propositions, find the assumptions they are missing and their consequences, and analyze termination.

## Functions

### Proofs

- [TypeTheoryProof]() — a proof in progress, with its open goals
- [TypeTheoryTactic]() — a tactic: `"Introduce"`, `"Exact"`, `"Apply"`, `"Reflexivity"`, `"Induction"`, `"Cases"`, `"Generalize"`, `"Constructor"`, `"Assumption"`, `"Hole"`, `"Rewrite"`, `"Change"`, `"RewriteRepeated"`, `"Decide"`, `"Ring"`, `"Classical"`, the Wolfram oracles `"FindInstance"`, `"Witness"`, `"Counterexample"`, `"PolynomialReduce"`, `"LinearArithmetic"`, `"NonlinearArithmetic"`, `"FindEquationalProof"` and `"SumOfSquares"`, and [Automatic](), which tries a portfolio of them in turn
- [TypeTheoryDetermine]() — determines whether a proposition is `"Proved"`, `"Refuted"`, `"Independent"` or `"Undetermined"`, with kernel-checked proofs, counterexamples or independence models, and optional [LLMFunction]() assistance
- [TypeTheoryAssumptions]() — discovers ranked, sensible, non-vacuous and non-trivial missing assumptions that turn an unprovable proposition into a kernel-checked theorem, or close the open goals of a [TypeTheoryProof]()
- [TypeTheoryConsequences]() — derives ranked, sensible, non-trivial consequences of an assumed proposition, each kernel-checked and verified to genuinely use the hypothesis, short-circuiting to [False]() on inconsistent propositions
- [TypeTheoryTermination]() — analyzes termination, conditional termination and non-termination of formalized Wolfram Language functions, loops and rewrite rules with kernel-checked certificates
