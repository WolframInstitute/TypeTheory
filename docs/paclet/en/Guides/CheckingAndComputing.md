---
Template: Guide
Name: CheckingAndComputing
Title: Checking and Computing
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/CheckingAndComputing
Description: Types, checking, axiom closures, formalizing Wolfram Language functions, and computing with terms
RelatedGuides: [TypeTheory, TermsAndEnvironments, Proofs, Prelude, IntegersAndRationals, HomotopyAndCubicalTypeTheory]
---

## Abstract

Types, checking, axiom closures, formalizing Wolfram Language functions, and computing with terms.

## Functions

### Checking and computing

- [TypeTheoryType]() — the type of a term
- [TypeTheoryCheck]() — a term checked against a type, or a whole environment checked again
- [TypeTheoryAxiomClosure]() — the axioms a term rests on
- [TypeTheorySignature]() — the signature of an environment, each constant's structural hash, a theorem's as an axiom of its statement: environments that state the same constants have the same one
- [TypeTheoryProofTree]() — the natural-deduction derivation of a proof of propositional logic, drawn
- [TypeTheoryFormalize]() — the declarations that make a Wolfram Language function a constant: a definition where its definitions translate, an axiom it computes otherwise
- [Expressions]() — the expressions of the Wolfram Language, written as they are, as `a + b c`, `Unevaluated[e]` keeping one from computing, with [Atoms](), `"atom"`, [Construct](), [ExpressionArguments]() and [ExpressionEvaluate](), all in the prelude, where [Replace](), [ReplaceList](), [ReplaceAll]() and [ReplaceRepeated]() rewrite with rules translated to matches
- [Strings]() — the strings, each literal one where a string is expected, with signatures for the string functions; [FromStringLiteral]() the value of a type written by a string, of the class `"IsString"`
- `"emptySequence"` and `"sequencePrepend"` — the sequences of elements of different types, `Sequence[a, b]`, of the type `Sequence[A, B]`: the arguments a Wolfram Language function is applied to
- `A...` — the sequences of any number of elements of `A`, written held as the Wolfram Language holds them, `Unevaluated[a, b, ...]`, and shown in brackets, `[a, b, ...]`, with [Prepend]() and `Unevaluated @@ l`: the arguments of an expression, which [Construct]() takes
- [MatchResults]() — the matches, lists of results, with [MatchValue]() one result, [MatchSum]() alternatives in order, [MatchBind]() parts in turn, [MatchPart]() a part of an expression and [MatchFirst]() the result the Wolfram Language applies
- [DefinitionallyEqualQ]() — whether two terms are equal by computation
- [WeakHeadNormalForm]() — a term reduced until its head can no longer reduce
- [NormalForm]() — a term reduced in every part, under its binders too: its value
- [TypeTheoryExpression]() — the expression of the Wolfram Language a term is written as, and of a normal form the value the kernel computes: a number, a list, a [Function]()
