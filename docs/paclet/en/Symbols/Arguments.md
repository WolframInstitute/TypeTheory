---
Template: Symbol
Name: Arguments
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Arguments
Keywords: [Wolfram Language, expressions, arguments, sequence, Head, Construct, Apply, Length, Reverse, Map, pattern matching, Match, prelude]
SeeAlso: [ExpressionArguments, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheWolframLanguage, PatternsAndRewriting]
---

## Usage

<code>[Arguments]()[*e*]</code> is the sequence of the arguments of the expression *e*, the empty sequence for an atom.

## Details & Options

- Use [ExpressionArguments]() in new terms. [Arguments]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["Prelude"]}, env[Arguments] === env[ExpressionArguments]]
```

<!-- => True -->
