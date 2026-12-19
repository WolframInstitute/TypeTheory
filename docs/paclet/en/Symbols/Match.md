---
Template: Symbol
Name: Match
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Match
Keywords: [Wolfram Language, pattern matching, Match, monad, list monad, nondeterminism, list of results, Condition, MatchQ, ReplaceList, rules, Orderless, sequence patterns, prelude]
SeeAlso: [MatchResults, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheWolframLanguage, PatternsAndRewriting]
---

## Usage

<code>[Match]()[*A*]</code> is the type of the matches with results in *A*: the list of their results, none, one, or several in the order they are tried.

## Details & Options

- Use [MatchResults]() in new terms. [Match]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["Prelude"]}, env[Match] === env[MatchResults]]
```

<!-- => True -->
