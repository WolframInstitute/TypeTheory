---
Template: Symbol
Name: Option
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Option
Keywords: [option, optional value, maybe, partial function, lookup, default value, prelude, inductive type]
SeeAlso: [OptionType, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude]
---

## Usage

<code>[Option]()[*α*]</code> is the type of optional values of *α*: none, or some element of *α*.

## Details & Options

- Use [OptionType]() in new terms. [Option]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["Prelude"]}, env[Option] === env[OptionType]]
```

<!-- => True -->
