---
Template: Symbol
Name: FromString
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/FromString
Keywords: [string literal, from string, IsString, fromString, OfNat, instance, class, default instance, strings, expressions, atoms, prelude]
SeeAlso: [FromStringLiteral, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [TheWolframLanguage, Elaboration, InstancesAndCoercions]
---

## Usage

<code>[FromString]()[*s*]</code> is the value of the type expected whose string is *s*: a string, an expression or an atom.

## Details & Options

- Use [FromStringLiteral]() in new terms. [FromString]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["Prelude"]}, env[FromString] === env[FromStringLiteral]]
```

<!-- => True -->
