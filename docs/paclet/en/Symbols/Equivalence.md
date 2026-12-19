---
Template: Symbol
Name: Equivalence
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Equivalence
Keywords: [equivalence, equivalence of types, types, HoTT, homotopy type theory, univalence, cubical type theory, negation, identity]
SeeAlso: [TypeEquivalence, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [HomotopyTypeTheory, CubicalTypeTheory]
---

## Usage

<code>[Equivalence]()[*A*, *B*]</code> is the type of equivalences from *A* to *B*: a function with a proof that it is an equivalence.

## Details & Options

- Use [TypeEquivalence]() in new terms. [Equivalence]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["HomotopyTypeTheory"]}, env[Equivalence] === env[TypeEquivalence]]
```

<!-- => True -->
