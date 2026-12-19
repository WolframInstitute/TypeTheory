---
Template: Symbol
Name: IsEquivalence
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/IsEquivalence
Keywords: [equivalence, bi-invertible, inverse, HoTT, homotopy type theory, univalence, cubical type theory, contractible fibers]
SeeAlso: [IsTypeEquivalence, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [HomotopyTypeTheory, CubicalTypeTheory]
---

## Usage

<code>[IsEquivalence]()[*f*]</code> is the type of proofs that the function *f* is an equivalence: a left inverse and a right inverse, each with its path.

## Details & Options

- Use [IsTypeEquivalence]() in new terms. [IsEquivalence]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["HomotopyTypeTheory"]}, env[IsEquivalence] === env[IsTypeEquivalence]]
```

<!-- => True -->
