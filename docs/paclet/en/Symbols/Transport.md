---
Template: Symbol
Name: Transport
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Transport
Keywords: [transport, path, path induction, substitution, HoTT, homotopy type theory, univalence, circle, family of types]
SeeAlso: [HomotopyTransport, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [HomotopyTypeTheory, CubicalTypeTheory]
---

## Usage

<code>[Transport]()[*P*, *p*, *b*]</code> carries *b*, an element of $P(x)$, along the path $p : x = y$ to an element of $P(y)$.

## Details & Options

- Use [HomotopyTransport]() in new terms. [Transport]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["HomotopyTypeTheory"]}, env[Transport] === env[HomotopyTransport]]
```

<!-- => True -->
