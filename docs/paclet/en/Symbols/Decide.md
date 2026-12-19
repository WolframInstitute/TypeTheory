---
Template: Symbol
Name: Decide
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/ref/Decide
Keywords: [decide, decision, Boolean, computation, instance, prelude, decidable proposition, decideSoundness, if then else]
SeeAlso: [DecideProposition, TypeTheoryEnvironment, TypeTheoryType]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ThePrelude, InstancesAndCoercions]
---

## Usage

<code>[Decide]()[*p*]</code> gives the Boolean of the decision of the proposition *p*: `"true"` if it decides *p* true, `"false"` if it decides *p* false.

## Details & Options

- Use [DecideProposition]() in new terms. [Decide]() remains available for existing notebooks and saved declarations.
- [Keys]() lists the original key. Looking up either spelling gives the same declaration.

## Basic Examples

Compare the two names in the same environment.

```wl
With[{env = TypeTheoryEnvironment["Prelude"]}, env[Decide] === env[DecideProposition]]
```

<!-- => True -->
