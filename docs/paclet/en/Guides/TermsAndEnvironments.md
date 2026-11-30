---
Template: Guide
Name: TermsAndEnvironments
Title: Terms and Environments
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/TermsAndEnvironments
Description: Terms of the type theory, environments of declared constants, and the declarations that extend them
RelatedGuides: [TypeTheory, CheckingAndComputing, Proofs, Prelude, IntegersAndRationals, HomotopyAndCubicalTypeTheory]
---

## Abstract

Terms of the type theory, environments of declared constants, and the declarations that extend them.

## Functions

### Terms

- [TypeTheoryTerm]() — a term of the type theory, held, in the environment its constants come from
- [TypedImplicit]() — an implicit binder, whose argument is found from the others
- [TypeUniverse]() — a universe: <code>[TypeUniverse]()[0]</code> is Prop, <code>[TypeUniverse]()[1]</code> is Type
- [ImpredicativeMaximum]() — the universe level of a function type into a universe
- [InductiveRecursor]() — the recursor of an inductive type, generated with it

### Environments and declarations

- [TypeTheoryEnvironment]() — an environment of declared constants: the prelude extended with declarations, the constructive environment without its axioms, or one built from none
- [SetTypeTheoryEnvironment]() — makes an environment the default, [$TypeTheoryEnvironment](), of the terms, proofs and declarations that name none
- <code>[TTE](paclet:WolframInstitute/TypeTheory/ref/format/TTE)</code> — the file format of environments, one seekable file read lazily and checked block by block: <code>[Import]()[*file*, "TTE"]</code> and <code>[Export]()["*file*.tte", *env*]</code>
- [TypeTheoryAxiom]() — declares an axiom
- [TypeTheoryDefinition]() — declares a definition, an instance of a class or a coercion
- [TypeTheoryTheorem]() — declares a theorem with its proof
- [TypeTheoryHole]() — a part of a proof left to give, with an annotation such as a citation
- [TypeTheoryInductiveType]() — declares an inductive type with its constructors, or mutually inductive types
- [TypeTheoryNaturalNumbers]() — registers the natural numbers that literals belong to, and the operations the kernel computes on them
- [TypeTheoryRewriteRule]() — makes an axiom compute, where the rules allow it
- [TypeTheoryQuotients]() — declares the quotient types
- [TypeTheoryRules]() — the rules an environment follows: the calculus of inductive constructions, with quotients, Martin-Löf type theory without Prop, or cubical type theory, and any with quantities that bound how many times code uses a variable
- [TypeTheoryTranslate]() — moves the declarations of an environment to other rules, whose kernel checks them again
