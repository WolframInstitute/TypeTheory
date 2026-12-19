---
Template: Guide
Name: HomotopyAndCubicalTypeTheory
Title: Homotopy and Cubical Type Theory
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/HomotopyAndCubicalTypeTheory
Description: Homotopy type theory with univalence and the circle, and cubical type theory with paths, compositions and glue
RelatedGuides: [TypeTheory, TermsAndEnvironments, CheckingAndComputing, Proofs, Prelude, IntegersAndRationals]
---

## Abstract

Homotopy type theory with univalence and the circle, and cubical type theory with paths, compositions and glue.

## Functions

### Homotopy type theory

- [HomotopyTransport](), `"dependentCongruence"`, `"transportConstant"` — carrying along paths, which compute on reflexivity
- [IsTypeEquivalence](), `"equivalenceProof"`, [TypeEquivalence](), `"equivalenceIntroduction"`, `"identityEquivalence"` — equivalences
- `"equalityToEquivalence"`, `"univalence"`, `"equivalenceToEquality"`, `"univalenceComputation"` — univalence
- `"negationEquivalence"`, `"isSet"`, `"universeNotSet"` — the universe is not a set
- `"circleBase"`, `"circleLoop"`, `"circleInduction"`, `"circleInductionBase"`, `"circleInductionLoop"` — the circle, a higher inductive type

### Cubical type theory

- <code>[TypeTheoryEnvironment]()["Cubical"]</code> — cubical type theory with a small library, where univalence computes
- [TypeTheoryCubical]() — declares the interval, paths, transport, composition and Glue types
- [IntervalZero](), [IntervalOne](), [IntervalMeet](), [IntervalJoin](), [IntervalReverse]() — the endpoints and operations of the interval
- [CubicalTransport]() — transport along a line of types, constant where its face holds
- [CubicalComposition]() — the lid of an open box, from its base and its sides over faces
- [GlueType](), [GlueIntroduction](), [GlueElimination]() — types glued along equivalences, their elements, and the elements under them
- [DependentSum](), `"dependentPair"` — the dependent sum of the cubical environment
- `"pathSymmetry"`, `"pathTransitivity"`, `"pathCongruence"`, `"pathFunctionExtensionality"`, `"pathInduction"` — the operations on paths, as terms
- `"fiber"`, `"isContractible"`, `"isomorphismEquivalence"`, `"negationInvolution"` — equivalences as functions with contractible fibers
- `"equivalenceToPath"` — univalence, a path of Glue types along which transport applies the equivalence
