---
Template: Guide
Name: IntegersAndRationals
Title: Integers, Rationals and Machine Integers
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/IntegersAndRationals
Description: The integers and the rationals, classes of pairs over the natural numbers, and the 64-bit integers of the compiler
RelatedGuides: [TypeTheory, TermsAndEnvironments, CheckingAndComputing, Proofs, Prelude, HomotopyAndCubicalTypeTheory]
---

## Abstract

The integers and the rationals, classes of pairs over the natural numbers, and the 64-bit integers of the compiler.

## Functions

### The integers

- <code>[TypeTheoryEnvironment]()["Integers"]</code> — the prelude with the integers, classes of pairs of natural numbers, where `+`, `*`, `-`, [Quotient]() and [Mod]() and the comparisons are the integers' wherever the types say so
- `"integerAdditionCommutativity"`, `"integerAdditionAssociativity"`, `"integerAdditionZero"`, `"integerAdditionNegation"`, `"integerSubtractionNegation"` — addition and negation
- `"integerMultiplicationCommutativity"`, `"integerMultiplicationAssociativity"`, `"integerMultiplicationOne"`, `"integerDistributivity"` — multiplication
- `"integerOfNaturalAddition"`, `"integerOfNaturalMultiplication"` — the natural numbers among the integers, and `"integerLessEqualReflexivity"` the order
- `"integerEqualityDecidable"` — the instance deciding `==` of integers
- `"integerSquareNonnegative"`, `"integerNonnegativeAddition"`, `"integerNonnegativeScaling"` — squares, sums and natural multiples at least 0
- `"integerNonnegativeCancellation"`, `"integerLessEqualOfDifference"`, `"integerLessEqualOfMultiple"` — inequalities from differences and their multiples, as `"SumOfSquares"` proves them
- `"integerOfNaturalLessEqual"` — an inequality of natural numbers from that of their integers

### The rationals

- <code>[TypeTheoryEnvironment]()["Rationals"]</code> — the integers with the rationals, classes of pairs of an integer and a natural number, where `+`, `*`, `-`, `/`, `^` and the comparisons are the rationals' wherever the types say so
- `"rationalAdditionCommutativity"`, `"rationalAdditionAssociativity"`, `"rationalAdditionZero"`, `"rationalAdditionNegation"`, `"rationalSubtractionNegation"` — addition and negation
- `"rationalMultiplicationCommutativity"`, `"rationalMultiplicationAssociativity"`, `"rationalMultiplicationOne"`, `"rationalDistributivity"` — multiplication
- `"rationalMultiplicationInverse"`, `"rationalInverseZero"` — the inverse, which makes the rationals a field
- `"rationalOfIntegerAddition"`, `"rationalOfIntegerMultiplication"` — the integers among the rationals
- `"rationalEqualityDecidable"` — the instance deciding `==` of rationals
- `"rationalLessEqualReflexivity"`, `"rationalSquareNonnegative"` — the order
- <code>[TypeTheoryEnvironment]()["Machine"]</code> — the integers with the 64-bit integers of the compiler's typed entries, `"Integer64"` or `"MachineInteger"`, the compiler's names, a subtype of the integers in range, `n["integer"]` the integer of a machine integer `n`, and `"machinePlus"`, `"machineTimes"`, `"machineQuotient"` and `"machineMod"`, whose results out of range are the leave `Failure["IntegerOverflow", <||>]`, and by 0 `Failure["DivideByZero", <||>]`
