---
Template: Guide
Name: Prelude
Title: The Prelude
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/guide/Prelude
Description: The default environment: logic and equality, quotients, classical logic, the natural numbers, Booleans, decisions, data types and the theorems about them
RelatedGuides: [TypeTheory, TermsAndEnvironments, CheckingAndComputing, Proofs, IntegersAndRationals, HomotopyAndCubicalTypeTheory]
---

## Abstract

The default environment: logic and equality, quotients, classical logic, the natural numbers, Booleans, decisions, data types and the theorems about them.

## Functions

### Logic and equality

- `"trueIntroduction"` — the proof of [True](); `"falseElimination"` anything follows from [False]()
- `"andIntroduction"`, `"andEliminationLeft"`, `"andEliminationRight"` — proving and using [And]()
- `"orIntroductionLeft"`, `"orIntroductionRight"` — proving [Or]()
- `"equivalentIntroduction"`, `"equivalentForward"`, `"equivalentBackward"` — proving and using [Equivalent]()
- `"equivalentReflexivity"`, `"equivalentSymmetry"`, `"equivalentTransitivity"` — the laws of [Equivalent]()
- `"existsIntroduction"` — proving [Exists]() with a witness
- `"equalityReflexivity"`, `"equalitySymmetry"`, `"equalityTransitivity"`, `"equalityCongruence"`, `"equalitySubstitution"` — equality, with [Unequal]() its negation
- [Identity](), [Composition]() — the identity function and composition

### Quotients

- [QuotientType]() — the type of the classes of a relation
- [QuotientIntroduction]() — the class of an element
- [QuotientLift]() — a function that respects the relation, applied to classes, computing on a class
- [QuotientInduction]() — a property of every class, from the classes of the elements

### Classical logic

- `"propositionalExtensionality"`, `"quotientSoundness"`, `"choice"` — the axioms of the prelude
- `"functionExtensionality"` — functions equal at every point are equal, proved from `"quotientSoundness"`
- `"nonempty"` — proving [Nonempty](), which `"choice"` takes to an element
- `"subtype"` — an element of a [Subtype](), with a proof of its property
- [ChosenWitness](), `"chosenWitnessProperty"` — a witness chosen from a proof of [Exists](), and its property
- `"excludedMiddle"`, `"doubleNegationElimination"` — classical logic, proved from the axioms

### Natural numbers

- [Naturals]() — the natural numbers, [NonNegativeIntegers](), by a shorter name
- `"zero"`, `"successor"`, [NaturalNumberPredecessor]() — the constructors of [Naturals](), and the number before
- [Plus](), [Times](), [Power](), [Subtract]() — arithmetic, each by recursion on its second argument
- `"lessEqualReflexivity"`, `"lessEqualStep"` — the constructors of [LessEqual](), with [Less](), [GreaterEqual]() and [Greater]() defined from it

### Booleans

- [Booleans]() — with the values `"false"` and `"true"` and the operations `"not"`, `"and"` and `"or"`, constants named by strings, which [False](), [True](), [Not](), [And]() and [Or]() stand for where a Boolean is expected

### Decisions

- [Decidable]() — the class of decisions of a proposition, made with `"decidableTrue"` and `"decidableFalse"`
- [DecideProposition]() — the Boolean of a proposition's decision, found among the instances, and `"decideSoundness"` the proof from a decision that computes to `"true"`
- `"naturalNumberEqualityDecidable"`, `"lessEqualDecidable"` — the instances deciding `==` and `<=` of natural numbers
- `"notDecidable"`, `"andDecidable"`, `"orDecidable"`, `"impliesDecidable"` — the instances deciding [Not](), [And](), [Or]() and [Implies]() from the decisions of their parts
- `"trueDecidable"`, `"falseDecidable"`, `"booleanEqualityDecidable"` — the instances deciding [True](), [False]() and `==` of Booleans

### Pairs, sums, options and lists

- [CartesianProductType]() — pairs, made with `"pair"`
- [DisjointUnionType]() — sums, written `A | B`, made with `"left"` and `"right"`, or injected where the sum is expected
- [Failure]() — failures, `Failure[tag, details]`: a computation that may fail has a value of `A | Failure`, written with [Enclose]() and [Confirm](), and [If]() branches by a Boolean, as [SameQ]() gives, or a [Decidable]() proposition
- [Association]() — associations, `<|k -> v, ...|>`, with [Lookup]() giving `V | Missing`, [Keys](), [Values](), [KeyExistsQ]() and [Length](); [Missing]() missing values, `Missing[reason, details...]`
- [Dimensions]() — the dimensions of every expression, list, association and scalar, as the Wolfram Language computes them, the method of the class `"Dimensional"`
- [OptionType]() — optional values, `"none"` and `"some"`
- [List]() — lists, built from `{}` by [Prepend](), with [Join](), [Length](), [Map](), [Append]() and [Reverse]()
- `"joinEmptyRight"`, `"joinAssociativity"`, `"lengthJoin"`, `"lengthMap"`, `"mapJoin"`, `"mapComposition"`, `"reverseJoin"`, `"reverseReverse"`, `"lengthReverse"` — the laws of lists

### Theorems about the natural numbers

- `"additionZeroRight"`, `"additionZeroLeft"`, `"additionSuccessorRight"`, `"additionSuccessorLeft"`, `"additionCommutativity"`, `"additionAssociativity"` — addition
- `"multiplicationZeroRight"`, `"multiplicationZeroLeft"`, `"multiplicationSuccessorRight"`, `"multiplicationSuccessorLeft"`, `"multiplicationOneRight"`, `"multiplicationOneLeft"` — multiplication by small numbers
- `"multiplicationCommutativity"`, `"multiplicationAssociativity"`, `"multiplicationDistributivityLeft"`, `"multiplicationDistributivityRight"` — the laws of multiplication
- `"subtractionZeroRight"`, `"subtractionZeroLeft"`, `"subtractionSuccessor"`, `"subtractionSelf"`, `"additionSubtractionCancellation"` — subtraction, and `"multiplicationCancellation"` cancelling a positive factor
- `"powerZero"`, `"powerSuccessor"`, `"powerOne"`, `"powerAddition"` — powers
- `"successorInjectivity"`, `"successorNotZero"` — the successor
- `"lessEqualZero"`, `"lessEqualSuccessor"`, `"lessEqualPredecessor"`, `"lessEqualAddition"`, `"predecessorLessEqual"` — the order and the successor
- `"lessEqualTransitivity"`, `"lessEqualAntisymmetry"`, `"lessIrreflexivity"`, `"successorNotLessEqualZero"`, `"lessEqualTotality"` — the laws of the order
- `"additionMonotonicity"`, `"multiplicationMonotonicity"` — sums and multiples of inequalities
