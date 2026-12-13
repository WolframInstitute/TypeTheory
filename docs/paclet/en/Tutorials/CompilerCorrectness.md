---
Template: TechNote
Name: CompilerCorrectness
Title: 24. A Compiler and Its Proof
Context: WolframInstitute`TypeTheory`
Paclet: WolframInstitute/TypeTheory
URI: WolframInstitute/TypeTheory/tutorial/CompilerCorrectness
Keywords: [compiler, compiler correctness, stack machine, de Bruijn indices, strict positivity, inductive type, induction, NormalForm, TypeTheoryProof]
RelatedGuides: [TypeTheory]
RelatedTutorials: [ProgramsAndProofs, RulesAndComputation, Paradoxes, ThePrelude]
---

A compiler translates expressions into instructions for a stack machine, and a proof of compiler correctness shows that running the compiled code always produces the same value as evaluating the expression directly. In this tutorial we build a language of arithmetic expressions with local definitions, a stack machine, a compiler between them, and a kernel-checked correctness proof by structural induction. Because inductive types in this kernel must be strictly positive, local variables are encoded by de Bruijn indices rather than by functions of expressions.

## Arithmetic Expressions with Local Definitions

An expression is a natural literal, a variable given by its de Bruijn index $i \in \mathbb{N}$ (where $0$ names the innermost local binding, $1$ the next enclosing one, and so on), a sum, a product, or a local definition $\text{let } x = e_1 \text{ in } e_2$. [SetTypeTheoryEnvironment]() adds the inductive type to the default environment:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryInductiveType[ArithmeticExpression, TypeUniverse[1], {
		LiteralNumber -> TypeSpecifier[{Naturals} -> ArithmeticExpression],
		VariableIndex -> TypeSpecifier[{Naturals} -> ArithmeticExpression],
		AddExpression -> TypeSpecifier[{ArithmeticExpression, ArithmeticExpression} -> ArithmeticExpression],
		MultiplyExpression -> TypeSpecifier[{ArithmeticExpression, ArithmeticExpression} -> ArithmeticExpression],
		LocalBinding -> TypeSpecifier[{ArithmeticExpression, ArithmeticExpression} -> ArithmeticExpression]
	}]
}]
```

<!-- => TypeTheoryEnvironment summary box: 285 constants -->

To evaluate an expression, we carry a list of values for the enclosing local bindings, innermost first. `SlotValue` looks up entry $i$ in a list of natural numbers (returning $0$ past the end), and `EvaluateExpression` recurses on the expression, prepending the bound value onto the list when entering `LocalBinding`. In the motive `TypeSpecifier[{{Naturals}} -> Naturals]`, the outer braces list the arguments and `{Naturals}` is the type of lists of natural numbers, so the motive is the type of functions from lists of natural numbers to natural numbers. Each case of [InductiveRecursor]() takes the constructor's fields followed by the results of the recursion on its recursive fields:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[SlotValue, {Typed[index, Naturals], Typed[values, {Naturals}]} |->
		InductiveRecursor[Naturals][
			TypeSpecifier[{{Naturals}} -> Naturals] &,
			list |-> InductiveRecursor[List][Naturals &, 0, {head, tail, unused} |-> head, list],
			{k, lookupTail} |-> list |-> InductiveRecursor[List][Naturals &, 0, {head, tail, unused} |-> lookupTail[tail], list],
			index
		][values]
	],
	TypeTheoryDefinition[EvaluateExpression, {Typed[expression, ArithmeticExpression], Typed[values, {Naturals}]} |->
		InductiveRecursor[ArithmeticExpression][
			TypeSpecifier[{{Naturals}} -> Naturals] &,
			n |-> list |-> n,
			index |-> list |-> SlotValue[index, list],
			{left, right, leftValue, rightValue} |-> list |-> leftValue[list] + rightValue[list],
			{left, right, leftValue, rightValue} |-> list |-> leftValue[list] * rightValue[list],
			{bound, body, boundValue, bodyValue} |-> list |-> bodyValue[Prepend[boundValue[list]][list]],
			expression
		][values]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 287 constants -->

As a running example, encode $\text{let } x = 3 \text{ in } (x \cdot x) + (\text{let } y = x + 1 \text{ in } x \cdot y)$. Inside the inner binding, index $0$ refers to $y$ and index $1$ refers to $x$:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[SampleExpression,
		LocalBinding[
			LiteralNumber[3],
			AddExpression[
				MultiplyExpression[VariableIndex[0], VariableIndex[0]],
				LocalBinding[
					AddExpression[VariableIndex[0], LiteralNumber[1]],
					MultiplyExpression[VariableIndex[1], VariableIndex[0]]
				]
			]
		]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 288 constants -->

Evaluating `SampleExpression` in the empty list of bindings computes $3 \cdot 3 + 3 \cdot 4 = 21$:

```wl
NormalForm[TypeTheoryTerm[EvaluateExpression[SampleExpression, {}]]]
```

<!-- => 21 -->

## A Stack Machine

The target machine executes a list of instructions over a single stack of natural numbers. It has five instructions: `PushNumber` pushes a literal, `LoadSlot` copies the value at depth $i$ on the stack to the top, `AddTop` and `MultiplyTop` combine the top two entries, and `DropBelow` removes a finished local binding from directly beneath the top result:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryInductiveType[MachineInstruction, TypeUniverse[1], {
		PushNumber -> TypeSpecifier[{Naturals} -> MachineInstruction],
		LoadSlot -> TypeSpecifier[{Naturals} -> MachineInstruction],
		AddTop -> MachineInstruction,
		MultiplyTop -> MachineInstruction,
		DropBelow -> MachineInstruction
	}],
	TypeTheoryDefinition[StepInstruction, {Typed[instruction, MachineInstruction], Typed[stack, {Naturals}]} |->
		InductiveRecursor[MachineInstruction][
			TypeSpecifier[{{Naturals}} -> {Naturals}] &,
			n |-> s |-> Prepend[n][s],
			index |-> s |-> Prepend[SlotValue[index, s]][s],
			s |-> InductiveRecursor[List][{Naturals} &, {}, {right, afterRight, unused} |->
				InductiveRecursor[List][{Naturals} &, Prepend[right][{}], {left, rest, innerUnused} |-> Prepend[left + right][rest], afterRight], s],
			s |-> InductiveRecursor[List][{Naturals} &, {}, {right, afterRight, unused} |->
				InductiveRecursor[List][{Naturals} &, Prepend[right][{}], {left, rest, innerUnused} |-> Prepend[left * right][rest], afterRight], s],
			s |-> InductiveRecursor[List][{Naturals} &, {}, {top, afterTop, unused} |->
				InductiveRecursor[List][{Naturals} &, Prepend[top][{}], {discarded, rest, innerUnused} |-> Prepend[top][rest], afterTop], s],
			instruction
		][stack]
	],
	TypeTheoryDefinition[RunProgram, {Typed[program, {MachineInstruction}], Typed[stack, {Naturals}]} |->
		InductiveRecursor[List][
			TypeSpecifier[{{Naturals}} -> {Naturals}] &,
			s |-> s,
			{instruction, rest, runRest} |-> s |-> runRest[StepInstruction[instruction, s]],
			program
		][stack]
	]
}]
```

<!-- => TypeTheoryEnvironment summary box: 297 constants -->

## Compiling Expressions

Because intermediate operands and local bindings share the same stack, a variable at de Bruijn index $i$ may sit deeper than slot $i$ once an outer operand has been pushed. `CompileExpressionAt` therefore carries a slot map $f : \mathbb{N} \to \mathbb{N}$ giving the current stack depth of each variable:
- When compiling the right operand of a sum or product, the left operand sits on top of the stack, so every variable shifts down by $1$: $i \mapsto f(i) + 1$.
- When entering the body of a `LocalBinding`, the new bound value sits at slot $0$ and every enclosing variable shifts down by $1$, which `ShiftSlotMap` expresses as $0 \mapsto 0$ and $k + 1 \mapsto f(k) + 1$; after the body runs, `DropBelow` removes the bound value from beneath the result.

`CompileExpression` starts from the identity slot map $i \mapsto i$:

```wl
SetTypeTheoryEnvironment[{
	TypeTheoryDefinition[ShiftSlotMap, {Typed[slotMap, TypeSpecifier[{Naturals} -> Naturals]], Typed[index, Naturals]} |->
		InductiveRecursor[Naturals][Naturals &, 0, {previous, unused} |-> slotMap[previous] + 1, index]
	],
	TypeTheoryDefinition[CompileExpressionAt, {Typed[expression, ArithmeticExpression], Typed[slotMap, TypeSpecifier[{Naturals} -> Naturals]]} |->
		InductiveRecursor[ArithmeticExpression][
			TypeSpecifier[{TypeSpecifier[{Naturals} -> Naturals]} -> {MachineInstruction}] &,
			n |-> f |-> Prepend[PushNumber[n]][{}],
			index |-> f |-> Prepend[LoadSlot[f[index]]][{}],
			{left, right, compileLeft, compileRight} |-> f |-> Join[compileLeft[f], Join[compileRight[i |-> f[i] + 1], Prepend[AddTop][{}]]],
			{left, right, compileLeft, compileRight} |-> f |-> Join[compileLeft[f], Join[compileRight[i |-> f[i] + 1], Prepend[MultiplyTop][{}]]],
			{bound, body, compileBound, compileBody} |-> f |-> Join[compileBound[f], Join[compileBody[ShiftSlotMap[f]], Prepend[DropBelow][{}]]],
			expression
		][slotMap]
	],
	TypeTheoryDefinition[CompileExpression, Typed[expression, ArithmeticExpression] |-> CompileExpressionAt[expression, i |-> i]]
}]
```

<!-- => TypeTheoryEnvironment summary box: 300 constants -->

Compile `SampleExpression` to see the generated instruction sequence. Notice that inside the inner binding on the right side of the sum, the outer variable $x$ is loaded from slot $2$ because both $y$ and the left product $x \cdot x$ sit above it on the stack:

```wl
NormalForm[TypeTheoryTerm[CompileExpression[SampleExpression]]]
```

<!-- => {PushNumber[3], LoadSlot[0], LoadSlot[1], MultiplyTop, LoadSlot[1], PushNumber[1], AddTop, LoadSlot[2], LoadSlot[1], MultiplyTop, DropBelow, AddTop, DropBelow} -->

Running the compiled program on the empty stack leaves a one-element stack containing $21$:

```wl
NormalForm[TypeTheoryTerm[RunProgram[CompileExpression[SampleExpression], {}]]]
```

<!-- => {21} -->

The compiled execution and the direct evaluation are equal by computation on this closed program:

```wl
DefinitionallyEqualQ[
	TypeTheoryTerm[RunProgram[CompileExpression[SampleExpression], {}]],
	TypeTheoryTerm[Prepend[EvaluateExpression[SampleExpression, {}]][{}]]
]
```

<!-- => True -->

## Correctness by Structural Induction

To prove correctness for every expression, generalize over the slot map $f$, the evaluation environment, the machine stack, and any remaining instructions `rest` that follow the compiled code. Whenever every index $i$ reads the same value from slot $f(i)$ of the stack as from position $i$ of the environment, running `CompileExpressionAt[e, f]` followed by `rest` produces the same final stack as running `rest` with `EvaluateExpression[e, values]` pushed on top.

The proof goes by induction on `expression`, using `"joinAssociativity"` from the prelude to regroup instruction lists and induction on the index in the `LocalBinding` case to verify the shifted slot map:

```wl
compileWithSlotMapProof = TypeTheoryProof[
	ForAll[
		{
			Typed[expression, ArithmeticExpression],
			Typed[slotMap, TypeSpecifier[{Naturals} -> Naturals]],
			Typed[values, {Naturals}],
			Typed[stack, {Naturals}],
			Typed[rest, {MachineInstruction}]
		},
		ForAll[{Typed[index, Naturals]}, SlotValue[slotMap[index], stack] == SlotValue[index, values]] \[Implies]
			RunProgram[Join[CompileExpressionAt[expression, slotMap], rest], stack] ==
			RunProgram[rest, Prepend[EvaluateExpression[expression, values]][stack]]
	],
	{
		"Introduce"[expression],
		"Induction"[expression],
		"Introduce"[n, slotMap, values, stack, rest, agree], "Reflexivity",
		"Introduce"[i, slotMap, values, stack, rest, agree],
			"Exact"["equalityCongruence"[v |-> RunProgram[rest, Prepend[v][stack]], agree[i]]],
		"Introduce"[left, right, leftHypothesis, rightHypothesis, slotMap, values, stack, rest, agree],
			"Change"[
				RunProgram[Join[Join[CompileExpressionAt[left, slotMap], Join[CompileExpressionAt[right, i |-> slotMap[i] + 1], Prepend[AddTop][{}]]], rest], stack] ==
				RunProgram[rest, Prepend[EvaluateExpression[left, values] + EvaluateExpression[right, values]][stack]]
			],
			"Rewrite"["joinAssociativity"],
			"Rewrite"["joinAssociativity"],
			"Rewrite"[leftHypothesis[slotMap, values, stack, Join[CompileExpressionAt[right, i |-> slotMap[i] + 1], Join[Prepend[AddTop][{}], rest]], agree]],
			"Rewrite"[rightHypothesis[i |-> slotMap[i] + 1, values, Prepend[EvaluateExpression[left, values]][stack], Join[Prepend[AddTop][{}], rest], agree]],
			"Reflexivity",
		"Introduce"[left, right, leftHypothesis, rightHypothesis, slotMap, values, stack, rest, agree],
			"Change"[
				RunProgram[Join[Join[CompileExpressionAt[left, slotMap], Join[CompileExpressionAt[right, i |-> slotMap[i] + 1], Prepend[MultiplyTop][{}]]], rest], stack] ==
				RunProgram[rest, Prepend[EvaluateExpression[left, values] * EvaluateExpression[right, values]][stack]]
			],
			"Rewrite"["joinAssociativity"],
			"Rewrite"["joinAssociativity"],
			"Rewrite"[leftHypothesis[slotMap, values, stack, Join[CompileExpressionAt[right, i |-> slotMap[i] + 1], Join[Prepend[MultiplyTop][{}], rest]], agree]],
			"Rewrite"[rightHypothesis[i |-> slotMap[i] + 1, values, Prepend[EvaluateExpression[left, values]][stack], Join[Prepend[MultiplyTop][{}], rest], agree]],
			"Reflexivity",
		"Introduce"[bound, body, boundHypothesis, bodyHypothesis, slotMap, values, stack, rest, agree],
			"Change"[
				RunProgram[Join[Join[CompileExpressionAt[bound, slotMap], Join[CompileExpressionAt[body, ShiftSlotMap[slotMap]], Prepend[DropBelow][{}]]], rest], stack] ==
				RunProgram[rest, Prepend[EvaluateExpression[body, Prepend[EvaluateExpression[bound, values]][values]]][stack]]
			],
			"Rewrite"["joinAssociativity"],
			"Rewrite"["joinAssociativity"],
			"Rewrite"[boundHypothesis[slotMap, values, stack, Join[CompileExpressionAt[body, ShiftSlotMap[slotMap]], Join[Prepend[DropBelow][{}], rest]], agree]],
			"Have"[shiftedAgree, ForAll[{Typed[index, Naturals]},
				SlotValue[ShiftSlotMap[slotMap, index], Prepend[EvaluateExpression[bound, values]][stack]] ==
				SlotValue[index, Prepend[EvaluateExpression[bound, values]][values]]
			]],
			"Introduce"[index], "Induction"[index],
				"Reflexivity",
				"Introduce"[k, unused], "Exact"[agree[k]],
			"Rewrite"[bodyHypothesis[ShiftSlotMap[slotMap], Prepend[EvaluateExpression[bound, values]][values], Prepend[EvaluateExpression[bound, values]][stack], Join[Prepend[DropBelow][{}], rest], shiftedAgree]],
			"Reflexivity"
	}
]
```

<!-- => Proof complete -->

Store the theorem in the default environment so the kernel checks its proof term:

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[CompileWithSlotMapCorrect, compileWithSlotMapProof]}][CompileWithSlotMapCorrect]
```

<!-- => theorem CompileWithSlotMapCorrect : ∀_expression∶ArithmeticExpression ∀_slotMap∶ℕ → ℕ ∀_values∶{ℕ} ∀_stack∶{ℕ} ∀_rest∶{MachineInstruction} (∀_index∶ℕ SlotValue[slotMap[index], stack] == SlotValue[index, values]) ⇒ RunProgram[Join[CompileExpressionAt[expression, slotMap], rest], stack] == RunProgram[rest, Prepend[EvaluateExpression[expression, values]][stack]] -->

Taking the identity slot map $i \mapsto i$ and using the stack itself as the binding list gives the theorem for `CompileExpression`: running `CompileExpression[e]` followed by `rest` on `stack` equals running `rest` with `EvaluateExpression[e, stack]` pushed:

```wl
compileExpressionProof = TypeTheoryProof[
	ForAll[
		{Typed[expression, ArithmeticExpression], Typed[rest, {MachineInstruction}], Typed[stack, {Naturals}]},
		RunProgram[Join[CompileExpression[expression], rest], stack] ==
		RunProgram[rest, Prepend[EvaluateExpression[expression, stack]][stack]]
	],
	{
		"Introduce"[expression, rest, stack],
		"Exact"[CompileWithSlotMapCorrect[expression, i |-> i, stack, stack, rest, i |-> "equalityReflexivity"[SlotValue[i, stack]]]]
	}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[CompileExpressionCorrect, compileExpressionProof]}][CompileExpressionCorrect]
```

<!-- => theorem CompileExpressionCorrect : ∀_expression∶ArithmeticExpression ∀_rest∶{MachineInstruction} ∀_stack∶{ℕ} RunProgram[Join[CompileExpression[expression], rest], stack] == RunProgram[rest, Prepend[EvaluateExpression[expression, stack]][stack]] -->

Setting `rest` and `stack` to the empty list and rewriting with `"joinEmptyRight"` yields the corollary for whole programs: compiled code computes the value of any expression:

```wl
compileClosedProof = TypeTheoryProof[
	ForAll[
		{Typed[expression, ArithmeticExpression]},
		RunProgram[CompileExpression[expression], {}] == Prepend[EvaluateExpression[expression, {}]][{}]
	],
	{
		"Introduce"[expression],
		"Rewrite"["joinEmptyRight"[CompileExpression[expression]], "RightToLeft"],
		"Exact"[CompileExpressionCorrect[expression, {}, {}]]
	}
]
```

<!-- => Proof complete -->

```wl
SetTypeTheoryEnvironment[{TypeTheoryTheorem[CompileClosedCorrect, compileClosedProof]}][CompileClosedCorrect]
```

<!-- => theorem CompileClosedCorrect : ∀_expression∶ArithmeticExpression RunProgram[CompileExpression[expression], {}] == {EvaluateExpression[expression, {}]} -->

## What Is Native and What Is Encoded

The inductive syntax, recursion, evaluation and stack machine are all native to the kernel, so closed expressions compile and run by computation without axioms. [TypeTheoryAxiomClosure]() confirms that `CompileClosedCorrect` rests on no axioms at all:

```wl
TypeTheoryAxiomClosure[TypeTheoryTerm[CompileClosedCorrect]]
```

<!-- => <||> -->

Local variable binding, however, is encoded with de Bruijn indices and an explicit slot map rather than by functions of expressions.

In a framework that supports higher-order abstract syntax natively, a local binder could be a constructor taking a function `Term -> Term` as its body, letting the ambient language handle scoping and substitution automatically. This kernel refuses such a constructor:

```wl
TypeTheoryEnvironment[{
	TypeTheoryInductiveType[FunctionBinderTerm, TypeUniverse[1], {
		HigherOrderBinder -> TypeSpecifier[{TypeSpecifier[{FunctionBinderTerm} -> FunctionBinderTerm]} -> FunctionBinderTerm]
	}]
}]
```

<!-- => Failure["NonPositiveOccurrence", ...] -->

An inductive type is strictly positive when the type being defined never appears to the left of an arrow in any constructor field. Allowing a negative occurrence such as `(T -> T) -> T` makes it possible to encode non-terminating terms and prove `False` (the section "A Type Defined by Its Own Negation" in [Paradoxes](tutorial/Paradoxes) constructs such a proof), so the kernel enforces strict positivity and leaves variable binding to explicit encodings like de Bruijn indices, where the reader must track index shifts and prove how they behave.

Restore the default environment to `"Prelude"`:

```wl
SetTypeTheoryEnvironment["Prelude"]
```

<!-- => TypeTheoryEnvironment summary box: 278 constants -->
