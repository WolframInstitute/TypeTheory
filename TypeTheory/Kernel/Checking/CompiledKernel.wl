(* ::Package:: *)

(*
The compiled kernel: the type checking, reduction and definitional equality of TypeChecking.wl, compiled with
FunctionCompile over terms interned as integers. TypeTheoryCheck checks an environment with it about a hundred
times faster than with the kernel of TypeChecking.wl; it is the same algorithm, one function for each of its
functions, in the same order of cases, so the two accept the same declarations.

A term is an id into one FixedArray, the memory, which holds:

	nodes                 six cells each: a tag, three fields, the loose bound range and flags (free variables,
	                      universe parameters), interned in an open-addressing table, so that structurally equal
	                      terms are one id and comparing terms is comparing ids
	universe levels       four cells each, interned in their canonical form (CoreTerms.wl's normalizeLevel), so
	                      that equivalent levels are one id
	constants             a row each: kind, type, value, universe parameters, height, hint, and the counts and
	                      tables of inductive types, constructors and recursors
	caches                weak head normal forms with and without unfolding, and types inferred with and without
	                      checking, each indexed by id; a union-find of the definitional equalities found, and a
	                      table of the ones refuted
	the memo              of substitution, lifting, abstraction and universe instantiation, so that each walks
	                      every distinct subterm once a call
	the local context     the type, and the value of a local definition, of every free variable
	the stack             spines and level components

Every function takes the memory first and integers after, and gives an integer: an id, 1 or 0 for a question, and
0 for failure, after setting the memory's status to the reason. Recursion is counted, so a term too deep to check
in compiled code is refused rather than overflowing the stack, and no arithmetic can overflow, which would leave
compiled code.

What it checks: that the type of every constant is a type, that the value of every definition and theorem has its
type, that a theorem's statement is a proposition, that every universe parameter a declaration mentions is one of
its own, that every constant it mentions is declared before it, that a definition's height and hint are the ones
its value gives, that every constructor takes its type's parameters first and has fields in universes no larger than
its type's, and that the rules of every recursor have types. That the inductive types, constructors and recursors are
the records the kernel of InductiveTypes.wl generates, positive and with recursors of the right shape, and that the quotient types are those of Quotients.wl, is checked by declaring them
again with those kernels: TypeTheoryCheck does after the compiled kernel (Queries.wl), and a batch of declarations
before it (Declarations.wl).

What it handles: environments under rules with Prop and without rewrite rules, quantities or cubical type theory,
whose natural number literals are below 2^62 and whose terms are not too deep. For any other, compiledKernelCheck
gives None and TypeTheoryCheck replays the environment with the kernel of TypeChecking.wl.

The library is compiled once for each platform, engine and version by scripts/compile_kernel.wls, which writes
LibraryResources/<$SystemID>/TypeTheoryKernel-<engine>-<version> with the hash of the program beside it, the engine
Wolfram or WolframKernel; release.wls builds it for the archive. On WolframKernel, whose compiler builds the program in
seconds, a session without a saved library compiles it. Otherwise, without a library whose hash is the program's,
TypeTheoryCheck uses the kernel of TypeChecking.wl.
*)


(* ::Section:: *)
(*PackageScoped*)


PackageScoped[compiledKernelCheck]
PackageScoped[compiledKernelAvailableQ]
PackageScoped[compileKernelLibrary]
PackageScoped[$compiledKernelSeed]
PackageScoped[$omitGivenProofs]


(* ::Section:: *)
(*Usage Messages*)


$omitGivenProofs::usage = "$omitGivenProofs is True while the input of the compiled kernel leaves out the values of the theorems and opaque constants that a check takes as given."
compiledKernelCheck::usage = "compiledKernelCheck[environment], compiledKernelCheck[environment, trusted, registrations] or compiledKernelCheck[environment, trusted, registrations, recheck], its first trusted constants and registrations of the natural numbers taken as they are, checks the declarations of environment with the compiled kernel, taking inductive types, \
their constructors and recursors, and quotient types as the records their kernels generate, and the equations of the other registrations that have a variable in every application of an operation, and gives a Success, the Failure of the first declaration that does not check, whose \"Position\" \
is that declaration's, or one past the last for an equation of a registration, or None where the compiled kernel does not handle the environment or no library is available. Where the environment has a natural number literal that the compiled kernel does not hold, \

a record that it does not accept is checked again by recheck[position], which gives the position through which the constants are then taken as they are, or a Failure, which is the verdict; \
without a recheck, and where the recheck gives anything else, the result is None."
compiledKernelAvailableQ::usage = "compiledKernelAvailableQ[] gives True if the compiled kernel's library for this platform and version is available."
compileKernelLibrary::usage = "compileKernelLibrary[] compiles the kernel's library for this engine and version into LibraryResources/<$SystemID> of the paclet and gives its File."
$compiledKernelSeed::usage = "$compiledKernelSeed is None, or <|\"Terms\" -> terms, \"Codes\" -> codes, \"Parts\" -> parts, \"Starts\" -> starts, \"Roots\" -> roots|>: distinct core terms that \
the records of the environment the compiled kernel checks hold, each after its parts, by depth from the position starts gives, with the row code of each, 0 for a \
leaf, the positions of its parts, so that their rows are written a depth at a time, and the positions of the terms the records hold; an import that read its terms \
as a table gives it."


(* ::Section:: *)
(*Function Definitions*)


(* ::Subsection:: *)
(*The program*)


(* the layout of the memory, the tags of terms and levels, the kinds of constants, the columns of a constant's
   row, the reasons for failure, put into the program before it is compiled *)
$codeConstants = {
	hCap -> 1, hNodes -> 2, hNodeBase -> 3, hTableBase -> 4, hTableMask -> 5,
	hLevelBase -> 6, hLevels -> 7, hLevelCap -> 8, hLevelTableBase -> 9, hLevelTableMask -> 10,
	hConstBase -> 11, hConsts -> 12,
	hWhnfBase -> 13, hCoreBase -> 14, hInferBase -> 15, hInferOnlyBase -> 16, hParentBase -> 17,
	hFailBase -> 18, hFailMask -> 19,
	hMemoBase -> 20, hMemoMask -> 21, hGen -> 22,
	hLctxBase -> 23, hLctx -> 24, hLctxCap -> 25,
	hStackBase -> 26, hStackTop -> 27, hStackCap -> 28,
	hStatus -> 29, hDetail -> 30,
	hFlatBase -> 31, hFlatCount -> 32,
	hNatType -> 33, hNatZero -> 34, hNatSucc -> 35, hZeroNode -> 36, hSuccNode -> 37, hNatNode -> 38,
	hDepth -> 39, hDepthLimit -> 40,
	hUnivBase -> 41, hUnivMask -> 42,
	hLevelZero -> 43, hLevelNil -> 44, hLevelOne -> 45,
	hMaxDepth -> 46, hMaxStack -> 47, hDefeqCalls -> 48, hWhnfCalls -> 49, hInferCalls -> 50,
	hMarkBase -> 51, hMarkGen -> 52, hCurrent -> 53, hLazyX -> 54, hLazyY -> 55, hFailA -> 56, hFailB -> 57, hFailTerm -> 58,
	hEpoch -> 59, hNodeMark -> 60, hLevelMark -> 61, hContextMark -> 62, hScratchStart -> 63, hLevelScratchStart -> 64,
	hScratchPeak -> 65, hNodesMade -> 66, hLevelsMade -> 67, hLostEntries -> 68, hProbePassed -> 69, hDeclarationStart -> 70,
	hResetThreshold -> 71, hCompactThreshold -> 72,
	hHeaderSize -> 80,
	(* the scratch region: a stored node or level made while checking carries in its upper bits the epoch that wrote
	   it, and is gone once the region is given up, when what the declarations made fills half its room; an epoch of 0
	   marks what is permanent, the nodes and levels made before checking began. A debug build (arenaDebug 1) never
	   reuses a node: it overwrites the tags of the nodes given up, so a reference that outlives its epoch fails *)
	stampUnit -> 4294967296, stampMask -> 4294967295, arenaDebug -> 0, tPoison -> 99, lPoison -> 99,
	tBVar -> 1, tSort -> 2, tConst -> 3, tApp -> 4, tLam -> 5, tPi -> 6, tLet -> 7, tLit -> 8, tProj -> 9, tFVar -> 10, tBig -> 11, tLimbs -> 12,
	lConst -> 1, lParam -> 2, lSucc -> 3, lMax -> 4, lIMax -> 5, lCons -> 6, lNil -> 7,
	kAxiom -> 1, kDefinition -> 2, kTheorem -> 3, kOpaque -> 4, kInductive -> 5, kConstructor -> 6, kRecursor -> 7, kQuotient -> 8, kHole -> 9,
	cWidth -> 20, cKind -> 1, cType -> 2, cValue -> 3, cParams -> 4, cNumParams -> 5, cHeight -> 6, cHint -> 7,
	cA -> 8, cB -> 9, cC -> 10, cD -> 11, cE -> 12, cF -> 13, cG -> 14, cH -> 15, cI -> 16, cNatRole -> 17, cBoolFalse -> 18, cBoolTrue -> 19, cDeclared -> 20,
	eMismatch -> 1, eNotType -> 2, eNotFunction -> 3, eNotProp -> 4, eLooseBVar -> 5, eArity -> 6, eUnknownConstant -> 7, eProjType -> 8, eProjIndex -> 9,
	eProjProof -> 10, eUndeclaredParam -> 11, eIllFormed -> 12, eDeclarationMismatch -> 13, eUniverseTooLarge -> 14, eConstructorParameters -> 15,
	eUnsupported -> 20, eDepth -> 21, eCapacity -> 22, eStack -> 23, eLevelCapacity -> 24, eLctxCapacity -> 25, eLiteralOverflow -> 26,
	eScratchInvariant -> 27,
	mask30 -> 1073741823, mask40 -> 1099511627775, litLimit -> 4611686018427387904,
	limbMask -> 1073741823, limbBase -> 1073741824, limbCap -> 1024, limbWidth -> 2052
}

SetAttributes[kfn, HoldAll]

$program = Hold[{

	(* ::Subsection:: *)
	(* Memory, status, depth and stack *)

	kfn[arenaFail, Function[{m, code}, If[m["Part", hStatus] == 0, m["SetPart", hStatus, code]]; 0]],
	kfn[arenaFailed, Function[{m}, If[m["Part", hStatus] != 0, 1, 0]]],
	kfn[arenaEnter, Function[{m}, Module[{d = m["Part", hDepth] + 1},
		m["SetPart", hDepth, d];
		If[m["Part", hStatus] != 0, Return[0]];
		If[d > m["Part", hMaxDepth], m["SetPart", hMaxDepth, d]];
		If[d > m["Part", hDepthLimit], arenaFail[m, eDepth]; 0, 1]
	]]],
	kfn[arenaLeave, Function[{m, result}, m["SetPart", hDepth, m["Part", hDepth] - 1]; result]],
	kfn[arenaStackGet, Function[{m, i}, m["Part", m["Part", hStackBase] + 1 + i]]],
	kfn[arenaStackSet, Function[{m, i, v}, m["SetPart", m["Part", hStackBase] + 1 + i, v]; v]],
	kfn[arenaReserve, Function[{m, n}, Module[{top = m["Part", hStackTop]},
		If[top + n > m["Part", hStackCap], Return[arenaFail[m, eStack] - 1]];
		m["SetPart", hStackTop, top + n];
		If[top + n > m["Part", hMaxStack], m["SetPart", hMaxStack, top + n]];
		top
	]]],
	kfn[arenaRestore, Function[{m, top}, m["SetPart", hStackTop, top]; top]],
	(* a stored cell is there when its epoch is 0, permanent, or the current one *)
	kfn[arenaLiveQ, Function[{m, cell}, Module[{epoch = BitShiftRight[cell, 32]}, If[epoch == 0 || epoch == m["Part", hEpoch], 1, 0]]]],
	(* the cell for value stored under key, of a table keyed by node: permanent where both were made before checking *)
	kfn[arenaStamped, Function[{m, key, value}, Module[{mark = m["Part", hNodeMark]},
		If[key <= mark && value <= mark, value, value + stampUnit m["Part", hEpoch]]
	]]],
	(* a declaration is done. Once the nodes, levels or free variables made past the marks fill half the room left for
	   them, or reach the threshold of a 13th setting, they are all given up and a new epoch begins; until then the
	   declarations share what they made, as they did before the scratch region, and every cell naming it stays *)
	kfn[arenaResetScratch, Function[{m}, Module[
		{
			top = m["Part", hNodes], levelTop = m["Part", hLevels], start = m["Part", hScratchStart], levelStart = m["Part", hLevelScratchStart],
			context = m["Part", hLctx] - m["Part", hContextMark], threshold = m["Part", hResetThreshold], epoch = m["Part", hEpoch] + 1, k = 0
		},
		If[top - m["Part", hDeclarationStart] > m["Part", hScratchPeak], m["SetPart", hScratchPeak, top - m["Part", hDeclarationStart]]];
		If[ If[threshold > 0,
				top - start < threshold && levelTop - levelStart < threshold && context < threshold,
				top - start < 65536 && 2 (top - start) <= m["Part", hCap] - m["Part", hNodeMark]
					&& levelTop - levelStart < 4096 && 2 (levelTop - levelStart) <= m["Part", hLevelCap] - m["Part", hLevelMark]
					&& context < 4096 && 2 context <= m["Part", hLctxCap] - m["Part", hContextMark]
			],
			m["SetPart", hDeclarationStart, top];
			Return[1]
		];
		m["SetPart", hNodesMade, m["Part", hNodesMade] + top - start];
		m["SetPart", hLevelsMade, m["Part", hLevelsMade] + levelTop - levelStart];
		If[arenaDebug == 1,
			Do[m["SetPart", m["Part", hNodeBase] + 6 k - 5, tPoison], {k, start + 1, top}];
			Do[m["SetPart", m["Part", hLevelBase] + 4 k - 3, lPoison], {k, levelStart + 1, levelTop}];
			m["SetPart", hScratchStart, top];
			m["SetPart", hLevelScratchStart, levelTop],
			m["SetPart", hNodes, m["Part", hNodeMark]];
			m["SetPart", hLevels, m["Part", hLevelMark]];
			m["SetPart", hScratchStart, m["Part", hNodeMark]];
			m["SetPart", hLevelScratchStart, m["Part", hLevelMark]]
		];
		m["SetPart", hLctx, m["Part", hContextMark]];
		m["SetPart", hDeclarationStart, m["Part", hNodes]];
		If[epoch >= 1073741824, Return[arenaFail[m, eCapacity]]];
		m["SetPart", hEpoch, epoch];
		1
	]]],
	(* intra-declaration scratch compaction: inside a closed reduction loop (arenaWhnfCore or arenaLazyDelta), every
	   caller above only holds node ids <= baseNodes, so once scratch grows past the watermark with no new fvars or
	   stack frames live, only the subgraph of the loop's 1 or 2 roots above baseNodes is kept *)
	kfn[arenaCompactStep, Function[{m, baseNodes}, Module[{thresh = m["Part", hCompactThreshold], room = m["Part", hCap] - baseNodes},
		If[thresh > 0, thresh, Max[32768, Min[200000, Quotient[room, 4]]]]
	]]],
	kfn[arenaShouldCompactQ, Function[{m, compactAt, baseLctx, baseStack}, Module[{thresh = m["Part", hCompactThreshold]},
		If[arenaDebug == 1 || m["Part", hLctx] != baseLctx || m["Part", hStackTop] != baseStack, 0,
			If[thresh > 0,
				If[m["Part", hNodes] >= compactAt, 1, 0],
				If[4 m["Part", hNodes] >= 3 m["Part", hCap] && m["Part", hNodes] >= compactAt, 1, 0]
			]
		]
	]]],
	kfn[arenaShouldRollbackQ, Function[{m, baseNodes, baseStack, step}, Module[{thresh = m["Part", hCompactThreshold], cur = m["Part", hNodes]},
		If[arenaDebug == 1 || m["Part", hStackTop] != baseStack, 0,
			If[thresh > 0,
				If[cur - baseNodes >= step, 1, 0],
				If[4 cur >= 3 m["Part", hCap] && cur - baseNodes >= step, 1, 0]
			]
		]
	]]],
	(* re-insert surviving scratch nodes (hNodeMark + 1 .. baseNodes) and scratch levels into their hash-cons tables under
	   epoch, and preserve live whnf/core/infer cache entries whose keys and values both stay <= baseNodes *)
	kfn[arenaReinsertScratch, Function[{m, baseNodes, oldEpoch, epoch}, Module[
		{
			nodeBase = m["Part", hNodeBase], tableBase = m["Part", hTableBase], tableMask = m["Part", hTableMask],
			levelBase = m["Part", hLevelBase], levelTableBase = m["Part", hLevelTableBase], levelMask = m["Part", hLevelTableMask],
			whnfBase = m["Part", hWhnfBase], coreBase = m["Part", hCoreBase], inferBase = m["Part", hInferBase], inferOnlyBase = m["Part", hInferOnlyBase],
			newStamp = stampUnit epoch, cell = 0, tag = 0, a = 0, b = 0, c = 0, h = 0, id = 0, k = 0, v = 0
		},
		Do[
			cell = nodeBase + 6 k - 6;
			tag = m["Part", cell + 1]; a = m["Part", cell + 2]; b = m["Part", cell + 3]; c = m["Part", cell + 4];
			h = BitAnd[tag * 1000003 + BitAnd[a, mask40], mask40];
			h = BitAnd[h * 1000003 + BitAnd[b, mask40], mask40];
			h = BitAnd[h * 1000003 + BitAnd[c, mask40], mask40];
			h = BitAnd[BitXor[h, BitShiftRight[h, 17]], tableMask];
			While[True,
				id = m["Part", tableBase + 1 + h];
				If[id == 0 || (id >= stampUnit && BitShiftRight[id, 32] != epoch), Break[]];
				h = BitAnd[h + 1, tableMask]
			];
			m["SetPart", tableBase + 1 + h, k + newStamp];
			v = m["Part", whnfBase + k];
			If[v >= stampUnit && BitShiftRight[v, 32] == oldEpoch && BitAnd[v, stampMask] <= baseNodes, m["SetPart", whnfBase + k, BitAnd[v, stampMask] + newStamp]];
			v = m["Part", coreBase + k];
			If[v >= stampUnit && BitShiftRight[v, 32] == oldEpoch && BitAnd[v, stampMask] <= baseNodes, m["SetPart", coreBase + k, BitAnd[v, stampMask] + newStamp]];
			v = m["Part", inferBase + k];
			If[v >= stampUnit && BitShiftRight[v, 32] == oldEpoch && BitAnd[v, stampMask] <= baseNodes, m["SetPart", inferBase + k, BitAnd[v, stampMask] + newStamp]];
			v = m["Part", inferOnlyBase + k];
			If[v >= stampUnit && BitShiftRight[v, 32] == oldEpoch && BitAnd[v, stampMask] <= baseNodes, m["SetPart", inferOnlyBase + k, BitAnd[v, stampMask] + newStamp]],
			{k, m["Part", hNodeMark] + 1, baseNodes}
		];
		Do[
			cell = levelBase + 4 k - 4;
			tag = m["Part", cell + 1]; a = m["Part", cell + 2]; b = m["Part", cell + 3];
			h = BitAnd[tag * 1000003 + BitAnd[a, mask40], mask40];
			h = BitAnd[h * 1000003 + BitAnd[b, mask40], mask40];
			h = BitAnd[BitXor[h, BitShiftRight[h, 17]], levelMask];
			While[True,
				id = m["Part", levelTableBase + 1 + h];
				If[id == 0 || (id >= stampUnit && BitShiftRight[id, 32] != epoch), Break[]];
				h = BitAnd[h + 1, levelMask]
			];
			m["SetPart", levelTableBase + 1 + h, k + newStamp],
			{k, m["Part", hLevelMark] + 1, m["Part", hLevels]}
		];
		1
	]]],
	(* zero-root scratch rollback: after a completed check (arenaCheckHasType, arenaSpineType argument check, or
	   arenaIsDefEq) that returns no node id > baseNodes and no fvar > baseLctx, reclaim scratch nodes and local-context
	   entries made since baseNodes/baseLctx *)
	kfn[arenaRollbackScratch, Function[{m, baseNodes, baseLctx}, Module[
		{oldEpoch = m["Part", hEpoch], epoch = m["Part", hEpoch] + 1, oldNodes = m["Part", hNodes]},
		If[epoch >= 1073741824, Return[1]];
		If[oldNodes - m["Part", hDeclarationStart] > m["Part", hScratchPeak], m["SetPart", hScratchPeak, oldNodes - m["Part", hDeclarationStart]]];
		m["SetPart", hEpoch, epoch];
		m["SetPart", hNodes, baseNodes];
		m["SetPart", hLctx, baseLctx];
		m["SetPart", hNodesMade, m["Part", hNodesMade] + oldNodes - baseNodes];
		arenaReinsertScratch[m, baseNodes, oldEpoch, epoch]
	]]],
	kfn[arenaCompactScratch, Function[{m, baseNodes, root1, root2}, Module[
		{
			baseStack = m["Part", hStackTop], stackCap = m["Part", hStackCap], stackBase = m["Part", hStackBase],
			markBase = m["Part", hMarkBase], nodeBase = m["Part", hNodeBase],
			mg = m["Part", hMarkGen] + 1, mgStamp = 0, postBase = 0, postCount = 0, dfsTop = 0, tupleBase = 0,
			cur = 0, id = 0, mark = 0, cell = 0, tag = 0, a = 0, b = 0, c = 0,
			mr1 = 0, mr2 = 0, nr1 = 0, nr2 = 0, oldEpoch = 0, epoch = 0, oldNodes = 0, nid = 0, i = 0
		},
		If[mg >= 1073741824, Return[arenaFail[m, eCapacity]]];
		m["SetPart", hMarkGen, mg];
		mgStamp = mg stampUnit;
		postBase = baseStack;
		dfsTop = stackCap;
		If[postBase + 8 >= dfsTop, Return[0]];
		If[root2 > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, root2]];
		If[root1 > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, root1]];
		While[dfsTop < stackCap,
			cur = m["Part", stackBase + 1 + dfsTop];
			dfsTop++;
			If[cur < 0,
				id = -cur;
				postCount++;
				If[postBase + 5 postCount + 16 >= dfsTop || baseNodes + postCount >= m["Part", hCap] - 16,
					Return[0]
				];
				m["SetPart", stackBase + 1 + postBase + postCount - 1, id];
				m["SetPart", markBase + id, mgStamp + postCount],
				mark = m["Part", markBase + cur];
				If[BitShiftRight[mark, 32] != mg,
					m["SetPart", markBase + cur, mgStamp];
					If[postBase + postCount + 8 >= dfsTop, Return[0]];
					dfsTop--;
					m["SetPart", stackBase + 1 + dfsTop, -cur];
					cell = nodeBase + 6 cur - 6;
					tag = m["Part", cell + 1]; a = m["Part", cell + 2]; b = m["Part", cell + 3]; c = m["Part", cell + 4];
					Which[
						tag == tApp || tag == tLam || tag == tPi,
							If[b > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, b]];
							If[a > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, a]],
						tag == tLet,
							If[c > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, c]];
							If[b > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, b]];
							If[a > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, a]],
						tag == tProj || tag == tLimbs,
							If[c > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, c]],
						tag == tBig,
							If[a > baseNodes, dfsTop--; m["SetPart", stackBase + 1 + dfsTop, a]]
					]
				]
			]
		];
		If[postBase + 5 postCount >= stackCap, Return[0]];
		tupleBase = postBase + postCount;
		Do[
			id = m["Part", stackBase + 1 + postBase + i];
			cell = nodeBase + 6 id - 6;
			tag = m["Part", cell + 1]; a = m["Part", cell + 2]; b = m["Part", cell + 3]; c = m["Part", cell + 4];
			Which[
				tag == tApp || tag == tLam || tag == tPi,
					If[a > baseNodes, a = -BitAnd[m["Part", markBase + a], stampMask]];
					If[b > baseNodes, b = -BitAnd[m["Part", markBase + b], stampMask]],
				tag == tLet,
					If[a > baseNodes, a = -BitAnd[m["Part", markBase + a], stampMask]];
					If[b > baseNodes, b = -BitAnd[m["Part", markBase + b], stampMask]];
					If[c > baseNodes, c = -BitAnd[m["Part", markBase + c], stampMask]],
				tag == tProj || tag == tLimbs,
					If[c > baseNodes, c = -BitAnd[m["Part", markBase + c], stampMask]],
				tag == tBig,
					If[a > baseNodes, a = -BitAnd[m["Part", markBase + a], stampMask]]
			];
			m["SetPart", stackBase + 1 + tupleBase + 4 i, tag];
			m["SetPart", stackBase + 1 + tupleBase + 4 i + 1, a];
			m["SetPart", stackBase + 1 + tupleBase + 4 i + 2, b];
			m["SetPart", stackBase + 1 + tupleBase + 4 i + 3, c],
			{i, 0, postCount - 1}
		];
		mr1 = If[root1 > baseNodes, -BitAnd[m["Part", markBase + root1], stampMask], root1];
		mr2 = If[root2 > baseNodes, -BitAnd[m["Part", markBase + root2], stampMask], root2];
		oldEpoch = m["Part", hEpoch];
		epoch = oldEpoch + 1;
		If[epoch >= 1073741824, Return[arenaFail[m, eCapacity]]];
		oldNodes = m["Part", hNodes];
		If[oldNodes - m["Part", hDeclarationStart] > m["Part", hScratchPeak], m["SetPart", hScratchPeak, oldNodes - m["Part", hDeclarationStart]]];
		m["SetPart", hEpoch, epoch];
		m["SetPart", hNodes, baseNodes];
		arenaReinsertScratch[m, baseNodes, oldEpoch, epoch];
		Do[
			tag = m["Part", stackBase + 1 + tupleBase + 4 i];
			a = m["Part", stackBase + 1 + tupleBase + 4 i + 1];
			b = m["Part", stackBase + 1 + tupleBase + 4 i + 2];
			c = m["Part", stackBase + 1 + tupleBase + 4 i + 3];
			Which[
				tag == tApp || tag == tLam || tag == tPi,
					If[a < 0, a = m["Part", stackBase + 1 + postBase - a - 1]];
					If[b < 0, b = m["Part", stackBase + 1 + postBase - b - 1]],
				tag == tLet,
					If[a < 0, a = m["Part", stackBase + 1 + postBase - a - 1]];
					If[b < 0, b = m["Part", stackBase + 1 + postBase - b - 1]];
					If[c < 0, c = m["Part", stackBase + 1 + postBase - c - 1]],
				tag == tProj || tag == tLimbs,
					If[c < 0, c = m["Part", stackBase + 1 + postBase - c - 1]],
				tag == tBig,
					If[a < 0, a = m["Part", stackBase + 1 + postBase - a - 1]]
			];
			nid = arenaMkNode[m, tag, a, b, c];
			If[nid == 0, Return[0]];
			m["SetPart", stackBase + 1 + postBase + i, nid],
			{i, 0, postCount - 1}
		];
		m["SetPart", hNodesMade, m["Part", hNodesMade] + oldNodes - m["Part", hNodes]];
		nr1 = If[mr1 < 0, m["Part", stackBase + 1 + postBase - mr1 - 1], mr1];
		nr2 = If[mr2 < 0, m["Part", stackBase + 1 + postBase - mr2 - 1], mr2];
		m["SetPart", hLazyX, nr1];
		m["SetPart", hLazyY, nr2];
		1
	]]],

	(* ::Subsection:: *)
	(* Nodes *)

	kfn[arenaNodeAt, Function[{m, id, j}, If[arenaDebug == 1 && m["Part", m["Part", hNodeBase] + 6 id - 5] == tPoison,
		arenaFail[m, eScratchInvariant],
		m["Part", m["Part", hNodeBase] + 6 id - 6 + j]
	]]],
	kfn[arenaTagOf, Function[{m, id}, If[id < 1 || id > m["Part", hNodes], arenaFail[m, eIllFormed], arenaNodeAt[m, id, 1]]]],
	kfn[arenaF1Of, Function[{m, id}, If[id < 1 || id > m["Part", hNodes], arenaFail[m, eIllFormed], arenaNodeAt[m, id, 2]]]],
	kfn[arenaF2Of, Function[{m, id}, If[id < 1 || id > m["Part", hNodes], arenaFail[m, eIllFormed], arenaNodeAt[m, id, 3]]]],
	kfn[arenaF3Of, Function[{m, id}, If[id < 1 || id > m["Part", hNodes], arenaFail[m, eIllFormed], arenaNodeAt[m, id, 4]]]],
	kfn[arenaRangeOf, Function[{m, id}, If[id < 1 || id > m["Part", hNodes], arenaFail[m, eIllFormed], arenaNodeAt[m, id, 5]]]],
	kfn[arenaFlagsOf, Function[{m, id}, If[id < 1 || id > m["Part", hNodes], arenaFail[m, eIllFormed], arenaNodeAt[m, id, 6]]]],
	kfn[arenaMkNode, Function[{m, tag, a, b, c}, Module[
		{mask = m["Part", hTableMask], base = m["Part", hTableBase], epoch = m["Part", hEpoch], h = 0, id = 0, n = 0, range = 0, flags = 0, cell = 0},
		h = BitAnd[tag * 1000003 + BitAnd[a, mask40], mask40];
		h = BitAnd[h * 1000003 + BitAnd[b, mask40], mask40];
		h = BitAnd[h * 1000003 + BitAnd[c, mask40], mask40];
		h = BitAnd[BitXor[h, BitShiftRight[h, 17]], mask];
		While[True,
			id = m["Part", base + 1 + h];
			(* an empty slot, or one of a node of an epoch gone, is free *)
			If[id == 0 || (id >= stampUnit && BitShiftRight[id, 32] != epoch), Break[]];
			id = BitAnd[id, stampMask];
			If[arenaNodeAt[m, id, 1] == tag && arenaNodeAt[m, id, 2] == a && arenaNodeAt[m, id, 3] == b && arenaNodeAt[m, id, 4] == c, Return[id]];
			h = BitAnd[h + 1, mask]
		];
		n = m["Part", hNodes] + 1;
		If[n > m["Part", hCap], Return[arenaFail[m, eCapacity]]];
		Which[
			tag == tBVar, range = a + 1; flags = 0,
			tag == tSort, range = 0; flags = If[BitAnd[arenaLevelFlags[m, a], 1] == 1, 2, 0],
			tag == tConst, range = 0; flags = If[BitAnd[arenaLevelFlags[m, b], 1] == 1, 2, 0],
			tag == tApp, range = Max[arenaRangeOf[m, a], arenaRangeOf[m, b]]; flags = BitOr[arenaFlagsOf[m, a], arenaFlagsOf[m, b]],
			tag == tLam || tag == tPi, range = Max[arenaRangeOf[m, a], arenaRangeOf[m, b] - 1, 0]; flags = BitOr[arenaFlagsOf[m, a], arenaFlagsOf[m, b]],
			tag == tLet, range = Max[arenaRangeOf[m, a], arenaRangeOf[m, b], arenaRangeOf[m, c] - 1, 0]; flags = BitOr[BitOr[arenaFlagsOf[m, a], arenaFlagsOf[m, b]], arenaFlagsOf[m, c]],
			tag == tProj, range = arenaRangeOf[m, c]; flags = arenaFlagsOf[m, c],
			tag == tFVar, range = 0; flags = 1,
			True, range = 0; flags = 0
		];
		cell = m["Part", hNodeBase] + 6 n - 6;
		m["SetPart", cell + 1, tag];
		m["SetPart", cell + 2, a];
		m["SetPart", cell + 3, b];
		m["SetPart", cell + 4, c];
		m["SetPart", cell + 5, range];
		m["SetPart", cell + 6, flags];
		m["SetPart", base + 1 + h, n + stampUnit epoch];
		(* a new node is its own class's root *)
		m["SetPart", m["Part", hParentBase] + n, 0];
		m["SetPart", hNodes, n];
		n
	]]],
	kfn[arenaMkApp, Function[{m, f, a}, If[f < 1 || a < 1, 0, arenaMkNode[m, tApp, f, a, 0]]]],
	kfn[arenaMkBinder, Function[{m, tag, d, b}, If[d < 1 || b < 1, 0, arenaMkNode[m, tag, d, b, 0]]]],
	kfn[arenaMkLet, Function[{m, t, v, b}, If[t < 1 || v < 1 || b < 1, 0, arenaMkNode[m, tLet, t, v, b]]]],
	kfn[arenaMkProj, Function[{m, s, i, t}, If[t < 1, 0, arenaMkNode[m, tProj, s, i, t]]]],
	kfn[arenaMkConst, Function[{m, c, ls}, If[ls < 1, 0, arenaMkNode[m, tConst, c, ls, 0]]]],

	(* ::Subsection:: *)
	(* Universe levels, canonical: a component, or a maximum of components sorted by base, as TypeTheory's normalizeLevel *)

	kfn[arenaLevelAt, Function[{m, l, j}, If[arenaDebug == 1 && m["Part", m["Part", hLevelBase] + 4 l - 3] == lPoison,
		arenaFail[m, eScratchInvariant],
		m["Part", m["Part", hLevelBase] + 4 l - 4 + j]
	]]],
	kfn[arenaLtagOf, Function[{m, l}, If[l < 1, 0, arenaLevelAt[m, l, 1]]]],
	kfn[arenaLa, Function[{m, l}, If[l < 1, 0, arenaLevelAt[m, l, 2]]]],
	kfn[arenaLb, Function[{m, l}, If[l < 1, 0, arenaLevelAt[m, l, 3]]]],
	kfn[arenaLevelFlags, Function[{m, l}, If[l < 1, 0, arenaLevelAt[m, l, 4]]]],
	kfn[arenaMkLevel, Function[{m, tag, a, b}, Module[
		{mask = m["Part", hLevelTableMask], base = m["Part", hLevelTableBase], epoch = m["Part", hEpoch], h = 0, id = 0, n = 0, flags = 0, cell = 0},
		h = BitAnd[tag * 1000003 + BitAnd[a, mask40], mask40];
		h = BitAnd[h * 1000003 + BitAnd[b, mask40], mask40];
		h = BitAnd[BitXor[h, BitShiftRight[h, 17]], mask];
		While[True,
			id = m["Part", base + 1 + h];
			If[id == 0 || (id >= stampUnit && BitShiftRight[id, 32] != epoch), Break[]];
			id = BitAnd[id, stampMask];
			If[arenaLevelAt[m, id, 1] == tag && arenaLevelAt[m, id, 2] == a && arenaLevelAt[m, id, 3] == b, Return[id]];
			h = BitAnd[h + 1, mask]
		];
		n = m["Part", hLevels] + 1;
		If[n > m["Part", hLevelCap], Return[arenaFail[m, eLevelCapacity]]];
		flags = Which[
			tag == lParam, 1,
			tag == lSucc, arenaLevelFlags[m, a],
			tag == lMax || tag == lIMax || tag == lCons, BitOr[arenaLevelFlags[m, a], arenaLevelFlags[m, b]],
			True, 0
		];
		cell = m["Part", hLevelBase] + 4 n - 4;
		m["SetPart", cell + 1, tag];
		m["SetPart", cell + 2, a];
		m["SetPart", cell + 3, b];
		m["SetPart", cell + 4, flags];
		m["SetPart", base + 1 + h, n + stampUnit epoch];
		m["SetPart", hLevels, n];
		n
	]]],
	(* the components of canonical l, each {base, offset} with base 0 for a constant, extra added to each offset, pushed on the stack *)
	kfn[arenaPushComponents, Function[{m, l, extra}, Module[{t = arenaLtagOf[m, l], s = 0},
		Which[
			t == lMax, arenaPushComponents[m, arenaLa[m, l], extra] + arenaPushComponents[m, arenaLb[m, l], extra],
			t == lConst || t == lParam || t == lIMax || t == lSucc,
				s = arenaReserve[m, 2];
				If[s < 0, Return[0]];
				Which[
					t == lConst, arenaStackSet[m, s, 0]; arenaStackSet[m, s + 1, arenaLa[m, l] + extra],
					t == lSucc, arenaStackSet[m, s, arenaLa[m, l]]; arenaStackSet[m, s + 1, arenaLb[m, l] + extra],
					True, arenaStackSet[m, s, l]; arenaStackSet[m, s + 1, extra]
				];
				1,
			True, 0
		]
	]]],
	(* the canonical level of the count components on the stack from start, as CoreTerms.wl's mergeComponents and fromComponents *)
	kfn[arenaFromComponents, Function[{m, start, count}, Module[{constant = 0, i = 0, j = 0, q = 0, kept = 0, b = 0, o = 0, keepConstant = 1, result = 0, k = 0},
		Do[If[arenaStackGet[m, start + 2 i] == 0, constant = Max[constant, arenaStackGet[m, start + 2 i + 1]]], {i, 0, count - 1}];
		Do[
			b = arenaStackGet[m, start + 2 i];
			o = arenaStackGet[m, start + 2 i + 1];
			If[b != 0,
				j = 0;
				While[j < kept && arenaStackGet[m, start + 2 j] < b, j++];
				If[j < kept && arenaStackGet[m, start + 2 j] == b,
					If[o > arenaStackGet[m, start + 2 j + 1], arenaStackSet[m, start + 2 j + 1, o]],
					Do[arenaStackSet[m, start + 2 q, arenaStackGet[m, start + 2 q - 2]]; arenaStackSet[m, start + 2 q + 1, arenaStackGet[m, start + 2 q - 1]], {q, kept, j + 1, -1}];
					arenaStackSet[m, start + 2 j, b];
					arenaStackSet[m, start + 2 j + 1, o];
					kept++
				]
			],
			{i, 0, count - 1}
		];
		Do[If[arenaStackGet[m, start + 2 i + 1] >= constant, keepConstant = 0], {i, 0, kept - 1}];
		Do[
			b = arenaStackGet[m, start + 2 i];
			o = arenaStackGet[m, start + 2 i + 1];
			k = If[o == 0, b, arenaMkLevel[m, lSucc, b, o]];
			result = If[result == 0, k, arenaMkLevel[m, lMax, k, result]],
			{i, kept - 1, 0, -1}
		];
		If[keepConstant == 1,
			k = arenaMkLevel[m, lConst, constant, 0];
			result = If[result == 0, k, arenaMkLevel[m, lMax, k, result]]
		];
		result
	]]],
	kfn[arenaLevelSucc, Function[{m, l, k}, Module[{top = m["Part", hStackTop], count = 0, r = 0},
		If[k == 0, Return[l]];
		count = arenaPushComponents[m, l, k];
		r = arenaFromComponents[m, top, count];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaLevelMax, Function[{m, a, b}, Module[{top = m["Part", hStackTop], count = 0, r = 0},
		If[a == b, Return[a]];
		count = arenaPushComponents[m, a, 0];
		count = count + arenaPushComponents[m, b, 0];
		r = arenaFromComponents[m, top, count];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaLevelNeverZero, Function[{m, l}, Module[{t = arenaLtagOf[m, l]},
		Which[
			t == lConst, If[arenaLa[m, l] > 0, 1, 0],
			t == lSucc, If[arenaLb[m, l] > 0, 1, 0],
			t == lMax, If[arenaLevelNeverZero[m, arenaLa[m, l]] == 1, 1, arenaLevelNeverZero[m, arenaLb[m, l]]],
			True, 0
		]
	]]],
	(* the largest constant or offset among the components of b *)
	kfn[arenaLevelFloor, Function[{m, b}, Module[{t = arenaLtagOf[m, b]},
		Which[
			t == lConst, arenaLa[m, b],
			t == lSucc, arenaLb[m, b],
			t == lMax, Max[arenaLevelFloor[m, arenaLa[m, b]], arenaLevelFloor[m, arenaLb[m, b]]],
			True, 0
		]
	]]],
	kfn[arenaHasComponent, Function[{m, b, base, offset}, Module[{t = arenaLtagOf[m, b]},
		Which[
			t == lParam || t == lIMax, If[b == base && offset <= 0, 1, 0],
			t == lSucc, If[arenaLa[m, b] == base && arenaLb[m, b] >= offset, 1, 0],
			t == lMax, If[arenaHasComponent[m, arenaLa[m, b], base, offset] == 1, 1, arenaHasComponent[m, arenaLb[m, b], base, offset]],
			True, 0
		]
	]]],
	kfn[arenaComponentLessEqual, Function[{m, base, offset, b},
		Which[
			base == 0, If[offset <= arenaLevelFloor[m, b], 1, 0],
			arenaHasComponent[m, b, base, offset] == 1, 1,
			arenaLtagOf[m, base] == lIMax,
				If[arenaLevelLessEqual[m, arenaLevelSucc[m, arenaLa[m, base], offset], b] == 1, arenaLevelLessEqual[m, arenaLevelSucc[m, arenaLb[m, base], offset], b], 0],
			True, 0
		]
	]],
	kfn[arenaLevelLessEqual, Function[{m, a, b}, Module[{t = arenaLtagOf[m, a]},
		Which[
			t == lConst, arenaComponentLessEqual[m, 0, arenaLa[m, a], b],
			t == lParam || t == lIMax, arenaComponentLessEqual[m, a, 0, b],
			t == lSucc, arenaComponentLessEqual[m, arenaLa[m, a], arenaLb[m, a], b],
			t == lMax, If[arenaLevelLessEqual[m, arenaLa[m, a], b] == 1, arenaLevelLessEqual[m, arenaLb[m, a], b], 0],
			True, 0
		]
	]]],
	kfn[arenaLevelIMax, Function[{m, a, b},
		Which[
			arenaLtagOf[m, b] == lConst && arenaLa[m, b] == 0, b,
			arenaLevelNeverZero[m, b] == 1, arenaLevelMax[m, a, b],
			arenaLevelLessEqual[m, a, arenaLevelMax[m, b, m["Part", hLevelOne]]] == 1, b,
			True, arenaMkLevel[m, lIMax, a, b]
		]
	]],
	kfn[arenaParamValue, Function[{m, p, params, levels}, Module[{ps = params, ls = levels},
		While[arenaLtagOf[m, ps] == lCons,
			If[arenaLa[m, ps] == p, Return[If[arenaLtagOf[m, ls] == lCons, arenaLa[m, ls], p]]];
			ps = arenaLb[m, ps];
			ls = arenaLb[m, ls]
		];
		p
	]]],
	kfn[arenaInstLevel, Function[{m, l, params, levels}, Module[{t = arenaLtagOf[m, l]},
		If[BitAnd[arenaLevelFlags[m, l], 1] == 0, Return[l]];
		Which[
			t == lParam, arenaParamValue[m, l, params, levels],
			t == lSucc, arenaLevelSucc[m, arenaInstLevel[m, arenaLa[m, l], params, levels], arenaLb[m, l]],
			t == lIMax, arenaLevelIMax[m, arenaInstLevel[m, arenaLa[m, l], params, levels], arenaInstLevel[m, arenaLb[m, l], params, levels]],
			t == lMax, arenaLevelMax[m, arenaInstLevel[m, arenaLa[m, l], params, levels], arenaInstLevel[m, arenaLb[m, l], params, levels]],
			t == lCons, arenaMkLevel[m, lCons, arenaInstLevel[m, arenaLa[m, l], params, levels], arenaInstLevel[m, arenaLb[m, l], params, levels]],
			True, l
		]
	]]],
	kfn[arenaLevelListLength, Function[{m, ls}, Module[{x = ls, k = 0}, While[arenaLtagOf[m, x] == lCons, k++; x = arenaLb[m, x]]; k]]],

	(* ::Subsection:: *)
	(* Memo of the walks, by generation; the universe instantiation cache; the failure table; union-find *)

	kfn[arenaNewGen, Function[{m}, Module[{g = m["Part", hGen] + 1}, m["SetPart", hGen, g]; g]]],
	(* the slot holding the keys in generation gen as 1 + h, or the free slot for them as -1 - h, or 0 after recording eCapacity *)
	kfn[arenaMemoSlot, Function[{m, k1, k2, gen}, Module[{mask = m["Part", hMemoMask], base = m["Part", hMemoBase], h = 0, cell = 0},
		h = BitAnd[BitAnd[k1, mask30] * 1000003 + BitAnd[k2, mask30] * 1000033, mask40];
		h = BitAnd[BitXor[h, BitShiftRight[h, 15]] * 1000037, mask40];
		h = BitAnd[BitXor[h, BitShiftRight[h, 17]], mask];
		Do[
			cell = base + 4 h;
			If[m["Part", cell + 3] != gen, Return[-1 - h]];
			If[m["Part", cell + 1] == k1 && m["Part", cell + 2] == k2, Return[1 + h]];
			h = BitAnd[h + 1, mask],
			{128}
		];
		arenaFail[m, eCapacity]
	]]],
	kfn[arenaMemoValue, Function[{m, slot}, m["Part", m["Part", hMemoBase] + 4 (slot - 1) + 4]]],
	kfn[arenaMemoStore, Function[{m, slot, k1, k2, gen, v}, Module[{cell = 0},
		If[slot < 0,
			cell = m["Part", hMemoBase] + 4 (-1 - slot);
			m["SetPart", cell + 1, k1];
			m["SetPart", cell + 2, k2];
			m["SetPart", cell + 3, gen];
			m["SetPart", cell + 4, v]
		];
		v
	]]],
	(* a slot that is empty, or written in an epoch gone, is free and ends the search: within an epoch a slot only goes
	   from free to taken, so no entry of this epoch lies beyond a free slot; a permanent entry written beyond a slot of
	   this epoch is lost when the epoch ends, which the debug build counts *)
	kfn[arenaUnivSlot, Function[{m, k1, k2, k3}, Module[{mask = m["Part", hUnivMask], base = m["Part", hUnivBase], epoch = m["Part", hEpoch], h = 0, cell = 0, key = 0},
		h = BitAnd[BitAnd[k1, mask40] * 1000003 + BitAnd[k2, mask40], mask40];
		h = BitAnd[h * 1000003 + BitAnd[k3, mask40], mask40];
		h = BitAnd[BitXor[h, BitShiftRight[h, 15]], mask];
		If[arenaDebug == 1, m["SetPart", hProbePassed, 0]];
		Do[
			cell = base + 4 h;
			key = m["Part", cell + 1];
			If[key == 0 || (key >= stampUnit && BitShiftRight[key, 32] != epoch), Return[-1 - h]];
			If[BitAnd[key, stampMask] == k1 && m["Part", cell + 2] == k2 && m["Part", cell + 3] == k3, Return[1 + h]];
			If[arenaDebug == 1 && key >= stampUnit, m["SetPart", hProbePassed, 1]];
			h = BitAnd[h + 1, mask],
			{64}
		];
		0
	]]],
	kfn[arenaUnivValue, Function[{m, slot}, m["Part", m["Part", hUnivBase] + 4 (slot - 1) + 4]]],
	kfn[arenaUnivStore, Function[{m, slot, k1, k2, k3, v}, Module[{cell = 0, permanent = 0},
		If[slot < 0 && v > 0,
			cell = m["Part", hUnivBase] + 4 (-1 - slot);
			permanent = If[k1 <= m["Part", hNodeMark] && v <= m["Part", hNodeMark] && k2 <= m["Part", hLevelMark] && k3 <= m["Part", hLevelMark], 1, 0];
			If[arenaDebug == 1 && permanent == 1 && m["Part", hProbePassed] == 1, m["SetPart", hLostEntries, m["Part", hLostEntries] + 1]];
			m["SetPart", cell + 1, If[permanent == 1, k1, k1 + stampUnit m["Part", hEpoch]]];
			m["SetPart", cell + 2, k2];
			m["SetPart", cell + 3, k3];
			m["SetPart", cell + 4, v]
		];
		v
	]]],
	kfn[arenaFailSlot, Function[{m, x, y}, Module[{mask = m["Part", hFailMask], base = m["Part", hFailBase], epoch = m["Part", hEpoch], h = 0, cell = 0, key = 0},
		h = BitAnd[BitAnd[x, mask40] * 1000003 + BitAnd[y, mask40], mask40];
		h = BitAnd[BitXor[h, BitShiftRight[h, 15]], mask];
		If[arenaDebug == 1, m["SetPart", hProbePassed, 0]];
		Do[
			cell = base + 2 h;
			key = m["Part", cell + 1];
			If[key == 0 || (key >= stampUnit && BitShiftRight[key, 32] != epoch), Return[-1 - h]];
			If[BitAnd[key, stampMask] == x && m["Part", cell + 2] == y, Return[1 + h]];
			If[arenaDebug == 1 && key >= stampUnit, m["SetPart", hProbePassed, 1]];
			h = BitAnd[h + 1, mask],
			{64}
		];
		0
	]]],
	kfn[arenaFailInsert, Function[{m, x, y}, Module[{slot = arenaFailSlot[m, x, y], cell = 0, permanent = 0},
		If[slot < 0,
			cell = m["Part", hFailBase] + 2 (-1 - slot);
			permanent = If[x <= m["Part", hNodeMark] && y <= m["Part", hNodeMark], 1, 0];
			If[arenaDebug == 1 && permanent == 1 && m["Part", hProbePassed] == 1, m["SetPart", hLostEntries, m["Part", hLostEntries] + 1]];
			m["SetPart", cell + 1, If[permanent == 1, x, x + stampUnit m["Part", hEpoch]]];
			m["SetPart", cell + 2, y]
		];
		0
	]]],
	kfn[arenaFindRoot, Function[{m, a}, Module[{base = m["Part", hParentBase], x = a, p = 0, g = 0},
		While[True,
			p = m["Part", base + x];
			If[p == 0, Return[x]];
			g = m["Part", base + p];
			If[arenaDebug == 1 && (p >= x || (g != 0 && g >= p)), arenaFail[m, eScratchInvariant]; Return[x]];
			If[g == 0, Return[p]];
			m["SetPart", base + x, g];
			x = g
		];
		x
	]]],
	(* the lower index is the root, so a node's parent is always below it and path halving keeps it so: a node made
	   before checking began never points at one made while checking *)
	kfn[arenaUnite, Function[{m, a, b}, Module[{ra = arenaFindRoot[m, a], rb = arenaFindRoot[m, b]},
		Which[
			ra < rb, m["SetPart", m["Part", hParentBase] + rb, ra],
			rb < ra, m["SetPart", m["Part", hParentBase] + ra, rb]
		];
		1
	]]],

	(* ::Subsection:: *)
	(* The local context *)

	kfn[arenaNewFVar, Function[{m, type, value}, Module[{k = m["Part", hLctx] + 1, cell = 0},
		If[type < 1, Return[arenaFail[m, eIllFormed]]];
		If[k > m["Part", hLctxCap], Return[arenaFail[m, eLctxCapacity]]];
		m["SetPart", hLctx, k];
		cell = m["Part", hLctxBase] + 2 k - 2;
		m["SetPart", cell + 1, type];
		m["SetPart", cell + 2, value];
		arenaMkNode[m, tFVar, k, 0, 0]
	]]],
	kfn[arenaFvarType, Function[{m, k}, m["Part", m["Part", hLctxBase] + 2 k - 1]]],
	kfn[arenaFvarValue, Function[{m, k}, m["Part", m["Part", hLctxBase] + 2 k]]],

	(* ::Subsection:: *)
	(* Walks: substitution, lifting, abstraction, occurrence, universe instantiation; each distinct subterm once per call *)

	(* the loose bound variables depth, depth + 1, ... of e replaced by the k values on the stack from vs, the last for depth *)
	kfn[arenaInst, Function[{m, e, depth, vs, k, gen}, Module[{t = 0, slot = 0, r = 0, i = 0, v = 0},
		If[arenaRangeOf[m, e] <= depth, Return[e]];
		t = arenaTagOf[m, e];
		If[t == tBVar,
			i = arenaF1Of[m, e];
			If[i < depth + k,
				v = arenaStackGet[m, vs + k - 1 - (i - depth)];
				If[depth == 0 || arenaRangeOf[m, v] == 0, Return[v]];
				If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
				Return[arenaLeave[m, arenaLiftLoose[m, v, depth]]],
				Return[arenaMkNode[m, tBVar, i - k, 0, 0]]
			]
		];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, depth, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		If[slot > 0, Return[arenaLeave[m, arenaMemoValue[m, slot]]]];
		r = Which[
			t == tApp, arenaMkApp[m, arenaInst[m, arenaF1Of[m, e], depth, vs, k, gen], arenaInst[m, arenaF2Of[m, e], depth, vs, k, gen]],
			t == tLam || t == tPi, arenaMkBinder[m, t, arenaInst[m, arenaF1Of[m, e], depth, vs, k, gen], arenaInst[m, arenaF2Of[m, e], depth + 1, vs, k, gen]],
			t == tLet, arenaMkLet[m, arenaInst[m, arenaF1Of[m, e], depth, vs, k, gen], arenaInst[m, arenaF2Of[m, e], depth, vs, k, gen], arenaInst[m, arenaF3Of[m, e], depth + 1, vs, k, gen]],
			t == tProj, arenaMkProj[m, arenaF1Of[m, e], arenaF2Of[m, e], arenaInst[m, arenaF3Of[m, e], depth, vs, k, gen]],
			True, e
		];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, depth, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		arenaMemoStore[m, slot, e, depth, gen, r];
		arenaLeave[m, r]
	]]],
	kfn[arenaLift, Function[{m, e, amount, cutoff, gen}, Module[{t = 0, slot = 0, r = 0, i = 0},
		If[arenaRangeOf[m, e] <= cutoff, Return[e]];
		t = arenaTagOf[m, e];
		If[t == tBVar, i = arenaF1Of[m, e]; Return[arenaMkNode[m, tBVar, If[i >= cutoff, i + amount, i], 0, 0]]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, cutoff, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		If[slot > 0, Return[arenaLeave[m, arenaMemoValue[m, slot]]]];
		r = Which[
			t == tApp, arenaMkApp[m, arenaLift[m, arenaF1Of[m, e], amount, cutoff, gen], arenaLift[m, arenaF2Of[m, e], amount, cutoff, gen]],
			t == tLam || t == tPi, arenaMkBinder[m, t, arenaLift[m, arenaF1Of[m, e], amount, cutoff, gen], arenaLift[m, arenaF2Of[m, e], amount, cutoff + 1, gen]],
			t == tLet, arenaMkLet[m, arenaLift[m, arenaF1Of[m, e], amount, cutoff, gen], arenaLift[m, arenaF2Of[m, e], amount, cutoff, gen], arenaLift[m, arenaF3Of[m, e], amount, cutoff + 1, gen]],
			t == tProj, arenaMkProj[m, arenaF1Of[m, e], arenaF2Of[m, e], arenaLift[m, arenaF3Of[m, e], amount, cutoff, gen]],
			True, e
		];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, cutoff, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		arenaMemoStore[m, slot, e, cutoff, gen, r];
		arenaLeave[m, r]
	]]],
	kfn[arenaLiftLoose, Function[{m, e, amount}, If[amount == 0 || arenaRangeOf[m, e] == 0, e, arenaLift[m, e, amount, 0, arenaNewGen[m]]]]],
	kfn[arenaInstantiateValues, Function[{m, e, vs, k}, If[k == 0 || arenaRangeOf[m, e] == 0, e, arenaInst[m, e, 0, vs, k, arenaNewGen[m]]]]],
	kfn[arenaInstantiate1, Function[{m, e, v}, Module[{s = 0, r = 0},
		If[v < 1, Return[arenaFail[m, eIllFormed]]];
		If[arenaRangeOf[m, e] == 0, Return[e]];
		s = arenaReserve[m, 1];
		If[s < 0, Return[0]];
		arenaStackSet[m, s, v];
		r = arenaInst[m, e, 0, s, 1, arenaNewGen[m]];
		arenaRestore[m, s];
		r
	]]],
	kfn[arenaAbst, Function[{m, e, fv, depth, gen}, Module[{t = 0, slot = 0, r = 0},
		If[BitAnd[arenaFlagsOf[m, e], 1] == 0, Return[e]];
		t = arenaTagOf[m, e];
		If[t == tFVar, Return[If[arenaF1Of[m, e] == fv, arenaMkNode[m, tBVar, depth, 0, 0], e]]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, depth, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		If[slot > 0, Return[arenaLeave[m, arenaMemoValue[m, slot]]]];
		r = Which[
			t == tApp, arenaMkApp[m, arenaAbst[m, arenaF1Of[m, e], fv, depth, gen], arenaAbst[m, arenaF2Of[m, e], fv, depth, gen]],
			t == tLam || t == tPi, arenaMkBinder[m, t, arenaAbst[m, arenaF1Of[m, e], fv, depth, gen], arenaAbst[m, arenaF2Of[m, e], fv, depth + 1, gen]],
			t == tLet, arenaMkLet[m, arenaAbst[m, arenaF1Of[m, e], fv, depth, gen], arenaAbst[m, arenaF2Of[m, e], fv, depth, gen], arenaAbst[m, arenaF3Of[m, e], fv, depth + 1, gen]],
			t == tProj, arenaMkProj[m, arenaF1Of[m, e], arenaF2Of[m, e], arenaAbst[m, arenaF3Of[m, e], fv, depth, gen]],
			True, e
		];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, depth, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		arenaMemoStore[m, slot, e, depth, gen, r];
		arenaLeave[m, r]
	]]],
	kfn[arenaAbstractFVar, Function[{m, e, fvNode}, If[e < 1 || fvNode < 1, arenaFail[m, eIllFormed], arenaAbst[m, e, arenaF1Of[m, fvNode], 0, arenaNewGen[m]]]]],
	(* binary search for fvId in the strictly increasing fvIds[0..k-1] on the stack *)
	kfn[arenaFindFVarIndex, Function[{m, fvIds, k, fvId}, Module[{lo = 0, hi = k - 1, mid = 0, cur = 0},
		While[lo <= hi,
			mid = BitShiftRight[lo + hi, 1];
			cur = arenaStackGet[m, fvIds + mid];
			Which[
				cur == fvId, Return[mid],
				cur < fvId, lo = mid + 1,
				True, hi = mid - 1
			]
		];
		-1
	]]],
	kfn[arenaAbstMany, Function[{m, e, fvIds, k, fvMin, fvMax, depth, gen}, Module[{t = 0, slot = 0, r = 0, fvId = 0, idx = 0},
		If[BitAnd[arenaFlagsOf[m, e], 1] == 0, Return[e]];
		t = arenaTagOf[m, e];
		If[t == tFVar,
			fvId = arenaF1Of[m, e];
			If[fvId >= fvMin && fvId <= fvMax,
				idx = arenaFindFVarIndex[m, fvIds, k, fvId];
				Return[If[idx >= 0, arenaMkNode[m, tBVar, depth + (k - 1 - idx), 0, 0], e]],
				Return[e]
			]
		];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, depth, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		If[slot > 0, Return[arenaLeave[m, arenaMemoValue[m, slot]]]];
		r = Which[
			t == tApp, arenaMkApp[m, arenaAbstMany[m, arenaF1Of[m, e], fvIds, k, fvMin, fvMax, depth, gen], arenaAbstMany[m, arenaF2Of[m, e], fvIds, k, fvMin, fvMax, depth, gen]],
			t == tLam || t == tPi, arenaMkBinder[m, t, arenaAbstMany[m, arenaF1Of[m, e], fvIds, k, fvMin, fvMax, depth, gen], arenaAbstMany[m, arenaF2Of[m, e], fvIds, k, fvMin, fvMax, depth + 1, gen]],
			t == tLet, arenaMkLet[m, arenaAbstMany[m, arenaF1Of[m, e], fvIds, k, fvMin, fvMax, depth, gen], arenaAbstMany[m, arenaF2Of[m, e], fvIds, k, fvMin, fvMax, depth, gen], arenaAbstMany[m, arenaF3Of[m, e], fvIds, k, fvMin, fvMax, depth + 1, gen]],
			t == tProj, arenaMkProj[m, arenaF1Of[m, e], arenaF2Of[m, e], arenaAbstMany[m, arenaF3Of[m, e], fvIds, k, fvMin, fvMax, depth, gen]],
			True, e
		];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, depth, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		arenaMemoStore[m, slot, e, depth, gen, r];
		arenaLeave[m, r]
	]]],
	kfn[arenaAbstractFVars, Function[{m, e, fvIds, k}, If[e < 1, arenaFail[m, eIllFormed], If[k == 0 || BitAnd[arenaFlagsOf[m, e], 1] == 0, e, arenaAbstMany[m, e, fvIds, k, arenaStackGet[m, fvIds], arenaStackGet[m, fvIds + k - 1], 0, arenaNewGen[m]]]]]],
	(* single-pass lazy substitution of fvIds[0..k-1] -> vals[0..k-1] (each closed wrt bvars), memoizing resolved values *)
	kfn[arenaSubstWalk, Function[{m, e, fvIds, vals, resolved, k, fvMin, fvMax, gen}, Module[{t = 0, slot = 0, r = 0, fvId = 0, idx = 0, rv = 0},
		If[BitAnd[arenaFlagsOf[m, e], 1] == 0, Return[e]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, 0, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		If[slot > 0, Return[arenaLeave[m, arenaMemoValue[m, slot]]]];
		t = arenaTagOf[m, e];
		r = Which[
			t == tFVar,
				fvId = arenaF1Of[m, e];
				If[fvId >= fvMin && fvId <= fvMax,
					idx = arenaFindFVarIndex[m, fvIds, k, fvId];
					If[idx >= 0,
						rv = arenaStackGet[m, resolved + idx];
						If[rv == 0,
							rv = arenaSubstWalk[m, arenaStackGet[m, vals + idx], fvIds, vals, resolved, k, fvMin, fvMax, gen];
							If[rv == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
							arenaStackSet[m, resolved + idx, rv]
						];
						rv,
						e
					],
					e
				],
			t == tApp, arenaMkApp[m, arenaSubstWalk[m, arenaF1Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen], arenaSubstWalk[m, arenaF2Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen]],
			t == tLam || t == tPi, arenaMkBinder[m, t, arenaSubstWalk[m, arenaF1Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen], arenaSubstWalk[m, arenaF2Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen]],
			t == tLet, arenaMkLet[m, arenaSubstWalk[m, arenaF1Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen], arenaSubstWalk[m, arenaF2Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen], arenaSubstWalk[m, arenaF3Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen]],
			t == tProj, arenaMkProj[m, arenaF1Of[m, e], arenaF2Of[m, e], arenaSubstWalk[m, arenaF3Of[m, e], fvIds, vals, resolved, k, fvMin, fvMax, gen]],
			True, e
		];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, 0, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		arenaMemoStore[m, slot, e, 0, gen, r];
		arenaLeave[m, r]
	]]],
	kfn[arenaSubstFVars, Function[{m, e, fvIds, vals, resolved, k}, If[e < 1, arenaFail[m, eIllFormed], If[k == 0 || BitAnd[arenaFlagsOf[m, e], 1] == 0, e, arenaSubstWalk[m, e, fvIds, vals, resolved, k, arenaStackGet[m, fvIds], arenaStackGet[m, fvIds + k - 1], arenaNewGen[m]]]]]],
	kfn[arenaOcc, Function[{m, e, target, gen}, Module[{t = 0, slot = 0, r = 0},
		If[arenaRangeOf[m, e] <= target, Return[0]];
		t = arenaTagOf[m, e];
		If[t == tBVar, Return[If[arenaF1Of[m, e] == target, 1, 0]]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, target, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		If[slot > 0, Return[arenaLeave[m, arenaMemoValue[m, slot]]]];
		r = Which[
			t == tApp, If[arenaOcc[m, arenaF1Of[m, e], target, gen] == 1, 1, arenaOcc[m, arenaF2Of[m, e], target, gen]],
			t == tLam || t == tPi, If[arenaOcc[m, arenaF1Of[m, e], target, gen] == 1, 1, arenaOcc[m, arenaF2Of[m, e], target + 1, gen]],
			t == tLet, Which[arenaOcc[m, arenaF1Of[m, e], target, gen] == 1, 1, arenaOcc[m, arenaF2Of[m, e], target, gen] == 1, 1, True, arenaOcc[m, arenaF3Of[m, e], target + 1, gen]],
			t == tProj, arenaOcc[m, arenaF3Of[m, e], target, gen],
			True, 0
		];
		If[arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaMemoSlot[m, e, target, gen];
		If[slot == 0, Return[arenaLeave[m, 0]]];
		arenaMemoStore[m, slot, e, target, gen, r];
		arenaLeave[m, r]
	]]],
	kfn[arenaOccursBVar, Function[{m, e, target}, arenaOcc[m, e, target, arenaNewGen[m]]]],
	kfn[arenaInstUniv, Function[{m, e, params, levels}, Module[{t = 0, slot = 0, r = 0},
		If[BitAnd[arenaFlagsOf[m, e], 2] == 0, Return[e]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		slot = arenaUnivSlot[m, e, levels, params];
		If[slot > 0, Return[arenaLeave[m, arenaUnivValue[m, slot]]]];
		t = arenaTagOf[m, e];
		r = Which[
			t == tSort, arenaMkNode[m, tSort, arenaInstLevel[m, arenaF1Of[m, e], params, levels], 0, 0],
			t == tConst, arenaMkConst[m, arenaF1Of[m, e], arenaInstLevel[m, arenaF2Of[m, e], params, levels]],
			t == tApp, arenaMkApp[m, arenaInstUniv[m, arenaF1Of[m, e], params, levels], arenaInstUniv[m, arenaF2Of[m, e], params, levels]],
			t == tLam || t == tPi, arenaMkBinder[m, t, arenaInstUniv[m, arenaF1Of[m, e], params, levels], arenaInstUniv[m, arenaF2Of[m, e], params, levels]],
			t == tLet, arenaMkLet[m, arenaInstUniv[m, arenaF1Of[m, e], params, levels], arenaInstUniv[m, arenaF2Of[m, e], params, levels], arenaInstUniv[m, arenaF3Of[m, e], params, levels]],
			t == tProj, arenaMkProj[m, arenaF1Of[m, e], arenaF2Of[m, e], arenaInstUniv[m, arenaF3Of[m, e], params, levels]],
			True, e
		];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		slot = arenaUnivSlot[m, e, levels, params];
		arenaUnivStore[m, slot, e, levels, params, r];
		arenaLeave[m, r]
	]]],

	(* ::Subsection:: *)
	(* Spines and constants *)

	kfn[arenaSpineCount, Function[{m, e}, Module[{x = e, n = 0}, While[arenaTagOf[m, x] == tApp, n++; x = arenaF1Of[m, x]]; n]]],
	kfn[arenaSpineHead, Function[{m, e}, Module[{x = e}, While[arenaTagOf[m, x] == tApp, x = arenaF1Of[m, x]]; x]]],
	(* the n arguments of e's spine pushed on the stack, outermost first; their start *)
	kfn[arenaPushSpine, Function[{m, e, n}, Module[{s = arenaReserve[m, n], x = e, j = 0},
		If[s < 0, Return[-1]];
		Do[arenaStackSet[m, s + j, arenaF2Of[m, x]]; x = arenaF1Of[m, x], {j, n - 1, 0, -1}];
		s
	]]],
	kfn[arenaApplyArgs, Function[{m, f, s, count}, Module[{r = f, j = 0},
		Do[r = arenaMkApp[m, r, arenaStackGet[m, s + j]], {j, 0, count - 1}];
		r
	]]],
	kfn[arenaConstCell, Function[{m, c, col}, m["Part", m["Part", hConstBase] + cWidth (c - 1) + col]]],
	kfn[arenaFlatAt, Function[{m, i}, m["Part", m["Part", hFlatBase] + i]]],

	(* ::Subsection:: *)
	(* Reduction *)

	kfn[arenaToConstructorForm, Function[{m, e}, Module[{t = arenaTagOf[m, e]},
		Which[
			m["Part", hNatType] == 0 || (t != tLit && t != tBig), e,
			t == tLit && arenaF1Of[m, e] == 0, m["Part", hZeroNode],
			t == tLit, arenaMkApp[m, m["Part", hSuccNode], arenaMkNode[m, tLit, arenaF1Of[m, e] - 1, 0, 0]],
			True, arenaMkApp[m, m["Part", hSuccNode], arenaBigResult[m, arenaBigOperation[m, 2, e, arenaMkNode[m, tLit, 1, 0, 0], 2]]]
		]
	]]],
	kfn[arenaWhnfStep, Function[{m, e, unfold}, Module[{n = arenaSpineCount[m, e], h = arenaSpineHead[m, e], s = 0, t = 0, r = e, c = 0, b = 0, v = 0, top = m["Part", hStackTop]},
		t = arenaTagOf[m, h];
		If[n == 0 && (t == tSort || t == tPi || t == tLam || t == tLit || t == tBig || t == tBVar), Return[e]];
		s = arenaPushSpine[m, e, n];
		If[s < 0, Return[0]];
		r = Which[
			t == tLam,
				c = 0;
				b = h;
				While[c < n && arenaTagOf[m, b] == tLam, b = arenaF2Of[m, b]; c++];
				arenaApplyArgs[m, arenaInstantiateValues[m, b, s, c], s + c, n - c],
			t == tLet, arenaApplyArgs[m, arenaInstantiate1[m, arenaF3Of[m, h], arenaF2Of[m, h]], s, n],
			t == tConst, arenaReduceConstant[m, e, h, s, n, unfold],
			t == tProj, arenaReduceProjection[m, e, h, s, n],
			t == tFVar, v = arenaFvarValue[m, arenaF1Of[m, h]]; If[v != 0, arenaApplyArgs[m, v, s, n], e],
			True, e
		];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaWhnfCore, Function[{m, e, unfold}, Module[{cacheBase = 0, cached = 0, r = e, next = 0, baseNodes = 0, baseLctx = 0, baseStack = 0, compactStep = 0, compactAt = 0},
		If[e < 1 || e > m["Part", hNodes], Return[arenaFail[m, eIllFormed]]];
		cacheBase = If[unfold == 1, m["Part", hWhnfBase], m["Part", hCoreBase]];
		cached = m["Part", cacheBase + e];
		If[cached != 0 && arenaLiveQ[m, cached] == 1, Return[BitAnd[cached, stampMask]]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		m["SetPart", hWhnfCalls, m["Part", hWhnfCalls] + 1];
		baseNodes = m["Part", hNodes];
		baseLctx = m["Part", hLctx];
		baseStack = m["Part", hStackTop];
		compactStep = arenaCompactStep[m, baseNodes];
		compactAt = baseNodes + compactStep;
		While[True,
			next = arenaWhnfStep[m, r, unfold];
			If[next == r || next == 0, Break[]];
			r = next;
			If[arenaShouldCompactQ[m, compactAt, baseLctx, baseStack] == 1,
				If[arenaCompactScratch[m, baseNodes, r, 0] == 1,
					r = m["Part", hLazyX];
					compactAt = m["Part", hNodes] + compactStep,
					If[arenaFailed[m] == 1, next = 0; Break[]];
					compactAt = m["Part", hNodes] + compactStep
				]
			]
		];
		If[next == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		m["SetPart", cacheBase + e, arenaStamped[m, e, r]];
		arenaLeave[m, r]
	]]],
	kfn[arenaWhnf, Function[{m, e}, arenaWhnfCore[m, e, 1]]],
	kfn[arenaReduceConstant, Function[{m, e, h, s, n, unfold}, Module[{c = arenaF1Of[m, h], ls = arenaF2Of[m, h], role = 0, kind = 0, lit = 0},
		(* A role is used only where every argument is a literal (arenaLiteralOperation), and this kernel has no rule that
		   reads a sum by its offset. The check of a registration rests on both: its equations with a variable in every
		   application come here as theorems (registrationEquationRecords in NaturalNumbers.wl) and are checked with the role
		   already set, which is sound only while an open application is reduced by unfolding its definition. A change
		   that uses a role on an open term must first make a role active only from its registration's place in the order;
		   the tests "The-compiled-kernel-alone-refuses-a-different-function-for-each-role" fail if it does not. *)
		kind = arenaConstCell[m, c, cKind];
		role = arenaConstCell[m, c, cNatRole];
		If[role != 0 && (unfold == 1 || kind != kDefinition),
			lit = arenaLiteralOperation[m, c, role, s, n];
			If[lit != 0, Return[lit]];
			If[arenaFailed[m] == 1, Return[0]]
		];
		Which[
			kind == kDefinition, If[unfold == 1, arenaApplyArgs[m, arenaInstUniv[m, arenaConstCell[m, c, cValue], arenaConstCell[m, c, cParams], ls], s, n], e],
			kind == kRecursor, arenaReduceRecursor[m, e, c, ls, s, n],
			kind == kQuotient, arenaReduceQuotient[m, e, c, s, n],
			True, e
		]
	]]],
	(* the number a computes to, a successor of a number or a literal, as its literal node: tLit below 2^62, tBig from it;
	   0 where it is none *)
	kfn[arenaLiteralNode, Function[{m, a}, Module[{t = arenaWhnf[m, a], succs = 0, succNode = m["Part", hSuccNode], tag = 0},
		While[arenaTagOf[m, t] == tApp && arenaF1Of[m, t] == succNode,
			succs = succs + 1;
			t = arenaWhnf[m, arenaF2Of[m, t]]
		];
		tag = arenaTagOf[m, t];
		Which[
			t == m["Part", hZeroNode] && t != 0, arenaMkNode[m, tLit, succs, 0, 0],
			tag != tLit && tag != tBig, 0,
			succs == 0, t,
			tag == tLit && arenaF1Of[m, t] < litLimit - succs, arenaMkNode[m, tLit, arenaF1Of[m, t] + succs, 0, 0],
			True, arenaBigResult[m, arenaBigOperation[m, 1, t, arenaMkNode[m, tLit, succs, 0, 0], 2]]
		]
	]]],
	(* -2 where the power reaches 2^62, for the limbs to compute *)
	kfn[arenaLiteralPower, Function[{m, x, y}, Module[{r = 1, b = x, e = y},
		If[x <= 1, Return[x]];
		While[e > 0,
			If[BitAnd[e, 1] == 1, If[r > Quotient[litLimit - 1, b], Return[-2]]; r = r b];
			e = BitShiftRight[e, 1];
			If[e > 0, If[b > Quotient[litLimit - 1, b], Return[-2]]; b = b b]
		];
		r
	]]],
	kfn[arenaLiteralGCD, Function[{m, x, y}, Module[{a = x, b = y, t = 0}, While[b != 0, t = Mod[a, b]; a = b; b = t]; a]]],
	kfn[arenaLiteralLog2, Function[{m, x}, Module[{a = x, k = -1}, While[a > 0, a = BitShiftRight[a, 1]; k++]; k]]],
	(* an operation registered for the natural numbers on literal arguments: 0 where it does not compute, which unfolds it.
	   Two literals below 2^62 compute as machine integers while the result stays below; any other, or one that reaches
	   2^62, computes on limbs (arenaBigOperation), exactly, up to limbCap limbs, past which the check ends with
	   eLiteralOverflow and the record is left to the kernel of TypeChecking.wl *)
	kfn[arenaLiteralOperation, Function[{m, c, role, s, n}, Module[{arity = If[role == 8, 1, 2], x = 0, y = 0, xv = 0, yv = 0, r = -1},
		If[n != arity, Return[0]];
		If[arity == 2, y = arenaLiteralNode[m, arenaStackGet[m, s + 1]]; If[y == 0, Return[0]]];
		x = arenaLiteralNode[m, arenaStackGet[m, s]];
		If[x == 0, Return[0]];
		If[ arenaTagOf[m, x] == tLit && (arity == 1 || arenaTagOf[m, y] == tLit),
			xv = arenaF1Of[m, x];
			yv = If[arity == 2, arenaF1Of[m, y], 0];
			r = Which[
				role == 1, If[xv >= litLimit - yv, -2, xv + yv],
				role == 2, Max[xv - yv, 0],
				role == 3, If[xv != 0 && yv > Quotient[litLimit - 1, xv], -2, xv yv],
				role == 4, Which[yv == 0, 1, xv <= 1, xv, yv >= 16777216, -3, True, arenaLiteralPower[m, xv, yv]],
				role == 5, If[yv == 0, 0, Quotient[xv, yv]],
				role == 6, If[yv == 0, xv, Mod[xv, yv]],
				role == 7, arenaLiteralGCD[m, xv, yv],
				role == 8, If[xv == 0, 0, arenaLiteralLog2[m, xv]],
				role == 9, BitAnd[xv, yv],
				role == 10, BitOr[xv, yv],
				role == 11, BitXor[xv, yv],
				role == 12, Which[xv == 0, 0, yv >= 30 limbCap, -3, yv >= 62, -2, xv >= BitShiftLeft[1, 62 - yv], -2, True, BitShiftLeft[xv, yv]],
				role == 13, If[yv >= 63, 0, BitShiftRight[xv, yv]],
				role == 14, If[xv == yv, -10, -11],
				role == 15, If[xv <= yv, -10, -11],
				True, -1
			];
			r = Which[
				r == -2, arenaBigOperation[m, role, x, y, arity],
				r == -3, -2,
				r >= 0, arenaMkNode[m, tLit, r, 0, 0],
				True, r
			],
			r = arenaBigOperation[m, role, x, y, arity]
		];
		Which[
			r == -1, 0,
			r == -2, arenaFail[m, eLiteralOverflow],
			r == -10, arenaMkConst[m, arenaConstCell[m, c, cBoolTrue], m["Part", hLevelNil]],
			r == -11, arenaMkConst[m, arenaConstCell[m, c, cBoolFalse], m["Part", hLevelNil]],
			r <= 0, 0,
			True, r
		]
	]]],
	(* the node of a big operation's result, which is a node or a code: 0 where it is no node *)
	kfn[arenaBigResult, Function[{m, r}, If[r > 0, r, If[r == -2, arenaFail[m, eLiteralOverflow], 0]]]],

	(* ::Subsection:: *)
	(* Large literals *)

	(* A natural number literal of 2^62 or more is a node tBig whose first field is a chain of tLimbs nodes, each two limbs
	   of 30 bits, the lower first, and the chain of the higher limbs, or 0 at the top, whose limbs are not both 0; nodes
	   are interned, so equal values are one node, and a literal below 2^62 is always tLit. A number is worked on as limbs
	   on the stack, least significant first, with no leading zero limb, and made a node again by arenaMkNumber. *)
	kfn[arenaLimbsNormal, Function[{m, s, n}, Module[{k = n}, While[k > 0 && arenaStackGet[m, s + k - 1] == 0, k = k - 1]; k]]],
	kfn[arenaLimbsCopy, Function[{m, s, n, r}, Module[{j = 0}, Do[arenaStackSet[m, r + j, arenaStackGet[m, s + j]], {j, 0, n - 1}]; n]]],
	(* the limbs of the literal node e written from s, their count; -1 for a node that is no literal *)
	kfn[arenaNumberLimbs, Function[{m, e, s}, Module[{t = arenaTagOf[m, e], v = 0, n = 0, chain = 0},
		Which[
			t == tLit,
				v = arenaF1Of[m, e];
				While[v > 0, arenaStackSet[m, s + n, BitAnd[v, limbMask]]; v = BitShiftRight[v, 30]; n = n + 1];
				n,
			t == tBig,
				chain = arenaF1Of[m, e];
				While[chain != 0,
					If[n > limbCap || arenaTagOf[m, chain] != tLimbs, Return[arenaFail[m, eIllFormed] - 1]];
					arenaStackSet[m, s + n, arenaF1Of[m, chain]];
					arenaStackSet[m, s + n + 1, arenaF2Of[m, chain]];
					n = n + 2;
					chain = arenaF3Of[m, chain]
				];
				arenaLimbsNormal[m, s, n],
			True, -1
		]
	]]],
	(* the literal node of the n limbs from s: tLit below 2^62, past limbCap limbs a failure *)
	kfn[arenaMkNumber, Function[{m, s, count}, Module[{n = arenaLimbsNormal[m, s, count], v = 0, j = 0, rest = 0},
		If[ n <= 2 || (n == 3 && arenaStackGet[m, s + 2] < 4),
			Do[v = v + BitShiftLeft[arenaStackGet[m, s + j], 30 j], {j, 0, n - 1}];
			Return[arenaMkNode[m, tLit, v, 0, 0]]
		];
		If[n > limbCap, Return[arenaFail[m, eLiteralOverflow]]];
		Do[
			rest = arenaMkNode[m, tLimbs, arenaStackGet[m, s + 2 j], If[2 j + 1 < n, arenaStackGet[m, s + 2 j + 1], 0], rest];
			If[rest == 0, Return[0]],
			{j, Quotient[n + 1, 2] - 1, 0, -1}
		];
		arenaMkNode[m, tBig, rest, 0, 0]
	]]],
	kfn[arenaLimbsCompare, Function[{m, s, n, t, k}, Module[{j = 0},
		If[n != k, Return[If[n < k, -1, 1]]];
		Do[If[arenaStackGet[m, s + j] != arenaStackGet[m, t + j], Return[If[arenaStackGet[m, s + j] < arenaStackGet[m, t + j], -1, 1]]], {j, n - 1, 0, -1}];
		0
	]]],
	kfn[arenaLimbsAdd, Function[{m, s, n, t, k, r}, Module[{j = 0, carry = 0, cur = 0, len = Max[n, k]},
		Do[
			cur = carry + If[j < n, arenaStackGet[m, s + j], 0] + If[j < k, arenaStackGet[m, t + j], 0];
			arenaStackSet[m, r + j, BitAnd[cur, limbMask]];
			carry = BitShiftRight[cur, 30],
			{j, 0, len - 1}
		];
		If[carry > 0, arenaStackSet[m, r + len, carry]; len + 1, len]
	]]],
	(* s minus t, for s at least t *)
	kfn[arenaLimbsSub, Function[{m, s, n, t, k, r}, Module[{j = 0, borrow = 0, cur = 0},
		Do[
			cur = arenaStackGet[m, s + j] - borrow - If[j < k, arenaStackGet[m, t + j], 0];
			If[cur < 0, cur = cur + limbBase; borrow = 1, borrow = 0];
			arenaStackSet[m, r + j, cur],
			{j, 0, n - 1}
		];
		arenaLimbsNormal[m, r, n]
	]]],
	(* into r, apart from s and t *)
	kfn[arenaLimbsMul, Function[{m, s, n, t, k, r}, Module[{i = 0, j = 0, carry = 0, cur = 0, ai = 0},
		If[n == 0 || k == 0, Return[0]];
		Do[arenaStackSet[m, r + j, 0], {j, 0, n + k - 1}];
		Do[
			ai = arenaStackGet[m, s + i];
			carry = 0;
			If[ ai != 0,
				Do[
					cur = arenaStackGet[m, r + i + j] + ai arenaStackGet[m, t + j] + carry;
					arenaStackSet[m, r + i + j, BitAnd[cur, limbMask]];
					carry = BitShiftRight[cur, 30],
					{j, 0, k - 1}
				];
				arenaStackSet[m, r + i + k, carry]
			],
			{i, 0, n - 1}
		];
		arenaLimbsNormal[m, r, n + k]
	]]],
	(* the quotient by a single limb d into r, the remainder given *)
	kfn[arenaLimbsDivSmall, Function[{m, s, n, d, r}, Module[{j = 0, rem = 0, cur = 0},
		Do[cur = BitShiftLeft[rem, 30] + arenaStackGet[m, s + j]; arenaStackSet[m, r + j, Quotient[cur, d]]; rem = Mod[cur, d], {j, n - 1, 0, -1}];
		rem
	]]],
	(* in place: s doubled and the bit added, its new count *)
	kfn[arenaLimbsShiftOne, Function[{m, s, n, bit}, Module[{j = 0, carry = bit, cur = 0},
		Do[cur = BitOr[BitShiftLeft[arenaStackGet[m, s + j], 1], carry]; arenaStackSet[m, s + j, BitAnd[cur, limbMask]]; carry = BitShiftRight[cur, 30], {j, 0, n - 1}];
		If[carry > 0, arenaStackSet[m, s + n, carry]; n + 1, n]
	]]],
	(* binary long division: the quotient into q, its count given, the remainder into rr, of at most k + 1 limbs *)
	kfn[arenaLimbsDivMod, Function[{m, s, n, t, k, q, rr}, Module[{i = 0, j = 0, rn = 0, bit = 0},
		Do[arenaStackSet[m, q + j, 0], {j, 0, n - 1}];
		Do[arenaStackSet[m, rr + j, 0], {j, 0, k}];
		Do[
			bit = BitAnd[BitShiftRight[arenaStackGet[m, s + Quotient[i, 30]], Mod[i, 30]], 1];
			rn = arenaLimbsShiftOne[m, rr, rn, bit];
			If[ arenaLimbsCompare[m, rr, rn, t, k] >= 0,
				rn = arenaLimbsSub[m, rr, rn, t, k, rr];
				arenaStackSet[m, q + Quotient[i, 30], BitOr[arenaStackGet[m, q + Quotient[i, 30]], BitShiftLeft[1, Mod[i, 30]]]]
			],
			{i, 30 n - 1, 0, -1}
		];
		arenaLimbsNormal[m, q, n]
	]]],
	(* s shifted right by y bits into r, which may be s *)
	kfn[arenaLimbsShiftRight, Function[{m, s, n, y, r}, Module[{q = Quotient[y, 30], b = Mod[y, 30], j = 0, lo = 0, hi = 0, len = 0},
		len = n - q;
		If[len <= 0, Return[0]];
		Do[
			lo = arenaStackGet[m, s + j + q];
			hi = If[j + q + 1 < n, arenaStackGet[m, s + j + q + 1], 0];
			arenaStackSet[m, r + j, BitAnd[BitOr[BitShiftRight[lo, b], BitShiftLeft[hi, 30 - b]], limbMask]],
			{j, 0, len - 1}
		];
		arenaLimbsNormal[m, r, len]
	]]],
	(* s shifted left by y bits into r, apart from s; -2 past limbCap limbs *)
	kfn[arenaLimbsShiftLeft, Function[{m, s, n, y, r}, Module[{q = Quotient[y, 30], b = Mod[y, 30], j = 0, carry = 0, cur = 0},
		If[n == 0, Return[0]];
		If[n + q > limbCap, Return[-2]];
		Do[arenaStackSet[m, r + j, 0], {j, 0, q - 1}];
		Do[
			cur = arenaStackGet[m, s + j];
			arenaStackSet[m, r + j + q, BitAnd[BitOr[BitShiftLeft[cur, b], carry], limbMask]];
			carry = If[b == 0, 0, BitShiftRight[cur, 30 - b]],
			{j, 0, n - 1}
		];
		arenaStackSet[m, r + n + q, carry];
		arenaLimbsNormal[m, r, n + q + 1]
	]]],
	kfn[arenaLimbsTrailingZeros, Function[{m, s, n}, Module[{j = 0, z = 0, v = 0},
		While[j < n && arenaStackGet[m, s + j] == 0, j = j + 1];
		If[j == n, Return[0]];
		v = arenaStackGet[m, s + j];
		While[BitAnd[v, 1] == 0, v = BitShiftRight[v, 1]; z = z + 1];
		30 j + z
	]]],
	kfn[arenaLimbBits, Function[{m, x}, Module[{v = x, k = 0}, While[v > 0, v = BitShiftRight[v, 1]; k = k + 1]; k]]],
	(* the greatest common divisor by halving and subtracting, the numbers at a and b worked on in place, into r *)
	kfn[arenaLimbsGCD, Function[{m, a, an, b, bn, r}, Module[{shift = 0, pa = a, pb = b, swap = 0, na = an, nb = bn},
		If[na == 0, Return[arenaLimbsCopy[m, pb, nb, r]]];
		If[nb == 0, Return[arenaLimbsCopy[m, pa, na, r]]];
		shift = Min[arenaLimbsTrailingZeros[m, pa, na], arenaLimbsTrailingZeros[m, pb, nb]];
		na = arenaLimbsShiftRight[m, pa, na, arenaLimbsTrailingZeros[m, pa, na], pa];
		While[nb > 0,
			nb = arenaLimbsShiftRight[m, pb, nb, arenaLimbsTrailingZeros[m, pb, nb], pb];
			If[arenaLimbsCompare[m, pa, na, pb, nb] > 0, swap = pa; pa = pb; pb = swap; swap = na; na = nb; nb = swap];
			nb = arenaLimbsSub[m, pb, nb, pa, na, pb]
		];
		arenaLimbsShiftLeft[m, pa, na, shift, r]
	]]],
	(* x to the power y into r, base and work scratch; -2 past limbCap limbs *)
	kfn[arenaLimbsPower, Function[{m, x, xn, y, r, base, work}, Module[{e = y, rn = 1, bn = xn},
		arenaStackSet[m, r, 1];
		arenaLimbsCopy[m, x, xn, base];
		While[e > 0,
			If[ BitAnd[e, 1] == 1,
				rn = arenaLimbsMul[m, r, rn, base, bn, work];
				If[rn > limbCap, Return[-2]];
				arenaLimbsCopy[m, work, rn, r]
			];
			e = BitShiftRight[e, 1];
			If[ e > 0,
				bn = arenaLimbsMul[m, base, bn, base, bn, work];
				If[bn > limbCap, Return[-2]];
				arenaLimbsCopy[m, work, bn, base]
			]
		];
		rn
	]]],
	kfn[arenaLimbsBitwise, Function[{m, role, s, n, t, k, r}, Module[{j = 0, x = 0, y = 0, len = If[role == 9, Min[n, k], Max[n, k]]},
		Do[
			x = If[j < n, arenaStackGet[m, s + j], 0];
			y = If[j < k, arenaStackGet[m, t + j], 0];
			arenaStackSet[m, r + j, Which[role == 9, BitAnd[x, y], role == 10, BitOr[x, y], True, BitXor[x, y]]],
			{j, 0, len - 1}
		];
		arenaLimbsNormal[m, r, len]
	]]],
	(* role on the literal nodes x and y, either of 2^62 or more or the result past it: a node, -10 or -11 for true or
	   false, -1 where it does not compute, -2 past limbCap limbs, 0 for a failure recorded *)
	kfn[arenaBigOperation, Function[{m, role, x, y, arity}, Module[
		{top = m["Part", hStackTop], base = 0, xa = 0, ya = 0, ra = 0, ta = 0, ua = 0, xn = 0, yn = 0, rn = 0, yv = 0, rem = 0, result = -1},
		base = arenaReserve[m, 6 limbWidth];
		If[base < 0, Return[0]];
		xa = base; ya = base + limbWidth; ra = base + 2 limbWidth; ta = base + 3 limbWidth; ua = base + 4 limbWidth;
		xn = arenaNumberLimbs[m, x, xa];
		If[arity == 2, yn = arenaNumberLimbs[m, y, ya]];
		If[xn < 0 || yn < 0, arenaRestore[m, top]; Return[0]];
		(* the exponent and the shifts: a machine integer, or past every one the cap allows *)
		yv = If[arity == 2 && arenaTagOf[m, y] == tLit, arenaF1Of[m, y], 30 limbCap + 1];
		result = Which[
			role == 1, arenaMkNumber[m, ra, arenaLimbsAdd[m, xa, xn, ya, yn, ra]],
			role == 2, If[arenaLimbsCompare[m, xa, xn, ya, yn] <= 0, arenaMkNode[m, tLit, 0, 0, 0], arenaMkNumber[m, ra, arenaLimbsSub[m, xa, xn, ya, yn, ra]]],
			role == 3, If[xn + yn > limbCap + 1, If[xn == 0 || yn == 0, arenaMkNode[m, tLit, 0, 0, 0], -2], arenaMkNumber[m, ra, arenaLimbsMul[m, xa, xn, ya, yn, ra]]],
			role == 4, Which[
				yn == 0, arenaMkNode[m, tLit, 1, 0, 0],
				xn == 0 || (xn == 1 && arenaStackGet[m, xa] == 1), x,
				yv > 30 limbCap, -2,
				True, rn = arenaLimbsPower[m, xa, xn, yv, ra, ta, ua]; If[rn < 0, -2, arenaMkNumber[m, ra, rn]]
			],
			role == 5 || role == 6, Which[
				yn == 0, If[role == 5, arenaMkNode[m, tLit, 0, 0, 0], x],
				yn == 1, rem = arenaLimbsDivSmall[m, xa, xn, arenaStackGet[m, ya], ra]; If[role == 5, arenaMkNumber[m, ra, xn], arenaMkNode[m, tLit, rem, 0, 0]],
				True, rn = arenaLimbsDivMod[m, xa, xn, ya, yn, ra, ta]; If[role == 5, arenaMkNumber[m, ra, rn], arenaMkNumber[m, ta, yn + 1]]
			],
			role == 7, rn = arenaLimbsGCD[m, xa, xn, ya, yn, ra]; If[rn < 0, -2, arenaMkNumber[m, ra, rn]],
			role == 8, arenaMkNode[m, tLit, If[xn == 0, 0, 30 (xn - 1) + arenaLimbBits[m, arenaStackGet[m, xa + xn - 1]] - 1], 0, 0],
			role == 9 || role == 10 || role == 11, arenaMkNumber[m, ra, arenaLimbsBitwise[m, role, xa, xn, ya, yn, ra]],
			role == 12, Which[
				xn == 0, arenaMkNode[m, tLit, 0, 0, 0],
				yv > 30 limbCap, -2,
				True, rn = arenaLimbsShiftLeft[m, xa, xn, yv, ra]; If[rn < 0, -2, arenaMkNumber[m, ra, rn]]
			],
			role == 13, If[yv >= 30 xn, arenaMkNode[m, tLit, 0, 0, 0], arenaMkNumber[m, ra, arenaLimbsShiftRight[m, xa, xn, yv, ra]]],
			role == 14, If[x == y, -10, -11],
			role == 15, If[arenaLimbsCompare[m, xa, xn, ya, yn] <= 0, -10, -11],
			True, -1
		];
		arenaRestore[m, top];
		result
	]]],
	(* the rule of recursor c for constructor ctor: the index of its four cells in the flat table, or 0 *)
	kfn[arenaRecursorRule, Function[{m, c, ctor}, Module[{base = arenaConstCell[m, c, cI], count = arenaConstCell[m, c, cH], j = 0},
		Do[If[arenaFlatAt[m, base + 4 j] == ctor, Return[base + 4 j]], {j, 0, count - 1}];
		0
	]]],
	kfn[arenaReduceRecursor, Function[{m, e, c, ls, s, n}, Module[
		{np = arenaConstCell[m, c, cB], nmot = arenaConstCell[m, c, cC], nmin = arenaConstCell[m, c, cD], nidx = arenaConstCell[m, c, cE], majorIndex = 0, major = 0, mw = 0, n2 = 0, h2 = 0, s2 = 0, rule = 0, r = 0, top = m["Part", hStackTop]},
		majorIndex = np + nmot + nmin + nidx;
		If[n < majorIndex + 1, Return[e]];
		major = arenaStackGet[m, s + majorIndex];
		mw = arenaToConstructorForm[m, arenaWhnf[m, major]];
		If[mw == 0, Return[0]];
		h2 = arenaSpineHead[m, mw];
		If[arenaTagOf[m, h2] == tConst,
			rule = arenaRecursorRule[m, c, arenaF1Of[m, h2]];
			If[rule > 0,
				n2 = arenaSpineCount[m, mw];
				If[n2 == arenaFlatAt[m, rule + 1] + arenaFlatAt[m, rule + 2],
					s2 = arenaPushSpine[m, mw, n2];
					If[s2 < 0, Return[0]];
					r = arenaApplyArgs[m, arenaInstUniv[m, arenaFlatAt[m, rule + 3], arenaConstCell[m, c, cParams], ls], s, np + nmot + nmin];
					r = arenaApplyArgs[m, r, s2 + arenaFlatAt[m, rule + 1], arenaFlatAt[m, rule + 2]];
					r = arenaApplyArgs[m, r, s + majorIndex + 1, n - majorIndex - 1];
					arenaRestore[m, top];
					Return[r]
				]
			]
		];
		If[arenaConstCell[m, c, cF] == 1, Return[arenaReduceKLike[m, e, c, ls, s, n, major]]];
		arenaStructureReduct[m, e, c, ls, s, n, major]
	]]],
	kfn[arenaReduceKLike, Function[{m, e, c, ls, s, n, major}, Module[
		{rule = arenaConstCell[m, c, cI], levels = ls, ctorApp = 0, np = arenaConstCell[m, c, cB], nmot = arenaConstCell[m, c, cC], nmin = arenaConstCell[m, c, cD], majorIndex = 0, r = 0},
		majorIndex = np + nmot + nmin + arenaConstCell[m, c, cE];
		If[arenaConstCell[m, c, cG] == 1, levels = arenaLb[m, ls]];
		ctorApp = arenaApplyArgs[m, arenaMkConst[m, arenaFlatAt[m, rule], levels], s, np];
		If[arenaIsDefEq[m, arenaInferType[m, major, 1], arenaInferType[m, ctorApp, 1]] == 1,
			r = arenaApplyArgs[m, arenaInstUniv[m, arenaFlatAt[m, rule + 3], arenaConstCell[m, c, cParams], ls], s, np + nmot + nmin];
			arenaApplyArgs[m, r, s + majorIndex + 1, n - majorIndex - 1],
			e
		]
	]]],
	kfn[arenaStructureReduct, Function[{m, e, c, ls, s, n, major}, Module[
		{ind = arenaConstCell[m, c, cA], majorType = 0, hd = 0, rule = arenaConstCell[m, c, cI], nf = 0, j = 0, s3 = 0, r = 0, np = arenaConstCell[m, c, cB], nmot = arenaConstCell[m, c, cC], nmin = arenaConstCell[m, c, cD], majorIndex = 0, top = m["Part", hStackTop]},
		majorIndex = np + nmot + nmin + arenaConstCell[m, c, cE];
		If[arenaConstCell[m, ind, cF] != 1, Return[e]];
		majorType = arenaWhnf[m, arenaInferType[m, major, 1]];
		hd = arenaSpineHead[m, majorType];
		If[arenaTagOf[m, hd] != tConst || arenaF1Of[m, hd] != ind, Return[e]];
		If[arenaConstCell[m, c, cG] != 1 && arenaPropositionQ[m, majorType] == 1, Return[e]];
		nf = arenaFlatAt[m, rule + 2];
		s3 = arenaReserve[m, nf];
		If[s3 < 0, Return[0]];
		Do[arenaStackSet[m, s3 + j, arenaMkProj[m, ind, j, major]], {j, 0, nf - 1}];
		r = arenaApplyArgs[m, arenaInstUniv[m, arenaFlatAt[m, rule + 3], arenaConstCell[m, c, cParams], ls], s, np + nmot + nmin];
		r = arenaApplyArgs[m, r, s3, nf];
		r = arenaApplyArgs[m, r, s + majorIndex + 1, n - majorIndex - 1];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaReduceProjection, Function[{m, e, h, s, n}, Module[{struct = arenaF1Of[m, h], idx = arenaF2Of[m, h], w = 0, hw = 0, ctor = 0, nw = 0, np = 0, sw = 0, r = 0, top = m["Part", hStackTop]},
		w = arenaWhnf[m, arenaF3Of[m, h]];
		hw = arenaSpineHead[m, w];
		If[arenaTagOf[m, hw] != tConst, Return[e]];
		ctor = arenaF1Of[m, hw];
		(* the one constructor of a type without indices, recursive or not, and a field it has (TypeChecking.wl, projectedField) *)
		If[arenaConstCell[m, struct, cKind] != kInductive || arenaConstCell[m, struct, cC] != 1 || arenaConstCell[m, struct, cB] != 0 || arenaFlatAt[m, arenaConstCell[m, struct, cD]] != ctor, Return[e]];
		If[idx < 0 || idx >= arenaConstCell[m, ctor, cD], Return[e]];
		np = arenaConstCell[m, struct, cA];
		nw = arenaSpineCount[m, w];
		If[nw != np + arenaConstCell[m, ctor, cD], Return[e]];
		sw = arenaPushSpine[m, w, nw];
		If[sw < 0, Return[0]];
		r = arenaApplyArgs[m, arenaStackGet[m, sw + np + idx], s, n];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaReduceQuotient, Function[{m, e, c, s, n}, Module[{role = arenaConstCell[m, c, cA], f = 0, major = 0, restStart = 0, w = 0, hw = 0},
		Which[
			role == 3 && n >= 6, f = arenaStackGet[m, s + 3]; major = arenaStackGet[m, s + 5]; restStart = 6,
			role == 4 && n >= 5, f = arenaStackGet[m, s + 3]; major = arenaStackGet[m, s + 4]; restStart = 5,
			True, Return[e]
		];
		w = arenaWhnf[m, major];
		hw = arenaSpineHead[m, w];
		If[arenaTagOf[m, hw] != tConst || arenaF1Of[m, hw] != arenaConstCell[m, c, cB] || arenaSpineCount[m, w] != 3, Return[e]];
		arenaApplyArgs[m, arenaMkApp[m, f, arenaF2Of[m, w]], s + restStart, n - restStart]
	]]],

	(* ::Subsection:: *)
	(* Type inference *)

	kfn[arenaInferType, Function[{m, e, inferOnly}, Module[{cached = 0, r = 0},
		If[e < 1 || e > m["Part", hNodes], Return[arenaFail[m, eIllFormed]]];
		cached = m["Part", m["Part", hInferBase] + e];
		If[cached != 0 && arenaLiveQ[m, cached] == 1, Return[BitAnd[cached, stampMask]]];
		If[inferOnly == 1, cached = m["Part", m["Part", hInferOnlyBase] + e]; If[cached != 0 && arenaLiveQ[m, cached] == 1, Return[BitAnd[cached, stampMask]]]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		m["SetPart", hInferCalls, m["Part", hInferCalls] + 1];
		r = arenaInferTypeOf[m, e, inferOnly];
		If[r == 0 || arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		m["SetPart", If[inferOnly == 1, m["Part", hInferOnlyBase], m["Part", hInferBase]] + e, arenaStamped[m, e, r]];
		arenaLeave[m, r]
	]]],
	kfn[arenaInferTypeOf, Function[{m, e, inferOnly}, Module[{t = arenaTagOf[m, e]},
		Which[
			t == tBVar, arenaFail[m, eLooseBVar],
			t == tFVar, arenaFvarType[m, arenaF1Of[m, e]],
			t == tSort, arenaMkNode[m, tSort, arenaLevelSucc[m, arenaF1Of[m, e], 1], 0, 0],
			t == tConst, arenaConstantType[m, arenaF1Of[m, e], arenaF2Of[m, e]],
			t == tLit || t == tBig, If[m["Part", hNatNode] == 0, arenaFail[m, eUnsupported], m["Part", hNatNode]],
			t == tApp, arenaSpineType[m, e, inferOnly],
			t == tLam, arenaLambdaType[m, e, inferOnly],
			t == tPi, arenaFunctionTypeSort[m, e, inferOnly],
			t == tLet, arenaLocalDefinitionType[m, e, inferOnly],
			t == tProj, arenaProjectionType[m, e, inferOnly],
			True, arenaFail[m, eIllFormed]
		]
	]]],
	kfn[arenaConstantType, Function[{m, c, ls},
		Which[
			c < 1 || c > m["Part", hConsts], arenaFail[m, eUnknownConstant],
			arenaConstCell[m, c, cDeclared] == 0, arenaFail[m, eUnknownConstant],
			arenaLevelListLength[m, ls] != arenaConstCell[m, c, cNumParams], arenaFail[m, eArity],
			True, arenaInstUniv[m, arenaConstCell[m, c, cType], arenaConstCell[m, c, cParams], ls]
		]
	]],
	kfn[arenaSpineType, Function[{m, e, inferOnly}, Module[
		{n = arenaSpineCount[m, e], h = arenaSpineHead[m, e], s = 0, type = 0, i = 0, p = 0, w = 0, r = 0, top = m["Part", hStackTop], loopNodes = 0, loopLctx = 0, loopStack = 0, rollbackStep = 0},
		s = arenaPushSpine[m, e, n];
		If[s < 0, Return[0]];
		type = arenaInferType[m, h, inferOnly];
		If[type == 0, arenaRestore[m, top]; Return[0]];
		loopNodes = m["Part", hNodes];
		loopLctx = m["Part", hLctx];
		loopStack = m["Part", hStackTop];
		rollbackStep = arenaCompactStep[m, loopNodes];
		While[i < n,
			If[arenaTagOf[m, type] == tPi,
				If[inferOnly == 0,
					If[arenaCheckHasType[m, arenaStackGet[m, s + i], arenaInstantiateValues[m, arenaF1Of[m, type], s + p, i - p]] == 0, arenaRestore[m, top]; Return[0]];
					If[arenaShouldRollbackQ[m, loopNodes, loopStack, rollbackStep] == 1,
						arenaRollbackScratch[m, loopNodes, loopLctx]
					]
				];
				type = arenaF2Of[m, type];
				i++,
				w = arenaWhnf[m, arenaInstantiateValues[m, type, s + p, i - p]];
				If[arenaTagOf[m, w] != tPi, arenaRestore[m, top]; Return[arenaFail[m, eNotFunction]]];
				type = w;
				p = i;
				loopNodes = m["Part", hNodes];
				loopLctx = m["Part", hLctx];
				rollbackStep = arenaCompactStep[m, loopNodes]
			]
		];
		r = arenaInstantiateValues[m, type, s + p, n - p];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaCheckHasType, Function[{m, e, expected}, Module[
		{baseNodes = m["Part", hNodes], baseLctx = m["Part", hLctx], baseStack = m["Part", hStackTop], actual = 0, ok = 0},
		actual = arenaInferType[m, e, 0];
		If[actual == 0, Return[0]];
		If[expected < 1, Return[arenaFail[m, eIllFormed]]];
		ok = arenaIsDefEq[m, actual, expected];
		If[ok == 1,
			If[arenaShouldRollbackQ[m, baseNodes, baseStack, arenaCompactStep[m, baseNodes]] == 1,
				arenaRollbackScratch[m, baseNodes, baseLctx]
			];
			1,
			If[m["Part", hStatus] == 0, m["SetPart", hFailA, actual]; m["SetPart", hFailB, expected]; m["SetPart", hFailTerm, e]];
			arenaFail[m, eMismatch]
		]
	]]],
	kfn[arenaSortLevel, Function[{m, t, inferOnly}, Module[{s = arenaInferType[m, t, inferOnly]},
		If[s == 0, Return[0]];
		s = arenaWhnf[m, s];
		If[arenaTagOf[m, s] == tSort, arenaF1Of[m, s], arenaFail[m, eNotType]]
	]]],
	kfn[arenaLambdaType, Function[{m, e, inferOnly}, Module[{d = 0, fv = 0, bt = 0, cur = e, k = 0, top = m["Part", hStackTop], s = 0, fvs = 0, fvIds = 0, rawDoms = 0, rawD = 0, body = 0, r = 0, j = 0},
		While[arenaTagOf[m, cur] == tLam, k++; cur = arenaF2Of[m, cur]];
		If[k <= 1 || arenaRangeOf[m, e] > 0,
			d = arenaF1Of[m, e];
			If[inferOnly == 0, If[arenaSortLevel[m, d, 0] == 0, Return[0]]];
			fv = arenaNewFVar[m, d, 0];
			If[fv == 0, Return[0]];
			bt = arenaInferType[m, arenaInstantiate1[m, arenaF2Of[m, e], fv], inferOnly];
			If[bt == 0, Return[0]];
			Return[arenaMkBinder[m, tPi, d, arenaAbstractFVar[m, bt, fv]]]
		];
		s = arenaReserve[m, 3 k];
		If[s < 0, Return[0]];
		fvs = s; fvIds = s + k; rawDoms = s + 2 k;
		cur = e;
		Do[
			rawD = arenaF1Of[m, cur];
			arenaStackSet[m, rawDoms + j, rawD];
			d = arenaInstantiateValues[m, rawD, fvs, j];
			If[d == 0, arenaRestore[m, top]; Return[0]];
			If[inferOnly == 0, If[arenaSortLevel[m, d, 0] == 0, arenaRestore[m, top]; Return[0]]];
			fv = arenaNewFVar[m, d, 0];
			If[fv == 0, arenaRestore[m, top]; Return[0]];
			arenaStackSet[m, fvs + j, fv];
			arenaStackSet[m, fvIds + j, arenaF1Of[m, fv]];
			cur = arenaF2Of[m, cur],
			{j, 0, k - 1}
		];
		body = arenaInstantiateValues[m, cur, fvs, k];
		If[body == 0, arenaRestore[m, top]; Return[0]];
		bt = arenaInferType[m, body, inferOnly];
		If[bt == 0, arenaRestore[m, top]; Return[0]];
		r = arenaAbstractFVars[m, bt, fvIds, k];
		If[r == 0, arenaRestore[m, top]; Return[0]];
		Do[
			r = arenaMkBinder[m, tPi, arenaStackGet[m, rawDoms + j], r];
			If[r == 0, arenaRestore[m, top]; Return[0]],
			{j, k - 1, 0, -1}
		];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaFunctionTypeSort, Function[{m, e, inferOnly}, Module[{l1 = 0, l2 = 0, fv = 0, cur = e, k = 0, top = m["Part", hStackTop], s = 0, fvs = 0, domLevels = 0, d = 0, body = 0, resL = 0, j = 0},
		While[arenaTagOf[m, cur] == tPi, k++; cur = arenaF2Of[m, cur]];
		If[k <= 1,
			l1 = arenaSortLevel[m, arenaF1Of[m, e], inferOnly];
			If[l1 == 0, Return[0]];
			fv = arenaNewFVar[m, arenaF1Of[m, e], 0];
			If[fv == 0, Return[0]];
			l2 = arenaSortLevel[m, arenaInstantiate1[m, arenaF2Of[m, e], fv], inferOnly];
			If[l2 == 0, Return[0]];
			Return[arenaMkNode[m, tSort, arenaLevelIMax[m, l1, l2], 0, 0]]
		];
		s = arenaReserve[m, 2 k];
		If[s < 0, Return[0]];
		fvs = s; domLevels = s + k;
		cur = e;
		Do[
			d = arenaInstantiateValues[m, arenaF1Of[m, cur], fvs, j];
			If[d == 0, arenaRestore[m, top]; Return[0]];
			l1 = arenaSortLevel[m, d, inferOnly];
			If[l1 == 0, arenaRestore[m, top]; Return[0]];
			fv = arenaNewFVar[m, d, 0];
			If[fv == 0, arenaRestore[m, top]; Return[0]];
			arenaStackSet[m, fvs + j, fv];
			arenaStackSet[m, domLevels + j, l1];
			cur = arenaF2Of[m, cur],
			{j, 0, k - 1}
		];
		body = arenaInstantiateValues[m, cur, fvs, k];
		If[body == 0, arenaRestore[m, top]; Return[0]];
		resL = arenaSortLevel[m, body, inferOnly];
		If[resL == 0, arenaRestore[m, top]; Return[0]];
		Do[
			resL = arenaLevelIMax[m, arenaStackGet[m, domLevels + j], resL];
			If[resL == 0, arenaRestore[m, top]; Return[0]],
			{j, k - 1, 0, -1}
		];
		arenaRestore[m, top];
		arenaMkNode[m, tSort, resL, 0, 0]
	]]],
	kfn[arenaLocalDefinitionType, Function[{m, e, inferOnly}, Module[{t = 0, v = 0, fv = 0, bt = 0, cur = e, k = 0, top = m["Part", hStackTop], s = 0, fvs = 0, fvIds = 0, vals = 0, resolved = 0, body = 0, r = 0, j = 0},
		While[arenaTagOf[m, cur] == tLet, k++; cur = arenaF3Of[m, cur]];
		If[k <= 1 || arenaRangeOf[m, e] > 0,
			t = arenaF1Of[m, e]; v = arenaF2Of[m, e];
			If[inferOnly == 0,
				If[arenaSortLevel[m, t, 0] == 0, Return[0]];
				If[arenaCheckHasType[m, v, t] == 0, Return[0]]
			];
			fv = arenaNewFVar[m, t, v];
			If[fv == 0, Return[0]];
			bt = arenaInferType[m, arenaInstantiate1[m, arenaF3Of[m, e], fv], inferOnly];
			If[bt == 0, Return[0]];
			Return[arenaInstantiate1[m, arenaAbstractFVar[m, bt, fv], v]]
		];
		s = arenaReserve[m, 4 k];
		If[s < 0, Return[0]];
		fvs = s; fvIds = s + k; vals = s + 2 k; resolved = s + 3 k;
		cur = e;
		Do[
			t = arenaInstantiateValues[m, arenaF1Of[m, cur], fvs, j];
			v = arenaInstantiateValues[m, arenaF2Of[m, cur], fvs, j];
			If[t == 0 || v == 0, arenaRestore[m, top]; Return[0]];
			If[inferOnly == 0,
				If[arenaSortLevel[m, t, 0] == 0, arenaRestore[m, top]; Return[0]];
				If[arenaCheckHasType[m, v, t] == 0, arenaRestore[m, top]; Return[0]]
			];
			fv = arenaNewFVar[m, t, v];
			If[fv == 0, arenaRestore[m, top]; Return[0]];
			arenaStackSet[m, fvs + j, fv];
			arenaStackSet[m, fvIds + j, arenaF1Of[m, fv]];
			arenaStackSet[m, vals + j, v];
			arenaStackSet[m, resolved + j, 0];
			cur = arenaF3Of[m, cur],
			{j, 0, k - 1}
		];
		body = arenaInstantiateValues[m, cur, fvs, k];
		If[body == 0, arenaRestore[m, top]; Return[0]];
		bt = arenaInferType[m, body, inferOnly];
		If[bt == 0, arenaRestore[m, top]; Return[0]];
		r = arenaSubstFVars[m, bt, fvIds, vals, resolved, k];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaProjectionType, Function[{m, e, inferOnly}, Module[
		{struct = arenaF1Of[m, e], idx = arenaF2Of[m, e], term = arenaF3Of[m, e], pt = 0, hd = 0, np = 0, sp = 0, ctor = 0, ft = 0, j = 0, w = 0, fromProof = 0, l = 0, occ = 0, top = m["Part", hStackTop]},
		pt = arenaInferType[m, term, inferOnly];
		If[pt == 0, Return[0]];
		pt = arenaWhnf[m, pt];
		hd = arenaSpineHead[m, pt];
		(* a type of one constructor and no indices, recursive or not, applied to its parameters and nothing else, and a
		   field the constructor has (TypeChecking.wl, projectableQ and projectionType); eta stays with cF, the types that
		   are not recursive *)
		If[arenaTagOf[m, hd] != tConst || arenaF1Of[m, hd] != struct || arenaConstCell[m, struct, cKind] != kInductive || arenaConstCell[m, struct, cC] != 1 || arenaConstCell[m, struct, cB] != 0, Return[arenaFail[m, eProjType]]];
		np = arenaSpineCount[m, pt];
		If[np != arenaConstCell[m, struct, cA], Return[arenaFail[m, eProjType]]];
		ctor = arenaFlatAt[m, arenaConstCell[m, struct, cD]];
		If[idx < 0 || idx >= arenaConstCell[m, ctor, cD], Return[arenaFail[m, eProjIndex]]];
		sp = arenaPushSpine[m, pt, np];
		If[sp < 0, Return[0]];
		ft = arenaInstUniv[m, arenaConstCell[m, ctor, cType], arenaConstCell[m, struct, cParams], arenaF2Of[m, hd]];
		Do[
			w = arenaWhnf[m, ft];
			If[arenaTagOf[m, w] != tPi, arenaRestore[m, top]; Return[arenaFail[m, eNotFunction]]];
			ft = arenaInstantiate1[m, arenaF2Of[m, w], arenaStackGet[m, sp + j]],
			{j, 0, np - 1}
		];
		l = arenaSortLevel[m, pt, inferOnly];
		If[l == 0, arenaRestore[m, top]; Return[0]];
		fromProof = If[l == m["Part", hLevelZero], 1, 0];
		Do[
			w = arenaWhnf[m, ft];
			If[arenaTagOf[m, w] != tPi, arenaRestore[m, top]; Return[arenaFail[m, eNotFunction]]];
			If[fromProof == 1,
				occ = arenaOccursBVar[m, arenaF2Of[m, w], 0];
				If[arenaFailed[m] == 1, arenaRestore[m, top]; Return[0]];
				If[occ == 1,
					l = arenaSortLevel[m, arenaF1Of[m, w], inferOnly];
					If[l != m["Part", hLevelZero], arenaRestore[m, top]; Return[arenaFail[m, eProjProof]]]
				]
			];
			ft = arenaInstantiate1[m, arenaF2Of[m, w], arenaMkProj[m, struct, j, term]],
			{j, 0, idx - 1}
		];
		w = arenaWhnf[m, ft];
		If[arenaTagOf[m, w] != tPi, arenaRestore[m, top]; Return[arenaFail[m, eProjIndex]]];
		If[fromProof == 1,
			l = arenaSortLevel[m, arenaF1Of[m, w], inferOnly];
			If[l != m["Part", hLevelZero], arenaRestore[m, top]; Return[arenaFail[m, eProjProof]]]
		];
		arenaRestore[m, top];
		arenaF1Of[m, w]
	]]],

	(* ::Subsection:: *)
	(* Definitional equality *)

	kfn[arenaIsDefEq, Function[{m, a, b}, Module[{r = 0, x = 0, y = 0, baseNodes = 0, baseLctx = 0, baseStack = 0},
		If[a < 1 || b < 1, Return[arenaFail[m, eIllFormed]]];
		If[a == b, Return[1]];
		If[arenaFindRoot[m, a] == arenaFindRoot[m, b], Return[1]];
		If[a < b, x = a; y = b, x = b; y = a];
		If[arenaFailSlot[m, x, y] > 0, Return[0]];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		m["SetPart", hDefeqCalls, m["Part", hDefeqCalls] + 1];
		baseNodes = m["Part", hNodes];
		baseLctx = m["Part", hLctx];
		baseStack = m["Part", hStackTop];
		r = arenaDefEqCases[m, a, b];
		If[arenaFailed[m] == 1, Return[arenaLeave[m, 0]]];
		If[arenaShouldRollbackQ[m, baseNodes, baseStack, arenaCompactStep[m, baseNodes]] == 1,
			arenaRollbackScratch[m, baseNodes, baseLctx]
		];
		If[r == 1, arenaUnite[m, a, b], arenaFailInsert[m, x, y]];
		arenaLeave[m, r]
	]]],
	kfn[arenaDefEqCases, Function[{m, a, b}, Module[{ta = arenaTagOf[m, a], tb = arenaTagOf[m, b], fv = 0},
		Which[
			ta == tSort && tb == tSort, If[arenaF1Of[m, a] == arenaF1Of[m, b], 1, 0],
			(ta == tLit || ta == tBig) && (tb == tLit || tb == tBig), If[a == b || (ta == tLit && tb == tLit && arenaF1Of[m, a] == arenaF1Of[m, b]), 1, 0],
			(ta == tLam || ta == tPi) && ta == tb,
				If[arenaIsDefEq[m, arenaF1Of[m, a], arenaF1Of[m, b]] == 0, Return[0]];
				fv = arenaNewFVar[m, arenaF1Of[m, a], 0];
				arenaIsDefEq[m, arenaInstantiate1[m, arenaF2Of[m, a], fv], arenaInstantiate1[m, arenaF2Of[m, b], fv]],
			True, arenaReducedEqual[m, a, b]
		]
	]]],
	kfn[arenaReducedEqual, Function[{m, a, b}, Module[{ca = arenaWhnfCore[m, a, 0], cb = arenaWhnfCore[m, b, 0], pi = 0},
		If[ca == 0 || cb == 0, Return[0]];
		If[ca != a || cb != b, Return[arenaIsDefEq[m, ca, cb]]];
		pi = arenaProofIrrelevance[m, a, b];
		If[pi >= 0, Return[pi]];
		arenaLazyDelta[m, a, b]
	]]],
	kfn[arenaPropositionQ, Function[{m, type}, Module[{s = arenaInferType[m, type, 1]},
		If[s == 0, Return[0]];
		s = arenaWhnf[m, s];
		If[arenaTagOf[m, s] == tSort && arenaF1Of[m, s] == m["Part", hLevelZero], 1, 0]
	]]],
	kfn[arenaProofIrrelevance, Function[{m, a, b}, Module[{t = arenaTagOf[m, a], ta = 0},
		If[t == tSort || t == tPi || t == tLit || t == tBig, Return[-1]];
		ta = arenaInferType[m, a, 1];
		If[ta == 0, Return[0]];
		If[arenaPropositionQ[m, ta] == 1, arenaIsDefEq[m, ta, arenaInferType[m, b, 1]], -1]
	]]],
	kfn[arenaLazyDelta, Function[{m, a, b}, Module[{x = a, y = b, step = 0, moved = 0, baseNodes = m["Part", hNodes], baseLctx = m["Part", hLctx], baseStack = m["Part", hStackTop], compactStep = 0, compactAt = 0},
		compactStep = arenaCompactStep[m, baseNodes];
		compactAt = baseNodes + compactStep;
		While[True,
			step = arenaLazyDeltaStep[m, x, y];
			If[arenaFailed[m] == 1, Return[0]];
			If[step != 2, Break[]];
			If[m["Part", hLazyX] == m["Part", hLazyY], step = 1; Break[]];
			x = m["Part", hLazyX];
			y = m["Part", hLazyY];
			moved = 1;
			If[arenaShouldCompactQ[m, compactAt, baseLctx, baseStack] == 1,
				If[arenaCompactScratch[m, baseNodes, x, y] == 1,
					x = m["Part", hLazyX];
					y = m["Part", hLazyY];
					compactAt = m["Part", hNodes] + compactStep,
					If[arenaFailed[m] == 1, Return[0]];
					compactAt = m["Part", hNodes] + compactStep
				]
			]
		];
		Which[
			step == 1, 1,
			moved == 0, arenaNormalFormsEqual[m, a, b],
			True, arenaIsDefEq[m, x, y]
		]
	]]],
	kfn[arenaHeadDefinition, Function[{m, t}, Module[{h = arenaSpineHead[m, t], c = 0},
		If[arenaTagOf[m, h] != tConst, Return[0]];
		c = arenaF1Of[m, h];
		If[arenaConstCell[m, c, cKind] != kDefinition, Return[0]];
		1 + 2 arenaConstCell[m, c, cHeight] + arenaConstCell[m, c, cHint]
	]]],
	kfn[arenaUnfoldedHead, Function[{m, t}, Module[{h = arenaSpineHead[m, t], n = arenaSpineCount[m, t], c = 0, role = 0, lit = 0, s = 0, r = 0, top = m["Part", hStackTop]},
		c = arenaF1Of[m, h];
		s = arenaPushSpine[m, t, n];
		If[s < 0, Return[0]];
		role = arenaConstCell[m, c, cNatRole];
		If[role != 0,
			lit = arenaLiteralOperation[m, c, role, s, n];
			If[lit != 0, arenaRestore[m, top]; Return[lit]];
			If[arenaFailed[m] == 1, arenaRestore[m, top]; Return[0]]
		];
		r = arenaApplyArgs[m, arenaInstUniv[m, arenaConstCell[m, c, cValue], arenaConstCell[m, c, cParams], arenaF2Of[m, h]], s, n];
		arenaRestore[m, top];
		arenaWhnfCore[m, r, 0]
	]]],
	(* 0 for neither side unfolding, 1 for one definition at both heads applied to equal arguments, 2 for the next pair in hLazyX, hLazyY *)
	kfn[arenaLazyDeltaStep, Function[{m, a, b}, Module[{da = arenaHeadDefinition[m, a], db = arenaHeadDefinition[m, b], ha = 0, hb = 0, aa = 0, ab = 0, x = a, y = b},
		If[da == 0 && db == 0, Return[0]];
		If[da != 0, ha = BitShiftRight[da - 1, 1]; aa = BitAnd[da - 1, 1]];
		If[db != 0, hb = BitShiftRight[db - 1, 1]; ab = BitAnd[db - 1, 1]];
		Which[
			db == 0, x = arenaUnfoldedHead[m, a],
			da == 0, y = arenaUnfoldedHead[m, b],
			aa == 1 && ab == 1, x = arenaUnfoldedHead[m, a]; y = arenaUnfoldedHead[m, b],
			aa == 1, x = arenaUnfoldedHead[m, a],
			ab == 1, y = arenaUnfoldedHead[m, b],
			ha > hb, x = arenaUnfoldedHead[m, a],
			ha < hb, y = arenaUnfoldedHead[m, b],
			arenaSameHeadArgumentsEqual[m, a, b] == 1, Return[1],
			True, x = arenaUnfoldedHead[m, a]; y = arenaUnfoldedHead[m, b]
		];
		If[x == 0 || y == 0, Return[0]];
		m["SetPart", hLazyX, x];
		m["SetPart", hLazyY, y];
		2
	]]],
	kfn[arenaHeadsEqual, Function[{m, ha, hb}, Module[{t = arenaTagOf[m, ha]},
		Which[
			t != arenaTagOf[m, hb], 0,
			t == tConst, If[arenaF1Of[m, ha] == arenaF1Of[m, hb] && arenaF2Of[m, ha] == arenaF2Of[m, hb], 1, 0],
			t == tFVar, If[arenaF1Of[m, ha] == arenaF1Of[m, hb], 1, 0],
			t == tProj, If[arenaF1Of[m, ha] == arenaF1Of[m, hb] && arenaF2Of[m, ha] == arenaF2Of[m, hb], arenaIsDefEq[m, arenaF3Of[m, ha], arenaF3Of[m, hb]], 0],
			True, 0
		]
	]]],
	kfn[arenaArgumentsEqual, Function[{m, a, b, n}, Module[{sa = 0, sb = 0, j = 0, r = 1, top = m["Part", hStackTop]},
		sa = arenaPushSpine[m, a, n];
		sb = arenaPushSpine[m, b, n];
		If[sa < 0 || sb < 0, arenaRestore[m, top]; Return[0]];
		Do[If[arenaIsDefEq[m, arenaStackGet[m, sa + j], arenaStackGet[m, sb + j]] == 0, r = 0; Break[]], {j, 0, n - 1}];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaSameHeadArgumentsEqual, Function[{m, a, b}, Module[{ha = arenaSpineHead[m, a], na = arenaSpineCount[m, a]},
		Which[
			arenaTagOf[m, ha] != tConst || na == 0 || na != arenaSpineCount[m, b], 0,
			arenaHeadsEqual[m, ha, arenaSpineHead[m, b]] == 0, 0,
			True, arenaArgumentsEqual[m, a, b, na]
		]
	]]],
	kfn[arenaSpinesEqual, Function[{m, a, b}, Module[{na = arenaSpineCount[m, a]},
		Which[
			na != arenaSpineCount[m, b], 0,
			arenaHeadsEqual[m, arenaSpineHead[m, a], arenaSpineHead[m, b]] == 0, 0,
			True, arenaArgumentsEqual[m, a, b, na]
		]
	]]],
	kfn[arenaEtaEqual, Function[{m, lam, other}, Module[{fv = arenaNewFVar[m, arenaF1Of[m, lam], 0]},
		arenaIsDefEq[m, arenaInstantiate1[m, arenaF2Of[m, lam], fv], arenaMkApp[m, other, fv]]
	]]],
	kfn[arenaLiteralEqual, Function[{m, a, b}, Module[{fa = arenaToConstructorForm[m, a], fb = arenaToConstructorForm[m, b]},
		If[fa != a || fb != b, arenaIsDefEq[m, fa, fb], 0]
	]]],
	kfn[arenaStructureEta, Function[{m, x, other}, Module[{h = arenaSpineHead[m, x], n = arenaSpineCount[m, x], ctor = 0, ind = 0, np = 0, nf = 0, s = 0, j = 0, r = 1, top = m["Part", hStackTop]},
		If[arenaTagOf[m, h] != tConst, Return[0]];
		ctor = arenaF1Of[m, h];
		If[arenaConstCell[m, ctor, cKind] != kConstructor, Return[0]];
		ind = arenaConstCell[m, ctor, cA];
		If[arenaConstCell[m, ind, cF] != 1, Return[0]];
		np = arenaConstCell[m, ctor, cC];
		nf = arenaConstCell[m, ctor, cD];
		If[n != np + nf, Return[0]];
		If[arenaIsDefEq[m, arenaInferType[m, x, 1], arenaInferType[m, other, 1]] == 0, Return[0]];
		s = arenaPushSpine[m, x, n];
		If[s < 0, Return[0]];
		Do[If[arenaIsDefEq[m, arenaStackGet[m, s + np + j], arenaMkProj[m, ind, j, other]] == 0, r = 0; Break[]], {j, 0, nf - 1}];
		arenaRestore[m, top];
		r
	]]],
	kfn[arenaUnitEqual, Function[{m, a, b}, Module[{t = arenaTagOf[m, a], type = 0, h = 0, s = 0},
		If[t == tSort || t == tPi, Return[0]];
		type = arenaWhnf[m, arenaInferType[m, a, 1]];
		h = arenaSpineHead[m, type];
		If[arenaTagOf[m, h] != tConst, Return[0]];
		s = arenaF1Of[m, h];
		If[arenaConstCell[m, s, cKind] != kInductive || arenaConstCell[m, s, cF] != 1, Return[0]];
		If[arenaConstCell[m, arenaFlatAt[m, arenaConstCell[m, s, cD]], cD] != 0, Return[0]];
		arenaIsDefEq[m, type, arenaInferType[m, b, 1]]
	]]],
	kfn[arenaNormalFormsEqual, Function[{m, a, b}, Module[{ta = arenaTagOf[m, a], tb = arenaTagOf[m, b]},
		Which[
			ta == tLam, arenaEtaEqual[m, a, b],
			tb == tLam, arenaEtaEqual[m, b, a],
			ta == tLit || tb == tLit || ta == tBig || tb == tBig, arenaLiteralEqual[m, a, b],
			arenaSpinesEqual[m, a, b] == 1, 1,
			arenaStructureEta[m, a, b] == 1, 1,
			arenaStructureEta[m, b, a] == 1, 1,
			True, arenaUnitEqual[m, a, b]
		]
	]]],

	(* ::Subsection:: *)
	(* Declarations *)

	kfn[arenaLevelParamsIn, Function[{m, l, params}, Module[{t = arenaLtagOf[m, l], ps = params},
		If[BitAnd[arenaLevelFlags[m, l], 1] == 0, Return[1]];
		Which[
			t == lParam,
				While[arenaLtagOf[m, ps] == lCons, If[arenaLa[m, ps] == l, Return[1]]; ps = arenaLb[m, ps]];
				0,
			t == lSucc, arenaLevelParamsIn[m, arenaLa[m, l], params],
			True, If[arenaLevelParamsIn[m, arenaLa[m, l], params] == 1, arenaLevelParamsIn[m, arenaLb[m, l], params], 0]
		]
	]]],
	kfn[arenaParamsWalk, Function[{m, e, params, gen}, Module[{t = 0, cell = 0},
		If[e < 1, Return[arenaFail[m, eIllFormed]]];
		If[BitAnd[arenaFlagsOf[m, e], 2] == 0, Return[1]];
		cell = m["Part", hMarkBase] + e;
		If[m["Part", cell] == gen, Return[1]];
		m["SetPart", cell, gen];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		t = arenaTagOf[m, e];
		arenaLeave[m, Which[
			t == tSort, arenaLevelParamsIn[m, arenaF1Of[m, e], params],
			t == tConst, arenaLevelParamsIn[m, arenaF2Of[m, e], params],
			t == tApp || t == tLam || t == tPi, If[arenaParamsWalk[m, arenaF1Of[m, e], params, gen] == 1, arenaParamsWalk[m, arenaF2Of[m, e], params, gen], 0],
			t == tLet, Which[arenaParamsWalk[m, arenaF1Of[m, e], params, gen] == 0, 0, arenaParamsWalk[m, arenaF2Of[m, e], params, gen] == 0, 0, True, arenaParamsWalk[m, arenaF3Of[m, e], params, gen]],
			t == tProj, arenaParamsWalk[m, arenaF3Of[m, e], params, gen],
			True, 1
		]]
	]]],
	kfn[arenaParamsDeclared, Function[{m, c}, Module[{gen = m["Part", hMarkGen] + 1, params = arenaConstCell[m, c, cParams]},
		m["SetPart", hMarkGen, gen];
		If[arenaParamsWalk[m, arenaConstCell[m, c, cType], params, gen] == 0, Return[0]];
		If[arenaConstCell[m, c, cValue] > 0, arenaParamsWalk[m, arenaConstCell[m, c, cValue], params, gen], 1]
	]]],
	(* the greatest height of the definitions e mentions, each distinct subterm once in the walk gen *)
	kfn[arenaHeightWalk, Function[{m, e, gen}, Module[{t = 0, cell = 0, c = 0, h = 0},
		If[e < 1, Return[arenaFail[m, eIllFormed]]];
		cell = m["Part", hMarkBase] + e;
		If[m["Part", cell] == gen, Return[0]];
		m["SetPart", cell, gen];
		If[arenaEnter[m] == 0, Return[arenaLeave[m, 0]]];
		t = arenaTagOf[m, e];
		h = Which[
			t == tConst, c = arenaF1Of[m, e]; If[arenaConstCell[m, c, cKind] == kDefinition, arenaConstCell[m, c, cHeight], 0],
			t == tApp || t == tLam || t == tPi, Max[arenaHeightWalk[m, arenaF1Of[m, e], gen], arenaHeightWalk[m, arenaF2Of[m, e], gen]],
			t == tLet, Max[arenaHeightWalk[m, arenaF1Of[m, e], gen], arenaHeightWalk[m, arenaF2Of[m, e], gen], arenaHeightWalk[m, arenaF3Of[m, e], gen]],
			t == tProj, arenaHeightWalk[m, arenaF3Of[m, e], gen],
			True, 0
		];
		arenaLeave[m, h]
	]]],
	(* a value that takes arguments and projects a field out of the last, as TypeChecking.wl's projectionFunctionQ *)
	kfn[arenaProjectionFunctionQ, Function[{m, v}, Module[{x = v},
		If[arenaTagOf[m, x] != tLam, Return[0]];
		While[arenaTagOf[m, x] == tLam, x = arenaF2Of[m, x]];
		If[arenaTagOf[m, x] == tProj && arenaTagOf[m, arenaF3Of[m, x]] == tBVar && arenaF1Of[m, arenaF3Of[m, x]] == 0, 1, 0]
	]]],
	(* a definition's height and hint, which its record carries, are the ones its value gives, as declareDefinition gives them *)
	kfn[arenaDefinitionRecordQ, Function[{m, c}, Module[{gen = m["Part", hMarkGen] + 1, value = arenaConstCell[m, c, cValue]},
		m["SetPart", hMarkGen, gen];
		If[1 + arenaHeightWalk[m, value, gen] == arenaConstCell[m, c, cHeight] && arenaProjectionFunctionQ[m, value] == arenaConstCell[m, c, cHint], 1, 0]
	]]],
	(* the fields of a constructor live in universes no larger than its type's, unless its type is a proposition, as
	   InductiveTypes.wl's checkFieldUniverses has them: its first binders are its type's parameters, whose types they
	   must have, then come its fields, each in the context of those before *)
	kfn[arenaConstructorUniverses, Function[{m, c}, Module[
		{inductive = arenaConstCell[m, c, cA], p = arenaConstCell[m, c, cC], fields = arenaConstCell[m, c, cD], top = 0, u = 0, t = 0, fv = 0, level = 0, l = 0, i = 0},
		top = arenaReserve[m, p];
		If[top < 0, Return[0]];
		(* the parameters as free variables, and the sort the type ends in *)
		u = arenaWhnf[m, arenaConstCell[m, inductive, cType]];
		Do[
			If[arenaTagOf[m, u] != tPi, arenaRestore[m, top]; Return[arenaFail[m, eDeclarationMismatch]]];
			fv = arenaNewFVar[m, arenaF1Of[m, u], 0];
			If[fv == 0, arenaRestore[m, top]; Return[0]];
			arenaStackSet[m, top + i - 1, fv];
			u = arenaWhnf[m, arenaInstantiate1[m, arenaF2Of[m, u], fv]],
			{i, p}
		];
		While[arenaTagOf[m, u] == tPi && arenaFailed[m] == 0,
			fv = arenaNewFVar[m, arenaF1Of[m, u], 0];
			u = arenaWhnf[m, arenaInstantiate1[m, arenaF2Of[m, u], fv]]
		];
		If[arenaFailed[m] == 1, arenaRestore[m, top]; Return[0]];
		If[arenaTagOf[m, u] != tSort, arenaRestore[m, top]; Return[arenaFail[m, eDeclarationMismatch]]];
		level = arenaF1Of[m, u];
		t = arenaConstCell[m, c, cType];
		Do[
			t = arenaWhnf[m, t];
			If[arenaTagOf[m, t] != tPi, arenaRestore[m, top]; Return[arenaFail[m, eConstructorParameters]]];
			fv = arenaStackGet[m, top + i - 1];
			If[arenaIsDefEq[m, arenaF1Of[m, t], arenaFvarType[m, arenaF1Of[m, fv]]] == 0, arenaRestore[m, top]; Return[arenaFail[m, eConstructorParameters]]];
			t = arenaInstantiate1[m, arenaF2Of[m, t], fv],
			{i, p}
		];
		arenaRestore[m, top];
		Do[
			t = arenaWhnf[m, t];
			If[arenaTagOf[m, t] != tPi, Return[arenaFail[m, eDeclarationMismatch]]];
			If[ level != m["Part", hLevelZero],
				l = arenaSortLevel[m, arenaF1Of[m, t], 1];
				If[l == 0, Return[0]];
				If[arenaLevelLessEqual[m, l, level] == 0, Return[arenaFail[m, eUniverseTooLarge]]]
			];
			fv = arenaNewFVar[m, arenaF1Of[m, t], 0];
			If[fv == 0, Return[0]];
			t = arenaInstantiate1[m, arenaF2Of[m, t], fv],
			{i, fields}
		];
		If[arenaFailed[m] == 1, 0, 1]
	]]],
	kfn[arenaCheckDeclaration, Function[{m, c}, Module[{kind = arenaConstCell[m, c, cKind], type = arenaConstCell[m, c, cType], value = arenaConstCell[m, c, cValue], l = 0},
		m["SetPart", hCurrent, c];
		If[type < 1, Return[arenaFail[m, eIllFormed]]];
		If[(kind == kDefinition || kind == kOpaque || kind == kTheorem) && value < 1, Return[arenaFail[m, eIllFormed]]];
		If[arenaParamsDeclared[m, c] == 0, Return[arenaFail[m, eUndeclaredParam]]];
		Which[
			kind == kAxiom || kind == kHole || kind == kQuotient,
				If[arenaSortLevel[m, type, 0] == 0, Return[0]],
			kind == kDefinition || kind == kOpaque,
				If[arenaSortLevel[m, type, 0] == 0, Return[0]];
				If[arenaCheckHasType[m, value, type] == 0, Return[0]];
				If[kind == kDefinition && arenaDefinitionRecordQ[m, c] == 0, Return[arenaFail[m, eDeclarationMismatch]]],
			kind == kTheorem,
				l = arenaSortLevel[m, type, 0];
				If[l == 0, Return[0]];
				If[l != m["Part", hLevelZero], Return[arenaFail[m, eNotProp]]];
				If[arenaCheckHasType[m, value, type] == 0, Return[0]],
			(* an inductive type, constructor or recursor is generated by the kernel of InductiveTypes.wl: its type is checked
			   here, with the universes of a constructor's fields, and a recursor's rules once every constant of its block is
			   declared *)
			kind == kInductive || kind == kConstructor || kind == kRecursor,
				If[arenaSortLevel[m, type, 0] == 0, Return[0]];
				If[kind == kConstructor && arenaConstructorUniverses[m, c] == 0, Return[0]],
			True, Return[arenaFail[m, eUnsupported]]
		];
		1
	]]]
},

	(* the entry: loads the inputs into a fresh memory and checks the declarations in order *)
	Function[
		{
			Typed[nodes, "PackedArray"::["MachineInteger", 2]],
			Typed[levels, "PackedArray"::["MachineInteger", 2]],
			Typed[consts, "PackedArray"::["MachineInteger", 2]],
			Typed[flat, "PackedArray"::["MachineInteger", 1]],
			Typed[order, "PackedArray"::["MachineInteger", 1]],
			Typed[settings, "PackedArray"::["MachineInteger", 1]]
		},
		Module[
			{
				cap = Min[settings[[1]], 2147483647], levelCap = Min[settings[[2]], 2147483647], tableSize = 2, levelTableSize = 2, memoSize = BitShiftLeft[1, Min[Max[settings[[7]], 1], 25]], univSize = BitShiftLeft[1, settings[[8]]],
				failSize = BitShiftLeft[1, settings[[9]]], stackCap = settings[[10]], lctxCap = Min[settings[[11]], 2147483647], numNodes = Length[nodes], numLevels = Length[levels],
				numConsts = Length[consts], numFlat = Length[flat], total = 0
			},
			While[tableSize < 2 cap, tableSize = 2 tableSize];
			While[levelTableSize < 2 levelCap, levelTableSize = 2 levelTableSize];
			total = hHeaderSize + 6 cap + tableSize + 4 levelCap + levelTableSize + cWidth numConsts + 4 cap + cap + 2 failSize + 4 memoSize + 2 lctxCap + stackCap + numFlat + 4 univSize + cap + 16;
		Module[
			{
				m = CreateDataStructure["FixedArray"::["MachineInteger"], total], offset = hHeaderSize, i = 0, j = 0, tag = 0, a = 0, b = 0, c = 0, x = 0, cell = 0, processed = 0,
				chainOk = 0, chainLength = 0, chainRow = 0, chainTop = 0,
				nodeMap = ConstantArray[0, numNodes], levelMap = ConstantArray[0, numLevels], result = ConstantArray[0, 16]
			},
			m["SetPart", hCap, cap];
			m["SetPart", hNodeBase, offset]; offset = offset + 6 cap;
			m["SetPart", hTableBase, offset]; m["SetPart", hTableMask, tableSize - 1]; offset = offset + tableSize;
			m["SetPart", hLevelCap, levelCap];
			m["SetPart", hLevelBase, offset]; offset = offset + 4 levelCap;
			m["SetPart", hLevelTableBase, offset]; m["SetPart", hLevelTableMask, levelTableSize - 1]; offset = offset + levelTableSize;
			m["SetPart", hConstBase, offset]; m["SetPart", hConsts, numConsts]; offset = offset + cWidth numConsts;
			m["SetPart", hWhnfBase, offset]; offset = offset + cap;
			m["SetPart", hCoreBase, offset]; offset = offset + cap;
			m["SetPart", hInferBase, offset]; offset = offset + cap;
			m["SetPart", hInferOnlyBase, offset]; offset = offset + cap;
			m["SetPart", hParentBase, offset]; offset = offset + cap;
			m["SetPart", hFailBase, offset]; m["SetPart", hFailMask, failSize - 1]; offset = offset + 2 failSize;
			m["SetPart", hMemoBase, offset]; m["SetPart", hMemoMask, memoSize - 1]; offset = offset + 4 memoSize;
			m["SetPart", hLctxBase, offset]; m["SetPart", hLctxCap, lctxCap]; offset = offset + 2 lctxCap;
			m["SetPart", hStackBase, offset]; m["SetPart", hStackCap, stackCap]; offset = offset + stackCap;
			m["SetPart", hFlatBase, offset]; m["SetPart", hFlatCount, numFlat]; offset = offset + numFlat;
			m["SetPart", hUnivBase, offset]; m["SetPart", hUnivMask, univSize - 1]; offset = offset + 4 univSize;
			m["SetPart", hMarkBase, offset]; offset = offset + cap;
			m["SetPart", hDepthLimit, settings[[3]]];
			m["SetPart", hResetThreshold, If[Length[settings] >= 13, Max[settings[[13]], 0], 0]];
			m["SetPart", hCompactThreshold, If[Length[settings] >= 14, Max[settings[[14]], 0], 0]];
			m["SetPart", hGen, 1];
			(* levels: each input row to its canonical level *)
			m["SetPart", hLevelNil, arenaMkLevel[m, lNil, 0, 0]];
			m["SetPart", hLevelZero, arenaMkLevel[m, lConst, 0, 0]];
			m["SetPart", hLevelOne, arenaMkLevel[m, lConst, 1, 0]];
			Do[
				tag = levels[[i, 1]]; a = levels[[i, 2]]; b = levels[[i, 3]];
				levelMap[[i]] = Which[
					! (((tag == lConst || tag == lParam) && a >= 0 && b == 0) || (tag == lNil && a == 0 && b == 0) || (tag == lSucc && a >= 1 && a < i && b >= 0) || ((tag == lMax || tag == lIMax || tag == lCons) && a >= 1 && a < i && b >= 1 && b < i)),
						arenaFail[m, eIllFormed],
					tag == lConst, arenaMkLevel[m, lConst, a, 0],
					tag == lParam, arenaMkLevel[m, lParam, a, 0],
					tag == lSucc, arenaLevelSucc[m, levelMap[[a]], b],
					tag == lMax, arenaLevelMax[m, levelMap[[a]], levelMap[[b]]],
					tag == lIMax, arenaLevelIMax[m, levelMap[[a]], levelMap[[b]]],
					tag == lCons, arenaMkLevel[m, lCons, levelMap[[a]], levelMap[[b]]],
					True, m["Part", hLevelNil]
				],
				{i, numLevels}
			];
			(* nodes: each input row to its id, its parts rows before it *)
			Do[
				tag = nodes[[i, 1]]; a = nodes[[i, 2]]; b = nodes[[i, 3]]; c = nodes[[i, 4]];
				(* a large literal: its chain a chain row before it, of at most limbCap limbs, its value 2^62 or more *)
				chainOk = 0;
				If[ tag == tBig && a >= 1 && a < i && b == 0 && c == 0 && nodes[[a, 1]] == tLimbs,
					chainLength = 0; chainRow = a; chainTop = a;
					While[chainRow >= 1 && chainRow < i && nodes[[chainRow, 1]] == tLimbs && chainLength <= limbCap, chainLength = chainLength + 1; chainTop = chainRow; chainRow = nodes[[chainRow, 4]]];
					If[chainRow == 0 && 2 chainLength <= limbCap && (chainLength >= 3 || (chainLength == 2 && nodes[[chainTop, 2]] + limbBase nodes[[chainTop, 3]] >= 4)), chainOk = 1]
				];
				nodeMap[[i]] = Which[
					! (
						((tag == tBVar || tag == tLit) && a >= 0 && a < litLimit && b == 0 && c == 0)
							|| (tag == tSort && a >= 1 && a <= numLevels && b == 0 && c == 0)
							|| (tag == tConst && a >= 1 && a <= numConsts && b >= 1 && b <= numLevels && c == 0)
							|| ((tag == tApp || tag == tLam || tag == tPi) && a >= 1 && a < i && b >= 1 && b < i && c == 0 && nodes[[a, 1]] != tLimbs && nodes[[b, 1]] != tLimbs)
							|| (tag == tLet && a >= 1 && a < i && b >= 1 && b < i && c >= 1 && c < i && nodes[[a, 1]] != tLimbs && nodes[[b, 1]] != tLimbs && nodes[[c, 1]] != tLimbs)
							|| (tag == tProj && a >= 1 && a <= numConsts && b >= 0 && c >= 1 && c < i && nodes[[c, 1]] != tLimbs)
							|| (tag == tLimbs && a >= 0 && a <= limbMask && b >= 0 && b <= limbMask && ((c == 0 && a + b > 0) || (c >= 1 && c < i && nodes[[c, 1]] == tLimbs)))
							|| (tag == tBig && chainOk == 1)
					),
						arenaFail[m, eIllFormed],
					tag == tBVar || tag == tLit, arenaMkNode[m, tag, a, 0, 0],
					tag == tSort, arenaMkNode[m, tSort, levelMap[[a]], 0, 0],
					tag == tConst, arenaMkNode[m, tConst, a, levelMap[[b]], 0],
					tag == tApp || tag == tLam || tag == tPi, arenaMkNode[m, tag, nodeMap[[a]], nodeMap[[b]], 0],
					tag == tLet, arenaMkNode[m, tLet, nodeMap[[a]], nodeMap[[b]], nodeMap[[c]]],
					tag == tProj, arenaMkNode[m, tProj, a, b, nodeMap[[c]]],
					tag == tLimbs, arenaMkNode[m, tLimbs, a, b, If[c == 0, 0, nodeMap[[c]]]],
					tag == tBig, arenaMkNode[m, tBig, nodeMap[[a]], 0, 0],
					True, 0
				],
				{i, numNodes}
			];
			(* constants: type, value and universe parameters mapped to the memory's ids *)
			Do[
				cell = m["Part", hConstBase] + cWidth (i - 1);
				Do[m["SetPart", cell + j, consts[[i, j]]], {j, cWidth}];
				If[consts[[i, cType]] >= 1 && consts[[i, cType]] <= numNodes && nodes[[consts[[i, cType]], 1]] != tLimbs, m["SetPart", cell + cType, nodeMap[[consts[[i, cType]]]]], m["SetPart", cell + cType, 0]; arenaFail[m, eIllFormed]];
				If[consts[[i, cValue]] != 0,
					If[consts[[i, cValue]] >= 1 && consts[[i, cValue]] <= numNodes && nodes[[consts[[i, cValue]], 1]] != tLimbs, m["SetPart", cell + cValue, nodeMap[[consts[[i, cValue]]]]], m["SetPart", cell + cValue, 0]; arenaFail[m, eIllFormed]]
				];
				If[consts[[i, cParams]] >= 1 && consts[[i, cParams]] <= numLevels, m["SetPart", cell + cParams, levelMap[[consts[[i, cParams]]]]], m["SetPart", cell + cParams, 0]; arenaFail[m, eIllFormed]];
				m["SetPart", cell + cDeclared, 0];
				tag = consts[[i, cKind]];
				If[tag < kAxiom || tag > kHole, arenaFail[m, eIllFormed]];
				(* what the kind does not use is 0, and a flag is 0 or 1 *)
				If[consts[[i, cDeclared]] != 0, arenaFail[m, eIllFormed]];
				If[tag != kDefinition && tag != kTheorem && tag != kOpaque && consts[[i, cValue]] != 0, arenaFail[m, eIllFormed]];
				If[(tag != kDefinition && (consts[[i, cHeight]] != 0 || consts[[i, cHint]] != 0)) || consts[[i, cHint]] > 1, arenaFail[m, eIllFormed]];
				If[tag <= kOpaque || tag == kHole, Do[If[consts[[i, j]] != 0, arenaFail[m, eIllFormed]], {j, cA, cI}]];
				If[tag == kInductive && (consts[[i, cE]] > 1 || consts[[i, cF]] > 1 || consts[[i, cG]] != 0 || consts[[i, cH]] != 0 || consts[[i, cI]] != 0), arenaFail[m, eIllFormed]];
				If[tag == kConstructor, Do[If[consts[[i, j]] != 0, arenaFail[m, eIllFormed]], {j, cE, cI}]];
				If[tag == kRecursor && (consts[[i, cF]] > 1 || consts[[i, cG]] > 1), arenaFail[m, eIllFormed]];
				If[tag == kQuotient, Do[If[consts[[i, j]] != 0, arenaFail[m, eIllFormed]], {j, cC, cI}]];
				If[consts[[i, cNatRole]] > 15, arenaFail[m, eIllFormed]];
				If[consts[[i, cNatRole]] == 14 || consts[[i, cNatRole]] == 15,
					If[consts[[i, cBoolFalse]] < 1 || consts[[i, cBoolTrue]] < 1, arenaFail[m, eIllFormed]],
					If[consts[[i, cBoolFalse]] != 0 || consts[[i, cBoolTrue]] != 0, arenaFail[m, eIllFormed]]
				];
				Do[If[consts[[i, j]] < 0, arenaFail[m, eIllFormed]], {j, cNumParams, cNatRole}];
				If[consts[[i, cBoolFalse]] < 0 || consts[[i, cBoolFalse]] > numConsts || consts[[i, cBoolTrue]] < 0 || consts[[i, cBoolTrue]] > numConsts, arenaFail[m, eIllFormed]];
				If[tag == kDefinition && consts[[i, cValue]] < 1, arenaFail[m, eIllFormed]];
				If[(tag == kConstructor || tag == kRecursor) && (consts[[i, cA]] < 1 || consts[[i, cA]] > numConsts), arenaFail[m, eIllFormed]];
				(* an inductive type's constructors: cC of them from cD in the flat table, each a constant *)
				If[tag == kInductive && consts[[i, cC]] > 0,
					a = consts[[i, cD]]; b = consts[[i, cC]];
					If[a < 1 || b > numFlat || a > numFlat - b + 1,
						arenaFail[m, eIllFormed],
						Do[x = flat[[a + j]]; If[x < 1 || x > numConsts, arenaFail[m, eIllFormed]], {j, 0, b - 1}]
					]
				];
				(* a recursor's rules: cH of them from cI, four entries each: the constructor, its parameters and fields, and
				   minus the row of the right-hand side, which no positive number stands for *)
				If[tag == kRecursor && consts[[i, cH]] > 0,
					a = consts[[i, cI]]; b = consts[[i, cH]];
					If[a < 1 || b > Quotient[numFlat, 4] || a > numFlat - 4 b + 1,
						arenaFail[m, eIllFormed],
						Do[
							x = flat[[a + 4 j]];
							If[x < 1 || x > numConsts || flat[[a + 4 j + 1]] < 0 || flat[[a + 4 j + 2]] < 0 || flat[[a + 4 j + 3]] >= 0, arenaFail[m, eIllFormed]],
							{j, 0, b - 1}
						]
					]
				],
				{i, numConsts}
			];
			(* the flat table: a negative entry is minus a node row *)
			Do[x = flat[[i]]; m["SetPart", m["Part", hFlatBase] + i, If[x < 0, If[-x <= numNodes && nodes[[-x, 1]] != tLimbs, nodeMap[[-x]], arenaFail[m, eIllFormed]], x]], {i, numFlat}];
			If[numFlat < 1 || flat[[numFlat]] != 0, arenaFail[m, eIllFormed]];
			If[settings[[4]] < 0 || settings[[4]] > numConsts || settings[[5]] < 0 || settings[[5]] > numConsts || settings[[6]] < 0 || settings[[6]] > numConsts, arenaFail[m, eIllFormed]];
			m["SetPart", hNatType, settings[[4]]];
			m["SetPart", hNatZero, settings[[5]]];
			m["SetPart", hNatSucc, settings[[6]]];
			If[settings[[4]] > 0,
				m["SetPart", hNatNode, arenaMkConst[m, settings[[4]], m["Part", hLevelNil]]];
				m["SetPart", hZeroNode, arenaMkConst[m, settings[[5]], m["Part", hLevelNil]]];
				m["SetPart", hSuccNode, arenaMkConst[m, settings[[6]], m["Part", hLevelNil]]]
			];
			(* what is made from here on is scratch: the nodes, levels and free variables a declaration makes are given up
			   once it is checked *)
			m["SetPart", hNodeMark, m["Part", hNodes]];
			m["SetPart", hLevelMark, m["Part", hLevels]];
			m["SetPart", hContextMark, m["Part", hLctx]];
			m["SetPart", hScratchStart, m["Part", hNodes]];
			m["SetPart", hLevelScratchStart, m["Part", hLevels]];
			m["SetPart", hDeclarationStart, m["Part", hNodes]];
			m["SetPart", hEpoch, 1];
			(* the declarations in order: a positive entry is checked, a negative one declared as it is *)
			Do[
				x = order[[i]];
				If[m["Part", hStatus] != 0, Break[]];
				If[x == 0 || x > numConsts || x < -numConsts, arenaFail[m, eIllFormed]; Break[]];
				(* a constant is named once: one named again is declared already *)
				If[m["Part", m["Part", hConstBase] + cWidth (Abs[x] - 1) + cDeclared] != 0, arenaFail[m, eIllFormed]; Break[]];
				If[x > 0 && arenaCheckDeclaration[m, x] != 1 && m["Part", hStatus] == 0, m["SetPart", hCurrent, x]; arenaFail[m, eIllFormed]];
				If[m["Part", hStatus] == 0,
					m["SetPart", m["Part", hConstBase] + cWidth (Abs[x] - 1) + cDeclared, 1];
					processed++;
					arenaResetScratch[m]
				],
				{i, Length[order]}
			];
			(* and every constant is named: with none named twice, as many entries as constants *)
			If[m["Part", hStatus] == 0 && Length[order] != numConsts, arenaFail[m, eIllFormed]];
			(* the rules of each recursor checked, once every constant of its block is declared *)
			Do[
				x = order[[i]];
				If[m["Part", hStatus] != 0, Break[]];
				If[ x > 0 && arenaConstCell[m, x, cKind] == kRecursor,
					m["SetPart", hCurrent, x];
					Do[If[arenaInferType[m, arenaFlatAt[m, arenaConstCell[m, x, cI] + 4 j + 3], 0] == 0, arenaFail[m, eIllFormed]; Break[]], {j, 0, arenaConstCell[m, x, cH] - 1}];
					If[m["Part", hStatus] == 0, arenaResetScratch[m]]
				],
				{i, Length[order]}
			];
			result[[1]] = m["Part", hStatus];
			result[[2]] = m["Part", hCurrent];
			result[[3]] = m["Part", hNodeMark] + m["Part", hNodesMade] + m["Part", hNodes] - m["Part", hScratchStart];
			result[[4]] = m["Part", hLevelMark] + m["Part", hLevelsMade] + m["Part", hLevels] - m["Part", hLevelScratchStart];
			result[[5]] = m["Part", hMaxDepth];
			result[[6]] = m["Part", hMaxStack];
			result[[7]] = m["Part", hDefeqCalls];
			result[[8]] = m["Part", hWhnfCalls];
			result[[9]] = m["Part", hInferCalls];
			result[[10]] = m["Part", hLctx];
			result[[11]] = processed;
			result[[12]] = total;
			result[[13]] = Max[m["Part", hScratchPeak], m["Part", hNodes] - m["Part", hDeclarationStart]];
			result[[14]] = m["Part", hLostEntries];
			result[[15]] = m["Part", hEpoch];
			result[[16]] = m["Part", hNodeMark];
			If[settings[[12]] == 1,
				Module[{dump = ConstantArray[0, 15 + 4 m["Part", hNodes] + 3 m["Part", hLevels]], k = 0},
					Do[dump[[k]] = result[[k]], {k, 12}];
					dump[[13]] = m["Part", hFailA];
					dump[[14]] = m["Part", hFailB];
					dump[[15]] = m["Part", hFailTerm];
					Do[
						dump[[15 + 4 k - 3]] = arenaTagOf[m, k];
						dump[[15 + 4 k - 2]] = arenaF1Of[m, k];
						dump[[15 + 4 k - 1]] = arenaF2Of[m, k];
						dump[[15 + 4 k]] = arenaF3Of[m, k],
						{k, m["Part", hNodes]}
					];
					Do[
						dump[[15 + 4 m["Part", hNodes] + 3 k - 2]] = arenaLtagOf[m, k];
						dump[[15 + 4 m["Part", hNodes] + 3 k - 1]] = arenaLa[m, k];
						dump[[15 + 4 m["Part", hNodes] + 3 k]] = arenaLb[m, k],
						{k, m["Part", hLevels]}
					];
					dump
				],
				result
			]
		]
		]
	]
]


$memoryType = "FixedArray"::["MachineInteger"]

(* each kfn becomes a FunctionDeclaration: its first argument the memory, the others and its value machine integers *)
compiledKernelProgram[] := compiledKernelProgram[] = ReplaceAll[$program, $codeConstants] /. kfn[name_Symbol, Function[{arguments__}, body_]] :> With[
	{types = Prepend[ConstantArray["MachineInteger", Length[{arguments}] - 1], $memoryType]},
	FunctionDeclaration[name, Typed[types -> "MachineInteger"][Function[{arguments}, body]]] /; True
]

(* the program written with every symbol in full, so the same in every session *)
compiledKernelHash[] := compiledKernelHash[] = Block[{$Context = "TypeTheoryKernelHash`", $ContextPath = {"System`"}},
	Hash[ToString[compiledKernelProgram[], InputForm], "SHA256", "HexString"]
]


(* ::Subsection:: *)
(*The library*)


$libraryDirectory = FileNameJoin[{ParentDirectory[DirectoryName[$InputFileName], 2], "LibraryResources", $SystemID}]

(* the engine and its version name the library, so that the libraries of each live side by side: WolframKernel's
   compiler builds the same program, on the same platforms *)
$engineName = If[StringContainsQ[$Version, "WolframKernel"], "WolframKernel", "Wolfram"]

$wolframVersion = StringJoin[ToString[Floor[$VersionNumber]], ".", ToString[Round[10 FractionalPart[$VersionNumber]]], ".", ToString[$ReleaseNumber]]

$libraryName = "TypeTheoryKernel-" <> $engineName <> "-" <> $wolframVersion

(* None until looked for, then the compiled function, or False without a library for this program and version *)
$compiledKernel = None

$compiledKernelSeed = None

(* the messages of a seed that is not used: the batch path reads the records' terms instead *)
$compiledKernelSeed::mismatch = "The term at position `1` of the compiled kernel's seed is not the term its code and parts describe; the records' terms are read instead."
$compiledKernelSeed::shape = "The compiled kernel's seed is not a table of terms with their codes, parts, starts and roots; the records' terms are read instead."

compiledKernelFunction[] := Replace[$compiledKernel, None :> ($compiledKernel = loadCompiledKernel[])]

(* WolframKernel's compiler builds the program in seconds, and caches what it builds, so there it is compiled in the
   session where no library is saved, unless its compiler is off (WOLFRAM_KERNEL_JIT=0, the test WolframKernel's own
   FunctionCompile makes), when the program would run on the evaluator, slower than TypeChecking.wl; Wolfram's
   compiler takes minutes, so there a library is compiled once, beforehand *)
loadCompiledKernel[] := Replace[savedCompiledKernel[], False /; $engineName === "WolframKernel" && Environment["WOLFRAM_KERNEL_JIT"] =!= "0" :> sessionCompiledKernel[]]

sessionCompiledKernel[] := Quiet @ Block[{$RecursionLimit = 100000},
	Replace[Replace[compiledKernelProgram[], Hold[declarations_, entry_] :> FunctionCompile[declarations, entry]], Except[_CompiledCodeFunction] -> False]
]

savedCompiledKernel[] := Quiet @ Block[{metadata = Import[FileNameJoin[{$libraryDirectory, $libraryName <> ".json"}], "RawJSON"]},
	If[ AssociationQ[metadata] && metadata["Hash"] === compiledKernelHash[] && metadata["WolframVersion"] === $wolframVersion && FileExistsQ[FileNameJoin[{$libraryDirectory, metadata["Library"]}]],
		Replace[LibraryFunctionLoad[FileNameJoin[{$libraryDirectory, metadata["Library"]}]], Except[_CompiledCodeFunction] -> False],
		False
	]
]

compiledKernelAvailableQ[] := MatchQ[compiledKernelFunction[], _CompiledCodeFunction]

(* about five minutes and six gigabytes on an M3 Max with Wolfram 15.1 *)
(* the compiler recurses deeper than the default limit on a program this size *)
compileKernelLibrary[] := Block[{library, $RecursionLimit = 100000},
	If[! DirectoryQ[$libraryDirectory], CreateDirectory[$libraryDirectory, CreateIntermediateDirectories -> True]];
	library = Replace[compiledKernelProgram[], Hold[declarations_, entry_] :> FunctionCompileExportLibrary[FileNameJoin[{$libraryDirectory, $libraryName}], declarations, entry]];
	If[ ! StringQ[library],
		Failure["CompiledKernelNotBuilt", <|"MessageTemplate" -> messageTemplate["The compiled kernel's library was not built: `1`."], "MessageParameters" -> {library}|>],
		Export[
			FileNameJoin[{$libraryDirectory, $libraryName <> ".json"}],
			<|"Hash" -> compiledKernelHash[], "Library" -> FileNameTake[library], "Engine" -> $engineName, "WolframVersion" -> $wolframVersion, "SystemID" -> $SystemID|>,
			"RawJSON"
		];
		$compiledKernel = None;
		File[library]
	]
]


(* ::Subsection:: *)
(*The input*)


(* An environment as packed integer arrays: its terms, each distinct one a row after the rows of its parts; its
   universe levels, likewise; a row for each constant; a flat table of the constructors of inductive types and the
   rules of recursors, where a negative entry is minus a term's row; the declarations in order, those of the
   environment a batch extends negated, as they are taken as they are; and the settings. *)

$kindCodes = <|"Axiom" -> 1, "Definition" -> 2, "Theorem" -> 3, "Opaque" -> 4, "InductiveType" -> 5, "Constructor" -> 6, "Recursor" -> 7, "Quotient" -> 8, "Hole" -> 9|>

$roleCodes = <|
	"Addition" -> 1, "Subtraction" -> 2, "Multiplication" -> 3, "Power" -> 4, "Quotient" -> 5, "Remainder" -> 6, "GCD" -> 7, "Log2" -> 8,
	"BitAnd" -> 9, "BitOr" -> 10, "BitXor" -> 11, "ShiftLeft" -> 12, "ShiftRight" -> 13, "Equal" -> 14, "LessEqual" -> 15
|>

$quotientRoleCodes = <|"Type" -> 1, "Introduction" -> 2, "Lift" -> 3, "Induction" -> 4|>

notHandled[] := Throw[None, compiledKernelInput]

levelRow[level_] := Lookup[$levelIndex, Key[level], addLevelRow[level, levelRowOf[level]]]
addLevelRow[key_, row_] := ($levelRows[++$levelCount] = row; $levelIndex[key] = $levelCount)

levelRowOf[n_Integer?NonNegative] := {1, n, 0}
levelRowOf[levelParameter[name_]] := {2, Lookup[$parameterIndex, Key[name], $parameterIndex[name] = Length[$parameterIndex] + 1], 0}
levelRowOf[levelSuccessor[level_, k_Integer?Positive]] := {3, levelRow[level], k}
levelRowOf[levelMaximum[level_]] := {4, levelRow[level], levelRow[level]}
levelRowOf[levelMaximum[first_, rest__]] := {4, levelRow[first], levelRow[levelMaximum[rest]]}
levelRowOf[levelImpredicativeMaximum[a_, b_]] := {5, levelRow[a], levelRow[b]}
levelRowOf[_] := notHandled[]

levelListRow[{}] := $nilRow
levelListRow[{first_, rest___}] := Lookup[$levelIndex, Key[{"List", first, rest}], addLevelRow[{"List", first, rest}, {6, levelRow[first], levelListRow[{rest}]}]]

(* Two-level term encoder: non-recursor records share $localCompiledTermRow across the batch so
   shared DAG subterms from an import table are visited once, while each kernel-generated Recursor record
   (whose terms were rebuilt by InductiveTypes.wl with distinct pointers) runs inside a fresh per-record
   $localCompiledTermRow so it never triggers cross-record structural SameQ. Global deduplication across
   all records happens via $termTupleIndex on flat 4-integer row tuples. *)
compiledCompositeTermQ[_application | _lambdaAbstraction | _dependentFunctionType | _localDefinition | _projection] := True
compiledCompositeTermQ[_] := False

compiledLeafRow[leaf_] := Lookup[
	$termIndex,
	Key[leaf],
	Block[{compiledLeafTuple = compiledLeafTupleOf[leaf]},
		Lookup[$termTupleIndex, Key[compiledLeafTuple], Sow[compiledLeafTuple, compiledKernelInput]; $termTupleIndex[compiledLeafTuple] = ++$termCount]
	]
]

compiledTermChildRow[term_] := If[compiledCompositeTermQ[term], Lookup[$localCompiledTermRow, Key[term]], compiledLeafRow[term]]

termRow[root_] := If[ ! compiledCompositeTermQ[root],
	compiledLeafRow[root],
	If[ KeyExistsQ[$localCompiledTermRow, root],
		Lookup[$localCompiledTermRow, Key[root]],
		Block[
			{
				compiledTermStack = {{root, False}, None},
				compiledTermEntry, compiledTermCurrent, compiledTermReady, compiledTermTuple, compiledTermRowId
			},
			While[ compiledTermStack =!= None,
				compiledTermEntry = First[compiledTermStack];
				compiledTermStack = Last[compiledTermStack];
				compiledTermCurrent = First[compiledTermEntry];
				compiledTermReady = Last[compiledTermEntry];
				If[ ! KeyExistsQ[$localCompiledTermRow, compiledTermCurrent],
					If[ compiledTermReady,
						compiledTermTuple = compiledCompositeTupleOf[compiledTermCurrent];
						compiledTermRowId = Lookup[$termTupleIndex, Key[compiledTermTuple], Sow[compiledTermTuple, compiledKernelInput]; $termTupleIndex[compiledTermTuple] = ++$termCount];
						$localCompiledTermRow[compiledTermCurrent] = compiledTermRowId,
						compiledTermStack = pushCompiledTermChildren[compiledTermCurrent, {{compiledTermCurrent, True}, compiledTermStack}]
					]
				]
			];
			Lookup[$localCompiledTermRow, Key[root]]
		]
	]
]

(* A recursor has many short paths. Visit the composite children directly for the first 32 levels,
   then let the explicit stack finish any deeper subtree. As on that stack, a leaf gets its row
   only when its parent builds its tuple, after all composite siblings have been visited. *)
recursorRootRow::usage = "recursorRootRow[term] gives the row of a recursor type or rule in the current record's table."
recursorRootRow[term_] := (visitRecursorPart[term, 0]; compiledTermChildRow[term])

visitRecursorPart::usage = "visitRecursorPart[term, depth] records the row of a composite subterm once in the current recursor."
visitRecursorPart[term_, depth_] := If[ compiledCompositeTermQ[term] && ! KeyExistsQ[$localCompiledTermRow, term],
	If[ depth >= 32,
		termRow[term],
		visitRecursorChildren[term, depth + 1];
		With[{tuple = compiledCompositeTupleOf[term]},
			$localCompiledTermRow[term] = Lookup[$termTupleIndex, Key[tuple], Sow[tuple, compiledKernelInput]; $termTupleIndex[tuple] = ++$termCount]
		]
	]
]

visitRecursorChildren::usage = "visitRecursorChildren[term, depth] visits the children of a composite in the order of the explicit stack."
visitRecursorChildren[application[function_, argument_], depth_] :=
	(visitRecursorPart[function, depth]; visitRecursorPart[argument, depth])
visitRecursorChildren[(lambdaAbstraction | dependentFunctionType)[_, domain_, body_, _String], depth_] :=
	(visitRecursorPart[domain, depth]; visitRecursorPart[body, depth])
visitRecursorChildren[localDefinition[_, type_, value_, body_], depth_] :=
	(visitRecursorPart[type, depth]; visitRecursorPart[value, depth]; visitRecursorPart[body, depth])
visitRecursorChildren[projection[_, _Integer, term_], depth_] := visitRecursorPart[term, depth]
visitRecursorChildren[_, _] := notHandled[]

recursorTermRow[root_] := Block[{$localCompiledTermRow = <||>}, recursorRootRow[root]]

pushCompiledTermChild[child_, stack_] := If[compiledCompositeTermQ[child] && ! KeyExistsQ[$localCompiledTermRow, child], {{child, False}, stack}, stack]

pushCompiledTermChildren[application[function_, argument_], stack_] :=
	pushCompiledTermChild[function, pushCompiledTermChild[argument, stack]]
pushCompiledTermChildren[(lambdaAbstraction | dependentFunctionType)[_, domain_, body_, _String], stack_] :=
	pushCompiledTermChild[domain, pushCompiledTermChild[body, stack]]
pushCompiledTermChildren[localDefinition[_, type_, value_, body_], stack_] :=
	pushCompiledTermChild[type, pushCompiledTermChild[value, pushCompiledTermChild[body, stack]]]
pushCompiledTermChildren[projection[_, _Integer, term_], stack_] :=
	pushCompiledTermChild[term, stack]
pushCompiledTermChildren[_, _] := notHandled[]

compiledCompositeTupleOf[application[function_, argument_]] := {4, compiledTermChildRow[function], compiledTermChildRow[argument], 0}
compiledCompositeTupleOf[lambdaAbstraction[_, domain_, body_, _String]] := {5, compiledTermChildRow[domain], compiledTermChildRow[body], 0}
compiledCompositeTupleOf[dependentFunctionType[_, domain_, body_, _String]] := {6, compiledTermChildRow[domain], compiledTermChildRow[body], 0}
compiledCompositeTupleOf[localDefinition[_, type_, value_, body_]] := {7, compiledTermChildRow[type], compiledTermChildRow[value], compiledTermChildRow[body]}
compiledCompositeTupleOf[projection[structure_, index_Integer, term_]] := {9, Lookup[$constantIndex, Key[structure], notHandled[]], index, compiledTermChildRow[term]}
compiledCompositeTupleOf[_] := notHandled[]

compiledLeafTupleOf[boundVariable[index_Integer?NonNegative]] := {1, index, 0, 0}
compiledLeafTupleOf[universeSort[level_]] := {2, levelRow[level], 0, 0}
compiledLeafTupleOf[constantReference[name_, levels_List]] := {3, Lookup[$constantIndex, Key[name], notHandled[]], levelListRow[levels], 0}
compiledLeafTupleOf[naturalLiteral[n_Integer]] /; 0 <= n < 2^62 := {8, n, 0, 0}
compiledLeafTupleOf[naturalLiteral[n_Integer]] /; 2^62 <= n < 2^(30 $limbCap) := {11, limbChainRow[n], 0, 0}
compiledLeafTupleOf[naturalLiteral[n_Integer]] /; n >= 2^(30 $limbCap) := largeLiteralRow[n]
compiledLeafTupleOf[_] := notHandled[]

(* the most limbs of 30 bits a literal of the program has: one with more is a constant made for its value *)
$limbCap = 1024

(* the chain of a literal's limbs, pairs of limbs from the top down, each a row once *)
limbChainRow[n_Integer] := With[{limbs = Reverse[IntegerDigits[n, 2^30]]},
	Fold[Function[{rest, pair}, limbRow[First[pair], Last[pair], rest]], 0, Reverse[Partition[PadRight[limbs, 2 Ceiling[Length[limbs] / 2]], 2]]]
]

limbRow[low_Integer, high_Integer, rest_Integer] := Lookup[$limbIndex, Key[{low, high, rest}], Sow[{12, low, high, rest}, compiledKernelInput]; $limbIndex[{low, high, rest}] = ++$termCount]

(* The rows of the seed's terms, the first rows, and the terms put in the index, where the walk of the records finds them.
   The leaves come first; then the rows of the other terms are made at once from the rows of their parts, which come
   before. *)
seedRows[None] := {}

(* A seed is used only where each of its composite terms is the term its code and parts describe, its parts being
   terms before it: the rows are made from the codes and the parts, and the records' terms are looked up by the terms
   themselves, so a term whose row described another term would have the program check what no record holds. A seed
   that is not so is not used: a message names its first position that does not match, and the records' terms are
   read as without a seed. *)
seedRows[seed_Association] := Replace[seedMismatch[seed], {
	None :> seedRowsOf[seed],
	"shape" :> (Message[$compiledKernelSeed::shape]; {}),
	position_ :> (Message[$compiledKernelSeed::mismatch, position]; {})
}]
seedRows[_] := (Message[$compiledKernelSeed::shape]; {})

(* None for a seed whose composite terms are those its rows describe; else "shape", or its first position that is not.
   Each check is made whole first, and its positions sought only where it fails. *)
seedMismatch[seed_Association] := Block[
	{seedCheckTerms = seed["Terms"], seedCheckCodes = seed["Codes"], seedCheckParts = seed["Parts"], seedCheckStarts = seed["Starts"], seedCheckRoots = seed["Roots"], seedCheckComposite},
	If[ ! seedShapeQ[],
		"shape",
		seedCheckComposite = Range[seedCheckStarts[[2]] + 1, Length[seedCheckTerms]];
		Replace[Min[Join[seedOrderMismatches[], seedUnknownCodes[], Catenate[seedCodeMismatches /@ {4, 5, 6, 7, 9}]]], Infinity -> None]
	]
]

seedShapeQ[] := And[
	ListQ[seedCheckTerms] && VectorQ[seedCheckCodes, IntegerQ] && Length[seedCheckCodes] == Length[seedCheckTerms],
	MatrixQ[seedCheckParts, IntegerQ] && Dimensions[seedCheckParts] === {Length[seedCheckTerms], 3},
	VectorQ[seedCheckStarts, IntegerQ] && Length[seedCheckStarts] >= 2 && 0 <= seedCheckStarts[[2]] <= Length[seedCheckTerms],
	(* the terms the records hold, among them leaves, as a record's type that is a sort *)
	! ListQ[seedCheckRoots] || (VectorQ[seedCheckRoots, IntegerQ] && (seedCheckRoots === {} || (Min[seedCheckRoots] >= 1 && Max[seedCheckRoots] <= Length[seedCheckTerms])))
]

(* the composite positions whose parts are not all before them; a part a code does not use is 0 *)
seedOrderMismatches[] := Which[
	seedCheckComposite === {}, {},
	Min[seedCheckParts[[seedCheckComposite]]] >= 0 && Max[seedCheckParts[[seedCheckComposite]] - seedCheckComposite] < 0, {},
	True, Pick[seedCheckComposite, MapThread[Function[{row, position}, Min[row] < 0 || Max[row] >= position], {seedCheckParts[[seedCheckComposite]], seedCheckComposite}]]
]

(* the composite positions whose code names no composite term *)
seedUnknownCodes[] := If[ SubsetQ[{4, 5, 6, 7, 9}, Union[seedCheckCodes[[seedCheckComposite]]]],
	{},
	Pick[seedCheckComposite, Function[code, ! MemberQ[{4, 5, 6, 7, 9}, code]] /@ seedCheckCodes[[seedCheckComposite]]]
]

(* the positions of a code whose term has another head, or a used part that is not the term at the part's position,
   or a part where the code has none; parts are taken only of the terms with the code's head *)
seedCodeMismatches[code_] := Block[
	{seedCodePositions = Pick[seedCheckComposite, seedCheckCodes[[seedCheckComposite]], code], seedCodeHead, seedCodePlaces, seedCodeHeaded},
	{seedCodeHead, seedCodePlaces} = Replace[code, {
		4 -> {application, {1, 2}},
		5 -> {lambdaAbstraction, {2, 3}},
		6 -> {dependentFunctionType, {2, 3}},
		7 -> {localDefinition, {2, 3, 4}},
		9 -> {projection, {3}}
	}];
	seedCodeHeaded = Pick[seedCodePositions, Head /@ seedCheckTerms[[seedCodePositions]], seedCodeHead];
	Join[
		Complement[seedCodePositions, seedCodeHeaded],
		If[seedCodeHeaded === {}, {}, Catenate[seedSlotMismatches /@ Range[3]]]
	]
]

(* a slot of the parts over the terms of the code with its head: the subterm at the slot's place, or 0 where none *)
seedSlotMismatches[slot_] := Block[{seedSlotParts = seedCheckParts[[seedCodeHeaded, slot]], seedSlotSubterms, seedSlotNamed},
	If[ slot > Length[seedCodePlaces],
		Pick[seedCodeHeaded, Unitize[seedSlotParts], 1],
		seedSlotSubterms = seedCheckTerms[[seedCodeHeaded, seedCodePlaces[[slot]]]];
		seedSlotNamed = seedCheckTerms[[Clip[seedSlotParts, {1, Length[seedCheckTerms]}]]];
		If[ Min[seedSlotParts] >= 1 && seedSlotSubterms === seedSlotNamed,
			{},
			Pick[seedCodeHeaded, MapThread[Function[{part, subterm, term}, part < 1 || subterm =!= term], {seedSlotParts, seedSlotSubterms, seedSlotNamed}]]
		]
	]
]

seedRowsOf[seed_Association] := Block[{terms = seed["Terms"], codes = seed["Codes"], parts = seed["Parts"], starts = seed["Starts"], rowOf, leafRows, indexed, composite},
	rowOf = ConstantArray[0, Length[terms]];
	leafRows = seedLeafRows[Range[starts[[2]]]];
	(* the other terms come in order of depth, each after its parts, so they are numbered in order *)
	composite = Range[starts[[2]] + 1, Length[terms]];
	rowOf[[composite]] = $termCount + Range[Length[composite]];
	$termCount += Length[composite];
	(* the terms the records hold, where the seed names them: indexing every term costs more than walking again the few
	   parts that the kernel's generated terms, recursors and their rules, share with them, whose rows the arena merges *)
	indexed = Replace[seed["Roots"], Except[_List] :> composite];
	With[{rows = Join[leafRows, seedCompositeRows[composite]]},
		$termIndex = Join[$termIndex, AssociationThread[terms[[indexed]], rowOf[[indexed]]]];
		rows
	]
]

(* The leaves at positions, their row numbers put in rowOf: the constants, bound variables, sorts and natural number
   literals are a row each, made with the others of their kind at once; any other leaf, as a string literal, which is
   a term of parts, goes through termRow after them. *)
$simpleLeafHeads = {constantReference, boundVariable, universeSort, naturalLiteral}

seedLeafRows[positions_List] := Block[{leafKinds = PositionIndex[Function[leaf, If[MatchQ[leaf, naturalLiteral[n_Integer /; n >= 2^62]], "large", Head[leaf]]] /@ terms[[positions]]], simpleAt, simpleRows, otherAt, otherRows},
	simpleAt = Lookup[leafKinds, $simpleLeafHeads, {}];
	simpleRows = Join @@ MapThread[Function[{head, at}, If[at === {}, {}, leafKindRows[head, terms[[positions[[at]]]]]]], {$simpleLeafHeads, simpleAt}];
	otherAt = positions[[Complement[Range[Length[positions]], Join @@ simpleAt]]];
	simpleAt = positions[[Join @@ simpleAt]];
	rowOf[[simpleAt]] = $termCount + Range[Length[simpleAt]];
	$termCount += Length[simpleAt];
	$termIndex = Join[$termIndex, AssociationThread[terms[[simpleAt]], rowOf[[simpleAt]]]];
	{rowOf[[otherAt]], otherRows} = Reap[termRow /@ terms[[otherAt]], compiledKernelInput];
	Join[simpleRows, Replace[otherRows, {{rows_List} :> rows, {} -> {}}]]
]

(* the rows of leaves of one kind, as termRowOf gives them *)
leafKindRows[constantReference, leaves_List] := Transpose[{
	ConstantArray[3, Length[leaves]],
	Lookup[$constantIndex, leaves[[All, 1]], notHandled[]],
	distinctRows[levelListRow, leaves[[All, 2]]],
	ConstantArray[0, Length[leaves]]
}]
leafKindRows[boundVariable, leaves_List] := With[{indices = leaves[[All, 1]]},
	If[! VectorQ[indices, IntegerQ] || Min[indices] < 0, notHandled[]];
	Transpose[{ConstantArray[1, Length[leaves]], indices, ConstantArray[0, Length[leaves]], ConstantArray[0, Length[leaves]]}]
]
leafKindRows[universeSort, leaves_List] := Transpose[{
	ConstantArray[2, Length[leaves]],
	distinctRows[levelRow, leaves[[All, 1]]],
	ConstantArray[0, Length[leaves]],
	ConstantArray[0, Length[leaves]]
}]
leafKindRows[naturalLiteral, leaves_List] := With[{numbers = leaves[[All, 1]]},
	If[! VectorQ[numbers, IntegerQ] || Min[numbers] < 0, notHandled[]];
	If[ Max[numbers] < 2^62,
		Transpose[{ConstantArray[8, Length[leaves]], numbers, ConstantArray[0, Length[leaves]], ConstantArray[0, Length[leaves]]}],
		Function[n, If[n < 2^62, {8, n, 0, 0}, largeLiteralRow[n]]] /@ numbers
	]
]

(* A natural number literal of 2^62 or more is no row the arena holds. It is written as a reference to a constant made
   for its value, one for each distinct value, which environmentInput declares as an axiom of the natural numbers' type:
   a natural number with no value and no rule. A judgement that holds of a constant with no rule holds of any closed
   term of its type put in its place, so a record the arena accepts with the constant is one the kernel of
   TypeChecking.wl accepts with the literal: the arena can only accept less. What needs the literal's value it does not
   accept, and that record is checked again by the kernel of TypeChecking.wl (compiledKernelCheck). A literal below
   2^62 is never made a constant. The arena computes no literal past 2^62 either: a registered operation whose result
   would be larger ends the check with eLiteralOverflow, and never wraps. *)
largeLiteralRow[n_Integer] := {3, largeLiteralIndex[n], $nilRow, 0}

largeLiteralIndex[n_Integer] := Lookup[$largeLiterals, n, If[! IntegerQ[$largeLiteralBase], notHandled[]]; $largeLiterals[n] = $largeLiteralBase + Length[$largeLiterals] + 1]

(* the record of the constant of a large literal *)
largeLiteralRecord[natural_] := <|"Kind" -> "Axiom", "Type" -> constantReference[natural["Type"], {}], "UniverseParameters" -> {}|>

(* the row of each of values, each distinct one made once *)
distinctRows[row_, values_List] := With[{distinct = DeleteDuplicates[values]}, Lookup[AssociationThread[distinct, row /@ distinct], values]]

(* the rows of the composite terms at positions: each a code and its parts' rows, a projection its structure and index *)
seedCompositeRows[{}] := {}
seedCompositeRows[positions_List] := Block[
	{
		compositeCodes = Developer`ToPackedArray[codes[[positions]]],
		partRows = Partition[Developer`ToPackedArray[Prepend[rowOf, 0]][[Flatten[parts[[positions]]] + 1]], 3],
		compositeRows,
		projections
	},
	compositeRows = Join[Transpose[{compositeCodes}], partRows, 2];
	projections = Flatten[Position[compositeCodes, 9, {1}]];
	If[projections =!= {}, compositeRows[[projections]] = projectionRows[positions[[projections]]]];
	compositeRows
]

projectionRows[positions_List] := Function[position, With[{term = terms[[position]]},
	{9, Lookup[$constantIndex, Key[term[[1]]], notHandled[]], term[[2]], rowOf[[parts[[position, 1]]]]}
]] /@ positions

(* the flat table's entries are sown, each run at the offset counted so far *)
flatAppend[values_List] := With[{start = $flatCount + 1}, $flatCount += Length[values]; Sow[values, compiledKernelFlat]; start]

(* A row for each constant, its first columns made for all of them at once: kind, type, value, universe parameters,
   their number, height and hint; then what an inductive type, a constructor, a recursor or a quotient adds. *)
constantRows[records_List] := Block[{constantKinds = Lookup[$kindCodes, Lookup[records, "Kind"], notHandled[]], constantTable, special},
	constantTable = Transpose[Join[
		{
			constantKinds,
			termRows[Lookup[records, "Type"], constantKinds],
			termRows[Lookup[records, "Value", Missing["NoValue"]], constantKinds],
			distinctRows[Function[parameters, levelListRow[levelParameter /@ parameters]], Lookup[records, "UniverseParameters"]],
			Length /@ Lookup[records, "UniverseParameters"],
			Lookup[records, "Height", 0],
			Function[hint, Boole[hint === "Abbreviation"]] /@ Lookup[records, "Hint", None]
		},
		ConstantArray[0, {13, Length[records]}]
	]];
	special = Flatten[Position[constantKinds, 5 | 6 | 7 | 8, {1}]];
	If[special =!= {}, constantTable[[special, 8 ;; 16]] = kindColumns /@ records[[special]]];
	constantTable
]

(* the rows of terms, those not yet in the seed index walked; recursors are kernel-generated (never from the
   seed table) and bypass $termIndex so a recursor type never triggers structural SameQ against a seeded root *)
termRows[terms_List, kinds_List] := Block[{termRowValues = ConstantArray[0, Length[terms]], seedEligible, walked},
	If[ Length[$termIndex] > 0,
		seedEligible = Pick[Range[Length[terms]], MapThread[Function[{kind, term}, kind =!= 7 && term =!= Missing["NoValue"]], {kinds, terms}]];
		If[seedEligible =!= {}, termRowValues[[seedEligible]] = Lookup[$termIndex, terms[[seedEligible]], 0]]
	];
	walked = Pick[Range[Length[terms]], MapThread[Function[{row, term}, row === 0 && term =!= Missing["NoValue"]], {termRowValues, terms}]];
	If[ walked =!= {},
		termRowValues[[walked]] = MapThread[
			Function[{term, kind}, If[kind === 7, recursorTermRow[term], termRow[term]]],
			{terms[[walked]], kinds[[walked]]}
		]
	];
	termRowValues
]

(* columns 8 to 16 of an inductive type's, a constructor's, a recursor's or a quotient's row *)
kindColumns[record_] := Switch[record["Kind"],
	"InductiveType",
		{
			record["NumberOfParameters"],
			record["NumberOfIndices"],
			Length[record["Constructors"]],
			flatAppend[Lookup[$constantIndex, record["Constructors"]]],
			Boole[TrueQ[record["Recursive"]]],
			Boole[Length[record["Constructors"]] == 1 && record["NumberOfIndices"] == 0 && ! TrueQ[record["Recursive"]]],
			0, 0, 0
		},
	"Constructor",
		{$constantIndex[record["InductiveType"]], record["ConstructorIndex"], record["NumberOfParameters"], record["NumberOfFields"], 0, 0, 0, 0, 0},
	"Recursor",
		{
			$constantIndex[record["InductiveType"]],
			record["NumberOfParameters"],
			record["NumberOfMotives"],
			record["NumberOfMinors"],
			record["NumberOfIndices"],
			Boole[TrueQ[record["KLike"]]],
			Boole[TrueQ[record["EliminationUniverse"]]],
			Length[record["Rules"]],
			flatAppend[Block[{$localCompiledTermRow = <||>}, Catenate[KeyValueMap[
				Function[{constructor, rule}, {$constantIndex[constructor], rule["NumberOfParameters"], rule["NumberOfFields"], -recursorRootRow[rule["RightHandSide"]]}],
				record["Rules"]
			]]]]
		},
	"Quotient",
		{$quotientRoleCodes[record["QuotientRole"]], $constantIndex[record["Introduction"]], 0, 0, 0, 0, 0, 0, 0}
]

(* the constructors false and true of the Booleans a comparison of natural numbers gives *)
booleanConstructors[records_, type_] := Replace[functionBody[functionBody[type]], {
	constantReference[booleans_, {}] :> Lookup[$constantIndex, records[booleans]["Constructors"]],
	_ :> notHandled[]
}]

functionBody[dependentFunctionType[_, _, body_, _]] := body
functionBody[other_] := other

(* The program reads the value of a theorem or of an opaque constant in one place, where it checks that constant
   (arenaCheckDeclaration), which refuses one without a value: it unfolds a definition and nothing else. So a theorem or
   an opaque constant among the first trusted constants, which the program declares as they are, goes in without its
   value: its row has 0 there, as the row of an axiom has, and keeps its own kind. The proofs of the constants a batch
   builds on are most of the nodes of an environment, and the memory of a check is in proportion to the nodes of its
   input. The records the input carries keep their values: a declaration the other kernel checks again is checked on
   them. *)
$omitGivenProofs = True

givenWithoutProofs[records_List, trusted_Integer] /; TrueQ[$omitGivenProofs] && trusted > 0 := Join[
	Function[record, If[MemberQ[{"Theorem", "Opaque"}, record["Kind"]], KeyDrop[record, "Value"], record]] /@ Take[records, UpTo[trusted]],
	Drop[records, UpTo[trusted]]
]
givenWithoutProofs[records_List, _Integer] := records

(* When checking an overlay on top of a lazy TTE base with CSR DepBlocks, pull only the transitive
   statement-dependency cone of the overlay declarations + natural-number registrations (zero proof I/O) *)
lazyConeSelection[environment : TypeTheoryEnvironment[store_Symbol], trusted_Integer, natural_, equations_List] := Module[
	{source = store["LazySource"], overlay, seedNames, coneIds, coneLocalNames, baseNames},
	If[ ! lazySourceQ[source] || ! lazyHasDepsQ[source] || trusted =!= lazyEnvironmentCount[source],
		Return[None, Module]
	];
	overlay = store["Overlay"];
	seedNames = Join[
		Catenate[Map[Function[rec, Join @@ recordDependencyNames[rec]], Values[overlay]]],
		Catenate[Map[Function[eq, Join @@ recordDependencyNames[Last[eq]]], equations]],
		If[ AssociationQ[natural],
			Join[
				Lookup[natural, {"Type", "Zero", "Successor"}],
				Values[natural["Operations"]]
			],
			{}
		]
	];
	coneIds = lazyDependencyCone[source, DeleteDuplicates[seedNames], False];
	coneLocalNames = Map[Function[id, lazyLocalName[source, id]], coneIds];
	baseNames = environmentNames[source["Base"]];
	{Join[baseNames, coneLocalNames, Keys[overlay]], Length[baseNames] + Length[coneLocalNames]}
]

(* Universe instantiations share a table across declarations. A lookup gives up after 64 probes.
   Allow one slot per input row, rounded up to a power of two, within 32 to 128 MiB. *)
universeCacheExponent::usage = "universeCacheExponent[count] gives the exponent of the universe instantiation table size for count input nodes."
universeCacheExponent[count_Integer] := Which[count <= 2^20, 20, count <= 2^21, 21, True, 22]

(* The equations of the registrations after the first trustedRegistrations go in as theorems after the environment's
   constants, under names no constant has (registrationEquationRecords): the kernel checks them as it checks any
   theorem, and a registration then need not compare them again. *)
environmentInput[environment_, trusted_Integer, trustedRegistrations_Integer, capacityFactor_] := Catch[Block[
	{
		$constantIndex, $levelIndex = <||>, $levelRows = <||>, $levelCount = 0, $parameterIndex = <||>, $nilRow, $termIndex = <||>, $termTupleIndex = <||>, $localCompiledTermRow = <||>, $limbIndex = <||>, $termCount = 0, $flatCount = 0, $largeLiterals = <||>, $largeLiteralBase = None,
		natural = naturalNumberSettings[environment], equations, coneSelection, constantNames, effectiveTrusted, names, records, seeded, constants, nodes, flat, capacity, large, order
	},
	If[! MatchQ[environmentRules[environment], TypeTheoryRules[KeyValuePattern[{"Prop" -> True, "RewriteRules" -> False, "Quantities" -> False, "Cubical" -> False}]]], notHandled[]];
	equations = registrationEquationRecords[environment, trustedRegistrations + 1];
	coneSelection = lazyConeSelection[environment, trusted, natural, equations];
	If[ coneSelection === None,
		constantNames = environmentNames[environment];
		effectiveTrusted = trusted,
		{constantNames, effectiveTrusted} = coneSelection
	];
	names = Join[constantNames, MapIndexed[Function[{equation, index}, HoldComplete @@ {registrationEquation[First[index]]}], equations]];
	$constantIndex = AssociationThread[names -> Range[Length[names]]];
	(* the constants of the large literals come after the names, where the natural numbers are declared to give them a type *)
	If[AssociationQ[natural], $largeLiteralBase = Length[names]];
	$nilRow = addLevelRow["Nil", {7, 0, 0}];
	records = Join[
		AssociationMap[Function[name, constantStatementRecord[environment, name]], Take[constantNames, UpTo[effectiveTrusted]]],
		AssociationMap[Function[name, constantRecord[environment, name]], Drop[constantNames, UpTo[effectiveTrusted]]],
		AssociationThread[Drop[names, Length[constantNames]] -> Map[Last, equations]]
	];
	seeded = seedRows[$compiledKernelSeed];
	{constants, {nodes, flat}} = Reap[
		With[{rows = Quiet[Check[constantRows[givenWithoutProofs[Values[records], effectiveTrusted]], $Failed]]},
			(* a record that lacks what its kind has, as a recursor without its rules, gives a message: not handled *)
			If[rows === $Failed, notHandled[]];
			If[Length[$largeLiterals] == 0, rows, Join[rows, constantRows[ConstantArray[largeLiteralRecord[natural], Length[$largeLiterals]]]]]
		],
		{compiledKernelInput, compiledKernelFlat}
	];
	large = Function[n, HoldComplete @@ {largeLiteral[n]}] /@ Keys[$largeLiterals];
	(* each is declared after the natural numbers, their zero and successor, before any record a literal can be in *)
	order = Function[index, If[index <= effectiveTrusted, -index, index]] /@ Range[Length[names]];
	If[ large =!= {},
		With[{position = Max[Lookup[$constantIndex, {natural["Type"], natural["Zero"], natural["Successor"]}]]},
			order = Join[Take[order, position], Length[names] + Range[Length[large]], Drop[order, position]]
		];
		records = Join[records, AssociationThread[large -> ConstantArray[largeLiteralRecord[natural], Length[large]]]];
		names = Join[names, large]
	];
	nodes = Replace[Join[seeded, Replace[nodes, {{rows_List} :> rows, {} -> {}}]], {} -> {{8, 0, 0, 0}}];
	flat = Catenate[Replace[flat, {{chunks_List} :> chunks, {} -> {}}]];
	If[ AssociationQ[natural],
		KeyValueMap[
			Function[{operation, role}, With[{c = $constantIndex[operation]},
				constants[[c, 17]] = $roleCodes[role];
				If[MemberQ[{"Equal", "LessEqual"}, role], constants[[c, 18 ;; 19]] = booleanConstructors[records, records[operation]["Type"]]]
			]],
			natural["Roles"]
		]
	];
	(* the nodes declarations make are given up once they fill half the room past the input, so the room is the
	   input's and twice a stretch of declarations': in the 36-module cone of 1,105,505 input nodes the largest
	   declaration made 491,110 with nothing shared, and a declaration that needs more runs the check again with four
	   times the room *)
	capacity = capacityFactor Max[2^20, 2 Length[nodes]];
	<|
		"Nodes" -> Developer`ToPackedArray[nodes],
		"Levels" -> Developer`ToPackedArray[Values[$levelRows]],
		"Constants" -> Developer`ToPackedArray[constants],
		"Flat" -> Developer`ToPackedArray[Append[flat, 0]],
		"Order" -> Developer`ToPackedArray[order],
		"Settings" -> Developer`ToPackedArray[{
			capacity, 65536, 20000,
			If[AssociationQ[natural], $constantIndex[natural["Type"]], 0],
			If[AssociationQ[natural], $constantIndex[natural["Zero"]], 0],
			If[AssociationQ[natural], $constantIndex[natural["Successor"]], 0],
			Min[24, Max[20, Ceiling[Log2[Max[Length[nodes], 1]]] + 1]], universeCacheExponent[Length[nodes]], 18, 2^20, capacityFactor 2^20, 0
		}],
		"Names" -> names,
		"Records" -> records,
		"EnvironmentConstants" -> Length[constantNames],
		"EffectiveTrusted" -> effectiveTrusted,
		"Equations" -> Map[Most, equations],
		"LargeLiterals" -> Length[large]
	|>
], compiledKernelInput]


(* ::Subsection:: *)
(*Checking*)


$failureMessages = <|
	1 -> {"TypeMismatch", "a term does not have the type expected there"},
	2 -> {"TypeExpected", "a term that must be a type is not one"},
	3 -> {"FunctionExpected", "a term whose type is not a function type is applied to an argument"},
	4 -> {"PropositionExpected", "the statement of the theorem is not a proposition"},
	5 -> {"LooseBoundVariable", "a bound variable occurs outside its binder"},
	6 -> {"UniverseArity", "a constant is given another number of universe levels than it takes"},
	7 -> {"UnknownConstant", "it mentions a constant that is not declared before it"},
	8 -> {"ProjectionType", "a projection is of a term whose type is not its structure"},
	9 -> {"ProjectionIndex", "a projection is of a field its structure does not have"},
	10 -> {"ProjectionFromProof", "a projection takes data out of a proof"},
	11 -> {"UndeclaredUniverseParameter", "it mentions a universe parameter that it does not declare"},
	12 -> {"IllFormedTerm", "a part of it is not a term"},
	13 -> {"DeclarationMismatch", "its record does not match the record that checking its declaration gives"},
	14 -> {"UniverseTooLarge", "a field of the constructor lives in a larger universe than its type"},
	15 -> {"ConstructorParameters", "the constructor does not take the parameters of its type first"}
|>

(* the reasons the compiled kernel cannot finish: capacity, for which it runs again with four times the memory,
   and terms it does not handle, for which TypeChecking.wl's kernel checks the environment *)
$capacityStatuses = {22, 23, 24, 25}

(* a registered operation on literals whose result the arena does not hold *)
$literalOverflowStatus = 26

compiledKernelCheck[environment_] := compiledKernelCheck[environment, 0, 0, None]

(* the first trusted constants and registrations are taken as they are, as those of the environment a list of
   declarations extends *)
compiledKernelCheck[environment_, trusted_Integer, trustedRegistrations_Integer] := compiledKernelCheck[environment, trusted, trustedRegistrations, None]

compiledKernelCheck[environment_, trusted_Integer, trustedRegistrations_Integer, recheck_] := Block[{function = compiledKernelFunction[], input, duplicate},
	If[! MatchQ[function, _CompiledCodeFunction], Return[None]];
	input = environmentInput[environment, trusted, trustedRegistrations, 1];
	If[input === None, Return[None]];
	duplicate = FirstPosition[input["Names"], name_ /; ! DuplicateFreeQ[input["Records"][name]["UniverseParameters"]], None, {1}, Heads -> False];
	If[ duplicate =!= None,
		Return[Failure["DuplicateUniverseParameter", <|
			"MessageTemplate" -> messageTemplate["The universe parameters of `1` must be distinct."],
			"MessageParameters" -> {HoldForm @@ input["Names"][[First[duplicate]]]},
			"Position" -> First[duplicate]
		|>]]
	];
	With[{mappedRecheck = If[recheck === None || Lookup[input, "EffectiveTrusted", trusted] === trusted,
			recheck,
			With[{et = input["EffectiveTrusted"]},
				Function[conePos, Replace[recheck[trusted + (conePos - et)], n_Integer :> et + (n - trusted)]]
			]
		]},
		checkedWithRechecks[function, input, mappedRecheck]
	]
]

(* The arena's verdict where it may leave records undecided: in an environment with a literal it does not hold, a record
   it does not accept is not refused by that. recheck[position] checks the record with the kernel of TypeChecking.wl
   and gives the position through which the constants are then taken as they are, and the arena goes on after it; or
   a Failure, which is the verdict; anything else, and no recheck, give None, for which that kernel checks the whole
   environment. Each pass takes at least one more constant as it is, so the passes end. *)
checkedWithRechecks[function_, input_, recheck_] := Module[{current = input, verdict = compiledCheckWith[function, input, 1], through},
	While[MatchQ[verdict, _undecided],
		through = If[recheck === None, None, recheck[First[verdict]]];
		verdict = Which[
			IntegerQ[through] && through >= First[verdict], current = trustedThrough[current, through]; compiledCheckWith[function, current, 1],
			FailureQ[through], through,
			True, None
		]
	];
	verdict
]

(* The input with the constants in order up to the one at position through taken as they are, but for the recursors
   among them: the rules of a recursor are checked after every declaration, which a pass that ends at an undecided
   record does not reach, so a recursor stays checked until a pass ends. The constant at through itself, a recursor or
   not, has been checked by the recheck. *)
trustedThrough[input_, through_Integer] := trustedPrefix[input, First[FirstPosition[Abs[Normal[input["Order"]]], through, {Length[input["Order"]]}, {1}, Heads -> False]], through]

(* The input with the first count constants of its order taken as they are, but for the recursors among them other
   than checked, whose rules are checked after every declaration *)
trustedPrefix[input_, count_Integer, checked_] := With[{order = Normal[input["Order"]], recursors = recursorPositions[input]},
	Append[input, "Order" -> Developer`ToPackedArray[Join[
		Function[index, If[index > 0 && index =!= checked && KeyExistsQ[recursors, index], index, -Abs[index]]] /@ Take[order, UpTo[count]],
		Drop[order, UpTo[count]]
	]]]
]

(* the number of the constants in order that a run of the program declared: the eleventh number of its result, or none
   for a shorter one *)
declaredCount[result_] := Replace[result, {{_, _, _, _, _, _, _, _, _, _, count_Integer, ___} :> Max[count, 0], _ :> 0}]

(* the positions of the recursors among the names of an input *)
recursorPositions[input_] := Association[Function[position, position -> True] /@ Flatten[Position[Lookup[Values[input["Records"]], "Kind"], "Recursor", {1}, Heads -> False]]]

(* The program trusts its input. It reads a node, a level or a constant by the number a row gives, and it takes 0 for
   "nothing": arenaInferType gives 0 for a node below 1 without a failure, and everywhere a 0 from it stands for a
   failure already recorded, so arenaCheckHasType and arenaCheckDeclaration return on it, and the loop over the
   declarations, which reads the status and finds none, declares the constant. A theorem whose row has no value was so
   declared without a proof, and a term with a part 0, a row with an unknown tag or a rule with no right-hand side goes
   the same way. So the program is not run on an input it could skip in: programInputQ reads the arrays that are given
   to it, whatever made them, and compiledCheckWith, the one place that calls the program, answers None without it,
   for which the kernel of TypeChecking.wl checks the environment. What it asks:

	nodes        a tag from 1 to 9; the parts of an application, a function, a function type, a local definition and a
	             projection are rows before their own, so none is 0, past the end or itself; a constant's number and a
	             projection's structure are constants, a level's and a list of levels' are level rows; a bound
	             variable's index, a literal's number and a projection's index are not negative
	levels       a tag from 1 to 7; the parts are rows before their own; numbers are not negative
	constants    a kind from 1 to 9; the type is a node, the universe parameters a level row; the value is a node or 0,
	             and never 0 for a definition, which unfolding reads, nor for a theorem or an opaque constant that the
	             order has checked; an inductive type's constructors, a constructor's type, a recursor's type and the
	             constructor of each of its rules are constants, within the flat table, and a rule's right-hand side is
	             a node; the Booleans of a comparison are constants or 0
	flat table   minus a node where an entry is negative; its last entry the mark 0
	order        every constant once, with a sign: a constant the order left out would be neither checked nor declared
	settings     the natural numbers' type, zero and successor are constants or 0

   Only a theorem or an opaque constant that the order takes as given may have no value.

   A field that a kind does not use is 0, so that a term has one row and a constant one: the third number of an
   application, the second and third of a variable, the value of an axiom, the height of a theorem, the columns of an
   inductive type in the row of a definition. Such a field is not read today; were it given a meaning, the rows that
   hold something there would be forgeries that pass already. *)
programInputQ[input_] := TrueQ[Quiet[Check[programInputCheck[input], False]]]

programInputCheck[input_] := Block[
	{
		inputNodes = input["Nodes"], inputLevels = input["Levels"], inputConstants = input["Constants"], inputFlat = input["Flat"], inputOrder = input["Order"], inputSettings = input["Settings"],
		inputNodeCount, inputLevelCount, inputConstantCount, inputFlatCount
	},
	And[
		Developer`PackedArrayQ[inputNodes, Integer, 2] && Last[Dimensions[inputNodes]] == 4,
		Developer`PackedArrayQ[inputLevels, Integer, 2] && Last[Dimensions[inputLevels]] == 3,
		Developer`PackedArrayQ[inputConstants, Integer, 2] && Last[Dimensions[inputConstants]] == 20,
		Developer`PackedArrayQ[inputFlat, Integer, 1],
		Developer`PackedArrayQ[inputOrder, Integer, 1],
		Developer`PackedArrayQ[inputSettings, Integer, 1] && Length[inputSettings] >= 12,
		(
			inputNodeCount = Length[inputNodes]; inputLevelCount = Length[inputLevels]; inputConstantCount = Length[inputConstants]; inputFlatCount = Length[inputFlat];
			True
		),
		nodeRowsQ[inputNodes, inputNodeCount, inputLevelCount, inputConstantCount],
		levelRowsQ[inputLevels, inputLevelCount],
		constantRowsQ[inputConstants, inputFlat, inputOrder, inputNodeCount, inputLevelCount, inputConstantCount, inputFlatCount],
		With[{negativeEntries = Select[inputFlat, Negative]}, negativeEntries === {} || (Min[negativeEntries] >= -inputNodeCount && FreeQ[inputNodes[[-negativeEntries, 1]], 12])],
		FreeQ[inputNodes[[Select[Join[inputConstants[[All, 2]], inputConstants[[All, 3]]], Function[row, 1 <= row <= inputNodeCount]], 1]], 12],
		inputFlatCount >= 1 && Last[inputFlat] == 0,
		Sort[Abs[inputOrder]] === Range[inputConstantCount],
		rowsWithinQ[inputSettings[[{4, 5, 6}]], 0, inputConstantCount]
	]
]

(* every number from low to high, every row a row before its own, and nothing where nothing is used *)
rowsZeroQ[values_List] := rowsWithinQ[values, 0, 0]

rowsWithinQ[{}, _, _] := True
rowsWithinQ[values_List, low_, high_] := Min[values] >= low && Max[values] <= high

rowsBeforeQ[{}, _] := True
rowsBeforeQ[parts_List, rows_List] := Min[parts] >= 1 && Max[parts - rows] < 0

(* the rows whose tag is one of tags *)
rowsTagged[tags_List, wanted_List] := Pick[Range[Length[tags]], Unitize[Times @@ (Function[tag, tags - tag] /@ wanted)], 0]

nodeRowsQ[nodes_, nodeCount_, levelCount_, constantCount_] := Block[
	{
		nodeTags = nodes[[All, 1]], nodeFirst = nodes[[All, 2]], nodeSecond = nodes[[All, 3]], nodeThird = nodes[[All, 4]],
		numberRows, sortRows, namedRows, binaryRows, localRows, projectedRows, limbRows, largeRows
	},
	And[
		rowsWithinQ[nodeTags, 1, 12] && rowsTagged[nodeTags, {10}] === {},
		(
			numberRows = rowsTagged[nodeTags, {1, 8}]; sortRows = rowsTagged[nodeTags, {2}]; namedRows = rowsTagged[nodeTags, {3}];
			binaryRows = rowsTagged[nodeTags, {4, 5, 6}]; localRows = rowsTagged[nodeTags, {7}]; projectedRows = rowsTagged[nodeTags, {9}];
			limbRows = rowsTagged[nodeTags, {12}]; largeRows = rowsTagged[nodeTags, {11}];
			True
		),
		rowsWithinQ[nodeFirst[[numberRows]], 0, 2^62 - 1] && rowsZeroQ[nodeSecond[[numberRows]]] && rowsZeroQ[nodeThird[[numberRows]]],
		rowsWithinQ[nodeFirst[[sortRows]], 1, levelCount] && rowsZeroQ[nodeSecond[[sortRows]]] && rowsZeroQ[nodeThird[[sortRows]]],
		rowsWithinQ[nodeFirst[[namedRows]], 1, constantCount] && rowsWithinQ[nodeSecond[[namedRows]], 1, levelCount] && rowsZeroQ[nodeThird[[namedRows]]],
		rowsBeforeQ[nodeFirst[[binaryRows]], binaryRows] && rowsBeforeQ[nodeSecond[[binaryRows]], binaryRows] && rowsZeroQ[nodeThird[[binaryRows]]],
		rowsBeforeQ[nodeFirst[[localRows]], localRows] && rowsBeforeQ[nodeSecond[[localRows]], localRows] && rowsBeforeQ[nodeThird[[localRows]], localRows],
		rowsWithinQ[nodeFirst[[projectedRows]], 1, constantCount] && rowsWithinQ[nodeSecond[[projectedRows]], 0, 2^62 - 1] && rowsBeforeQ[nodeThird[[projectedRows]], projectedRows],
		(* no part of a term is a chain row; the chains, and the large literals over them *)
		FreeQ[nodeTags[[Join[nodeFirst[[binaryRows]], nodeSecond[[binaryRows]], nodeFirst[[localRows]], nodeSecond[[localRows]], nodeThird[[localRows]], nodeThird[[projectedRows]]]]], 12],
		limbRowsQ[nodeTags, nodeFirst, nodeSecond, nodeThird, limbRows],
		AllTrue[largeRows, Function[row, largeLiteralRowQ[nodes, row]]]
	]
]

(* chain rows: two limbs each, and 0 or a chain row before it; a top row's limbs are not both 0 *)
limbRowsQ[nodeTags_, nodeFirst_, nodeSecond_, nodeThird_, limbRows_] := With[{rests = nodeThird[[limbRows]]},
	And[
		rowsWithinQ[nodeFirst[[limbRows]], 0, 2^30 - 1] && rowsWithinQ[nodeSecond[[limbRows]], 0, 2^30 - 1],
		With[{linked = Pick[limbRows, Unitize[rests], 1], links = Pick[rests, Unitize[rests], 1]}, rowsBeforeQ[links, linked] && (links === {} || Union[nodeTags[[links]]] === {12})],
		With[{tops = Pick[limbRows, Unitize[rests], 0]}, tops === {} || Min[nodeFirst[[tops]] + nodeSecond[[tops]]] >= 1]
	]
]

(* a large literal's row: its chain a chain row before it, of at most $limbCap limbs, its value 2^62 or more *)
largeLiteralRowQ[nodes_, row_] := With[{chain = nodes[[row, 2]]},
	And[
		1 <= chain < row && nodes[[chain, 1]] == 12 && nodes[[row, 3]] == 0 && nodes[[row, 4]] == 0,
		With[{links = NestWhileList[Function[link, nodes[[link, 4]]], chain, Function[link, link != 0], 1, Quotient[$limbCap, 2] + 1]},
			Last[links] == 0 && With[{length = Length[links] - 1},
				2 length <= $limbCap && (length >= 3 || (length == 2 && nodes[[links[[2]], 2]] + 2^30 nodes[[links[[2]], 3]] >= 4))
			]
		]
	]
]

levelRowsQ[levels_, levelCount_] := Block[
	{levelTags = levels[[All, 1]], levelFirst = levels[[All, 2]], levelSecond = levels[[All, 3]], levelNumberRows, successorRows, pairRows},
	And[
		rowsWithinQ[levelTags, 1, 7],
		(
			levelNumberRows = rowsTagged[levelTags, {1, 2}]; successorRows = rowsTagged[levelTags, {3}]; pairRows = rowsTagged[levelTags, {4, 5, 6}];
			True
		),
		rowsWithinQ[levelFirst[[levelNumberRows]], 0, 2^62 - 1] && rowsZeroQ[levelSecond[[levelNumberRows]]],
		With[{emptyRows = rowsTagged[levelTags, {7}]}, rowsZeroQ[levelFirst[[emptyRows]]] && rowsZeroQ[levelSecond[[emptyRows]]]],
		rowsBeforeQ[levelFirst[[successorRows]], successorRows] && rowsWithinQ[levelSecond[[successorRows]], 0, 2^62 - 1],
		rowsBeforeQ[levelFirst[[pairRows]], pairRows] && rowsBeforeQ[levelSecond[[pairRows]], pairRows]
	]
]

constantRowsQ[constants_, flat_, order_, nodeCount_, levelCount_, constantCount_, flatCount_] := Block[
	{rowKinds = constants[[All, 1]], rowValues = constants[[All, 3]], checkedRows = Select[order, Positive]},
	And[
		rowsWithinQ[rowKinds, 1, 9],
		rowsWithinQ[constants[[All, 2]], 1, nodeCount],
		rowsWithinQ[rowValues, 0, nodeCount],
		rowsWithinQ[constants[[All, 4]], 1, levelCount],
		rowsWithinQ[Flatten[constants[[All, 5 ;; 17]]], 0, 2^62 - 1],
		rowsWithinQ[Flatten[constants[[All, {18, 19}]]], 0, constantCount],
		unusedColumnsQ[constants, rowKinds, constantCount],
		rowsWithinQ[rowValues[[rowsTagged[rowKinds, {2}]]], 1, nodeCount],
		rowsWithinQ[checkedRows, 1, constantCount],
		rowsWithinQ[Pick[rowValues[[checkedRows]], Unitize[(rowKinds[[checkedRows]] - 3) (rowKinds[[checkedRows]] - 4)], 0], 1, nodeCount],
		AllTrue[constants[[rowsTagged[rowKinds, {5}]]], Function[row, inductiveRowQ[row, flat, constantCount, flatCount]]],
		rowsWithinQ[constants[[rowsTagged[rowKinds, {6, 7}], 8]], 1, constantCount],
		AllTrue[constants[[rowsTagged[rowKinds, {7}]]], Function[row, recursorRowQ[row, flat, constantCount, flatCount]]]
	]
]

(* the columns a constant's kind does not use, and the flags, which are 0 or 1: the value of a constant that has none;
   the height and the hint, which a definition has; columns 8 to 16, which an inductive type uses to 13, a constructor
   to 11, a recursor all of and a quotient to 9; the Booleans, which a comparison of natural numbers has; and the
   mark of a declared constant, which the program sets *)
unusedColumnsQ[constants_, kinds_List, constantCount_] := With[
	{compared = rowsTagged[constants[[All, 17]], {14, 15}]},
	And[
		rowsZeroQ[constants[[rowsTagged[kinds, {1, 5, 6, 7, 8, 9}], 3]]],
		rowsZeroQ[Flatten[constants[[rowsTagged[kinds, {1, 3, 4, 5, 6, 7, 8, 9}], {6, 7}]]]],
		rowsWithinQ[constants[[All, 7]], 0, 1],
		rowsZeroQ[Flatten[constants[[rowsTagged[kinds, {1, 2, 3, 4, 9}], 8 ;; 16]]]],
		rowsZeroQ[Flatten[constants[[rowsTagged[kinds, {5}], 14 ;; 16]]]] && rowsWithinQ[Flatten[constants[[rowsTagged[kinds, {5}], {12, 13}]]], 0, 1],
		rowsZeroQ[Flatten[constants[[rowsTagged[kinds, {6}], 12 ;; 16]]]],
		rowsWithinQ[Flatten[constants[[rowsTagged[kinds, {7}], {13, 14}]]], 0, 1],
		rowsZeroQ[Flatten[constants[[rowsTagged[kinds, {8}], 10 ;; 16]]]],
		rowsWithinQ[constants[[All, 17]], 0, 15],
		rowsWithinQ[Flatten[constants[[compared, {18, 19}]]], 1, constantCount],
		rowsZeroQ[Flatten[constants[[Complement[Range[Length[kinds]], compared], {18, 19}]]]],
		rowsZeroQ[constants[[All, 20]]]
	]
]

(* columns 10 and 11 of an inductive type's row: the number of its constructors and where the flat table lists them *)
inductiveRowQ[row_, flat_, constantCount_, flatCount_] := With[{count = row[[10]], start = row[[11]]},
	count == 0 || (start >= 1 && start + count - 1 <= flatCount && rowsWithinQ[flat[[start ;; start + count - 1]], 1, constantCount])
]

(* columns 15 and 16 of a recursor's row: the number of its rules and where the flat table has them, four entries a
   rule: the constructor, its parameters and fields, and minus the row of the right-hand side *)
recursorRowQ[row_, flat_, constantCount_, flatCount_] := With[{count = row[[15]], start = row[[16]]},
	count == 0 || (start >= 1 && start + 4 count - 1 <= flatCount && With[{rules = Partition[flat[[start ;; start + 4 count - 1]], 4]},
		rowsWithinQ[rules[[All, 1]], 1, constantCount] && rowsWithinQ[Flatten[rules[[All, {2, 3}]]], 0, 2^62 - 1] && Max[rules[[All, 4]]] < 0
	])
]

(* Pass an amortized compaction/rollback threshold (half the scratch room, floor 200,000) when callers
   do not specify settings[[14]] explicitly: arenaReinsertScratch rehashes all surviving scratch nodes
   (hNodeMark + 1 .. baseNodes), so requiring each rollback/compaction to reclaim at least half the
   scratch room guarantees reclaimed >= surviving (amortized O(1), preventing quadratic thrashing on
   multi-million-node cones while letting genuine overflow hit eCapacity and trigger the 2x retry). *)
compiledRunSettings[input_] := With[{settings = Normal[input["Settings"]], numNodes = Length[input["Nodes"]]},
	If[ Length[settings] == 12,
		Developer`ToPackedArray[Join[settings, {0, Max[200000, Quotient[settings[[1]] - numNodes, 2]]}]],
		input["Settings"]
	]
]

compiledCheckWith[_, input_, _] /; ! programInputQ[input] := None

compiledCheckWith[function_, input_, capacityFactor_] := Block[{result},
	result = function[input["Nodes"], input["Levels"], input["Constants"], input["Flat"], input["Order"], compiledRunSettings[input]];
	Which[
		! VectorQ[result, IntegerQ],
			None,
		result[[1]] == 0,
			Success["EnvironmentChecked", <|
				"MessageTemplate" -> Replace[successTemplate["EnvironmentChecked"], Except[_String] -> ""],
				"MessageParameters" -> {input["EnvironmentConstants"]},
				"Constants" -> input["EnvironmentConstants"]
			|>],
		(* the run again with twice the room, the constants this one declared taken as they are: their checks read the
		   same rows, and a check writes nothing into the arena that a later one reads but that the constant is declared *)
		MemberQ[$capacityStatuses, result[[1]]] && capacityFactor < 16,
			compiledCheckWith[function, MapAt[Function[settings, Developer`ToPackedArray[ReplacePart[settings, Append[Thread[{1, 2, 10, 11} -> 2 settings[[{1, 2, 10, 11}]]], 7 -> Min[settings[[7]] + 1, 25]]]]], trustedPrefix[input, declaredCount[result], None], "Settings"], 2 capacityFactor],
		(* in an environment with a literal the arena does not hold, a record of the environment that it does not accept,
		   or on which a literal passes its limit, is undecided: it may need the value of such a literal *)
		Or[
			Lookup[input, "LargeLiterals", 0] > 0 && KeyExistsQ[$failureMessages, result[[1]]],
			result[[1]] == $literalOverflowStatus
		] && 1 <= result[[2]] <= input["EnvironmentConstants"],
			undecided[result[[2]]],
		(* a constant made for a large literal is an axiom of a type declared before it, and does not fail *)
		result[[2]] > input["EnvironmentConstants"] + Length[input["Equations"]],
			None,
		(* an equation of a registration that does not check: the failure the registration's own comparison gives,
		   placed after every constant, so that what is declared again before it is all of them *)
		KeyExistsQ[$failureMessages, result[[1]]] && result[[2]] > input["EnvironmentConstants"],
			Replace[First[Drop[input["Equations"], result[[2]] - input["EnvironmentConstants"] - 1]], {role_, name_, statement_} :> Failure["InvalidNaturalNumberOperation", <|
				"MessageTemplate" -> messageTemplate["`1` cannot be registered as `2`: `3` does not hold by computation."],
				"MessageParameters" -> {HoldForm @@ name, role, statement},
				"Position" -> input["EnvironmentConstants"] + 1,
				"RegistrationEquation" -> True
			|>]],
		KeyExistsQ[$failureMessages, result[[1]]] && result[[2]] >= 1,
			Failure[First[$failureMessages[result[[1]]]], <|
				"MessageTemplate" -> messageTemplate["`1` does not check: `2`."],
				"MessageParameters" -> {HoldForm @@ input["Names"][[result[[2]]]], Last[$failureMessages[result[[1]]]]},
				"Position" -> result[[2]]
			|>],
		True,
			None
	]
]
