(* scripts/run_tests.wls with the compiler's paclet loaded first from the directory KernelCompiler beside the
   tree's root, for a kernel with no paclet installed and no network: <kernel> -f with_kernelcompiler.wls <test files>.
   Both columns of a v2 run take the compiler this way, so they run the same code. The directory holds Wolfram/Kernel
   or Wolfram/KernelCompiler, as the paclet was named before; the versions of both names are printed. *)
With[{compiler = FileNameJoin[{Directory[], "KernelCompiler"}]},
	If[DirectoryQ[compiler], PacletDirectoryLoad[compiler]];
	Print["KernelCompiler: ", Map[Function[name, name -> Through[PacletFind[name]["Version"]]], {"Wolfram/Kernel", "Wolfram/KernelCompiler"}]]
]
Get[FileNameJoin[{Directory[], "scripts", "run_tests.wls"}]]
