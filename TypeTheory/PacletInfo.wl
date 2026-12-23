(* ::Package:: *)

PacletObject[<|
	"Name" -> "WolframInstitute/TypeTheory",
	"PublisherID" -> "WolframInstitute",
	"Version" -> "0.100.0",
	"WolframVersion" -> "15.0+",
	"Description" -> "A proof engine for the Calculus of Inductive Constructions, written in the Wolfram Language",
	"Creator" -> "Nikolay Murzin",
	"License" -> "MIT",
	"Keywords" -> {"type theory", "dependent types", "inductive types", "proof assistant", "proof checking"},
	"Categories" -> {"Mathematics"},
	"PrimaryContext" -> "WolframInstitute`TypeTheory`",
	(* metadata only: TypeTheory loads the compiler when it reads Wolfram Language definitions (WolframDefinitions.wl), from
	   Wolfram/Kernel or, where that one alone is installed, from Wolfram/KernelCompiler, the compiler paclet's earlier name *)
	"Dependencies" -> {"Wolfram/Kernel" -> "0.1.*"},
	"Extensions" -> {
		{
			"Kernel",
			"Root" -> "Kernel",
			"Context" -> {"WolframInstitute`TypeTheory`"}
		},
		{"Documentation", "Language" -> "English", "MainPage" -> "Guides/TypeTheory"},
		{"Test", "Root" -> "Tests", "Method" -> "Experimental-v1"},
		(* PacletBuild packs only the declared extensions: the library environments the release saves, which the paclet reads
		   instead of checking them again, and the compiled kernel's library *)
		{
			"Asset",
			"Root" -> "Environments",
			"Assets" -> {
				{"Constructive", "Constructive.wxf"},
				{"Prelude", "Prelude.wxf"},
				{"Integers", "Integers.wxf"},
				{"Rationals", "Rationals.wxf"},
				{"Machine", "Machine.wxf"},
				{"MachineReals", "MachineReals.wxf"},
				{"HomotopyTypeTheory", "HomotopyTypeTheory.wxf"},
				{"Cubical", "Cubical.wxf"},
				{"Wolfram23", "Wolfram23.wxf"},
				{"ZFC", "ZFC.wxf"},
				{"NumberTheory", "NumberTheory.wxf"},
				{"HigherOrderLogic", "HigherOrderLogic.wxf"}
			}
		},
		{"LibraryLink", "Root" -> "LibraryResources"}
	}
|>]
