(* Fresh kernel. The optional LeanLink bridge is never loaded by this test. *)
SetDirectory[DirectoryName[DirectoryName[$InputFileName]]];
If[!DirectoryQ["results"],CreateDirectory["results"]];
Block[{$MessageList={}},
 Get["Kernel/ERH.wl"];
 Get["Kernel/GraphExplorer.wl"];
 finite=ERHWolfram`ExactTests[];
 predicates=KeyDrop[finite,{"CoefficientArrays","UnitDiskErrorExact"}];
 If[!AssociationQ[predicates] || Length[predicates]!=13 || !AllTrue[Values[predicates],TrueQ],
    Print["Exact test failure ",predicates];Exit[1]];
 Print["PASS  13 exact Wolfram checks"];
 generated="results/FiniteCertificatesGenerated.lean";
 ERHWolfram`ExportFiniteCertificates[generated];
 read[path_]:=StringReplace[Import[path,"Text",CharacterEncoding->"UTF-8"],"\r\n"->"\n"];
 If[!FileExistsQ[generated] || read[generated]=!=read["Verification/FiniteCertificatesGenerated.lean"],
   Print["Certificate mismatch"];Exit[1]];
 Print["PASS  Wolfram reproduced the 198 Lean statements"];
 archive=Import["Verification/evidence/proof.wxf","WXF"];
 If[!AssociationQ[archive]||archive["Name"]=!="FieldTarget.FiniteGrid.supplied_erh"||
    Sort[archive["Axioms"]]=!=Sort[{"Classical.choice","Quot.sound","propext"}],Exit[1]];
 Print["PASS  Root archive metadata"];
 If[$MessageList=!={},Exit[1]]
];
