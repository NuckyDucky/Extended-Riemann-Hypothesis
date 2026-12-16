(* The historical drivers stay byte-for-byte intact. Only select paclet locations. *)
If[$SystemID =!= "Windows-x86-64" || $Version =!= "15.0.0 for Microsoft Windows (64-bit) (June 2, 2026)",
 Print["Expected the recorded Windows Wolfram 15.0.0 build."]; Exit[2]];
Do[With[{dir = Environment[item[[1]]], name = item[[2]]},
  If[StringQ[dir],
    PacletDirectoryLoad[dir];
    If[!SameQ[ExpandFileName[PacletObject[name]["Location"]], ExpandFileName[dir]],
      Print["Unexpected paclet path for ", name]; Exit[2]]]],
 {item, {{"ERH_TYPETHEORY", "WolframInstitute/TypeTheory"}, {"ERH_LEANLINK", "Wolfram/LeanLink"}}}];
Get[Environment["ERH_DRIVER"]];
