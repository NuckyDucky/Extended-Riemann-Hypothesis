(* Run from a fresh kernel. Inject only the eta-generated rows into the unmodified widget. *)
SetDirectory[DirectoryName[$InputFileName]];
Get["DirectedEta.wl"];
Get["../Kernel/PrimeCylinder.wl"];
Begin["PrimeCylinder15`"];
Print[{$Version,$ProcessID}];
refs=Import["../Tests/Reference.json","RawJSON"];
eta=DirectedEta`row /@ Prime[Range[PrimePi[853]]];
Print[Table[{p,DirectedEta`terms[p]},{p,{2,3,13,29,59,829}}]];
(* Localize the original lookup before constructing any cached model. *)
Block[{data,class,$MessageList={}},
 data[853]=eta;
 class[_]:=Throw["Cubic branch invoked"];
 models=model@@@windows;
 check[r_]:=Module[{mo=models[[r[[1]]]],cut=N[r[[2]]],md=r[[3]],s,ph,values},
   s=state[mo,cut,md];ph=phases[s["Points"]];
   values={s["Step"]["Prime"],s["Step"]["Slots"],N[score[mo["Rows"],cut]],s["Pose"],
      s["Points"],s["Speed"],ph[[1]],ph[[2]],N[boxVolumes[mo,cut]],greenBlocks[mo,cut],
      Table[cornerVolume[mo,cut,k,md],{k,3}],N[masses[mo,cut]]};
   Max[Abs[Flatten[values]-Flatten[Drop[r,3]]]]];
 errs=check /@ refs;
 Print[{"Rows",Length[errs],"Max error",Max[errs],"Messages",$MessageList}];
 If[!TrueQ[Length[errs]==270 && Max[errs]<10^-10 && $MessageList==={}],Exit[1]]];
 If[!TrueQ[eta===data[853]],Print[Select[Transpose[{eta,data[853]}],First[#]!=Last[#]&]];Exit[2]];
 Print["All eta rows match the cubic, including the full signed quaternions."];
End[];
