(* Tests run in a fresh local Wolfram 15 kernel. No LeanLink or network access. *)
SetDirectory[DirectoryName[DirectoryName[$InputFileName]]];
If[!DirectoryQ["results"],CreateDirectory["results"]];
Print[{$Version,$ProcessID}];
Get["Kernel/PrimeCylinder.wl"];
Begin["PrimeCylinder15`"];
results=<||>;
verify[name_,value_]:=(AssociateTo[results,name->TrueQ[value]];Print[If[TrueQ[value],"PASS  ","FAIL  "],name]);
Block[{$MessageList={}},
refs=Import["Tests/Reference.json","RawJSON"];
models=model@@@windows;
verify["Right-handed orthonormal tag frame",Simplify[tagBasis.Transpose[tagBasis]==IdentityMatrix[3]&&Det[tagBasis]==1]];
verify["Reference row count",Length[refs]==270];
verify["Cubic discriminant",Discriminant[z^3-z-1,z]==-23];
verify["Ramification",class[23][[2;;3]]=={"ramified",0}];
verify["Class permutation agrees with rotor for every p <= 853",And@@Table[
  With[{q=rotor[r[[4]],r[[5]]]},Simplify[(rotate[q,#]& /@verts)==verts[[r[[6]]]]]],{r,data[853]}]];
verify["Exact incoming unit rotors and slots",And@@Flatten[Table[With[{q=s["Incoming"]},
 q.q==1&&Simplify[(rotate[q,#]& /@verts)==verts[[s["Slots"]]]]],{mo,models},{s,mo["Steps"]}]]];
checkRow[r_]:=Module[{mo=models[[r[[1]]]],cut=N[r[[2]]],clock=r[[3]],pose,pts,ph,v,g,observed},
 pose=state[mo,cut,clock];pts=pose["Points"];ph=phases[pts];
 v=N[boxVolumes[mo,cut]];g=greenBlocks[mo,cut];
 observed={pose["Step"]["Prime"],pose["Step"]["Slots"],N[score[mo["Rows"],cut]],
  pose["Pose"],pts,pose["Speed"],ph[[1]],ph[[2]],v,g,Table[cornerVolume[mo,cut,k,clock],{k,3}],N[masses[mo,cut]]};
 Join[MapThread[Max[Abs[Flatten[{N[#1-#2]}]]]&,{observed,Drop[r,3]}],
 {Abs[Norm[pose["Pose"]]-1],Norm[Total[pts]],Max[Abs[Norm[Subtract@@#]-Sqrt[3]]& /@Subsets[pts,{2}]],
 Abs[Min[v]-Total[g]],Abs[N[score[mo["Rows"],cut]-masses[mo,cut].{1,-1}]]}]];
errs=checkRow /@ refs;
maxErr=Max/@Transpose[errs];Print["Max errors ",maxErr];
MapThread[verify[#1,#2<10^-10]&,
 {{"Step prime","Slot order","Box score","Quaternion components","Rotated corners","Axial speed","Across phase","Along phase",
   "Both box volumes","Green decomposition","All three horn integrals","Quadratic and tensor masses",
   "Unit norm","Centroid","Pair distances","Cancellation identity","Mass difference"},maxErr}];
rows=models[[3]]["Rows"];
verify["829 arrival excluded, 830 included",FullSimplify[Exp[score[rows,829]-score[rows,830]]==829^2]&&score[rows,829]>0>score[rows,830]];
verify["2p exit inclusive",Length[active[{class[59]},118]]==1&&active[{class[59]},118.001]=={}];
verify["Both clocks agree at midpoint borders",Max[Flatten[Table[Norm[state[mo,u,"Weighted"]["Pose"]-state[mo,u,"Gap"]["Pose"]],{mo,models},{u,mo["Borders"]}]]]<10^-12];
verify["All 32 static geometries resolve",And@@Flatten[Table[With[{gg=geometry[mo["A"],mo["B"],k,md]},
 MatrixQ[gg["Range"],NumericQ]&&!FreeQ[gg["Base"],_GraphicsComplex]],{mo,models},{k,0,3},{md,{"Weighted","Gap"}}]]];
Print["100 moving states and two live layers in seconds ",First@AbsoluteTiming[
 Do[With[{pose=state[models[[3]],u,"Weighted"]},slice[models[[3]],u,0,pose];normalLive[pose]],{u,N@Subdivide[821,853,99]}]]];
verify["No kernel messages",$MessageList==={}]];
Export["results/Regression.json",results,"RawJSON"];
If[!AllTrue[Values[results],TrueQ],Exit[1]];
End[];
