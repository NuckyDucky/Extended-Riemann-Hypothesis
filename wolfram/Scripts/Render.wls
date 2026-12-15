(* Reopen a copy of the delivered notebook with controlled initial values.
   The same DynamicModule and all its initialization code are used. *)
SetDirectory[DirectoryName[DirectoryName[$InputFileName]]];
If[!DirectoryQ["results"],CreateDirectory["results"]];
doc=Get["Notebooks/PrimeCylinder.nb"];
Begin["PrimeCylinder15`"];
cases={{"Cutoff-829",3,829.,0,"Weighted","Normal"},{"Cutoff-830",3,830.,0,"Weighted","Normal"},
 {"Complex",1,66.5,1,"Weighted","Plane"},{"Spatial",2,121.5,2,"Gap","Space"},{"Blue",4,96.,3,"Weighted","Normal"}};
ok=True;
UsingFrontEnd[
 Do[With[{file=spec[[1]],w=spec[[2]],c=spec[[3]],srf=spec[[4]],md=spec[[5]],vw=spec[[6]]},
  copy=Global`doc/.{HoldPattern[Set[win,3]]:>Set[win,w],HoldPattern[Set[surf,0]]:>Set[surf,srf],
    HoldPattern[Set[mode,"Weighted"]]:>Set[mode,md],HoldPattern[Set[view,"Normal"]]:>Set[view,vw],
    HoldPattern[Set[x,826.25]]:>Set[x,c],HoldPattern[Set[playing,True]]:>Set[playing,False]};
  ob=NotebookPut[Append[copy,Visible->False]];
  im=Rasterize[ob,"Image",ImageResolution->92];
  n=Length[Cases[NotebookGet[ob],Cell[_,"Message",___],Infinity]];
  NotebookClose[ob];Print[{file,ImageDimensions[im],n}];
  If[n!=0||Min[ImageDimensions[im]]<700,ok=False];
  Export["results/"<>file<>".png",im]],{spec,cases}]];
If[!ok,Exit[1]];End[];
