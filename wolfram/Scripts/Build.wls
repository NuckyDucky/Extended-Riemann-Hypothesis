(* Build a single native output cell. Parse only at build time. On opening,
   the outer dynamic installs its literal definitions in a private context,
   then returns one instance. No Get, external file, or string evaluation
   is needed by the reader. *)
SetDirectory[DirectoryName[DirectoryName[$InputFileName]]];
source=Import["Kernel/PrimeCylinder.wl","Text"];
body=First[StringSplit[Last[StringSplit[source,"(* BEGIN EMBED *)"]],"(* END EMBED *)"]];
Begin["PrimeCylinder15`"];
Global`held=ToExpression["("<>Global`body<>"\ninstrument[])",InputForm,HoldComplete];
End[];
If[Head[held]=!=HoldComplete,Exit[2]];
box=held/.HoldComplete[expr_]:>DynamicBox[ToBoxes[expr,StandardForm],TrackedSymbols:>{},SynchronousUpdating->False];
nb=Notebook[{Cell[BoxData[box],"Output",CellMargins->{{10,10},{8,8}},ShowCellBracket->False]},
 Background->RGBColor[.033,.060,.106],WindowTitle->"Prime Cylinder  |  ERH",WindowSize->{1030,890},WindowMargins->{{Automatic,80},{Automatic,35}},
 ShowCellBracket->False,StyleDefinitions->"Default.nb",Magnification->1.];
(* The front end can misread InputForm pattern tests as products. Use explicit PatternTest and other heads in the computation, conventional notebook syntax for window options. *)
str=ToString[FullForm[box],OutputForm,PageWidth->Infinity,CharacterEncoding->"ASCII"];
template=ToString[nb /. _DynamicBox->boxPlaceholder,InputForm,PageWidth->Infinity,CharacterEncoding->"ASCII"];
Export["Notebooks/PrimeCylinder.nb",StringReplace[template,"boxPlaceholder"->str],"Text"];
If[Head[Get["Notebooks/PrimeCylinder.nb"]]=!=Notebook,Exit[3]];
Print[{$ProcessID,$Version,FileByteCount["Notebooks/PrimeCylinder.nb"],Head[Get["Notebooks/PrimeCylinder.nb"]]}];
