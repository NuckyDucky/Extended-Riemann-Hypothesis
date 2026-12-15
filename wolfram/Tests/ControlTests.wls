(* Reopen the actual .nb through the front end. Run its own initialization and
   control actions in an isolated kernel. Only mouse coordinates are injected. *)
SetDirectory[DirectoryName[DirectoryName[$InputFileName]]];
If[!DirectoryQ["results"],CreateDirectory["results"]];
Print[{$Version,$ProcessID}];
UsingFrontEnd[
 ob=NotebookOpen[FileNameJoin[{Directory[],"Notebooks/PrimeCylinder.nb"}],Visible->False];
 doc=NotebookGet[ob];
 im=Rasterize[ob,"Image",ImageResolution->92];
 Export["results/Opening.png",im];
 messages=Cases[NotebookGet[ob],Cell[_,"Message",___],Infinity];
 NotebookClose[ob]];
code=First[Cases[doc,DynamicBox[ToBoxes[expr_,StandardForm],___]:>HoldComplete[expr],Infinity]];
(* Capture before running definitions so no UI callback runs during inspection. *)
Begin["PrimeCylinder15`"];
checks=<||>; expect[n_,v_]:=(AssociateTo[checks,n->TrueQ[v]];Print[If[TrueQ[v],"PASS  ","FAIL  "],n]);
Block[{$MessageList={}},
expect["Front-end rendered notebook",Min[ImageDimensions[Global`im]]>700&&Global`messages==={}];
expect["Reader preserves PatternTest",!FreeQ[Global`code,_PatternTest]];
module=First@Cases[Global`code,dm_DynamicModule:>HoldComplete[dm],Infinity];
buttons=Cases[module,Button[_,act_,___]:>HoldComplete[act],Infinity];
setters=Cases[module,Dynamic[_,f_Function,___]:>HoldComplete[f],Infinity];
events=Cases[module,RuleDelayed[key_String,act_]:>{key,HoldComplete[act]},Infinity];
init=First@Cases[module,RuleDelayed[Initialization,act_]:>HoldComplete[act],Infinity];
vars=First@Cases[module,HoldPattern[DynamicModule[v_,___]]:>HoldComplete[v],Infinity];
Print[Length/@{buttons,setters,events}];
If[Length[buttons]!=12||Length[setters]!=4||Length[events]!=6,Exit[2]];
press[j_]:=ReleaseHold[buttons[[j]]];
enter[j_,val_]:=ReleaseHold[setters[[j]]][val];
pointer[j_,pt_]:=(mouse=pt;ReleaseHold[events[[j,2]]]);
ReleaseHold[Global`code];
ReleaseHold[vars];ReleaseHold[init/.HoldPattern[MousePosition["ScreenAbsolute"]]:>mouse];
expect["Initialization",ready&&playing&&AssociationQ[m]&&AssociationQ[st]&&fmt[1]=="1.00000"];
(* Buttons are in visual row order. Pause is ninth. *)
press[9];snapshot={x,cams,st};tick[];expect["Pause freezes cutoff, pose and cameras",!playing&&snapshot==={x,cams,st}];
press[9];last-=.05;tick[];expect["Resume and clockwise autoplay",playing&&x>First[snapshot]&&And@@Thread[cams[[All,1]]<home[[All,1]]]];
Do[
 press[3+3 (j-1)];snapshot=cams;last-=.05;tick[];pointer[1+3 (j-1),{20,20}];pointer[2+3 (j-1),{55,80}];pointer[3 j,{55,80}];
 expect["Lock "<>ToString[j],locks[[j]]&&cams[[j]]===snapshot[[j]]&&cams[[3-j]]=!=snapshot[[3-j]]];
 press[3+3 (j-1)];snapshot={x,cams,st["Pose"]};pointer[1+3 (j-1),{20,20}];pointer[2+3 (j-1),{55,80}];pointer[3 j,{55,80}];
 held=cams[[j]];last-=.05;tick[];
 expect["Drag "<>ToString[j],playing&&x>First[snapshot]&&st["Pose"]=!=snapshot[[3]]&&!auto[[j]]&&auto[[3-j]]&&held===cams[[j]]&&held=!=snapshot[[2,j]]&&cams[[3-j]]=!=snapshot[[2,3-j]]];
 press[4+3 (j-1)];expect["Orbit toggle "<>ToString[j],auto[[j]]];press[5+3 (j-1)];expect["Camera reset "<>ToString[j],cams[[j]]==home[[j]]],
 {j,2}];
Do[enter[1,j];expect["Rail "<>ToString[j],win==j&&x==Mean[windows[[j]]]&&m["A"]==windows[[j,1]]],{j,4}];
enter[2,"Gap"];expect["Gap only",mode=="Gap"&&st==state[m,x,"Gap"]];
enter[2,"Weighted"];expect["Weighted",mode=="Weighted"&&st==state[m,x,"Weighted"]];
enter[3,83.75];expect["Numeric entry",!playing&&x==83.75];enter[4,91.25];expect["Slider",x==91.25];
press[10];expect["Down",x==91];press[11];expect["Up",x==92];
press[1];expect["829",x==829&&win==3&&score[m["Rows"],x]>0];press[2];expect["830",x==830&&score[m["Rows"],x]<0];
enter[3,900];expect["Clip right",x==853];enter[4,700];expect["Clip left",x==821];
Do[rate=r;expect["Rate "<>ToString[r],Abs[First[advance[windows[[win]],821.,cams,auto,locks,1.,rate]]-821-r]<10^-10],{r,{.5,1.,2.,4.}}];
expect["Wrap",First[advance[{821,853},852.5,cams,auto,locks,1.,1.]]==821.5];
surf=2;view="Space";press[12];expect["Global reset",!playing&&x==829&&surf==0&&rate==1.&&view=="Normal"&&cams==home&&auto=={True,True}&&locks=={False,False}];
expect["No kernel messages",$MessageList==={}]];
Export["results/ControlTests.json",checks,"RawJSON"];
If[!AllTrue[Values[checks],TrueQ],Exit[1]];End[];
