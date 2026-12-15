(* Prime Cylinder | Nicholas Scott | ERH project. Native WL 15.
   Get this file and evaluate PrimeCylinder15`instrument[].
   Arithmetic adapted from ERH-ClassicCylinder.wl and checked against the
   December 2 HTML, git blob 8c6962509e831cfc800f04e6fdc0d03571894d7c. *)
Begin["PrimeCylinder15`"];
(* BEGIN EMBED *)
windows = {{59,101},{101,167},{821,853},{64,128}};
verts = {{0,1,0},{0,-1/2,Sqrt[3]/2},{0,-1/2,-Sqrt[3]/2}};
colors = {RGBColor[1,.32,.35],RGBColor[1,.82,.23],RGBColor[.30,.59,1]};
signs = {RGBColor[.24,.82,.72],RGBColor[.88,.38,.65]};
green = RGBColor[.60,.95,.42];
bg = RGBColor[.033,.060,.106];
muted = RGBColor[.64,.72,.83];
names = {"A","B","C"};
axial = 425/37;
qr = Union[Mod[Range[1,22]^2,23]];
(* Exact root count, then orient the three-cycle by the power-sum recurrence.
   Row: p, class, coefficient, axis, angle, slot permutation, root count. *)
class[p_Integer?PrimeQ] := Module[{roots,r,t,d,h},
 roots=Select[Range[0,p-1],Mod[#^3-#-1,p]==0&]; r=Length[roots];
 If[p==23,Return[{p,"ramified",0,{1,0,0},0,{1,2,3},r}]];
 Switch[r,
  3,{p,"fixed",-2,{1,0,0},0,{1,2,3},r},
  1,{p,"swap",0,{0,1,0},Pi,{1,3,2},r},
  0,t=ConstantArray[0,2 p+2]; t[[1;;3]]={3,0,2};
    Do[t[[j+1]]=Mod[t[[j-1]]+t[[j-2]],p],{j,3,2 p+1}];
    d=Mod[t[[2 p+2]]-t[[p+3]],p];
    h=SelectFirst[Range[0,p-1],Mod[#^2+23,p]==0&];
    If[d==h,{p,"turn",1,{1,0,0},2 Pi/3,{2,3,1},r},
            {p,"turn",1,{1,0,0},-2 Pi/3,{3,1,2},r}],
  _,Failure["PrimeClass",<|"Prime"->p,"Roots"->roots|>]]
];
data[b_Integer] := data[b] = class /@ Prime[Range[PrimePi[b]]];
(* At p itself the arrival is still excluded. At 2p the exit is still included. *)
active[rows_,x_] := Select[rows,x/2<=#[[1]]<x&];
score[rows_,x_] := Log[Times@@(#[[1]]^#[[3]]& /@ active[rows,x])];
mul[q_,r_] := Join[{First[q] First[r]-Rest[q].Rest[r]},First[q] Rest[r]+First[r] Rest[q]+Cross[Rest[q],Rest[r]]];
rotor[axis_,angle_] := Join[{Cos[angle/2]},Sin[angle/2] axis];
rotate[q_,v_] := Rest[mul[mul[q,Prepend[v,0]],Join[{First[q]},-Rest[q]]]];
mass[cells_,bias_,a_,b_] := Total[(Max[0,Min[b,#[[2]]]-Max[a,#[[1]]]] (bias+#[[3]]))& /@ cells];

(* Prime midpoint cells and arithmetic cells are different partitions. Split each
   move at every score event, then normalize the positive rates to the same angle.
   Prefix rotors act from the LEFT, including primes preceding the display rail. *)
model[a_Integer,b_Integer] := model[a,b] = Module[{rows,marks,cuts,cells,nc,bias,borders,q={1,0,0,0},slots={1,2,3},steps,row,lo,hi,sub,rates,slopes,phases,pieces,step},
 rows=Select[data[853],#[[1]]<=b&]; If[!AllTrue[rows,ListQ],Return[$Failed]];
 marks=Select[rows,a<=#[[1]]<=b&]; If[marks==={},Return[$Failed]];
 cuts=Sort[DeleteDuplicates[Join[{a,b},Select[Flatten[({#[[1]],2 #[[1]]}&)/@Select[rows,#[[3]]!=0&]],a<#<b&]]]];
 cells=({#[[1]],#[[2]],score[rows,Mean[#]]}&)/@Partition[cuts,2,1];
 nc=({#[[1]],#[[2]],N[#[[3]],20]}&)/@cells;
 bias=1+Max[Join[{Abs[N[score[rows,a],20]]},Abs[nc[[All,3]]]]];
 borders=Join[{a},Mean/@Partition[marks[[All,1]],2,1],{b}];
 Do[q=Expand[mul[rotor[row[[4]],row[[5]]],q]]; slots=row[[6,slots]],{row,Select[rows,#[[1]]<a&]}];
 steps=Table[
  row=marks[[j]]; lo=borders[[j]];hi=borders[[j+1]];
  sub=Join[{lo},Select[cuts,lo<#<hi&],{hi}];
  rates=(bias+N[score[rows,Mean[#]],20]&)/@Partition[sub,2,1];
  slopes=N[row[[5]],20] rates/(rates.Differences[sub]);
  phases=Prepend[Accumulate[slopes Differences[sub]],0];
  pieces=Table[{sub[[i]],sub[[i+1]],phases[[i]],slopes[[i]]},{i,Length[slopes]}];
  step=<|"Prime"->row[[1]],"Kind"->row[[2]],"Axis"->row[[4]],"Angle"->row[[5]],"From"->lo,"To"->hi,"Incoming"->q,"Slots"->slots,"Weighted"->pieces,"Gap"->{{lo,hi,0,N[row[[5]]/(hi-lo),20]}}|>;
  q=Expand[mul[rotor[row[[4]],row[[5]]],q]];slots=row[[6,slots]];step,
  {j,Length[marks]}];
 <|"A"->a,"B"->b,"Rows"->rows,"Marks"->marks,"Cuts"->cuts,"Cells"->cells,"NC"->nc,"Bias"->bias,"Borders"->borders,"Steps"->steps|>
];
state[m_Association,x_?NumericQ,mode_String:"Weighted"] := Module[{s,p,t,q,pts,spd,z=Clip[x,{m["A"],m["B"]}]},
 s=SelectFirst[m["Steps"],z<#["To"]&,Last[m["Steps"]]];
 p=SelectFirst[s[mode],z<#[[2]]&,Last[s[mode]]];
 t=N[p[[3]]]+N[p[[4]]] (z-p[[1]]);q=mul[rotor[s["Axis"],N[t]],N[s["Incoming"]]];
 pts=rotate[q,#]& /@ N[verts];
 spd=If[s["Kind"]==="swap",1+axial verts[[s["Slots"],3]] Cos[t] p[[4]],{1,1,1}];
 <|"Step"->s,"Angle"->t,"Pose"->q,"Points"->pts,"Speed"->spd|>
];
phase[v_List] := {v[[3]],(v[[1]]-v[[2]])/Sqrt[3]};
phases[pts_List] := {phase[pts.{0,1/Sqrt[2],1/Sqrt[2]}],phase[pts[[All,1]]]};
boxR[s_,x_] := Sqrt[Abs[s]/(Pi Sqrt[x])];
radius[pt_List] := Norm[Rest[pt]];
rail[m_,x_,surf_] := N[(m["B"]-m["A"])/axial (If[surf==0,Log[x/m["A"]]/Log[m["B"]/m["A"]],(x-m["A"])/(m["B"]-m["A"])]-1/2)];
(* With u=log x the signed integral is S dx/x^(3/2), irrespective of display scale. *)
boxVolumes[m_,x_] := Table[Total[If[x>#[[1]],2 Max[0,sgn #[[3]]] (1/Sqrt[#[[1]]]-1/Sqrt[Min[x,#[[2]]]]),0]& /@m["Cells"]],{sgn,{1,-1}}];
greenBlocks[m_,x_] := Module[{bounds,v,d,inside,variation},
 bounds=Join[{m["A"]},Select[(First /@ Select[m["Marks"],#[[2]]==="fixed"&]),m["A"]<#<x&],{x}];
 d=Table[Total[Table[With[{l=Max[u[[1]],c[[1]]],r=Min[u[[2]],c[[2]]],s=N[c[[3]]]},
      If[l<r,2 (1/Sqrt[N[l]]-1/Sqrt[N[r]]) {Max[s,0],Max[-s,0]},{0.,0.}]],{c,m["Cells"]}]],{u,Partition[bounds,2,1]}];
 v=Total[d];
 inside=Total[Max[0,Min[#]]& /@d];variation=Total[Abs[d.{1,-1}]];
 {inside,Max[0,(variation-Abs[v.{1,-1}])/2]}
];
(* Integral of pi times squared transverse radius in the original x coordinate. *)
cornerVolume[m_,x_,k_Integer,mode_String] := Module[{integral=0,len,s,p,l,sl},
 Do[If[x>s["From"],
  If[s["Kind"]=!="swap"||s["Slots"][[k]]==1,
   integral+=Min[x,s["To"]]-s["From"],
   Do[If[x>p[[1]],len=Min[x,p[[2]]]-p[[1]];sl=p[[4]];
     l=If[PossibleZeroQ[sl],len Cos[2 p[[3]]],Cos[2 p[[3]]+sl len] Sin[sl len]/sl];
     integral+=(5 len+3 l)/8],{p,s[mode]}]]],{s,m["Steps"]}];N[Pi integral]
];
masses[m_,x_] := Module[{r=active[m["Rows"],x]},
 {Log[Times@@(If[#[[1]]!=23&&MemberQ[qr,Mod[#[[1]],23]],#[[1]]^2,1]& /@r)],
  Log[Times@@(If[#[[1]]!=23,#[[1]]^((#[[7]]-1)^2),1]& /@r)]}
];
(* Exact right-handed basis for the integral tag frame. Numerical projection uses a cached matrix. *)
tagBasis=With[{u={-1,-1,1}/Sqrt[3],v={1,-1,0}/Sqrt[2]},{u,v,Cross[u,v]}];
tagMatrix=N[tagBasis];
tag[v_List]:=v.tagMatrix;
contributions[pts_] := Module[{v=pts.{0,1/Sqrt[2],1/Sqrt[2]}},{{0,0},{v[[3]],0},{v[[3]],v[[1]]/Sqrt[3]},{v[[3]],(v[[1]]-v[[2]])/Sqrt[3]}}];


(* Cache both clocks at exactly the same knots. Add samples inside short steps.
   Phase channels are measured before applying either camera. *)
samples[a_,b_,mode_] := samples[a,b,mode] = Module[{m=model[a,b],xs},
 xs=Union[N[Join[Subdivide[a,b,216],m["Cuts"],m["Borders"],
    Flatten[Subdivide[First[#],Last[#],16]& /@ Partition[m["Borders"],2,1]]]]];
 Table[With[{pt=state[m,z,mode]["Points"]},{z,pt,phases[pt]}],{z,xs}]
];
ink=RGBColor[.92,.96,1]; panel=RGBColor[.066,.102,.163]; border=RGBColor[.17,.235,.32];
cyan=RGBColor[.35,.84,1]; size={462,306};
label[s_,n_:12,c_:ink]:=Style[s,FontFamily->"Segoe UI",FontSize->n,FontColor->c];
signColor[s_]:=signs[[If[s>=0,1,2]]];
unitRing=N[Table[{0,Cos[t],Sin[t]},{t,0,2 Pi-Pi/18,Pi/18}]];
ring[z_,r_,o_:0]:=(# + {z,o,0}& /@ (r unitRing));
closed[v_]:=Line[Append[v,First[v]]];
(* One indexed polygon batch per continuous piece. Never bridge a jump. *)
mesh[rings_,col_] := Module[{n=Length[First[rings]],l=Length[rings],faces},
 faces=Flatten[Table[With[{i=k n+j,h=k n+Mod[j,n]+1},{i,h,h+n,i+n}],{k,0,l-2},{j,1,n}],1];
 {EdgeForm[None],Glow[col],Black,Opacity[.185],
  GraphicsComplex[Join@@rings,Polygon[Join[faces,{Reverse[Range[n]],Range[n]+(l-1)n}]]],
  Opacity[.64],AbsoluteThickness[1.1],closed[First[rings]],closed[Last[rings]]}
];
mark3[z_,row_] := {Text[Style[If[row[[2]]==="fixed","\[FilledUpTriangle]","\[CenterDot]"],
    FontFamily->"Segoe UI Symbol",If[row[[2]]==="fixed",17,14],If[row[[2]]==="fixed",green,muted]],{z,0,0}]};
geometry[a_,b_,surf_,mode_] := geometry[a,b,surf,mode]=Module[
 {m=model[a,b],sm=samples[a,b,mode],r,tracks,shells,ext,ticks},
 r[z_]:=rail[m,z,surf];
 tracks=Table[{colors[[k]],AbsoluteThickness[If[surf==k,2.6,1.65]],Opacity[If[surf==k,1,.76]],
   Dashing[If[k==2,{.013,.008},{}]],Line[({r[#[[1]]],0,0}+#[[2,k]])& /@ sm]},{k,3}];
 shells=If[surf==0,
   Table[With[{s=N[c[[3]]]},If[s==0,{},mesh[Table[With[{d=boxR[s,z]},ring[r[z],d,Sign[s] d]],{z,N@Subdivide[c[[1]],c[[2]],6]}],signColor[s]]]],{c,m["Cells"]}],
   mesh[(ring[r[#[[1]]],radius[#[[2,surf]]]]& /@ sm),colors[[surf]]]];
 ext=Max[1.19,If[surf==0,Max[2 boxR[N[#[[3]]],#[[1]]]& /@ m["Cells"]],1]];
 ticks=mark3[r[First[#]],#]& /@ m["Marks"];
 <|"Range"->{{r[a]-1.07,r[b]+1.07},{-ext,ext},{-ext,ext}},
 "Base"->{shells,tracks,{muted,Opacity[.65],Line[{{r[a]-.85,0,0},{r[b]+.85,0,0}}]},ticks}|>
];
triangle[points_,origin_,scale_] := Module[{pts=(origin+#)& /@ points},
 {{Opacity[.14],White,Polygon[pts]},{ink,AbsoluteThickness[1.9],closed[pts]},
 Table[{colors[[k]],Glow[colors[[k]]],Sphere[pts[[k]],.051 scale],
  Text[Style[names[[k]],Bold,13,colors[[k]]],origin+1.17 points[[k]]]},{k,3}]}
];
slice[m_,x_,surf_,st_] := Module[{p,pts=st["Points"],s,r,o,col,disc},
 p={rail[m,x,surf],0,0};s=N[score[m["Rows"],x]];
 {r,o,col}=If[surf==0,{boxR[s,x],Sign[s] boxR[s,x],signColor[s]},{radius[pts[[surf]]],0,colors[[surf]]}];
 disc=ring[First[p],r,o];
 {If[r>0,{{Black,Glow[col],Opacity[.46],Polygon[disc]},{col,AbsoluteThickness[2],closed[disc]}},{}],
  triangle[pts,p,1],Table[{colors[[k]],AbsoluteThickness[1.25],
    Line[{p+pts[[k]],p+{pts[[k,1]],0,0}}]},{k,3}],
  {ink,Arrowheads[.028],Arrow[{p,p+rotate[st["Pose"],{-1.,0.,0.}]}]}}
];
normalBase[]:={{muted,Dashed,Line[N[tag/@{{-1.32,0,0},{1.32,0,0}}]]},
 Text[label["+N"],N[tag[{-1.44,0,0}]]],Text[label["-N"],N[tag[{1.44,0,0}]]]};
normalLive[st_]:=Module[{s=st["Step"],v,w,arc},
 v=rotate[N[s["Incoming"]],{-1.,0.,0.}];w=tag[rotate[st["Pose"],{-1.,0.,0.}]];
 (* The incoming normal lies on the first axis. Rotate about the second axis. *)
 arc[t_]:=With[{u=Subdivide[0.,N[t],36]},Line[Transpose[{v[[1]] Cos[u],ConstantArray[0.,37],-v[[1]] Sin[u]}].tagMatrix]];
 {triangle[tag/@st["Points"],{0,0,0},1.2],
  If[s["Kind"]=="swap",{{muted,Opacity[.5],arc[Pi]},{cyan,Thick,arc[st["Angle"]]}},{}],
  {muted,Sphere[tag[v],.034]},{cyan,Glow[cyan],Arrowheads[.033],Arrow[{{0,0,0},w}],Sphere[w,.04]}}
];
traceBase[m_,sm_,surf_]:=Module[{z},
 z[t_]:=.88 rail[m,t,surf];
 {{muted,Opacity[.38],Line[{{z[m["A"]],0,0},{z[m["B"]],0,0}}],
   Table[closed[ring[z[t],1]],{t,{m["A"],m["B"]}}]},
   Table[{If[k==1,colors[[3]],muted],Opacity[.35],Line[Prepend[#[[3,k]],z[First[#]]]& /@ sm]},{k,2}]}
];
phaseLive[m_,sm_,x_,surf_,st_,space_]:=Module[{s=st["Step"],knots,ph,con,project,cs,z,path,done},
 knots=Select[sm,s["From"]<=First[#]<=s["To"]&]; ph=phases[st["Points"]];
 z[t_]:=.88 rail[m,t,surf];project[t_,v_]:=If[space,Prepend[v,z[t]],v];
 con=project[x,#]& /@ contributions[st["Points"]];cs=colors[[{3,1,2}]];
 {If[space,{muted,Opacity[.5],closed[ring[z[x],1]]},{}],
  Table[path=project[First[#],#[[3,k]]]& /@ knots;
   done=Append[Take[path,Count[knots,{t_,_,_}/;t<x]],project[x,ph[[k]]]];
   {If[k==1,colors[[3]],muted],Dashing[If[k==1,{},{.015,.012}]],
    Opacity[.54],AbsoluteThickness[1.6],Line[path],Opacity[1],AbsoluteThickness[2.7],
    If[Length[done]>1,Line[done],{}],AbsolutePointSize[8],Point[Last[done]]},{k,2}],
  Table[If[Norm[con[[k+1]]-con[[k]]]<.00001,{},
   {cs[[k]],AbsoluteThickness[2.4],Arrowheads[.023],Arrow[con[[k;;k+1]]],
    Text[label[{"C","A","B"}[[k]],12,cs[[k]]],Mean[con[[k;;k+1]]],{1.5,-1.4}]}],{k,3}]}
];


(* The plot uses a normalized horizontal display coordinate. Labels remain x.
   Mark the actual cutoff value even at the half-open discontinuities. *)
profile[m_,surf_,live_] := Module[{a=m["A"],b=m["B"],r,ext,lines,grid,lab},
 r[t_]:=If[surf==0,Log[t/a]/Log[b/a],(t-a)/(b-a)]//N;
 ext=If[surf==0,Max[.1,Abs[N[score[m["Rows"],a]/Sqrt[a]]],Max[Abs[N[#[[3]]/Sqrt[#[[1]]]]]& /@m["Cells"]]],N[axial]];
 lines=If[surf==0,Table[With[{s=N[c[[3]]],l=c[[1]],h=c[[2]]},
    With[{v=Table[{r[t],s/Sqrt[t]/ext},{t,N@Subdivide[l,h,12]}]},
     {signColor[s],Opacity[.22],Polygon[Join[{{r[l],0}},v,{{r[h],0}}]],Opacity[1],AbsoluteThickness[2.1],Line[v]}]],{c,m["Cells"]}],
   {Table[{colors[[k]],AbsoluteThickness[If[k==surf,2.3,1.2]],Line[({r[First[#]],#[[2,k,1]]}& /@samples[a,b,"Weighted"])]},{k,3}],
    {muted,Dashed,Line[({r[First[#]],#[[2,surf,1]]}& /@samples[a,b,"Gap"])]}}];
 grid={border,Table[Line[{{r[t],-1},{r[t],1}}],{t,m["Cuts"]}],muted,Line[{{0,0},{1,0}}],
   Table[Text[label[fmt[i ext,2],10,muted],{-.008,i},{1,0}],{i,{-1,0,1}}]};
 lab=Table[{If[row[[2]]=="fixed",Text[label["\[FilledUpTriangle]",10,green],{r[row[[1]]],-1.12}],{}],
  Text[label[ToString[First[row]],10,If[row[[2]]=="fixed",green,muted]],{r[First[row]],-1.43}]},{row,m["Marks"]}];
 Graphics[{grid,lines,lab,live},PlotRange->{{-.065,1.025},{-1.72,1.12}},ImageSize->{932,109},
  AspectRatio->.113,ImagePadding->0,Background->bg]
];
cursor[m_,x_,surf_,st_] := Module[{a=m["A"],b=m["B"],z,ext,s},
 z=N[If[surf==0,Log[x/a]/Log[b/a],(x-a)/(b-a)]];
 {ink,AbsoluteThickness[1.25],Line[{{z,-1.06},{z,1.06}}],AbsolutePointSize[7],
  If[surf==0,s=N[score[m["Rows"],x]];
   ext=Max[.1,Abs[N[score[m["Rows"],a]/Sqrt[a]]],Max[Abs[N[#[[3]]/Sqrt[#[[1]]]]]& /@m["Cells"]]];
   {signColor[s],Point[{z,s/Sqrt[x]/ext}]},
   Table[{colors[[k]],Point[{z,st["Points"][[k,1]]}]},{k,3}]]}
];
fmt[t_?NumericQ,n_:5]:=ToString[NumberForm[N[Chop[t,.5 10^-n]],{12,n},NumberPadding->{"","0"},ExponentFunction->(Null&)],OutputForm];
vec[v_,n_:3]:=StringRiffle[fmt[#,n]& /@ v,"  "];
complex[v_]:=fmt[First[v],4]<>If[Last[v]<-.00005," - "," + "]<>fmt[Abs[Last[v]],4]<>" i";
action[s_]:=Module[{k},Switch[s["Kind"],"swap",k=First@FirstPosition[s["Slots"],1];
 "swap "<>StringRiffle[Delete[names,k]," / "]<>"   \[CenterDot]   "<>names[[k]]<>" fixed",
 "turn",If[s["Angle"]>0,"turn +120\[Degree]","turn -120\[Degree]"],"fixed","split   \[CenterDot]   all roots fixed",_,"ramified"]];
measure[m_,x_,surf_,mode_,st_]:=Module[{s=st["Step"],val,v,b,ms,ph,ratio,q=st["Pose"],k,after,block,extra},
 val=N[score[m["Rows"],x]];v=N[boxVolumes[m,x]];b=greenBlocks[m,x];ms=N[masses[m,x]];ph=phases[st["Points"]];
 ratio=mul[Prepend[rotate[q,{-1.,0.,0.}],0],Prepend[-rotate[N[s["Incoming"]],{-1.,0.,0.}],0]];
 after=SelectFirst[m["Marks"],First[#]==s["Prime"]&][[6,s["Slots"]]];
 block[hdr_,rows_]:=Pane[Column[{label[Style[hdr,Bold],11,cyan],
    Grid[({label[#[[1]],11,muted],Style[#[[2]],FontFamily->"Consolas",FontSize->11,FontColor->If[Length[#]==3,Last[#],ink]]}& /@rows),
     Alignment->Left,Spacings->{1,.28}]},Spacings->.35],{304,112}];
 extra=If[surf==0,{{"Quadratic",fmt[ms[[1]],4]},{"Tensor",fmt[ms[[2]],4]}},
   {{"Radius",fmt[radius[st["Points"][[surf]]]]},{"Axial speed",fmt[st["Speed"][[surf]]],colors[[surf]]}}];
 Grid[{{block["01    ARITHMETIC",Join[{{"Box S(x)",fmt[val,7],signColor[val]},{"Signed area",fmt[val/Sqrt[x],7],signColor[val]},
   {"Net volume",fmt[v.{1,-1},8]}},extra]],
 block["02    VOLUME  /  CANCELLATION",{{"Positive",fmt[v[[1]],8],signs[[1]]},{"Negative",fmt[v[[2]],8],signs[[2]]},
   {"Smaller",fmt[Min[v],8]},{"Within blocks",fmt[b[[1]],8],green},{"Join",fmt[b[[2]],8],green}}],
 block["03    TRANSPORT",{{"Slots",StringJoin[names[[s["Slots"]]]]<>"  \[RightArrow]  "<>StringJoin[names[[after]]]},
   {"q",vec[q]},{"Ratio",vec[ratio]},{"Across",complex[ph[[1]]]},{"Along",complex[ph[[2]]]}}]}},Spacings->{.7,0}]
];
(* Orbit yaw is measured counterclockwise from the front; decreasing yaw
   moves the camera clockwise as seen from above the positive third axis. *)
eye[{u_,v_}]:=3.35 {Cos[v] Sin[u],-Cos[v] Cos[u],Sin[v]};
scene[base_,live_,range_,camera_,angle_:.294]:=Graphics3D[{base,live},Boxed->False,Lighting->"Neutral",
 Background->bg,PlotRange->range,PlotRangePadding->None,ImagePadding->4,
 SphericalRegion->True,ViewAngle->angle,ViewPoint->camera,ViewVertical->{0,0,1},ImageSize->size];
plane[live_]:=Graphics[{{border,Circle[],Line[{{-1.1,0},{1.1,0}}],Line[{{0,-1.1},{0,1.1}}],
 Text[label["Re",11,muted],{1.21,0}],Text[label["Im",11,muted],{0,1.18}]},live},
 PlotRange->{{-1.88,1.88},{-1.25,1.25}},Background->bg,ImageSize->size,ImagePadding->2];
lockIcon[on_]:=Graphics[{AbsoluteThickness[1.8],If[on,green,muted],
 Line[{{4,8},{4,12}}],Circle[{8,12},4,{0,Pi}],If[on,Line[{{12,12},{12,8}}],{}],
 Rectangle[{2,1},{14,9},RoundingRadius->1.6],bg,Disk[{8,5},1.3]},
 PlotRange->{{0,16},{0,18}},ImageSize->{15,17}];


home={{.28,.36},{.73,.44}};
(* All time-dependent state belongs to one notebook instance. Locking a view
   preserves its orientation. A manual drag disengages only that orbit. *)
advance[ab_,x_,cams_,auto_,locks_,dt_,rate_]:=
 {ab[[1]]+Mod[x-ab[[1]]+dt rate,Subtract@@Reverse[ab]],
  Table[If[auto[[i]]&&!locks[[i]],cams[[i]]-{.19 dt,0.},cams[[i]]],{i,2}]};
dragView[start_,delta_]:={start[[1]]-.011 First[delta],Clip[start[[2]]-.011 Last[delta],{-1.45,1.45}]};
instrument[]:=DynamicModule[
 {win=3,surf=0,mode="Weighted",view="Normal",x=826.25,playing=True,rate=1.,
  cams=home,auto={True,True},locks={False,False},origin={},initial={},last=0.,
  m,sm,st,reload,seek,tick,beginDrag,drag,toggle,ready=False},
 Dynamic[If[!TrueQ[ready],label["Preparing the rail ..."],
 Framed[Column[{
  Grid[{{Pane[Row[{label[Style["Prime Cylinder",Bold],23],Spacer[16],
    label["X\:00b3 \[Minus] X \[Minus] 1      /      \[CapitalDelta] = \[Minus]23",14,muted]}],520],
   Pane[Dynamic[label[Row[{"p = ",st["Step"]["Prime"],"     ",action[st["Step"]]}],13,green],
     TrackedSymbols:>{st}],402,Alignment->Right]}},Alignment->Left],
  Grid[{{label["Rail",12,muted],PopupMenu[Dynamic[win,(win=#;reload[True])&],
    {1->"59 - 101",2->"101 - 167",3->"821 - 853",4->"64 - 128"},ImageSize->114],
   label["Surface",12,muted],PopupMenu[Dynamic[surf],{0->"Signed volume",1->"A   /   red",2->"B   /   yellow",3->"C   /   blue"},ImageSize->138],
   label["Motion",12,muted],PopupMenu[Dynamic[mode,(mode=#;reload[False])&],{"Weighted"->"Weighted","Gap"->"Gap only"},ImageSize->119],
   Spacer[16],label["Cutoff",12,muted],
   InputField[Dynamic[Round[x,.001],(If[NumberQ[#]&&Im[#]==0,playing=False;seek[Re[#]]])&],Number,FieldSize->8,ContinuousAction->False],
   Button["829",playing=False;win=3;reload[False];seek[829.],ImageSize->52],
   Button["830",playing=False;win=3;reload[False];seek[830.],ImageSize->52]}},Spacings->{.78,0}],
  Grid[{{
    Grid[{{Pane[label[Style["Prime rail",Bold],14],269],
     Button[Dynamic[Row[{lockIcon[locks[[1]]],Spacer[5],label[If[locks[[1]],"Locked","Lock"],11]}]],locks[[1]] = !locks[[1]],ImageSize->{88,26},Appearance->"Frameless"],
     Button[Dynamic[label[If[auto[[1]],"Orbit on","Orbit off"],11,If[auto[[1]],cyan,muted]]],auto[[1]] = !auto[[1]],ImageSize->{76,26},Appearance->"Frameless"],
     Button[label["\:21ba",15],If[!locks[[1]],cams[[1]]=home[[1]]],ImageSize->{26,26},Appearance->"Frameless"]}},Spacings->{0,0}],
    Grid[{{Pane[PopupMenu[Dynamic[view],{"Normal"->"Stabilized normal","Plane"->"Complex phase","Space"->"Spatial trace"},ImageSize->176],269],
     Button[Dynamic[Row[{lockIcon[locks[[2]]],Spacer[5],label[If[locks[[2]],"Locked","Lock"],11]}]],locks[[2]] = !locks[[2]],ImageSize->{88,26},Appearance->"Frameless"],
     Button[Dynamic[label[If[auto[[2]],"Orbit on","Orbit off"],11,If[auto[[2]],cyan,muted]]],auto[[2]] = !auto[[2]],ImageSize->{76,26},Appearance->"Frameless"],
     Button[label["\:21ba",15],If[!locks[[2]],cams[[2]]=home[[2]]],ImageSize->{26,26},Appearance->"Frameless"]}},Spacings->{0,0}]},
   {EventHandler[
     Dynamic[With[{g=geometry[m["A"],m["B"],surf,mode]},
       scene[g["Base"],Dynamic[slice[m,x,surf,st],TrackedSymbols:>{x,st,surf}],g["Range"],
         Dynamic[eye[cams[[1]]]],.251]],TrackedSymbols:>{win,surf,mode,m},SynchronousUpdating->False],
     {"MouseDown":>beginDrag[1],"MouseDragged":>drag[1],"MouseUp":>(origin={})},PassEventsDown->False],
    EventHandler[
     Dynamic[Switch[view,
       "Normal",scene[normalBase[],Dynamic[normalLive[st],TrackedSymbols:>{st}],ConstantArray[{-1.23,1.23},3],Dynamic[eye[cams[[2]]]],.33],
       "Plane",plane[Dynamic[phaseLive[m,sm,x,surf,st,False],TrackedSymbols:>{st}]],
       "Space",scene[traceBase[m,sm,surf],Dynamic[phaseLive[m,sm,x,surf,st,True],TrackedSymbols:>{x,st}],
         {{.88 rail[m,m["A"],surf]-.18,.88 rail[m,m["B"],surf]+.18},{-1.14,1.14},{-1.14,1.14}},Dynamic[eye[cams[[2]]]]]],
        TrackedSymbols:>{view,win,m,mode,surf},SynchronousUpdating->False],
     {"MouseDown":>If[view!="Plane",beginDrag[2]],"MouseDragged":>If[view!="Plane",drag[2]],"MouseUp":>(origin={})},PassEventsDown->False]}
   },Spacings->{.7,.2},Alignment->Center],
  Grid[{{Pane[Dynamic[label[If[surf==0,"SIGNED AREA     S(x) / \:221ax     \[CenterDot]     log x","AXIAL LEAD     x     \[CenterDot]     dashed gray = gap only"],11,cyan]],420],
    Pane[Row[{label["\[FilledCircle]  A      ",11,colors[[1]]],label["\[FilledCircle]  B      ",11,colors[[2]]],label["\[FilledCircle]  C          ",11,colors[[3]]],
     label["\[FilledUpTriangle]  split       ",11,green],label["positive     ",11,signs[[1]]],label["negative",11,signs[[2]]]}],498,Alignment->Right]}}],
  Dynamic[profile[m,surf,Dynamic[cursor[m,x,surf,st],TrackedSymbols:>{x,st,surf}]],TrackedSymbols:>{m,surf}],
  Dynamic[measure[m,x,surf,mode,st],TrackedSymbols:>{x,st,surf,mode}],
  Dynamic[If[surf==0,label["x/2 \[LessEqual] p < x      \[CenterDot]      V+ and V- integrate over log x from the left endpoint.      Smaller = within blocks + join.",11,muted],
   label[Row[{"Horn ",names[[surf]],"   /   V(x)   ",fmt[cornerVolume[m,x,surf,mode]],"     full   ",fmt[cornerVolume[m,m["B"],surf,mode]],
    "     gap only (full)   ",fmt[cornerVolume[m,m["B"],surf,"Gap"]],"       \[CenterDot]       leads   ",vec[axial st["Points"][[All,1]]]}],11,muted]],TrackedSymbols:>{x,st,surf,mode}],
  Grid[{{Button[Dynamic[If[playing,"II   Pause","\[RightTriangle]   Play"]],toggle[],ImageSize->{100,31}],
    Button["-1",playing=False;seek[Ceiling[x]-1],ImageSize->36],
    Dynamic[Slider[Dynamic[x,(playing=False;seek[#])&],N@windows[[win]],ImageSize->426],TrackedSymbols:>{win}],
    Button["+1",playing=False;seek[Floor[x]+1],ImageSize->36],
    Pane[Dynamic[label["x  "<>fmt[x,3],13,cyan]],87],
    PopupMenu[Dynamic[rate],{.5->"0.5x",1.->"1x",2.->"2x",4.->"4x"},ImageSize->72],
    Button["Reset",playing=False;locks={False,False};auto={True,True};rate=1.;cams=home;view="Normal";mode="Weighted";win=3;surf=0;reload[False];seek[829.],ImageSize->72],
    Dynamic[If[TrueQ[playing],Refresh[tick[];Spacer[1],UpdateInterval->1/30,TrackedSymbols:>{}],Spacer[1]],TrackedSymbols:>{playing}]
   }},Spacings->{.72,0}],
  label["Drag either view to stop its orbit.  Lock holds its orientation.  Pause freezes both views and transport.  Selecting a cutoff pauses playback.",11,muted]
 },Spacings->.55,Alignment->Left],Background->panel,FrameStyle->border,FrameMargins->13,RoundingRadius->9,
 BaseStyle->{FontFamily->"Segoe UI",FontSize->12}]],TrackedSymbols:>{ready}],
 Initialization:>(
  seek[t_]:=(x=Clip[N[t],N@windows[[win]]];st=state[m,x,mode];);
  reload[center_]:=(m=model@@windows[[win]];sm=samples[m["A"],m["B"],mode];seek[If[center,Mean[windows[[win]]],x]];);
  toggle[]:=(last=AbsoluteTime[];playing = !playing;);
  tick[]:=Module[{now=AbsoluteTime[],next},If[TrueQ[playing],
   next=advance[windows[[win]],x,cams,auto,locks,Clip[N[now-last],{0.,.12}],rate];last=now;
   cams=Last[next];seek[First[next]]]];
  beginDrag[i_]:=If[!locks[[i]],origin=MousePosition["ScreenAbsolute"];initial=cams[[i]]];
  drag[i_]:=Module[{pt=MousePosition["ScreenAbsolute"]},If[!locks[[i]]&&MatchQ[origin,{_?NumericQ,_?NumericQ}]&&MatchQ[pt,{_?NumericQ,_?NumericQ}],
    auto[[i]]=False;cams[[i]]=dragView[initial,pt-origin]]];
  reload[False];last=AbsoluteTime[];ready=True;),
 UnsavedVariables:>{m,sm,st,reload,seek,tick,beginDrag,drag,toggle,ready,last,initial,origin},
 SynchronousInitialization->True];

(* END EMBED *)
End[];
