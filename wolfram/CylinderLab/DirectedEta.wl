(* Directed Euler pentagonal pairs for the ERH Prime Cylinder.
   The prime locations are inputs. No cubic powering, roots or reference word
   are used to decide the move. The returned row has PrimeCylinder15's format. *)
Begin["DirectedEta`"];
terms[n_Integer?Positive] := Module[{pairs, signed},
 signed[z_] := If[Mod[z,6]==5,z,-z];
 pairs=Table[With[{v=24 n-23 y^2},
    If[Mod[y,3]!=0 && IntegerQ[Sqrt[v]] && CoprimeQ[Sqrt[v],y],
       {signed[Sqrt[v]],signed[y]},Nothing]],
       {y,1,Floor[Sqrt[24 n/23]],2}];
 ({#[[1]],#[[2]],(-1)^((#[[1]]-#[[2]])/2),Mod[-#[[1]] PowerMod[#[[2]],-1,n],n]}& /@ pairs)
];
row[p_Integer?PrimeQ] := Module[{pairs,d},
 If[p==23,Return[{23,"ramified",0,{1,0,0},0,{1,2,3},2}]];
 pairs=terms[p];
 Switch[Length[pairs],
   0,{p,"swap",0,{0,1,0},Pi,{1,3,2},1},
   2,{p,"fixed",-2,{1,0,0},0,{1,2,3},3},
   1,d=pairs[[1,4]];
     If[2 d<=p,{p,"turn",1,{1,0,0},2 Pi/3,{2,3,1},0},
       {p,"turn",1,{1,0,0},-2 Pi/3,{3,1,2},0}],
   _,Failure["Eta",<|"p"->p,"pairs"->pairs|>]]
];
End[];
