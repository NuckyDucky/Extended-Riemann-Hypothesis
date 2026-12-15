(* Explore the real declaration-reference graph; load it only when requested. *)
ClearAll[erhReadGraph, erhNeighborhood];
erhReadGraph[file_String] := Module[{s,headers,rows},
 If[!FileExistsQ[file],Return[Failure["GraphNotGenerated",<|"File"->file|>]]];
 s=OpenRead[file,CharacterEncoding->"UTF-8"];
 If[Head[s]=!=InputStream,Return[$Failed]];
 headers=Table[ImportString[ReadLine[s],"RawJSON"],{2}];
 rows=Reap[While[True,With[{line=ReadLine[s]},If[line===EndOfFile,Break[]];Sow[ImportString[line,"RawJSON"]]]]][[2]];
 Close[s];
 If[rows==={},Return[Failure["EmptyGraph",<||>]]];rows=First[rows];
 <|"Axioms"->headers[[1]],"Rows"->rows,"Index"->AssociationThread[rows[[All,1]],Range[Length[rows]]]|>
];
(* IDs in the raw file are zero-based. Internally use one-based indices. This
   view truncates explicitly, without dropping any edges from the saved trace. *)
erhNeighborhood[g_Association,name_String,depth_Integer:2,limit_Integer:80,bodyOnly_:True] := Module[
 {rows=g["Rows"],start,visited,front,next,edges,shown,names,slot=If[TrueQ[bodyOnly],5,4],short},
 If[depth<0||limit<1||!KeyExistsQ[g["Index"],name],Return[Failure["InvalidSelection",<||>]]];
 start=g["Index"][name];visited={start};front={start};
 Do[next=Complement[DeleteDuplicates[Flatten[(rows[[#,slot]]+1)& /@front]],visited];
   front=Take[next,UpTo[Max[0,limit-Length[visited]]]];visited=Join[visited,front];
   If[front==={},Break[]],{depth}];
 edges=Flatten[Table[(DirectedEdge[i,#]& /@Intersection[rows[[i,slot]]+1,visited]),{i,visited}],1];
 names=AssociationThread[visited,rows[[visited,1]]];
 short[z_String]:=If[StringLength[z]>55,StringTake[z,25]<>"..."<>StringTake[z,-27],z];
 Column[{Style["Bounded local view: "<>ToString[Length[visited]]<>" declarations, at most "<>ToString[limit]<>" nodes",12],
 Graph[visited,edges,VertexLabels->(Rule[#,Placed[short[names[#]],Tooltip]]& /@visited),
  GraphLayout->"LayeredDigraphEmbedding",VertexSize->.17,ImageSize->700],
 Dataset[Map[<|"Name"->rows[[#,1]],"Module"->rows[[#,2]],"Kind"->rows[[#,3]],"TotalOutgoingReferences"->Length[rows[[#,slot]]]|>&,visited]]}]
];
