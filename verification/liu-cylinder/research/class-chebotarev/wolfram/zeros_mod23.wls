(* Quadratic character (-23/.) mod 23 and its L-zeros with |t| <= 150. *)
q = 23;
jq = First@Select[Range[2, q - 1], (Union[Table[DirichletCharacter[q, #, n], {n, 1, q - 1}]] === {-1, 1}) &];
Print["quadratic index j = ", jq, "; chi(2) = ", DirichletCharacter[q, jq, 2], "  (-23/2 expected +1)"];
f[t_?NumericQ] := Abs[DirichletL[q, jq, 1/2 + I t]];
ts = Range[-150, 150, 0.02]; vals = ParallelMap[f, ts];
mins = Select[Range[2, Length[ts] - 1], vals[[#]] < vals[[# - 1]] && vals[[#]] <= vals[[# + 1]] && vals[[#]] < 0.5 &];
zs = Quiet@Table[Module[{r = s /. FindRoot[DirichletL[q, jq, s] == 0, {s, 1/2 + I ts[[k]]}, WorkingPrecision -> 20]},
     If[Abs[DirichletL[q, jq, r]] < 10^-8 && Abs[Re[r] - 1/2] < 10^-6, r, Nothing]], {k, mins}];
zs = DeleteDuplicates[zs, Abs[#1 - #2] < 10^-6 &];
Print[Length[zs], " zeros, max |Re-1/2| = ", N[Max[Abs[Re[zs] - 1/2]]], ", lowest |t|: ", N[Take[Sort[Abs[Im[zs]]], 4], 6]];
Export["zeros_mod23_quad.csv", N[{Re[#], Im[#]} & /@ zs, 15]];
