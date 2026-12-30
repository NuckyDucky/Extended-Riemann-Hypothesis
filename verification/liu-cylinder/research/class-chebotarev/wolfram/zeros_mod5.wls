(* Zeros of the Dirichlet L-functions mod 5 on the critical line, for the GRH check of the
   cylinder covariance geometry on Q(zeta_5). Wolfram's DirichletCharacter[5, j, n]:
   j = 1 trivial, j = 2,4 complex conjugate pair (order 4), j = 3 quadratic (Legendre). *)
findZeros[j_, T_, step_] := Module[{f, ts, vals, mins, zs},
  f[t_?NumericQ] := Abs[DirichletL[5, j, 1/2 + I t]];
  ts = Range[-T, T, step];
  vals = ParallelMap[f, ts];
  mins = Select[Range[2, Length[ts] - 1], vals[[#]] < vals[[# - 1]] && vals[[#]] <= vals[[# + 1]] && vals[[#]] < 0.5 &];
  zs = Quiet@Table[Module[{r = s /. FindRoot[DirichletL[5, j, s] == 0, {s, 1/2 + I ts[[k]]}, WorkingPrecision -> 20]},
       If[Abs[DirichletL[5, j, r]] < 10^-8, r, Nothing]], {k, mins}];
  DeleteDuplicates[zs, Abs[#1 - #2] < 10^-6 &]];
T = 300;
Do[Module[{z = findZeros[j, T, 0.02]},
   Print["chi j=", j, ": ", Length[z], " zeros with |t|<=", T, ";  max |Re-1/2| = ", N[Max[Abs[Re[z] - 1/2]]], ";  lowest |t|: ", N[Take[Sort[Abs[Im[z]]], 3], 6]];
   Export["zeros_mod5_chi" <> ToString[j] <> ".csv", N[{Re[#], Im[#]} & /@ z, 15]]], {j, {3}}];
