(* W5b. Zeros of L(1/2+it, rho) for the S3 field x^3-x-1 up to T, with precision growing in t.
   Each AFE term is O(1/t) while Lambda ~ e^(-Pi t/2), so ~0.68 t + 20 digits are needed. *)
T = ToExpression[$ScriptCommandLine[[2]]]; step = 0.05;
rootsMod[p_] := Count[Range[0, p - 1], x_ /; Mod[x^3 - x - 1, p] == 0];
chiQ[p_] := If[p == 23, 0, JacobiSymbol[-23, p]];
apk[p_, k_] := apk[p, k] = Which[k == 0, 1, k == 1, If[p == 23, 1, {-1, 0, 0, 2}[[rootsMod[p] + 1]]],
    True, apk[p, 1] apk[p, k - 1] - chiQ[p] apk[p, k - 2]];
artinCoeff[1] = 1; artinCoeff[n_] := Times @@ (apk @@@ FactorInteger[n]);
m = Ceiling[(T + 80) Sqrt[23]/(2 Pi)];
a = Table[artinCoeff[n], {n, 1, m}];
DistributeDefinitions[a, m];
Z[t_?NumericQ] := Module[{prec = Ceiling[0.7 t] + 25, tt, s, xs},
   tt = SetPrecision[t, prec]; s = 1/2 + I tt; xs = Table[SetPrecision[2 Pi n/Sqrt[23], prec], {n, 1, m}];
   Re[Sum[If[a[[n]] == 0, 0, a[[n]] (xs[[n]]^-s Gamma[s, xs[[n]]] + xs[[n]]^(s - 1) Gamma[1 - s, xs[[n]]])], {n, 1, m}]] Exp[Pi tt/2]];
DistributeDefinitions[Z];
ts = Range[0.1, T, step]; vals = ParallelMap[Z, ts];
br = Select[Range[Length[ts] - 1], vals[[#]] vals[[# + 1]] < 0 &];
zs = ParallelMap[t /. FindRoot[Z[t], {t, ts[[#]], ts[[# + 1]]}, Method -> "Brent", WorkingPrecision -> 20] &, br];
nT = N[T/Pi (Log[Sqrt[23]] + Log[T/(2 Pi E)]) + 0];
Print["T = ", T, ": ", Length[zs], " zeros (smooth count ", nT, "); first ", N[Take[zs, 4], 10], "; last ", N[Last[zs], 10]];
Export["artin23_zeros.csv", N[zs, 15]];
