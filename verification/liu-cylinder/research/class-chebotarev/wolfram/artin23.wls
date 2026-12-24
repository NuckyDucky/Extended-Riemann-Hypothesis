(* W5. Artin L-function L(s, rho) of the S3 field x^3 - x - 1 (disc -23), rho the 2-dim standard rep
   (S3 acting on the cylinder's triangle of corner marks). Built from scratch: Wolfram has no Artin L built-in.
   a_p from Frobenius: 2, 0, -1 as x^3-x-1 has 3, 1, 0 roots mod p; a_23 = 1; Hecke recursion with chi = (-23/.).
   Check 1: a_n equal the q-expansion of eta(z) eta(23 z) = q prod (1-q^n)(1-q^(23n)) (weight-1 newform).
   Lambda(s) = (Sqrt[23]/(2 Pi))^s Gamma[s] L(s) = Lambda(1-s), computed by the smoothed approximate
   functional equation  Lambda(s) = sum a_n (x_n^-s Gamma[s, x_n] + x_n^(s-1) Gamma[1-s, x_n]),  x_n = 2 Pi n/Sqrt[23].
   Check 2: AFE vs Dirichlet series at s = 2.  Check 3: zeros vs the Python implementation numerics/artin23.py. *)
nmax = 2000;
rootsMod[p_] := Count[Range[0, p - 1], x_ /; Mod[x^3 - x - 1, p] == 0];
chiQ[p_] := If[p == 23, 0, JacobiSymbol[-23, p]];
apk[p_, k_] := apk[p, k] = Which[k == 0, 1, k == 1, If[p == 23, 1, {-1, 0, 0, 2}[[rootsMod[p] + 1]]],
    True, apk[p, 1] apk[p, k - 1] - chiQ[p] apk[p, k - 2]];
artinCoeff[n_] := Times @@ (apk @@@ FactorInteger[n]);
artinCoeff[1] = 1;
a = Table[artinCoeff[n], {n, 1, nmax}];
eta = CoefficientList[Normal[Series[q Product[(1 - q^k) (1 - q^(23 k)), {k, 1, 400}], {q, 0, 400}]], q];
Print["check 1, a_n = eta(z)eta(23z) coefficients for n <= 400: ", Take[a, 400] === Take[eta, {2, 401}]];
xs = Table[N[2 Pi n/Sqrt[23], 40], {n, 1, nmax}];
ArtinLambda[s_, m_: nmax] := Sum[If[a[[n]] == 0, 0, a[[n]] (xs[[n]]^-s Gamma[s, xs[[n]]] + xs[[n]]^(s - 1) Gamma[1 - s, xs[[n]]])], {n, 1, m}];
ArtinL[s_] := ArtinLambda[s]/((Sqrt[23]/(2 Pi))^s Gamma[s]);
Print["check 2, L(2): AFE ", N[ArtinL[2], 15], "  Dirichlet series (n<=", nmax, ") ", N[Sum[a[[n]]/n^2, {n, 1, nmax}], 15]];
(* Normalized Hardy-type function: real on the line; e^(Pi t/2) undoes Gamma's decay. 40-digit
   arithmetic is required: at machine precision Lambda underflows past t ~ 26 and gives spurious sign
   changes (first version of this script found 82 "zeros" below 40 instead of 31). 200 terms suffice for
   t <= 40 since Gamma[s, x_n] is negligible once x_n >> |s|. *)
Z[t_?NumericQ] := Module[{tt = SetPrecision[t, 40]}, Re[ArtinLambda[1/2 + I tt, 200]] Exp[Pi tt/2]];
ts = Range[0.1, 40, 0.1]; vals = Z /@ ts;
zs = Table[t /. FindRoot[Z[t], {t, ts[[k]], ts[[k + 1]]}, Method -> "Brent", WorkingPrecision -> 30], {k, Select[Range[Length[ts] - 1], vals[[#]] vals[[# + 1]] < 0 &]}];
py = Import["../numerics/artin23_zeros.txt", "Table"] // Flatten; py = Select[py, # < 40 &];
Print["check 3, zeros of L(1/2+it, rho), 0 < t < 40: ", Length[zs], " (Riemann-von Mangoldt main term ",
  N[40/Pi (Log[Sqrt[23]] + Log[40/(2 Pi E)]) + 0, 4], "); first ", N[Take[zs, 6], 10]];
If[Length[py] == Length[zs], Print["   max |Wolfram - Python| = ", N[Max[Abs[zs - py]]]], Print["   Python list has ", Length[py], " zeros below 40"]];
Export["artin23_zeros_t40.csv", N[zs, 15]];
