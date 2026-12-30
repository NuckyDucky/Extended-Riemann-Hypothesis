(* Cylinder rigidity test on prime COUNTS in log-windows, at scales beyond sieving.
   E_h(Y) = (Log[Y]/Sqrt[Y]) (PrimePi[Y] - PrimePi[Y e^-h] - (LogIntegral[Y] - LogIntegral[Y e^-h])).
   Liu-bridge P1: Brownian (Var ~ h log Y) for h << 1/log Y, rigid (Var bounded) beyond; P9: kurtosis -> 3. *)
SeedRandom[3];
run[exp_, nS_] := Module[{Ys, hs = {1/4096, 1/1024, 1/256, 1/64, 1/16, 1/4, 1}, res},
  Ys = Floor[10^exp*Exp[RandomReal[{0, Log[2]}, nS]]];
  Print["Y ~ 10^", exp, "  log Y = ", N[exp Log[10]], "  samples = ", nS];
  Do[
   Module[{E, m, v, k},
    E = Table[N[Log[y]/Sqrt[y]*(PrimePi[y] - PrimePi[Floor[y Exp[-h]]] -
          (LogIntegral[N[y, 30]] - LogIntegral[N[Floor[y Exp[-h]], 30]]))], {y, Ys}];
    m = Mean[E]; v = Mean[(E - m)^2]; k = Mean[(E - m)^4]/v^2;
    Print["  h=", NumberForm[N[h], 6], "  mean ", NumberForm[m, 4], "  Var ", NumberForm[v, 5],
     "  Var/(h logY) ", NumberForm[v/(N[h] exp Log[10.]), 4], "  kurtosis ", NumberForm[k, 3]]],
   {h, hs}]];
run[12, 1500];
run[14, 1000];
