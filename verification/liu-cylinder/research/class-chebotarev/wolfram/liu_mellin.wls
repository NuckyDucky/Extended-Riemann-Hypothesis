(* Liu 2612.04369 Lemma 115.A: Mellin multiplier of the prime weight, checked from the definition of W.
   W(y) = Integrate[(1-(1-u)_+^4)/u, {u,0,y}], F(y) = 4 - W(y)/y, b(y) = y F'(y),
   M(z) = Integrate[b(y) y^-z dy/y, {y,0,Infinity}]  claimed = 24/((1+z)^2 (1-z)(2-z)(3-z)) on |Re z|<1. *)
Wlo[y_] = Integrate[(1 - (1 - u)^4)/u, {u, 0, y}, Assumptions -> 0 < y <= 1];
Whi[y_] = Wlo[1] + Integrate[1/u, {u, 1, y}, Assumptions -> y > 1];
Flo[y_] = Simplify[4 - Wlo[y]/y]; Fhi[y_] = Simplify[4 - Whi[y]/y];
Print["F on (0,1]: ", Expand[Flo[y]]];
Print["F on [1,oo): ", Simplify[Fhi[y]]];
blo[y_] = Simplify[y D[Flo[y], y]]; bhi[y_] = Simplify[y D[Fhi[y], y]];
Print["b >= 0 on (0,1]: ", Resolve[ForAll[y, 0 < y <= 1, blo[y] >= 0], Reals]];
Mz = Simplify[Integrate[blo[y] y^(-z - 1), {y, 0, 1}, Assumptions -> -1 < Re[z] < 1] +
     Integrate[bhi[y] y^(-z - 1), {y, 1, Infinity}, Assumptions -> -1 < Re[z] < 1]];
Print["M(z) = ", Factor[Mz]];
Print["matches 24/((1+z)^2(1-z)(2-z)(3-z)): ", Simplify[Mz - 24/((1 + z)^2 (1 - z) (2 - z) (3 - z))] === 0];
Print["M(0) = ", Mz /. z -> 0, "   M'(0)/M(0) = ", Simplify[D[Mz, z]/Mz /. z -> 0]];
Print["mass of mu = b(r)dr/(4r): ", Integrate[blo[r]/(4 r), {r, 0, 1}] + Integrate[bhi[r]/(4 r), {r, 1, Infinity}]];
(* Cylinder box kernel: uniform average over log-dilations in [0,L]; Mellin/Laplace transform (1-Exp[-L z])/(L z) *)
box[z_, L_] := (1 - Exp[-L z])/(L z);
Print["box kernel zeros on Re z = 0 (L = 4 log 3): z = 2 Pi I k / L, first = ", N[2 Pi I/(4 Log[3])]];
Print["Liu's M has zeros in |Re z|<1: ", Reduce[24/((1 + z)^2 (1 - z) (2 - z) (3 - z)) == 0 && -1 < Re[z] < 1, z]];
