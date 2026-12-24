(* W7. Field data for Dedekind's quaternion field f = x^8 - 12x^6 + 36x^4 - 36x^2 + 9.
   Conductor of the 2-dim rho from the conductor-discriminant formula d_K = d(Q(sqrt2)) d(Q(sqrt3)) d(Q(sqrt6)) N(rho)^2. *)
f = x^8 - 12 x^6 + 36 x^4 - 36 x^2 + 9; a = Root[f, 1];
dK = NumberFieldDiscriminant[a];
Print["d_K = ", FactorInteger[dK], "   signature = ", NumberFieldSignature[a]];
ps = Prime[Range[3, 400]];
cen = Select[ps, Max[Exponent[#[[1]], x] & /@ Rest[FactorList[f, Modulus -> #]]] <= 2 &];
Print["Frobenius in {+-1} exactly when (2/p) = (3/p) = 1: ",
  cen === Select[ps, JacobiSymbol[2, #] == 1 && JacobiSymbol[3, #] == 1 &]];
Print["N(rho) = ", Sqrt[dK/(8*12*24)]];
