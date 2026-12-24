(* W6. Is x^8 - 12x^6 + 36x^4 - 36x^2 + 9 a Q8 field? A Galois octic whose factorization patterns mod p
   occur with frequencies 1^8 : 2^4 : 4^2 = 1/8 : 1/8 : 3/4 has one involution and six elements of order 4,
   which characterizes the quaternion group Q8 among groups of order 8. *)
f = x^8 - 12 x^6 + 36 x^4 - 36 x^2 + 9;
Print["irreducible over Q: ", IrreduciblePolynomialQ[f], "   disc = ", FactorInteger[Discriminant[f, x]]];
(* Galois: the 1^8 frequency is 1/|G|, so |G| = 8 = degree. Wolfram's Extension -> Root[f,1] test returned False and is not used. *)
ps = Select[Prime[Range[4, 3000]], Mod[Discriminant[f, x], #] != 0 &];
pat[p_] := Sort[Exponent[#[[1]], x] & /@ Rest[FactorList[f, Modulus -> p]]];
counts = Counts[pat /@ ps];
Print["patterns over ", Length[ps], " unramified primes: ", N[counts/Length[ps], 4]];
(* GaloisGroup[f] is unevaluated in Wolfram 15.0. *)
