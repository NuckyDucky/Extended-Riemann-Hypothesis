(* W8. S4 quartic f = x^4 - x - 1: its factorization pattern mod p identifies the Frobenius class with no
   place choice. Class addresses of four of these classes (centralizers 3 < 4 <= 4 < 24) give the strict
   choice-free gap of CrossingGap.class_address_gap_pos. Chebotarev predicts 1/24, 6/24, 3/24, 8/24, 6/24 for
   identity, transposition, double transposition, 3-cycle, 4-cycle (patterns 1111, 211, 22, 31, 4). *)
f = x^4 - x - 1;
Print["disc = ", Discriminant[f, x], " (not a square, and the cubic resolvent is irreducible => S4: ",
  Length[FactorList[x^3 + 4 x - 1]] == 2, ")"];
ps = Select[Prime[Range[2, 20000]], Mod[Discriminant[f, x], #] != 0 &];
pat[p_] := StringJoin[ToString /@ Reverse[Sort[Exponent[#[[1]], x] & /@ Rest[FactorList[f, Modulus -> p]]]]];
c = Counts[pat /@ ps];
Print[Length[ps], " primes: ", N[KeySort[c]/Length[ps], 4]];
Print["Chebotarev: 1111 ", N[1/24, 4], "  211 ", N[6/24, 4], "  22 ", N[3/24, 4], "  31 ", N[8/24, 4], "  4 ", N[6/24, 4]];
