# The split after width 2

The result is `PrimeOrb.Sides.edge` in `PrimeOrbEdge29.lean`. It uses `Split z S 2 5`, three entries in S, and w≥13. The caller's middle-width hypothesis is preserved as the positional argument `_hz0`. The proof can pay for the entire padded list, so it does not use this hypothesis. It also needs no extra occupancy assumptions at 2 or 3.

Let N=2^w. After flipping the columns the cost at coordinate z for an ordered rectangle of length m is bounded by the cheaper of 4^(w−z) and tri(m)·4^z. The right side costs at most 7N²/320 by `Sides.right_cost`. Every left coordinate is 0, 1, or 2.

* If the sum of 4^z over the three left coordinates is at most 18, take m=3N/64. The left side costs at most 18·tri(m). This includes (0,0,2).
* Otherwise take m=N. The three possible coordinates cost at most N²/2+N/2, N²/4 and N²/16 respectively. The sum of the corresponding weights 8, 4 and 1 is at most 13 in this case. The proof bounds the left side by 13N²/16+3N/2.

Both branches meet the height-33 requirement 36·cost ≤ 33·N·m. The result uses `Ordered.binary` and `Rectangle.reverse_cut`. The sole import is `PrimeOrbFifths29` from the loaded pin in `pin.json`, selected with the exact revision and module.
