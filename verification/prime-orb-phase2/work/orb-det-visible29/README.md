# Visibility at arbitrary height

This module imports `PrimeOrbMinorLocal29`. The loaded pin in `pin.json` matches the checked SHA-256 hashes for the three minor modules.

* `PrimeOrb.Triangle.Minor.witness_at` gives an integral witness when a response lies outside the rational span, the total absolute response and column readings at each point are at most 2^d, and d times the rational rank is at most Cw. The cofactor proof generalizes the earlier height-33 proof in `PrimeOrbMinorLocal29`.
* `visible_of_bits` handles a list of r+1 signed binary columns. It assumes r+1 ≤ 2^d and (d+2w)r ≤ Cw. If the omitted column is independent of the others, the witness kills all other columns and has a nonzero pairing with the omitted column.
* `visible` uses r=w+1 at w≥3. For w≤13 use d=4 and C=33. Above 13 use d=w and C=3(w+1). The requested height is `price w`.

The witness need not kill the target. Visibility alone gives no claim about the oriented area of a pair of masks.
