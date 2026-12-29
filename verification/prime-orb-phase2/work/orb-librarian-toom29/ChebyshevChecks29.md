# Scaled Chebyshev scalar check

Written argument with exact integer regression. No Lean run. Here d=2^a≥4, k=d−1 and B=2^(⌊s/d⌋+1). Use W₀=1, W₁=X, W₂=X²−2k² and Wⱼ₊₁=XWⱼ−k²Wⱼ₋₁ from j=2. The exceptional constant term matters.

## Real and integer bounds

Set Aⱼ=Wⱼ(B). Already for B≥2k, A₂≥(B/2)A₁. Inductively Aⱼ₊₁≥(B−2k²/B)Aⱼ≥(B/2)Aⱼ, while Aⱼ₊₁≤BAⱼ. So 0<Aⱼ≤Bʲ. The lower estimate Aⱼ≥Bʲ−j k² B^(j−2) is equality at j=2. Substitute it into BAⱼ and use Aⱼ₋₁≤B^(j−1) in the subtracted term to advance it.

If B²≥2k³ then Aₖ≥Bᵏ/2. Expand |x| by descending integer division and restore its overall sign. Since 2ˢ≤Bᵈ/2 the top absolute digit is at most B. Each later remainder is below Aⱼ₊₁≤BAⱼ, hence all lower digits are strictly below B. The last division by one leaves zero. This is a signed-magnitude expansion. Direct floor division of negative x has different rounding.

For every real z with |z|≤2k, take U₀=0, U₁=1, Uⱼ₊₁=zUⱼ−k²Uⱼ₋₁. For j≥1, Wⱼ(z)=zUⱼ−2k²Uⱼ₋₁ by the recurrence. The invariant Uⱼ²−zUⱼUⱼ₋₁+k²Uⱼ₋₁²=k^(2j−2) follows by multiplying the previous value by k². Thus Wⱼ(z)²+(4k²−z²)Uⱼ²=4k^(2j), giving |Wⱼ(z)|≤2kʲ. At z=2k equality holds simultaneously. With T=⌊2ˢ/Aₖ⌋ the exact envelope estimate is

    |P(z)| ≤ 2T kᵏ + (B−1)(1+2 Σ_{j=1}^{k−1} kʲ) < (2T + 2B/(k−1)) kᵏ.

In particular T≤B gives <3B kᵏ. For k large the multiplier tends to 2 or better. The scalar envelope improves the old B(2d)^k by a factor exceeding (2d/k)^k / 3.

## Smaller bases

The exact necessary and sufficient top-digit test for a given s and B≥2k is 2ˢ<(B+1)Aₖ. The first failing positive input is exactly (B+1)Aₖ. It is enough to test the hardest residue s mod d=d−1 for a uniform guarantee over one dyadic radix.

One relaxed sufficient condition for k≥7 is 9B²≥16k³. Put λ=(B+√(B²−4k²))/2. For j≥1, Aⱼ=λʲ+(B−λ)ʲ. Since c=5/8 satisfies c(1−c/k)≥9/16, the larger root obeys λ/B≥1−c/k. The alternating binomial terms decrease, so (1−c/k)^k≥1−c+(1−1/k)c²/2−c³/6>1/2. This relaxation may not change the rounded dyadic radix.

For B=2d, λ=d+√(2d−1). Use the displayed envelope with T≤(B/2)(B/λ)^k even if T>B. Relative to B(2d)^k this gives a ratio below (k/λ)^k + 2(k/(2d))^k/(k−1). At d=8, B=16, s=31 the top digit at x=2³¹ is 64, and the first failing x is 565762448. At z=2k the top term alone exceeds 3B kᵏ for that maximal input. The smaller base needs its own height estimate. B=2k still gives positive greedy divisors but lies on the node grid, so it offers no extrapolation.

## Exact regression

Run `python -I -B ChebyshevChecks29.py`. The run took 0.2514 s for 44 selected (d,B) pairs, 2,948 signed inputs, 990 nodes and 9,790 signed endpoint/node pairs. All 20 selected failing radix pairs admitted the predicted failing input at or below ⌊Bᵈ/2⌋. The script checks an independent binomial formula, the invariant at every node, carries, signed reconstruction, and both sides of the failure boundary. The minimum integer B≥2k passing the hardest-residue ceiling was found by ascending exact scan.

| d | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|
| First passing integer B | 7 | 24 | 72 | 211 | 605 | 1726 |
| First dyadic B satisfying B²≥2k³ | 8 | 32 | 128 | 256 | 1024 | 2048 |

Only dyadic bases were used for the signed s tests. The scan includes nondyadic bases as auxiliary comparisons. No interpolation, contraction, iteration or Lean certificate is claimed.
