# Signed digit review

Static review only. The engine reported source status for OrbDigitPolynomial29 at revision prefix 77865c976a13. I found no definite source error requiring a preemptive edit. The local Lean 4.37 definitions support Nat.add_le_add_left with named upper bound m and proof first, Nat.add_div_right s hp, Nat.div_le_of_le_mul in the order k*n, and the degree lemmas in Polynomial/Degree/Defs. No elaboration or axiom check was run.

## Actual consumer

[PrimeOrbNear29](../orb-phase2-29/PrimeOrbNear29.lean#L21) chooses scalar_log once per x, with a ≥ 1, d = 2^a, exponent (s+d)/d + (a+3)d and radius 4d. This matches [compose](../../drafts/orb-phase2-29/PrimeOrbToom29.lean.txt#L107) at j = 0,…,4(d−1). The plan concludes simultaneous vanishing with preserved widths and e = 0. It does not itself return integer interpolation coefficients.

The centered lemmas are not direct replacements. To reuse compose unchanged, set R = 2(d−1), Q(X) = P(X−R) by polynomial composition and recover at B+R. Then Q(j) samples exactly −R,…,R and degree stays ≤ d−1. Use the corresponding smaller child exponent and revisit schedule arithmetic separately. As with the original consumer, choose one polynomial for all nodes.

## Radix and precedence

DualLong SHA256 cb18d1dd43b62f01a367e8761e6d9fd2d6c2e7fb330f93481fe4cb2bd16ba9cf already gives centered interpolation and integer recovery for the strict input bound. For the inclusive Lean bound choose ℓ = floor(s/d)+1 = ceil((s+1)/d), B = 2^ℓ. Then B^d ≥ 2^(s+1), even for d dividing s. Taking ceil(s/d) would lose strict radix capacity in that case. Taking the natural magnitude first and negating the whole polynomial for negative x preserves degree and all node norms, including negative nodes. At s = 0 radix two handles −1,0,1.

Write E = floor(s/d)+(a+1)(d−1). OrbDigitCentered29 supplies ≤ 2^(E+1), OrbDigitSharp29 independently supplies ≤ 2^E for a ≥ 1. OrbDigitUnified29 supplies strictly below 2^(E−1) for a ≥ 2. Its direct imports are Four and Wide, with Wide requiring Polynomial and Growth. It does not import Sharp or Centered. For d = 4, H = B/2, the nonnegative magnitude is ≤ H B³. The mixed digits satisfy 0 ≤ e < B, −B < c ≤ 0, |b| ≤ H, 0 ≤ A ≤ H. Thus |c+z²A| ≤ 36H and the total is < B+36H+216H = 127B < 128B, exactly sufficient for exponent floor(s/4)+8. For d ≥ 8 the leading allowance 2^floor(s/d) suffices and k=d−1 ≥ 7 exceeds Growth's threshold six. Multiplying the geometric estimate by R−1 leaves strict slack 4L for L = B/2 > 0, including L = 1.

Keep a = 1 separate. Already s = 1, x = 2 gives B = 2, a sampled node, so strict height < 2 there cannot hold. The stronger interior example x = 7 at s = 3 is addressed in [OrbDigitLimit29](OrbDigitLimit29.lean#L12). These observations concern the fixed radix and centered nodes only.
