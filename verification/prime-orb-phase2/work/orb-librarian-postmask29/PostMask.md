# Fixed-frame ordinary rank

Import `OrbPostMask29` from the checked private library. For a list use

```lean
exact PrimeOrb.PostMask29.by_rank t ht S T all hw hm hn hh d c x hd hx ra rb room
```

See [by_rank](OrbPostMask29.lean#L107) and [fixed](OrbPostMask29.lean#L84). The latter takes arbitrary integer forms A,B on one finite index type and U on another, each entry of absolute value ≤ 2^w. It returns F,q with |F| ≤ 2^((h+b+2)w), F(q) ≠ 0, all ordinary pairings zero and Vanish A B F q. The list theorem derives these entry bounds from Binary for each term and returns Separates (h+b+2) t. S and T cover Fin r and may overlap. Either channel family may be empty, including both for r = 0. The size hypotheses still apply.

## What to supply

* w,h > 0, 1 ≤ m ≤ 2^w, injective d, and a [Frame](../orb-phase2-29/PrimeOrbFrame29.lean#L39) for A = left t T. Each xⱼ has height ≤ 2^(bw), is nonzero at cⱼ, and kills Aᵢ(:,dₖ) for every i,k. Earlier xᵢ vanish at cⱼ for i < j.
* Rational ranks of A(:,dₖ) and B(:,cₖ) across reflected channels ≤ n for every k, with B = right t T. Put U = ordinary t S and ρ = rank (rows d x U), the rational span dimension of the [coeff](../orb-phase2-29/PrimeOrbStrips29.lean#L30) rows. Supply (h+b+5)(ρ+n m(m+1)+m²) ≤ h·2·2^w·m. Zero ranks and n = 0 are allowed.
* [Fibres.projected](../orb-phase2-29/PrimeOrbFibres29.lean#L26) constructs the frame itself. It needs b > 0, (b+2)(nm+m) ≤ b·2^w, B rank control at every letter, and an upper bound s on whole U rank in place of ρ. Here the caller provides the frame, so b = 0 works for unit-height x. This gives no automatic pivot selection.

[select_rows](OrbPostMask29.lean#L25) retains original integer generators indexed by an embedding into Q, possibly empty. Only the implication between zero pairings uses rational combinations via Flags.eval. The projected coefficient height ≤ 2^((b+2)w) is already covered by the box. The two reflected bases can differ. Both triangular conditions are restored on the original indices before chooseOutput. In particular [right](../orb-phase2-29/PrimeOrbFibres29.lean#L54) reverses the bottom channel coordinates and Vanish pairs Aᵢ(p₁,q₂) with Bᵢ(p₂,q₁) for the same i.

## Integer check with nonzero projected rank

Use zero-based matrix units at w = 3, m = n = b = 1, h = 2, d₀ = c₀ = 0, x₀ = e₀ and one reflected pair A = B = E₁₀. Take U₁ = E₀₀ + E₃₀ + E₀₂ and U₂ = −2U₁ + E₁₁. The minor on 00 and 11 has determinant 1. Projection reads column zero and row zero, so the first row is nonzero and the second is −2 times it. The whole rank costs 40 > 32, the projected rank costs 32 = 32, and the first room inequality is 6 ≤ 8.

An exact enumeration varied Y₀,…,Y₃ and G₀,…,G₂ independently over −1,0,1 with other coordinates zero. On all 2,187 assignments, direct mask pairings equalled L = Y₀ + Y₃ + G₀ + G₂ and −2L respectively. Exactly 513 killed both ordinary forms. This count tests only ordinary equations. Y = e₂, G = 0 also satisfies the triangular and cross equations, giving F = E₂₀ and q = (2,0). This is a numerical generic-form example, with no claim of binary-term realization or optimal pivots.

[Central log](../../reports/orb-librarian-postmask29/OrbPostMask29.log) reports only propext, Classical.choice and Quot.sound on all four declarations under Lean 4.37.0.
