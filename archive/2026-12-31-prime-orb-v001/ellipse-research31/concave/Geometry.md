# Review of the Fourier route and a geometric reduction

## Conductor proof

The [Fourier argument](../finite/Sharper.md) works for the stated finite interval estimate. Here are the points I checked independently.

* Completing the square for odd moduli gives the constant phase 23s²/16. The normalized primitive Gauss mean has squared magnitude 1/o by the (x−y,x+y) bijection, without requiring o squarefree. Even when 23² divides o, dividing by gcd(o,23) removes precisely one factor of 23, enough for the j² congruence.
* At the even modulus 2,4 or 8, vanishing of the k-linear coefficient (including the extra 4k from k² at 8) forces s divisible by 2^a. On that support the constant term is 2s²+3s/2+1 ≡ 1+2^(a−1)j mod 2^a. At 2^a with a≥4, translation of k by 2^(a−3) gives only the linear phase e₈(ub_s). Thus 8 divides b_s, giving s≡4 mod8. The reduced square mean has squared magnitude 2/2^(a−2).
* The shortening by an antiperiod works before squaring the norm. The same shortened interval works for every primitive character of that conductor. Extending the w sum to all residues is valid only on the shortened inner exponential sum after extracting the primitive Gauss magnitude. Summing odd u before discarding negative terms is justified because the odd-modulus orthogonality factor is real and nonnegative. The condition 2^(a−2) divides (j−l)(j+l+1) even forces l=j or −j−1 mod 2r, stronger than needed. The injection into residues modulo r and v is valid since gcd(r,v)=1.
* Summing the prime-power formula for T telescopes to (i+1)p^i, as required. The estimate 2^(A+1)−1 ≤ 2^A(A+1) includes A=0. The c=3 symmetric-prefix antisymmetry, bound by 9 on all consecutive prefix sums, constants, and monotonicity in N are correct.
* [Independent verifier](ReviewFourier.py) uses the alternative j-slices below to regenerate all coefficients without the original root count. The 120,988 prefix comparisons, including the unrestricted majorant check for c≥64, pass with equality only at c=X=2. It computes actual interval histogram norms for all starts and lengths through c in every modulus c≤128. Zero totals and complements cover longer intervals. The centered 13/25 estimate applies after excluding c=1,3, with equality for c=5. See [output](ReviewFourier.json).

This argument remains useful because it bounds the original means over arbitrary row intervals, even when the test region cannot be re-sliced conveniently. No independent Lean check of the Fourier route is claimed.

## A different slicing

All residual points in the original common ellipse satisfy r+s ≡ 2 mod 4. Conversely, this congruence puts r in exactly the desired coset for each parity of s. Take j=(r+s)/2, odd. The signed weight becomes (−1)^s h(n) with

    n = j² + (3s²−js)/2,
    24n = (6s−j)² + 23j².

In particular n is integral and positive. Each fixed j has one interval of possible s. The row is 2c-periodic and its complete sum is zero for every positive c. To see this without Fourier theory, choose odd D with 2c dividing D(3D−1). If c is prime to 3, one of (1±2c)/3 is integral and odd. On replacing c by 3c, replace D by 3D², since

    3D²(9D²−1) = 3D(3D+1) D(3D−1).

Set F(s)=s+D(j−6s). It reverses parity, and direct expansion gives

    2(n(F(s))−n(s)) = D(3D−1)(j−6s)²,
    F(F(s))−s = −2D(3D−1)(j−6s).

Thus F induces a sign-reversing involution on the complete residue set modulo 2c with unchanged weight argument modulo c. Removing full periods and using the shorter of a remainder or its complement costs at most c. (Equivalently, use s↦j/3−s on the 2-primary component and the identity on odd components.) The exact integer reflection s↦j/3−s even kills the entire norm cutoff when 3 divides j. This last observation also follows without a periodic weight.

The factor 1/2 disappears under (j,s)↦(−j,−s). Keeping positive j, the cost is at most c times the count of positive j coprime to 6 through sqrt(24X/23). This gives the asymptotic leading coefficient sqrt(24/23)/3 and the original sharp bound for every X≥1. With at least two surviving rows, the t-th positive coprime to 6 is ≥3t−2, giving t/√X ≤ √(24/23)/2 < 1/√3. With one row and X≥3 this last bound 1/√3 also follows, sharp at c=X=3. For X≥2 one has 1/√2, sharp at c=X=2. At 1≤X<2 use a(1)=1 separately to extend the 1/√2 estimate to c≥2, or the 1/√3 estimate to c≥3 together with the X∈[2,3) check (for c=3 the latter ratio 2/(3√2) is smaller).

For the remaining j, write k=|6s−j|. The positive k coprime to 6 give exactly one s each, since precisely one sign of k is −j modulo 6. For χ₁₂ equal to 1 on ±1 and −1 on ±5 modulo 12, the parity factor equals χ₁₂(k)χ₁₂(j). Indeed 6s−j is −j modulo 12 for even s and 6−j otherwise. This yields an independent diagonal two-variable formula and suggests retaining both unary signs when estimating coupled sums.
## Independent check of Dual

I checked [Dual](../review/Dual.md) as written. Its positive smoothing sandwich is valid for complex weights by estimating the absolute error at every lattice point. The radial smoothings must be chosen compatibly as in its coupling section. In the ramified case, the image of the Hessian modulo 23 equals the unique null line of the adjugate form. Lifting this test to v divisible by 23 works by index, and the cross term in Q*(Hy+vz) is 23v y·z. The last term v²Q*(z) is divisible by 23v, giving the needed phase without inverting 23. Even v causes no division by 2 since the radical has odd order. I checked the local second-moment factors, the dual shells and the dyadic squarefree transfer, including the transition X=c⁴. I found no discrepancy. This review does not extend to Balanced or Strip.

A simpler variant independently gives O(c X^(1/3)) for the signed ellipse sum and therefore O(c√X) for the squarefree sum without the harmonic cube. Put L=√X. For c>L^(4/3) count lattice points trivially. Otherwise use the smoothing of Dual with δ=c L^(−1/3)/4. The unweighted error is O(Lδ+√(L/δ)), enough. In the diagonal formula above extend the sum to all signed k,j and divide by four. The period is 12v in each coordinate for the additive character of exact conductor v dividing c. For either coefficient b=1,23 the normalized one-dimensional Fourier sums for χ₁₂(k)e(tv⁻¹ b k²/24) have magnitude O(v^(−1/2)): square and average differences r modulo 12v. Translation of the summation variable by 12 preserves the product of the two χ₁₂ weights and forces v to divide tbr. Only O(1) choices of r survive. The product thus costs O(1/v), and summing over t costs O(1/√v) by Parseval and Cauchy. The zero term vanishes by the complete row involution: for fixed j coprime to 6, choose the sign of k such that k≡−j mod6. This gives one copy of each s modulo 2v and its reflected k. At nonzero frequencies m/(12v), decay as in Dual (3) gives a total

    ≪ √L v ∑_{m≠0} |m|^(−3/2) (1+δ|m|/(12v))^(−3)
    ≪ √(L/δ) v^(3/2).

Summing divisors uses ∑_{v|c}v^(3/2) ≤ c^(3/2) ∑_{n≥1}n^(−3/2). For q sum this signed bound on X/d² against |b(d)|. The Euler table gives |b|≤m, and ∑_{d≤Y}m(d)≪Y, so ∑_{d≤√X}|b(d)| d^(−2/3)≪X^(1/6). The sharper modulus and logarithmic gains of Dual use additional arithmetic cancellation on dual shells and the inverse harmonic estimate.

## Lean evidence

[Geo31.lean](Geo31.lean) supplies E31.reflection_exists, E31.j_period, E31.j_zero and E31.j_bound, for any positive c, complex period-c h and odd j. For the bound require ‖h‖≤1 and use any closed integer interval, even an empty one. The file reuses the initial consecutive_bound section from [Layers31](../layers/Layers31.lean). [GeoCheck2.log](GeoCheck2.log) gives four standard axiom reports, after a failed first development attempt. [Hashes](GeoHashes.json) and [gate records](GeoQueue.jsonl) record the source and metrics. Shared Lean 4.37 pin as in [README](README.md). The successful job waited 13.062 seconds and peaked at 875.32 MiB resident, 2920.66 MiB commit. No full matrix audit claimed for this standalone file. Integration with the counted lattice and the whole-row cancellation at multiples of 3 belongs to the lead and rows agent.
