# Pole extraction and paired trace reductions

## The finite estimate in section 42

Write vᵢ = ξᵢ⁻¹ and aᵢ = νᵢQ(ξᵢ)vᵢ^(K+1). For a chosen index i the polynomial

    Rᵢ(X) = ∏_{j≠i} (X − vⱼ)

has degree at most h−1, vanishes at every other vⱼ and is nonzero at vᵢ. Summing the first h consecutive power sums against its coefficients gives Rᵢ(vᵢ)aᵢ exactly. This proves the inverse-row estimate with a positive constant

    cᵢ = |Rᵢ(vᵢ)| / (1 + ∑_k |[X^k]Rᵢ|).

The denominator includes a harmless one. The constant is chosen before the moving polynomial, its degree, the block start or the errors. For any h distinct poles this retains all of them in the sum. A modulus gap separating the chosen pole from other poles is unnecessary.

Writing Q as a finite product (with repeated roots allowed) supplies |Q(ξᵢ)| ≥ δ^m whenever the allowed roots are all at distance at least δ. If every block reading has norm at most M and its sum with the pole model has norm at most L on those h indices, the resulting bound is

    cᵢ |νᵢ| δ^m |ξᵢ|^(−K−1) − L ≤ M.

For the asymptotic step growthTerm a b x m equals a b^m x^(m²). Strictly larger positive x dominates all prefactors and all positive choices of b. Setting x = 1/ρ, one needs an upper estimate with arbitrarily small enlargement of x. For x>1 the lower estimate can tolerate an error at any fixed positive y<x. At x=1, nonnegativity suffices. Proving the uniform contour estimate, the Laguerre coefficient identity, arithmetic truncation and mesh bounds for the paper's actual readings remains separate.

## The paired trace in section 46

After reduction in characteristic two, the lower left sign disappears. The matrices D diag(z,t) are rank one with a common left vector. Multiplying any two gives the trace of the first times the second. The trace of a nonempty word is therefore a product of the two scalar traces raised to their respective multiplicities. Adding the products for the two coherent labellings yields (ab)^j times a^(n−2j)+b^(n−2j), in a commutative ring and with j the actual minimum of the two counts.

The rational independence step uses a square matrix of integral evaluations. Reserve a first column at zero only if a balanced row occurs. The other columns extract the coefficient of X^(2j) after translating by 1. A row with larger minority count vanishes in this column modulo two. A divided balanced row may have nonzero entries in the other columns. Placing its detector and row first allows these entries above the diagonal. A unit diagonal modulo two certifies nonzero determinant over the rationals.

Additional obligations for the full theorem include constructing the integral polynomials in t from the original Laurent matrices, justifying the balanced division and parity span, identifying the reductions and delivering the basis of the requested span. Separate arguments about reduced words or input polynomials cannot by themselves discharge those obligations.
## The minimum-width proposition

The proposition beginning on Automorphic.tex line 1619 is numbered 47.2 in the printed book and has no TeX label. The label ledger cannot locate it. The separate 24-result inventory includes it by number and line.

The proof uses binary concatenation trees to represent nonempty words. Width counts leaves, weight is the sum of the letter weights, and safe checks every internal seam. Library asks for two elements of one fixed finite set for each ordered endpoint pair, allows reuse of either piece, enforces positive interior heights and also caps both endpoints. A tree may admit another bracketing of the same string. Retaining only one bracketing can only decrease the size of a library.

A convenient encoding of the positive side is the union of the multiples i a for 0 ≤ i < b with H−i for 0 ≤ i < a. Taking the union with its negation uses at most 2a+2b−1 entries because both contain zero. For 0 < w ≤ H divide H−w by a. For H < w ≤ 2H divide w−H−1 by a, using the next grid point if available and H otherwise. This gives two weights summing to w, and reflection treats negative targets. When x=y>0 take both weights zero. For x≠y, if one order fails at the seam, the other is legal by the bounds |u|,|v| ≤ H and 2H ≤ m+1. Each signed weight can be spelled so that internal points lie between its endpoints and remain strictly positive. The missing weight −1 is excluded by a≥2 and a<H. The endpoint pair (0,m) forces the two lower bounds.
## The polynomial bill in section 49

For the original real dyadic pairing, two blocks f and X^k g have pairing f(2) 2^(−k) g(1/2) when degree f ≤ k. At each stage the accumulated polynomial has factor G=X−2. Thus f(2)=0, including in the case where the shifted blocks meet at exactly one exponent. This last case matters because the degree of GU is allowed to reach L. It is precisely the zero at 2, rather than disjoint support of GU, that cancels their interaction.

Define scatter as the polynomial sum of X^(iL) times the coefficient wᵢ. Induct by inserting the largest index into the finite set of blocks. The accumulated degree is bounded by the next shift, and the previous paragraph eliminates the mixed term. This gives the block-energy multiplier ∑wᵢ². The initial price at X−2 is exactly 3. Induction on j then gives the price at every level for the literal polynomial recurrence in equation 251.

The tariff infimum proof uses the archived RecursiveBudget.capacity once for each digit vector. The common uniform plan simultaneously realizes all minima, so the extended nonnegative sum permits both finite and infinite bills. Here the price is always the finite coefficient sum in equation 249. The complex Fourier integral form was later checked in [Fourier.lean](Fourier.lean) and [Fourier-3.log](Fourier-3.log).

For a direct single-file check the OrbLevels namespace includes private copies of the small kernel and tariff proofs from Reversal.lean and Recovery.lean. These copies carry no additional novelty claim. The new polynomial argument begins at G, scatter, scatter_degree and scatter_energy and concludes with filtered_level and minimum_bill.

[Late.lean](Late.lean) passed [the shared Lean 4.37 check](Late-5.log) with exit 0 and 19 reports listing only propext, Classical.choice and Quot.sound. [Reproduction and ledger](Coverage.md).

