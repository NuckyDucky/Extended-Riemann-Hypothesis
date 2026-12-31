# Multiplicity comparison and independent review

## A general representation theorem

Let V be any nonzero finite-dimensional complex representation of a finite group Γ, with character r. Let N≥1 and j≥0 be integers. For every g consider the formal identity

    (1+j r(g)t)/(1−N r(g)t) = ∏_{n≥1} det(1−tⁿ U_n(g))⁻¹.

There exist genuine finite-dimensional representations U_n for every n if and only if j<N. In particular the regular representation and the choice N=16R in [AllOrders](../gao/AllOrders.md) can be separated from the algebraic positivity argument. The projection's uniform weight bound and the analytic factor supply still have their own hypotheses.

Induct on n. If all earlier factors have been chosen, multiply the left side by their determinants. The degree-n coefficient u_n is a virtual character because every determinant coefficient is a signed exterior-power character. Making U_n this virtual representation matches degree n, since its reciprocal determinant begins with 1+u_n(g)tⁿ. The logarithmic derivative and divisor inversion give

    n u_n(g) = ∑_{d|n} μ(d) [N^(n/d)−(−j)^(n/d)] r(g^d)^(n/d).

For an irreducible W put m = dim Hom_Γ(W,V^⊗n). Every character-valued term r(g^d)^(n/d) has inner product with χ_W of absolute value at most m. Indeed, let π be any permutation of n places having n/d cycles of length d. The trace of g on V^⊗n followed by π is r(g^d)^(n/d), by summing the diagonal entries in a tensor basis of eigenvectors of g. The two actions commute. On each W-isotypic component the permutation acts as the identity on W times an operator on the multiplicity space. Its order is finite, so the absolute value of its trace on the multiplicity space is at most m. For d=1 the inner product equals m.

For N≥2, j<N, the main scalar Nⁿ−(−j)ⁿ is positive and at least N^(n−1). For n≥5 the sum of absolute scalar costs of every proper divisor term is bounded above by

    2 ∑_{1≤h≤⌊n/2⌋} N^h < 4N^⌊n/2⌋ ≤ N^(n−1).

For n=3 or 4 the only other nonzero Möbius term costs at most N+j or N²−j², respectively, strictly smaller than the main term. At n=2 the difference of the two scalar costs is (N+j)(N−j−1)≥0. At n=1 the assertion is immediate. Thus all virtual multiplicities are nonnegative integers. At every n≥3 the support on irreducibles is exactly that of V^⊗n. Strict positivity can fail at n=2 when j=N−1. For example the trivial W is absent for the regular representation of (ℤ/2)³ in degree two, since every g² is the identity.

For N=1, j=0 use the cyclic permutation π of all n tensor positions. Project V^⊗n onto the eigenspace for a fixed primitive n-th root ζ by the projector ∑_{k=0}^{n−1} ζ^(−k) π^k/n. The powers of order d contribute the same trace r(g^d)^(n/d), with weights summing to μ(d) before dividing by n. Indeed the sum of primitive d-th roots equals μ(d) by partitioning all d-th roots according to order and inverting the divisor sum. The projector therefore yields exactly u_n. Finally when j≥N, the dimension in degree 2 is

    ((N²−j²) dim(V)² − (N+j) dim(V))/2 < 0,

so actual representations are impossible. The zero representation is a harmless exception, with all U_n zero.

The research-library checks included structural search, history and equivalents of Representation.character (mathlib437 ID 3068792), the unrelated p-adic subring preview ArtinSoluble.L.Op.Witt (ID 4138644) and Night prior for Witt character tensor power. This is a written proof. No novelty claim or Lean formalization follows from those searches.

## AllOrders

The compact-window theorem in [AllOrders](../gao/AllOrders.md) passes my independent review under the stated local arithmetic table. Its regular-character bound works in the indicated restricted range, independently of the generalization above. Identity labels need not be independent. The product group calculation specializes elementwise, and all missing factors at small or ramified primes are repaired by entire polynomials. The positive powers in the representation factorization are important. On the line σ the strict conditions ND z^(−σ)<1 and (⌊1/σ⌋+1)σ>1 remain true just to its left. They guarantee a uniform absolutely convergent local correction, with constants depending on fixed parameters.

At the real interpolation points in (0,1), the split theta formula gives positive signed series because x[2−(1−x)^(−2)]>0 for x≤0.28. The mass tail integral is bounded by 2C/(exp(1/C)−1), using ∑ n xⁿ=x/(1−x)² and integrating in t, whereas the subtracted term is ≥6. At 1 the mass series has a simple pole and the signed series is nonzero. Hence the renormalized interpolation data exist. Multiplication by Y^(s−1) offsets the partial-series cost and leaves at most powers of 1+log Y at every fixed derivative order. Off the real interpolation points the denominators of the two logarithmic derivatives cancel algebraically against the principal twist factors. Thus possible complex zeros of the individual series are harmless. A fixed Hermite polynomial of the stated order handles all remaining poles in the shift.

The delayed complete kernel vanishes for x≥1/Y. At the unit, YV(Y/Z)=Z because Y/Z lies below the support, and the polynomial derivative corrections vanish there. The exact convolution and bounded projection have the correct signs. For d<Z^α use d^(1+ν−σ)≤Z^(α(1+ν−σ)) and absolute convergence at 1+ν. The cost exponent with Y=Z^β is α+β+σ(1−α−β)+αν, giving the claimed range. Small auxiliary errors do not bound the retained signed sum. The earlier suggestion of direct polylogarithmic shortening for the same squarefree support was removed during review. This correction is necessary since the residual product has no demonstrated continuation to large negative lines. Factoring out that residual as an additional convolution variable changes the outer support.

## Gao moving window

I also checked the requested boundary estimate in [Gao](../gao/Gao.md). The positivity trigonometric polynomial excludes nonreal zeros on the line for the sextic product and zeta. Localizing by exp((s−iy)²) after clearing the pole, with left line 0 and right line 1+α, gives a polynomial exponent at most 2Bα/(1+α) at 1−α, where B is the fixed left-line exponent. Fixed derivatives at real part ≥1 obey subpower bounds by Cauchy. At v₀=1+T^(−b) one gets the stated lower bound by the trigonometric inequality. Its variation down to 1 is smaller if 2η′<b/4. Any finite product of derivatives of reciprocals has an arbitrarily small exponent by choosing the component exponents sufficiently small.

The Mellin factor G is the integral of exp(s(x−y)+y) over [0,h]², so all its fixed derivatives are bounded on the relevant strip. For each fixed derivative order of the product, take a common height exponent independent of that order by budgeting a total factor T¹ for reciprocal derivatives. Cauchy for the fixed numerators uses high-ordinate circles of fixed radius. The Gaussian then leaves only a fixed power of t after integration. The finite correction cost exp(C√z/log z) is a fixed log power at the smaller moving cutoff, and z^(2l) is (log X)^o(1) for each fixed l there. Thus l integrations by parts at t=log X give arbitrary logarithmic savings, with no claim of such savings at z=(log X)². The shift to the line is justified by local regularity on every finite contour. This review is restricted to the boundary and integral argument, not an independent verification of Gao's converse.

## Diagonal

The [diagonal proof](../finite/Diagonal.md) passes. Translation by d negates the summand on every primitive d-character, including d=1. For odd j and 3∤c, choosing the sign in (j±2c)/3 makes the numerator divisible by 3, and the reflected interval shifts by an integer of size <2c/3+1. The intersection is stable, leaving at most ⌈2c/3⌉ unmatched points. The signed pentagonal change of variables is valid by the unique sign modulo 6, with the parity determined modulo 12.

For the sublinear estimate, each interval indicator is chosen independently of the primitive index a since the u range depends on the cutoff and v. Truncating modulo 2d and expanding the cyclic interval therefore preserves one common coefficient for Cauchy in a. Orthogonality over all a in the other variable yields the stated pair count. Indeed the factorization condition follows by taking e=gcd(m,v−w). The two coordinate intervals have lengths <2L, so their product count is at most 1+4L+4L²/m≤97L. The complete sum bound includes d=1. The short and long blocks and final divisor Cauchy step give the asserted uniform estimates.

[CheckOrders.py](CheckOrders.py) and [its output](CheckOrders.json) independently test 54,000 character multiplicities for S₃ times elementary abelian groups, through degree 24 for N=2,16,32 and every j<N. The finite check of sharp thresholds regenerates coefficients from the positive χ₁₂ lattice. All 1,587,788 comparisons pass with the four advertised equality pairs and the c≥128 absolute majorant. The large-range inequalities use upper rational approximations to square roots, independently of the original squaring calculation.

## A choice of arithmetic labels

As one application, replace the regular S₃ representation in AllOrders by 1⊕sign⊕k·standard for any fixed integer k≥1, retaining the regular representation of the unit group by external tensor product. Its trace on the identity residue class modulo M is φ(M) times (2+2k, 0, 2−k) on principal, inert and turn primes respectively, and zero off that residue class. The degree-one comparison contains every twist of F₀F₁^k. All higher factors are genuine by the theorem above, so the same compact-window argument applies with G_p=(1−N r(g_p)t)⁻¹ and S_{j,p}=1+j r(g_p)t at all p>z, taking z^σ>N(2+2k)φ(M). The powers of −ND in the outer coefficient are replaced by the product of −N r(g_p) over its squarefree support. The degree-one factors still clear the two logarithmic derivatives and the projection ratio remains (−j/N)^ω on the support. Thus k=1 allows both split classes with a smaller comparison dimension, k=2 recovers principal support only, and k=3 gives the turn primes positive inverse weight and the principal primes negative inverse weight. These are different kernels, so subtracting the resulting tests does not directly isolate one prime class for a common kernel.
