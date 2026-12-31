# Review of the delayed long-factor tests

## Sharp transfer on selected base points

The following is an independent written result for the actual recursions of [Polylog](../long/Polylog.md) and [Finite](../long/Finite.md). It quantifies why their reduction in table height does not directly estimate a signed prime discrepancy.

Write T=log Z, H=exp h for the arithmetic threshold in either paper, so h=2q log T+O(1) with q≥1 fixed. Take any switch family with 0≤χ≤1, equal to 1 up to 1, vanishing from 2 onward, and bounded below by a fixed δ>0 on some fixed interval of ratios strictly between 1 and 2. This includes the fixed smooth switch, the varying smooth one of Polylog (by its fixed margin), and the varying beta-polynomial switch of Finite (symmetry gives χ≥1/2 up to 3/2). Write a_i for the form table of row i and μ_i for its inverse.

Perturb the supplied base values by adding the **same** nonnegative bounded function to both rows, with supremum at most 1. Keep all other data fixed. Use original unnormalized base f on [0,h] for Polylog and normalized g on [1,H] for Finite. Use the unnormalized coupled output in each case, multiplying the Finite row difference by Z. For the exact real-arithmetic recursions the largest possible positive change at the final scale is

    Z^(1+o(1)).

This is a statement about stability on arbitrary trial data. It does not assert that the errors produced by an inexact contour estimate or by arithmetic rounding actually align in this way. For Finite the number of distinct reached states in the specified memoized recursion, including base states, is

    Z^(1−1/(2q)+o(1)).

Thus the upper exponent for the stated evaluator is sharp. This does not preclude another algorithm for the final scalar, exact arithmetic identities among base values, or the possibility of discarding deliberately tiny terms at a prescribed precision.

### Transfer identity

Let M be a product of k distinct turn primes H<p<2H. Require u=T−log M to satisfy h−0.4<u<h−0.3. Consider a unit base perturbation at this single point (at exp u for Finite). Its transfer to row i, before final scaling, is exactly

    (−1)^k k! ∏_{p|M} a_i(p) χ(p/H)

in Polylog and the same divided by M in Finite.

For Polylog all integral differences vanish. Indeed point support stays finite on each bounded stage by induction, since every evaluation is at a translate by the log of an integer bounded in terms of H. For Finite every path reaching this atom must multiply the input index by exactly M. Since M is odd, neither the dyadic terms nor any j>0 terms can appear. All factors 1/(dm) in the normalized recurrence multiply to 1/M.

Consider a node with remaining product N dividing M, at log scale u+log N. It is above the base precisely when N>1. Any relevant d,m divide N with dm dividing N. Since d,m<2H, each can only be 1 or a single distinct prime from N. Write x_p=χ(p/H). The self coefficient is zero. When N=p, the path d=p,m=1 has d>exp(u)N/H and therefore no subtraction. Its multiplier is −a_i(p)x_p. For N with at least two primes, all relevant d obey d≤exp(u)N/H. The summed coefficient for removing just p is a_i(p)(1−x_p), since the d=1 contribution is zero. For removal of p and r together the two orientations give a_i(p)a_i(r)(x_p+x_r). Here χ(pr/H)=0. This calculation uses the precise small-delay cutoff, even at the last singleton.

Divide out the product of a_i(p) over the remaining set S. The transfer now satisfies F(∅)=1, F({p})=−x_p and, for |S|≥2,

    F(S) = ∑_{p∈S}(1−x_p)F(S∖{p})
         + ∑_{{p,r}⊂S}(x_p+x_r)F(S∖{p,r}).

With k=|S|, the second sum after induction on k equals
(−1)^(k−2)(k−1)! ∑_p ∏_{r≠p}x_r. It cancels the part from the 1 in the first sum. This proves F(S)=(−1)^k k! ∏ x_p.

### Enough products at every large scale

Select γ>0 and r with 0<r<0.05 such that [γ−3r,γ+3r] lies inside the fixed interval in log coordinates with χ≥δ. Take k the nearest even integer to (T−h+0.35)/(h+γ). Then k∼T/h and

    γ′=(T−h+0.35)/k−h = γ+O(h²/T).

Choose the primes sequentially. If the accumulated error E in the sum of log(p/H) relative to the number chosen times γ′ satisfies |E|<r, choose the next log(p/H) in (γ′−E−r,γ′−E+r). This keeps the error strictly below r and remains inside the interval. Uniformly, there are ≫H/h turn-prime choices, since subtracting the two prime estimates in [FixedK](../long/FixedK.md) gives 3∑_{turn p≤x}log p=x+o(x). All interval endpoints stay within fixed positive multiples of H with separation ≫H. Removing the already chosen primes costs at most k=o(H/h). The final error condition gives the required u. Distinct products therefore number at least

    (c H/h)^k / k! = exp((1−1/(2q)+o(1))T)

for a fixed c>0. Unique factorization justifies division by at most k!. For each such M the joint coefficient is positive since k is even and a₀(p)=2, a₁(p)=−1. Add one common perturbation supported on this finite set of base points. Each contributes at least k!(2^k−1)δ^k to the unnormalized discrepancy, since Z/M=exp u>1 in Finite. The product gives exp((1−o(1))T) as claimed. The change can also be obtained to any fixed relative tolerance by smooth nonnegative base perturbations bounded by 1: approximate the finite set by spikes shrinking to those points. Dominated convergence applies by induction over the finitely many stages at each fixed T, with uniform boundedness at that T. There is no uniform derivative bound for these spikes.

The nonzero coefficients force all the corresponding states to occur in the direct symbolic recurrence. Even if one omits base states from the count, each preceding state has only O(H²) children, so this does not alter the exponent. The Rankin argument of Finite gives the matching upper bound.

### Upper transfer bound

For Finite the normalized stability argument gives Z^o(1) amplification, so the unnormalized upper bound follows. For Polylog sharpen the proof of (5) by weighting with exp(−(1+1/h)t). Under this norm each moment perturbation at delay v≥1 costs at most

    ∫₀^{log v} exp(w/h) dw ≤ h v^(1/h)

times the input norm. Multiplication by exp(−t/h) absorbs v^(1/h) since v≤exp t. The remaining switch and harmonic costs are unchanged. The step multiplier is now O((1+h)^5), and at most 1+T/h steps cost exp(O(T log h/h))=Z^o(1). Undo the weight to get the claimed upper bound. This proof also covers the bounded varying families.

For a single Polylog step away from the base, a separate obstruction applies to the more ambitious weight exp(−θt), 0<θ<1. Take t≥2h+log 4. At child t−log(2p), H<p<2H a split prime, only d=2 and d=p contribute. Their sum in row i is a_i(2)a_i(p)(1+χ(p/H)). Thus the difference on a common positive trial perturbation has coefficient at least 3 at every such point. Normalizing the perturbation to weighted norm 1 on these points and zero elsewhere annihilates the integral terms. The resulting weighted output is ≫ H^(1−θ)/log H. A scale-uniform contraction on this entire class of trial inputs is impossible. No lower bound on the actual arithmetic discrepancy follows.

[CheckTransfer.py](CheckTransfer.py) evaluates the unnormalized point recurrence from the original switch brackets, rather than assuming the grouped recurrence, on every subset of ten actual turn primes between 256 and 512. It uses rational switch samples and a base at 0.7H. [All 2,048 checks](CheckTransfer.json) pass. This tests the algebra and terminal cutoff; it is not an asymptotic computation or an analytic verification.

## Adversarial review

All conclusions here concern written arguments under the two forms' multiplicative table. The operator estimates above are independent checks on the proposed sign inference. No new Lean check was run.

### Square-root delay

[Balanced](../long/Balanced.md) is valid given the compact theorem in [AllOrders](../gao/AllOrders.md), independently reviewed in [OrdersReview](OrdersReview.md). Subtracting the whole K at v=Y/d before expanding costs exactly (Z/d)^σ (Y/d)^(1−σ), so the total price uses a harmonic sum, not a count of the retained integers. Partial summation of the elementary Chebyshev estimate gives ∑_{p≤Y}1/p≪log log(3Y), enough for the stated logarithmic power. In the difference the two prime-power cutoffs are strict at the lower endpoint and inclusive at Y. At Y=√Z the weight on the continuous part is Z/(dm) times the integral from m/Y to dm/Y, positive with the indicated ordering. The polynomial pieces are still necessary.

For the positive exterior variant, h!<Y follows from squarefreeness at d<Y and ω(d)=h. The surjection correction is at least 2(ND)^h because (N/R)^(K−h)≥1, and bounded by C_K(RD)^h. It is represented by the indicated auxiliary nodes with total coefficient norm at most C_K 2^R. Since R is fixed and log C_K=O(log Z/log log Z), this fits the strict exponent margin. The interior remains a signed difference. Its absolute value cannot be bounded at the required scale from exterior positivity.

### Positive-part induction

[Bootstrap](../long/Bootstrap.md) uses a genuinely one-sided local hypothesis. The self-duality applies to each rescaled binary form under the quarter turn. Applying E(E−1) kills both the mass constant and its reflected x⁻¹ term. With a₀(1),a₀(2),a₀(3)=1,2,2 the first three contributions after normalization are as displayed. On [1.30,2] the second term is increasing, the third decreasing and the lower bound is positive. The signed estimate uses |a₁(n)|≤n and the positive first coefficient. Hence both kernels are strictly positive, with superexponential tails. Their product transform clears the logarithmic denominators; at 1 the pole of F₀ is offset by s−1 in the kernel and the separate pole subtraction inside the transform of f. This justifies the positive-line shift without an independent zero-location premise.

The tail moment proof needs absolute convergence at 1. The [FixedK](../long/FixedK.md) input suffices, and the same fact follows by repeated integration by parts on the boundary using the previously checked [Gao](../gao/Gao.md) estimates for fixed W. In the convolution replace w+h≥U by w≥U only after integration. The differing regions have |w−U|≤|h|. Thus the boundary cost is controlled by superexponential decay, the available earlier local L¹ estimates and the trivial bound beyond the earlier range. The main diagonal is the positive transform at 1. Back substitution handles all finitely many derivatives. This step would fail with only a crude bound on the moment truncated at U. The endpoint at U−log2 can be negative for small U, harmless with the zero extension. Geometric interpolation between the previous-scale bound and the repeated integration-by-parts bound loses an arbitrarily small power in Y. The exponent gap before the small losses is a(θ−σ)−α(1−σ)>0. All constants in the induction can be made independent of the induction bound C≥1.

### Arbitrary-root descent

[ArbitraryRoot](../long/ArbitraryRoot.md) correctly distinguishes the first half-step argument from its general b variant. The method really needs b<η for the factor 2 in the index cap, and b≤1/2 to guarantee v=Y/d>1/2. The T reconstruction here uses the full nonnegative H=F₀F₁² and H+H⁻¹−2 coefficient tables. H² has pole order at most two at 1. Matching through order 3 more than suffices. The second delay costs Y/d times (Y/X)^B and fixed log powers, so taking B arbitrarily large is legitimate for fixed b. The number of recursion stages for b<1/2 depends on b, yet is independent of Z. This is essential for absorbing the e^(Cs) amplification into the inverse-power precision. Letting b tend to zero without a new uniform argument would be unjustified.

The squarefree first step uses a different contour bound on the positive line. The absolute exterior partial sum at exponent θ+ε costs at most (2Z^b)^(1−θ+ν) times the convergent series at 1+ν for ε small. This yields a strict exponent margin b(2θ−1−σ) before losses. Uniformity for the delays between 1/2 and Y follows from the fixed gap up to the earliest uncontrolled log scale. For v<1 the truncated integral vanishes. This establishes the stated equivalence conditional on estimating one of its two sides. It does not recover a one-sided bound from earlier values alone.

### Polylogarithmic input

[Polylog](../long/Polylog.md) uses the separate row transforms. In the mass row −F′/F is 1/(s−1)−C₀/R+O(s−1), with exactly the indicated constant after subtraction since the Mellin transform of W is 1 at that point. In the signed row multiplication by F leaves −F′ times the weight transform. The entire continuation is for the corrected product, not for a reciprocal by itself. The gamma quotient formula on the line −B has 2B+1 linear factors and the phase quotient of the two gamma values at 1±iτ. Differentiating before division handles the zero at τ=0. With 2B+10 integrations by parts using the full variable s, the decay margin over the degree 2B+4 is six. In particular fixed Gevrey q gives 2qB log B+O(B), and the endpoint family uses only derivatives through 2B+10. The uniform derivative estimates for the compact family follow by differentiating different uniform convolution factors. The normalization of the density and of the log switch is unchanged. This does not give a compact analytic fixed bump.

At the first complete delay the m,d product in every term is below 2H. After subtraction the second row instead has m<2H and d<2H individually. Whenever d≤Y and dm≤H the two point terms cancel. If d>Y, subtraction is forbidden and the child lies strictly below h; the cutoff is needed, as witnessed by the last singleton in the transfer proof. The correction integral never uses data past t−h. The point and moment weights in the weighted norm each supply 1/(dm), since exp(−t)v W(vmd exp(−t))=ρ(t−log(vmd))/(dm). The fixed Laurent constant cancels in differences of trials. The original growth bound for the finite recursion therefore suffices; the stronger upper norm estimate above reduces the amplification to subpower after normalization. The small true-input contour defect is uniform down to t just above h because the same final B is used. There is no limit interchange with a growing number of derivatives. The uniform endpoint is a varying family, suitable for a shell with a common bump but not automatically a single bump for all scales.

### Finite dyadic version

[Finite](../long/Finite.md) has no Laurent constant in its evaluator. The transform of the second difference contains 1−2·2^(1−s)+2^(2−2s), killing the double pole of −F′ at 1 and the simple pole multiplying the removed integral. At x>H the first complete convolution leaves g(x)−2g(x/2)+g(x/4). The subtracted rows have vy=1/H and v≥1, and the coefficient 2^j disappears on passing to the normalized g. The same integration-by-parts margin suffices on the negative vertical line. For the rational varying windows the window and switch have bounded derivatives through 2B+10, with extension at both outer ends. In log variables differentiating each monomial costs degree per derivative. Approximation by the extra tiny mollification is charged only on the true arithmetic sum, before invoking the computed precision. It does not require simulating an irrational window exactly.

On one H-adic interval the asserted dyadic inverse formula follows by telescoping first differences, with the terminal boundary values lying in earlier intervals. Accumulated error across intervals is Z^o(1), including additive state roundoff. For q=1 and integer Z all weight and switch arguments are rational, and exact intermediate denominator bit lengths within one state remain polynomial in log Z when each child is rounded. The atanh expansion and reduction of p to [1,2] require polynomial work per small prime. The asymptotic complexity claim assumes sufficiently large fixed C and exact integer indexing. This is an existence estimate for a specified algorithm, without an explicit practical threshold or benchmark. The lower bound above concerns its exact dependency graph.

## Receiver and evidence boundary

For fixed admissible J,c and m=b^J, throughout m²b⁹⁸≤Z≤m²b¹⁰² one has Z^ε≤b^((2J+102)ε). Thus the Balanced error is negligible relative to √Z b⁴⁹ if ε<49/(2J+102). Combining with [Long (4)](../../ellipse30/Long.md) transfers the one-sided pointwise bound with an adjustable constant, since T₀−T₁=2(B₀−B₁)+Z^(1/2+o(1)) for the fixed bump. The factor 2 and subtraction of Z are both essential. The lower endpoint gives √Z b⁴⁹/Z≤1/m.

By contrast, a log-interval positive-part estimate at exponent θ gives the integrated normalized excess O((m² b^(98+c²J))^(θ−1)) by geometric summation, which is o(b/m) under the stated strict inequality in [Receiver](../long/Receiver.md). This is sufficient for that dilation argument. It is not an implication to the stronger pointwise test or to PhaseSigned29.WindowBound. The latter asks for an eventual all-natural-scale excess bound C/n^J for every ScaleParams. The [first discovery bridge](DelayDiscover.json) uses quat_frame to supply a physical frame from turning, exactness, isometry and divisor conditions inside geometric_band. The caller reconstructs a band reading up to an explicit error. It gives no independent sign bound on the original population. History and normalized-tree matches on the bare type Prop do not identify the claims. Night prior was checked for Gevrey dilation logarithmic step. These checks are discovery leads only.

None of these reconstructions or equivalences establishes the required signed cancellation. In particular, an exponent near one in response to arbitrary bounded inputs is compatible with an exponentially small defect on the true data. Any estimate using this recursion must exploit the specific correlated input, or other structure beyond its supremum norm.
