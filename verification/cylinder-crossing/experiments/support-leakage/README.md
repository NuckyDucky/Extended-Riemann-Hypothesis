# Support and cancellation: a sharp positive comparison

This separate finite investigation leaves the submitted ERH proof and archived proof exports unchanged. It concerns the ordinary zero-one face products from CylinderCounts. The global signed/modular problem is not solved here.

## Exact positive optimum

Put N=2^w and R=2^(2 floor(w/2)). For a term with u+v<=w, flatten along either adjacent cut. The term is a sum of at most 2^(2u) or 2^(2v) nonnegative rank-one rectangles. The target is the identity on N^2 positions in either cut. If a term vanishes off the crossing diagonal, every nonzero rectangle has at most one live diagonal position: two would force a nonzero off-diagonal cell. Thus its support contains at most min(2^(2u),2^(2v)) <= R crossing positions. In an exact nonnegative linear combination of ordinary terms every positive-coefficient term must vanish off the crossing diagonal. Covering N^2 positions requires rR >= N^2.

This is sharp. Take k=floor(w/2), M=2^k, R=M^2, u=k, v=w-k. Fix a label a0 and a high digit h of b (there are N/R choices). Write b=hR+iM+x. The first and third faces enforce a=c=a0 and equality of the two incident low digits. The second face fixes the two digits of b, the fourth fixes those of d, with exchanged order. Pad unused columns by zero. The hidden indices are uniquely forced, and the product is the indicator of a=c=a0, b=d, floor(b/R)=h. These disjoint products sum exactly to the crossing. Therefore the minimum number of ordinary terms with positive coefficients is N for even w and 2N for odd w. This does not claim that the signed optimum is the same.

## Quantitative leakage for mixed orientations

In a nonnegative rank-one rectangle choose a largest diagonal entry c*d. Every other diagonal a*b <= c*d satisfies 2*a*b <= a*d+c*b. This follows from (a*d)(c*b)=(a*b)(c*d) and elementary AM-GM. The two cross entries for each other diagonal are distinct. Sum over all rectangles in the cheaper cut of each term T. Its chosen representatives E_T have at most R elements, and

    2 sum_{z on diagonal, z not in E_T} T(z)
        <= sum_{z off diagonal} T(z).

Take any list of r ordinary terms and real coefficients lambda_j, including mixed signs. Put F=sum lambda_j T_j, and L=sum_{off z} sum_j |lambda_j| T_j(z). Outside the union of representatives, triangle inequality implies

    L >= 2 sum_{diagonal z outside E} |F(z)|.

For an exact decomposition F=Y, L >= 2 max(0,N^2-rR). This is a lower bound on cancellation off the diagonal. For the modular approximation |Y(z)-F(z)-Q k_z| <= Q^-1, with integer Q>=2, every diagonal has |F(z)| >= 1-Q^-1. Therefore L >= 2 max(0,N^2-rR)(1-Q^-1).

Define C=sum_{off z}(sum_j |lambda_j|T_j(z)-|F(z)|), the nonnegative cancellation mass. The modular condition implies

    C + Q sum_{off z}|k_z|
        >= 2 max(0,N^2-rR)(1-Q^-1) - (N^4-N^2)/Q.

This is a cancellation-or-wrap necessary condition, not a bound above on either quantity. In the nonnegative case with no off-diagonal wrap and Q>N^4, it recovers the sharp positive term-count lower bound. The original Fit interface allows signed coefficients and arbitrary modular corrections; it does not bound this ledger. The signed bitwise expansion is a useful adversarial control: its absolute off-diagonal mass is exactly 8^w-4^w even though its sum is precisely Y.

## Verification

SupportLeakage.lean isolates the support injections on both cuts, exact anchored support identity, natural-number AM-GM, and the finite pigeonhole/cover-count lemmas. It imports only stock Lean. The summed leakage estimate and full sharp optimum as assembled statements are mathematical derivations above, not asserted as Lean theorem roots. See CI for the status of the source compilation.

The recorded replay uses exact int64 arithmetic on bounded finite arrays (largest width of random masks is 6). It exhausts all 131072 width-one zero-one face products in both full-width shapes, checks 500 seeded mixed-shape rectangle ledgers, reconstructs every entry of the optimal positive construction at widths 1–4, and checks its explicit indexing formula through width 15. The signed bitwise expansion is checked densely through width 4 and its factorized mass formula through width 15. These are distinct from the general signed/modular obstruction.

Run with NumPy 2.3.5:

    python -I -B probe.py --output /tmp/support-results.json
    cmp results.json /tmp/support-results.json
    lean -DwarningAsError=true SupportLeakage.lean

C.A.R.L. research note: the positive obstruction is closed in the mathematical argument. The next target is controlling cancellation/wrap or finding an integer witness insensitive to both.
