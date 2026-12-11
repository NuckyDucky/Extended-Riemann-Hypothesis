# The class-field wheel and the square correction

Write \(B=\mathbb Q(\sqrt{-23},\zeta_{12})\) for the degree-eight base and \(L\) for the degree-24 compositum with the splitting field of \(X^3-X-1\). At a rational prime \(p\nmid 2\cdot3\cdot23\) the local Weil group maps onto integer Frobenius degree after quotienting by inertia. Using arithmetic Frobenius, degree \(k\) acts through a root permutation \(g_p^k\) and a residue \(p^k\bmod12\). Its horizontal position for the planimeter is \(k\log p\). This combines the finite symmetry with a real measurement of prime position. The derivative of an Euler factor contributes the weight \(\log p\) at that position. [Local Weil groups and Euler factors, Rohrlich, lecture 4](https://math.bu.edu/people/rohrlich/pcmi.pdf)

## A cubic character inside the quaternion paint

The earlier sextic computation identifies the Hilbert class field of \(\mathbb Q(\sqrt{-23})\). After adjoining \(\zeta_{12}\), \(L/B\) is cyclic of degree three. The verified absolute discriminants satisfy \(|d_L|=|d_B|^3\), so the relative discriminant has norm one. The base is totally imaginary. Global class field theory therefore places \(L\) in the Hilbert class field of \(B\). PARI/GP computed and unconditionally certified \(\mathrm{Cl}(B)=C_6\) at discriminant 5,802,782,976. Thus \(L/B\) is the **unique unramified cyclic cubic extension** of \(B\), and the relevant quotient of the ideal class group is \(C_6\to C_3\). [Earlier Hilbert field](../../validation/dottie-score/dedekind-mixed-theta/discriminant23-hilbert-and-euler.md) · [Discriminants and degrees](../../verification/ordered-mass-cylinder/minimal-compositum/MinimalCompositumFields.lean) · [Certified base calculation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/48684196504/job/149642563885)

Choose either generator of this order-three character and call it \(\psi\). The choice reverses the labels on the two turns. The relative zeta quotient is
\[
 \frac{\zeta_L(s)}{\zeta_B(s)}=L_B(s,\psi)L_B(s,\bar\psi).
\]
Over \(B\) these are ideal class characters. Over \(\mathbb Q\) the same quotient has the four mod-12 twists of the standard two-dimensional \(S_3\) representation, each with multiplicity two. The finite representation identity follows by subtracting the lifted regular representation of \(C_2\times(\mathbb Z/12)^\times\) from the regular representation of \(S_3\times(\mathbb Z/12)^\times\). [Four-twist application](../../verification/formal-target-integration/evidence/liu-step5-20261210/cofinal/source/MinimalFourTwistApplicability.lean)

Nick's integral quaternion paint sends fixed to \(-6\) and the turns to \(3(1\pm(i+j-k))\). Since \((i+j-k)^2=-3\), division by \(-6\) gives precisely \(1,\omega,\bar\omega\) in one quaternion plane, where \(\omega^2+\omega+1=0\). A swap has zero paint. At degree-one ideals of \(B\), the scalar contribution is \(-(\psi+\bar\psi)\), hence \(-2\) at class 0 modulo 3 and \(+1\) at either other class. A degree-one rational split prime contributes eight such ideals. A choice of place and generator is required to compare oriented labels one by one. [Original quaternion calculation](../../verification/cylinder-painting-research/CylinderCornerInteraction.lean) · [Relative trace and quaternion multiplication](../../verification/cylinder-painting-research/CylinderWeilTrace.lean)

In a rational shell, let \(N_j\) count degree-one prime ideals whose class maps to \(j\in C_3\). Then the old unweighted wheel imbalance is \((N_1+N_2-2N_0)/8\). Inversion exchanges classes 1 and 2 above a rational turn prime. In particular the 304,404 turns and 151,655 fixed primes in the shell ending at 134,225,827 give \(N_1=N_2=1,217,616\), \(N_0=1,213,240\), and the same ending imbalance of 1,094. [Shell counts](../../verification/formal-target-integration/evidence/liu-step5-20261210/counterexample-lines.json)

The older theta description supplies an actual lattice picture over the imaginary quadratic field. With \(Q_1(u,v)=u^2+uv+6v^2\) and \(Q_2(u,v)=2u^2+uv+3v^2\), the unfiltered tower mark is \(4(r_{Q_2}(p)-r_{Q_1}(p))\), where \(r\) counts integral representations. At \(p=133,975,921\), the first of the ascending unmatched turns, the representation counts are 0 and 2. One lattice witness is \(Q_2(-614,6767)=133,975,921\). At 829 the counts are 4 and 0. For the actual prime score retain \(p\equiv1\bmod12\). [Theta normalization and eta product](cylinder-corner-interactions.md#an-integer-coefficient-calculation-of-the-box)

## Following the same Frobenius twice

Let \(R(x)\) be the full relative von Mangoldt sum in \(x/2<n\le x\), in the sign convention \(\Lambda_B-\Lambda_L\) of the logarithmic derivative of \(\zeta_L/\zeta_B\). At an unramified \(n=p^k\) the coefficient divided by \(\log p\) is
\[
 c_k(p)=-8\,{\bf1}_{p^k\equiv1\bmod12}\mathrm{tr}_{\rm std}(g_p^k).
\]
At \(k=2\) all four unit residues qualify. Fixed and swap classes each give \(-16\); a three-cycle gives \(+8\). Their multiplicities in \(S_3\) are 1, 3 and 2, giving mean \(-8\). For instance 101 is excluded by the first-power filter but \(101^2\) carries \(-16\log101\). The finite checker independently computes each weight as \(8{\bf1}_{f_B\mid k}-24{\bf1}_{f_L\mid k}\) from residue degrees. [Lean trace](../../verification/cylinder-painting-research/CylinderWeilTrace.lean) · [Numerical replay](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_weil_powers.py)

Ordinary fixed-field Chebotarev in its prime-counting form gives \(\sum_{p\le y,\;g_p\text{ a three-cycle}}\log p=y/3+o(y)\). Thus \(\sum_{p\le y}c_2(p)\log p=-8y+o(y)\) with finitely many ramified primes excluded. Subtracting the prefix at \(\sqrt{x/2}\) from the prefix at \(\sqrt{x}\) gives a limiting square-shell height \(-c\), where \(c=8(1-1/\sqrt2)\). The higher powers \(k\ge3\) contribute \(O(x^{1/3}\log^2 x)\) to the raw shell by counting their possible bases and exponents. The finitely many ramified primes contribute \(O(\log x)\). These are mathematical consequences of the prime-counting theorem and elementary estimates. The new Lean file certifies the finite algebra and staircase refinement. [Effective Chebotarev and its hypotheses](https://arxiv.org/abs/1311.5715) · [Checked Adams identities](../../validation/dottie-score/dedekind-mixed-theta/S3PrimePowerHarvest.lean)

For prime-only raw score \(S\) this yields \(S(x)/\sqrt x=R(x)/\sqrt x+c+o(1)\). The positive part is 1-Lipschitz. Thus on \(U\le u\le(1+\delta)U\), \(x=e^u\), the positive area from \(R(x)/\sqrt x+c\) differs from the prime-only positive area by \(o(U)\) for fixed \(\delta>0\). Dropping the constant gives an \(O_\delta(U)\) difference. Either version therefore gives the same cofinal criterion: for a requested exponent \(\kappa\), use the other criterion at \(\kappa/2\) and absorb the linear error into \(e^{\kappa U}\). What remains is control of the full relative reading on arbitrarily late windows. [Definition of cofinal area](../../validation/dottie-score/dedekind-mixed-theta/DedekindPrimeAreaFinite.lean)

The ordinary super-zeta theorem detects \(\zeta(2s)=0\) by equality of a continued root sum and an entire correction. Here the squares supply the Mellin argument \(2s\) through \((p^2)^{-s}\). Their constant class component has the same prime terms as \(8(\zeta'/\zeta)(2s)\); the difference for that constant component starts at higher prime powers and the excluded primes. The other class component is centered. An identity transporting the zeros of the relative class-character product into the old unit super-zeta has yet to be established. [Unit-spectrum identity](../../lean/SuperZeta/UnitSpectrum.lean)

## A stronger finite bound at the same cutoffs

Split the norm shell at \(3x/4\). Measure the minimum of the same count staircase on both halves, keeping the second half at its original vertical height. Call the minima \(m_1,m_2\) and the ending count \(D\). Then
\[
 S(x)/8\le D\log x-m_1\log(3/2)-m_2\log(4/3).
\]
The old bound used the smaller of the two minima for the entire shell. This refinement uses the spatial order of prime ideals by norm. The large calculation reads the archived prime labels and never uses the measured score to set a floor.

| \(t\) for \([t^4,t^5]\) | Measured area, approx. | One-panel upper bound | Two-panel upper bound | Mean normalized unramified square height, approx. |
|---:|---:|---:|---:|---:|
| 32 | 8.89304 | 9.415354 | 9.336563 | −2.29060 |
| 36 | 8.57912 | 9.108735 | 9.025356 | −2.26423 |
| 40 | 8.22960 | 8.734880 | 8.663665 | −2.31549 |
| 48 | 12.87259 | 13.518698 | 13.384167 | −2.31245 |

All upper bounds in the table round outward. The last column averages the signed square contribution per unit log cutoff. [Exact area intervals](../../verification/formal-target-integration/evidence/liu-step5-20261210/weil-norm-panels.json) · [Exact prime-power intervals](../../verification/formal-target-integration/evidence/liu-step5-20261210/weil-powers.json)

## Reading the boundary in logarithmic time

A return of the local Frobenius at depth \(k\) places an event at \(a=k\log p\) with signed mass \(w=c_k(p)\log p\). The Euler logarithm's \(1/k\) cancels the \(k\) from differentiation. A dyadic observation keeps that event active for \(\ell=\log 2\). The numerical staircase includes \(p^k\) at \(x=p^k\) and removes it at \(x=2p^k\), hence uses \([a,a+\ell)\). The historical cylinder with \(x/2\le p<x\) uses \((a,a+\ell]\). Both conventions give the same integrated area and weak derivative. At an individual event cutoff use the convention of the observable being evaluated.

For a smooth probe \(f\), one pulse contributes \(w[f(a)-f(a+\ell)]\) to the weak derivative of the raw score. The Lean lemma sums this identity over arbitrary finite weighted events. For normalized score \(G(u)=e^{-u/2}S(e^u)\), the product rule gives \((D+1/2)G=e^{-u/2}(\mu-\tau_\ell\mu)\), where \(\mu\) records arrivals and \(\tau_\ell\mu\) their delayed exits. This entry/exit subtraction and the rectangle-minus-staircase shadow used in the two-panel bound describe different operations. Subtracting both again from the measured area would count a correction twice. [Finite weak derivative](../../verification/cylinder-painting-research/CylinderWeilTrace.lean) · [Complete-cell Mellin calculation](../../stable-ports/lean/SuperZeta/PrimeCylinderMellin.lean)

For the unramified full-power trace measure of this tower the real-axis Laplace integral of the raw pulse sum, at complex \(s\) with \(\Re s>1\), is \((1-2^{-s})/s\) times the logarithmic derivative of the relative Euler product with the ramified factors omitted. This follows by absolute convergence and integration of each pulse. On finite clipped windows the cell endpoints enter individually. A Mellin reading at zero oscillation measures signed net area. The Step 5 estimate needs control of the positive part. [Deninger's arithmetic dynamical systems](https://arxiv.org/abs/1807.06400) · [Scholze's logarithmic-period picture](https://www.mpim-bonn.mpg.de/node/12330/)

The class-group check independently recovered the first-power scalar from degree-one ideal classes at all 131 primes from 59 through 853 and four late primes. The marks at 133,975,921, 133,976,053, 134,225,269 and 240,007,109 were \(8,8,8,0\) respectively, before multiplication by \(\log p\). [Certified computation and prime checks](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/48684550103/job/149643773493)

## Integrating the changes in quaternion paint

In log time let \(H\) be the normalized scalar score and \(P=\max(H,0)\). On each open event-free cell \(P'=-P/2\), including cells on which \(P=0\). With right-continuous values at the endpoints, summing the exact integral of each cell gives
\[
 \tfrac12\int_a^b P(u)\,du=P(a)-P(b)+
 \sum_{a<t\le b}\bigl(P(t)-P(t^-)\bigr).
\]
This uses the real paint coefficient with its original log weight, and clips **after** adding the jump to the running score. Separate arriving and departing masses at a simultaneous event must first be summed. A sufficient estimate for Step 5 on a candidate window is \(P(a)+\sum\Delta P\le e^{\kappa a}/2\), since \(P(b)\ge0\). The sum keeps the downward changes with their signs. The Lean lemma proves the finite telescoping identity; the cell area formula supplies the integration. [Telescoping and Euler-factor lemmas](../../verification/cylinder-painting-research/CylinderWeilTrace.lean) · [Positive cell integral](../../validation/dottie-score/dedekind-mixed-theta/DyadicCellArea.lean)

For cutoffs from 133,975,921 through 254,803,968 the natural changes in \(P\) sum to approximately \(+6587.434026-6601.489820=-14.055794\), with endpoint values 15.582375 and 0. Direct integration gives 3.0531620311. Repainting the initial turn as fixed changes this to 3.0360539348. The measured reduction 0.0171080962 is below the one-pulse Lipschitz cap \(48\log p\,(p^{-1/2}-254803968^{-1/2})\approx0.0213313004\). This interval starts at the specified turn and ends at the limit of the existing scan. These are floating-point comparisons of two independent area formulas using the same archived prime classifications. [Reproduction](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_weil_dottie_repaint.py)

For the Dottie comparison use \(\Re s=33/64\) and the archived height \(t=T_D-1/512\), evaluating \(T_D\) from the flank formula. The period in \(t\) for the phase of this prime is \(2\pi/\log p\approx0.335762732327\). Inverting the same flank formula gives \(x\approx4.74947907094529742\,10^{-8}\) at the next positive-real phase of \(p^{-s}\). This is a phase address for one prime at a chosen real part. A window with multiple primes has multiple frequencies. [Flank formula](../../lean-ideal73/DottieHeightCalibration.lean) · [Disk selection and margin hypotheses](../../validation/dottie-score/dottie-height-signed-coverage.md)

For this turn the degree-24 upper-field Euler factor is \((1-z^3)^{-8}\), where \(z=p^{-s}\). Repainting it as fixed gives \((1-z)^{-24}\). The base factor cancels in the comparison of relative products. At the chosen point, the change in the logarithmic derivative is approximately \(0.024090671-0.016077010i\). Their multiplier \((1-z^3)^8/(1-z)^{24}\) is holomorphic and nonzero for \(\Re s>0\). Consequently a finite collection of such repaints preserves every zero and pole with multiplicity there, even though finite prime areas and derivatives change. An application to GRH needs control over the true sequence of primes at unbounded cutoffs or a spectral estimate for the relative factor. Local repainting tests sensitivity to coefficients. The established Dottie exclusion margin concerns the archived Gaussian factor.

### An infinite set of repaintings that the criterion tolerates

Consider a comparison line obtained by exchanging fixed and turn marks on eligible primes in a set \(E\). Suppose that for some fixed \(A\ge0\), \(\#\{p\in E:p\le x\}=O(\sqrt{x}(\log x)^A)\). The difference between the normalized first-prime scores is at most \(24\log x\,\#(E\cap(x/2,x])/\sqrt{x}=O((\log x)^{A+1})\). The positive-part map is 1-Lipschitz. Thus for log windows \([U,(1+\delta)U]\), the area difference is \(O_\delta(U^{A+2})\). Applying the cofinal criterion with half the desired exponent absorbs this polynomial, in either direction.

The same count assumption gives \(\sum_{p\in E}p^{-\sigma}<\infty\) for every \(\sigma>1/2\), by dyadic summation. On compact subsets of that half-plane the logarithms of the local ratio above and of its reciprocal are \(O(p^{-\sigma})\) for a fixed \(\sigma>1/2\), using the power-series logarithm. The product of the local multipliers therefore defines a holomorphic nonvanishing multiplier there (equivalently, exponentiate the locally uniformly convergent sum of logarithms). The two products have the same zeros and poles throughout that half-plane wherever continued. This sufficient condition gives a target for testing a spire-derived comparison line with independent area control. Its exceptional-prime count for the true marks is a separate arithmetic estimate. This extension is a mathematical derivation.

## Actual imbalance and a frozen spire forecast

In \((x/2,x]\), count each eligible turn once and each eligible fixed prime as minus two. At \(x=829\) the turns are 541, 577, 601 and 673, and the sole fixed prime is 829. The count is \(4-2=2\). At \(x=853\) the same four turns remain and both 829 and 853 are fixed. The count is \(4-4=0\). The raw score still retains each prime's logarithm and equals \(8\log(541\cdot577\cdot601\cdot673/(829^2\,853^2))\), approximately \(-11.01086\). The 1,094 excess turns at cutoff 134,225,827 are the same calculation with 304,404 turns and 151,655 fixed primes. [Large shell counts](../../verification/formal-target-integration/evidence/liu-step5-20261210/counterexample-lines.json)

We froze a candidate predictor on the consecutive block \(2^{28}\le p<2^{28}+2^{18}\), beyond the previous scan. For \(p\equiv1\bmod12\) with square discriminant \(-23\bmod p\), take \(p^{-it}\) at the archived Dottie spectral height \(t=T_D-1/512\). The nearest of the three quaternion paint cube roots supplies the prediction, with root 1 fixed and either other root a turn. The cube-root phase classification agreed at 60 and 75 decimal digits of working precision. The 1,703 individual labels were published before computing their cubic labels. [Frozen predictions](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/f0beef38897390cd3fb241d7a3bf1c47f2946d74/verification/formal-target-integration/evidence/liu-step5-20261210/weil-spire-labels.tsv) · [Prediction and scoring code](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_weil_spire_labels.py)

| Spire prediction | Actual fixed | Actual turn |
|---|---:|---:|
| Fixed | 183 | 388 |
| Turn | 394 | 738 |

There were 921 correct calls, versus 1,126 from calling every prime a turn. Independently testing whether \(p=u^2+uv+6v^2\) recovered all 1,703 cubic labels using the same eligibility filter. The principal form is the established arithmetic classifier at these primes. [Zagier, equation (47)](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=42)

For illustration, the spire called 268,436,797 fixed and 268,436,821 a turn. The cubic gives turn and fixed respectively. These are two mismatches. When both are active, their combined error in the raw score (actual minus predicted) is \(24\log(268436797/268436821)\), about \(-0.000002146\). Across the whole test block, 388 and 394 mistakes in opposite directions gave 782 total mistakes and only \(3(388-394)=-18\) units of count error. The actual and predicted imbalances were \(-28\) and \(-10\). Within this block the running excess of one direction of error over the other ranged from \(-20\) to \(15\). For Step 5 the mathematical quantity to control is the signed difference with each prime's log weight retained along the windows. This finite forecast tests one rule at one height.

The follow-up tests the error direction on eight fresh ranges and compares the sextic and quadratic at the doubled spectral input. [Cubic paint and the quadratic base](cubic-paint-and-quadratic-base.md)
