# Recovering the sextic paint from its quadratic base

Let \(W\) be the splitting field of \(X^3-X-1\) and \(F=\mathbb Q(\sqrt{-23})\). The quadratic character records the sign of the permutation of the three roots. Within the even permutations, the remaining possibilities are the identity and two three-cycles. They form the order-three group of \(W/F\). The sextic is the Hilbert class field of \(F\), so principal versus nonprincipal prime ideals of the quadratic field distinguish these possibilities up to inversion. The project supplies its quadratic RH input by Dirichlet descent. [Field and ideal-class splitting theorem](../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Hilbert.lean) · [Remaining sextic factor](../../validation/prime-cylinder/SexticContributionAudit.lean)

## The actual Step 5 input

For the restricted tower take \(p\equiv1\bmod12\) with \(-23\) a nonzero square modulo \(p\). The other unramified prime types have zero first-prime weight. Among the eligible primes, \(p\) is fixed exactly when \(p=a^2+23b^2\) for integers \(a,b\). Indeed, the principal form is \(u^2+uv+6v^2\). An odd value forces \(u\) odd and \(v\) even. Completing the square gives \(a=u+v/2,\ b=v/2\), with converse \(u=a-b,\ v=2b\). The other split-quadratic primes are turns. [Serre, §5.3](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=9) · [Zagier, equation (47)](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=42)

Thus the raw score in a shell is eight times the log weight of **all eligible primes** minus twenty-four times the log weight of **fixed primes**, with each prime counted once. Step 5 seeks a cofinal positive-area bound for this signed difference after division by \(\sqrt{x}\). The same score can be computed directly from cubic roots. The mod-12 filter is part of the degree-24 application. [Exact area criterion](../../validation/dottie-score/dedekind-mixed-theta/DedekindPrimeAreaFinite.lean) · [Degree-24 implication](../../verification/formal-target-integration/evidence/liu-step5-20261210/cofinal/source/MinimalFourTwistApplicability.lean)

## An exact cubic residue test for the paint

For example, modulo 829 the roots of \(X^3-X-1\) are 82, 218 and 529. Frobenius fixes each one. Modulo 541 the same cubic has no root in the prime field and Frobenius cycles all three in the cubic extension. On the two-dimensional standard representation the turn has eigenvalues \(\omega,\omega^2\), giving \((1-\omega z)(1-\omega^2z)=1+z+z^2\). This explains how the polynomial defining the splitting field determines the Euler denominator at a turn prime.

At an eligible \(p\), both \(-3\) and \(-23\) are squares, hence so is 69. Choose \(r^2=69\bmod p\), set \(d=(9+r)/18\), and compute \(\chi=d^{(p-1)/3}\bmod p\). It is a cube root of unity. The fixed mark has \(\chi=1\); the other two marks turn.

To verify this, \(d\) and \(1-d\) have product \(1/27\) and are distinct. In an algebraic closure choose \(u^3=d\), \(v=1/(3u)\), so \(v^3=1-d\). Then \(u+v\) is a root of \(X^3-X-1\). For a primitive cube root \(\omega\) in the prime field the three roots are \(\omega^j u+\omega^{-j}v,\ j=0,1,2\). They are distinct since the cubic has discriminant \(-23\). Frobenius sends \(u\) to \(\chi u\) and \(v\) to \(\chi^{-1}v\); it rotates the three roots by the exponent of \(\omega\) in \(\chi\). Switching the sign of \(r\) exchanges \(d\) with \(1-d\) and inverts \(\chi\). The fixed/turn label is independent of that choice. [Cardano and Frobenius identities](../../verification/cylinder-painting-research/CylinderCubicCorrection.lean)

## Forward tests of error correction

The original 1,703 calls and their known labels supplied the calibration. The follow-up protocol fixed eight new blocks of width \(2^{18}\), four adjoining the first test and four beginning at \(2^{30},2^{32},2^{34},2^{36}\). One correction adjusted each block's estimated count imbalance by the observed calibration error per eligible prime. Another predicted the next label using the current phase call and the previous raw error direction. Its decision table was fitted once on the calibration primes, weighting fixed and turn equally. It had access to previous actual labels and no current actual label. The two arithmetic rules were evaluated before the cubic root reference for each prime. [Frozen protocol](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/6fb60f3cb6eed3d332bab71c07fd853f29dde9ef/verification/formal-target-integration/evidence/liu-step5-20261210/check_weil_spire_correction.py) · [Independent Linux verification](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/48690223579)

| Measurement | Eight new blocks |
|---|---:|
| Eligible primes | 12,378 |
| Signed excess of the two error directions, in block order | −54, +25, +24, −13, −16, +44, −5, +28 |
| Blocks improved by the calibration bias | 4 of 8 |
| Mean absolute error in count imbalance, before and after bias correction | 78.375 and 78.235 |
| Balanced accuracy, raw phase and history correction | 49.61% and 49.96% |
| Matches to cubic roots, independently for the cubic residue and quadratic norm rules | 12,378 of 12,378 |

For instance the phase guessed turn at \(268436821=6203^2+23\cdot3162^2\). The residue was 1 and the cubic split. At 268436797 the phase guessed fixed and the residue was 84228566, a nontrivial cube root modulo that prime. These are consistent arithmetic corrections; the observed direction of phase errors varied between blocks.

## Square-zero paint and the doubled spectral input

The [dual quaternion mark](../../verification/liu-cylinder/Spire.md#where-the-square-zero-paint-acts) uses a central square-zero direction over the reals. The cubic coefficient calculation below works in characteristic three.

In the value ring \(\mathbb Z[\omega]\) of the normalized cubic paint, set \(\epsilon=\omega-1\). The relation \(\omega^2+\omega+1=0\) gives \(\epsilon^2=-3\omega\). Reducing the **paint coefficients** modulo 3 therefore gives \(\mathbb F_3[\epsilon]/(\epsilon^2)\). The three marks \(1,\omega,\omega^2\) become \(1,1+\epsilon,1-\epsilon\); their dual coefficients are distinct. Conjugation switches the last two. On the three marked units, rotation and reflection act on the dual coefficient by \(t\mapsto k+t\) and \(t\mapsto k-t\). These give all six permutations. Counting their fixed labels over the integers recovers the weights \(-2,+1,0\). This reduction applies to the normalized paint order. The quadratic *number field* remains a field, and the signed log score uses the decoded integer weights.

At \(w=2s\) the field identity is \(\zeta_W(2s)=\zeta_F(2s)L_F(2s,\psi)^2\) as meromorphic functions, where \(\psi\) is either of the two conjugate nontrivial class characters. The completed, pole-cleared identity holds without a division even at a zero. Locally for an eligible prime put \(z=p^{-2s}\). Its two degree-one primes in \(F\) give \((1-z)^{-2}\). A fixed prime gives \((1-z)^{-6}\) upstairs, while a turn gives \((1-z^3)^{-2}\). The corresponding **sextic/quadratic quotients** are \((1-z)^{-4}\) and \((1+z+z^2)^{-2}\). The quadratic supplies the common base factor and the order-three paint supplies the extra factor. The change of variable puts both at the same spectral input, with the \(w\)-critical line \(\Re w=1/2\) at \(\Re s=1/4\). [Completed product](../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CompletedProduct.lean) · [Square-zero paint and evaluation at \(2s\)](../../verification/cylinder-painting-research/CylinderCubicCorrection.lean)

## Pointwise certificates and signed differences

At a three-cycle prime, \((z-1)(z^2+z+1)=z^3-1\). In Euler denominator convention the full sextic polynomial at that prime is \((1-z)^2(1+z+z^2)^2=(1-z^3)^2\). Globally the quadratic base also factors as \(\zeta_F(w)=\zeta(w)L(w,\chi_{-23})\), with the quadratic Dirichlet character of discriminant \(-23\). [Quadratic field factorization, equation (2)](https://pure.mpg.de/rest/items/item_3640528_1/component/file_3640529/content)

With the project's Dirichlet input, the sextic target reduces to nonvanishing of the completed class factor \(H(w)\) at every \(1/2<\Re w\le 7/8\), \(\Im w>31\). Each point can use a different certificate. For an arbitrary list \(w_0,\ldots,w_n\), the exact class-kernel integrals of the successive changes sum to \(H(w_n)-H(w_0)\). At a vertical step \(ih\), the two Mellin terms at radial variable \(x>1\) acquire the reciprocal phases \(e^{ih\log x}\) and \(e^{-ih\log x}\). [Sextic nonvanishing target](../../validation/prime-cylinder/SexticContributionAudit.lean#L14) · [Signed step and sum](../../verification/cylinder-painting-research/SexticPointDifferences.lean)

Suppose \(a\) encloses the starting value to error \(e_0\), and \(d_j\) encloses the \(j\)-th signed change to error \(\epsilon_j\). The test \( |a+\sum_j d_j|>e_0+\sum_j\epsilon_j \) certifies the endpoint. Extending a finite series of tests to a region requires estimates between the tested points. A margin on a disk containing each point is one existing option. The degree-24 four-twist implication instead consumes a cofinal bound on its own signed prime cells. [Disk certificate](../../validation/prime-cylinder/PrimeHornDottieDepth.lean#L98) · [Four-twist criterion](../../verification/formal-target-integration/evidence/liu-step5-20261210/cofinal/source/MinimalFourTwistApplicability.lean#L10)

## Two triplets from the recorded quaternion turn

Write \(V=i+j-k\), so \(V^2=-3\). The integer corner calculation gives \(3+3V\) for a turn and \(3-3V\) for its reverse. Taking one sixth gives inverse unit quaternions \(h_\pm=(1\pm V)/2\). For \(h=h_+\), \(h^3=-1\) and \(h^6=1\). Conjugation by \(h\) acts on the six signed coordinate labels by
\[
(i,-k,j)\qquad(-i,k,-j).
\]
Each parenthesis denotes one cycle in the displayed order. The earlier class normalization by \(-6\) gives the two cube-root marks \(-h_+=h^4\) and \(-h_-=h^2\). On the six labels the permutation has Euler denominator \((1-z^3)^2\). Here \(z=p^{-w}\) carries the spectral input. Substituting the rotor itself into that polynomial gives \(4\). [Recorded integral marks](../../verification/cylinder-painting-research/CylinderCornerInteraction.lean#L25) · [Exact axis cycles and weighted determinant](../../verification/cylinder-painting-research/CylinderTripletFrames.lean)

For a cycle \(A\mapsto aB,\ B\mapsto bC,\ C\mapsto cA\) with commuting gains, the denominator is \(1-abc\,z^3\). The arithmetic denominator survives on each triplet with \(abc=1\). For nonzero quaternion frames \(q,r,s\), express the same turn \(h\) in each successive frame. Composing in travel order gives \((qhs^{-1})(shr^{-1})(rhq^{-1})=qh^3q^{-1}=-1\), whose conjugation fixes every vector. For independent quaternion gains, the norm records the product of the magnitudes and the ordered product retains the rotation. In particular, \(\log\lVert qr^2s^{-1}\rVert=\log\lVert q\rVert+2\log\lVert r\rVert-\log\lVert s\rVert\). The arithmetic window paint \(S+D V\) has magnitude \(\sqrt{S^2+3D^2}\) and, when nonzero, angle \(\mathrm{atan2}(\sqrt{3}D,S)\) in the plane spanned by \(1,V\). [Window paint and magnitude](cylinder-corner-interactions.md#what-survives-on-the-late-windows)

## What returns on the two triplets

The scalar link gains of the recorded unit rotations have product \(abc=1\). Multiplying the three signed axes themselves gives the following exact results at every cyclic starting point. A shared quaternion rotation conjugates the product, so its real sign persists. [Lean theorem](../../verification/cylinder-painting-research/CylinderTripletFrames.lean#L44)

| Axes in positive-turn order | Product in this order | Product in reverse order |
| --- | ---: | ---: |
| \(i,-k,j\) | \(-1\) | \(+1\) |
| \(-i,k,-j\) | \(+1\) | \(-1\) |

In the restricted arithmetic shell \(x/2<p\le x\), the unit prime marks are \(h,h^{-1},h^3=-1\). Their product is \(h^{N_+-N_-+3N_f}\), with exponent read modulo six. Reading the same prime marks in descending order gives the same product. Walking the cutoff back undoes each entry or exit. The replay implemented both orders with Hamilton multiplication tables and checked every event in both directions. The raw prime marks have norm \(16\log p\) in all three classes, so the log norm of their product measures the total \(\sum_p\log(16\log p)\). The scalar endpoint instead adds \(+8\log p\) for either turn and \(-16\log p\) for a fixed prime. On the largest window, the exact rotor \(+1\) occurred with certified positive score in 326,511 states and certified negative score in 102,933 states. [Replay and sign counts](../../verification/formal-target-integration/evidence/liu-step5-20261210/triplet-gains.json)

### Bounding the endpoint with the prime positions

Sort the turns and fixed primes by position. Pair each successive fixed prime \(r\) with two successive turns \(p,q\), then repeat the matching from the high end of the shell. With \(n=pq,d=r^2\), each matched triple contributes exactly \(8\log(n/d)\). Each order gives an interval because
\[
 (n-d)/n \ \leq\ \log(n/d)\ \leq\ (n-d)/d,
 \qquad (n-d)/d-(n-d)/n=(n-d)^2/(nd).
\]
For each nonempty unmatched class the calculation bounds its logs about one integer reference prime position, using the same inequality. All bounds use directed integer rounding and the prime positions and labels. The independently summed endpoint checks them. [Lean identities](../../verification/cylinder-painting-research/CylinderCounterexampleLines.lean#L78) · [Replay implementation](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_triplet_gains.py)

Each of the four overlapping windows \([t^4,t^5]\) was traced throughout. Their union contains 2,629,194 distinct right-hand arithmetic states. The rank bounds were evaluated at 17 equally spaced integer cutoffs per window, including both ends. At all 68 cutoffs the intersected interval contained the independently rounded score interval. The widest intersection in normalized height units was less than 0.001430. The low-end matching gave the narrower enclosure at 38 cutoffs and the high-end matching at 30.

| \(t\) | Right endpoint \(x=t^5\) | Direct \(S(x)/\sqrt{x}\), approx. | Rank bound, rounded outward |
| ---: | ---: | ---: | ---: |
| 32 | 33,554,432 | −3.265873 | [−3.265947, −3.265799] |
| 36 | 60,466,176 | +0.564328 | [+0.564231, +0.564425] |
| 40 | 102,400,000 | +1.145231 | [+1.145156, +1.145306] |
| 48 | 254,803,968 | −3.212145 | [−3.212173, −3.212117] |

At the last endpoint there are 278,385 positive turns, 278,620 negative turns, and 278,673 fixed primes. Both directions form 278,502 complete triples and leave one turn and 171 fixed primes. In the high-end matching the complete triples contribute between −0.022652 and −0.022596 normalized units. The leftovers contribute between −3.189521 and −3.189520. The split between the two contributions depends on the pairing order. [Integer bounds and paired prime examples](../../verification/formal-target-integration/evidence/liu-step5-20261210/triplet-gains.json)

The bounds assume the actual primes and class labels inside each tested shell. Step 5 requires control of the integrated positive score on arbitrarily late windows, for each permitted exponent. At fixed log width parameter \(1/4\) and exponent \(1/8\), the four archived positive areas all exceed the threshold \(\sqrt t\), including the two windows whose right endpoint is negative. [Whole-window areas](../../verification/formal-target-integration/evidence/liu-step5-20261210/late-cylinder-areas.json) · [Cofinal theorem](../../verification/ordered-mass-cylinder/minimal-compositum/MinimalCompositumClosedWindows.lean#L97)

### Repairing the product with a dual coefficient

Let \(u_p=h,h^{-1},-1\) for a positive turn, negative turn, or fixed prime. Then \(16\Re u_p=8,8,-16\), respectively. For each eligible prime set \(a=\lfloor\sqrt p\rfloor^2\) and \(T(p)=\log a+(p-a)/a\). Give the prime the dual quaternion \(u_p(1+\varepsilon\,16T(p)u_p)\), with central \(\varepsilon^2=0\). Write the shell product as \(U+\varepsilon B\). All the marks belong to the plane spanned by \(1,V\) with \(V^2=-3\), so
\[
 U^{-1}B=16\sum_{x/2<p\le x}T(p)u_p,\qquad
 \widehat S(x)=\Re (U^{-1}B).
\]
Multiplying the dual factors in either order gives the same two components. To form the real estimate, a bin with center \(a\) needs only \(\sum c_p\) and \(\sum c_p(p-a)\), where \(c_p=16\Re u_p\). One logarithm per occupied square bin suffices. [Dual product implementation and arithmetic checks](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_dual_triplet_gains.py)

For an integer \(p\ge1\), \(p-a\le2\sqrt a\). The rational logarithm enclosure gives \(0\le T(p)-\log p\le(p-a)^2/(pa)\le4/p\). The reciprocal sum of **all** integers in \((x/2,x]\) is at most one. Thus at **every cutoff**, with any permitted assignment of the prime labels,
\[
 |S(x)-\widehat S(x)|\le 16\sum_{x/2<p\le x}4/p\le64 .
\]
In normalized height units this is \(64/\sqrt x\). The positive-part function is 1-Lipschitz, so on any cutoff interval \([L,R]\), \(L>0\), the positive-area error is at most \(128(L^{-1/2}-R^{-1/2})\). A cofinal estimate for the bin sums with exponent \(\kappa/2\) therefore transfers to the original score at exponent \(\kappa\) for sufficiently large \(L\). The same argument transfers a bound the other way. The remaining arithmetic input concerns the signed bin counts and positions on a sequence of late windows. [Uniform shell error](../../verification/cylinder-painting-research/CylinderCounterexampleLines.lean#L211) · [Integrated error theorem](../../verification/cylinder-painting-research/CylinderCounterexampleLines.lean#L260) · [Dual coefficient theorem](../../verification/cylinder-painting-research/CylinderCounterexampleLines.lean#L301)

Forward and backward replay agreed on the primal rotor and both dual coordinates at every one of the 2,629,194 distinct shell states. Against independent direct prime-log enclosures, the maximum certified error of the fixed-point implementation was below 0.001884 **raw score units**. On the largest full window, the new arithmetic gave positive area in \([12.87257658,12.87261096]\). On its final 165,072 consecutive states the dual estimate plus its rounding allowance and the full 64-unit margin remained below \(-221.988\). This proves zero positive area from \(237{,}997{,}033\) through \(254{,}803{,}968\). That interval contains the Step 5 window with \(L=237{,}997{,}033\) and \(R=L^{1+1/512}\), as verified by exact integer powers. A second zero-area stretch runs from \(32{,}468{,}101\) through \(33{,}554{,}432\). Both stretches admit the same relative log width \(1/1024\). [Exact interval, cutoff and width certificates](../../verification/formal-target-integration/evidence/liu-step5-20261210/dual-triplet-gains.json)

### The limiting fixed-prime share

At a real cutoff \(x\), let \(M(x)\) be the sum of \(\log p\) over eligible primes \(x/2<p\le x\) and \(F(x)\) the corresponding sum over primes that also split completely in the upper field. When \(M(x)>0\), put \(G(x)=F(x)/M(x)\). The historical raw score is
\[
 S(x)=8M(x)-24F(x)=24M(x)\bigl(1/3-G(x)\bigr).
\]
Equality \(G(x)=1/3\) would require the product of the turn primes to equal the square of the product of the fixed primes. The two products have disjoint prime factors, so equality occurs only for two empty products. Thus every nonempty cell has a strictly signed score. A sign change can jump across zero at an entry or departure. [Finite prime products and the actual cell score](../../verification/ordered-mass-cylinder/minimal-compositum/MinimalCompositumClosedWindows.lean)

Classical Chebotarev for these two fixed Galois fields gives complete-split prime densities \(1/8\) and \(1/24\). Partial summation gives cumulative log masses asymptotic to \(x/8\) and \(x/24\). Subtracting the prefixes at \(x/2\) gives \(M(x)\sim x/16\), \(F(x)\sim x/48\), and \(G(x)\to1/3\). Both prefixes and half-shells therefore have the same limiting share. The normalized height is exactly \((24M(x)/x)\sqrt{x}\,(1/3-G(x))\). Its first factor tends to \(3/2\). Step 5 requires control of the **positive deficit** \(1/3-G(x)\) with this square-root scaling, integrated over arbitrarily late windows of a fixed relative log width for each allowed exponent. The qualitative density limit gives no such rate. [Degrees of the two fields](../../verification/ordered-mass-cylinder/minimal-compositum/MinimalCompositumFields.lean) · [Chebotarev density theorem](https://live.ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec28.pdf#page=8) · [Cofinal area exponent](../../verification/ordered-mass-cylinder/minimal-compositum/MinimalCompositumClosedWindows.lean)

### Measuring the largest short signed integral on the restricted tower

On \(48^4\le x\le48^5\), write \(g(u)=e^{-u/2}S(e^u)\) for the sharp tower score. For all real intervals in this window of log length at most \(1/2\), the supremum of \(\int_a^b g(u)\,du\) is in \([4.8717932,4.8720082]\). The entire window's positive area is in \([12.8725935,12.8725941]\). Both enclosures use outward-rounded integer arithmetic over 2,574,759 event cells. The cutoffs \(108{,}896{,}642\) and \(179{,}540{,}209\) witness the lower bound. The score stays strictly positive between those cutoffs.

For the upper bound, partition the physical cutoff axis into bins of width 2048. A short interval starting in a bin ending at \(r\) finishes before \(164873r/100000\), since this rational ratio exceeds \(e^{1/2}\). Sum the positive cell areas over every such outer cover, including partial endpoint bins in full. The largest of those upper bounds is 4.8720082. Consequently **more than 8 units of positive area lie outside every single short interval** in this window. For \(\kappa=1/8\) the threshold \((48^4)^\kappa=\sqrt{48}\) lies strictly between the two measurements. This finite example shows why combining short integrals needs a quantitative bound on their total contribution. A conversion for a smooth Gaussian has its own sign-cover estimate. [Reproducible finite test](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_short_signed_tower.py) · [Integer enclosures and witness](../../verification/formal-target-integration/evidence/liu-step5-20261210/short-signed-tower.json)

### Cost of the same log approximation in a Gaussian reading

There is a separate place for \(\log\log x\) when transporting the dual-coefficient estimate to the prime-only Gaussian of a fixed number field \(K\). Its coefficient at \(p\) is \(1-r_K(p)\log p\), with \(0\le r_K(p)\le d=[K:\mathbb Q]\). Use \(T(p)\) from the square bin in place of \(\log p\), with the same \(r_K(p)\) and the same coefficients at other integers. Write \(g\) for the true normalized Gaussian and \(\widehat g\) for the resulting approximation. The single-prime bound above and positivity of the kernel give the analytic estimate
\[
 0\le g(\log x)-\widehat g(\log x)
 \le \frac{4d}{\sqrt{x}}\sum_{p}\frac{e^{-\pi(p/x)^2}}p
 =O_K\!\left(\frac{1+\log\log x}{\sqrt{x}}\right)
 \qquad (x\to\infty).
\]
For \(p\le x\), Mertens' reciprocal-prime sum gives the logarithmic factor. On \(2^jx<p\le2^{j+1}x\), \(j\ge0\), the sum of reciprocals is bounded by 2 for \(x\ge1\) by comparison with all integers. The Gaussian contributes at most \(e^{-\pi4^j}\) there, so the total tail is bounded independently of \(x\). The same error bounds the change in the positive part pointwise. On a log interval of length at most \(1/2\) starting at \(a\) it changes the signed integral by \(O_K((1+\log a)e^{-a/2})\) as \(a\to\infty\). This controls the error in the logarithms. The cofinal arithmetic estimate still concerns the distribution of the actual prime weights. The repository supplies the coefficient identity, square-bin bound, and separate prime-power transfer in Lean. The Gaussian estimate here combines them by ordinary analysis. [Field coefficient](../../verification/heat-landau-application/GaussianAllFieldDegree.lean) · [Prime-power transfer](../../verification/heat-landau-application/GaussianCylinderCoverage.lean) · [Mertens' formula](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf#page=176)
## Reusing the quadratic and cubic readings at a spectral point

The paired paint test uses the completed quadratic slot and the two copies of the cubic class slot at the same complex input. At heights 203 and 204, the quadratic slot improved the boundary margin and the preferred direction of the spire correction changed. The experiment records the center-only sign test, the separate whole-disk checks and how to freeze a prediction on a new disk. [Procedure and measured results](spire-predicted-quaternion-paint.md)
