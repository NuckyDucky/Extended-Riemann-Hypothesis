# Extended Riemann Hypothesis; An Evaluation Using Novel Techniques

<a name="abstract"></a><a name="introduction"></a>

I propose analysis for the **Extended Riemann Hypothesis for Dedekind zeta functions** through a series of techniques I outline in this github. The technique I refer to is 'tetrational lift', and I will also use a mathematical object called the Dottie spire (a tower that arises from this technique), and the Super Zeta spectrum, the formalization of extending our 'tetrational lift' technique to the complex plane with the the ordered pairing $`(P,Q)\mapsto(e^{LQ},e^{-LP})`$. This gives the two phases and the Dottie spire directly. 

The spire supplies the height-selection rule due to its height correlation and complexity of the modulus of that section of the spire. The measuring-circle theorem can be placed at a reference height $`T\ge203`$ and by choosing a marked Dottie orbit, giving the specific height used in the archived tests, and then establishing its completeness over the ordinary zeta function aside from the super zeta function, we can show that by choosing an orbital height from the Dottie spire with a height correlation to the complexity of the modulus of that section of the spire, there can be no zeros in the lower bound of that rectangle. This can be rinsed and repeated to illustrate our conjecture.

The proof strategy starts with a hypothetical zero and follows the **same complex input** into a Gaussian reading, specifically two Gaussian Rings of arbitrary small sizes from the original zeta function, then manipulated and re-mapped to our super zeta spectral construction. The super zeta function currently is the summation of the inverse powers of the squared cosign roots; this technique was useful because our next section has Lean proving that signed bounds anywhere in those Gaussian Rings force the Gaussian reading to be nonzero on both reflected Dottie rings.

Writing the quaternions as $`Q_{\rm H}=a+bj`$, with $`a`$ the completed Gaussian reading and $`b`$ the other slot, $`iQ_{\rm H}j-jQ_{\rm H}i`$ gives $`\Im b`$ and $`\Re a`$. The $`jQ_{\rm H}k-kQ_{\rm H}j`$ comparison reads both coordinates of $`a`$. Lean proves that adding ink, or what I call 'painting' in the $`j,k`$ slot, or specifically on that slice of our zeta domain that's mapped to the spectral zeta function *still* leaves that second difference intact! This gives us a *reversible* way to work backwards through the super zeta construction, eg. should we assume that some zero exists, our super zeta function reflects that. 

The archived forced-Gaussian-zero theorem then says exactly what must happen at the original point and its mirror section on the Gaussian rings. Both Gaussian axes go to zero, so a certified surviving axis contradicts that. Murphy’s primitive Gauss-sum work supplies the $`+1`$ sign used to relate the two reflected readings. The field theorem then uses that exclusion at our recovered input puts every Gaussian zero in a specified low-height rectangle on the critical line; ergo our hunting ground.

## Extended Riemann Hypothesis proof program

I study zeros of Dedekind zeta functions through field factorizations, certified zero counts, and bounds for local readings. The results below give finite-region exclusions and reductions with explicit hypotheses for the all-height questions.

<a name="read-quartic"></a>

### The Gaussian quartic

For $E=\mathbb Q(i,\sqrt{-5045155+1027708i})$ I work with $\zeta(w)\beta(w)L_{\mathrm G}(w)$, where $\beta$ is Dirichlet beta and $L_{\mathrm G}$ is the Gaussian Hecke factor. The field theorem identifies the product with $\zeta_E$ under its ideal-coefficient and analytic hypotheses. At the recovered input, I put the completed Gaussian reading $a$ and the Dirichlet reading $b$ in $Q_{\mathrm H}=a+bj$. [Quartic and field factors](docs/proofs/gaussian-field-target.md)

~~~math
iQ_{\mathrm H}j-jQ_{\mathrm H}i=2\Im b+2\Re a\,k,\qquad
jQ_{\mathrm H}k-kQ_{\mathrm H}j=2i\overline a.
~~~

My paint changes $b$. The second difference still reads $a$, so a nonzero difference rules out a Gaussian zero at that input. When $\zeta(w)$ and $\beta(w)$ are both nonzero, the same test excludes a zero of the product. [First order comparison](verification/quartic-kernel/source/QuarticCrossAnalysis.lean#L11) · [Second order comparison](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0bf3dd6d6ad2bbcc3e680810180353d986f57340/lean-ideal73/ArchivedQuarticOrders.lean#L14) · [Three zero tests at one input](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0bf3dd6d6ad2bbcc3e680810180353d986f57340/lean-ideal73/ArchivedQuarticSpectralAddress.lean#L55)

For $w=\tfrac12+x+it$ with $|x|\le1/20$ and $|t|\le27/100$, the kernel certificate gives $\Im G(w)=xtS(x,t)$ with $S(x,t)>400{,}000$ and places every zero of the completed Gaussian factor $G$ in the rectangle on $\Re w=1/2$. The theta reflection uses Peter W. Murphy’s quadratic Gauss-sum formalization. [Low-height theorem and replay](verification/quartic-kernel/README.md)

![The two outer Dottie circles reflected across the critical line at height T D minus one over 512](docs/figures/gaussian-reflected-circles.png)

At the [Dottie measuring height](#the-dottie-spire-and-the-measuring-height) $T_D$, the right annulus is centered at $33/64+i(T_D-1/512)$ with radii $15/1024$ and $31/2048$. The reflected point is $1-\overline w$. On the right boundary, set $x=\Re w-1/2$ and let $S_0>0$ be the reference scale. A retained reading at most $-190xS_0$ and an omitted part at most $189xS_0$ give a strict negative sign. Lean transfers it into the annulus and reverses the sign on the other side. [Ring definition](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0bf3dd6d6ad2bbcc3e680810180353d986f57340/lean-ideal73/ArchivedDottieRing.lean#L14) · [Reflected-ring theorem](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0bf3dd6d6ad2bbcc3e680810180353d986f57340/lean-ideal73/ArchivedQuarticSpectralAddress.lean#L80)

The assembled field-product theorem uses the checked circle arithmetic and three retained norm bands. It takes $11$ sharp moment enclosures, $6$ reference moment enclosures, the signed bound $188.889xS_0$ on the shorter omitted sum, and nonvanishing of $\zeta$ and $\beta$ at the trial input. The far tail beyond $8\times10^{24}$ has its own absolute bound. [Exact premises](validation/dottie-score/DottieProductionField.lean#L13) · [Reference and tail](validation/dottie-score/DottieProductionReferenceTight.lean) · [Axiom audit](validation/dottie-score/DottieProductionField.audit.txt) · [Retained band replays](verification/dottie-quartic/README.md) · [Third band receipt](verification/dottie-quartic/DottieLongBand3Assembly-receipt.json)

The dyadic prime-pair criterion bounds the diagonal and the short overlaps. For $1/2<\theta<1$, it takes the rational Dirichlet critical-line result and some $\delta>0$ such that for each $\eta>0$, $I_\theta(U,(1+\delta)U)\le e^{\eta U}$ at arbitrarily large $U$. Here $I_\theta$ is the remaining signed pair sum. The conclusion is $1-\theta\le\Re w\le\theta$ for the quartic's nontrivial zeros. [Exact criterion](validation/alpoge-super-zeta/gaussian-prime-windows/GaussianDyadicPairCriterion.lean) · [Replay and axioms](validation/alpoge-super-zeta/gaussian-prime-windows/gaussian-dyadic-pair-replay-audit.txt)

### The discriminant-23 field and other number fields

For $F=\mathbb Q(\sqrt{-23})$ and its Hilbert class field $H$, Lean identifies $\zeta_H(w)=\zeta_F(w)L_\chi(w)^2$. The count for $L_\chi$ gives $42$ zeros through $|\Im w|\le31$, counted with multiplicity, all on $\Re w=1/2$. Its square therefore adds $84$ to each count over the quadratic base. With the base critical-line theorem supplied, Lean reduces the remaining strip check for this field to $1/2<\Re w\le7/8$ and $\Im w>31$ for $L_\chi$. There is also a reduction to an estimate for the signed prime sum on arbitrarily late windows. [Field factorization](validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23EulerProduct.lean) · [Checked count and remaining band](validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23ThirtyOneCount.lean#L101) · [Prime-window premises](validation/dottie-score/dedekind-mixed-theta/Discriminant23PrimeAreaClosure.lean)

For a general number field I use AxiomMath’s mixed theta continuation. The local Dottie theorem compares the field reading with a reference that stays nonzero on the disk. A strict signed bound for the weighted cross product around the boundary excludes a zero inside. To finish this route I need certified covers through arbitrarily high bands. [Mixed theta and same-input theorems](validation/dottie-score/dedekind-mixed-theta/README.md) · [Local comparison and cofinal cover](validation/dottie-score/dedekind-mixed-theta/DedekindLocalDottieComparison.lean)

## Super Zeta

<a name="read-super-zeta"></a>

### Ordinary zeta and the Super Zeta spectrum

At multiplier one, the fixed-pair equations give $u=\pm\cos u$. I sum inverse powers of the squared roots to obtain $\mathcal Z(s;1)$. On $0<\Re s<1/2$, Lean verifies the continued identity

~~~math
\mathcal Z(s;1)-J(s;1)=2\pi^{-2s}(2^{2s}-1)\zeta(2s).
~~~

The factor multiplying $\zeta(2s)$ is nonzero in that strip. The corrected spectrum has the same zeros and multiplicities as $\zeta$ at $w=2s$. [Spectral derivation](docs/proofs/quartet-spectrum.md) · [Lean correspondence](lean/SuperZeta/UnitSpectrum.lean#L54)

![Three tested height windows centered at T_D, 2T_D and 3T_D, with two, five and four critical-line zero brackets respectively](docs/figures/proof-riemann-windows.png)

Each row uses the offset $t-kT_D$, where $t=\Im w$ and $k=1,2,3$. The markers are bracket midpoints. The total counts in the three windows are $2$, $5$ and $4$, all on $\Re w=1/2$. [Window certificates and bracket endpoints](docs/proofs/reciprocal-constructions.md#L608)

For the all-height argument, Lean requires equality of the cumulative total and critical-line counts through arbitrarily high checkpoints. [Cumulative count theorem](verification/quartic-kernel/source/QuarticHeightAssembly.lean#L53)

<a name="read-tetration"></a><a name="read-dottie-spire"></a>

### The Dottie spire and the measuring height

I start with $F_L(P,Q)=(e^{LQ},e^{-LP})$. At a fixed pair the two exponents are $U=LQ$ and $V=-LP$, and the two-step multiplier is $UV$. At the centerline fold $d=\cos d$ and $UV=1$. [Reciprocal lift in Lean](lean/SuperZeta/Reciprocal.lean) · [Dottie preprint](archive/2026-11-18-lean-foundations-v001/papers/dottie-spire/main.pdf)

![Return periods from the cap in the complex L plane, with a close-up of the Dottie fold at right](docs/figures/proof-dottie-spire.png)

The right panel enlarges the box around the fold. Blue marks a fixed pair from $(1,1)$. The other period colors distinguish longer returns. [Color key and iteration limits](archive/2026-11-18-research-figures-v001/README.md#the-dottie-spire)

Write $f_{\pm}(z)=e^{\pm Lz}$. I apply the signs in the order they are written.

~~~math
(+,-)\colon (f_-\circ f_+)(z)=e^{-L e^{Lz}},\qquad
(-,+)\colon (f_+\circ f_-)(z)=e^{L e^{-Lz}}.
~~~

![Animation comparing the two orders of one positive and one negative exponential stage at L equal to log two](docs/figures/quartic-sign-orders.gif)

The animation uses $L=\log 2$ and starts both words at $z=1$.

At $L=m\pi i$ with $m\in\mathbb Z$, Lean proves that $f'(1)$ and $f''(1)$ determine the composed map $f$. For fixed $m\ne0$, they also determine the sign word. [Lean theorem](lean/SuperZeta/CapRecovery/HiddenLift.lean#L227) · [Worked example](archive/2026-11-20-hidden-lift-v001/README.md#an-example-with-both-labels-hidden)

For the Gaussian ring test I take $T_D=4{,}526{,}119{,}322{,}477.945393\ldots$ from a marked period-$640$ return and a one-winding Mellin phase convention. The measuring-circle construction also works at a supplied reference height $T\ge203$. On $15/64\le\Re s\le17/64$, $\Im s\ge101$, Lean recovers the input of the Super Zeta reading. The two reflected circles give distinct addresses. [Height calculation](archive/2026-11-17-dottie-grid-match-v001/README.md) · [Circle geometry](verification/quartic-kernel/source/QuarticCrossAnalysis.lean#L43) · [Chart and inverse](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0bf3dd6d6ad2bbcc3e680810180353d986f57340/lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L65) · [Reflected addresses](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0bf3dd6d6ad2bbcc3e680810180353d986f57340/lean-ideal73/ArchivedQuarticSpectralAddress.lean#L43)

### From prime windows to the quarter line

- If $1/2<\theta<1$ and Lee Crossley's prime-power ramp satisfies $G(x)\le x^\theta$ throughout arbitrarily late $[Y,Y^{3/2}]$, then his Landau theorem rules out ordinary zeta zeros with $\Re w>\theta$. If I put $X=x^2$, then the same bound is $G(\sqrt X)\le X^{\theta/2}$ throughout $[Y^2,(Y^2)^{3/2}]$. The critical exponent $1/2$ goes to $1/4$. [Theorem 1.2 and Remark 3.6](https://doi.org/10.5281/zenodo.24466908), [Lean declaration](https://github.com/leecrossley/crossley-criteria-riemann-hypothesis/blob/5fdcf17aef81eed22eded82acc29519ae4ff92c7/theta-window/ConvertedThetaWindows.lean#L10) and [Lean replay record](https://github.com/leecrossley/crossley-criteria-riemann-hypothesis/blob/5fdcf17aef81eed22eded82acc29519ae4ff92c7/theta-window/README.md).
- If $K(x)=-R(x)+3R(x/2)-2R(x/4)$ is the compact filter from Lee's PR, then for $\widehat R(X)=R(\sqrt X)$ I get $K(\sqrt X)=-\widehat R(X)+3\widehat R(X/4)-2\widehat R(X/16)$. If $\Phi(w)$ is my continued Mellin transform at the original cutoff, then the squared cutoffs give $2\Phi(2s)$. A pole at $w$ keeps its residue at $s=w/2$, the same address used by the Super Zeta difference. Lean checks the filter, the window equivalence, the transform and the residue. [Lee's PR](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/50) · [Lean proof](lean-ideal73/CrossleyQuarterWindow.lean)
- If the field continuation sends a zero at $w$ to equality of the two readings, and the right-hand candidate lands in a marked measuring region, then the two signed estimates give the contradiction there. For each region my Lean statement takes a margin $m>0$, a retained imaginary reading at most $-2m$, and an omitted contribution at most $m$. The reflected zero uses the same test. [Field theorem and exact hypotheses](lean-ideal73/DedekindDottieSetup.lean#L14)

## Novel notices

- **Telescoping Stirling correction.** With $D_n=\pi n\bigl(4^{-n}\binom{2n}{n}\bigr)^2$, the logarithmic error $\rho_n$ in Stirling's formula is $-\tfrac14\sum_{j\ge0}2^{-j}\log D_{2^j n}$. The factorial weight also satisfies $0\le\log D_n+1/(4n)\le1/(96n^3)$ for $n\ge1$. [Telescoping identity](lean/SuperZeta/StirlingCorrection.lean#L322) · [Signed bound](lean/SuperZeta/StirlingExpansion.lean#L290)
- **Dottie spire.** Two updates of the ordered pair give the scalar returns $g_L$ and $g_{-L}$, where $g_L(z)=\exp(L\exp(-Lz))$. At the centerline fold $d=\cos d$ in $(0,\pi/2)$, the fixed pair has return multiplier $1$. The lift height there is $e^{-\sin d}$ and its second derivative is negative. [Ordered returns](lean/SuperZeta/Reciprocal.lean#L24) · [Fold and curvature](lean/SuperZeta/Dottie.lean#L154)
- **Gaussian zeros for the quartic.** For $w=\tfrac12+x+it$ with $|x|\le1/20$ and $|t|\le27/100$, a zero of the completed Gaussian factor implies $x=0$. At the Dottie height, if the reference scale is positive and the signed boundary bounds hold, then $jQ_{\rm H}k\ne kQ_{\rm H}j$ at the recovered inputs on both reflected rings. [Low-height certificate](verification/quartic-kernel/README.md) · [Reflected-ring theorem and hypotheses](lean-ideal73/ArchivedQuarticSpectralAddress.lean#L80)
- **Super Zeta.** The unit-coupling spectrum gives the sum of inverse powers of the squared cosine roots. In $0<\Re s<1/2$, the continued sum minus the Mellin correction is $2\pi^{-2s}(2^{2s}-1)\zeta(2s)$. Its vanishing order is the order of ordinary zeta at $2s$. [Root sum](lean/SuperZeta/UnitSpectrum.lean#L40) · [Zero and multiplicity transfer](lean/SuperZeta/UnitSpectrum.lean#L56)

<a name="preprints-and-reproduction"></a><a name="read-preprints"></a><a name="proofs-figures-and-open-questions"></a><a name="read-credits"></a>

## Proofs and preprints

- [Quartic replay widget and local preview](widgets/quartic-progress/README.md)
- [Reciprocal tetration and Dottie preprints](docs/proofs/reciprocal-constructions.md#user-content-read-preprints) · [Dottie development and audits](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/58)
- [Full research index with figures, experiments and credits](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0ed015f4fb89d8f38f1f8e892ac1c7f5c81e638b/README.md) · [Archive and reproduction policy](PRESERVATION.md)

<a name="results-and-how-to-check-them"></a>

## Reproducibility

Install Git, Python 3.11 or later, and Lean through elan. Open a new terminal after installing elan. The main replay uses the Lean 4.19.0 toolchain and Mathlib revision recorded in the repository. [Install Git](https://git-scm.com/downloads) · [Install Python](https://www.python.org/downloads/) · [Install elan](https://lean-lang.org/install/)

~~~sh
git clone -c core.autocrlf=false -c core.longpaths=true https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git
cd Extended-Riemann-Hypothesis
python tools/check_lean.py --fetch-cache
~~~

Use `python3` if that is your Python command. The first run downloads the pinned Mathlib cache. The script builds the main Lean package and checks the transitive axioms of every theorem in that package. A successful audit prints `Checked … theorem declarations against the foundational axiom list.` Later runs can omit `--fetch-cache`. [Toolchain and audit details](lean/README.md#run-the-proofs) · [Clean-checkout audit](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45066292913)

The field verifications have their own inputs and replay commands.

| Result | Replay |
| --- | --- |
| Dottie height | The interval replay checks cap capture, period exclusions and winding on the marked flank intervals. The Lean theorem takes those orbit properties as hypotheses. [Dottie height replay](verification/dottie-height/README.md#replay) |
| Gaussian quartic | The certificate replay checks the finite lattice arithmetic, then the proof chain checks the low-height sign theorem and prints its axioms. [Quartic certificate replay](verification/quartic-kernel/README.md#run-the-replay) |
| Gaussian prime windows | The Lean replay checks the arithmetic reductions, including the dyadic prime-pair criterion with the Dirichlet and cofinal signed-pair hypotheses. [Prime-window replay](validation/alpoge-super-zeta/gaussian-prime-windows/README.md#replay) |
| Dedekind mixed theta | The pinned replay checks the comparison theorems for number fields, including the open-strip zero test and its signed tail. [Dedekind replay](validation/dottie-score/dedekind-mixed-theta/README.md#replay) |
