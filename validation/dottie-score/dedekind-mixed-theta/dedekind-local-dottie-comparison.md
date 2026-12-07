# Dottie comparisons with a local reference

- If $A$ is the target field’s completed reading and $B$ is a reference that stays nonzero on the measuring disk, I can use the local ratio $A/B$. If a holomorphic weight $W$ gives $\Im(WA\overline B)\le-m$ on the circle and $\lVert B\rVert\le M$, then Lean gives $\Im(WA/B)\le-m/M^2$ there. The local signed-boundary theorem then excludes a zero of the target at every point in the disk. [Local comparison](DedekindLocalDottieComparison.lean)
- If the finite samples, Mellin tails and mesh allowance give that cross-product sign, the same estimates already used for relative factors give the disk certificate. The local receiver takes the reference’s Dedekind RH as input. It applies to any pair of number fields and has no extension or Galois group premise. [Unchanged sample condition and extracted boundary theorem](DedekindRelativeDottieSamples.lean)
- If I supply `hCM` and one CM reference field, Lean asks for `hCover` in the non-CM Galois fields containing a primitive twelfth root. On $1/2<\Re w\le7/8$ and $\Im w\ge0$, each $w$ needs a containing right Dottie disk with the sampled cross-product bound. If that cover holds then Lean gives all-field Dedekind RH. [Exact premises](DedekindLocalDottieComparison.lean) · [Axiom Math’s CM endpoint and literature inputs](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301)
- If I use $\mathbb Q$ as the reference with its RH supplied, its completed reading is the ordinary zeta reading with its Gamma factor. At the same address, the corrected Super Zeta reads $2\pi^{-w}(2^w-1)\zeta(w)$. If I have a signed anchor circle and an outer bound for the weighted comparison, the calculated height theorem transports the sign to a range around the anchor. The identity determines the ordinary reference and the height theorem determines its usable range. The same-input field readings and the signed enclosures determine the cover. [Corrected Super Zeta](../../../lean/SuperZeta/UnitSpectrum.lean#L34) · [Height variation](DottieCalculatedHeightBand.lean#L22)

The solvable relative-factor route has a concrete boundary. Take the splitting field of $X^5-X-1$ and adjoin a primitive twelfth root of unity. The two Galois extensions are disjoint, so the group is $S_5\times V_4$. Complex conjugation projects to a double transposition in $S_5$. Its conjugation commutators generate $A_5\times 1$. The maximal CM subfield is $\mathbb Q(\zeta_{12},\sqrt{2869})$, and the relative group over it is $A_5$. The local comparison takes the same signed boundary premise in that case. This example is derived from the cited group and field data. [Splitting field and discriminant](https://arxiv.org/abs/2206.08116) · [Maximal CM subfield, Molin–Page Lemma 25](https://webusers.imj-prg.fr/~pascal.molin/pdf/hecke.pdf)

## Cofinal counts with simple-zero descent

If a simple zero of the upper reading forces the lower reading to vanish at the same input and the lower field has Dedekind RH, every off-line zero upstairs has multiplicity at least two. If $w$ is such a zero, $1-\overline w$ is another at the same height. This adds at least four to the total relative to the on-line count at every later checkpoint. Lean therefore accepts cofinal checkpoints with the total count at most the on-line count plus three. The hypothesis `hDescend` is the same-input consequence of Stark’s Theorem 3 for a Galois field and its maximal abelian subfield. This replay keeps `hDescend` explicit. [Count theorem](DedekindSimpleZeroCounts.lean) · [Stark, Theorem 3, p. 144](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0023/PPN356556735_0023.pdf)

## Discriminant −23 and the prime window

If I use the complete class-factor zeros up to $T$, I can substitute them in the Balog–Ono explicit formula for the three classes of $\operatorname{Gal}(L/F)$. The combination $(\Psi_\sigma+\Psi_{\sigma^2}-2\Psi_1)/2$ cancels the quadratic base. Subtracting at $x/2$ gives the dyadic term $(1-2^{-\rho})x^\rho/\rho$ at each class zero $\rho$. If all those zeros through $T$ have $\Re\rho\le1/2+\kappa/4$, put $Y=2T$. On $[Y,Y^2]$ the zero sum and truncation error bound both signed areas by $O_{L,\kappa}(Y^{\kappa/2}\log^3Y)$. This written deduction uses the standard $O_L(T\log T)$ zero count. The archive supplies $T=31$, with 42 total and 42 on-line. The `hArea` input via this route calls for complete same-class certificates through arbitrarily large $T$. [Balog–Ono, Lemma 3.1](https://uva.theopenscholar.com/files/ken-ono/files/062.pdf) · [Dedekind zero count](https://arxiv.org/abs/2102.04663) · [Class count through 31](DedekindDiscriminant23ThirtyOneCount.lean#L101) · [Exact area input](discriminant23-prime-areas.md)

The finite prime sum also gives a spectral test independent of the zero list. Put $\ell=\delta U$, $t_n=2\pi n/\ell$, $a_p=\max(U,\log p)$ and $b_p=\min((1+\delta)U,\log(2p))$. For the signed prime weight $c_p$ in the archived window, the $n$th Fourier coefficient of $g$ on the window is

$$
\widehat g_n=\frac{e^{it_nU}}{\ell}
\sum_{a_p<b_p}c_p\frac{e^{-(1/2+it_n)a_p}-e^{-(1/2+it_n)b_p}}{1/2+it_n}.
$$

If I bound the nonconstant coefficients, Parseval and Cauchy–Schwarz give
$\min(A_+,A_-)\le(\ell/2)(\sum_{n\ne0}|\widehat g_n|^2)^{1/2}$.
The mean can have either sign. This is a written sufficient test for `hArea`. The cofinal bound for the actual coefficients is the next analytic input. [Exact prime weights](Discriminant23PrimeMellin.lean#L13)

## Replay

Use Lean `4.35.0-rc3` at `470d5ce1400764999581fd26d5d72b00d990b0f4` with the compiled relative Dottie, weighted Dottie, CM transfer and strip-count modules. Pass their output directories and the pinned Lake library paths as `$imports`. The audit records twelve axiom reports across three modules. [Relative Dottie replay](relative-dottie-replay-and-axioms.txt) · [Weighted Dottie replay](hecke-seven-eighths-replay-and-axioms.txt) · [CM transfer replay](axiom-dottie-transfer-audit.txt) · [Strip-count source](DedekindFiniteStripCounts.lean) · [Lean output](dedekind-local-dottie-comparison-audit.txt)

~~~powershell
& ./replay-dedekind-local-dottie-comparison.ps1 -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<replay-output>'
~~~
