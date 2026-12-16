# From translated prime sums to a matrix test, §§9–30

I found two ways to put the cylinder into Liu’s tests. Theorem 12.3 uses just the identity class at the first prime power. Equation (34) keeps every prime power and lets me subtract the degree-eight field from the degree-24 field with exactly the coefficient that removes identity primes. I give that calculation [below](#the-relative-matrix-for-the-two-turns). Both routes need an estimate as the window moves to infinity.

Page numbers refer to Baiying Liu, Hexagon 2612.02665v2, pp. 30–99. I used the long v1 text aligned to those pages as a reading aid and checked selected statements against the rendered v2, including pp. 43, 50, 53, 66, 76, 91, 94 and 95. This is a survey of the arguments and their dependencies. I have not independently verified each contour estimate, cited automorphy result or finite computation. Where Liu invokes Theorem 1.1 I count that conclusion as an input when assessing a possible independent proof.

## §§9–13. How much prime cancellation would suffice?

Here $L/\mathbb Q$ is finite Galois, $G$ has order $m$, and $K$ is a cutoff covering ramification. The line hypothesis means all nontrivial zeros of $\zeta_L$ have real part $1/2$. Write $Q=P-M$ for Liu’s Frobenius prime-power correlation less its main term. An order is positive at a zero and negative at a pole.

### §9, pp. 30–33. The converse and the diagonal

Corollaries 9.1–9.2 reverse the earlier deductions. On the line, entireness of the nontrivial irreducible Artin functions is equivalent to a bound $Q(f)\le C E(f)$ for separated equal-width intervals, with $E(f)=\sum_i n_i^2e^{-t_i}$, and to the earlier step function condition. Width is at most $1/10$, and spacing exceeds the width **within each group label**. In (12) a group Fourier weight becomes a squared Hilbert–Schmidt norm. Nonnegative orders then give the required sign. Translation differences and Plancherel control the continuous logarithmic error. Without assuming the line, the earlier property $U_L$ encodes both conclusions.

Corollary 9.3 compares the finite sum (16) to its diagonal. For multiplicative Artin coefficients $a(n)$ including inertia, the full sum equals

$$
E_\chi(X,Y,N)=\int_X^Y\left|\sum_{n\le N}a(n)e^{-n/x}\right|^2\frac{dx}{x^2}.
$$

For $Y\ge X$ and $N\ge Y(\log Y)^2$ its diagonal has leading term $\tfrac12R_\chi\log(Y/X)$ from the pole of $\sum |a(n)|^2 n^{-s}$. The full sum instead has leading terms $|L(0,\chi)|^2(X^{-1}-Y^{-1})$ for complex conjugation $-I$, or $|L(-1,\chi)|^2(X^{-3}-Y^{-3})/3$ for $+I$. Both parities present give decay faster than any power. Mellin shifting uses entireness. The two quintic examples on p. 33 enclose constants. At $Y=X^2,N=X^3$ the off-diagonal must cancel a logarithm. A Gram identity proves positivity of the integral and leaves that cancellation to prove.

### §10, pp. 33–39. A common split prime for many columns

Lemma 10.1 bounds the sum of reciprocal positive ordinates of zeros with real part at least $1-1/(10m)$ by a dyadic density estimate. Narrowing that strip lets two-point convolutions annihilate the relevant zeros with a small total support cost. The resulting smooth weights and their dilates give (17) for every powered Frobenius label via cyclic Hecke characters. A short-interval split-prime theorem converts the continuous shift to $\ell=\log q_0$, $x^d\le q_0\le2x^d$.

Proposition 10.2 needs no line hypothesis. For $T=\log x$ on a mesh $x^{-a_0}\le\eta\le1/50$, columns $Y_b$ bounded by $n=\lceil x\rceil$, and sufficiently large fixed $d$, a **single distribution** works for all the columns. Adding a translated, finely rounded complement gives

$$
\mathbb E P(U_b)\ge Q(Y_b)+n(\mathbb E\ell)I_1(Y_b)-1/(3\sqrt{x}).
$$

The rectangle gives the linear term and the translated copy subtracts $M$. In the discrete comparison, $\mu=H_0e^{-u}$ turns shifts into multiplication by $p^k$, exactly a shift of $km_p$ cells in the mesh chosen for that prime. Boundary cells cost an explicit error. This is a useful way to synchronize a family for an **averaged sum**. One draw need not achieve every column’s expectation simultaneously. The lower estimate still needs an upper bound for the same data.

### §11, pp. 39–41. A maximum independent of the character

Proposition 11.1 assumes the line. Pad each half-unit cell with empty slots, rotate cyclically within cells and keep or discard whole triples of entries. Maximize the slot average of $Q(\sum_b X_{a,b})-\sum_b Q(X_{a,b})$. The needed bound (19) is $O_\beta(R_0^2(1+H_0))$, with $R_0=e^{2\epsilon T}$ and $H_0=\log(\lfloor T/2\rfloor/\lceil\epsilon T\rceil)$. The lists must have the prescribed sizes and positive mean integral at arbitrarily small widths, then arbitrarily small $\epsilon$, then arbitrarily large $T$.

Random rotation and thinning reproduce the cross terms for a chosen character and ordinate. After division by $H_0^2$ the ordered limits isolate the order. Entireness conversely gives suitable rectangle lists by §9. This separates choosing a common maximizing assignment from proving the estimate. A return of one spire orbit gives no bound over these assignments.

### §12, pp. 41–49. Distinguishing an off-line zero from a pole on the line

* **Theorem 12.1** uses two translates at one width. A one-sided bound $E_c(x)\ll e^{\alpha x}$ for every conjugacy class excludes zeros right of $1/2+\alpha$. All positive exponents suffice for the line, which gives bounded absolute value.
* **Theorem 12.2 and Corollary 12.4** take $C(T)=\sup Q(f)_+/E(f)$ over separated lists supported in $[0,T]$. The limit of $T^{-1}\log(1+C(T))$ equals $\alpha_L=\sup_\rho(\Re\rho-1/2)$ over strip zeros. The two-interval supremum has the same exponential rate. On the line the full supremum is bounded under holomorphy and grows like $T$ if there is a pole. A progression avoiding accidental frequency coincidences gives quadratic signal against linear energy. Thus $C(T)=o(T)$ suffices for both conclusions. The two-interval exponent alone misses this distinction.
* **Theorem 12.3**, pp. 43–45, fixes an irrational $0<\theta<1$. At unramified primes use $a(p)=1-\theta\mathbf1_{\rm split}$, elsewhere zero. For $X=k^4$, $Y\ge2X$, $Z\ge Y\sqrt X$ and $F(y)=\int_0^y[1-(1-v)_+^4]\,dv/v$, set

$$
D_k=\sum_{p\le Z}a(p)\log p
\left(\frac{F(X/p)}X-\frac{F(Y/p)}Y\right)
-4(1-\theta/m)\log(Y/X).
$$

Then $\limsup_k\log(1+\sqrt X(D_k)_+)/\log X=\alpha_L$. The truncation costs $O(X^{-1/2})$. Interpolation between fourth powers and iteration turn an assumed upper bound into a nonnegative function for Landau’s argument. At an offending zero the order combination $\theta\,\mathrm{ord}_\rho\zeta_L/m-\mathrm{ord}_\rho\zeta_{\mathbb Q}$ cannot vanish. This is why irrational weighting helps. In the cylinder the identity at residue one selects complete splitting. The test needs the total prime sum too, and still needs the one-sided estimate for every sufficiently large $k$.

* **Theorem 12.5** on the line gives a cutoff-independent limit $\Lambda_\beta=\lim C(T)/T$. Finite spectral truncation and copying lists with near-recurrent phases yield existence. Positivity detects a pole, and $\Lambda_\beta=O_L(\beta)$ as width shrinks is equivalent to bounded pole orders. **Theorem 12.6** under both hypotheses gives $\sup_T C(T)=\frac{\beta}{2}\log(1/\beta)+O_{L,K}(\beta)$. A list at logarithms of integers gives the unconditional lower bound. The upper coefficient comes from the archimedean term.

### §13, pp. 49–52. Two widths test many frequencies

Proposition 13.1 rounds $B,B/\sqrt2$ down to the mesh $e^{-U}$. The limiting transforms cannot vanish together. The resulting lower bound depends on the fixed frequency and need not be uniform as frequencies grow. The other assertion (24) controls every allowed mixture of translates, with cost $\sum_i n_i^2e^{-t_i}(\log n_i+\epsilon U)$ up to a constant and additive one. Liu obtains this from Theorem 2.1.

Theorem 13.2 needs **both** assertions. Proposition 5.1 first gives the line. Blockwise random starts realize conjugate-symmetric finite arrays $v_\tau(y)$ up to a common offset at zero. That offset disappears by the group sum and the order of $\zeta_{\mathbb Q}$ at $1/2$. Variation bounds and passage to the discrete spectrum give (25),

$$
\frac1m\sum_{\psi,y}\mathrm{ord}_{1/2+iy} L(s,\psi)
\left\|\sum_{\tau\in G} v_\tau(y)\overline{\rho_\psi(\tau)}\right\|_{\rm HS}^2\ge0.
$$

This yields bounded $C(T)$ and entireness. For class-constant inputs Schur’s lemma reduces each matrix to a scalar, which suits the twelve readings. The cylinder loses noncentral matrix entries. Even in the central case choosing the frequencies or solving for their amplitudes does not supply (24).

## §§14–23. Which local matrices determine the Euler factors?

The field notation changes to a finite Galois extension $K/k$. Below, **real nonvanishing** means $\zeta_K(\sigma)\ne0$ for real $1/2<\sigma<1$ unless another field is specified. A weak match identifies the Artin and automorphic Euler factors outside finitely many places. These sections study descent and holomorphy. A pole-free Artin function may still have zeros off the line.

### §14, pp. 53–54. One sign controls every prime power

Theorem 14.1 takes a reflected meromorphic quotient $R$ of finite order, holomorphic on the real ray $s>1/2$, with the specified exponential, gamma, bad-prime and Euler factors. The reciprocal of the gamma and bad-prime product must also be holomorphic there. For bounded real coefficients of $-F'/F$, (26) requires

$$
\sum_{p\le X,\ p\notin S}c(p,1)_-\frac{\log p}{\sqrt p}=O(\log X).
$$

Then every good $c(p,j)$ vanishes. Landau’s argument gives absolute convergence to the right of the line. A limiting measure on the Bohr compactification has integer Fourier values from the orders. Cohen’s idempotent theorem and the locally finite coset-ring description give progressions up to finite exceptions. Reflection and factorization reduce each prime’s weighted sequence to a finite exponential sum tending to zero, so each frequency coefficient vanishes. This is a stringent test for a proposed quotient. A signed cylinder difference with a negative class of positive density would violate (26) by partial summation. Small **net** error cannot replace small negative mass.

### §§15–16. Recovering eigenvalues lost under powers

**§15, pp. 55–57.** Theorem 15.1 requires real nonvanishing, a normal subgroup $H$ of index $\ell=2,3$, $\ell\nmid n$, and an irreducible degree $n>1$ representation whose irreducible restriction has a unitary cuspidal weak match over $K^H$. For every $g\notin H$, $\rho(g)^\ell$ must be scalar and $|\mathrm{tr}\rho(g)|=1$. Cyclic descent and a determinant adjustment leave an ambiguity at inert places. Lemma 15.2 makes $|\mathrm{tr}B^j|^2-|\mathrm{tr}A^j|^2$ nonnegative there. Apply §14 to the completed Rankin–Selberg self-product divided by the Artin endomorphism function. Equality at the first power recovers the spectrum, giving a weak match and entireness. Corollary 15.3 uses a Heisenberg group over $\mathbb F_p$, $p\ge5$, and a fixed-point-free order-three action. Conjugation permutes an orthogonal matrix basis up to scalars, fixing only the scalar line. This is a concrete trace calculation worth comparing to the cylinder’s dual rows.

**§16, pp. 57–59.** Lemma 16.1 and Corollary 16.2 allow conjugate $\ell$th powers, equal determinant, unit scalar $A^m$ and $|\mathrm{tr}A^j|=1$ for $m\nmid j$. The pairs $(\ell,m)$ are $(2,2),(3,3),(2,4),(2,6),(3,6)$. Equality at all powers suffices. Theorem 16.3 extends the Heisenberg example to a complement isomorphic to a subgroup of $\mathrm{SL}_2(\mathbb F_3)$ acting freely off zero. Coprimality removes the projective cocycle and the allowed powers cover the tower. An order-three turn alone gives neither the cuspidal input nor the tower hypotheses.

### §§17–20. Exact scope of the trace argument

**§17, pp. 59–60.** Theorem 17.1 assumes real nonvanishing, central $Z\le H\triangleleft G$, abelian $A=H/Z$, and $G/H\le\mathrm{SL}_2(\mathbb F_3)$ acting freely away from zero. Neither extension needs to split. Lemma 17.2 lifts projective representations of the complement subgroups. On an inertia subgroup, remove the radical of the pairing $\lambda([h,h'])$ for the central character $\lambda$. The remaining matrix lines span the endomorphism algebra. Induction from isotropic subgroups, descent and a separate multiplicity representation give holomorphy. A spire label would need an actual group action and commutator character to play this role.

**§18, p. 61.** Proposition 18.1 proves the range is sharp for arbitrary semisimple lifts. With $A^m=I$, the same unit trace magnitudes, $n>1$ and prime $\ell\mid m$, equality of determinants and conjugate $\ell$th powers force $|\mathrm{tr}B|\ge1$ precisely for $m=2,3,4,6$. Parseval forces full copies of the roots with one root extra or missing. For $\ell\ge5$ exchanging a reciprocal pair and two ones gives magnitude $|1-2\cos(2\pi/\ell)|<1$. Other exchanges treat $\ell=2,3$ beyond the range. These are algebraic lifts, with no claim they occur at primes. Twelve class labels impose no order-twelve spectral rigidity.

**§19, pp. 61–63.** Theorem 19.1 for finite solvable image in degree five only needs real nonvanishing for the projective field. In the primitive case Lemma 19.2 places $H/Z\simeq\mathbb F_p^2$ under an irreducible subgroup of $\mathrm{SL}_2(\mathbb F_p)$ of order prime to $p$ for $p\ge5$. At $p=5$ the allowed orders and fixed-point test enable §16. Endomorphisms lose the central scalar, explaining the smaller field. This is a model for checking which field a projected reading actually sees.

**§20, pp. 63–64.** Theorem 20.1 takes nilpotent normal $N$ with quotient $C_3$ or a subgroup of $Q_8$ and real nonvanishing. Index two needs no zero hypothesis. Lemma 20.2 gives $[N,N]\le Z(N)\le Z(G)$ after reduction to faithful primitive action. Passing through subquotients also requires the four-group. Excluding invariant cyclic subgroups then supplies the free action for §17. These reductions use primitivity, a substantive extra condition beyond an orthogonal decoder.

### §§21–23. Tensor products and exceptional spectra

**§21, pp. 64–66.** Theorem 21.1 treats nilpotent $N$ with quotient $C_6,C_4\times C_2$ or $S_3$ under real nonvanishing. It also handles elementary abelian two-quotients, and $2$-groups $N$ with quotient $C_3^2$ or $S_3$, without that hypothesis. The commutator form decomposes into orthogonal summands. Grouping equal kernels for abelian actions yields commuting matrix algebras and hence tensor factors. The $S_3$ plane needs its own alternating-form argument. Cuspidality of a matched partial tensor follows from the simple pole giving $\sum m_j^2=1$. Here the tensor product separates an existing representation. The four-site crossing asks for a lower bound against approximate decompositions of many copies, which this argument does not measure.

**§22, pp. 66–71.** Theorem 22.1 reduces the solvable case of order at most 2000 under real nonvanishing. Write $N$ for the Fitting subgroup, $A=N/Z(N)$, $D=G/N$, $t=\sqrt{|A|}$. A minimal counterexample has self-centralizing Fitting subgroup modulo its center, giving size and symplectic constraints. The retained cases after passage to subquotients are

| $t$ | $A$ | $D$ |
|---|---|---|
| 3 | $C_3^2$ | $\mathrm{SL}_2(\mathbb F_3)$ |
| 4 | $C_2^4$ | $D_{10}$ or faithful $C_5\rtimes C_4$ |
| 8 | $C_2^6$ | $D_{14}$ |
| 9 | $C_3^4$ | $C_5$ |

Dihedral subscripts denote group orders. Liu cites Wang for the first row. Theorem 22.2 handles normal $C_9$ in the binary six-dimensional action without a zero hypothesis. Three orthogonal planes give three commuting copies of $M_2(\mathbb C)$ and cubic tensor induction. Theorem 22.3 separates a transitive plane system from $U_3(2)$ and $\Gamma U_3(2)$. In the exceptional degree-eight discussion the index-four restriction yields entireness of $L(s,\rho)L(s,\rho\otimes W)$, with $W$ the augmentation on four decompositions. Cancellation remains possible. A product statement likewise cannot isolate one signed cylinder order without a second input.

**§23, pp. 71–75.** For $(t,D)=(8,C_9),(9,C_5),(7,C_8)$ compare inert Satake matrices $B_v$ to the deficient-root Artin spectrum. Sum $\log Nv/\sqrt{Nv}$ over good inert places with $|\mathrm{tr}B_v|<1$ in $T\le\log Nv\le T+U$. Theorem 23.2 needs $M(0,U)=O(U)$ under real nonvanishing, or $M(T,U)=O(U)$ on one sequence $T,U\to\infty$ under the line hypothesis. Lemma 23.1 explains the translated version using divisor confinement near the line. After §14, induction on residue degree and a cyclotomic field trace recover the individual multiplicities. The two degree-seven and five degree-nine patterns on p. 74 classify possible failures. Counting patterns does not bound their prime mass. Corollary 23.3 under real nonvanishing replaces the test by continuation of a symmetric-square quotient along the real ray with a meromorphic germ at $1/2$. These tests concern a second spectrum that the cylinder does not supply.

## §§24–29. How long must a finite sum be?

From here $K/\mathbb Q$ is finite Galois and $\chi$ is nontrivial irreducible. The coefficients $a(n)$ in §§24–28 come from inverse local determinants. The coefficients in §§29–30 are traces of Frobenius powers in logarithmic derivatives. Passing from one to the other requires Euler-factor arithmetic, including the inertia invariants.

### §24, p. 76. A criterion along one sequence

Write $L(s,\chi)=P(s)/B(s)$ by Brauer induction with entire numerator and denominator after removing poles at one. Let $b>0$ be the sum of the denominator Hecke field degrees. Theorem 24.1 takes $T=\log X$, $1\le V\le T$ and

$$
H=e^{C_0+V} S^b,\qquad Y=XH,\qquad N=\lceil Y(\log Y)^2\rceil .
$$

Here $S=T$ unconditionally and $S=(\log T)\log\log T$ under the line hypothesis for $\zeta_K$. Equation (27) is the sum in §9. Entireness is equivalent to $E_\chi(X,Y,N)=o(V)$ along some unbounded sequence of integers $X$. A pole at $\rho=\beta+i\gamma$, $\beta\ge1/2$, of order $r$ forces $\gg X^{2\beta-1}T^{2r-2}V$ for **all** large $X$. This is a cofinal test for poles. A zero of an entire function does not trigger that lower bound.

### §§25–26. Why the interval works

**§25, pp. 77–78.** For $Z(v)=e^{-v/2}\sum a(n)e^{-n/e^v}$, Lemma 25.1 bounds $\log^+|Z(v)|$ on the line hypothesis by $O(\log(3+v)\log\log(10+v))$. Cyclic restriction first transfers divisor control to the Hecke factors. Lemma 25.2 multiplies by a smoothed $B(s)/(s-\rho)^{\mathrm{ord}_\rho B}$. This cancels competing poles while leaving the chosen one. Convolution yields $e^{(\rho-1/2)t}Q_D(t)+O_\rho(e^{-t/4})$, with limiting polynomial of exact degree $r-1$. The kernels have bounded $L^1$ norm, but their positive tail costs an extra $\exp(bD\log D)$ from the gamma factors. A finite interpolation at known nodes does not automatically cancel this entire competing divisor.

**§26, p. 79.** The inner interval sacrifices $b\log D$ more on the left than on the right to absorb that cost. The remaining length is at least $V$. Young’s inequality transfers the isolated signal to the original integral. Truncating at $N$ costs $O(Y^4e^{-N/(2Y)}/X)$, smaller than every inverse power of $X$. This gives an explicit model for a finite-grid error budget. In the entire case a shift to $1/4$ gives decay directly.

### §27, pp. 80–86. Reducing the denominator degree

For the rational cone $\mathcal M$ generated by inductions of linear characters, minimize $D(1)$ with $D,D+\chi\in\mathcal M$. If the minimum $b_*(\chi)$ is zero, a positive power of $L$ is a product of entire nontrivial Hecke functions. Otherwise Theorem 27.1 uses $b_*$ in §24 **with the original coefficients**. After clearing denominators by $k$, Lemma 27.2 chooses every $k$th zero in each ordered list. The selected multiplicity dominates $\lfloor\mathrm{ord}_\alpha B/k\rfloor$, and bounded discrepancy controls the Hadamard product on $\Re s=1/2\pm D$ to logarithmic error $O(\log^2(3+|s|))$. This avoids taking a multivalued root.

Proposition 27.3 allows $H=ce^VT^b$ for any fixed $c>0$, improves the lower bound to the $Y$ scale for $\beta>1/2$, permits the shorter §24 choice when the rightmost pole is attained or $L$ is entire, and divides that shorter $S$ by $\log\log\log T$ under the line hypothesis. The last improvement uses the local count (31). The catalogue calculation on pp. 85–86 distinguishes rational optima from integer order constraints. Liu reports $122/3$ through order 383 and $566/5$ through 2000 **with twenty orders excluded** in the latter range. These are denominator statistics. The cone and its dual could be computed from an actual character table. A twelve-row orthogonality check by itself does not certify those constraints.

### §28, pp. 86–89. Fixed ratio and the missing endpoint

Theorem 28.1 permits any fixed $Y/X=H>1$ to detect a pole $\rho$ as above if, for some $0<\alpha<\beta$, the sum of pole multiplicities weighted by $(1+|\Im w|)^{-1}$ over $\Re w>\alpha$ converges. Two-point annihilators for the high poles fit into a short total support, leaving finitely many low poles to remove. Lemma 28.2 derives the needed Hecke zero summability for $\alpha>\max(1/2,1-1/d)$ by a mean-square estimate and a truncated reciprocal. Thus denominator factors of individual degrees at most $d$ suffice for $\beta>\max(1/2,1-1/d)$. Even the degree-one denominator example cannot justify summability on the line. Finite removal on a grid leaves exactly this tail question.

### §29, pp. 89–91. Reading one signed order

Under the line hypothesis, Proposition 29.1 takes $w$ smooth, nonnegative, supported inside $(0,1)$ with integral one, $c_\chi(p,j)=\mathrm{tr}(\mathrm{Frob}_p^j\mid V_\chi^{I_p})$, and $n_\gamma=\mathrm{ord}_{1/2+i\gamma}L(s,\chi)$. For fixed $\gamma$,

$$
\frac1R\sum_{p,j\ge1}\frac{c_\chi(p,j)\log p}{p^{j(1/2+i\gamma)}}
w\left(\frac{j\log p-T}{R}\right)
=-n_\gamma+O_{A,\chi,\gamma,w}(R^{-A}+e^{-T/4}).
$$

Here and below the prime index ranges over primes. A real-part liminf below one along a sequence $T,R\to\infty$ at each multiple zero of $\zeta_K$ rules out poles. The cyclic restriction bound forces any simple zero to have a single positive order. With only first powers the limit changes to $-n_\gamma-\mathbf1_{\gamma=0}\nu_\chi/2$, where $\nu_\chi=|G|^{-1}\sum_g\chi(g^2)$. Thus discarding squares changes a central reading, even when higher powers disappear. The fixed-frequency error does not provide uniformity over a growing grid.

## §30, pp. 91–99. Which norm sees what?

Liu now changes the test. Take the autocorrelation $w$ of $f(x)=e^{-x}\mathbf1_{[0,1/2]}(x)$ and $W(z)=\int w(x)e^{zx}\,dx$. In particular

$$
\phi(\lambda)=W(i\lambda)=
\frac{1+e^{-1}-2e^{-1/2}\cos(\lambda/2)}{1+\lambda^2}>0.
$$

For $d_\psi=\langle\psi,1\rangle$, equations (34)–(35) use

$$
F_\psi(t)=d_\psi e^{t/2}W(1/2)-
\sum_{p,j\ge1}c_\psi(p,j)(\log p)p^{-j/2}w(j\log p-t),\qquad
A_\psi(T)=\frac1m[F_\psi(T+(a-b)u)]_{0\le a,b<m}.
$$

Here $m$ is matrix size. Require $u\to0$, $mu\to\infty$, $T-mu\to\infty$. On the line the leading expansion is $\sum_\lambda n_\psi(\lambda)\phi(\lambda)e^{i\lambda t}$ with error $O_\psi(e^{-t/4})$. Distinct fixed frequencies give asymptotically orthogonal normalized vectors. Absolute summability permits a finite truncation first, then restoration of the tail.

### Theorems 30.1–30.2, pp. 91–93. Conditional tests

Write $R_G$ for the regular representation, $h_\lambda=\mathrm{ord}_{1/2+i\lambda}\zeta_K$ and $n_\lambda=n_\chi(\lambda)$. Assuming the line for $\zeta_K$, Theorem 30.1 takes least eigenvalues of the **Hermitian parts** of two products.

| Product | Limit of least eigenvalue |
|---|---|
| $A_\chi(T)A_{R_G}(T)^*$ | $\inf_\lambda n_\lambda h_\lambda\phi(\lambda)^2$ |
| $A_\chi(T)^2 A_\chi(2T)^*$ | $\inf_\lambda n_\lambda^3\phi(\lambda)^3$ |

The phases cancel at the same frequency. A pole gives a negative limit in either test. This does not prove a finite matrix is positive semidefinite.

Theorem 30.2 instead gets the single-interval limit

$$
\lim\|A_\chi(T)\|_{\rm tr}=C_\chi+2\sum_{n_\lambda<0}|n_\lambda|\phi(\lambda).
$$

The trace norm sums singular values. The explicit conductor and gamma constant $C_\chi$ on p. 92 equals the signed spectral sum because the support radius is below $\log 2$. The contour remainder needs trace-norm control, supplied by integrating rank-one matrices. A factorization $A_\chi=BC^*$ of cost $\|B\|_{\rm HS}^2+\|C\|_{\rm HS}^2\le2C_\chi+o(1)$ along one sequence suffices. Singular value decomposition gives the optimal cost $2\|A_\chi\|_{\rm tr}$. This is a precise arithmetic upper bound to seek. Ordinary matrix factorization allows arbitrary complex factors, with no four-site visibility or integer-height constraints.

### Theorems 30.3–30.4, pp. 94–96. Removing the line hypothesis

Average the Frobenius operator over inertia and conjugation on $\mathbb C[G]\ominus\mathbb C1$. The scalar on the $\chi$ component is $c_\chi(p,j)/\chi(1)$, repeated $\chi(1)^2$ times. Thus $\|A\|_{\rm tr}=\sum_{\chi\ne1}\chi(1)\|A_\chi\|_{\rm tr}$, and $C^0=\sum_{\chi\ne1}\chi(1)C_\chi$ uses the discriminant and archimedean multiplicities.

Theorem 30.3 equates $\limsup_{T\to\infty}\|A(T)\|_{\rm tr}\le C^0$ for **all large real centers** to entireness and line location of strip zeros for every nontrivial irreducible. Boundedness controls the diagonal trace $F_\chi(T)$, so the Laplace transform excludes off-line divisors. The exact constant then excludes negative orders on the line. With the line given, liminf suffices. The trivial summand is absent. In particular this test alone makes no assertion about zeros of $\zeta_{\mathbb Q}$.

Theorem 30.4 for $G\ne1$ permits liminf without a zero hypothesis at a prescribed length. Let $d_G$ be the least subgroup index cutoff whose inductions from nontrivial linear characters span the nontrivial irreducibles. Take $L_T=\tfrac12d_G\log T+C$, $u=e^{-T}$, $m=\lceil L_T/u\rceil$, with sufficiently large fixed $C$. Integer centers suffice. Trace duality against shifts controls interior samples by (38). Interpolation and the §25 isolation argument exclude off-line Hecke zeros. Spanning transfers this to the Artin divisors before using the sharp constant.

### Corollaries 30.5–30.6 and Proposition 30.7, pp. 97–99. Smaller arrays

Corollary 30.5 convolves $w$ with $2P$ uniform probabilities on $[-1/(16P),1/(16P)]$, $P=\lceil T\rceil$. With $u=1/(512P)$ the matrix size is $O_K(T\log T)$. High-order interpolation controls the gaps. This reduces matrix size while the prime powers still reach exponential scale.

Corollary 30.6 allows the sum of absolute values of the normalized discrete Fourier transform of $(1-|j|/m)F_\chi(T+ju)$, $|j|<m$, padded to $M\ge2m-1$. Inversion bounds each tapered sample, trace duality gives the upper comparison, and disjoint limiting Fejér peaks recover the same spectral mass. An FFT evaluates this finite statistic. Proposition 30.7 can reduce $d_G$ via a real cone test. A functional nonnegative on all linear inductions $R$ and vanishing on $R-\langle R,1\rangle1$ at indices up to $d$ must vanish on every nontrivial irreducible. The off-line order functional is the application. Checking this algebraic implication shortens the required window, leaving the bound on the window open.

## The relative matrix for the two turns

Here is my deduction from Liu’s (34) and the [twelve cylinder readings](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/README.md). I keep Liu’s variable at the usual Dedekind scale. If the Super Zeta coordinate is $s$, the ordinary argument is $2s$ and the critical real part in $s$ is $1/4$.

First take $\psi=R_G$ in (34), and abbreviate $F_{R_G}=F_K$. For $\Re z>1/2$ integrate term by term. Since $j\log p\ge\log2>1/2$, no prime term loses support at $t=0$. Thus

$$
\int_0^\infty F_K(t)e^{-zt}\,dt
=\frac{W(1/2)}{z-1/2}
+W(z)\frac{\zeta'_K}{\zeta_K}(1/2+z).
$$

The main term cancels the pole at $z=1/2$. The transform $W$ is the product of the transforms of $f$ at $z$ and $-z$, with no zeros in $|\Re z|<1$. If $|F_K(t)|\ll_\epsilon e^{\epsilon t}$ for every $\epsilon>0$ and all sufficiently large real $t$, then the left side is holomorphic for $\Re z>0$. A right-half strip zero would give a pole there. Reflection supplies the other half. Conversely (35) for the regular representation gives $F_K(t)=O_K(1)$ on the line hypothesis. This scalar test uses the ordinary trace $\mathrm{tr}\,A_{R_G}(T)=F_K(T)$. Unlike the augmentation test it includes the rational factor. It tests the field’s zeros and does not separate individual Artin poles.

Now use the cylinder field $K$ of degree 24 over $\mathbb Q$, with Galois base $B$ of degree eight and kernel $H=\mathrm{Gal}(K/B)$ of order three. At an unramified prime with Frobenius $g$, the regular coefficients for $K$ and $B$ are $24\mathbf1_{g^j=1}$ and $8\mathbf1_{g^j\in H}$. Subtracting **three** base readings therefore gives

$$
F_K(t)-3F_B(t)=
-2e^{t/2}W(1/2)
+24\sum_{p\ {\rm unram.},\,j\ge1}
\mathbf1_{g^j\in H\setminus\{1\}}(\log p)p^{-j/2}w(j\log p-t)
+E_{\rm ram}(t).
$$

The omitted ramified coefficients are those of (34) with inertia for the same difference. Each fixed bad prime contributes only boundedly many powers on this support, so $E_{\rm ram}(t)=O_K(e^{-t/2})$. The identity holds entrywise on every translate before taking a norm. The indicator is the residue-one turn class **after powering**. In terms of the row $M_i$ and a powered class row $M_a$, it is $(2/24)\langle M_i,M_a\rangle$ for the turn row $i$. Either specified direction gets half this conjugacy-averaged weight. A turn cubed contributes zero. A calculation using the original class for every $j$ would already fail there.

The transformed logarithmic derivative now has order coefficient $\mathrm{ord}_\rho\zeta_K-3\mathrm{ord}_\rho\zeta_B$. Dividing by $48$ gives the normalized directional order in the [field comparison](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md). This comparison is for the order before the smoothing factor $W(\rho-1/2)$. For the logarithmic derivative in $s$ one uses $2(\zeta'/\zeta)(2s)$ to preserve the residue. If $B$ is already clear to the right, the subexponential absolute bound on **this difference** suffices for $K$ by the same transform argument. Without that base input, common orders can cancel. More generally for a Galois base with relative degree $d$, replace $3$ by $d$ and $24$ by $[K:\mathbb Q]$ in the coefficient calculation, and the main term becomes $(1-d)e^{t/2}W(1/2)$. This gives a sum over the nonidentity kernel, without assuming equal weights on different conjugacy classes. One field pair cannot settle the all-field problem.

## What an independent argument would still have to pay for

The [finite grid and crossing discussion](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md) separates three tasks. The spire decoder recovers an arithmetic label supplied to its encoder. Dual rows give matrix units and the exact equality tensor. The crossing argument concerns uniformly accurate approximation on every input, with prescribed internal widths, exponential integer heights and simultaneous real and modular errors. No rank-one Fourier expansion above supplies that cost lower bound.

There are consequently two separable research questions. To bypass the crossing for the field conclusion, prove the displayed relative estimate directly from the prime data with the base and tower hypotheses in place, or prove the one-sided §12.3 bound field by field. To replace the crossing itself, control the cost of approximating many equality tests in the stipulated four-site model. A small trace norm of Liu’s translate matrix would concern the first question. Even an exact computation at a finite collection of centers would leave the required limiting estimate unproved.
