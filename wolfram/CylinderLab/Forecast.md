# Predicting the signed cylinder beyond the training cutoff

There are two experiments. PLAN.md and frozen.sha256 fix the primary discrete forecast. The uniform bound below concerns a **subsequent continuous Gaussian observable** at width $1/5$. It does not apply to the unsmoothed jumps, the precommitted discrete smoothing at width $1/10$, or a rounded floating-point implementation. This is a mathematical derivation with finite Arb checks. It has not been Lean verified or independently peer-reviewed.

## What is being predicted?

Write $u=\log x$, $\ell=\log 2$, $Q=\sqrt{23}/(2\pi)$. Let $g_p$ be the cylinder move acting on the triangle plane, so its trace is $2,0,-1$ on fixed, swap, turn. Define
$$S(x)=-\sum_{x/2\le p<x,\ p\ne23}{\rm tr}(g_p)\log p,\qquad Y(u)=e^{-u/2}S(e^u).$$
The endpoint convention matters for the discrete check. Let $G_s$ be the centered density with standard deviation $s$ and
$$h_u(t)=\int_0^\ell e^{-v/2}G_s(t+v-u)\,dv.$$
Convolving $Y$ with $G_s$ replaces each prime by $-{\rm tr}(g_p)\log(p)h_u(\log p)/\sqrt p$. This smooths in log cutoff, before any sampling.

For $n=p^r$ define $b(n)=\log p\,{\rm tr}(g_p^r)$, with $b(23^r)=\log23$, and zero elsewhere. Let $P_s(u)$ sum $b(n)h_u(\log n)/\sqrt n$ over $n<2^{42}$ with $r\ge2$ or $p=23$. This correction requires only primes up to $2^{21}$, all inside training.

**Claim.** For $26\ell\le u\le38\ell$ and $s=1/5$, use the following predictor with the 42 decimal entries in frequencies.txt taken exactly. Put $\rho_j=1/2+i\gamma_j$.
$$
F_s(u)=P_s(u)+\ell e^{-u/2+s^2/8}+e^{-3u/2+9s^2/8}
+2\Re\sum_j e^{i\gamma_j u-s^2\gamma_j^2/2}\frac{1-2^{-\rho_j}}{\rho_j}.
$$
Then $|(G_s*Y)(u)-F_s(u)|<2\cdot10^{-9}$. Using the refined rational centers in refined.json reduces the bound to $10^{-12}$. The high-frequency estimate allows off-line zeros. These are finite-range bounds for the specified class factor.

## The analytic identity

Use the completed cubic class factor $C(z)=Q^z\Gamma(z)L(z)$, with the weight-one level-23 form normalized at $a_1=1$. The standard inputs are the [class-field and modular identification](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=9), the [project's folded theta calculation](../../verification/painted-disk-203/field_check_sextic_203.py), and the [explicit formula method](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_2015-16/04_Guinand_explicit_fml.pdf). The factor is entire of order one, real under conjugation, with $C(z)=C(1-z)$, and the absolutely convergent Euler product excludes zeros for $\Re z>1$. Reflection excludes $\Re z<0$.

For a Gaussian-smoothed box $h=h_u$, write $H(z)=\int_\mathbb R h(t)e^{(z-1/2)t}\,dt$. Integrate $H C'/C$ on the right and left of the strip and reflect the left side. The rapid Gaussian decay permits the usual limit on contours avoiding the zeros. Equivalently apply the explicit formula to the even part of $h$. The right-hand integral uses $C'/C=\log Q+\psi(z)-\sum b(n)n^{-z}$. Substituting the digamma integral gives
$$\sum_\rho H(\rho)=A(h)-\sum_n\frac{b(n)}{\sqrt n}[h(\log n)+h(-\log n)],$$
$$ A(h)=2(\log Q-\gamma_E)h(0)+
\int_0^\infty\frac{2h(0)e^{-t}-e^{-t/2}(h(t)+h(-t))}{1-e^{-t}}\,dt.$$
Thus the desired reading is the zero sum **minus** $A$, plus the power correction and the mirrored prime sum. Direct integration gives
$$H(z)=e^{(z-1/2)u+s^2(z-1/2)^2/2}\int_0^\ell e^{-zv}dv.$$
The finite spectrum and the positive sign of the power correction follow immediately.

## Finding the frequencies without a zero list

fit.py starts from packed prime addresses and local permutations below $2^{25}$, and uses the conductor and gamma factor. It never opens a zero bracket. For the search, replace $h$ by the Hann window $(1+\cos(\pi t/T))/2$ on $|t|\le T=25\ell$, times $\cos(\lambda t)$, and take zero outside. Apply the preceding explicit formula numerically, dividing by $T$. The response of each positive critical-line frequency is a pair of translates of
$$ K(a)=\operatorname{sinc}(z)+[\operatorname{sinc}(z-1)+\operatorname{sinc}(z+1)]/2,\quad z=Ta/\pi,$$
with normalized sinc. This follows by Fourier integration. The search assumes this template to propose candidates. It does not establish that the zeros lie on the line.

The mesh has 8192 intervals per doubling. Cubic interpolation deposits the impulses. The gamma integral uses the removable limit $-1/2$ after taking out its factor of two and a small exponential tail approximation. An FFT, successive template subtraction and joint least squares fit the frequencies. The search extends to 58 to buffer the edge at 50. initial.txt and all.txt retain the initial picks and full fit including that buffer. Six independently stored project brackets between 34 and 39 were compared after freezing. All six matched within $4\cdot10^{-10}$.

The discrete predictor in predict.py sets $s=0$ in the wave sum and uses the exact positive-time gamma kernel integral $x^{-1/2}\log((x-1)/(x/2-1))$. It adds the sharp power correction. No amplitudes, phase shifts or offsets were fit to future scores. The scrambled-phase control retains the same amplitudes. score.py reads first powers from independent cubic rows on a $1/128$-octave grid and computes scores using two adjacent prefix arrays. The primary smoothing uses only complete held-out windows. Overlapping observations are correlated. These are descriptive errors, with no independent-sample significance claim.

## Independent enclosure of the low part

certify.py evaluates the real folded theta completion on the line with 384-bit ball arithmetic. Its coefficients are half the difference of representation counts for $a^2+ab+6b^2$ and $2a^2+ab+3b^2$. Each count is bounded by $16n$ since each form dominates $(a^2+b^2)/2$. The first 136 terms and the geometric tail in the script give 42 disjoint opposite-sign brackets within $10^{-8}$ of the frozen frequencies. refine.py uses numerical steps to choose endpoints and re-evaluates their signs by intervals at radius $10^{-18}$, with the same multiplicity count.

count.py checks for omissions. On the horizontal half-edge from $2+50i$ to $1/2+50i$ use a power series at $5/4+50i$. On the disk of radius 5 the two folded integrands are bounded using $t^6$ and $\alpha=2\pi/\sqrt{23}>1$. Integration by parts gives $\int_1^\infty t^6 e^{-nt}dt\le1957 e^{-n}/n$. Thus a common bound 50000 suffices before scaling. DFT on radius $5/4$ with 112 nodes gives the first 69 coefficients including aliases. Cauchy bounds on the omitted tail and aliases, with $a=(1.25/5)^{112}$ and $r=.75/5$, give
$$10^{35}\cdot50000\left(a/(1-a)+r^{69}\right)/(1-r).$$
Direct ball uncertainties remain in the coefficients. On each accepted subarc the polynomial derivative bound times the width plus the analytic error is smaller than the modulus of the starting polynomial value. The entire true arc lies in a disk avoiding zero. The endpoint ratio selects its unwrapped change of argument. There were 278 such pieces.

The vertical phase at $2+50i$ uses the continuous log gamma, the conductor and the local factors at 2,3,5. The other Euler terms have absolute phase at most $2\log(8\pi^2/75)$ by absolute convergence. If the vertical change from height zero is $V$ and the horizontal change is $W$, reflection and conjugation give total winding $2(V+W)/\pi$ around $[-1,2]\times[-50,50]$ in real and imaginary coordinates. The enclosure lies in $(83.9325,84.0635)$, forcing 84. The sign intervals and their conjugates supply 84 distinct zeros already. Hence each is simple and there are no others in this rectangle. This concerns the class factor, which appears with multiplicity two in the sextic factorization. It is separate from the running full-closure check.

## Bounding everything that was left out

1. **Higher zeros.** For integer $j\ge50$ take $m=2(j+2)$. On the disk of radius $m$ about $1/2$ the fold is bounded by $32\sum n\int_1^\infty t^m e^{-nt}dt\le64m!$. The independently computed center exceeds .01. Jensen's inequality gives at most $\log(6400m!)/\log 2\le m^2$ zeros within radius $m/2$, covering both signs with $j\le|\Im\rho|<j+1$. The last inequality follows from $m!\le m^m$ and $m\ge104$. Since $0\le\Re\rho\le1$, each contribution is at most $\ell\,2^{19}\exp(s^2/8-j^2/50)$. The majorant series ratio is at most $(53/52)^2 e^{-101/50}$. Its sum is below $8.84\cdot10^{-13}$.
2. **Low frequency errors.** An error $\delta$ in a positive frequency costs at most $2\ell\delta(38\ell+50s^2)\exp(-s^2(\gamma-\delta)^2/2)$ for the pair, by differentiating the integral formula, with $\gamma$ the refined center and the error enlarged by the enclosure radius. The segment lies below height 50. bounds.py adds all 42 contributions.
3. **Archimedean terms.** On $t\ge1$ expand the denominator of $-A$. Integrating the first two positive kernels against $h$ over the whole real line gives exactly the two exponential terms in $F_s$. The remainder is at most $(3/2)e^{-5u/2+25s^2/8}/(1-e^{-1})$ by integrating the third exponential against $h$. Near zero keep the numerator combined. For $|t|\le1$, $|h|+|h'|<10^{-1300}$ by the Gaussian formula since $u-\ell-1>16$. The numerator vanishes at zero, so the mean-value theorem and $1-e^{-t}\ge t/2$ suffice. For $t\le1$, $h(t)\le 2e^{-(16+1-t)^2/(2s^2)}$, which also bounds the added negative tails and mirrored terms by direct integration. For the mirrored prime sum use $|b(n)|\le2\log n$ and $h(-\log n)\le 2 e^{-16^2/(2s^2)}n^{-400}$. In total these small effects are below $10^{-80}$.
4. **Power truncation.** On $B+j\le\log n<B+j+1$ with $B=42\ell$, $j\ge0$, bound the count by $e^{B+j+1}$ and $h$ by twice the Gaussian exponential at distance $B+j-38\ell$. The sum is at most twice the first majorant because the successive ratio is below $1/2$. This gives less than $3\cdot10^{-33}$.

bounds.log gives the outward-rounded totals. continuous.py checks the result numerically against a cubic interpolation grid of independent prime impulses and a Gaussian convolution. Its guard keeps the last measured prime more than 13 standard deviations beyond the last evaluated cutoff. The floating-point check is diagnostic and does not enter the inequality.
