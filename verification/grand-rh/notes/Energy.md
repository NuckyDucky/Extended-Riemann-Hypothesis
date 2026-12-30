# One running sum for an automorphic L-function

[All symmetric powers](Tower.md) · [Numerical check](../checks/delta/EnergyTest.json) · [Finite identity in Lean](../Energy.lean) · [Prime ideals](PrimeTransfer.md)

## The arithmetic test in the Δ example

I can combine the two cubic sign words into a single real coefficient. I can then keep the intermediate sums instead of keeping only the last answer. The final test involves one nonnegative number at each integer scale. There is no frequency grid in the arithmetic definition.

Take $w_N$ to be the probability density of the sum of N independent uniform variables on $[1/2,3/2]$. Equivalently, for $N\ge2$,

$$
 w_N(y)=\frac{1}{(N-1)!}\sum_{j=0}^N(-1)^j{N\choose j}
                     (y-N/2-j)_+^{N-1}.
$$

It vanishes outside $[N/2,3N/2]$. Put

$$
 A_N(j)=\sum_{p\le j}\frac{\tau(p)\tau(p^2)}{p^{16}}\log p\,w_N(\log p),
 \qquad
 E_N=\sum_{j\ge1}\left(\frac1{j^2}-\frac1{(j+1)^2}\right)|A_N(j)|^2.
                                                               \tag{1}
$$

This is a finite computation. After any $J\ge e^{3N/2}$ replace the sum from j=J onwards by $|A_N(J)|^2/J^2$. Between successive contributing primes the prefix is constant, so the weights telescope there too.

**The exact question.** Are there arbitrarily large N with $E_N\le1$? This is equivalent to joint RH for the two unitary functions $L(s,\Delta)$ and $L(s,\mathrm{Sym}^3\Delta)$. Every fixed positive threshold works. Under joint RH, $E_N\to0$. If a zero of either function is off the line, $E_N$ grows exponentially at every sufficiently large scale. The derivation below also identifies its precise exponential rate and an additional test for multiplicities.

I have not proved the upper bound on an unbounded set of N.

## The general statement

I work in unitary normalization. Take a standard cuspidal L-function over a number field, or a fixed finite product, and group equal integer norms as in [Nested](Nested.md). I use the following hypotheses.

* Its logarithmic derivative has an absolutely convergent series $-L'/L(s)=\sum_{n\ge2} c(n)n^{-s}$ on a sufficiently far right line, and likewise for its dual.
* The completion $\Lambda(s)$ is entire of order one, with the conductor factor and finitely many $\Gamma_\mathbb R(s+\mu)$ factors, $\Re\mu>-1/2$. It satisfies $\Lambda(s)=\epsilon\overline{\Lambda(1-\bar s)}$, $|\epsilon|=1$, and its zeros lie in the closed unitary strip. Real coefficients are unnecessary.
* For a completion with finitely many poles, use the correction below and require order one after clearing those poles. The first case of interest is the completed zeta function with its two poles.

These are the standard analytic inputs for the normalized cuspidal class under discussion. I use the local factors as given, including at ramified places. The argument needs no full Ramanujan bound for the individual parameters. [Thorner, §3.1](https://arxiv.org/pdf/2404.06482#page=5) · [Brumley, Corollary 6](https://arxiv.org/pdf/math/0306052#page=14)

For any fixed $0<a<1$, now use independent uniforms on $[1-a,1+a]$ to define $w_N$. Their common transform is

$$
 H(z)=\frac{1}{2a}\int_{1-a}^{1+a} e^{zu}du=e^z\frac{\sinh(az)}{az},
 \qquad H(0)=1.
$$

The transform of $w_N$ is $H^N$. For the full prime-power version substitute $A_N(j)=\sum_{2\le n\le j}\sqrt n\,c(n)\,w_N(\log n)$ in (1). Write
$b=\sup_{\rho}\big(\Re\rho-1/2\big)$ over nontrivial zeros. By reflection this is also the supremum of their absolute displacements. Assume a nonempty zero set.

**Growth and multiplicity formulas.** For this energy,

$$
 \boxed{\displaystyle
  \lim_{N\to\infty}\frac{\log(1+\sqrt{E_N})}{N}
         = \log H(b).}                                                    \tag{2}
$$

Under RH for this L-function, group the zeros at each distinct ordinate $\gamma$ with multiplicity $m_\gamma$. Then

$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\sqrt N\,E_N=
      \frac{\sqrt{3/\pi}}{a}\sum_{\gamma}
                 \frac{m_\gamma^2}{1+\gamma^2}.}                          \tag{3}
$$

For (1) specifically, take $a=1/2$ and replace $m_0^2$ in (3) by $(m_0-1)^2$, taking $m_0$ to be the central order of the product. Formula (2) is unchanged.

## From running sums to a positive integral

Use a compactly supported complex measure

$$
 d\nu_N(y)=w_N(y)\left(\sum_{n\ge2}\frac{c(n)}{\sqrt n}\,\delta_{\log n}(dy)
 -\sum_{\beta\ {\rm pole}} r_\beta e^{(\beta-1/2)y}dy\right),
$$

where $r_\beta$ denotes positive pole order of the meromorphic completion before clearing poles. The second sum is absent for an entire completion. Set $D_N(t)=\int e^{-ity}\,d\nu_N(y)$. For this paragraph write $\|\cdot\|_C$ for the square-integral norm with probability density $dt/(\pi(1+t^2))$. The elementary Fourier integral for this density equals $e^{-|h|}$, as follows by residues at $i,-i$. Hence

$$
 \begin{aligned}
 \|D_N\|_C^2
 &=\iint e^{-|y-z|}d\nu_N(y)\,d\bar\nu_N(z)\\
 &=2\int_\mathbb R e^{-2s}\left|\int_{y\le s}e^y d\nu_N(y)\right|^2ds.
 \end{aligned}                                                           \tag{4}
$$

The last identity follows by integrating in s from $\max(y,z)$ to infinity. Fubini is justified by finite total variation and compact support. For atoms alone the inner integral is precisely the prefix, and integrating from $\log j$ to $\log(j+1)$ proves (1). For poles define the energy by the corrected continuous expression (4). For the meromorphic zeta completion I subtract both poles in the exact formula. The pole at zero contributes at most $H(-1/2)^N$ in norm and can be omitted for the asymptotic results.

For an individual pair of indices the identity is

$$
 \frac{\sqrt{mn}}{\max(m,n)^2}
       =\frac{e^{-|\log(m/n)|}}{\sqrt{mn}} .
$$

[Energy.lean](../Energy.lean) checks the finite telescoping identity, terminal term and nonnegativity for real inputs. Apply it separately to real and imaginary components. The integral identities and asymptotic statements below are written proofs.

## Explicit formula with complex coefficients

Write a zero as $\rho=1/2+x+i\gamma$. For all sufficiently large N

$$
 D_N(t)=-\sum_\rho H(x+i(\gamma-t))^N
                   +O\big(e^{-cN}\log(3+|t|)\big),                        \tag{5}
$$

with $c>0$ depending on a and the archimedean factors. The error is exponentially small in the norm in (4).

Here are details for the contour and for the counts needed later. Center the Hadamard expansion at $1/2$ after taking out any central zero and clearing poles with a polynomial symmetric under the functional equation. The residual linear exponential has purely imaginary logarithmic derivative at the center. The real parts of the convergence terms $1/(\rho-1/2)$ cancel under $\rho\mapsto1-\bar\rho$. They are absolutely summable away from the center in real part, by order one and bounded real displacements. Thus on a fixed line far to the right

$$
 \Re(\Lambda'/\Lambda)(s)
  =\sum_\rho\Re(s-\rho)^{-1}-\sum_{\beta\ {\rm pole}} r_\beta\Re(s-\beta)^{-1}.
$$

The gamma and Euler terms on that line are $O(\log(3+|\Im s|))$. Positivity gives $O(\log(3+|T|))$ zeros, with multiplicity, in each unit interval at T. This reasoning uses the symmetric set of poles counted with order and works for nonreal coefficients.

Integrate $H(s-1/2-it)^N\Lambda'/\Lambda(s)$ from the far right to the reflected line. There are heights tending to either infinity at distance $\gg1/\log(3+|T|)$ from the ordinates, by the local count. Subtract the logarithmic derivative at the corresponding point on the right line in the Hadamard expansion. Nearby terms contribute $O(\log^2(3+|T|))$ and distant differences are bounded by summing inverse squares over unit intervals. The horizontal integrals vanish because H decays as an inverse power of height on each fixed vertical strip. Each residue contributes its multiplicity times the transform, with the opposite sign for a pole.

On the right, inversion against the finite L-function gives the negative of the atomic transform. On the reflected line use the logarithmic derivative of the contragredient. Its transformed coefficients would occur at $-\log n$, where $w_N=0$. The conductor term also vanishes by support. For the direct gamma integral I move to $1/2-\eta$ and for the reflected integral to $1/2+\eta$ in the dual variable, a distance $\eta>0$ across it, chosen smaller than every $1/2+\Re\mu$ for the corresponding completion. There is no gamma pole in this move. On the shifted line the transform in the relevant variable has real part $-\eta$ in its argument. Its Nth power is bounded by $H(-\eta)^{N-2}O((1+|u-t|)^{-2})$, with the reflected version using $u+t$. Since $H(-\eta)<1$, integration against the digamma growth gives the error in (5). Rearranging the residue identity gives the minus sign in front of the zeros and exactly the pole correction in (4).

## Exponential growth without a separation assumption

Since H is the transform of a positive density on a full interval, $|H(x+ir)|\le H(x)$, with equality only for $r=0$. Also H is strictly increasing on the real line. Uniformly for $|x|\le1/2$,

$$
                 |H(x+ir)|\ll_a(1+|r|)^{-1}.
$$

Leave two powers for summation and bound the others by $H(b)$. The local zero count now gives an upper bound $O(H(b)^{N-2}\log(3+|t|))$ for the sum in (5). This proves the upper rate in (2). If $b=0$ the matching lower rate follows from nonnegativity.

For $b>0$ choose $1<B<H(b)$. Some zero has $H(x)>B$, whether or not b is attained. Near its ordinate the largest modulus exceeds B. On a compact neighborhood only finitely many profiles $|H(x+i(\gamma-t))|$ can approach this level, by inverse-power decay. Their squares are real analytic. Distinct zeros have distinct profiles since each has a unique maximum at its own ordinate, and that maximum determines x. Thus the finitely many tie sets cannot cover an open interval.

Choose a smaller closed interval of positive length with one maximizing zero, counted with its full multiplicity. Its modulus exceeds B and every other modulus is smaller by a fixed ratio on the interval. The infinitely many other terms are uniformly negligible by leaving two powers for summation again. The modulus in (5) is therefore at least a positive constant times $B^N$ there for **every** sufficiently large N. The interval has fixed positive Cauchy measure. Take the square-integral norm and let $B\uparrow H(b)$. This proves the lower rate. No lower bound on spacings is used.

## What happens on the line

Assume RH. For one ordinate put $r=\gamma-t$. Its squared modulus is $|\mathop{\mathrm{sinc}}\nolimits(ar)|^{2N}$, where $\mathop{\mathrm{sinc}}\nolimits(s)=\sin s/s$. Near zero its logarithm is $-Na^2r^2/3+O(Nr^4)$. After $r=u/\sqrt N$, dominated convergence gives

$$
 \sqrt N\int_\mathbb R\frac{|\mathop{\mathrm{sinc}}\nolimits(a(\gamma-t))|^{2N}}{\pi(1+t^2)}dt
       \longrightarrow \frac{\sqrt{3/\pi}}{a(1+\gamma^2)}.
$$

Indeed a small fixed neighborhood admits a Gaussian majorant in u. Outside it the modulus is uniformly below one, with polynomial decay at infinity. For any two distinct fixed ordinates the product of their moduli has supremum strictly below one. All cross terms within a finite list of distinct ordinates therefore disappear. At the same ordinate the terms agree exactly, producing $m_\gamma^2$.

To pass to all zeros, apply Cauchy–Schwarz over the list with repetitions to the tail beyond T. The sum of $(1+|\gamma-t|)^{-2}$ is $O(\log(3+|t|))$. Use

$$
 \frac{1+\gamma^2}{1+t^2}\le2(1+|\gamma-t|)^2,\qquad
 \log(3+|t|)\le\log(3+|\gamma|)+\log(1+|\gamma-t|).
$$

The scaled squared norm of the tail is at most

$$
 C_{a,L}\sum_{|\gamma|>T}\frac{m_\gamma\log(3+|\gamma|)}{1+\gamma^2},
$$

because $\int(1+|r|)^4\log(3+|r|)|\mathop{\mathrm{sinc}}\nolimits(ar)|^{2N}dr\ll_a N^{-1/2}$ by the same local Gaussian argument. The displayed series tends to zero by unit-interval counting. Use the triangle inequality on the scaled norm $N^{1/4}\|\cdot\|_C$ and then let T increase. This proves (3), including arbitrarily close distinct zeros.

## The central correction for the paired Δ primes

Write $L_j(s)=L(s,\mathop{\mathrm{Sym}}\nolimits^j\Delta)$ in unitary normalization. I use the automorphy and normalization in [Tower](Tower.md). Take $L=L_1L_3$ and use the unitary local roots $\alpha_p,\alpha_p^{-1}$. At the exponent m put $t=\alpha_p^m+\alpha_p^{-m}$. The standard and symmetric cube traces sum to the following polynomial. For the word notation I take $E_{--+}=3t+(t^3-2t)$ and $E_{+++}=t+2(t^3-2t)$. Thus

$$
 (E_{--+}+2E_{+++})/5=t^3-t=R_{p,m}.
$$

At $m=1$, $\sqrt p\,R_{p,1}=\tau(p)\tau(p^2)/p^{16}$. For $m=2$, writing $\chi_j(\alpha)=\sum_{k=0}^j\alpha^{j-2k}$ in this paragraph,

$$
 R_{p,2}=2(\chi_2(\alpha_p)-1)+\chi_6(\alpha_p)-\chi_4(\alpha_p).
$$

Thus $\Theta(X)=\sum_{p\le X}R_{p,2}\log p+2X=O(X e^{-c\sqrt{\log X}})$ by the fixed symmetric-power estimates and the ordinary prime number theorem. [Thorner, proposition 2.1](https://arxiv.org/pdf/2002.10450#page=4)

For the measure of the squares plus $w_N(y)dy$, the inner prefix in (4) equals

$$
        \int^{e^{s/2}} t\,w_N(2\log t)\,d\Theta(t).
$$

Let $[A,B]=[(1-a)N,(1+a)N]$. The density and its derivative have uniformly bounded supremum and integral norm, respectively, by convolving one bounded uniform density and using the total variation of a second. Partial summation bounds the prefix by $O(e^{\min(s,B)-c'\sqrt N})$ for $s\ge A$, and it vanishes below A. Formula (4) now bounds the squared error by $O((N+1)e^{-2c'\sqrt N})$. Powers $m\ge3$ are exponentially small in total variation by the absolute estimate in [Tower, removal of higher powers](Tower.md).

Removing the square term adds $H(-it)^N$ in (5) up to this small norm error. The coefficient at zero is therefore $1-m_0$, giving the stated change in (3). The added term has bounded norm, so it preserves the exponential rate. For higher rank I retain all prime powers unless I have a separate [transfer estimate](PrimeTransfer.md).

I only need parity at the center. The two real Weil summands of the symmetric cube have angular exponents 11 and 33, since cubing the weights $11,-11$ symmetrically gives $33,11,-11,-33$. The real epsilon factors are $i^{11+1}$ and $i^{33+1}$, with product $-1$. The finite factors are unramified. I use [Kim and Shahidi, Theorem 4.2](https://www.math.purdue.edu/~fshahidi/articles/Kim%20%26%20Shahidi%20%5B2000%2C%2018pp%5D---Holomorphy%20of%20Rankin%20triple%20L-functions%2C%20special%20values%20and%20root%20numbers%20for%20symmetric%20cube%20L-functions.pdf#page=15) for the local factors and the infinity factor in [Ricotta and Royer, §1.1](https://arxiv.org/pdf/math/0703760#page=3). Only the real place is used from the latter formula. The original form has sign $i^{12}=1$. Thus the product has odd central order, at least one. No simplicity assumption enters the energy formula.

## A sharper test for repeated or shared zeros

For an entire completion, on RH the real logarithmic derivative at $3/2$ is $\sum_\gamma m_\gamma/(1+\gamma^2)$. Thus for the Δ test (1) the reference value is

$$
 C_*=2\sqrt{3/\pi}
 \left(\Re\frac{\Lambda_1'}{\Lambda_1}(3/2)
       +\Re\frac{\Lambda_3'}{\Lambda_3}(3/2)-1\right).
$$

The following are equivalent.

* $\liminf \sqrt N\,E_N\le C_*$.
* Both functions satisfy RH, each has only simple nontrivial zeros, and they have no common zero.

Indeed an off-line zero gives exponential growth. Under joint RH I subtract $C_*$ from the limit and obtain

$$
2\sqrt{3/\pi}\left[(m_0-1)(m_0-2)+
\sum_{\gamma\ne0}\frac{m_\gamma(m_\gamma-1)}{1+\gamma^2}\right].
$$

The first summand is nonnegative for positive odd $m_0$, with equality exactly at one. The remaining multiplicities count zeros in the product, so equality excludes both repeated and shared zeros. I have not established this sharper upper bound.

[EnergyTest.py](../checks/delta/EnergyTest.py) evaluates the reference using split Mellin integrals and the early prefix sums using the direct prime table. [Recorded values](../checks/delta/EnergyTest.json) give $C_*\approx1.02817841559905$ and $\sqrt9 E_9\approx0.98752379365330$ at 58,718 contributing primes. The calculation at $N=4$ is about 2.83705. The Mellin calculation is numerical. Separately, [Dip.py](../checks/delta/Dip.py) uses the exact integer coefficients and [outward rounding](../checks/delta/README.md) to give [the enclosure](../checks/delta/Dip.json) $0.98752379356<3E_9<0.98752379375$. The reference is an asymptotic criterion. None of these finite values establishes that it is attained.
