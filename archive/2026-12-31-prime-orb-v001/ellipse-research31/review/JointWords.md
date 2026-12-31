# Joint products and ordered words for the two short form series

31 December 2026. Independent written review of [Joint](../long/Joint.md) and [JointWords](../long/JointWords.md). The Joint version I first checked had SHA-256 36bd9560bba46b601f630d71e0baaffb24b02fca7f8d68b57b3593960c471aba. No build or registry action was used.

**Verdict.** The upper estimate and the twisted total-variation lower estimate in Joint hold under the stated fixed-window assumptions. The final comparison of signed totals uses a separate cutoff hypothesis from [Stationary](../long/Stationary.md) and [Words](../long/Words.md). The direct estimate below establishes the same lower exponent for **each** sign without that hypothesis. I also obtain a full asymptotic, including the constant, for the absolute ordered words of JointWords.

## 1. Checking the joint product bound

I retain the notation of Joint. Thus $L=\log Z$, $h=\log H$, $H\asymp L^{2q}$ for fixed $q>1$, $(d,m)=(2,2)$ or $(5,1)$, and $D=(1-d^{1-s})^m$. Write $a_i$ for the original rows, $b_i$ for the tapered corrected coefficients and $\Delta$ for the difference of the logarithmic derivative coefficients. The switch is one through 1, zero from 2 onward and lies in $[0,1]$. The test $W$ is fixed, nonnegative and compactly supported inside $(0,1)$, and positive on an interval.

* In the upper bound, the error from the switch failing to commute with $D$ is supported between $H$ and $2d^mH$. Its $\ell^1_\sigma$ norm at $\sigma=1+\alpha$ is $O(H^{-\alpha})$ by the linear summatory mass bound. The full inverse costs $O(\alpha^{-m-1})$, and the part in which $D$ cancels costs $O(H^{-\alpha}\alpha^{-2})$. At $\alpha=(m+1)\log h/h$, the larger norm error is $O((\log h)^{-m-1})$, also when $m=1$. Taking the geometric inverse and multiplying by the differentiated coefficients gives $O(Z^{1+\alpha}\alpha^{-m-3})$. Its normalized upper exponent is $m+1$. The geometric argument uses the norm of the relative tail, not the norm of all nonconstant slots.
* Restriction to $S\cup P$ is multiplicative for Dirichlet convolution because its indicator is completely multiplicative. Marking $P$ by a variable counts prime multiplicity, not just distinct primes. Every marked slot is one single turn prime, since $p>H$. Logarithmic differentiation multiplies every coefficient of $\log B_i$ by $\log n$ with positive sign for $-B_i'/B_i$. The factor $1/r$ and the sign in Joint (2) are correct. All factorizations of a retained product use only this alphabet. The estimate therefore concerns the actual recombined coefficients.
* The prime estimates needed are the two positive-density consequences of [FixedK](../long/FixedK.md), namely the turn supply on a fixed interval with endpoints proportional to H and the split and turn reciprocal sums. One may alternatively insert a fixed-field prime theorem with an integrable logarithmic error. No prime theorem in shrinking intervals or uniformity in a high Fourier frequency is used here.
* With $0<\theta<1$, $Y=e^{h^\theta}$, $K>0$ fixed and $\sigma=1+K/h$, the norm of a discarded small-alphabet tail is $\ll h^C e^{-h^{1-\theta}}$. This follows by bounding its series at $1-1/\log Y$ before paying $H^{-(\sigma-1+1/\log Y)}$. The argument works for **both** choices of small-prime sign below. Multiplying the tail by the full inverse gives a relative error $O_{N,K,\theta}(h^{-N})$ for each fixed N, also at $\Re s\ge 1+K/(2h)$. Cauchy on circles of radius a sufficiently small fixed multiple of $1/h$ pays only powers of $h$ for derivatives. Multiplying this error by $r\asymp L/h$ would in general be invalid. The saddle is centered using the actual short denominator.
* For the twisted mass, each split inverse factor is $(1+p^{-s})^2$. At $d=5$ the corrected inverse is $(1-x^2)/(1-5x)$, at $d=2$ it is $(1-x)^2/(1-2x)^2$, with $x=d^{-s}$. Both have nonnegative coefficients, so their normalized moduli are at most one. At a small turn prime the signed-row inverse has modulus at most $1+p^{-\sigma}+p^{-2\sigma}$ for either twist. Its ratio to $(1+p^{-\sigma})^2$ loses $\exp(-p^{-\sigma}+O(p^{-2\sigma}))$. The total loss tends to zero by the diverging turn reciprocal sum. At d the ratio stays bounded for fixed K and the denominator correction is common. This proves the uniform signed-row separation even if that row has the larger numerator at d.

### The local estimate for a fixed number of marked primes

Use $R=2U/A_0$, $M=R(\sigma)>0$, $f(t)=R(\sigma+it)/M$, $\mu=-(\log R)'(\sigma)$ and $v=(\log R)''(\sigma)$. The $d$ correction supplies $mh/K+O_K(1)$ in the mean and $mh^2/K^2+O_K(1)$ in the variance. The marked prime band adds $h+O(1)$ in the mean and $O(1)$ in the variance. The split-prime logarithmic derivatives of orders $j=1,2,3$ are $O_j((\log Y)^j)$. These are lower order for fixed $\theta<1$. The actual analytic logarithm exists on a disk of radius $c/h$ by the relative estimate and by bounded phases after factoring out $e^{-hs}$ from $U$. Its third derivative is $O_K(h^3)$. This gives
\[
 \mu/h\longrightarrow1+m/K,\qquad v/h^2\longrightarrow m/K^2,\qquad
 f(t)=\exp(-i\mu t-vt^2/2+O_K(h^3|t|^3)).
\]
In particular $|f(t)|\le e^{-c'h^2t^2}$ in that disk on the real frequency axis. The short inverse can have negative coefficients, so the displayed expression is a local Fourier estimate. It does not assume a probability law for the finite quotient.

Take $r$ nearest $L/\mu$. On setting $t=y/\sqrt{rv}$ the residual linear term is $O_K(|y|/\sqrt r)$ and the cubic error is $O_K(|y|^3/\sqrt r)$. Gaussian domination applies to the exact integrand. Since $\log n=L+\log(n/Z)$, its Mellin test has **plus** derivative $L\widehat V+\widehat V'$. The subwindow $0\le V\le W$ has $\widehat V(1)>0$. This yields the positive leading term
\[
 {\cal B}=\frac{Z^\sigma M^r L\widehat V(1)}{r\sqrt{2\pi rv}}
\]
in absolute value after inclusion of the prefactor $1/r$ in Joint (2).

For $c/h\le|t|\le t_0$ the denominator at d gives a fixed gap for $t_0$ small depending on $K,c$. Until $H^{7/8}$ the integer arc count bounds the number in an arc of radius $\delta/h$ by $O_{t_0}(\delta H/h+1+|t|)$. The ratio $(1+H^{7/8})/(H/h)$ tends to zero. Choosing $\delta$ small compared with the prime-band lower constant gives a gap $\gg1/h^2$. The phase in the arc can be negated without changing the count. The small denominator error is absorbed into this gap **before** taking powers. The resulting factor $\exp(-c''r/h^2)$ beats $\sqrt{rv}$ since $r/h^2\asymp L/h^3$. At larger frequencies the bound $2^r$ suffices with the stated transform decay because $H^{7/12}\gg L^{7/6}$. In fact the global one-factor upper bound is $1+O_N(h^{-N})$. These checks are uniform in the real cutoff for each fixed $K,\theta$ and fixed intervals. No uniformity as $K\to\infty$ or $\theta\uparrow1$ is needed.

## 2. Both signs without transfer precision

Keep the restricted products, including exactly $r$ marked factors, and the same subwindow V. Let $T_-$ be their signed sum of $\epsilon(n)\Delta(n)V(n/Z)$ with the twist from Joint and $T_+$ the corresponding signed sum with $\epsilon$ identically one. The preceding calculation gives $|T_-|=(1+o(1)){\cal B}$. I claim $T_+=o({\cal B})$.

The only change in the main mass row of the uncut inverse is that the split-prime factors become $(1-p^{-s})^2$. For $|t|\le c/h$ we have $|t|\log Y=o(1)$, so at $x=p^{-\sigma}$,
\[
 \frac{|1-p^{-\sigma-it}|^2}{(1+x)^2}
 =1-\frac{2x(1+\cos(t\log p))}{(1+x)^2}\le e^{-c_0x}
\]
with an absolute $c_0>0$ eventually. Their product is $o(1)$ uniformly by the split-prime sum. The marked numerator and the d factor still satisfy their original bounds. Outside this central range every old upper bound still holds by $|1-p^{-s}|\le1+p^{-\sigma}$. The signed row was already negligible for either sign. This proves the claim using the same cutoff approximation and integration estimates as above.

The restricted positive and negative parts each have size at least $(|T_-|-|T_+|)/2$ because their sum dominates $|T_-|$ and their difference is $T_+$. Both are dominated by the corresponding full $V_\pm$. Therefore
\[
 \liminf_{Z\to\infty}\frac{\log(V_\pm/Z)}{L\log h/h}
 \ \ge\ \frac{m-1+\theta}{1+m/K}.
\]
Taking the supremum over fixed choices gives $m$. This proves the individual lower bounds for **all** $H\asymp L^{2q}$ under these window hypotheses. Under the stronger cutoff precision in Stationary and Words, the small global signed difference also implies each sign accounts asymptotically for one half of the full variation. The restricted argument alone does not assert this stronger global proportion.

## 3. A precise ordered-word asymptotic

With the simple inert correction from [Words](../long/Words.md) and the fixed test above, I obtain
\[
 {\cal U}(Z)\sim Z^\beta\int_0^\infty W(t)t^{\beta-1}\,dt,\qquad
 (1+5^{1-\beta})F_0(\beta)=2 .
 \tag{1}
\]
For the alphabet consisting only of slots 2 and 3, replace $\beta$ by $\beta_{23}$ from [JointWords](../long/JointWords.md). This is a statement about absolute individual word contributions before collecting equal products.

Let $w(n)=|a_0(n)-5a_0(n/5)|$ for $n\ge2$ and write $s(n)=|a_1(n)-5a_1(n/5)|$. The inert recurrence gives $s\le w$. The weights at $2,3,4,5$ are $2,2,3,5$. Their sum after tilting by $n^{-2}$ exceeds 1, so $\beta>2$ for the full alphabet. Put
\[
 P=\sum_{n\ge2} w(n)n^{-\beta}\delta_{\log n},
 \quad \nu=\int x\,dP(x),\quad
 \phi(x)=e^{-\beta x}W(e^{-x}),\quad
 U=\sum_{j\ge0}P^{*j}.
\]
Here $\delta_x$ denotes a unit point mass, $P$ is a probability measure and $U$ is a measure on log products. Its mean increment $\nu$ is finite and positive, since the mass series converges strictly to the left of $\beta$. The analogous definitions for the finite alphabet use its own root.

Temporarily replace $3N_+$ by the product of the mass weights and discard the switches. Dividing the resulting sum by $Z^\beta$ gives exactly
\[
 ((xP)*U*\phi)(L).
 \tag{2}
\]
Indeed $\log d/r$ becomes the log of the first slot by permutation symmetry of every fixed-length sum. There is no additional mean or $1/\beta$ in (2).

Here is a direct proof of the needed nonlattice renewal limit. All increments are $\ge\log2$. On each sample path an interval of length one contains at most $1+\lfloor1/\log2\rfloor$ partial sums. Taking expectations bounds the mass of U on each such interval. Thus $F=U*\phi$ is bounded and uniformly continuous, vanishes sufficiently far to the left and satisfies $F-P*F=\phi$. On any sequence tending to infinity a subsequence of translates converges uniformly on compact sets to a bounded continuous f, with $f=P*f$ by dominated convergence.

For distinct atoms $a,b$ of P the total variation distance between $P^{*j}$ and its translate by $a-b$ tends to zero. Conditional on the locations and values of draws outside $\{a,b\}$, the number of a's among the remaining k draws is binomial with fixed success probability in $(0,1)$. A unit shift of this binomial law has total variation distance equal to its largest mass by unimodality, which is $O((k+1)^{-1/2})$ by Stirling. Here k tends to infinity in probability, so averaging proves the claim. From $f=P^{*j}*f$ each difference $a-b$ is a period of f. Therefore $f=P*f$ also implies every atom is a period. Since $\log2/\log3$ is irrational, f is constant. Integrating $F-P*F=\phi$ through X gives
\[
 \int_{-\infty}^{X}\phi(t)\,dt
   =\int P(dy)\int_{X-y}^{X} F(t)\,dt.
\]
On the chosen subsequence the right side tends to $\nu f$ by boundedness and the finite mean. Every subsequential limit is the same, hence $F(X)\to(\int\phi)/\nu$. Applying $xP$ in (2) gives exactly $\int\phi=\int W(t)t^{\beta-1}dt$.

For the color correction, the difference between $3N_+$ and the product of mass weights has absolute value the product of the $s(n)$, by the two nontrivial Fourier evaluations of the color list. Its tilted slot measure has total mass strictly below one since $s(2)<w(2)$. With the first-slot factor included its renewal sum is a finite measure, whose convolution with $\phi$ tends to zero at infinity. This remains an upper bound with the switches inserted.

Finally the switch only changes words with some slot above H. For the mass contribution the loss divided by $Z^\beta$ is bounded by
\[
 O_W\left(\sum_{1\le r\le L/\log2}(L/r)r\,P((\log H,\infty))\right)
 =O_W(L^2 H^{1-\beta})=o(1)
\]
using the linear summatory bound for w and $H\gg L^2$. There is no loss for the finite alphabet once $H\ge3$. This proves (1). For the full alphabet the signed difference is $Z^{1+o(1)}$ as an upper bound by Joint, so the two signs of the original word contributions each give one half of (1) asymptotically.

## 4. Remaining scope and evidence

The fixed-support comparison in JointWords is valid when the support excludes 5. The full inverse on finitely many primes is then a finite product of local polynomials of bounded norm even as $\sigma\downarrow0$. Bounding the removed tail at $\sigma/2$ and charging $H^{-\sigma/2}$ works for $\sigma=C_J\log h/h$ with $C_J>4|J|+2$. This argument would fail for a support containing 5 because its extra geometric inverse has ratio $5^{1-\sigma}$.

I checked the guide and live profile, the Night local-limit lead, the first class-number discovery bridge and the written dependencies [Finite](../long/Finite.md), [Stationary](../long/Stationary.md), [FixedK](../long/FixedK.md), [Words](../long/Words.md) and [JointWords](../long/JointWords.md). The Night name hit was an idele-limit structure. The loaded bridge OrbWinding.Price.principal_root uses the discriminant field instance and a principal representation, yielding a root-existence result. Neither supplies the Fourier estimate or the renewal limit proved here. The proofs above are written arguments. The finite checks cited by JointWords cover the algebra of regrouping and a numerical illustration of the cancellation. They cannot certify the asymptotic estimates.

## 5. A larger lower bound by allowing cofactors

I obtain the stronger lower estimate
\[
 \boxed{\displaystyle
  \liminf_{Z\to\infty}\frac{\log(V_\pm/Z)}{L\log h/h}
        \ \ge\ m-1+\frac4\pi .}                                      \tag{3}
\]
This is a further written argument. It uses a fixed-modulus Vinogradov–Korobov zero-free region for the **mass row only**. I keep the elementary argument of §§1–2 separate because it avoids that input and gives an independent benchmark. I make no optimality claim.

### Choice of the two frequencies

Keep the hypotheses and notation of §1. Let $K>0$, $0<\theta<1$ be fixed and set
\[
 B=h^\theta,\quad R=B(\log h)^2,\quad \sigma=1+K/h,\quad
 \lambda=1/B,\quad l=\log 2,\quad \kappa=2/\pi .
\]
The small alphabet S again consists of d and all split primes from 7 to $e^B$. The marked alphabet P now consists of **all split primes** with $-l\le y_p=h-\log p\le R$. Choose a smooth function $\rho$ equal to 1 on $[-l,R-1]$, supported on $[-l-1,R]$, taking values in $[0,1]$, with derivatives bounded independently of h.

Let $\mathcal X(q)=\int_0^\infty\chi(x)x^{q-1}dx$ for $\Re q>0$. Since $q\mathcal X(q)=-\int\chi'(x)x^q dx$ is entire and equals 1 at zero, choose $\omega>0$ small enough that $\mathcal X(i\omega)\ne0$, $\omega\log d<\pi$, and $p^{i\omega}\ne1$ for every prime p. The last restriction excludes just countably many numbers.

Use the completely multiplicative weight $\epsilon$ specified by
\[
 \epsilon(d)=1,\qquad
 \epsilon(p)=\tau(\omega\log p),\quad
 \tau(x)=\frac{e^{ix}-1}{|e^{ix}-1|}\quad(p\in S,\ p\ne d),
 \qquad
 \epsilon(p)=\rho(y_p)e^{-w(y_p+l)},\quad w=\lambda+i\omega
 \quad (p\in P).
\]
It vanishes at other primes. Also use the comparison weight $|\epsilon|$, for which $\tau$ becomes 1 and $w=\lambda$. Both weights have modulus at most 1. The sign of the phase in the marked weight matters.

Write $G_i(s)=\sum_{n\in S^\infty}a_i(n)\epsilon(n)n^{-s}$ for the small Euler product, where $S^\infty$ contains 1 and all products over S. Use
\[
 A_i^*(s)=D(s)G_i(s),\qquad
 C_i(s;y)=\sum_{n\in S^\infty}c_i(n)\epsilon(n)n^{-s}\chi(ne^{-y}),
 \qquad A_i(s)=C_i(s;h).
\]
The cutoff estimates of §1 apply unchanged since the twists have modulus one on S. The factor D remains unchanged since $\epsilon(d)=1$. In particular $A_i/A_i^*=1+O_N(h^{-N})$ throughout $\Re s\ge 1+K/(2h)$ for each fixed N. The Euler bounds also give $\sum_{n\in S^\infty}|c_i(n)|n^{-\sigma}\ll B$ and $|A_i(s)^{-1}|\ll_K h^m B$ on the vertical line.

Every marked prime exceeds $\sqrt{2H}$ and is coprime to the small alphabet. Each slot can contain at most one, now with **any allowed small cofactor**. Marking as before gives the exact ratios
\[
 U_i(s)=\sum_{p\in P}a_i(p)\epsilon(p)p^{-s}C_i(s;y_p),\qquad
 R_i(s)=U_i(s)/A_i(s).
\]
The coefficient of the marking variable to power r in the log difference is $(-1)^{r+1}(R_0^r-R_1^r)/r$. This identity holds for either weight.

### Frequency estimates on S

Put $a=2/3$. In the prime number estimate of FixedK the two nonnegative weights $a_0(p)$ and $|a_1(p)|$ have respective leading constants 1 and a. Indeed $|a_1(p)|=(2a_0(p)+a_1(p))/3$ away from the ramified prime. For either weight $b(p)$, with corresponding constant $b_*$, we use
\[
 \sum_{p\in S\setminus\{d\}} b(p)p^{-1-iv}
 = b_*\log^+\!\min(B,1/|v|)+o(\log B),\qquad |v|\le h^C,                \tag{4}
\]
with $1/0=+\infty$, for each fixed C. This is a complex estimate. For bounded v the error is $O_C(1)$ on every fixed compact interval. To see uniformity up to a polynomial, discard $\log p\le B^\delta$ at cost $O(\delta\log B+1)$ for any fixed $\delta>0$. Partial summation against the FixedK estimate with a sufficiently large fixed log saving gives an error $o(1)$ on the rest. The integral there is $b_*\int_{B^\delta}^B e^{-ivx}dx/x$. Split at $1/|v|$ and integrate by parts above that point. Then let $\delta$ decrease to zero. For bounded v use partial summation from the fixed lower endpoint instead. Replacing $1$ by $\sigma$ in the exponent costs $O(B/h)$. Replacing it by $1+\lambda$ costs $O(1)$.

For the complex twist this gives
\[
 \begin{split}
 |G_0(\sigma)|&=B^{-\kappa+o(1)},\qquad |G_0(1+w)|=B^{\kappa+o(1)},\\
 |G_0(\sigma+it)^{-1}|&\le B^{\kappa/3+o(1)}
       \quad(t_0\le |t|\le h^C),\\
 |G_0(\sigma+it)^{-1}|&\le B^{o(1)}
       \quad(|t-\omega|\le t_0)
 \end{split}                                                        \tag{5}
\]
for small fixed $0<t_0<\omega/3$. In fact the Fourier coefficients of $\tau$, in the convention $\sum_k c_k e^{ikx}$, are $c_k=1/(\pi(k-1/2))$, by integrating $i e^{ix/2}$ on $(0,2\pi)$. Apply (4) to a fixed Fejér polynomial of $\tau$ and then increase its degree. For the error, the weighted arguments $\omega\log p$ become uniform modulo $2\pi$ by (4) on fixed modes and trigonometric approximation of continuous functions. The absolute error of the polynomial is bounded and Riemann integrable, and its mean tends to zero by the Fejér approximation away from the jump. This controls the error uniformly after multiplication by $p^{-it}$. In the log Euler product the powers beyond the first contribute $O(1)$. At most one mode has $|k\omega-t|<\omega/3$. At zero its coefficient is $-\kappa$, at $\omega$ it is $+\kappa$, and every other coefficient has modulus at most $\kappa/3$. These facts give (5). For the comparison weight, (4) gives $|G_0(1+\lambda)|\asymp B$ and $|G_0(\sigma+it)^{-1}|\le B^{o(1)}$ throughout $|t|\le h^C$.

For the central interval the following estimate avoids any loss $B^{o(1)}$ in a fixed gap:
\[
 |G_0(\sigma)/G_0(\sigma+it)|\ll (1+B|t|) \qquad (|t|\le t_0).          \tag{6}
\]
For $\log p\le 1/|t|$ use $|p^{-it}-1|\le |t|\log p$ in the logarithm, at total cost $O(1)$. On the remaining primes the real part of $\tau$ is nonpositive and $\Re(\tau-\tau p^{-it})\le1$, so their cost is at most $\log^+(B|t|)+O(1)$ by partial summation. For $|t|\ll1/h$ the ratio of the two products itself is $1+O(B|t|)$.

### The marked mass sum at all needed heights

For $s=\sigma+it$, $z=s-1$, $q=w-z$, the precise main term is
\[
 U_0(s)= e^{-wl-hz}\!
          \int_{-l}^{R}\rho(y)e^{-qy} C_0(s;y)\frac{dy}{h-y}
           +O_N(h^{-N}) \qquad (|t|\le H^{7/8}) .                    \tag{7}
\]
This holds also in $|s-\sigma|\le c/h$ for fixed small $c<K/2$. The height range in (7) is important. A partial summation paying $1+|t|$ against an ordinary prime number theorem would be insufficient.

I use [Khale, Theorem 1.1, equation (1.2)](https://arxiv.org/pdf/2210.06457#page=1) for the two Dirichlet characters modulo 23, principal and quadratic. The product $F_0=\zeta L(s,\chi_{-23})$ differs from their product by the local factor at 23. Together with nonvanishing on the 1-line from FixedK, this gives no zeros for $|\Im u|\le 3H^2$ and $\Re u\ge1-2\delta$, where
$\delta=c_1 h^{-2/3}(\log h)^{-1/3}$ for a sufficiently small fixed $c_1>0$. FixedK's local logarithmic derivative estimate then gives $F'_0/F_0(u)=O(h^3)$ on $\Re u\ge1-\delta$ up to height $2H^2$ away from the pole by at least $\delta$.

For each small cofactor n insert the smooth test
\[
 g_n(y)=\rho(y)e^{-w(y+l)}\chi(ne^{-y})/(h-y)
\]
on its support, extended by zero. Its derivatives of each fixed order are $O_j(h^{-1})$, uniformly in n. There is no change for $y<-l$ since $\chi(ne^{-y})=0$ there. Replace the prime sum for that n by
\[
 \sum_{k\ge1}\Lambda_0(k)k^{-s} g_n(h-\log k),
 \qquad -F'_0/F_0(u)=\sum_k\Lambda_0(k)k^{-u}.
\]
The higher powers cost $O(H^{-1/2+o(1)})$ by counting them up to $2H$ and using $k\ge He^{-R}$. The prime terms agree since $h-y_p=\log p$ and $a_0(p)=0$ on inert primes.

If $\widetilde g_n(v)=\int g_n(y)e^{-vy}dy$, Mellin inversion on $\Re v=1/h$ gives the integral of $(-F'_0/F_0)(s+v)e^{hv}\widetilde g_n(v)$ with measure $dv/(2\pi i)$. Truncate at $|\Im v|=H^2$ and move to $\Re v=1-\delta-\Re s$. Throughout this rectangle,
\[
 |e^{hv}\widetilde g_n(v)|
 \ll_j \frac{R+2}{h}(1+|\Im v|)^{-j}
  \max_{-l-1\le y\le R} e^{(h-y)\Re v}.
\]
This follows by integration by parts. The initial tails are negligible by absolute convergence and a polynomial bound in h. The horizontal segments are negligible by the displayed decay. On the new vertical line the exponential gain is at least $e^{\delta(h-R)}$ in the denominator and beats every power of h. The pole at $v=1-s$ contributes $e^{-hz}\widetilde g_n(-z)$. Summing over n costs $O(B)$ in absolute norm and gives (7).

Fix any target error $h^{-N}$. In (7) expand $1/(h-y)$ as $h^{-1}\sum_{j<J}(y/h)^j$ with sufficiently large fixed J depending on $N,\theta$. The error is $O((B R/h)(R/h)^J)$ up to a fixed constant, since $|C_0|\ll B$ and $\Re q\ge1/(2B)$. In the polynomial terms remove $\rho$ and integrate over the whole real line. The only changes are at $y\ge R-1$, negligible because $R/B=(\log h)^2$. Direct integration of each slot gives
\[
 U_0(s)=\frac{e^{-wl-hz}}h
       \sum_{j<J} h^{-j}(-\partial_q)^j
          [\mathcal X(q) A_0^*(s+q)]_{q=w-z}+O_N(h^{-N}),              \tag{8}
\]
where the derivatives hold s fixed. In particular the Euler product is now evaluated at the **fixed point** $s+q=1+w$.

Log derivatives of $G_0$ at $1+w$ of order $j\ge1$ cost $O_j(B^j)$ by partial summation, and D has the same bounds for its log derivatives there for either twist. The integral formula for $q\mathcal X(q)$ gives rapid decay of it and all its fixed derivatives up vertical strips. For any $A>0$, (8) therefore implies, with J taken large enough for the stated error,
\[
 |U_0(s)|\ll_{A,N} h^{-1}|A_0^*(1+w)|
     (1+|q|^{-1})(1+|\Im q|)^{-A}+O_N(h^{-N}).                       \tag{9}
\]
Here $|q|^{-1}\le 2B$ and the $j$th term costs at most a constant times $(B/h)^j$ relative to this majorant. For the complex twist on the central disk and for $|t|\le t_0$, reducing $t_0$ if necessary, we have the more precise expression
\[
 U_0(s)=\frac{e^{-wl-hz}}h A_0^*(1+w)
              \big(\mathcal X(q)+O(B/h)\big),                         \tag{10}
\]
with $\mathcal X(q)$ bounded away from zero. Thus
\[
 M_0=|R_0(\sigma)|=h^{m-1}B^{2\kappa+o(1)} .
\]

### Comparison and localization of the mass row

For $|\epsilon|$, $|A_0^*(1+\lambda)|\asymp B^{1-m}$. By (9), (4) and the bound on $D^{-1}$, the comparison ratio has size $O(h^{m-1}B^{2-m+o(1)})=o(M_0)$ for $|t|\le h^2$. For $h^2\le|t|\le H^{7/8}$ choose A and N large in (9) and use the elementary inverse bound. This gives $o(M_0)$ there for both twists.

For the complex twist on $t_0\le|t|\le h^2$ away from $|t-\omega|\le t_0$, (9) and (5) give $O(h^{m-1}B^{\kappa+\kappa/3+o(1)})=o(M_0)$. Near $\omega$, $D^{-1}$ is bounded, and we obtain $O(h^{-1}B^{1+\kappa+o(1)})=o(M_0)$. On $c/h\le |t|\le t_0$, use (6), (10) and $|D(\sigma)/D(\sigma+it)|\ll_K(1+h|t|)^{-m}$. The quotient by $M_0$ is bounded by $C_K(1+B|t|)/(1+h|t|)^m$, so there is a fixed gap for $|t|\ge C'/h$ with $C'$ sufficiently large. For $c\le |ht|\le C'$ it tends uniformly in modulus to $(1+(ht/K)^2)^{-m/2}$, also giving a fixed gap.

Inside the disk one must center at a slightly shifted height because the ratio is complex. Uniformly for bounded complex u with $|u|<K/2$, the analytic functions
\[
 R_0(\sigma+u/h)/R_0(\sigma) \longrightarrow e^{-u}(1+u/K)^{-m}.
\]
This follows from (10), the small-prime derivative estimate and the actual denominator approximation. Convergence holds with all derivatives on smaller disks. The limiting log modulus on $u=ix$ has a unique maximum at zero with strictly negative second derivative there. Thus for small fixed c and large h the exact log modulus on $|x|\le c$ has a unique interior maximum $x_h=o(1)$ and second derivative bounded above by a fixed negative constant. Set $s_h=\sigma+ix_h/h$. Then
\[
 M=|R_0(s_h)|\sim M_0,\quad
 \mu=-(\log R_0)'(s_h)\in\mathbb R,\qquad
 \mu/h\to1+m/K,\quad v=(\log R_0)''(s_h),\quad v/h^2\to m/K^2 .
\]
The reality follows by vertical stationarity. The complex second derivative is allowed. The exact logarithm has third derivative $O(h^3)$ on a smaller disk and there is Gaussian domination centered at $x_h$ on the central interval.

### Uniform control of the second row

The following estimate works for either twist **at all heights**. It uses (4) on polynomial frequency ranges. There is no prime cancellation assumption for the marked primes in this row.

Write $s=\sigma+it$ and $G=G_1$. Two bounds are useful:
\[
 |G(s)|^{\pm1}\le B^{a+o(1)},\qquad
 \left|\frac{G(s+iu)}{G(s)}\right|\le B^{4a/\pi+o(1)}
       \quad (|u|\le B^2).                                         \tag{11}
\]
The first is the absolute Euler bound. In the logarithm of the second the cost is at most
$\sum |a_1(p)|p^{-\sigma}|1-p^{-iu}|+O(1)$ on S. The Fourier series
\[
 |1-e^{ix}|=4/\pi-(8/\pi)\sum_{k\ge1}\cos(kx)/(4k^2-1)
\]
converges absolutely by its coefficients, obtained by integration. For any fixed initial segment the real sums in (4) are bounded below by $-o(\log B)$, uniformly in the required frequencies. The remaining tail has arbitrarily small absolute coefficient sum. This proves (11), which uses (4) up to polynomial frequencies in this step.

Here is a level-set estimate for $G$ on any unit interval I of the u axis:
\[
 \operatorname{meas}\{u\in I: |G(s+iu)|\ge B^b\}
 \le B^{-b/a+o(1)}\quad (0<b\le a).                                \tag{12}
\]
For fixed $0<r<b/a$, discard primes with $\log p\le B^r$ from the logarithm of the product. They cost at most $ar\log B+O(1)$. The remaining real sum must be at least $(b-ar)\log B-O(1)$. For any points $u_j$ spaced by at least $B^{-r}$ in I the vectors of phases $p^{-iu_j}$ in the remaining prime coordinates have squared norm $\le a\log B+O(1)$ for the weights $|a_1(p)|p^{-\sigma}$. Distinct inner products are $O(1)$, uniformly, by partial summation as in (4) on $[B^r,B]$ since $|u_j-u_k| B^r\ge1$. Each vector has real inner product at least $(b-ar)\log B-O(1)$ with the same vector of unit phases after conjugating as needed. This vector includes $\epsilon(p)$, $p^{-it}$ and the sign of $a_1(p)$. For J such points Cauchy's inequality after summing the vectors gives
\[
 J^2((b-ar)\log B-O(1))^2
     \le O(\log B)\big(O(J\log B)+O(J^2)\big).
\]
Thus $J=O_{b,r}(1)$. A maximal separated family covers the set by intervals of radius $B^{-r}$. Let r increase to $b/a$ to obtain (12).

Define the cutoff discrepancy of the cofactor
\[
 E(y)=C_1(s;y)-
 D(s)\sum_{n\in S^\infty}a_1(n)\epsilon(n)n^{-s}\chi(ne^{-y}).
\]
Its Fourier transform with convention $e^{-iuy}$ is
\[
 \widehat E(u)=\mathcal X(iu)[D(s+iu)-D(s)]G(s+iu).
\]
Indeed the difference of the two switches for each shifted slot is compact in y relative to $\log n$, so its transform follows first by an integral with positive real part and then by continuity. The apparent pole at $u=0$ cancels. The multiplier in front of $G$ is bounded by $O_A((1+|u|)^{-A})$ for every fixed A, uniformly in t. Absolute convergence and the same argument for the derivative justify the transform and Plancherel.

Put $|G(s)|^{-1}=B^x$, $-a-o(1)\le x\le a+o(1)$, and $c_x=\min(a,4a/\pi-x)$. The second bound of (11) caps $|G(s+iu)|$ by $B^{c_x+o(1)}$ up to $|u|\le B^2$. On each unit interval in this range (12) gives an integral of $|G|^2$ at most $B^{(2-1/a)c_x+o(1)}$, by partitioning $[0,a]$ into a fixed mesh for $\log^+|G|/\log B$ and then letting the mesh tend to zero. The bound is uniform in x because the mesh can be chosen independently of x. The tails beyond $B^2$ have the crude bound from (11). Plancherel with the rapid multiplier now yields
\[
 \|E\|_2+\|E'\|_2\ll B^{(1-1/(2a))c_x+o(1)}.                        \tag{13}
\]

On each unit interval of y in $[-l,R]$ the sum of $p^{-\sigma}$ for marked primes is $O(1/h)$ by the mass prime theorem. The cofactor term multiplied by D, after division by $A_1(s)$, thus contributes at most $O((R+1)B^{2a+o(1)}/h)$ to $|R_1(s)|$. For the contribution of E, use the supremum on each unit interval. The sum of their squares is $O(\|E\|_2^2+\|E'\|_2^2)$ by the fundamental theorem of calculus and Cauchy's inequality on each interval. Consequently
\[
 |R_1(s)|\ll h^{-1} B^{1+2a+o(1)}
     +h^{m-1} B^{1/2+x+(1-1/(2a))c_x+o(1)}.
\]
As $a=2/3$, the second exponent is increasing in x up to its maximal value
\[
 \tfrac12+a+\tfrac14(4a/\pi-a)=1+\frac{2}{3\pi}<\frac4\pi.
\]
The crude displayed first term would give exponent $2a=4/3>4/\pi$ at $m=1$ as $\theta$ approaches 1. The following additional estimate is therefore necessary.

In that first term replace the crude absolute bound by the estimate on the uncorrected cutoff
\[
 Q(y)=\sum_{n\in S^\infty}a_1(n)\epsilon(n)n^{-s}\chi(ne^{-y}).
\]
For $-l\le y\le R$ use Mellin inversion on $\Re v=1/(R+1)$,
\[
 Q(y)=\frac1{2\pi i}\int \mathcal X(v)e^{vy}G(s+v)\,dv.
\]
Uniformly for $|\Im v|\le B^2$ the bound $|G(s+v)/G(s)|\le B^{4a/\pi+o(1)}$ still holds since a real shift by $1/(R+1)$ changes the prime logarithm by $O(B/(R+1))$. The kernel has absolute integral $O(1+\log(R+1))$ on this line. Elsewhere its rapid decay absorbs the absolute Euler estimates. Therefore $\sup |Q(y)/G(s)|\le B^{4a/\pi+o(1)}$, so the first term improves to $h^{-1}B^{1+4a/\pi+o(1)}$. This proves $|R_1(s)|=o(M_0)$ uniformly for either twist.

### The resulting lower bound

Take $r$ nearest to $L/\mu$ and use the same fixed Gevrey subwindow V as in §1. On the central interval write $t=x_h/h+y/(h\sqrt r)$. Divide the integrand by the constant phase $e^{ix_hL/h}(R_0(s_h)/M)^r$. The linear phase has coefficient $(L-r\mu)/(h\sqrt r)=O(1/\sqrt r)$, the quadratic coefficient tends to $-m/(2K^2)$, and the third-order error is $O_K(|y|^3/\sqrt r)$ for fixed y. Gaussian domination and continuity of the Mellin test give a twisted sum of absolute size
\[
 (1+o(1))\frac{Z^\sigma M^r L\widehat V(1)}
                  {r h\sqrt{2\pi r m/K^2}} .                        \tag{14}
\]
The fixed gap and the bounds on the remaining ratios up to $H^{7/8}$ suffice by absolute integrability. Beyond $H^{7/8}$ even the trivial uniform polynomial in h bound for every one-factor ratio suffices, since $r\log h\ll L\log h/h=o(H^{7/12})$. The signed comparison test using $|\epsilon|$ is little-oh of (14).

Now $|T_\epsilon|$ is at most the sum of the two $|\epsilon|$-weighted sign parts, while $T_{|\epsilon|}$ equals their difference. Each original sign part dominates its respective weighted part. As $\log M=(m-1+2\kappa\theta+o(1))\log h$, the lower exponent for each sign is at least $(m-1+2\kappa\theta)/(1+m/K)$. Taking the supremum over the fixed constants proves (3).

**Provenance.** I consulted the loaded signed inverse and its history and equivalent search. The discovery bridge from EllipseInverse30.signed_inverse to E31.Double.two_fixed supplies primality of 178481 for a fixed two-turn divisibility criterion. That input is unrelated to the moving marked-prime integral. The structural Vinogradov hits concerned Pólya–Vinogradov, a different estimate. The Night Korobov search produced no preview. The auxiliary zero-free region used above is the specific external theorem cited at (7). This section uses no new Lean or registry result.

## 6. Matching upper bound by resolving the small primes first

In fact the lower constant in (3) is attained. For the same hypotheses and either sign I obtain
\[
 \boxed{\displaystyle
 \lim_{Z\to\infty}\frac{\log(V_\pm/Z)}{L\log h/h}
    =m-1+\frac4\pi .}                                                 \tag{15}
\]
The upper proof needs just the prime estimates of FixedK. I prove it separately for each row with $a=1$ on the mass row and $a=2/3$ on the signed row:
\[
 \sum_{n\le Z}|\ell_i(n)|
 \le Z\exp\left[\left(m-1+\frac{4a}{\pi}+o(1)\right)
                        \frac{L\log h}{h}\right].                      \tag{16}
\]
Thus the signed row is exponentially smaller on this scale. In proving (15) one may omit the entire second-row analysis in §5 and subtract the signed row at the end by (16).

### Small-prime variables and a frequency bound

Fix $\eta>0$ and put, for this section only,
\[
 B=h/(\log h)^2,\quad \alpha=(m-1+4a/\pi+\eta)\log h/h,
 \qquad \sigma=1+\alpha .
\]
Use the alphabet S of **all** primes through $e^B$ and let $\xi$ be completely multiplicative on it with arbitrary $|\xi(p)|\le1$. Let
\[
 G_T(s)=\prod_{\log p\le T}P_{ip}(\xi(p)p^{-s})^{-1},
 \quad G=G_B,\quad
 D_\xi(s)=(1-\xi(d)d^{1-s})^m,
\]
and for $y\in\mathbb R$ write
\[
 Q(y)=\sum_{n\in S^\infty} a_i(n)\xi(n)n^{-\sigma}\chi(ne^{-y}),
 \quad C(y)=\sum_{n\in S^\infty} c_i(n)\xi(n)n^{-\sigma}\chi(ne^{-y}),
 \quad E(y)=C(y)-D_\xi(\sigma)Q(y).
\]
All bounds below are uniform throughout the **closed polydisk** of the small-prime variables. In particular $|D_\xi(\sigma)|^{-1}\ll h^m$ and $|G(\sigma)|^{\pm1}\ll B^a$ by absolute Euler products. The formula for $G_T$ uses the Euler table also at the fixed exceptional primes.

For $1\le T\le B$ and $|u|\le h^2$,
\[
 \left|\frac{G_T(\sigma+iu)}{G(\sigma)}\right|
 \le h^{4a/\pi+o(1)} .                                                \tag{17}
\]
Indeed the logarithm is bounded by
\[
 \sum_{\log p\le T}\frac{|a_i(p)|}{p}|1-p^{-iu}|
    +\sum_{T<\log p\le B}\frac{|a_i(p)|}{p}+O(1).
\]
For the first sum the Fourier argument in (11) gives an upper bound
$(4a/\pi)\log T+o(\log h)$ uniformly in T. In (4) one can truncate the integral at any such T by discarding $\log p\le h^\delta$ and then letting $\delta\downarrow0$. More explicitly, the cosine sum on $h^\delta<\log p\le T$ is bounded below by $-O(1)$ for each of the finitely many harmonics used before taking the Fourier tail, by splitting the integral at the inverse frequency. On the discarded range the cost is $O(\delta\log h+1)$. The second sum is $a\log(B/T)+O(1)$, proving (17). The case of the finitely many primes below the start of the split alphabet makes only a bounded difference. The same bound holds at $\sigma+1/h+iu$ since the additional real shift changes the logarithm by $O(B/h)$.

Mellin inversion on $\Re v=1/h$ of $\mathcal X(v)e^{vy}G(\sigma+v)$ now gives
\[
 \sup_{y\le h}|Q(y)/G(\sigma)|\le h^{4a/\pi+o(1)}.                     \tag{18}
\]
The integral of the absolute kernel costs $O(\log h)$ up to $|u|\le h^2$ by the simple pole, and beyond this range its rapid decay absorbs the polynomial absolute Euler bound. For $y\ge0$ the tails of Q and C, measured from $G(\sigma)$ and $D_\xi(\sigma)G(\sigma)$ respectively, are each
\[
 \ll h^{C_0} e^{-y/B}.                                                \tag{19}
\]
Here and below the exponent $C_0$ can be increased by a fixed constant when dividing by either fixed-line product. This follows by Rankin shifting to $\sigma-1/B$ on S, with the shifted absolute products still polynomial by partial summation.

### A unit-interval bound for the switch discrepancy

The key extra estimate is
\[
 \sum_{j\in\mathbb Z}\ \sup_{j\le y\le j+1}
       |E(y)/G(\sigma)|\ \le\ h^{4a/\pi+o(1)} .                       \tag{20}
\]
Taking the supremum separately at every y by (18) would lose nearly a factor h.

In the Fourier convention of §5 the multiplier of the small product in E is
\[
 K(u)=\mathcal X(iu)\big(D_\xi(\sigma+iu)-D_\xi(\sigma)\big).
\]
Its inverse Fourier transform is the smooth compactly supported function
\[
 k(y)=\sum_{j=1}^m(-1)^j\binom mj(\xi(d)d^{1-\sigma})^j
          [\chi(d^j e^{-y})-\chi(e^{-y})].
\]
The support is contained in $[-l,m\log d]$ and all derivatives are uniformly bounded. Thus $K$ decays faster than every inverse power. In particular $E$ is the convolution of k with the measure placing weight $a_i(n)\xi(n)n^{-\sigma}$ at $\log n$ for each small product n.

Telescope $G_B$ into $G_{T_*}$ for some $2\le T_*<4$ and the increments $G_T-G_{T/2}$ along $T=B,B/2,B/4,\ldots$ with $T\ge4$. Each increment at $\sigma+iu$ is $G_{T/2}(\sigma+iu)(J_T(u)-1)$, where $J_T$ is the Euler product on $T/2<\log p\le T$. I claim
\[
 \int_I|J_T(u)-1|^2du\ll 1/T                                        \tag{21}
\]
for every unit interval I. The prime part of its logarithm,
$P_T(u)=\sum_{T/2<\log p\le T}a_i(p)\xi(p)p^{-\sigma-iu}$,
has total absolute coefficient mass $O(1)$ and mass $O(1/T)$ in each unit interval of $\log p$, by the prime number estimate. Majorize I by a translate of a fixed nonnegative smooth bump. Expanding the square of $P_T$ under that bump gives the upper bound
\[
 \ll\sum_{p,q}\frac{|a_i(p)a_i(q)|}{(pq)^\sigma}
                   (1+|\log p-\log q|)^{-2}\ll 1/T
\]
on the block, by summing the q intervals first. The higher prime powers in the log cost $O(e^{-T/2})$ uniformly by the sum over integers. Since the logarithm is bounded, $|e^z-1|\le |z|e^{|z|}$ proves (21).

Let $E_T$ be the inverse transform of $K(u)(G_T-G_{T/2})(\sigma+iu)$. By (17), (21) and Plancherel,
\[
 \frac{\|E_T\|_2+\|E_T'\|_2}{|G(\sigma)|}
          \le h^{4a/\pi+o(1)}T^{-1/2}.
\]
Indeed sum the unit intervals with the rapid multiplier, including a factor $|u|$ for the derivative. For $|u|>h^2$ polynomial absolute bounds suffice. For $G_{T_*}$ alone the same bound holds with $T^{-1/2}$ replaced by 1. On any unit interval the squared supremum is bounded by a constant times the integral of $|E_T|^2+|E_T'|^2$ there. By Cauchy's inequality the sum of the suprema up through $C_1 T\log h$ from the fixed lower endpoint $-l$, divided by $|G(\sigma)|$, is therefore at most $h^{4a/\pi+o(1)}$.

Beyond that point the convolution with k is bounded absolutely after a shift to $\sigma-1/T$. The shifted mass is $O(h^{C_2})$ uniformly on the truncated alphabet, by the same Euler bound as in (19). Because k is supported on a fixed interval, the unit supremum on $[j,j+1]$ divided by $|G(\sigma)|$ is at most $O(h^{C_2}e^{-j/T})$ after a fixed increase in $C_2$. Choose $C_1$ large so this tail sums to $O(h^{-2})$. The initial product is handled in the same way. Summing $O(\log h)$ increments proves (20).

### Invert on the remaining primes and recover coefficients

Let $\mathcal L$ be the integers supported on primes $>e^B$, including 1. For a coefficient table f define its image
\[
 \mathcal T_\xi f(b)=\sum_{n\in S^\infty} f(nb)\xi(n)n^{-\sigma},
 \qquad b\in\mathcal L.
\]
Use the Dirichlet convolution algebra on $\mathcal L$ with norm $\sum_b|g(b)|b^{-\sigma}$. The map preserves convolution on absolutely summable inputs by unique factorization. The images of $c_i$ and $b_i$ have entries
\[
 a_i(b)D_\xi(\sigma)G(\sigma),\qquad a_i(b)C(h-\log b)
\]
respectively, since d lies in S. The inverse of the first image is the local Euler inverse on $\mathcal L$ divided by $D_\xi(\sigma)G(\sigma)$.

Both the absolute large-prime series and its absolute inverse have norm $h^{o(1)}$ here. In fact $\sum_{p>e^B}a_0(p)p^{-\sigma}\ll 1+\log^+(1/(\alpha B))=O(\log\log h)$ by partial summation. We also have the uniform bounds
\[
 \sum_{\substack{b\in\mathcal L\\ \log b\le 2h}}
        \frac{|a_i(b)|}{b}\le h^{o(1)},\qquad
 \sup_{J}\sum_{\substack{1<b\in\mathcal L\\ \log b\in J}}
        \frac{|a_i(b)|}{b}\le h^{-1+o(1)},                             \tag{22}
\]
where J runs over unit intervals inside $[0,2h]$. For the first bound truncate the absolute Euler product at $e^{2h}$ and use $\log(2h/B)=O(\log\log h)$. For the second select a prime divisor p of b and put $b=pu$. The mass satisfies $a_0(pu)\le 2a_0(u)$ for split p. Inert powers require care since $a_0(p)=0$. For b with a split prime divisor, sum u by the first bound with the mass row and p in the forced unit log interval at cost $O(1/B)=h^{-1+o(1)}$ by the prime estimate. For the rest the nonzero products are squares of integers $>e^B$ supported on inert primes, of mass one and total reciprocal mass $O(e^{-B})$. The ramified prime is in S. This proves (22).

Consider the relative tail, obtained by multiplying $\mathcal T_\xi(c_i-b_i)$ by the convolution inverse of $\mathcal T_\xi c_i$. Its norm is bounded by $h^{o(1)}$ times
\[
 \sum_{b\in\mathcal L}\frac{|a_i(b)|}{b^\sigma}
      \left|1-\frac{C(h-\log b)}{D_\xi(\sigma)G(\sigma)}\right|.       \tag{23}
\]
Write $y=h-\log b$ and $Y_*=C_3B\log h$ with $C_3$ sufficiently large. For $y\ge Y_*$ the bound (19) contributes $O(h^{-2})$ after summation, increasing $C_3$ as needed. This includes $b=1$. For $y<-l$ the cutoff vanishes and the tail mass is
\[
 \ll e^{-\alpha h}h^{o(1)}
\]
by replacing $\alpha$ in the large-prime norm by $1/h$ and pulling out the excess decay at $\log b>h+l$. Indeed the new norm is still $h^{o(1)}$ by the same reciprocal estimate.

For $-l\le y\le Y_*$ the factor $b^{-\alpha}$ costs at most $e^{-\alpha h+O(1)}$ since $\alpha Y_*=O(1)$. The part involving $1-Q(y)/G(\sigma)$ contributes at most $e^{-\alpha h}h^{4a/\pi+o(1)}$ by (18) and the first bound in (22). The remaining part, involving $E(y)/(D_\xi(\sigma)G(\sigma))$, contributes at most
\[
 e^{-\alpha h}h^{m-1+4a/\pi+o(1)}
\]
by (20), the unit bound in (22) and the estimate on $D_\xi^{-1}$. Since $m\ge1$, the full relative tail norm is $O(h^{-\eta+o(1)}+h^{-2+o(1)})$. It tends uniformly to zero on the closed polydisk.

Consequently $\mathcal T_\xi b_i$ has a convolution inverse on $\mathcal L$ of polynomial norm in h. The image of the table $b_i(n)\log n$ also has polynomial norm by the ordinary absolute bound. Their product is a holomorphic function of the small variables on the open polydisk with uniformly polynomial norm up to its boundary. This follows either from the uniformly convergent geometric inverse or directly from the analytic inversion formula near each invertible element. Its Taylor coefficient at the monomial corresponding to $n\in S^\infty$ is the table
\[
  b\longmapsto n^{-\sigma}\ell_i(nb).
\]
To verify the identification, multiply the Taylor series by the image of $b_i$ and compare each monomial and each b. This is exactly the triangular convolution recurrence on nb, with constant coefficient $b_i(1)=1$. No global absolute convergence of the desired inverse at the new line has been assumed.

Cauchy's coefficient bound in these variables gives $\sum_{b\in\mathcal L}|\ell_i(nb)|(nb)^{-\sigma}\ll h^{C_4}$ for each fixed n, uniformly in n. It is enough to integrate on radii tending to one, take absolute values inside the integral, and sum in b. There are at most $(1+L/\log2)^{e^B}$ possible small products $n\le Z$ since each exponent is at most $L/\log2$. The logarithm of this count is $O(e^B\log L)=o(L\log h/h)$ because $B=o(h)$ and $h=2q\log L+O(1)$. Multiplying the coefficient bound by this count and $Z^\sigma$, then letting the fixed $\eta$ decrease to zero, proves (16).

Combining (16) with the marked-prime lower bound gives (15). This identifies the logarithmic growth of the two positive masses after recombination. It gives no power saving on their centered difference. The arguments in §§5–6 are written proofs and require independent checking before use as verified results.

## 7. Quantitative form and a simpler cofactor integral

For the mass row put $c=m-1+4/\pi$. The same arguments give
\[
 \begin{split}
 \frac hL\log(V_\pm/Z)&=c\log h+O(\log\log h),\\
 \frac hL\log(V_\pm/Z)&\ge
 c\log h-(m+4/\pi)\log\log h-O(1).
 \end{split}                                                         \tag{24}
\]
The second line is one-sided. I do not identify the secondary coefficient in the true asymptotic.

### Upper estimate

Keep the choices of §6 but set $\alpha=(c\log h+C_5\log\log h)/h$ on the mass row. In (17) the factor $h^{o(1)}$ can be taken as $(\log h)^{O(1)}$. Indeed the last Perron argument of FixedK gives a prime theorem error $O(x\exp(-c'\sqrt{\log x}))$ directly on absorbing the logarithmic powers into a smaller constant $c'>0$. Discard $\log p\le(\log h)^3$ at cost $O(\log\log h)$ in the logarithm. Truncate the absolutely convergent cosine series for $|1-e^{ix}|$ at $\lceil\log h\rceil$, at cost $O(1)$ after summing the prime weights. On the remaining prime range partial summation costs $o(1)$ in the error for each mode uniformly since all frequencies are at most $2h^2\log h$. The real integrals are bounded below by $-O(1)$ as in (17). This proves the claimed improvement uniformly for all truncations T.

Every subsequent loss in (18)–(23) is at most a fixed power of $\log h$ apart from the displayed exponents of h. These losses come from the Mellin kernel near its pole, $O(\log h)$ blocks, the square root of the length factor $\log h$ in each block, the bound $1/B=(\log h)^2/h$, and the exponential of the large-prime reciprocal sum $O(\log\log h)$. The constants here are uniform if $c\log h/h\le\alpha\le2c\log h/h$. Thus for sufficiently large fixed $C_5$ the relative tail again tends to zero. The count of small products contributes $o(L/h)$ to the logarithm. The signed row already has a strictly smaller leading coefficient by (16), proving the upper estimate in (24).

### Lower estimate

Use §5 only for the mass row, subtracting the entire signed row by (16). Now choose
\[
 \alpha=(\log h)/h,\qquad \sigma=1+\alpha,\qquad
 B=1/(C_6\alpha),\qquad R=h/4,\qquad \lambda=1/B ,
\]
where $C_6$ is a sufficiently large fixed constant. All marked primes still exceed $\sqrt{2H}$ for large H. Both the small-product cutoff error and its relative version are $O(h^{-30})$ for $C_6$ large by the same shift to $1-1/B$. For example the absolute small mass there is $O(B)$ since the additional log cost $\sum_{p\le e^B}(p^{1/B}-1)/p$ is bounded by partial summation. Inverse products on $\Re s\ge1+\alpha/2$ cost at most $O(h^{m+1})$. The bound (7) remains valid, now also on $|s-\sigma|\le\alpha/2$. In its proof $R\le h/4$ still leaves an exponential saving, and powers in $[H^{3/4},2H]$ contribute at most $O(H^{-1/4+o(1)})$ by the same count. The initial contour costs a polynomial since $1/h+\Re s>1+1/h$ there.

In lieu of (8), use
\[
 \frac1{h-y}=\int_0^{1/(2B)}e^{-v(h-y)}\,dv
             +\frac{e^{-(h-y)/(2B)}}{h-y}.
\]
In (7) the last term costs $O(h^{-30})$ for sufficiently large $C_6$, since $h-y\ge3h/4$. Also $\Re(q-v)\ge1/(3B)$, so extending the first integral in y past $R-1$ and removing $\rho$ costs $O(h^{-30})$ by the exponential bound $e^{-(R-1)/(3B)}$ times a fixed polynomial in h. One obtains
\[
 U_0(s)=e^{-wl-hz}\int_0^{1/(2B)}
   e^{-hv}\mathcal X(q-v) A_0^*(1+w-v)\,dv +O(h^{-30}).              \tag{25}
\]
The same identity with $O_N(h^{-N})$ works under the original choices of §5 because $R/B=(\log h)^2$ there. In (25) the logarithmic derivative of $A_0^*$ along the segment is $O(B)$ for both twists by the Euler estimate and the explicit D factor. Thus its ratio to the initial value equals $1+O(Bv)$. Since $|q-v|$ is comparable to $|q|$ throughout, (9) follows with the new error and (10) follows on the central region. Even on the complex disk the size of $e^{-hz}$ is at least $h^{-3/2}$, so the additive error is harmless.

The central real moduli in (5) satisfy the stronger bounds
\[
 |G_0(\sigma)|\asymp B^{-\kappa},\qquad
 |G_0(1+w)|\asymp B^\kappa .
\]
Indeed the two real prime weights are exactly $-|\sin(\omega\log p/2)|$ and $+|\sin(\omega\log p/2)|$. The replacement of the reciprocal primes by the shifted weights costs $O(1)$ in the logarithm. Partial summation for this Lipschitz periodic test of $\log p$ against FixedK costs $O(1)$, and integrating the periodic function against $dx/x$ up to B gives its mean times $\log B$ with bounded error by its bounded primitive after subtracting the mean. In particular
\[
 M_0\asymp h^{-1}e^{-\alpha h}\alpha^{-m} B^{4/\pi}.                  \tag{26}
\]
All off-center estimates following (10) remain valid after carrying the common factor $e^{-\alpha h}$ in (9), using $|D^{-1}|\ll\alpha^{-m}$ and replacing $1/h$ by $\alpha$ as the frequency scale. More explicitly, on $t_0\le |t|\le h^2$ the complex ratio divided by $M_0$ is at most $B^{-2\kappa/3+o(1)}$ away from $\omega$ and $O(\alpha^m B^{1-\kappa+o(1)})$ near it. The comparison ratio is at most $B^{2-m-2\kappa+o(1)}$. On $|t|\ge h^2$ through $H^{7/8}$ the rapid factor in (9) suffices. For $C_7\alpha\le |t|\le t_0$ the central bound is
\[
 O\big((1+B|t|)/(1+|t|/\alpha)^m\big).
\]
Here the implicit constant is independent of $C_6$ large, by (6) and (10). First choose $C_7$ large, then $C_6$ large, for a fixed gap.

For completeness, put
\[
 P_h(u)=e^{h\alpha u}R_0(\sigma+\alpha u)/R_0(\sigma).
\]
On $|u|\le1/2$ this differs from $(1+u)^{-m}$ by $O(1/C_6)+o(1)$, by (10) and the log derivative bound $O(B)$ for $G_0$. Cauchy gives the same estimates through three derivatives on a smaller disk. The estimate on the imaginary segment up to $|u|\le C_7$ has error $O_{C_7}(1/C_6)+o(1)$ by integrating the same log derivative along the line. Choose a small fixed central interval on which the limiting log modulus is strictly concave. Taking $C_6$ large enough preserves strict concavity there and the fixed gap outside through $C_7$. The maximizer $x_h$ on the imaginary axis in that interval is interior, with $x_h=O(1/C_6)+o(1)$. At $s_h=\sigma+i\alpha x_h$ the exact mean is real and $\mu=h+O(1/\alpha)$. The complex scaled variance $\alpha^2v$ has real part bounded below by a positive constant and bounded modulus. All third derivatives of the log in the scaled variable are bounded on the smaller disk. Centering at $s_h$ is essential since the fixed perturbation must not be raised directly to the rth power.

For r nearest to $L/\mu$, the substitution $t=\alpha x_h+\alpha y/\sqrt r$ gives residual phase $O(|y|/\sqrt r)$, uniform Gaussian domination and cubic error $O(|y|^3/\sqrt r)$. The leading integral has modulus bounded below by a positive constant in the scaled variable. Indeed on any subsequence extract a convergent subsequence of $\alpha^2v$, whose limit has positive real part, and use the nonzero Gaussian integral with that complex coefficient. After including the test the absolute value of the twisted sum is therefore
\[
 \asymp Z^\sigma M^r L\alpha/(r\sqrt r),\qquad
 M=|R_0(s_h)|\asymp M_0.
\]
The comparison sum is negligible as in §5. Since $r=(L/h)(1+O(1/\log h))$ and $\alpha h=\log h$, (26) gives
\[
 \alpha L+r\log M
 =\frac Lh\big[c\log h-(m+4/\pi)\log\log h+O(1)\big].
\]
The other prefactors have log $O(\log L)=o(L/h)$. Both signs satisfy this lower estimate for the mass row and subtracting the signed row costs less by (16). This proves (24).




