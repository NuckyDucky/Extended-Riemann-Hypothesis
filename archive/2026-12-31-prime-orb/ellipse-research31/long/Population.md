# The full population is a first difference of a positive histogram

**Written proof.** This is a real-variable derivation of the lead researcher's Poisson profile for the original long kernels. It also identifies a more accurate finite arithmetic model. The error bounds here are logarithmic savings on the prime scale. They do not prove the one-sided power bound in [Long (5)](../../ellipse30/Long.md).

Use the definitions \(L=\log Z,\ z=L^2,\ B=B(z),\ \kappa,\ B_{i,k}\) in [FixedK](FixedK.md), extending \(B_{i,k}\) to \(k=0\) by the same definition. Let \(R=3\pi/\sqrt{23}\). Define
\[
 P=\sum_{z<p\le Z}\frac{a_0(p)}p,\qquad
 \lambda=\log(R B L),\qquad M=R B^2 Z/L,\qquad
 C_*=\frac{Z B}{L^2}.
\]
Here \(P=\log L-\log\log L+O(1)\), \(\lambda=P+O(1)\) and \(C_* e^P\asymp M\), by the prime estimates in FixedK. For \(n\ge0\) put
\[
 H_n=\sum_{\substack{d\le Z,\ \Omega(d)=n\\p\mid d\Rightarrow p>z}}
      \frac1d \prod_{p^a\Vert d} \frac{a_0(p)^a}{a!}.
\]
Thus \(H_0=1\) and these numbers are nonnegative. Use \(H_n=0\) for negative n. One may restrict d to squarefree integers at the cost of the error below. Then
\[
 \boxed{\ \sum_{k\ge0}\left|
   (-1)^k(B_{0,k}-B_{1,k}) -
   \kappa C_*(H_{k-2}-H_{k-1})\right|\ll M L^{-1/20}.\ }              \tag{1}
\]
The implied constant can depend on the original bump and fixed lower-tail parameter. Writing \(\pi_\lambda(k)=e^{-\lambda}\lambda^k/k!\), the smoother approximation is
\[
 \boxed{\ \sum_{k\ge0}\left|
   (-1)^k(B_{0,k}-B_{1,k}) -
   \kappa M\pi_\lambda(k)(k/\lambda-1)\right|\ll M/\lambda.\ }         \tag{2}
\]
In (1) there is no Poisson approximation to the number of large prime factors. The histogram retains the actual product cutoff and each \(a_0(p)\). In particular it gives an error smaller than \(M/\lambda^A\) for every fixed A.

## Uniform prime separation

We use the elementary prime-number inputs, proved from the Euler table in FixedK,
\[
 \sum_{p\le x}a_i(p)\log p=[i=0]x+O_A(x/\log^A(2x)),\qquad
 \sum_{p\le x}a_0(p)\log p/p=\log x+O(1).
\]
All constants in what follows are independent of k unless indicated otherwise. Set \(K_*=\lceil12P\rceil\). Since \(K_i\) are bounded and supported on \(0<x<1\), summing over \(e\) and the unordered singleton primes as in FixedK bounds each absolute population by \(O(Z(\log z)^C P^k/k!)\). Thus the total tail \(k>K_*\) is \(O(M L^{-2})\), by \(k!\ge(k/\mathrm e)^k\) and geometric summation. The same holds for the predicted histogram tail, since \(H_n\le P^n/n!\). The zero population is \(O(Z^{3/4+o(1)})\) by the absolute e-product at \(3/4\). In the range \(1\le k\le K_*\), the portions \(d\le Z^{3/4}\) over all k are negligible by rapid decay and \(|\mu_i|\le\tau\). The portion \(e>Z^{1/4}\) over all k is \(O(Z^{1-1/16+o(1)})\) by the absolute e-product at \(3/4\), the factor \(Z/e\) for the cutoff and \(\sum P^k/k!=e^P\). The same bounds hold after multiplication by any fixed power of \(1+K_*\).

Let \(b_0=L^{-1/10}\). Choose a fixed nondecreasing smooth function \(g_0\) equal to 0 on \((-\infty,1]\) and 1 on \([2,\infty)\). Put
\[
 g(t)=g_0(t/b_0),\quad \psi(t)=t g(t).
\]
For the k primes write \(v_j=\log p_j/L\). On the effective range \(\sum v_j\ge1/2\), so \(\sum\psi(v_j)\ge1/2-2k b_0>1/3\) eventually. Let \(\chi\) be smooth and bounded on \([0,\infty)\) with bounded derivatives and \(\chi(s)=1/s\) on \([1/3,\infty)\). Partition by \(\psi(v_j)\chi(\sum\psi(v_l))\). Their sum is 1 on the effective range, and bounded everywhere. Select the last prime and divide by \(n!=(k-1)!\). For the remaining ordered tuple \(p_1,\dots,p_n\), put \(d'=\prod p_j,\ v=\sum v_j,\ S=\sum\psi(v_j)\). The function used against the measure \(a_i(p)\log p\) is
\[
 G_S(t)=g(t)\chi(S+\psi(t)),\qquad
 \|G_S^{(l)}\|_\infty\ll_l b_0^{-l},\quad l=0,1,2.
\]
These estimates are uniform for \(S\ge0\).

As in FixedK, the selected sum with the minus sign removed is
\[
 \frac1L\sum_p a_i(p)\log p\, G_S(\log p/L)\, K_i(p/x),
 \qquad x=Z/(ed').
\]
If a prime at least \(\exp(b_0L)\) divides e or equals another \(p_j\), omit it. This changes the selected sum by at most \(O(x(k+1/b_0)e^{-b_0 L})\) since a nonzero term has \(x\ge e^{b_0L}\) and \(e\le Z\). The signed-row estimate is \(O_A(xL^{-A})\) for every fixed A by partial summation. This follows because \(\log p\ge b_0 L\), and the integrated derivative against t is \(O(x(1+(L b_0)^{-1}))\) using the smooth kernel. For the mass row, the resulting integral and its Taylor expansion at \(1-v\) give
\[
 \frac{x\kappa}{L^2}G'_S(1-v)
   +O\left(\frac{x(1+\log e)^2}{L^3 b_0^2}\right)+O_A(xL^{-A}).
\]
Here \(\int K_0=0\) eliminates both the constant and the term with \(\log e\) in the linear expansion. Crucially the derivative is now independent of e. Summing the remainders over e uses (2) of FixedK. Over all \(k\le K_*\) the remainders cost \(O(Z e^P(\log z)^C/(L^3 b_0^2))=O(M L^{-1/2})\). This bound also absorbs the signed-row error and omitted-prime errors.

The main term over e supplies \(B(1+O(1/z))\) uniformly in \(d'\) as in FixedK, with the coprimality condition still imposed. The derivative costs \(O(1/b_0)\). We may now sample the remaining primes independently with replacement, since the collision probability among n such samples is
\[
 \le {n\choose2}P^{-2}\sum_{p>z}4/p^2\ll 1/z
\]
for \(n\le K_*\). This proves (in summed absolute error)
\[
 (-1)^k(B_{0,k}-B_{1,k})
 =\kappa C_*\,\frac{P^n}{n!}\mathbb E\,G'_S(1-V_n)+\mathcal E_k,\qquad
 \sum_{1\le k\le K_*}|\mathcal E_k|\ll M L^{-1/2},                  \tag{3}
\]
where \(X_j=\log p_j/L\) are independent with probability \(a_0(p_j)/(p_j P)\), \(V_n=\sum X_j,\ S=\sum\psi(X_j)\). The same collision estimate proves the optional squarefree restriction in (1).

## A boundary term by size bias

Write \(F_n=\Pr(V_n\le1)\), so \(H_n=P^n F_n/n!\). The one-sample measure with the size factor \(X_j\) satisfies
\[
 P\,\mathbb E[X_j\,\mathbf1_{X_j\le t}]=t+O((\log z)/L)
 \quad(0\le t\le1).                                                \tag{4}
\]
This is exactly the second prime estimate above, including the removed interval. Denote the uniform error bound by \(u=O((\log z)/L)\). For any interval \(I\subset[1/2,1]\) and \(1\le n\le K_*\),
\[
 \Pr(V_n\in I)\le 2\mathbb E[V_n\mathbf1_{V_n\in I}]
       \ll (n/P)(|I|+u).
\]
Condition on the other variables and apply (4) to a translated interval, using independence and symmetry. This works for all choices of endpoints, since an atom costs \(O(u)\) on the normalized scale. For \(n=0\) that interval has zero probability.

The derivative \(g'(1-V_n)\) is nonnegative and supported where \(1-2b_0\le V_n\le1-b_0\). It has bounded expectation by the preceding inequality. As a function of one variable its variation and supremum are \(O(1/b_0)\). Thus (4) and integration by parts imply, for \(n\ge1\),
\[
 \begin{aligned}
 \mathbb E g'(1-V_n)
 &=\mathbb E[V_n g'(1-V_n)]+O(b_0)\\
 &=\frac nP\,\mathbb E\int_0^1 g'(1-V_{n-1}-t)\,dt
              +O(b_0+u/b_0)\\
 &=\frac nP F_{n-1}+O(b_0+u/b_0).
 \end{aligned}
\]
For the last equality the integral equals \(g(1-V_{n-1})\), and replacing it by the indicator costs \(O(b_0+u)\) by the interval bound. When \(n=0\) the spike vanishes.

For \(t=1-V_n\ge0\), \(S+\psi(t)=1+O((n+1)b_0)\). Hence
\[
 G'_S(t)=\frac{g'(t)}{S+\psi(t)}
          -\frac{g(t)\psi'(t)}{(S+\psi(t))^2}
\]
there. The first term in expectation differs from the spike by \(O((n+1)b_0)\). The second gives \(-F_n+O((n+1)b_0+u)\), because \(g(t)\psi'(t)=1\) for \(t\ge2b_0\), is bounded on the transition, and the transition interval has probability \(O(b_0+u)\). For \(t<0\) the derivative vanishes. Consequently
\[
 \mathbb E G'_S(1-V_n)=\frac nP F_{n-1}-F_n+
 O((n+1)b_0+u/b_0),
\]
with the first term taken to be zero for \(n=0\). Substitution into (3) proves (1), since \((1+P)b_0+u/b_0\ll L^{-1/20}\). This is the reason for the first difference. Ignoring the boundary of the simplex would lose its positive term.

## From the histogram to the Poisson law

For \(1\le n\le K_*\) we have
\(0\le F_{n-1}-F_n\ll 1/P\).
Indeed if \(X_n>1/2\) use \(\Pr(X_n>1/2)\le 2\mathbb E X_n\ll1/P\). Otherwise apply the preceding interval estimate conditionally to \(V_{n-1}\in(1-X_n,1]\). For a Poisson random variable J of mean P put \(\overline F=\mathbb E F_J\). Then
\[
 |F_n-\overline F|\ll (|n-P|+\sqrt P+1)/P
\]
in the given range by summing the increment bound, using \(\mathbb E|J-P|\le\sqrt P\), and absorbing the Poisson tail. It follows by Cauchy–Schwarz and \(\mathbb E(J-P)^2=P\) that in summed absolute error we may replace
\(\frac nP F_{n-1}-F_n\)
by \((n/P-1)\overline F\) at cost \(O(1/P)\) under Poisson weighting. The distinction between \(F_{n-1}\) and \(F_n\) alone costs \(O(1/P)\).

To normalize, the full histogram mass is
\[
 e^P\overline F=\sum_n H_n=R B L+O((\log z)^C).
\]
Indeed the underlying coefficients equal \(a_0*b_z\) with local correction
\(P_{0p}(T)\) at \(p\le z\) and \(P_{0p}(T)e^{a_0(p)T}\) above. At the latter primes the linear term vanishes. As for (2) in FixedK,
\(\sum |b_z(d)|(1+\log d)/d\ll(\log z)^C\).
The elementary area estimate for both forms gives \(\sum_{n\le x}a_0(n)=R x+O(\sqrt x)\), hence \(\sum_{n\le x}a_0(n)/n=R\log x+O(1)\) for \(x\ge1\). Expanding the convolution, the logarithmic moment bounds the error, including extending the main coefficient sum beyond Z. Its Euler product is \(B(1+O(1/z))\). This proves the claim.

It remains to remove the one-index shift \(n=k-1\) and replace P by \(\lambda\). Extend Poisson probabilities by zero to negative integers. With \(\Delta f(k)=f(k-1)-f(k)\), we have \(\partial_t\pi_t=\Delta\pi_t\) and
\[
 \|\Delta^2\pi_t\|_1\le \mathbb E\big((J_t-t)^2+J_t\big)/t^2=2/t,
 \qquad J_t\sim\mathrm{Poisson}(t).
\]
Thus shifting \(\Delta\pi_P\) by one and changing the parameter by \(O(1)\) costs \(O(1/P)\) in total. Since \(C_* e^P\overline F=M+O(C_*(\log z)^C)\), this proves (2).

## Consequences for the coupled imbalance

Assume \(\kappa\ne0\). Then
\[
 \sum_k |B_{0,k}-B_{1,k}|\sim |\kappa| M\sqrt{2/(\pi\lambda)} .
\]
Indeed \(\|\Delta\pi_\lambda\|_1=2\max_k\pi_\lambda(k)\) by unimodality, and Stirling gives the stated asymptotic. The positive and negative parts of \(\Delta\pi_\lambda\) have equal mass, and each has alternating sum \(O(1/\lambda)\) by the second-difference bound and the 1-Lipschitz property of the positive and negative parts. Thus the positive and negative even populations each have asymptotic mass one quarter of the displayed total. The two odd populations have the same asymptotic masses. If \(\kappa<0\), the leading even term is positive below \(\lambda\) and negative above it, in this summed-error sense. No pointwise assertion at every k in the transition is required. The large unconditional cancellation described here remains far less precise than the power-saving target.
