# A single transition and the Euler constant shift

This sharpens [Population](Population.md) for the **original** kernels. Keep its notation and write \(D_k=B_{0,k}-B_{1,k}\). Suppose \(\kappa\ne0\). For each fixed \(A>1\) the de-alternated entries \((-1)^k D_k\) on \(1\le k\le A P\) have one transition in sign, allowing at most one zero. The signs are \(-\operatorname{sgn}\kappa\) below the transition, \(+\operatorname{sgn}\kappa\) above it. More precisely, there is an \(\varepsilon_Z\to0\) such that these assertions hold respectively for \(k<P-\varepsilon_Z\) and \(k>P+\varepsilon_Z\). For every fixed C, uniformly on \(|k-P|\le C\),
\[
 (-1)^k D_k=\frac{\kappa M}{\sqrt{2\pi}P^{3/2}}(k-P+o(1)),
 \qquad P=\lambda+\gamma+o(1) ,
\]
where \(\gamma\) is Euler's constant. Thus if the signs for the individual central populations matter, replacing P by \(\lambda\) in this last display would lose an order-one shift. The coarser Poisson law in summed absolute error remains valid.

## Pointwise precision in the positive histogram

Fix A. In the proof of Population the bound \(12P\) can be replaced by any fixed multiple of P on the range being examined. Retaining individual remainders in (3) there gives, for \(n=k-1\) in the stated range,
\[
 \frac{(-1)^k D_k}{C_* P^n/n!}
   =\kappa\left(\frac nP F_{n-1}-F_n\right)+O_A(L^{-1/20}),             \tag{1}
\]
where \(F_0=1\) here denotes the probability at n=0 and the first term is zero when \(n=0\). Indeed the selected-prime Taylor remainder for each n costs \(O((\log z)^C/(B L b_0^2))\) after this normalization. The collision and coprimality errors cost \(O_A(1/(zb_0))\). The size-bias remainder costs \(O_A((P+1)b_0+u/b_0)\). The discarded power-saving tails are negligible individually, since \(P^n/n!\ge\exp(-O_A(P))\), and \(B^{-1}=O(\log z)\). This establishes the claimed pointwise estimate independently of any lower bound on an individual Poisson probability near its tails.

In fact \(F_n\gg_A1\) on this whole range. For \(\eta=1/(8(A+1))\), the probability that all \(X_j\le\eta\) is bounded below by a positive constant depending on A, since \(\Pr(X_j>\eta)=O_\eta(1/P)\) by the size-biased estimate. Conditional on this event the variables remain independent and their sum has expectation at most \(A(\eta+O(u))/(1-O_\eta(1/P))<1/2\). Markov's inequality proves the claim. Now use \(0\le F_{n-1}-F_n\ll_A 1/P\) from Population. For \(n>P+1\) the expression in parentheses in (1) is \(\gg_A1/P\). For \(n<P-C_A\) with sufficiently large fixed \(C_A\) it is \(\ll_A-1/P\), in the sense that it is at most a negative constant times \(1/P\). Only a bounded range remains.

## Size bias at the central index

For \(0\le t\le1\) write \(F_n(t)=\Pr(V_n\le t)\), so \(F_n(1)=F_n\). If \(n=P+O(1)\), uniformly in t the size-bias formula (4) in Population gives
\[
 t F_n(t)-\int_0^t F_n(v)\,dv
 =\mathbb E[V_n\mathbf1_{V_n\le t}]
 =\frac nP\int_0^t F_{n-1}(v)\,dv+O(u).
\]
The integrals of the two distribution functions differ by at most \(\mathbb E X_n=O(1/P)\), using the natural coupling and the 1-Lipschitz map \(x\mapsto(t-x)_+\). Thus for \(I(t)=\int_0^t F_n(v)\,dv\),
\[
 tF_n(t)=2I(t)+O(1/P).
\]
On every \([\eta,1]\) with fixed \(\eta>0\), differentiating \(I(t)/t^2\) almost everywhere and integrating shows \(I(t)=t^2 I(1)+O_\eta(1/P)\). Substitution yields \(F_n(t)=t F_n(1)+O_\eta(1/P)\) there, uniformly for bounded \(n-P\). This argument does not assume a continuous probability density.

Conditioning on the final variable gives
\[
 P(F_{n-1}-F_n)
  =P\int_{(0,1]}\big(F_{n-1}(1)-F_{n-1}(1-x)\big)\,d\Pr(X_n\le x).
\]
On \([\eta,1-\eta]\) the integrand in parentheses is \(xF_{n-1}(1)+O_\eta(1/P)\). The normalized mass \(P\Pr(X_n\ge\eta)\) is \(O_\eta(1)\). On \(1-\eta<x\le1\), the entire normalized measure costs \(O(\eta+u)\) by size bias. For \(x<\eta<1/2\), the interval probability bound of Population gives a bound \(O(x+u)\) for the integrand. Its integral after multiplication by P costs \(O(\eta+u+Pu)\). Let Z tend to infinity and then \(\eta\downarrow0\). We get
\[
 P(F_{n-1}-F_n)=F_{n-1}(1)+o(1)=F_n(1)+o(1).
\]
Together with (1) this gives a factor \(F_n(1)(k-P+o(1))/P\). Also \(F_n(1)=\overline F+o(1)\) by the Poisson coupling in Population, and \(\pi_P(n)\sim 1/\sqrt{2\pi P}\) by Stirling. This proves the central asymptotic and hence the single transition claim. The argument concerns \(k\ge1\), with no sign assigned to the exceptional zero block.

## The shift

By the residue of the mass series, \(\log F_0(1+1/L)=\log(RL)+o(1)\), now writing \(F_0(s)\) for the Euler series. In its logarithm the primes up to z contribute \(-\log B+o(1)\), since shifting by \(1/L\) costs \(O(\log z/L)\) on those factors. The prime powers beyond z contribute \(O(1/z)\). Therefore
\[
 \lambda-P=\sum_{p>z}\frac{a_0(p)}p
    \left(e^{-\log p/L}-\mathbf1_{p\le Z}\right)+o(1)
   =\int_0^\infty \frac{e^{-t}-\mathbf1_{t\le1}}t\,dt+o(1).
\]
For the last equality integrate the bounded-variation function
\((e^{-t}-\mathbf1_{t\le1})/t\) against the prime measure with mass \(a_0(p)\log p/(pL)\) at \(t=\log p/L\). Its cumulative difference from length is uniformly \(O((\log z)/L)\) by partial summation, also for \(t>1\). The integral equals \(-\gamma\), by subtracting the pole \(1/s\) from the gamma integral at \(s=0\) and taking its constant term. This proves the shift.
