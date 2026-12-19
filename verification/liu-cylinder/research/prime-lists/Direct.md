# From three translated prime readings to the optimal list constant

I use one window on the splitting field $W$ of $X^3-X-1$ and the same window on its two Galois subfields $F=\mathbb Q(\sqrt{-23})$ and $\mathbb Q$. The three readings give a quantity $D_2(T)$ satisfying

$$
D_2(T)-O(1)\le C_W(T)\le\tfrac{11}{8}D_2(T)+O(1).
$$

Thus the comparison preserves bounded, sublinear and linear growth. I still need an independent estimate for $D_2(T)$. The argument keeps the pair labels and a finite choice of normalized heights. Equality of the growth exponents of two scalar functions would not by itself give this comparison.

## First powers

Use $K\ge23$, $0<\beta\le1/10$, $B,H,\kappa$ and $R_c$ from [the uniform prime-square calculation](PrimeLists.md). Fix the same $0<\theta<1$ for all three fields. For $E=\mathbb Q,F,W$ write

$$
P_E(x)=\sum_{p>K}\left(1-\theta\,\mathbf1_{\mathrm{split\ in}\ E}(p)\right)
\frac{\log p}{\sqrt p}H(x-\log p)
-B(1-\theta/[E:\mathbb Q])e^{x/2}.
$$

Everything below uses the same separation $x\ge0$. I recover

$$
A=\frac{P_{\mathbb Q}}{1-\theta},\qquad
J=\frac{(2-\theta)A-2P_F}{\theta},\qquad
U=\frac{3P_W-P_F-2A}{\theta}.
$$

$A$ is the total prime reading minus $B e^{x/2}$. The weights of $J,U$ are the parity $\epsilon$ and signed paint $u=(-2,0,1)$ of each prime. In fact the split indicators for $F,W$ are $(1+\epsilon)/2$ and $(1+\epsilon-2u)/6$. Substitution cancels the two background terms in $3P_W-P_F-2A$. For the pair label $c=\tau_j\tau_i^{-1}$ the resulting identity is

$$
\boxed{6 R_c(x)=A-B e^{-x/2}+\kappa
+\epsilon(c)(J+\kappa)+u(c)(U-\kappa).}
$$

The correction for prime squares is $[1+\epsilon(c)-u(c)]\kappa/6$. This is $2\kappa/3$, zero or $\kappa/6$ for each identity, swap or turn, respectively. A one-sided estimate for $P_W$ cannot just be substituted on every edge. At fixed backgrounds the coefficients of $P_W$ in $R_c$ are $-1/\theta,0,1/(2\theta)$. This is why I keep the signs until after pairing. The extra two readings can be computed from rational primes and the quadratic character alone.

For ordinary RH take the trivial extension alone. Its corrected kernel is simply $P_{\mathbb Q}/(1-\theta)-B e^{-x/2}+\kappa$. No parity or cubic information is needed in that case.

## The height calculation

For any fixed finite Galois extension of degree $m$, [Section 12](https://arxiv.org/pdf/2612.28560#page=42) uses the lists described in [Corollary 9.1(2)](https://arxiv.org/pdf/2612.28560#page=30). The heights and starts are nonnegative reals. Two starts carrying the same label are separated by more than $\beta$, and each interval lies in $[0,T]$. I use this definition alone. Corollary 9.1 assumes the critical line for $\zeta_L$, so its inequality cannot supply our bound.

For $T\ge1$ put $N_T=m(1+T/\beta)$, $q=\lceil\log_2\sqrt{N_T}\rceil$, and

$$
\mathcal H_T=\{0,1,2^{-1},\ldots,2^{-q}\}.
$$

In the following supremum $b_i=n_i e^{-t_i/2}$ is the normalized height, not the raw height. For the sextic field use the three readings above. For general $G$ use the same prime formula for $R_c$ with $6$ replaced by $m$, $\nu(c)=\#\{g:g^2=c\}/m$, and the actual class probability $s_p(c)$.

$$
D_2(T)=\sup_{\substack{\text{admissible lists}\\ b_i\in\mathcal H_T,\ \sum b_i^2>0}}
\frac{\left(\sum_{i<j}b_i b_j R_{\tau_j\tau_i^{-1}}(t_j-t_i)\right)_+}{\sum_i b_i^2}.
$$

I first ignore the $O(\sum b_i^2)$ error in [the uniform comparison](PrimeLists.md). Its proof for general $G$ is unchanged. A translated window contains at most two starts per label on each side, and the square density is the pushforward of the uniform distribution by squaring. No commutativity is needed.

Scale the largest $b_i$ to one and let $\delta=2^{-q}$. Independently round each $b_i$ to the bracketing heights $l_i,h_i$ with the probabilities that preserve its mean. Endpoints remain fixed. For every off-diagonal pair the expected product equals the original product, even for a negative edge weight. The expected squared height at $b$ is the chord $(l+h)b-lh$. For $h=2l$,

$$
9b^2-8((l+h)b-lh)=(3b-4l)^2.
$$

For $l=0,h=\delta$, $\delta b\le b^2+\delta^2/4$. Since $N\delta^2\le1\le\sum b_i^2$, the expected energy is at most $(9/8+1/4)\sum b_i^2$. The definition of $D_2(T)$ bounds the corrected sum for every rounded list by $D_2(T)$ times its energy, with zero for the empty list. This is the `vertices` premise in `HeightGrid.dyadic_transfer`. The dependence of $D_2(T)$ on $T$ remains to be estimated. Taking expectations and restoring the uniform error proves the stated bound. The reverse comparison follows by restriction.

**Exact finite version.** Keep all prime powers instead of the square correction. Let $C_2^{\rm grid}(T)$ be the supremum for the original $P-M$, including the diagonal, restricted to this height set. Here the subscript refers to dyadic levels, not Liu's two-interval constant. The diagonal is $-B\sum b_i^2/m$. Moving it to the other side before rounding gives

$$
C_2^{\rm grid}(T)\le C(T)\le\tfrac{11}{8}C_2^{\rm grid}(T)+\tfrac{3B}{8m}.
$$

This last comparison needs no asymptotic input about primes at all.

## Recovering the linear coefficient

To make the loss tend to one, use successive heights in ratio $r=1+\eta$, $0<\eta\le1$, down to the first height at most $\eta/\sqrt{N_T}$. Denote the resulting corrected supremum by $D_r(T)$. For $h=rl$,

$$
(r+1)^2 b^2-4r((l+h)b-lh)=((r+1)b-2rl)^2 .
$$

The same proof gives

$$
D_r(T)-O(1)\le C(T)\le
\left(1+\frac{\eta^2}{4r}+\frac{\eta^2}{4}\right)D_r(T)+O(1).
$$

The uniform error is independent of $r$. Taking $\eta=1/\log(3+T)$ uses $O(\log^2(3+T))$ levels for fixed $m,\beta$. Whenever either quantity is $O(T)$ the two differ by $o(T)$. Thus the limiting linear coefficient, if finite and present on one side, is the same on the other side. This comparison does not assume the existence of the limit.

## What Lean checked

- [S3.lean](S3.lean) enumerates the six labels, class multiplicities and square counts.
- [ThreeReadings.lean](ThreeReadings.lean) checks the scaled identities for recovering signed paint and the pair formula from the field relations.
- [EqualHeights.lean](EqualHeights.lean) proves the interpolation bound for arbitrary off-diagonal signed weights and the $11/8$ dyadic transfer over ordered commutative rings. The starting hypotheses are explicit bracketing heights, the bound at all vertices and $N\delta^2\le\sum b_i^2$.

The passage from splitting to the class indicators, the analytic square estimate, the application to Liu's supremum and the variable-ratio limit are written arguments. These calculations do not prove the required sublinear bound by themselves.

[The finite test](check_lists.py) checks the three-field formula using the discriminant and direct root counts. It compares the original integrals with the pair form on 24 lists and checks all sublists and local dyadic corners for 180 signed graphs. [Checks and scope](Checks.md)
