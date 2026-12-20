# Equal normalized heights and the prime-square correction

*Working note for Baiying Liu's Theorem 12.2, 18 December 2026*

I get a sufficient test using only first powers of primes and one fixed normalized height. The price is an explicit correction for prime squares and a factor of order $\sqrt T$ when I recover arbitrary heights. I have no independent proof of the needed estimate from the three cylinder readings.

## The test

Let $W$ be the splitting field of $X^3-X-1$ over $\mathbb Q$, $G=S_3$, $K\ge23$ fixed and $0<\beta\le1/10$ fixed. Use [Liu, §§2, 7, 9 and 12](https://arxiv.org/pdf/2612.28560#page=42). For $T\ge1$ take a list of $N$ starts $0\le t_1\le\cdots\le t_N\le T-\beta$ with labels $\tau_i\in G$. Starts with the same label have separation strictly greater than $\beta$. Set

$$
x_{ij}=t_j-t_i,\qquad c_{ij}=\tau_j\tau_i^{-1},\qquad
B=\beta(1-e^{-\beta}),\qquad \kappa=2(1-e^{-\beta/2})^2.
$$

For an unramified prime let $s_p$ be uniform on its Frobenius conjugacy class. Put

$$
H(v)=e^{-|v|/2}(1-e^{-(\beta-|v|)_+}),\qquad
\nu(c)=\frac{\#\{g\in G:g^2=c\}}6.
$$

For each pair I use the following corrected prime reading.

$$
R_c(x)=\sum_{p>K}\frac{\log p}{\sqrt p}s_p(c)H(x-\log p)
 -\frac B6(e^{x/2}+e^{-x/2})+\kappa\nu(c).
$$

Only $|\log p-x|\le\beta$ contributes. Define

$$
D(T)=\sup_{\text{nonempty admissible lists}}
\frac1N\left(\sum_{i<j} R_{c_{ij}}(x_{ij})\right)_+ .
$$

Here $b_i=n_i e^{-t_i/2}=1$ on every retained interval, so the raw heights are $e^{t_i/2}$. The diagonal has been omitted. Write $C(T)$ for Liu's original optimal constant. With $N_T=6(1+T/\beta)$, my comparison is

$$
\boxed{D(T)\le C(T)+O(1),\qquad
C(T)\le O(1)+\frac{1+\sqrt{N_T}}2D(T).}
$$

All constants may depend on $W,K,\beta$. In particular **$D(T)=o(\sqrt T)$ suffices for $C(T)=o(T)$**. The transfer uses no ERH assumption, tensor comparison or spectral height inequality. Its analytic input is unconditional fixed-field Chebotarev. For the implication alone, ordinary Chebotarev suffices as explained below. If I also invoke [Liu's Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42), $C(T)=o(T)$ implies $C(T)=O(1)$, so the test is equivalent to his criterion.

## Reading the pairs on the cylinder

Let $u(g)$ be the signed paint $(-2,0,1)$ on the identity, swaps and turns, and let $\epsilon(g)$ be the sign. For $g_p$ in the Frobenius class of $p$,

$$
6s_p(c)=1+\epsilon(c)\epsilon(g_p)+u(c)u(g_p).
$$

Indeed the right hand side is $6,2,3$ on matching classes respectively and zero otherwise. Thus the three translated readings with weights $1,\epsilon,u$ give all entries. At $c=e$ this is the split selector $6S=A+J-2U$ for the total, parity and signed readings $A,J,U$. The one scalar $A-\theta S$ alone does not separate the three arbitrary class masses. For instance swapping equal mass between the swap and turn classes leaves that scalar unchanged. This observation concerns one aggregated measurement.

The pair label must be formed before taking its class. Two swaps have identity as their relative label when equal and a three-cycle otherwise. For each **individual element** $c$, the numerator of $\nu(c)$ is $4,0,1$ respectively. Equivalently,

$$
6\nu(hg^{-1})=\mathbf1_{\epsilon(g)=\epsilon(h)}+3\mathbf1_{g=h}.
$$

These finite tables are checked in [S3.lean](S3.lean). The degree here is six. The degree-24 selector in the other field uses a different normalization.

## The uniform error over a list

Take arbitrary $b_i=n_i e^{-t_i/2}\ge0$ and $E=\sum_i b_i^2$. Define $a_{p,j}(c)=\sum_{g^j=c}s_p(g)$ and

$$
A_{j,c}(x)=\sum_{p>K}\frac{\log p}{p^{j/2}}a_{p,j}(c)H(x-j\log p).
$$

Substituting the intervals into Liu's integrals gives exactly

$$
P-M=-\frac B6 E+
\sum_{i<k} b_i b_k
\left(\sum_{j\ge1}A_{j,c_{ik}}(x_{ik})
-\frac B6(e^{x_{ik}/2}+e^{-x_{ik}/2})\right).
$$

In $P$ the later interval receives the translated earlier one. The correlation of $e^{-u/2}\mathbf1_{[0,\beta)}(u)$ with itself is $H$, and $j\log p>2\beta$ excludes self and reverse contributions. Expanding $I_1 I_0/6$ gives both exponential terms and the diagonal. This also covers equal starts with different labels.

For $j\ge3$, fix a row and a prime power. On either side of the row at most two starts per label lie in a translated window of length $2\beta$. Hence the absolute row sum of the symmetric off-diagonal error is bounded by

$$
24\|H\|_\infty\sum_{p>K}\frac{\log p}{p^{3/2}(1-p^{-1/2})}<\infty .
$$

For squares I use the mechanism in [Liu, Proposition 29.1, contribution of prime squares](https://arxiv.org/pdf/2612.28560#page=91), keeping a fixed width and summing the errors over the list. The [fixed-field effective Chebotarev estimate](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=3) and partial summation give

$$
\sum_{K<p\le y} a_{p,2}(c)\log p
=\nu(c)y+O(y e^{-a\sqrt{\log y}})
$$

for some $a>0$. The coefficient follows by averaging the conjugacy-class distributions after squaring over a uniform group element. A possible fixed exceptional real zero below 1 is absorbed in the error for this fixed field. Apply partial summation with $g(y)=H(x-2\log y)/y$. For large $x$ its support lies above $K$ and

$$
\int g(y)\,dy=\tfrac12\int H(v)\,dv=\kappa,\qquad
\int y|g'(y)|\,dy\le\tfrac12\|H\|_1+\|H'\|_1.
$$

The integral of $H$ is the square of $\int_0^\beta e^{-u/2}du$. Thus
$A_{2,c}(x)=\kappa\nu(c)+O(e^{-a'\sqrt x})$ with $a'>0$, enlarging the constant on bounded $x$. Each unit shell contains boundedly many starts by separation, and the error is summable over shells. Since $2b_i b_k\le b_i^2+b_k^2$, bounded absolute row sums give

$$
\boxed{\left|P-M-\sum_{i<k}b_i b_k R_{c_{ik}}(x_{ik})\right|\le C_0 E.}
$$

The constant absorbs the diagonal. With just a weighted $o(y)$ Chebotarev error the square remainder is $o(1)$ per large separation and its absolute row sum is $o(T)$ by splitting off any fixed initial segment. This gives $o(T)E$ in place of $C_0 E$. Apply this error **after** the height transfer to the corrected sum.

## Why squares matter at this scale

Let $v_g=\sum_{\tau_i=g}b_i$ and let $v_+,v_-$ be their totals by parity. The square contribution equals

$$
\frac{\kappa}{2}\left(\frac{v_+^2+v_-^2}{6}
+\frac12\sum_{g\in G}v_g^2\right)+O(E).
$$

The diagonal removed from this expression is $\kappa E/3$. For the sharp worst-case comparison let $P_1$ denote $P$ restricted to first powers. Then

$$
\sup_f\frac{P(f)-P_1(f)}{E(f)}
=\frac{(1-e^{-\beta/2})^2}{\beta}T+O(1).
$$

Indeed $N_{gh}=\nu(hg^{-1})$ is symmetric and stochastic, so $v^\top Nv\le\sum v_g^2\le(1+T/\beta)E$. For the matching lower bound put all six labels at each start $j(\beta+T^{-2})$ inside $[0,T-\beta]$, with $b_i=1$. There are $T/\beta+O(1)$ starts per label and the vector $v$ is constant. This is the worst loss **on the same input**, not a claim that two separate suprema differ by this amount.

## Recovering arbitrary heights from equal heights

Taking $b_i=1$ in the uniform comparison gives the first inequality for $D$. Conversely let $M_0=\max b_i>0$ and keep each interval independently with probability $b_i/M_0$. Every sublist is admissible. Its unweighted pair sum is at most $D(T)$ times its size, including for the empty sublist. Taking expectations gives

$$
\sum_{i<j} b_i b_j R_{c_{ij}}(x_{ij})
\le D(T) M_0 \sum_i b_i .
$$

No sign constraint on the pair readings is needed. If $b_k=M_0$ and $r=\sqrt N$, then

$$
(1+r)\left((1+r)E-2M_0\sum_i b_i\right)
=\sum_{i\ne k}((1+r)b_i-M_0)^2\ge0.
$$

This proves the second bound since $N\le N_T$. [EqualHeights.lean](EqualHeights.lean) verifies the deterministic version over an ordered commutative ring by interpolation in each coordinate, followed by the square identity. Its hypothesis is the bound for all sublists encoded by zero or maximum heights. The Lean checks cover the finite algebra. The Chebotarev estimate, the uniform analytic comparison and the identification with Liu's integrals are written mathematics.

**Open question.** Can the three cylinder readings give a direct upper bound $o(N\sqrt T)$ on the corrected pair sum uniformly in the starts and labels? A pointwise bound on each pair alone can accumulate over order $N^2$ interactions.

**Finite checks.** [check_lists.py](check_lists.py) compares the original integrals to the character formula on 24 small lists and checks 180 signed graphs against every sublist. [Checks and scope](Checks.md). Run each Lean file with `lean` and the Python file with Python 3. All three checks use only their standard libraries.
