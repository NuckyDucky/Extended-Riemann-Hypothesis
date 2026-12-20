# The signed area over one turn and Liu's interval lists

*Nick Scott · Research note · 19 December 2026*

Three doublings take the [paint back to its starting direction](FullTurn.md). They also multiply the level by eight. I used that factor of eight to compare consecutive rises of the prime window. The signed area of the resulting triangle cancels the two main terms in Liu's correlation.

The question I had was whether I could recover the **whole list inequality** after throwing those terms away. I can, with an ordinary density limit at infinity. If the signed triangle has an upper bound of $o(T)$ on the separated lists, then so does Liu's $P-M$. The signed triangle estimate remains open.

## One triangle on each pair

Let $W$ be the splitting field of $X^3-X-1$, $G=S_3$, $K\ge23$, $0<\beta\le1/10$, $r=e^{-\beta}$, $B=\beta(1-r)$ and $c=B/6$. For $p>K$ let $s_p$ be uniform on the Frobenius conjugacy class of $p$. For each pair of labels $g,h\in G$ put

$$
w_{gh}(p^j)=\log p\sum_{\sigma^j=hg^{-1}}s_p(\sigma),\qquad j\ge1,
$$

and put zero at all other levels. Each class in $S_3$ is stable under inversion, so $w_{gh}=w_{hg}$. The relative label is formed before taking the class. I keep every power of each prime.

Write $\psi(z)=\max(0,\min(z-r,1-rz))$. For a fixed label pair I measure

$$
U(X)=\sum_{m=24}^{\lfloor X/r\rfloor}w_{gh}(m)\psi(X/m),\qquad
F_{gh}(x)=\frac{U(e^{|x|})}{e^{|x|/2}}-c(e^{x/2}+e^{-x/2}).
$$

This is the [prime-power pair formula](../prime-lists/PrimeLists.md) in multiplicative coordinates. The compact overlap $H$ there satisfies $e^{v/2}H(v)=\psi(e^v)$ by [TurnPulse.pulse](TurnTent.lean).

Now put $L=\log 8$, $q=1/\sqrt8$ and $X=e^{|x|}$. My signed reading is

$$
\begin{aligned}
J_{gh}(x)
&=\frac{(U(X)-U(X/8))-(U(8X)-U(X))/8}{\sqrt X}\\
&=(1+q^2)F_{gh}(x)-qF_{gh}(x-L)-qF_{gh}(x+L).
\end{aligned}
$$

The two exponential terms cancel separately. If $|x|<L$, reflection at zero is harmless because the low ordinates vanish. In fact $8e^{3\beta}<24$ gives $J_{gh}(x)=0$ for $|x|\le2\beta$. The three points with abscissae $1,8,64$ and ordinates $U(X/8),U(X),U(8X)$ have twice signed area $-56\sqrt X\,J_{gh}(x)$. This is the $i$ component in the quadratic coefficient of the original quaternion loop. [TurnLink](TurnLink.lean) checks the translation identity, the gap and the signed coefficient.

## Which lists I use

I use the interval family in [Liu, section 9, Corollary 9.1(2)](https://arxiv.org/pdf/2612.28560#page=30) as in [his definition of $C(T)$](https://arxiv.org/pdf/2612.28560#page=42). I use no bound from that corollary. Write $g_i$ for the label, $0\le t_i\le T-\beta$ for the start and $b_i=n_i e^{-t_i/2}\ge0$ for the normalized height. Equal labels require separation strictly greater than $\beta$. I allow zero entries for padding and discard them before applying the spacing rule.

For a kernel $A$ set

$$
Q_A=\frac12\sum_{i,j} b_i b_j A_{g_i g_j}(t_j-t_i),\qquad
E=\sum_i b_i^2.
$$

On nonzero lists let $C(T)$ and $D(T)$ be the suprema of $(Q_F)_+/E$ and $(Q_J)_+/E$ respectively. In particular $F_{gg}(0)=-2c$, so $Q_F=P-M$ includes the diagonal $-cE$. The diagonal of $Q_J$ vanishes. Here $D$ refers to the signed triangles with arbitrary nonnegative heights.

## Retrieving the original reading

For each pair I use

$$
\lim_{X\to\infty}U(X)/X=c.
$$

For these weights this follows from [fixed-field Chebotarev](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=4). Every particular group element receives density $1/6$ after the class mass is divided equally. Partial summation gives the factor $\int_r^{1/r}\psi(1/u)\,du=\beta(1-r)$. The powers $j\ge2$ contribute $O_\beta(\sqrt X\log X)$ since $p\le\sqrt{X/r}$ and each prime contributes at most $\log(X/r)$. The Lean proof takes the density limit as a hypothesis. The arithmetic argument for it is given here.

Take copies of the list translated by $aL$ for $0\le a<n$. Let $K_{ad}$ be the half sum for $F$ with the first start in layer $a$ and the second in layer $d$, using the original heights. Replacing $F$ by $J$ gives

$$
J_{ad}=K_{ad}-qK_{a+1,d}-qK_{a,d+1}+q^2K_{a+1,d+1}.
$$

Weight each copy's heights by $q^a$. The [two finite telescoping sums](TurnStack.lean) give

$$
\sum_{a,d<n}q^{a+d}J_{ad}
=K_{00}-q^n(K_{n0}+K_{0n})+q^{2n}K_{nn}.
$$

Here $K_{nn}=K_{00}$, and the density limit makes the middle term tend to zero at each fixed list. This explains why the boundary condition matters. The triangle by itself cannot distinguish two backgrounds differing by a multiple of $e^{x/2}+e^{-x/2}$.

## What happens when copies overlap

Copies in different layers can violate the spacing rule. I give each label its own half-open cells of length $\beta$. Let $S=\sum_{a<n}q^a$. Independently in each relevant cell I leave it empty with probability $1/2$ or mark it with $a$ with probability $q^a/(2S)$. I retain a site from layer $a$ at its original normalized height if its cell carries $a$ and the next cell of that label is empty.

Within a layer the original spacing holds. In different layers two sites with the same label cannot be selected in the same cell or in adjacent cells. Every resulting list is admissible. A site survives with probability $q^a/(4S)$. Whenever a pair contributes to $J$, its two sites consult four distinct cells by the gap at $2\beta$. Thus its joint probability is exactly $q^{a+d}/(16S^2)$. Taking expectations keeps the signs of the entries and yields

$$
\sum_{a,d<n}q^{a+d}J_{ad}\le4S^2 D(T+nL)E.
$$

The finite product calculation is in [TurnCells](TurnCells.lean), [TurnSampling](TurnSampling.lean) and [TurnHead](TurnHead.lean). [TurnSites](TurnSites.lean) and [TurnListTransfer](TurnListTransfer.lean) check the spacing argument.

## The price of stopping at layer $n$

Suppose $D(V)\le RV$ for every $V\ge1$ with $R\ge0$. Apply this bound to [two sites](TurnPairTail.lean) at a time. With $N$ nonzero entries, the result is $J_{ad}\le NER(T+L)(1+a+d)$. The geometric tail uses $q\le3/8$ and $N\le6(1+T/\beta)$. For $T\ge1$ and integer $n\ge1$, [TurnLists.transfer](TurnCap.lean) gives

$$
\boxed{C(T)\le \frac4{(1-q)^2}D(T+nL)
+32\cdot6(1+T/\beta)R(T+L)(3/4)^n.}
$$

In particular, if $D(T)=o(T)$, monotonicity supplies such an $R$ on the entire range. Take $n=\lceil T\rceil$. The first term is $o(T)$ and the second tends to zero. [TurnAffine](TurnAffine.lean) allows $n=\lceil\rho T\rceil$ for any fixed $\rho>0$. [TurnLimits](TurnLimits.lean) and [TurnPulse.sublinear](TurnLink.lean) give the implication for every sufficiently large real horizon, uniformly over all finite lists.

## Verification

The [turn-stack group](../../../lean437/scopes/turn-stack.json) checks the transfer for a finite label set with symmetric weights, the specified width, the density limit and the uniform sublinear bound on the signed reading. This last bound is still the open arithmetic input.

Run `python -B verification/liu-cylinder/research/prime-lists/turn_stack.py` from the repository root for the finite check. It compares coefficients of the logarithms for $\beta=\log(11/10)$ and $K=23$. The 42 comparisons cover 5,237 nonzero coefficients. The program also checks the two ellipse counts against the cubic modulo each prime it uses.
