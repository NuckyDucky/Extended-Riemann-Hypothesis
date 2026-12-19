# When three intervals beat two

*The splitting field of $X^3-X-1$ · Working calculation*

I take $K=23$ and $\beta=1/10$ in [Baiying Liu's Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42). His [Corollary 12.4](https://arxiv.org/pdf/2612.28560#page=45) gives the same exponential growth rate for $C(T)$ and the two-interval constant $C_2(T)$. I wanted to know how soon the two measurements separate.

They separate as soon as either is positive. For a common threshold $T_*$,

$$
3.40684450457314<T_*<3.40684450457315,\qquad
\boxed{\lim_{T\downarrow T_*}\frac{C(T)}{C_2(T)}=\frac43.}
$$

Both are zero through $T_*$. Just above it the optimal list consists of a single interval facing two at the opposite end, with relative labels $(123)$ and $(132)$. The only prime contributing is $29$. Its two orientations carry the same Frobenius weight. Splitting the mass at one end reduces the energy while keeping both interactions.

I give the full finite-range formula below. All windows in this calculation are Liu's original sharp intervals. No assumption on zeros, tensor comparison or spectral height inequality enters.

## The first range

Write $r=e^{-\beta}$, $d=\beta(1-r)/6$, $L=T-\beta$, $y=e^{L/2}$ and

$$
H(v)=e^{-|v|/2}(1-e^{-(\beta-|v|)_+}),\quad
a=\frac12\sum_{p\in\{29,31\}}\frac{\log p}{\sqrt p}H(L-\log p),
\quad c=d(y+y^{-1}),\quad h=a-c,\quad s=h-2d.
$$

For $1\le T\le\log29+\beta$ I get $C_2(T)=s_+/2$. If $s\le0$ then $C(T)=0$. For $s>0$,

$$
\boxed{\displaystyle
C(T)=\max\left\{
\frac{\sqrt{d^2+2h^2}-3d}{2},\
\frac{2s-a+\sqrt{a^2+4s^2}}4,\
\frac{3s-a}2
\right\}.}
$$

The three entries come from a one-against-two list, two pairs with one common label, and both triples with equal heights. Here a height means $b_i=n_i e^{-t_i/2}$ and $E=\sum b_i^2$. The raw height is $n_i$. The distinction matters when moving a start.

## Why the endpoints suffice

Only $29$ and $31$ can contribute. Direct reduction of the cubic gives no roots in either residue field, so both are three-cycles. Before $T=\log29$ there is no positive interval overlap. For the rest of the range, every interval participating in a positive prime interaction starts in

$$
[0,T-\log29)\quad\text{or}\quad(\log29-\beta,T-\beta].
$$

Each side has width at most $\beta$, so a given label can occur at most once per side. The two sides are separated by more than $\beta$. Intervals outside these sets only increase the main term and energy, so I can discard them when optimizing a positive excess.

For this step I hold the **raw** heights fixed. In the coordinates $v_i=e^{-t_i}$ the integral for a prime from the left interval $i$ to the right interval $k$ is, before multiplication by the raw heights and Frobenius weight,

$$
\left[\min(v_i/p,v_k)-r\max(v_i/p,v_k)\right]_+
= [v_i/p-rv_k]_+ .
$$

The equality follows from $t_k-t_i\le L\le\log29$. For any trial bound $\lambda\ge0$ the quantity $P-M-\lambda E$ is convex in these coordinates. Indeed it is a nonnegative combination of positive parts of affine functions plus an affine function. A positive value on the box implies a positive value at some vertex. At the two inner ends of the box the corresponding interval gives no prime interaction, so I remove it. Only the starts $0$ and $L$ remain. This proves the reduction for every trial bound, hence for the supremum. For $C_2$ with its prescribed equal normalized heights, the turn payoff increases on the active range since

$$
2y s=\sum_{p=29,31}\log p\,(y^2/p-r)_+-2d(y+1)^2.
$$

In fact $s$ there is a positive multiple of $y$ minus a positive multiple of $1/y$ and a constant on each piece. No other class contributes to $P$.

## Optimizing the six heights

Only labels with the same parity interact through these primes. Between different parities there is a main-term cost and no prime gain. Keeping the better parity can only improve a positive quotient. Order its three labels the same way at both ends and call the two nonnegative height vectors $u,v$. Set $U=\sum u_i,\ V=\sum v_i$. Within this parity two distinct labels differ by a turn. Direct expansion gives

$$
Q=P-M=hUV-a\,u\cdot v-d(U^2+V^2),\qquad E=\|u\|^2+\|v\|^2.
$$

In particular $Q=sUV-d(U-V)^2-a\,u\cdot v$. Positivity requires $s>0$, and disjoint supports of equal total mass attain it whenever $s>0$. By compactness of the nonnegative unit sphere let $\lambda$ be the positive optimal quotient.

Put $z=u+v$ and $t=u-v$. Then $|t_i|\le z_i$ and

$$
4(Q-\lambda E)=s(\textstyle\sum z_i)^2-(a+2\lambda)\|z\|^2
 +(a-2\lambda)\|t\|^2-(h+2d)(\textstyle\sum t_i)^2.
$$

If $2\lambda\ge a$, the last two terms are nonpositive. The inequality $(\sum z_i)^2\le3\|z\|^2$ and the trial $u=v=(1,1,1)$ give $\lambda=(3s-a)/2$.

If $2\lambda<a$, at most one label can be positive on both sides. Otherwise move two interior $t_i$ in opposite directions while fixing $z$ and $\sum t_i$. The right side is strictly convex along this segment and cannot attain its maximum inside. At each positive coordinate, stationarity gives

$$
2\lambda u_i+a v_i=hV-2dU,\qquad
2\lambda v_i+a u_i=hU-2dV,
$$

using each equation only on its own positive support. Both right sides are positive. Any unused label would allow a first-order increase, so all three labels occur.

* For disjoint supports the side sizes are one and two. The two heights on the larger support are equal by stationarity. In variables $U,V/\sqrt2$ the matrix has diagonal $-d,-2d$ and off-diagonal $h/\sqrt2$. Its largest eigenvalue is the first entry, with a positive eigenvector.
* For a shared label each side must also have an exclusive label. If $v$ occurred only at the shared coordinate $i$, then $V=v_i$ and $2\lambda u_i+aV=hV-2dU<aV$, impossible. Exchange the roles for the opposite case. The linear stationarity system on the support is preserved by exchanging sides and their exclusive labels. Averaging a positive eigenvector with its image yields a symmetric positive eigenvector for the same eigenvalue. Write the exclusive heights as $p$ and the shared heights as $q$. The quotient becomes $[s(p+q)^2-aq^2]/[2(p^2+q^2)]$. Its maximum is the second entry, attained with $p,q>0$.

All three displayed trial families are admissible. This proves the maximum formula including the case of repeated eigenvalues.

## The first positive separation

In the first active piece only $29$ contributes. With $A=(\log29)/58-d$ and $D=r(\log29)/2+d$, we have $ys=Ay^2-2dy-D$. The positive root gives

$$
T_*=\beta+2\log\frac{d+\sqrt{d^2+AD}}{A}.
$$

The [rational enclosure](check_onset.py) puts it strictly between $\log29$ and $\log31$. At $s=0$ the last candidate is negative. For $s\downarrow0$ the first two candidates are $2s/3+O(s^2)$ and $s/2+O(s^2)$. Thus the first is strictly largest just above onset, whereas $C_2=s/2$. The optimizer has $V/U=2(\lambda+d)/h\to1$, so its normalized heights tend, up to scaling, to $1,\frac12,\frac12$.

This proves an exact estimate over **all** lists in the stated range. It gives no asymptotic upper bound by itself. The arithmetic problem is to control how these gains combine as more prime powers enter. See [the contact reduction](PrimeContacts.md) for the unrestricted horizon.

## A Lean check of the winning branch

I also checked the local optimization by a different argument. For $s>0$ set $\lambda=(\sqrt{d^2+2h^2}-3d)/2$. Close to onset we have $c>2d+2\lambda$ since $y>1$ and $\lambda\to0$. Holding $u_i+v_i$ fixed, $Q-\lambda E$ is then convex as a function of $u_i$. Moving each label wholly to one side reduces the upper bound to disjoint supports. The one-against-two inequality follows by completing squares using $h^2=2(d+\lambda)(2d+\lambda)$. The vector $(h,0,0)$ opposite $(0,d+\lambda,d+\lambda)$ gives equality.

In [FirstContact.lean](FirstContact.lean), the theorem **optimal** checks this six-variable inequality over a linearly ordered commutative ring with $d>0$, $\lambda\ge0$, $c\ge2d+2\lambda$, $h^2\le2(d+\lambda)(2d+\lambda)$ and six nonnegative heights. **witness** checks equality at determinant zero. **equal_mass_trial** checks the same numerator for $(2,0,0)$ opposite $(0,1,1)$ or $(0,2,0)$. [Checks and scope](Checks.md). The reduction from the original integrals, other branches and limiting calculation are written mathematics.
