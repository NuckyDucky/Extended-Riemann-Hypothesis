# Reducing arbitrary starts to exact prime-power contacts

I take the splitting field of $X^3-X-1$ and the original sharp intervals of [Liu, §2 and Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42). Here $K=23$ and $0<\beta\le0.1$ are fixed. The prime $59$ splits completely, with roots $4,13,42$. I use $R=\log59$ and $h=\lceil R/\beta\rceil$.

Call an edge from $i$ to $k$ a contact if

$$
t_k-t_i=j\log p,\qquad p>23,\quad j\ge1,\quad
a_{p,j}(\tau_k\tau_i^{-1})>0 .
$$

Let $D(T)$ be the same positive quotient supremum as $C(T)$, with the following change in the allowed starts.

1. The intervals lie in $[0,T]$. For each label the starts can be partitioned into $h$ streams with gaps at least $R$ inside each stream. Different streams can overlap. The energy is still $\sum n_i^2 e^{-t_i}$ with one term per listed interval.
2. Ignoring edge directions, the contacts contain a spanning tree. A single site qualifies. Heights are nonnegative and not all zero. A zero-height site can remain as a vertex.

For some $\delta(T)\ge0$ tending to zero, I obtain the unconditional comparison

$$
\boxed{C(T)\le D(T+\delta(T)),\qquad
D(T)\le h C(T)+O_{K,\beta}(1).}
$$

Consequently it suffices to prove $o(T)$ for the connected lists. After translating the earliest start to zero, all starts on such a list are logarithms of positive rationals determined by the edges of a tree. At each fixed $T$ there are only finitely many possibilities for the starts and labels. The assertion about $o(T)$ remains open.

## Why the contacts suffice

Partition each original label cyclically, in order of start, into $h$ streams. Every same-stream gap is greater than $h\beta\ge R$ unless the stream is a singleton. Set $S=T-\beta$. For each relative class $c$ choose the first prime $P_c>\max(23,e^S)$ in that class. Fix one site at $t_1=0$ by translation, since $P,M,E$ scale by the same factor under translation with fixed raw heights. Negative intermediate starts are allowed during this change of origin.

Work in $v_i=e^{-t_i}$ with $v_1=1$. Constrain every ordered difference $t_k-t_i$ above by $\log P_{\tau_k\tau_i^{-1}}$, and preserve the orders and minimum gaps $R$ inside the streams. These constraints are linear inequalities in the $v_i$. The two directed caps with site 1 bound all $v_i$ above and away from zero. The polytope is compact and contains the original list. Its allowed span is at most $S+\delta(T)$, where

$$
\delta(T)=\max_c\big(\log P_c-S\big)=o(1)
$$

by the fixed-field prime number theorem for Frobenius classes. For the [fixed-field Chebotarev estimate](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=3), each class has positive density, so every fixed multiplicative interval $(X,(1+\epsilon)X]$ eventually contains a representative. The sublinear conclusion alone also works with a fixed bounded overshoot by using suitable powers of $29, 37, 59$ for turns, swaps and the identity, respectively.

Subdivide along $v_i/p^j=v_k$ for each contributing pair with positive Frobenius coefficient and $p^j\le\max_c P_c$. On each closed cell the prime overlap

$$
\left[\min(v_i/p^j,v_k)-e^{-\beta}\max(v_i/p^j,v_k)\right]_+
$$

is a positive part of an affine function. I keep all raw heights $n_i$ fixed. The function $P$ is convex on the cell, while $M$ and $E$ are linear. For any trial upper bound $\lambda$, a positive value of $P-M-\lambda E$ forces a positive value at some vertex. This avoids dividing a convex function by the energy.

Every tight pair constraint there is a contact. The stream constraints use the completely split $59$, the caps use primes of the required class, and the internal walls were chosen with positive coefficients. If the contact graph were disconnected, all coordinates of a component not containing 1 could be multiplied by $1+\varepsilon$ or $1-\varepsilon$. Internal tight ratios remain fixed. Finitely many strict inequalities still hold for sufficiently small $\varepsilon$. That contradicts extremality. Recenter the vertex at its earliest start to conclude $C(T)\le D(T+\delta(T))$.

There are at most $6h(1+T/R)$ vertices. A path gives $e^{t_i}$ as a product or quotient of prime powers at most $e^T$, so its numerator and denominator each have $O_\beta(T^2)$ bits. A spanning tree therefore removes the continuum of start choices without introducing a mesh error.

## Returning from streams to strict separation

This step works for every list obeying the stream condition. Give each vertex an independent continuous uniform priority. Keep it if it has the smallest priority among vertices of its label within distance $\beta$, itself included. The retained list is strictly separated within each label. Its inclusion probability $q_i$ is the reciprocal of that neighborhood's size and is at least $1/h$, since $2\beta<R$.

On retention give vertex $i$ normalized height $b_i/q_i$ and otherwise give it zero. Here $b_i=n_i e^{-t_i/2}$. The expected energy is $\sum b_i^2/q_i\le hE$. The weighted pair product has its original expectation at distances greater than $2\beta$, because the two priority neighborhoods are disjoint. For closer pairs all prime overlaps vanish since $3\beta<\log29$. The centered pair kernel is bounded there, and every row has at most $6h$ such vertices since $4\beta<R$. The expected product is at most $h$ times the original product. Applying $2b_i b_k\le b_i^2+b_k^2$ to these rows and including the diagonal changes the expected centered form by $O_\beta(E)$. No assumption about a sign of distant correlations is needed.

The numerator on every retained list is bounded by $C(T)$ times its energy, including the empty list by zero. Taking expectations proves the second bound. At $\beta=0.1$ the factor is $41$. This reduction handles the original supremum, whereas [the constructive placement argument](Placement.md) chooses favorable starts.
