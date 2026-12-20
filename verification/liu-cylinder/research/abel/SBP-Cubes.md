# Starting the signed prime blocks at cubes

In [the signed block test](SBP-Blocks.md) I bounded the sum over $m\le k<2m$ by testing square starting indices. I can take $m=j^3$. The cutoffs within a block are still $k^2$.

For any number field $K$ of degree $d$ let $u(k)=P_K(k^2)$ be [the centered prime reading](SBP-Field.md) with all ramified primes retained. Put $B(m)=\sum_{m\le k<2m}u(k)$. I proved [the following implication in Lean](AbelCubeMesh.lean#L461-L485).

If a Dedekind continuation has a zero $\rho$ with $(1+a)/2<\Re\rho<1$, where $a>0$, then for every $C\ge0$ there are arbitrarily large integers $j$ such that

$$
|B(j^3)|>C(j^3)^a.
$$

Consequently $|B(j^3)|=O_{K,a}((j^3)^a)$ for every $a>0$ implies the field Riemann hypothesis. The estimate for **all sufficiently large** $j$ at each exponent is open.

## What happens at a corner

Write $\Delta f(n)=f(n+1)-f(n)$. A block loses its first term and gains two terms at the other end, so

$$
\Delta B(n)=u(2n)+u(2n+1)-u(n).
$$

I need second differences of $u$ with step $h=1$ or $2$. Fix $1\le m\le k$ and $k+2h\le100m$. Every contributing prime has $\Lambda_K(p)\le L=d\log((100m)^2)$.

The [extended weight](AbelSquareMesh.lean#L11-L46) at a fixed prime is

$$
w_{k^2}(p)=\max\left(0,\min\left(\frac1p-\frac1{k^2},\frac2{k^2}-\frac1{2p}\right)\right).
$$

If none of $p,2p,4p$ lies in $(k^2,(k+2h)^2]$, the same affine function of $k^{-2}$ applies at all three indices. Its slope has magnitude at most two. The [second difference of the reciprocal square](AbelCubeMesh.lean#L18-L40) equals

$$
\frac{2h^2(3(k+h)^2-h^2)}{k^2(k+h)^2(k+2h)^2}
\le\frac{24}{m^4}.
$$

Each of these primes therefore costs at most $48L/m^4$. At a crossing I use the Lipschitz bound in the reciprocal variable, which costs at most $16L/m^3$. For each $c=1,2,4$ the map $p\mapsto cp$ is injective. The [number of crossing primes](AbelCubeMesh.lean#L101-L122) is at most $3((k+2h)^2-k^2)\le2400m$. Bounding the total number of primes by $(100m)^2$ now gives

$$
|u(k+2h)-2u(k+h)+u(k)|\le518400 L/m^2.
$$

This yields [the third-difference bound](AbelCubeMesh.lean#L142-L245) $|\Delta^3 B(n)|\le D=1555200 L/m^2$ for $m\le n$ and $2n+5\le100m$. The constants are deliberately loose.

## Three cubes

Take $m=j^3$, $s=(j+1)^3$, $r=(j+2)^3$, $j\ge1$. Then $r\le27m$, so the bound applies through $r$. Put $U=s-m$ and $V=r-m$. Subtract

$$
Q(t)=B(m)+t\Delta B(m)+\frac{t(t-1)}2\Delta^2 B(m).
$$

The error $B(m+t)-Q(t)$ and its first two differences vanish at zero. [Summing three times](AbelCubeMesh.lean#L251-L293) gives $|B(m+t)-Q(t)|\le V^3D$ for integer $0\le t\le V$.

If the three sampled values have magnitude at most $M$, the quadratic has magnitude at most $M+V^3D$ at $0,U,V$. On $[0,U]$ the absolute Lagrange coefficients sum to

$$
1+\frac{2t(U-t)}{V(V-U)}\le3,
$$

since $2U\le V$. It follows that $|B(n)|\le3M+4V^3D$ for $m\le n\le s$. Here the cube spacing matters. Since $V\le26j^2$ and $m=j^3$, the [interpolation cost](AbelCubeMesh.lean#L295-L399) is at most $4\cdot26^3\cdot1555200L$. This is $O_K(\log(2m))$ and [fits every positive exponent](AbelCubeMesh.lean#L412-L458). The earlier signed theorem now applies at every starting index.

I checked the argument in Lean 4.37.0 against the [same pinned dependencies](SBP-Audit.md). All nine printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`.
