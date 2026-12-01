# The split Weil normalization at three

Use the polarized sextic coefficient lattice and the order $\mathcal A=\sqrt3\,\Lambda$. At a place above $3$, let $R=\mathcal O_{B_w}$, write $O=R^3$, and put $A=\mathcal A\otimes_{\mathcal O_B}R\subseteq O$. The three coordinates are the three split evaluations of the cubic order. Write $\xi$ for the chosen cubic root of unity, $\delta=\xi-1$, $q$ for the residue cardinality and $e=v_w(3)$ for the valuation with a uniformizer assigned value one. The conductor is $3O$. The rule $\delta^2=-3\xi$ gives $\lvert O/A\rvert=q^{3e/2}$. Use the two congruences from the order calculation for these evaluations. [Polarized lattice](discriminant23-polarized-theta.md) · [Local order and level](discriminant23-three-order.md)

The base $B$ contains the fifth and seventh roots of unity. At $3$, Frobenius has order $4$ on the fifth roots and order $6$ on the seventh roots. A power $3^j$ gives $-1$ modulo $5$ only for $j=2\bmod4$ and gives $-1$ modulo $7$ only for $j=3\bmod6$. So complex conjugation is absent from the decomposition group after restriction to $\mathbb Q(\zeta_{35})$. Consequently $w$ and $\bar w$ are distinct in $B$, including when other parts of $B$ ramify there. This gives a split place for the local Weil calculation relative to $B/B^+$. The cubic coefficient algebra over $B_w$ is split by the residue-degree and Hensel argument for $O=R^3$. [Lean Frobenius and order calculations](Discriminant23FiniteWeil.lean) · [Liu, Proposition 7.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=18)

## A split diagonal representative on the two halves

In dual split coordinates take the position lattice $A$ and its trace dual $A^\vee$ on the modulations. The two lattices form a self-dual Weil lattice. In the basis $1,u,u^{-1}$ the trace matrix is three times an invertible permutation matrix, so $A^\vee=A/3$. Passing from $\Lambda$ to $A$ multiplies the position coordinates by $\sqrt3$ and the dual coordinates by its inverse, which preserves the pairing. [Trace-dual calculation](discriminant23-polarized-theta.md#the-multiplication-order-and-its-conductor)

Let $D_t(a,b,c)=(ta,b,c)$ with $t=\varpi^k$, $k\ge1$. This is the diagonal shape $\mathrm{diag}(t,1,1)$ on one position block. In Liu's split model the full local representative is $g_t=(D_t,D_t^{-{\mathsf T}})$. The incoming position lattice is $H=A\cap D_t^{-1}A$. For $x\in A$ the displacement $D_t x-x=((t-1)x_0,0,0)$ belongs to $A$ exactly when $3\mid(t-1)x_0$. Indeed a point supported on the first axis belongs to $A$ exactly when its nonzero coordinate is divisible by $3$. Since $t-1$ is a unit, Lean gives the two intersection tests

$$
H=\{x\in A:3\mid x_0\},\qquad
D_t H=A\cap D_t A=\{x\in A:3t\mid x_0\}.
$$

The second test follows by dividing the first coordinate by $t$. The point stays in $A$ because the difference is supported on the first axis and is divisible by $3$. Both quotients are read from $x_0$, with diagonal representatives $(b,b,b)$ selected by $b\bmod 3$ and $b\bmod 3t$ respectively. For the second half, multiplying by $3$ identifies $A^\vee\cap D_t^{\mathsf T} A^\vee$ with $D_t H$, since $D_t$ is diagonal in the trace coordinates. Thus the paired lattice intersection has quotient cardinality $q^e q^{e+k}=q^{k+2e}$. For $r$ independent columns with this step on the same label it becomes $q^{kr+2er}$. [Lean intersection and index identities](Discriminant23FiniteWeil.lean) · [Liu, §16.2, split model](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=126)

In §16.2 Liu defines the normalization $\Delta_g$ by the vacuum overlap, with modulus the square root of the intersection index. The split phase is the prescribed splitting character on the first-half determinant, so the phase is the same for this representative on the two lattices. On $O\oplus O^\vee$ the quotient cardinality is $q^{kr}$. On $A\oplus A^\vee$ the result above gives

$$
\Delta_{g,A}=q^{er}\Delta_{g,O}.
$$

In the finite formula for the normalized Weil image of the vacuum, each summand has multiplier $\Delta_{g,A}/|\Delta_{g,A}|^2$. The cosets are indexed by the two diagonal representative lists above in each changed column. On the dual side, divide the diagonal representatives by $3$ to read them in $A^\vee$. Thus the normalization costs a factor of $q^{er}$ in modulus, independent of $k$, with an explicit list of displacements for the normalized finite sum. Its ratio with the maximal-order normalization is a unit at coefficient primes away from $3$. [Liu, §16.2, vacuum coefficient and phase](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=126) · [Liu, Dirichlet proof, §7.4.3, finite sum](https://hexagonmath.org/pdf/2611.01218v1#page=52)

## A uniform bound for all split local representatives

For any invertible first-half action $D$ on the local vector space containing $A^n\subseteq O^n$, let $i_A=[A^n:A^n\cap D^{-1}A^n]$, and define $i_O$ using $O^n$. The two intersections on the large lattice can each be restricted by an index at most $N=[O^n:A^n]$. More precisely, the quotient

$$
\frac{O^n\cap D^{-1}O^n}{A^n\cap D^{-1}A^n}
$$

injects into $O^n/A^n$ times $D^{-1}O^n/D^{-1}A^n$, both of size $N$. Compute the index of $A^n\cap D^{-1}A^n$ in $O^n$ in the two towers. This gives $N^{-1}\le i_A/i_O\le N$, which Lean checks as two inequalities of integers. Duality of intersection and sum gives the paired index on $A^n\oplus(A^n)^\vee$ as $q^{v_w(\det D)}i_A^2$. To see this, the dual of $A^n\cap D^{-1}A^n$ is $(A^n)^\vee+D^{\mathsf T}(A^n)^\vee$, so the index of its second summand over their intersection is $i_A$. Its volume relative to $(A^n)^\vee$ is $q^{-v_w(\det D)}$. The same calculation applies on $O^n$. The ratio of the two $\Delta_g$ moduli is $i_A/i_O$, hence

$$
\bigl|\log|\Delta_{g,A}|-\log|\Delta_{g,O}|\bigr|
\le \tfrac32 e n \log q.
$$

For the product over one representative of each pair above $3$, the corresponding logarithmic allowance is at most $\tfrac34[B:\mathbb Q]n\log3$ per split factor of rank $n$. This bound controls the cost of the local vacuum normalization at the fixed prime even for matrices that mix the labels. The double coset sums on the full source lattice and the valuations of the corrected theta derivatives at the varying primes still enter the same-family comparison. [Lean index comparison](Discriminant23FiniteWeil.lean) · [Liu, Theorem 22.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176) · [Lean replay](discriminant23-finite-weil-replay.txt)

The three entries also recover the cubic roots and the complete-split weight at every cutoff. [Theta row and prime window](discriminant23-theta-root.md)
