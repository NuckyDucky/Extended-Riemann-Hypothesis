# Finite translations at three in the sextic theta lattice

Let $L$ be the splitting field of $X^3-X-1$. As in the [polarized theta calculation](discriminant23-polarized-theta.md), use $B=k_0\mathbb Q(\zeta_M)$, $E=LB$, and the lattice $\Lambda$ with multiplier order $\mathcal A=\sqrt3\,\Lambda=\mathcal O_B[u]$. The conductor in $\mathcal O_E$ is $3\mathcal O_E$. Away from $3$, the order is the full coefficient ring, so integral coefficient matrices have the same test on both lattices.

## The three coordinates at a place above three

Liu takes $q_0$ divisible by $\mathrm{lcm}(18480,5040)$ and $M$ divisible by $q_0$. In particular, $7\mid M$. The residue degree of $3$ in $\mathbb Q(\zeta_7)$ is $\mathrm{ord}_7(3)=6$. The polynomial $X^3-X-1$ is irreducible over $\mathbb F_3$ and has derivative $-1$ there. Its three distinct roots lie in $\mathbb F_{27}$, which is contained in each residue field of $B$ above $3$ by the degree-six calculation. Hensel lifting gives all three roots over $B_w$ for every $w\mid 3$. Thus, with $R=\mathcal O_{B_w}$, the maximal coefficient ring over $R$ is $O=R^3$. [Liu, Proposition 7.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=18) · [Lean finite-field calculations](Discriminant23ThreeOrder.lean)

Let $\xi$ be the primitive third root of unity in $B$ and put $\delta=\xi-1$, $c=\xi+1$. In a suitable order of the three embeddings, $u$ has values $u_0(1,\xi,\xi^2)$ with $u_0\in R^\times$. Write $A=\mathcal A\otimes_{\mathcal O_B}R$. Evaluating $1,X-1,(X-1)^2$ at $1,\xi,\xi^2$ gives the columns of $A$ in $R^3$. Lean diagonalizes the evaluation matrix using invertible row and column operations.

$$
C=\begin{pmatrix}1&0&0\\1&\delta&\delta^2\\1&c\delta&c^2\delta^2\end{pmatrix},
\qquad UCV=\mathrm{diag}(1,\delta,\delta^2),
\qquad \det U=-1,\quad\det V=1.
$$

The two exact tests for $(x_0,x_1,x_2)\in A$ are

$$
\delta\mid x_1-x_0,\qquad
\delta^2\mid x_2-x_0-c(x_1-x_0).
$$

Use these entry by entry on the three matrices of an ambient coefficient-linear operator. A matrix preserves copies of the order lattice exactly when its entries are in the order. Necessity follows by applying it to each standard basis vector. Sufficiency follows by closure of the order under addition and multiplication. Scalar multiplication by $\sqrt3$ gives the same test on copies of $\Lambda$. In particular, the parameter of the elementary translation $v_i\mapsto v_i+t v_j$ must pass both divisibility tests. [Lean entrywise criterion and diagonalization](Discriminant23ThreeOrder.lean)

## The two readings modulo three

Since $\delta^2=-3\xi$, the quotient $D=A/(3O)$ sits inside $(R/3R)^3$ as the triples

$$
(a,a+t,a-t),\qquad a\in R/3R,\quad t\in\delta(R/3R).
$$

Here $a$ is the first coordinate and $t$ is the difference from it to the second. The first coordinate determines the common residue in $R/\delta R$. The second coordinate still records an independent first difference of the two marked labels. The product of two such differences is zero in $R/3R$.

For matrices the same rule reads $(P,P+T,P-T)$ with $T$ entrywise in $\delta(R/3R)$. It is closed under multiplication, with first difference $PT'+TP'$ for the product of $(P,T)$ and $(P',T')$. If $P$ is invertible, the inverse has common part $P^{-1}$ and first difference $-P^{-1}TP^{-1}$. Thus a triple of ambient units that passes the two tests has its inverse in the order too. [Lean reduction, product and inverse](Discriminant23ThreeOrder.lean)

## How the phase swap acts on the three coordinates

The swap $J$ fixes $1$ and exchanges $u$ and $u^{-1}$. For $s=u_0$, $t=s^{-1}$, and $X=u/s$, it takes $X$ to $t^2X^{-1}$ and $X^{-1}$ to $s^2X$. In the split evaluations at $1,\xi,\xi^2$, put

$$
N_j=1+s^2\xi^j+t^2\xi^{-j},\qquad
3J=\begin{pmatrix}N_0&N_1&N_2\\N_1&N_2&N_0\\N_2&N_0&N_1\end{pmatrix}.
$$

The identity $s^3+t^3=-3\sqrt3$ follows from the equation for $u^3$. It gives

$$
N_0N_1N_2=s^6+t^6-2=(s^3-t^3)^2=23.
$$

At $3$ all three $N_j$ are units. This tests the actual swap on a diagonal coefficient action. If $J\,\mathrm{diag}(x)=\mathrm{diag}(y)J$, the entry equations say $N_{i+j}(x_j-y_i)=0$, with subscripts taken modulo three. Hence every $x_j$ and every $y_i$ must agree. The same cancellation works for the scaled equation modulo every $3^r$ and for matrix entries on copies of the lattice. A coefficient action with unequal readings therefore has a mixed matrix after transport by $J$. [Lean swap matrix, product and diagonal criterion](Discriminant23ThreeOrder.lean)

## Recovering the mixed readings at three

The complex chart recovers the original Super Zeta input and the two quaternion slots. The phase inverse in that proof uses $1/3$. On the integral order, the Fourier matrix $F$ evaluates coefficients in the basis $1,X,X^{-1}$, and the same $F$ reads the three Fourier coordinates of those values. Lean gives the exact relation

$$
F^2(a,b,c)^{\mathsf T}=(3a,3c,3b)^{\mathsf T}.
$$

So the raw values reduce to zero modulo $3$. Divide out the common factor on the exact order values first, or keep the coefficients $(a,b,c)$ directly. In those coefficients the weighted swap is $(a,b,c)\mapsto(a,s^2c,t^2b)$. Applying it twice returns the original coefficients, including on $A/3^rA$ for every $r\ge 1$. This is the order-coordinate version of the inverse. [Complex quaternion chart](Discriminant23ThetaPaintChart.lean) · [Scaled Fourier readings and swap inverse](Discriminant23ThreeOrder.lean)

When working with the three ambient split coordinates, an extra factor of $3$ in the input precision is necessary and sufficient. If two inputs differ by $3^{r+1}v$, their swapped values differ by $3^rNv$, where $N=3J$. Conversely, $0$ and $3^r e_j$ both lie in $A$ and agree modulo $3^rO$, but their swapped values differ by $3^{r-1}Ne_j$. Each entry of the latter vector has exactly the factor $3^{r-1}$ because $N_j$ is a unit. The difference appears for every $r\ge1$. [Power cancellation and swap coefficients](Discriminant23ThreeOrder.lean)

For the separate quaternion mark on forward and reverse, use $+i$ and $-i$ on the right. For the readings $Q_+$ and $Q_-$, put $U=Q_++Q_-$ and $V=Q_+i-Q_-i$. Then $V+Ui=2Q_+i$. Multiplication on the right by $-i/2$ recovers $Q_+$, and $U-Q_+$ recovers $Q_-$. The factor $2$ is a unit modulo every power of $3$, so the two marks distinguish the orders there. [Lean right-mark inverse](Discriminant23ThreeOrder.lean)

The norm-$2$ and norm-$5$ quaternions from the two places over $73$ also give this pair of marks. The products in opposite orders are

$$
(i+k)(i+2k)=-3-j,\qquad (i+2k)(i+k)=-3+j.
$$

They have the common scalar part $-3$, and the difference of the two marks is $-2j$. Using them on the right gives $Q_+=(V-U(-3+j))j/2$, with $Q_-=U-Q_+$. The same recovery works in the quaternion ring modulo any odd modulus. The quaternion prime norms are $2$ and $5$, and the coefficient reduction can be modulo $73^r$ or $3^r$. [Lean products and inverse](Discriminant23ThreeOrder.lean) · [Ordered prime-power readings at $73$](../../quaternion-place-paths/QuaternionPrimePowerPaths.lean)

The coefficient Fourier transform has an exact cancellation of the same kind. Adding the same offset $h$ to three labels adds $(3h,0,0)$ to their Fourier readings. The two phase readings retain the difference signal. The sextic's class weights $(-2,1,1)$ give $(0,-3,-3)$, so in the normalized reading they are $(0,-1,-1)$, including over the coefficient ring at $3$ when the division is done before reduction. Keep the constant reading alongside the phases when recovering all labels. [Lean shared-offset and class-weight identities](Discriminant23ThreeOrder.lean)

## The finite volume

Write $q=|R/\mathfrak m_R|$ and let $e$ be the valuation of $3$ with a uniformizer of $R$ assigned value one. Then $v(\delta)=e/2$. The diagonal form gives $|O/A|=q^{3e/2}$. The upper unitriangular groups have independent entries above the diagonal modulo $3$, so their index is $q^{(3e/2)\binom n2}$ in rank $n$.

For the general linear groups, the kernel of reduction modulo $3O$ is $1+3M_n(O)$ for both $\mathrm{GL}_n(O)$ and $\mathrm{GL}_n(A)$. In fact the conductor gives $3O\subset A$, and the inverse of $I+3N$ is again congruent to $I$ modulo $3O$. This kernel and the unit lifting from the two quotient rings give

$$
[\mathrm{GL}_n(O):\mathrm{GL}_n(A)]
=\frac{|\mathrm{GL}_n(R/3R)|^3}{|\mathrm{GL}_n(D)|}.
$$

The map from $D$ to $R/3R$ taking the first coordinate has square-zero kernel of size $q^{e/2}$. The two factors have the same residue field $k$. A surjection of commutative rings that reflects units lifts every invertible matrix. Over each invertible matrix in the image, the lifts have one independent choice from the scalar kernel per entry. Lean proves this counting rule. It applies to $R/3R\to k$ and $D\to k$, whose kernels have sizes $q^{e-1}$ and $q^{3e/2-1}$. Counting the independent columns over $k$ then gives

$$
[\mathrm{GL}_n(O):\mathrm{GL}_n(A)]
=q^{(3e/2)n^2}\prod_{i=1}^n(1-q^{-i})^2.
$$

The same index holds in the quotients by $1+3^jM_n(O)$ for every $j\ge 1$. For any subgroup of the ambient group, its index over the intersection with the order group is at most this value, by the injection of coset sets. Summing the logarithm of the bound over $w\mid3$ gives at most $\tfrac32[B:\mathbb Q]n^2\log 3$. This is the cost per rank-$n$ factor when a finite volume enters a comparison through its logarithm. The degree of $B$ and the ranks in Liu's chain grow polynomially in $x$, and $a=xb$ grows faster than every fixed power of $x$. The logarithmic cost of this lattice restriction fits in an error of order $fa$ even if it is charged once per lift. [Lean matrix-count lemma](Discriminant23ThreeOrder.lean) · [Liu, §§6 and 8.7](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=16)

## Which part of Liu's calculation this addresses

The conductor $M$ and the principal level $M_{\mathrm{lev}}$ enter in different places. Liu chooses $M_{\mathrm{lev}}=p_0p_1$ from auxiliary split primes of size greater than $b^{10}$. In particular, the original principal level is prime to $3$. His Frobenius gain in (27) vanishes at primes splitting in $k_0$, which includes $3$. For the sextic extension, the change at $3$ enters through the integral coefficient operators used in the finite models. The explicit congruences above measure the restriction on those operators and give the corresponding index. [Liu's level choice, §7](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=23) · [Local gain, §8.7](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=35)

The index accounts for changing the finite coefficient stabilizer. Restricting that group at $3$ changes the level of the spaces used in the comparison. The upper and lower bounds still need the ordered maps on the same weighted Weyl columns, with the mixed action included wherever the split labels differ. [Weighted derivative comparison](discriminant23-jet-determinant.md) · [Liu's Hecke edge calculation, §§21.6–21.7](https://hexagonmath.org/pdf/2611.01218v1#page=282) · [Lean replay](discriminant23-three-order-replay.txt)
