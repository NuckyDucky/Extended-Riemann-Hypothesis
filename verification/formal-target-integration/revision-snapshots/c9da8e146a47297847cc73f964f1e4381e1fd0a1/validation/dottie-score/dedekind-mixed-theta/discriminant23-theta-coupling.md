# Ordered theta coefficients in the discriminant −23 sextic

Let $L$ be the splitting field of $X^3-X-1$. Use an abelian auxiliary field $B$ containing the quadratic subfield of $L$, a primitive cube root $\xi$, and an auxiliary imaginary quadratic field $k_0$ disjoint from $L$. Put $E=LB$. The relative group over $B$ has order three. A generator $r$ cycles the three roots. Write $c$ for the chosen complex conjugation and number the roots $\alpha,\beta,\gamma$ so that $c$ fixes $\alpha$.

The cubic coordinates are

$$
v_+=\frac{(\xi-1)\alpha+(\xi-\xi^2)\beta}{3},\qquad
v_-=\frac{(\xi^2-1)\alpha+(\xi^2-\xi)\beta}{3}.
$$

They are fixed by $c$ and are eigenvectors of $r$ with eigenvalues $\xi,\xi^2$. The coefficients of the cubic give $3v_+v_-=1$ and $v_+^3+v_-^3=-1$. Their cubes lie in $B$ and are fixed by conjugation. The positive Hermitian form on the coefficient basis $1,v_+,v_-$ is $\operatorname{diag}(3,1,1)$. A frame resolving this form consists of three copies of $1/3$ and one copy of each $v_\pm$. The frame is integral at primes away from $3$. [Cubic coordinate identities](Discriminant23CubicUnit.lean) · [Frame computation](Discriminant23ThetaCoupling.lean)

## The three coefficients in the positive pairing

Fix a coefficient place $P$ above a prime $p$ inert in $k_0$ and unramified in $E$, away from $3$ and $23$. Use the trace resolution on the CM base $B/k_0$ at a prime where its unit lattice is self-dual. Write $\rho$ for reduction and $g$ for arithmetic Frobenius at $P$. At odd depth $e$, the base trace resolution selects output labels $\sigma$ with the same restriction to $B$ as $g^ec\tau$. Within the selected fiber write $\sigma=\sigma_0r^j$, $0\le j<3$, and $w=\rho(\sigma_0(\xi))$. [Liu, §8.2, equation (18)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=27) · [Ordered residue formula](Discriminant23OrderedResidue.lean)

For an embedding $\tau$, recovering the $v_\pm$ coefficients from the three root values uses Fourier coefficients $1/(3\tau(v_\pm))$. Set $a_\pm=\rho(g^e\tau(v_\pm))$ and $b_\pm=\rho(\sigma_0(v_\pm))$. Their cubes agree because $g^e\tau$ and $\sigma_0$ act the same on the conjugation-fixed cubes in $B$. Put $u=3a_+b_+$ and $v=3a_-b_-$. Then $uv=1$ and $u^3+v^3=25$. Including the three constant copies, the three coefficients with the positive frame in both factors are

$$
K_j=\frac{1+u w^j+v w^{2j}}{3},
\qquad K_0K_1K_2=\frac{23}{27}.
$$

Thus all three coefficients survive in the residue field. Rescaling individual labels by units preserves this support. Lean also instantiates the calculation in the actual residue field at **every** place of $L$ over $193$, using $w=84$. [Product and support](Discriminant23ThetaCoupling.lean) · [Actual roots at 193](Discriminant23ThetaCoupling193.lean)

## Recovering the three labels by painting

Keep the cyclic order $\sigma_0,\sigma_0 r,\sigma_0r^2$. The mixing matrix $K(u,v)$ in these coordinates has entries

$$
K(u,v)_{ij}=\frac{1+u w^{j-i}+v w^{i-j}}{3}.
$$

A Fourier transform in this order reads the constant sum and the two cubic phases. In these coordinates $K$ multiplies the three readings by $1,u,v$. As $uv=1$, its inverse is $K(v,u)$ over the same coefficient ring. The inverse uses the original labels, so there is no loss when all three mixed values are retained. A cyclic shift of the input leaves the constant reading alone and multiplies the other two by $w^2,w$ respectively. [Fourier inverse and label order](Discriminant23ThetaPaint.lean)

Lean also identifies the two phase coordinates with the zero-sum plane of the original labels. On that plane the matrix is $\operatorname{diag}(u,v)$ with determinant $1$. The full block has determinant $1$ as well. For an integral basis of the full block or of that plane, applying this map to the lattice preserves its finite-place index and its volume at each archimedean embedding. In particular, the complex volume multiplier for the underlying real lattice is $|uv|^2=1$. A covolume comparison on theta columns uses this calculation once those columns are identified with the lattice being transformed. [Full determinant and zero-sum plane](Discriminant23ThetaPaint.lean)

For complex readings at a reversible Super Zeta address, keep the constant reading and put the two phase readings in the existing quaternion slots. The ordered $j,k$ evaluations recover the slots. The inverse chart gives the original input, and the inverse mixing matrix recovers all three values there. The coefficient-ring theorem also preserves any ideal membership required of all three entries, including divisibility by a common prime power. Where all mixing entries are units, a diagonal column weighting commutes with the mixing exactly when its weights agree throughout the fiber. This is why the different derivative orders in (21) have to be checked on the recovered columns. [Quaternion chart proof](Discriminant23ThetaPaintChart.lean) · [Common divisibility and column weights](Discriminant23ThetaPaint.lean)

## The ordered mixed pairing

Swap $v_+$ and $v_-$ in the frame for the linear factor. Since $3v_+v_-=1$, this replaces the two Fourier coefficients $1/(3\sigma(v_\pm))$ by $\sigma(v_\pm)$. For the powered factor use the label $c\tau c$ in the original frame. It agrees with $\tau$ on $B$, and its reading of each $v_\pm$ is $(c\tau)(v_\pm)$. After Frobenius, take $\sigma_0=g^ec\tau$. The coefficient at $\sigma_0r^j$ becomes

$$
\frac{1+w^j+w^{2j}}{3}
=
\begin{cases}
1&j=0,\\
0&j=1,2.
\end{cases}
$$

This gives the full mixed polynomial $\sum_\tau z_\tau^{p^e}y_{g^ec\tau}$ from the base resolution and root phases. Both operations are permutations of the supplied coordinates. They work at every odd depth and preserve the original embedding label in the resulting polynomial. The construction can be applied separately at each matrix index in Liu's directions. [Mixed polynomial theorem](Discriminant23ThetaCoupling.lean)

There is also a polarization identity in the residue ring. Write $Q(f)=f^{p^e}f$ and $D_s=Q(L+sM)-Q(L)-Q(sM)$. For $s$ in the quadratic residue field with $s^p\ne s$, Lean gives

$$
(s^p-s)L^{p^e}M=s^p D_1-D_s
\qquad(e\text{ odd}).
$$

The divisor is a unit and is the same for every odd depth. This expresses the ordered mixed term algebraically in terms of pure Frobenius powers.

Liu obtains (19) from products of the same elliptic linear form in both factors. To use (23) on the recovered sextic columns, the mixed exponent must occur in an integral theta section with the required normalization. The derivative weights and the upper and lower covolume estimates have to use that same family. The residue identities specify the proposed exponent and its coefficients. The cofinal prime window bound in the sextic theorem remains an explicit premise. [Liu, §§8.4–8.5](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=30) · [Sextic criterion](Discriminant23OrderedSpectrum.lean#L88) · [Replay](discriminant23-theta-coupling-replay.txt)
