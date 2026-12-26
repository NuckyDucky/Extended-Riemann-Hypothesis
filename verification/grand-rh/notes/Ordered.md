# The moving quaternion frame and the two Δ channels

I keep the ordered factors until I know what the reading has to preserve. My frame may move. My multiplication order stays fixed. In the Hamilton quaternions the sphere of square roots of $-1$ is the sphere of unit imaginary vectors. In real-first coordinates set

$$
 R(t,x,y,z)=(t,z,x,y),\qquad C(t,x,y,z)=(t,-y,-x,-z).
$$

Both imaginary matrices are rotations, so they preserve dot and cross products and hence Hamilton multiplication. They satisfy $R^3=C^2=1,\ CRC=R^2$. The only imaginary vectors fixed by R are multiples of $(1,1,1)$, and C negates that line. The sphere is invariant although no point is fixed by both. C is an automorphism. Hamilton conjugation reverses multiplication.

On the plane of vectors $(0,a,b,-a-b)$, left multiplication by $q=(x,y,y,y)$ sends the first two imaginary coordinates to

$$
 \begin{pmatrix}x-y&-2y\\2y&x+y\end{pmatrix}\binom a b .
$$

For $x^2+3y^2=1$ the determinant is one, so the Euler polynomial is $1-2xX+X^2$. Every trace in $[-2,2]$ occurs. The quadratic relation $q^2=2xq-1$ gives the traces of powers by the same recurrence. R fixes q and C changes the sign of y. [Frame.lean](../Frame.lean) proves these statements with the plane coordinates and trace score. This realization does not supply a common Galois action on the Δ eigenvectors.

## One ordered pair

Take one local pair $z,\bar z$ with sum t and product d. Write $c=e^{-i\pi/3}$, and keep both quaternion slots

$$
 A=cz+c\bar z\,\mathbf j,\qquad F=c\bar z+cz\,\mathbf j .
$$

A plus sign selects A and a minus sign selects F. The choice of c and of packing is part of the experiment. Exchanging the two local eigenvalue names flips every sign at that prime together. There is no shared choice of eigenvectors between different primes.

The pair supplies its own third factor $N_0=AF-FA$. In this frame the normal travels with both inputs. The identities are

$$
 \Re(AF)=\Re(FA),\qquad
 \Re(AFN_0)=-\Re(FAN_0)=t^2(t^2-4d)=T.
$$

Changing the order with the normal held fixed negates T. Relabel both inputs and rebuild their normal and the two sign changes cancel. This is an order-sensitive observable in a common frame. It does not assign an intrinsic clockwise direction to an unordered pair. [Signs.lean](../Signs.lean)

## Reading the discriminant −23 cubic

Use raw $t=\tau(p),d=p^{11}$ here. For $p\ne23$, their reductions are those of the standard representation for the splitting field of $X^3-X-1$. This is the external arithmetic input. [Serre, §3.4(b)](https://www.college-de-france.fr/sites/default/files/media/document/2023-11/Jean-Pierre%20Serre_Une%20interpr%C3%A9tation%20des%20congruences.pdf#page=9)

Write $M=\Re(F^2A+A^2F)=-t(d+t^2)/2$. In $\mathbb F_{23}$ let $U=-T/3,\ V=(U-M)/5$. The two indicators can then be lifted to 0 or 1 as ordinary integers.

| Class | $(t,d)\bmod23$ | U | V | Old weight divided by $\log p$ | Primes through $2^{20}$ |
|---|---|---:|---:|---:|---:|
| Three-cycle | $(-1,1)$ | 1 | 0 | +1 | 27,316 |
| Transposition | $(0,-1)$ | 0 | 0 | 0 | 41,090 |
| Completely split | $(2,1)$ | 0 | 1 | −2 | 13,618 |

For this cubic the standard trace is the number of roots modulo p less one. The determinant is the permutation sign, which agrees with $p^{11}\bmod23$ by quadratic reciprocity and Euler's criterion, including the separate square class of 2. Thus $U-2V$ recovers the signed old weight. [Transport.py](../checks/delta/Transport.py) checked all 82,024 unramified primes in range against the ordered Perrin reading $-23 B_p^2\bmod p$, where $B_0=B_1=0,B_2=1,B_{k+3}=B_{k+1}+B_k$, testing $9\bmod p$ first. [Exact results](../checks/delta/Transport.json) · [Higher precision lemma](../Lift.lean) · [Audit of prime powers](../checks/delta/audit.json)

The raw power traces start at $2,t$ and satisfy $a_{m+2}=t a_{m+1}-d a_m$, so reducing both t and d carries every power through the same recurrence. The normalized second power $x=t^2/d-2$ reduces to $-1,-2,2$ in table order. If its residue is b, then $C_{23^r}(x)\equiv b\bmod23^{r+1}$ in the 23-local integers, where $C_0=2,C_1=X,C_{m+2}=XC_{m+1}-C_m$. Indeed $C_{23}(b)=b$ and $23\mid C_{23}'(b)$ by the recurrence. A Taylor expansion at b gains one factor of 23 at every step. Composition multiplies indices by the identity $C_m(z+z^{-1})=z^m+z^{-m}$. [Lift.lean](../Lift.lean) takes the congruence as input. Precision gained in this way concerns different power indices.

## Keeping the successive powers

There is a different experiment using $Q_m=(cz)^m+(c\bar z)^m\mathbf j$. Put $B_m$ here for the sum over the two coherent labellings of $\Re(Q_1Q_2Q_m-Q_mQ_2Q_1)$, distinct from the Perrin sequence. Then

$$
 B_3=\tfrac32d(t^2-4d)(t^2-d),\qquad B_4=tB_3 .
$$

For $a+b\mathbf j$ the two complex coordinates are recoverable. Left multiplication by $c^m$ multiplies both by $c^m$. Right multiplication multiplies the second by $\bar c^m$, giving a pair $u,\bar u$. All such imaginary parts lie in one plane and the skew, minus twice the determinant of the three imaginary rows, vanishes. In the left construction expanding that determinant gives the two displayed identities. [The integer determinant check](../checks/delta/ordered.py) uses this skew. The ratio gives the exact signed trace for raw Δ because $p^{11}$ and $4p^{11}$ cannot be integer squares. Reduction first would lose it. In the test range $B_4$ vanished modulo 23 at every unramified prime and $B_3$ vanished at 40,934. Multiplying the clock on the right would also flatten the skew. [Words.lean](../Words.lean)

Write $E_z(X)=1-tX+dX^2$, $E_{z^3}(X^3)=1-(t^3-3dt)X^3+d^3X^6$ and $H_z(X)=1+tX+(t^2-d)X^2+tdX^3+d^2X^4$. The same construction gives

$$
 H_z(X)\sum_{k\ge0}(-1)^k B_{k+3} X^k=B_3,\qquad
 E_z(X)H_z(X)=E_{z^3}(X^3).
$$

After unitary normalization $d=1$, multiplying the polynomials $H_{z_p}(p^{-s})$ over primes gives $L_1(s)L_1(3s)/L_3(3s)$ for $\Re s>1$, with $L_j=L(s,\mathrm{Sym}^j\Delta)$. The correction is analytic and nonvanishing for $\Re s>1/3$. The continued product retains every Δ zero there with its multiplicity. [Product.lean](../Product.lean) proves the general correction statement from unit parameters and the input Euler product.

To see the recurrence, each coordinate of $Q_m$ is a linear combination of powers of the four numbers $cz,c\bar z,\bar c z,\bar c\bar z$. Their reciprocal characteristic polynomial is $H_z(-X)$, by $c+\bar c=1$. The skew is linear in the last slot and $B_0=B_1=B_2=0$. This proves the series identity, including repeated roots. Multiplying by $E_z$ completes both triples of cube roots. For $d=1$ the two additional cube parameters $z^3,\bar z^3$ give precisely the numerator of the reciprocal symmetric-cube factor after removing $z,\bar z$. Absolute convergence of their product correction follows from $\sum_p p^{-3\Re s}<\infty$. The equality on $\Re s>1$ then specifies continuation into $\Re s>1/3$. I use the automorphy inputs in [Tower](Tower.md).

## Signs at several addresses

Fix one prime, one labelling $z,\bar z$, one clock $c=e^{-i\pi/3}=a+ib$, and set
$x+iy=z,\ t=2x,\ d=|z|^2,\ D=4d-t^2=4y^2$.
A letter $(m,s)$ places $z_s=x+isy$ first in

$$
 Q_m^s=(cz_s)^m+(c\overline{z_s})^m j .
$$

Keep the whole ordered list. Relative choices at different slots define the experiment. Relabelling the prime flips every sign together. A scalar readout can sum over these two labellings, retaining relative choices. Reversing a word reverses the list of **pairs**, including the addresses. For several primes take independent flips per prime. A fixed clock and chart are part of this construction. The simultaneous Hamilton frame changes in [Words.lean](../Words.lean) preserve all the product real parts.

## Reading the examples at addresses 1,2,3

Write $S$ for the sum over both labellings of $\Re(q_1q_2q_3-q_3q_2q_1)$. It negates on reversal and is unchanged on a coherent flip. For $(1,r),(2,s),(3,u)$ one gets

$$
 S_{123}(r,s,u)=\tfrac32 D(d-t^2)\,su
 \begin{cases} d&r=s,\\t^2-d&r\ne s.\end{cases}
$$

Indeed write $c^m=a_m+i b_m,\ z^m=X_m+iY_m$. The imaginary row is
$E_m+sO_m=X_m(b_m,a_m,b_m)+sY_m(a_m,b_m,-a_m)$.
The skew is −2 times the determinant of the rows. Summing both signs retains only terms with an even number of O rows and doubles them. The E rows span a plane. At 3, $b_3=0$ and the $O_1,O_2,E_3$ determinant vanishes. The two surviving terms give

$$
 8 b^2 uY_3(rY_1 X_2-sX_1Y_2),
 \qquad Y_3=y(t^2-d),\quad X_2=x^2-y^2,\quad Y_2=2xy.
$$

This proves the formula including zeros.

Let $B=S_{123}(+++)$ and $h=t^2/d-1$ for $d>0$. Reset the addresses to 1,2,3 in each successive window. In units of $B$ when nonzero, the values are

| Signs | Readout |
|---|---|
| +++ or --- | 1 |
| --+ or ++- | −1 |
| +-- or -++ | h |
| +-+ or -+- | −h |

Thus $+-+-$ gives $(-h,-h)$, while $++--$ gives $(-1,h)$. This sliding operation reuses a letter at different exponents. It differs from taking subproducts of one fixed assigned tuple. For known $t^2/d$, lengths at least three and four distinct readouts, each window recovers both adjacent sign products. Overlap then recovers the list up to simultaneous flip. At $t^2=d$ or $D=0$ every value vanishes. At $t=0$ the ratio is $ru$, and at $t^2=2d$ it is $su$. For integer $t=\tau(p), d=p^{11}$, the square obstruction in Words.unsquared rules out $t^2=d,4d$. Odd p has odd valuation in $2d$, and $\tau(2)^2=576\ne4096$. No global nonvanishing of $\tau$ is needed or asserted.

A separate edge measurement works even at $t=0$. At common exponent 1 the squared distance between consecutive letters is $D(1-rs)$, by subtraction of the two packed components. For $D>0$ this determines every transition. At $D=0$ the labels coincide.

## Signs at one address

When I repeat the first slot instead, let $H=\Re(A^3+F^3)$ and use M above. Direct multiplication gives $H=t(3d-2t^2)/2,\ M=-t(d+t^2)/2$, so $2(H-2M)=5dt$. The contrast $\Re(AFAF-A^2F^2)$ is the same T as the ordered normal reading, by cyclicity. At a unitary prime power, apply the slot to $z^m$ and hold the clock fixed. Then $d=1$ and the paired scalar of a word w is $E_w=-2(\Re W_w+\Re W_{-w})$. Hence

$$
 E_{--+}=3\chi_1+\chi_3,\qquad E_{+++}=\chi_1+2\chi_3,\qquad
 (E_{--+}+2E_{+++})/5=t^3-t .
$$

Here $\chi_1=t,\chi_3=t^3-2t$. This is the coefficient used in [Energy](Energy.md). I keep the same local labelling throughout a word, and allow independent flips at different primes. [SignClasses](SignClasses.md) proves what survives these operations at arbitrary length.
