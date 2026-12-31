# Field costs for the ordered roots

This specializes arithmetic in Paper.pdf §§3–5, 11–15, 17 and 20, conditional on the paper's tensor and circuit results. Take \(f(T)=T^3-T-1\), distinct roots \(x,y\), \(z=-x-y\), \(K=\mathbf Q(x,y)\), \(b=\log q\) as in §3.6 and \(c=b/6\). One symbol carries **\(b\)** in log cardinality and contributes **\(c\)** to balanced log width. The matching terms at multiplicity \(m\) are \(mc\). No charge of \((\log 23)/m\) is forced by the operations below.

## Integral coordinates

The rational root test and nonsquare discriminant \(-23\) give degree six, with all ordered pairs of distinct roots as embeddings. The relations
\[
 x^3=x+1,\qquad y^2=1-x^2-xy
\]
give a basis \(E=(1,x,x^2,y,xy,x^2y)\) of \(R=\mathbf Z[x,y]\). Its trace Gram determinant is \(-23^3\), by the multiplication table in FieldCosts.py or by the quadratic step of relative discriminant \(4-3x^2\) and norm \(-23\). Put
\[
 D=(x-y)(x-z)(y-z)=3+2x-2y+6x^2y,\qquad D^2=-23.
\]
In the maximal order \(O\), \(DO/23O\) has dimension three over \(\mathbf F_{23}\) by the norm of \(D\). This square-zero ideal is in the trace radical since multiplication by each of its elements times any element is nilpotent modulo 23. Hence \(23^3\mid\operatorname{disc} O\) by Smith reduction of the trace matrix. The index formula gives \(R=O\).

For \(v=C(x)+yB(x)\) with both degrees at most two, use its two values above fixed \(x\). Then
\[
 B(x)=\frac{v_{xy}-v_{xz}}{y-z},\qquad C(x)=\frac{y v_{xz}-z v_{xy}}{y-z}.
\]
Interpolating at all three \(x\)'s gives coefficient weights \((x^2-1,x,1)/f'(x)\). Thus the trace-dual basis is
\[
 E^\vee=D^{-1}(-z(x^2-1),-zx,-z,x^2-1,x,1).
\]
Its numerators form a unimodular basis by \(z=-x-y\), giving codifferent \(D^{-1}O\). Another source of a 23 is to take products of the cubic basis with \(1,(1+D)/2\). Linear disjointness gives the Kronecker trace matrix with determinant \((-23)^5\), hence **index 23**. Using \(E\) avoids both this suborder and trace inversion inside the circuit.

Let \(T(v)=\max_\sigma|\sigma v|\), \(U(v)=\|\operatorname{coord}_E(v)\|_\infty\). Then
\[
 T(v)\le8U(v),\qquad U(v)\le(4/3)T(v).
\]
Indeed the real root \(\rho\) lies between \(5/4\) and \(4/3\), and the other moduli equal \(\rho^{-1/2}\). The direct row sum is \((1+|x|+|x|^2)(1+|y|)<8\), separating real and nonreal \(x\). For the reverse bound use \(x^2-1=1/x\) in the dual. The largest row sum is
\[
 \frac{1}{\sqrt{23}}\max\{6,2(\rho+2/\sqrt\rho),2(1/\rho+2\sqrt\rho),2(1+\rho^{3/2}+\rho^{-3/2})\}<4/3
\]
using \(\rho^3=1+\rho\). Integral tables give \(U(hv)\le4U(v)\) for all six automorphisms and \(U(vw)\le17 U(v)U(w)\) by absolute row sums. In embedding norms conjugation is an isometry and products need no factor 17.

## Places and prime choice

Modulo 23, \(f=(T-3)(T-10)^2\). The pairs \((3,10),(10,3),(10,10)\) give degree-one primes. Since \(D^2=-23\) forces even ramification, these exhaust the degree with \(e=2\) each. No other prime ramifies. Each complex place and each place over 23 has weight \(1/3\) in (4.4). At unramified primes (3.3) gives the following table when the class matches \(h^{-1}\). Otherwise the selected sum is zero.

|class|places|residue degree|weight each|places with specified element|sum|
|---|---:|---:|---:|---:|---:|
|identity|6|1|1/6|6|1|
|transpositions|3|2|1/3|1|1/3|
|three-cycles|2|3|1/2|1|1/2|

Each last entry times the class density gives \(1/6\). The inverse matters for choosing the place for a three-cycle. Test primes in §5.3 eventually exceed \(m\), excluding 23 and fixed \(q\). Under extensions in §11.2 the weights above one place sum back to its original weight by the local degree formula.

An arithmetic example passing \(q\ge1000\) and \(q>128\) in §§20.1–2 is
\[
 q=1867,\quad \alpha_0=-2-2x-2x^2-2y-2xy+x^2y,\quad N_{K/\mathbf Q}\alpha_0=1867.
\]
The roots mod \(q\) are \(906,1392,1436\). The prime \((\alpha_0)\) picks \((1392,906)\), lifting to \((1782510,1498240)\) mod \(q^2\), where \(\alpha_0\equiv673987\pmod{q^2}\). The smaller example 59 splits but fails those size tests. Neither example certifies every unspecified sufficiently-large threshold.

All split prime factors here are principal. An integral ideal \(I\) in the three complex coordinates has covolume \(2^{-3}\sqrt{23^3}\,NI\). The ball \(\sum |z_i|\le t\) has volume \((2\pi)^3t^6/6!\) by polar coordinates. If the half-radius ball exceeds the covolume, two points coincide modulo \(I\), giving a nonzero \(a\in I\) with \(|Na|\le(t/3)^6\). Choose this below \(4NI\) since \(720(4/\pi)^3\sqrt{23^3}/6^6<4\). The integral ideal \((a)/I\) cannot have norm 2 or 3 since \(f\) has no root over either prime field. Thus \(I=(a)\). For arbitrarily large split primes take a primitive integral element of \(K\) with minimal polynomial \(P\) and constant \(a_0\ne0\). For any finite list including ramified and index primes, let \(M\) be their product. Then \(P(a_0 M t)/a_0\) is integral and 1 mod \(M\), with absolute value exceeding one for large integer \(t\). A prime divisor gives a degree-one prime, hence complete splitting by Galois symmetry.

CRT gives \(O/q^j O\simeq(\mathbf Z/q^j)^6\). Only **one** factor \(O/(\alpha^j)\) is used for digits. The map from rational integers has kernel \(q^j\mathbf Z\) by \(e=1\) and is onto by cardinality. Equivalently evaluate \(E\) at the six lifted ordered pairs. The squared determinant is \(-23^3\) modulo \(q^j\), a unit. In §§5,13 the low leg copies one residue with at most \(q\) possibilities. Exact copies retain distinct basis labels even when residues coincide.

## Width, tensor norm and exact extraction

Use \(B=4/3\) for the balancing constant. In the three complex places ordered by which root is real, the unit logs of \(x,y,z\) are \((3/2)\log\rho\,(e_i-\mathbf1/3)\). They are units since their product is 1. For a generator of \((\alpha)^j\), subtract \(cj\) from each log. The result has sum zero. Divide its negative by \((3/2)\log\rho\) and round to integer exponents. After projection to sum zero, each rounding error has modulus at most \(2/3\). Thus
\[
 B^{-1}e^{cj}\le|\sigma\beta_j|\le Be^{cj},\qquad(\beta_j)=(\alpha)^j
\]
with \(\beta_0=1\) and \(\alpha=\beta_1\) after balancing. Rounding the coordinates of \(v/\beta_j\) in §3.6 gives representatives of size at most \(4Be^{cj}\), since the error box has radius \(1/2\). The intermediate division uses only a denominator dividing \(q^j\) by the adjugate of multiplication. Translation invariance with fixed ties makes this a function of the residue.

For (14.4), \(A=\lfloor\sqrt{\log m}\rfloor\), \(y=Y_0+\beta_mY_1\) has
\[
 T(y)\le4B(1+B)e^{c(m+A)}.
\]
This verifies (5.2) with overhead \(cA+\log(4B(1+B))=o(\log m)\). Reduction modulo \(\alpha^m\) and exact division recover both labels, giving exactly \(q^{m+A}\) possibilities per unrestricted lane. For any log width \(H\) a general alphabet bound is \((1+(8/3)e^H)^6\). Conjugation changes neither count nor \(T\).

Equation (4.4) uses coefficient norms in tensor bases. By (4.3) an integral tensor has \(B_v\le H\) at every finite place, so dropping unselected places including 23 is safe in the upper bound on selected savings. Had a scalar \(D^{-r}\) been needed, its finite contribution at 23 in (4.3), weighted and summed, would be \(\lambda r(\log 23)/2\) since \(|D|_v=23^{-1/2}\). For \(23^{-r}\) it would double. Under normalization by \(tN\) this is divided by \(tN\) and stays significant if \(r\) is proportional to \(tN\). An integral label copied by a basis map has neither cost.

For fixed sensor data the Euclidean cardinality overhead in Lemma 11.1 vanishes as \(t\to\infty\), of order \(O(\log(2+t)/t)\). The surviving (11.2) contribution per sensor after division by \(tN\) is bounded by
\[
 \bar k h_z+\bar k\log(eD_f/\bar k)
\]
with zero at \(\bar k=0\). Infinite weights sum to one. Adding a constant \(L\) to a log width costs \(\bar k L\) here. The first gain in §12 is \(mc+m^\xi\) and (12.2) is \(mc-1+(r_1/12)B_0\). These compare directly to (5.2).

For the §12.3 auxiliary box let \(R=e^{C_1m}\). The norm of a nonzero difference is at most \((16R)^6<\ell\) for \(\log\ell\ge m^2\), proving injectivity at one place above \(\ell\). With \(B'=m^3\) copies and \(M\le e^{6cm+o(m)}\) possible values of \(w=h(y)\), the common index \(s\le B'M+1\) gives \(U(sw)\le e^{7cm+o(m)}\). Choosing \(C_1>7c+1\) puts all translates in the enlarged radius \(R(1+e^{-m})\). The log cardinality ratio is \(O(e^{-m})\) by counting six intervals. The shared index costs \(O(m)/B'=O(m^{-2})\) per copy on the bounded segment. The interpolation and Vandermonde inversion here are characteristic-zero **geometric** restrictions. Their denominators can depend on the alphabet. They do not enter a finite-place integral map.

## Splits and corrections

For Lemma 15.1 let \(L=\lceil e^{H+g}\rceil\), \(g\ge1\). A uniform box \(x_A\in[0,L-1]^6\) has log cardinality \(6\log L\), and \(x_B=x-x_A\) gives
\[
 T(x_A),T(x_B)\le9e^{H+g},\quad
 \log|\mathcal X_B|\le6\log(L+(8/3)e^H)\le6\log L+16e^{-g}.
\]
Indeed each original coordinate has modulus at most \(\lfloor(4/3)e^H\rfloor\). Thus the proof gives error at most
\[
 6\log L\int(\min(h_A,h_B)-h_U)_+\,d\mu+16\pi e^{-g}\operatorname{rad}(B_{\rm poly})
\]
since half arc length has mass \(\pi\). This uses the additive lattice modulo \(L\), valid even when \(23\mid L\). In §17.3.4 the low coefficient multipliers \(\beta_j\alpha^{e-m}\) have ideal exponent \(j+e-m\ge0\) and log width at most \(cj-(m-e)c+(1+m-e)\log B\) for \(0\le e\le m\). Including coefficient and sum bounds in §17.4 gives \(cj+O_q(m\log^2m)\).

In §20.2 a log width \(H\) gives at most \(12(1+\lfloor\log_2((4/3)e^H)\rfloor)\) signed bit positions. Coefficients \(\pm2^r E_i\) have log width at most \(r\log2+3\log B\). For \(k=\lceil m(\log m)^3\rceil\), \(r_0=\lfloor m^\xi\rfloor\), \(\gamma=\beta_{r_0}\), \(\eta=cr_0\), a pad \(A'\) of size at most \(4Be^c\) gives
\[
 T(L_{A'})=T(\gamma\,\mathrm{bit}+A')\le5Be^\eta.
\]
The residue determines the entire pad. With \(v_0=1/(100qk)\), \(s_i=d_0v/8\), two geometric sums give \(\sum_i1/s_i\le3200qk m^\xi\) per scalar bit. Multiply by \(1+\eta+\log(5B)\) before the sector integral. With the seed sector bound this gives \(O_q(nkm^{2\xi}\operatorname{polylog}m)\) in (5.3) for one digit.

For (20.3) the scaled letter count is \(d_e=2mD_c\le2k\). For \(j\ge N/2\), \(N=\lfloor m^{1+2\xi}\rfloor\), one has \(r_0d_e/j=O(m^{-\xi}\log^3m)=o(1)\). Thus the fraction is integral with
\[
 (\beta_j/\gamma^{d_e})=(\alpha)^{j-r_0d_e},\quad
 \log|\sigma(\beta_j/\gamma^{d_e})|\le cj-d_e\eta+(1+d_e)\log B.
\]
At least \(m\) scaled letters in a correction are pads. The §20.4 path estimate gives \(\log T(R_e)\le(d_e-m)\eta+k\operatorname{polylog}m\) for nonzero outputs, including \(O_q(k)\) from the letter constants. Even after the signed bit coefficients, grouped coefficients and term count, the combined correction has size at most
\[
 \exp(cj-m\eta+O_q(k\operatorname{polylog}m))=o(e^{cj}).
\]
This uses fixed \(\xi>0,q\), hence \(m\eta\asymp_q m^{1+\xi}\). The tag calculation may invert the reduced conjugate of \(\gamma\) at \(p\ne q\) since its norm is \(q^{r_0}\). The free read modulo \(\alpha^N\) uses integral letters and never inverts \(\gamma\) (Table 20.1).

## The two carries and the normalized rate

In §14.3 the digit carry \(C_j\) is obtained by dividing a difference already in \((\alpha)^j\) by \(\beta_j\) and reducing modulo \(\alpha\). It depends on the outer labels and earlier digits and shares. This requires no relation \(\beta_{j+1}=\alpha\beta_j\). The carry in (14.5) is a different, exact algebraic integer.

Use \(L_*=\lceil\exp((\log\log m)^2)\rceil\), \((j_1,j_2,j_3,j_4)=(m,\lceil N/2\rceil,N-L_*,N)\). Write \(H_i\) for the log overhead above \(cj_i\) of the original circuit output. At \(j_i\le j<j_{i+1}\), \(\beta_j/\beta_{j_i}\) is integral and costs at most \(c(j-j_i)+2\log B\). It acts additively modulo \(\alpha^N\) even if noninvertible there. At test primes conjugation and reduction preserve the scalar multiplication identity. The three lifted shares \(U_a\) have sizes at most \(4Be^{cN}\). Consequently
\[
 T(C)=T\left(\frac{y-\sum_j z_j-\sum_{a=1}^3 U_a}{\beta_N}\right)
 \le B\left[4B(1+B)e^{-c(N-m-A)}+12B+
 B^2\sum_{i=1}^3 e^{H_i}\sum_{j_i\le j<j_{i+1}}e^{-c(N-j)}\right]=:S.
\]
The first block has \(H_1=m\operatorname{polylog}m=o(N)\) and minimum gap at least \(N/2\). The second has \(H_2=\operatorname{polylog}m=o(L_*)\) and gap at least \(L_*\). Both contributions vanish by a geometric sum. For the last, \(H_3=\operatorname{polylog}(L_*+\log m)=O((1+\log\log m)^C)\) for a fixed exponent, and the sum is at most \(1/(e^c-1)\). Hence
\[
 \log|\mathcal C|\le6\log(1+(8/3)S)=O_q((1+\log\log m)^C)=o(A).
\]
By (14.6) and the other §14.4 error bounds, division by \(m\) yields
\[
 \frac{e(T_{\rm family})}{m}\ \ge\ \frac{A\Delta}{100}\frac{b}{m}-o_q(A/m).
\]
Here \(\Delta=(3/\sqrt{10}-2/\sqrt5)/2\) is the aperture measure of §13. An additive constant paid once costs \(O_q(1/m)=o_q(Ab/m)\). Paying it on every digit without either geometric attenuation or a cancellation would be different. Section 3 fixes \(b=\log q\), \(m=q^u\asymp X^{1/2-\delta}\), \(\xi=\delta/1000\). These comparisons do not assert a uniform estimate with growing \(q\) or identify \(b\) with a parameter from a separate sieve.

## Evidence

Paper.pdf SHA256 95AF7EAE4661B66B4A4B2E21CA84F96DCB7558A5CDE6B7EF7611898BEA903AC1 and its companion Paper.txt supply the cited formulas. FieldCosts.py reproduces FieldCosts.json using integer arithmetic for multiplication, trace, duality, determinants, the six automorphisms, and the split and lifted prime example. The engine's erh437 snapshot d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb supplied FieldTarget.discriminant23_galois_group and the related FieldTarget.discriminant23_galois_field_finrank in DedekindDiscriminant23Field and DedekindDiscriminant23Quadratic. These support the group and degree context only. The present basis, cost estimates and application are written mathematics, with no Lean build or transitive audit claimed.

