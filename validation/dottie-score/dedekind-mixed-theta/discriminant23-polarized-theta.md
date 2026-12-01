# An integral theta lattice for the sextic phase swap

Keep the fields \(B=k_0\mathbb Q(\zeta_M)\) and \(E=LB\) from the [cubic frame calculation](discriminant23-theta-coupling.md). Write \(\xi\) for a primitive third root of unity, and choose \(\eta=\sqrt3\) in \(B\). The field contains a fourth root of unity as well, so \(\eta\) is, up to sign, \(i(\xi-\xi^2)\). It is fixed by complex conjugation. The two cubic eigenvectors satisfy \(3v_+v_-=1\) and \(v_+^3+v_-^3=-1\). The swap \(J\) interchanges them and fixes the constant line. [Lean scale and frame identities](Discriminant23PolarizedTheta.lean)

## The lattice at three

In the local power basis \(1,\alpha,\alpha^2\) with \(\alpha\) the root fixed by the chosen conjugation, the swap is

$$
J(1)=1,\qquad J(\alpha)=\alpha,\qquad
J(\alpha^2)=4/3+3\alpha-\alpha^2.
$$

Indeed, write \(\Delta=(\alpha-\beta)(\alpha-\gamma)(\beta-\gamma)\), so \(\Delta^2=-23\). The identity

$$
\beta=\frac{2\Delta}{23}
+\frac{9\Delta/23-1}{2}\alpha
+\frac{3}{\Delta}\alpha^2
$$

translates \(J(\beta)=-\alpha-\beta\) to the displayed power-basis matrix. The power basis spans the integral lattice at primes above \(3\), since its trace determinant is \(-23\), a unit there. The trace pairing of the order is self-dual at those places, so integrality of trace puts every integral element in that order. The entry \(4/3\) therefore gives a denominator on this lattice. [Lean power-basis calculation](Discriminant23PolarizedTheta.lean)

Use the relative \(B\)-lattice

$$
\Lambda=\mathcal O_B\{1/\eta, v_+,v_-\}.
$$

In that basis the positive form \(3\oplus1\oplus1\) in the old Fourier coordinates becomes \(1\oplus1\oplus1\). The swap preserves \(\Lambda\). In this basis the columns for \(1,\alpha,\beta\) form a matrix of determinant \(\eta(\xi^2-\xi)\), with square \(-9\). The root span is the full integral lattice away from \(3\), by its trace determinant \(9\), and the determinant of the change is a unit there. At \(3\) the determinant from the integral power basis to the new frame has square \(23\), also a unit. Thus \(\Lambda\) and \(\mathcal O_E\) have the same relative determinant ideal at every finite place, and coincide away from \(3\). [Cubic frame and determinant proofs](Discriminant23PolarizedTheta.lean) · [Root trace lattice](liu-frobenius-trace-lattice.md)

## The theta section on the polarized lattice

Let \(\mathfrak A_B\) be the base polarized ideal with \(\mathfrak A_B\overline{\mathfrak A_B}\mathfrak D_{B/k_0}=\mathcal O_B\). Under \((x_0,x_+,x_-)\mapsto(\eta x_0,x_+,x_-)\), the lattice \(\mathfrak A_B\Lambda\) is the direct sum of three copies of \(\mathfrak A_B\), and the form traced to \(k_0\) is the sum of the three base forms. This gives a perfect period pairing from the base pairing. For the normalized base theta section \(\Theta_B\) use

$$
F_{\rm pol}(x)=\Theta_B(\eta x_0)\Theta_B(x_+)\Theta_B(x_-).
$$

The pulled-back period form is \(3H_B\oplus H_B\oplus H_B\) in the old Fourier coordinates. The product is invariant under \(J\). The shear \((x,y)\mapsto(x+Jy,y)\) then gives a normalized theta section on the doubled polarized lattice with the period law of that form under the shear. Lean checks the product period law and its transport by the shear. [Base polarization in Liu, §8.2](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=25) · [Lean period identities](Discriminant23PolarizedTheta.lean)

Since \(E/B\) is unramified at the finite places, the tower discriminant formula gives \(|D_E|=|D_B|^3\) and the same root discriminant. With the same auxiliary quadratic character, the positive period normalization \(\Omega\) in Liu's §8.2 therefore has the same value over \(B\) and \(E\). The constant scale \(\eta\) is part of the basis and period pairing above. [Liu's common scalar and period normalization](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=26)

## The constant coefficient at Frobenius depth

At a good inert coefficient prime, let \(\varphi\) denote \(p^e\)-Frobenius in the residue ring. For each powered label \(\tau\), the partner on \(B\) evaluates \(\eta\) at the image of \(\tau(\eta)\) under \(\varphi\). This follows from the base Frobenius congruence and \(c(\eta)=\eta\). Thus the constant contribution to the mixed exponent uses

$$
\varphi(\eta x)\bigl(\varphi(\eta)y\bigr)=3\,\varphi(x)y .
$$

This is the coefficient that the three copies of the old constant section supplied. The phase factors have the same coefficients as before. The equality holds before the further \(p^j\)-power in (19) and applies to both directions. At the auxiliary ramified prime \(d\), inertia at \(d\) also fixes this scalar in the residue calculation, so the constant-factor test is the same for its prescribed partner. The comparison here is of the reduced exponent coefficients. [Lean Frobenius identity](Discriminant23PolarizedTheta.lean) · [Liu, §8.4, equation (19)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=30)

For local expansions with the common normalizing scalar in (19), their exponent difference has coefficients divisible by \(\pi_p\) before multiplication by \(\varpi^{p+1}/p\). Liu's factorial estimate then puts its exponential in the integral power-series ring with constant term one. The integral prefactors, normalized to have constant term one as well, have integral ratios. This shows why the change of the constant factor preserves the specified local normal form. The multiplication test for arbitrary weighted derivative lattices still uses their individual scales. [Liu, §8.4, comparison of exponential remainders](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=31) · [Weighted test](discriminant23-jet-determinant.md#the-test-on-weighted-integral-columns)

## The multiplication order and its conductor

Put \(u=\eta v_+\), so \(u^{-1}=\eta v_-\). The element \(u^3\) lies in \(B\) and satisfies

$$
(u^3)^2+3\eta u^3+1=0.
$$

It is an integral unit, so \(u\) and \(u^{-1}\) are integral. The scaled lattice is the order

$$
\mathcal A=\eta\Lambda=\mathcal O_B\{1,u,u^{-1}\}=\mathcal O_B[u]\subseteq\mathcal O_E .
$$

For the trace dual of \(\mathcal A\), the trace matrix in this basis is three times the permutation matrix fixing \(1\) and exchanging \(u,u^{-1}\). The eigenvalues \(\xi,\xi^2\) of the cubic generator give trace zero for \(u,u^{-1},u^2,u^{-2}\), and the product \(uu^{-1}=1\) has trace three. Hence \(\mathcal A^\vee=(1/3)\mathcal A\). The maximal lattice is trace self-dual since \(E/B\) is unramified. Thus \(z\mathcal O_E\subseteq\mathcal A\) holds exactly when \(z\mathcal A^\vee\subseteq\mathcal O_E\), which is equivalent to \(z\in3\mathcal O_E\) because \(1\in\mathcal A\subseteq\mathcal O_E\). The conductor is \(3\mathcal O_E\). Lean also checks the order multiplication and the direct inclusions \(3\alpha,3\alpha^2\in\mathcal A\). [Lean unit and multiplication proofs](Discriminant23PolarizedTheta.lean)

For a principal level divisible by \(3\), the matrices congruent to the identity at that level act integrally on copies of \(\Lambda\). The conductor puts both the entries of such a matrix and the entries of its inverse in \(\mathcal A\). The same holds for the \(J\)-conjugated actions because \(J\) preserves \(\Lambda\). This supplies the relative coefficient lattice and the principal-level action for the polarized period comparison. The remaining calculation uses the actual edge and Weyl derivative operators in this lattice and compares their clearing costs in the two bounds. [Weighted derivative comparison](discriminant23-jet-determinant.md) · [Sextic cofinal premise](Discriminant23OrderedSpectrum.lean#L88) · [Lean replay](discriminant23-polarized-theta-replay.txt)
