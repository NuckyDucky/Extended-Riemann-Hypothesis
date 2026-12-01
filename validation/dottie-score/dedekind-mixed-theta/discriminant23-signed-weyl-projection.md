# The real source projection of the weighted Weyl probes

The [weighted minor expansion](discriminant23-weyl-jet-transport.md) expresses the pure-jet correction as a finite sum of proper deletions. The signed oscillator in Liu's real pairing gives a circle that detects all those deletions on the prescribed harmonics. In the Dirichlet proof's §34.3.2 the harmonic is built from nested minors on matched positions. Every source or target index that occurs in that polynomial has just one oscillator sign. Section 15.2 of the totally real and CM paper uses this real line projection for the deep exchange. [Liu, Dirichlet proof, §34.3.2, pp. 435–437](https://hexagonmath.org/pdf/2611.01218v1#page=437) · [Liu, CM paper, §15.2](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=108)

## The circle on the original source

Work at one real place and use the signed holomorphic coordinates on $\mathrm{Hom}(S,T)$. For a source column $a$ used by the harmonic, let $\epsilon_a=1$ on its positive Fock variables and $\epsilon_a=-1$ on its negative Fock variables. Unused source columns can be assigned either sign. At $q\in U(1)$ set

$$
t(q)=\mathrm{diag}(q^{-\epsilon_a})_a\in K_S.
$$

On the variable of oscillator sign $\epsilon_a$ at source column $a$, inverse source action gives the factor $(q^{-\epsilon_a})^{-\epsilon_a}=q$. The vacuum and determinant characters give the same scalar for every polynomial. Removing that common scalar, a monomial of degree $j$ in the harmonic's supported variables has circle character $q^j$. This allows opposite oscillator signs in different source columns. For example, an ordinary scalar circle gives inverse phases to two variables of opposite signs, while $t(q)$ gives both of them the phase $q$. [Lean signed torus calculation](LiuSignedWeylProjection.lean)

Let $P$ be the original harmonic of degree $D$ at this place. The coefficient projector $p_S$ has image the original highest line in each copy of the source representation. This line has the compact weight of $P$, and unitarity makes the orthogonal projection commute with $t(q)$. Thus, with the common character removed,

$$
p_S\omega_S(t(q))A=q^D p_S A.
$$

In $P(Z+T)$ every term obtained by using a positive degree in $T$ has lower degree in $Z$. Its surviving variables all come from the same support as the original monomial. If $R$ is any sum of these proper deletions, taking $q$ of order $D+1$ shows that $p_S$ kills every term in $R$. In particular

$$
p_S(P+R)=p_SP.
$$

The normalized pure-jet corrections to the weighted probes have precisely this form. Their coefficients can be arbitrary for the conclusion about $p_S$. The calculation also applies in the polarized coordinates, with the circle transported by the coordinate change. A pure shift in a linear form replaces its value by the same linear form on the shift variables, so the remaining variables stay in the transported support. [Lean proper-deletion and finite correction identities](LiuSignedWeylProjection.lean) · [Liu, line projection and the compact highest weight, §§34.3.1–34.3.2](https://hexagonmath.org/pdf/2611.01218v1#page=435)

## Equality on the prescribed real tests

Compact target action is linear in the signed coordinates and commutes with the source projection. For a target translate $P_k=\omega_T(k)P$, apply the inverse target change to the pure-jet correction. Its result is $P+R_k$ with proper deletions of $P$ and changed scalar coefficients. Equivalently the corrected probe is $\omega_T(k)(P+R_k)$, whose projection is $\omega_T(k)p_SP$. The conclusion extends by linearity to finite combinations of these translates. These are the Cartan polynomial coordinates used in the adjoint of the lift in §40.3. Inverting the direction of an arrow uses the corresponding source projection on the reversed edge. The matching one-sign property holds for its source indices by the original target-index condition. [Lean target-span identity](LiuSignedWeylProjection.lean) · [Liu, §40.3, pp. 547–548](https://hexagonmath.org/pdf/2611.01218v1#page=548)

For each finite datum let $L_f$ be the real source lift with input in the prescribed line. With the original Haar normalization, $L_f(p_S A)=L_f(A)$ by the source translation law. The equality of projections therefore gives equality of the lifted real coefficients for every such datum. It applies to the two upper factors of the real pairing in §15.2, so the pure-jet correction contributes no extra real multiplier, and the original nonzero normalization of these prescribed tests is retained. [Liu, Dirichlet proof, §34.3.1](https://hexagonmath.org/pdf/2611.01218v1#page=435) · [Liu, CM paper, §15.2, equations (57) and (58)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=111)

## The normalization on the arithmetic side

Here is the comparison to use on a common finite lift. Write $U_p$ for the formal product of the two pure factors, with constant coefficient one, in the polynomial jet coordinates at a coefficient prime. On a finite order of jets, define $P^\dagger$ by the Leibniz action of $U_p^{-1}$. The leading term of $P^\dagger$ is $P$ and all other terms are the proper deletions above. The exact local equation for a theta germ $H$ is

$$
P^\dagger(\partial)H(0)=P(\partial)(U_p^{-1}H)(0).
$$

If $H$ is the finite germ of the same polarized lift, the two derivative probes must be read in one normalization on its class lattice. The real equality then keeps the same projected columns while the local calculation can use the mixed germ. At a good inert prime equation (19) allows one to take the pure parts of the common exponent, through the required degree. Its coefficients are shared by the standard translates. The integral remainder stays in the local prefactor. This choice makes the correction fixed for the finite test family at that prime. The remaining arithmetic identification is the realization of the marked period germs on the normalized finite Weil and Hecke test maps, including their local weights and exceptional places. It is needed before deriving the cofinal bound. [Pure-factor identity](discriminant23-jet-determinant.md) · [Liu, CM paper, §8.4, equation (19)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=30) · [Liu, Theorem 22.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176) · [Lean replay](discriminant23-signed-weyl-replay.txt)
