# Frobenius order in the discriminant −23 residue fields

Let $L$ be the splitting field of $X^3-X-1$, let $P$ lie over a rational prime $p$, and write $\rho_P$ for reduction modulo $P$. Let $g$ be arithmetic Frobenius at $P$, $c$ a conjugation mark, and $\tau$ an embedding label. For an integral coefficient $a$, Lean checks

$$
\bigl(\rho_P(c\tau(a))\bigr)^{p^j}
=\rho_P(g^j c\tau(a)).
$$

This extends to the finite linear combinations in Liu’s equation (13). The induced prime for $g^j c\tau$ is obtained by applying $\tau^{-1}c^{-1}\tau$ to the prime induced by $\tau$. On the marked labels commuting with the involution $c$, the original conjugate-prime formula is recovered. [Liu, §8.1, equations (13)–(14)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=24) · [Lean residue formulas](Discriminant23OrderedResidue.lean)

The order can also be written $g^j c\tau=c(g')^j\tau$ with $g'=c^{-1}gc$. Lean checks that $g'$ is arithmetic Frobenius at the conjugate prime $c^{-1}P$. Thus moving the conjugation to the front changes the prime at which the Frobenius label is read.

For $p\ne23$, the integral cubic roots stay distinct after reduction modulo $P$. Consequently two Galois labels give the same reduced values on the three roots exactly when the labels agree. At $p=193$, arithmetic Frobenius acts as a three-cycle. For every place above $193$, every odd mark $c$, and every embedding label $\tau$, the orders $gc\tau$ and $cg\tau$ give different reduced values on at least one root. This applies the same order distinction as the quaternion readout to the coefficients in the residue field. [Prime root counts and quaternion readout](Discriminant23CutoffAudit.lean) · [Lean separation on the actual roots](Discriminant23OrderedResidue.lean)

Liu’s weighted derivative estimate uses the coupling identity (18) to build the theta expansion (19) on the chosen columns. The residue calculation supplies the coefficient transition for that step. Applying the size estimate needs the ordered coupling in that expansion and the ensuing valuation bound on the same columns used in the norm comparison. [Liu, §8.2, equation (18)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=27) · [Weighted derivative bound, §8.5](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32)

## The same class reading in Super Zeta

The two quaternion readings distinguish the ordered labels at $193$. For a good prime with arithmetic Frobenius $g$, recovering the label of $gc$ and multiplying by $c^{-1}$ on the right gives $g$. The powers of its two-dimensional matrix give the actual logarithmic Euler coefficients. Those coefficients supply the corrected prime contour reading of the uncompleted class factor. [Ordered readout and Euler coefficients](Discriminant23OrderedSpectrum.lean) · [Prime contour identity](Discriminant23ContourWindow.lean#L124)

The Super Zeta chart uses its original spectral coordinate $s=w/2$. The original inverse recovers the same $w$ and both complex readings placed at that address. The field specialization divides the sextic completed reading by the quadratic one. With the modulus-$23$ Dirichlet input, the quotient on the right half of the strip is exactly $\Lambda_\chi(w)^2$, where $\Lambda_\chi$ is the completed class character. The original coordinate check was replayed in Lean 4.33.1 and the field specialization in 4.35.0-rc3. [Original inverse and domain](OriginalSpectralChartTwoSlot.lean) · [Original replay](dedekind-original-chart-replay-and-axioms.txt) · [Sextic quotient theorem](Discriminant23OrderedSpectrum.lean)

Let $C_F(x)$ be the weighted mass of primes splitting in the quadratic base and $A(x)$ its part splitting completely in the sextic. The score recovered by the contour is $6(C_F(x)/3-A(x))$. Lean checks that the original cofinal contour bound is equivalent to

$$
A(x)\ge C_F(x)/3-C_\varepsilon x^{1/2+\varepsilon}
$$

throughout arbitrarily late whole windows $[Y,Y^{1+\delta}]$ for every $\varepsilon>0$. Together with the modulus-$23$ theorem, this implies the sextic critical-line result and nonvanishing of the recovered quotient at every chart input with $1/2<\Re w<1$. [Exact premise and implications](Discriminant23OrderedSpectrum.lean) · [Replay and axiom audit](discriminant23-ordered-spectrum-replay.txt)
