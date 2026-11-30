# Liu’s v3 comparison and the discriminant −23 class factor

Baiying Liu’s *On the Generalized Riemann Hypothesis for Totally Real and CM Fields*, Hexagon 2611.01371v3, runs to 188 pages. The section numbers below follow that version. This review tracks the inputs to the comparison and checks their relation to the discriminant −23 case. [Liu’s v3 paper](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf)

## What transfers from the paper

| Sections | What the comparison uses | Discriminant −23 |
| --- | --- | --- |
| §§1–3 | The Dedekind theorem applies to totally real and CM fields. The finite-order CM Hecke result uses a norm pullback from the maximal real subfield. | The quadratic base is CM. In the sextic, conjugation acts as an $S_3$ transposition. On the cubic character it acts by inversion. [Liu, Theorems 1.1–1.3](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=4) |
| §§4–7 | A centered log-derivative sum, a selected auxiliary quadratic prime, and distinct differentiation and cutoff scales with Frobenius weights. | The log-derivative sum can use our class factor’s coefficients. The cubic field in Proposition 7.6 has discriminant $+148$ and a totally real splitting field. Our unramified cubic extension can give a character on a CM auxiliary field. [Liu, §§4 and 7](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=13) · [Proposition 7.6](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=21) |
| §§8–9 | Lower valuations for weighted derivatives, upper bounds for Hecke cokernel lengths and transfer losses, an upper bound for a normalized theta coefficient, and a controlled projected span. | The cycle calculation used for the cokernel bound can change when conjugation is noncentral. One needs the signed cubic prime remainder in the derivative calculation on a specified theta family. [Liu, §§8.5–8.8](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32) |
| §§10–13 | Paired cocycle and crystalline equations, one auxiliary twist for both norm tests and the Selmer equations, and an integral trace back on the original lattice. | The actual deletion factors see the cubic phase in two orientations. Incorporating a fixed cubic character into the signed arrays requires preserving the hypotheses of the simultaneous specialization. [Liu, Proposition 11.2](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=61) · [§13](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=81) |
| §§14–18 | Shallow Gram identities, deep pairings, normalized Weil operators, primitive coefficients and a covolume comparison. | A transfer needs the same original lattice, support, coefficient normalizations and measured pairings in both orientations. The scalar deletion identity gives one local input. [Liu, §§14–18](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=88) |
| §§19–22 | Finite-coordinate transport of the pairings, moment estimates, uniformity in the auxiliary prime and two inequalities for the same family of columns. | This is where the cubic contribution must appear with its sign in the prime remainder and with errors that survive division by the lift count. [Liu, Theorem 22.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176) |
| §§23–27 | The Mellin step, twisted Galois descent, and the scope of the Dedekind, Artin and Hecke conclusions. | If a bound gives nonvanishing for the cubic character pulled back to the CM auxiliary field, Proposition 24.1 descends it to the class factor at the same point. [Liu, §§23–24](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=179) · [§§25–27](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=181) |

## A cubic phase in the two Euler deletion readings

Let $F=\mathbb Q(\sqrt{-23})$, $L$ be its Hilbert class field and $H=L_F(s,\chi)$ for either nontrivial cubic class character. Put $B=\mathbb Q(\zeta_M,\sqrt{-d_{\rm aux}})$ as in the cyclotomic and quadratic part of the auxiliary construction and take $23\mid M$. Then $L\cap B=F$, since $F\subseteq B$ and $F$ is the maximal abelian subfield of $L$. The relative extension $LB/B$ is unramified at every finite place by base change. The character $\eta=\chi\circ N_{B/F}$ is nontrivial, unramified at finite places and satisfies $\eta(\bar y)=\eta(y)^{-1}$. If $T$ is the norm-one torus of $B/B^+$, the character $\eta^{-1}|_{T(\mathbb A_{B^+})}$, evaluated at $y/\bar y$, gives $\eta(y)$ because $\eta^{-2}=\eta$. This is a written norm-one realization. [Class factor and norm-twist obstruction](Discriminant23NormTwist.lean) · [Liu, §12.1 convention](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=72)

At a split place let $[b_w]$ be Liu’s norm-one class of $\varpi_w/\bar\varpi_w$, and let $d$ be its value under a cubic character. For one exponent $h$, set $r=q_w^{-h}$ and $a=a_w$. The two signs in §13 give $P_a(d)$ and $P_a(d^{-1})$, where

$$
P_a(d)=(1-ra^{-1}d)(1-rad^{-1}).
$$

Lean proves over a field, with $r,a\ne0$ and $d^3=1$, that both values equal $P_a(1)$ exactly when $d=1$. The quaternion readout recovers the two differences from $P_a(1)$. In the illustrative calculation modulo 13 with $r=1,a=4,d=3$, the reference and forward readings are both $1$, and the reverse reading is $4$. The generic statement applies to an individual pair with one exponent $h$. [Liu, §13, pp. 81–82](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=81) · [Lean pair and finite example](LiuCubicEulerDeletion.lean)

Write $\Delta_+=P_a(d)-P_a(1)$ and $\Delta_-=P_a(d^{-1})-P_a(1)$. Lean also gives the exact trace identity

$$
4r^2\bigl(2-(d+d^{-1})\bigr)
=(\Delta_+-\Delta_-)^2+r(a+a^{-1})(\Delta_++\Delta_-).
$$

The trace $d+d^{-1}$ is $2$ at the identity and $-1$ at either three-cycle. The full relative score uses minus twice this trace. At an odd coefficient prime $\ell$ distinct from the residue characteristic of $w$, $4r^2$ is an $\ell$-adic unit. Liu also shows that $a$ is a unit there. Thus this local extraction of the coefficient takes no denominator valuation at such $\ell$. This observation concerns the individual Euler factor pair. The upper size and lower covolume arguments operate on the arrays built from those pairs. [Lean trace identity](LiuCubicEulerDeletion.lean#L62) · [Liu, §13, p. 81](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=81)

Proposition 11.2 imposes local triviality on the auxiliary twist at the coefficient places. Multiplying the auxiliary twist by $\eta$ would change that condition at a place with nontrivial cubic Frobenius. Keeping $\eta$ fixed in the arrays and choosing the auxiliary twist separately gives a precise question about the comparison. The resulting arrays must still meet the simultaneous Selmer and norm clearing and give the cubic prime remainder in Theorem 22.1. [Liu, §11.2.2, pp. 66–68](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=66) · [Theorem 22.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176)

## The existing window and the Dirichlet input

Let $x=e^u$. Write $C_F(x)$ for the quadratic split-prime log mass with the two-cutoff weight, and $A(x)$ for its portion that splits completely in $L$. Lean gives the full contour score $S(x)=6(C_F(x)/3-A(x))$. The modulus-23 Dirichlet estimate gives $C_F(x)=x\log 2/2+O_\varepsilon(x^{1/2+\varepsilon})$. The sufficient arithmetic estimate is

$$
A(x)\ge\frac{x\log2}{6}-C_\varepsilon x^{1/2+\varepsilon}
\qquad (Y\le x\le Y^{1+\delta}).
$$

For every $\varepsilon>0$, the constants can be fixed while $Y$ ranges over arbitrarily late starts. The primes $13$ and $59$ share a residue modulo $23$ and have full relative weights $+2$ and $-4$ respectively. Their individual terms also include the cutoff weight and $\log p$. [Contour theorem and its hypotheses](Discriminant23ContourWindow.lean) · [Balance identity](Discriminant23ModulusWindowBalance.lean)

The class series also fits the analytic kernel in Liu’s §§4 and 23. Write $a_H(n)$ for the coefficients of $-H'/H$ and $c_H=-H'(1)/H(1)$. With $R_H(x)=\sum_{n\le x}a_H(n)(1/n-1/x)-c_H$, integrating each cutoff term gives the identity on $\Re s>1$

$$
\int_1^\infty R_H(x)x^{-s}\,dx
=\frac{-H'(s)/H(s)-s c_H}{s(s-1)}.
$$

This written calculation gives the zero poles of the same class series with Liu’s smoothing kernel. Section 22 is where his argument supplies the arithmetic estimate used with that kernel. [Liu, §4](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=13) · [§23](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=179)

The modulus-23 hypothesis in the contour theorem is a specialization of Alpöge’s checked Dirichlet theorem. In the proof the chosen rational modulus is built into the auxiliary progression and the character projections. The source statements match the contour theorem’s type. The Lean 4.35.0 upstream certificate and Lean 4.35.0-rc3 local replay have different Mathlib revisions. A trial proof export replay on rc3 failed at the changed type of the scalar-action instance in the dependency of the upstream theorem. The contour theorem continues to take the modulus-23 theorem as an explicit argument. AxiomMath’s central-conjugation result supplies the quadratic base subject to its cited inputs, and its separate right-edge project supplies a strip result. [Alpöge, compact Lean theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean) · [Rubinstein, §15](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=41) · [AxiomMath, theorem statements](https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean) · [Right-edge formalization](https://github.com/AxiomMath/DedekindZetaZeroFree)

Two exact changes of representation complement the arithmetic target. The first removes the contributions at exponents divisible by three using the quadratic sign and applies Möbius inversion to the remaining powers. The only correction left after inversion is the quadratic square term. This applies to the field’s actual unramified Euler coefficients. The second keeps a supplied cubic phase under squaring by using ordered gaps at exponents $1,2,4$. Their product $G(d)$ satisfies $G(1)=0$ and $G(d)^2=-27d$ for a nonidentity cubic phase. Given marks with the identity phase precisely at the completely split primes, the ordered quaternion readout recovers the full contour and the signed score on a chosen subset of the primes at the same cutoff. [Möbius proof](Discriminant23PrimePowerMoebius.lean) · [Word gaps, targeted readout and residue selection](Discriminant23CubicWindowPaint.lean)

The three Lean modules replay on Lean 4.35.0-rc3 with 12 axiom reports containing the three standard axioms. Use the imports for the class contour replay, its compiled output, and the compiled quaternion-place replay. The import paths must include **Discriminant23PaintedFrobenius**, **Discriminant23ModulusWindowBalance**, and **ReturnWordCancellation**. [Class contour replay](dedekind-relative-prime-area.md#replay) · [Quaternion-place replay](../../quaternion-place-paths/README.md)

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -CubicEulerReadings -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

The signed comparison with the fixed cubic character and the cofinal estimate above are open. The fixed-class follow-up proves the norm-array deletion and identifies the shifted ratios covered by Proposition 11.2. [Replay and axiom output](liu-v3-cubic-euler-replay-and-axioms.txt) · [Fixed-class follow-up](liu-v3-fixed-class-twist.md)
