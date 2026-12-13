# Removing the pure factors from the theta derivative determinant

The [sheared theta section](discriminant23-sheared-theta.md) is
$\Theta_J(x,y)=F(x+Jy)F(y)$ with $F(0)=1$ and $F(Jy)=F(y)$. Write

$$
\Theta_J(x,y)=A(x)B(y)R_J(x,y),\qquad
A(x)=F(x),\quad B(y)=F(y)^2.
$$

The local normal form for the mixed terms uses the formal germ $R_J$. This note describes how to compare its derivatives with those of $\Theta_J$. At the origin both pure factors have constant coefficient one.

## The derivative matrix on a lower set

Let $S,T$ be finite lists of distinct multi-indices closed under coordinatewise decrease. Write $M(H)_{\alpha\beta}=\partial_x^\alpha\partial_y^\beta H(0,0)$ for the matrix of derivatives of a double series $H$, with rows in $S$ and columns in $T$. The factorials in these derivatives matter for the local bound in Liu's equation (23).

For $\gamma\le\alpha$ set

$$
(U_A)_{\alpha\gamma}
  =\binom{\alpha}{\gamma}\,\partial_x^{\alpha-\gamma}A(0).
$$

The multi-index binomial coefficient is the product of the ordinary binomial coefficients. Set the entry to zero for $\gamma\not\le\alpha$. Define $U_B$ in the same way. The product rule gives the exact relation

$$
M(\Theta_J)=U_A\,M(R_J)\,U_B^{\mathsf T}.
$$

Each factor changes a derivative by a combination of lower derivatives and has diagonal one. Hence $\det U_A=\det U_B=1$, and the two derivative determinants agree whenever the two lists have equal size. This works over any commutative coefficient ring. [Lean product and determinant identities](LiuThetaJetDeterminant.lean) · [Liu, §8.5](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32)

For Liu's polynomials in the differential operators, the same product rule acts on the polynomials themselves. If $P(Z)$ is a product of minors for a Weyl filling and $A(x)=\sum_\gamma a_\gamma x^\gamma$, it replaces $P$ by

$$
\sum_\gamma a_\gamma \partial_Z^\gamma P.
$$

The finite space spanned by the chosen polynomials and their partial derivatives is closed under this change. Filtering by degree gives identity on every graded piece. This describes the required closure in terms of the actual Weyl polynomials. Its lower-degree members must be accounted for when mapping the space into the automorphic coefficient lattice.

## Selected columns and the two coefficient embeddings

At paired coefficient embeddings, suppose the change on the two full derivative coordinate spaces is $X\mapsto UX$ and $Y\mapsto VY$. For any pair of selected column arrays $X,Y$ and pairing matrix $H$, use the pairing $U^{-\mathsf T}HV^{-1}$ on the changed coordinates. Then the full selected-column pairing is still $X^{\mathsf T}HY$. This equality allows different changes at the two embeddings, as in the product formula pairing. The integral lattices and the archimedean bound have to use this transported pairing on the same columns. [Lean paired Gram identity](LiuThetaJetDeterminant.lean) · [Liu, §9.6](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=52)

Another way to handle the lower derivatives is by elimination. If the lower-degree block $M_{00}$ is invertible, adjoining lower-degree rows to high rows and lower-degree columns to high columns leaves the residual block

$$
M_{11}-M_{10}M_{00}^{-1}M_{01}
$$

exactly unchanged. For instance, restrict $\Theta_J$ to the constant coordinate, where $J=1$, and write an even germ as $F(z)=1+a z^2+b z^4+\cdots$. At derivative orders $(2,2)$, $\Theta_J$ gives $24b+4a^2$ and $R_J$ gives $24b-4a^2$. The pivot in degree zero is $1$, and the pure jets are $2a$ and $4a$, so the subtraction of $(2a)(4a)$ is exact. For higher orders the lower mixed derivatives also enter the elimination. [Lean elimination identity](LiuThetaJetDeterminant.lean)

## The test on weighted integral columns

For a ring of integers at a local place, write the required coordinate lattice as $\operatorname{diag}(s_i)R^d$ with each $s_i\ne0$. A determinant-one matrix $U$ acts invertibly there if and only if

$$
s_i\mid U_{ij}s_j\quad\text{for every }i,j.
$$

For $s_i=\pi^{w_i}$ in a discrete valuation ring, the row can instead be cleared by $\pi^{r_i}$ where

$$
r_i=\max\bigl(0,\max_{j:U_{ij}\ne0}
    \{w_i-w_j-v_\pi(U_{ij})\}\bigr).
$$

Lean proves that the determinant of the induced integral matrix after row clearing is exactly $\prod_i\pi^{r_i}$. Thus the exponent charged to this coordinate change is precisely $\sum_i r_i$. The same test applies to the axis that supplies the second factor. [Lean transport and clearing](LiuThetaJetDeterminant.lean)

There is an exact simplification when the chosen scale is $s_\alpha=\alpha!\,t_\alpha$. For $\gamma\le\alpha$,

$$
(U_A)_{\alpha\gamma}\gamma!
=\alpha!\,[x^{\alpha-\gamma}]A.
$$

In characteristic zero the factorial cancels from the divisibility condition. In these coordinates the test is $t_\alpha\mid [x^{\alpha-\gamma}]A\,t_\gamma$. For example, in the scaling of (19) at an inert $p>2$, a first pure term with unit coefficient in the reduced exponent contributes a Taylor coefficient of valuation $-1+1/(p-1)$ in degree $p+1$. The integral prefactor cannot cancel this coefficient. In that case the pair from order zero to that multi-index already needs clearing when $t_\alpha=t_0=1$. [Lean factorial identity](LiuThetaJetDeterminant.lean) · [Liu, §8.4, equation (19)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=30)

The local derivative estimate already gives the marked terms of $R_J$ at good inert primes. To use it in the sextic comparison, identify the lower-degree derivative space of the chosen Weyl fillings inside the common Poincaré coefficient lattice. For that actual lattice, check the row and column divisibilities or bound their summed clearing costs, then use the same identified columns in the Gram pairing and the upper covolume. This is the additional input before Liu's two-bound argument can yield the sextic prime estimate. [Liu, §§8.7 and 22](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176) · [Sextic cofinal premise](Discriminant23OrderedSpectrum.lean#L88) · [Lean replay](discriminant23-jet-determinant-replay.txt)
