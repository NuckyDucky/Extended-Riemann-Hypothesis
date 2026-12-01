# Pure theta factors on weighted Weyl columns

The sheared sextic section has the local factorization $\Theta_J(x,y)=A(x)B(y)R_J(x,y)$, with $A(0)=B(0)=1$. The earlier jet calculation gives the product rule on monomial derivatives. This calculation uses Liu's actual test polynomials, products of minors of $Z_\tau Y_\tau$. It identifies the surviving directions when a derivative hits a pure factor. [Sheared section](discriminant23-sheared-theta.md) · [Monomial jets](discriminant23-jet-determinant.md) · [Liu, §8.5](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32)

## The original direction indices

For a column of a Weyl filling of height $h$, let $X$ be the submatrix of $Z_\tau Y_\tau$ with the selected row indices and the first $h$ direction columns. On selected row $i$, put $s_i=p^{w_{\tau,h,b_i}}$, where $b_i$ is its original matrix index. Start with the determinant of $X$ with row $i$ multiplied by $s_i$. Allow a row to be filled by a coordinate vector $e_j^{\mathsf T}$. Expansion along that row deletes it and direction $j$, with the determinant sign. Two filled rows choosing the same direction give zero. The live rows keep their original weights and direction indices.

Write $W_s(X,\mu)$ for this matrix, where $\mu_i$ is empty on a live row and equals $j$ on a row filled by $e_j^{\mathsf T}$. A shift of the original variables induces a shift $T$ of $X$ through the same $Y_\tau$. In the determinant of $W_s(X+T,\mu)$, a live row contributes its original row or $s_i T_{ij}$ times $e_j^{\mathsf T}$ for one direction $j$. The filled rows contribute their old coordinate vectors. Thus

$$
\det W_s(X+T,\mu)
=\sum_\nu
  \left(\prod_{i\text{ newly filled}}s_i T_{i,\nu_i}\right)
  \det W_s(X,\nu),
$$

where $\nu$ extends $\mu$. The factor $s_i$ for each deleted box becomes part of the coefficient. In particular, the weights are taken from the height of the original column, even if the complementary minor has a different height. Lean checks the expansion for one determinant and for a product of determinants of different heights. [Lean row and product expansion](LiuWeylJetTransport.lean)

## Applying the pure derivatives

For a test polynomial $P$, the pure jet acts on $P(Z+T)$ by applying the linear functional in $T$ that sends each $T^\alpha$ to $\partial^\alpha A(0)$. The resulting polynomial is exactly the probe for

$$
P(\partial)(A G)(0)
=\sum_\alpha \partial^\alpha A(0)\,
  \bigl([T^\alpha]P(Z+T)\bigr)(\partial)G(0).
$$

In the filled-minor expansion the functional acts only on the shift coefficients. It leaves the same weighted complementary minors in $Z$. When the pure derivatives are integral, the probe change is integral, including the factors $p^{w_{\tau,h,b_i}}$ from the deleted rows. Both pure factors use this rule. The degree of a filled determinant in the original variables is the number of live rows, unless the determinant vanishes. The term without new filled rows is the original probe with coefficient one. Every other term strictly lowers its degree. [Lean functional and degree identities](LiuWeylJetTransport.lean)

The span of the finitely many filled products is graded by degree and stable under the change. On this span the inverse is the finite geometric sum of the degree-lowering part. Over a discrete valuation ring, the span is a finite free module, and the change has determinant one. Its action on the original top-degree quotient is identity. For standard base theta data in the ordinary derivative coordinates, Liu's integrality argument in §8.4 supplies the pure-derivative hypothesis at good primes. The polarized product and its powers keep that integrality there by the product rule and the integral changes of variables. This clears the pure factors on the local weighted probe lattice at those primes. [Liu, §8.4](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=31) · [Polarized product](discriminant23-polarized-theta.md)

## A height-two check

For a two-row minor, a shift of the $(1,1)$ entry gives $\det(X+tE_{11})=\det X+tX_{22}$. With two different labels and the first pure Frobenius degree $(p,1)$, the same calculation gives

$$
[t^p v],\det(X_\tau+t E_{11})^p\det(X_\sigma+v E_{11})
=(X_\tau)_{22}^{p}(X_\sigma)_{22}.
$$

This is the probe contributed by a pure term of that degree when its coefficient is nonzero. In the original fixed direction frame, a one-box probe uses direction one. Evaluating at $E_{22}$ makes that probe vanish and leaves the direction-two entry equal to one. The determinant identity in Lean exhibits the direction-two entry with its inherited row scale. [Lean height-two calculation](LiuWeylJetTransport.lean)

The lowered probes have smaller scalar degree. An equivariant inclusion into a single original highest-weight space would have to intertwine two different scalar characters. Lean checks that such an intertwiner is zero when a scalar separates the two powers. To apply the local transport in the global comparison, the upper and lower maps need a common realization of the filled probes or compatible maps on the common top-degree quotient. The covolume and index estimates at the exceptional places still enter the cofinal bound. [Lean scalar-weight test](LiuWeylJetTransport.lean) · [Liu, Theorem 22.1](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176) · [Lean replay](discriminant23-weyl-jet-replay.txt)
