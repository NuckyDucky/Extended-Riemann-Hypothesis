# Gao's moving window with rational parity

31 December 2026. Written theorem. The analytic estimates here are independent of a strip zero-location assumption. The [finite Lean module](GaoParity31.lean) proves local and finite parity identities only.

## Result

Use Gao's degree-two \(W_t(v)=g_t(\log v)\), Mellin transform \(M_t(s)=G(s)e^{s^2/(2t)}\), \(G(s)=(e^{hs}-1)(e^{h(1-s)}-1)/(s(1-s))\), fixed \(h>0\). Let \(X\to\infty,\ t=\log X\). Take either row \(F=F_i\) of the discriminant −23 ellipses, with \(a=a_i,\ \mu=\mu_i=[1/F_i]\) as in [Long](../../ellipse30/Long.md). Thus \(F_0\) is the mass and \(F_1\) the signed series. Write
\[
 P_t(X)=\sum_n\Lambda_i(n) W_t(n/X),\quad
 U_t(Y)=\sum_{n\ge1}a(n)\log n\,W_t(n/Y).
\]
All sums below count rational norms with the full multiplicities in \(a\) and \(\mu\).

Let \(k_z(d)=\#\{p>z:v_p(d)=1\}\), \(z\ge23\), and
\[
 e_z(d)=\mu(d)\mathbf1_{k_z(d)\text{ positive even}},\quad
 g_z(d)=(-1)^{k_z(d)}\mu(d),\quad b_z(d)=\mu(d)\mathbf1_{k_z(d)=0}.
\]
Use \(G_z,B_z\) for the Dirichlet series of the latter two sequences. For any multiplier \(L\) put
\[
 R_L(Y)=\operatorname{Res}_{s=1} M_t(s)Y^s L(s).
\]
Use the subscripts \(P,U,g,b,q\) for \(L=-F'/F,-F',-F'G_z,-F'B_z,-F'F/F(2s)\), respectively. Thus \(R_P=[i=0]XM_t(1)\) at \(Y=X\). Every residue here vanishes on the signed row. For suitable fixed \(C,D>1\), let \(L_0=X/(Ct^2),\ N_0=CDt^2\). Then
\[
\begin{aligned}
 P_t(X)-R_P(X)
 &=2\sum_{L_0<d\le DX} e_z(d)
    \sum_{2\le n\le N_0} a(n)\log n\, W_t(dn/X)\\
 &\quad+2\sum_{d\le L_0}e_z(d)R_U(X/d)
     -R_g(X)+2R_b(X)-R_P(X)
     +O_A(\sqrt X/\log^A X).
\end{aligned}                                                        \tag{1}
\]
This holds for **every** fixed \(A>0\) and fixed \(z\). More generally it holds uniformly for \(23\le z\le C_* (\log\log X\,\log\log\log X)^2\) with \(C_*\) fixed and \(X\) sufficiently large. The numerical constants in the error may depend on \(A,C_*,h\). For \(z=(\log X)^2\) the corresponding error proved here is \(X^{1/2+o(1)}\). The limit statement at the critical exponent should use the smaller range of \(z\).

The same log saving applies to Gao's original corrected ideal reading here, by the proof below with \(G_z\) replaced by \(F/F(2s)\) and \(b_z\) by the convolution unit. Consequently at fixed \(z\) the rational and ideal finite readings differ by \(O_A(\sqrt X/\log^A X)\), provided the pole corrections and short rows are included as stated. This comparison does not identify individual parity labels. The one-sided cancellation of (1) remains as strong as the corresponding criterion for the fixed character, subject to the analytic identification and Gao's converse. In particular there is no proof here of that one-sided estimate.

## Finite identities and the inert price

As formal Euler factors the squarefree ideal sum is \(q= [F(s)/F(2s)]\). Indeed ideal conjugation exchanges the two nontrivial order-three characters, so the series for the squared character is the same series. This identification uses the class-character interpretation. Independently the identity \(q_p(t)\mu_p(t)=\mu_p(t^2)\) holds by the local table. At a positive norm other than 1 twice Gao's positive-even squarefree ideal coefficient is \(q+\mu\); at 1 subtract 2. For example \(31\) is nonprincipal split since \(Q_1(-4,1)=31\) and \(Q_0\) has no such representation. The squares modulo 23 show \((37/23)=-1\). Thus \(q(31^2)=q(37^2)=1,\ \mu(31^2)=1,\ \mu(37^2)=-1\), while both rational counts are zero. For rational parity the exact replacement is \(2e_z=\mu+g_z-2b_z\).

Put \(\varepsilon(n)=(n/23)\) and \(t_p=p^{-s}\). For \(\Re s>1\),
\[
 \begin{aligned}
 G_z(s)&=\frac{F(s)}{F(2s)}\frac{L(2s,\varepsilon)}{\zeta(2s)}
 \prod_{p\le z}
 \frac{\mu_p(t_p)(1-\varepsilon(p)t_p^2)}
      {q_p(t_p)(1-t_p^2)},\\
 B_z(s)&=\frac{L(2s,\varepsilon)}{\zeta(4s)}
 \prod_{p\le z}\frac{\mu_p(t_p)(1-\varepsilon(p)t_p^2)}
                        {1-t_p^4}.
 \end{aligned}                                                       \tag{2}
\]
At large split primes the first quotient after \(F/F(2s)\) is 1. At an inert prime its local factor is \((1-t_p^2)/(1+t_p^2)\), whose positive even-degree coefficients are \(2(-1)^j\) in degree \(2j\). The large-prime factors of \(B_z\) are \(1+\varepsilon(p)t_p^2\). The finite factors replace everything at \(p\le z\), including 23. All denominators in those finite factors have their zeros on the unit circle in \(t_p\).

The absolute harmonic cost of **just** the inert correction \(C_{\rm in}\) is
\[
 \sum_{d\le Y}|[C_{\rm in}](d)|/\sqrt d\ll \log(2Y),
\]
uniformly even if some inert primes are omitted. Indeed put \(v=1+1/\log(2Y)\). The full absolute local product including all inert primes is \(\prod_{p\text{ inert}}(1+p^{-v})/(1-p^{-v})=(1-23^{-v})\zeta(v)/L(v,\varepsilon)\). This costs \(O(1/(v-1))\) since \(F_0=\zeta L(\,\cdot\,,\varepsilon)\) has positive simple residue at 1. Replacing \(d^{-v/2}\) by \(d^{-1/2}\) for \(d\le Y\) costs at most \(\sqrt e\). This log loss is sufficient at the shell precision. The complete smoothed estimate below retains the signs instead.

## Boundary estimates without a strip hypothesis

We use only the meromorphic continuation and polynomial strip bounds of the two Epstein series, detailed in [Identity](Identity.md), and those for periodic Dirichlet series. Here are details of the boundary step. For \(J=F_0F_1^2\) or \(\zeta\) the logarithm in \(\Re s>1\) has nonnegative Dirichlet coefficients by the Euler tables. Both have at most a simple pole at 1. For \(v>1\),
\[
 J(v)^3|J(v+iy)|^4 |J(v+2iy)|\ge1
\]
by \(3+4\cos x+\cos2x\ge0\). This precludes zeros on \(\Re s=1,\ y\ne0\) by letting \(v\downarrow1\). At \(y=0\), positivity also gives \(F_1(1)\ne0\). Thus \(1/F_i\) and \(1/\zeta\) are regular on the line, treating poles by removable zeros.

For each fixed \(l\ge0\) and \(\eta>0\) we have, for \(1\le v\le4,\ |y|\ge2\),
\[
 |(1/F_i)^{(l)}(v+iy)|+|(1/\zeta)^{(l)}(v+iy)|
 \ll_{\eta,l} (1+|y|)^\eta .
\]
To see this first obtain the same subpower bound for \(J,F_i,\zeta\) and their fixed derivatives. Use strip interpolation between a fixed left line of polynomial growth and \(1+\alpha\) of absolute convergence with \(\alpha>0\) arbitrarily small; the exponent at \(1-\alpha\) is \(O(\alpha)\). For a direct justification localize around height \(y\) by \(e^{(s-iy)^2}\), clearing the pole by \((s-1)/(s+1)\) raised to a sufficient power on a strip with left line at 0, then apply the three-lines bound and Cauchy on a small fixed circle. Now set \(T=1+|y|,\ v_0=1+T^{-b}\). The trigonometric inequality gives \(|J(v_0+iy)|\gg T^{-3b/4-\eta'}\) for any \(\eta'>0\). On \([1,v_0]\) the change is \(O(T^{-b+\eta'})\), negligible for \(2\eta'<b/4\). Between \(v_0\) and 4 the same inequality applies with \(J(v)\ll T^b\). Let \(b\) be arbitrarily small and use \(1/F_0=F_1^2/J,\ 1/F_1=F_0F_1/J\) for the sextic \(J\). Differentiating the reciprocals uses finitely many such products at each fixed order. No zero-free strip of positive fixed width enters.

In (2) the finite correction factors and their \(l\)-th vertical derivatives on \(\Re s\ge1/2\) have bound
\[
 C_l(1+z)^{2l}\exp(C\sqrt z/\log z)
\]
with \(C\) independent of \(l\). Indeed local log moduli are \(O(p^{-1/2})\), and each fixed positive log derivative is \(O_l((\log p)^l p^{-1/2})\), from the displayed unit-root polynomials. Chebyshev and partial summation give the exponent. For the smaller stated range of \(z\), this costs \((\log X)^{O_{C_*}(1)+o_l(1)}\) with the leading exponent independent of \(l\). Constants at bounded \(z\) may be increased.

## Full rows, poles and shortening

For \(C(s)=G_z(s),B_z(s)\) or \(F(s)/F(2s)\), the Mellin integral for \(\sum_d [C](d) U_t(X/d)\) on \(\Re s=2\) has multiplier \(C(s)(-F'(s))M_t(s)X^s\). Absolute convergence follows from the divisor bound and Gaussian decay. Shift to \(\Re s=1/2\), retaining only the specified residue at 1. This is a shift **to** the boundary. On each finite contour the reciprocals are holomorphic on a neighborhood of that contour after the pole has been subtracted. The polynomial bounds above and the Gaussian remove the horizontal edges for each finite \(t\).

On that line, the \(l\)-th vertical derivative of the integrand without \(X^s\) is
\[
 \ll_l C_l(1+z)^{2l}e^{C\sqrt z/\log z}
        (1+|y|)^B e^{-y^2/(4t)} ,
\]
where \(B\) is fixed independently of \(l\). Indeed the reciprocal derivatives at \(2s\) cost \(O_l((1+|y|)^1)\) for the whole finite product by choosing the preceding subpower exponents small enough. Derivatives of the fixed meromorphic numerators are controlled by Cauchy on circles of fixed radius at high ordinates, hence with the same polynomial exponent at every fixed order. The derivatives of \(G\) are bounded on this line and those of the Gaussian have only bounded Hermite factors after reducing the decay to \(e^{-y^2/(4t)}\), \(t\ge1\). Integrating by parts \(l\) times against \(e^{iy\log X}\) costs \((\log X)^{-l}\); the remaining integral costs \(O(t^{(B+1)/2})\) times the finite-prime expense. Taking \(t=\log X\) and then \(l\) sufficiently large proves the stated error. This argument also works for any \(1\le t\le(\log X)^b\) with fixed \(b\) for **complete** sums. It does not replace Gao's uniform argument all the way to \(t=\infty\).

Insert these evaluations in \(2e_z=\mu+g_z-2b_z\). To shorten \(2\sum e_z U_t\), apply Gao's Lemma 2 to the complete \(U_t\) rows. Specifically, shifting to \(-j,\ j=\lceil t\rceil\), after removing \(R_U\), gives \(t^{B_1}(B_2t^2/Y)^j\). For these degree-two forms the bound follows from the completed equation in [Identity](Identity.md) and
\[
 |\Gamma(1+j-iy)/\Gamma(-j+iy)|\ll [C(j+|y|)]^{2j+C}.
\]
For example write the reciprocal gamma by reflection. The two numerator gammas are bounded by Stirling in the right half-plane and their exponential factors cancel the sine growth up to \(e^{O(j)}\), since \(|y|\arctan((1+j)/|y|)\le 1+j\). The same estimate on fixed small circles pays for derivatives. On this contour \(|M_t|\ll e^{hj+(j^2-y^2)/(2t)}\). Substitute \(y=tu\) and absorb \((2+|u|)^{2j+C}\) into \(e^{tu^2/4+O(j)}\). Choosing \(C\) sufficiently large in \(L_0\) makes the total error \(O(X^{-2})\), because \(|e_z(d)|\le\tau(d)\).

On the remaining rows every discarded pair has \(dn>DX\). In a log strip \(m\le\log(dn/(DX))<m+1\), the Gaussian costs \(\ll \sqrt t\,e^{-t(\log D-h+m)^2/2}\). The absolute coefficient sum there is \(O((DXe^{m+1})^2)\) by the Dirichlet series at 2. Taking \(D\) sufficiently large gives \(O(X^{-2})\). This proves (1). The cutoff on \(\log n\) is not inserted in the whole-row argument. To return to the ideal reading simply take \(g_z=q,\ b_z=\mathbf1_{\{1\}}\) at the coefficient level. The latter contributes \(U_t(X)=R_U(X)+O_A(X^{-A})\), so \(2R_U\) joins the small-row sum as its unit term.

## A centered version at the original degree-two cutoff

The pole subtractions in (1) can be absorbed inside a modified mass kernel. Write \(F_0(1+w)=r/w+c_0+c_1w+O(w^2)\), \(\beta=(c_0/r)^2-2c_1/r\), \(V_t(v)=v^{-1}\int_v^\infty W_t(x)\,dx\), and
\[
 \begin{aligned}
 J_0(n,v)&=(\log n+c_0/r)W_t(v)-V_t(v)+\beta(v W_t'(v)+W_t(v)),\\
 J_1(n,v)&=(\log n)W_t(v).
 \end{aligned}
\]
Then with \(C,D\) enlarged if necessary,
\[
 P_t(X)-R_P(X)=2\sum_{L_0<d\le DX}e_z(d)
     \sum_{1\le n\le N_0} a(n)J_i(n,dn/X)
     +O_A(\sqrt X/\log^A X).                                      \tag{3}
\]
In particular \(n=1\) belongs to the mass row. Indeed the multiplier of the inner mass row is now \(\Phi_0=-F_0'-F_0(1/(s-1)-c_0/r+\beta(s-1))\). Both polar coefficients and the constant vanish. The signed row uses \(\Phi_1=-F_1'\). Thus \(\Phi_i G_z\) and \(\Phi_i B_z\) have no pole at 1, and the same boundary integration applies with one extra polynomial factor. The convolution by \(\mu\) leaves exactly \(P_t\) minus the unit correction, with \(V_t(1/X)=XM_t(1)+O_A(X^{-A})\) and \(W_t(1/X)\) and its log derivative \(O_A(X^{-A})\) by the Gaussian tail. Repeat the whole-row shift, now with no residue. The upper truncation uses the same estimate for the log derivative with a polynomial factor in \(t\) and weakened Gaussian exponent. For \(V_t(v)\), integrate \(W_t(ve^u)e^u\) for \(u\ge0\); if \(\log v>h+2\) the cross term in the Gaussian absorbs \(e^u\). These observations justify the same cutoff. Formula (3) supplies a degree-two rational analogue of [Outer](../../hex-window/Lead23/Outer.md) with the extra derivative from [Long](../../ellipse30/Long.md).

## A different moving-window test with fewer singleton classes

Apply [Identity](Identity.md) at fixed \(M,R,z\) and replace \(W\) by \(W_t\). Let \(N=16R\), \(D_*=6\varphi(M)N\). Write \(b_n=(c_N*(\Lambda_0-\Lambda_1))(n)\) with the coefficients of that note. Then the difference of the two centered prime-power readings equals
\[
 \sum_{\substack{X/(C t^{D_*})<d\le DX\\ k(d)\ge R}}
 u_N(d) w_R(k(d))
 \sum_{n\le CD t^{D_*}}\left[
 b_n W_t(dn/X)-
 c_N(n)\big(V_t(dn/X)+(P(-v\partial_v)W_t)(dn/X)\big)\right]
 +O_{\epsilon}(X^{1/3+\epsilon}),                                  \tag{4}
\]
where \(k\) counts marked principal singletons as in that note and \(P\) is its interpolation polynomial. This version trades a larger exponent of \(\log X\) in the short factor for the residue and multiplicity restrictions. To verify it, multiplication with \(H^{-N}\) again evaluates the unit correction to \(XM_t(1)+O_A(X^{-A})\). The second-order shifts to \(1/3+\epsilon/2\) cost fixed powers of \(t\) in the Gaussian integral, absorbed into \(X^{\epsilon/2}\). For shortening, each twisted form has the same bound on the line \(-j\) as above by its finite coset dual formula. There are \(3\varphi(M)N\) degree-two factors. When canceling a division by \(F_i\), expand the trivial twist as the full form times the omitted inverse polynomials, costing \(e^{O_M(j)}\). The row expense is at most \(t^{B_1}(B_2t^{D_*}/Y)^j\), from the same Gaussian calculation. Absolute series at 2 are finite and all additional log derivatives have fixed order, so the two tail bounds apply. This proves (4). The comparison to Gao's original finite corrected readings uses (1) and therefore has the log-saving error, even though (4) against prime powers has the smaller power error.

## Sources and proof boundaries

* [Gao v2, local original](../../hex-window/Vet1226/2612.05488v2.tex), SHA-256 e4ed158b406a17c7922a188112532016071ee360c66f63be01004fc293df10a7, [paper link](https://hexagonmath.org/pdf/2612.05488v2). Theorem B and equations (5)–(10) separate the parity identity, three possible poles and corrected statistic. Lemma 1 treats the squarefree term uniformly even before Gaussian averaging by a square-divisor expansion, a degree-two mean-square argument and a boundary Tauberian estimate. Lemma 2 shifts the uncut rows and only then bounds discarded pairs. The moving Gaussian estimate above works directly in the degree-two case \(t=\log X\); the fixed powers saved in the logarithm use this restriction. Theorem A's simplest example assumes a real quadratic field, whereas Theorem B supplies the number-field generality needed here.
* [Coquand, pp. 2–5](https://hexagonmath.org/pdf/2612.12286v1#page=2). Lemma 2.1 compares complete residue tables, separately from the bounded-size lattice choice in Proposition 3.1. Proposition 3.2 bounds subdivision of a count about its actual discrete total. Neither supplies the smoothing, inverse estimate or ideal parity here. The displayed forms \(N(x+y\tau)\) and \(N(2x+y\tau)/2\) have the expected weights because the two nonprincipal conjugate classes have equal counts and the two units contribute the divisor 2. For a direct check of the class count, binary reduction gives \(1\le a\le\sqrt{23/3}\), odd \(|b|\le a\) and \(c=(b^2+23)/(4a)\). The reduced triples are \((1,1,6),(2,\pm1,3)\) with the standard tie convention. This uses the usual class/form correspondence; [Identity](Identity.md) requires only the Euler coefficient table.
* The \(w=2s\) occurrence in (2) is a change of argument, separate from the quadratic field factor \(L(s,\varepsilon)\). These estimates control the parity correction in complete rows. They do not price the surviving arithmetic sum, the positive-part window or the no-excess condition.

