# Signed tables at both equal cuts

Written comparison for [the crossing problem](Review.md). No new Lean check or novelty claim. Work over an algebraically closed field of arbitrary characteristic unless specified otherwise. Integral solutions specialize to all prime characteristics and also to characteristic zero. Put \(n=2^k\). Assume
\[
 A_a:V_i\to V_t,\quad B_b:V_s\to V_i,\quad
 C_c:V_j\to V_s,\quad D_d:V_t\to V_j,\qquad
 \mathop{\mathrm{tr}}\nolimits(A_a B_b C_c D_d)=\delta_{ac}\delta_{bd}.
\]
All four spaces have dimension \(n\), with \(n\) labels per family. Call the spans \(A,B,C,D\). Products \(AB,CD\) are trace-dual bases and likewise \(DA,BC\) with matched index order. Thus multiplication on each consecutive pair is a linear isomorphism of the tensor product onto the full matrix space. Each single family has zero common kernel and its images jointly span the target.

## Multiplication symmetries

Define \(L(A)=\{X\in\mathop{\mathrm{End}}\nolimits V_t:XA\subseteq A\}\) and \(R(C)=\{T\in\mathop{\mathrm{End}}\nolimits V_j:CT\subseteq C\}\). These unital algebras are isomorphic. For \(XA_a=\sum_i l_{ia}A_i\), duality against \(AB\) gives
\[
 C_cD_dX=\sum_i l_{ci} C_i D_d.
\]
Stack \(C_c\) vertically into an injection \(C^\sharp\). As the images of \(D_d\) jointly span, the range of \(C^\sharp\) is invariant under \(l\otimes I\). Its restriction gives the unique \(T_X\) with \(C_cT_X=\sum_i l_{ci}C_i\) and \(D_dX=T_XD_d\). This assignment is a unital homomorphism. Conversely for \(T\in R(C)\), read \(l\) from \(C_cT\). Duality against \(BC\) gives \(TD_dA_a=D_d\sum_i l_{ia} A_i\). Stacking \(D_d\) and using that the \(A_a\) images span gives the unique \(X\) with \(TD_d=D_dX\) and \(XA_a=\sum_i l_{ia}A_i\).

**If \(A\) is unital and closed under multiplication after invertible coordinate changes, then \(n\) is a square.** Identify \(V_i=V_t\) in these coordinates, and apply inverse changes to neighboring families to preserve trace. Now \(L(A)=A\). For a two-sided ideal \(I\subseteq A\), write \(M=\mathop{\mathrm{Hom}}\nolimits(V_i,V_j)=DA\), using products for linear spans. Then
\[
 T_I M = D I A = D I = D A I = M I .
\]
The space is stable under all left and right matrix multiplications, so is zero or all of \(M\) by matrix units. Since \(\dim DI=n\dim I\), the algebra \(A\) is simple. Over the algebraic closure the finite-dimensional simple algebra is \(M_q\), so \(n=q^2\).

The normal form follows too. On both \(V_t\) and \(V_j\), the representations of \(A\) are \(M_q\otimes I_q\), up to bases. Thus \(D\) is the full intertwining space \(I_q\otimes M_q\) by dimension. Take physical bases \(A_a=E_a\otimes I_q,\ D_d=I_q\otimes E_d\) of matrix units, with contragredient changes on the opposite families. The dual product basis is forced to be \(B_bC_c=E_c^\top\otimes E_b^\top\). Taking both sums over diagonal labels gives \(B_*C_*=I\). Gauge this pair to identities, then summing on just one label forces standard \(B,C\).

**No invertibility hypothesis is needed for the following test.** Every solution satisfies \(\dim L(A)\le n\), with equality only in this same standard square normal form. Indeed, first suppose some \(A_0\in A\) is invertible. Then \(X\mapsto XA_0\) injects \(L(A)\) into \(A\), with equality precisely when \(AA_0^{-1}=L(A)\). This is the previous case.

For arbitrary \(A\), product basis completeness gives the isomorphism
\[
 K=\sum_a A_a\otimes C_a:V_i\otimes V_j\longrightarrow V_t\otimes V_s,\qquad
 K^{-1}(t\otimes s)=\sum_b B_b s\otimes D_b t.
\]
Indeed each matrix entry of their product is \(\sum_{a,b}(A_aB_b)_{ts}(C_aD_b)_{s't'}=\delta_{tt'}\delta_{ss'}\), in coordinate notation. Tensor the given solution with the standard square solution of size \(n^2\) above, taking \(q=n\). This multiplies all dimensions and label counts by \(n^2\). Its first span \(A'=A\otimes M_n\otimes I_n\) contains the invertible \(K\otimes I_n\), after choosing coordinate identifications. Since \(L(A')\) contains \(L(A)\otimes M_n\otimes I_n\), the invertible case gives \(n^2\dim L(A)\le n^3\). At equality \(L(A')=L(A)\otimes M_n\otimes I_n\) is simple. Every proper nonzero two-sided ideal of \(L(A)\) would give such an ideal after tensoring, so \(L(A)\) itself is simple of dimension \(n=q^2\). Apply the representation and intertwining argument to \(L(A)\) and \(T\) directly. It makes \(D\) the full \(I_q\otimes M_q\), hence a unital algebra after coordinates. Rotating to \(D\) gives the same normal form for the original solution.

The same bound holds for all eight left or right stabilizers by cyclic permutation and transposition with reversal. Thus for nonsquare \(n\) all eight have dimension at most \(n-1\). In particular, for every invertible \(A_0\in A\) one must have \(\dim(A A_0^{-1} A)>n\). These conclusions apply separately in every characteristic after reduction of an integral solution.

## Small invariant subspaces

Call \(W\subset V_i\) tight for \(A\) if \(U=AW\) has dimension \(r=\dim W\). Every \(W\) satisfies \(\dim AW\ge\dim W\) by injectivity of \(K\). For a tight \(W\), let
\[
 R_W=\{b:\mathop{\mathrm{im}}\nolimits B_b\subseteq W\},\qquad
 T_U=\{d:D_d U=0\},
\]
extending label subscripts linearly. Then \(\dim R_W\le r\) by the \(BC\) isomorphism, and \(\dim T_U\le n-r\) by \(DA\) since \(D_d A_a\) kills \(W\) for \(d\in T_U\). Equality \(K(W\otimes V_j)=U\otimes V_s\) shows that \(K^{-1}(t\otimes s)\in W\otimes V_j\) for \(t\in U\). Contracting the second factor with any linear functional \(\lambda\) shows that the vectors \((\lambda(D_b t))_b\) belong to \(R_W\). They span \(T_U^\perp\) by annihilator duality. The two dimension bounds force \(R_W=T_U^\perp\) of dimension \(r\).

For nested tight spaces \(W\subsetneq W'\), with \(U=AW,U'=AW'\), the isomorphism \(AB\) restricts to \(A\otimes R_W\simeq\mathop{\mathrm{Hom}}\nolimits(V_s,U)\) by dimension, and similarly for \(W'\). Passing to quotients gives
\[
 A\otimes(R_{W'}/R_W)\simeq\mathop{\mathrm{Hom}}\nolimits(V_s,U'/U).
\]
Hence \(A\to\mathop{\mathrm{Hom}}\nolimits(W'/W,U'/U)\) is injective, since a zero restriction would give zero products on the left with every label in a nonzero quotient. Thus **every strict step in a chain of tight spaces has dimension at least \(\lceil\sqrt n\rceil\)**, including steps to or from the endpoints. If \(A\) contains an invertible member, normalize it to the identity. Then tight spaces are precisely common invariant spaces. Each composition factor for the algebra generated by \(A\) has dimension at least \(\lceil\sqrt n\rceil\). For \(n=8\) there can be at most two such factors, and a proper nonzero tight dimension is 3, 4 or 5.

## A stronger estimate for arbitrary simultaneous intertwiners

In fact
\[
 \mathcal E_D=\{(X,T):D_dX=TD_d\ \text{for all }d\}
 \quad\text{satisfies}\quad
 \dim\mathcal E_D\le m^2,\qquad m=\left\lfloor\frac{n}{\lceil\sqrt n\rceil}\right\rfloor .
\]
This uses no semisimplicity assumption. Consider a family of arrows \(D_d:V\to V'\), with equal source and target dimensions and \(\dim D W\ge\dim W\) for every subspace, where \(DW\) means the span of all images. A tight pair is \((W,DW)\) with equality. The induced families on a tight pair and on the quotient again have these properties, by applying the inequality to subspaces and inverse images. A map between two such families means a pair of linear maps \(X,T\) intertwining the arrows. Its kernel and image are tight pairs. Indeed \(\dim\ker X\le\dim\ker T\) and \(\dim\mathop{\mathrm{im}}\nolimits X\le\dim\mathop{\mathrm{im}}\nolimits T\) follow from arrow containment and nonshrinking, and equality of the sums forces equality for both.

Take a maximal chain of tight pairs for \(D\). Its successive quotients have no proper nonzero tight pairs. Any nonzero map between such quotients is invertible by kernel and image tightness. Any endomorphism of one is scalar by subtracting an eigenvalue on the source. Thus Hom spaces between successive factors have dimension at most one, also when comparing nonconsecutive indices. Restricting a map to a subobject leaves a kernel of maps factoring through the quotient, and composing into a quotient leaves a kernel of maps landing in the subobject. Iterating gives \(\dim\mathcal E_D\le(\text{chain length})^2\). The tight step estimate bounds this length by \(m\).

Since \(X\mapsto(X,T_X)\) embeds \(L(A)\) into \(\mathcal E_D\), **all eight multiplication stabilizers have dimension at most \(m^2\)**. For \(n=8\), this bound is four. Thus even the full space of independent simultaneous intertwiners is too small for any construction needing \(n\) of them at nonsquare size.

## Unitary case

The proposed Cauchy argument works over \(\mathbb C\). Assume some choice of bases and a scalar normalization make \(K\) unitary. Absorb the scalar into a pair of opposite product sums, scaling \(K\) and \(K^{-1}\) reciprocally. Use Hilbert–Schmidt Schmidt expansions
\[
 K=\sum_a\sigma_a A_a\otimes C_a,\qquad
 K^{-1}F=\sum_b\tau_b B_b\otimes D_b,
\]
where \(F\) interchanges input factors, and each family is now orthonormal with positive weights. This section uses the letters for the new bases. Each weighted pair differs from the original by inverse transpose label changes, since both decompositions have full length \(n\). Hence the spans are unchanged and
\(\sigma_a\tau_b\mathop{\mathrm{tr}}\nolimits(A_a B_b C_a D_b)=1\).
Partial traces of unitarity give
\[
 \sum_a \sigma_a^2 A_a^* A_a=\sum_a \sigma_a^2 A_a A_a^*=n I
\]
in the respective spaces, and the analogous formulas for all families.

In particular
\[
 \sum_{a,b}\|\sigma_a A_a B_b\|_F^2=
 \sum_{a,b}\|\tau_b D_b^* C_a^*\|_F^2=n^2.
\]
The summed real inner product is \(n^2\) by trace, hence \(\sigma_a A_a B_b=\tau_b D_b^* C_a^*\) for every pair. Exchanging the weights gives \(\tau_b A_a B_b=\sigma_a D_b^* C_a^*\). Every product is nonzero, so all weights are equal to \(\sqrt n\), using \(\sum_a\sigma_a^2=n^2\). Repeat on the next cyclic pair to get
\[
 A_i B_j=D_j^* C_i^*,\qquad B_j C_l=A_l^* D_j^*.
\]
By associativity and taking adjoints, \(D_j A_l A_i^*= C_l^* C_i D_j\). Thus the space spanned by \(A_l A_i^*\) lies in the first projection of \(\mathcal E_D\). Its dimension is at least \(n\), because right multiplication by the invertible \(K^*\) injects \(A\otimes M_n\) into \((AA^*)\otimes M_n\). The bound on \(\mathcal E_D\) proves \(n\le m^2\le n\), forcing square size. This uses only the linear intertwining equations after the two adjoint identities. No closure of the products under multiplication is needed for the obstruction.

## Equality of symmetry spaces and divisibility

There is a direct converse for the intertwiner estimate. The identity \(K(X\otimes I)=(T\otimes I)K\) is equivalent to \(A_a X=T A_a\) for every \(a\), by independence of the \(C_a\). Moving through \(K^{-1}\) gives
\[
 \sum_b X B_b\otimes D_b=\sum_b B_b\otimes D_b T .
\]
Consequently \(X B\subseteq B\) and \(D T\subseteq D\) by independence. Conversely every \(X\in L(B)\) extends to such a pair by the multiplication symmetry argument. In particular the first projection identifies \(\mathcal E_A\) with \(L(B)\), and cyclically \(\mathcal E_D\) with \(L(A)\). The unitary case therefore forces the full standard normal form by the previous test.

There is also a divisibility constraint on two adjacent tight pairs. Let \(W\subseteq V_i\) of dimension \(r\) be tight for \(A\), and let \(Z\subseteq V_s\) of dimension \(s\) be tight for \(B\), with \(U'=BZ\subseteq V_i\). Define \(R_W\) among \(B\) labels and \(R_Z\) among \(C\) labels as above. The product isomorphism for \(BC\) sends \(R_W\otimes C\) onto \(\mathop{\mathrm{Hom}}\nolimits(V_j,W)\) and \(B\otimes R_Z\) onto \(\mathop{\mathrm{Hom}}\nolimits(V_j,U')\), by containment and dimensions. Taking intersections proves
\[
 r s = n\dim (W\cap U').
\]
In particular \(n\mid rs\). At \(n=8\), if both have proper nonzero tight pairs, both dimensions must be four, with intersection dimension two.

## A rank test with no inner product

This strengthens the unitary test algebraically. Flatten \(A_aB_b\) across the **other** split \((t,b)\mid(a,s)\), so the matrix entries are \((A_aB_b)_{ts}\). Call the rank \(h\). Then
\[
 \boxed{h\ge n,\qquad h=n\ \Longrightarrow\ \text{standard square normal form}.}
\]
Indeed factor the flattening through dimension \(h\), equivalently
\[
 A_aB_b=P_bQ_a,\qquad Q_a:V_s\to H,\quad P_b:H\to V_t,\quad \dim H=h .
\]
Use the invertible \(\widehat B=\sum_b B_b\otimes D_b\), and let \(\widehat P=\sum_b P_b\otimes D_b\). Then for every \(a\),
\[
 (A_a\otimes I)\widehat B=\widehat P(Q_a\otimes I).
\]
The images on the left jointly span the whole target, so \(\widehat P\) is surjective and \(h\ge n\). If \(h=n\), it is invertible. Thus the \(n\)-fold direct sums of the arrow families \(Q\) and \(A\) are isomorphic. In particular
\[
 n^2\dim\mathop{\mathrm{Hom}}\nolimits(Q,A)
 =\dim\mathop{\mathrm{Hom}}\nolimits(Q^{\oplus n},A^{\oplus n})
 =\dim\mathop{\mathrm{End}}\nolimits(A^{\oplus n})=n^2\dim\mathcal E_A .
\]
Here Hom means pairs of maps intertwining every labeled arrow, and the direct sum equalities simply take blocks. The pairs \((B_b,P_b)\) are \(n\) independent members of \(\mathop{\mathrm{Hom}}\nolimits(Q,A)\). Hence \(n\le\dim\mathcal E_A=\dim L(B)\le n\), giving the asserted form.

Conversely the standard form has \(h=n\), since the two commuting matrix factors exchange order. At nonsquare size one must have \(h\ge n+1\), for every cyclic choice. The adjoint product \(A_i B_j=D_j^* C_i^*\) alone suffices for this test. The proof needs no second adjoint relation. Even an arbitrary factorization in exchanged label order through \(n\) dimensions suffices.

## The next rank is excluded as well

**For every nonsquare \(n\), the exchanged flattening has rank at least \(n+2\)** over an arbitrary field. Work over its algebraic closure and put \(c=\lceil\sqrt n\rceil\), so \(c^2>n\). Keep the factorization \(A_aB_b=P_bQ_a\) of rank \(h\).

First, the family \(Q_a:V_s\to H\) expands every nonzero subspace strictly. To see nonshrinking, use the arrow identity with \(\widehat B\) above. For \(Z\subseteq V_s\), the images of \(\widehat B(Z\otimes V_t)\) under all \(A_a\otimes I\) span dimension at least \(n\dim Z\). This follows by tensoring \(K\) with an identity, which proves nonshrinking also for every direct sum of \(A\). Those images lie in \(\widehat P(QZ\otimes V_t)\), proving \(\dim QZ\ge\dim Z\).

If equality held for a nonzero \(Z\) of dimension \(z\), the restricted arrows \(Q|_Z:Z\to QZ\) would be balanced and nonshrinking. By the same tight-flag Hom estimate as above,
\[
 \dim\mathop{\mathrm{Hom}}\nolimits(Q|_Z,A)\le \lfloor z/c\rfloor\lfloor n/c\rfloor<z .
\]
Indeed among factors of \(Q|_Z\), only those of dimension at least \(c\) can have a nonzero Hom to any simple factor of \(A\). But all pairs \((B_b|_Z,P_b|_{QZ})\) are morphisms. The restrictions \(B_b|_Z\) span dimension at least \(z\), since the subspace of \(B\) killing \(Z\), multiplied on the left by \(A\), injects under the product isomorphism into the \(n(n-z)\)-dimensional space of matrices killing \(Z\). This contradiction proves strict expansion.

Suppose \(h=n+1\). Then for any singular \(B_b\), \(Q(\ker B_b)\subseteq\ker P_b\) forces \(\mathop{\mathrm{rank}}\nolimits P_b\le\mathop{\mathrm{rank}}\nolimits B_b\) by strict expansion. But \(A(\mathop{\mathrm{im}}\nolimits B_b)\subseteq\mathop{\mathrm{im}}\nolimits P_b\), so **every image of a \(B_b\) is tight for \(A\)**. Invertible \(B_b\) give the whole space and are included automatically.

Take a nonzero tight \(W\) for \(A\) of smallest dimension \(w\), allowing \(W=V_i\). Its label space \(R_W\subset B\) has dimension \(w\). Each nonzero \(B_b\in R_W\) has image exactly \(W\) by minimality. Restrict these matrices to a quotient of their target using a tight pair \(Z, U'=BZ\) for \(B\), with \(Z\subset V_s,\ U'\subset V_i\) of codimension \(s>0\). Choose that pair with \(s\) smallest, allowing \(Z=0\). Then
\[
 r=\dim W/(W\cap U')=ws/n
\]
by the intersection identity. Thus the induced maps \(V_s/Z\to W/(W\cap U')\) from \(R_W\) form a \(w\)-dimensional space of \(r\)-by-\(s\) matrices with all nonzero members surjective.

Dually apply the same argument to the reversed transposed families beginning \(B^\top,A^\top,D^\top,C^\top\), which have exchanged product rank \(h\) by transposition. The minimal nonzero tight space for \(B^\top\) can be taken as \((U')^\perp\) of dimension \(s\). Indeed taking annihilators reverses tight pairs by nonshrinking. A maximal proper tight pair for \(A^\top\) is the annihilator pair of the one for \(W\). We obtain an \(s\)-dimensional space of \(r\)-by-\(w\) matrices with all nonzero members surjective.

An \(r\)-by-\(s\) matrix subspace of full row rank off zero has dimension at most \(s-r+1\) over an algebraically closed field. For \(r=1\) this is immediate. Otherwise the projective determinantal variety of rank at most \(r-1\) has codimension \(s-r+1\), by choosing an \((r-1)\)-dimensional image and then the map into it. Apply the projective dimension theorem to the disjoint projectivized subspace. Hence
\[
 w\le s-r+1,\qquad s\le w-r+1,\qquad r\le1 .
\]
But \(w,s\ge c\) by the tight-step estimate, so \(r=ws/n>1\), a contradiction. This excludes the next rank without assuming a single invertible slice. It does not exclude larger exchanged ranks.
