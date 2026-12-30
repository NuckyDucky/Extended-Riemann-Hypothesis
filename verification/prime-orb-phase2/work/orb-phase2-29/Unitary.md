# When an opposite contraction is unitary

This is a written result over the complex numbers for the HIGH width question. The extra hypothesis is on an observable matrix formed by contracting two opposite faces. The signs of the faces are free. See also the [independent algebraic approach](review/Odd.md) and the [finite support approach](PrimeOrbFans29.lean).

## Statement

Let \(V_1,\ldots,V_4\) have the same dimension \(n\). Pick orthonormal coordinates on these four complex spaces. Let
\[
 K:V_2\otimes V_4\longrightarrow V_1\otimes V_3,\qquad
 L:V_3\otimes V_1\longrightarrow V_2\otimes V_4
\]
have operator Schmidt ranks at most \(n\) for these orderings. Suppose that \(KL\) exchanges its input factors. If \(K\) is unitary, then \(n\) is a perfect square. In fact both operator Schmidt decompositions have \(n\) nonzero weights and each weight is \(\sqrt n\), using Hilbert–Schmidt unit vectors in both factors.

Assume \(n>0\) throughout. The zero-dimensional assertion is immediate. It suffices for some choice of bases on the four individual spaces to make \(K\) unitary. A scalar can be absorbed into one of the bases. Independent invertible changes on the four factors preserve both ranks and the equation, when used consistently.

At the two equal cuts an exact signed raw crossing gives such an inverse pair by contracting opposite faces. Use \(K=\sum A_a\otimes C_a,\ L=\sum B_b\otimes D_b\) with the conventions of [Odd](review/Odd.md). The indexing in [Opposite](../../drafts/orb-phase2-29/simultaneous/opposite/PrimeOrbOpposite29.lean.txt) regards the opposite pair as a matrix with the other arrow direction. Transposition and the indicated factor orders identify the two descriptions. Only the unitarity condition remains additional. In particular, \(n=2^k\) then forces \(k\) even.

## Equality in two uses of Cauchy–Schwarz

Write \(F\) for the swap and take Schmidt decompositions
\[
 K=\sum_i s_i A_i\otimes C_i,\qquad
 L=\sum_j t_j B_j\otimes D_j.
\]
Each of the four matrix families is separately orthonormal for \(\mathop{\mathrm{Tr}}\nolimits(X^*Y)\). The weights are strictly positive reals. The tensor
\(\sum_{ij}s_it_j A_iB_j\otimes C_iD_j=F\)
has rank \(n^2\) in the displayed two factors, as is seen from matrix units. Both lists have length \(n\), and both product families are bases. In particular every \(A_iB_j\ne0\).

Since \(K,L\) are both unitary, partial traces of \(KK^*,K^*K\) and the two analogous identities for \(L\) give
\[
 \sum_i s_i^2A_i^*A_i=nI,\qquad \sum_i s_i^2 A_iA_i^*=nI,
\]
and the same for \(C\), \(B\) and \(D\) with their own weights. Thus each of the following sums equals \(n^2\).
\[
 \sum_{ij}s_i^2\|A_iB_j\|_2^2,\quad
 \sum_{ij}t_j^2\|C_iD_j\|_2^2,\quad
 \sum_{ij}t_j^2\|A_iB_j\|_2^2,\quad
 \sum_{ij}s_i^2\|C_iD_j\|_2^2.
\]
Here \(\|\cdot\|_2\) is the Hilbert–Schmidt norm. For instance in the first sum, sum over \(i\) using \(nI\), then use the \(n\) unit vectors \(B_j\). In the third sum, sum over \(j\) first using \(\sum t_j^2B_jB_j^*=nI\).

Since \(\mathop{\mathrm{Tr}}\nolimits(F^*KL)=n^2\), the mixed term
\(\sum s_it_j\mathop{\mathrm{Tr}}\nolimits(A_iB_jC_iD_j)\)
is \(n^2\). Subtraction makes the sum of squared differences vanish for either assignment of weights. Consequently
\[
 s_i A_iB_j=t_j D_j^* C_i^*,\qquad
 t_j A_iB_j=s_i D_j^* C_i^*.
\]
All products are nonzero, so all weights agree. The squared norm of \(K\) is \(n^2\), giving \(s_i=t_j=\sqrt n\). Cyclically rotating the trace and using the same norm argument also gives
\[
 A_i B_j=D_j^* C_i^*,\qquad B_j C_i=A_i^* D_j^* .
\]

## Two commuting matrix algebras

Let \(E,G\subseteq\mathop{\mathrm{End}}\nolimits(V_1)\) be the unital algebras generated respectively by \(A_i A_l^*\) and \(D_j^*D_m\). The identities imply
\[
 A_i A_l^* D_j^* D_m
 = A_i B_j C_l D_m
 = D_j^* C_i^* C_l D_m
 = D_j^* D_m A_i A_l^*.
\]
For the last equality use \(D_m A_i = C_i^* B_m^*\) and \(B_m^* A_l^*=C_l D_m\). Thus the algebras commute. Their products span the whole matrix space because each of \(A_i B_j\) and \(C_l D_m\) runs over a basis of the corresponding rectangular space.

Both are star-closed and each center is scalar, since a central element commutes with both algebras. In finite dimension this means they are full matrix algebras acting with multiplicity. Here is the elementary reduction. Choose an orthogonal decomposition \(I=\sum P_h\) into nonzero minimal projections in \(E\). Spectral projections of a self-adjoint matrix are polynomials in it. Hence \(P_h E P_h=\mathbb C P_h\). If \(P_h E P_k\) is nonzero, any nonzero element of it is a scalar times an isometry between the two ranges, by taking its two squared norms in the corner algebras. Their ranks agree, and this corner is one-dimensional. Connectivity by such corners is an equivalence relation since isometries compose. Each class sum is central, so there is a single class. Identify all ranges with one fixed range by these isometries. Composing them gives all matrix units between the ranges. Hence in suitable orthonormal coordinates
\[
 E=M_r\otimes I_s,\qquad G\subseteq I_r\otimes M_s,\qquad rs=n .
\]
The inclusion follows by commuting with the matrix units and equality follows by spanning.

For a short dimension proof, take \(X\in E\) of Hilbert–Schmidt norm one. Orthonormality of the \(A_l\) and the flat weights give
\[
 \sum_{i,l}|\mathop{\mathrm{Tr}}\nolimits(X^* A_i A_l^*)|^2
 \le \sum_i\|X^* A_i\|_2^2 =1 .
\]
Summing over an orthonormal basis of \(E\) gives \(r^2\ge \sum_{il}\|A_i A_l^*\|_2^2=n\).
Apply the same argument with \(D_j^*\) to get \(s^2\ge n\). Since \(rs=n\), both are equalities. This proves the assertion.

There is extra structure in the equality. Bessel is sharp for every basis member \(X\) and every \(i\), so \(X^*A_i\) belongs to the span of the \(A_l\). Hence \(E\) acts on that span. The [stabilizer argument](review/Odd.md) applies directly. Even without it, in the above coordinates all rows of the family at any fixed multiplicity index have the same Gram matrix, and the rows at distinct indices are mutually orthogonal by \(A_iA_l^*\in M_r\otimes I_s\). Each row space has dimension \(r\) since the families together have zero common kernel. Choosing matched orthonormal bases in these spaces makes \(A_i=X_i\otimes I_s\). Their independence fills this whole space. The same procedure on \(D_j^*\) gives the other factor, using only a basis change on its own source. The trace-dual products determine the two remaining families up to the intervening choice of basis.

This argument supplies a test on any one opposite contraction. It gives no proof that an arbitrary signed integral solution admits the required four separate inner products. The lower bound on a single exact column also leaves the list problem untouched.
