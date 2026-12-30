# Every integral shift identity of the two ellipse counts

**Written theorem.** Fix \(d\ge1\) [independent balanced prime axes](../../../../liu-cylinder/research/hankel/EllipseTower.lean#L11) and let \(T_i F(n)=F(p_i n)\). Write \(A(n),B(n)\) for the [two ellipse counts](../../../../liu-cylinder/research/hankel/FullTurn.md#1-what-the-camera-measures), \(M=A+2B,\ D=A-B\). All assertions here hold as function identities for **every positive multiplier** \(n\), including those divisible by the selected primes.

In \(\mathbb Z[X_1,\ldots,X_d]\), set \(P_i=(X_i-1)^2,\ Q_i=X_i^2+X_i+1\) and \(I=(P_i), J=(Q_i)\). For either \(F=A\) or \(B\),
\[
 \{f:f(T)F=0\}=I\cap J
 =\left(P_1 Q_1,\ (X_i-X_1)(X_i X_1-1)\ (2\le i\le d)\right).
\]
Thus a quartic recurrence on just one axis and one four-term relation per other axis generate every integral constant-coefficient identity among the shifts. For example
\[
 F(np^2q)+F(nq)=F(npq^2)+F(np).
\]
For \(A\) this example already follows by applying the [neighbor calculation](../../../../liu-cylinder/research/hankel/EllipseCurvature.lean#L24) at \(npq\).

The quotient by the displayed relations is a free abelian group with basis
\[
 \mathcal B=\{X_1^a\prod_{i>1}X_i^{b_i}:0\le a\le3,\ b_i\in\{0,1\}\}.
\]
The two functions generate different lattices of translates. The shifts of \(A\) span a sublattice of the shifts of \(B\) with quotient \((\mathbb Z/2)^{2^d}\). The product ideal \(IJ\) misses a different finite group of relations,
\[
 (I\cap J)/IJ \cong (\mathbb Z/3)^{(d-1)2^d}.
\]

## A complete list from a finite Hankel matrix

By [grid and strip](../../../../liu-cylinder/research/hankel/HelixCorners.lean#L54), factoring \(n=m\prod_i p_i^{a_i}\) with \(m\) free of the axes gives
\[
 M(n)=M(m)\prod_i(1+a_i),\qquad D(n)=D(m)\prod_i\chi(1+a_i),
\]
with \(\chi=0,1,-1\) on residues \(0,1,2\). Thus \(I\) kills \(M\) and \(J\) kills \(D\). Every element of \(I\cap J\) kills both counts. The displayed generators lie there by
\[
 X_1P_i-X_iP_1=X_1Q_i-X_iQ_1=(X_i-X_1)(X_iX_1-1).
\]
Modulo the quartic \(P_1Q_1=X_1^4-X_1^3-X_1+1\), \(X_1\) is invertible. Dividing the other relations by \(X_1\) gives monic quadratics \(X_i^2-(X_1+X_1^{-1})X_i+1\) in distinct variables. Successive monic division gives the stated free basis. In particular \(\mathcal B\) has size \(2n_0\), where \(n_0=2^d\).

Let \(H_F\) have entries \(F(\prod_i p_i^{a_i+b_i})\) indexed by exponent vectors of \(\mathcal B\). To exclude any further relation it suffices to prove \(H_F\) invertible. Map the free quotient above into \(R/I\oplus R/J\), with \(R=\mathbb Z[X_1,\ldots,X_d]\), using the monomials of exponent at most one in each variable for each target. The cokernel is precisely \(R/(I+J)\) by subtraction of residues. Indeed two residues that agree there have representatives differing by an element of \(I+J\), and subtracting its two pieces gives a common representative. In \(R/I\), each \(X_i\) is a unit and \(Q_i=3X_i\), so
\[
 R/(I+J)\cong(\mathbb Z/3)[y_1,\ldots,y_d]/(y_i^2),\quad y_i=X_i-1.
\]
Thus the square integer matrix \(E\) for this map has determinant of modulus \(3^{n_0}\).

At input one, [the initial counts](../../../../liu-cylinder/research/hankel/EllipseInert.lean#L122) give \(M(1)=D(1)=2\). The two normalized pairings on the targets are tensor powers
\[
 U=\begin{pmatrix}1&2\\2&3\end{pmatrix}^{\otimes d},\qquad
 V=\begin{pmatrix}1&-1\\-1&0\end{pmatrix}^{\otimes d}.
\]
Each is unimodular. These are the pairings of monomials under multiplication followed by the corresponding normalized value at one. Therefore, for \(c_A=2,\ c_B=-1\),
\[
 H_F=E^\mathsf T\mathop{\mathrm{diag}}\nolimits((2/3)U,(2c_F/3)V)E,\qquad
 |\det H_A|=8^{n_0},\quad |\det H_B|=4^{n_0}.
\]
This proves completeness, even if the test for a purported relation is restricted to axis-supported inputs. Every translate has unique integral coordinates on \(\mathcal B\). In fact \(H_B/2\) is unimodular, since every positive count pairs each lattice point with its negative and the determinant is a unit after division.

## The asymmetric cost of exchanging ellipses

For any selected axis \(X=T_i\), both ellipses admit forward-only formulas.
\[
 A=(X+X^2-X^3)B,\qquad 2B=(1+X+X^2-X^3)A.
\]
The first multiplier is 1 modulo \((X-1)^2\) and \(-2\) modulo \(X^2+X+1\). Adding one gives the second. Apply these to the two mass and difference decompositions.

In the \(B\)-translate lattice, changing to the \(A\) translates is multiplication by the first polynomial. The rational decomposition via \(E\) has eigenvalues 1 and \(-2\), each \(n_0\) times, so the index is \(2^{n_0}\). The second identity kills the quotient by two, proving the exact group asserted above. In particular **no integral combination of forward \(A\) counts on these axes produces \(B\)**, even with arbitrarily large exponents. Equivalently the Smith factors of \(H_A\) are \(n_0\) twos and \(n_0\) fours, since the matrix for the change of translates multiplies the unimodular \(H_B/2\) to give \(H_A/2\).

## The missing integral relations

To present \(I/IJ\), use \(P_i\) as generators. Any polynomial relation \(\sum a_i P_i=0\) is generated by the pair syzygies \(P_j e_i-P_i e_j\). Indeed modulo the first \(d-1\) generators the last \(P_d\) is monic in \(X_d\), hence a non-zero-divisor. Therefore \(a_d\) belongs to the earlier ideal. Subtract pair relations to clear it and induct. **These syzygies need to be retained modulo \(J\)**. Explicitly the correct presentation is
\[
 I/IJ\ \cong\ S^d/\langle 3(X_j e_i-X_i e_j): i<j\rangle,\qquad S=R/J.
\]
The map into \(R/J\) takes \(e_i\) to \(-3X_i\). Since \(S\) is free over the integers and each \(X_i\) a unit, its kernel before quotienting is the free \(S\)-module with basis \(X_1 e_i-X_i e_1\), \(i>1\). All pair relations span exactly three times this kernel. Thus the kernel after quotienting, \((I\cap J)/IJ\), is \((S/3S)^{d-1}\) as claimed. Thus the products generate all relations over the rationals. Over the integers they generate a proper sublattice for \(d>1\).

[Integer checks](HelixAggregate.py) · Log · [Concrete additive consequences](PrimeTrade.md). The loaded [HelixCorners](../../../../liu-cylinder/research/hankel/HelixCorners.lean) object in the joint replay shares file identity with its cylinder-thesis-437 counterpart and SHA256 670bb27fefb02a44d82490eb6b9be7659f956950c83835d1cee32b7149f11ffb. The ideal, group and determinant deductions here are written proofs.
