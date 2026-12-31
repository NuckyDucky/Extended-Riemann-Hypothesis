# Rational winding and quaternion actions

**Written result.** Independent commuting unital actions of the rational Hamilton algebra and the winding matrices below require at least eight rational dimensions on a nonzero space. Eight suffice. Even one of the winding matrices already rules out four. This is a test for a proposed representation. The existing scalar readings impose no such commuting-action requirement.

## A concrete test

Take the two matrices in [Torus.lean](../orb-three29/Torus.lean#L11), also defined in [Area.lean](../orb-three29/Area.lean#L11). They act on the form \(Q(u,v)=2u^2+3uv+4v^2\) of [WindingPlanes.lean](../orb-three29/WindingPlanes.lean#L7). Choose

\[
R=R(1,2)=\begin{pmatrix}5&8\\-4&-1\end{pmatrix},\qquad
S=S(1,1)=\begin{pmatrix}2&5\\1&-2\end{pmatrix}.
\]

Their determinants are \(27,-9\). Both satisfy the odd determinant conditions of the parity formulas in Area. Put \(J=R-2I\). Direct multiplication gives

\[
J^2=-23I,\qquad S^2=9I,\qquad JS=-SJ=\begin{pmatrix}14&-1\\-11&-14\end{pmatrix}.
\]

The same \(J\) arises from the prime determinant example \(R(5,2)-6I\), with determinant \(59\) before subtracting the scalar. The algebra \(\mathbb Q[J]\) is a quadratic field. Its intersection with \(\mathbb Q[J]S\) is zero since otherwise \(S\) would commute with \(J\). These two planes span \(M_2(\mathbb Q)\).

The signed axes in [OrderMoment.lean](../orb-three29/OrderMoment.lean#L39) generate \(D=(-1,-1)_{\mathbb Q}\) over the rationals. Its norm is a sum of four squares, so it is a division algebra. **No element of \(D\) squares to \(-23\).** Such an element would have zero scalar part since the vector component of \((a+v)^2\) is \(2av\). Clearing denominators in its squared length would give

\[
x^2+y^2+z^2=23t^2
\]

with coprime integer quadruple and \(t\ne0\). An even \(t\) forces all three coordinates even modulo 4. An odd \(t\) gives 7 modulo 8, impossible for a sum of three residues in \(\{0,1,4\}\).

Consequently a unital rational algebra map from the winding field into \(D\) is impossible. More strongly, any nonzero rational space carrying a unital left \(D\)-action has dimension divisible by four. In dimension four it is a single copy of \(D\). A commuting operator must act by right multiplication by its value on \(1\), precluding \(J^2=-23I\). On \(D\otimes_{\mathbb Q}\mathbb Q^2\), left multiplication on the first factor and the given matrices on the second supply both actions. In fact any such simultaneous space for the full matrix algebra has dimension divisible by eight. The diagonal matrix units split it into two isomorphic \(D\)-modules via the off-diagonal units.

The field matters. Over the reals, right multiplication by \(\sqrt{23}\,i\) already realizes the single relation for \(J\). It does not realize the full matrix algebra in the Hamilton commutant. The rational statement concerns the axis algebra and integral matrices. The real weights in [OrderTags.lean](../orb-three29/OrderTags.lean#L8) have no rationality premise.

## Ju’s two-edge obstruction

[Ju, 2612.13376v1](papers/2612.13376v1.txt), Definition 1.1 and Theorem 1.2, constructs particular pure weight-two rational compatible geometric systems. A common represented model is one reductive group over the coefficient field with one faithful representation matching the aggregate at every finite place. Local identifications may forget labels. Extending the Galois ground field and extending the coefficient field are different operations.

The smallest admissible connected terminal example is \(q-1-t\) with both multiplicities one. Neither edge alone connects the terminals. Together over \(\mathbb Q\) the absolute multiplicities on \(S\otimes T,S\otimes U_1^\pm,T\otimes U_1^\pm\) are \(4,1,5\), respectively, by §5. The unique large ideal identifies \(q\) and the multiplicity-four neighbour identifies \(t\). The real odd edges force equal terminal split/quaternionic bits by Lemma 5.1. Yet the finite terminal Brauer classes differ by the Hamilton class, with total invariant \(1/2\), contradicting reciprocity. For odd coefficient degree the same discrepancy persists after summation over places. Doubling either edge disconnects the odd support. Even coefficient degree also permits a model by §4. A single edge cannot witness this failure since the paper excludes \(qt\).

The construction uses auxiliary real multiplication by \(\mathbb Q(\sqrt5)\), the local halves in §3, and intrinsic vector envelopes. The winding field here is \(\mathbb Q(\sqrt{-23})\). Neither its discriminant nor the six tags supplies Ju’s local systems or the absolute multiplicities. In particular the eight-dimensional tensor construction above answers a commuting-action question only. No conclusion about a Galois model or a signed prime bound follows.

## Evidence

The first catalogue bridge from OrbWinding.shells led to [FrameQuat29.quat_frame](../phase-frame-orb29/FrameQuat29.lean#L32). Turns.three supplies coprimality with 3 to frame. The caller also needs the exact point, isotropy and turns on the relevant divisors. Its conclusion is a unit quaternion frame with signed extensions. The frozen full graph for declaration 5036376 in lib-phase-frame-orb29-a3ac91eb31, revision 7c3104edfd2c58969136da696b0d91d1697a64f3720f4066a5002a849d9b4339, found both required names, 19,001 reached, zero missing and the three standard axioms. This is loaded evidence without replay. The matrix argument and paper comparison above are written mathematics. No new Lean check was run.
