# Opposite contractions at saturation

[PrimeOrbOpposite29](../../../../drafts/orb-phase2-29/simultaneous/opposite/PrimeOrbOpposite29.lean.txt) uses the exact raw table definitions and width bounds in PrimeOrbRawRank29. It assumes that every integer reading equals the crossed target. With \(u+v\le 2k\), the two width bounds force \(u=v=k\), also when \(k=0\). All four bond index types can then be identified with \(L=\mathrm{Fin}(2^k)\). The two casts in liftTable implement exactly these identifications, then map the integer entry into the chosen field.

Write \(T_1,T_2,T_3,T_4\) for the resulting tables. With \(K\) and \(B\) the matrices in matrices, their entries are
\[
 K_{ij,ts}=\sum_a T_1(a,i,t)T_3(a,j,s),\qquad
 B_{ts,ij}=\sum_b T_2(b,i,s)T_4(b,j,t).
\]
Both matrices are explicit functions of the input. There is no choice of factorization or basis. K_apply and B_apply give these formulas. The left reshape uses \(K_{ij,ts}\) in row \(it\), column \(js\). The right reshape uses \(B_{ts,ij}\) in row \(is\), column \(jt\). Consequently each reshaped matrix is a product through \(L\), and its rank is at most \(2^k\).

To check the ordering, define the adjacent product matrices
\[
 U_{ab,st}=\sum_i T_1(a,i,t)T_2(b,i,s),\qquad
 V_{st,cd}=\sum_j T_3(c,j,s)T_4(d,j,t).
\]
The data give \(UV=I\) over any field by casting, including fields of positive characteristic. The matrices are square, so \(VU=I\). Direct expansion and summation in the other order give
\[
 (BK)_{ts,uv}=(VU)_{vt,su}.
\]
The latter entry equals one exactly when \(v=s\) and \(t=u\), and is otherwise zero. This is the identity in the former order as well. Thus \(BK=KB=I\). The field identity adjacent_iff also gives the reverse implication at the level of these tensors. The inverse theorem identifies Lean's matrix inverse \(K^{-1}\) with the specified \(B\).

For rational matrices use PrimeOrb.Opposite.matrices ℚ t hu hv h. Its four conjuncts are \(KB=I\), \(BK=I\), the left rank bound and the right rank bound. The saturated wrapper hides the explicit matrices. The tight wrapper additionally infers the two width equalities. There are no hypotheses on signs, magnitudes, monomiality or parity. In particular this result by itself supplies no obstruction for odd \(k\).

Status pending the shared guard. These are the intended statements and the written argument. A kernel check is still needed.
