# Recovering four bounded integer faces

**Written proof.** I checked [Flow](../../PrimeOrbFlow29.lean), [FlowSquare](../../PrimeOrbFlowSquare29.lean), [Flat](../../PrimeOrbFlat29.lean), [Flatten](../../PrimeOrbFlatten29.lean), [Square](../../PrimeOrbSquare29.lean) and the already checked [Unit.identity](../../../orb-support-triangle29/PrimeOrbUnit29.lean) with its [log](../../../../reports/orb-support-triangle29/PrimeOrbUnit29-4.log). The following argument connects their statements. The full reverse construction below is a mathematical derivation.

## Extracting the faces

Use the actual PatchPolygon definition. At each site put the board letter and an independent tag for every endpoint there. For a tuple of these local data sum \(g(x,y)\) over hidden states whose endpoint readouts equal the given tags. Ignore loops after requiring local matching. This integer array \(F\) contracts back to the given evaluation by identifying the two tags on each edge.

The tag mask is rectangular for every splice, by locality. Thus `SeparableAt.mask` and `SeparableAt.trace` give all the one-site rectangle identities for \(F\), even when the hidden space is abstract. No decomposition of that space into site factors is assumed. For a nonzero \(F\), flatten at the first site and divide a nonzero row by its positive content. The remaining primitive row vector spans every row over the rationals, and Bézout makes all scalar multipliers integers. The remaining row inherits the rectangle identities on the other sites. Repeat to get integer faces \(A_i\) with \(F=\prod_i A_i\). The zero case uses one zero face.

For `Small H`, fixed external letters and varying endpoint tags, each hidden state occurs at most once. Consequently
\[
 \prod_i\max_{x_i}\sum_{p_i}|A_i(x_i,p_i)|
 =\max_x\sum_p|F(x,p)|\le |\Omega|\,\max|g|\le2^{2Hw}.
\]
Here \(p_i\) is the full tuple of tags at site \(i\). In the nonzero case every factor on the left is an integer at least one, so each face separately satisfies the same bound.

## Equal diagonals and the Plücker identity

The exact flow on four sites has only one possible crossing. At a terminal noncrossing leaf of the pure crossing with chunk \(k>0\), the two diagonal widths are both \(d=w\bmod k\), the opposite pairs have widths \(u,u\) and \(v,v\), and \(u+v+d\le w\). The step count is exactly \(\lfloor w/k\rfloor\). At \(k=\lfloor w/J\rfloor\) and \(w\ge J^2\), this gives \(d=w\bmod J\) and exactly \(J\) steps.

Write the independent old diagonal endpoint bits in cyclic order \(a,b,c,d'\). In the orientation of `Triangle.Unit.identity`,
\[
 \delta_{ac}\delta_{bd'}
 =\sum_{i,j}\delta_{ai}\epsilon_{ib}\delta_{cj}\epsilon_{jd'}
 +\sum_{s,t}\delta_{at}\delta_{bs}\delta_{cs}\delta_{d't},
 \qquad\epsilon_{pq}=q-p .
\]
The first term adds one horizontal bit on each opposite horizontal edge. The second adds one vertical bit on each opposite vertical edge. Multiplying the identity over the \(d\) coordinates gives \(2^d\) terms. A pattern with \(h\) horizontal choices has widths \(u+h,v+d-h\), so remains legal.

**No spare exponent is needed.** For fixed new labels the old bits are forced site by site. A delta selects the same bit and an epsilon selects the complementary bit with sign \(+1\) or \(-1\). Each new face is exactly a signed permutation of its old entries. Even the displayed product of row norms is unchanged per pattern. Each face remains bounded by \(2^{2Hw}\), and the outer coefficient and approximation precision are unchanged. For a list of size at most \(2^r\), the new size is at most \(2^{r+d}\). For \(J=1\) the count is unchanged. An outer dyadic \(2^e\) remains external and satisfies its previous bound.

## Unequal diagonals with load only

For a relaxed leaf put the larger diagonal \(D\) on 13 and the smaller \(d<k\) on 24, after rotation if necessary. Write side widths \(x=12,y=23,x'=34,y'=14\). Set
\[
 U=\lfloor(w-x-y)/2\rfloor,\quad V=\lfloor(w-x'-y')/2\rfloor .
\]
Loads at 1 and 3 imply \(D\le U+V+1\). Fix all \(d\) bits of the smaller diagonal and, only if necessary, one bit of the larger. Route the remaining \(D'=\min(D,U+V)\) bits via 2 and 4 in amounts \(a+b=D'\), \(a\le U,b\le V\). The resulting widths
\[
  \max(x+a,x'+b)+\max(y+a,y'+b)\le w
\]
satisfy all four inequalities by the definitions of \(U,V\) and the loads at 1 and 3. The extra bit is needed in this routing only if both loads there saturate and both numerators defining \(U,V\) are odd. Fixing, routing, and padding with a fixed zero label give individual face entries bounded as before. The count factor is at most \(2^{d+1}\le2^k\).

When \(D=d\) but opposite sides differ, Plücker also applies. Each horizontal/vertical maximum is attained on two adjacent edges, so their sum plus \(d\) is at most \(w\) by the common endpoint's load. More generally apply Plücker first to the \(d\) matched coordinates and route only \(D-d\) unmatched bits. The new loads at every site before routing are the same as in the given web.

## Other checks

The uniform constants in `Flat.truncate` are chosen before the width and input. The minimum list denominator there is a weak inequality, \(\mathrm{depth}\,D\le Jd\), because the target cap is \(\lfloor w/D\rfloor\). The strict inequality in the clipped fixed-leg proof reserves space for real corrections. `HardWeb` allows the polygon to depend on \(H\), with \(N,C,A,D,J\) fixed. All leaf heights and the exponent bound must be uniform.

In [FibreBasis](../../PrimeOrbFibreBasis29.lean) and [Fibres](../../PrimeOrbFibres29.lean), rational row selection takes actual integer rows with zero padding. It extends all the linear annihilations to the original families before pairing. Thus varying bases at the selected letters preserve the shared index and the actual height. The simple numerical criterion can be relaxed on paper. For \(b=1,h=42,N=2^w\) it suffices that
\[
 3(n+1)m\le N,\qquad 12s+4N\le17Nm+12m.
\]
Indeed \(nm(m+1)+m^2\le N(m+1)/3-m\), leaving a total budget \(7Nm/4\). The existing condition \(4s\le5Nm\) still suffices with the improved first bound whenever \(m\ge2\).
