# Exact shared labels from the raw cylinder observations

**GREAT NEWS.** Arbitrary polynomial observations of the actual class rows reduce integrally to linear readings in each letter. The exact denominator of word equality survives every increase in degree. On the Taylor side, **degree two suffices to remove every denominator**, although the required coefficient sizes stay large. This includes the joint labels in the [actual crossing target](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryJoint.lean#L66).

All theorems in this note are written proofs. The [exact check](CheckLabels.py) verifies finite cases. See [the modular and coefficient bounds](QuadraticLabels.md) and [unit quaternion model](TraceRank.md) for the complementary results.

## Question and answer

An input label \((j,x)\) is supplied only through the real coordinates of its joint column
\[
C_{j,x}(m,b)=(-1/m)^j R_x(b),\qquad
R_x(b)=\prod_{h=1}^{\ell} M_{x_h b_h},
\qquad 0\le j\le k,\quad 1\le m\le k+1.
\]
These are the actual [table](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryMatrix.lean#L16), [word](../../../../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean#L25) and [column](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryJoint.lean#L17) conventions. For an exact function \(f\) on several such inputs, the denominator is the least positive \(D\) such that \(Df\) is an integer-coefficient polynomial in their coordinates. Equivalently every common denominator must be divisible by this \(D\).

| Available labels in each slot | Equality of two slots | Crossed equality of four slots |
|---|---:|---:|
| All twelve letters independently at each site | \(72^\ell\) | \(72^{2\ell}\) |
| Actual binary word encoding | \(2^\ell\) | \(4^\ell\) |

Both rows permit all Taylor indices and include \(k=0\) and \(\ell=0\). Each optimum uses degree at most **two per joint input**, or one per word input if \(k=0\). The bounds also apply to ordered real quaternion products obtained by packing coordinates, taking conjugates, multiplying, adding and extracting components, including the scalar part (half the complex matrix trace). These operations expand into integer polynomials. Rational constants are charged through the expanded polynomial denominator. Integer polynomials themselves use scalar quaternions, or can use real readings extracted by a fixed frame. A nonlinear test such as exact zero comparison, a division by a variable, or a lookup using the original label changes the question.

## Why the word calculation is exact at all degrees

In [CylinderTwelve](../../../../cylinder-channels/source/CylinderTwelve.lean#L13) the matrix is \(M=Q\otimes A\). The four columns of \(Q\) are \(1,u,v,-uv\), with \(u^2=v^2=1\) pointwise. Those of \(A\) are \(1,\epsilon,c\), with
\[
\epsilon^2=1,\qquad \epsilon c=c,\qquad c^2=1+\epsilon-c.
\]
Thus every pointwise product is an integral combination of the original columns. This holds independently at every site and on each external slot. There is a constant column. Since both original matrices have orthogonal nonzero rows, all products of columns across sites and slots give a basis over the rationals. An integer polynomial in the readings therefore has **integer coefficients in this basis**, and the converse is immediate. Noncommuting factors do not bypass this statement because each Hamilton component is a signed sum of coordinate monomials.

The coordinates of the single-letter equality matrix in this basis are
\[
M^{-1}M^{-\top}
=\tfrac14 I_4\otimes \tfrac1{18}
 \begin{pmatrix}7&-2&1\\-2&7&1\\1&1&4\end{pmatrix}.
\]
Indeed \(Q^\top Q=4I\) and \(A^{-1}=A^\top\mathop{\mathrm{diag}}\nolimits(1/6,1/2,1/3)\). The occurrence of \(1/72\) proves necessity and the whole display proves sufficiency. Tensoring over \(\ell\) sites and over independent equality pairs gives the claimed powers. This is a statement about two independently variable inputs. For a single fixed word \(x\) the corresponding selector denominator is instead \(\prod_h 24/\mu(x_h)\), where \(\mu=(1,3,2)\). The actual [multiplicity-corrected dual](../../../../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean#L15) gives the upper bound and a coefficient with numerator one.

The [binary encoding](../../../../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean#L63) uses the turn row \((1,1,1)\) of \(A\) and the first two rows of \(Q\). Restricted columns are signs times the two functions \(1,s\) for \(s=\pm1\). Their integral algebra has precisely that basis. Equality is \((1+ss')/2\). The code uses every bit word, so the tensor argument gives the smaller denominators without a hidden factor of three. These binary denominators divide the dyadic scale in the [original Fit](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean#L33) for the specified split. The twelve-letter denominator is **not** an obstruction for arbitrary injective subcodes.

## Returning to the joint input

Restricting all Taylor indices to zero recovers the word calculation, proving the lower bounds. Conversely let \(P_j\) be an integer homogeneous quadratic in the Taylor entries selecting the index \(j\) as constructed in [QuadraticLabels](QuadraticLabels.md). Write \(b_0\) for the all-constant column. For each monomial \(X_m X_n\) of \(P_j\), use the two observed coordinates
\[
 C_{i,x}(m,b)\,C_{i,x}(n,b_0).
\]
Summing with the same coefficients gives \(\mathbf1_{i=j}R_x(b)\). Apply the word readers to these selected coordinates and sum over the matching Taylor indices. This attains the same denominators and proves the table. The [actual splitCode](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean#L26) ranges over the whole Cartesian product of its Taylor indices and binary words, as needed for the matching lower bound.

## A literal 12-letter quaternion code and its limitation

This separate calculation explains where the original labels matter. A unit real quaternion with dyadic coordinates must be one of exactly 24 points. Clear a smallest denominator \(2^h\). If \(h\ge2\), the sum of four squares is zero modulo eight with some odd coordinate, impossible since squares are \(0,1,4\) modulo eight. For \(h=1\) all four coordinates must be odd and equal to \(\pm1\) before rescaling. At \(h=0\) one is \(\pm1\) and the other three vanish. These are the 24 Hurwitz units.

The four quaternions \(q_r=Q_r/2\) formed directly from the residue rows give an orthonormal frame. Set \(\tau=(1+i+j+k)/2\). The twelve products \(q_r\tau^h,\ h=0,1,2\), give one representative of each antipodal pair. Indeed in one frame the scalar products are zero for distinct members. Between frames they are \(\pm1/2\), since \(q_s^{-1}q_r\) is a signed coordinate unit (check the four rows), and \(\tau,\tau^2\) have half coordinates. The relative quaternion \(H=(q_s\tau^b)^{-1}q_r\tau^a\) is a Hurwitz unit. Its identity-line test is
\[
H_{\rm re}^{\,2}(1-4 H_i^2).
\]
This equals one exactly on the equal labels and zero elsewhere. The product of the tests over sites gives the shared word indicator. The physical \(i\) component is significant. A dyadic polynomial of the scalar part alone cannot separate \(+1\) from \(-1/2\), which agree modulo three. Both occur in this code.

There is no conflict with the \(72^\ell\) result. The 12-point assignment starts with the individual letter. A dyadic polynomial applied to the raw class row cannot even assign **distinct dyadic units** to the twelve classes. At fixed residue the identity and turn rows agree modulo three. Distinct dyadic units remain distinct modulo three, since after clearing a factor two they have either one coordinate \(\pm2\) or four coordinates \(\pm1\). Thus the raw reading must pay an odd denominator somewhere to build such a code. This also rules out one dyadic unit per complete word once the alphabet exceeds 24 distinct words, independently by cardinality. No identification of group laws on the 24 elements is used.

## Sources and evidence

I checked Night prior, the source declarations, history, equivalence and structural previews in the global research engine, and the [general cylinder map](../../../../liu-cylinder/Cylinder.md#L24). The source copies of CylinderTwelve, CylinderWire, RecoveryMatrix, RecoveryJoint and RecoveryPrice agreed by SHA-256 between release28 and revision-work. On the existing 4.37.0 project paths, the corresponding L37/day19/unified20/lib objects matched hashes and file identities in L37/revision-audit/lib for the two Cylinder modules, and L37/root19/lib for the three Recovery modules. SHA-256 prefixes in that order were 0dc6c560, 3b36de8b, c53e97a5, 763d92d5 and 88173d11. These checks identify the sources and artifacts. They do not replay the imports.

Exact rational checks cover the 144 column products, the 144 relative quaternion tests, and every selector in dimensions 1 through 20 after the integral height reduction. They also check the [trace-power construction](TraceRank.md) on eight rational units and the low-rank modular examples at four precision exponents. The proofs for general sizes are written arguments. No new Lean job was added to the crowded shared queue.
