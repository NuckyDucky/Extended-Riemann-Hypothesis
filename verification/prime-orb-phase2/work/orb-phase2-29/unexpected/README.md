# Recovering the eight triangles with one quaternion reference

**Lean checked.** One nonzero reference triangle and sixteen real cyclic sums determine all eight centred triangles up to one common cyclic turn. One independent scalar reading fixes that turn. The other seven triangles can vanish. No spanning hypothesis is needed. This uses the [original integer marks](../../../../cylinder-painting-research/CylinderCornerInteraction.lean#L16) and works over the reals too.

The eight triangles retain their labels. Order each as \(g,gr,gr^2\) with one fixed three-cycle \(r\) of trivial residue. In the [matrix display](../../../../liu-cylinder/Matrices.html#L66), reverse the order of the last two odd positions if using this right action, since \(sr=r^2s\). Return the eight means separately if the original data are uncentred.

## What to measure

For \(p=(x,y,z)\), \(x+y+z=0\), put \(Rp=(y,z,x)\). Select a nonzero reference \(a\) and record its index. If every triangle vanishes the centred data are already known. For fixed reference index, [by_offsets](../../../../orb-cylinder/proofs/CornerCube.lean#L157) uses the following data.

| Triangle | First reading | Second reading |
|---|---|---|
| Reference \(a\) | \(\sum_j a_j^3\) | \(\sum_j a_j^2 a_{j+1}\) |
| Each other \(p\) | \(\sum_j p_j a_j\) | \(\sum_j p_j a_{j+1}\) |

Indices are cyclic. These are sixteen fibre-specific real numbers. They require access to labelled mixed measurements. A global Gram matrix by itself does not supply them.

## Why the orientation survives

Write \(A=i-j,\ B=j+k,\ C=-i-k,\ N=i+j-k,\ P=xA+yB+zC\). The quaternion \(PA=-3x+(y-z)N\) lies in a plane where \(N^2=-3\). Multiplying by the **same first corner** before cubing gives

\[
Q(p)=(PA)^3=-36\sum_j p_j^3+12(y-z)(x-y)(x-z)N.
\]

The real part forgets reflection. The imaginary coefficient is \(24\) and \(-24\) for \((1,0,-1)\) and \((1,-1,0)\) respectively. The [checked factorization](../../../../orb-cylinder/proofs/CornerCube.lean#L82) is
\[
\|Q(p)-Q(q)\|^2=216\prod_{j=0}^2 \|p-R^j q\|_2^2.
\]
Hence an identical cube leaves precisely the three cyclic choices. The [ordered products](../../../../orb-cylinder/proofs/CornerCube.lean#L128) \(P P_a\) align every other triangle to that choice, since their squared separation with fixed reference is \(9\|a\|_2^2\|p-q\|_2^2\). Both products are given by the table via [pair_read and triple_read](../../../../orb-cylinder/proofs/CornerCube.lean#L52).

**Explicit inverse, written.** Choose any cube root \(b\) of \(Q(a)\) in the plane \(\mathbb R+\mathbb RN\). Then \(P_a=-bA/2\). For a supplied product \(D_p=P P_a\), recover \(P=-D_p P_a/\|P_a\|^2\). If \(PA=s+tN\), recover \(x=-s/3,\ y=(t-x)/2,\ z=(-t-x)/2\). The three cube roots give the three common turns. A large reference norm improves conditioning of the division.

**One last independent mark.** From any orientation of the reference, compare the minimum pairwise gaps among the three candidates for \(x\) and among the three candidates for \(y-z\). Request only the larger-gap reading in the original frame. [phase_gap, phase_sharp and absolute](../../../../orb-cylinder/proofs/CornerCube.lean#L199) show that the separation is at least \(\sqrt{3/14}\,\|a\|_2\), sharp for \((-5,1,4)\). This selection is unchanged by a common turn. With exact cyclic data, an error strictly below half this gap in the last reading still selects the correct candidate.

## A separate test using the global pair data

**Lean checked.** With the [actual matrix normalization](../../../../orb-cylinder/proofs/FibreCubic.lean#L237), any real triangle-centred \(v\) of squared norm at most 384 satisfies
\[
\min_p\|v-K_p\|_2^2\le (3072+\sum_i v_i^3)/4.
\]
The constant is sharp. On integral entries a non-kernel vector must have cubic sum at least \(-2616\), an exact gap of 456 by a [written proof and finite check](Details.md#integer-gap-on-the-cylinder).

For arbitrary finite groups and equal-size fibres of size at least three, [recover](../../../../orb-cylinder/proofs/FibreCubic.lean#L210) shows how to match a **known** template up to translation using ordinary pair correlations plus a single weighted cubic. The required linear synthesis certificate, error estimate and counterexample to a universal single probe are in [Details](Details.md). Translation-invariant measurements still leave the opposite-residue translation ambiguous. The first construction uses labelled triangles, so it has different inputs.

[Lean evidence and source pins](Details.md#prior-work-and-verification) · [Quaternion source](../../../../orb-cylinder/proofs/CornerCube.lean) · [Matched test source](../../../../orb-cylinder/proofs/FibreCubic.lean) · [Finite check](CheckFibre.py)
