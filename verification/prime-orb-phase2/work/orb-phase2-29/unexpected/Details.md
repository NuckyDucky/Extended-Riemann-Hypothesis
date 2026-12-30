# Proofs and checks for the cubic tests

The [short report](README.md) gives the hypotheses and conclusions. The derivations below distinguish the Lean checks from additional written arguments.

## Matched translation test

Let each occupied fibre of a finite set contain \(m=u+1\ge 3\) entries. A centred function sums to zero in each fibre. Write \(S_p=m\delta_p-\mathbf{1}_{[p]}\), \(E=\sum z_i^2\), \(T=\sum z_i^3\). Let \(p\) maximize \(z\).

**Lean.** On one fibre of maximum \(M\), use its own \(E,T\). Comparing the sum of \((u z_i+M)^2\) with its largest-index contribution at an index attaining \(M\) gives \(mM^2\le uE\). Expanding \(\sum(M-z_i)(u z_i+M)^2\ge0\) and substituting this estimate gives \(uT\le(u-1)ME\). Since the maximum of each fibre lies between zero and \(z_p\), this inequality sums with the global maximum. For \(E\le um\) this yields

\[
(u-1)\|z-S_p\|_2^2
=(u-1)(E+um-2mz_p)
\le 2((u-1)um-T).
\]

See [skew](../../../../orb-cylinder/proofs/FibreCubic.lean#L14), [global_skew](../../../../orb-cylinder/proofs/FibreCubic.lean#L48) and [stability](../../../../orb-cylinder/proofs/FibreCubic.lean#L96).

**Sharpness, written.** On two different fibres take \(z=(S_a+S_b)/\sqrt2\). Then \(E=um\), \(T=(u-1)um/\sqrt2\), and equality holds with either peak. This tests the constant on the actual eight triangles. For two-entry fibres every centred cube sum vanishes.

**Lean.** For a finite group let \(A_f(a,x)=f(ax)\), \(C_f(b)=\sum_x f(x)f(bx)\), \(Z_f(x)=\sum_a w_a f(ax)\). Require that all translated rows of both \(f\) and \(g\) are centred. A known template \(f\) supplies weights if \(Z_f=S_1\). This is automatic by the definition of span if translates span all centred functions. The practical linear test in [synthesise](../../../../orb-cylinder/proofs/FibreCubic.lean#L188) is

\[
\sum_b w_b C_f(ba^{-1})=m f(a)\quad\text{for every }a,\qquad
\sum_a w_a f(a)=u.
\]

Indeed \(C_f(ba^{-1})\) is the row Gram matrix. The equations give \(\|Z_f\|_2^2=um\) and \(Z_f(1)=u\), so its distance to \(S_1\) is zero. Conversely, pairing \(Z_f=S_1\) with each centred row and evaluating at \(1\) gives the equations.

If \(C_f=C_g\) and \(\sum_x Z_g(x)^3\ge (u-1)um\), then Gram equality gives \(\|Z_g\|_2^2=um\) and rigidity gives \(Z_g=S_c\) for some \(c\). Pairing each translated row with that spike recovers \(m g(ac)=m f(a)\) simultaneously. See [recover](../../../../orb-cylinder/proofs/FibreCubic.lean#L210). The scalar is one weighted contraction of the triple correlations. It needs no third-order array if the rows themselves can be mixed.

**Noise estimate, written.** With exact pairs and cubic deficit \(\varepsilon=(u-1)um-\sum_x Z_g(x)^3\), the same \(c\) from stability satisfies
\[
\max_a |g(ac)-f(a)|\le \frac{\|g\|_2}{m}\sqrt{\frac{2\varepsilon}{u-1}}.
\]
This follows directly by Cauchy–Schwarz on the error \(Z_g-S_c\).

**Why the reference matters, written.** Inside the 24-element group take \(H=\langle r\rangle\) of order three, with trivial residue. Set \(f_t(r^j)=2\cos(t+2\pi j/3)\) and zero elsewhere. Then \(C_{f_t}\) equals \(6,-3,-3\) on \(1,r,r^2\) and zero elsewhere, independently of \(t\). The translates span the entire centred space because two nonparallel shifts span each of eight disjoint planes. A right translation between members has to preserve the occupied coset, so identifies precisely \(t\bmod 2\pi/3\). Every fixed scalar cubic contraction is a continuous real function on this circle and fails to be injective. More explicitly its trigonometric degree is at most three, with period \(2\pi/3\) and sign change under \(t\mapsto t+\pi\), so it is \(A\cos(3t)+B\sin(3t)\). Pair data alone cannot prescribe a universal separating scalar. The known template or an additional mark matters.

## Integer gap on the cylinder

**Written proof, independently checked by [finite dynamic programming](CheckFibre.py).** Suppose all entries are integers, each triangle sums to zero and the squared norm is at most 384. A triangle of minimum \(-m\) is \((-m,m/2+d,m/2-d)\) up to permutation. Its squared norm is \(3m^2/2+2d^2\) and its cubic sum is \(-3m^3/4+3md^2\). The peak bound above applied to the negatives gives \(T\ge -mE/2\) on any set of triangles whose entries are at least \(-m\).

* A minimum of \(-16\) forces \((-16,8,8)\) and all other entries zero. A lower minimum violates the budget.
* If \(m\le13\), then \(T\ge-2496\). For \(m=14\) the leading triangle contributes at least \(-2058\) and leaves at most 90 in squared norm. The remaining minima are at least \(-7\), costing at most 315.
* For \(m=15\) the half-integer \(d\) has magnitude at least \(1/2\). The leading triangle contributes at least \(-2520\) and leaves at most 46. This tail has minimum at least \(-5\). If at least \(-4\), it costs at most 92. Otherwise the \(-5\) triangle costs at most 90 and leaves at most 8. The last triangles have minimum at least \(-2\), costing at most 8. The tail therefore costs at most 98. Since \(n^3\equiv n\bmod 6\), its cost is a multiple of six, hence at most 96.

The exact second minimum is \(-2616\), attained by \((-15,7,8),(-5,2,3),(-2,1,1),(-1,0,1)\) and zeros. Dropping the last nonzero triangle gives the same cubic at squared norm 382. The gap to a kernel row is 456. The Python log also tests the quaternion orbit encoding on 3,660 ordered pairs of small triangles.

## Prior work and verification

The saved pin was resolved with the shared Link-Proof script for the 1,518-module erh437 library at revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb. The source checkout was 2ff8ef7e2e81287ec6609c0bc3e9e175f02a6b49. The [matrix view](../../../../liu-cylinder/Matrices.html#L45) and [cylinder note](../../../../liu-cylinder/Cylinder.md#L38) at fe4b594f use the same normalization. The pinned [LiuTriangles](../../../../liu-cylinder/LiuTriangles.lean#L14) source matches the release copy by SHA-256. Its [opposite-residue calculation](../../../../liu-cylinder/LiuOpposite.lean#L49) identifies a Gram ambiguity.

The shared prior search, history, related declarations and the earlier [LiuTriplet](../../../../liu-cylinder/early/LiuTriplet.lean#L16) locate the integer corner coordinates and squared length. Its theorem named cubic at line 27 concerns a quadratic norm and a congruence. The new cube uses the ordered multiplication by the first corner before cubing. The scout also supplied an alternate check by symmetric functions. On a centred triple the norm of the cube determines the squared length and its real part determines the product. These determine the unordered roots, and the signed Vandermonde handles the two orientations unless roots coincide, when the two cyclic orbits coincide.

Both private Lean files were checked independently as single files with L37/Check-SharedLean.ps1, the ordered project_libs from Pin.json and the shared Lean 4.37 installation. The [corner log](../../../reports/orb-phase2-29/unexpected/CornerCube.log) and [fibre log](../../../reports/orb-phase2-29/unexpected/FibreCubic.log) record the reported axioms. The original hardlinks were read in place. The LiuTriangles and LiuTriplet objects were also found by file identity under L37/revision-audit/lib and L37/fast. Their SHA-256 digests begin 0e3eb544486a17c4 and 5bb1e435fce0a6a1 respectively. This is a local application check with previously compiled imports. No fresh replay of transitive dependencies was performed.
