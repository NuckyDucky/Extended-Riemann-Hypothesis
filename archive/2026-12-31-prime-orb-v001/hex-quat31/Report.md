# Ordered quaternion sampling and winding recovery

31 December 2026 · Private research continuation of [parts 2–4](../hex-final31/Report.md)

**Result.** Each fixed upper quartet root of the unit-coupling cosine spectrum has a phase reading that distinguishes reversal. Its signed quaternion coordinates cannot vanish together. The construction uses the original integer grid plus an independently measured shift of \(1/\pi\) or \(1/e\). We verified both suppliers from Prime Orb in the same Lean application. We also computed the observations from the defining Mellin integral and compared them with the roots only after decoding.

[Lean phase proof](SpinGrid31.lean) · [Lean quaternion algebra](pivot/QuaternionPivot31.lean) · [Evidence](Verified.json) · [Integral proof](direct/Integral.md) · [Reproduction](Reproduction.log)

## 2. Quaternion Hankel readings

For a completely arbitrary sequence \(F:\mathbb N\to\mathbb H\), a finite observation window has infinitely many possible continuations. Even the first complex operation can fail. At \(F_k=J I^k\), the putative annihilator gives \(F_1-I F_0=JI-IJ=-2K\). Our generalization explicitly tracks the side of each factor.

For \(F_k=\sum_{j<r}a_jq_j^k b_j\) with nonzero factors, set
\[
 x_j=a_jq_ja_j^{-1},\quad y_j=b_j^{-1}q_jb_j,\quad c_j=a_jb_j.
\]
Thus \(a_jq_j^kb_j=x_j^k c_j=c_j y_j^k\). For \(H_N=[F_{N+i+j}]_{i,j<r}\) the factorization is
\[
 H_N=V\operatorname{diag}(x_j^N c_j)W,\qquad V_{ij}=x_j^i,\quad W_{ji}=y_j^i.
\]
When the conjugacy classes are distinct, \(H_{N+1}H_N^{-1}=V\operatorname{diag}(x_j)V^{-1}\). This uses \(2r\) quaternion readings. The last row determines a monic polynomial whose real norm polynomial supplies the classes. Reducing the original polynomial modulo each class quadratic yields its oriented left node. The right nodes follow from the conjugate record. The Vandermonde restriction is established mathematics. Compare [Lam's criterion as stated in Bolotnikov, Theorem 1.2](https://arxiv.org/pdf/1505.03574#page=3).

The [ordered pivot argument](hankel/QuaternionGrid.md) gives a second route for strictly decreasing moduli. Replace the determinant ratio by the final Schur pivot \(S=d-cA^{-1}b\) of each leading block, preserving multiplication order. The limit of \(S(N+1)S(N)^{-1}\) can be **rotated** by previous factors. For one predecessor \(z\), the rotation and its inverse are
\[
 y=(x-z)x(x-z)^{-1},\qquad x=(z-\bar y)^{-1}y(z-\bar y).
\]
Undo the predecessors in reverse order. [Lean checked the inverse and nonzero denominator](pivot/QuaternionPivot31.lean#L18) for unequal norms. The matrix limit and the general reconstruction theorem are written proofs with [exact tests](hankel/Exact.json). The companion method allows tied norms with distinct classes and avoids earlier-mode contamination.

The [real block argument](alternate/BlockPencil.md) covers repeated classes. Group each \((\rho,\theta)\) into \(\rho^k(C\cos k\theta+S\sin k\theta)\) with quaternion \(C,S\). Count one order for real modes and for nonreal pairs with equal length and perpendicular coefficients. Count two for each other active nonreal class. For known order \(m\), \(2m\) exact readings identify the grouped expansion. Tests include a zero first reading, four equal-norm classes and an invertible order-five block. [Exact rank and extrapolation tests](alternate/Exact.log)

For fixed geometry and a tail bounded by \(\epsilon_N=o(\rho_{\min}^N)\) across the window, both analyses give node errors \(O(\epsilon_N/\rho_j^N)\) for their respective companion or block methods. A hidden axis inside unknown two-sided amplitudes remains undetermined because \((a,q,b)\) and \((ag,g^{-1}qg,g^{-1}b)\) produce identical data for every \(g\ne0\).

### Quaternion arguments

Independent input directions also work under a separability condition. For \(F(N+iI+jJ)\), suppose its values on this lattice are
\[
 M_N(i,j)=\sum_\ell p_\ell^i a_\ell q_\ell^N b_\ell r_\ell^j.
\]
The same factorization holds with \(V_{i\ell}=p_\ell^i\), \(W_{\ell j}=r_\ell^j\). If these matrices are invertible, the two matrices \(M_{N+1}M_N^{-1}\) and \(M_N^{-1}M_{N+1}\) recover the corresponding left and right operators. With calibrated \(V,W,a,b\) this gives the original nodes. [Axes.py](Axes.py) verifies both orders for three modes at four starts, including \(M_N(0,2)\ne M_N(1,1)\). These are two full planes, so the one-dimensional \(2r\) reading count does not transfer. A generic quaternion function need not satisfy this expansion.

## 3. Forcing phase asymmetry

The relevant variable is \(\lambda=-2i\log u_n=x+it\), with \(x=2\arg u_n\), \(t=-2\log|u_n|\). The [previous theorem](../hex-final31/hankel/RawHankel31.lean#L157) accepts any fixed real displacement. Its limiting unit response is \(e^\lambda\). An alternative lift \(\lambda+2\pi i k\) leaves that unchanged but multiplies the actual shifted response \(e^{a\lambda}\) by
\[
 \begin{cases}
 e^{2ik} & a=1/\pi,\\
 e^{2\pi i k/e} & a=1/e .
 \end{cases}
\]
These are exactly the integer paints defined in [PiPaint](../orb-three29/PiPaint.lean) and [TwinPaint](../orb-three29/TwinPaint.lean). Lean imports their separate injectivity theorems. A principal fractional power of the unit value misses this factor. The unit reading stays in the experiment. The argument needs no conjecture on \(\pi/e\).

Put the two responses on perpendicular quaternion axes and multiply in order. Dividing by the positive norm gives
\[
 Q(t)=e^{It}e^{Jat}=(\cos t\cos at,\ \sin t\cos at,\ \cos t\sin at,\ \sin t\sin at).
\]
The \(I,J\) coordinates change sign under \(t\mapsto-t\). If both vanished then \(2t,2at\in\pi\mathbb Z\), forcing \(t=0\). Thus the painted response distinguishes every nonzero phase from its reverse in the marked frame. For our quartets \(|u_n|>1\). Lean proves the signed pair stays nonzero for all sufficiently late windows at each fixed index, with both choices of shift. One coordinate alone can vanish. Neither a uniform lower bound on every index nor a bias after summing signed prime classes follows. Conjugating \(u_n\) itself flips \(x\), a different operation.

The [detailed argument](asym/Clocks.md) includes the inverse from the single ordered product, a finite lifted decoder, an explicit lower bound for the e shift and interpolation reducing cost to \(3n+3\) complex readings for one shift, \(4n+4\) for both. At \(|k|\le800\) the closest two windings differ by 355 turns for the π shift, 1,457 for the e shift and 666 for their joint maximum-distance test. The corresponding gaps are \(0.00000959525,\ 0.000345787,\ 0.00770782\) turns. These are finite code separations, without a uniform positive gap over all integers. [Ball comparisons](asym/Checks960.json)

### Using the same quaternion stream for both readings

Pack \(G_k=F(k)+F(k+a)J\). Each Mellin mode contributes \(c z^k b\) with \(z=e^\lambda,\ w=e^{a\lambda},\ b=1+wJ\), \(c=u^{-1/2}\). The complex coefficient \(c\) commutes with \(z\), so the recovered left node is \(z\). The right node is \(R=b^{-1}zb\). Equating coordinates of \(bR=zb\) gives
\[
 w=\frac{R_K-iR_J}{\Im z+R_I}\quad(\Im z\ne0).
\]
When \(z\) is real, multiply both input channels at integer tag \(k\) by \(i^k\). This rotates \(z\) to \(iz\) and preserves \(w\). [Lean checked both charts](pivot/QuaternionPivot31.lean#L55). For estimates, use a chart whose denominator is separated from zero. [Noise and precision checks](numeric/Readout.md)

### Reusing the Dottie path

The [original normalized paint](../dottie-wide/common-math/replay/source-notes/README.md#L43) for a pair \(P,Q\) is
\[
 (X,Y,Z)=\frac{(2\Re(P\bar Q),\ |P|^2-|Q|^2,\ -2\Im(P\bar Q))}
 {|P|^2+|Q|^2}.
\]
Every marked edge with \(Q\ne0\) determines \(P/Q=(X-iZ)/(1-Y)\). Use one nonzero reference \(Q=F(N)\) for all channels. This is available eventually by the first-mode asymptotic. Each complex determinant ratio cancels that common scale. In the packed reading it is a common complex left factor, which commutes with the limiting left nodes. For the ordered unit path \(W_{j+1}=W_j(1+XI+YJ+ZK)/\sqrt2\) the increment is recovered from \(\sqrt2\bar W_j W_{j+1}-1\). [Paint.py](direct/Paint.py) replayed 150 increments with all 50 branch and enclosure checks passing. The final path endpoint alone carries no such guarantee.

## 4. Direct integral recovery

The [independent integration](direct/Integral.md) avoids the spectral input used in the previous enclosure experiment. We computed 28 observations per height, then 30 at a second precision and spacing. An additional height-100 baseline used simple truncation. All 168 common comparisons overlapped. The decoder takes no bisection roots or earlier amplitudes. [Frozen observations and decoded estimates](direct/Measured.json) were compared with the independent level bisections [after decoding](direct/Comparison.json).

Approximate absolute errors for the fifth quartet, without added measurement noise, using the packed π channel and integer data follow.

| Starting height | Absolute error |
|---:|---:|
|100|\(6.37\cdot10^{-2}\)|
|200|\(2.75\cdot10^{-4}\)|
|400|\(5.46\cdot10^{-9}\)|
|600|\(1.10\cdot10^{-13}\)|
|800|\(2.21\cdot10^{-18}\)|

The repeat at height 800 used 1,380 working digits. This experiment raises precision with height. [Separate fixed-noise tests](numeric/Packed960.json) still show a loss of conditioning. The fifth-root packed decoder takes ten quaternion readings, hence twenty complex observations. The combined experiment computes thirty to test both packings on the same integer readings.

All 25 unmodified cases chose the same branch in our chart. We therefore challenged it with [ten synthetic modulations](direct/Alias.json) of the fifth-root data. Multiplying \(F(T)\) by \(e^{2\pi i mT}\) preserves all integer observations exactly. It rotates the fractional observations by their respective paints. The two individual decoders and the joint decoder identified all ten lifts, including both members of each closest pair. These variants are tests of the observation law. They are not additional roots of the original determinant.

## Verification and reuse

[SpinGrid31.lean](SpinGrid31.lean) and [QuaternionPivot31.lean](pivot/QuaternionPivot31.lean) passed the shared Lean 4.37 checker. The [nine](SpinGrid31-3.log) and [three](pivot/Check2.log) axiom reports use only propext, Classical.choice and Quot.sound. Earlier logs are superseded. The [grid](GridLink.json) and [paint](PiPaint.json) import groups agree on all 46 overlapping objects. [Inputs.json](Inputs.json) preserves order. The first cross-project lead from the previous integer proof used the node modulus and strict angle order to separate root indices. The new application separates windings at one index.

The [phase workflow](Workflow.json) and [pivot workflow](pivot/Workflow.json) record current receipt and graph evidence at the last query. A matched receipt checks only the supplied source in that import environment. Only successful full audits appear in [Verified.json](Verified.json). [CheckAudit.ps1](CheckAudit.ps1) queries the exact receipts and audits matching loaded graphs without starting proof jobs. No independent clean-room build, public upload, theorem about Riemann zeros, or cancellation estimate for the outstanding arithmetic sum is claimed.

Run from ERH-Local with PowerShell 7. The first command validates saved local evidence. The second performs fresh numerical and rational tests in a new folder, using the existing python-flint 0.9.0 environment.

~~~powershell
$py="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
& $py -B work/hex-quat31/Verify.py
& ./work/hex-quat31/Run.ps1
~~~

