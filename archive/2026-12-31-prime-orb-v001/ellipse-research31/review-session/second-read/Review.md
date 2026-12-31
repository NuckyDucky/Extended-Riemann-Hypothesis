# Independent second read of the complete reply

31 December 2026 · High review · Codex, second reader

**Verdict.** The fixed-index recovery statement survives. The local Lean and frozen-graph figures check out. The six-slot conclusion also survives, with one necessary correction to the written proof in section 6 below. The finite enclosures are credible conditional on the analytic bound and the correctness of the external interval arithmetic. They do not test an independent source of observations. I found no transfer to arbitrary zeta zeros, prime-window cancellation, or RH.

I read the full pasted reply, SHA-256 B573DF5652FDAA35F2A86A05F4349157731D2EBD47C8E275ED9174826A3D6962, and the [local report](../../../hex-final31/Report.md). This review leaves every underlying file untouched.

## 1. The three cited results

I compared the archived PDFs to their text extracts on all 29 pages and read the relevant statements and proof passages. The scope here is checking what those papers say and what the applications use.

* [Lin Tao, pp. 2–5](../../../hex-final31/papers/2612.13378v1.pdf#page=3). With positive compact damping and frequency bands of nonempty interior, bounded amplitudes with slack around zero, admissible drift near zero, and exact DC calibration, two admissible worlds yield at most 4L complex poles. Equations (7)–(10) give the displayed shift identity including coincident poles. To divide by P(1), a pole at 1 must be excluded. Positive damping suffices. The polynomial may depend on both worlds. Theorem 1 distinguishes exact constants on every positive horizon with 4L+1 predetermined grid tags. Necessity for at most 4L arbitrary predetermined tags applies to the stated short-window and small-gap regime. Uniform divided-difference interpolation controls the coefficients even at clustered times, and splitting the 2L mode pairs supplies two legal worlds. The Mellin application uses the elementary polynomial step. Its growing modes and asymptotic limit do not inherit that sample threshold. Tao explicitly calls the annihilation identity classical on p. 2.
* [An Ju, pp. 1–2](../../../hex-final31/papers/2612.13376v1.pdf#page=1). Theorem 1.2 constructs particular geometric compatible systems on finite simple graphs with nonadjacent terminals. A nonempty sum has a common represented model at all finite places iff the coefficient degree is even or the odd-multiplicity subgraph disconnects the terminals. The path corollary over the rationals uses at least two edges, unit multiplicities, and nonempty proper subfamilies. This is a result about the aggregate represented group. The local Hamilton test is a separate algebraic argument inspired by Ju.
* [Entropy Curvature, pp. 1–2](../../../hex-final31/papers/2612.13351v1.pdf#page=2). Theorem 1.1 counts minimal homogeneous generators in each attained degree and total by components minus one. Factoring out a shared letter identifies the lower-degree moves. The statement admits torsion in the ambient abelian group. Its entropy interpretation assumes full-support iid sampling. Identifying a particular binomial as indispensable additionally needs the two-singleton fiber check used below. The paper itself credits the earlier fiber-graph formula.

## 2–3. What the proof recovers and how

The positive-quadrant coordinates solve \(\cos^2 u-u^2=0\), allowing either sign of \(\cos u=\pm u\). See [QuartetLevels](../../../grand-rh-publish/lean/SuperZeta/QuartetLevels.lean#L126), [UnitSpectrum](../../../grand-rh-publish/lean/SuperZeta/UnitSpectrum.lean#L18) and [upper](../../../grand-rh-publish/lean/SuperZeta/QuarterLine/QuartetShiftContinuation.lean#L10). This distinguishes the determinant spectrum from zeros of cosine itself, and from the Riemann zeta function.

The [remainder theorem](../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L373) holds for real \(T\ge100\) with \(C_j=(100+3(j+1))\sqrt{|u_j|}\). That lower threshold belongs next to the inequality. The actual data are \(\operatorname{Reference.entireCorrection}(1,1/4+iT)\). The continuation agrees there with the correction integral by [entireCorrection_eq](../../../grand-rh-publish/lean/SuperZeta/MellinContinuation.lean#L215).

For \(h>0\), the modulus of \(z_j(h)=\exp(-2ih\operatorname{Log}u_j)\) is \(\exp(2h\arg u_j)\), strictly decreasing in the index. Applying the monic annihilator of degree \(i\) to row \(i\) uses only rows up to \(i\) with diagonal one. After dividing by \(M_i(T)\), the row tends to \(P_i(z_i)(1,z_i,\ldots,z_i^{r-1})\). The determinant constant is exactly
\[
D_r=\prod_{0\le j<i<r}(z_i-z_j)^2\ne0.
\]
This is an ordinary complex square, since the matrix uses transpose, not conjugate transpose. Empty products give \(D_0=D_1=1\). The two shifted ratios therefore cancel all earlier nodes, including at \(n=0\). This checks [MellinFilter31](../../../hex-final31/MellinFilter31.lean) and [RawHankel31](../../../hex-final31/hankel/RawHankel31.lean).

The rotation bound concerns the **limiting** exponent. In fact \(|2\log(r_n/|u_n|)|\le2\log2<2\). A finite estimate need only lie in the cut-free neighborhood eventually. The older [radius theorem](../../../grand-rh-publish/lean/SuperZeta/MellinCylinderRotation.lean#L46) is phrased for a recursively recovered quantity. The rewrite by recover_from_mellin_alone gives exactly the desired root bound. This proof dependence is compatible with an input-free decoder apart from the known index and samples.

[UnitGrid31](../../../hex-final31/grid/UnitGrid31.lean#L103) proves pointwise convergence at each fixed natural \(n\). The window lemma gives agreement of the ratio on \(N,\ldots,N+2n+1\) for arbitrary streams, hence agreement after applying decode. All table entries match. The validity theorem supplies eventual nonzero determinants, which matters because Lean totalizes division. Neither a finite exact inverse nor a uniform-in-rank guarantee follows. A useful immediate consequence is simultaneous convergence at any fixed finite list of ranks on the same moving window, taking the largest rank and a maximum of finitely many thresholds.

## 4. Numerical evidence

I inspected [GridBalls.py](../../../hex-final31/GridBalls.py) against both JSON records and the definitions above. The lead owns the independent execution at both precisions.

* The real parameter \(t>0\) has \(\theta=\arccos(-t/\sinh t)\), \(x=\cosh t\sin\theta\), and level \(2(\theta+x)-\pi=2\pi(n+1)\). Uniqueness and monotonicity are supplied by [QuartetLevels](../../../grand-rh-publish/lean/SuperZeta/QuartetLevels.lean#L55). The strict endpoint tests, bisection sign checks, union, and interval evaluation of \(x+it\) correctly include the six needed coordinates.
* The exponential in the code is \((-1/2-2iT)\operatorname{Log}u\). The gap is exactly twice the adjacent argument difference. Multiplication of the relative bound by \(|M_n|\) gives a valid absolute radius. A rectangle of that radius per coordinate encloses the complex disk. The next rectangle uses an upper bound for \(|F|\), so it includes all allowed relative errors. The enclosures permit more perturbations than required, conservatively.
* Triangular elimination with pivots proved away from zero encloses the determinant. Repeated occurrences of a sample can enlarge a ball, without excluding the true value. The implemented sufficient test for avoiding the cut is valid, and the final powers of ten are rechecked against upper endpoints. The six exponents 13, 1, 9, 10, 8, 6 and the null at rank one, height 200, precision 40 all match. A null entry alone says nothing about impossibility. The tested input tolerance differs from working precision.
* No hidden root enters the determinant or phase formulas. The script uses roots to generate the input balls and to score the output. It is external interval evidence under the stated tail theorem. It cannot establish that actual instrument data or an independently integrated Mellin value were obtained.

## 5. Commuting rational actions

[Torus.lean](../../../orb-three29/Torus.lean#L11) gives the displayed matrix. Direct multiplication gives \(J^2=-23I\). For a nonzero unital rational Hamilton module, dimension is a positive multiple of four, since \(D=\mathbb H_{\mathbb Q}\) is division by the positive norm. In dimension four the left regular commutant is right multiplication. An element squaring to \(-23\) must be pure imaginary. In primitive integer coordinates the even-denominator case contradicts reduction modulo four, and an odd denominator would force three squares summing to 7 modulo eight. The tensor model realizes dimension eight. This is a requirement to preserve the winding relation under a commuting unital action. Existing measurements need not satisfy that requirement.

**Stronger written corollary.** Even the single operator \(J\) forces divisibility by eight. In \(D\otimes_{\mathbb Q}\mathbb Q[t]/(t^2+23)\) the indeterminate is central. For \(b\ne0\), factor \(a+bt=b(q+t)\), \(q=b^{-1}a\). Then \((q+t)(q-t)=q^2+23\) is a nonzero element of \(D\) commuting with both factors. This gives the inverse, and \(b=0\) is immediate for \(a\ne0\). Thus this eight-dimensional algebra is division. Every simultaneous module is a vector space over it. This extends the divisibility argument in [Compatibility.md](../../../hex-final31/Compatibility.md), which states it for the full matrix algebra.

## 6. Six-slot correction

The DB sign, order, opposite permutation and multiplicative mod-nine tags agree with [the physical chart](../../../phase-common29/README.md#L40), [JointRotor](../../../orb-three29/JointRotor.lean#L10), and [ProbeSix18](../../../phase-probe-orb29/ProbeSix18.lean#L8). The six witnesses satisfy the norm form, primality, unique slope and tag. Equal length is essential. For example \(a+b+c=0\) with tag 1 identifies that word with the empty word if length is forgotten. Exchanging opposite slots differs from negating arrows.

**The distance claim in [Fibers.md](../../../hex-final31/Fibers.md) is false as written.** For \((aoz)^2\) versus \((bkk)^2\), the outer difference is \((2,-2,0)\). The prescribed \(azz\to cok\) gives \((1,-2,1)\), so positive outer mass remains two. This invalidates that line of induction.

**Repair.** The solved kernel is \((x,y,h,h-y,x-h,y-x)\), with \(x+y+h=0\). Reversal and cyclic rotation give \(x>0,\ y,h\le0\) and preserve the distance. When \(h<0\), there is an \(a\) and at least two \(z\)'s. Use \(azz\to cok\), leaving \((x-1,y,h+1)\) and reducing distance by one. When \(h=0\), \(y=-x\), so both the \(o\) and \(z\) surpluses are \(x\). Use \(aoz\to bkk\), leaving \((x-1,y+1,0)\), again reducing distance by one. At zero distance the kernel formula forces equality.

The tag ratio reduces to \(4^{h-x}\), equivalent to all three outer differences agreeing modulo three. In this case \(x\ge2\), \(x-h\ge3\), and \(aazzz\to bckkk\) gives \((x-2,y+1,h+1)\) with at most one newly positive coordinate. Distance falls by at least one. Cyclic copies yield exactly the other two moves in each system, allowing reversal. At the first degree each listed pair is alone in its fiber with disjoint supports, so each move is indispensable up to scaling and sign. In higher degrees a move leaves a common letter. The 21 unordered tag pairs occupy six totals with no shared letters within a total, giving 15 independent quadrics. Replacing a pair by its product and the identity reduces every word to canonical form. The stacked opposite columns have Gram matrix \(4I\), so one can recover counts by multiplying the stacked readings by one quarter the transposed matrix. That last linear inversion also works on real coefficients in the same six-column model.

I checked actual move connectivity independently on all 18,564 multisets through degree 12, including degrees zero and one. The written repair above establishes arbitrary lengths within the fixed-length grading. The arithmetic-weighted prime-window law is a different question.

## 7. Evidence and reproducibility

I ran the existing [Verify.py](../../../hex-final31/Verify.py), checked all three current project snapshots, read the source and axiom logs and independently parsed the compressed graph objects referenced by the workflows. The [new checker](Check.py) and [run log](Checks.log) reproduce the independent graph, PDF and move checks. Run with the local interpreter at work/orb-integrated30/review/maintest/Scripts/python.exe and the -B switch.

| Module | Loaded revision prefix | Dependencies of highlighted declaration |
|---|---|---:|
| MellinFilter31 | 324c65656d4d | 59,109 |
| RawHankel31 | 86f4cb0c5e7f | 59,991 |
| UnitGrid31 | d1566c89a6c6 | 60,021 |

All three match the supplied Lean 4.37.0 pins and ready graphs. The prior index predates these modules. Discovery on integer_grid first connected node_norm to node_inj. The former supplies the modulus for any real spacing. The caller additionally uses \(h>0\) and strict angle order to prove injectivity, supplying the Vandermonde step. A fresh full graph audit on that caller found the direct edge, 31,756 reached, zero missing, and standard axioms. No unresolved premise at this step.

The original eight counts agree when excluding the start vertex. All required witness chains checked edge by edge. In the final reachable graph **all 1,019 cyclic strongly connected components consist exclusively of inductive types and constructors** (1,019 inductives and 1,112 constructors). No theorem or ordinary definition lies in a cycle. The back-edge flag is not evidence of a circular recovery proof. The three actual defining closures avoid upper, poles and successiveReadings. Data reaches the analytic continuation and kernel. Ratio reaches only block among the other project names. Decode uses radius and center. The final proof of correctness does rely on earlier recovery.

The 20 reported axiom lists are distinct checked declaration reports, with only propext, Classical.choice and Quot.sound. The 56 identities concern pinned library objects. The three registrations, eight complete graph traversals, and zero missing entries hold at the captured revisions. These are claims about supplied graph data and local checks. They do not authenticate uncaptured import history or constitute a clean kernel replay. I performed no builds or publication.

## 8. Quantitative follow-up and adversarial check

The proposed follow-ups are well motivated. There is already a useful written estimate from the same hypotheses. Fix \(n\), write \(\theta_j=\arg u_j\), \(z_j=z_j(1)\), \(g_j=2(\theta_j-\theta_{j+1})\), and let the allowable complex error at each tag be a disk of radius \(\epsilon_N|F(N+k)|\). Put
\[
B_N=\epsilon_N e^{2(\theta_0-\theta_n)N},\qquad
A_N=e^{-g_nN}+\mathbf1_{n>0}e^{-g_{n-1}N}
\]
where the second term is omitted at zero. For \(N\) large and \(B_N\) sufficiently small the ratio error from \(z_n\) and decoded-root error from \(u_n\) are both \(O_n(A_N+B_N)\), uniformly over allowed perturbations.

Indeed for either positive size \(r=n,n+1\) and either shift \(s=0,1\), the noiseless block is
\[
V_r\operatorname{diag}(M_j(N+s))_{j<r} V_r^{\mathsf T}+E,\quad
(V_r)_{ij}=z_j^i,\quad \|E\|=O_n(|M_r(N)|).
\]
Use recover_each_root at index **r** to bound the residual after r terms by a constant times the next mode, uniformly over the finite offsets. This removes the polynomial prefactor. The noise matrix has norm \(O_n(\epsilon_N |M_0(N)|)\). The leading inverse has norm \(O_n(1/|M_{r-1}(N)|)\) by the fixed Vandermonde inverse. Consequently the relative determinant perturbation is \(O_n(e^{-g_{r-1}N}+B_N)\) from \(\det(I+X)=1+O_n(\|X\|)\). Size zero is exact. Combining the four blocks and local holomorphy gives the claim. Comparing noisy blocks to exact blocks by the same argument gives \(O_n(B_N)\) relative to the noiseless output.

The lead's last-sample converse checks out. For large \(N\), changing just the final complex sample by \(\eta\) changes only the bottom-right entry of the shifted larger block. Its cofactor is \(H_n(N+1)\), so
\[
\Delta Z=\eta H_n(N)/H_{n+1}(N).
\]
The attainable displacement disk has radius asymptotic, for positive tolerance, to a positive rank-dependent constant times \(B_N\) by the determinant limits and leading mode of F. If \(B_N\) fails to tend to zero, a subsequence permits a fixed sufficiently small nonzero displacement inside the cut-free neighborhood. The decoder derivative at the target is \(u_n/(-2i z_n)\ne0\), so local injectivity excludes convergence under that perturbation. This includes rank zero. Thus \(B_N\to0\) is necessary and sufficient for uniform consistency of **this ratio and decoder** against these independent per-tag perturbation disks. The local worst-case deviation from the noiseless output is of order \(B_N\). This does not establish a lower bound for every estimator, an optimizer for a specified cost, or a threshold for structured errors. The argument is written mathematics outside the original Lean checks.

**Signed** · Codex, independent second reader · 31 December 2026

