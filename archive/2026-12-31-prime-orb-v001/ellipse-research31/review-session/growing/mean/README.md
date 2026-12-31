# Recovering an amplitude by two circle means

All declarations below lie in SuperZeta.UnitGrid31. Write zⱼ = node 1 j, cⱼ = mode j 0, and F(k) = data k. The residual after the first r modes is F(k) − Σ_{j<r} cⱼ zⱼ^k. [DiskSeries31](DiskSeries31.lean) defines

    Gᵣ(q) = Σ_{j<r} cⱼ/(1−q zⱼ) + Σ_{k≥0} residual(r,k) q^k.

The second sum converges absolutely for |q| |zᵣ| < 1. The proof uses recover_each_root to bound the residual eventually by 2 |cᵣ| |zᵣ|^k. The series for r = 0 is the original generating function. Successive formulas agree on the inner disk by peeling one mode and summing the geometric series. [Annulus31](Annulus31.lean) extends the coherence identity to any two ranks on their shared disk. In interpreting rational functions one excludes poles. Lean uses total division. The circles below avoid each rational pole.

An admissible radius ρ at rank r is positive with ρ |zⱼ| > 1 for every j < r and ρ |zᵣ| < 1. Strict decrease of the node moduli gives such radii at every rank. [Cumulative31](Cumulative31.lean) proves that for any admissible ρ,

    F(0) − circleAverage(Gᵣ, 0, ρ) = Σ_{j<r} cⱼ.

Every rational summand has zero average there. The residual power series contributes its constant coefficient by the [circle lemmas](../circle/CircleMean31.lean). With σ admissible at rank r+1, the inner mean minus the outer mean is cᵣ. The exponent at height zero is −1/2, and raising this complex power to the integer −2 gives upper r exactly. The theorem two_circles includes existence and ρ < σ.

[Observed31](Observed31.lean) adds the same series E(q) = Σ e(k) q^k to both expressions. If Σ ‖e(k)‖ σ^k converges, each mean gains exactly e(0). The difference and the recovered root are unchanged. This includes every polynomial perturbation. The result uses exact circle averages and the given representations of the continued generating function. It supplies no noise bound for computing a continuation from finitely many samples, no quadrature bound and no independent construction of the nodes from a truncated window.

## Verification

Project mean-7c9d9bcd25 uses the [grid pin](../../../../hex-final31/grid/GridPin.json) and the separate circle-64446458e1 project. The engine seed SuperZeta.MellinRootPeeling.recover_each_root was inspected by discovery, history and equivalents. The first linked premise used upper_re_pos for read_upper, concerning identification of an upper root. The summability argument uses the loaded residual limit itself.

Use python -B VerifyAll.py Cum2.log to reproduce [VerifiedAll.json](VerifiedAll.json). The script checks 56 pinned files and each source, shared receipt, library order, object and axiom report count. Check1.log, Ann1.log, Cum2.log and Obs1.log account for 20 local standard-axiom reports. The circle supplier contributes 7 more reports in its own Check3.log. Cum1.log is an unsuccessful draft. The final import list for Observed31 is [ObservedLibs.json](ObservedLibs.json). ConsumerLibs.json stops at Cumulative31. No fresh transitive replay is claimed.
