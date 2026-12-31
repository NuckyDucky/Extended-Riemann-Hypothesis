# Independent audit of the growing-prefix certificate

**Verified with a stronger two-sided result.** Use the exact degree-10 monic weighted least-squares estimator in [Uniform](../alternate/Uniform.md), including the second-largest modulus selection and the rotated unit-grid logarithm. Set Dₖ=exp(0.2k)+10⁻⁴⁰ exp(1.30(k+10)). For every integer H≥153 and every simultaneous complex perturbation |eₖ|≤10⁻⁴⁰ |F(k)| at k=0,…,H, the absolute error in recovering u₁ satisfies

    7.9719 · 10⁻²³ < |estimate − u₁| < 8.7667 · 10⁻²³.

This includes zero perturbation with the **same** Dₖ. The fixed weights preserve a small nonzero bias. Increasing the horizon cannot give exact consistency at this fixed setting. This concerns the fixed estimator only. It does not preclude consistent recovery with a different sequence of weights.

## Independent evidence and dependencies

I reproduced [Prefix.py](../alternate/Prefix.py) and [Uniform.py](../alternate/Uniform.py) in fresh python-flint 0.9.0 processes, with assertions enabled at 260 and 360 decimal digits. [Replay](Replay.json) records exact parsed equality for all 56 finite and four uniform cases per precision. The four uniform table bounds are rounded outward. The finite examples with growth 1.25 are not covered by the infinite-tail argument, since 1.25 is below the first actual rate.

[Independent.py](Independent.py) at 300 decimal digits uses the original midpoint trial generator and [the direct samples](../../recheck/Direct.json), but reconstructs the certificate separately. It does not use Errors.json, reported root errors, the author's root bracket function or the original Rouché routine. It brackets the four roots via the arccos level, retains three exact growth rates instead of two, and translates polynomials by Horner operations. [Independent.json](Independent.json) records the numbers, source hashes and ten radii. I previously checked the direct quadrature in [Referee](../../recheck/Referee.md). No Lean build was run. The interval calculations assume outward arithmetic from python-flint, and the conclusions use the mathematical Mellin peeling theorem.

The estimator takes the observed samples and fixed numerical parameters. It neither subtracts nor receives a true root. The observed center used in the proof is a trial solution at H=153. For another H the estimator fits its own complete matrix. The proof, rather than the fit, uses actual root information in the unseen tail and the final score. The fixed rate choices can reflect prior knowledge of this spectrum. These are not universal blind recovery guarantees. The analytic root branch is indexed to the second upper root. In contrast, the “critical” radius diagnostic in [Sweep](../alternate/Sweep.py) actually chooses its scale using the target. That diagnostic is outside this certificate.

## Rank, perturbation and future rows

For the starting window there are 144 rows at k=0,…,143. The first extra row k=144 contains sample 154 plus overlapping earlier samples. The norm bounds use absolute errors on those entries without any probabilistic independence. They remain valid with repeated occurrences of the same error. Squaring and adding over disjoint rows is an identity for the norm, with no assumption about independence.

Let T have the stored trial columns, Q=AT, v=b−Ac, d=‖Q* v‖₂, g=‖Q*Q−I‖F. From g<1 it follows that both T and Q have full column rank. Stacking clean rows preserves the lower singular bound √(1−g). With X,Y bounding additional clean design and residual norms, η,β bounding stacked perturbations in the transformed design and residual, and s=√(1−g)−η>0, the coefficient displacement has form Ty, where

    ‖y‖₂ ≤ (d+XY+η√(‖v‖₂²+Y²))/s² + β/s.

This follows from the normal equations with exact residual stacked and the residual perturbation treated by the noisy pseudoinverse. The sign reversal from b−Ac to P(E)F/D inside norms is harmless. No estimate assumes the trial computation solved the normal equations exactly. The bound is for exact least squares from data within the stated perturbation disks, not arbitrary arithmetic error in solving a potentially ill-conditioned linear system.

The [relative peeling theorem](../../../../../L37/revision-work/lean/SuperZeta/MellinRootPeeling.lean#L371) implies an absolute remainder after the first n+1 modes of (100+3(n+1))(k+2)exp(λₙ₊₁k). Here λⱼ=2 arg uⱼ. The original envelope proof uses 0.44=1.26−0.82, not a lower bound on the true first gap, which is slightly smaller. Similarly 0.11=0.63−0.52. Both steps are legitimate absolute estimates. The positive denominators and 1.30>1.26 give square summability uniformly in any truncation.

For my tighter bound write m=144, r=10, γ=1.30, V(q,t)=∑ᵢ |qᵢ|exp(ti), G(t)=exp((t−γ)m)/√(1−exp(2(t−γ))). For j=0,1,2 the clean bound inside exp(−γr)/ε is ∑ⱼ |uⱼ|^(−1/2)|q(zⱼ)|G(λⱼ). For the remaining modes, use the n=2 peeling estimate. Their additional bound inside that same prefactor is

    109 V(q,λ₃) (m+r+2) exp((λ₃−γ)m) / √(1−p²),
    p=exp(λ₃−γ)(1+1/(m+r+2)) < 1.

Indeed k+i+2≤k+r+2 and the consecutive ratios of this last polynomial times the decreasing exponential are at most p. For the noise increment replace each |q(zⱼ)| by V(q,λⱼ) and omit the division by ε. This bounds arbitrary phase choices, without losing the cancellation in the clean residual. The root bracket uses positive t, x=cosh(t)√(1−(t/sinh t)²), x+arccos(−t/sinh t)=π(j+3/2), equivalent to the supplied level equation.

The resulting bounds include s>0.99997999, η<2.001·10⁻⁵, β<0.240798 and ‖y‖₂<0.386685. The same tail estimates prove convergence of the Gram and right-hand terms for a fixed infinite admissible sequence. Full rank persists in the limit. Hence the infinite-prefix limiting least-squares solution also obeys the stated bounds, with the same root ordering and logarithm branch.

## Root selection and two-sided error

For each trial root center z, translate P and every column polynomial of T. At each degree j the possible change is at most ‖y‖₂ times the Euclidean norm of the corresponding translated row. On the tested circle the trial linear term strictly dominates the constant, higher terms and all perturbation terms, including degree one. Rouché gives one root in each disk counted with multiplicity. Strictly ordered radial intervals disjoin the ten disks and exhaust the degree. The float used to propose their initial order cannot certify it by itself. The inequalities in both scripts do certify that order.

In the independent run the rotated second disk lies entirely in the open right half-plane. For relative radius h<1 the log displacement is at most −log(1−h), so decoding changes the center Y by at most |Y|((1−h)^(−1/2)−1). For the fixed trial center the distance to u₁ is about 8.3692791777160·10⁻²³. The uniform decoded displacement bound is below 3.973603·10⁻²⁴. Both triangle inequalities give the opening interval. The stronger lower conclusion is also qualitatively available from the original data, since its uniform displacement is much smaller than its center bias.

To reproduce from the workspace root, run the following without suppressing Python assertions.

    & work/orb-integrated30/review/maintest/Scripts/python.exe -B work/ellipse-research31/review-session/growing/alt-review/Independent.py
