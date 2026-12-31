# Coupled signed long factors

31 December 2026. Private work under ellipse-research31. **Written proofs and finite experiments.** No new Lean run, award, or certification of mathematical independence is claimed for this directory. The target [Long (5)](../../ellipse30/Long.md) remains unresolved.

## Where to start

1. [Population](Population.md) and [Gamma](Gamma.md) independently recover the lead's [population law](../obstruction/Population.md) by selecting a prime and size-biasing the other prime logarithms. They give a positive rough-integer histogram whose first difference is the signed population, and then an explicit reciprocal gamma approximation. Prerequisite [FixedK](FixedK.md) includes a classical prime-number proof. [Transition](Transition.md) and Gamma locate the sign crossing at \(P+(\zeta(2)-\zeta(3))/P+O(P^{-2})\), \(P=\log(RB\log Z)+\gamma+O(\log\log Z/\log Z)\). The proof concerns the original kernels. The two-prime population alone exceeds the target by a power. Its cancellation with higher even populations is proved to relative \(o(1)\), with a logarithmic-scale error. At the much smaller receiver budget the discrepancy still needs control.
2. [Stationary](Stationary.md) replaces the prime-power reading to any fixed inverse-power accuracy by the logarithmic derivatives of just two short Dirichlet polynomials. [Words](Words.md) turns this into one signed count with a nonnegative modulo-three color multiplicity. For fixed compact Gevrey-q smoothing, \(q>1\), the tables stop at \(O((\log Z)^{2q})\). A smooth family varying by scale admits \(O((\log Z)^2)\). [Finite](Finite.md) supplies the gamma bounds, the explicit varying family and the theoretical \(Z^{1/2+o(1)}\) bit-operation model in that case. [Polylog](Polylog.md) gives the earlier version with an integral and a Laurent constant. None of these recursions establishes the desired growth bound on its output.
3. [Balanced](Balanced.md) keeps all variable arithmetic data below \(\sqrt Z\) with a strictly squarefree principal split exterior above a fixed cutoff in any fixed identity residue class. It uses [Gao agent's all-order comparison](../gao/AllOrders.md) and **two** delays, at \(Y=\sqrt Z\) and \(Y/d\). An optional positive exterior costs a subpower factor. [Tower](../gao/Tower.md) offers fixed positive exterior coefficients with companion sums at successive square dilations.
4. [Receiver](Receiver.md) gives the direct one-sided comparison for the larger weight of [PhaseSigned29](../../phase-signed29/PhaseSigned29.lean), using the full width of the dilation carrier and the unique fundamental lift almost everywhere. For \(m=b^J,\ d_*=c^2J\le2\) it suffices to bound the normalized coupled reading by \(o(b/m)\) on the reduced shell \(m^2 b^{98+d_*}\le Z\le m^2 b^{102}\). A signed average over valid dilation starts before maximizing over lifts is also enough. This is a sufficient condition for a dip. The stronger unsmoothed WindowBound has different quantifiers.

## Other reusable arguments

* [Principal](Principal.md) removes every exterior with fewer than r principal split primes occurring exactly once, with an explicit growing-r budget. Its capped variant trades distinctness for multiplicity. It includes the library bridge and audit trail. The independent review by the Gao agent found the analytic expenses and weights consistent.
* [Delay](Delay.md) introduces the exact one-sided-delay kernel and a nonnegative exterior on a freely chosen power scale with multiplicity. [Squarefree](Squarefree.md) gives a constant-sign exterior with no repeated prime factors and an optimal integer-node interpolation base. The Gao agent independently checked both.
* [Bootstrap](Bootstrap.md) proves a one-sided induction via a positive bilateral convolution cancelling both logarithmic denominators. [ArbitraryRoot](ArbitraryRoot.md) uses it to obtain an equivalent positive-part target with all variable inputs below \(Z^\eta\) for any fixed \(\eta>0\), retaining an exterior of distinct principal primes. Fixed constants and iterated integrals still enter. The Gao agent checked Bootstrap. This is an equivalence, not an estimate.
* [Independent review](../concave/DelayReview.md) addresses the finite recursions and a worst-case obstruction from unstructured input perturbations. The Gao agent also checked Stationary. The [harmonic agent](../harmonic/MomentSign.md) and [lead](../obstruction/Moment.json) supplied independent signs for the first kernel moment.

## Checks

Run the scripts in this directory with the Codex Python runtime and `-B`. The exact tests use only the Python standard library. The floating-point checks Defect, Stationary and Profile need NumPy. Each output includes the script digest. SHA256.txt records the files here, except the manifest itself.

| Script and output | Scope |
|---|---|
| [Verify](Verify.py) · [Result](Result.json) | 100,000 form norms, all 9,592 primes through the cutoff, 75,493 capped comparisons, 3,200 singleton checks |
| [VerifyDelay](VerifyDelay.py) · [DelayResult](DelayResult.json) | 50,000 coefficient comparisons, 50 rational unit tests, 3,072 squarefree weights |
| [VerifyBalanced](VerifyBalanced.py) · [BalancedResult](BalancedResult.json) | 499 exact rational double-delay comparisons |
| [VerifyFinite](VerifyFinite.py) · [FiniteResult](FiniteResult.json) | 92 exact recurrence steps with synthetic logarithms |
| [VerifyWords](VerifyWords.py) · [Words](Words.json) | 50,000 coefficient comparisons for the colored word algebra, with an additive formal logarithm |
| [Experiment](Experiment.py) · [output](Experiment.json) and [Defect](Defect.py) · [output](Defect.json) | Genuine prime logs, direct recurrence and independently collapsed omitted rows. The latter reads the former's result for a consistency check. Small empirical H can give substantial errors. |
| [Stationary](Stationary.py) · [output](Stationary.json) | Dense prototype with only form counts below \(2H\) as arithmetic inputs. Separate full comparator through Z. At \(Z=2,097,152,\ H=65,536\) the normalized absolute error was \(2.70\cdot10^{-7}\). |
| [Profile](Profile.py) · [output](Profile.json) | Fourier quadrature on the reciprocal gamma model only. The scaled crossing shift at k=1024 was 0.44369 versus the asymptotic 0.44288. No prime sample is inferred. |

The asymptotic proofs are separate from these checks. Small-scale experiments neither validate the contour estimates nor measure the complexity exponent.
