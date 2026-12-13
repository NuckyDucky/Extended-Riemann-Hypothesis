# Twelve readings and a one-sided prime test

This checkpoint isolates the remaining arithmetic estimate in the degree-24 cylinder and gives a related criterion for general Galois overfields. The Lean files include every hypothesis. The positive-area upper bound for the nonabelian part remains an input to the field implications in this checkpoint.

A later [all-field comparison](comparison/positive/README.md#four-proofs-of-the-same-statement) proves the supplied ERH statement in a separate positive-scale environment. [GuardedCylinder](comparison/positive/source/GuardedCylinder.lean#L143) uses the twelve-class decoder, the signed determinant and the Super Zeta observations at the degree-24 step. [OrbitResidues](comparison/positive/source/OrbitResidues.lean#L69) uses vanishing residues in every Frobenius direction. The [replay records](comparison/positive/README.md#reproduce-the-checks) cover each argument separately. The conditional results below keep their original hypotheses.

[FocusedCylinder](comparison/positive/source/FocusedCylinder.lean#L166) fixes a single turn at the degree-24 step. The two inverse turns have equal weights, so each carries half the difference of the normalized orders. [The residue calculation](comparison/positive/Inputs.md) shows why a simple upper-field zero would contribute $1/48$ to either reading once the lower field is clear. [Replay log](comparison/positive/evidence/focused-replay.log)

[AxisCylinder](comparison/axis/source/AxisCylinder.lean#L21) uses the [mean over a relative layer](comparison/axis/source/AxisLayer.lean#L92) for the general lift. A [family of polynomials](comparison/axis/source/AxisGaussianPass.lean#L79) transfers a positive mean to a single direction on a regular band. See [the proof and dependency audit](comparison/axis/README.md), the stock [trust-zero replay](comparison/axis/evidence/replay.log) and the [replay with narrower imports](comparison/axis/evidence/selected-replay.log).

[AxisSigned](comparison/axis/collision/README.md) uses a signed binary construction and a sparse price test. Its [replay](comparison/axis/collision/evidence/replay.log) checked 165,134 declarations across 5,520 modules.

## What the matrix measures

For an unramified prime, the row is indexed by the residue $1,5,7,11$ modulo 12 and the arithmetic kind identity, swap or turn. The three entries before twisting are total mass, permutation sign and signed Euler trace. In that order the three rows are $(1,1,-2)$, $(1,-1,0)$ and $(1,1,1)$. [CylinderTwelve](source/CylinderTwelve.lean) verifies $M=Q\otimes A$ and

$$
\frac{M M^\mathsf{T}}{24}=\mathrm{diag}(1/n_i),
\qquad (n_{\rm id},n_{\rm swap},n_{\rm turn})=(1,3,2).
$$

[ParityCharacter](source/ParityCharacter.lean) and [AbelianRows](source/AbelianRows.lean) identify each of the eight mass and parity readings, with its axis sign, as a Dirichlet character modulo 276. Exactly the mass at twist zero is principal. [DirichletEnergy](source/DirichletEnergy.lean) uses the project's existing rational Dirichlet zero theorem to discharge the analytic input. [AbelianPath](source/AbelianPath.lean) transfers the sharp prime prefix bound to both cut conventions with the same endpoint offset. [CylinderPrimePowerInversion](source/CylinderPrimePowerInversion.lean) supplies the coefficient cancellation used to control the remaining higher powers.

For $0<\delta<10^{-3}$ and fixed $\ell>0$, put $R=(\delta/1000)(T/2-\delta T)$, $a=T-2R$ and $b=T+2R+\ell$. Write $E_{12}$ for the optimized integrated square of all twelve sifted readings and $I_4$ for the four trace readings at the same optimum. On every sufficiently late window [EightChannels.twelve_to_four](source/EightChannels.lean) proves

$$
I_4 \ \le\ E_{12}\ \le\ I_4+e^{\delta T}.
$$

In particular, a cofinal bound $I_4\le e^{\delta T}$ suffices for the all-label band test at fixed $\delta,\ell,B>0$ in that parameter range. If the test fails cofinally in the sense of the negated conclusion of **good_of_four**, a fixed twist exceeds $e^{\delta T}/4$ arbitrarily late. The identity of the largest twist can vary.

## The residue-one projection

Let $Y_j$ denote the signed trace in the four columns indexed by $j=0,1,2,3$. Only

$$
V_1=2(Y_0+Y_1+Y_2-Y_3)
$$

enters the restricted field test. [ProjectedTrace](source/ProjectedTrace.lean) uses $\ell=1$ and the same optimal offset. A bound $\int_a^b e^x V_1(x)^2\,dx\le e^{2\delta T}$ for every allowed $\delta$ on arbitrarily late windows implies the two field conclusions for the degree-24 field and its discriminant $-23$ sextic. [PrefixDual](source/PrefixDual.lean) proves an exact integration identity with endpoint terms. [PrefixCorrection](source/PrefixCorrection.lean) controls the change to ordinary prime jumps.

## The one-sided alternative

In a shell $m/2<p\le m$, let $w_m=m-\lfloor m/2\rfloor$. Use only $p\equiv1\bmod12$. Let $A_m$ be eight times the log mass of the even permutations, $T_m$ twelve times the log mass of turns and $I_m$ twenty-four times the log mass of identity primes. [TurnBalance](source/TurnBalance.lean) proves

$$
R_m=2(T_m-A_m)=A_m-I_m,\qquad
|A_m-w_m|\ \ll_\varepsilon\ m^{1/2+\varepsilon}
$$

for $0<\varepsilon<1/2$ with the bound holding sufficiently late. The bad primes play no role in the field transfer once $m\ge46$. [CellResidual](source/CellResidual.lean) proves that the error can be removed from the positive-area criterion. Thus [TurnReceiver](source/TurnReceiver.lean) proves the same criterion for any one of $R_m$, $T_m-w_m$ or $w_m-I_m$ implies the other two.

For a cell score $f$, the cofinal criterion means that for every $0<\kappa<1/2$ there is **one** $\delta>0$ such that for every requested start $U_0$ there is $U\ge\max(U_0,0)$ with

$$
\int_U^{(1+\delta)U} e^{-x/2}\max(f(\lfloor e^x\rfloor),0)\,dx\le e^{\kappa U}.
$$

The Lean statements use the equivalent finite sum over clipped cells. The $\delta$ here belongs to the area criterion, independently of the band parameter above. The error exponent can be chosen after this $\delta$ is fixed. Failure of the field conclusion forces excess for all three areas on the same late windows, with a common $\kappa$.

## Scope beyond the fixed tower

[AbelianFrobenius](source/AbelianFrobenius.lean), [AbelianResidues](source/AbelianResidues.lean), [ResiduePrimeBound](source/ResiduePrimeBound.lean) and [AbelianCenter](source/AbelianCenter.lean) remove the abelian reference term for every abelian number field. For $L$ Galois over the rationals let $B$ be its maximal abelian subfield and $d_F=[F:\mathbb Q]$. Write $N_m$ for the log mass of shell primes splitting completely in $B$ and failing to split completely in $L$. The test becomes

$$
d_L N_m-(d_L/d_B-1)w_m.
$$

[GeneralReceiver](source/GeneralReceiver.lean) needs the cofinal test for every Galois overfield with a primitive twelfth root and an embedding of the discriminant $-23$ sextic. Its contrapositive provides one such field, a zero with $1/2<\Re s\le7/8$ and $\Im s\ge0$, and simultaneous persistent area excess for that score and the full split-prime deficit. The single degree-24 field alone is insufficient as an input to this all-field theorem.

## Verification and reproduction

The [source manifest](evidence/modules.json) and [Lean reports](evidence/lean-reports.txt) cover 42 channel modules, 29 matrix and band modules, six tertiary modules and the inversion module. There are 540 printed axiom reports across those 78 local kernel replays. Reports include private helpers. The allowed axioms are propext, Classical.choice and Quot.sound. The source hash in the manifest uses LF line endings. The second source hash records the exact compiled bytes, including original Windows line endings where present. The logs record local results, with the project dependencies that were available for each build. Object hashes do not by themselves certify the whole import closure.

Run the following from the repository root with Python 3.12 for the source audit and [six finite windows with two dual integrations](experiments/README.md). The largest window contains 228,239 primes. These are finite tests of the normalizations.

~~~sh
python -B -X utf8 verification/cylinder-channels/verify.py --windows
~~~

The next command needs the pinned Lean 4.35 and Mathlib cache. It selects the dependency-closed subset with only Mathlib imports, recompiles with warnings treated as errors, checks the printed dependencies and replays each module through the project's LeanChecker driver.

~~~sh
lake env python3 verification/cylinder-channels/verify.py --mathlib
~~~

The **--linked** option also requires the existing signed-prime, field, cylinder and Gaussian providers on LEAN_PATH. The sources and logs here are a research checkpoint, with the linked supplier objects kept separately. The local all-field implications above use the existing rational Dirichlet result and the project tower theorems. They do not import the OpenAI ERH solution. [Family384Bridge](source/Family384Bridge.lean) compares statement types and makes the external premise explicit.
