# The sharp width allowance for a high digit

28 December 2026. Written derivations and source checks. I ran no Lean builds. The immediately usable improvement is in section 1. It strengthens the saving on the existing charge without changing any seed.

Use natural logs. Write `d = [K:ℚ]`, `q = Q.q ≥ 10⁶`, `c = Q.c = log(q)/d`, `C = Q.C > 0`, `A ≥ exp(q)` and `P(x) = 256q log⁴ x`. See [digitCost and DigitPrime](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Defs.lean#L31), [pulseWidth](../orb-arithmetic27/OrbPulse.lean#L37) and [fixed_loss](../orb-arithmetic27/OrbFixedWidth.lean#L29). The last lemma itself assumes only `A ≥ 1`. The large offset here comes from [envelope_raw](EnvelopeSeeds.lean#L38). The [original polylog cutoff](../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitFits.lean#L22) is existential. Keep the same admissible L on both sides throughout.

## 1. Almost twice the elementary saving for the existing charge

Let `X = max(A,L)` and `Y = max(A / exp(q/7), L)`. Then `log Y ≥ 6q/7` and `log X ≤ log Y + q/7 ≤ (7/6) log Y`. The [Good and charge definitions](OrbSlope.lean#L24) give

\[
 \begin{aligned}
 \mathrm{charge}-C-\log 2
 &\le P(X)+2\log L\\
 &\le ((7/6)^4+1/128)P(Y)\\
 &\le (19289/20736)cY < (15/16)cY.
 \end{aligned}
\]

Here `2 log Y ≤ P(Y)/128` because `q ≥ 1` and `log Y ≥ 1`. The comparison uses the actual `tail c L ≤ 2 log L` from OrbSlope. If starting with the looser `cL/2` allowance, first replace it by that tail using [unshifted](OrbSlope.lean#L120). Therefore for **every field degree**, with the same two width schedules already in [Offers.both](EnvelopePayment.lean#L28),

\[
 \mathrm{before}-\mathrm{charge}
 \ge c\big[(1-\tfrac{15}{16}e^{-q/7})A+L/16\big]
 \ge c\big[e^q-\tfrac{15}{16}e^{6q/7}+L/16\big].
\]

Only the first inequality `P(Y) ≤ cY/2` of Good is needed for this comparison. One can replace `q/7` by `159q/1000` and `15/16` by 1, since `(1000/841)^4+1/(128·10⁶)<2`. This gives the simpler universal saving `c(e^q−e^{0.841q})` per side. The comparison is with the original allocation at its fixed cutoff. It does not require pricing a larger box, asserting strict growth of the fee, or increasing L.

[Thin.err](../orb-arithmetic27/OrbThinCarry.lean#L92) is affine in slack with coefficient d. Apply the improvement to **oldLoss** on each half first. Next use [actual_saving](BudgetLabels.lean#L64) on the two smaller plans, with both precision exponents at least 20000600. Since `dc = log q`, the strengthened total sufficient slot reduction from [compact_labels](EnvelopePayment.lean#L85) is at least

\[
 700+\left\lfloor16000479999/\log q\right\rfloor
 +\left\lfloor200(e^q-e^{0.841q})\right\rfloor .
\]

This replaces the last `⌊100 exp q⌋` term. [Charge.first](OrbCharge.lean#L101) uses floor plus one for the strict threshold. The losses here are nonnegative. Retain the transient margin and the original scale and slot fit conditions. No statement of optimality of the original existential witnesses follows.

## 2. Exact fixed_loss envelope, arbitrary degree

Set `f(k) = P(A+k)+2 log k−ck` and `p(x) = P′(x) = 1024q log³(x)/x`. The least slack in the real statement is `C+log 2+f(k*)`, positive by evaluation at 1 and `c ≤ log q`. The derivative `p(A+k)+2/k−c` strictly decreases to `−c`. Thus `k*=1` if `c ≥ 2+p(A+1)`. Otherwise the unique root of that derivative above 1 is the exact maximizer. Actual [digit gaps](../orb-arithmetic27/OrbPrecision.lean#L36) are integers. For the integer version maximize over floor and ceiling of the continuous maximizer, clipping to the available range if needed.

A sharp elementary **family** of upper bounds uses any `x ≥ A` with `δ = c−p(x)>0`. Let `ψ(δ)=2 log(2/δ)−2` for `δ ≤ 2` and `ψ(δ)=−δ` otherwise. Tangency to P gives

\[
 \sup_{k\ge1} f(k) \le P(x)+(A-x)p(x)+\psi(\delta).
\]

The infimum in x is exact, with equality at `x=A+k*`. The safe starting point `x=X` from section 1 gives `p(X) ≤ 2c/log X`, hence `δ ≥ c/2`. Splitting at L and using Good bounds ψ by `2 log L`. Maximizing over all positive k also bounds it by `2 log(4/c)−2`. Thus this tangent improves or matches the existing charge. Using x=A without a slope check can fail for unrestricted d.

**Cutoff-free refinement.** Write `T=1024q/c`, `B=max(A,T)`, `g(x)=T log³ x`, `γ=2/c` and `r=max(A,g(B))`. The unconstrained stationary point h solves `A+h=g(A+h)+γ+γA/h`. Thus `A+h≥r≥B`. Concavity gives lower and upper bounds on `g(A+h)` by `g(r)` and `g(r)+m(A+h−r)` where `m=g′(r)≤3(1+3 log(log B)/log B)²/log B<4·10⁻⁶`. Put

\[
 b_s=g(r)+s(A-r)+\gamma-A,\qquad
 R_s=\frac{b_s+\sqrt{b_s^2+4(1-s)\gamma A}}{2(1-s)} .
\]

Then `R₀ ≤ h ≤ R_m` by the two quadratic inequalities. Subtract the two root equations to obtain `R_m−R₀ ≤ mR_m`. Use `x=A+max(1,R_m)` in the tangent bound. Replacing r by `A+R₀` and repeating contracts the bracket, without choosing a numerical cutoff. The boundary test at 1 can always be applied first.

## 3. A stronger fact for the concrete construction

Track witnesses from the proof bodies, since the public existential interfaces hide these inequalities.

* [OrbitBits.count and sizes](../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitBits.lean#L80) imply `d ≤ N³` at the threshold N chosen in [AxisReflection.binary](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/source/AxisReflectionLift.lean#L63). Indeed `#Idx = #Axis · (depth+1) ≤ N³` at N itself. The integral basis has d entries by `RingOfIntegers.rank`. A weakened interface can instead pick the threshold explicitly at least d.
* That witness charges at least `exp(N+2·widthCoordCost K+2)`. [AxisReflection.splitting](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/source/AxisReflection.lean#L16) retains it. [Spread.construct](../orb-arithmetic27/WingBuild.lean#L433) also requires `exp(10⁸)`. [Half.raw](../orb-arithmetic27/WingHigh.lean#L70) takes their maximum with `exp(q)`, `1000q²` and `exp(2(c+C)+log 2)` by [Initial.height](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean#L60). [localize](../orb-arithmetic27/WingHigh.lean#L127) keeps A.

Thus for this choice `t=log A ≥ max(q,10⁸)` and `d ≤ t³`. In particular `p(A)/c ≤ 1024t⁷ exp(−t) ≤ exp(−t/2)` by the tenth term of the exponential series. Set `a=max(1,2/c)`. The tangent at `x=A+a` exceeds `f(a)` by at most **2/A**. Indeed if the boundary test wins, a=1 and the bound is exact. Otherwise `z=a(c−p(x))/2` lies in `[1−exp(−t/2),1]` and the error is `2(z−1−log z) ≤ (1−z)²/z`.

For the concrete integer problem the exact maximum is already `max(f(⌊a⌋),f(⌈a⌉))`. Below a the objective increases. For `j=⌈a⌉≤3t³` the next difference is at most `p(A)+2 log(1+1/j)−2/j ≤ p(A)−1/(j(j+1)) < 0`. Integrate `x/(1+x)` on `[0,1/j]` for the middle inequality. All later differences decrease. To use the integer result alone, specialize the supplier at [gap d](../orb-arithmetic27/ChannelSupply.lean#L79). The existing Offers interface quantifies over all real k.

## 4. Scale and a further option

For the illustrative prime 1000003 (trial division through 1000), `log q≈13.81551`. At d=1 the maximizing gap is 1. At d=7 the real maximizer is near 1.01335 but the integer maximizer remains 1. At d=10 the integer maximizer is 2. These are parameter examples, with no constructed field or regular scale asserted.

Despite the large saving the [durable price](BudgetEnd.lean#L36) still charges the full carry alphabet. Its fee is at least the slack M, since the box contains all integers from 0 to `⌊exp M⌋` and the carry overhead is nonnegative. With the concrete offsets each real envelope costs at least `256q·10³²−log q`. Even the two reduced carry fees alone therefore put this strict slot threshold above `3.7·10⁴¹` for `q≥10⁶`, by monotonicity of `q/log q`. The original high construction also waits for `log m≥A`, with [m = b^J = q^u](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L56). These are asymptotic savings, without a feasible finite prime range implied.

**Proposed different supplier.** Keeping the same inputs, set `X₀=A^(1/4)`, `a₀=1000q²`, `x=max(X₀,k+a₀)`, `B=x⁴` and `τ=x⁻²`. The lower requirements in [budget_raw](BudgetSeeds.lean#L41) ask for `B≥A`. [Fast](BudgetSeeds.lean#L30) needs `x≥k+a₀`. This choice meets both, preserving the existing precision sum. For `log m≥max(a₀,A^(1/20))` it also has `B≤(k+log m)^20=digit.R`. Check [bank](../orb-arithmetic27/OrbPulse.lean#L47) and [Prec](../orb-arithmetic27/OrbPrecision.lean#L25) with these inequalities. Up to `k=X₀−a₀` the pulse charge is constant at `q log⁴ A`. Beyond that point the objective decreases because `p(X₀)+2/(X₀−a₀)<c` follows from the concrete t and d bounds. Thus the new envelope becomes exactly `C+log 2+q log⁴ A+ψ(c)`, reducing the leading pulse term by 256. This requires retaining the new height through localization and inputs. It is a different seed profile, separate from the same-supplier comparison in section 1.

**Evidence boundary.** Lean Research Engine live437 revision `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35` reported fixed_loss, Half.raw, Half.inputs and Channel.labels loaded with the three standard axioms. The [supported graph](supported/graph.tsv) and linked source supplied the upstream OrbitBits and AxisReflection names. [BudgetLabels.log](BudgetLabels.log) records the existing actual_saving theorem. The stronger inequalities and modified supplier above are written proposals, with no new kernel replay.
