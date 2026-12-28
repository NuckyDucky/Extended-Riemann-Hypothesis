# High-digit height, precision and the carry allowance

28 December 2026. This is a written comparison against the loaded sources. No new Lean check or build was run. The first option keeps the existing raw seed lemma. Sections 3–5 describe further proof changes.

## 1. Minimum pulse height with the present seed lemma

Write `q=Q.q≥10⁶`, `d=[K:ℚ]`, `c=Q.c=log(q)/d`, `C=Q.C`, `ω=1000q²`, `E=200000`. Write `ℓ=log m`, `m=b^J=q^u` with `J≥100000`, `N=mb²`. The high digits have precisely the integer gaps `k=N−j=1,…,⌊N/2⌋` since `b≥2`. Then `R=(k+ℓ)^20`. See [Scale](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L56) and [DigitIndex](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitIndex.lean#L20). Here `k` is the gap. The high pulse has **`p.k=q`**.

Take the very same witness as [budget_raw](BudgetSeeds.lean#L41),

\[
 A=\max(1,b_K,\exp(2(c+C)+\log 2),e^q,\omega),\qquad
 T=\log A,\quad X=A^{1/4},\quad h=k+\omega.
\]

Here `b_K` is the threshold returned by the particular [Spread.construct](../orb-arithmetic27/WingBuild.lean#L433). For [makeSeed](../orb-arithmetic27/WingHigh.lean#L43) and [bank](../orb-arithmetic27/OrbPulse.lean#L48) with this A, choose

\[
 x=\max(X,h),\qquad B=p.B=x^4=\max(A,h^4),\qquad
 \tau=x^{-2},\qquad W=q\log^4 B.
\]

This is **pointwise least B** under `B≥A`, `B⁻¹=τ²` and [Fast](BudgetSeeds.lean#L30). Indeed Fast forces `B≥h⁴`. The exact additional feasibility test for these bounds, simultaneously on all the high digits at one scale, is

\[
  1+\ell\ \ge\ \max\{A^{1/20},(1+\omega)^{1/5}\}.
\]

Necessity comes from the final digit. Sufficiency follows since `(k+ℓ)^5−k` increases for `k≥1`. Hence `B≤R`. In [Prec](../orb-arithmetic27/OrbPrecision.lean#L25) we have `0<τ≤1`, `R⁻¹≤τ²`, and `τ≤h⁻²≤k⁻²≤2/(k(k+1))`, the exact [credit increment](../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitFits.lean#L76). Construct this Prec directly. The existing `focused`/`fine_high` take an additive shift bounded by ℓ. The original call with A used the more expensive sufficient test `ℓ≥A`.

**The exact real margin for the concrete witness** is

\[
 M_* = C+\log 2+qT^4+\psi(c),\qquad
 \psi(c)=\begin{cases}2\log(2/c)-2&0<c\le2,\\-c&c\ge2.\end{cases}
\]

This is the least M satisfying `C+log 2+W+2log k≤ck+M` for every real `k≥1`. On `k≤X−ω`, W is constant and `2log k−ck` peaks at `a=max(1,2/c)`. Beyond the join the width derivative starts at `16qT³/X` and decreases. For the witnesses traced in [Envelope section 3](Envelope.md#3-a-stronger-fact-for-the-concrete-construction), `T≥max(q,10⁸)` and `d≤T³`. Thus `X>20T⁷` by the tenth exponential term, `X−ω>a`, and `16qT³/X+2/(X−ω)<c`. For a generic opaque `Construction` the degree bound needs to be retained, obtained by enlarging A, or replaced by these two direct checks. Otherwise also test the tail at the join and, if its right derivative is positive, at its unique stationary point. The integer version replaces ψ by the larger value of `2log k−ck` at floor and ceiling of a (clamp for a finite range). The existing Offers premise ranges over reals. The 256-fold reduction compares the **leading pulse term** `256qT⁴` to `qT⁴`.

## 2. What must be transported

* [Construction](../orb-arithmetic27/WingCircuit.lean#L516) takes every admissible pulse with `b_K≤B`, every lane count and a narrow input. [Initial.height](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean#L60) only needs `2(c+C)+log 2≤log B` here. With `p.k=q=q¹` all other [Params](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Params.lean#L27) bounds follow from `B≥ω`. The local [tiny](../orb-arithmetic27/WingAccounting.lean#L287) estimate uses `1000q²≤B`. [Realization.success](../orb-arithmetic27/WingRealize.lean#L248) gives, for this pulse and eventually every n, a birth and read bound for **every** realization and finite extra set. Use the empty set and `B⁻¹≤τ≤1` with [Window.serves](../orb-arithmetic27/WingPrec.lean#L25), which needs only `B≤m^100`. The birth error is at most `n/B` and the read floor is `n(τ log q/2−1/B)`.
* [HighSeeds](../orb-arithmetic27/WingHigh.lean#L35), BudgetSeeds and [Offers](EnvelopeSeeds.lean#L148) hardcode `pulseWidth Q (gap d+A)`. Old packaged witnesses give no smaller height bound. Retain `E,A` and a nonnegative width function `W(k)` before the scale, then eventually in s, for every high digit choose `pr` and Fast **before** every F with `Window s F`, then eventually in n produce finite nonempty data satisfying Seed at that W. For scale-dependent B one can certify directly at the scale-independent majorant `W(k)` by `WidthLE.mono`. Alternatively retain a fixed M before s and choose `w≥0` with `C+w+log 2+2log k≤ck+M` alongside pr. This keeps all downstream quantifiers.
* [localize](../orb-arithmetic27/WingHigh.lean#L127) keeps pr, Fast and W by composition, and changes E to `E+5`. Its [separate split parameter](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Localize.lean#L222) satisfies `m^E/Bsplit≤m⁻¹⁰⁰≤R⁻¹≤τ²`. [upgrade](../orb-arithmetic27/WingMerge.lean#L90) takes arbitrary nonnegative W. [corrected](../orb-arithmetic27/OrbMerge.lean#L28) adds `jc+C+log 2`, and [clock_budget](../orb-arithmetic27/OrbMerge.lean#L89) only requires the precision floor. [ChannelSupply.inputs](../orb-arithmetic27/ChannelSupply.lean#L32) and [envelope_inputs](EnvelopeSeeds.lean#L157) can use the new margin via [advance](../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitFits.lean#L85). The [older high estimate](../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitFits.lean#L39) has growing slack and is unnecessary here. For each frame after s, combine the eventual n bounds over the finite digit set. The resulting BudgetSupply interface can stay intact.
* The **low path inherits a cutoff**. [Spread.lows](../orb-arithmetic27/WingLows.lean#L210) instantiates [realize](../orb-arithmetic27/WingRealize.lean#L123) via [exists_tuned](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean#L206) for **all** digits. It therefore still asks for `R≥A` at gap one, even if high pulses are relaxed separately. To remove that inherited restriction, specialize the same construction to low digits first. There `B=m^100`, `p.k=m=q^u` and `τ=m⁻⁵⁰`. Use `A≤m^100` and the existing `Initial.height Q≤b` condition. Keep the [low width fit](../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitFits.lean#L129) and the eventual clock hypotheses separately.

## 3. Smaller heights or earlier raw scales by loosening makeSeed

Its proof uses only `B⁻¹≤τ` and `B⁻¹≤Eτ²` for pricing. Its upper bound on B is used to get `B≤m^100` and `B^2000≤m^E`. [Fork.Final.seed](../orb-arithmetic27/WingExtract.lean#L28) separately takes `q log⁴ B≤ℓ^E`. For `E=200000` this last bound follows from `B≤m^100` and `q·100⁴≤ℓ^(E−4)`, an eventual condition for each fixed q. This gives the following **minimum B for the relaxed inequalities**, retaining A and E,

\[
 B_1=\max(A,h^2,h^4/E),\qquad \tau=h^{-2}.
\]

Both lower powers are necessary by Fast. The square is redundant at this q and E. For any feasible B the least permitted τ is `max(R⁻¹ᐟ²,B⁻¹,(EB)⁻¹ᐟ²)`. The raw cutoff `ℓ≥T/100` suffices here and is necessary for `A≤m^100`. In fact `ℓ⁵≥(q/100)⁵≥ω` so `h⁴≤R`. This relaxes `B≤R`, **never** the clock requirement `R⁻¹≤τ²`. Since `A≤B₁≤B₀=max(A,h⁴)`, the exact margin in section 1 is unchanged. A direct bank-width estimate also lets the high construction omit `exp q` from its maximum if desired. Recheck the plateau and slope in that case, since `T≥q` is then unavailable.

## 4. Better precision at exactly the same carry width

Minimizing B makes the price error larger. There is a different, pointwise optimal choice **for τ at fixed `M_*`**, within the existing sufficient `advance` inequality. Let

\[
 U(k)=ck-2\log k+\psi(c)\ge0,\qquad
 Y(k)=\exp\big((T^4+U(k)/q)^{1/4}\big).
\]

The margin says exactly `B≤Y(k)` for `B≥1`. Section 1 proves `Y(k)≥max(A,h⁴)`. With the original makeSeed use `B=min(R,Y(k))` and `τ=B⁻¹ᐟ²`. With section 3 use `B=min(m^100,Y(k))` and `τ=max(R⁻¹ᐟ²,(EB)⁻¹ᐟ²)` since `B≥A≥E`. Both satisfy Fast and attain their respective least τ. Both certify height `W(k)=qT⁴+U(k)`, independent of s. An optional extra cap `B≤N⁴` is useful for section 5 once `A≤N⁴` and `ω≤N/2`. This cap costs at most `1/N` in the sum of τ.

**A near-sharp telescoping allowance.** Set `λ=1` for the original lemma or `λ=E` for its relaxed form. Set `K₀=8q(T³+6T²+24T+48)`. Then the sum over the high digits satisfies

\[
 \sum \tau \ \le\ \frac{1}{9\ell^9}
 +\frac{(\sqrt{K_0}+\sqrt2)^2}{c\sqrt{\lambda A}} .
\]

Indeed the clipping error from `R⁻¹ᐟ²=(k+ℓ)⁻¹⁰` sums to at most `1/(9ℓ⁹)` by integration. Even in the relaxed version it dominates the `m⁻⁵⁰` clip. For `s₀>max(1,2/c)`, `U(k)≥(c−2/s₀)(k−s₀)₊`. Use this lower bound for U in `1/√(λY)` and integrate the resulting decreasing function from 0 to infinity. Substitution `v=(T⁴+(c−2/s₀)(k−s₀)/q)^(1/4)` on the tail gives `(s₀+K₀/(c−2/s₀))/√(λA)`. Take `s₀=(2+√(2K₀))/c`, admissible since `c≤log q`. For the stepwise proof replace the high part of [account](OrbReserve.lean#L15) by the tail integral from `N−j` of these two decreasing majorants. Its increment covers τ. The low part remains capped at `4/N`. One can use their explicit antiderivatives.

For comparison put `a=max(1,2/c)`. For integers `k≥⌈a⌉`, `U(k)≤ck`. Concavity of the fourth root gives `τ≥exp(−ck/(8qT³))/√(λA)`. Summing this geometric lower bound up to `⌊N/2⌋` gives the same leading order `8qT³/(c√(λA))` at long ranges. This comparison is for the certified sum of τ with fixed M, E and pricing assumptions. It makes no lower-bound claim on true read costs.

[budget_schedule](BudgetWalk.lean#L56) currently charges [penalty](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Invariant.lean#L30) `2I+log q` times the account increment. [durable](BudgetEnd.lean#L36) therefore still uses `1/ω` with Fast alone. To use the sharper result, propagate the increment bound with the high witness and update the account, payout and transient lemmas. The `1/(9ℓ⁹)` term is transient. [payment](../orb-arithmetic27/WingFlex.lean#L26) actually needs `(I+log q)τ+Iτ²` together with birth. This gives a further optional improvement since Fast implies `τ²≤τ/(1+ω)²` on high digits.

**A simpler algebraic proof for Lean.** For the concrete T and degree above, put `s=2T/c`, `a=16qT³/(c(1−1/T))`, `u=(k−s)₊/a` and `B₂=A(1+u)⁴`. Then `max(A,h⁴)≤B₂≤Y(k)`. Indeed `X>s+ω` and `X>a` by `s≤2T⁴` and `a≤17T⁷`. For `k≥s`, the tangent bound for log gives `U(k)≥(c−2/s)(k−s)`. Put `y=log(1+u)`. Expanding the fourth power shows

\[
 \frac{(T+4y)^4-T^4}{16T^3}
 =y+\frac{6y^2}T+\frac{16y^3}{T^2}+\frac{16y^4}{T^3}
 \le e^y-1=u
\]

by the first five exponential terms for `T≥12`. This proves the margin without differentiating and also certifies the section 1 schedule by domination. Use `B₂` in place of Y with the same clipping. For either choice the high part of the account can be taken at remaining gap `k=N−j` to be

\[
 \frac{\ell^{-8}}{k+\ell}
 +\frac{a^2}{\sqrt{\lambda A}\,(k+a-s)} .
\]

Its increment dominates τ by two uses of [reciprocal](OrbReserve.lean#L29), since `(k+ℓ)⁻¹⁰≤ℓ⁻⁸/(k+ℓ)²` and `1+u≥(k+a−s)/a`. This gives transient `ℓ⁻⁹` and durable `a²/((a−s)√(λA))`, asymptotically twice the leading lower bound. If also clipping at `N⁴`, add `j/N²` to the account. This is the shorter route to most of the precision gain and uses the existing reciprocal telescope.

## 5. Exponent, actual fee and receiver

* With the original raw exponent the clock exponent is [D(E+5)](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean#L36) `=100(E+6)=20000600` and `I=max(Llow,20000600)`. The concrete lows choose `Llow=200000`. The existential Lows interface alone does not fix it. The distinct clock parameter satisfies `Bclock≥ℓ^(E+5)` and `Bclock^500≤b`, hence `ℓ≥500J(E+5)log ℓ`. No raw cutoff above is the full scale cutoff.
* With `B≤N⁴`, `B^2000≤m^8000 b^16000≤m^8001` since `J≥100000`. Thus **E=8001** suffices with a generalized raw lemma and the direct bank-width proof. The two minimum-height choices have this cap eventually without a change. Under the same `B^2000` premise a uniform exponent 8000 fails at gaps near `N/2` along any unbounded sequence of scales because `B≥h⁴/E`. The revised high exponent is `800700`. Reprove the numerical comparison or compare first at the old I and then use monotonicity. [actual_saving](BudgetLabels.lean#L64) explicitly asks for `I,I′≥20000600`. A further possible gain requires changing [Extract.card_le and of_packets](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Extract.lean#L123). The visible bounds `seedM=B^210` and [card_bin_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/BinGeometry.lean#L40) suggest using `2B^1143` for triple counts, subject to checking every packet condition.
* [widthAt](../orb-arithmetic27/OrbPlan.lean#L31) is `Nc+M+credit`. Neither N nor the [high residue](../orb-arithmetic27/SectorCarry.lean#L30) changes. The [fee](../orb-arithmetic27/OrbThinCarry.lean#L69) is the log cardinality of the box at `H=M+carryOverhead Q`. It is monotone by inclusion. A quantitative comparison follows by choosing each of the d integral-basis coefficients independently in `0,…,⌊exp(H−w)⌋` where `w=widthCoordCost K`. [WidthLE.of_coord](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Coord.lean#L71) and the [box upper bound](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L95) give `d(H−w)≤fee≤d(H+log 3)`. Thus reducing M by Δ saves at least `max(0,d(Δ−w−log 3))` even on **actual** carry fees. The affine old allowance drops by exactly `dΔ`.
* For two halves sum the two losses and keep packet cost. For nonnegative losses, a saving S gives at least `⌊100S/log q⌋` fewer sufficient slots under the [strict threshold](OrbCharge.lean#L101). [certificate](EnvelopeReceiver.lean#L36) fixes slots and a strict positive margin before taking eventual scales, including `overhead Q slots≤Cout√ℓ` and `≤mc`. Smaller I can tighten the former if Cout is reduced too. Keep the larger output exponent when comparing on identical scales. No existence of regular scales follows from eventual statements alone.

**Evidence.** The Lean Research Engine reported WingHigh current at live437 revision `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35` on Lean 4.37.0. `Half.localize` was direct-environment evidence with `replayed=false` and the three standard axioms. See the [supported graph](supported/graph.tsv) for Spread.construct, Realization.success, lows, Half.raw, localize and inputs. [EnvelopeSeeds.log](EnvelopeSeeds.log) records the previous additive schedule. All altered schedules, comparisons and proposed interfaces in this note are written arguments.

## 6. Pulse review after the first schedule was checked

28 December 2026. The first schedule in §1 now has a checked implementation. The receipt check below covers the implementation and its exported consequences. The sharper bounds in §§7–9 are written arguments unless attached to an explicit Lean declaration.

| Lean 4.37.0 module | Saved scope | Receipt | Printed axiom lists |
|---|---|---|---|
| [OrbPulseCap](OrbPulseCap.lean#L42) | predecessors | [receipt](OrbPulseCap.receipt.json) | [5](OrbPulseCap.log) |
| [OrbPacking](OrbPacking.lean#L30) | predecessors | [receipt](OrbPacking.receipt.json) | [5](OrbPacking.log) |
| [PulseSeeds](PulseSeeds.lean#L30) | supported | [receipt](PulseSeeds.receipt.json) | [4](PulseSeeds.log) |
| [PulsePayment](PulsePayment.lean#L30) | supported | [receipt](PulsePayment.receipt.json) | [4](PulsePayment.log) |
| [PulseReceiver](PulseReceiver.lean#L31) | supported | [receipt](PulseReceiver.receipt.json) | [6](PulseReceiver.log) |

I recomputed SHA-256 for the five sources, five logs and all thirteen listed private outputs. All matched the corresponding receipts, each with exit 0. The 24 printed lists contain `propext, Classical.choice, Quot.sound`. This checks the recorded direct runs. I ran no build or independent replay. [OrbPacking](OrbPacking.lean#L3) imports the upstream digit-prime library, and the receiver uses the larger supported tree. The Lean engine's live Orb profile covered the upstream [EnvelopeScale](../orb-arithmetic27/EnvelopeScale.lean#L32) helpers, also in the [supported axiom list](supported/axioms.tsv#L221). The separate Pulse checks above rely on their own receipts.

### Which witnesses survive

* [least](OrbPulseCap.lean#L42) minimizes `p.B` subject to `A≤B`, `B⁻¹=τ²`, positive τ, `k≥1` and the Fast inequality. Relaxing the equality leads back to §3. [pulse_cap_raw](PulseSeeds.lean#L38) actually chooses `p.k=q`, `x=max(X,k+ω)`, `p.B=x⁴`, `τ=x⁻²` and `z=x−k`. Its sufficient test `log s.m≥X` permits `focused hd` at this digit-dependent z. The sharper cutoff of §1 and the optimum real margin there remain separate calculations.
* The old additive pulse used `x=k+A`. Its physical seed data can change when x changes. [PulseSeeds](PulseSeeds.lean#L30) retains a common A and exponent before late scales, then for each high digit a precision and Fast proof before the profile window, then late n and actual finite nonempty data. [Localization](PulseSeeds.lean#L118) transports the precision and width while replacing the bank and adding five to its exponent. The public predicate keeps bounds on A and the exponent. Specific formulas for A, the pulse and τ occur in the construction.
* [PulseOffers](PulseSeeds.lean#L161) fixes I and A before the slack and its all-real-gap margin. Both lower bounds `T=log A≥q` and `T≥2(c+C)+log 2` are available there. [pair](PulsePayment.lean#L30) uses the second bound and drops it from the conclusion. It supplies both wide and small budgets **with the capped pulse** at the same I. It derives the wide budget by weakening the margin. The two halves in [actual_loss](PulsePayment.lean#L77) use the same good cutoff R, with separate A, I permitted. Neither the old additive existential theorem nor an arbitrary second choice of bank is being priced by this comparison.
* Equality of all finite witnesses is absent from the pair of `BudgetSupply` conclusions. There is a useful coupling at the [digit level](BudgetSeeds.lean#L148). With the small witnesses fixed, increase slack by δ≥0. Both [widthAt](../orb-arithmetic27/OrbPlan.lean#L31) values increase by δ. Multiply the step inequality by `exp δ≥1` and decrease the middle term `exp(w+δ)` to `exp w`. Thus the very same pr, Fast, w and Obtainable witnesses work for both slacks. Later steps involve additional choices.

### What is paid

[fee](../orb-arithmetic27/OrbThinCarry.lean#L69) is the natural log of the cardinality of the **entire allowed box** at slack plus the same [carry overhead](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/radix/source/AxisLedger.lean#L159). [pack](OrbPacking.lean#L47) recovers the residue first, then cancels the nonzero generator. [packDiff](OrbPacking.lean#L58) uses one residue on one endpoint and counts distinct differences. This gives `q^j` copies of each alphabet for `j=copies q`. Neither the number of occupied carries in a sample nor a squared factor for differences is asserted.

[carry_count](PulsePayment.lean#L56) and [permanent](PulsePayment.lean#L70) use this same fee. [actual_loss](PulsePayment.lean#L77) compares three [two-half losses](BudgetLabels.lean#L50). M uses the old upper allowances on wide boxes. V uses the actual full wide-box fees. L uses the actual full small-box fees. Both repriced totals include the same packet fee and the same two surviving precision penalties. Their finite-scale versions add the same remainder. Thus `V−L≥2j log q` also holds after adding that remainder to each. The separate `M−V` bound compares permanent terms. A finite-scale comparison of `M` with `V+remainder` must allow for the remainder.

The [first](OrbCharge.lean#L101) function gives the least integer with a positive certified margin for the specified loss. The checked savings are `first(V)−first(L)≥200j` and `first(M)−first(V)≥700+⌊16000479999/log q⌋`. These absolute counts add. The prior additive-schedule comparison overlaps them. No minimality among all receivers follows.

## 7. Two-sided bounds using the actual digit maps

**Written strengthening.** Write `X_h=WidthBox K h`, `D_h=X_h−X_h`, `F(h)=log #X_h` and `Δ=H−h`. For either `Y=X` or `Y=D` the following two injections bound the actual ratio.

1. If `jc+C+log(1+exp(−h))≤Δ`, then `q^j #Y_h≤#Y_H`. The existing [label](OrbPacking.lean#L30) has norm at each embedding at most `exp(jc+C)(1+exp h)`, and the other difference endpoint needs only the second summand. This sharpens the checked sufficient `log 2` when h is positive.
2. If `h>2C+log 2` and `jc≥Δ+C−log(1−2exp(2C−h))`, then `#Y_H≤q^j #Y_h`. For X alone replace 2 in `2exp(2C−h)` by 1 and require `h>2C`. The simpler common conditions `h≥2C+log 4` and `jc≥Δ+C+log 2` suffice.

For the converse send z to `(r, Q.div j (z−Q.rep j r))` where `r=Q.red j z`. The second input to division is divisible by β by [red_eq_zero](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean#L25). The inverse on the image is the original label by [mul_div and width_div](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean#L102). For `z=x−y` choose `b=rep j (red j y)`, `a=b+rep j r`. Then `x−a` and `y−b` are divisible by β. Each quotient has norm bounded by

\[
 \exp(H-jc+C)+2\exp(2C)\le\exp h
\]

at every embedding, by the triangle inequality, [width_rep and β_lower](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean#L32). Their difference equals the quotient attached to z by cancellation. The encoded pair is independent of the presentation of z. For the box alone use one representative. Taking floors on the lower side and ceilings on the upper side bounds the true log ratio to within `d(C+log 2)+log q` of `dΔ` whenever the lower digit budget is nonnegative and the simpler upper hypotheses hold.

An independent way to estimate the fee itself uses `j=⌊(h−C)/c⌋` for `h≥C`. The map `Q.rep j` already injects the residues into `X_h` since reduction is a left inverse. The [box upper estimate](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L95) supplies the other side,

\[
 d(h-C-c)\le F(h)\le d(h+\log 3).
\]

## 8. Relative prices and a larger number of guaranteed copies

**Written strengthening.** Retain both lower bounds on A from PulseOffers. Denote the common overhead by `O=max(2,C+log 3)+C+log 2` from [allowance](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/radix/source/AxisRadix.lean#L64). Put `U=max(T,log R)`, `W=q(4 max(T/4,log R))⁴`, `W₀=256qU⁴`, `D=c(A+R)` and `t=tail c R`. From [the exact definitions](OrbSlope.lean#L22),

\[
 h=C+\log 2+W+t+O,\quad h_0=C+\log 2+W_0+t+O,\quad
 H=C+\log 2+D+O.
\]

**Repriced additive allowance versus capped allowance.** For any Good R, `qU⁴≤W≤W₀`, `0≤t≤2U`, `c+C≤T/2` and `O≤2C+3`. Section 7 puts `F(h)/d` in `[W−U,W+6U]`, likewise `F(h₀)/d` with W₀. Consequently

\[
 \left|\frac{F(h_0)/F(h)}{W_0/W}-1\right|\le \frac{7}{qU^3-1}.
\]

The leading ratio is 256 for `R≤X` and 1 for `R≥A`. In the latter case the two charges coincide exactly. Both carry allowances can be compared at the same A on the capped seed family by weakening its margin. To compare the original *additive pulse construction* with this family, also synchronize its threshold choice. The distinction matters because the exported old existential can choose another A.

**Linear wide allowance versus capped allowance at the receiver's cutoff.** [receiver](PulseReceiver.lean#L31) actually uses [threshold](OrbSlope.lean#L36) `R=(2²¹q/c)²` since `c≤log q<q`. Then `D=2²¹q(A+R)/√R≥2²¹q exp(U/2)`. The preceding bounds give `F(h)≤257d q U⁴` and `F(H)≥d(D−c)`. Uniformly in the degree,

\[
 \frac{F(h)}{F(H)}<\frac{U^4 e^{-U/2}}{8000}
 \le\frac{q^4 e^{-q/2}}{8000}.
\]

Indeed `257·8000<2²¹−1` and `u⁴ exp(−u/2)` decreases for `u≥8`. This relative comparison concerns full-box log fees for the chosen cutoff. It is a different ratio from the preceding near-256 comparison.

**Propagation to the repriced two-half losses.** If we retain the concrete `I=I'=20000600`, the same last bound works for `(L+log q/100)/V`, hence also `first(L)/first(V)`. The [lows body](../orb-arithmetic27/WingLows.lean#L215) and [raw body](PulseSeeds.lean#L49) both select [200000](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean#L188), localization adds 5, and [D](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean#L36) gives `100(200005+1)`. In detail, the two [permanent](BudgetEnd.lean#L36) precision terms total `(4I+2 log q)/(1000q²)≤1` by [penalty](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Invariant.lean#L30). The [packet](../orb-arithmetic27/ChannelNormal.lean#L50) contributes at most `log 2+d(2C+2 log 2+log 3)`. Assign these extras and `log q/100` to one half. They cost at most `3dU` there, so `d(256qU⁴+9U)≤257d q U⁴` still suffices. Sum the individual estimates with that half's own U, then use `first(L)≤100L/log q+1` and `first(V)>100V/log q`. To formalize this conclusion retain the equalities or suitable upper bounds on I through the source constructors. [PulseOffers](PulseSeeds.lean#L161) alone gives only a lower bound. A second option, if choosing a new allowance is acceptable, is to enlarge A *after* fixing I so that `log A≥I`. The old offers still satisfy this version by monotonicity of the width premise. This changes the comparison baseline.

**More copies at the fixed threshold.** Write `u=q/c`, so `R=2⁴²u²`. If `R≥X`, the cap estimate in [room](OrbPulseCap.lean#L102) and Good yield `W+t+C+log 2≤2W≤cR`. Thus `(Δ−C−log 2)/c≥A`. If `R<X`, then `W=qT⁴` and `t+C+log 2≤2T`. Completing the square gives

\[
 \frac{\Delta-C-\log 2}{c}
 \ge e^T+2^{42}u^2-u(T^4+2T/q)
 \ge e^T-\frac{(T^4+2T/q)^2}{2^{44}}.
\]

The right side increases on `T≥q≥10⁶`. The polynomial derivative is at most `20T⁷/2⁴⁴` while `e^T≥T⁷/7!`. Hence `j=⌊exp q−(q⁴+2)²/2⁴⁴⌋` works on both halves with the same threshold and witnesses, by the existing sufficient space test. The checked [carry_count](PulsePayment.lean#L56) accepts any j with that inequality. Passing this larger j through [actual_loss](PulsePayment.lean#L77) would give `200j` slots. The saved theorem uses `⌊exp q−exp(q/4)⌋` and covers every Good R.

## 9. Common tests, realized scales and the prime excess

[Allows](BudgetLabels.lean#L42) gives late scales, then late n, then all fitting slots and input labels. Intersect the three eventual n conditions after fixing s to synchronize n. [certificate](EnvelopeReceiver.lean#L36) uses a fixed slot count and a strict margin before taking late scales. The [simultaneous](PulseReceiver.lean#L49) conclusion fixes the output exponent, three counts and one positive margin. Its three [PriceTest](../orb-arithmetic27/HorizonChosen.lean#L29) statements quantify their data separately.

**Written witness strengthening.** The same physical test can satisfy all three ceilings. Keep the shortest test's prices, n, state space, view, low data, y, f and gain bound. Its only ceiling-dependent clause is `WidthLE (y j l) (s.m*Q.c+E)`. Apply `WidthLE.mono` twice using [overhead](../orb-arithmetic27/OrbFixedWidth.lean#L60) and `l≤v≤m`. This reuses one positive-gain witness. It leaves the stronger [Labels](../orb-arithmetic27/ChannelLabel.lean#L51) requirements for surjective larger words separate. Conversely, using the small `Pays` at the *larger* fixed v permits floor `2j log q` because `v log q/100>V≥L+2j log q`. One slot beyond the smallest threshold already permits floor `log q/100`. At the smallest threshold the guaranteed positive margin may be tiny.

**Existence of scales.** [Scale.large](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L81) is `comap b atTop`. For example `sa.c>1` contradicts the two positive-log cardinality requirements on H. The upstream checked [Envelope.auxiliary](../orb-arithmetic27/EnvelopeScale.lean#L32) gives a regular scale at every `b=(q²)^n` for `n>0`, each fixed `J≥100000` and `sa.c=1/(J log(q²))`. [cofinal](../orb-arithmetic27/EnvelopeScale.lean#L64) packages NeBot for one choice. An eventual property on these parameters gives actual simultaneous tests at every sufficiently late such power, by `eventually_comap`.

A more general written criterion is that for fixed prime q, **one inhabited regular scale already suffices for cofinality at the very same parameters**. Let it have `b₀,m₀=q^u=b₀^J` and `n₀=H.card`. By [separation](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean#L21) the log intervals have total length at most `2 log b₀`. Thus `sa.c·n₀≤2 log b₀`. For any positive integer r take `b=m₀^r=q^(ur)` and `m=b^J`. Use [Sampling.partition](../orb-arithmetic27/WidthPartition.lean#L17) with `Jr n₀` pieces of equal log length `2 log b₀/n₀` over `[1/b,b]`. Both cardinality bounds scale by `Jr` and the length bound is retained. The same single band `[1,q]` and `Varying.regular` application as in auxiliary supply L and its core. This proves the criterion by unboundedness of b. The reverse follows from NeBot. It asserts existence of regular scales without an excess premise.

**Where the prime argument uses real scales.** [no_excess](PulseReceiver.lean#L72) assumes a Galois field and uses just the shortest test. [clash](../orb-arithmetic27/BridgeFirst.lean#L30) compares the positive test floor with the upper bound `s.m^(−sa.c²/(2d))` conditional on excess at the same s and g. Negating [BandExcess](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L52) yields for each g a dilation in H whose core weight at the dilation divided by s.X, using [primeWeight of the inverse](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Excess.lean#L17), is strictly below `log q/d+s.b/s.m`. The dilation can depend on g. No improved analytic exponent or explicit first scale follows. In the recovery argument [to_control](../orb-arithmetic27/BridgeFirst.lean#L45) chooses q before the scale parameters. The adverse signal supplies [DenseAt](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/source/AxisSparse.lean#L28) at its own parameters, and [meet](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/source/AxisSparse.lean#L35) intersects the actual excess witnesses with the frequent universal bound. Merely giving a different inhabited family would not perform that intersection.

