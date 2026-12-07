# Theta lifts and the project's reinforcement map

This map locates the supplied theta-lift survey inside the project's existing proofs. It credits the Alpöge–Claude argument, Sernau's compact Lean edition, and Alex Grant's two-scale refinement. The survey is a navigation lead; the linked source declarations support the mathematical statements.

**Snapshot:** project `383de2f0771fe18afb7c41dd9aade50b642d4a12`; upstream `72fead102f663d5c7a407964a13dc0cf9d977207`. The survey discusses `grh/`; this project uses `grh-compact/`. Compare the [original main inequality][u_original] with the [compact main file][u_main]. New character modules use checkout-relative links because they are published with this map.

The [machine-readable map](theta-lift-reinforcement-map.json) records every node's field, quantifiers, source and verification status. **Proved connection** means a theorem is present with the stated premises; **proposed adapter**, **required bound**, and **independent tool** identify the other relationships. Source inspection, historical replay, and fresh acceptance remain separate statuses. Execution evidence is attached to each accepted construction. This update records the three accepted algebraic character stages and the prepared full adelic continuation; other entries retain their attributed source snapshot and evidence scope.

## Verification update — December 6, 2026

[Run 47645204731](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645204731), at `baa7784727ebf8c3e2560d4d04a4349331ef53f8`, accepted all three independent character jobs:

| Stage | Named targets | Independently replayed root |
|---|---:|---|
| Abstract cubic adapter | 12 | `ThetaClassCharacterBridge` |
| Actual discriminant-23 Circle character | 9 | `Discriminant23ThetaCharacter` |
| Actual finite-idele character | 13 | `Discriminant23FiniteIdeleCharacter` |

The jobs freshly compiled their adapter sources, checked exact types, printed definitions and axiom dependencies, and independently replayed each selected root. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The concrete and finite-idele jobs used authenticated completed-library checkpoints; these are recorded results under that workflow's dependency policy. The [finite-idele record](../../verification/theta-character-bridge/FINITE_IDELE.md) retains the retry's source and artifact identities.

The earlier [run 47620596036](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620596036) had accepted the abstract stage and then stopped during concrete dependency compilation. Its [original receipt and provenance](../../verification/theta-character-bridge/receipts/run-47620596036/provenance.json) remain unchanged. The later three-stage success supersedes that incomplete status. Both `cubic_adapter` and `circle_character` now have recorded replay evidence.

The follow-on work in [PR187](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/187) and [PR190](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/190) supplies prepared sources for continuity, the actual CM/Hecke character, class conjugation, anticyclotomic compatibility and exact norm-one base change. [Full clean run 47738851501](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47738851501), at `9ac0f1ca9dd5bcb2bfedba1d2c821d3bcd7340ca`, checks the expanded **87-target, seven-root** chain. Its preflight passed; the mathematical compilation, axiom and replay gates remain pending at this update. The map marks those full adelic connections `prepared_acceptance_pending`. The recorded 34-target acceptance does not accept the additional 53 targets.

## 1. Where the theta argument supplies the star inequality

The upstream chain concerns actual admissible `Data P`, including auxiliary CM fields, levels, congruences and scales.

| Part | Supplied statement | Role |
|---|---|---|
| Upper comparison | `Data.seesaw`, `short_forms`, `enough_forms` | Identify the lift with a finite class sum and produce a short, almost-spanning family with bounded index. |
| Nonvanishing | `volume_iota_eq_prod_liftVolume` | Express the chain volume as a product of lift volumes and prove it nonzero for every twist. |
| Lower comparison | `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `integral_forms_long` | Supply fitting twists and arithmetic height control for the same family. |

[Seesaw][u_seesaw] · [Local norm/divisibility losses][u_local] · [Short and enough forms][u_short] · [Nonzero volumes][u_row] · [Fitting twists][u_fit] · [Height comparison][u_height]

Writing $d$ for row dimension and $L=\mathrm{logB}\cdot\mathrm{budget}$, the [upper and lower estimates][u_long] compare
$d(H-3L)$ with the covolume exponent plus twice the index cost. The upper exponent contains $H-m\,\mathrm{remainder}+L$. Cancelling $H$, with missing dimensions and index losses accounted for, gives
$m\,\mathrm{remainder}\le\mathrm{logB}^{2}\mathrm{budget}$ for every admissible datum. Here $\mathrm{budget}=fa\log^{3}b$.

The [same main file][u_main] then proves the one-sided rational bound
$R(x)\le x^{8\varepsilon-1/2}$ eventually, for each admissible parameter set and $0<\varepsilon<1/100$. The remainder includes quadratic twisting, a progression condition and von Mangoldt prime powers. Landau's criterion and modulus enlargement yield `New.grh`; the [local abelian descent][p_abelian] applies that imported theorem to rational abelian Galois fields.

## 2. The actual character bridge

The project already has a [faithful cubic class character][p_classchar] on $F_{23}=\mathbb Q(\sqrt{-23})$. The [kernel-replayed Discriminant23ThetaCharacter][new_actual] restricts this same character to `Circle`, preserves the actual ideal weights, and rewrites its Euler product on the proved domain $\Re w>1$.

The [kernel-replayed ThetaClassCharacterBridge][new_generic] uses upstream's actual `HeckeChar`, `AutChar` and `baseChange`. For an anticyclotomic Hecke character $\psi$ satisfying $\psi(x)^3=1$ for every idele, restricting $\psi^2$ to norm-one ideles gives an automorphic character whose base change equals $\psi$. Consequently every finite uniformizer value agrees. The theorem permits the trivial character; its separate nontriviality theorem retains $\psi\ne1$.

The accepted [finite-idele module][new_finite] composes upstream's [divisor and ideal-class maps][u_adele] with this same Circle character. It proves principal-idele triviality, the cube identity, every finite uniformizer value and the original prime coefficients/Euler product. The prepared [CM Hecke module][prepared_cm] and [conjugation/base-change module][prepared_anticyclotomic] extend those exact definitions to full ideles and the norm-one character. Their hosted acceptance is pending. Before applying quantitative theta suppliers, the next work must also provide concrete nontriviality, the actual `AutChar.HasWeight` certificate, and a compatible auxiliary field, twists, levels and [admissible data][u_data].

### Connection map

Solid arrows are existing source connections with their stated premises; dotted arrows retain the full adelic and quantitative verification gates. The Circle and finite-idele stages have recorded replay. The full adelic continuation is prepared, and the signed complementary bound remains a required input.

```mermaid
flowchart TD
  C["Existing cubic class character"] --> P["Circle and prime coefficients (replayed)"]
  P -. "Full adelic realization (prepared)" .-> H["Actual adelic Hecke / U1 input"]
  H -. "Quantitative theta comparison" .-> B["Signed complementary bound"]
  B --> J["Sextic cofinal criterion"]
  R["Grant rational donor"] --> J
  I["Exact cutoff identity"] --> J
  J --> T["Sextic Dedekind RH"]
  Q["Quadratic-base theorem"] --> T
```

[Character source][p_classchar] · [Replayed coefficient adapter][new_actual] · [Existing idele interface][u_adele] · [Exact identity][p_weights] · [Two-scale consumer][p_twoscale]

## 3. Painting already connects to the two-scale comparison

[TwoScalePrimeWeights][p_weights] proves an exact identity at every positive cutoff:
$P(x)-P(2x)=R(2x)+\operatorname{complementaryChange}(x)$.
The complementary term retains the smaller-endpoint reading, centering and prime-power differences. [TwoScalePaint][p_paint] recovers the sextic coefficients from ordered quaternion marks in both sums. Its primes 101 and 193 show why the single quadratic reading at auxiliary prime 23 cannot recover all sextic scores; this result concerns that specified reading.

[TwoScaleSextic][p_twoscale] also contains `painted_collective_comparison`. The paired matrix transport places upper and lower estimates in the **same selected-column Gram determinant**. With the stated inverse identities, positive row parameter, dimension bound and nonnegative height, it yields Grant's scalar gain/loss comparison. Both estimates remain inputs to an arithmetic instantiation.

The existing `sexticRH_of_two_scale_comparison` combines the rational donor estimate with a signed bound for `complementaryChange`. For every $1/2<q<1$ and $0<\varepsilon<q/100$, it needs $\delta,C>0$ such that arbitrarily late windows $[U,(1+\delta)U]$ satisfy the complementary bound
$C\exp((5\varepsilon-q/2)u)$ **at every point**. Width and constant precede the window threshold. This is the concrete remaining analytic connection for a theta-based supplier. [Grant's estimate][g_exit] · [Existing local replay receipt][p_replay]

## 4. Keep the field targets explicit

| Route | Actual remaining input | Existing consumer |
|---|---|---|
| Gaussian/quartic | For every $1/2<\theta<1$, fixed $\delta>0,C\ge0$ and arbitrarily large $Y$ with the actual prime-only ramp $\le Cy^\theta$ throughout $[Y,Y^{1+\delta}]$. | [GaussianPrimeOnlyWindow][p_gaussian] transfers the bound to Dedekind RH for `QuarticModel.K`, with the Dirichlet input. |
| Discriminant−23 sextic | Cofinal reduced-scale drops above, or the corresponding smaller-volume criterion: for every $0<\kappa<1/2$, some fixed $\delta>0$ gives arbitrarily late volumes $\le e^{\kappa U}$. | [TwoScaleSextic][p_twoscale] and [SexticRootWindow][p_rootwindow], for the splitting field of $X^3-X-1$. |

The Gaussian file already controls the higher-prime-power error. The sextic route already reconstructs its signed coefficients. Each estimate must retain its own field and normalization.

## 5. Finite suppliers feed Dottie certificates

The [low-height reinforcement][p_low] uses supplied signed bounds on $0<\Re w<1$, $|\Im w|\le7/6$ to construct weighted certificates for every fitting disk:
$|T-1/512|+r_n\le7/6$.
The [height 100 reinforcement][p_h100] uses a local strip band; $(|T-1/512-100|+r_n)^2\le5/64$ suffices. Every depth works at $T=100+1/512$.

The [finite class exclusion][p_finite] uses the supplied count 42 on both the full strip and critical line through height 31. It proves that sextic off-line zeros and their multiplicity counts through height 31 are inherited exactly from the quadratic base. Its [existing Hecke 7/8 supplier remains visible][p_finite_status].

These are real finite inputs to the [weighted certificate interface][p_dottie]. The coefficient records use proved finite existence and classical choice. Their finite height or shrinking-disk scope remains explicit; a global coverage statement has additional quantifiers.

## 6. Super Zeta contributes construction and quantitative marks

[UnitSpectrum][p_unit] supplies the determinant product, the actual root-series identity on $1/2<\Re s<1$, and contact/multiplicity transport on $0<\Re s<1/2$. [MellinRootPeeling][p_peeling] recovers each fixed-rank nonreal model root from successive Mellin readings.

The [nearest-root estimate][p_shell] supplies $|v(p)-\log p|\le\pi/(p-\pi)$ for $p>\pi$. Together with $h(g)^2\le g$, it gives the [green-rotation error][p_green]
$64\pi^2(U+2)e^{-U/2}$ when $\delta,U\ge0$ and $e^U\ge4\pi$. The proved `adaptive_green_iff` therefore connects permitted spectral marks to the actual sextic cofinal-volume criterion.

The [quarter-line contact application][p_app] explicitly uses imported RH. The separate [declaration audit][p_audit_status] checks whether construction proofs transitively use such zero-location declarations; its prepared source is not an acceptance result.

## Next Lean gates

1. **Complete the expanded hosted verification.** Accept each of the seven roots only after its current compilation, exact type/axiom checks and independent replay. The original 34-target receipt and the new 87-target campaign retain their separate source and dependency identities.
2. **Package the actual character properties.** Prove `discriminant23HeckeChar ≠ 1` from the existing nontrivial norm-two ideal class, then `discriminant23AutChar ≠ 1` through base-change recovery. Supply `AutChar.HasWeight discriminant23AutChar 0 1`: weight zero and trivial tame residue characters. The already prepared Hecke finite-part `IsHeckeOfType ... 0` and finite-place unramifiedness theorems are different predicates. The [upstream character definitions][u_character] state the exact automorphic certificate.
3. **Resolve the field interface before choosing theta data.** The generic theta construction assumes `WeilData E`; that class extends `StablyUnram E`, which requires a primitive 5040th root of unity. The degree-two field F23 cannot directly supply that cyclotomic hypothesis. The quantitative `Parameters` family also proves `64 < P.d` and defines its larger field `P.E s`, so setting `P.d = 23` does not instantiate it. A field-transport argument must preserve the intended character and coefficient information, or the relevant theta interface must be adapted. These conditions are explicit in [Weil data][u_weil_data], [stably unramified fields][u_stably_unram] and [the parameter definitions][u_parameters].
4. **Match the actual theta application to the sextic coefficients.** Specify the spaces, rank/signature conditions, weights, levels and twists. For example, [`spaceChar_rankTwist`][u_local_characters] requires `2 ∣ card n`, and [`Data.TameChar`][u_index_types] requires a weight/tame-part certificate and support/coprimality conditions. Then identify the resulting local factors and signed prime sums with the existing `discriminant23ClassWeight` and `complementaryChange` at the same cutoff and normalization. The prepared prime-ideal/base-change equality is an input to this further adapter.
5. **Supply the quantitative comparison.** Establish the upper/lower estimates for the same selected rows, with all index and height losses retained, and derive the signed complementary bound with the cofinal-window quantifiers in Section 3.

[u_original]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean
[u_main]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean
[u_seesaw]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean
[u_local]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean
[u_short]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean
[u_row]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean
[u_fit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Selmer/FitTwistsExist.lean
[u_height]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/LiftVolumeHeight.lean
[u_long]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean
[p_abelian]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/stable-ports/validation/prime-cylinder/DirectAbelianScope.lean
[p_classchar]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23EulerProduct.lean
[new_actual]: ../../verification/theta-character-bridge/source/Discriminant23ThetaCharacter.lean
[new_generic]: ../../verification/theta-character-bridge/source/ThetaClassCharacterBridge.lean
[u_adele]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/Places/AdeleNorm.lean
[u_data]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean
[p_weights]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/prime-cylinder/TwoScalePrimeWeights.lean
[p_paint]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/prime-cylinder/TwoScalePaint.lean
[p_twoscale]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/prime-cylinder/TwoScaleSextic.lean
[g_exit]: https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/src/Exit.lean
[p_replay]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/prime-cylinder/two-scale-replay.txt
[p_gaussian]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/alpoge-super-zeta/gaussian-prime-windows/GaussianPrimeOnlyWindow.lean
[p_rootwindow]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/prime-cylinder/SexticRootWindow.lean
[p_low]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/verification/dottie-certificate-reinforcement/source/DottieLowHeightReinforcement.lean
[p_h100]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/verification/dottie-certificate-reinforcement/source/DottieHeight100Reinforcement.lean
[p_finite]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/verification/dottie-certificate-reinforcement/source/Discriminant23FiniteClassExclusion.lean
[p_finite_status]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/verification/dottie-certificate-reinforcement/FINITE-SUPPLIERS.md
[p_dottie]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/verification/dottie-certificate-reinforcement/source/DottieReinforcementCore.lean
[p_unit]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/lean-ideal73/SuperZeta/UnitSpectrum.lean
[p_peeling]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/stable-ports/lean/SuperZeta/MellinRootPeeling.lean
[p_shell]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/lean/SuperZeta/MellinCylinderShell.lean
[p_green]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/validation/prime-cylinder/SexticGreenRotations.lean
[p_app]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/stable-ports/validation/alpoge-super-zeta/SpectralDirichletApplication.lean
[p_audit_status]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/383de2f0771fe18afb7c41dd9aade50b642d4a12/verification/spectral-provenance/README.md
[new_finite]: ../../verification/theta-character-bridge/source/Discriminant23FiniteIdeleCharacter.lean
[prepared_cm]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/9ac0f1ca9dd5bcb2bfedba1d2c821d3bcd7340ca/verification/theta-cm-character/source/Discriminant23CMHeckeCharacter.lean
[prepared_anticyclotomic]: https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/9ac0f1ca9dd5bcb2bfedba1d2c821d3bcd7340ca/verification/theta-conjugation-character/source/Discriminant23AnticyclotomicCharacter.lean
[u_character]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean
[u_weil_data]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/NumberTheory/UpsilonValues.lean
[u_stably_unram]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/CoprimeValuation.lean
[u_parameters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Different.lean
[u_local_characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/HeckeCharacter/LocalCharacters.lean
[u_index_types]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean
