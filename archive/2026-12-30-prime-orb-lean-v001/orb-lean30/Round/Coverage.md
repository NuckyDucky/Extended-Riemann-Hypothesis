# Rounding parameters for Part III

[OrbDenseSharp30.lean](OrbDenseSharp30.lean) concerns the numerical input to Theorem 21.1 (Bands.tex, lines 51–71, label main). It uses the range in Bands.tex lines 14–29 and the exponent needed in LowerBand.tex lines 245–258. The physical statement of Lemma 27.1 (LowerBand.tex lines 9–23, label rational, equation 141) is stronger than just this numerical input.

For fixed real q>1, positive ξ and natural J≥128, take all sufficiently large integers b. No relation b^J=q^u is needed in this step. With m=b^J and X=m²b^100 put L=X/b² and U=Xb². The chosen parameters are

* n=m³, δ=1/m³²,
* θ=m b^49 exp(log(log m)/2)/log U,
* ε=8 log m/θ.

Here θ means the tilt in OrbitDenseRates.Bounds. It differs from the exponent of Δ in Theorem 21.1. With this choice θ ε=8 log m and θ²(log U)²/L=log m. The second energy term costs at most log m. The event count fits the exponent 6 log m. The integer gap yields one contact. The total rounding allowance has the exact form 2ε=16 √(log m) log U/(m b^49). It is at most exp((−J−49+ξ)log b) eventually for every fixed ξ>0.

The finite threshold proof uses R=log b, Q=log q, A=2J+102. It suffices that

- R≥10, R≥4Q, R≥−log Q, b≥(2J)²,
- R≥(8/ξ)² and R≥2(10+2 log A)/ξ for the final power bound.

The second pair lets me bound 4 log R by ξR and absorb the fixed constants in the logarithm of the cost. The optional floating-point [Thresholds.py](Thresholds.py) checks 240 combinations of the finite inequalities in logarithmic coordinates. [Thresholds.txt](Thresholds.txt) is a regression example only.

## Scope and prior work

I used the shared Night prior search for OrbitDenseRates and the MCP guide and project stats. The live preview did not establish a loaded OrbitDenseRates declaration in live437. I therefore inspected the comparison sources, including the earlier OrbitRates, OrbitDenseRates and OrbitThirdRates, the caller OrbitDenseRound.capture, the ordered Intervals/Front.json profile and the revision records in L37/day19/before26-inputs.json and combined-all.json. The two verified revision inputs under L37/revision-work/verification/cylinder-channels/comparison/source differ from the corresponding L37/port-source/grid435/src files only by maxRecDepth settings and adjacent whitespace. The source declaration of Bounds is in OrbitDenseRates.lean lines 20–37 in the port and 21–38 in the revision input. The old construction in lines 155–184 of the port has price 1/(m b^25), and the separate OrbitRates result uses a different predicate. I import OrbitDenseRates, reuse the private elementary log_budget from OrbitRates and instantiate all fields of the dense predicate.

The result establishes numerical inequalities only. OrbitDenseRound.capture lines 27–39 currently use the central half of the band and a one-sided loss of 2ε. This file does not construct the shifted capture, the local two-sided bound O(log M / √Z(u)) of (141), or the implication from a pole. Its polylogarithmic uniform price is sufficient for a strict exponent gap. It does not establish a fixed constant times b^(−J−49).

## Checked results and evidence

The namespace is `FieldTarget.OrbitDenseSharp`.

| Declaration | Line | Result |
|---|---|---|
| `of_size` | 108 | All fields of Bounds and one contact for real b and real q under explicit size assumptions. |
| `eventual` | 170 | All sufficiently large natural b. Gives the explicit parameters, one contact, positive ε and the bound for 2ε. |
| `exists_bounds` | 201 | At the paper threshold J≥100000, existential witnesses n, δ, θ, ε in that order and the requested estimate on ε. |

The [preflight](Preflight.log) and one call through L37/Check-SharedLean.ps1 used Lean 4.37.0, stable Mathlib and the exact project_libs order in [Front.json](../Intervals/Front.json). Commit headroom was 6.44 GiB before preflight. The [full run](OrbDenseSharp30A.log) exited 0, with axiom reports for the three results containing only propext, Classical.choice and Quot.sound. The three linter notices concern the old spelling if_pos, an unused simp argument and a removable try. I preserved the checked source rather than spending another queue slot on cosmetic edits. Both hashes in the [local receipt](OrbDenseSharp30A.log.json) match the saved files.

The automatic capture succeeded. Its source key and olean digest match. For downstream use add the following read-only directory after the two Front libraries, and import OrbDenseSharp30.

```
C:/Users/nucky/ERH-Local/work/lean-research-engine/.data/projects/checked/de7376da0829525015ee3a3e335f182aa8ebffc5d2a85af01d92b5e6a92a4c38/e334fc4ff21cafd73d44c684c91dc0b560df677bfafb2c9a117e17d977c1d218
```

This is a checked local result with trusted shared imports. It does not constitute a separate replay of the entire import closure.

