# Per-class Chebotarev from the prime cylinder

Private working folder. Keep it local. Nothing here is published or sent.

**One goal.** For a Galois field K/ℚ and every g ∈ Gal(K/ℚ), derive `ClassBound K g β` from a zero-free half-plane Re s > β′ for ζ_K. Then feed it to Theorem R, `margin_of_class_bounds` in `../margin-ladder-20261223/LadderReverse.lean`, to get `MarginGuard K J (· ≠ 1)`.

```
ClassBound K g β := ∃ C x₀, ∀ x ≥ x₀, |θ(frobCoeff g)(x) − x/|G|| ≤ C·x^β·log²x
```

## The cylinder map

Each step of the route is read off an object from the prime-cylinder paper: Hexagon 2612.02047v1, chapter 5, with the source in `ERH-Local/secondary-research/papers/prime-cylinder/ERH_Preprint_Audited.tex`. The route is not imported from the textbook proof.

| Step | Cylinder object (paper / Lean) | What it supplies | Status |
|---|---|---|---|
| 1. Class marks | Mark a_p = −(trace of Frob_p). Volumes P, N. Trace measure μ₁ (ch. 5) | The per-class weight is mass g p = 1/\|C(g)\| when Frob_p ∈ C(g) | Definitions exist |
| 2. Deuring reduction | Fixed slots of the regular action. `OrbitAnalyticTurn.fixed`, `layer`, `turn` (cylinder-channels, 4.37) | Reduce to H = ⟨g⟩ and E = K^H: the class sum becomes the degree-one prime reading of E divided by its degree | Untwisted form proved. Twisted form is open |
| 3. Spire projection | `SpireProjection.response_eq`: R_j(ρ^a) = 1_{a=j}. Twelve-class Gram MMᵀ/24 = diag(1/m_a) | Character orthogonality on the cyclic layer. This is the twisted Deuring identity `frobExpansion` (OpenAI `Primes/FrobExpansion.lean`, 4.35) | **Group side proved (4.37)**: `lean/SpireDeuring.lean` `spire_deuring`, from the spire clock of order `orderOf g` and fixed slots; only the 3 standard axioms. Still open: the arithmetic side (Frobenius at degree-one primes of E = K^⟨g⟩ equals σ⁻¹xσ on the fixed slots) |
| 4. Clock = Hecke characters over E | The spire clock of order \|H\|. Complex characters are needed in general (cyclic quintic) | The class sum becomes a finite combination of twisted cylinders | Yamaguchi `normConductorArtin*` (4.37) supplies the reciprocity data |
| 5. Cell Mellin | `PrimeCylinderMellin.lean`: ∫ over cell [log p, log 2p] = b·p^{−w}(1−2^{−w})/w | Each twisted cylinder becomes −L′/L(s, χ) | Proved for the trace measure |
| 6. Growth | `FieldPolynomial.growth`: ThetaEdges, GammaEdges, VerticalTransfer on `RayTheta.Pδ` | Polynomial bounds for L(s, χ) in vertical strips, hence log growth of L′/L | Analytic core ported to 4.37 in `lean/HeckeGrowth.lean` and `lean/GaloisCharacterZF.lean`. Both pass, with 17 axiom reports showing only the standard three (see `lean/PORT.md`). Still open: instantiation with Hecke data, and the real-place extension (Γ_ℝ(s+1)) |
| 7. Contour | `GreenGrid.Contour.Data`, `strictPrefix_main_term` | ‖prefix − x‖ ≤ C·x^t for each twisted prefix | Proved; pole split still to add |
| 8. Inversion | Spire projection run in reverse (step 3) | Twisted bounds become `ClassBound K g β` | Follows from 3 and 7 |
| 9. Margin | Theorem R | `MarginGuard K J (· ≠ 1)` for β′ < reverseCut J | Proved |

Smoothing the counts is not enough. Only log growth of L′/L (step 6) gives an error exponent close to β.

## Dottie and Gaussian figures (`figures/`)

These are rendered from the definitions in Nick's Lean code. The scripts are next to the PNGs.

- `dottie_spire.png` (`dottie_spire.py`): the period of the ordered map (P,Q) ↦ (e^{LQ}, e^{−LP}) from (1,1), over the atlas window x ∈ [−0.14, 0.14], y ∈ [0.505, 0.745].
  - It is a CPU float64 render at 701×601 with periods up to 256. 93% of pixels resolved.
  - Black pixels are unresolved. They are not escape certificates.
  - It is not the interval-checked 4K atlas.
- `dottie_height.png`:
  - Left: the centerline height (u/cos u)·e^{−u tan u}. It is stationary only at u = d = cos d, which gives the fold Im L = e^{−sin d} = 0.5098636055.
  - Right: the height rule T = 2πk / (p·½·log(1+(x/y)²)) with p = 320. The archived witness gives T ≈ 4.526119×10¹², inside the Lean enclosure (`dottieHeight_enclosure`).
- `gaussian_rings.png`:
  - Left: the geometry of `ArchivedDottieRing`, the annulus 15/1024 < |w − (33/64 + i(T − 1/512))| < 31/2048, and its mirror under w ↦ 1 − w̄.
  - Right: the boundary sign test `archivedMellin_im_le_on_disk`, demonstrated on β(s) = L(s, χ₋₄) near its first zero at 0.5 + 6.0209i. This is only a demonstration of the method. The archived Mellin itself is not evaluated at height T.
  - The ring results in Lean are conditional on the boundary model and tail premises (hsharp, htail).

## OpenAI marks and the tensor geometry

Using OpenAI's work is allowed. Here "tensor" means OpenAI's **arithmetic tensor geometry**: spectral prices, the four-point (non-tree) price, the crossing obstruction and the adelic product-formula comparison. We use it as a guide to how they overcame the pricing schemas, and aim to derive equivalent machinery from the prime cylinder.

Nick's existing map of this area:
- `ERH-Local/erh-wolfram-accepted-20261215/verification/liu-cylinder/TensorRoute.md`: how the cylinder proof spends the tensor lower bound (`matrix_obstruction` → `control_of_matrix`).
- `Geometry.md` in the same folder: what the geometry measures.

| Where | OpenAI item | Use | Tensor geometry? |
|---|---|---|---|
| `lean/HeckeGrowth.lean` | openai/math Γ-norm lemmas | Ported, credited | No |
| `lean/SpireDeuring.lean` | `frobExpansion`, `Primes.mass` | Comparison only, nothing imported | No |
| `../margin-ladder-20261223/LadderReverse.lean` | `Primes.mass`, `primeWeight`, `mass_one` | Imported definitions | Not yet traced |
| Project tensor route (`cylinder-channels/comparison/axis/...`) | Tensor/Diagonal (PatchCrossing, PatchFinish, PhaseA/B, HostSimulate, Final), Schanuel/Cube (Geodesic, Amplification), Price (ProductFormula, Descent), Comparison/Gain, Grid/Vandermonde | The final paper theorem rests on these | **Yes.** This is the part to re-derive |

Connection to step 3: the crossing tensor in TensorRoute §1 is built from the twelve-class dual rows u_a = m_a v_a/24. That is the same character orthogonality that `spire_deuring` proves on the clock. The cylinder already supplies the reader. What the tensor geometry adds is the **price**: a lower bound on how cheaply the crossing can be fitted.

## Status of the price chain, 24 December 2026

Full map: `PRICE-CHAIN-MAP.md`. Witness questions: `WITNESS-INTERFACE.md`. Bryant–Tupper dictionary: `DIVERSITY-NOTES.md`.

| Piece | Status |
|---|---|
| Tropical comparison principle (OpenAI `Tropical.Compatible.iterates`, the core of `of_prices` / `nonTree`) | **Re-proved clean-room** (24 December): `../cleanroom-tropical/CleanTropical.lean` Theorem C, from Fritz arXiv:2003.13835 with no access to OpenAI's file. The provenance review's verdict is clean-room (`../cleanroom-tropical/review/COMPARISON.md`). Derived as OpenAI's exact statement (`type_of%`) in `lean/CleanRoomBridge.lean`. The earlier adapted re-proof `lean/TropicalDuality.lean` stays as a record, not for independence claims |
| Tropical extension theorems (OpenAI `Compatible.extend`, `extend_image`, `le_of_amortized`, used by `Laws.stretch`, `extend_field`, `stretch_bound`) | **Re-proved clean-room**: Theorems E, I and Lemma A in the same file, each bridged with `type_of%`. Standard axioms; CI group `cleanroom-tropical` passed. Callers are OpenAI files, so the compiled chain is not rewired |
| Short-test order calculus (OpenAI `TensorPrice/Composition.lean`, `Duality.lean`, `Tensor.lean`, ~1,780 lines) | OpenAI. Arithmetic, classical in kind; a multi-day re-proof for Nick's `CylinderRelation.Tests` |
| Euclidean `plane` price (OpenAI `Cube.Geodesic.plane`), used by the downstream ERH route | OpenAI geometry. No classical replacement is known (Bryant–Tupper §7) |
| `Obstruction` (≡ `Core` ≡ `Separation`), via OpenAI `NoCrossing` | OpenAI. Our new sufficient test: `lean/TwoSided.lean` (two-sided tests F(a,c)·H(b,d), r conditions instead of N·r). The dense residual class is open |
| Price gap ⇒ `Obstruction` | Not available by unfolding: the quantifiers differ, and no converse to `cannot_buy` exists |

All new Lean files check with only `propext`, `Classical.choice` and `Quot.sound`.

## Credits

Built on Nick's prime-cylinder, Dottie and Super Zeta work. External sources used: Yamaguchi CFT, AxiomMath, lsernau grh-lean, TauCeti, OpenAI math, Alpöge.
