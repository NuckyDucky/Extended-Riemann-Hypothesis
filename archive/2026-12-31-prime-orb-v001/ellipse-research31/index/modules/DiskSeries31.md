# DiskSeries31

[Back to the index](../README.md)

Current source · `0f327b50d3c917ead5c86c19ab18ac274e68d67f4ed776da47702e56ae48e96f`

10 source declarations · 7 axiom reports per check

## Producer checks

* [review-session/growing/mean/DiskSeries31.lean](../../review-session/growing/mean/DiskSeries31.lean) · latest for this path
  * [Log](../../review-session/growing/mean/Check1.log) · 0 warnings
  * Receipt SHA256 `7c50c0a32de3e2f174d404751eb858de72533c36751ff37515ed754f105ebd65`
  * Object SHA256 `c06d7105b81f51985149c683815a19447d84a410cc701d503eb5c90d4ef2a5bc`

## Direct imports

* `UnitGrid31`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.amplitude`

[line 8](../../review-session/growing/mean/DiskSeries31.lean#L8)

```lean
def amplitude (j : ℕ) := mode j 0
```

### `SuperZeta.UnitGrid31.rest`

[line 9](../../review-session/growing/mean/DiskSeries31.lean#L9)

```lean
def rest (r k : ℕ) := MellinRootPeeling.residual r k
```

### `SuperZeta.UnitGrid31.G`

[line 10](../../review-session/growing/mean/DiskSeries31.lean#L10)

```lean
def G (r : ℕ) (q : ℂ) : ℂ :=
  (∑ j ∈ Finset.range r, amplitude j / (1-q*node 1 j)) + ∑' k, rest r k * q^k
```

### `SuperZeta.UnitGrid31.amplitude_root`

[line 13](../../review-session/growing/mean/DiskSeries31.lean#L13) · printed

```lean
theorem amplitude_root (j : ℕ) : amplitude j ^ (-2:ℤ) = upper j
```

### `SuperZeta.UnitGrid31.grid_amplitude`

[line 20](../../review-session/growing/mean/DiskSeries31.lean#L20) · printed

```lean
theorem grid_amplitude (j k : ℕ) : mode j k = amplitude j * node 1 j ^ k
```

### `SuperZeta.UnitGrid31.rest_bound`

[line 23](../../review-session/growing/mean/DiskSeries31.lean#L23) · printed

```lean
theorem rest_bound (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ‖rest r k‖ ≤ 2*‖amplitude r‖*‖node 1 r‖^k
```

### `SuperZeta.UnitGrid31.rest_summable`

[line 33](../../review-session/growing/mean/DiskSeries31.lean#L33) · printed

```lean
theorem rest_summable (r : ℕ) {ρ : ℝ} (hp : 0 ≤ ρ) (hs : ρ * ‖node 1 r‖ < 1) :
    Summable (fun k : ℕ => ‖rest r k‖ * ρ^k)
```

### `SuperZeta.UnitGrid31.rest_absolute`

[line 42](../../review-session/growing/mean/DiskSeries31.lean#L42) · printed

```lean
theorem rest_absolute (r : ℕ) {q : ℂ} (hs : ‖q‖ * ‖node 1 r‖ < 1) :
    Summable (fun k : ℕ => ‖rest r k * q^k‖)
```

### `SuperZeta.UnitGrid31.G_step`

[line 46](../../review-session/growing/mean/DiskSeries31.lean#L46) · printed

```lean
theorem G_step (r : ℕ) {q : ℂ} (hs : ‖q‖ * ‖node 1 r‖ < 1) :
    G (r+1) q = G r q
```

### `SuperZeta.UnitGrid31.G_origin`

[line 60](../../review-session/growing/mean/DiskSeries31.lean#L60) · printed

```lean
theorem G_origin (q : ℂ) : G 0 q = ∑' k : ℕ, data k * q^k
```
