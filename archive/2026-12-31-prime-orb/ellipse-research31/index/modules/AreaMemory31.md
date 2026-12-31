# AreaMemory31

[Back to the index](../README.md)

Current source · `9f87feb5870c87ead325d796d16a3099ed7b9743716a305978687beb291e69eb`

12 source declarations · 11 axiom reports per check

## Producer checks

* [tools/area-memory/AreaMemory31.lean](../../tools/area-memory/AreaMemory31.lean) · latest for this path
  * [Log](../../tools/area-memory/Check1.log) · 0 warnings
  * Receipt SHA256 `5d22bbd25e68f656175b613687727dcc8a570a912d527b9094b4dbcd4dc0671f`
  * Object SHA256 `3f6004d7ba998a3513c2dc3bb05d38d134ecd5173e237f439351bcaea0f4ff3c`

## Direct imports

* [TiltRead31](TiltRead31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.rowTwo`

[line 9](../../tools/area-memory/AreaMemory31.lean#L9)

```lean
def rowTwo (b : Bool) (n : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal, invCoeff b z.1 * coeff b z.2 * (Real.log z.2)^2
```

### `E31.PairedArea.splitTwo`

[line 12](../../tools/area-memory/AreaMemory31.lean#L12) · printed

```lean
theorem splitTwo (θ : ℝ) (n : ℕ) :
    M θ n 2 = rowTwo false n - θ * rowTwo true n
```

### `E31.PairedArea.rowTwo_power`

[line 16](../../tools/area-memory/AreaMemory31.lean#L16) · printed

```lean
theorem rowTwo_power (b : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    rowTwo b (p^j) =
      ∑ i ∈ Finset.range (j+1), localInv b p i * coeff b (p^(j-i)) *
        (((j-i : ℕ) : ℝ) * Real.log p)^2
```

### `E31.PairedArea.rowTwo_back`

[line 29](../../tools/area-memory/AreaMemory31.lean#L29) · printed

```lean
theorem rowTwo_back (b : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    rowTwo b (p^(j+2)) =
      (2*(j:ℝ)+1) * Λ b (p^(j+2)) * Real.log p +
      2 * coeff b (p^(j+2)) * (Real.log p)^2
```

### `E31.PairedArea.rowTwo_23`

[line 41](../../tools/area-memory/AreaMemory31.lean#L41) · printed

```lean
theorem rowTwo_23 (b : Bool) (k : ℕ) :
    rowTwo b (23^(k+1)) = (2*(k:ℝ)+1)*(Real.log 23)^2
```

### `E31.PairedArea.second_23`

[line 53](../../tools/area-memory/AreaMemory31.lean#L53) · printed

```lean
theorem second_23 (θ : ℝ) (k : ℕ) :
    M θ (23^(k+1)) 2 = (1-θ)*(2*(k:ℝ)+1)*(Real.log 23)^2
```

### `E31.PairedArea.prime_lam`

[line 58](../../tools/area-memory/AreaMemory31.lean#L58) · printed

```lean
theorem prime_lam (b : Bool) {p : ℕ} (hp : p.Prime) :
    Λ b p = coeff b p * Real.log p
```

### `E31.PairedArea.sixth_rows`

[line 62](../../tools/area-memory/AreaMemory31.lean#L62) · printed

```lean
theorem sixth_rows {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    (∀ b, Λ b (p^6) = 2*Real.log p) ∧
    coeff false (p^6) = 1 + 3*coeff false p ∧
    coeff true (p^6) = 1 + coeff false p + 2*coeff true p
```

### `E31.PairedArea.sixth_first`

[line 82](../../tools/area-memory/AreaMemory31.lean#L82) · printed

```lean
theorem sixth_first (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M θ (p^6) 1 = 2*(1-θ)*Real.log p
```

### `E31.PairedArea.sixth_det`

[line 87](../../tools/area-memory/AreaMemory31.lean#L87) · printed

```lean
theorem sixth_det (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    det θ (p^6) = -(2*(1-θ)*Real.log p)^2
```

### `E31.PairedArea.sixth_second`

[line 93](../../tools/area-memory/AreaMemory31.lean#L93) · printed

```lean
theorem sixth_second (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M θ (p^6) 2 = 20*(1-θ)*(Real.log p)^2 +
      12 * Real.log p * ((1-θ)*I p + 2*T p)
```

### `E31.PairedArea.sixth_memory`

[line 102](../../tools/area-memory/AreaMemory31.lean#L102) · printed

```lean
theorem sixth_memory {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M (-1) (p^6) 2 = 40*(Real.log p)^2 +
      8*Real.log p * Real.sqrt (negArea (-1/2) p)
```
