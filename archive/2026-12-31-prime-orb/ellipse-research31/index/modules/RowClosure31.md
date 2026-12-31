# RowClosure31

[Back to the index](../README.md)

Current source · `5f88e380d54a8c74dff3776cc26ebc973e79ff085f644276425ff345a4d24239`

25 source declarations · 20 axiom reports per check

## Producer checks

* [tools/area-closure/RowClosure31.lean](../../tools/area-closure/RowClosure31.lean) · latest for this path
  * [Log](../../tools/area-closure/Check3.log) · 0 warnings
  * Receipt SHA256 `bcc4ef82a7b43c8b4a7e7c4ecc92d9f05494fb4a892a5f714aa14df5e6c8bae1`
  * Object SHA256 `ffb545bd9e4b2a4c2809c9719bfb11a47db443aeef84c81b713d41d11773f68d`

## Direct imports

* [TiltRead31](TiltRead31.md)
* `Mathlib.Data.Nat.GCD.Prime`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.row`

[line 9](../../tools/area-closure/RowClosure31.lean#L9)

```lean
def row (n : ℕ) : ℝ × ℝ := (Λ false n, Λ true n)
```

### `E31.PairedArea.diagRow`

[line 10](../../tools/area-closure/RowClosure31.lean#L10)

```lean
def diagRow (z : ℝ × ℝ) := (z.1,z.1)
```

### `E31.PairedArea.traceRow`

[line 11](../../tools/area-closure/RowClosure31.lean#L11)

```lean
def traceRow (L : ℝ) (g : G) : ℝ × ℝ := ((1+(parity g:ℝ))*L,-(paint g:ℝ)*L)
```

### `E31.PairedArea.trace_step`

[line 13](../../tools/area-closure/RowClosure31.lean#L13) · printed

```lean
theorem trace_step (g : G) (k : ℕ) (L : ℝ) :
    traceRow L (baseAt g (k*3)) = diagRow (traceRow L (baseAt g k)) ∧
    (traceRow L (baseAt g (k*2)) = traceRow L (baseAt g k) ∨
      (traceRow L (baseAt g k) = diagRow (traceRow L (baseAt g k)) ∧
       traceRow L (baseAt g (k*2)) = diagRow (traceRow L (baseAt g (k*2)))))
```

### `E31.PairedArea.row_regular`

[line 30](../../tools/area-closure/RowClosure31.lean#L30) · printed

```lean
theorem row_regular {p : ℕ} {g : G} (hp : p.Prime) (hg : Rule (p:ℤ) g)
    {j : ℕ} (hj : 0 < j) :
    row (p^j) = traceRow (Real.log p) (baseAt g j)
```

### `E31.PairedArea.row_bad`

[line 37](../../tools/area-closure/RowClosure31.lean#L37) · printed

```lean
theorem row_bad {j : ℕ} (hj : 0 < j) :
    row (23^j) = (Real.log 23,Real.log 23)
```

### `E31.PairedArea.row_composite`

[line 43](../../tools/area-closure/RowClosure31.lean#L43) · printed

```lean
theorem row_composite {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    {j : ℕ} (hj : 0 < j) : row ((a*b)^j) = (0,0)
```

### `E31.PairedArea.row_step`

[line 52](../../tools/area-closure/RowClosure31.lean#L52) · printed

```lean
theorem row_step (n : ℕ) :
    row (n^3) = diagRow (row n) ∧
    (row (n^2) = row n ∨
      (row n = diagRow (row n) ∧ row (n^2) = diagRow (row (n^2))))
```

### `E31.PairedArea.cube_mass`

[line 74](../../tools/area-closure/RowClosure31.lean#L74) · printed

```lean
theorem cube_mass (n : ℕ) : Λ false (n^3) = Λ false n
```

### `E31.PairedArea.cube_signed`

[line 75](../../tools/area-closure/RowClosure31.lean#L75) · printed

```lean
theorem cube_signed (n : ℕ) : Λ true (n^3) = Λ false n
```

### `E31.PairedArea.cube_delta`

[line 77](../../tools/area-closure/RowClosure31.lean#L77) · printed

```lean
theorem cube_delta (θ : ℝ) (n : ℕ) : delta θ (n^3) = (1-θ)*Λ false n
```

### `E31.PairedArea.row_perm`

[line 81](../../tools/area-closure/RowClosure31.lean#L81) · printed

```lean
theorem row_perm (n : ℕ) :
    (row n = row (n^2) ∧ row (n^6) = row (n^3)) ∨
    (row n = row (n^3) ∧ row (n^6) = row (n^2))
```

### `E31.PairedArea.row_multiset`

[line 92](../../tools/area-closure/RowClosure31.lean#L92) · printed

```lean
theorem row_multiset (n : ℕ) :
    ({row n,row (n^6)} : Multiset (ℝ × ℝ)) = {row (n^2),row (n^3)}
```

### `E31.PairedArea.all_tests`

[line 99](../../tools/area-closure/RowClosure31.lean#L99) · printed

```lean
theorem all_tests {α : Type*} [AddCommSemigroup α] (f : ℝ → ℝ → α) (n : ℕ) :
    f (Λ false n) (Λ true n) + f (Λ false (n^6)) (Λ true (n^6)) =
    f (Λ false (n^2)) (Λ true (n^2)) + f (Λ false (n^3)) (Λ true (n^3))
```

### `E31.PairedArea.row_switch`

[line 108](../../tools/area-closure/RowClosure31.lean#L108) · printed

```lean
theorem row_switch (n : ℕ) :
    ∃ q : ℕ, (q = 2 ∨ q = 3) ∧
      ∀ j k : ℕ, 0 < j → 0 < k → (q ∣ j ↔ q ∣ k) → row (n^j) = row (n^k)
```

### `E31.PairedArea.row_gcd_six`

[line 134](../../tools/area-closure/RowClosure31.lean#L134) · printed

```lean
theorem row_gcd_six (n : ℕ) {k : ℕ} (hk : 0 < k) :
    row (n^k) = row (n^(k.gcd 6))
```

### `E31.PairedArea.row_lattice`

[line 140](../../tools/area-closure/RowClosure31.lean#L140) · printed

```lean
theorem row_lattice (n : ℕ) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    ({row (n^j),row (n^k)} : Multiset (ℝ × ℝ)) =
      {row (n^(j.gcd k)),row (n^(j.lcm k))}
```

### `E31.PairedArea.U3`

[line 152](../../tools/area-closure/RowClosure31.lean#L152)

```lean
def U3 (f : ℕ → ℝ) (n : ℕ) := f (n^3)
```

### `E31.PairedArea.combination`

[line 153](../../tools/area-closure/RowClosure31.lean#L153)

```lean
def combination (a b : ℝ) (n : ℕ) := a*Λ false n + b*Λ true n
```

### `E31.PairedArea.U3_combination`

[line 155](../../tools/area-closure/RowClosure31.lean#L155) · printed

```lean
theorem U3_combination (a b : ℝ) : U3 (combination a b) = fun n => (a+b)*Λ false n
```

### `E31.PairedArea.U3_projection`

[line 159](../../tools/area-closure/RowClosure31.lean#L159) · printed

```lean
theorem U3_projection (a b : ℝ) : U3 (U3 (combination a b)) = U3 (combination a b)
```

### `E31.PairedArea.U3_kernel`

[line 164](../../tools/area-closure/RowClosure31.lean#L164) · printed

```lean
theorem U3_kernel (a b : ℝ) :
    U3 (combination a b) = 0 ↔ ∃ t : ℝ, combination a b = fun n => t*delta 1 n
```

### `E31.PairedArea.det_sum`

[line 183](../../tools/area-closure/RowClosure31.lean#L183) · printed

```lean
theorem det_sum (θ : ℝ) (n : ℕ) :
    det θ n + det θ (n^6) = det θ (n^2) + det θ (n^3)
```

### `E31.PairedArea.energy_sum`

[line 188](../../tools/area-closure/RowClosure31.lean#L188) · printed

```lean
theorem energy_sum (θ : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    f (negArea θ n) + f (negArea θ (n^6)) =
    f (negArea θ (n^2)) + f (negArea θ (n^3))
```

### `E31.PairedArea.root_power_sum`

[line 194](../../tools/area-closure/RowClosure31.lean#L194) · printed

```lean
theorem root_power_sum (θ : ℝ) (k n : ℕ) :
    (Real.sqrt (negArea θ n))^k + (Real.sqrt (negArea θ (n^6)))^k =
    (Real.sqrt (negArea θ (n^2)))^k + (Real.sqrt (negArea θ (n^3)))^k
```
