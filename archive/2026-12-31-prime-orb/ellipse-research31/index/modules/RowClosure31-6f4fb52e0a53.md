# RowClosure31

[Back to the index](../README.md)

Archived source revision · `6f4fb52e0a53f269c128dbb20f61ba39db38de9fa29e50bdc9db190192cd2760`

14 source declarations · 11 axiom reports per check

## Producer checks

* Original path `tools/area-closure/RowClosure31.lean` · archived bytes at `C:\Users\nucky\ERH-Local\work\lean-research-engine\.data\projects\source\6f\6f4fb52e0a53f269c128dbb20f61ba39db38de9fa29e50bdc9db190192cd2760` · archived version
  * [Log](../../tools/area-closure/Check1.log) · 0 warnings
  * Receipt SHA256 `2de128181affb1a720dfbec7e1049a1ad9dba8a0e1e6bc0cf78cc6380453f890`
  * Object SHA256 `bc1c3b13b1964091ffb2a9160dc2e9aa58cd360445f70ab75e3bcd024552596e`

## Direct imports

* [TiltRead31](TiltRead31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.row`

line 8

```lean
def row (n : ℕ) : ℝ × ℝ := (Λ false n, Λ true n)
```

### `E31.PairedArea.diagRow`

line 9

```lean
def diagRow (z : ℝ × ℝ) := (z.1,z.1)
```

### `E31.PairedArea.traceRow`

line 10

```lean
def traceRow (L : ℝ) (g : G) : ℝ × ℝ := ((1+(parity g:ℝ))*L,-(paint g:ℝ)*L)
```

### `E31.PairedArea.trace_step`

line 12 · printed

```lean
theorem trace_step (g : G) (k : ℕ) (L : ℝ) :
    traceRow L (baseAt g (k*3)) = diagRow (traceRow L (baseAt g k)) ∧
    (traceRow L (baseAt g (k*2)) = traceRow L (baseAt g k) ∨
      (traceRow L (baseAt g k) = diagRow (traceRow L (baseAt g k)) ∧
       traceRow L (baseAt g (k*2)) = diagRow (traceRow L (baseAt g (k*2)))))
```

### `E31.PairedArea.row_regular`

line 29 · printed

```lean
theorem row_regular {p : ℕ} {g : G} (hp : p.Prime) (hg : Rule (p:ℤ) g)
    {j : ℕ} (hj : 0 < j) :
    row (p^j) = traceRow (Real.log p) (baseAt g j)
```

### `E31.PairedArea.row_bad`

line 36 · printed

```lean
theorem row_bad {j : ℕ} (hj : 0 < j) :
    row (23^j) = (Real.log 23,Real.log 23)
```

### `E31.PairedArea.row_composite`

line 42 · printed

```lean
theorem row_composite {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    {j : ℕ} (hj : 0 < j) : row ((a*b)^j) = (0,0)
```

### `E31.PairedArea.row_step`

line 51 · printed

```lean
theorem row_step (n : ℕ) :
    row (n^3) = diagRow (row n) ∧
    (row (n^2) = row n ∨
      (row n = diagRow (row n) ∧ row (n^2) = diagRow (row (n^2))))
```

### `E31.PairedArea.cube_mass`

line 73 · printed

```lean
theorem cube_mass (n : ℕ) : Λ false (n^3) = Λ false n
```

### `E31.PairedArea.cube_signed`

line 74 · printed

```lean
theorem cube_signed (n : ℕ) : Λ true (n^3) = Λ false n
```

### `E31.PairedArea.cube_delta`

line 76 · printed

```lean
theorem cube_delta (θ : ℝ) (n : ℕ) : delta θ (n^3) = (1-θ)*Λ false n
```

### `E31.PairedArea.row_perm`

line 80 · printed

```lean
theorem row_perm (n : ℕ) :
    (row n = row (n^2) ∧ row (n^6) = row (n^3)) ∨
    (row n = row (n^3) ∧ row (n^6) = row (n^2))
```

### `E31.PairedArea.row_multiset`

line 91 · printed

```lean
theorem row_multiset (n : ℕ) :
    ({row n,row (n^6)} : Multiset (ℝ × ℝ)) = {row (n^2),row (n^3)}
```

### `E31.PairedArea.all_tests`

line 98 · printed

```lean
theorem all_tests {α : Type*} [AddCommSemigroup α] (f : ℝ → ℝ → α) (n : ℕ) :
    f (Λ false n) (Λ true n) + f (Λ false (n^6)) (Λ true (n^6)) =
    f (Λ false (n^2)) (Λ true (n^2)) + f (Λ false (n^3)) (Λ true (n^3))
```
