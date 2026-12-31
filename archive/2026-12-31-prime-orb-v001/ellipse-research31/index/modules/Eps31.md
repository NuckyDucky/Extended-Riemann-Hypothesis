# Eps31

[Back to the index](../README.md)

Current source · `1ded19eb28940d5d3c82764e041574b19aef36ab154c217909dc955fe979d0f1`

19 source declarations · 11 axiom reports per check

## Producer checks

* [eps/Eps31.lean](../../eps/Eps31.lean) · latest for this path
  * [Log](../../eps/Check3.log) · 0 warnings
  * Receipt SHA256 `2bb3fd5eff999b57054b43a115fbd8346eb019c15613c208f898410e404d4e70`
  * Object SHA256 `eccccbe5468a3836336509564b623a0fef4e94aa3cea56eb86b0448758bd59fe`

## Direct imports

* `Mathlib.NumberTheory.ArithmeticFunction.Defs`
* `Mathlib.NumberTheory.LegendreSymbol.Basic`
* `Mathlib.Algebra.BigOperators.Intervals`
* `Mathlib.Basic.Real.Basic`
* `Mathlib.Tactic.IntervalCases`
* `Mathlib.Tactic.NormNum`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Eps.prime23`

[line 13](../../eps/Eps31.lean#L13)

```lean
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
```

### `E31.Eps.table`

[line 15](../../eps/Eps31.lean#L15)

```lean
def table : ℕ → ℤ
  | 1 | 21 => 1
  | 2 | 20 => 2
  | 3 | 5 | 7 | 11 | 15 | 17 | 19 => 3
  | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 => 4
  | 9 | 13 => 5
  | _ => 0
```

### `E31.Eps.pref`

[line 23](../../eps/Eps31.lean#L23)

```lean
def pref (n : ℕ) : ℤ := table (n % 23)
```

### `E31.Eps.diff`

[line 24](../../eps/Eps31.lean#L24)

```lean
def diff (n : ℕ) : ℤ := pref n - pref (n-1)
```

### `E31.Eps.epsilon`

[line 25](../../eps/Eps31.lean#L25)

```lean
def epsilon : ArithmeticFunction ℝ := ⟨fun n => (diff n : ℝ), by simp [diff]⟩
```

### `E31.Eps.cert`

[line 27](../../eps/Eps31.lean#L27)

```lean
private theorem cert : ∀ i : Fin 23,
    table i ≤ 5 ∧ -1 ≤ diff (i.val+1) ∧ diff (i.val+1) ≤ 1 ∧
    (diff (i.val+1) : ZMod 23) = ((i.val : ZMod 23)+1) ^ (23 / 2 : ℕ)
```

### `E31.Eps.pref_le`

[line 32](../../eps/Eps31.lean#L32) · printed

```lean
theorem pref_le (n : ℕ) : pref n ≤ 5
```

### `E31.Eps.diff_legendre`

[line 34](../../eps/Eps31.lean#L34) · printed

```lean
theorem diff_legendre (n : ℕ) : diff n = legendreSym 23 n
```

### `E31.Eps.epsilon_eq`

[line 54](../../eps/Eps31.lean#L54) · printed

```lean
theorem epsilon_eq (n : ℕ) : epsilon n = (legendreSym 23 n : ℝ)
```

### `E31.Eps.epsilon_mul`

[line 58](../../eps/Eps31.lean#L58) · printed

```lean
theorem epsilon_mul (n m : ℕ) : epsilon (n*m) = epsilon n * epsilon m
```

### `E31.Eps.harmonic`

[line 61](../../eps/Eps31.lean#L61)

```lean
def harmonic (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, epsilon n / (n : ℝ)
```

### `E31.Eps.step`

[line 63](../../eps/Eps31.lean#L63) · printed

```lean
theorem step (N : ℕ) : harmonic (N+1) = harmonic N +
    ((pref (N+1) : ℝ) - pref N) / ((N : ℝ)+1)
```

### `E31.Eps.small`

[line 70](../../eps/Eps31.lean#L70) · printed

```lean
theorem small : harmonic 9 = 5401 / 2520 ∧ ∀ n ≤ 9, harmonic n ≤ 5401 / 2520
```

### `E31.Eps.envelope`

[line 114](../../eps/Eps31.lean#L114)

```lean
def envelope (n : ℕ) : ℝ := harmonic n + (5 - (pref n : ℝ))/((n : ℝ)+1)
```

### `E31.Eps.envelope_anti`

[line 116](../../eps/Eps31.lean#L116) · printed

```lean
theorem envelope_anti : Antitone envelope
```

### `E31.Eps.harmonic_le_envelope`

[line 127](../../eps/Eps31.lean#L127) · printed

```lean
theorem harmonic_le_envelope {m n : ℕ} (h : m ≤ n) : harmonic n ≤ envelope m
```

### `E31.Eps.strengthened`

[line 132](../../eps/Eps31.lean#L132) · printed

```lean
theorem strengthened {n : ℕ} (hn : 9 ≤ n) :
    harmonic n + (5 - (pref n : ℝ))/((n : ℝ)+1) ≤ 5401 / 2520
```

### `E31.Eps.tail_bound`

[line 139](../../eps/Eps31.lean#L139) · printed

```lean
theorem tail_bound {n : ℕ} (hn : 23 ≤ n) : harmonic n ≤ 31758589 / 15519504
```

### `E31.Eps.bound`

[line 202](../../eps/Eps31.lean#L202) · printed

```lean
theorem bound (n : ℕ) : (∑ k ∈ Icc 1 n, epsilon k / (k : ℝ)) ≤ 5401 / 2520
```
