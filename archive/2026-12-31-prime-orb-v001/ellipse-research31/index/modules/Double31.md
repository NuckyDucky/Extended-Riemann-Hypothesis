# Double31

[Back to the index](../README.md)

Current source · `84789a617a572ce16c5e6933e1d0a3ca85496ae31ca7c26c23b09dee1b496939`

20 source declarations · 18 axiom reports per check

## Producer checks

* [double/Double31.lean](../../double/Double31.lean) · latest for this path
  * [Log](../../double/Check2.log) · 0 warnings
  * Receipt SHA256 `5613e95a0520aee720379bffb1cdba6509aaa2db22d5a676b0701ca8509dd50f`
  * Object SHA256 `a335a34db2781209dd61f09c1e9f0f4db9f39f018e4c6f3ab47cfe846ca92b35`

## Direct imports

* [Pair31](Pair31.md)
* `Mathlib.Data.Nat.Factorization.Induction`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Double.turns`

[line 10](../../double/Double31.lean#L10)

```lean
def turns (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => if coeff true p = -1 then k else 0)
```

### `E31.Double.turns_mul`

[line 13](../../double/Double31.lean#L13) · printed

```lean
theorem turns_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    turns (m*n) = turns m + turns n
```

### `E31.Double.turns_power`

[line 21](../../double/Double31.lean#L21) · printed

```lean
theorem turns_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    turns (p^k) = if coeff true p = -1 then k else 0
```

### `E31.Double.turns_prime`

[line 26](../../double/Double31.lean#L26) · printed

```lean
theorem turns_prime {p : ℕ} (hp : p.Prime) (ht : coeff true p = -1) : turns p = 1
```

### `E31.Double.turns_mono`

[line 29](../../double/Double31.lean#L29) · printed

```lean
theorem turns_mono {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : turns a ≤ turns b
```

### `E31.Double.Channel`

[line 34](../../double/Double31.lean#L34)

```lean
def Channel (t : ℕ) (a m : ℝ) : Prop :=
  (t = 0 ∧ a = m) ∨ (t = 1 ∧ 2*a = -m) ∨ (2 ≤ t ∧ 4*|a| ≤ m)
```

### `E31.Double.mass_nonneg`

[line 37](../../double/Double31.lean#L37) · printed

```lean
theorem mass_nonneg (n : ℕ) : 0 ≤ coeff false n
```

### `E31.Double.abs_le_mass`

[line 44](../../double/Double31.lean#L44) · printed

```lean
theorem abs_le_mass {n : ℕ} : |coeff true n| ≤ coeff false n
```

### `E31.Double.turn_channel`

[line 53](../../double/Double31.lean#L53) · printed

```lean
theorem turn_channel (k : ℕ) : Channel k (wheel k) ((k:ℝ)+1)
```

### `E31.Double.prime_channel`

[line 64](../../double/Double31.lean#L64) · printed

```lean
theorem prime_channel {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Channel (turns (p^k)) (coeff true (p^k)) (coeff false (p^k))
```

### `E31.Double.channel_mul`

[line 79](../../double/Double31.lean#L79) · printed

```lean
theorem channel_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : x.Coprime y)
    (h₁ : Channel (turns x) (coeff true x) (coeff false x))
    (h₂ : Channel (turns y) (coeff true y) (coeff false y)) :
    Channel (turns (x*y)) (coeff true (x*y)) (coeff false (x*y))
```

### `E31.Double.classify`

[line 120](../../double/Double31.lean#L120) · printed

```lean
theorem classify (n : ℕ) : Channel (turns n) (coeff true n) (coeff false n)
```

### `E31.Double.quarter`

[line 126](../../double/Double31.lean#L126) · printed

```lean
theorem quarter {n : ℕ} (h : 2 ≤ turns n) : 4*|coeff true n| ≤ coeff false n
```

### `E31.Double.both_iff`

[line 132](../../double/Double31.lean#L132) · printed

```lean
theorem both_iff {n : ℕ} (hn : n ≠ 0) :
    (0 < reps A n ∧ 0 < reps B n) ↔ (0 < coeff false n ∧ 2 ≤ turns n)
```

### `E31.Double.simultaneous`

[line 152](../../double/Double31.lean#L152) · printed

```lean
theorem simultaneous {n : ℕ} (hn : n ≠ 0) (ht : 2 ≤ turns n) :
    0 < reps A n ↔ 0 < reps B n
```

### `E31.Double.two_turn_divisors`

[line 160](../../double/Double31.lean#L160) · printed

```lean
theorem two_turn_divisors {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : coeff true p = -1) (hu : coeff true q = -1) (hn : n ≠ 0) (hd : p*q ∣ n) :
    2 ≤ turns n
```

### `E31.Double.two_fixed`

[line 166](../../double/Double31.lean#L166) · printed

```lean
theorem two_fixed {n : ℕ} (hn : n ≠ 0) (hd : 47*178481 ∣ n) :
    4*|coeff true n| ≤ coeff false n ∧ (0 < reps A n ↔ 0 < reps B n)
```

### `E31.Double.mersenne`

[line 174](../../double/Double31.lean#L174) · printed

```lean
theorem mersenne {n : ℕ} (hn : 0 < n) (hd : 23 ∣ n) :
    4*|coeff true (2^n-1)| ≤ coeff false (2^n-1) ∧
    (0 < reps A ↑(2^n-1 : ℕ) ↔ 0 < reps B ↑(2^n-1 : ℕ))
```

### `E31.Double.only_A`

[line 182](../../double/Double31.lean#L182) · printed

```lean
theorem only_A {n : ℕ} (hn : n ≠ 0) :
    (0 < reps A n ∧ reps B n = 0) ↔ (0 < coeff false n ∧ turns n = 0)
```

### `E31.Double.only_B`

[line 206](../../double/Double31.lean#L206) · printed

```lean
theorem only_B {n : ℕ} (hn : n ≠ 0) :
    (0 < reps B n ∧ reps A n = 0) ↔ (0 < coeff false n ∧ turns n = 1)
```
