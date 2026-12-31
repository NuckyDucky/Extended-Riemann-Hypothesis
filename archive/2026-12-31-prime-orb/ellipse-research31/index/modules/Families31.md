# Families31

[Back to the index](../README.md)

Current source · `330b412cc8ea76569c2a94e483f8480f73cff688ed2d8e8892867bb4db561fa0`

26 source declarations · 10 axiom reports per check

## Producer checks

* [double/Families31.lean](../../double/Families31.lean) · latest for this path
  * [Log](../../double/Families2.log) · 0 warnings
  * Receipt SHA256 `d27fe500ccd4d1b6cb565397d17f18f042c2833066a19eb56bdadb1abe13459e`
  * Object SHA256 `2bdbf5dc07a0caf7de7c0d08c9074375d33ef9cd857d7c755fa734ed695a912c`

## Direct imports

* [Double31](Double31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Double.mass_power_step`

[line 8](../../double/Families31.lean#L8) · printed

```lean
theorem mass_power_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < coeff false (p^(k+2)) ↔ 0 < coeff false (p^k)
```

### `E31.Double.mass_prime_square`

[line 20](../../double/Families31.lean#L20) · printed

```lean
theorem mass_prime_square {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    0 < coeff false (n*p^2) ↔ 0 < coeff false n
```

### `E31.Double.mass_square`

[line 30](../../double/Families31.lean#L30) · printed

```lean
theorem mass_square {n t : ℕ} (hn : n ≠ 0) (ht : t ≠ 0) :
    0 < coeff false (n*t^2) ↔ 0 < coeff false n
```

### `E31.Double.square_iff`

[line 40](../../double/Families31.lean#L40) · printed

```lean
theorem square_iff {t : ℕ} (ht : t ≠ 0) :
    (0 < reps A ↑(t^2 : ℕ) ∧ 0 < reps B ↑(t^2 : ℕ)) ↔ 1 ≤ turns t
```

### `E31.Double.square_family`

[line 48](../../double/Families31.lean#L48) · printed

```lean
theorem square_family {n t : ℕ} (hn : n ≠ 0) (ht : t ≠ 0) :
    (0 < reps A ↑(n*t^2 : ℕ) ∧ 0 < reps B ↑(n*t^2 : ℕ)) ↔
      0 < coeff false n ∧ (2 ≤ turns n ∨ 1 ≤ turns t)
```

### `E31.Double.positive_family`

[line 57](../../double/Families31.lean#L57) · printed

```lean
theorem positive_family {t : ℕ} (ht : t ≠ 0) :
    0 < reps A ↑(8388607*t^2 : ℕ) ∧ 0 < reps B ↑(8388607*t^2 : ℕ)
```

### `E31.Double.empty_family`

[line 69](../../double/Families31.lean#L69) · printed

```lean
theorem empty_family {t : ℕ} (ht : t ≠ 0) :
    reps A ↑(89*8388607*t^2 : ℕ) = 0 ∧ reps B ↑(89*8388607*t^2 : ℕ) = 0
```

### `E31.Double.seed`

[line 79](../../double/Families31.lean#L79) · printed

```lean
theorem seed {d p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : coeff true p = -1) (hu : coeff true q = -1)
    (hd : p*q ∣ 2^d-1) (hn : 0 < n) (he : d ∣ n) : 2 ≤ turns (2^n-1)
```

### `E31.Double.turn_three`

[line 86](../../double/Families31.lean#L86) · printed

```lean
theorem turn_three : coeff true 3 = -1
```

### `E31.Double.turn_31`

[line 104](../../double/Families31.lean#L104)

```lean
private theorem turn_31 : coeff true 31 = -1
```

### `E31.Double.turn_71`

[line 107](../../double/Families31.lean#L107)

```lean
private theorem turn_71 : coeff true 71 = -1
```

### `E31.Double.turn_73`

[line 110](../../double/Families31.lean#L110)

```lean
private theorem turn_73 : coeff true 73 = -1
```

### `E31.Double.turn_127`

[line 113](../../double/Families31.lean#L113)

```lean
private theorem turn_127 : coeff true 127 = -1
```

### `E31.Double.turn_151`

[line 116](../../double/Families31.lean#L116)

```lean
private theorem turn_151 : coeff true 151 = -1
```

### `E31.Double.turn_233`

[line 119](../../double/Families31.lean#L119)

```lean
private theorem turn_233 : coeff true 233 = -1
```

### `E31.Double.turn_239`

[line 122](../../double/Families31.lean#L122)

```lean
private theorem turn_239 : coeff true 239 = -1
```

### `E31.Double.turn_257`

[line 125](../../double/Families31.lean#L125)

```lean
private theorem turn_257 : coeff true 257 = -1
```

### `E31.Double.turn_439`

[line 128](../../double/Families31.lean#L128)

```lean
private theorem turn_439 : coeff true 439 = -1
```

### `E31.Double.turn_601`

[line 131](../../double/Families31.lean#L131)

```lean
private theorem turn_601 : coeff true 601 = -1
```

### `E31.Double.turn_683`

[line 134](../../double/Families31.lean#L134)

```lean
private theorem turn_683 : coeff true 683 = -1
```

### `E31.Double.turn_1777`

[line 137](../../double/Families31.lean#L137)

```lean
private theorem turn_1777 : coeff true 1777 = -1
```

### `E31.Double.turn_2833`

[line 140](../../double/Families31.lean#L140)

```lean
private theorem turn_2833 : coeff true 2833 = -1
```

### `E31.Double.turn_6361`

[line 143](../../double/Families31.lean#L143)

```lean
private theorem turn_6361 : coeff true 6361 = -1
```

### `E31.Double.turn_8191`

[line 146](../../double/Families31.lean#L146)

```lean
private theorem turn_8191 : coeff true 8191 = -1
```

### `E31.Double.turn_9719`

[line 149](../../double/Families31.lean#L149)

```lean
private theorem turn_9719 : coeff true 9719 = -1
```

### `E31.Double.extra`

[line 152](../../double/Families31.lean#L152) · printed

```lean
theorem extra {n : ℕ} (hn : 0 < n) (hd : 6 ∣ n ∨ 10 ∣ n ∨ 14 ∣ n ∨ 15 ∣ n ∨ 16 ∣ n ∨ 22 ∣ n ∨ 25 ∣ n ∨ 26 ∣ n ∨ 35 ∣ n ∨ 58 ∣ n ∨ 63 ∣ n ∨ 65 ∣ n ∨ 74 ∣ n ∨ 86 ∣ n ∨ 91 ∣ n ∨ 106 ∣ n ∨ 117 ∣ n ∨ 118 ∣ n ∨ 119 ∣ n ∨ 145 ∣ n ∨ 146 ∣ n) :
    4*|coeff true (2^n-1)| ≤ coeff false (2^n-1) ∧
    (0 < reps A ↑(2^n-1 : ℕ) ↔ 0 < reps B ↑(2^n-1 : ℕ))
```
