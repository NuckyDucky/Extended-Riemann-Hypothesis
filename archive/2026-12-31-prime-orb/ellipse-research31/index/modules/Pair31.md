# Pair31

[Back to the index](../README.md)

Current source · `71ff3028690c48a5b3cdc56ac46712c23fd92d61daeea29465505fb9e2cd9e09`

8 source declarations · 8 axiom reports per check

## Producer checks

* [mass/pair/Pair31.lean](../../mass/pair/Pair31.lean) · latest for this path
  * [Log](../../mass/pair/Check1.log) · 0 warnings
  * Receipt SHA256 `447cd489cf855624aaac7adda43ec02a78fd85f9ea2fb47f88d2b8e3bcc2f00f`
  * Object SHA256 `325aba119bb366b308ab4a666222d3496b05ecaac29599fa72f33af6828d5be7`

## Direct imports

* [Mass31](Mass31.md)
* `Mathlib.Tactic.NormNum.Prime`
* `Mathlib.Tactic.Linarith`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Pair.turn`

[line 10](../../mass/pair/Pair31.lean#L10) · printed

```lean
theorem turn {p : ℕ} (hp : p.Prime) (h : 23 < p) {x y : ℤ}
    (hb : B (x,y) = p) : coeff true p = -1 ∧ coeff false p = 2
```

### `E31.Pair.counts`

[line 23](../../mass/pair/Pair31.lean#L23) · printed

```lean
theorem counts {n : ℕ} (hn : n ≠ 0) :
    (reps A n : ℝ) = (2*coeff false n + 4*coeff true n)/3 ∧
    (reps B n : ℝ) = (2*coeff false n - 2*coeff true n)/3
```

### `E31.Pair.two_turns`

[line 31](../../mass/pair/Pair31.lean#L31) · printed

```lean
theorem two_turns {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hp' : 23 < p) (hq' : 23 < q) {x y u v : ℤ} (hpB : B (x,y) = p) (hqB : B (u,v) = q) :
    coeff true (p*q) = 1 ∧ coeff false (p*q) = 4 ∧
    reps A ↑(p*q : ℕ) = 4 ∧ reps B ↑(p*q : ℕ) = 2
```

### `E31.Pair.mass_zero`

[line 48](../../mass/pair/Pair31.lean#L48) · printed

```lean
theorem mass_zero {n : ℕ} (hn : n ≠ 0) (he : coeff false n = 0) :
    coeff true n = 0 ∧ reps A n = 0 ∧ reps B n = 0
```

### `E31.Pair.at_89`

[line 59](../../mass/pair/Pair31.lean#L59) · printed

```lean
theorem at_89 : coeff false 89 = 0
```

### `E31.Pair.at_11`

[line 64](../../mass/pair/Pair31.lean#L64) · printed

```lean
theorem at_11 :
    coeff true (2^11-1) = 0 ∧ coeff false (2^11-1) = 0 ∧
    reps A ↑(2^11-1 : ℕ) = 0 ∧ reps B ↑(2^11-1 : ℕ) = 0
```

### `E31.Pair.prime_178481`

[line 72](../../mass/pair/Pair31.lean#L72) · printed

```lean
theorem prime_178481 : Nat.Prime 178481
```

### `E31.Pair.at_23`

[line 74](../../mass/pair/Pair31.lean#L74) · printed

```lean
theorem at_23 :
    coeff true (2^23-1) = 1 ∧ coeff false (2^23-1) = 4 ∧
    reps A ↑(2^23-1 : ℕ) = 4 ∧ reps B ↑(2^23-1 : ℕ) = 2
```
