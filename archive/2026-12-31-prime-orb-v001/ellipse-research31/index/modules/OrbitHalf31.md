# OrbitHalf31

[Back to the index](../README.md)

Current source · `13de8415937523e4ded33cacb20869e694f3c9d9b055fe75ebee10851f48669b`

15 source declarations · 3 axiom reports per check

## Producer checks

* [rows/orbit/half/OrbitHalf31.lean](../../rows/orbit/half/OrbitHalf31.lean) · latest for this path
  * [Log](../../rows/orbit/half/Check1.log) · 0 warnings
  * Receipt SHA256 `b25af567b44d0e36dc97f0c652caef874267a39201d39ad10f3a9c6417f3d8a4`
  * Object SHA256 `933740dae95896ddd08d5bf9da0f1bb4e8129779bc04fa400aae5937660a812a`

## Direct imports

* [Orbit31](Orbit31.md)
* `Mathlib.Algebra.BigOperators.Intervals`
* `Mathlib.Algebra.Order.BigOperators.Group.Finset`
* `Mathlib.Order.Interval.Finset.Nat`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Orbit.paired_lift`

[line 10](../../rows/orbit/half/OrbitHalf31.lean#L10)

```lean
theorem paired_lift (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 23^k) (j : ℕ) :
    missing (M (11*23^j*a)) ∨ missing (M (11*23^j*b))
```

### `E31.Orbit.paired_cycle`

[line 30](../../rows/orbit/half/OrbitHalf31.lean#L30) · printed

```lean
theorem paired_cycle (k n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (h : n+m = 11*23^k) : missing (M n) ∨ missing (M m)
```

### `E31.Orbit.split_blocks`

[line 38](../../rows/orbit/half/OrbitHalf31.lean#L38)

```lean
private theorem split_blocks (d : ℕ) (hd : 0 < d) (f g p : ℕ → ℕ)
    (hp : ∀ q i : ℕ, i < d-1 → p i ≤ f (q*d+i))
    (hg : ∀ q : ℕ, g q ≤ f (q*d+(d-1))) (n : ℕ) :
    (n/d)*(∑ i ∈ range (d-1), p i) + (∑ i ∈ range (n/d), g i) +
      (∑ i ∈ range (n%d), p i) ≤ ∑ i ∈ range n, f i
```

### `E31.Orbit.hit`

[line 63](../../rows/orbit/half/OrbitHalf31.lean#L63)

```lean
private def hit (n : ℕ) : ℕ := by
  classical
  exact if missing (M n) then 1 else 0
```

### `E31.Orbit.layer`

[line 67](../../rows/orbit/half/OrbitHalf31.lean#L67)

```lean
private def layer (k i : ℕ) := hit (11*23^k*(i+1))
```

### `E31.Orbit.pos23`

[line 68](../../rows/orbit/half/OrbitHalf31.lean#L68)

```lean
private def pos23 (i : ℕ) : ℕ :=
  if i+1 ∈ ([1,2,3,4,6,8,9,12,13,16,18] : List ℕ) then 1 else 0
```

### `E31.Orbit.pos11`

[line 70](../../rows/orbit/half/OrbitHalf31.lean#L70)

```lean
private def pos11 (i : ℕ) : ℕ :=
  if i+1 ∈ ([3,4,6,9,10] : List ℕ) then 1 else 0
```

### `E31.Orbit.pos23_ok`

[line 73](../../rows/orbit/half/OrbitHalf31.lean#L73)

```lean
private theorem pos23_ok : ∀ i : Fin 22, pos23 i.val = 1 →
    ((i.val+1:ℕ) : ZMod 23) ≠ 0 ∧ (∃ u : ZMod 23, u^2 = ((i.val+1:ℕ):ZMod 23))
```

### `E31.Orbit.prefix23`

[line 77](../../rows/orbit/half/OrbitHalf31.lean#L77)

```lean
private theorem prefix23 : ∀ r : Fin 23, r.val ≤ 2 * ∑ i ∈ range r.val, pos23 i
```

### `E31.Orbit.prefix11`

[line 80](../../rows/orbit/half/OrbitHalf31.lean#L80)

```lean
private theorem prefix11 : ∀ r : Fin 11, r.val ≤ 2 * (∑ i ∈ range r.val, pos11 i) + 2
```

### `E31.Orbit.layer_hits`

[line 83](../../rows/orbit/half/OrbitHalf31.lean#L83)

```lean
private theorem layer_hits (k q i : ℕ) (hi : i < 22) :
    pos23 i ≤ layer k (q*23+i)
```

### `E31.Orbit.layer_half`

[line 96](../../rows/orbit/half/OrbitHalf31.lean#L96) · printed

```lean
theorem layer_half (n k : ℕ) : n ≤ 2*(∑ i ∈ range n, layer k i)
```

### `E31.Orbit.first_hits`

[line 110](../../rows/orbit/half/OrbitHalf31.lean#L110)

```lean
private theorem first_hits (q i : ℕ) (hi : i < 10) :
    pos11 i ≤ hit (q*11+i+1)
```

### `E31.Orbit.prefix_half`

[line 119](../../rows/orbit/half/OrbitHalf31.lean#L119)

```lean
theorem prefix_half (n : ℕ) : n ≤ 2*(∑ i ∈ range n, hit (i+1)) + 2
```

### `E31.Orbit.missing_count`

[line 130](../../rows/orbit/half/OrbitHalf31.lean#L130) · printed

```lean
theorem missing_count (X : ℕ) :
    X ≤ 2*((Icc 1 X).filter fun n => missing (M n)).card + 2
```
