# Orbit31

[Back to the index](../README.md)

Current source · `6b55c7c45821e837a742ac7a801c0252f881946d09e3da9f94cd414366b600a4`

22 source declarations · 10 axiom reports per check

## Producer checks

* [rows/orbit/Orbit31.lean](../../rows/orbit/Orbit31.lean) · latest for this path
  * [Log](../../rows/orbit/Check2.log) · 0 warnings
  * Receipt SHA256 `0a42d8365eecfc1f13134aa744d53b4fee65ffc583e04f239b51be6ffa0b5374`
  * Object SHA256 `93f3a98274971caae315f22cbcf1dcefc88c7e8e684874694b2bf409736da8a2`

## Direct imports

* `EllipseInert`
* `Mathlib.Data.ZMod.Basic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Orbit.M`

[line 8](../../rows/orbit/Orbit31.lean#L8)

```lean
def M (n : ℕ) : ℤ := 2^n - 1
```

### `E31.Orbit.blocked`

[line 9](../../rows/orbit/Orbit31.lean#L9)

```lean
def blocked (n : ℕ) := n%11 = 3 ∨ n%11 = 4 ∨ n%11 = 6 ∨ n%11 = 9 ∨ n%11 = 10
```

### `E31.Orbit.missing`

[line 10](../../rows/orbit/Orbit31.lean#L10)

```lean
def missing (n : ℤ) := reps A n = 0 ∧ reps B n = 0
```

### `E31.Orbit.square23`

[line 11](../../rows/orbit/Orbit31.lean#L11)

```lean
def square23 (z : ZMod 23) := ∃ u : ZMod 23, u^2 = z
```

### `E31.Orbit.squareA`

[line 13](../../rows/orbit/Orbit31.lean#L13)

```lean
private theorem squareA (p : Grid) : square23 (A p)
```

### `E31.Orbit.squareB`

[line 21](../../rows/orbit/Orbit31.lean#L21)

```lean
private theorem squareB (p : Grid) : square23 (B p)
```

### `E31.Orbit.missing_of_nonsquare`

[line 29](../../rows/orbit/Orbit31.lean#L29) · printed

```lean
theorem missing_of_nonsquare (n : ℤ) (h : ¬square23 n) : missing n
```

### `E31.Orbit.orbit`

[line 39](../../rows/orbit/Orbit31.lean#L39)

```lean
theorem orbit (n : ℕ) : (M n : ZMod 23) = 2^(n%11) - 1
```

### `E31.Orbit.table`

[line 46](../../rows/orbit/Orbit31.lean#L46)

```lean
private theorem table : ∀ i : Fin 11, (¬ ∃ u : ZMod 23, u^2 = 2^i.val-1) ↔
    i.val = 3 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 9 ∨ i.val = 10
```

### `E31.Orbit.obstruction_iff`

[line 50](../../rows/orbit/Orbit31.lean#L50) · printed

```lean
theorem obstruction_iff (n : ℕ) : ¬square23 (M n) ↔ blocked n
```

### `E31.Orbit.blocked_missing`

[line 54](../../rows/orbit/Orbit31.lean#L54) · printed

```lean
theorem blocked_missing (n : ℕ) (hn : blocked n) : missing (M n)
```

### `E31.Orbit.paired_residue`

[line 57](../../rows/orbit/Orbit31.lean#L57) · printed

```lean
theorem paired_residue (n m : ℕ) (hn : n%11 ≠ 0) (hm : (n+m)%11 = 0) :
    (¬square23 (M n) ↔ square23 (M m)) ∧ (missing (M n) ∨ missing (M m))
```

### `E31.Orbit.geometric`

[line 67](../../rows/orbit/Orbit31.lean#L67)

```lean
private theorem geometric (t : ℤ) (m : ℕ) :
    ∃ S v : ℤ, (1+23*t)^m = 1 + 23*t*S ∧
      2*S = 2*(m:ℤ) + 23*(m:ℤ)*(m-1)*t + 529*v
```

### `E31.Orbit.lift23`

[line 80](../../rows/orbit/Orbit31.lean#L80) · printed

```lean
theorem lift23 (k : ℕ) :
    ∃ u : ℤ, 2^(11*23^k) = 1 + (23:ℤ)^(k+1)*u ∧ u%23 = 20
```

### `E31.Orbit.strip`

[line 97](../../rows/orbit/Orbit31.lean#L97) · printed

```lean
theorem strip (k m : ℕ) :
    ∃ v : ℤ, M (11*23^k*m) = 23^(k+1)*v ∧ (v:ZMod 23) = 20*(m:ZMod 23)
```

### `E31.Orbit.missing_power`

[line 116](../../rows/orbit/Orbit31.lean#L116)

```lean
private theorem missing_power (x : ℤ) (h : missing x) (k : ℕ) : missing (23^k*x)
```

### `E31.Orbit.character`

[line 123](../../rows/orbit/Orbit31.lean#L123)

```lean
private theorem character : ∀ z : ZMod 23, z ≠ 0 →
    ((∃ v : ZMod 23, v^2 = z) ↔ ¬∃ v : ZMod 23, v^2 = 20*z)
```

### `E31.Orbit.ramified_missing`

[line 127](../../rows/orbit/Orbit31.lean#L127) · printed

```lean
theorem ramified_missing (k m : ℕ) (hm : (m:ZMod 23) ≠ 0)
    (hs : square23 m) : missing (M (11*23^k*m))
```

### `E31.Orbit.neg_flip`

[line 136](../../rows/orbit/Orbit31.lean#L136)

```lean
private theorem neg_flip : ∀ z : ZMod 23, z ≠ 0 →
    ((∃ v : ZMod 23, v^2 = z) ↔ ¬∃ v : ZMod 23, v^2 = -z)
```

### `E31.Orbit.ramified_pair`

[line 140](../../rows/orbit/Orbit31.lean#L140) · printed

```lean
theorem ramified_pair (k m r : ℕ) (hm : (m:ZMod 23) ≠ 0)
    (hr : (r:ZMod 23) = -(m:ZMod 23)) :
    missing (M (11*23^k*m)) ∨ missing (M (11*23^k*r))
```

### `E31.Orbit.actual_counts`

[line 152](../../rows/orbit/Orbit31.lean#L152) · printed

```lean
theorem actual_counts (n : ℕ)
    (hn : n%11 = 3 ∨ n%11 = 4 ∨ n%11 = 6 ∨ n%11 = 9 ∨ n%11 = 10) :
    reps A ((2:ℤ)^n-1) = 0 ∧ reps B ((2:ℤ)^n-1) = 0
```

### `E31.Orbit.eleven`

[line 157](../../rows/orbit/Orbit31.lean#L157) · printed

```lean
theorem eleven : reps A 2047 = 0 ∧ reps B 2047 = 0
```
