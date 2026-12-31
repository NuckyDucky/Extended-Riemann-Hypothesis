# Alt31

[Back to the index](../README.md)

Current source · `08dc3f7c8eb0497c1c10e4094a8fe72805563e84eb95bf4478f9416ddd3d8c4f`

26 source declarations · 7 axiom reports per check

## Producer checks

* [concave/Alt31.lean](../../concave/Alt31.lean) · latest for this path
  * [Log](../../concave/Check3.log) · 0 warnings
  * Receipt SHA256 `8b6400a547ec4ab302b59699b3c6209fa187e17705759773053b436c4c866cbe`
  * Object SHA256 `670e44e0666118bfda40e9a3689d1af1f9bbff5bbe439a002ade1636b405cafe`

## Direct imports

* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Data.Int.Interval`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.Positivity`
* `Mathlib.Algebra.Order.Archimedean.Real.Basic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.normRow`

[line 14](../../concave/Alt31.lean#L14)

```lean
def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
```

### `E31.row`

[line 15](../../concave/Alt31.lean#L15)

```lean
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
```

### `E31.mean`

[line 16](../../concave/Alt31.lean#L16)

```lean
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
```

### `E31.len`

[line 17](../../concave/Alt31.lean#L17)

```lean
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)
```

### `E31.parity31`

[line 19](../../concave/Alt31.lean#L19)

```lean
private def parity31 (s : ℤ) : ℝ := if s % 2 = 0 then 1 else -1
```

### `E31.altLength`

[line 21](../../concave/Alt31.lean#L21)

```lean
def altLength (X : ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), len X s * parity31 s
```

### `E31.oriented`

[line 24](../../concave/Alt31.lean#L24)

```lean
private def oriented (X : ℝ) (N : ℕ) : ℝ := parity31 N * altLength X N
```

### `E31.orient_step`

[line 26](../../concave/Alt31.lean#L26)

```lean
private theorem orient_step (X : ℝ) (n : ℕ) :
    oriented X (n+1) = 2 * len X (↑(n+1 : ℕ)) - oriented X n
```

### `E31.square31`

[line 56](../../concave/Alt31.lean#L56)

```lean
private theorem square31 {a b : ℝ} (hb : 0 ≤ b) (hs : a^2 ≤ b^2) : a ≤ b
```

### `E31.len_nat_sq`

[line 60](../../concave/Alt31.lean#L60)

```lean
private theorem len_nat_sq (X : ℝ) (n : ℕ) (hn : 23*(n:ℝ)^2 ≤ 16*X) :
    (len X n)^2 = X - 23*(n:ℝ)^2/16
```

### `E31.len_nn31`

[line 65](../../concave/Alt31.lean#L65)

```lean
private theorem len_nn31 (X : ℝ) (n : ℕ) : 0 ≤ len X n
```

### `E31.orient_sandwich`

[line 69](../../concave/Alt31.lean#L69)

```lean
private theorem orient_sandwich (X B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (hn : 23*(n:ℝ)^2 ≤ 16*X) (hcap : 23*(2*(n:ℝ)+1) ≤ 16*B^2) :
    oriented X n ≤ len X n ∧
    len X n - oriented X n ≤ B ∧
    (23*((n:ℝ)+1)^2 ≤ 16*X → len X (↑(n+1 : ℕ)) ≤ oriented X n)
```

### `E31.altLength_le`

[line 107](../../concave/Alt31.lean#L107) · printed

```lean
theorem altLength_le (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X)
    (hhi : 16*X < 23*((N:ℝ)+1)^2) :
    |altLength X N| ≤ Real.sqrt (23*(2*(N:ℝ)+1)/16)
```

### `E31.cutoff24`

[line 121](../../concave/Alt31.lean#L121) · printed

```lean
theorem cutoff24 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 24 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (2*(N:ℝ)+1) ≤ 2*Real.sqrt X
```

### `E31.one_weighted`

[line 134](../../concave/Alt31.lean#L134) · printed

```lean
theorem one_weighted (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 24 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), (len X s : ℂ) * mean 1 (row h s)‖ +
      (2*(N:ℝ)+1) ≤ 2*Real.sqrt X
```

### `E31.shift`

[line 156](../../concave/Alt31.lean#L156)

```lean
def shift (s : ℤ) : ℝ := ((3*s + (if s%2 = 0 then 4 else 0) : ℤ) : ℝ)
```

### `E31.lo`

[line 157](../../concave/Alt31.lean#L157)

```lean
def lo (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 - len X s / 2
```

### `E31.hi`

[line 158](../../concave/Alt31.lean#L158)

```lean
def hi (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 + len X s / 2
```

### `E31.rowCost`

[line 160](../../concave/Alt31.lean#L160)

```lean
def rowCost (s : ℤ) : ℝ := if s%4 = 0 then 1 else if s%2 = 0 then 1/2 else 3/4
```

### `E31.shift_gap`

[line 162](../../concave/Alt31.lean#L162)

```lean
private theorem shift_gap (s t : ℤ) :
    4*(1-rowCost s) ≤ 4*(t:ℝ) + shift s ∨ 4*(t:ℝ) + shift s ≤ -4*(1-rowCost s)
```

### `E31.closed_row_cost`

[line 179](../../concave/Alt31.lean#L179) · printed

```lean
theorem closed_row_cost (X : ℝ) (s : ℤ) :
    |((Icc ⌈lo X s⌉ ⌊hi X s⌋).card : ℝ) - len X s| ≤ rowCost s
```

### `E31.debit`

[line 206](../../concave/Alt31.lean#L206)

```lean
private def debit (N : ℕ) : ℝ := if N%4 < 2 then 0 else 1/2
```

### `E31.cost_step`

[line 208](../../concave/Alt31.lean#L208)

```lean
private theorem cost_step (N : ℕ) :
    debit N + 3/2 = rowCost (-(↑(N+1 : ℕ):ℤ)) + rowCost (↑(N+1 : ℕ)) + debit (N+1)
```

### `E31.cost_total`

[line 214](../../concave/Alt31.lean#L214) · printed

```lean
theorem cost_total (N : ℕ) :
    (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), rowCost s) ≤ 3*(N:ℝ)/2+1
```

### `E31.cutoff6`

[line 240](../../concave/Alt31.lean#L240) · printed

```lean
theorem cutoff6 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 6 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (3*(N:ℝ)/2+1) ≤ 2*Real.sqrt X
```

### `E31.one_closed`

[line 253](../../concave/Alt31.lean#L253) · printed

```lean
theorem one_closed (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 6 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k‖ ≤ 2*Real.sqrt X
```
