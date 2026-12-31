# Finite31

[Back to the index](../README.md)

Current source · `d8fd15aecaed75421ad0f1b0d3befbcb2fb8a1f5853f9b4aaa0953fc284dc793`

36 source declarations · 9 axiom reports per check

## Producer checks

* [finite/Finite31.lean](../../finite/Finite31.lean) · latest for this path
  * [Log](../../finite/check3.log) · 0 warnings
  * Receipt SHA256 `68bb5798cf6fe015e516c5359016a190284bad866f12a016e5de031a818c3664`
  * Object SHA256 `da70d717c6786f8b25526b1faee476bd7d21ef297d592255aaf11f11273c9d9e`

## Direct imports

* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Algebra.BigOperators.ModEq`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.IntervalCases`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.normRow`

[line 20](../../finite/Finite31.lean#L20)

```lean
def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
```

### `E31.row`

[line 21](../../finite/Finite31.lean#L21)

```lean
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
```

### `E31.row_identity`

[line 23](../../finite/Finite31.lean#L23)

```lean
theorem row_identity (s k : ℤ) :
    16 * normRow s k = (3*s + (if s%2 = 0 then 4 else 0) + 8*k)^2 + 23*s^2
```

### `E31.Short.rectangle`

[line 35](../../finite/Finite31.lean#L35)

```lean
def rectangle (a b : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(a:ℤ)) a ×ˢ Icc (-(b:ℤ)) b
```

### `E31.Short.height`

[line 38](../../finite/Finite31.lean#L38)

```lean
def height (c : ℕ) : ℕ := if c = 1 then 23 else 6
```

### `E31.Short.width`

[line 39](../../finite/Finite31.lean#L39)

```lean
def width (c : ℕ) : ℕ := if c = 1 then 28 else 6
```

### `E31.Short.limit`

[line 40](../../finite/Finite31.lean#L40)

```lean
def limit (c : ℕ) : ℕ := if c = 1 then 827 else 63
```

### `E31.Short.box`

[line 41](../../finite/Finite31.lean#L41)

```lean
def box (c : ℕ) := rectangle (height c) (width c)
```

### `E31.Short.size`

[line 43](../../finite/Finite31.lean#L43)

```lean
theorem size (c : ℕ) : (box c).card < 4095
```

### `E31.Short.cover`

[line 47](../../finite/Finite31.lean#L47)

```lean
theorem cover {s k : ℤ} {D c : ℕ} (hd : D ≤ limit c)
    (hn : normRow s k ≤ (D:ℤ)) : (s,k) ∈ box c
```

### `E31.Short.prefixCount`

[line 84](../../finite/Finite31.lean#L84)

```lean
def prefixCount (z D : ℕ) : ℕ := z % 4096^(D+1) % 4095
```

### `E31.Short.decode`

[line 87](../../finite/Finite31.lean#L87) · printed

```lean
theorem decode {α : Type*} (S : Finset α) (hS : S.card < 4095)
    (f : α → ℕ) (D : ℕ) :
    prefixCount (∑ x ∈ S, 4096^f x) D =
      ∑ x ∈ S, if f x ≤ D then 1 else 0
```

### `E31.Short.accum`

[line 124](../../finite/Finite31.lean#L124)

```lean
def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n
```

### `E31.Short.accum_eq`

[line 128](../../finite/Finite31.lean#L128)

```lean
theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i
```

### `E31.Short.symmSum`

[line 133](../../finite/Finite31.lean#L133)

```lean
def symmSum (a : ℕ) (f : ℤ → ℕ) : ℕ :=
  accum (fun i => f ((i:ℤ) - a)) (2*a+1)
```

### `E31.Short.symm_eq`

[line 136](../../finite/Finite31.lean#L136)

```lean
theorem symm_eq (a : ℕ) (f : ℤ → ℕ) :
    symmSum a f = ∑ i ∈ Icc (-(a:ℤ)) a, f i
```

### `E31.Short.index`

[line 150](../../finite/Finite31.lean#L150)

```lean
def index (c r : ℕ) (t : ℤ) (x : ℤ × ℤ) : ℕ :=
  if x.1 % 2 = t ∧ (normRow x.1 x.2).toNat % c = r
    then (normRow x.1 x.2).toNat else limit c + 1
```

### `E31.Short.packed`

[line 154](../../finite/Finite31.lean#L154)

```lean
def packed (c r : ℕ) (t : ℤ) : ℕ :=
  symmSum (height c) fun s => symmSum (width c) fun k => 4096 ^ index c r t (s,k)
```

### `E31.Short.count`

[line 157](../../finite/Finite31.lean#L157)

```lean
def count (c D r : ℕ) (t : ℤ) : ℕ := prefixCount (packed c r t) D
```

### `E31.Short.count_eq`

[line 159](../../finite/Finite31.lean#L159)

```lean
theorem count_eq (c D r : ℕ) (t : ℤ) :
    count c D r t = ∑ x ∈ box c, if index c r t x ≤ D then 1 else 0
```

### `E31.Short.variation`

[line 164](../../finite/Finite31.lean#L164)

```lean
def variation (c D : ℕ) : ℕ :=
  accum (fun r => (count c D r 0 - count c D r 1) + (count c D r 1 - count c D r 0)) c
```

### `E31.Short.point`

[line 167](../../finite/Finite31.lean#L167)

```lean
private theorem point (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (x : ℤ × ℤ) :
    (if normRow x.1 x.2 ≤ (D:ℤ) then row h x.1 x.2 else 0) =
      ∑ r ∈ range c,
        (((if index c r 0 x ≤ D then 1 else 0 : ℕ) : ℂ) -
         ((if index c r 1 x ≤ D then 1 else 0 : ℕ) : ℂ)) * h r
```

### `E31.Short.total`

[line 202](../../finite/Finite31.lean#L202)

```lean
def total (D : ℕ) (h : ℤ → ℂ) : ℂ :=
  ∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
    if normRow s k ≤ (D : ℤ) then row h s k else 0
```

### `E31.Short.total_eq`

[line 206](../../finite/Finite31.lean#L206)

```lean
theorem total_eq (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) :
    total D h = ∑ r ∈ range c, ((count c D r 0 : ℂ) - count c D r 1) * h r
```

### `E31.Short.estimate`

[line 229](../../finite/Finite31.lean#L229)

```lean
theorem estimate (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖total D h‖ ≤ variation c D
```

### `E31.Short.check`

[line 242](../../finite/Finite31.lean#L242)

```lean
def check (c u : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => check c u i && decide (variation c (i+1)^2 ≤ 4*u^2*(i+1))
```

### `E31.Short.check_spec`

[line 246](../../finite/Finite31.lean#L246)

```lean
theorem check_spec {c u n : ℕ} (h : check c u n = true)
    {d : ℕ} (hd : 1 ≤ d) (hle : d ≤ n) : variation c d ^ 2 ≤ 4*u^2*d
```

### `E31.Short.one_ok`

[line 259](../../finite/Finite31.lean#L259) · printed

```lean
theorem one_ok : check 1 1 827 = true
```

### `E31.Short.two_ok`

[line 260](../../finite/Finite31.lean#L260) · printed

```lean
theorem two_ok : check 2 2 63 = true
```

### `E31.Short.three_ok`

[line 261](../../finite/Finite31.lean#L261) · printed

```lean
theorem three_ok : check 3 3 63 = true
```

### `E31.Short.many_ok`

[line 262](../../finite/Finite31.lean#L262) · printed

```lean
theorem many_ok : check 64 4 63 = true
```

### `E31.Short.periodic_mod`

[line 264](../../finite/Finite31.lean#L264)

```lean
theorem periodic_mod {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c:ℤ)) (i : ℕ) :
    h i = h (i % c : ℕ)
```

### `E31.Short.twenty_three`

[line 269](../../finite/Finite31.lean#L269) · printed

```lean
theorem twenty_three (n : ℕ) (hn : n ∈ Icc 1 23) :
    ((count 64 23 n 0 : ℤ) - count 64 23 n 1) =
      2 * (if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0)
```

### `E31.finite_table`

[line 279](../../finite/Finite31.lean#L279) · printed

```lean
theorem finite_table (a : ℕ → ℝ)
    (hrec : ∀ h : ℤ → ℂ, (∑ n ∈ Icc 1 23, (2 * (a n : ℂ)) * h n) = total 23 h)
    (n : ℕ) (hn : n ∈ Icc 1 23) :
    a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0
```

### `E31.finite_cover`

[line 300](../../finite/Finite31.lean#L300) · printed

```lean
theorem finite_cover (s k : ℤ) (D : ℕ) (hd : D ≤ 827) (hn : normRow s k ≤ (D:ℤ)) :
    s ∈ Icc (-23:ℤ) 23 ∧ k ∈ Icc (-28:ℤ) 28
```

### `E31.finite_rows`

[line 305](../../finite/Finite31.lean#L305) · printed

```lean
theorem finite_rows (D c : ℕ) (h : ℤ → ℂ) (hD : 1 ≤ D) (hc : 0 < c)
    (hp : Function.Periodic h (c : ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1)
    (hs : D ≤ 63 ∨ c = 1 ∧ D ≤ 827) :
    ‖∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
      if normRow s k ≤ (D : ℤ) then row h s k else 0‖ ≤ 2 * c * Real.sqrt D
```
