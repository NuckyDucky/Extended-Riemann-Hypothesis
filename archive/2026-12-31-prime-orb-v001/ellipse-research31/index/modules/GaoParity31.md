# GaoParity31

[Back to the index](../README.md)

Current source · `5d603e0e96ecdf07dfa4592ff4f11356b28b81e6cafab3676d6a1b58e9fe8b6c`

14 source declarations · 6 axiom reports per check

## Producer checks

* [gao/GaoParity31.lean](../../gao/GaoParity31.lean) · latest for this path
  * [Log](../../gao/check1.log) · 11 warnings
  * Receipt SHA256 `1ffbef042efcee91912b3e7455f7a190f8021227ddc74d4adaf2591e9857ccd9`
  * Object SHA256 `d8c42b3bad7a6f4aeb1f03e15a0ff19d2365eacf695115748d4864d21521f3b6`

## Direct imports

* `Mathlib.Algebra.BigOperators.Ring.Finset`
* `Mathlib.Algebra.Ring.Parity`
* `Mathlib.Tactic.Ring`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `GaoParity31.Kind`

[line 11](../../gao/GaoParity31.lean#L11)

```lean
inductive Kind where
  | principal | turn | inert | ramified
  deriving DecidableEq
```

### `GaoParity31.inv`

[line 17](../../gao/GaoParity31.lean#L17)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def inv (k : Kind) (t : R) : R :=
  match k with
  | .principal => (1-t)^2
  | .turn => 1+t+t^2
  | .inert => 1-t^2
  | .ramified => 1-t
```

### `GaoParity31.sq`

[line 24](../../gao/GaoParity31.lean#L24)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def sq (k : Kind) (t : R) : R :=
  match k with
  | .principal => (1+t)^2
  | .turn => 1-t+t^2
  | .inert => 1+t^2
  | .ramified => 1+t
```

### `GaoParity31.eps`

[line 31](../../gao/GaoParity31.lean#L31)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def eps (k : Kind) : R :=
  match k with
  | .principal | .turn => 1
  | .inert => -1
  | .ramified => 0
```

### `GaoParity31.square_local`

[line 38](../../gao/GaoParity31.lean#L38) · printed

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
theorem square_local (k : Kind) (t : R) : sq k t * inv k t = inv k (t^2)
```

### `GaoParity31.square_product`

[line 41](../../gao/GaoParity31.lean#L41) · printed

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
theorem square_product (P : Finset ι) (k : ι → Kind) (t : ι → R) :
    (∏ p ∈ P, sq (k p) (t p)) * (∏ p ∈ P, inv (k p) (t p)) =
      ∏ p ∈ P, inv (k p) ((t p)^2)
```

### `GaoParity31.flip`

[line 47](../../gao/GaoParity31.lean#L47)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def flip (small : Prop) [Decidable small] (k : Kind) (t : R) : R :=
  if small then inv k t else inv k (-t)
```

### `GaoParity31.num`

[line 52](../../gao/GaoParity31.lean#L52)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def num (small : Prop) [Decidable small] (k : Kind) (t : R) : R :=
  if small then inv k t else 1-t^2
```

### `GaoParity31.den`

[line 55](../../gao/GaoParity31.lean#L55)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def den (small : Prop) [Decidable small] (k : Kind) (t : R) : R :=
  if small then sq k t else 1-eps k*t^2
```

### `GaoParity31.flip_local`

[line 58](../../gao/GaoParity31.lean#L58) · printed

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
theorem flip_local (s : Prop) [Decidable s] (k : Kind) (t : R)
    (ram : k = .ramified → s) :
    flip s k t * den s k t = sq k t * num s k t
```

### `GaoParity31.flip_product`

[line 67](../../gao/GaoParity31.lean#L67) · printed

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
theorem flip_product (P : Finset ι) (s : ι → Prop) [DecidablePred s]
    (k : ι → Kind) (t : ι → R) (ram : ∀ p ∈ P, k p = .ramified → s p) :
    (∏ p ∈ P, flip (s p) (k p) (t p)) * (∏ p ∈ P, den (s p) (k p) (t p)) =
    (∏ p ∈ P, sq (k p) (t p)) * (∏ p ∈ P, num (s p) (k p) (t p))
```

### `GaoParity31.ideal_even`

[line 76](../../gao/GaoParity31.lean#L76) · printed

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
theorem ideal_even (P : Finset ι) (n : ι → ℕ) (w : ι → R) :
    (∑ i ∈ P, w i) + (∑ i ∈ P, (-1 : R)^(n i) * w i) =
      2 * (∑ i ∈ P with Even (n i) ∧ 0 < n i, w i) +
      2 * (∑ i ∈ P with n i = 0, w i)
```

### `GaoParity31.inertCoeff`

[line 90](../../gao/GaoParity31.lean#L90)

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
def inertCoeff (j : ℕ) : R := if j = 0 then 1 else 2 * (-1 : R)^j
```

### `GaoParity31.inert_recurrence`

[line 92](../../gao/GaoParity31.lean#L92) · printed

```lean
variable {R : Type*} [CommRing R] {ι : Type*}
theorem inert_recurrence (j : ℕ) :
    (inertCoeff (j+1) : R) + inertCoeff j = if j = 0 then -1 else 0
```
