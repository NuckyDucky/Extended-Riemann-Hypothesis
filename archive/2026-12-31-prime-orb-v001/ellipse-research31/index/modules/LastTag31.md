# LastTag31

[Back to the index](../README.md)

Current source · `7b2b1011a381806fc005f09c593c49b9f54e378a26f4b6b21ff9d58dfe9076a9`

8 source declarations · 7 axiom reports per check

## Producer checks

* [review-session/last-tag/LastTag31.lean](../../review-session/last-tag/LastTag31.lean) · latest for this path
  * [Log](../../review-session/last-tag/Check2.log) · 0 warnings
  * Receipt SHA256 `737a7b842ed582e9f2a88f354ab984b00415dc3ff1290725fd1fe67fac0c19ba`
  * Object SHA256 `efb0e52fe762965dfd4905c7dfbe0e73c51d349217c322d29973fbb1aa9b33ad`

## Direct imports

* `UnitGrid31`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.lastTag`

[line 7](../../review-session/last-tag/LastTag31.lean#L7)

```lean
def lastTag (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) (k : ℕ) : ℂ :=
  if k = N+2*n+1 then f k + η else f k
```

### `SuperZeta.UnitGrid31.tag_before`

[line 10](../../review-session/last-tag/LastTag31.lean#L10) · printed

```lean
theorem tag_before (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) {k : ℕ} (hk : k < N+2*n+1) :
    lastTag f n N η k = f k
```

### `SuperZeta.UnitGrid31.tag_at`

[line 13](../../review-session/last-tag/LastTag31.lean#L13) · printed

```lean
theorem tag_at (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) :
    lastTag f n N η (N+2*n+1) = f (N+2*n+1) + η
```

### `SuperZeta.UnitGrid31.block_before`

[line 16](../../review-session/last-tag/LastTag31.lean#L16) · printed

```lean
theorem block_before (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) (r m : ℕ)
    (h : m+2*r ≤ N+2*n+2) :
    block (lastTag f n N η) r m = block f r m
```

### `SuperZeta.UnitGrid31.block_last`

[line 27](../../review-session/last-tag/LastTag31.lean#L27) · printed

```lean
theorem block_last (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) :
    block (lastTag f n N η) (n+1) (N+1) =
      block f (n+1) (N+1) + η * block f n (N+1)
```

### `SuperZeta.UnitGrid31.ratio_last`

[line 60](../../review-session/last-tag/LastTag31.lean#L60) · printed

```lean
theorem ratio_last (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) (h : block f n (N+1) ≠ 0) :
    ratio (lastTag f n N η) n N =
      ratio f n N + η * block f n N / block f (n+1) N
```

### `SuperZeta.UnitGrid31.data_last`

[line 68](../../review-session/last-tag/LastTag31.lean#L68) · printed

```lean
theorem data_last (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℂ, ratio (lastTag data n N η) n N =
      ratio data n N + η * block data n N / block data (n+1) N
```

### `SuperZeta.UnitGrid31.data_force`

[line 74](../../review-session/last-tag/LastTag31.lean#L74) · printed

```lean
theorem data_force (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℂ, ∃! η : ℂ, ratio (lastTag data n N η) n N = z
```
