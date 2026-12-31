# FoldRead31

[Back to the index](../README.md)

Current source · `7edc5b6416b69b29c193bfee35d3651e0979b94ed25a65325ca6d37a39dc7860`

12 source declarations · 8 axiom reports per check

## Producer checks

* [fold-read/FoldRead31.lean](../../fold-read/FoldRead31.lean) · latest for this path
  * [Log](../../fold-read/Check1.log) · 2 warnings
  * Receipt SHA256 `860e956a21c178dd0df567077d51e5e107e5754f7b13a9cc56ae5b90140876c3`
  * Object SHA256 `9e037b8439dcb36d327d04cdc530c581db215b23ce1f4a849e05c08c37ae9e94`

## Direct imports

* [Fold31](Fold31.md)
* `Mathlib.Data.Nat.Factorization.PrimePow`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Fold.off_power`

[line 13](../../fold-read/FoldRead31.lean#L13) · printed

```lean
theorem off_power (c : Bool) (n : ℕ) (h : ¬IsPrimePow n) : Lambda c n = 0
```

### `E31.Fold.primes`

[line 24](../../fold-read/FoldRead31.lean#L24)

```lean
def primes (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => IsPrimePow (n/d)
```

### `E31.Fold.read`

[line 27](../../fold-read/FoldRead31.lean#L27) · printed

```lean
theorem read (u : AF) (c : Bool) (n : ℕ) :
    weighted u (coeff c) n =
      ∑ d ∈ primes n, (u * coeff c) d * Lambda c (n/d)
```

### `E31.Fold.total`

[line 38](../../fold-read/FoldRead31.lean#L38)

```lean
def total (S : Finset ℕ) (w : ℕ → ℝ) (u v : AF) : ℝ :=
  ∑ n ∈ S, w n * (weighted u (coeff false) n - weighted v (coeff true) n)
```

### `E31.Fold.together`

[line 41](../../fold-read/FoldRead31.lean#L41) · printed

```lean
theorem together (S : Finset ℕ) (w : ℕ → ℝ) (u v : AF) :
    total S w u v = ∑ n ∈ S, w n * ∑ d ∈ primes n,
      ((u * coeff false) d * Lambda false (n/d) -
        (v * coeff true) d * Lambda true (n/d))
```

### `E31.Fold.atNorm`

[line 48](../../fold-read/FoldRead31.lean#L48)

```lean
def atNorm (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if Rough z n then (1-x)^n.primeFactors.card * R c n else 0
```

### `E31.Fold.generator`

[line 51](../../fold-read/FoldRead31.lean#L51) · printed

```lean
theorem generator (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) (x : ℝ) :
    total S w (mu false z x) (mu true z x) = ∑ n ∈ S, w n * ∑ d ∈ primes n,
       (atNorm false z x d * Lambda false (n/d) -
        atNorm true z x d * Lambda true (n/d))
```

### `E31.Fold.even_total`

[line 62](../../fold-read/FoldRead31.lean#L62) · printed

```lean
theorem even_total (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) :
    total S w (twiceEven false z) (twiceEven true z) =
      ∑ n ∈ S, w n * ∑ d ∈ primes n,
       (block false z d * Lambda false (n/d) -
        block true z d * Lambda true (n/d))
```

### `E31.Fold.contrast`

[line 70](../../fold-read/FoldRead31.lean#L70) · printed

```lean
theorem contrast {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Lambda false (p^(k+1)) - Lambda true (p^(k+1)) =
      if coeff true p = -1 ∧ ¬3 ∣ k+1 then 3 * Real.log p else 0
```

### `E31.Fold.turnPower`

[line 100](../../fold-read/FoldRead31.lean#L100)

```lean
def turnPower (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p^(k+1) ∧ coeff true p = -1 ∧ ¬3 ∣ k+1
```

### `E31.Fold.turn_read`

[line 103](../../fold-read/FoldRead31.lean#L103) · printed

```lean
theorem turn_read (n : ℕ) :
    Lambda false n - Lambda true n =
      if turnPower n then 3 * Real.log n.minFac else 0
```

### `E31.Fold.prime_test`

[line 117](../../fold-read/FoldRead31.lean#L117) · printed

```lean
theorem prime_test (S : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) :
    total S w (mu false z 1) (mu true z 1) =
      ∑ n ∈ S with turnPower n, w n * (3 * Real.log n.minFac)
```
