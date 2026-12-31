# Fold31

[Back to the index](../README.md)

Current source · `0652457a6e70545e4b6c341b0bd28603f035164aff001f94ca42bd58efbe7872`

32 source declarations · 23 axiom reports per check

## Producer checks

* [fold/Fold31.lean](../../fold/Fold31.lean) · latest for this path
  * [Log](../../fold/Check2.log) · 0 warnings
  * Receipt SHA256 `8174e82e07b553b6b9dfb94c8cdd6e1d74f5cdc8fe9b0f96cb680d84b9c56d4d`
  * Object SHA256 `51328ffeff98a978eb329eff23734d1486d5b40a3158ee57dda96726d63e428a`

## Direct imports

* [ActualGao31](ActualGao31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Fold.AF`

[line 11](../../fold/Fold31.lean#L11)

```lean
abbrev AF := ArithmeticFunction ℝ
```

### `E31.Fold.mu`

[line 13](../../fold/Fold31.lean#L13)

```lean
def mu (c : Bool) (z : ℕ) (x : ℝ) : AF :=
  ⟨fun n => x ^ count z n * invCoeff c n, by simp⟩
```

### `E31.Fold.mu_at`

[line 16](../../fold/Fold31.lean#L16) · printed

```lean
theorem mu_at (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) :
    mu c z x n = x ^ count z n * invCoeff c n
```

### `E31.Fold.mu_one`

[line 19](../../fold/Fold31.lean#L19) · printed

```lean
theorem mu_one (c : Bool) (z : ℕ) : mu c z 1 = invCoeff c
```

### `E31.Fold.mu_neg`

[line 23](../../fold/Fold31.lean#L23) · printed

```lean
theorem mu_neg (z : ℕ) : mu true z (-1) = ActualGao31.flipped z
```

### `E31.Fold.count_sum`

[line 27](../../fold/Fold31.lean#L27) · printed

```lean
theorem count_sum (z n : ℕ) :
    count z n = n.factorization.sum (fun p e => if z < p ∧ e = 1 then 1 else 0)
```

### `E31.Fold.count_mul`

[line 31](../../fold/Fold31.lean#L31) · printed

```lean
theorem count_mul (z : ℕ) {a b : ℕ} (h : Nat.Coprime a b) :
    count z (a*b) = count z a + count z b
```

### `E31.Fold.count_power`

[line 37](../../fold/Fold31.lean#L37) · printed

```lean
theorem count_power (z : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    count z (p^e) = if z < p ∧ e = 1 then 1 else 0
```

### `E31.Fold.mu_mult`

[line 42](../../fold/Fold31.lean#L42) · printed

```lean
theorem mu_mult (c : Bool) (z : ℕ) (x : ℝ) : (mu c z x).IsMultiplicative
```

### `E31.Fold.folded`

[line 49](../../fold/Fold31.lean#L49)

```lean
def folded (c : Bool) (z : ℕ) (x : ℝ) : AF := mu c z x * coeff c
```

### `E31.Fold.folded_mult`

[line 51](../../fold/Fold31.lean#L51) · printed

```lean
theorem folded_mult (c : Bool) (z : ℕ) (x : ℝ) :
    (folded c z x).IsMultiplicative
```

### `E31.Fold.actual_inverse`

[line 55](../../fold/Fold31.lean#L55) · printed

```lean
theorem actual_inverse (c : Bool) : invCoeff c * coeff c = 1
```

### `E31.Fold.difference`

[line 61](../../fold/Fold31.lean#L61) · printed

```lean
theorem difference (c : Bool) (z : ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) (g : AF) :
    (mu c z x * g) (p^e) - (invCoeff c * g) (p^e) =
      if z < p then (1-x) * (coeff c p * g (p^(e-1))) else 0
```

### `E31.Fold.prime_power`

[line 75](../../fold/Fold31.lean#L75) · printed

```lean
theorem prime_power (c : Bool) (z : ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) :
    folded c z x (p^e) =
      if z < p then (1-x) * (coeff c p * coeff c (p^(e-1))) else 0
```

### `E31.Fold.R`

[line 84](../../fold/Fold31.lean#L84)

```lean
def R (c : Bool) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, coeff c p * coeff c (p^(n.factorization p - 1))
```

### `E31.Fold.Rough`

[line 87](../../fold/Fold31.lean#L87)

```lean
def Rough (z n : ℕ) : Prop := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, z < p
```

### `E31.Fold.all_powers`

[line 89](../../fold/Fold31.lean#L89) · printed

```lean
theorem all_powers (c : Bool) (z : ℕ) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    folded c z x n =
      ∏ p ∈ n.primeFactors, if z < p then
        (1-x) * (coeff c p * coeff c (p^(n.factorization p - 1))) else 0
```

### `E31.Fold.formula`

[line 98](../../fold/Fold31.lean#L98) · printed

```lean
theorem formula (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) :
    folded c z x n =
      if Rough z n then (1-x)^n.primeFactors.card * R c n else 0
```

### `E31.Fold.logA`

[line 113](../../fold/Fold31.lean#L113)

```lean
def logA (c : Bool) : AF :=
  ⟨fun n => coeff c n * Real.log n,by simp⟩
```

### `E31.Fold.Lambda`

[line 116](../../fold/Fold31.lean#L116)

```lean
def Lambda (c : Bool) : AF := invCoeff c * logA c
```

### `E31.Fold.log_conv`

[line 118](../../fold/Fold31.lean#L118) · printed

```lean
theorem log_conv (u : AF) (c : Bool) (n : ℕ) :
    (u * logA c) n = weighted u (coeff c) n
```

### `E31.Fold.Lambda_at`

[line 123](../../fold/Fold31.lean#L123) · printed

```lean
theorem Lambda_at (c : Bool) (n : ℕ) :
    Lambda c n = weighted (invCoeff c) (coeff c) n
```

### `E31.Fold.Lambda_power`

[line 126](../../fold/Fold31.lean#L126) · printed

```lean
theorem Lambda_power (c : Bool) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Lambda c (p^e) = ∑ i ∈ Finset.range (e+1), localInv c p i * coeff c (p^(e-i)) *
      (((e-i : ℕ) : ℝ) * Real.log p)
```

### `E31.Fold.log_fold`

[line 131](../../fold/Fold31.lean#L131) · printed

```lean
theorem log_fold (u : AF) (c : Bool) : u * logA c = (u * coeff c) * Lambda c
```

### `E31.Fold.log_formula`

[line 135](../../fold/Fold31.lean#L135) · printed

```lean
theorem log_formula (c : Bool) (z : ℕ) (x : ℝ) (n : ℕ) :
    weighted (mu c z x) (coeff c) n =
      ∑ d ∈ n.divisors,
        (if Rough z d then (1-x)^d.primeFactors.card * R c d else 0) * Lambda c (n/d)
```

### `E31.Fold.weighted_power`

[line 145](../../fold/Fold31.lean#L145) · printed

```lean
theorem weighted_power (c : Bool) (z : ℕ) (x : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) :
    weighted (mu c z x) (coeff c) (p^e) = Lambda c (p^e) +
      (if z < p then (1-x) * (coeff c p *
        (coeff c (p^(e-1)) * Real.log (↑(p^(e-1) : ℕ) : ℝ))) else 0)
```

### `E31.Fold.twiceEven`

[line 153](../../fold/Fold31.lean#L153)

```lean
def twiceEven (c : Bool) (z : ℕ) : AF :=
  mu c z 1 + mu c z (-1) - (mu c z 0 + mu c z 0)
```

### `E31.Fold.twiceEven_at`

[line 156](../../fold/Fold31.lean#L156) · printed

```lean
theorem twiceEven_at (c : Bool) (z n : ℕ) :
    twiceEven c z n = if Even (count z n) ∧ 0 < count z n then
       2 * invCoeff c n else 0
```

### `E31.Fold.block`

[line 166](../../fold/Fold31.lean#L166)

```lean
def block (c : Bool) (z n : ℕ) : ℝ :=
  if Rough z n ∧ 0 < n.primeFactors.card then
    ((2 : ℝ)^n.primeFactors.card - 2) * R c n else 0
```

### `E31.Fold.block_at`

[line 170](../../fold/Fold31.lean#L170) · printed

```lean
theorem block_at (c : Bool) (z n : ℕ) :
    (twiceEven c z * coeff c) n = block c z n
```

### `E31.Fold.block_prime_power`

[line 182](../../fold/Fold31.lean#L182) · printed

```lean
theorem block_prime_power (c : Bool) (z : ℕ) {p : ℕ} (hp : p.Prime)
    {e : ℕ} (he : 0 < e) : block c z (p^e) = 0
```

### `E31.Fold.block_log`

[line 186](../../fold/Fold31.lean#L186) · printed

```lean
theorem block_log (c : Bool) (z n : ℕ) :
    weighted (twiceEven c z) (coeff c) n =
      ∑ d ∈ n.divisors, block c z d * Lambda c (n/d)
```
