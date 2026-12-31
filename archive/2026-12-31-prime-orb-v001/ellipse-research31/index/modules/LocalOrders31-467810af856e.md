# LocalOrders31

[Back to the index](../README.md)

Archived source revision · `467810af856e2c7de961cf40629df3dfb32aac43aaa64460e54e196441920bf0`

30 source declarations · 18 axiom reports per check

## Producer checks

* Original path `gao-weight/LocalOrders31.lean` · archived bytes at `C:\Users\nucky\ERH-Local\work\lean-research-engine\.data\projects\source\46\467810af856e2c7de961cf40629df3dfb32aac43aaa64460e54e196441920bf0` · archived version
  * [Log](../../gao-weight/compile2.log) · 2 warnings
  * Receipt SHA256 `bc48a82be16f5029b43fe8b783bf8f81251dbc266f2e06008fe71d05eaa709c6`
  * Object SHA256 `2865979763ce8a3b5e0cd9646517525307aa94b357461a546bb034430a004ca8`

## Direct imports

* [DelaySign31](DelaySign31.md)
* [GaoParity31](GaoParity31.md)
* `Mathlib.RingTheory.PowerSeries.WellKnown`
* `Mathlib.RingTheory.PowerSeries.Expand`
* `Mathlib.Algebra.Polynomial.Coeff`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `LocalOrders31.euler`

line 13

```lean
def euler (P : ℕ → PowerSeries ℤ) : AF :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun p e => coeff e (P p)), by simp⟩
```

### `LocalOrders31.euler_mult`

line 16 · printed

```lean
theorem euler_mult (P : ℕ → PowerSeries ℤ) : (euler P).IsMultiplicative
```

### `LocalOrders31.euler_pow`

line 29 · printed

```lean
theorem euler_pow {P : ℕ → PowerSeries ℤ} (h : ∀ p, coeff 0 (P p) = 1)
    {p : ℕ} (hp : p.Prime) (e : ℕ) : euler P (p^e) = coeff e (P p)
```

### `LocalOrders31.euler_inverse`

line 35 · printed

```lean
theorem euler_inverse {P Q : ℕ → PowerSeries ℤ} (hP : ∀ p, coeff 0 (P p) = 1)
    (hQ : ∀ p, coeff 0 (Q p) = 1) (hinv : ∀ p, P p * Q p = 1) :
    euler P * euler Q = 1
```

### `LocalOrders31.coeff_minus`

line 58 · printed

```lean
theorem coeff_minus (g k : ℕ) :
    coeff k ((1-X : PowerSeries ℤ)^g) = (-1 : ℤ)^k * g.choose k
```

### `LocalOrders31.coeff_positive`

line 66 · printed

```lean
theorem coeff_positive (g k : ℕ) :
    coeff k (invOneSubPow ℤ g).val = (g.multichoose k : ℤ)
```

### `LocalOrders31.localH`

line 76

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def localH (p : ℕ) : PowerSeries ℤ :=
  expand (f p) (hf p) (invOneSubPow ℤ (g p)).val
```

### `LocalOrders31.localU`

line 79

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def localU (p : ℕ) : PowerSeries ℤ :=
  expand (f p) (hf p) ((1-X)^(g p))
```

### `LocalOrders31.H`

line 82

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def H : AF := euler (localH f g hf)
```

### `LocalOrders31.U`

line 83

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def U : AF := euler (localU f g hf)
```

### `LocalOrders31.H_unit`

line 85

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem H_unit (p : ℕ) : coeff 0 (localH f g hf p) = 1
```

### `LocalOrders31.U_unit`

line 88

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem U_unit (p : ℕ) : coeff 0 (localU f g hf p) = 1
```

### `LocalOrders31.inverse`

line 91 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem inverse : U f g hf * H f g hf = 1
```

### `LocalOrders31.prime_power`

line 97 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    H f g hf (p^(f p*k)) = ((g p).multichoose k : ℤ) ∧
    U f g hf (p^(f p*k)) = (-1 : ℤ)^k * (g p).choose k
```

### `LocalOrders31.excluded`

line 105 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem excluded {p e : ℕ} (hp : p.Prime) (h : ¬f p ∣ e) :
    H f g hf (p^e) = 0 ∧ U f g hf (p^e) = 0
```

### `LocalOrders31.table`

line 111 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem table : EulerTable (H f g hf) (U f g hf)
```

### `LocalOrders31.sign`

line 118 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem sign (r n : ℕ) :
    0 ≤ ((-1 : AF)^(r+2) * (U f g hf * (1-H f g hf)^(r+2))) n
```

### `LocalOrders31.weight`

line 124

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def weight (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p / f p
```

### `LocalOrders31.weight_add`

line 126 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem weight_add (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    weight f a + weight f b ≤ weight f (a*b)
```

### `LocalOrders31.weight_pos`

line 145 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem weight_pos (n : ℕ) (hn : n ≠ 1) (hh : H f g hf n ≠ 0) : 1 ≤ weight f n
```

### `LocalOrders31.exterior_support`

line 162 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem exterior_support (r n : ℕ) (hne : (U f g hf * (1-H f g hf)^r) n ≠ 0) :
    r ≤ weight f n
```

### `LocalOrders31.Correct`

line 169

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def Correct (A : AF) : Prop := ∀ n, A n ≠ 0 → ∀ p, f p ∣ n.factorization p
```

### `LocalOrders31.correct_mul`

line 171 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem correct_mul {a b : AF} (ha : Correct f a) (hb : Correct f b) :
    Correct f (a*b)
```

### `LocalOrders31.correct_euler`

line 189 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem correct_euler {P : ℕ → PowerSeries ℤ}
    (exc : ∀ p e, p.Prime → ¬f p ∣ e → euler P (p^e) = 0) : Correct f (euler P)
```

### `LocalOrders31.exterior_degrees`

line 208 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem exterior_degrees (r : ℕ) : Correct f (U f g hf * (1-H f g hf)^r)
```

### `LocalOrders31.degree`

line 236

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def degree : Kind → ℕ
  | .principal | .ramified => 1
  | .inert => 2
  | .turn => 3
```

### `LocalOrders31.slots`

line 241

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def slots : Kind → ℕ
  | .principal => 6
  | .ramified | .inert => 3
  | .turn => 2
```

### `LocalOrders31.massInv`

line 248

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
def massInv (k : Kind) (t : ℤ) : ℤ :=
  match k with
  | .principal | .turn => (1-t)^2
  | .inert => 1-t^2
  | .ramified => 1-t
```

### `LocalOrders31.sextic`

line 254 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem sextic (k : Kind) (t : ℤ) :
    massInv k t * GaoParity31.inv k t ^ 2 = (1 - t ^ degree k) ^ slots k
```

### `LocalOrders31.sextic_exterior`

line 258 · printed

```lean
variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)
theorem sextic_exterior (k : ℕ → Kind) (r : ℕ) :
    let f' := fun p => degree (k p)
    let g' := fun p => slots (k p)
    let h' : ∀ p, f' p ≠ 0 := fun p => by dsimp [f']; cases k p <;> decide
    let u := U f' g' h'
    let a := H f' g' h'
    u * a = 1 ∧
    (∀ n, 0 ≤ ((-1 : AF)^(r+2) * (u * (1-a)^(r+2))) n) ∧
    Correct f' (u * (1-a)^r) ∧ (∀ n, (u * (1-a)^r) n ≠ 0 → r ≤ weight f' n)
```
