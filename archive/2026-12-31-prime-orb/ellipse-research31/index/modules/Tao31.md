# Tao31

[Back to the index](../README.md)

Current source · `4a5efab0198c72f28955b9b628c2d3ef052c194c20bd86c8ed8e467c7bb92cc7`

21 source declarations · 7 axiom reports per check

## Producer checks

* [tao/Tao31.lean](../../tao/Tao31.lean) · latest for this path
  * [Log](../../tao/Check2.log) · 0 warnings
  * Receipt SHA256 `900ef2b3be4174aea2aab65eea066cb68a6bd3a1a7df1a1e027c8dc4a0575b30`
  * Object SHA256 `b01bab9f5ed19a0ac6547bd3f4997141d84c9237e840ff9f398ab9f5c5bfdeaf`

## Direct imports

* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Data.Nat.Choose.Sum`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Tao.run`

[line 12](../../tao/Tao31.lean#L12)

```lean
def run : List ℂ → (ℕ → ℂ) → ℕ → ℂ
  | [], f, n => f n
  | z::zs, f, n => run zs f (n+1) - z * run zs f n
```

### `E31.Tao.eval`

[line 16](../../tao/Tao31.lean#L16)

```lean
def eval (zs : List ℂ) (w : ℂ) : ℂ := (zs.map fun z => w-z).prod
```

### `E31.Tao.cost`

[line 17](../../tao/Tao31.lean#L17)

```lean
def cost (zs : List ℂ) : ℝ := (zs.map fun z => 1+‖z‖).prod
```

### `E31.Tao.cost_pos`

[line 19](../../tao/Tao31.lean#L19)

```lean
theorem cost_pos (zs : List ℂ) : 0 < cost zs
```

### `E31.Tao.run_add`

[line 26](../../tao/Tao31.lean#L26)

```lean
theorem run_add (zs : List ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    run zs (fun k => f k + g k) n = run zs f n + run zs g n
```

### `E31.Tao.run_sum`

[line 32](../../tao/Tao31.lean#L32)

```lean
theorem run_sum {ι : Type*} (zs : List ℂ) (s : Finset ι) (f : ι → ℕ → ℂ) (n : ℕ) :
    run zs (fun k => ∑ i ∈ s, f i k) n = ∑ i ∈ s, run zs (f i) n
```

### `E31.Tao.run_mode`

[line 38](../../tao/Tao31.lean#L38)

```lean
theorem run_mode (zs : List ℂ) (b w : ℂ) (n : ℕ) :
    run zs (fun k => b * w^k) n = b * w^n * eval zs w
```

### `E31.Tao.eval_root`

[line 47](../../tao/Tao31.lean#L47)

```lean
theorem eval_root {zs : List ℂ} {z : ℂ} (h : z ∈ zs) : eval zs z = 0
```

### `E31.Tao.signal`

[line 56](../../tao/Tao31.lean#L56)

```lean
def signal {ι : Type*} (s : Finset ι) (b z : ι → ℂ) (r w : ℂ) (k : ℕ) :=
  r*w^k + ∑ i ∈ s, b i * z i ^ k
```

### `E31.Tao.isolate`

[line 59](../../tao/Tao31.lean#L59) · printed

```lean
theorem isolate {ι : Type*} (zs : List ℂ) (s : Finset ι) (b z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ∈ zs) (r w : ℂ) (n : ℕ) :
    run zs (signal s b z r w) n = r*w^n*eval zs w
```

### `E31.Tao.run_bound`

[line 67](../../tao/Tao31.lean#L67) · printed

```lean
theorem run_bound (zs : List ℂ) (f : ℕ → ℂ) (n : ℕ) {M : ℝ}
    (h : ∀ k ≤ zs.length, ‖f (n+k)‖ ≤ M) :
    ‖run zs f n‖ ≤ M * cost zs
```

### `E31.Tao.certificate`

[line 84](../../tao/Tao31.lean#L84) · printed

```lean
theorem certificate {ι : Type*} (zs : List ℂ) (s : Finset ι) (b z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ∈ zs) (r w : ℂ) {M : ℝ}
    (h : ∀ k ≤ zs.length, ‖signal s b z r w k‖ ≤ M) :
    ‖r‖ * ‖eval zs w‖ ≤ M * cost zs
```

### `E31.Tao.separation`

[line 92](../../tao/Tao31.lean#L92)

```lean
theorem separation (zs : List ℂ) (w : ℂ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ z ∈ zs, q * (1+‖z‖) ≤ ‖w-z‖) :
    q ^ zs.length * cost zs ≤ ‖eval zs w‖
```

### `E31.Tao.noisy_disk`

[line 107](../../tao/Tao31.lean#L107) · printed

```lean
theorem noisy_disk {ι : Type*} (zs : List ℂ) (s : Finset ι) (b z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ∈ zs) (r : ℂ) {ρ M ε : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ x ∈ zs, ‖x‖ ≤ ρ) (Y : ℕ → ℂ)
    (hY : ∀ k ≤ zs.length, ‖Y k‖ ≤ M)
    (hε : ∀ k ≤ zs.length, ‖signal s b z r 1 k - Y k‖ ≤ ε) :
    ‖r‖ * ((1-ρ)/(1+ρ))^zs.length ≤ M+ε
```

### `E31.Tao.jet`

[line 133](../../tao/Tao31.lean#L133)

```lean
def jet (z : ℂ) (j n : ℕ) : ℂ := (n.choose j : ℂ)*z^(n-j)
```

### `E31.Tao.jet_lower`

[line 135](../../tao/Tao31.lean#L135)

```lean
theorem jet_lower (z : ℂ) (j n : ℕ) :
    jet z (j+1) (n+1) - z * jet z (j+1) n = jet z j n
```

### `E31.Tao.run_cons_right`

[line 145](../../tao/Tao31.lean#L145)

```lean
theorem run_cons_right (zs : List ℂ) (z : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    run (z::zs) f n = run zs (fun k => f (k+1) - z*f k) n
```

### `E31.Tao.jet_zero`

[line 154](../../tao/Tao31.lean#L154) · printed

```lean
theorem jet_zero (z : ℂ) (j n : ℕ) :
    run (List.replicate (j+1) z) (jet z j) n = 0
```

### `E31.Tao.jet_expand`

[line 163](../../tao/Tao31.lean#L163)

```lean
theorem jet_expand (z w : ℂ) {n d : ℕ} (h : n ≤ d) :
    (∑ j ∈ range (d+1), (w-z)^j * jet z j n) = w^n
```

### `E31.Tao.alternating`

[line 181](../../tao/Tao31.lean#L181) · printed

```lean
theorem alternating (z : ℂ) (hz : z ≠ 1) (d : ℕ) {n : ℕ} (h : n ≤ d) :
    let r := (-1-z)^d / (1-z)^d
    r + (∑ j ∈ range d, ((-1-z)^j-r*(1-z)^j) * jet z j n) = (-1:ℂ)^n
```

### `E31.Tao.jet_many`

[line 194](../../tao/Tao31.lean#L194) · printed

```lean
theorem jet_many (z : ℂ) {j d : ℕ} (h : j < d) (n : ℕ) :
    run (List.replicate d z) (jet z j) n = 0
```
