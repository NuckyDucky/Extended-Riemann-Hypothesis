# PowerRead31

[Back to the index](../README.md)

Archived source revision · `5f6aeff9fc232f64fa629d558ea78037ab177ccc879753e8d313380a86b3465c`

11 source declarations · 9 axiom reports per check

## Producer checks

* Original path `tools/area-powers/PowerRead31.lean` · archived bytes at `C:\Users\nucky\ERH-Local\work\lean-research-engine\.data\projects\source\5f\5f6aeff9fc232f64fa629d558ea78037ab177ccc879753e8d313380a86b3465c` · archived version
  * [Log](../../tools/area-powers/Check1.log) · 3 warnings
  * Receipt SHA256 `e273fb0d5d3da37e6e4e2f9b4e5d916721936d2954d3beafe75ab7f6284040e7`
  * Object SHA256 `2cb4b159328883a219ab58b7d70d477afa2c619d35b041dcc945be311aba9ab6`

## Direct imports

* [TiltRead31](TiltRead31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.S`

line 6

```lean
def S (p : ℕ) : ℝ :=
  if p=23 then 0 else (hits (power (byCylinder p) 1) (true,0) : ℝ) * Real.log p / 6
```

### `E31.PairedArea.R`

line 9

```lean
def R (θ : ℝ) (p j : ℕ) := Real.sqrt (negArea θ (p^j))
```

### `E31.PairedArea.six_table`

line 11 · printed

```lean
theorem six_table : ∀ g : G,
    hits (power g 3) e = hits (power g 1) e + 2*hits (power g 1) (false,1) ∧
    hits (power g 2) e = hits (power g 1) e + 3*hits (power g 1) (true,0) ∧
    hits (power g 6) e = 6 ∧
    hits (power g 1) e + 2*hits (power g 1) (false,1) + 3*hits (power g 1) (true,0) = 6
```

### `E31.PairedArea.I_hits`

line 19 · printed

```lean
theorem I_hits {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    I (p^(k+1)) = (hits (power (byCylinder p) (k+1)) e:ℝ)*Real.log p/6
```

### `E31.PairedArea.T_hits`

line 23 · printed

```lean
theorem T_hits {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    T (p^(k+1)) = (hits (power (byCylinder p) (k+1)) (false,1):ℝ)*Real.log p/6
```

### `E31.PairedArea.I_powers`

line 28 · printed

```lean
theorem I_powers {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    I (p^3)-I p = 2*T p ∧ I (p^2)-I p = 3*S p ∧ I (p^6) = Real.log p ∧
    3*S p = Real.log p - I p - 2*T p
```

### `E31.PairedArea.T_powers`

line 44 · printed

```lean
theorem T_powers {p : ℕ} (hp : p.Prime) :
    T (p^2) = T p ∧ T (p^3) = 0 ∧ T (p^6) = 0
```

### `E31.PairedArea.reader`

line 51 · printed

```lean
theorem reader (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (p j : ℕ) :
    R θ p j = 2*(1-θ)*I (p^j) + 2*(2+θ)*T (p^j)
```

### `E31.PairedArea.power_gaps`

line 56 · printed

```lean
theorem power_gaps {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) :
    R θ p 1 - R θ p 3 = 6*θ*T p ∧
    R θ p 2 - R θ p 1 = 6*(1-θ)*S p ∧
    R θ p 6 = 2*(1-θ)*Real.log p
```

### `E31.PairedArea.recover_three`

line 66 · printed

```lean
theorem recover_three {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ < 1) (hne : θ ≠ 0) :
    let t := (R θ p 1 - R θ p 3)/(6*θ)
    let s := (R θ p 2 - R θ p 1)/(6*(1-θ))
    t = T p ∧ s = S p ∧ Real.log p - 2*t - 3*s = I p
```

### `E31.PairedArea.ramified_reader`

line 78 · printed

```lean
theorem ramified_reader (θ : ℝ) (j : ℕ) :
    R θ 23 (j+1) = |1-θ| * Real.log 23 ∧
    I (23^(j+1)) = Real.log 23 / 2 ∧ T (23^(j+1)) = 0 ∧ S 23 = 0
```
