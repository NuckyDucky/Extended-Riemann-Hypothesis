# Mixture31

[Back to the index](../README.md)

Current source · `7d21b731565a71a9468a313b6eb06822319ee22f939b840acb1b28906df7aef9`

9 source declarations · 7 axiom reports per check

## Producer checks

* [cube/Mixture31.lean](../../cube/Mixture31.lean) · latest for this path
  * [Log](../../cube/Mix1.log) · 0 warnings
  * Receipt SHA256 `c3c66f815a111671d9b066ef0d97753d3291b54dee0a1f09735157f3b9555b0f`
  * Object SHA256 `9073b84efc978b9179ffa5afd2e863b49b1683432dbf71e1e5f8f273393906f7`

## Direct imports

* [CubeBase31](CubeBase31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.CubeData.Dom`

[line 8](../../cube/Mixture31.lean#L8)

```lean
def Dom (f g : ArithmeticFunction ℝ) : Prop := ∀ n, 0 ≤ f n ∧ f n ≤ g n
```

### `E31.CubeData.Dom.mul`

[line 10](../../cube/Mixture31.lean#L10) · printed

```lean
theorem Dom.mul {f g k l : ArithmeticFunction ℝ} (h : Dom f g) (t : Dom k l) :
    Dom (f*k) (g*l)
```

### `E31.CubeData.Dom.pow`

[line 18](../../cube/Mixture31.lean#L18) · printed

```lean
theorem Dom.pow {f g : ArithmeticFunction ℝ} (h : Dom f g) (j : ℕ) :
    Dom (f^j) (g^j)
```

### `E31.CubeData.at_prime_mul`

[line 29](../../cube/Mixture31.lean#L29)

```lean
theorem at_prime_mul {f g : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (hp : p.Prime) :
    (f*g) p = f p + g p
```

### `E31.CubeData.at_prime_pow`

[line 35](../../cube/Mixture31.lean#L35) · printed

```lean
theorem at_prime_pow {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) (j : ℕ) : (f^j) p = j * f p
```

### `E31.CubeData.admissible`

[line 46](../../cube/Mixture31.lean#L46) · printed

```lean
variable (D : CubeData)
theorem admissible (v w : ℕ) (hv : 2*w ≤ v) :
    Dom (D.u^(v+w)) (D.coeff false ^ v * D.coeff true ^ w)
```

### `E31.CubeData.optimal`

[line 58](../../cube/Mixture31.lean#L58) · printed

```lean
variable (D : CubeData)
theorem optimal {p : ℕ} (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (v w : ℕ) :
    (∀ n, (D.u^(v+w)) n ≤ (D.coeff false ^ v * D.coeff true ^ w) n) ↔ 2*w ≤ v
```

### `E31.CubeData.rotation_second`

[line 78](../../cube/Mixture31.lean#L78) · printed

```lean
variable (D : CubeData)
theorem rotation_second (t x : ℝ) (h : 2/3 ≤ t) (ht : t ≤ 1) :
    1 ≤ 2*t - 1 + 2*(1-t)*x^2 + 2*(t+(1-t)*x)^2
```

### `E31.CubeData.rotation_first`

[line 85](../../cube/Mixture31.lean#L85) · printed

```lean
variable (D : CubeData)
theorem rotation_first (t r : ℝ) (hr : 0 ≤ r) :
    2*r ≤ 2*(t+(1-t)*(-r)) ↔ 2*r/(1+r) ≤ t
```
