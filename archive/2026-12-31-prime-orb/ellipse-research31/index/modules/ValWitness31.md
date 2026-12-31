# ValWitness31

[Back to the index](../README.md)

Current source · `fdcd9b7f06f7dacb1180097298de08fa37134d0557665939e1044aed90121ff2`

2 source declarations · 2 axiom reports per check

## Producer checks

* [mass/witness/ValWitness31.lean](../../mass/witness/ValWitness31.lean) · latest for this path
  * [Log](../../mass/witness/Check3.log) · 0 warnings
  * Receipt SHA256 `8130c133b4550ab5298c232656a160a3a0c1d8154cd0e8cd74a0f6fda6ee1a23`
  * Object SHA256 `e1d1e9f35358f2518fa6694558d6436c0f0086d221c9b0abf38e4b072b70da4d`

## Direct imports

* [Eps31](Eps31.md)
* `Mathlib.Tactic.Linarith`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.ValWitness.epsilon_pow`

[line 7](../../mass/witness/ValWitness31.lean#L7) · printed

```lean
theorem epsilon_pow (p j : ℕ) : epsilon (p^j) = (epsilon p)^j
```

### `E31.ValWitness.exists_prime`

[line 12](../../mass/witness/ValWitness31.lean#L12) · printed

```lean
theorem exists_prime {n : ℕ} (hn : 0 < n) (he : epsilon n = -1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p n)
```
