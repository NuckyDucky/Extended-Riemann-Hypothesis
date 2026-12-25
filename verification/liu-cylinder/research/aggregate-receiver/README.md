# Aggregate one-sided receiver

Independent ERH work, 25 December 2026.

Route B (`DerivedReceiver.field_of_test`) asks for no prime excess in each nonidentity element of the derived subgroup, separately. Its proof only uses the *sum* of their residues, which equals a nonnegative zero multiplicity. This folder replaces the per-class test with one test on the average.

| Result | Statement | Status |
|---|---|---|
| `primeAnalytic_avg` | An average of `PrimeAnalytic` weights with a common degree is `PrimeAnalytic`, with averaged residues. | VERIFIED |
| `aggregate_excess` | Nonnegative real part of the residue sum on the real segment (1/2, 1), plus a nonzero residue sum at some ρ in the strip, give frequent `BandExcess` of the average weight at every base q > 1. | VERIFIED |
| `zero_free_of_aggregate` | `AggregateNoExcess K` ⇒ the continuation of ζ_K has no zero with 1/2 < Re z < 1. | VERIFIED |

`AggregateNoExcess K` means: there is q > 1 such that for every `ScaleParams` P, eventually on `Scale.large q P` there is no band excess in the average of `primeWeight g` over the nonidentity g in the derived subgroup.

Hypotheses, each stated in the exact form of an existing kernel-checked result (revision-work 2ff8ef7e, older toolchain; those modules are not built for Lean 4.37 here):
- `SelectionEngine`: `FieldTarget.OrbitSpread.selects` composed with OpenAI's `Gaussian.explicit`.
- `RoundStatement`: OpenAI's proposition, proved there as `round_statement`.
- `OrderIdentity K`: the conclusion of `NonidentityResidues.sum_eq_order`. The Dirichlet pin enters here.
- `FrobAnalytic K`: OpenAI's `frobAnalytic`.

Check: Lean 4.37.0 with the shared Mathlib and `unified20/lib`. Standard axioms only.

## Discharged in one Lean 4.37 environment (`AggregateDischarge.lean`)

| Result | Statement | Status |
|---|---|---|
| `selectionEngine` | `SelectionEngine`, from `FieldTarget.OrbitSpread.selects` and OpenAI's `Gaussian.explicit` | VERIFIED |
| `roundStatement` | `RoundStatement`, from OpenAI's `round_statement` | VERIFIED |
| `orderIdentity_of_baseRH` | `BaseRH K ⇒ OrderIdentity K`: `sum_eq_order` re-proved with RH for the abelian base `K^{[G,G]}` as an explicit hypothesis, in place of the pinned `alpoge_base_rh` | VERIFIED |
| `zero_free_of_aggregate_base` | `FrobAnalytic K ∧ BaseRH K ∧ AggregateNoExcess K ⇒` no zero of ζ_K with 1/2 < Re z < 1 | VERIFIED |

`BaseRH K` is `DedekindZetaRH (base K)` with `IsDedekindZeta` unfolded, so the pin's `alpoge_base_rh` inhabits it unchanged. `FrobAnalytic K` is discharged by `FrobDischarge.lean` (below). One hypothesis remains: `BaseRH K`, the abelian layer.

The modules this needed had no Lean 4.37 objects and were built here. Sources, hashes and the build method are in `BUILD437.md` and `build437/`. The OpenAI sources compiled with no edits.

Trace (`AggregateDischargeTrace.lean` writes `AggregateDischarge-names.txt`): 0 forbidden names on all four roots, and Mathlib `RiemannHypothesis` is not reached.
- `selectionEngine`: 14 OpenAI modules (Primes.Gaussian.*, Round.Statement, Select.Dominance, Rectangle, Band, Scale, Dirichlet). Our `OrbitSpread` chain imports OpenAI's `Select.Dominance` normally, for its public lemmas, not through `import all`.
- `roundStatement`: 9 OpenAI modules (Primes.Round.*).
- `orderIdentity_of_baseRH`: 64 OpenAI modules, mostly the Tate-thesis continuation (`Transcendence.Arith.Thesis.*`) and Hecke characters (`Arith.CFT.Hecke*`) behind `existsContinuation` and `frobZeta`.

Trace (`AggregateReceiverTrace.lean` writes `AggregateReceiver-names.txt`):
- `aggregate_excess`: 63 project constants. OpenAI modules Primes.{Band, Dirichlet, DirichletAPI, Round.Statement, Scale}.
- `zero_free_of_aggregate`: 150 project constants. Adds DedekindZeta, Primes.Frob and the Place definitions.
- Both: 0 forbidden names, and Mathlib `RiemannHypothesis` is not reached.

## `FrobAnalytic` discharged (`FrobDischarge.lean`)

| Result | Statement | Status |
|---|---|---|
| `zero_free_of_aggregate_galois` | For a Galois `K : IntermediateField ℚ ℂ`: `BaseRH K ∧ AggregateNoExcess K ⇒` no zero of ζ_K with 1/2 < Re z < 1 | VERIFIED |

OpenAI's `frobAnalytic` needed 48 further modules (class field theory, Hecke characters, Chebotarev). They were built here for Lean 4.37. Eight OpenAI files needed local proof repairs for current Mathlib, with no statement changed; each is published as a diff in `build437/patch-diffs/` and summarized in `BUILD437.md`. Its class field theory input `CFT.Reciprocity` comes from OpenAI's proved `classFieldTheory`, not from an axiom.

Trace (`FrobDischargeTrace.lean` writes `FrobDischarge-names.txt`):
- 3,632 project constants in 156 modules, of which 147 are OpenAI modules.
- 0 forbidden names, and Mathlib `RiemannHypothesis` is not reached.
- Standard axioms only.
