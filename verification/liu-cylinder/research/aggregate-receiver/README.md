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

Trace (`AggregateReceiverTrace.lean` writes `AggregateReceiver-names.txt`):
- `aggregate_excess`: 63 project constants. OpenAI modules Primes.{Band, Dirichlet, DirichletAPI, Round.Statement, Scale}.
- `zero_free_of_aggregate`: 150 project constants. Adds DedekindZeta, Primes.Frob and the Place definitions.
- Both: 0 forbidden names, and Mathlib `RiemannHypothesis` is not reached.
