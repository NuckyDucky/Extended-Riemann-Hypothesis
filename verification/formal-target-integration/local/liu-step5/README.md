# Liu recovery and Step 5

The December 10 native run exhausted its import graph on Lean 4.35.0. Its 13,543 modules comprise 5,516 Liu sources, 8,025 Tau Ceti sources and two bridge modules. It compiled 2,990, encountered 433 direct compile failures and marked 10,120 modules blocked by dependencies. All 82 successful source repairs passed independent kernel replay. The four successful named-root audits cover ten declarations. The overall acceptance flag is false. [Frozen release](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/releases/tag/liu-native-recovery-20261210-011435-20261210-033403) · [Named declarations, source pins and failing closures](../../evidence/liu-step5-20261210/intake.json)

| Named root with audit and replay | What was checked |
| --- | --- |
| `Statements` | Three statement definitions |
| `StatementBridge` | Three conditional transports of statements |
| `New.Analytic.Defs` | Positivity of the ideal von Mangoldt weight and its value at a positive power of a prime ideal |
| `Lib.BrumerStark.Defs` | Two algebraic identities for the CM involution and the ray class construction |

Nine named roots were blocked, including `Main`, the split-prime count, main inequality, one-sided bound and unconditional Brumer–Stark assembly. The source-and-object catalog covers all 2,990 compiled modules. Every row gives the provider, upstream path and blob where available, original and effective source hashes, native object hash, repair diff hash where applicable, and recovered imports. The original archive also carries uncompiled sources and diagnostics. Use the compiler and Mathlib pins in the intake when interpreting native objects. [Searchable catalog](../../evidence/liu-step5-20261210/compiled.tsv)

## Imported arithmetic

Eighteen unchanged Liu and Tau Ceti modules form the complete internal import closure of the analytic definitions, rational higher-prime-power bounds, and finite cyclic crossing constants. The port runner compiles the selected sources, checks the named declarations in the integration modules and replays each exact object with the existing LeanChecker driver. The finite crossing constant counts group elements and supplies an auxiliary prime coprime to a prescribed integer. Relating those counts to a distribution of field primes requires additional arithmetic. [Rebuild](replay.py) · [Intake and extraction](recovery.py)

* **Norms and twists.** For every number field in the supplied target and every rational index, the sum of Liu's untwisted ideal von Mangoldt weights over its nonzero ideals of that norm equals the project's rational Dedekind coefficient. At a positive prime power `p^k`, a prime ideal of residue degree `f | k` contributes `f log p` times the twist evaluated at its `k/f`-th power. Off the prime powers the sum vanishes. For any real ideal twist bounded in absolute value by one, the absolute coefficient is bounded by the untwisted coefficient. The actual Liu crossing reading lies between zero and twice the rational von Mangoldt weight. The proof reuses the project's rational ideal-power fibers. [Norm and character comparisons](LiuSplitComparison.lean)
* **Complete splitting.** For a rational prime in a Galois field, the locally scoped expansion of Liu's finite-place predicate agrees with the project's prime-ideal count. Both residue degree and ramification index are retained. The equivalence also covers ramified primes. The replay runner checks the upstream source bytes and the two finite-place abbreviations. This use of the definition does not require a compiled split-prime counting root. [Splitting equivalence](LiuSplitComparison.lean)
* **Two different remainders.** For integer `n ≥ 1`, the sharp prefix of Liu's crossing weights is `n(n+1) [Roff(n+1) − Roff(n) + log(n+1) − log n]`. The fixed asymptotic constant cancels. The changing logarithmic center contributes the displayed increment. An upper bound on each of two readings alone does not upper-bound their difference. [Integer-step theorem](LiuStepFive.lean)
* **Cost of higher powers.** For any weights `0 ≤ a(j) ≤ 1/j`, deleting the nonprime terms of the finite sum of `(Λ_B(j) − Λ_L(j))a(j)` incurs a signed contribution in `[−2[L:ℚ] log 4, 2[B:ℚ] log 4]`. This holds at every cutoff. A sharp prefix has a different weight. [Ramp theorem](LiuStepFive.lean)
* **Actual cell support.** A primitive twelfth root is fixed by the commutator, so it belongs to both fields of the restricted tower. At a completely split prime above 3 the residue field contains a root of exact order 12. All splitting primes in either field are therefore 1 modulo 12 at every cell endpoint `m ≥ 6`. The sextic overlap primes 47 and 59 make zero contribution to both products on this cover. Primes congruent to 1 still require the field-specific splitting test. [Support proof](Step5PrimeSupport.lean)

## The remaining Step 5 estimate

For a cell `(m/2,m]`, let `C_F(k)` count its completely split primes above the integer threshold `k`. With `d_F = [F:ℚ]`, the centered upper-field cell score minus the centered lower-field score equals

```text
Σ_{0 ≤ k < m} (log(k+1) − log k) (d_B C_B(k) − d_L C_L(k)).
```

Lean uses `log 0 = 0`, so the zero-th increment contributes zero. Any common upper bound `E_m` for the signed count across the thresholds gives a cell upper bound `E_m log m`. For the original tower, beyond both discriminant cutoffs, this is the historical relative nonsplit cell. Its positive part must have weighted area at most `exp(κ U)` on cofinally many windows `[U,(1+δ)U]` for every `0 < κ < 1/2`, with a fixed positive `δ` for each field and `κ`. A uniform suffix bound is one sufficient route. The exact sum also permits cancellation across thresholds. [Suffix theorems](LiuStepFive.lean) · [Historical cell identity](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindRelativeNonsplitArea.lean) · [Cofinal quantifiers](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindPrimeAreaFinite.lean)

| Route | Reusable result | Remaining calculation |
| --- | --- | --- |
| Ordered split counts on the restricted tower | Exact suffix formula, modulo-12 support, Abel summation, scalar GCD and attained lattice minimum | Bound the signed suffix sum or its positive area on a growing sequence of windows. A terminal upper bound and interior lower bounds have different signs in forward Abel summation. Track entries and exits of primes as the cell moves. |
| Abelian base first | The commutator-fixed base embeds in a cyclotomic field. The repository supplies the rational Dirichlet strip statement used by the archived sharp prefix. | Extend its four-character computation to the full character family of this base. Prove the aggregate complete-splitting identity and the sharp error estimate. This still leaves the nonabelian upper field. |
| Liu's split-prime count and analytic route | Full identification of splitting predicates and norm coefficients, plus the exact reciprocal difference above | Verify the field, modulus and zero-free hypotheses and obtain sufficient control of the signed mass. The archived lower bound samples one congruence class in one dyadic interval. Its denominator includes the modulus. |
| Cylinder or lattice estimates | Historical regrouping of green ranks, finite sextic Abel bounds, and an exact minimum equal to the lower-only prime product | Establish a bound for the actual restricted tower, with its own coefficients, window overlaps and endpoints. A finite sextic pair saving cannot be assigned to these other fields. |

The archived sharp prefix is `O(x^t)` for `1/2 < t < 1` under its stated Dirichlet premise. The field-level adapter supplies that premise for the rational characters in the repository. The Liu split-prime count additionally requires an embedded Galois field containing the specified cyclotomic field, `16 | q₀`, an intersection condition and two Hecke zero-free conditions. Its one-sided remainder theorem takes its own field data with a totally-real-or-CM condition on the designated auxiliary field. [Sharp four-character prefix](../../../../validation/alpoge-super-zeta/gaussian-prime-windows/GaussianSharpRationalPrefix.lean) · [Dirichlet adapter](../../../../validation/prime-cylinder/DirichletFieldApplications.lean) · [Liu split count](../../../liu-pr12-assimilation/upstream/src/New/Reduction/SplitPrimeCount.lean) · [One-sided bound](../../../liu-pr12-assimilation/upstream/src/New/Reduction/OneSidedBound.lean)

## Reuse the recovery

Extract the frozen release to a fresh directory. The following commands verify the inventory or materialize the complete source closure of a compiled module. The TSV records Windows object hashes. The replay route compiles sources for the host on the pinned toolchain. The verified source closure for any of the other 2,990 candidates can be extracted by the same command.

```text
python recovery.py index <extracted-release> <new-catalog-directory>
python recovery.py extract <extracted-release> <new-source-directory> TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
```
