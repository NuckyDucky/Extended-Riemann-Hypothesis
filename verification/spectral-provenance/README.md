# Spectral construction independence and explicit RH application

## Status and intended use

This package supplies the separate GitHub workflow **Spectral declaration provenance**, on branch `audit/spectral-provenance-20261206`. **Fresh Lean compilation, kernel replay, and declaration-audit acceptance are pending.** The preparation checks were source review and Python/YAML/shell syntax checks; no Lean build was run locally. Each matrix job preserves its own evidence and acceptance status.

The mathematical sources remain unchanged. The source review pin is `388230f992d2b49255e26b648716bc497be9a781`. Fresh reads from `audit/paper-certificate-boundary-20261205` found the same reviewed blob identities for UnitSpectrum, MellinRootPeeling, and SpectralDirichletApplication. The runner checks their exact Git blob identities before execution. It records the checkout commit, runtime, manifest pins, protected source hashes, raw compiler logs, and any supplied existing dependency-build manifest.

The audit package contains:

- `SpectralDependencyAudit.lean`: reusable audit command; imports only `Lean`.
- `run_spectral_audit.py`: execution wrapper for an already prepared pinned environment.
- `build_and_audit.py`: fixed-source build, early auditor compilation, and independent root replay.
- `README.md` and `INDEPENDENT_REVIEW.md`: scope, provenance requirements, and static review.

The workflow runs the core construction and actual imported-RH application control as separate matrix jobs. Their limits are 90 and 180 minutes respectively, with raw evidence retained for 30 days. One failed job does not cancel the other. The mathematical reinforcement workflow has its own branch and concurrency group.

The `sources/` directory contains read-only research copies and Lean API references. It is not a replacement proof source tree and need not be committed or compiled.

## What survives the imported RH application

### 1. The determinant product is a separate construction theorem

Active source: `lean-ideal73/SuperZeta/UnitSpectrum.lean`.

```lean
theorem determinant_product (v : ℂ) :
    Spectrum.coupledDet v = ∏' j, (1 - v / squaredRoot j)
```

Its explicit proof applies `SuperZeta.Ray.coupledDet_eq_tprod` to the internally supplied Dottie and level specifications. The source chain is:

`UnitSpectrum.determinant_product` → `Ray.coupledDet_eq_tprod` → `Factorization.eq_tprod`, together with the complete root classification, simplicity, growth bound, and reciprocal summability.

`Factorization.eq_tprod` is an entire-function factorization argument using disk removal and a logarithmic growth estimate. It does not have an RH hypothesis. Its generic enumeration and analytic premises are discharged in the instantiated unit-spectrum theorem.

### 2. The actual root series is identified with the continued expression

```lean
theorem root_hasSum {s : ℂ} (hs : 1/2 < s.re) (hu : s.re < 1) :
    HasSum (fun j => (squaredRoot j)^(-s)) (continuation s)
```

This fixes coupling one and the open strip `1/2 < Re s < 1`. It supplies convergence and the series value, not merely a definition of `continuation`.

The explicit proof uses `RootBounds.indexed_stieltjes` and `Ray.root_series_reconstruction`. The latter derives the Mellin reconstruction from the proved determinant product and its value on the negative real ray. This is additional mathematical content beyond the definition

```lean
def continuation (s : ℂ) : ℂ :=
  Reference.entireCorrection 1 s + Spectrum.riemannFactor s * riemannZeta (2*s)
```

The separate `continuation_analytic`, `equality_iff_riemann_zero`, and `difference_order` declarations establish analyticity, contact equivalence, and multiplicity transport. They concern the difference between the continued spectrum and its entire correction. They do not assert that the cosine roots are Riemann zeros.

### 3. Mellin root recovery has an independent analytic estimate to check

Active source: `stable-ports/lean/SuperZeta/MellinRootPeeling.lean`.

```lean
theorem relative_error_bound (n : ℕ) {T : ℝ} (hT : 100 ≤ T) :
    ‖residual n T / mode n T - 1‖ ≤
      boundConstant n * ((T+2) * Real.exp (-(angleGap n)*T))

theorem recover_each_root (n : ℕ) :
    Tendsto (fun T : ℝ => residual n T / mode n T) atTop (𝓝 1)

theorem residual_shift_limit (n : ℕ) (h : ℝ) :
    Tendsto (fun T : ℝ => residual n (T+h) / residual n T) atTop
      (𝓝 (Complex.exp (shiftRate n*(h:ℂ))))

theorem read_residual (n : ℕ) : readRoot (residual n) = upper n

theorem recover_from_mellin_alone (n : ℕ) :
    readRoot (successiveReadings n) = upper n
```

Here the angular gap is proved positive and the rank-dependent bound is explicit. The recursion starts from the actual entire Mellin correction and subtracts its own recovered modes; an unknown root is not supplied to the recursion as an input.

The source chain is:

`recover_from_mellin_alone` → `successive_eq_residual` and `read_residual` → `residual_shift_limit` → `recover_each_root` → `relative_error_bound` → the residual decomposition, ordered root angles, tail estimate, and polynomial bound for the ordinary-zeta reference term.

The residual decomposition uses `QuartetShiftContinuation.quarter_identity`. That identity is supplied by local uniform convergence and continuation from the original root-series strip. Its source proof has an actual summable majorant; it does not simply assume a quarter-line root expansion.

The bound `QuarterEuler.zeta_half_bound` has type

```lean
theorem zeta_half_bound {w : ℂ} (hw : w.re=1/2) (hi : w.im ≠ 0) :
    ‖riemannZeta w‖ ≤ 1+2*‖w‖
```

Its inspected proof uses the Euler/floor-kernel integral representation and an absolute-value estimate. It is a size bound on zeta, not a zero-location theorem.

### 4. The application is correctly identified as using imported RH

Active source: `stable-ports/validation/alpoge-super-zeta/SpectralDirichletApplication.lean`.

```lean
theorem spectral_contact_on_quarter_line {s : ℂ}
    (h₀ : 0 < s.re) (h₁ : s.re < 1 / 2)
    (hContact : UnitSpectrum.continuation s = Reference.entireCorrection 1 s) :
    s.re = 1 / 4
```

The inspected proof first converts the contact to `riemannZeta (2*s) = 0`, then calls `ERH.StableCompactDirichlet.zeros_on_line`. The wrapper in `stable-ports/lean/ERH/StableCompactDirichlet.lean` is proved by `_root_.LFunction_eq_zero_re` from the pinned compact Dirichlet package.

The expected actual positive-control path is therefore:

`AlpogeSuperZeta.spectral_contact_on_quarter_line` → `ERH.StableCompactDirichlet.zeros_on_line` → `LFunction_eq_zero_re`.

This is an explicit use of the imported theorem. The audit permits it in this application layer and requires that it be detected when the actual application mode is selected. The construction statements above have separate proof content to inspect.

**Source-review finding:** no problematic RH/GRH call was found in the inspected construction and peeling source chains. This is not yet a completed transitive dependency audit. The prepared job supplies that missing machine-generated evidence, rather than treating a clean `#print axioms` as sufficient.

## Why this audit goes beyond `#print axioms`

At Lean revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `Lean.Util.CollectAxioms` explicitly uses cached axiom sets for imported declarations and stops traversing imported bodies. A proved RH theorem with the ordinary logical axioms can therefore disappear into the same axiom set as the construction proofs.

The new audit instead:

1. Requires a legacy driver with **no `module` header**. The pinned Lean importer loads all transitive private data in this mode. It additionally asserts `importAll = true` for every imported module.
2. Reads constants from `env.checked.get`, traversing each declaration's type, theorem/definition/opaque body, inductive constructors, and recursor rules. It does not use the cached axiom lists to build its graph.
3. Refuses a missing constant or a theorem target whose proof body was not retained.
4. Rejects any core dependency on the named imported zero-location declarations, the entire `ERH.StableCompactDirichlet` namespace, and the relevant RH/GRH proposition constants. The proposition check intentionally prevents an RH-parameterized helper from silently being described as an independent core proof.
5. Reports the shortest labeled declaration path to each forbidden dependency. Labels distinguish a reference in a declaration's type from a reference in its proof/value.
6. Independently collects reachable axioms, checks the standard allowed set, and compares that traversal with Lean's cached axiom result. It does not equate either axiom list with theorem independence.
7. Prints full elaborated target types and kernel expression representations, the relevant mathematical definitions, boundary declarations and proposition definitions, and the complete labeled dependency graph.

The blacklist is deliberately a recorded, reviewable boundary. The result establishes absence of references to that boundary, not a universal semantic theorem that no mathematically equivalent argument could appear under any imaginable new name. Every reachable declaration and owning module remains in the graph so that additional boundaries can be reviewed and added without concealing the evidence.

## Separate-job integration

The GitHub workflow first compiles the audit metaprogram in a small Lean-only prerequisite job. It installs the exact pinned compiler, fetches no Mathlib cache, and builds no project proofs. Both proof jobs require that compilation to succeed and verify their auditor source hash against its receipt. The prerequisite's success establishes that the audit implementation compiles; source builds, root replay, and execution of the actual dependency audit remain required in each proof job.

Use the existing pinned serial owner/closure builder. **Do not build the default repository target.**

For the core audit, prepare:

```text
SuperZeta.UnitSpectrum
SuperZeta.MellinRootPeeling
```

The second root supplies the relevant `CorrectionHighBand` and `Spectrum` modules. The core mode does not import compact `Main` or require rebuilding the Dirichlet proof for its own sake.

For the actual application positive control, additionally prepare:

```text
SpectralDirichletApplication
```

That closure includes the exact compact Dirichlet `Main` source and may reuse the separately authenticated project objects/replay evidence if the surrounding job supports it. Preserve a separate trigger and concurrency group from the finite-height/Hu-provider mathematical job.

Once the relevant objects and `LEAN_PATH` exist:

```sh
python run_spectral_audit.py \
  --repo /path/to/pinned-checkout \
  --out /path/to/fresh-spectral-core-evidence \
  --mode core \
  --lean /path/to/pinned-lean/bin/lean \
  --objects /path/to/verified-project-objects \
  --dependency-provenance /path/to/dependency-build-manifest.json
```

For the complete application control, use a fresh output directory and `--mode with-application`. The two modes report their scope separately. A successful core audit must never be described as having executed the actual application positive control.

The runner compiles only the audit metaprogram and executes a generated driver against the prepared dependency environment. It preserves the caller's `LEAN_PATH`, prepending its own audit object directory and the supplied project object directory. It does not mutate theorem sources, download dependencies, or assert independent kernel replay.

## Expected result files

- `context.json`: exact checkout, protected source hashes, toolchain, dependency pins, input-manifest hash, search path.
- `compile-auditor.log` and `run-audit.log`: complete raw compiler output.
- `RunSpectralDependencyAudit.lean`: exact driver that ran.
- `executions.json`: process arguments, elapsed times, exit codes, log hashes.
- `dependency-report.json`: schema version 1, full target types, target-specific policies and results, shortest dependency paths, axiom sets, definitions and complete graph.
- `accepted.json`: written only after the compiler exits successfully, every requested target has the correct policy and passes, and the expected success marker exists. It records whether the actual application control was included and explicitly states that this runner does not claim independent kernel replay.

If Lean rejects the audit implementation, the compiler log is the result and there is no acceptance file. If a genuine core boundary dependency is found, the JSON report is written before Lean raises the failure, preserving the exact path for diagnosis. Neither failure authorizes weakening a theorem or bypassing the audit.
