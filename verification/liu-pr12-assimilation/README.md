# Additive Liu PR12 assimilation

Pinned source: https://github.com/liubaiying101/extended-riemann-hypothesis-totally-real-CM/pull/12 at `254a97f8bcce66a678bc1a3c28b86c629b8415e9`. The native baseline is `2da4ea73eb65c3f2dbce606afa36e34188c264e6`, with Lean 4.35.0 unchanged. These are candidate source snapshots; no provider theorem is accepted by copying files. The original Apache-2.0 license and README attribution are retained in upstream/.

## Interfaces to pursue

* Arbitrary-field analytic lane: `New.General.Analytic.abs_dedekindVonMangoldtCoeff_le`, `abs_dedekindZetaRieszRemainder_sub_le`, `osb_dedekindZetaRieszRemainder_of_natOSB`, and `dedekindZetaZerosOnLine_of_natOSB`. Compare exact normalized coefficients and weights to our Gaussian finite-window and centered-prime bounds. A signed Riesz bound is not automatically a Gaussian bound; investigate a proved transfer.
* Galois descent: `Lib.AramataBrauer.aramataBrauer_entire` and the existing native `FieldTarget` and `DedekindLiuCMTransfer` interfaces. `StatementBridge.lean` attempts a native theorem connecting the exact public statement type to our critical-strip proposition.
* Hecke/idelic theta lane: Euler products, continuations at one, lattice theta estimates, local characters and Artin reciprocity; compare with the continuous character, Frobenius-return and mixed-theta machinery.
* Arithmetic lane: congruence-restricted split-prime estimates, the determinant inequality, field/place data, and odd/dyadic Brumer–Stark assembly and length bounds. Examine which hypotheses admit transport/generalization. Do not rule out the non-CM or sextic application based merely on current upstream theorem scope.

## Verification

The manifest identifies every retained source blob. The workflow captures the selected lexical source closure from the pinned upstream checkout; three independent native Mathlib-only probes (including the statement bridge) and five separate upstream source-build/axiom/replay jobs test candidate interfaces. Dependency caches are not accepted as proof certificates. No 4.37 object enters the 4.35 search path. Any failed port, export, audit or replay remains a blocker with logs. A passed named probe is not permission to import the whole source tree. Actual native proof reuse requires exact type matching, compatible source or verified proof transport, independent replay and complete axiom audit under the native build.

All existing sources, historical results, lockfiles and theorem roots remain intact. The original source snapshots are intentionally outside all native Lake library roots.
