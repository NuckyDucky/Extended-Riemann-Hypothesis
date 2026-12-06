# Weighted Dottie disk proofs on Lean 4.35

The isolated modules retain the original rational sample certificate,
local signed-boundary proof, and equivalence between the existence of
weighted samples and nonvanishing on the closed disk. The separately
named audit keeps the original proof that Dedekind RH supplies the
weighted cover. The reverse implication still depends on Hu’s native
Hecke zero-free proof above `7/8`.

The scopes keep their historical module owners outside the shared Lake
configuration. The Windows replay used Lean `v4.35.0` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. All eight named axiom
reports use only `propext`, `Classical.choice`, and `Quot.sound`.
`plan.json` identifies the exact archive bytes, the 65 public proof
inputs, the three scoped sources, and their associated receipts.

From this directory, verify the published files with `sha256sum -c
payload.sha256`. For a new replay, use the pinned public project at
`250ac3fab270fe318201d61abc0ac75a5e742a76` with its matched Mathlib cache.
Build the three named public import roots and keep the scoped objects
in a separate directory. The following commands assume a Bash shell
and run from that public project’s root.

```sh
set -euo pipefail
lake build +DedekindMixedThetaCompletedRings:olean +DottieRationalContour:olean +DottieRationalWeight:olean
scope=/path/to/stable-weighted-dottie-scope
obj=$(mktemp -d)
export LEAN_SYSROOT="$(lake env lean --print-prefix)"
export LEAN_PATH="$obj:$(lake env printenv LEAN_PATH)"
driver=verification/stable-prime-horn-all-ranks/ReplayOne.lean
for module in DedekindWeightedDottieSamples DedekindWeightedDottieCompleteness WeightedDottieForwardAudit; do
  "$LEAN_SYSROOT/bin/lean" -j1 -M5000 --root="$scope/source" -o "$obj/$module.olean" "$scope/source/$module.lean"
  ERH_BATCH_MODULE="$module" ERH_BATCH_OLEAN="$obj/$module.olean" \
    "$LEAN_SYSROOT/bin/lean" -j1 -M5000 "$driver"
done
```
