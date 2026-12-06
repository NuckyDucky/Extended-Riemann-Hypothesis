# Complete splitting at 59

The full original `SplitAt59.lean` independently replayed on Lean 4.35.
The cubic roots modulo 59 are 4, 13, and 42. The prime splits completely
in the discriminant −23 sextic, and a primitive twelfth root of unity
prevents complete splitting in a rational Galois field at the same prime.
The two supporting modules retain the original `Eligible` and `Green`
definitions and the original displayed-three criterion.

`plan.json` pins the three prerequisite proof objects and the checked
source blocks. The seven named reports use only `propext`,
`Classical.choice`, and `Quot.sound`. Verify the packaged files with
`sha256sum -c payload.sha256`.

With the matching `CylinderPrimePairArithmetic`, `NonCMFieldDescent`,
and `SexticTraceArea` objects and their checked import closures on
`LEAN_PATH`, run this Bash recipe from the repository root. The recipe
uses the same Lean 4.35 release and places the three objects in a fresh
directory.

```sh
set -euo pipefail
scope=verification/stable-split-at-59/source
driver=verification/stable-prime-horn-all-ranks/ReplayOne.lean
obj=$(mktemp -d)
export LEAN_PATH="$obj:${LEAN_PATH:?load the checked prerequisite objects}"
for module in PrimeHornPrefixEnvelope PrimeCylinderAudit SplitAt59; do
  lean -j1 -M5000 --root="$scope" -o "$obj/$module.olean" "$scope/$module.lean"
  ERH_BATCH_MODULE="$module" ERH_BATCH_OLEAN="$obj/$module.olean" lean -j1 -M5000 "$driver"
done
```
