# Prime Horn Dottie depth on Lean 4.35

The original proofs relate the Dottie disk scale to right-band coverage,
show that sufficiently deep disks miss a fixed input to the right of
the line, and recover the conjugate paint channels. An error smaller
than the reference norm gives a strict boundary margin on the actual
class square. For every fixed height `T`, all depths beyond a threshold
that may depend on `T` have the original signed-boundary certificate.

The isolated source keeps these proof bodies byte for byte. The outer-edge
zero-free cutoff and the ensuing join bounds use the separate native Hu
proof and are outside this scope. The twelve named reports use only
`propext`, `Classical.choice`, and `Quot.sound`.

`plan.json` lists the exact retained archive blocks and five direct
project proof inputs. `prerequisites.json` pins the full set of 1,181
checked project inputs at `0660255661d18e4e458f5983100ae331c1939edb`,
including the isolated weighted disk certificate. From this directory,
verify the staged files with `sha256sum -c payload.sha256`.

With those checked inputs on `LEAN_PATH`, run this Bash recipe from the
repository root using the pinned Lean 4.35 release and its matched Mathlib.

```sh
set -euo pipefail
scope=verification/stable-prime-horn-dottie-depth/source
driver=verification/stable-prime-horn-all-ranks/ReplayOne.lean
obj=$(mktemp -d)
export LEAN_PATH="$obj:${LEAN_PATH:?load the checked prerequisite objects}"
lean -j1 -M3500 --root="$scope" -o "$obj/PrimeHornDottieDepth.olean" "$scope/PrimeHornDottieDepth.lean"
ERH_BATCH_MODULE=PrimeHornDottieDepth ERH_BATCH_OLEAN="$obj/PrimeHornDottieDepth.olean" lean -j1 -M3500 "$driver"
```
