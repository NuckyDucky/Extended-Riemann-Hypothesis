#!/usr/bin/env bash
set -euo pipefail
target="$1"
out="$2"
root="$PWD/verification/heat-landau-application"
mkdir -p "$out/objects" "$out/logs" "$out/source"
export LEAN_PATH="$out/objects:${LEAN_PATH:-}"
for mod in "${@:3}" "$target"; do
  src="$root/$mod.lean"
  if [[ ! -f "$src" ]]; then
    src="$PWD/verification/external-research/lean/$mod.lean"
  fi
  if [[ "$mod" == "CylinderPlanimeter" ]]; then
    src="$PWD/verification/cylinder-painting-research/CylinderPlanimeter.lean"
  fi
  cp "$src" "$out/source/"
  lean -j1 -M10000 --tstack=400000 -DwarningAsError=true -DautoImplicit=false \
    --root="$(dirname "$src")" -o "$out/objects/$mod.olean" "$src" \
    2>&1 | tee "$out/logs/$mod.build.log"
  python3 verification/ordered-mass-cylinder/verify_axioms.py "$src" "$out/logs/$mod.build.log" \
    | tee "$out/logs/$mod.axioms.log"
  ERH_BATCH_MODULE="$mod" ERH_BATCH_OLEAN="$out/objects/$mod.olean" \
    lean -j1 -M10000 --tstack=400000 verification/stable-prime-horn-all-ranks/ReplayOne.lean \
    2>&1 | tee "$out/logs/$mod.replay.log"
  test "$(cat "$out/logs/$mod.replay.log")" = "KERNEL_REPLAY $mod"
done
git rev-parse HEAD > "$out/commit.txt"
cp lean-toolchain lake-manifest.json "$out/"
(cd "$out" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS)
echo "APPLICATION_PASS $target"
