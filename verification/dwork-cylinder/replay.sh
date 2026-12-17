#!/usr/bin/env bash
set -euo pipefail
target="${1:?target required}"
out="${2:?output required}"
base=verification/dwork-cylinder
original=verification/cylinder-channels/source
mkdir -p "$out/objects" "$out/source"
out="$(realpath "$out")"
export LEAN_PATH="$out/objects:${LEAN_PATH:-}"
git rev-parse HEAD > "$out/commit.txt"
lean --version > "$out/compiler.txt"
git -C .lake/packages/mathlib rev-parse HEAD > "$out/mathlib.txt"
case "$target" in
  weights) modules=(CylinderDworkWeights) ;;
  prefix-area) modules=(CylinderDworkWeights CylinderDworkPrefix) ;;
  matrix-layer) modules=(CylinderDworkWeights CylinderTwelve CylinderDworkMatrix) ;;
  *) echo "unknown target: $target" >&2; exit 2 ;;
esac
for module in "${modules[@]}"; do
  src="$base/$module.lean"
  if [[ "$module" == CylinderTwelve ]]; then src="$original/$module.lean"; fi
  cp "$src" "$out/source/"
  sha256sum "$out/source/$module.lean" >> "$out/source-sha256.txt"
  lean -j1 -M11000 -DwarningAsError=true --root="$(dirname "$src")" \
    -o "$out/objects/$module.olean" "$src" 2>&1 | tee "$out/$module.build.log"
  python3 verification/ordered-mass-cylinder/verify_axioms.py "$src" "$out/$module.build.log" \
    | tee "$out/$module.axioms.log"
  ERH_BATCH_MODULE="$module" ERH_BATCH_OLEAN="$out/objects/$module.olean" \
    lean -j1 -M11000 --tstack=65536 verification/stable-prime-horn-all-ranks/ReplayOne.lean \
    2>&1 | tee "$out/$module.replay.log"
  grep -Fx "KERNEL_REPLAY $module" "$out/$module.replay.log"
  sha256sum "$out/objects/$module.olean" >> "$out/object-sha256.txt"
done
echo "DWORK_CYLINDER_PASS $target" | tee "$out/result.txt"
