#!/usr/bin/env bash
set -euo pipefail
base=verification/ordered-mass-cylinder
out="$1"
which="$2"
mkdir -p "$out/objects" "$out/source"
cp "$base/"*.lean "$out/source/"
cp lean-toolchain lake-manifest.json "$out/"
lean --version > "$out/lean-version.txt"
git rev-parse HEAD > "$out/commit.txt"
case "$which" in
  0) modules=(OrderedMassCore);;
  1) modules=(OrderedMassCore OrderedMassCapacity);;
  2) modules=(OrderedMassCore OrderedMassCapacity OrderedMassRectangle);;
  3) modules=(OrderedMassCore OrderedMassWeighted);;
  *) exit 2;;
esac
export LEAN_PATH="$out/objects:${LEAN_PATH:-}"
for mod in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true --root="$PWD/$base" -o "$out/objects/$mod.olean" "$base/$mod.lean" 2>&1 | tee "$out/$mod.build.log"
  python3 "$base/verify_axioms.py" "$base/$mod.lean" "$out/$mod.build.log"
  ERH_BATCH_MODULE="$mod" ERH_BATCH_OLEAN="$out/objects/$mod.olean" lean -j1 verification/stable-prime-horn-all-ranks/ReplayOne.lean 2>&1 | tee "$out/$mod.replay.log"
  test "$(cat "$out/$mod.replay.log")" = "KERNEL_REPLAY $mod"
done
(cd "$out" && find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS)
printf 'FORMAL_WORKER_KERNEL_REPLAY_COMPLETE %s\n' "$which"
