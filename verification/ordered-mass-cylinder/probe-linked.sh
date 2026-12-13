#!/usr/bin/env bash
# No fake provider and no broad historical rebuild. Preserve genuine compiler diagnostic.
set -euo pipefail
base=verification/ordered-mass-cylinder
out="$1"
mkdir -p "$out/linked-objects"
export LEAN_PATH="$out/linked-objects:${LEAN_PATH:-}"
lean --version > "$out/linked-lean-version.txt"
for mod in OrderedMassCore OrderedMassCapacity CylinderAllocationBridge DottiePaintBridge; do
  set +e
  lean -j1 --root="$PWD/$base" -DwarningAsError=true -o "$out/linked-objects/$mod.olean" "$base/$mod.lean" > "$out/$mod.link.log" 2>&1
  code=$?
  set -e
  if [ "$code" != 0 ]; then
    cat "$out/$mod.link.log"
    printf '%s\n' "$mod exit $code" > "$out/linked-blocker.txt"
    exit "$code"
  fi
  python3 "$base/verify_axioms.py" "$base/$mod.lean" "$out/$mod.link.log"
  ERH_BATCH_MODULE="$mod" ERH_BATCH_OLEAN="$out/linked-objects/$mod.olean" lean -j1 verification/stable-prime-horn-all-ranks/ReplayOne.lean > "$out/$mod.link.replay.log" 2>&1
  test "$(cat "$out/$mod.link.replay.log")" = "KERNEL_REPLAY $mod"
done
# Deliberate unsolved-goal diagnostic; not a proof and no .olean output.
set +e
lean -j1 "$base/GoalProbe.lean" > "$out/GoalProbe.log" 2>&1
code=$?
set -e
cat "$out/GoalProbe.log"
printf 'Goal probe exit %s; inspect actual Lean goal.\n' "$code" > "$out/goal-probe-status.txt"
