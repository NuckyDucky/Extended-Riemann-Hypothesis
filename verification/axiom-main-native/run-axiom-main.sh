#!/usr/bin/env bash
set -euo pipefail

control=$(realpath "$(dirname "${BASH_SOURCE[0]}")")
repo=$(realpath "${1:?expected stable project checkout}")
checkpoint=$(realpath "${2:?expected authenticated original ZIP}")
verdict=$(realpath "${3:?expected accepted stable-kernel verdict ZIP}")
work=${4:?expected new output directory}
mode=${5:-proof-prefix}
case "$mode" in
  preflight|transport-prefix|transport-full|finish) ;;
  *) echo "Expected preflight, transport-prefix, transport-full or finish" >&2; exit 2 ;;
esac

if [[ "$mode" != finish ]]; then mkdir "$work"; fi
work=$(realpath "$work")
python3 "$control/axiom_main_gate.py" sources
if [[ "$mode" == preflight ]]; then
  python3 "$control/native_gate.py" unpack "$checkpoint" "$verdict" "$work/input" --audit-only
  exit 0
fi

[[ "$(uname -sm)" == 'Linux x86_64' ]]
[[ "$(cat "$repo/lean-toolchain")" == 'leanprover/lean4:v4.35.0' ]]
mkdir -p "$work/logs" "$work/objects/DedekindZetaZeroFree/Nonvanishing/Mellin/Quantitative"
export LEAN_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
cd "$repo"
export LEAN_SYSROOT
LEAN_SYSROOT=$(lake env lean --print-prefix)
export PATH="$LEAN_SYSROOT/bin:$PATH"
if [[ "$mode" == finish ]]; then
  lean --version | cmp "$work/lean-version.txt" -
else
  lean --version | tee "$work/lean-version.txt"
fi
grep -Fx 'Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)' \
  "$work/lean-version.txt"

admit() {
  local disk memory
  disk=$(df -k --output=avail "$work" | tail -1)
  memory=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
  printf '%s diskKiB=%s memAvailableKiB=%s\n' "$1" "$disk" "$memory" | tee -a "$work/phase.txt"
  (( disk >= $2 * 1024 * 1024 && memory >= $3 * 1024 * 1024 ))
}

if [[ "$mode" != finish ]]; then
  admit before-cache 5 10
  lake exe cache get Mathlib.NumberTheory.NumberField.DedekindZeta
fi
[[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]]
git diff --exit-code -- lakefile.toml lake-manifest.json lean-toolchain
export LEAN_PATH="$work/objects"
for path in "$repo"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$path" ]]; then LEAN_PATH="$LEAN_PATH:$path"; fi
done

replay() {
  local name=$1
  ERH_BATCH_MODULE="$name" ERH_BATCH_OLEAN="$work/objects/${name//./\/}.olean" \
    lean -j1 "-M$2" --tstack=65536 "$control/ReplayOne.lean" > "$work/logs/$name.replay.log" 2>&1
  grep -Fx "KERNEL_REPLAY $name" "$work/logs/$name.replay.log"
}
build() {
  local name=$1
  local relative=${name//./\/}
  lean -j1 "-M$2" --tstack=65536 "--root=$control" -o "$work/objects/$relative.olean" \
    "$control/$relative.lean" > "$work/logs/$name.build.log" 2>&1
}

if [[ "$mode" != finish ]]; then
  build AxiomDedekindStableChallenge 6500
  replay AxiomDedekindStableChallenge 6500
  python3 "$control/native_gate.py" unpack "$checkpoint" "$verdict" "$work/input"
  admit before-standalone-proof-stream 3 12
  stream_args=()
  if [[ "$mode" == transport-full ]]; then stream_args+=(--full-stream); fi
  mkdir "$work/quarantine"
  set +e
  python3 "$control/axiom_main_gate.py" stream "$work/input" "${stream_args[@]}" | \
    /usr/bin/time -v -o "$work/logs/transport.resources.txt" \
    lean -j1 -M11500 --tstack=65536 --run "$control/AxiomMainNativeReplay.lean" \
      proof-stdin "$work/objects/AxiomDedekindTransportedProof.olean" "$work/quarantine" \
      > "$work/logs/transport.log" 2>&1
  transport_status=("${PIPESTATUS[@]}")
  set -e
  python3 - "$work/quarantine/transport-status.json" "${transport_status[@]}" <<'PY'
import json,sys
with open(sys.argv[1], 'x') as target:
    json.dump({'accepted': False, 'streamExitCode': int(sys.argv[2]),
               'transportExitCode': int(sys.argv[3])}, target, indent=2)
    target.write('\n')
PY
  transport_failed=0
  for status in "${transport_status[@]}"; do
    if (( status != 0 )); then transport_failed=1; fi
  done
  candidate="$work/quarantine/AxiomDedekindTransportedCandidate.olean"
  if [[ -f "$candidate" ]]; then
    # A candidate is deliberately distinct from the accepted provider. On the
    # mismatch path, attempt an exact-object replay and preserve its result.
    replay_attempted=false
    candidate_status=125
    if (( transport_failed != 0 )) && admit before-candidate-independent-replay 2 12; then
      replay_attempted=true
      set +e
      timeout --signal=TERM --kill-after=30s 30m env \
        LEAN_PATH="$work/quarantine:$LEAN_PATH" \
        ERH_BATCH_MODULE=AxiomDedekindTransportedCandidate ERH_BATCH_OLEAN="$candidate" \
        lean -j1 -M10500 --tstack=65536 "$control/ReplayOne.lean" \
        > "$work/quarantine/candidate-independent-replay.log" 2>&1
      candidate_status=$?
      set -e
      if (( candidate_status == 0 )) && ! grep -Fx \
          'KERNEL_REPLAY AxiomDedekindTransportedCandidate' "$work/quarantine/candidate-independent-replay.log"; then
        candidate_status=1
      fi
    fi
    python3 - "$work/quarantine/candidate-independent-replay.json" "$replay_attempted" "$candidate_status" <<'PY'
import json,sys
with open(sys.argv[1], 'x') as target:
    attempted = sys.argv[2] == 'true'
    code = int(sys.argv[3])
    json.dump({'accepted': False, 'attempted': attempted, 'exitCode': code if attempted else None,
               'independentCandidateReplayPassed': attempted and code == 0,
               'providerIssued': False}, target, indent=2)
    target.write('\n')
PY
    python3 "$control/hygiene_checkpoint.py" seal "$repo" "$work"
  elif (( transport_failed == 0 )); then
    echo 'The hygiene transport succeeded without preserving its candidate checkpoint.' >&2
    exit 1
  fi
  if (( transport_failed != 0 )); then
    echo 'The exact transport gate failed; only quarantined diagnostic evidence is retained.' >&2
    exit 1
  fi
  grep -F AXIOM_MAIN_ORIGINAL_NATIVE_TYPE "$work/logs/transport.log"
  admit before-standalone-independent-replay 2 12
  replay AxiomDedekindTransportedProof 10500
  python3 "$control/axiom_main_gate.py" seal-transport "$work" "${stream_args[@]}"
  exit 0
fi

python3 "$control/axiom_main_gate.py" verify-transport "$work"
admit before-main-public-entry-replay 2 10
quantitative='DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing'
build "$quantitative" 6500
replay "$quantitative" 9000
build DedekindZetaZeroFree.Main 6500
replay DedekindZetaZeroFree.Main 9000
lean -j1 -M6500 --tstack=65536 "$control/AuditAxiomMain.lean" > "$work/logs/audit.log" 2>&1
python3 "$control/axiom_main_gate.py" issue "$work"

