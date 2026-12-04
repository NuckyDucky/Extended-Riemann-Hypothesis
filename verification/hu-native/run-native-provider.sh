#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0

control=$(realpath "$(dirname "${BASH_SOURCE[0]}")")
repo=$(realpath "${1:?expected stable project checkout}")
checkpoint=$(realpath "${2:?expected exact original ZIP}")
receipt=$(realpath "${3:?expected accepted stable-kernel receipt ZIP}")
work="$4"
mode="${5:-native-proof}"
[[ "$mode" == interface || "$mode" == native-proof ]]
[[ "$(cat "$repo/lean-toolchain")" == 'leanprover/lean4:v4.35.0' ]]
mkdir "$work"
work=$(realpath "$work")
mkdir "$work/logs" "$work/objects"
mkdir "$work/objects/DedekindZetaZeroFree"
phase="$work/phase.txt"

preflight() {
  local label=$1 min_disk=$2 min_ram=$3
  local disk ram
  disk=$(df -k --output=avail "$work" | tail -1)
  ram=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
  printf '%s diskKiB=%s memAvailableKiB=%s\n' "$label" "$disk" "$ram" | tee -a "$phase"
  (( disk >= min_disk * 1024 * 1024 && ram >= min_ram * 1024 * 1024 ))
}

export LEAN_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
preflight before-stable-toolchain 8 9
mkdir "$work/elan"
curl --fail --silent --show-error --location --retry 3 \
  -o "$work/elan/elan.tar.gz" https://github.com/leanprover/elan/releases/download/v4.3.0/elan-x86_64-unknown-linux-gnu.tar.gz
(cd "$work/elan" && echo '0c71472fa3ac34871dc1e2539993cca222d7656b42a1469f8f8c97c22f9adab2  elan.tar.gz' | sha256sum --check)
tar -xzf "$work/elan/elan.tar.gz" -C "$work/elan"
export ELAN_HOME="$work/elan-home"
"$work/elan/elan-init" -y --no-modify-path --default-toolchain none
"$ELAN_HOME/bin/elan" toolchain install leanprover/lean4:v4.35.0
cd "$repo"
export LEAN_SYSROOT
LEAN_SYSROOT=$("$ELAN_HOME/bin/lean" --print-prefix)
export PATH="$LEAN_SYSROOT/bin:$PATH"
lean --version | tee "$work/lean-version.txt"
grep -F 'version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,' "$work/lean-version.txt"
(cd "$control" && echo '0d42698e5a89be15ed15ca0eb76d4300f7d82a18ee85b5327bcfcb92125c5a55  HeckeStableChallenge.lean' | sha256sum --check)

preflight before-exact-mathlib-imports 7 9
mapfile -t imports < <(awk '/^public import Mathlib\./{print $3}' "$control/HeckeStableChallenge.lean")
[[ "${#imports[@]}" -eq 6 ]]
lake exe cache get "${imports[@]}" Mathlib.NumberTheory.NumberField.DedekindZeta
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679'
git diff --exit-code -- lakefile.toml lake-manifest.json lean-toolchain
export LEAN_PATH="$work/objects"
for library in "$repo"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$library" ]]; then LEAN_PATH="$LEAN_PATH:$library"; fi
done

named_replay() {
  local module=$1 memory=$2
  ERH_BATCH_MODULE="$module" ERH_BATCH_OLEAN="$work/objects/${module//./\/}.olean" \
    lean -j1 "-M$memory" --tstack=65536 "$control/ReplayOne.lean" > "$work/logs/$module.replay.log" 2>&1
  grep -Fx "KERNEL_REPLAY $module" "$work/logs/$module.replay.log"
}

preflight before-native-challenge 6 9
lean -j1 -M3500 --tstack=65536 "--root=$control" -o "$work/objects/HeckeStableChallenge.olean" \
  "$control/HeckeStableChallenge.lean" > "$work/logs/HeckeStableChallenge.build.log" 2>&1
named_replay HeckeStableChallenge 5000
preflight before-axiom-dedekind-challenge 6 10
/usr/bin/time -v -o "$work/logs/AxiomDedekindStableChallenge.build.resources.txt" \
  lean -j1 -M6500 --tstack=65536 "--root=$control" -o "$work/objects/AxiomDedekindStableChallenge.olean" \
  "$control/AxiomDedekindStableChallenge.lean" > "$work/logs/AxiomDedekindStableChallenge.build.log" 2>&1
named_replay AxiomDedekindStableChallenge 6500

preflight before-authenticated-prefix 5 9
python3 "$control/native_gate.py" unpack "$checkpoint" "$receipt" "$work/input"
python3 "$control/native_gate.py" prefix "$work/input"
preflight before-helper-type-and-body-gate 5 10
/usr/bin/time -v -o "$work/logs/interface.resources.txt" \
  lean -j1 -M5000 --tstack=65536 --run "$control/HuNativeReplay.lean" interface "$work/input/helpers.ndjson" \
  > "$work/interface.log" 2>&1
grep -Fx HU_NATIVE_INTERFACE_AGREEMENT "$work/interface.log"
if [[ "$mode" == interface ]]; then
  echo 'Passed the four-helper native interface gate without attempting full transport.'
  exit 0
fi

preflight before-authenticated-full-export 7 12
python3 "$control/native_gate.py" full "$work/input"
preflight before-native-proof-transport 3 12
/usr/bin/time -v -o "$work/logs/transport.resources.txt" \
  lean -j1 -M11500 --tstack=65536 --run "$control/HuNativeReplay.lean" proof \
    "$work/input/original.ndjson" "$work/objects/HuTransportedProof.olean" > "$work/transport.log" 2>&1
grep -F 'HU_NATIVE_PROOF_REPLAY HuArchived.HeckeSevenEighths.heckeL_zeroFree ' "$work/transport.log"
grep -F 'HU_NATIVE_PROOF_REPLAY HuArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero ' "$work/transport.log"
preflight before-independent-native-proof-replay 2 12
named_replay HuTransportedProof 10500
lean -j1 -M5000 --tstack=65536 "--root=$control" -o "$work/objects/HeckeSevenEighthsSolution.olean" \
  "$control/HeckeSevenEighthsSolution.lean" > "$work/logs/HeckeSevenEighthsSolution.build.log" 2>&1
preflight before-independent-native-entry-replay 2 10
named_replay HeckeSevenEighthsSolution 9000
lean -j1 -M5000 --tstack=65536 "--root=$control" -o "$work/objects/DedekindZetaZeroFree/Main.olean" \
  "$control/DedekindZetaZeroFree/Main.lean" > "$work/logs/DedekindZetaZeroFree.Main.build.log" 2>&1
preflight before-independent-axiom-entry-replay 2 10
named_replay DedekindZetaZeroFree.Main 9000
python3 "$control/native_gate.py" issue "$work"
