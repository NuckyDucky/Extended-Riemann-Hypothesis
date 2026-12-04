#!/usr/bin/env bash
set -euo pipefail

control=$(realpath "$(dirname "${BASH_SOURCE[0]}")")
provider=$(realpath "${1:?expected verified native provider directory}")
right_band=$(realpath "${2:?expected right-band proof directory}")
band_source=$(realpath "${3:?expected right-band source}")
transfer_source=$(realpath "${4:?expected unchanged transfer source}")
work="${5:?expected new isolated output directory}"
: "${LEAN_SYSROOT:?expected the pinned Linux stable release}"
: "${CANONICAL_LEAN_PATH:?expected the audited package and right-band prerequisites path}"
python3 "$control/native_gate.py" transfer-inputs "$provider" "$right_band" "$band_source"
[[ "$(basename "$band_source")" == RayHeckeRightBand.lean ]]
[[ "$(basename "$transfer_source")" == HeckeSevenEighthsTransfer.lean ]]
version=$("$LEAN_SYSROOT/bin/lean" --version)
[[ "$version" == *'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'* ]]
ram=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
(( ram >= 10 * 1024 * 1024 ))
mkdir "$work"
work=$(realpath "$work")
export LEAN_NUM_THREADS=1
export LEAN_PATH="$work:$provider/objects:$right_band/objects:$CANONICAL_LEAN_PATH"
ERH_BATCH_MODULE=RayHeckeRightBand ERH_BATCH_OLEAN="$right_band/objects/RayHeckeRightBand.olean" \
  "$LEAN_SYSROOT/bin/lean" -j1 -M5000 --tstack=65536 "$control/ReplayOne.lean" > "$work/right-band.replay.log" 2>&1
grep -Fx 'KERNEL_REPLAY RayHeckeRightBand' "$work/right-band.replay.log"
"$LEAN_SYSROOT/bin/lean" -j1 -M5000 --tstack=65536 "--root=$(dirname "$transfer_source")" \
  -o "$work/HeckeSevenEighthsTransfer.olean" "$transfer_source" > "$work/transfer.build.log" 2>&1
ERH_BATCH_MODULE=HeckeSevenEighthsTransfer ERH_BATCH_OLEAN="$work/HeckeSevenEighthsTransfer.olean" \
  "$LEAN_SYSROOT/bin/lean" -j1 -M5000 --tstack=65536 "$control/ReplayOne.lean" > "$work/transfer.replay.log" 2>&1
grep -Fx 'KERNEL_REPLAY HeckeSevenEighthsTransfer' "$work/transfer.replay.log"
python3 "$control/native_gate.py" transfer-result "$work" "$transfer_source" "$provider/native-proof-receipt.json"
