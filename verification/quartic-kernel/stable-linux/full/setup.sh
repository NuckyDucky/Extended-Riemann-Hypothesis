#!/usr/bin/env bash
set -euo pipefail

repo=$1
phase=$2
shard=${3-}
scratch="${RUNNER_TEMP:?}/quartic-toolchain"
mkdir -p "$scratch"

if ! command -v lean >/dev/null 2>&1; then
  curl --fail --silent --show-error --location --retry 3 -o "$scratch/elan.tar.gz" \
    https://github.com/leanprover/elan/releases/download/v4.3.0/elan-x86_64-unknown-linux-gnu.tar.gz
  (cd "$scratch" && echo '0c71472fa3ac34871dc1e2539993cca222d7656b42a1469f8f8c97c22f9adab2  elan.tar.gz' | sha256sum --check)
  tar -xzf "$scratch/elan.tar.gz" -C "$scratch"
  "$scratch/elan-init" -y --default-toolchain none
  echo "$HOME/.elan/bin" >> "${GITHUB_PATH:?}"
  export PATH="$HOME/.elan/bin:$PATH"
fi

cd "$repo"
lean --version | tee "$scratch/lean-version.txt"
grep -F 'Lean (version 4.35.0,' "$scratch/lean-version.txt"
grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$scratch/lean-version.txt"
runner='verification/quartic-kernel/stable-linux/full/replay_shards.py'
selector=(--phase "$phase")
if [[ -n "$shard" ]]; then
  selector+=(--shard "$shard")
fi
python3 "$runner" mathlib-imports --repo "$repo" "${selector[@]}" > "$scratch/mathlib-imports.txt"
mapfile -t imports < "$scratch/mathlib-imports.txt"
[[ ${#imports[@]} -gt 0 ]]
lake exe cache get "${imports[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679'
