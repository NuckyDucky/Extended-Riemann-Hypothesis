#!/usr/bin/env bash
set -euo pipefail

phase=${1:?Use export, checkpoint, or replay.}
evidence=${PROBE_EVIDENCE:?Set PROBE_EVIDENCE to the evidence directory.}
mkdir -p "$evidence"
evidence=$(realpath "$evidence")
script=$(realpath "$(dirname "${BASH_SOURCE[0]}")/receipt.py")
export_file="$evidence/HeckeSevenEighths.ndjson"
scratch=$(mktemp -d "${RUNNER_TEMP:-/tmp}/hu-proof-$phase.XXXXXXXX")
milestone=initialization
before=$(date -u +'%Y-%m-%dT%H:%M:%SZ')
resources="$scratch/resources.log"
touch "$resources"

finish() {
  code=$?
  trap - EXIT
  python3 "$script" phase "$evidence/$phase-phase.json" "$phase" "$milestone" \
    "$code" "$before" "$resources" || code=1
  rm -rf -- "$scratch"
  exit "$code"
}
trap finish EXIT

hu_revision=c77efa9237c4635ed61933fbca98722c359c984a
mathlib_revision=0493595ecd5da8ef14742febab99728f98e948e8
tauceti_revision=c197d7bdbae257e85d23443c89aa7cd34c13410b
rc3_commit=470d5ce1400764999581fd26d5d72b00d990b0f4
stable_commit=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
asset=lake-cache.tar.zst.part-000
asset_bytes=1592731266
asset_sha=0c54475d31a8ed2a4d9ee3a424a4422e2df73651650800830fe91ff58762214b
manifest_sha=c8b7b27fe884a30718376953159a9accd75f06e106aba81bdd309124a4991842
solution_sha=281c366e32dfe006a005f636cd25c5daf52a06a9138202e4d6dcae60d7125905
roots=(
  HeckeSevenEighths.heckeL_zeroFree
  HeckeSevenEighths.HeckeCharacter
  HeckeSevenEighths.IsUnramifiedAt
  HeckeSevenEighths.primeValue
  HeckeSevenEighths.coeff
)
libraries=(.lake/build/lib/lean vendor/class-field-theory/.lake/build/lib/lean .lake/packages/TauCeti/.lake/build/lib/lean)
export LEAN_NUM_THREADS=1

preflight() {
  local label=$1 disk_gib=$2 ram_gib=$3 available_kib memory_kib
  available_kib=$(df --output=avail -k "$scratch" | tail -n 1 | tr -d ' ')
  memory_kib=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
  printf '%s: diskKiB=%s memoryKiB=%s diskFloorGiB=%s memoryFloorGiB=%s\n' \
    "$label" "$available_kib" "$memory_kib" "$disk_gib" "$ram_gib" | tee -a "$resources"
  (( available_kib >= disk_gib * 1024 * 1024 && memory_kib >= ram_gib * 1024 * 1024 ))
}

toolchain() {
  local version=$1 commit=$2
  mkdir -p "$scratch/elan-install"
  curl --fail --silent --show-error --location --retry 3 \
    -o "$scratch/elan-install/elan.tar.gz" \
    https://github.com/leanprover/elan/releases/download/v4.3.0/elan-x86_64-unknown-linux-gnu.tar.gz
  (cd "$scratch/elan-install" &&
    echo '0c71472fa3ac34871dc1e2539993cca222d7656b42a1469f8f8c97c22f9adab2  elan.tar.gz' | sha256sum --check &&
    tar -xzf elan.tar.gz)
  export ELAN_HOME="$scratch/elan-home"
  "$scratch/elan-install/elan-init" -y --no-modify-path --default-toolchain none
  export ELAN_TOOLCHAIN="leanprover/lean4:$version"
  "$ELAN_HOME/bin/elan" toolchain install "$ELAN_TOOLCHAIN"
  bin=$(dirname "$("$ELAN_HOME/bin/elan" which lean)")
  export LEAN_SYSROOT
  LEAN_SYSROOT=$(dirname "$bin")
  export PATH="$bin:$PATH"
  lean_version=$("$bin/lean" --version)
  [[ "$lean_version" == *"version ${version#v}, x86_64-unknown-linux-gnu, commit $commit,"* ]]
  printf '%s\n' "$lean_version" | tee -a "$resources"
}

if [[ "$phase" == export ]]; then
  milestone=resource-preflight
  preflight before-rc3-setup 8 10
  if [[ "${GITHUB_ACTIONS:-}" == true && "${RUNNER_ENVIRONMENT:-}" == github-hosted ]] &&
      (( $(sysctl -n vm.max_map_count) < 262144 )); then
    sudo sysctl -w vm.max_map_count=262144
  fi
  milestone=verify-public-source
  source_root="$scratch/hu-source"
  git init --quiet "$source_root"
  git -C "$source_root" fetch --quiet --depth=1 https://github.com/Rogerhu12/hecke-seven-eighths.git "$hu_revision"
  git -C "$source_root" -c advice.detachedHead=false checkout --quiet --detach FETCH_HEAD
  [[ "$(git -C "$source_root" rev-parse HEAD)" == "$hu_revision" ]]
  [[ "$(cat "$source_root/lean-toolchain")" == 'leanprover/lean4:v4.35.0-rc3' ]]

  milestone=restore-mathlib-cache
  toolchain v4.35.0-rc3 "$rc3_commit"
  preflight before-mathlib-cache 7 10
  export MATHLIB_CACHE_DIR="$scratch/mathlib-packets"
  mkdir -p "$MATHLIB_CACHE_DIR"
  (cd "$source_root" && "$bin/lake" exe cache get)
  [[ "$(git -C "$source_root/.lake/packages/mathlib" rev-parse HEAD)" == "$mathlib_revision" ]]
  [[ "$(git -C "$source_root/.lake/packages/TauCeti" rev-parse HEAD)" == "$tauceti_revision" ]]
  git -C "$source_root" diff --exit-code -- lake-manifest.json lean-toolchain
  find "$MATHLIB_CACHE_DIR" -type f -name '*.ltar' -delete

  milestone=verify-release-cache
  preflight before-hu-cache-download 10 10
  release="$scratch/release"
  cache_root="$scratch/hu-cache"
  mkdir -p "$release" "$cache_root"
  gh release download lake-cache-c77efa9 --repo Rogerhu12/hecke-seven-eighths \
    --dir "$release" --pattern "$asset" --pattern lake-cache-manifest.json
  [[ "$(stat -c %s "$release/$asset")" == "$asset_bytes" ]]
  (cd "$release" && printf '%s  %s\n' "$asset_sha" "$asset" | sha256sum --check)
  (cd "$release" && printf '%s  %s\n' "$manifest_sha" lake-cache-manifest.json | sha256sum --check)
  python3 "$script" manifest "$release/lake-cache-manifest.json" "$hu_revision" "$asset" "$asset_sha"

  milestone=restore-lean-object-parts
  # The release contains Lake outputs unrelated to importing a proof, such as traces and C objects.
  zstd --quiet --decompress --stdout "$release/$asset" |
    python3 "$script" restore "$cache_root" "${libraries[@]}"
  solution="$cache_root/${libraries[0]}/HeckeSevenEighthsSolution.olean"
  printf '%s  %s\n' "$solution_sha" "$solution" | sha256sum --check
  rm -- "$release/$asset"

  milestone=export-five-declarations
  preflight before-targeted-export 5 10
  package_path=$(cd "$source_root" && "$bin/lake" env printenv LEAN_PATH)
  import_path="$cache_root/${libraries[0]}:$cache_root/${libraries[1]}:$cache_root/${libraries[2]}:$package_path"
  (
    ulimit -f $((4 * 1024 * 1024))
    cd "$scratch"
    /usr/bin/time -f 'RC3 exporter peak resident KiB=%M; elapsed=%e s' -a -o "$resources" \
      env LEAN_PATH="$import_path" "$bin/leanexport" HeckeSevenEighthsSolution -- "${roots[@]}" \
      > "$export_file.part"
  )
  milestone=validate-export-and-axioms
  python3 "$script" export "$export_file.part" "$evidence/export-receipt.json" \
    "$release/lake-cache-manifest.json" "$solution_sha" "$rc3_commit" "${roots[@]}"
  mv -- "$export_file.part" "$export_file"
elif [[ "$phase" == replay ]]; then
  milestone=validate-export-identity
  python3 "$script" identity "$export_file" "$evidence/export-receipt.json"
  milestone=install-official-stable-kernel
  preflight before-stable-setup 6 12
  toolchain v4.35.0 "$stable_commit"
  milestone=run-official-stable-kernel
  preflight before-stable-replay 2 12
  checker_status=0
  (cd "$scratch" &&
    /usr/bin/time -f 'Stable checker peak resident KiB=%M; elapsed=%e s' -a -o "$resources" \
      timeout --kill-after=30s 145m env -u LEAN_PATH -u LEAN_SRC_PATH \
      "$bin/leanchecker" --from-export "$export_file") \
    > "$scratch/checker.log" 2>&1 || checker_status=$?
  tail -n 12 "$scratch/checker.log"
  milestone=write-stable-kernel-verdict
  python3 "$script" verdict "$export_file" "$evidence/export-receipt.json" \
    "$evidence/stable-kernel-receipt.json" "$lean_version" "$checker_status" "$scratch/checker.log"
elif [[ "$phase" == checkpoint ]]; then
  milestone=validate-source-export
  python3 "$script" identity "$export_file" "$evidence/export-receipt.json"
  milestone=compress-targeted-export
  preflight before-artifact-compression 2 2
  if ! (ulimit -f $((1024 * 1024)); zstd --quiet -T1 -7 -c "$export_file" > "$scratch/export.zst"); then
    echo 'retained=false' >> "$GITHUB_OUTPUT"
    milestone=compressed-proof-exceeds-1-GiB-or-compression-failed
    exit 0
  fi
  zstd --quiet --test "$scratch/export.zst"
  mv -- "$scratch/export.zst" "$evidence/HeckeSevenEighths.ndjson.zst"
  printf 'artifactBytes=%s artifactSha256=%s\n' \
    "$(stat -c %s "$evidence/HeckeSevenEighths.ndjson.zst")" \
    "$(sha256sum "$evidence/HeckeSevenEighths.ndjson.zst" | cut -d ' ' -f 1)" >> "$resources"
  echo 'retained=true' >> "$GITHUB_OUTPUT"
else
  echo "Unrecognized phase: $phase" >&2
  exit 2
fi
