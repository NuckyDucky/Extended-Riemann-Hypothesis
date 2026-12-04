#!/usr/bin/env bash
set -uo pipefail
ulimit -c 0

name=${!#}
if [[ ! $name =~ ^DottiePairedRow[1-9][0-9]*\.lean$ ]]; then
  exit 2
fi

attempts="${STABLE_DOTTIE_RUN_LOGS:?}/${name%.lean}"
sha256sum "$name" > "$attempts.source.sha256"
grep -F "  $name" "${STABLE_DOTTIE_ROWS:?}" | sha256sum --check || exit 1

lean=${STABLE_DOTTIE_LEAN:?}
memory=${STABLE_DOTTIE_MEMORY_LIMIT:?}
retry_memory=${STABLE_DOTTIE_RETRY_LIMIT:?}
header=()
if [[ -n ${STABLE_DOTTIE_HEADER-} ]]; then
  header=("--incr-load=$STABLE_DOTTIE_HEADER")
fi

first="$attempts.$memory.log"
"$lean" "-M$memory" "${header[@]}" "$@" > "$first" 2>&1
status=$?
if { [[ $status == 134 ]] && grep -Fxq \
    "libc++abi: terminating due to uncaught exception of type lean::memory_exception: excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)" "$first"; } ||
    { [[ $status == 1 ]] && grep -Fq '(kernel) excessive memory consumption detected' "$first" &&
      [[ $(grep -c 'error:' "$first") -eq 1 ]]; }; then
  exec 9>"$STABLE_DOTTIE_RUN_LOGS/memory-retry.lock"
  flock -x 9 || exit $?
  second="$attempts.$retry_memory.log"
  "$lean" "-M$retry_memory" "${header[@]}" "$@" > "$second" 2>&1
  status=$?
  cat "$second"
else
  cat "$first"
fi
exit "$status"
