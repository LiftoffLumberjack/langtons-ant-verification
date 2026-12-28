#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
version=$("$LEAN" --version)
echo "$version"
case "$version" in
 *"version 4.19.0,"*) ;;
 *) echo 'Please use Lean 4.19.0.' >&2; exit 1;;
esac
case "${JOBS:-1}" in
 1|2|4) ;;
 *) echo 'JOBS must be 1, 2 or 4.' >&2; exit 1;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
compile_module() {
  echo "Building $1"
  "$LEAN" -s 65536 -o "$build/$1.olean" "$1.lean"
}
for mod in Core Atlas Grid DataEven DataOdd Test Motion Marks Sound Distinct Theorem Period Refinements Highway Escape Boundary Mirror Symbol; do
  compile_module "$mod"
done
echo 'The four table checks may each take several minutes.'
wait_for_checks() {
  failed=0
  for pid in $pids; do wait "$pid" || failed=1; done
  if [ "$failed" = 1 ]; then exit 1; fi
  pids=''
  count=0
}
pids=''
count=0
for mod in CheckEvenA CheckOddA CheckEvenB CheckOddB; do
  compile_module "$mod" &
  pids="$pids $!"
  count=$((count+1))
  if [ "$count" = "${JOBS:-1}" ]; then wait_for_checks; fi
done
wait_for_checks
for mod in Certificate Family Relative Audit; do
  compile_module "$mod"
done
echo 'All 26 modules passed.'
if [ "${WITH_WORD:-1}" = 1 ]; then
  word_mode=portable
  . ./tools/word-replay.sh
fi
