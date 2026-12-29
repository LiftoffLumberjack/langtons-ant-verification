#!/bin/sh
# Rebuild the self-contained project, or supply the matching base .olean files.
set -eu
cd "$(dirname "$0")"
root=$PWD
lean_exec=${LEAN:-lean}
"$lean_exec" --version
"$lean_exec" --version | grep -F 'version 4.19.0,' >/dev/null
printf '%s\n' '7e15e384e523a9855410e8b1c4286f73b56038ebafc8134cedccce767a5a4ead  Ant-Integer-Diagonal.zip' | shasum -a 256 -c -
tmp=$(mktemp -d "${TMPDIR:-/tmp}/ant-five.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
out="$tmp/modules"
mkdir "$out"
if [ -z "${COMPILED_BASE:-}" ]; then
  echo 'Rebuilding bundled dependencies through Conclusion and Footprint'
  unzip -q Ant-Integer-Diagonal.zip -d "$tmp"
  (cd "$tmp/Integer-Diagonal"
   shasum -a 256 -c SHA256SUMS
   printf '\ncp "$out"/*.olean "$KEEP_MODULES"/\n' >> replay.sh
   unset PRIOR_OLEANS
   KEEP_MODULES="$out" WITH_TIMING=0 sh replay.sh)
else
  test -f "$COMPILED_BASE/Conclusion.olean"
  echo 'Using matching prebuilt Integer-Diagonal modules. All new modules start clean.'
  cp "$COMPILED_BASE"/*.olean "$out"/
fi
export LEAN_PATH="$out"
cd "$root/Lean"
build() {
  echo "Building $1"
  "$lean_exec" -j2 -s 65536 -o "$out/$1.olean" "$1.lean"
}
for mod in DecoderCore ScheduleLink Scanner Observation Recording FiveTape Four Six Shapes Negative Nonnegative Ten Whole Limit NoUniform Clock Phase Witness Keys; do build "$mod";done
for mod in InverseEven InverseOdd InverseEarliereven InverseEarlierodd InverseIsolated; do build "$mod";done
build Optimal
build ReadTape
"$lean_exec" -j2 -s 65536 AuditReadout.lean
echo 'PASS: ten starts, five starts, exact cut and three-gap obstruction'
cd "$root"
if [ -n "${RECORDINGS:-}" ];then
  echo 'Reading R/L samples. Output columns are board,cut,ten-start board'
  "$lean_exec" -j2 -s 65536 --run Lean/ReadTape.lean "$RECORDINGS"/*.txt
fi
if [ "${CHECK_TAPES:-0}" = 1 ];then
  python3 -B tools/raw_check.py
fi
