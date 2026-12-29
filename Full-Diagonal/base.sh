#!/bin/sh
# Called with an empty output directory. Build the pinned proofs through Conclusion.
set -eu
cd "$(dirname "$0")"
export ODD_MODULES=${1:?Supply absolute output directory}
test -d "$ODD_MODULES"
printf '%s\n' '7e15e384e523a9855410e8b1c4286f73b56038ebafc8134cedccce767a5a4ead  Ant-Integer-Diagonal.zip' | shasum -a 256 -c -
tmp=$(mktemp -d "${TMPDIR:-/tmp}/odd-base.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
unzip -q Ant-Integer-Diagonal.zip -d "$tmp"
cd "$tmp/Integer-Diagonal"
shasum -a 256 -c SHA256SUMS
unset PRIOR_OLEANS
cat >> replay.sh <<'APPEND'

cp "$out"/*.olean "$ODD_MODULES"/
if [ "${FAST:-0}" = 1 ];then
 for m in Seven Ant13 Contact Colors Segment Rows Fold LookupCore Highway FiniteKernel; do
   cp "$out/$m.o" "$ODD_MODULES"/
 done
fi
APPEND
WITH_TIMING=${WITH_TIMING:-1} sh replay.sh
