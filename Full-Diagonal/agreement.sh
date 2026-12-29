#!/bin/sh
# Called after FullDiagonal.lean. LEAN_PATH includes an absolute path to its modules.
set -eu
cd "$(dirname "$0")"
root="$PWD"
out=$(mktemp -d "${TMPDIR:-/tmp}/ant-agree.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean_exec=${LEAN:-lean}
cd Lean
for m in Classify Query Agreement Divergence;do
  echo "Building $m"
  "$lean_exec" -j2 -s 65536 -o "$out/$m.olean" "$m.lean"
done
"$lean_exec" -j2 -s 65536 AuditAgreement.lean
echo 'PASS. Certified classifier and exact initial agreement.'
if [ "${CHECK_PROGRAMS:-0}" = 1 ];then
  python3 -B "$root/tools/querycheck.py"
fi
if [ "$#" -gt 0 ];then
  "$lean_exec" -j2 -s 65536 --run Query.lean -- "$@"
fi
