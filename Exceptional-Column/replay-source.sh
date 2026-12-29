#!/bin/sh
# Independent replay from sources. No network or prebuilt project modules.
set -eu
cd "$(dirname "$0")"
if command -v shasum >/dev/null 2>&1;then
 shasum -a 256 -c SHA256SUMS
else
 sha256sum -c SHA256SUMS
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/lean-column.XXXXXXXX")
out=$(cd "$out" && pwd)
trap 'rm -rf "$out"' EXIT
run_stage() {
 sh stage.sh "$out" "$@"
}
run_stage base
first() {
 run_stage paths 16 17 15 14 7 6 0 1 2 3 4 5 8 9 10 11 12 13 && run_stage fin FnRowsA
}
second() {
 run_stage fin FnRowsB && run_stage paths 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35
}
third() {
 run_stage proof && run_stage cover && run_stage plain ColCombine ColClassification
}
case "${JOBS:-2}" in
 1) first;second;third;;
 2) first & a=$!
    failed=0
    second && third || failed=1
    wait "$a" || failed=1
    test "$failed" = 0;;
 3) first & a=$!
    second & b=$!
    failed=0
    third || failed=1
    wait "$a" || failed=1
    wait "$b" || failed=1
    test "$failed" = 0;;
 *) echo "JOBS must be 1, 2 or 3";exit 1;;
esac
run_stage plain ColAll FnResult Column
run_stage plain ColumnAudit > "$out/audit"
cat "$out/audit"
if command -v python3 >/dev/null 2>&1; then python3 -B verify-audit.py "$out/audit"; fi
if grep -F 'sorryAx' "$out/audit";then exit 1;fi
echo "Complete column classification and audit passed."
