#!/bin/sh
# Optional. These are proposal generators. Lean rechecks their output.
set -eu
cd "$(dirname "$0")"
src="$PWD"
out=$(mktemp -d "${TMPDIR:-/tmp}/column-data.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
cp tools/* "$out/"
cd "$out"
python3 -B profiles.py
python3 -B FnGen.py column.csv
"${CXX:-c++}" -std=c++17 -O3 CvGenerate.cpp -o CvGenerate
for y in 10 22 38; do ./CvGenerate "$y"; done
python3 -B CvGenerate.py
"${CXX:-c++}" -std=c++17 -O3 ColGenerate.cpp -o ColGenerate
./ColGenerate curves.csv
count=0
for p in ColTails.lean FnRowsA.lean FnRowsB.lean Cv10.lean Cv22.lean Cv38.lean ColPath*.lean; do
 cmp "$p" "$src/Lean/$p"
 count=$((count+1))
done
test "$count" = 42
echo "All $count generated modules reproduced byte for byte."
