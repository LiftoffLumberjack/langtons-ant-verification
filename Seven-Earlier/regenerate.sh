#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/ant7calc.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp k.cpp scan.cpp seed tab.py certificates.py markers.py "$tmp"
cd "$tmp"
"${CXX:-c++}" -std=c++17 -O3 k.cpp -o generator
for n in -18 -17 -16 -15 -14 -13 -4; do ./generator "$n"; done
python3 certificates.py
for i in 18 17 16 15 14 13 4; do
 cmp "$root/Case$i.lean" "Case$i.lean"
 echo "Matched Case$i.lean"
done
"${CXX:-c++}" -std=c++17 -O3 scan.cpp -o scan
./scan >scan.log
cmp "$root/scan.log" scan.log
echo "Matched scan.log"
python3 markers.py >markers.log
cmp "$root/markers.log" markers.log
echo "Matched markers.log"
