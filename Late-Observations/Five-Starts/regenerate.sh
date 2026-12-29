#!/bin/sh
set -eu
cd "$(dirname "$0")"
proj=$PWD
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
python3 -B "$proj/tools/generate_clock.py"
for f in Keys.lean Inverse*.lean; do
 cmp "$f" "$proj/Lean/$f"
 echo "Matched $f"
done
cmp keys.csv "$proj/tools/keys.csv"
echo "Matched keys.csv"
