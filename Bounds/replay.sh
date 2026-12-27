#!/bin/sh
# Run in this folder with Lean 4.19.0, no external packages.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
LEAN="${LEAN:-lean}"
"$LEAN" --version
for part in Proof Sound Region Corridor Replay Theorem
do
  echo "Checking $part.lean"
  "$LEAN" -j "${JOBS:-4}" -o "$part.olean" "$part.lean"
done
echo 'PASS'
