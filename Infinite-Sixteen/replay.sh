#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
version=$("$LEAN" --version)
echo "$version"
case "$version" in
 *"version 4.19.0,"*) ;;
 *) echo "Please use Lean 4.19.0." >&2; exit 1;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for mod in Core Atlas Data Grid Test Marks Motion Sound Distinct Theorem Period Refinements Certificate Family Audit; do
  echo "Building $mod"
  "$LEAN" -s 65536 -o "$build/$mod.olean" "$mod.lean"
done
echo 'All 15 modules passed.'
