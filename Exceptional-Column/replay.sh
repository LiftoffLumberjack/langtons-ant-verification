#!/bin/sh
# Unpack the original proof tree into a fresh directory and verify both manifests.
set -eu
cd "$(dirname "$0")"
check_manifest() {
 if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS
 else
  sha256sum -c SHA256SUMS
 fi
}
check_manifest
work=$(mktemp -d "${TMPDIR:-/tmp}/exceptional-column.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -rf "$work"' EXIT
mkdir "$work/Lean"
cp ./*.lean "$work/Lean/"
cp LICENSE lean-toolchain stage.sh regenerate.sh verify-audit.py "$work/"
cp SOURCE-SHA256SUMS "$work/SHA256SUMS"
cp replay-source.sh "$work/replay.sh"
for z in Certificates-[12345].zip Supporting.zip; do
 unzip -qn "$z" -d "$work"
done
cd "$work"
case "${1:-replay}" in
 replay) sh replay.sh ;;
 check) check_manifest; python3 -B verify-audit.py ;;
 regenerate) check_manifest; sh regenerate.sh ;;
 *) echo "Usage: sh replay.sh [check|regenerate|replay]" >&2; exit 2 ;;
esac
