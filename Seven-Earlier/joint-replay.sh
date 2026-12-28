#!/bin/sh
# Build both packages from source in scratch directories.
set -eu
old=$(cd "$1" && pwd)
cd "$(dirname "$0")"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/ant-union.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/old" "$scratch/oleans"
cp -R "$old/." "$scratch/old/"
(
 cd "$scratch/old"
 printf '%s  SHA256SUMS\n' '128ff4b5d414a6c8a6d9a67b993a04c0697013c5cff3ccb987742093b33e778f' | shasum -a 256 -c -
 shasum -a 256 -c SHA256SUMS
 if [ "${FAST:-0}" = 1 ]; then script=replay-fast.sh; else script=replay.sh; fi
 # Let the outer script control the lifetime of the build directory.
 sed -e '/^trap /d' -e 's|^build=.*|build="$EIGHT_OLEAN"|' "$script" >run-pinned.sh
 WITH_WORD=1 EIGHT_OLEAN="$scratch/oleans" sh run-pinned.sh
)
EIGHT_OLEAN="$scratch/oleans" sh replay.sh
