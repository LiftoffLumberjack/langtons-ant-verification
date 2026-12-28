#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
"$LEAN" --version
"$LEAN" --version | grep -F 'version 4.19.0,' >/dev/null
build=$(mktemp -d "${TMPDIR:-/tmp}/ant7.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
set --
echo "Building Seven"
if [ "${FAST:-0}" = 1 ]; then
  case "$(uname -s)" in
    Darwin) link=-dynamiclib; ext=dylib;;
    Linux) link=-shared; ext=so;;
    *) echo "Use FAST=0 on this platform"; exit 1;;
  esac
  inc=${LEAN_INCLUDE:-$("$LEAN" --print-prefix)/include}
  lib=$("$LEAN" --print-libdir)
  grep -q 'LEAN_VERSION_STRING "4.19.0"' "$inc/lean/version.h"
  "$LEAN" -j2 -s 65536 -o "$build/Seven.olean" -c "$build/Seven.c" Seven.lean
  plugin="$build/libSeven.$ext"
  "${CC:-cc}" -O3 -fPIC -I"$inc" "$link" -o "$plugin" "$build/Seven.c" "-Wl,-rpath,$lib" "$lib"/libleanshared*."$ext" "$lib/libInit_shared.$ext"
  set -- "--plugin=$plugin"
else
  "$LEAN" -j2 -s 65536 -o "$build/Seven.olean" Seven.lean
fi
for i in 18 17 16 15 14 13 4; do
  "$LEAN" -j2 -s 65536 "$@" -o "$build/Case$i.olean" "Case$i.lean"
  echo "Passed Case$i"
done
"$LEAN" -j2 -s 65536 -o "$build/Results.olean" Results.lean
if [ "${FAST:-0}" = 1 ]; then
  "$LEAN" -j2 -s 65536 -o "$build/Flags.olean" -c "$build/Flags.c" Flags.lean
  second="$build/libFlags.$ext"
  "${CC:-cc}" -O3 -fPIC -I"$inc" "$link" -o "$second" "$build/Flags.c" "$plugin" "-Wl,-rpath,$lib" "$lib"/libleanshared*."$ext" "$lib/libInit_shared.$ext"
  set -- "$@" "--plugin=$second"
else
  "$LEAN" -j2 -s 65536 -o "$build/Flags.olean" Flags.lean
fi
"$LEAN" -j2 -s 65536 "$@" -o "$build/Schedules.olean" Schedules.lean
echo 'Passed Schedules'
for m in Rigidity Bridge; do
  "$LEAN" -j2 -s 65536 -o "$build/$m.olean" "$m.lean"
  echo "Passed $m"
done
"$LEAN" -j2 -s 65536 SevenAudit.lean
if [ -n "${EIGHT_OLEAN:-}" ]; then
  export LEAN_PATH="$build:$EIGHT_OLEAN"
  "$LEAN" -j2 -s 65536 -o "$build/Connection.olean" Connection.lean
  "$LEAN" -j2 -s 65536 -o "$build/Join.olean" Join.lean
  echo 'Passed Join'
fi
echo 'Replay passed'
