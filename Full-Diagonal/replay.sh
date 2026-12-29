#!/bin/sh
# Default: build all dependencies and derived results from source.
# Set FAST=1 to compile the trusted native checks with matching Lean headers.
set -eu
cd "$(dirname "$0")"
root="$PWD"
coordinates="$*"
lean_exec=${LEAN:-lean}
cc_exec=${CC:-cc}
"$lean_exec" --version | grep -F 'version 4.19.0,'
tmp=$(mktemp -d "${TMPDIR:-/tmp}/full-diagonal.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
out="$tmp/build"
mkdir "$out"
if [ "${ONLY_CLASS:-0}" = 1 ]; then export WITH_TIMING=0; else export WITH_TIMING=1; fi
if [ -z "${COMPILED_BASE:-}" ];then
  sh base.sh "$out"
else
  echo 'Reusing supplied compiled parent. Rechecking the full odd extension from source.'
  test -f "$COMPILED_BASE/Conclusion.olean"
  if [ "$WITH_TIMING" = 1 ];then test -f "$COMPILED_BASE/TurnPeriod.olean";fi
  cp "$COMPILED_BASE"/*.olean "$out/"
  if [ "${FAST:-0}" = 1 ];then
    for m in Seven Ant13 Contact Colors Segment Rows Fold LookupCore Highway FiniteKernel;do
      cp "$COMPILED_BASE/$m.o" "$out"/
    done
  fi
fi
export LEAN_PATH="$out"
cd "$root/Lean"
build() {
  name=$1
  shift
  echo "Building $name"
  "$lean_exec" -j2 -s 65536 -o "$out/$name.olean" "$@" "$name.lean"
}
if [ "${FAST:-0}" = 1 ];then
  lib=$("$lean_exec" --print-libdir)
  inc=${LEAN_INCLUDE:-$("$lean_exec" --print-prefix)/include}
  grep -q 'LEAN_VERSION_STRING "4.19.0"' "$inc/lean/version.h"
  case "$(uname -s)" in
    Darwin) ext=dylib;link=-dynamiclib;;
    Linux) ext=so;link=-shared;;
    *) echo 'Use FAST=0 for this platform';exit 1;;
  esac
fi
checker() {
  if [ "${FAST:-0}" = 1 ];then
    build "$1" -c "$out/$1.c"
    "$cc_exec" -O3 -fPIC -I"$inc" -c "$out/$1.c" -o "$out/$1.o"
  else
    build "$1"
  fi
}
plugin() {
  library=$1
  shift
  "$cc_exec" "$link" -o "$library" "$@" "-Wl,-rpath,$lib" "$lib"/libleanshared*."$ext" "$lib/libInit_shared.$ext"
}
checker OddStart
build OddSetup
build OddConclusion
build OddMiddle
build OddCandidates
build OddExit
check_finite() {
  set --
  if [ "${FAST:-0}" = 1 ];then
    f="$out/libFiniteKernel.$ext"
    plugin "$f" "$out/Highway.o" "$out/FiniteKernel.o"
    set -- "--plugin=$f"
  fi
  build OddBridge "$@"
  build OddFinite "$@"
  if [ "$WITH_TIMING" = 1 ];then
    build OddTiming
    build OddTimeData "$@"
    build OddPeriod
  fi
}
if [ "${PARALLEL:-0}" = 1 ];then
 (check_finite) >"$tmp/finite.log" 2>&1 &
 worker=$!
else
 check_finite
fi
checker OddColors
checker OddRoute
build OddLocal
build OddSound
set --
if [ "${FAST:-0}" = 1 ];then
  f="$out/libOddRoute.$ext"
  plugin "$f" "$out/Seven.o" "$out/Ant13.o" "$out/Contact.o" "$out/Colors.o" \
     "$out/Segment.o" "$out/Rows.o" "$out/Fold.o" "$out/LookupCore.o" \
     "$out/OddStart.o" "$out/OddColors.o" "$out/OddRoute.o"
  set -- "--plugin=$f"
fi
for path in OddPath1 OddPath2 OddPath3 OddPath4 OddPath5; do build "$path" "$@";done
if [ "$WITH_TIMING" = 1 ];then
  build OddWindow
  build OddWindowTest "$@"
  build OddExitRun
  build OddLookBack
fi
if [ "${PARALLEL:-0}" = 1 ];then
 if ! wait "$worker"; then cat "$tmp/finite.log";exit 1;fi
 cat "$tmp/finite.log"
fi
build OddAll
echo 'PASS. Every integer diagonal placement classified.'
if [ "$WITH_TIMING" = 1 ];then
  for name2 in OddPeriodic OddPrecise OddFarTime OddExact OddRanges FullDiagonal; do build "$name2";done
  "$lean_exec" -j2 -s 65536 Audit.lean
  echo 'PASS. Exact escape times, periods and formula ranges.'
  set -f
  sh "$root/agreement.sh" $coordinates
fi
