#!/bin/sh
# Build a local plugin from the Lean-generated C for Core, Atlas, Grid and Test.
# No precompiled project objects are read. Only table checks load the plugin.
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
CC=${CC:-cc}
version=$("$LEAN" --version)
echo "$version"
case "$version" in
 *"version 4.19.0,"*) ;;
 *) echo 'Please use Lean 4.19.0.' >&2; exit 1;;
esac
inc=${LEAN_INCLUDE:-$("$LEAN" --print-prefix)/include}
lib=$("$LEAN" --print-libdir)
test -r "$inc/lean/lean.h" || { echo 'Matching Lean 4.19.0 headers required.' >&2; exit 1; }
grep -q 'LEAN_VERSION_STRING "4.19.0"' "$inc/lean/version.h"
case "$(uname -s)" in
 Darwin) ext=dylib; link=-dynamiclib;;
 Linux) ext=so; link=-shared;;
 *) echo 'Use the portable replay.sh on this system.' >&2; exit 1;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
compile_module() {
  name=$1
  shift
  echo "Building $name"
  "$LEAN" -j2 -s 65536 -o "$build/$name.olean" "$@" "$name.lean"
}
for mod in Core Atlas Grid Test; do
  compile_module "$mod" -c "$build/$mod.c"
  "$CC" -O3 -fPIC -I"$inc" -c "$build/$mod.c" -o "$build/$mod.o"
done
plugin="$build/libTest.$ext"
echo "Linking Lean-generated checker"
"$CC" "$link" -o "$plugin" "$build"/*.o "-Wl,-rpath,$lib" "$lib"/libleanshared*."$ext" "$lib/libInit_shared.$ext"
for mod in DataEven DataOdd; do compile_module "$mod"; done
for mod in CheckEvenA CheckEvenB CheckOddA CheckOddB; do
  compile_module "$mod" --plugin="$plugin"
done
echo "All four table checks passed. Building the rest without the plugin."
for mod in Motion Marks Sound Distinct Theorem Period Refinements Highway Escape Boundary Mirror Symbol Certificate Family Relative Audit; do
  compile_module "$mod"
done
echo 'All 26 modules passed.'
if [ "${WITH_WORD:-1}" = 1 ]; then
  word_mode=fast
  . ./tools/word-replay.sh
fi
