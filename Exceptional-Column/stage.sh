#!/bin/sh
# Build one stage, using only this directory's sources and the specified output.
set -eu
cd "$(dirname "$0")/Lean"
out=$1
shift
export LEAN_PATH="$out"
lean_exec=${LEAN:-lean}
cc_exec=${CC:-cc}
lib=$("$lean_exec" --print-libdir)
inc=${LEAN_INCLUDE:-$("$lean_exec" --print-prefix)/include}
case "$(uname -s)" in
 Darwin) ext=dylib;link=-dynamiclib;;
 Linux) ext=so;link=-shared;;
 *) echo "Use a Linux or macOS toolchain";exit 1;;
esac
compile() {
 m=$1;shift
 echo "Checking $m"
 "$lean_exec" -j1 -s 65536 -o "$out/$m.olean" "$@" "$m.lean"
}
native() {
 compile "$1" -c "$out/$1.c"
 "$cc_exec" -O3 -fPIC -I"$inc" -c "$out/$1.c" -o "$out/$1.o"
}
plugin() {
 name=$1;shift
 "$cc_exec" "$link" -o "$out/lib$name.$ext" "$@" "-Wl,-rpath,$lib" "$lib"/libleanshared*."$ext" "$lib/libInit_shared.$ext"
}
case "$1" in
 base)
 "$lean_exec" --version | grep -F 'version 4.19.0,'
 grep -q 'LEAN_VERSION_STRING "4.19.0"' "$inc/lean/version.h"
 for m in Seven Highway Ant13 Segment Rows Fold Contact Colors ColSetup ColSpec ColStart ColFold ColLookup ColCheck; do native "$m"; done
 plugin ColCheck "$out"/Seven.o "$out"/Highway.o "$out"/Ant13.o "$out"/Segment.o "$out"/Rows.o "$out"/Fold.o "$out"/Contact.o "$out"/Colors.o "$out"/ColSetup.o "$out"/ColSpec.o "$out"/ColStart.o "$out"/ColFold.o "$out"/ColLookup.o "$out"/ColCheck.o
 plugin Seven "$out/Seven.o"
 compile ColTails
 native FnKernel
 plugin FnKernel "$out/Highway.o" "$out/FnKernel.o"
 compile FnRun
 ;;
 paths)
 shift
 for i in "$@";do compile "ColPath$i" "--plugin=$out/libColCheck.$ext";done
 ;;
 fin)
 shift
 for m in "$@";do compile "$m" "--plugin=$out/libFnKernel.$ext";done
 ;;
 cover)
 compile CvCore
 for m in Cv10 Cv22 Cv38;do compile "$m" "--plugin=$out/libSeven.$ext";done
 for m in CvCases CvSync CvFirst;do compile "$m";done
 compile CvAligned "--plugin=$out/libSeven.$ext"
 ;;
 proof)
 for m in ColColors ColExit ColPeriod ColAddress ColSeek ColLocal ColSound FnProof FnPartition; do compile "$m";done
 ;;
 plain)
 shift
 for m in "$@";do compile "$m";done
 ;;
 *) exit 2;;
esac
echo 'Stage passed.'
