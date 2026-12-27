#!/bin/sh
# SPDX-License-Identifier: MIT
# Run from this folder or supply an absolute path to the compiler.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
compiler=${1:-lean}
version=$("$compiler" --version)
printf '%s\n' "$version"
case "$version" in
  *'version 4.19.0,'*) ;;
  *) echo "This bundle targets Lean 4.19.0." >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
check_reports() {
  report=$1
  expected=$2
  count=$3
  cat "$report"
  diff -u "$expected" "$report"
  awk -v n="$count" '
    /does not depend on any axioms$/ { seen++; next }
    /depends on axioms: \[.*\]$/ {
      sub(/^.*depends on axioms: \[/, ""); sub(/\]$/, "")
      m=split($0, names, ", ")
      for (i=1; i<=m; i++)
        if (names[i] !~ /^(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool)$/) bad=1
      seen++; next
    }
    NF {bad=1}
    END {if (bad || seen!=n) exit 1}
  ' "$report"
}
"$compiler" -o "$tmp/EverySquare.olean" EverySquare.lean >"$tmp/core" 2>&1 || { cat "$tmp/core" >&2; exit 1; }
check_reports "$tmp/core" verification.txt 21
export LEAN_PATH="$tmp"
"$compiler" Solution.lean >"$tmp/paper" 2>&1 || { cat "$tmp/paper" >&2; exit 1; }
check_reports "$tmp/paper" solution-dependencies.txt 17
"$compiler" --run SurveyRows.lean >"$tmp/rows" || { cat "$tmp/rows" >&2; exit 1; }
diff -u witnesses.csv "$tmp/rows"
echo "PASS | 21 original dependency reports, 17 paper statements and 88 witness rows."
