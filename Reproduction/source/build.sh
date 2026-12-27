#!/bin/sh
# SPDX-License-Identifier: MIT
# macOS with Command Line Tools and Python 3.9+. Optionally specify the output folder.
set -eu
dest=${1:-"$PWD"}
case "$dest" in /*) ;; *) dest="$PWD/$dest" ;; esac
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B figures.py
swiftc -module-cache-path "$tmp/cache" typeset.swift -o "$tmp/typeset"
"$tmp/typeset" "$tmp/base.pdf"
python3 -B bundle.py "$tmp/base.pdf" "$dest"
