#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -ftrapv tools/word.cpp -o "$scratch/word"
"$scratch/word" Even
"$scratch/word" Odd
