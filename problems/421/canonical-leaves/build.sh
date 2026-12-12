#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
export SOURCE_DATE_EPOCH=1797033600
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -file-line-error -output-directory=build paper.tex >build/output.txt || { tail -35 build/output.txt; exit 1; }
done
grep -E 'Overfull|undefined|Warning' build/paper.log || true
cp build/paper.pdf paper.pdf
