#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797033600
export TZ=UTC
mkdir -p build
for pass in 1 2 3; do
 pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build paper.tex >build/console || { tail -32 build/console; exit 1; }
done
grep -E 'Warning|Overfull|undefined' build/paper.log || true
cp build/paper.pdf nirenberg.pdf
pdfinfo nirenberg.pdf | grep -E 'Pages|size'
