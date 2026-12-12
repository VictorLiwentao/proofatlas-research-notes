#!/bin/sh
set -eu
mkdir -p build
for run in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build paper.tex > build/pass"$run".log || { tail -25 build/pass"$run".log; exit 1; }
done
if grep -E 'Overfull|undefined references|undefined on input|multiply defined|Rerun to get' build/pass2.log ; then exit 1; fi
cp build/paper.pdf naimark-outer.pdf
