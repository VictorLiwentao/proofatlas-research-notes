#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796990400 FORCE_SOURCE_DATE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for name in mycielski graph-limits delay perturbation universality
do
  for pass in 1 2 3
  do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$work" "$name.tex" > "$work/output" || { tail -30 "$work/output"; exit 1; }
  done
  if grep -E 'Warning:|Overfull|Underfull|undefined references' "$work/output"; then exit 1; fi
  echo "$name.pdf compiled without warnings."
  cp "$work/$name.pdf" .
done
python3 checks.py
