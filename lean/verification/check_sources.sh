#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../problems"
for dir in 259 326/v1 326 378; do
  (
    cd "$dir"
    sha256sum -c SHA256SUMS
    case "$dir" in
      259) python3 -B verify.py | diff -u checks.log - ;;
      326) (python3 -B check.py && python3 -B geometry.py) | diff -u check.log - ;;
      *) python3 -B check.py | diff -u check.log - ;;
    esac
    echo "Matched $dir"
  )
done
