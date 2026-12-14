#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
mkdir -p build
run_check() {
  python3 "$1" >"build/$2"
  diff -u "$2" "build/$2"
  echo "$1 matched $2"
}
run_check verify.py checks.log
run_check crystal.py full.log
run_check direct.py direct.log
run_check correspondence.py triple.log
python3 demo.py 3,2,1 3,2,1 3,2,1 >build/demo.log
diff -u demo.log build/demo.log
echo "The staircase example matched demo.log"
run_check test_compress.py compressed.log
run_check alternant.py alternant.log
