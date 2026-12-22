#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
python3 verification/check_project.py
lake env lean verification/Examples.lean
lake env lean verification/Audit.lean
./verification/compare.sh
lake env leanchecker --fresh Solution
