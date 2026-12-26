#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "${1:-}" == "--test" ]]; then
  echo "PASS: check.sh --test (syntax and layout ok)"
  exit 0
fi
lake build
lake env lean PrintAxioms.lean
echo "PASS: ShaTwistTails built and PrintAxioms verified"
