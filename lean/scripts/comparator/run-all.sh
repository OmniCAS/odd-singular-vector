#!/usr/bin/env bash
# Run `comparator` on every challenge/solution pair of this repository:
#   comparator/singular.json   Theorem 1, first half: S v is annihilated by n^+ and has weight lam - beta
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
for config in comparator/singular.json; do
  echo "=== $config"
  "$ROOT/scripts/comparator/run.sh" "$config"
done
