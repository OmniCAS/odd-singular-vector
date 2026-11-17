#!/usr/bin/env bash
# Run `comparator` on every challenge/solution pair of this repository:
#   comparator/singular.json   Theorem 1: S v is annihilated by n^+ and has weight lam - beta
#   comparator/existence.json  Theorem 1: the Verma module is not zero; S v is a singular vector (not zero)
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
for config in comparator/singular.json comparator/existence.json; do
  echo "=== $config"
  "$ROOT/scripts/comparator/run.sh" "$config"
done
