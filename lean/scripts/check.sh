#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
# version 2.00 - Check the stored hashes, build the library and ask Lean for the axioms of every theorem.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

sha256sum --quiet -c FROZEN_STATEMENTS_SHA256SUMS
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
exec python3 -B scripts/audit.py "$@"
