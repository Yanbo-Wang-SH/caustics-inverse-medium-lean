#!/bin/bash
# Usage:  bash setup_and_build.sh      (run in this directory)
set -e
cd "$(dirname "$0")"

# 1. Install elan (the Lean version manager) if needed
if ! command -v lake >/dev/null 2>&1; then
  [ -f "$HOME/.elan/env" ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  source "$HOME/.elan/env"
fi

# 2. Fetch Mathlib at the commit pinned in lake-manifest.json and download its precompiled
#    cache (about 5 GB). The Lean version is fixed by lean-toolchain (v4.37.0-rc2), which is the
#    one used by that Mathlib commit; do not run `lake update`.
lake exe cache get

# 3. Build. No error and no "declaration uses 'sorry'" means that all proofs are checked.
lake build
echo
echo "== Done: all proofs checked by Lean. Now run:  lake env lean Axioms.lean =="
