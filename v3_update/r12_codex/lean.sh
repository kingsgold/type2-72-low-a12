#!/bin/bash
set -euo pipefail
export LEAN_PATH="$PWD/build" LEAN_NUM_THREADS=1
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
export PATH="$bin:$PATH" ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0"
"$bin/lean" -j1 -o build/OrbitCount.olean OrbitCount.lean
"$bin/leanchecker" -v OrbitCount >lead_audit/lean.log 2>&1
grep -Fx 'replaying OrbitCount' lead_audit/lean.log
