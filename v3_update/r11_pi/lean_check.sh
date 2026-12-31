#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
cd "$(dirname "$0")"
export TMPDIR="$PWD"
check() {
  env LEAN_PATH=. LEAN_STACK_SIZE_KB=2048 LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 nice -n 10 prlimit --as=3221225472 -- timeout 60 taskset -c "${CPU:-24}" elan run leanprover/lean4:v4.36.0 "$@"
}
module=${1:-FixedSlice}
case "$module" in FixedSlice) pre='' ;; FrameBound) pre=frame_ ;; Moment) pre=moment_ ;; FullRank) pre=full_ ;; ZeroCover) pre=zero_ ;; Uniform) pre=uniform_ ;; Labels16) pre=labels_ ;; FrameCount) pre=count_ ;; *) exit 2 ;; esac
check lean -j1 -o "$module.olean" "$module.lean" > "${pre}lean.log" 2>&1
check leanchecker -v "$module" > "${pre}leanchecker.log" 2>&1
grep -Fx "replaying $module" "${pre}leanchecker.log"
