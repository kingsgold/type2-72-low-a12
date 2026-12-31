#!/bin/bash
set -euo pipefail
ulimit -c 0
python3 -B ../verify.py --self-test
python3 -B ../verify.py --score ../best_world_record_code72.json
bash run.sh "$@"
