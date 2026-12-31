#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
card=${1:?accelerator} tag=${2:?tag} job=${3:?script} limit=${4:?timeout}
[[ $card =~ ^(t4|t4x2|l4|cpu)$ && $tag =~ ^[a-z0-9-]+$ && $limit =~ ^[0-9]+$ ]]
slug=code72-r11pi
mkdir -p runs
exec 9>runs/kaggle.lock
flock -n 9 || { echo 'Kaggle slug already in use'; exit 2; }
dir="runs/$tag"
mkdir "$dir"
cp "$job" "$dir/input.py"
printf 'kaggle %s %s %s\n' "$card" "$slug" "$job" >"$dir/launch.txt"
args=(run --accelerator "$card" --slug "$slug" --no-internet --wait --timeout "$limit" --output-dir "$dir/outputs")
kaggle-wrap "${args[@]}" --dry-run "$dir/input.py" >"$dir/dry.txt" 2>&1
grep -Eiq '"is_private"[[:space:]]*:[[:space:]]*("?true"?)' "$dir/dry.txt"
grep -Eiq '"enable_internet"[[:space:]]*:[[:space:]]*("?false"?)' "$dir/dry.txt"
echo "KAGGLE_PRIVATE $card $slug"
rc=0
python3 -B rate_gate.py "$dir" "${args[@]}" "$dir/input.py" || rc=$?
printf '%s\n' "$rc" >"$dir/wrap_rc"
if [[ $rc != 0 ]]; then echo "KAGGLE_WRAPPER_ERROR $rc"; exit "$rc"; fi
cp "$dir/outputs/r11-return.txt" "$dir/run.log"
grep -E '^(DEVICE |GPU_DONE|CPU_DONE|NOVEL |R11_COMPLETE|BLOCK |COLD_|REMOTE_EXIT|POSITIVE_MISMATCH|BIN_MISMATCH|MISSING_PARENT|FRAME_TOTAL|FRAME_RECOVERY|PARENT_MISMATCH)' "$dir/run.log" | cut -c1-240
rc=$(awk '/^REMOTE_EXIT / {print $2}' "$dir/run.log")
[[ $rc =~ ^-?[0-9]+$ ]]
printf '%s\n' "$rc" >"$dir/rc"
[[ $rc == 0 ]]
