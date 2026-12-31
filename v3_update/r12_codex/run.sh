#!/bin/bash
set -euo pipefail
python3 -B guard.py
stages=(
 'g++ -O3 -march=native -fopenmp -std=c++20 orbit.cpp -o build/orbit'
 'g++ -O3 -march=native -fopenmp -std=c++20 sweep.cpp -o build/sweep'
 'g++ -O3 -march=native -fopenmp -std=c++20 walk.cpp -o build/walk'
 'g++ -O3 -march=native -std=c++20 ../r04/track_b/w12_extract.cpp -o build/extract'
 'build/orbit >orbits.txt'
 'python3 -B inputs.py'
 'python3 -B central.py'
 'build/walk walk.in walk.txt 12000000'
 'build/sweep seeds.in sweep.txt'
 'python3 -B select_hits.py'
 'bash lean.sh'
 'bash cold.sh'
 'python3 -B lead_audit/cold.py --check'
)
export OMP_NUM_THREADS=4 OMP_DYNAMIC=FALSE
for ((i=${1:-0};i<${#stages[@]};i++)); do
    echo "START $i" "$(date -u +%T)"
    if bash -euo pipefail -c "${stages[i]}"; then
        echo "DONE $i" "$(date -u +%T)"
    else
        rc=$?
        echo "failed stage=$i rc=$rc" | tee -a lead_audit/failures.log >&2
        exit "$rc"
    fi
done
