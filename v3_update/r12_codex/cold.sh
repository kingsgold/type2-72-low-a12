#!/bin/bash
set -euo pipefail
g++ -O3 -march=native -std=c++20 lead_audit/halves.cpp -o build/halves
g++ -O3 -march=native -std=c++20 ../r04/track_b/w12_extract.cpp -o build/cold_dfs
python3 -B lead_audit/cold.py "$@"
