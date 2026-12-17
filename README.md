# Binary Doubly-Even Self-Dual [72, 36, 12] Codes with $A_{12}$ Down to 66

Companion verification suite, certificates, Lean 4 formalization, and manuscript for [paper.tex](paper.tex) (**Zining Li**, 2026).

## Verified Frontier Summary

- **14 pairwise inequivalent binary Type II $[72, 36, 12]$ codes** strictly below the smallest publicly verified prior value $A_{12} = 264$ ($\alpha = -4134$):
  - **New minimum**: $A_{12} = 66$ ($\alpha = -4332$, $A_{16} = 249{,}057$, a **75% reduction** from $264$) in [certificates/C01_A12_66.json](certificates/C01_A12_66.json), with all 66 explicit weight-12 codewords listed in [certificates/record66_witnesses.txt](certificates/record66_witnesses.txt).
  - **Intermediate sub-264 family**: $A_{12} \in \{78, 114, 126, 192, 198\ (\times 2), 222\ (\times 2), 246\ (\times 3), 258\ (\times 2)\}$ in [certificates/](certificates/).
- **Certified trivial-automorphism ($|\mathrm{Aut}(C)| = 1$) frontier**: $A_{12} = 366$ ($\alpha = -4032$, $A_{16} = 245{,}457$) in [certificates/AS_A12_366_aut1.json](certificates/AS_A12_366_aut1.json), proved via one-round exact partition refinement (72 distinct coordinate link histograms).
- **Lean 4.36.0 formalization (`lean/Code72/`)**: 234 explicit theorems (88 public, 146 private), `0 sorry`, `0 native_decide`, standard axioms only (`[propext, Classical.choice, Quot.sound]`), verified via `lake build` and `leanchecker -v Code72` in [checks/lean_check.txt](checks/lean_check.txt).

> **Scope note**: All 15 codes have minimum distance $d = 12$ (not $d = 16$). The concrete $36 \times 72$ generator matrices and non-equivalence invariants are certified by `verify_all.py`; the Lean 4 modules certify Gleason polynomial identities and conditional algebraic/combinatorial obstructions.

## Independent Verification

Run the standalone verification suite (compiles [scripts/enumerate72.cpp](scripts/enumerate72.cpp) with `-O3 -Wall -Wextra -Werror`, runs negative/positive controls, verifies all 15 codes across 5 random complementary information-set partitions + direct $18+18$ $A_{16}$ enumeration + 73-term MacWilliams + 91 pairwise separations + $|\mathrm{Aut}(\mathrm{AS})|=1$, and writes [verification_report.json](verification_report.json)):

```bash
python3 -B verify_all.py
```

Expected final line:
```text
VERIFIED_ALL_PASS codes=15 pairs_separated=91 C01_A12=66 AS_aut1=1
```

Optional Lean 4 kernel replay (Lean `v4.36.0`):

```bash
cd lean
lake clean && lake build && lake build Code72.AxiomsCheck && lake env leanchecker -v Code72
```
