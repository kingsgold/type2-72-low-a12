# Binary Doubly-Even Self-Dual [72, 36, 12] Codes with $A_{12}$ Down to 66 (`v2.0.0`)

Companion verification suite, 132 code certificates, Lean 4 formalization, and manuscript for [paper.tex](paper.tex) (**Zining Li**, 2026).

## Verified Frontier Summary (`v2.0.0` vs `v1.0.0`)

- **130 pairwise inequivalent binary Type II $[72, 36, 12]$ codes** (`C001`–`C130`) strictly below the smallest publicly verified prior value $A_{12} = 264$ ($\alpha = -4134$), expanded from `14` in `v1.0.0`:
  - **Minimum $A_{12} = 66$** ($\alpha = -4332$, $A_{16} = 249{,}057$, a **75% reduction** from $264$), realized by **2** inequivalent codes (`|Aut|=600` in [certificates/C001_A12_66_aut600.json](certificates/C001_A12_66_aut600.json) and `|Aut|=100` in [certificates/C002_A12_66_aut100.json](certificates/C002_A12_66_aut100.json)), with all 66 explicit weight-12 codewords of `C001` in [certificates/record66_witnesses.txt](certificates/record66_witnesses.txt).
  - **18 codes strictly below `198`**: including `A12 = 174` (`x2`, `|Aut|=36`) and `A12 = 216` (first odd-order `|Aut|=15` code below `264`).
  - **Symmetry-breaking ladder**: `|Aut|=4` strictly below `264` (`A12 = 234`), `|Aut|=2` down to `A12 = 270` ([certificates/AUT2_A12_270.json](certificates/AUT2_A12_270.json)), and certified trivial-automorphism ($|\mathrm{Aut}(C)| = 1$) frontier down to **$A_{12} = 330$** (`v1.0.0` was `366`) in [certificates/AS_A12_330_aut1.json](certificates/AS_A12_330_aut1.json).
- **Lean 4.36.0 formalization (`lean/Code72/`, 8 modules)**: Expanded to `150` explicit theorems covering `130` main milestones (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), verified via `lake build`, `lake build Code72.AxiomsCheck`, and `lake env leanchecker -v Code72` in [checks/lean_check.txt](checks/lean_check.txt).

> **Scope note**: All 132 codes have minimum distance $d = 12$ (not $d = 16$). The concrete $36 \times 72$ generator matrices and all $8{,}385$ pairwise separations among `C001`–`C130` are certified by `verify_all.py`; the Lean 4 modules certify Gleason polynomial identities and conditional algebraic/combinatorial obstructions.

## Independent Verification

```bash
python3 -B verify_all.py
```

Expected final line:
```text
VERIFIED_ALL_PASS codes=132 sub264=130 pairs_separated=8385 min_A12=66 asym_A12=330 asym_aut=1
```

Optional Lean 4 kernel replay (Lean `v4.36.0`):

```bash
cd lean
lake clean && lake build && lake build Code72.AxiomsCheck && lake env leanchecker -v Code72
```

## Release v3.0.0

Type II [72,36,12] r11_pi + r12_codex (1,348 classes, 142 with A12<264). Added verified extension artifacts under `v3_update/` while preserving all earlier release files unchanged.
See [`v3_update/README.md`](v3_update/README.md) for verification instructions and exact bounds.
