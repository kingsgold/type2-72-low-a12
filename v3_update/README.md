# Binary Doubly-Even Self-Dual [72,36,12] Codes (v3.0: 1,348 Inequivalent Classes, 142 with A_12 < 264, Lean 4.36.0)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/type2-72-low-a12>  
**Release:** `v3.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Version 3.0.0 upgrade expanding the Type II `[72,36,12]` catalog beyond v2:
- **1,348 pairwise inequivalent classes** (`r11_pi` added 151 to 1,343; `r12_codex` added 5 new `A_12 = 258` classes with `|Aut| = 6, 12x3, 144`).
- **142 inequivalent classes with `A_12 < 264`** (up from 130 in v2); `|Aut|=10` minimum dropped from 246 to **186**; `|Aut|=144` minimum dropped from 270 to **258**.
- Includes 8 pure-Init Lean 4.36.0 verification modules (`r11_pi`).
- Records `443,250,000` order-5 projection checks and `13,622,622` neighbor/permutation checks.

## Honest Scope & Open Boundaries

No `[72,36,16]` extremal code was found; overall minimum A_12 remains 66 and odd-order minimum remains 216. This is an internal-library expansion; exhaustive order-5 classification is not claimed.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `388` (7,565,862 bytes uncompressed; `9` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=53 err=0, json_checked=120 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
