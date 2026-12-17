# Clean-Room Audit Summary (2026-12-17)

Independent zero-trust verification was conducted in `/home/alex/Develop/research/audit-cleanroom-20261217/` prior to assembling this release:

1. **Mathematical & Combinatorial Verification (`code72_math_verdict.md`)**:
   - Rebuilt from scratch in C++20 (`-fsanitize=undefined` and `-O3` byte-identical outputs) + Python stdlib.
   - Verified all 14 `< 264` codes (`C01..C14`) and `AS` (`A12 = 366`) across 5 independent random column permutations (`80` distinct complementary IS pairs, `382,639,200` projections) plus an independent `18+18` direct `A16` counter (`40,999,515` candidates/side) and 73-term MacWilliams checks.
   - Confirmed all `66` literal weight-12 codewords of `C01` satisfy `cG = x`, distinctness, and zero syndromes.
   - Proved all `91/91` pairs among `C01..C14` are non-equivalent (`85` via `A12`, `6` via `N0..N6`).
   - Proved `|Aut(AS)| = 1` in 1 partition-refinement step (`72` distinct coordinate link histograms).
2. **Lean 4 & Literature Scope (`code72_lean_lit_verdict.md`)**:
   - `lake clean && lake build && lake build Code72.AxiomsCheck` and `lake env leanchecker -v Code72` passed (`0 sorry`, `0 native_decide`, standard axioms only across all `234` explicit theorems).
   - Verified `A12 = 264` (`alpha = -4134`) is the smallest precedent across publicly inspectable databases (Korban 272-entry list, Roberts `amrcodes`, arXiv preprints, and `C44`/`C47` reconstructions), while noting `yu2025` (`10.1007/s40314-024-03056-z`) was paywalled and could not be checked in full.
   - Scoped `paper.tex` strictly to verified claims (all codes have `d = 12`, not `d = 16`; Lean proves algebraic/combinatorial identities and conditional obstructions, while `verify_all.py` certifies the concrete generator matrices).
