# Publication & Submission Plan (`code72_release`)

## 1. Release Repository & Archival DOI
- **Target Repository:** <https://github.com/kingsgold/type2-72-low-a12>
- **Author:** Zining Li (`kingsgold`, Independent Researcher)
- **GitHub Actions CI:** [.github/workflows/ci.yml](.github/workflows/ci.yml) runs `python3 -B verify_all.py` and compiles [paper.tex](paper.tex) via `xu-cheng/latex-action@v3` (`paper.pdf` artifact).
- **Zenodo DOI:** Connect `kingsgold/type2-72-low-a12` in Zenodo (GitHub integration) and publish release `v1.0.0` with `paper.pdf` and `arxiv_source.tar.gz` attached to mint a permanent DOI.

## 2. Database & Author Outreach (Future / Optional)
- Target databases and maintainers (outreach withheld until explicitly approved):
  1. **Adam Michael Roberts** (`amrcodes` WEPD-II `[72, 36, 12]` database) — 9 new $\alpha$ values ($-4332, -4320, -4284, -4272, -4206, -4200, -4176, -4152, -4140$, plus asymmetric $-4032$).
  2. **Adrian Korban** (Binary Self-Dual Codes Master Compilation) — 14 inequivalent sub-264 codes and generator matrices.
  3. **Masaaki Harada** (Self-Dual Code Tables / Tohoku) — `C01` ($A_{12}=66$) and `AS` ($A_{12}=366, |\mathrm{Aut}|=1$).

## 3. arXiv Preprint (Deferred / Optional Pending Endorsement)
- Source tarball: `arxiv_source.tar.gz` (contains `paper.tex`).
- Metadata & abstract: [ARXIV_ABSTRACT.txt](ARXIV_ABSTRACT.txt) (`cs.IT`, cross-list `math.CO`, MSC `94B05, 11T71, 68V15`).
- Note on `yu2025`: Explicitly mention in cover/paper that `doi:10.1007/s40314-024-03056-z` was behind publisher paywall during verification; update if checked before journal submission.
