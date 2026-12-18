# A2 formalization paper (revision 2, 9 December 2026)

* `a2-formalization.tex` is revision 2: a conditional framework. (A2) is an open hypothesis; neither (A2) nor
  the implication (A2) ⇒ P ≠ NP is proved. `a2-formalization-v1.tex` (with `refs-v1.bib`, `lean_old/`) is revision 1,
  kept unchanged. **Superseded:** revision 1 is not built by CI and is not deposited; its
  `Final merge SHA` row stays as it was written. The current paper is `a2-formalization.tex`.
* The Truth Gate (`scripts/a2-verify-lock.sh`, workflow `a2-truth-gate`) pins the sha256 of `a2-formalization.tex`
  in `a2-truth-gate.lock.json`; any edit of the tex needs a re-pin (`python3 scripts/a2_make_lock.py`).
* CI builds the PDF with Tectonic (XeLaTeX engine; the Lean excerpts need Unicode): workflow `Paper PDF`,
  artifact `a2-paper-pdf` (PDF, tex and `SHA256SUMS`).
* `python3 paper/check_paper.py . --axioms <axioms.txt of the kernel-certificate artifact>` checks that every
  `\lean{...}` name exists, that every Lean display is a verbatim slice of the sources, that the Truth-Gate quotes
  occur verbatim in the tex and that each theorem has a standard-axioms-only footprint. The kernel-certificate
  workflow runs it with the real `axioms.txt`; the Paper PDF workflow runs it with `--no-axioms`.
* `python3 paper/extract_lean.py .` re-extracts the displays in `lean/`.
* Paper: CC BY 4.0. Lean code: Apache-2.0. The `\paperdoi` macro carries the Zenodo DOI of the version 1.1.2 (2026-12-18) of this paper: 10.5281/zenodo.25373397 (concept DOI 10.5281/zenodo.25012252). Prior versions: 10.5281/zenodo.25139502 (v1.1.1), 10.5281/zenodo.25018501 (v1.1), and 10.5281/zenodo.25012253 (v1.0).

## Follow-up paper

* `a2-followup.tex`: the full chain (Shoup bound → √p barrier → open Conjecture A2 → conditional A2 ⇒ P≠NP).
* Truth Gate: `scripts/a2-followup-verify-lock.sh`, lock `a2-followup-truth-gate.lock.json`.
* CI builds the PDF (artifact `a2-followup-paper-pdf`).
