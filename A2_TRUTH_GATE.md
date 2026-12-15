# Truth Gate for (A2)

Copyright (c) 2026 Benjamin Stanley Frohman. Released under the Apache License 2.0.

The gate ties every theorem that `paper/a2-formalization.tex` states as Lean-checked to the Lean
kernel through an explicit, independently written transcription of the paper's own sentence.

| Piece | File |
| --- | --- |
| Paper (pinned by sha256) | `paper/a2-formalization.tex` |
| Transcriptions, bridge, correspondences, public theorems | `EllipticCurve_y2_x3_x2_12/A2Semantics.lean` |
| Lock (paper sha256, per-block sha256, quotes) | `a2-truth-gate.lock.json` |
| Checker (static checks, `lake build`, axiom audit) | `scripts/a2-verify-lock.sh` |
| Lock generator | `scripts/a2_make_lock.py`, `scripts/a2-lock-entries.json` |
| Axiom audit of the locked theorems | `EllipticCurve_y2_x3_x2_12/A2TruthGateAudit.lean` |
| CI | `.github/workflows/a2-truth-gate.yml` |

## What is locked

One entry per theorem the paper states with `\lean{…}` (35: the ten core theorems below and the 25 theorems of the follow-up modules and the blind class: `card_KtCompressible_le`, `uniform_inversion_bound`, `inverter_gives_distinguisher_advantage`, `distinguisher_matches_bits`, `distinguisher_is_polytime`, `full_prg_distinguisher_reduction`, `curve_blinding_bijective`, `curve_blinding_uniform`, `card_collisions_pair_le_one`, `card_BadSecrets_le`, `sqrt_query_bound`, `exp_query_bound`, `minDescHard_blindAdv`, `superPoly_cyclicFamily`, and the five `ShoupGGM` theorems `linear_forms_agree_le_one`, `card_collisionSecrets_le`, `prob_collision_le_sq`, `prob_dlog_success_le`, `prob_dlog_success_le_sq`, and the five `ShoupPMF` theorems `prob_collision_pmf_le`, `prob_collision_pmf_le_sq`, `real_ideal_dist_le_bad`, `real_ideal_advantage_le`, `prob_rand_dlog_success_le_sq`, all eleven of whose entries carry `"approval": "APPROVED"` (approved under the author's standing rule of 2026-12-15 (4:44 PM CT)); the lock lists each one's Lean name, so entries outside `LiuPass` are supported). The ten core theorems: `A2_faithful_iff_core`,
`A2_for_iff_oneWay_poly`, `A2_for_iff_oneWay`, `oneWay_of_A2_faithful`, `zero_mem_polyClass`,
`polyClass_nonempty`, `descSucc_zero`, `A2_for_negligible_inv_ord`, `not_A2_for_of_bounded`,
`not_A2_for_seven`. For each entry `<id>` the file `A2Semantics.lean` contains

* `paper_claim_<id>`, inside the `PAPER TRANSCRIPTION` region, with the provenance docstring
  `@paper`, `@sha256`, `@section`, `@quote` (verbatim sentences of the paper). It is written in Mathlib
  vocabulary (`Paper.*`) and never mentions the repository's own declarations or `formal_claim_<id>`;
* `formal_claim_<id>`: the statement of the repository theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions through the
  bridge `toRepo`/`ofRepo` and the lemmas `sd_eq`, `ptCode_eq`, `inp_eq`, `invP_eq`, `descP_eq`, …
  (never `Iff.rfl`, never `rfl`);
* `<name>_locked : paper_claim_<id>`, defined only as `(intended_correspondence_<id>).mp <repository theorem>`.

## What is not locked

`A2_faithful` is **not** proved and is not locked. It appears only as the stated open hypothesis
`Paper.open_hypothesis` (a `def … : Prop`). The checker rejects the lock if any theorem in the repository
concludes `A2_faithful`. The paper's implication (A2) ⇒ P ≠ NP is a sketch (paper, section "One-way functions and P versus NP") and is not
formalized; nothing here proves P ≠ NP.

## What the checker enforces (`scripts/a2-verify-lock.sh`)

1. the paper's sha256 equals the lock; every `@quote` occurs verbatim in the paper and in the docstring;
2. the transcription region does not mention repository declarations (alias check), and its hash, and the hash
   of every `paper_claim`, `formal_claim`, `intended_correspondence` and `_locked` block, equals the lock;
3. no correspondence is `rfl`-shaped, each uses `constructor` (two directions), each public theorem is
   `(intended_correspondence_<id>).mp <repository theorem>`;
4. every `theorem`/`corollary` environment of the paper with `\lean{…}` has exactly one entry and vice versa;
5. no theorem concludes `A2_faithful`;
6. no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque`, `implemented_by` in any tracked `.lean` file (comments and strings ignored, no exemptions);
7. `lake build` is clean and `A2TruthGateAudit.lean` reports only `propext`, `Classical.choice`, `Quot.sound`
   for every locked and public theorem.

## Changing a locked statement

Needs the author's explicit approval: edit the entry, regenerate with `python3 scripts/a2_make_lock.py`,
and review the diff of `a2-truth-gate.lock.json`. Approval status in the lock: standing rule of the author
(2026-11-24): approved if the statements match and the matching statement typechecks through the kernel as passing.

Approval of entries: `bash scripts/a2-verify-lock.sh --require-approval` additionally fails if any entry is still marked `PENDING AUTHOR APPROVAL` (entries without a per-entry field are covered by the lock-level standing rule of 2026-11-24). The Shoup entries and the follow-up entries are `APPROVED` under the standing rule of 2026-12-15: once the paper is verified to match the repository's proven Lean statements, no further author sign-off is awaited.
