# Truth Gate for the (A2) follow-up paper

Copyright (c) 2026 Benjamin Stanley Frohman. Released under the Apache License 2.0.

| Piece | File |
| --- | --- |
| Paper | `paper/a2-followup.tex` |
| Transcriptions and correspondences | `EllipticCurve_y2_x3_x2_12/A2FollowupSemantics.lean` |
| Lock | `a2-followup-truth-gate.lock.json` |
| Checker | `scripts/a2-followup-verify-lock.sh` |
| CI | `.github/workflows/a2-followup-truth-gate.yml` |

Locked theorems (all `APPROVED`, approved under the author's standing rule of 2026-12-15 (4:44 PM CT)): `queries_ge_of_rand_dlog_success`,
`not_A2_of_perfect_poly_inverter`, `A2_faithful_implies_PneNP`.

`A2_faithful` and `PneNP` are not proved. The bridge is conditional on
`Hyp_PeqNP_implies_perfect_dlog`.
