# Hygiene / axiom audit (2026-12-27)

`lake build BHHLean` OK (18593 jobs); `lake build BHHLean.Dens.Final` OK. Script: `/tmp/bhh_verify/audit2.lean`.

**Axioms.** `#print axioms` on 26 headline theorems (Main, Dim, Dens incl. `bhh_density`,
`bhh_density_unconditional`, MST, NNLower, `nnCost_le`, McDiarmid, Efron-Stein): all only
`[propext, Classical.choice, Quot.sound]`. Sweep of all 823 non-internal theorems in `BHHLean.*`
(incl. McDiarmidGeneral, Dens.Final): 0 with `sorryAx` or other axioms.

| Pattern (code, 56 files) | Hits |
|---|---|
| `sorry` | 0 in code; 6 stale doc-comment mentions |
| `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque`, `ofReduceBool`, `decide +kernel` | 0 |
| `maxRecDepth` / `maxHeartbeats` overrides | 0 |
| theorems with conclusion `True` | 0 |
| "Classical.choice-free" claims | 0 |

**Smells (minor).**
- Stale comments: `Dens/Future.lean:12` ("sorry-ed STATEMENT"), `TourGeom.lean:12` ("Every sorry is a FROZEN target"), "SKELETON v2" headers in `Main.lean`, `Dim/Main.lean`, `Variance.lean`.
- `BHHLean.lean` does not import `BHHLean.Dens.Final`, so `lake build BHHLean` skips it; add the import.
- `lean4checker` unavailable: no independent kernel replay.
