# SKELETON_S: Steiner tree length `S_n/sqrt n -> beta_S` (namespace `BHHLean.Steiner`, `BHHLean/Steiner/*.lean`)

Main: `steiner_existence : ∃ β, bhhLower/2 ≤ β ∧ β ≤ 4 ∧ IsSteinerConstant β ∧ IsSteinerConstantL2 β ∧ ∀ βT, IsBHHConstant βT → βT/2 ≤ β ∧ β ≤ βT`
(`Steiner/Main.lean`). Same quantification as `IsBHHConstant`/`IsBHHConstantL2` (all `Ω : Type`, iid uniform `X`).
Functional `steinerLen x = ⨅ (m, y : Fin m → Pt), mstOn (x ⊔ y)`, `mstOn w = mstWeight (toE ∘ w ∘ equivFin.symm)`.
Plan: `S1_steiner.md`. 35 sorries in 5 files; `lake build BHHLean.Steiner.Main` passes. Review: `REVIEW_S.md` (all true, no fixes).

| Module | Content (S1 section) | Sorries | Difficulty |
|---|---|---|---|
| Mst | `mstOn`, `graphLen`, LR, LN, LM, LG, scaling, T1/T3 transfer | 11 | hard-ish (graph API: Iso.isTree_iff, tree on `Sum` index), ~250 lines |
| Defs | `steinerOn`, L0, S1 `comp_le`, S2, S3, S4, S5 lower | 13 | medium, ~300 (mostly reindex + `le_ciInf`) |
| Cont | S6 Lipschitz, continuity | 2 | easy-medium, ~60 |
| Cells | S7 cell induction (`steinerOn_cells_induction`, `steinerLen_cells_le`) | 2 | medium, ~150 (copy of `cells_induction`) |
| Strat | P3 for `steinerOn` (pi/marginal integrals, measurability, integrability, stratified identity) | 7 | medium-hard, ~220 (copy-modify of `Stratify`) |
| Growth, Limit, Variance, AlmostSure, Main | P2, P4/ACL, Efron-Stein, a.s./L², main theorem | 0 | proved from the above |

## Deliberate choices
* Steiner points are free `Fin m` vertices of an MST, `m` unbounded; attainment never used.
* `steinerCellConst = 1 + √2` (TSP `2(1+√2)`); S2 constant 1; S5 lower bound `OPT ≤ 2S`.
* Stratified statements carry no `1 ≤ n` hypothesis (true for `n = 0`).
* `β_S ≤ β_MST` is NOT claimed.

## Doubts
* None blocking. `mstOn_comp_equiv` and the LM/LG tree constructions are the likeliest time sinks.

**Status 2026-12-27:** statements reviewed true; prove workflow pending.

**Status 2026-12-27:** all 35 sorries proved (swarm); `steiner_existence`, `steinerConstant_comparison` use only std axioms.
