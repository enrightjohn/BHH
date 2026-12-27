# REVIEW_S: adversarial statement review, Track S (Steiner tree, `S_n/sqrt n -> beta_S`)

Scope: `S1_steiner.md`, `S1_check.py`, `BHHLean/Steiner/*.lean` (10 modules, 35 sorries in 5 files, counted:
Mst 11, Defs 13, Cont 2, Cells 2, Strat 7; Growth, Limit, Variance, AlmostSure, Main have none).
`lake build BHHLean.Steiner.Main` passes (only `declaration uses sorry` / unused-variable warnings).
`S1_check.py` rerun (`python3 -I`, 65 s): all checks pass as in the doc (smallest margin `OPT/2 - S`: 0.005, tight at n=2).

**Verdict: all 35 sorry-statements are TRUE as stated; main theorems faithful and non-vacuous; no fixes needed.**

| Sorry (file) | Edge cases checked | Result |
|---|---|---|
| `mstOn_fin`, `mstOn_comp_equiv` (Mst) | `Fin (card (Fin n))` vs `Fin n` is a reindex; `mstWeight` is reindex invariant | true |
| `mstOn_isEmpty`, `mstOn_eq_zero_of_card_le_one` | `Fin 0`: no `IsTree` (needs `Nonempty`), `iInf` over empty = 0; `Fin 1`: only tree `bot`, weight 0 | true |
| `mstOn_le_graphLen` (LN) | `H.Connected` forces `Nonempty ι`; spanning tree `<= H`; weights `>= 0`; no loops in `SimpleGraph` | true |
| `mstOn_sumElim_le_star` (LM) | `κ` empty: trivial; `ι` empty forces `κ` empty (via `j`): `0 <= 0`; coincident points: weight-0 edges fine | true |
| `mstOn_sumElim_le_merge` (LG) | `a`, `b` supplied so both nonempty; no factor 2 | true |
| `mstOn_smul` (`s >= 0`), `mstOn_translate` | `s = 0`: all points coincide, both sides 0 (so `s>=0` is right; sup-metric not an issue since `toE`) | true |
| `mstOn_le_euclidTourLengthOn`, `euclidTourLengthOn_le_two_mul_mstOn` | `card >= 2` hypothesis; T1/T3 reindexed | true |
| `steinerOn_le_mstOn`, `_le_mstOn_sumElim` | `(0,empty)`: `Sum.elim x e` re-indexes `x`; any `κ` reindexed to `Fin m` | true |
| `steinerOn_isEmpty` | `ι` empty: terms are MSTs of Steiner points only, `>= 0`, `m=0` gives 0, so inf = 0 | true |
| `steinerOn_eq_zero_of_card_le_one` | `0 <= S <= T = 0` | true |
| `steinerLen_two` | `OPT(2 pts) = 2d` (`cycleLength` over `Perm (Fin 2)`), `S<=T=d`, `OPT<=2S`; `x0=x1` gives 0=0 | true |
| `steinerOn_comp_equiv` (LR), `steinerOn_comp_le` (S1) | `κ` empty ok; `D = ι \ range f` as extra Steiner points, reindexed to `Fin m` | true |
| `steinerOn_sumElim_le` (S3) | `a, b` given; two independent `le_ciInf`; no attainment needed | true |
| `steinerOn_smul` (`s>0`), `steinerOn_translate` | bijection on Steiner data; `s>0` needed (`s=0` would also hold but is not claimed) | true |
| `steinerLen_le_succAbove_add` (S2) | `n >= 1`: `nnDist` is a real min over `n` others (no junk 0); `(x_{-i} ⊔ y, x i)` re-indexes `x ⊔ y`; LM with nearest terminal; tight (ratio 1.000 numerically) | true |
| `steinerLen_append_le` | `Fin (a+b) ≃ Fin a ⊕ Fin b`; `i,j` supplied | true |
| `euclidTourLength_le_two_mul_steinerLen` (S5) | `n<=1`: `OPT = 0` (empty sum / `d(x0,x0)`); `n>=2`: `OPT(x) <= OPT(x ⊔ y) <= 2T` for every `(m,y)`, `card >= 2` holds | true |
| `abs_steinerOn_sub_le` (S6) | `ι` empty: `0 <= 0`; terminals `x'`, Steiner family `(x, y)`, LM with `j = inl`; swap | true |
| `continuous_steinerOn` | Lipschitz w.r.t. sum of Euclidean distances, equivalent to product topology on `ι → ℝ×ℝ` | true |
| `steinerOn_cells_induction` | arbitrary `s` with `hs`; ties in `s` give link `<= √2/m`; `b` itself is a max so remove `b`, new max `b'` has `s b' <= s b`; `S = ∅` vacuous (`∀ b ∈ S`) | true |
| `steinerLen_cells_le` (S7) | `n=0`: `0 <= 0 + const`; empty cells contribute 0; `S0` = nonempty cells; `snakeIdx_lt` gives `s_b <= m²` so total `m + √2 m`; numerics margin 3.3 | true |
| `integral_steinerOn_pi`, `integral_steinerOn_marginal` | `card = 0`: both 0; reindex measure-preserving | true |
| `integral_stratum_z_steiner` | `hint` hypothesis supplied (consumer has `integrable_stratumSteiner`); `n=0`: both 0 | true |
| `measurable_stratumSteiner` | index type depends on `ω` but only finitely many cell patterns; on each, continuous in `Z`; same as proved `measurable_stratumTour` | true |
| `integrable_stratumSteiner` | `hm: 0<m`; `cellMap` lands in unit square a.e., bound `n√2` | true |
| `stratified_identity_steiner` | NO `hn : 1 <= n` unlike TSP version; `n=0`: LHS = Σ S(empty)=0, RHS `m * a_S 0 = 0`, still true; scaling `1/m>0`, `m²` cells give `m` | true |
| `expectedSteiner_le_stratified` | no `hn`; `n=0` trivial; `steinerCellConst*m >= 0` | true |

## Faithfulness, quantifiers, vacuity
* **Definition.** `steinerOn x = ⨅ (m, y), mstOn (x ⊔ y)` over `Σ m, Fin m → Pt`: unbounded `m` (Gilbert-Pollak attainment never used), `BddBelow` by 0 proved (`bddBelow_steinerOn`), index type nonempty. This equals the Steiner minimal tree length: a straight-line tree with extra vertices has length `>= MST(x ⊔ y)`, and `MST(x ⊔ y)` is such a tree. Not a junk `iInf`: the empty-terminal case gives 0 legitimately.
* **Sup-metric pitfall.** `mstOn` applies `mstWeight` to `toE ∘ w ∘ equivFin.symm`; `graphLen`, `euclidDist` Euclidean. No `mstWeight` on bare `Pt`.
* **Main theorems.** `IsSteinerConstant`/`L2` have the exact hypothesis list of `IsBHHConstant`/`IsBHHConstantL2` (every `Ω : Type`, any prob. measure, measurable iid `X`, `P.map (X i) = volume.restrict unitSquare`). Satisfiable by `exists_iid_uniform_sequence`, so `steinerConstant_unique` is real and `steiner_existence` not vacuous. Comparison quantifies `∀ βT, IsBHHConstant βT`; `bhh_existence` supplies one, so the clause is not vacuous either. `β ∈ [c₀/2, 4]` matches numerics (`β_S ≈ 0.55-0.60` expected, `β_TSP ≈ 0.712`).
* **ℕ truncation.** `(κ - 1) * m^2` in `expectedSteiner_cell_ineq` has `κ>=2`; no other ℕ subtraction in sorry statements.
* **a.e. vs everywhere.** `S <= n√2` only a.e. (unit square); used only for integrability/L² and in the S7 application via `cellMap_near_centre` (a.e. in `Z`), consistent with the statements (`hx` is a hypothesis in S7).
* **Measure-dependent index types.** `measurable_stratumSteiner` / `integrable_stratumSteiner` come first among Strat chunks (otherwise the Bochner integral could be junk 0).

## DAG
`Mst → Defs → {Cont, Cells} → Strat → Growth/Limit → Variance/AlmostSure → Main` (Growth, Limit, Variance, AlmostSure, Main are sorry-free). Every sorry is consumed. No cycles, no unused stubs.

## Cosmetic / doubts (not required)
* `steinerLen_le_succAbove_add` has an unused `hn : 1 <= n` (linter warning); harmless, statement also true for `n = 0`.
* `S1_steiner.md` says P3 needs `n>=1` implicitly via TSP; the Lean Steiner statements correctly drop it.
* Hardest chunks: `mstOn_comp_equiv` (graph iso reindexing), `mstOn_sumElim_le_*` (map of spanning tree to `Sum` index, connectivity), `steinerOn_cells_induction`, `measurable_stratumSteiner`.

**Required fixes: none.**
