# SKELETON_B: beta bounds batch (`BHHLean/Beta/`)

Verdict: the scout's route (`BETA_scout.md` items 1-4) is correct; no factor errors found. All constants re-derived by hand and numerically (`beta_sanity_check.py`, `python3 -I`, numpy only). `lake build BHHLean` passes; 14 declarations are `sorry`, all in `Insert.lean` (1) and `Second.lean` (13).

Results (all strip-free, see below): `5/8 <= beta <= 2` (every `IsBHHConstant`), `1/2 <= beta_M <= 1` (every `IsMSTConstant`), `5/16 <= beta_S <= 1` (every `IsSteinerConstant`), up from `[0.1995, 4]`, `[1/4, 4]`, `[0.0997, 4]`. Existence forms: `bhh_existence_improved`, `randMST_improved`, `steiner_improved`.

## Modules (import order)

| Module | Content | State |
|---|---|---|
| `Beta/Basic` | strip-free `a_n/sqrt n -> beta` for BHH / MST / Steiner constants (the existing versions carry a `beta <= 4` conjunct, so depend on the ported strip lemma) | proved |
| `Beta/Lower` | `nnSum <= L` (all `n`), `1/2 <= beta` | proved |
| `Beta/Insert` | generic insertion-in-expectation, `sqrt k * E d -> 1/2`, `beta <= 2`, `beta_M <= 1` from the analysis lemma | 1 sorry |
| `Beta/MstLower` | rooted charging `N - d_r <= MST`, `beta_M >= 1/2` (parent lemma and injectivity proved, via `SimpleGraph.dist`) | proved |
| `Beta/Second` | `nn2Sum`, `N + N2 <= 2L` (Part A), `E N2/sqrt n -> 3/4` (Part B), `5/8 <= beta` | 13 sorry |
| `Beta/Main` | `bhh_bounds`, `mst_bounds`, `steiner_bounds`, `*_improved`, `steinerLen_le_mstE`, `beta_S <= beta_M` | proved |

Independence from the strip lemma: `docs/proofs/strip_independence_check.lean` walks the proof-term constants of each final theorem and confirms none of `euclidTourLength_unitSquare_le(_aux)`, `expectedTourLength_le_strip` occurs (it does occur for `bhh_existence`, `Dens.tendsto_expectedTourLength_of_isBHHConstant`, `steiner_existence`). Run: `lake env lean docs/proofs/strip_independence_check.lean`.

## Sorry list (ordered)

`Insert`: `limit_le_two_mul_of_increment_bound` (real analysis; `0 <= c` hypothesis needed, else `Sum k^{-1/2}` has the wrong direction; `hab` only for `k >= 1`).

`Second`, Part A: `exists_two_tour_neighbours` (index bookkeeping with `exists_optimal_euclidTour`, `finRotate`; both sums equal `L` by reindexing; distinctness of prev/next/self uses `n >= 3`).
Part B (mirrors `ClarkEvans/ExpectTail`, `Expect`): `measurable_nn2Sum`, `integrable_nn2Sum`, `measurable_tailG2` (antitone in `s`: `P(Bin(k,A) <= 1)` is decreasing in `A`), `tailG2_nonneg`, `integral_nn2Sum_eq`, `nnLaw_tail2_eq`, `integral_nn2To_eq_tail`, `expectation_nn2Sum_div_sqrt`, `tailG2_le`, `tendsto_tailG2`, `integral_exp_neg_pi_sq_mul`, `tendsto_integral_tailG2`.

Proved glue already in place: `nn2To_le_max`, `nnDist_add_nn2To_le`, `nnSum_add_nn2Sum_le_two_mul`, `tendsto_expectation_nn2Sum` (from the sorry'd pieces), `integral_nnSum_add_nn2Sum_le`, `five_eighths_le_of_tendsto`.

## Statement review (adversarial)

* Truth: all final inequalities are consistent with the literature values (beta ~ 0.7124, beta_M ~ 0.633, beta_S ~ 0.55; recalled, unchecked) and the simulations in the scout; none is used.
* Edge cases: `nnSum <= L` holds for all `n` (`n <= 1`: both sides 0; `n = 2`: equality `2d`). `N + N2 <= 2L` is stated only for `n >= 3`; for `k <= 1` the junk `nn2To = 0` is never used (`nnLaw_tail2_eq`, `integral_nn2To_eq_tail` need `k >= 2`; `expectation_nn2Sum_div_sqrt` needs `n >= 3`). `tail2Int` uses ℕ-subtraction `k - 1` only with `k >= 2`.
* Ties and duplicate points: `d_i` is a min over indices `j != i`, so duplicates give 0 (tested in python with 1/3-grid points); `nn2To` is the second smallest WITH multiplicity (max over deleted index of the min of the rest). The tail uses the closed disc, matching `discArea`.
* Quantifiers: the statements are `forall beta, IsXConstant beta -> bounds`, non-vacuous (`bhh_existence_improved` etc. give witnesses; the hypotheses are satisfiable by `exists_iid_uniform_sequence`). `limit_le_two_mul_of_increment_bound` is quantified over `a b c beta` with the limits as hypotheses.
* Domination in `tailG2_le`: stated with an existential `C`; numerically `C = pi` works (`tailG2 n s <= pi (1+s^2) e^{-s^2/24}`, worst ratio 0.29 on tested `n in {3..100}`, `s in [0.3, 8]`). Derivation: `A <= pi r^2` gives `(n-1)A <= pi s^2`; the `(1-A)^{n-2}` factor is `tailG_le` at `n-1` with `s' = s sqrt((n-1)/n) >= s sqrt(2/3)`.
* `Beta/Second.nn2Sum` is defined by cases on `n` (zero or succ) so that it is definitionally `sum_i nn2To (x i) (x o i.succAbove)`; it differs from `nnSum`'s intrinsic form but no bridge lemma is needed.

## Checked derivations (factors)

1. `L >= N`: factor 1 (`L` = sum of out-edges, each `>= d_i`). Then `E N_n/sqrt n -> 1/2` gives `beta >= 1/2`.
2. Insertion: `a_{k+1} - a_k <= 2 e_k`, `E N_{k+1} = (k+1) e_k`, so `sqrt k e_k -> 1/2` (proved in `tendsto_sqrt_mul_integral_nnDistTo`, which confirms the factor). `b_k sqrt k -> 1`, `sum_{k<n} k^{-1/2} <= 2 sqrt n`, so `beta <= 2*1`; MST has `b_k = e_k`, `c = 1/2`, `beta_M <= 1`. Honest losses: factor 2 in the insertion (tour only) and 2 from the sum.
3. Rooted MST: `sum_{v != r} d_v <= weight(T)`, factor 1 (python: `N - d_max <= MST` on 3000 random and tie-heavy instances, `n <= 8`). `d_r <= sqrt 2` is why the statement is `N <= MST + sqrt 2` on the unit square.
4. `2L = sum_i (e_in + e_out)`, per vertex the two distinct neighbours give `d1 + d2 <= e_in + e_out` (python brute-force TSP, `n = 3..8`, with duplicates: no violation). `E d2 sqrt n -> 1/2 + pi/(4 pi) = 3/4` (numeric integral 0.75; interior Monte Carlo `n = 4000`: d1 0.4996, d2 0.7472). So `beta >= (1/2)(1/2 + 3/4) = 5/8`.
5. Steiner: the scout's disc argument `S >= N/2` only gives `1/4`, no gain over `beta_T/2 >= 5/16`; improvement beyond needs the Steiner ratio (Du-Hwang), out of scope. Upper `beta_S <= 1` via `S <= MST` (`steinerOn_le_mstOn`) and `beta_M <= 1`; also available directly from `Steiner.steinerLen_le_succAbove_add` (coefficient 1) but not needed.

## Doubts and difficulty

* No gap found. Only presentational doubt: `bhh_existence` and `Dens.*` keep their strip dependence (their statements carry `beta <= 4`); the new `*_improved` theorems are the strip-free forms. Mention in README if the independence claim is advertised.
* Difficulty: `limit_le_two_mul_of_increment_bound` ~80 lines (epsilon-management, partial sums of `k^{-1/2}`); `exists_two_tour_neighbours` ~100-150; Part B ~450 lines, hardest `tendsto_tailG2` (~120, copy of `tendsto_tailG` plus `(n-1)A(1-A)^{n-2} -> pi s^2 e^{-pi s^2}`) and `tailG2_le` (~100); `integral_exp_neg_pi_sq_mul` ~30 (Mathlib Gaussian moments); `tendsto_integral_tailG2` ~50 (dominating `C(1+s^2)e^{-s^2/24}`, `integrable_rpow_mul_exp_neg_mul_sq`).
* Not done: strip-in-expectation upper bound (`beta <= 1.155`, scout item U1), Steiner beyond `5/16`.
