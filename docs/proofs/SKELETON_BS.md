# SKELETON_BS: strip-expectation route, `β ≤ 2/√3` and `β ≤ (4/3)^(1/4)`

Source: `B2_strip_expectation.md`, `B2_REVIEW.md` (all section-7 fixes applied). Files `BHHLean/BetaStrip/*.lean`, imported from `BHHLean.lean`; `lake build` passes (52 `sorry`, all in the lists below). Not committed.

## Verdict
No mathematical gap found; every statement was re-checked (list at the end). Final theorems, glue and both finite-n theorems (`expectedTourLength_le_L1`, `expectedTourLength_le_J`), Lemma D assembly (`walk_le`), pointwise bounds, AM-GM (`integral_sqrt_mul_le`), `const_J` are PROVED modulo the sorries. Independence check (`strip_independence_check.lean`, extended) reports `false` for all new finals. It must be re-run after the provers finish, since `sorry` bodies hide dependencies. The `import` chain still reaches `TourGeomAux_strip` through `TourGeom` (where `euclidTourLength_comp_le` lives); the requirement is met at proof-term level, not textually.

No MST/Steiner consequence: `β_M ≤ β_T`, `β_S ≤ β_T` (existing comparisons) only give `β_M, β_S ≤ 1.0746 / 1.1547`, weaker than the existing `≤ 1`. Nothing added.

## Design (deviations from the doc, per review)
* `Phi k (x,y) = (tau, y)` involution; `Phi_measurePreserving` once; all sums (`pairSum startSum endSum emptySum edgeSum`, `Vsum`, `Zsum`) are indexed indicator-weighted sums of the `Phi`-images `q`; no parity afterwards.
* Index type `Ix n k = Fin n ⊕ (Fin k × Bool)`, `euclidTourLengthOn`, key `(strip, rank, τ, idx)` injective (stable sort); `IsSuccIn`, `succSum` defined by "no key strictly between", no sorting in statements.
* Lemma D (`walk_le`) deterministic, ALL `p`, no hypothesis on the square; `NoTies` only in `succSum_eq_edgeSum`; the square only in `succSum_abs_tau`/L1.
* Final theorem via `Tendsto b_n` + `le_of_tendsto_of_tendsto`, no limsup; `kSeq c n = ⌈√n/c⌉₊`.

## Modules (lines incl. proved glue) and sorry'd declarations
| module | lines | content | sorries |
|---|---|---|---|
| Index | 203 | strip, cen, tau, Phi, Ix, keys, succSum | `Phi_measurePreserving augIdx_injective augKey_injective augGKey_injective` |
| Walk | 159 | generic sorted walk, global successors, geometry, `walk_le` | `exists_sorted_equiv cycle_sum_split sum_isSucc_reindex sorted_endpoints isSucc_augGKey_iff succ_sum_split augGKey_endpoints euclidDist_augPtP_same_strip connector_dist wrap_dist_le connector_sum_le` |
| Count | 75 | Fact C/T, CS, L1 | `succSum_one succSum_abs_tau succSum_dEdge_le` |
| Pairs | 148 | edge sums, `NoTies`, bridge, pointwise L1/J | `ae_noTies succSum_eq_edgeSum measurable_edgeSum edgeSum_abs_le integrable_edgeSum` |
| Region | 83 | F0, F1, F2 | `prob_avoid expect_single_avoid expect_pair_avoid measure_band measure_band_left measure_band_right measure_strip` |
| Moments | 87 | F3, expectations of the four sums | `Ystrip_one Ystrip_sq Ystrip_abs Ycen_one Ycen_sq Ycen_abs integral_pair_factor integral_single_factor expect_pairSum expect_startSum expect_endSum expect_emptySum` |
| L1 | 70 | `Vstar`, Theorem L | `J1_le J2_le integral_Vsum_eq integral_Vsum_le` |
| Jensen | 151 | `Astar Hstar`, Theorem J | `K2_le K2'_le integral_Zsum_eq integral_Zsum_le` |
| Main | 114 | limits, finals | `tendsto_bL tendsto_bJ` |

## Sorted-walk lemma (hardest) split
Generic part (any linear order, no strips): `exists_sorted_equiv` (Mathlib `orderIsoOfFin`-style, ~30 lines), `cycle_sum_split` (`Fin.sum_univ_castSucc`, `finRotate`, ~50), `sum_isSucc_reindex` (~60), `sorted_endpoints` (~25); glue `euclidTourLengthOn_le_succ_add_wrap` proved. Strip part: `isSucc_augGKey_iff` (~120, the main case analysis), `succ_sum_split` (~60), `augGKey_endpoints` (~30), geometry `euclidDist_augPtP_same_strip connector_dist wrap_dist_le connector_sum_le` (~40 each), injectivity of keys (~20 each), `succSum_one` (~120, per-strip chain count: induct/bijection successor map, hardest in Count), `succSum_abs_tau` (~100, telescoping; best proved together with `succSum_one` by the same per-strip chain lemma). Total ~700 as budgeted.

## Provers: suggested independent batches (dependency order)
1. leaves: `Phi_measurePreserving augIdx_injective augKey_injective augGKey_injective exists_sorted_equiv cycle_sum_split sum_isSucc_reindex sorted_endpoints prob_avoid measure_band measure_band_left measure_band_right measure_strip Ystrip_one Ystrip_sq Ystrip_abs Ycen_one Ycen_sq Ycen_abs J1_le J2_le K2_le K2'_le tendsto_bL tendsto_bJ ae_noTies succSum_dEdge_le`
2. need batch 1 statements only (can run in parallel since statements are frozen): `isSucc_augGKey_iff succ_sum_split augGKey_endpoints euclidDist_augPtP_same_strip connector_dist wrap_dist_le connector_sum_le succSum_one succSum_abs_tau succSum_eq_edgeSum measurable_edgeSum edgeSum_abs_le integrable_edgeSum expect_single_avoid expect_pair_avoid integral_pair_factor integral_single_factor`
3. `expect_pairSum expect_startSum expect_endSum expect_emptySum integral_Vsum_eq integral_Vsum_le integral_Zsum_eq integral_Zsum_le`

Line estimates (Lean): batch 1 ~700, batch 2 ~1000, batch 3 ~450, so ~2150 on top of the ~400 skeleton glue (doc estimate 1900-2600 holds). Hardest: `isSucc_augGKey_iff`, `succSum_one`, `succSum_eq_edgeSum`, `expect_pair_avoid`, `integral_pair_factor`.

## Doubts / things provers must know
* `expect_pair_avoid`/`expect_single_avoid` use a real-valued `F` with `Integrable` on `μ.prod μ`; the region measure is `(1 - t/k)` only for `u,v` in the square, so applications use `integral_congr_ae` with `ae_mem_unitSquare` (strip index `< k` needs `hk`).
* `integral_pair_factor` rewrites `∫∫` over the square as interval integrals: the `y = 1` boundary (strip `k-1`) is null; `strip k 1 = k-1` is consistent with `Ystrip`/`Ycen` which use the same `strip`.
* `expect_endSum` needs `b` even (the real `Δy` there is `c - y`); fine for `1, u², |u|`.
* `succSum_abs_tau` needs the points in the square (so `Δτ ≥ 0`; with sentinel ranks the keys do not need it).
* `integral_Vsum_eq`: `emptySum` contributes `f 1 0 = |0| = 0`; for `Zsum` it is `1`, included in the first group.
* Truncation: `n - 2`, `n - 1` appear only as ℕ exponents under `2 ≤ n`/`3 ≤ n`; real denominators are `((n:ℝ) - 2)` (checked with `pp.coercions`).
* `integral_Zsum_pos` was dropped: `integral_sqrt_mul_le` needs no positivity.
* `Beta.tendsto_expectedTourLength_of_isBHHConstant` (Beta/Basic) is used, not the `Dens` copy.

## Adversarial check log (statements)
Lemma D for `n = 0, 1, 2`: closure `cycle_sum_split` correct for `m = 1, 2`; walk with empty strips (`SE`), singleton strips, `k = 1` (no connectors, wrap `E_0 → S_0` has length `1 ≤ √2`), ties in `τ` (tie-break by `idx`; `NoTies` only in the bridge), reals with `y = 1` (strip clipped to `k-1`, `cen` inside the strip) and `y = 0`: all consistent. `connector_sum_le` stated `≤` though it is an equality. `succSum_one` for `n = 0` is `k`. Region measures need `0 ≤ s ≤ t ≤ 1`. `Phi` involution, maps the square to itself. Quantifier order of finals: `∀ β, IsBHHConstant β → …`; not vacuous (`bhh_existence_free`). Limit constants: `1/c + c/3` at `c = √3` is `2/√3` (proved); `√(2/c² + c²/6)` at `c² = 2√3` is `(4/3)^(1/4)` (proved, `const_J`). Remaining numerical risk: only the three real-analysis `Tendsto` lemmas and the 1-D integral bounds, all elementary.
