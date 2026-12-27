# SKELETON_BH: F5 strip-expectation route, `β ≤ 0.946`

Source: `B3_exact_strip.md`, `B3_REVIEW.md` (3-product-term ramp formulation). Files `BHHLean/BetaHat/*.lean`, imported from `BHHLean.lean`; `lake build` passes with 38 `sorry`, all listed below. Not committed. Independence check extended in `strip_independence_check.lean` and `strip_independence_modcheck.lean` (final theorem, `beta_le_Kc`, `bhh_bounds_hat`, `expectedTourLength_le_H`, `pointwise_H`, plus `dist_le_hat`, `tendsto_bH`): all `false` now, and MUST be re-run after the provers finish (sorries hide dependencies).

## Verdict
No mathematical gap. Final theorem `BetaHat.beta_le_0_946 : IsBHHConstant β → β ≤ 946/1000` (via `beta_le_Kc : β ≤ Kc`, `Kc_lt : Kc < 0.9455`), the finite-n theorem `expectedTourLength_le_H`, `pointwise_H`, `integral_edgeSum_fH_le`, `tendsto_bH`, the node glue `node_sqrt_le`, `Pt8_lt`, `Kc_lt` are PROVED modulo the sorries. Nothing from `TourGeomAux_strip` is used (reuses `walk_le`, `succSum_eq_edgeSum`, `expect_*Sum`, `Ystrip_*`, `Ycen_*`, `integral_edgeSum_split`, `kSeq`, `tendsto_kr`, `tendsto_k_exp`-pattern, the glue of `BetaStrip.Main`).

Design: `fH n t u = Σ_{j<3} aA n j t * bB j u`, `aA n j t = (√n)^j/√n · A_j(√n t)`, `bB = 1, |u|, u²`; `A_j` = chord interpolation of `qTab · j` on nodes `0,1/4,1/2,1,2` in ramp form (+ `(x-2)₊` for `j = 0`); `c₀ = 7/4`; `Jc j λ = ∫₀^∞ A_j e^{-λx}` closed form; `Hbound n k = n(n-1) Σ_j (√n)^j/n · Jc_j(λ_n) Y_j + 2n Σ_j (√n)^j/n · Jc_j(λ'_n) Ȳ_j + k(1-1/k)^n (q₄₀+√n)/√n`.

## Modules
| module | lines | content | sorries |
|---|---|---|---|
| Hats | 100 | `ramp nodeX qTab slope interpA Afun cellS`, continuity, `Afun_nonneg`, `Afun_tail` | `interpA_node interpA_cell interpA_tail interpA_nonneg` |
| Majorant | 82 | 5 node quartics, `node_sqrt_le` (proved), chord, Lipschitz, `dist_le_hat` | `node0_poly node1_poly node2_poly node3_poly node4_poly chord_sqrt sqrt_lipschitz_x dist_le_hat` |
| Pointwise | 122 | `aA bB fH` + continuity/nonneg (proved), strip width, `edgeSum` linearity/monotonicity, `pointwise_H` (proved) | `abs_sub_le_of_strip_eq abs_sub_cen_le edgeSum_zero edgeSum_smul edgeSum_finsetSum edgeSum_mono_on dEdge_le_fH` |
| Integrals | 80 | `Jc`, ramp/exp integrals, weighted comparison | `integral_ramp_exp integrableOn_ramp_exp integral_exp_Ioi integrableOn_exp_Ioi integral_Afun_exp integrableOn_Afun_exp int_weight_single_le int_weight_pair_le` |
| Assembly | 171 | `dcoef Ystr Ycn lam empTerm Hbound`, moments glue, bounds, `integral_edgeSum_fH_le`, `expectedTourLength_le_H` (proved) | `E_pair_le E_start_le E_end_le E_empty_le` |
| Limit | 91 | `cden Kc bH`, `sqrt_le_kSeq`, `tendsto_bH` (proved) | `tendsto_lam continuousAt_Jc tendsto_pairTerm tendsto_bdryTerm tendsto_emptyTerm` |
| Numeric | 47 | `Pt8` (explicit rational polynomial in `t = exp(-7/16)`), `Pt8_lt`, `Kc_lt` (proved) | `Kc_eq_poly exp_neg_seven_sixteenths_lt` |
| Main | 44 | `beta_le_Kc beta_le_0_946 bhh_bounds_hat` | none |

## Prove batches (statements frozen, all can run in parallel; dependency order within a batch is only through frozen statements)
* **A numeric** (~180 lines, riskiest): `node0_poly node1_poly node2_poly node3_poly node4_poly Kc_eq_poly exp_neg_seven_sixteenths_lt`. Node quartics: margins `Q²-x²-y²` are tiny (min 5e-4 at `y=0` for node 1/4, 1.8e-3 near `y=0.868` for node 1); split `y ∈ [0,7/4]` into <= 3 intervals, hints `mul_nonneg (y-a) (b-y)` and `sq_nonneg (y - 0.868)`. `Kc_eq_poly` is `simp`/`Fin.sum_univ_succ`/`Real.exp_nat_mul` and `ring` (target coefficients checked by exact `Fraction` arithmetic and numerically = 0.945389). `exp(-7/16) < 0.6457` (true 0.645648): needs `exp(7/16) > 1.5487`, Taylor lower bound, degree 5 needed (degree 4 gives 1.548686 < 1.548707).
* **B hats and convexity** (~200): `interpA_node interpA_cell interpA_tail interpA_nonneg chord_sqrt sqrt_lipschitz_x dist_le_hat`. `dist_le_hat`: case `x ≥ 2` then case split on the four cells.
* **C integrals** (~250): the eight `Integrals` lemmas. `int_weight_*_le`: `(1-t/k)^m ≤ exp(-m t/k)`, `∫₀¹ ≤ ∫₀^∞`, substitution `x = s t` (`MeasureTheory.integral_comp_mul_left_Ioi`); pair version from single version via `(1-t) ≤ 1` (or the same proof).
* **D edge sums and strips** (~250): `abs_sub_le_of_strip_eq abs_sub_cen_le edgeSum_zero edgeSum_smul edgeSum_finsetSum edgeSum_mono_on dEdge_le_fH`. `edgeSum_mono_on`: termwise `Finset.sum_le_sum` + `split_ifs` on the four sums; hypotheses from `hq` (all points in the unit square) and the two strip-width lemmas.
* **E expectations** (~200): `E_pair_le E_start_le E_end_le E_empty_le` from `expect_*Sum`, `Ystr_eq`, `Ycn_eq`, `int_weight_*_le`, `integral_Afun_exp`; `c/s = dcoef n j` uses `s² = n`, `((n-2:ℕ):ℝ) = n-2`.
* **F limits** (~250): `tendsto_lam continuousAt_Jc tendsto_pairTerm tendsto_bdryTerm tendsto_emptyTerm`. Reuse `tendsto_kr`, `tendsto_ratio1`, `tendsto_k_exp`, `tendsto_inv_sqrt_nat`; for `tendsto_emptyTerm` use `(1-1/k)^n ≤ exp(-n/k)`.
Estimate: ~1100-1300 lines on top of the ~600 skeleton glue.

## Adversarial checks done (statements)
Numerics (python, `/tmp/bh`): `Kc = 0.9453890`, equals the polynomial `Pt8(exp(-7/16))` (all coefficients positive, so monotone; `Pt8(0.6457) = 0.945406 < 0.9455`); pointwise slack `A₀+A₁y+A₂y² - √(x²+y²) ≥ 6.2e-4` on a 6000×140 grid, `x ∈ [0,60]`, `y ∈ [0,7/4]`; node polys positive on a 200001-point grid; Monte Carlo with my own `fH` and `Hbound` for `n = 4,5,6,10,30,200,2000` (`k = ⌈√n/1.75⌉`): every edge has `fH ≥ dEdge` (min slack 1.4e-5 to 4e-4), and `E Σ fH ≤ Hbound` (e.g. n=2000: 42.38 vs 43.26; `Hbound/√n = 0.96737` matches B3).
Per statement: strip-width lemmas hold for `y = 1` (top strip clipped to `k-1`, interval `[(k-1)/k, 1]`) and `k = 1`; `edgeSum_mono_on` needs only `q ∈ unitSquare` (no `NoTies`), RR has `t > 0`, SR/RE `t ≥ 0`, SE is `(1,0)`; `dEdge_le_fH` needs `n ≥ 1` (so `√n > 0`; for `n = 0` `aA` has `/0`), `√n ≤ 7/4 k` gives `y ≤ 7/4`; empty term needs `n ≥ 4` (`√n ≥ 2` so `Afun 0 √n = q₄₀ + √n - 2`), hence all finite-n statements assume `4 ≤ n`; `m = n-2 ≥ 2`, `n-1 ≥ 3` so `λ > 0`; `1-1/k = 0` at `k=1` is harmless (`0^n`, `n ≥ 1`); no ENNReal, ℕ subtraction only in `(n-2, n-1)` exponents inside `expect_*` (handled by the cast `Nat.cast_sub`); `IsBHHConstant β` is non-vacuous (existing `bhh_existence`); quantifier order in the final theorem is `∀ β, IsBHHConstant β → β ≤ 946/1000`; `Ystr`/`Ycn` match `Ystrip_{one,abs,sq}`, `Ycen_{one,abs,sq}` (proved glue `Ystr_eq`, `Ycn_eq` compile).

## Doubts
* The node quartics are the one real risk (thin margins). Fallback: 4 nodes `{0,1/2,1,2}` (`β ≤ 0.951`) means replacing `nodeX/qTab` (5→4 rows) and the constants in `Numeric`; every other statement is node-generic via `Fin` sums, so the change is mechanical. Not implemented.
* `Kc_lt`'s margin: `9.4e-5` below 0.9455 given `t < 0.6457`; the exp bound needs only `5e-5` precision, low risk. Final stated constant 0.946 has `6e-4` of slack.
* `tendsto_pairTerm` is heavy algebra (limits of `(n-1)/(k√n)`, `(√n/k)^j`); split per `j` if needed.
* `Pointwise.edgeSum_finsetSum` is stated for a general `Finset ι` (needs `DecidableEq` only in the proof via `Finset.induction`).
* Independence: the chain of imports reaches `TourGeom` (via Index) as for BetaStrip; the requirement is met at proof-term level (checks above).
