# SKELETON D3(b): BHH for unbounded support under `E‖X‖^{2+δ} < ∞` (T_B^-, T_B, T_N, shell lemma W)

Status 2026-12-27: `lake build` passes (0 errors, 25 sorry warnings repo-wide incl. older skeletons). Builds on proved T_A, T_A' (`Dens/General`, `Dens/GeneralSquare`). Statements follow `D3_singular_unbounded.md` §3 with the corrected list of `D3_REVIEW.md` (items 8-11). Moment `p = 2 + δ`, `δ > 0`; borderline `p = 2` NOT attempted.

## Modules (`BHHLean/Dens/`, imported from `BHHLean.lean`; order = dependency order)
| Module | Content | Proved | Sorry |
|---|---|---|---|
| `Shell` | `mem_sqR_iff`, `outTour`, `shellCount`, `shellA`, `outFn`, `outSum`, `shellConst`; strip bound in a centred square (`euclidTourLengthOn_le_of_norm_le`); `outTour_le` (W, both halves glued, shell cover `K` constructed) | yes | `outTour_le_shell` (W1), `shellA_le` (W2) |
| `Truncate` | `truncR`, `truncMeasure` (+ prob. instance, carried by `Q_R`), `integral_sqrt_acDens_truncMeasure`, `maxNorm`, `tour_le_trunc_add_tail` (combined deterministic bound, proved from the two comparison lemmas + W) | yes | `acDens_truncMeasure`, `euclidTourLength_trunc_le`, `euclidTourLength_le_trunc_add`, `euclidTourLength_le_sum_norm` |
| `UnboundedLower` | `sqrtLint` (ENNReal lintegral on all of `Pt`), `ofReal_setIntegral_sqrt_acDens`; T_B^- `bhh_lower_general` | partly | `ae_liminf_trunc`, `exists_nat_sqR_lt`, `bhh_lower_general`, `tendsto_atTop_of_sqrtLint_eq_top` |
| `Unbounded` | `outSum_eq_sum_range`, `bhh_truncated` (T_A' for `Y_i = truncR R X_i`, a.s. + L2, PROVED); B4, tail moments, SLLN inputs, `ae_limsup_bound`, `bhh_moment_ae`, L2 pieces, `bhh_moment_L2` | partly | see sorry list |
| `Necessity` | T_N (optional) | no | 4 |

## Sorry list (ordered; mathematical content vs assembly)
Deterministic geometry (independent, parallel):
1. `Shell.outTour_le_shell` (W1): dyadic shells, strip per shell (`euclidTourLengthOn_le_of_norm_le`, side `2^{k+2}R`), G3 chain over nonempty shells, connectors `≤ 8√2 ∑ 2^k R ≤ 16√2 M`. HIGH (about 700 lines; nonempty-shell chain bookkeeping, subtype indexing).
2. `Shell.shellA_le` (W2): Cauchy-Schwarz with weights `2^{-kδ}`, `m_k 4^k R² 2^{kδ} ≤ R^{-δ} ∑_{S_k} ‖x‖^{2+δ}`. Medium-low.
3. `Truncate.euclidTourLength_trunc_le`: G1 (`X_in ⊆ X`) + G2 for one insertion of `0`, duplicates free. Medium.
4. `Truncate.euclidTourLength_le_trunc_add`: G1 (`X_in ⊆ Y`) + one G3 merge, connector `≤ √2 (R+M)`; empty `in`/`out` by cases. Medium.
5. `Truncate.euclidTourLength_le_sum_norm`: star bound `L ≤ 2√2 ∑‖x_i‖` (induction or index-order tour + triangle). Low-medium.
Measure/analysis:
6. `Truncate.acDens_truncMeasure`: `acDens (μ|_{Q_R} + c δ_0) = f 1_{Q_R}` a.e. (`rnDeriv` of restrict, atom has rnDeriv 0 a.e.). Medium.
7. `Unbounded.integrable_sqrt_acDens_of_moment` (B4): C-S with `(1+‖x‖)^{-p}`, `integrable_one_add_norm` (finrank 2), `∫ (1+‖x‖)^p f ≤ ∫ (1+‖x‖)^p dμ`. Medium.
8. `Unbounded.tendsto_integral_sqrt_sqR`, `UnboundedLower.exists_nat_sqR_lt`: monotone convergence in `R`. Low.
9. `Unbounded.tendsto_tail_moment`: dominated convergence. Low.
Probability:
10. `Unbounded.ae_tendsto_avg_outFn`, `ae_norm_le_eps_sqrt`: `strong_law_ae` (identically distributed + pairwise independent from `hind`, `hlaw`); for the second, `‖X_n‖^p/n → 0` from consecutive SLLN averages, then `max_{i<n}‖X_i‖^p ≤ ∑ ≤ (m_p+1)n`, `p>2`. Medium.
11. `UnboundedLower.ae_liminf_trunc`: from `bhh_truncated` + `trunc_le` + `R/√n → 0`. Low-medium.
12. `UnboundedLower.bhh_lower_general`, `tendsto_atTop_of_sqrtLint_eq_top`: assembly (pick `R`, `ofReal_setIntegral_sqrt_acDens`, `ae_liminf_trunc` with `ε`; second: countable `c = k`). Medium.
13. `Unbounded.ae_limsup_bound`, `bhh_moment_ae`: assembly of `tour_le_trunc_add_tail` (proved), `bhh_truncated`, SLLN, countable intersection over `R ∈ ℕ`, `R → ∞`. Medium-high.
14. L2: `integrable_euclidTourLength_sq`, `tendsto_integral_maxNorm_sq` (Jensen for `t^{2/p}`), `integral_outSum_div_le` (linearity), `bhh_moment_L2` (triangle inequality in L², `‖T_n‖₂` bound via `tour_le_trunc_add_tail` and `trunc_le`). Medium-high (about 600 lines).
15. `Necessity.*` (optional): `two_mul_euclidDist_le_euclidTourLength`, `norm_sub_le_euclidDist`, `ae_frequently_norm_gt` (`measure_limsup_eq_one`, Borel-Cantelli II), `not_bounded_of_infinite_second_moment`. Low-medium.

## Statement choices (faithful to the plan / review)
* Shell lemma stated for any `M` bounding out-point norms and `K` with `‖x_i‖ ≤ 2^K R`; only `R > 0` needed (not `R ≥ 1`). `shellConst δ = (√(1-2^{-δ}))⁻¹`. Two halves + glued `outTour_le` (proved, including construction of `K`).
* T_B^-: `0 < β`, conclusion `∀ c, ofReal c < ofReal β * sqrtLint μ → ∀ᵐ ω, ∀ᶠ n, c < L_n/√n` (review F6, junk-free, ENNReal; `sqrtInt` not reused). Corollary for `sqrtLint = ⊤`.
* T_B: separate `Integrable (√acDens μ)` (B4), a.s. and L2 with a genuine Bochner `∫ √f` over `Pt`.
* Moment form `Integrable (‖x‖^(2+δ)) μ` (rpow, sup norm on `Pt`).
* `inCell`-style conventions untouched; truncation uses `sqR R` (closed square, `x ∈ sqR R ↔ ‖x‖ ≤ R` proved).
* Sample space/iid convention identical to `bhh_density_general` (`Ω`, `hX`, `hind : iIndepFun`, `hlaw`).

## Adversarial check
* `s = 1`, atoms, singular parts: all inside `bhh_truncated` via proved T_A' (atom `δ_0` from truncation is a legal input; the law is carried by `Q_R`).
* `R` large / `R` small: lemmas need only `R > 0`; `ae_limsup_bound`, `ae_liminf_trunc` fix `R`.
* `n` small: `n = 0, 1`: `L = 0`, `/√0 = 0` junk; all asymptotic statements are eventual. FIXED during skeleton: `integral_outSum_div_le` needed `0 < n` (false at `n = 0`).
* Junk values: `sqrtLint` is `ENNReal`; `acDens` (`toReal`) differs from rnDeriv only where `rnDeriv = ∞` (null set). `bhh_moment_*` use Bochner only after B4. `truncMeasure` limit uses `∫_{Q_R}` which is finite (`integrableOn_sqrt_acDens_square`).
* Vacuity: moment hypothesis satisfiable (Gaussian, compact support); T_B^- hypothesis `c < β ∫⁻` is non-trivially satisfiable and for `c ≤ 0` forces `β ∫⁻ > 0` (checked: conclusion holds, `L ≥ 0`, and positivity of the limit).
* Quantifier order: in `ae_*` statements `∀ ε` is inside the a.e. (a.s. for all `ε` at once, derivable from `Tendsto`/`limsup`); T_B^- has `∀ c` outside (per-`c` a.s.).
* a.s. vs L2: separate theorems; L2 is NOT derived from a.s. (no uniform integrability), per plan 7.7.
* Constants: `16 A + 55 M` re-derived (`16·2 + 8√2·2 = 54.6`), strip scaling uses side `2^{k+2}R`; Euclidean connector uses `d ≤ √2 (‖a‖+‖b‖)` (sup norms).

## Doubts / plan gaps
* No gap found in the plan. Points to watch: (i) `ae_norm_le_eps_sqrt` is correct only for `p > 2` (strict), which the hypothesis `δ > 0` gives; (ii) `bhh_moment_ae` needs the limit `β∫√f` finite, supplied by B4 (otherwise T_B^- gives `∞`); (iii) variance route is not available for `2 < p ≤ 4` (doc 7.3), do not let the prover use it; (iv) Jensen is used once (`tendsto_integral_maxNorm_sq`).
* `maxNorm` uses `⨆` over `Fin n` (`0` for `n = 0`); bounded since finite.

## Difficulty
Proved here: about 250 lines (strip, `K` cover, `bhh_truncated`, `tour_le_trunc_add_tail`, glue). Remaining: W1 about 700 (the hard one), assembly a.s. about 500, L2 about 600, B4 and measure facts about 300, deterministic comparisons about 300, T_N about 250 (optional). Total about 2600 lines, consistent with the paper estimate (1900 + 600).
