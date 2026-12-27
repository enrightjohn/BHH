# REVIEW T: adversarial statement review of Track T (`SKELETON_T.md`, `T1_tail.md`, `BHHLean/Tail/*`)

Verdict: **no required fixes.** All 16 sorry-statements are TRUE as stated; the DAG closes; nothing is vacuous.
`lake build BHHLean.Tail.Instances` succeeds; exactly 16 `sorry` warnings (5+6+1+4), as the skeleton says.

## Per statement (edge cases n=0,1,2, ties, casts, junk, a.e., quantifier order)
- `abs_pow_sub_pow_le`, `sum_sq_pow_sub_le` (P): true for all real `a`, `b >= 0`, `k >= 1` (`2k-2` is not truncated; `k=1` gives exponent 0). `max(|a|,|a-d|) <= |a|+b` uses `0 <= d <= b`. Any finite `ι`, incl. empty.
- `key_numeric` (K): exact rational check k = 2..1499, 0 violations (ratio LHS/RHS <= 0.4).
- `ladder_le`: strong induction is correct; needs only `2*sqrt 2 <= 3.5` and (K). Hypotheses satisfiable (`N = 0`). Recursion iterated with equality: `N_k/k <= 5.657 < 7`.
- `tail_numeric`: true incl. boundary t = 14 (1/4 <= 1); float scan t in [14, 3000): 0 violations. `k >= 1` since t >= 14.
- `lyapunov_integral`, `minkowski_shift`: true on probability measures (a.e. bounded `f`, `p > 0` resp. `p >= 1`). Only hazard is `rpow` vs `Nat` pow casts (`2k-2` as `((2k-2:ℕ):ℝ)`); bookkeeping, not truth.
- `moment_step` (E): true. `n >= 2` makes `x ∘ succAbove` a `Fin (k+1)`, `k >= 1` tuple, so `euclidTourLength_le_succAbove_add` and `sum_nnDist_sq_le` (`k >= 1`) apply; n=2 is consistent (`L = 2d`, `Z_i = 0`, `delta_i = 2 d_i`). `S^n` hypotheses hold only a.e. (`ae_mem_unitSquare_pi_gen`), which suffices. Same `m` centres `Z_i`. Monte Carlo (n = 2,3,5,7; uniform and 4-corner ties; k = 1..4): inequality holds every time.
- `fourth_moment_le`: 1024 + 128*72 = 10240 checks. `Nk_one_le`: `Var <= 32` is `variance_euclidTourLength_le_gen`, `Var = E a^2` since `m = E L`. MC: `E a^4 <= 3.1`, `Var <= 1.1`.
- `Nk_step`: `k >= 2` is exactly what Lyapunov `k <= 2k-2` needs; `|E a^k| <= E|a|^k` handles odd k; `Nk^(2k)` equals the integral because the integrand is `>= 0`. `lpNorm_cen_le` glue typechecks against `ladder_le`.
- `tail_le`: `t < 14` RHS > 1; `t >= 14` Markov with `k = floor(t/14)`, `t > 0`. Event `{t <= |cen|}` measurable. `tail_exp`: 4*2^(-t/7) <= 11 exp(-t/11) (log 2/7 = 0.099 > 1/11); `C` is chosen before `mu, n, t` as required; numeric scan agrees.
- `prob_dev_le_fourth` / `_exp`: `|L/√n - β| > ε` and `|m_n/√n - β| <= ε/2` imply `|a| > ε√n/2`; 16*10240 = 163840 and `t = ε√n/2` gives `4*2^(-ε√n/14)`; both need `n₀ >= 2` (stated) so `√n > 0` (no `√0` junk).
- `tsum_prob_dev_lt_top`: terms are probabilities (finite), so real summability gives the ENNReal tsum `< ⊤`; no junk-value issue. n=0 term irrelevant.
- `ae_tendsto_array`: true. First Borel-Cantelli needs no independence; `P (X n ⁻¹' A) <= (P.map (X n)) A` holds for any `A` (`Measure.le_map_apply`, `X n` measurable), and `A` is measurable anyway. Intersection over `ε = 1/j` gives convergence; the `n = 0` term is a tail irrelevance. Hypotheses satisfiable (product space).
- `summable_prob_dev_uniform` / `_dens`: signatures match `bhh_existence`, `exists_tendsto_expectedTourLength_div_sqrt`; `β` is quantified before `f` (correct, `β` is universal); build confirms.

## DAG
`abs_pow_sub_pow_le` -> (P) -> `moment_step` -> {`fourth_moment_le` (with `Nk_one_le`, `minkowski_shift` p=2), `Nk_step` (with `lyapunov_integral`, `minkowski_shift`)} -> `lpNorm_cen_le` (with `key_numeric`, `ladder_le`) -> `tail_le` (with `tail_numeric`) -> `tail_exp`, `prob_dev_le_exp`. `fourth_moment_le` -> `prob_dev_le_fourth` -> `summable_prob_dev` -> `tsum_prob_dev_lt_top` -> `ae_tendsto_array`. Instances close over `summable_prob_dev`. Closes.

## Non-blocking remarks
1. Tail is `exp(-t/C)`, not Gaussian; stated honestly (T1 §6, SKELETON doubt 1). Thesis claims must not say Gaussian.
2. `hbeta` is a hypothesis; the instances discharge it from existing theorems, so nothing is assumed beyond the project.
3. `Nk` at `k = 0` is junk (`1/0`), never used (`k >= 1` everywhere).
4. Hardest Lean items: `moment_step` boilerplate (a.e. versus everywhere pointwise step) and `rpow`/`Nat.cast_sub` in `Nk_step`.
