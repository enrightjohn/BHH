# SKELETON T: moment ladder, tail bound, complete convergence (Track T, `T1_tail.md`)

All in `BHHLean/Tail/*.lean`, namespace `BHHLean.Tail`; no existing file edited; 5 import lines appended to `BHHLean.lean`. Each module builds (`lake build BHHLean.Tail.<M>`). 16 `sorry`, 5 independent chunks.

| module | targets | status |
|---|---|---|
| Pointwise (pure reals) | `abs_pow_sub_pow_le`, `sum_sq_pow_sub_le` (P), `key_numeric` (K), `ladder_le`, `tail_numeric` | 5 sorry |
| Moments | `cen`, `Nk` (defs), `lyapunov_integral`, `minkowski_shift`, `moment_step` (E, Efron-Stein), `fourth_moment_le` (S0, 10240), `Nk_one_le`, `Nk_step`; `Nk_nonneg`, `lpNorm_cen_le` (S1, `‖a‖_{2k} ≤ 7k`) proved glue | 6 sorry |
| Tail | `tail_le` (`P(t ≤ |a|) ≤ 4·2^(-t/7)`) sorry; `tail_exp` (`≤ C exp(-t/C)`, C = 11, uniform in n, μ) proved glue | 1 sorry |
| CompleteConv | `prob_dev_le_fourth`, `prob_dev_le_exp`, `tsum_prob_dev_lt_top` (ENNReal), `ae_tendsto_array` (Borel-Cantelli) sorry; `summable_prob_dev` (S0') proved glue | 4 sorry |
| Instances | `summable_prob_dev_uniform` (β of `bhh_existence`), `summable_prob_dev_dens` (centre β∫√f) | proved glue |

Open chunks (milestones): Pointwise; Moments (3 sub-parts: Lp facts, `moment_step`+`fourth_moment_le`, base+`Nk_step`); Tail; CompleteConv.

## Design choices
- Law `μ` is any probability measure with `μ Sᶜ = 0`; uniform and `dens f` are instances. `cen μ n x = L x - lawTour μ n` (same `m` centres `L(x_{-i})`, T1 §6).
- Probabilities are `Measure.real` of a probability measure (finite, junk-free); `tsum_prob_dev_lt_top` gives the `ENNReal` form. `hbeta` is a hypothesis (`E L_n/√n → β` stated with explicit integrals); no rate needed.
- `ae_tendsto_array` takes `X n : Ω → (Fin n → Pt)` with `P.map (X n) = μ^n`: no nesting, no independence across n.
- Moments/tail assume `2 ≤ n` (T1 §6 guard). `Nk` uses `rpow 1/(2k)`; `ladder_le` is stated on a bare sequence so it is pure real analysis.

## Doubts
1. Not a Gaussian tail (T1 §6): `exp(-t/C)` only; a Gaussian claim in the thesis needs approval.
2. Main risk is `eLpNorm`/`rpow` bookkeeping in `lyapunov_integral`, `minkowski_shift`, `Nk_step` (integral vs `^(1/p)` forms), not mathematics.
3. `tail_numeric` (floor/rpow rounding, T1 §3.5) and `key_numeric` (cast-heavy Bernoulli step) are the fiddly elementary ones.
4. `moment_step` must copy the `g_i`, `hgm`, `hgL`, `hg`, `hae` boilerplate of `Dens.variance_euclidTourLength_le_gen`, and needs the `0 ≤ δ_i ≤ 2 d_i ≤ 2√2` bound (`Dens.nnDist_le_sqrt_two`, `Dens.sum_nnDist_sq_le`).
