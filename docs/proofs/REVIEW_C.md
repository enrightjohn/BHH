# REVIEW_C: independent statement review of Track C (Clark-Evans)

Scope: `SKELETON_C.md`, `C1_clark_evans.md`, `BHHLean/ClarkEvans/*` (25 sorries; `lake build BHHLean.ClarkEvans.Main` passes; import line present). Scratch: `/tmp/revC/*.py` (`python3 -I`).

**Verdict: no required fixes.** Every sorry-statement is true as stated; the DAG closes.

| Statement | Check |
|---|---|
| `cone_same_class` | Classes are angular wedges of width <= 45 deg (zero counted nonneg, half-open); same class => angle <= 45 < 60, strict. 400k random/integer pairs: 0 failures. |
| `cone_pair` | Uses `Q`'s `<=` (ties); `i'` is a candidate for `i` and vice versa, so `|u-v| >= max`; expand. Vacuous-safe if `x i = x i'` (then `a_i <= 0` contradicts `0 < a_i`). 20k configs, ties/grids: 0 failures, max `|Q|` = 4. |
| `nnSum_sub_le` (`6 d_j + D_j`) | Re-derived C1 cases A/B with K=8; `-Delta <= (K-2)d_j + D_j` uses `d_j <= D_j`. Needs `n>=2` (so `x_{-j}` has >=2 points), as stated. 6000 configs incl. duplicates/lattice ties: 0 violations (worst ratio 1.0 = coincident point, tight, fine). Scout's `7 d_j` is correctly absent. |
| `nn2To_sq_le_add`, `a,b>=1` | Two distinct realisers (one per half) => second-smallest <= max. True for ties. |
| `map_nnLaw_castAdd/natAdd` | True for all `a,b` incl. 0 (probability measures, `Fin 0 -> Pt` unique). |
| `integral_nn2To_sq_le_split`, L3 | `a=floor(k/2)`, `b=k-a`, `a>=k/3` for `k>=2` (k=2,3 tight: a=1), `8/a+8/b <= 48/k`. OK. |
| `integrable_nn2To_sq` (all k) | k=0,1 junk value 0 (empty iInf/iSup); k>=2 measurable and `<= sqrt2` a.e. OK. |
| `variance_nnSum_le` | `49*48*n/(n-1) <= 3528 <= 3600` for n>=3; `g_j` is `update`-invariant; MemLp via a.e. bound. DAG: Delete + SecondMoment(peel, L3) + `variance_le_sum_integral_sq_sub`. OK. |
| `nnLaw_tail_eq` | `d>r` iff all `y_m` outside the CLOSED disc, `P = 1-A` with `A` the closed-disc measure; equality, `k>=1`. OK. |
| `integral_nnDistTo_eq_tail`, `expectation_nnSum_div_sqrt` | Layer cake + `E N_n = n E d` + `r=s/sqrt n`: `n/sqrt n * (1/sqrt n)`... gives `E N_n/sqrt n = int G_n` with exponent `n-1`. Numerics: formula 0.737/0.624/0.554/0.529 vs MC 0.740/0.624/0.554/0.529 (n=2,5,20,60). |
| `measurable_tailG` | `G_n` antitone in `s` for `n>=1` (negative `s`: `A=0`), constant for n=0. OK. |
| `tailG_le` (n>=2, s>=0) | `t<=2`: `jointB_tail`, `(n-1)/(8n) >= 1/16`; `t>2` (`r>sqrt2`): `A=1` on `S`, `G=0` (n-1>=1). Grid check n in {2..100}: 0 violations. |
| `discArea_eq_pi_mul_sq`, `tendsto_tailG`, `tendsto_integral_tailG` | Hypotheses include `r>=0`; `s=0` gives `G=1` (point has measure 0). Interior-a.e. + DCT bound 1, outer bound `e^{-s^2/16}`, valid for `n>=2` only (eventually). OK. |
| `tendsto_div_sqrt_of_quasi_monotone` | `w>=0`, step for `l>=2`, `k>=2` so `k^2>=2`; `|l(n)-l(k^2)| <= W_k` since `n<(k+1)^2`; `k/sqrt n in [k/(k+1),1]`. True. |
| `ae_tendsto_div_k_sq_of_variance` | `E f_{k^2}/k -> beta` from `hβ` along squares; Var bound needed only `k^2>=3`. True. |
| `map_second_eq`, `integral_second_sq_le` | independence of `X_l` and `X_{<l}` + `map_firstN_eq`; `l>=2`. OK. |
| `ae_tendsto_block_sum_div` | `E W_k^2 <= (2k+1)^2 C/k^2 <= 9C`, summable; `hD` only for `l>=2` and blocks start at `k^2>=4`. If `C<0` hypotheses inconsistent, still true. |
| AS/L2 glue | `w_l = 7 D^l` fits `nnSum_succ_sub_le` (proved from `nnSum_sub_le_seven` with `Fin.last`). L2: `E(N/sqrt n - beta)^2 <= 2V/n + 2(...)^2`. OK. |

Quantifiers: `IsClarkEvansConstant/L2` copy `IsBHHConstant/L2` exactly (`Ω : Type`, `volume.restrict unitSquare`); lemmas use `Type*` and `unitSquareMeasure` (bridged by `unitSquareMeasure_eq_restrict`). Non-vacuity: `clarkEvansConstant_unique` is proved against `exists_iid_uniform_sequence`. No hypothesis is contradictory; no junk-value path (`n<=1`, `k<=1`) is used by a limit statement.

Nits (no action): `Var.lean` docstring says 3528, statement 3600 (consistent, only slack); `Cone` docstring `6 d_j + D_j <= 7 D_j` matches Delete.
Largest risk is effort, not truth: `nnSum_sub_le` (case analysis) and `expectation_nnSum_div_sqrt` (rescaling/Fubini).
