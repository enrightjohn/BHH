# REVIEW_BH: adversarial statement review, strip-expectation hat batch (`BHHLean/BetaHat/`)

Scope: `BetaHat/{Hats,Majorant,Pointwise,Integrals,Assembly,Limit,Numeric,Main}.lean`, `B3_exact_strip.md`, `B3_REVIEW.md`, `SKELETON_BH.md`, formats of `REVIEW_BS.md`, `REVIEW_B.md`.
`lake build BHHLean.BetaHat.Main` passes (log `/tmp/bh_build.log`, only `declaration uses sorry`). Sorry count by file: Hats 4, Majorant 8, Pointwise 7, Integrals 8, Assembly 4, Limit 5, Numeric 2, Main 0 = 38 (matches the skeleton).
Scratch (independent python, `python3 -I`, numpy + `fractions` only): `docs/proofs/BH_checks/{nodes,kc,num,quad,lim,mc}.py`.

**Verdict: all 38 sorry-statements are TRUE as stated, well-typed, and usable by the proved glue. No statement was changed.** The only edit is a wording fix in a docstring and in `SKELETON_BH.md` (Taylor degree for `exp(7/16)`, see doubts). The glued top-level theorems follow from the sorry statements as written; the statements are mutually consistent (each is true on its own, so nothing makes the final theorem vacuous).

## Independent recomputations

* **Node quartics (exact).** For each `i`, `P_i(y) = Q_i(y)^2 - x_i^2 - y^2` as an exact rational quartic. Sturm sequence over `Fraction` on `[0, 7/4]`: zero real roots in `(0, 7/4]` for all five, and `P_i(0) > 0` and `P_i(7/4) > 0` (so `P_i > 0` on the whole closed range). Exact values: `P_0(0) = 1e-6` (`P_0 = 0.002 y + 1e-6`), `P_1(0) = 5.01e-4`, `P_2(0) = 1.001e-3`, `P_3(0) = 2.001e-3`, `P_4(0) = 4.001e-3`; interior minima (critical points): node 1 `1.107e-3` at `y = 0.8652`, node 2 `2.06e-3` at `0.8645`, node 3 `1.806e-3` at `0.8679`, node 4 `5.5e-3` at `0.848`. So the 1/1000 coefficients and the range `[0, 7/4]` are all correct; no off-by-one. Hardest lemmas: node 0 at `y = 0` (margin 1e-6, an `nlinarith` with `0 <= y` handles `0.002 y + 1e-6 >= 0` trivially) and node 1 near `y = 0` plus the interior dip; in sqrt terms the minimum of `A0 + A1 y + A2 y^2 - sqrt(x^2+y^2)` over `x >= 0`, `y in [0, 7/4]` is `6.138e-4` at `(x, y) = (1/4, 0.867)` (grid 22001 x 3511 and a fine local grid, never negative).
* **`Kc` and `exp(-7/16)` (exact).** `Kc` rebuilt from the definitions of `Jc`, `slope`, `qTab`, `nodeX` with `lam = 7/4`, `exp(-lam x_i) = t^{0,1,2,4,8}` (`t = exp(-7/16)`): the coefficient of `t^0` is `34759/42000 = 1753/3000 + 10217/42000`, of `t^1` `581/6000`, `t^2` `71/750`, `t^4` `651/8000`, `t^8` `1327/24000`. All five equal the `Pt8` coefficients exactly (Fraction equality), so `Kc_eq_poly` is TRUE. Numerically `t = 0.6456485264`, `Kc = 0.9453889932`. `Pt8(6457/10000) = 0.945405845 < 0.9455` and `< 0.946` (exact Fraction comparison): margins `9.4e-5` and `5.9e-4`. `exp(-7/16) < 6457/10000` is TRUE (`0.64564853 < 0.6457`); it is equivalent to `exp(7/16) > 1.548707`; Taylor partial sums: degree 3 `1.54716`, degree 4 `1.548686` (NOT enough), degree 5 `1.548820` (enough, exact Fraction check). The skeleton said "3 terms enough" which is wrong: need degree 5. Doc fixed.
* **Hats / pointwise majorant (`Hats.lean`, `Majorant.lean`).** `interpA` equals the node values (error `< 1e-12`), equals the chord `(1-s) q_i + s q_{i+1}` on each cell and `q_4` beyond `x = 2` (100000 random points each, max error `4.4e-16`), is `>= 0` on `[0, 80]` and for `x < 0` equals `q_{0j} >= 0` (`q_{02} = 0`, fine). `dist_le_hat`: brute force on 20000 x 1751 points `x in [0, 80]` incl. node neighbourhoods, `y in [0, 7/4]`: min slack `6.1e-4`. Proof route is sound: tail uses `sqrt_lipschitz_x` with `|x - 2| = x - 2` plus `node_sqrt_le 4` plus the `(x-2)` ramp in `A_0`; cells use `chord_sqrt` with `s = cellS i x` and `A_0 + A_1 y + A_2 y^2 = (1-s) Q_i(y) + s Q_{i+1}(y)` (needs `y >= 0` for the `A_1 y` term and `y^2 >= 0`, both present). `chord_sqrt` is the triangle inequality in `R^2` for the vectors `((a, y)` and `(b, y))` for all real `a b y` and `s in [0,1]`; `sqrt_lipschitz_x` is the triangle inequality for `(x,y) = (a,y) + (x-a, 0)`; both TRUE with no sign hypotheses.
* **`dEdge_le_fH` for all edge types (numeric).** `fH n t u = (A_0(st) + A_1(st) y + A_2(st) y^2)/s` with `y = s|u|` (checked algebraically: `aA n j t = s^j/s A_j(st)`, `bB = 1, |u|, u^2`), and `sqrt(t^2+u^2) = sqrt(x^2+y^2)/s`; `y <= s/k <= 7/4` from `sqrt n <= 7/4 k`. Brute force over `n = 1..59, 100, 333, 1e3, 1e4, 1e5, 1e6, 1e8`, `k` in `{kmin, kmin+1, kmin+3, 3 kmin + 7}` (admissible ones), `t` uniform on `[0,1]` and on `[0, 3/sqrt n]` and exactly at the nodes `x_i/sqrt n`, `u` uniform and at the extremes `+-1/k` and `0`: min slack `1e-7` (at `t = u = 0`, `n = 1e8`, value `q_{00}/sqrt n`), no violations. So the statement is true for `n >= 1` and any `k` with `sqrt n <= 7/4 k`, including `k = 1` (`n <= 3`) and clipped strips.
* **Edge sums and strips (`Pointwise.lean`).** `abs_sub_le_of_strip_eq`: `strip k y = min floor(k y) (k-1)`; for `y in [0,1]`, `strip = j < k-1` forces `y in [j/k, (j+1)/k)`, `strip = k-1` forces `y in [(k-1)/k, 1]` (the clip); width `<= 1/k` in both cases, `k = 1` gives `1` (strip 0 is all of `[0,1]`, `|y'-y| <= 1 = 1/1`). `abs_sub_cen_le`: centre `(j + 1/2)/k`, distance `<= 1/(2k)` in both cases (top strip `y = 1`: `1/(2k)`). Random check of both on 10^6 `(k, y)`, endpoints `y = 0, 1, j/k` included: no violation. `edgeSum_mono_on`: RR `t > 0`, `|u| <= 1/k` by the first lemma; SR `(x_b, y_b - cen)`, `t >= 0`, `|u| <= 1/(2k) <= 1/k`; RE `(1 - x_a, cen - y_a)`, `t >= 0` (points in the square), `|u| <= 1/(2k)`; SE `(1, 0)`, `0 <= 1/k` since `k >= 1`; only `q i in unitSquare` is needed (no `NoTies`); `Phi_mem_unitSquare` gives the hypothesis in `pointwise_H`. `edgeSum_zero`, `edgeSum_smul`, `edgeSum_finsetSum` are termwise linear (`edgeSum_add` exists in `BetaStrip/Pairs.lean:320`); `edgeSum_smul` is correct for the `emptySum` (`c * f 1 0`) too.
* **Integrals (`Integrals.lean`).** Trapezoid quadrature (4e6 points) of `int_0^inf A_j e^{-lam x}` against `Jc j lam` for `lam in {0.3, 1, 1.75, 2.5, 40}`, `j = 0,1,2`: error `<= 2.1e-10` (quadrature error); ramp integral `e^{-lam a}/lam^2` for `a = 0, 0.5, 3`: matches to `2e-10`. `int_weight_single_le` and `int_weight_pair_le`: numerically `LHS_pair <= LHS_single <= (c/s) Jc` for `(n, k) in {(4,1),(10,2),(25,3),(100,6),(10^4,58)}`, `j = 0,1,2`, `m in {n-2, n-1}`: holds with visible slack at small `n`, tight (`< 0.1%`) at `n = 10^4`. Logic: `0 <= 1 - t/k <= 1` for `t in [0,1]`, `k >= 1`, so `(1-t/k)^m <= e^{-mt/k}`, `0 <= 1 - t <= 1`, nonneg integrand so `int_0^1 <= int_0^inf`, substitution `x = s t` gives `(1/s)`: `c * (1/s)`. The integrability hypothesis `hint` is present as needed (otherwise the Bochner integral is `0` and the statement could fail). All four closed forms (`integral_ramp_exp`, `integral_exp_Ioi`, `integral_Afun_exp`) TRUE with `a >= 0`, `lam > 0` (in `integral_Afun_exp` the nodes `0, 1/4, 1/2, 1, 2` and the `j = 0` tail ramp at `a = 2` are `>= 0`).
* **Expectations (`Assembly.lean`).** Checked that each of `E_pair_le/E_start_le/E_end_le/E_empty_le` is exactly the proved `expect_pairSum/expect_startSum/expect_endSum/expect_emptySum` followed by the single comparison lemma. `a = aA n j` is continuous and `>= 0`, `b = bB j` continuous, `>= 0`, `bB j (-u) = bB j u` (evenness for `expect_endSum`); `aA n j t = (s^j/s) * Afun j (s * t)` matches `c * A (s * t)` with `c = s^j/s`, `s = sqrt n > 0` for `n >= 4`; `m = n - 2` (resp. `n - 1`) is the exponent in `expect_*` and `(m : R) = n - 2` (resp. `n - 1`) via `Nat.cast_sub` (`n >= 4`), so `m/(k s) = lam n k 2` (resp. `1`), positive; `c/s = s^j/s^2 = s^j/n = dcoef n j`; `Ystrip k (bB j) = Ystr j k` and `Ycen k (bB j) = Ycn j k` already proved (`Ystr_eq`, `Ycn_eq`); `Ystr, Ycn >= 0` and `n (n-1) >= 0`, `n >= 0` so the `<=` multiplies through. `E_empty_le`: `j = 0`: `aA n 0 1 = Afun 0 s / s = (q_{40} + s - 2)/s <= (q_{40} + s)/s` since `s >= 2` (`n >= 4`) so `Afun_tail` applies, and `k (1-1/k)^n >= 0`; `j >= 1`: `bB j 0 = 0` (`|0|`, `0^2`) so the integrand is `0` and `empTerm = 0`. My own Monte Carlo of the four sums by literal transcription of `pairSum/startSum/endSum/emptySum` (with the snake `Phi`): `E edgeSum fH` vs `Hbound` for `n = 4,5,6,10,30,100,400`, `k = ceil(sqrt n / 1.75)`: `2.39 vs 10.3`, `2.50 vs 7.72`, `2.62 vs 6.51`, `3.12 vs 5.13`, `5.48 vs 7.21`, `9.59 vs 10.66`, `19.04 vs 20.00`; zero violations of `edgeSum fH >= edgeSum dEdge` in 1000-4000 samples each.
* **Limits (`Limit.lean`, closed forms `lim.py`).** `bH n` at `n = 10^4, 10^6, 10^8, 10^10`: `0.97889, 0.94871, 0.94572, 0.94542` `-> Kc = 0.9453889932`. Terms: pair term `0.94517, 0.94535, 0.945384, 0.945389` (-> `Kc`), boundary term `0.0096, 9.4e-4, 9.4e-5, 9.4e-6` (-> 0, `O(1/sqrt n)`), empty term `1.7e-76`, `0` (-> 0 exponentially), constant term `O(1/sqrt n)`. `tendsto_lam`: `(n - m)/(k sqrt n) = ((n-m)/n) (sqrt n / k) -> 7/4`; `tendsto_pairTerm` limit is exactly `(7/4)((7/4)^j/cden_j) Jc_j(7/4)`, and their sum over `j` is `Kc` by definition, so `tendsto_bH` (proved) has the right limit.
* **Independence.** `grep` finds no use of the forbidden names in `BetaHat/*.lean` (only the docstring mention of "ported strip lemma"). Both `strip_independence_check.lean` and `strip_independence_modcheck.lean` already list `beta_le_0_946`, `beta_le_Kc`, `bhh_bounds_hat`, `expectedTourLength_le_H`, `pointwise_H` (the modcheck also `dist_le_hat`, `tendsto_bH`); both run now with `strip-dependent = false`. **Caveat: this is NOT yet meaningful.** The `sorry` declarations are `sorryAx` bodies whose constant closure is trivial; a forbidden constant could be introduced by a future proof. Both checkers MUST be re-run after the proofs are in. The check also does not yet cover the sorry'd lemmas themselves (e.g. `integral_edgeSum_fH_le`, `tendsto_pairTerm`): they should be added to the `#chk` lines after the proofs (cheap, the finals already include them transitively).

## Verdict table

| Sorry | Edge cases checked | Result |
|---|---|---|
| `interpA_node` | all 5 nodes, 3 coefficients, numerically `1e-12`; telescoping of ramps | true |
| `interpA_cell` | all 4 cells, endpoints; `cellS` denominators `> 0` | true |
| `interpA_tail` | `x >= 2`; slopes sum to `q_4 - q_0` | true |
| `interpA_nonneg` | `x < 0` (value `q_{0j} >= 0`, `q_{02} = 0`), cells, tail; all `qTab >= 0` | true |
| `node0_poly` | `P = 0.002 y + 1e-6`, `y >= 0` | true (margin 1e-6 at `y = 0`) |
| `node1_poly` | Sturm: no roots; `P(0) = 5.01e-4`, dip `1.1e-3` at `y = 0.865` | true |
| `node2_poly` | Sturm: no roots; `P(0) = 1.0e-3`, dip `2.06e-3` | true |
| `node3_poly` | Sturm: no roots; `P(0) = 2.0e-3`, dip `1.81e-3` at `y = 0.868` | true |
| `node4_poly` | Sturm: no roots; `P(0) = 4.0e-3`, dip `5.5e-3` | true |
| `chord_sqrt` | all real `a, b, y`, `s in [0,1]` (triangle inequality) | true |
| `sqrt_lipschitz_x` | all reals (triangle inequality) | true |
| `dist_le_hat` | `x >= 0`, `y in [0, 7/4]`; min slack `6.1e-4`; tail, nodes, small `x` | true |
| `abs_sub_le_of_strip_eq` | top clipped strip (`y = 1`), `k = 1`, `y = j/k`; strictly `<= 1/k` | true |
| `abs_sub_cen_le` | `y = 1`, `k = 1`, strip boundaries | true |
| `edgeSum_zero` | all four sums termwise 0 | true |
| `edgeSum_smul` | four sums, incl. `emptySum`; `c` arbitrary real | true |
| `edgeSum_finsetSum` | any `Finset`; empty set (`edgeSum_zero`), insert (`edgeSum_add`) | true |
| `edgeSum_mono_on` | RR/SR/RE/SE, `t >= 0` and `|u| <= 1/k` for each; only `unitSquare` needed | true |
| `dEdge_le_fH` | `n >= 1` (`n = 0` would divide by 0 but is excluded), `k = 1`, `y = s/k = 7/4` boundary; brute force min slack `1e-7` | true |
| `integral_ramp_exp` | `a = 0`, `a > 0`; `lam > 0` | true |
| `integrableOn_ramp_exp` | same | true |
| `integral_exp_Ioi` | `lam > 0` | true |
| `integrableOn_exp_Ioi` | `lam > 0` | true |
| `integral_Afun_exp` | `j = 0` (extra `e^{-2 lam}/lam^2`), `j = 1, 2`; quadrature `2e-10` | true |
| `integrableOn_Afun_exp` | `Afun` has linear growth only (`j = 0`), `lam > 0` | true |
| `int_weight_single_le` | `k = 1`, `m = 1`, `c = 0`; `hint` present; quadrature OK | true |
| `int_weight_pair_le` | same plus `(1 - t) in [0,1]` | true |
| `E_pair_le` | `n >= 4`, `m = n - 2 >= 2`, `lam > 0`, `k = 1`; MC consistent | true |
| `E_start_le` | `m = n - 1`; `lam n k 1` | true |
| `E_end_le` | evenness of `bB` supplied (`bB_even`) | true |
| `E_empty_le` | `j = 0` needs `n >= 4` (`s >= 2`); `j >= 1` value `0` | true |
| `tendsto_lam` | fixed `m`; `k_n = ceil(sqrt n/(7/4))`, `k/sqrt n -> 4/7` | true |
| `continuousAt_Jc` | explicit expression, `lam = 7/4 != 0` | true |
| `tendsto_pairTerm` | limit `(7/4)((7/4)^j/cden_j) Jc_j(7/4)`, numerically `n` up to `1e10` | true |
| `tendsto_bdryTerm` | `2 sum_j s^{j-1} Jc_j(lam') Ycn_j -> 0` at rate `1/sqrt n` | true |
| `tendsto_emptyTerm` | `k (1-1/k)^n -> 0` exponentially | true |
| `Kc_eq_poly` | exact Fraction recomputation, all 5 coefficients equal | true |
| `exp_neg_seven_sixteenths_lt` | `0.645648526 < 0.6457`; Taylor degree 5 needed | true |

## Fixes made
None to any statement. Docstring in `Numeric.lean` and the corresponding line in `SKELETON_BH.md` corrected ("3 terms enough" -> degree 5 needed). `lake build BHHLean.BetaHat.Main` still builds (comment only edit).

## Glue (proved theorems) follow from the sorries
`pointwise_H`: `walk_le`, `succSum_eq_edgeSum`, `edgeSum_mono_on` and `dEdge_le_fH` (which uses `dist_le_hat`) exactly as typed; `integral_edgeSum_fH_le`: `integral_edgeSum_split` and the four `E_*_le` and `edgeSum_finsetSum`; `expectedTourLength_le_H`: `pointwise_H`, `integral_edgeSum_fH_le`; `tendsto_bH`: the five Limit sorries; `Kc_lt`: `Kc_eq_poly`, `exp_neg_seven_sixteenths_lt`, proved `Pt8_lt`; `beta_le_Kc`: `expectedTourLength_le_H` for `n >= 4`, `one_le_kSeq`, `sqrt_le_kSeq`, `tendsto_bH`; `beta_le_0_946`, `bhh_bounds_hat`: `beta_le_Kc`, `Kc_lt`. All hypotheses the glue passes are of the form (and strength) the sorry statements require (`4 <= n`, `1 <= k`, `sqrt n <= 7/4 k`, points in the unit square).

## Doubts (none blocking)
* Node 0 has margin only `1e-6` in the squared form (`0.002 y + 1e-6`), trivial but `nlinarith` will need `h0 : 0 <= y` and nothing else; node 1 near `y = 0`: `P(0) = 5.01e-4`. Margins in sqrt terms `6.1e-4`: a proof splitting `[0, 7/4]` into 3 intervals with `mul_nonneg (y-a) (b-y)` hints is plausible but must be tested; polyrith-style SOS or `positivity` on a shifted polynomial are fallbacks. A cleaner route: rewrite `P_i(y)` as a sum of nonnegative terms on each subinterval by Bernstein coefficients (all positive after subdividing, I did not compute the exact subdivision count).
* `Kc_lt`'s margin `9.4e-5` below `0.9455` requires `exp(-7/16) < 0.6457` (margin `5e-5`); `Real.exp_bound` for `exp(x)`, `|x| <= 1`, with `n = 6` terms (`Real.exp_bound`) or the lower Taylor sum of `exp(7/16)` of degree 5 both suffice. `exp(-7/16) = 1/exp(7/16)`.
* `tendsto_pairTerm` is heavy algebra; split per `j` (all of it is elementary limit algebra).
* Independence checks are vacuous until the proofs land (see above).

## Prove batches of `SKELETON_BH.md` (sorry names; all statements unchanged)
* **A numeric** (Majorant, Numeric): `node0_poly node1_poly node2_poly node3_poly node4_poly` (Majorant); `Kc_eq_poly exp_neg_seven_sixteenths_lt` (Numeric).
* **B hats and convexity** (Hats, Majorant): `interpA_node interpA_cell interpA_tail interpA_nonneg` (Hats); `chord_sqrt sqrt_lipschitz_x dist_le_hat` (Majorant).
* **C integrals** (Integrals): `integral_ramp_exp integrableOn_ramp_exp integral_exp_Ioi integrableOn_exp_Ioi integral_Afun_exp integrableOn_Afun_exp int_weight_single_le int_weight_pair_le`.
* **D edge sums and strips** (Pointwise): `abs_sub_le_of_strip_eq abs_sub_cen_le edgeSum_zero edgeSum_smul edgeSum_finsetSum edgeSum_mono_on dEdge_le_fH`.
* **E expectations** (Assembly): `E_pair_le E_start_le E_end_le E_empty_le`.
* **F limits** (Limit): `tendsto_lam continuousAt_Jc tendsto_pairTerm tendsto_bdryTerm tendsto_emptyTerm`.
Counts: A 7, B 7, C 8, D 7, E 4, F 5 = 38.
Dependencies between batches through frozen statements only: `dEdge_le_fH` (D) uses `dist_le_hat` (B); `E_*` (E) use `int_weight_*` and `integral_Afun_exp` (C); `Kc_eq_poly` (A) uses the definitions only; `tendsto_pairTerm` (F) uses `continuousAt_Jc`, `tendsto_lam`.
