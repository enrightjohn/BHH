# B3 adversarial review (exact-strip F5 route)

Reviewed: `B3_exact_strip.md` (all), `B3_checks/{cert,finF,optF3,lim2}.py` (read, not reused), `B2_REVIEW.md`, `SKELETON_BS.md`, `BHHLean/BetaStrip/{Pairs,Moments,Walk,Count,Jensen,Main}.lean` (statements). No Lean edited, no build. Own code in `/tmp/b3rev/` (`python3 -I`, numpy + `fractions` only): `lim.py` (limit), `cert.py cert2.py cert3.py nodes.py` (exact rational certificates), `fin.py grid.py` (finite n, simulation, 2-D grid).

## Verdict: the mathematics is correct. No FALSE claim. Four FIXABLE points (one numeric inconsistency in the doc, three Lean-plan gaps), and a cheaper formulation (3 product terms instead of 16) is recommended.

## Per claim

1. Exact limit `f(c) = E sqrt(G^2/c^2 + c^2 T^2)`: **TRUE**. Own composite Gauss (24 pts x 300 panels x [0,60] for `G`, 24 x 40 for `T`): `f(sqrt 3) = 0.921160`, min `0.9211591` at `c^2 = 3.00781`, `f(7/4) = 0.921213`. Own MC, 2e7 samples: `0.92124 +- 0.00013` at `c^2 = 3` and `3.0078` (within 1 sigma of quadrature). The doc's 0.92116 is right; the "recalled 0.9204" is just wrong/irrelevant.

2. Pointwise majorant `sqrt(x^2+y^2) <= sum_i h_i(x) Q_i(y) + (x - 2)_+` for ALL `x >= 0`, `y in [0, c0]`: **TRUE**.
   * Per node `Q_i(y)^2 - x_i^2 - y^2 >= 0` on `[0, 7/4]` and on `[0, 1.7321]` (covers `sqrt 3`): certified in exact `Fraction` arithmetic by Bernstein-coefficient subdivision, all 5 nodes (the author's 1/1000 table, verbatim). Leaves needed: 1, 3, 2, 2, 2 (x_i = 0, 1/4, 1/2, 1, 2), i.e. at most 3 subintervals. Q_i has all coefficients >= 0 (needed for `hb0`).
   * Margins are thin: `min (Q_i - sqrt) = 1.0e-3, 6.1e-4 (y=0.867), 1.0e-3, 6.8e-4 (y=0.869), 1.0e-3` (at y = 0 for x = 1/2, 2). So plain `nlinarith` on the quartic is NOT safe; split `[0,7/4]` at the Bernstein cut points (<= 3 pieces) and give `mul_nonneg (y-a) (b-y)`-type hints, or prove the tangent-point square `(y - 0.867)^2` hint. Do not shrink q0 further.
   * Full 2-D check (own, `grid.py`): `f(x,y) - sqrt(x^2+y^2)` on 4000 x 1751 grid `x in [0,60]`, `y in [0,7/4]`: minimum `6.14e-4 > 0` (at x = 1/4, y = 0.867).
   * Edge types: pair `|dy| <= w` (same strip, both y in [0,1], also when `y=1` is clipped to strip k-1); start/end `|dy| = |y - cen| <= w/2`; empty `(t,u) = (1,0)`, `x = sqrt n >= 2` for `n >= 4` so `f(1,0) = Q_5(0) + sqrt n - 2`, and the doc's `k(1-1/k)^n (q0_N + sqrt n)` is a valid (looser) upper bound. With `k = ceil(sqrt n / c0)`: `y = sqrt n |dy| <= sqrt n / k <= c0`. All TRUE. Virtual points and the top strip are covered because the strip index clips `y = 1` into `[1-w, 1]`; the Lean lemma needs `|y - y'| <= 1/k` when `strip k y = strip k y'` and `y, y' in [0,1]`, and `|y - cen k (strip k y)| <= 1/(2k)`.
   * Pathwise, own simulation (n = 50..20000, `c0 = 7/4`, `k = ceil(sqrt n/c0)`, all RR/SR/RE/SE edges incl. virtual): min slack `6.2e-4 .. 7.0e-4 > 0`.

3. Convexity / chord direction: **TRUE**. For fixed `y`, `x -> sqrt(x^2+y^2)` is convex, so on each cell `[x_i, x_{i+1}]` the chord (= hat interpolation) lies ABOVE the function; beyond `x_N = 2` the hat weight saturates at `h_N = 1` and the 1-Lipschitz bound gives `+ (x - 2)_+`. Hats are continuous, nonneg, partition of unity on `[0, 2]` (and `h_N = 1` beyond). Lean proof of the cell step: Minkowski `sqrt((a+c)^2 + (b+d)^2) <= sqrt(a^2+b^2) + sqrt(c^2+d^2)` (convexity of the norm), about 20 lines. Note the chord is applied with `Q_i(y) >= sqrt(x_i^2+y^2)`; since `h_i >= 0` this composes.

4. Finite-n bound `B_n` and constant: **TRUE** (with one FIXABLE numeric point).
   * `B_n >= exact E sum_P d` at every tested n (own quadrature of `R+S+S_E`, own simulation, `c0 = 7/4`, table values `/sqrt n`): n=50: B 1.1993 vs exact 0.9644 / sim 0.9631 +- .0023; 200: 1.0368 vs 0.9361 / 0.9361; 1000: 0.9789 vs 0.9262 / 0.9261; 5000: 0.9589 vs 0.9230 / 0.9228; 20000: 0.9521 vs 0.9221 / 0.9223. Exact formula matches simulation to MC error (3e-4).
   * `B_n/sqrt n` (c0 = 7/4): 0.94833 (1e5), 0.94629 (1e6), 0.945478 (1e8), 0.945398 (1e10), 0.945390 (1e12) -> `0.945389`.
   * FIXABLE (doc inconsistency): doc sec. 4 item 6 says "choose c0 = 7/4 (value 0.94448)". 0.94448 is the UNROUNDED LP value. The 1/1000-rounded certificate table gives `K(7/4) = 0.945389` (own exact interval arithmetic with `exp` Taylor bounds: width < 1e-15), and `K(sqrt 3) = 0.945075` (doc's 0.94507 correct). Finer rounding (1/10000, my own `cert3.py`, certified exactly on [0,7/4]) gives `K(7/4) = 0.944808` (`K(17/10)=0.944262`, `K(5/3)=0.944594`).
   * Safe theorem constants: with the author's 1/1000 table and `c0 = 7/4`: `beta <= 0.946` (margin 6.1e-4, comfortable), `beta <= 0.9455` (margin 1.1e-4, fine), NOT 0.9451 or 0.9454 (margins 1e-5..2.5e-5 with exp numerics: fragile, unnecessary risk). With a 1/10000 table at `c0 = 7/4`: `beta <= 0.9449` possible (margin 9e-5) but the extra digits cost nothing in lines (only numerals) and the node quartics get thinner. Recommended statement: **`beta <= 0.946`**, proved internally via `K < 0.9455`.
   * All constants in K are rational combinations of `t = exp(-7/16)`: `e^{-7 x_i/4}` for `x_i = 1/4,1/2,1,2` equals `t, t^2, t^4, t^8` (`t = 0.645648526`). So the whole numeric lemma is ONE two-sided bound on `t` (need `|dt| <~ 5e-5`; margin/sensitivity) plus `norm_num`. With `c0 = sqrt 3` it would need exp at irrational points: do not.

5. Lean realism, cost: see section "Recommended formulation" below; the 1250-line central estimate is plausible but the doc's 16-term structure (5 nodes x 3 monomials + tail) is unnecessarily heavy.
   * 3 nodes `{0,1/2,3/2}`: 0.9563 (1e-4 rounding, exact check); 4 nodes `{0,1/2,1,2}`: 0.9508; 5 nodes `{0,1/4,1/2,1,2}`: 0.9448; 8 nodes `{0,1/4,1/2,3/4,1,3/2,2,3}`: 0.9421. Node count only changes numerals once the lemma is node-generic (or with the ramp formulation, once the coefficient list is concrete). 4 nodes is the best "safe" tier (0.951) but 5 nodes is not materially riskier; if the per-node quartic hints fail, fall back to 4 nodes (`beta <= 0.951`).
   * Riskiest numeric lemma: not the exp bound (one number `t`, low risk) but (a) the node quartics (thin margins, 6e-4; need split intervals), then (b) `tendsto` of the finite-n expression (explicit terms with `k_n = ceil(sqrt n / c0)`; many `Tendsto` compositions, continuity of closed forms in `lambda`, `c_n`). I rank (b) > (a) > exp lemma in Lean effort, (a) > (b) > exp lemma in failure risk per line.

6. Hidden gaps vs the proved BetaStrip statements: **FIXABLE**, none mathematical.
   * G1. `expect_pairSum/startSum/endSum/emptySum` take GENERAL continuous `a, b >= 0` (`hbe : b (-u) = b u` for `endSum` only), `2 <= n` (pair) / `1 <= n`; `emptySum` takes any `f` (`k (1-1/k)^n f 1 0`). So the hypotheses hold. But only `edgeSum_add` exists: no scalar/finite-sum linearity, and `integral_edgeSum_split` needs `f >= 0`, measurable, bounded on `[-1,1]^2` (fine for each product term, all coefficients >= 0).
   * G2. `walk_le` gives `succSum k dEdge (Phi o p) + ...` with NO square hypothesis, and `dEdge <= f` holds only for `|u| <= 1/k` (and `t >= 0`). There is no conditional monotonicity lemma (existing `succSum_mono`/`pointwise_L1` are global or use only the global `dEdge_le_abs`). NEW: `edgeSum_mono_on` (q in the unit square, hyp `0 <= t -> |u| <= 1/k -> g t u <= f t u`), proved termwise for pair/start/end/empty after `succSum_eq_edgeSum` (a.e. via `ae_noTies_Phi`, `ae_mem_unitSquare_pi`), plus the two strip-width lemmas above. About 100-150 lines; this is the real replacement for the doc's "edge lemma" item 3 and it is not free.
   * G3. In `expect_pairSum` the integrand has `(1 - t) * (a t * (1 - t/k)^(n-2))`; dropping `(1-t) <= 1` and `(1-t/k)^m <= exp(-m t/k)` needs `a >= 0` (true) and `t/k <= 1` (`t <= 1`), then `int_0^1 <= int_0^inf` (nonneg, integrable). Already the pattern of `J1_le`.
   * G4. `emptySum` with `f = Sum a_i b_i + tail`: `f 1 0` needs `h_i(sqrt n)` for `sqrt n >= 2` i.e. `n >= 4`; handle `n >= 4` only (eventually, final theorem uses `Tendsto`).
   * G5. Final glue: unchanged pattern of `beta_le_four_thirds_pow_quarter` (`kSeq (7/4)`, `tendsto_kr`, `tendsto_k_exp`), no new `limsup`.
   * G6 (doc error): Section 4 item 3 lists "`y <= c_n <= c_0`" as needing "new lemma `|dy| <= w` inside a strip"; the same fact is also needed for the start/end offsets `|y - cen| <= w/2` (new, small). The doc has them as same-type, fine.

## Recommended formulation (cuts 16 product terms to 3, and removes the hat integrals)

Define `A_j(x) = sum_i q_{ij} h_i(x) + [j=0] (x-2)_+`, `j = 0,1,2`, with `q_{ij}` the coefficients of `Q_i`. Then the majorant is

`f(t,u) = A_0(sqrt n t) * 1 + A_1(sqrt n t) * (sqrt n |u|) + A_2(sqrt n t) * (n u^2)`,

THREE product terms `a_j (x) b_j`, each with `a_j >= 0` continuous (a hat combination with nonnegative coefficients), `b_j = sqrt n^j |u|^j` (monomials `1, |u|, u^2`, exactly `Ystrip_one/abs/sq`, `Ycen_one/abs/sq`). Each `A_j` is a continuous piecewise-linear function with `A_j(0)` and slope jumps `delta_{j,i}` at `x_i`, so `A_j(x) = A_j(0) + s_{j,0} x + sum_i delta_{j,i} (x - x_i)_+`; define it that way (via `max 0`) and prove the single lemma

`int_0^inf (x - a)_+ exp(-lambda x) dx = exp(-lambda a)/lambda^2` (and `int_0^inf exp(-lambda x) = 1/lambda`, `int x exp(-lambda x) = 1/lambda^2`).

Hat closed forms (the doc's `J_i(lambda)` on each linear piece) are then not needed. The pointwise lemma is done cell by cell: on `[x_i, x_{i+1}]` each `A_j` is the chord of its node values. This reduces item 4 (250-350 lines) to about 150 and keeps the numeric lemma to the single `t = exp(-7/16)`.

Limit: `E sum f / sqrt n -> sum_j (scale_j) * c0 * int A_j e^{-c0 x}` with `scale = 1, c0/3, c0^2/6` for pairs and `1, c0/4, c0^2/12` for start/end: this equals `K`; verified numerically `B_n/sqrt n -> 0.945389`.

## Skeleton statement list, dependency order

1. `nodeCoef : Fin 5 -> Fin 3 -> ℚ` (explicit table), `hatA (j) (x) : ℝ` (continuous, `>= 0`, piecewise linear, ramp form), `hatA_nonneg`, `continuous_hatA`.
2. `node_quartic (i) {y} (0 <= y) (y <= 7/4) : sqrt(x_i^2+y^2) <= Q_i y` (5 lemmas, interval-split hints; sorry'd, risky).
3. `chord_cell`: Minkowski step `sqrt(((1-s)a+s b)^2 + y^2) <= (1-s) sqrt(a^2+y^2) + s sqrt(b^2+y^2)`.
4. `dist_le_hat (x y) (0 <= x) (0 <= y) (y <= 7/4) : sqrt(x^2+y^2) <= hatA 0 x + hatA 1 x * y + hatA 2 x * y^2`.
5. `abs_sub_le_of_strip_eq`, `abs_sub_cen_le` (strip-width lemmas, `y, y' in [0,1]`, clipped top strip).
6. `edgeSum_smul`, `edgeSum_add3` (or `edgeSum_sum`), `edgeSum_mono_on` (conditional monotonicity under `unitSquare`).
7. `pointwise_H (hk) (hc : sqrt n <= 7/4 * k) (p) (hD) (hsq) : euclidTourLength p <= edgeSum k fH (Phi o p) + 1 + sqrt 2` (assembles `walk_le`, `succSum_eq_edgeSum`, items 4-6).
8. 1-D integrals: `integral_ramp`, `integral_exp_exp_lambda`; `int_0^1 a (1-t/k)^m <= (1/sqrt n) int_0^inf A e^{-lambda x}` (via `1-u <= e^{-u}`).
9. `integral_edgeSum_H_le (n >= 4)`: `int edgeSum k fH <= sqrt n * B'_n` by `integral_edgeSum_split` + `expect_pairSum/startSum/endSum/emptySum` (three product terms each).
10. `expectedTourLength_le_H (n >= 4) (k >= 1) (sqrt n <= 7/4 k) : a_n <= 1 + sqrt 2 + B_n n k`.
11. `tendsto_bH : Tendsto (fun n => B_n n (kSeq (7/4) n) / sqrt n) atTop (nhds Kc)` (`Kc` explicit expression in `exp(-7/16)`).
12. `Kc_lt : Kc < 0.9455` (one numeric lemma from `exp(-7/16)` two-sided bound).
13. `beta_le_0_946 : IsBHHConstant beta -> beta <= 0.946` (glue, `le_of_tendsto_of_tendsto`).

Fallback tiers if (2) fails: 4 nodes `{0,1/2,1,2}`: `beta <= 0.951`; 3 nodes `{0,1/2,3/2}`: `beta <= 0.957`; 2 nodes `{0,1}`: `beta <= 0.984` (all with Q quadratic, c0 = 7/4, exact 1e-4 rounding, K = 0.9508 / 0.9563 / 0.9832).

## Corrections to the doc

* Sec. 4 item 6 / sec. 5: "`c0 = 7/4` (value 0.94448)" should read `0.94539` for the printed 1/1000 table (0.94448 is unrounded LP).
* Sec. 7 A3: the chord step IS now checked on a dense 2-D grid (min slack 6.1e-4) and by convexity (above).
* A6: still unverified here: the Lean line estimates (judgment). My view: 3 product terms save ~150-250 lines vs the doc; new gap G2 adds ~100-150; central estimate stays near 1100-1300.
