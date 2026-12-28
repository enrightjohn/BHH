# B3: from `(4/3)^(1/4)` toward the exact strip constant 0.9212 (paper proof stage, no Lean)

Scope: improve `β <= (4/3)^(1/4) = 1.0746` (BetaStrip, `B2_strip_expectation.md`) by reusing the proved BetaStrip machinery (sorted augmented walk `walk_le`, edge sums `edgeSum k f`, generic product-weight expectations `expect_pairSum/startSum/endSum/emptySum`, `Ystrip_*`, `Ycen_*`, `kSeq`, `tendsto_kr`, final glue). Scratch code: `docs/checks/B3_checks/` (numpy only, `/tmp/b3` originals; `lp.py` is my own barrier LP solver since scipy is absent). Independence: nothing uses the ported strip lemma. No `.lean` file touched, no `lake build` run.

## 0. Verdict (numbers)

| route | constant | new Lean (beyond proved BetaStrip) | note |
|---|---|---|---|
| proved: CS + AM-GM (B2) | 1.07457 | 0 | `c^2 = 2 sqrt 3` |
| any use of ONLY the proved moments (`ΣΔτ = k`, upper bounds of `E ΣΔτ^p`, `E Σ|Δy|^q`, polynomial majorants with nonneg coefficients, degrees up to (6,3)) | 1.0741 | n/a | LP over all such majorants: no real gain. New integral families are NECESSARY. |
| F2: x-hats nodes `{0,1}` + quadratic-in-`y` majorant | 0.9826 | ~900-1100 | smallest real step |
| F3: x-nodes `{0,1/2,3/2}` | 0.9558 | ~1000-1200 | |
| F4: x-nodes `{0,1/2,1,2}` | 0.9502 | ~1000-1250 | |
| **F5: x-nodes `{0,1/4,1/2,1,2}`, T quadratic (certificate in section 5)** | **0.9451** (0.94417 unrounded) | **~1100-1400** | **best value per line** |
| F5 with T cubic (`E|Δy|^3` new, +80) | 0.9348 | +100 | |
| F5 with T quartic | 0.9309 (fine x-grid floor 0.9249) | +150 | |
| T-hats `{0,1/4,1}` x G-hats `{0,.5,1,2,4}` (bilinear chord) | 0.9512 | ~1200-1500 | dominated by F5 (needs new T integrals) |
| exact limit `f(c)`, `min_c f(c)` | **0.921159** at `c^2 = 3.0078` (`0.921160` at `c^2 = 3`) | not numerically provable | see section 6 |

Where the slack comes from (limit constants, `c^2 = 3`-ish optimum each): exact 0.9212; Jensen over `G` only (T exact) 1.0297; Jensen over `T` only (G exact) 0.9831; Jensen over both 1.0746. So 70% of the `0.153` gap is the heavy-tailed exponential gap `G` (Var G = 1, not small), 40% the triangular `T`, interaction positive. Any cure must resolve the law of `G`.

Recommendation: (a) the exact constant is NOT achievable as a numeric Lean theorem at sane cost; (b) the best intermediate is F5, `β <= 0.946` (rounded; `0.9451` certified numerically), about 1250 new Lean lines (range 900-1600) reusing the whole BetaStrip core, and with moment lemmas for `T` already proved; (c) do F5, with a node-generic pointwise lemma so that adding nodes/degree later costs only numerals.

## 1. Exact finite-n expectation of the walk and the limiting integral (question 1)

Notation as B2: `n >= 3`, `k >= 1`, `w = 1/k`, `c_n = sqrt n / k = sqrt n w`. `P` = successor pairs, `Σ_P d` the sum of Euclidean lengths (`d = sqrt(Δτ^2 + Δy^2)`), `|P| = n + k`. By Lemma D `L <= Σ_P d + (1-w) + sqrt 2`, and the n-point pair/one-point formulas (F1/F2/F3 of B2, exact):

`E Σ_P d = R + S + S_E`,
* `R = n(n-1) w ∫_0^1 (1-t)(1-wt)^{n-2} g_w(t) dt`, `g_w(t) = ∫_0^1 2(1-s) sqrt(t^2 + w^2 s^2) ds` (`s = |U-V|`, triangular law),
* `S = 2n ∫_0^1 (1-wτ)^{n-1} h_w(τ) dτ`, `h_w(τ) = ∫_0^{1/2} 2 sqrt(τ^2 + w^2 v^2) dv` (SR and RE edges, offset uniform in `±w/2`),
* `S_E = k (1-w)^n` (empty strips, edge length exactly 1).

Limit. Put `t = s/(nw)`. Then `(1-wt)^{n-2} -> e^{-s}`, `n(n-1) w/(nw) ~ n`, `sqrt(t^2 + w^2 s'^2) = n^{-1/2} sqrt(s^2/c_n^2 + c_n^2 s'^2)`; `S, S_E = O(1)`. Hence for `k_n = ⌈√n / c⌉`

`lim E Σ_P d / √n = f(c) := ∫_0^1 2(1-s) ∫_0^∞ e^{-g} sqrt(g^2/c^2 + c^2 s^2) dg ds = E sqrt(G^2/c^2 + c^2 T^2)`, `G ~ Exp(1)`, `T = |U-V|`.

Every connector/virtual/boundary item is `O(1)`: connectors `1-w`, wrap `<= √2`, boundary edges `S + S_E`. The `n+k` edge count is irrelevant at first order (the `k` boundary edges are `O(√n)` edges of length `O(n^{-1/2})`).

Numerics (`B3_checks/lim2.py`, composite Gauss, three refinements agree to 1e-10):

| `c^2` | 2.5 | 3.0 | 3.0078 (opt) | 3.5 | 4.0 |
|---|---|---|---|---|---|
| `f(c)` | 0.926857 | 0.921160 | **0.921159** | 0.924988 | 0.934717 |

Independent Monte Carlo of the limit law, 4M samples, `c^2 = 2.958`: 0.92137 (quadrature 0.92118; MC s.e. ~2.5e-4). The scout MC (0.9213 at `c^2 ~ 2.98`) agrees. My recalled literature value 0.9204 does NOT match 0.92116 to the 4th digit; I did not check the source, so treat 0.9204 as a faulty memory or a different scheme. The quantity relevant here is `0.92116`.

Finite-n check (own simulation of the exact scheme with virtual points; `c^2 = 3.0078`, `fin.py`):

| n | k | exact `E Σ_P d / √n` (quadrature of R+S+S_E) | simulated `Σ_P d / √n` | walk + connectors `/√n` | real boustrophedon tour `/√n` |
|---|---|---|---|---|---|
| 2000 | 26 | 0.92406 | 0.92393 ± 0.00042 | 0.94543 | 0.94838 |
| 5000 | 41 | 0.92299 | 0.92321 ± 0.00034 | 0.93700 | 0.94495 |
| 10000 | 58 | 0.92247 | 0.92277 ± 0.00032 | 0.93260 | 0.93429 |
| 20000 | 82 | 0.92209 | 0.92196 ± 0.00032 | 0.92894 | 0.92996 |
| 10^5 | 183 | 0.92158 | (quadrature only) | | |

The formula agrees with simulation to MC error and converges to `0.92116` from above; the excess is `~0.13 + o(1)` in absolute terms (`E Σ_P d = 0.92116 √n + 0.13`: boundary `S` is about `+0.93`, the RR deficit about `-0.8`).

So the exact route as a MATHEMATICAL statement: `limsup a_n/√n <= f(c)` for every `c > 0`, hence `β <= min_c f(c) = 0.92116`. This is the target; what is Lean-feasible is the next sections.

## 2. Why the proved moments cannot give more (question 2, negative result)

Any pathwise majorant `d√n <= Σ a_ij x^i y^j` (`x = √n Δτ`, `y = √n|Δy|`) with `a_ij >= 0` (upper-bounded moments only; `a_10`, `a_00` free because `ΣΔτ = k` and `|P| = n+k` are exact) gives the limit `Σ a_ij i! E T^j c^{j-i}`-type constant. The LP minimum over all such majorants (`lp.py`, degrees (2,2),(3,2),(4,2),(4,3),(6,3), `x in [0,60]`) is `1.07410` at `c^2 = 3.40`: the same as the Jensen route to 4 digits (degree (2,1) gives the L1 value 1.1547). Reason (dual): the extremal measure matching `E x`, `E x^2` is two-point and satisfies all higher moment upper bounds. So extra Δτ-moments (4th, 6th) are useless unless they are two-sided, i.e. unless lower bounds of `∫ t^i (1-wt)^{n-2}` are added; with free signs the LP does give `0.9617` for degrees (2,2) (indicative only: the polynomial majorant is a 2-variable inequality violated by `1.3e-4` on my grid, unreliable above degree 2; rejected: hard 2-D polynomial inequality).

Cell-wise Jensen/AM-GM (`cells.py`: `E sqrt <= Σ_cells sqrt(P_cell E[d^2; cell])`): cells in `G` only with `T` Jensen: 2 cells 1.0240, 3 cells 0.9993, 5 cells 0.9900, floor 0.9831; with 2 `T` cells 0.9615-0.9519, 9x4 cells 0.9308, 56x8 cells 0.9237. Same numbers as the hat route but indicators are NOT continuous, while `expect_pairSum` needs `Continuous a, b`; so cells would require a new expectation lemma. Rejected in favour of continuous hats.

Hölder / `a|x| + b|y|`: `sqrt(x^2+y^2) <= a|x| + b|y|` forces `a, b >= 1`-type envelopes (the L1 value 1.1547 is the best); `sqrt <= x + y^2/(2x)` needs `E 1/G = ∞`. No gain.

## 3. The recommended mechanism: x-hats times a quadratic in y (question 2)

Work in normalised variables `x = √n Δτ >= 0` and `y = √n |Δy| ∈ [0, c_n]` (`c_n = √n/k_n <= c_0` for `k_n = ⌈√n/c_0⌉`, so `y ∈ [0, c_0]` with `c_0 = √3` or `7/4`).

(i) Convexity in `x`: for fixed `y`, `φ(x) = sqrt(x^2+y^2)` is convex and 1-Lipschitz. With nodes `0 = x_0 < ... < x_N`, hat weights `h_i`:
`φ(x, y) <= Σ_i h_i(x) φ(x_i, y) + (x - x_N)_+`  (chord on each cell; Lipschitz beyond the last node).
(ii) Per node, `φ(x_i, y) = sqrt(x_i^2 + y^2) <= Q_i(y) = q0_i + q1_i y + q2_i y^2` on `[0, c_0]` (a `nlinarith` quartic per node: `Q_i >= 0` and `Q_i^2 >= x_i^2 + y^2`). Coefficients are all `>= 0` and the three `y`-moments of a same-strip pair are EXACTLY the proved ones: `Ystrip k 1`, `Ystrip k |u|`, `Ystrip k u^2` (and `Ycen` for SR/RE edges): `E y = c_n/3`, `E y^2 = c_n^2/6` (pairs), `c_n/4`, `c_n^2/12` (start/end).
(iii) Pointwise majorant, valid for EVERY edge type (pair, start, end, empty) with `f(t,u) = Σ_i a_i(t) b_i(u) + (√n t - x_N)_+`, `a_i(t) = h_i(√n t)`, `b_i(u) = q0_i + q1_i √n|u| + q2_i n u^2`; needs only `t >= 0` and `|u| <= w` (so `y <= c_n`) on actual edges: pair `|Δy| <= w` (same strip), start/end `<= w/2`, empty `0`.
(iv) Expectations: `edgeSum k f` splits (`edgeSum_add`, `integral_edgeSum_split`) into product terms `a_i ⊗ b_i` handled verbatim by `expect_pairSum` (`ha0 hb0` hold: `h_i >= 0`, monomials `1, |u|, u^2`) plus start/end/empty, and one tail term `(√n t - x_N)_+ ⊗ 1`.
(v) 1-D bounds (all upper bounds, so `(1-t) <= 1`, `(1-t/k)^m <= e^{-mt/k}` suffice): with `λ_n = (n-2)/(k√n)`, `λ'_n = (n-1)/(k√n)`, `Ĵ_i(λ) = ∫_0^∞ e^{-λx} h_i(x) dx` (closed form on each linear piece),

**Theorem H (finite n, shape).** For `n >= 3`, `k >= 1`, `c_n = √n/k <= c_0`:
`E L_n <= (1 - 1/k) + √2 + B_n`, 
`B_n = (1/√n) [ (n(n-1)/(k√n)) Σ_i m_i(c_n) Ĵ_i(λ_n) + (2n/√n) Σ_i m'_i(c_n) Ĵ_i(λ'_n) + T_n + k (1-1/k)^n (q0_N + √n) ]`,
`m_i(c) = q0_i + q1_i c/3 + q2_i c^2/6`, `m'_i(c) = q0_i + q1_i c/4 + q2_i c^2/12`, and `T_n = (n(n-1)/(k√n)) e^{-λ_n x_N}/λ_n^2 + (2n/√n) e^{-λ'_n x_N}/λ'^2_n` (tail node, `∫_{x_N}^∞ (x-x_N) e^{-λ x}`). All terms are explicit elementary functions of `(n, k)`.

Limit. `c_n -> c_0` (`⌈√n/c_0⌉` squeeze), `λ_n, λ'_n -> c_0`, `(n-1)/n -> 1`, `k(1-1/k)^n √n / n -> 0` (existing `tendsto_k_exp`). Then `B_n / √n -> K` with

`K = Σ_i m_i(c_0) E[h_i(G/c_0)] + E[(G/c_0 - x_N)_+]`, where `E h_i(G/c_0) = c_0 Ĵ_i(c_0)` and `G ~ Exp(1)`.

The glue is the existing `le_of_tendsto_of_tendsto'` with `b_n = a-bound / √n`.

Numerics of the finite-n shape (`finF.py`, k = ⌈√n/√3⌉, certificate of section 5): `B_n/√n` = 0.96737 (n=2000), 0.95475 (1e4), 0.94806 (1e5), 0.94600 (1e6), 0.94517 (1e8), 0.94508 (1e10); always above the exact `E Σ_P d/√n` (0.92406, 0.92247, 0.92158). Pathwise check (`pathcheck.py`, n = 2000 and 20000, 240 reps, all edges incl. virtual): `majorant - d >= 1.4e-5 > 0` on every edge; mean `Σ majorant/√n` 0.94736 and 0.94609, below the corresponding `B_n/√n` (0.9674, 0.951).

## 4. What each piece needs in Lean (question 2 and 3)

Reused unchanged: `walk_le` (Lemma D), `succSum_eq_edgeSum` and bridges, `edgeSum_add`, `measurable_edgeSum`, `integrable_edgeSum`, `edgeSum_nonneg`, `integral_edgeSum_split`, `expect_pairSum/startSum/endSum/emptySum` (generic in `a b`), `integral_pair_factor`, `Ystrip_one/abs/sq`, `Ycen_one/abs/sq`, `prob_avoid`, `kSeq`, `tendsto_kr`, `tendsto_k_exp`, `tendsto_ratio1/2`, the limit glue pattern of `beta_le_four_thirds_pow_quarter`. NOT used: `succSum_one` (`|P| = n+k`), CS, AM-GM, `Astar/Hstar`.

New pieces (lines are my estimates; the uncertain ones flagged):
1. `hat` functions, continuity, nonneg, partition of unity on `[0, x_N]`, node-generic `dist_le_hat` (convex chord + Lipschitz tail, deterministic): 120-180.
2. Per-node polynomial majorants `sqrt(x_i^2+y^2) <= Q_i(y)` (5 nodes x ~15 lines `nlinarith`, FLAG: could need hand-crafted sum-of-squares hints): 80-120.
3. Pointwise edge lemma `edge_le_f` for the four edge types (`t >= 0`, `|u| <= w`, `y <= c_n <= c_0`; reuses `euclidDist_augPtP_same_strip`-type facts; new lemma `|Δy| <= w` inside a strip): 100-150.
4. 1-D integrals: piece lemma `∫_a^b (x-a)/(b-a) e^{-λx}` and its mirror, `Ĵ_i` closed forms by node (5), tail integral, the bounds `∫_0^1 (1-t) a_i (1-t/k)^{n-2} <= (1/√n) Ĵ_i(λ_n)` via `1-u <= e^{-u}` and `∫_0^1 <= ∫_0^∞` (pattern of `J1_le`, `J2_le`): 250-350.
5. Assembly `expectedTourLength_le_H` (copy the pattern of `expectedTourLength_le_L1`: `integral_mono_ae`, split, sums over `Fin 5`): 150-220.
6. Limit: `tendsto_cn`, `tendsto_lambda`, `tendsto_bH` (finite sum of explicit terms) and the final numerical lemma `K < 0.946` with `exp(-c_0 x)` numerals (`Real.exp_bound`/`Real.exp_one_lt_d9`-type bounds at 4-5 points, `c_0 = 7/4` makes everything rational; with `√3` add `1.732 <= √3 <= 1.7321`): 250-400. Choose `c_0 = 7/4` (value 0.94448) to avoid irrational numerals.
Total F5: **1000-1500, central 1250**. The BetaStrip core is 3462 lines; this is +36%.

Variants. F2/F3/F4 differ only by nodes (numerals), the node-generic lemma makes them equal cost (~-100 lines of numerals). T cubic: new `Ystrip k |u|^3`, `Ycen k |u|^3` (`Ystrip_abs`-style, +80) and `Q_i` cubic. T quartic: +`|u|^4`.

Risks:
* (R1) pointwise inequalities with real `sqrt` and `nlinarith` (item 2): medium; mitigate by proving `Q_i^2 >= x_i^2+y^2` as a polynomial identity with explicit SOS pieces.
* (R2) the `|Δy| <= w` and `y <= c_n` side conditions for virtual points and for the clipped top strip (`y = 1`): low; same facts as in `connector_dist`.
* (R3) numeric lemma: exp bounds at irrational/rational points, 5 nodes: low-medium (use `c_0 = 7/4`).
* (R4) generic node machinery vs concrete: if generic over `Fin N`, sums need `Fin.sum_univ_succ` unfolding at N = 5; mitigate by writing the 5-node case explicitly.
* (R5) none of the sorted-walk risk (R1 of B2) is added: reused.

## 5. Explicit certificate (c_0 = √3, x-nodes {0, 1/4, 1/2, 1, 2}), `cert.py`

`Q_i(y) = q0 + q1 y + q2 y^2`, verified `Q_i(y) >= sqrt(x_i^2 + y^2)` on a 200001-point grid of `[0, √3]` after rounding (q0 lifted by the grid violation, then rounded up to 1/1000):

| `x_i` | `q0` | `q1` | `q2` | `m_i(√3)` | `E h_i(G/√3)` |
|---|---|---|---|---|---|
| 0 | 0.001 | 1.000 | 0.000 | 0.57835 | 0.18837 |
| 1/4 | 0.251 | 0.543 | 0.241 | 0.68500 | 0.28525 |
| 1/2 | 0.501 | 0.289 | 0.333 | 0.83435 | 0.24499 |
| 1 | 1.001 | 0.091 | 0.325 | 1.21604 | 0.19733 |
| 2 | 2.001 | 0.017 | 0.220 | 2.12081 | 0.08407 |

tail `E (G/√3 - 2)_+ = e^{-2√3}/√3 = 0.01807`. `K = Σ m_i E h_i + tail = 0.94507`. Unrounded LP: 0.94417; `c_0 = 7/4`: 0.94448; `c_0 = 1.7`: 0.94397 (flat in `c_0`). The "q0 ≈ x_i" pattern shows the tightness at `y = 0` (hat value `x`), at the hat nodes the majorant is the `sqrt(x_i^2 + y^2)` itself up to the second-moment slack.

Quadratic-T floor: with infinitely many `x` nodes 0.93914 (c^2 = 2.89); cubic 0.92968; quartic 0.92485 (`optF2.py`); so each extra `T` moment buys ~0.005-0.01, while the `x` nodes beyond 5 buy ~0.001 each.

Alternative bases tested: exponentials `x + Σ_j (α_j + β_j y + γ_j y^2) e^{-μ_j x}` with nonneg coefficients (`optX.py`): `μ ∈ {0, 1.418, 11.16}` gives 0.95062 and 3 exponentials 0.9496. The integrals would be trivial (`∫ e^{-(μ√n+(n-2)w)t}`), but the pointwise inequality is transcendental in two variables (exp lower bounds against a `sqrt`): too risky. Hats keep every inequality algebraic.

## 6. The exact constant (question 4a)

`min_c f(c) = 0.921159` is the true limit of this scheme. Two ways to state it:
* As a symbolic bound `β <= min_c f(c)` with `f` the 2-D integral: needs (a) a non-product pair formula `∫∫_{same strip, τ<τ'} F(τ'-τ, y'-y)` for `F = sqrt(t^2+u^2)` (new joint change of variables, +150) and (b) `R/√n -> f(c)` by dominated convergence (`(1-s/n)^{n-2} -> e^{-s}`, domination `e^{-s/2}`-type, substitution `t = s/(nw)`), +400-600, plus boundary terms (already `O(1)`), plus `limsup` glue. About 700-1000 lines on top of BetaStrip, and the result has no numerical content without (c).
* As a number `<= 0.922`: needs bounding `f(c)` numerically by `0.922`. With hats this needs an x-grid of mesh `~0.1` up to 6 and a T majorant of degree `>= 6` or ~20 T nodes (cells table: 56x8 gives 0.9237, 225 nodes 0.9257 with uniform grids). At least hundreds of node/coefficient numerals and a heavy numeric `norm_num`; the earlier "2000+ lines" guess is about right.
Honest verdict: (a) the exact constant is out of reach as a numeric theorem; reaching `0.93` (cubic/quartic T, 8+ nodes) is possible at +300-500 lines on top of F5 but with a growing numeric-lemma risk; (b) best intermediate F5, 0.9451 (state as `β <= 0.946`), ~1250 lines; (c) recommended plan: skeleton F5 on top of BetaStrip with node-generic pointwise lemma, independent statement review, then a prove swarm; keep the L1 and Jensen theorems as they are.

## 7. Adversarial re-read of my own claims

* A1 "expectation of the sum needs only upper bounds": true because every coefficient `q_ij`, `h_i`, tail weight is `>= 0`, so `(1-t) <= 1` and `(1-t/k)^m <= e^{-mt/k}` can be applied inside the integrals; the `y`-moments are EXACT equalities. CHECKED numerically: `B_n` (which uses the same upper bounds) `>=` exact `E Σ_P d` at every `n`.
* A2 "`y <= c_0` on every edge": `y = √n|Δy|`, `|Δy| <= w` so `y <= √n w = c_n = √n/⌈√n/c_0⌉ <= c_0`. TRUE since `⌈z⌉ >= z`. The majorants are only claimed on `[0, c_0]`.
* A3 validity of `φ(x,y) <= Σ h_i φ(x_i,y) + (x-x_N)_+`: chord of a convex function in `x` for each fixed `y`; tail by 1-Lipschitz. Pathwise check passed on all `~10^5` edges (min slack 1.4e-5). The per-node `Q_i >= sqrt(x_i^2+y^2)` is checked on a 200001-point `y` grid in `cert.py` (after rounding); the chord step (i) is only checked pathwise (`pathcheck.py`) and by 4M-sample MC (`min(H - true) = 1.9e-8 > 0` for a bilinear variant), not on a dense 2-D grid.
* A4 SE edges (`Δτ = 1`, `x = √n`): majorant `Q_N(0) + (√n - 2)`; contributes `k e^{-n/k}√n/√n -> 0`; included in `B_n`.
* A5 `|P| = n+k`, CS, AM-GM unused: therefore the proof does not depend on the `succSum_one` chain lemma (the hardest count lemma), only on the bridge to `edgeSum`. Still `edgeSum` bridging IS needed (Pairs).
* A6 not verified: the Lean-line estimates (judgment only, extrapolated from line counts of L1 (202) and Jensen (399) modules and the 300-400 line integral parts), the claim that `nlinarith` closes the node quartics, and the recalled literature value 0.9204 (mismatch with my 0.92116 noted; my value is backed by quadrature, two independent MC runs, and an exact finite-n formula checked against simulation to 3e-4).
* A7 "fine x-grid floor / degree-4 numbers" come from my barrier LP with 801 y-grid points and finite x-nodes; the degree-4 rows were not independently certified (rounding not done); treat 0.931 as indicative.
* A8 the LP "free signs" `0.9617` and the high-degree rows (`degG = 8`: 56.7) show numerical breakdown of the moment-polynomial LP; not used in any claim above except as a labelled indicative number.
* A9 `E T = 1/3`, `E T^2 = 1/6` for `T = |U-V|` and `E y = c_n/4`, `E y^2 = c_n^2/12` for the centre offsets: agree with proved `Ystrip_abs/sq` (`1/(3k^2)`, `1/(6k^3)`) and `Ycen_abs/sq` (`1/(4k)`, `1/(12k^2)`) after the factor `w` of the strip sum.
* A10 No mathematical gap found in F5. Honest uncertainties: the size of items 4 and 6 of section 4.
