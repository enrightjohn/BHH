# D1: BHH in dimension d >= 2 (paper proof + Lean plan)

Adaptation of M4 (Poisson-free route) to iid UNIFORM points on [0,1]^d, Euclidean norm. Uniform cube only; no densities, no rates.
Notation: alpha = (d-1)/d, theta = 1/(2d), L_n = L(X_1..X_n), a(n) = E L_n, g(n) = a(n)/n^alpha, Q = [0,1]^d.
All numbers in the "Checks" column/section were computed with `python3 -I` / a C 2-opt program in `/tmp/d1num` (scratch, not shipped).

## 0. Result

**T_d.** For d >= 2 there is beta_d in [2^(-2-1/d), C(d)] such that for every iid sequence X_i ~ U(Q) (any probability space), L_n / n^alpha -> beta_d a.s. and in L^2.
Lean shape: `(n:ℝ)^(((d:ℝ)-1)/d)`, cast BEFORE dividing (ℕ-division gives 0).
Chain: T1_d `g(n) -> beta`; T2_d `Var L_n <= V n^((d-2)/d)` (n >= 2); T3_d a.s. along n = k^2, then monotone sandwich. For d = 2 every statement below reduces to M4.

What changes at a glance: sqrt n -> n^alpha; m^2 cells -> m^d; sqrt 2 -> sqrt d; error exponent kappa^(1/4) -> kappa^(alpha-theta); variance constant -> n^((d-2)/d); the subsequence stays k^2.

## 1. Module by module

### 1.1 TourGeom (G1 monotone, G2 insertion, G3 merge, G5, scaling, strip bound)
- G1, G2, G3, G5, `L(lambda x + v) = lambda L(x)`: **no change in the proof**; they use only the triangle inequality, symmetry, scaling of the norm.
- **Strip / space-filling bound (explicit constant).** *S: any n >= 1 points of Q: L <= c_S n^alpha, c_S = sqrt d + 2^d (1+sqrt d).*
  Proof: m = ceil(n^(1/d)); n^(1/d) <= m < 2 n^(1/d). Apply G4 (1.2) with the floor-cell assignment. A cell tuple of n_j points has L <= n_j diam = n_j sqrt d / m (n_j <= 1: L = 0; n_j = 2: L = 2|.|), so sum_j <= n sqrt d / m <= sqrt d n^alpha; and C' m^(d-1) <= 2(1+sqrt d) 2^(d-1) n^alpha. No Hilbert curve, no slab recursion (the naive recursion L(n) <= sum L(n_j)/m + C' m^(d-1) gives no gain).
  Role: replaces the 2D-only strip lemma (`euclidTourLength_unitSquare_le`); gives C_2 and the cube-bound L <= n sqrt d (the trivial one is enough for ES). Optional: P2(iii) below also gives C_2 without it.
- Lean: G1-G3 live in `TourGeomAux_a` as list lemmas over `Pt` with `euclidDist`. Re-state them for `{X} [PseudoMetricSpace X]` with `dist` (pure search/replace of `Pt`, `euclidDist`), then instantiate at `EuclideanSpace ℝ (Fin d)`. `Defs.tourLength` is already the generic version and `euclidTourLength_eq_tourLength_toE` is the bridge pattern. Scaling and translation then come free from `dist_smul₀`, `dist_add_right`. **Mechanical, ~600 lines touched.**

### 1.2 CellSubadd (G4)
**G4_d.** m >= 1, n >= 0, c : Fin n -> (Fin d -> Fin m) any assignment, x_i within sqrt d/(2m) of the centre (j+1/2)/m of cell c(i). Then
L(x) <= sum_j L(x^j) + C'_d m^(d-1), **C'_d = 2(1+sqrt d)**.
Proof (as M4). Snake order s on the m^d cells: s(a, r) = a m^(d-1) + (r's snake index, reversed if a is odd), by recursion on d; consecutive cells differ by one unit step, so centre distance = 1/m, hence by the triangle inequality `|c_j - c_j'| <= |s j - s j'|/m` (induction on d; case a = a', a' = a+1, a' >= a+2; uses m^(d-1) >= 1+(d-1)(m-1)). Merge nonempty cells in snake order by G3: cost 2 sum_k |x^(k) - x^(k+1)| <= 2[(m^d - 1)/m + (r-1) sqrt d/m] <= 2(1+sqrt d) m^(d-1), r <= m^d.
Checks: snake has unit steps and `l1 <= |index diff|` (d = 2,3,4, m <= 5, exhaustive); adversarial corner placement of all representatives gives sums 3.24/4.91/6.97 (d = 2, m = 2,3,4) and 8.15/18.1/33.5 (d = 3), all below (1+sqrt d)(m^d-1)/m; exact-tour (Held-Karp) test of G4, d = 2,3, n <= 10: slack >= 4.8 over 120 random cases.
**Lean-friendlier variant (no parity bookkeeping).** Only the Lipschitz property of the index is used, and `cells_induction` never uses injectivity of `s`. Take a real index psi(j) = sum_i w_i j_i with last coordinate fastest: w_d = 1/m, w_i = 1/m + (d-i)(m-1)/m + (m-1) sum_{l>i} w_l. First differing coordinate i gives psi' - psi >= w_i - (m-1)W_i >= 1/m + (d-i)(m-1)/m >= dist (l1 >= l2); proof is a 10-line sum estimate, no casework. Range psi_max <= 2 m^(d-1) (closed form r_3 = 2 - 3/m^2 + 1/m^3; checked d <= 8, m < 200; a crude induction gives <= 7), so C'_d = 2(2+sqrt d) in place of 2(1+sqrt d). Constants are irrelevant for existence. Exhaustively verified (d = 2,3,4, m = 2,3,4).
- Lean: `cells_induction` is already abstract in `s` and `hs`; change `Fin m × Fin m` -> `Fin d → Fin m`, `sqrt 2` -> `sqrt d`, `s : cells → ℕ` -> `ℝ` (or keep ℕ with the snake), `m` -> `m^(d-1)`. The only genuinely new piece is the d-dimensional index lemma replacing `snake_lip_le` (~120 lines). **Generalise in place: yes, ~150 new + ~100 edited.**

### 1.3 NNTail (P1, P1')
**P1_d.** k >= 1, z in Q, X_1..X_k iid U: E d(z;X)^2 <= C_d^2 k^(-2/d), C_d^2 = d(4d+2); hence E d <= C_d k^(-1/d).
Proof. Ball volume in the cube: for r <= 1/2 pick, in each coordinate, the direction towards the farther face (room >= 1/2 >= r/sqrt d). The box z + prod_i s_i[0, r/sqrt d] lies in Q and in B(z,r), so vol(B cap Q) >= d^(-d/2) r^d. (Orthant/ball version: omega_d 2^(-d) r^d, sharper but needs Gamma and a symmetry argument; not needed. omega_d/2^d vs d^(-d/2): 0.785/0.5, 0.524/0.193, 0.308/0.0625 for d = 2,3,4.) So P(d > r) <= exp(-c r^d), c = k d^(-d/2), r <= 1/2.
Layer cake, E d^2 = int_0^d P(d^2 > s) ds (d^2 <= d). On s <= 1/4 use e^(-y) <= y^(-2): int_0^inf min(1, (c s^(d/2))^(-2)) ds = (d/(d-1)) c^(-2/d) <= 2 c^(-2/d). On s in (1/4, d]: P <= e^(-c 2^(-d)) and e^(-y) <= y^(-2/d) give <= 4d c^(-2/d). Total (2+4d) c^(-2/d) = d(4d+2) k^(-2/d). No Gamma function.
Check (MC, d = 2,3,4, k <= 1599): E d^2 is 0.0036/0.019/0.050 (n = 100) against the proven 0.20/1.96/7.2; bound holds with 50-150x slack. Scaling k^(-2/d) matches.
**P1'_d (lower).** n >= 2: a(n) >= n E d(X_1; X_2..X_n) >= c_0 n^alpha, **c_0 = 2^(-2-1/d)**. Proof: P(d < r) <= (n-1) P(|X - z| < r) <= n (2r)^d (box over ball), r := (2n)^(-1/d)/2 gives P <= 1/2, E d >= r/2. (Weaker than M4's 1/(2 sqrt(2 pi)) at d = 2: 0.177 vs 0.199; only beta > 0 matters.) MC check: n E d >= c_0 n^alpha for d = 2,3,4, n in {2,10,100,1000}, ratios 2.9-4.4.
- Lean: `NNTailAux_B` already uses the box device (`exists_interval_aux`, `Set.Icc c (c+s)`); generalise to `Set.pi univ`, volume by `Measure.pi_pi`/`Real.volume_Icc`. The tail integral (`integral_d2_le_B`) needs rpow in place of the 2D polynomial. **In place: yes, ~350 lines edited, the box volume ~100 new.** Pitfall: the e^(-y) <= y^(-2/d) step is rpow-heavy; Lean-friendlier: split on c >= 2^d (use e^(-y) <= 2/y^2) versus c < 2^d (trivial bound d <= d c^(-2/d)... times a constant).

### 1.4 Growth (P2)
(i) monotone (G1). (ii) a(k+1) - a(k) <= 2 E d(X_{k+1}; X_1..X_k) <= C_1 k^(-1/d), C_1 = 2 C_d, so **a(k+j) <= a(k) + C_1 j k^(-1/d)**. (iii) a(k) <= C_2 k^alpha: sum_{i<k} i^(-1/d) <= int_0^k t^(-1/d) dt = k^alpha/alpha, C_2 = C_1 d/(d-1) <= 2 C_1; or from S above. (iv) is P1'_d.
- Lean: replace `1/√k` by `(k:ℝ)^(-(1/d:ℝ))`; the induction for (iii) needs (k+1)^alpha - k^alpha >= alpha (k+1)^(alpha-1) and (k+1)^(-1/d) >= 2^(-1/d) k^(-1/d) (concavity of rpow / Bernoulli-type lemma; alternatively take S). **In place: yes, ~150 lines.**

### 1.5 Stratify (P3a, P3)
Coupling X = (J+Z)/m, J uniform on {0..m-1}^d, Z ~ U(Q). Phi = product over coordinates of the 1D map (j,z) -> (j+z)/m, so P3a reduces to the existing 1D statement (`key1D`) plus a pi-of-pairs <-> pair-of-pis rearrangement (Mathlib: `MeasureTheory.measurePreserving_arrowProdEquivProdArrow`; name to be checked). Cell count N ~ Bin(n, m^(-d)). Scaling L((J+z)/m) = L(z)/m gives
**sum_j E L(x^j) = m^d (1/m) E a(N) = m^(d-1) E a(N)**, so **a(n) <= m^(d-1) E a(N) + C'_d m^(d-1)**.
- Lean: `StratifyAux_A.map_card_pi_eq_binomial` is generic (`Fintype α`): reuse unchanged with `α = Fin d → Fin m`, mass m^(-d). `cellUniform`, `cellMap`, `cellMap_near_centre`, `integral_stratum_z` generalise with `Fin d → _`; `vol_slice`/`key1D` stay 1D. **In place: yes; ~350 lines edited, rearrangement lemma ~100 new.** The `cellProb` clamp (junk at m = 0) persists.

### 1.6 Binomial (P4)
**P4_d.** kappa >= 2, n,m >= 1, (kappa-1) m^d < n <= kappa m^d. Then
**a(n) <= m^(d-1) a(kappa) + C_3 m^(d-1) kappa^(alpha - theta)**, theta = 1/(2d), C_3 = C_1 + C_2 + C'_d.
Proof. mu = n/m^d in (kappa-1, kappa], N ~ Bin(n, m^(-d)), EN = mu, Var N <= kappa. q = kappa^(3/4), A = {N > kappa + q}: Chebyshev P(A) <= kappa^(-1/2). Off A: a(N) <= a(floor(kappa+q)) <= a(kappa) + C_1 q kappa^(-1/d) = a(kappa) + C_1 kappa^(3/4-1/d) <= a(kappa) + C_1 kappa^(alpha-theta) (needs d >= 2). On A: a(N) <= C_2 N^alpha and **Holder (p = 1/alpha, q = d)**: E[N^alpha 1_A] <= (EN)^alpha P(A)^(1/d) <= kappa^alpha kappa^(-1/(2d)). Plug into P3. C' m^(d-1) <= C' m^(d-1) kappa^(alpha-theta) as alpha - theta = 1 - 3/(2d) >= 1/4 > 0.
**d >= 3 change:** M4's Cauchy-Schwarz E[sqrt N 1_A] <= sqrt(EN P(A)) is the d = 2 case of Holder; for d >= 3 the exponent 1/d on P(A) appears and the relative error of this term is kappa^(-1/(2d)) (slower, still -> 0). Cruder estimates N^alpha <= N then CS give kappa^(3/4), which beats kappa^alpha only for d = 2; they fail for d >= 3.
Check (exact binomial pmf, a(k) = k^alpha, C_1 = alpha, C_2 = 1, d = 2..5, m in {2,3,5,8}, 9 kappa values): E a(N) - a(kappa) - (C_1+C_2) kappa^(alpha-theta) <= -1.9; Chebyshev and Holder steps verified separately (0 violations).
- Lean: `binW_zeroth/first/second` unchanged (pure binomial moments). `p4a_pointwise/abstract`: replace sqrt-powers by rpow, `t^4 = kappa` trick by a general `kappa^(3/4)`, add Holder (`MeasureTheory.integral_mul_le_Lp_mul_Lq`) or concave Jensen on the conditional law (`ConcaveOn.le_map_integral`). **In place: yes; ~150 edited, Holder step ~100 new.**

### 1.7 ACL
Pure analysis. Divide P4_d by n^alpha, using n > (kappa-1) m^d, m^(d-1) < (n/(kappa-1))^alpha:
**g(n) <= rho_kappa g(kappa) + eps_kappa**, rho_kappa = (kappa/(kappa-1))^alpha -> 1, eps_kappa = C_3 kappa^(-theta) rho_kappa -> 0.
Coverage: fix kappa >= 2, m = least integer with kappa m^d >= n. Minimality gives n > kappa (m-1)^d >= (kappa-1) m^d provided (1-1/m)^d >= 1 - 1/kappa; Bernoulli: suffices m >= d kappa, which holds when **n >= kappa (d kappa)^d** (d = 2: 4 kappa^3, as in M4). Checked by brute force for d = 2,3,4, kappa <= 6, 3000 consecutive n each. Then limsup g <= rho g(kappa) + eps for all kappa; along kappa with g(kappa) -> liminf g (using bounds c_0 <= g <= C_2 for n >= 2): limsup <= liminf. QED T1_d.
- Lean: restate `tendsto_of_cell_ineq` with `d` and rpow in `hup`, `hlow`, `hcell`. Better: split into (a) **normal-form ACL'** (hypotheses: g bounded, and sequences rho, eps with rho -> 1, eps -> 0, `∀ κ, ∃ N, ∀ n ≥ N, g n ≤ rho κ * g κ + eps κ`), which is dimension-free and is the existing `limsup`/`liminf` argument (`acl_alg`'s `t^4 = κ` trick disappears); and (b) an algebra lemma deriving the normal form from P4_d with coverage threshold kappa (d kappa)^d. **In place: yes; ~200 lines.**

### 1.8 Variance (T2_d, Efron-Stein)
ES is dimension-free (generic measurable space; `variance_le_sum_integral_sq_sub` unchanged). f = L, g_i = L(x_{-i}) (n >= 2), 0 <= f - g_i <= 2 d_i (G1, G2), so
**Var L_n <= 4 n E d_1^2 <= 4 C_d^2 n (n-1)^(-2/d) <= 8 C_d^2 n^((d-2)/d)**, using (n/(n-1))^(2/d) <= 2. For d = 2 the exponent is 0 (M4's V = 8 C_d^2).
Check (2-opt tours as proxy for L, 60-400 trials): measured variance 0.09-0.16 (d = 2, flat), 0.29 -> 0.72 (d = 3, n = 100..3200; fitted exponent 0.26 vs 1/3 bound), 0.61 -> 1.64 (d = 4; exponent 0.30 vs 1/2). ES right side 4nE d^2 (MC): 1.3-1.4 / 7.7-17 / 20-72 respectively, always above the measured variance; the proven constant (80/785-1966/2900-11500) is loose by about two orders. So only the upper bound is used and claimed (no lower bound).
- Lean: `variance_euclidTourLength_le` statement: `∃ V, 0 < V ∧ ∀ n ≥ 2, variance ... ≤ V * (n:ℝ)^(((d:ℝ)-2)/d)`. **In place: yes, ~60 lines.** Boundedness for ES: L <= n sqrt d.

### 1.9 AlmostSure (T3_d), the k^2 vs k^d question
Chebyshev: P(|L_n - a(n)| > eps n^alpha) <= V n^((d-2)/d) / (eps^2 n^(2-2/d)) = **V/(eps^2 n)** for every d: the exponents cancel exactly. Along n = k^2 this is V/(eps^2 k^2), summable; Borel-Cantelli over eps = 1/j gives L_{k^2}/k^(2 alpha) -> beta a.s.
Sandwich for k^2 <= n < (k+1)^2 (L monotone by G1): L_{k^2}/(k+1)^(2alpha) <= L_n/n^alpha <= L_{(k+1)^2}/k^(2alpha); both ends -> beta because ((k+1)/k)^(2 alpha) -> 1. L^2: E(L_n/n^alpha - beta)^2 <= 2V/n + 2(g(n)-beta)^2 -> 0.
**Conclusion: k^2 works unchanged for all d >= 2; n = k^d also works (sum k^(-d) < infinity, ratio ((k+1)/k)^d -> 1) but is not needed.** Any n_k with sum 1/n_k < infinity and n_{k+1}/n_k -> 1 suffices. Honest note: the d >= 3 variance is NOT bounded, yet the Chebyshev tail is still O(1/n) because the normalisation n^alpha grows faster than the standard deviation n^((d-2)/(2d)); nothing is lost.
- Lean: `tendsto_div_sqrt_of_monotone_sq` generalises to `n^alpha` (pure analysis; `((k+1:ℝ)/k)^(2α) -> 1`); `ae_tendsto_div_k_sq` and `tendsto_L2_of_expectation_limit` change only exponents and the variance hypothesis. **In place: yes; ~100 lines.**

### 1.10 Main
`bhh_existence_d (d) (hd : 2 ≤ d)`: `∃ β, c0 d ≤ β ∧ β ≤ C d ∧ IsBHHConstant d β ∧ IsBHHConstantL2 d β`; C d = C_2 (or c_S). Non-vacuity: `Measure.infinitePi (fun _ => cubeMeasure d)`, same as M4. The d = 2 theorem can stay (M4) and is related to the d = 2 instance by `MeasurableEquiv.finTwoArrow` (volume preserving) plus equality of the Euclidean distances; not required.

## 2. Numerical sanity (Monte Carlo, 2-opt + neighbour lists, proxy for L_n)
2-opt tours are 5-8% above optimal, so only scaling is tested, not beta. g(n) = L/n^alpha for n = 100..3200:
d = 2: 0.819, 0.806, 0.795, 0.787, 0.781, 0.776; d = 3: 0.816, 0.797, 0.783, 0.772, 0.762, 0.755; d = 4: 0.865, 0.845, 0.828, 0.816, 0.804, 0.796.
Decreasing like beta + b n^(-1/d) (boundary term, b ~ 0.4-0.5); log-log slopes 0.485, 0.645, 0.726 vs alpha = 0.5, 0.667, 0.75 (finite-size bias). Fitted heuristic limits 0.768, 0.727, 0.745; d = 2 against the known 0.7124 means the heuristic is about 8% high, so d = 3 is consistent with the recalled literature value ~0.70 (not verified here, and not claimed). The strip constant c_S = 11.1/23.6/50 is far above the observed 0.75-0.85, as expected.

## 3. Lean plan
Recommendation: **fork, do not edit in place.** New namespace `BHHLean.D` (files `D/Defs, D/TourGeom, D/Cell, D/NNTail, D/Growth, D/Stratify, D/Binomial, D/ACL, D/Variance, D/AlmostSure, D/Main`); leave M4 untouched until the d-version builds, since M4 is the only proved theorem. In-place parameterisation is technically possible module by module (table below) but touches `Pt = ℝ×ℝ` in every file (coordinates `.1/.2` in `Defs`, `CellSubadd`, `NNTailAux_B`, `Stratify`).
Carrier: `Pt d := Fin d → ℝ` with explicit `euclidDist` (sqrt of sum), measures `Measure.pi`, bridge `toE` to `EuclideanSpace ℝ (Fin d)` exactly as for `Pt`. (Using `EuclideanSpace` as carrier makes TourGeom free but forces volume transport in Stratify/NNTail; the hybrid is cheaper.)

| module | reuse | work |
|---|---|---|
| Defs, TourGeom(+Aux_a) | generic `tourLength`, ES | mechanical port to `Fin d → ℝ`/`PseudoMetricSpace`, ~600 lines |
| strip S | none | ~120 new (needs floor-cell assignment, `Nat.ceil`) |
| CellSubadd | `cells_induction` almost verbatim | d-dim index lemma ~120 new, ~100 edited |
| NNTail(+Aux_B) | box device, layer-cake skeleton | ~350 edited, ~100 new |
| Growth | structure | ~150 edited (rpow) |
| Stratify(+Aux_A) | `map_card_pi_eq_binomial`, `key1D`, `vol_slice` | ~350 edited, ~100 new |
| Binomial | `binW_*` | ~150 edited, Holder ~100 new |
| ACL | liminf/limsup core | ~200 (normal form + algebra) |
| Variance | `variance_le_sum_integral_sq_sub` | ~60 |
| AlmostSure, Main | sandwich, law transfer | ~160 |

Total about 2300 lines touched, 600-700 genuinely new. Order: Defs/TourGeom -> (CellSubadd, NNTail) in parallel -> Growth, Stratify -> Binomial -> ACL -> Variance -> AlmostSure -> Main. Freeze statements first: P1_d, G4_d, P2 (ii),(iii), P3 consequence, P4_d, ACL' normal form; the analysis layer (ACL', P4 given growth hypotheses, sandwich) can be done and tested with `d` abstract before any geometry.
Staged fallbacks: F1_d ACL' + algebra (small); F2_d P4_d with growth as hypotheses (medium); F3_d TourGeom port; F4_d full T1_d; F5_d T_d.

## 4. Pitfalls
- ℕ-division in exponents: write `((d:ℝ)-1)/d`, `(d:ℝ)^(-1)`; `d - 1` in `m^(d-1)` is fine as ℕ since d >= 2.
- `Fin d → ℝ` has the sup norm: never use `dist`; only `euclidDist` (as `Pt` today). `toE` bridge needed for the statement's honesty (FAITHFULNESS.md pattern).
- Exponent bookkeeping: the error exponent is alpha - theta (not 1/4); check d >= 2 inequalities `3/4 - 1/d <= alpha - theta` and `alpha - theta >= 0`. Use one `rpow` normal form; prove monotonicity/comparison lemmas once.
- m = 1: `Bin(n, 1)` degenerate (p = m^(-d) = 1); P4 is then trivial (n = kappa). `cellProb` clamps; keep the m = 1 case separate.
- The Holder step is the one place where M4's argument genuinely changes for d >= 3; do not try to salvage with N^alpha <= N.
- Coverage threshold is kappa (d kappa)^d, not 4 kappa^3.
- Constants: nothing depends on their size; do not optimise (lex index 2(2+sqrt d) vs snake 2(1+sqrt d); box vs ball).
- Variance grows for d >= 3: keep the hypothesis as `V * n^((d-2)/d)`, not `V`; summability of Borel-Cantelli depends on the exact cancellation `n^((d-2)/d - 2 alpha) = n^(-1)`.
- d = 1 is excluded (alpha = 0, theta-step fails); L_n -> 2 trivially.
- Euclidean norm used only through triangle inequality, scaling, and cell/box/ball geometry; nothing else.

## 5. Verdict
The M4 route generalises to all d >= 2 with no new idea: only exponents change, plus one Holder step (P4) and a d-dimensional cell index (G4). All key inequalities check numerically. Mathematically routine; Lean cost is the port of the 2D-specific carrier (`Pt`, coordinates, product measure), not the mathematics. Estimate 2300 lines touched / 700 new; one day of parallel agents covers the analysis layer and TourGeom port; full T_d realistically 2 days (Stratify and CellSubadd are the risk). Not claimed: value of beta_d, non-uniform densities, rates, d = 1.
