# D2: BHH for a nonuniform density (paper proof + Lean plan)

Target: mu << Lebesgue, mu(S)=1, S = unit square, density f. Then L_n/sqrt n -> beta * int_S sqrt f a.s. and in L^2, with the SAME beta as `bhh_existence`.
Route: Poisson-free, no boundary functional, no Euler tours. Ingredients: (i) packing variance bound (law-free), (ii) sqrt-Lipschitz in total variation (coupling), (iii) step densities via weighted stratification, (iv) path-closing lemma PS + separated-cluster superadditivity SA (replaces the false reverse cell inequality), (v) L^1 grid approximation. Self-derived (not compared line by line with Steele/Karp/Yukich); PS, SA, TV are new and need a critic pass. Not claimed: singular part of mu (limit is beta * int sqrt f_ac; needs a null-set covering lemma, about +1 day), other dimensions.

## 0. Notation (Lean names as in the repo; points are `Pt = R x R` with `euclidDist`)
L = `euclidTourLength`; L_on = `euclidTourLengthOn` (any Fintype index); a(n) = `expectedTourLength n`, `hbeta : a(n)/sqrt n -> beta`.
`lawTour mu n := integral L d(Measure.pi fun _ : Fin n => mu)`. `dens f := (volume.restrict S).withDensity (ofReal o f)`.
`IsDens f`: measurable, f >= 0, integrable on S, int_S f = 1. TV(f,g) := (1/2) int_S |f-g|.
Grid: m >= 1, cells Q_j (j in Fin m x Fin m), `cellMap m (J,z) = (J+z)/m`. For a weight vector w (sum 1): `stepMeasure m w := ((cellLaw w).prod unitSquareMeasure).map (cellMap m)`, density m^2 w_j on Q_j. Grid average: `stepDens m f` = density of `stepMeasure m (j |-> int_{Q_j} f)`. S_m := (1/m) sum_j sqrt(w_j) = int sqrt(stepDens m f).

## 1. Statements

**D (main).** `hbeta`, `IsDens f`. Then lawTour(dens f) n / sqrt n -> beta * int_S sqrt f, and for every iid X_i with law dens f, L(X_<n)/sqrt n -> same limit a.s. and in L^2.

Intermediate theorems (each new, each standalone):
- **D-Var.** Any probability law mu on S, n >= 2: Var_{mu^n} L <= 32. (No density, no E d^2 <= C/n.)
- **D-TV.** IsDens f, g: |lawTour(dens f) n - lawTour(dens g) n| <= 4 sqrt(n TV(f,g)) + 7.
- **D-step.** For every weight vector w: lawTour(stepMeasure m w) n / sqrt n -> beta * S_m. (upper half = D-step^+, lower half = D-step^-)
- **D-PS (path closing).** Runs R_1..R_r (r >= 1, nonempty lists of points, all in a closed square of side s). Then some ordering l of all their points has cc l <= sum_i pc R_i + sqrt2 * s * (3 sqrt r + 1).
- **D-SA (separated superadditivity).** y : iota -> Pt, labels c : iota -> kappa (M = card kappa), each class inside a square of side s >= 0, points of different classes at distance >= gamma > 0. Then
  sum_k L_on(y|_{c=k}) <= L_on(y) + 9 s^2 M/(2 gamma) + sqrt2 * s * M.
  (A boundary effect independent of the number of points.)
- **D-grid.** IsDens f: int_S |f - stepDens m f| -> 0.
- **D-up (day-1 corollary).** limsup lawTour(dens f) n/sqrt n <= beta int sqrt f, and a.s. limsup L_n/sqrt n <= beta int sqrt f.

## 2. Proofs

### 2.1 Variance: the worry is unfounded (D-Var)
G7 packing: x_1..x_n in S (n >= 2), r_i = min_{j != i} |x_i-x_j|. Boxes B_i = {z : |z-x_i|_inf < r_i/(2 sqrt2)} are pairwise disjoint (|x_i-x_j|_inf < (r_i+r_j)/(2sqrt2) <= max(r_i,r_j)/sqrt2 <= |x_i-x_j|_2/sqrt2 <= |x_i-x_j|_inf, contradiction), have area r_i^2/2, and lie in [-1/2,3/2]^2 (area 4). So sum_i r_i^2 <= 8 DETERMINISTICALLY.
Efron-Stein (comparison form, already `variance_le_sum_integral_sq_sub`, valid for any mu) with g_i = L(x_{-i}): 0 <= L - g_i <= 2 r_i (G1, G2). Hence Var L_n <= 4 E sum_i r_i^2 <= 32 for every law on S. (Tail/covering bounds give only E d^2 <= C log n / n for general mu; packing avoids that and also exchangeability.) Near zero-density regions nothing degrades: those points are simply rarely sampled.

### 2.2 TV coupling (D-TV)
f,g densities, w = min(f,g), s = TV(f,g) = 1 - int_S w. If s = 0 then mu = nu. Else kappa := diag_*(w) + s^-1 (f-w) (x) (g-w) on Pt x Pt (densities wrt vol|S). Marginals: w + (f-w) = f, w + (g-w) = g (each residual has mass s). kappa(x != y) <= s. Take (X_i,Y_i) iid kappa, D = {i : X_i != Y_i}, |D| has mean <= ns.
Pointwise (points in S): L(Y|_{D^c}) <= L(Y) (G1), X|_{D^c} = Y|_{D^c}, G3 and the strip bound: L(X) <= L(X|_{D^c}) + L(X|_D) + 2 sqrt2 <= L(Y) + 4 sqrt|D| + 4 + 2 sqrt2. Use sqrt D <= (D/t + t)/2 with t = sqrt(ns) (no Jensen needed): E 4 sqrt|D| <= 4 sqrt(ns). Swap roles. QED.
Consequence: |g_mu(n) - g_nu(n)| <= 4 sqrt(TV) + 7/sqrt n, g = a/sqrt n.

### 2.3 Step densities, upper half (D-step^+)
nu = stepMeasure m w, X_i = cellMap(J_i,Z_i), J_i iid w, Z_i iid U, indep. Exactly as P3 (existing `stratified_identity`, `expectedTourLength_le_stratified`) with cellUniform replaced by cellLaw w: N_j = #{J_i=j} ~ Bin(n,w_j), and G4 (`euclidTourLength_cells_le`, arbitrary assignment c = J):
 (S1) sum_j E L(x^j) = (1/m) sum_j E a(N_j);   (S2) a_nu(n) <= (1/m) sum_j E a(N_j) + C' m.
Given eps pick N_0 with a(N) <= (beta+eps) sqrt N for N >= N_0; a(N) <= C_2 sqrt N otherwise. So a(N) <= (beta+eps) sqrt N + C_2 sqrt N_0 for all N. With sqrt N <= (N/t+t)/2, t = sqrt(n w_j): E sqrt N_j <= sqrt(n w_j). Hence
 a_nu(n) <= (beta+eps) sqrt n * S_m + m C_2 sqrt N_0 + C' m, so limsup g_nu <= beta S_m (eps -> 0). Cells with w_j = 0 contribute 0.

### 2.4 Upper bound for general f (D-up)
w_j = int_{Q_j} f, f_m = stepDens m f. D-TV: limsup g_f <= beta S_m + 4 sqrt(TV(f,f_m)). Also |sqrt f - sqrt f_m| <= sqrt|f-f_m| and int sqrt h <= sqrt(int h) on S give S_m <= int sqrt f + sqrt(2 TV). D-grid sends TV -> 0. So limsup g_f <= beta int sqrt f. A.s. version: 2.6.
D-grid: continuous compactly supported g with ||f-g||_1 <= eps (`Integrable.exists_hasCompactSupport_integral_sub_le`); averaging is an L^1 contraction (||f_m-g_m||_1 <= ||f-g||_1) and ||g_m-g||_inf <= omega_g(sqrt2/m) by uniform continuity.

### 2.5 Lower bound (the replacement for the false reverse cell inequality)
M3 notes: sum_c L(p|_c) <= L(p) + C m is false (a tour may cross cell boundaries many times). Replacement: delete points near cell boundaries (monotone G1), then cores of different cells are gamma-separated, and PS+SA give superadditivity with error O(1).

**PS proof (greedy pigeonhole).** Each run has 2 slots (first, last point; a singleton run has two slots at one point). With k >= 2 runs let g = floor sqrt(k-1), so 2k > 2 g^2. Cut the square into g x g subsquares of side s/g. Some subsquare holds >= 3 slots; a run owns <= 2, so two slots p,q belong to different runs and |pq| <= sqrt2 s/g. Reverse runs if needed and concatenate through p,q: new run, pc adds |pq|, k decreases by 1. Total connectors <= sqrt2 s * sum_{u=1}^{r-1} 1/floor sqrt u <= 3 sqrt2 s sqrt r (floor sqrt u = t for 2t+1 values of u, each contributing <= 3). One run remains: close it, cost <= sqrt2 s. (`cc l = pc l + closing edge`.)

**SA proof.** WLOG M_present >= 2 classes (else equality). Let T be an optimal cyclic tour of y; rotate so the wrap edge changes class. Cut T at the K class-change edges: K blocks (runs), r_k blocks of class k, sum_k r_k = K. Every change edge has length >= gamma, so sum_k pc(runs of class k) <= L(y) - gamma K. PS per class, Cauchy-Schwarz sum_k sqrt r_k <= sqrt(M K):
 sum_k L(y|_k) <= L(y) - gamma K + 3 sqrt2 s sqrt(M K) + sqrt2 s M <= L(y) + 9 s^2 M/(2 gamma) + sqrt2 s M
(max over K of a sqrt K - gamma K is a^2/(4 gamma), a = 3 sqrt2 s sqrt M).

**D-step^-.** nu = stepMeasure m w, x_i = (J_i+Z_i)/m, eta in (0,1/2). Core: Z_i in [eta,1-eta]^2; ring R = number of non-core points (R depends on Z only, E R = n(1-(1-2 eta)^2) <= 4 eta n). Classes = cells, s = 1/m, M = m^2, gamma = 2 eta/m (adjacent-cell cores differ by >= 2 eta/m in some coordinate). Let V_j = core of cell j.
 sum_j L(x^j) <= sum_j L(V_j) + (4/m) sum_j sqrt R_j + 7m          (G3 + strip bound scaled to a cell)
              <= L(x_core) + 9m/(4 eta) + sqrt2 m + 4 sqrt R + 7m   (SA; Cauchy-Schwarz over m^2 cells)
              <= L(x) + 4 sqrt R + C m/eta                         (G1).
Take expectations: E sum_j L(x^j) = (1/m) sum_j E a(N_j) (S1), E sqrt R <= sqrt(4 eta n). So a_nu(n) >= (1/m) sum_j E a(N_j) - 8 sqrt(eta n) - C m/eta.
Lower side of the binomial: sqrt N >= sqrt mu - |N-mu|/sqrt mu, E|N-mu| <= sqrt Var <= sqrt mu (existing second-moment sums `binW_*`), so E sqrt N_j >= sqrt(n w_j) - 1 and a(N) >= (beta-eps) sqrt N - beta sqrt N_0 (for 0 < eps <= beta; Lean: `expectedTourLength_ge_affine_sqrt`, true for all eps > 0 with B = |beta-eps| sqrt N_0). Divide by sqrt n: liminf g_nu >= (beta-eps) S_m - 8 sqrt eta. Let eps, eta -> 0: liminf g_nu >= beta S_m.
General f: reverse the roles in 2.4 (D-TV lower direction, S_m >= int sqrt f - sqrt(2 TV)).

### 2.6 Almost sure and L^2
(Already done in `AlmostSureGen`: `ae_tendsto_of_expectation_limit_gen`, `tendsto_L2_of_expectation_limit_gen`.)
D-Var + Chebyshev along n = k^2 (summable 32/(eps k)^2) + Borel-Cantelli + pathwise monotone sandwich: identical to `ae_tendsto_div_k_sq`, `tendsto_div_sqrt_of_monotone_sq`, `tendsto_L2_of_expectation_limit`, with unitSquareMeasure replaced by mu and V = 32. Needs MemLp of L under mu^n (bounded a.e. since mu(S^c) = 0) and the law transfer `map_firstN_eq` for mu.

## 3. Lean plan (new files; no existing file edited)

| File | Frozen candidate | Mathlib / reuse | Size |
|---|---|---|---|
| `DensDefs` | `lawTour`, `dens`, `IsDens`, `lawTour unitSquareMeasure n = expectedTourLength n` | `withDensity` | 80 |
| `Packing` | `sum_nnDist_sq_le {k} (hk : 1 ≤ k) (x : Fin (k+1) → Pt) (hx : ∀ i, x i ∈ unitSquare) : ∑ i, nnDist x i ^ 2 ≤ 8` | `measure_biUnion_finset`, `Real.volume_Ioo`, `Measure.prod_prod`; sup-vs-Euclid conversion by hand (Pt has sup metric) | 200 |
| `VarianceGen` | `variance_euclidTourLength_le_gen (μ) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n} (hn : 2 ≤ n) : variance (fun x : Fin n → Pt => euclidTourLength x) (Measure.pi fun _ => μ) ≤ 32` | `variance_le_sum_integral_sq_sub`, `euclidTourLength_succAbove_le`, `euclidTourLength_le_succAbove_add`, `measurable_nnDistTo` | 150 |
| `AlmostSureGen` | `ae_tendsto_of_expectation_limit_gen`, `tendsto_L2_of_expectation_limit_gen` (hyp: `hμ`, `Tendsto (fun n => lawTour μ n / √n) atTop (𝓝 c)`) | copy of AlmostSure with μ | 250 |
| `TVCoupling` | `abs_lawTour_sub_le` (§1, D-TV) | `Measure.map_fst_prod`, `Measure.pi_map_pi`, `euclidTourLengthOn_sum_le`, `euclidTourLength_unitSquare_le` | 400 |
| `StratifyW` | `cellLaw w`, `stepMeasure_eq_dens` (density m^2 w_j on Q_j, via `vol_slice`), `stratified_identity_w`, `lawTour_step_le_stratified` (S1, S2) | existing `Stratify`, `map_card_pi_eq_binomial` with `binomial n (w j)` | 350 |
| `StepUpper` | `limsup_step_le : limsup (lawTour (stepMeasure m w) n / √n) ≤ β * ((1/m) * ∑ j, √(w j))` | `Binomial` sums, AM-GM trick | 300 |
| `GridApprox` | `tendsto_L1_stepDens` (D-grid); `sqrt_int_stepDens_le` | `Integrable.exists_hasCompactSupport_integral_sub_le`, uniform continuity | 300 |
| `UpperDensity` | `limsup_density_le`, `ae_limsup_density_le` (D-up) | above | 250 |
| `PathClosing` | `exists_closing (a : Pt) (s : ℝ) (runs : List (List Pt)) (hne : runs ≠ []) (hR : ∀ R ∈ runs, R ≠ []) (hbox : ∀ R ∈ runs, ∀ p ∈ R, p ∈ Icc a.1 (a.1+s) ×ˢ Icc a.2 (a.2+s)) : ∃ l, l.Perm runs.flatten ∧ cc l ≤ (runs.map pc).sum + √2*s*(3*√runs.length+1)` | `pc`, `cc`, `cc_merge`, `tour_le_of_perm` (TourGeomAux_a); `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` | 450 |
| `SeparatedSuper` | `sum_tour_le_tour_add_of_separated` (D-SA) | `exists_perm_cc_eq`, `List.rotate`, `List.splitBy`-style blocks, `Finset.sum_sqrt_le`-type Cauchy-Schwarz | 550 |
| `StepLower` | `liminf_step_ge`, rings via `Z` marginal | `Stratify`, binomial second moment | 450 |
| `Density` | `bhh_density` (§1 D), `sqrt_int_*` | all | 250 |

Total about 4000 lines (day-1 block 2200, day-2 block 1800).

## 4. Pitfalls
- Keep `Pt` with `euclidDist`; the packing proof is the only place the sup metric helps, convert explicitly.
- Define `stepMeasure` as the `cellMap` pushforward (reuse P3a machinery), prove its density once; do not define cells via `floor`. Boundaries are null because mu << vol.
- `binomial n p` needs `p : unitInterval`; w_j = 0 and w_j = 1 must be allowed.
- Avoid Jensen/Cauchy-Schwarz lemmas: the AM-GM form `sqrt x <= (x/t + t)/2` is linear and expectations pass through.
- TV coupling: s = 0 case, residual product has mass s^2 (rescale), measurability of min(f,g), `Measure.pi` of a measure on `Pt x Pt` and its two coordinate maps.
- SA bookkeeping is the risky part: rotate so the wrap edge is a change edge; one-class case; empty/singleton classes; duplicated points; blocks of a cyclic list. Alternative formulation if blocks are painful: state PS with a cut set (path l and cut positions C: L <= sum of uncut edges + sqrt2 s(3 sqrt(|C|+1)+1)) and apply it to the class-filtered rotated tour.
- Ring is defined through Z (independent of J), not through x; keep (J,Z) coupling as in P3.
- State D with `hbeta` (not an existential) so beta is the `bhh_existence` constant; do not use NNTail for general mu (uniform-only).
- The classical statement is for the a.c. part; do not claim it for singular mu.
- Constants 4, 7, 32, 9/(2 gamma) are self-derived: critic should re-derive PS (slot counting) and SA (K accounting) and brute-force SA on small clustered instances (n <= 9, exact tours) before the prover starts.

## 5. Verdict
- Upper half is light: the false reverse inequality is not needed at all (D-TV makes limsup monotone in TV distance, and step densities reuse P3/G4). Variance is easier than uniform (packing), contrary to the worry.
- First batch: D-Var, AlmostSureGen, D-TV, StratifyW, D-step^+, D-grid, D-up. Result: a.s. limsup L_n/sqrt n <= beta int sqrt f, new in Lean. Risk moderate (TV coupling construction, StratifyW refactor, D-grid). About 2200 lines.
- Second batch (plausible, not certain): D-PS, D-SA, D-step^-, final assembly. About 1800 lines. D-PS is clean (lists, pigeonhole); D-SA bookkeeping is the one real risk. If it fails, fallback with no loss of the upper theorem: nearest-neighbour lower bound liminf >= (1/(2 sqrt(2 pi))) int sqrt f needs Lebesgue differentiation + Fatou (about 600 lines), non-sharp.
- Total: 2 work sessions for the full a.c. theorem, 3 if D-SA is harder than expected. Poissonisation avoided throughout.
- Cleanest intermediate theorems, each new: D-Var (law-free Var L_n <= 32), D-TV (sqrt-TV Lipschitz), D-PS, D-SA, D-step, D-up.
