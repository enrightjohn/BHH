# R1: random Euclidean MST, `MST_n/sqrt n -> beta_MST` a.s. and in L^2 (paper proof + Lean plan)

Track M, item 3 of `ThesisNotes/projects/BHHLean/scout_F2_functionals.md`. Python checks: `docs/proofs/R1_checks/chk1..8.py` (`python3 -I`, numpy only).

**Verdict.** Mathematically sound, and SIMPLER than the scout thought: the deletion bound is `|MST(x) - MST(x_{-j})| <= 6 d_j` with `d_j` the plain nearest-neighbour distance (no cone-NN distance, no second neighbour as in Clark-Evans). The binomial step is also easier than for TSP (a global Lipschitz bound replaces monotonicity, no `kappa^{1/4}`). Medium difficulty; ~2.8-3.3k Lean lines, hard part `Delete.lean` (~450). Proof is exact for ties and duplicates.

## 1. Setting and statements

`S=[0,1]^2`, `X_0,X_1,...` iid uniform. `Pt = R x R`, Euclidean `|.|` = `euclidDist` (NOT the sup metric). `mstE x := mstWeight (fun i => toE (x i))` for `x : Fin n -> Pt` (existing def in `MST.lean`). `d(z;y) = nnDistTo z y`, `d_j(x) = nnDist x j = d(x_j; x_{-j})`, `n >= 2`. `M_n = mstE(X_0..X_{n-1})`, `a(n) = E M_n` (`a(0)=a(1)=0`).

* **T-main.** There is `beta` with `1/4 <= beta <= beta_TSP` (also `beta_TSP/2 <= beta`) such that `M_n/sqrt n -> beta` a.s. and `E (M_n/sqrt n - beta)^2 -> 0`. (Existence only; no value, as for BHH.)
* **L-merge.** `M(A ++ B) <= M(A) + M(B) + |A_i - B_k|`; so `M(x,z) <= M(x) + d(z;x)`.
* **L-deg.** If `T` is a minimum-weight connected graph on the points and `u != u'` are neighbours of `j` in `T`, then `|x_u - x_{u'}| >= max(|x_u-x_j|, |x_{u'}-x_j|)`. Hence the neighbours at positive distance number `<= 6` (angles `>= 60 deg`; Lean: `<= 8` by the existing 8-class lemma).
* **L-del (two-sided, all `x`, ties and duplicates allowed).** `n >= 2`, any `j`: `-d_j <= MST(x_{-j}) - MST(x) <= K d_j` with `K = 6` (Lean `K = 8`). So `|MST(x) - MST(x_{-j})| <= K d_j`.
* **L-cell.** `m >= 1`, any assignment `c : [n] -> m x m` cells, `|x_i - centre(c i)| <= sqrt2/(2m)`: `MST(x) <= sum_j MST(x^j) + (1+sqrt2) m`, `x^j = x|_{c^{-1} j}` (half the tour constant: no factor 2).
* **L-growth.** `|a(k+1) - a(k)| <= C_1/sqrt k` (`k >= 1`, `C_1 = 3K`); `|a(N) - a(kappa)| <= 2 sqrt2 C_1 |N-kappa|/sqrt kappa` for ALL `N >= 0`, `kappa >= 2`; `(c_0/2) sqrt n <= a(n) <= C_2 sqrt n`.
* **L-var.** `Var M_n <= K^2 * 8 * n/(n-1) <= 12 K^2` (`n >= 3`).

## 2. Proofs

### 2.0 Connected-graph form (replaces `IsTree` surgery)
For finite index type `iota` and `F : Finset (Sym2 iota)` call `F` *conn* if `SimpleGraph.fromEdgeSet F` is connected (vacuous for `iota` empty). Put `w(F) = sum_{e in F} |e|`, `M(x) = min_{F conn} w(F)`.
**M0.** `M = mstWeight` (for `iota = Fin n`, any `n`). `>=`: a conn `F` contains a spanning tree (`Connected.exists_isTree_le`) of weight `<= w(F)` (weights `>= 0`). `<=`: trees are connected. Consequence: every surgery below only needs "the new edge set is conn" and a weight estimate; no tree property is ever used. Minimisers exist (finitely many `F`).

### 2.1 Merge and insertion (a)
`F_A, F_B` minimisers on `A, B`; `F_A u F_B u {s(i,k)}` is conn on `A ++ B`. Weight `M(A)+M(B)+|A_i-B_k|`. `M` of a singleton is `0`; take `B = {z}`, `k` = nearest point.

### 2.2 Degree lemma L-deg
`T` minimiser, `j`, `N = {u != j : s(j,u) in T}`, `a_u = |x_u-x_j|`. For `u != u' in N` with `a_{u'} >= a_u`: `T' = T \ {s(j,u')} u {s(u,u')}` is conn (the removed edge is replaced by the path `j-u-u'`), `w(T') <= w(T) - a_{u'} + |x_u-x_{u'}|` (`<=` also if `s(u,u')` was already in `T`). Minimality gives `a_{u'} <= |x_u-x_{u'}|`.
Angle: `p = x_u-x_j`, `q = x_{u'}-x_j`, `|p| <= |q| <= |p-q|` gives `2<p,q> <= |p|^2 <= |p||q|`: angle `>= 60 deg`. Two nonzero vectors in one 60-degree half-open sector satisfy `<p,q> > |p||q|/2`, so at most 6 neighbours with `a_u > 0`. Lean: `cone_same_class` (8 classes, strict `|p||q| < 2<p,q>`) gives `<= 8`. NOTE `coneSet` of `Cone.lean` is NOT the neighbour set (its extra condition is over all `m`); reuse `cone_same_class` and the final `card_le_card_of_injOn`, not `cone_pair`/`cone_card_le`.

### 2.3 Deletion L-del
Lower bound: `MST(x) <= MST(x_{-j}) + d_j` is 2.1. Upper bound: `T` minimiser for `x`, `N` its neighbours of `j`, `m_0` a nearest neighbour of `x_j` in `x_{-j}` (`a_{m0} = d := d_j`; `m_0` need not be in `N`). Put
`F' = {e in T : j notin e} u {s(u, m_0) : u in N \ {m_0}}` on `iota \ {j}`.
* *Conn.* `v != j`: a simple `T`-path `v ~> j` ends with a neighbour `u in N` and avoids `j` before it, so `v ~> u` in `T - j`; and `u = m_0` or `s(u,m_0) in F'`.
* *Weight.* `w(T) = w(T-j) + sum_{u in N} a_u`; `|x_u - x_{m0}| <= a_u + d`. So `w(F') <= w(T) + |N \ {m_0}| d`.
* *Count.* `d = 0`: bound is `w(T)`. `d > 0`: all `a_u >= d > 0`, so `|N| <= 6` by L-deg. Hence `MST(x_{-j}) <= w(F') <= MST(x) + 6 d`.
No case analysis on `T`'s shape, no cut property, no need that `m_0` is the closest TREE neighbour. (Sharper `(|N|-2) d` with the closest tree neighbour as hub is true but needs the cut property; not worth it. Empirically `sup (MST(x_{-j})-MST(x))/d_j ~ 0.92` and `sup (MST(x)-MST(x_{-j}))/d_j = 1`, hill-climbed; only `6` is proved.)
**Not monotone:** equilateral triangle side 1 has `MST = 2`, adding its centre gives `sqrt3`.

### 2.4 Variance (L-var)
Comparison-form Efron-Stein (`variance_le_sum_integral_sq_sub`), `g_j(x) = mstE(x o succAbove j)` (free of `x_j`, bounded by `n sqrt2` since `MST <= OPT <= n sqrt2`). `Var <= sum_j E (M - g_j)^2 <= K^2 sum_j E d_j^2 = K^2 n E_{nnLaw(n-1)} d^2 <= K^2 * 8 n/(n-1)` (`integral_nnDist_eq`, P1 `integral_nnDistTo_sq_le`). Shape: copy of `ClarkEvans/Var.lean` with `nn2To -> nnDistTo`, `K` in place of 7; no `L3`/halves argument needed.

### 2.5 Cell inequality (b)
Order the nonempty cells by `snakeIdx`; induct (as `cells_induction`) adding the cell with the largest index, merging by L-merge with representatives `i_1` (previous top cell) and `i_2`: `|x_{i1} - x_{i2}| <= |c_b - c_a| + sqrt2/m <= (s_a - s_b)/m + sqrt2/m` (`cellCentre_dist_le`). Telescoping: `sum links <= s_b/m + r sqrt2/m <= m + sqrt2 m` (`s_b <= m^2`, `r <= m^2`). Empty cells contribute `0`. Constant `1+sqrt2`.

### 2.6 Stratified identity and growth (c)
**Stratification** (P3 verbatim, only the functional changes): `X_i = (J_i + Z_i)/m`, scaling+translation `M((J+z)/m) = M(z)/m`, marginal of one cell is `Bin(n, m^{-2})`: `sum_j E M(x^j) = m E a(N)`. With 2.5: `a(n) <= m E a(N) + (1+sqrt2) m`.
**Increments.** `|a(k+1) - a(k)| <= E|M(x) - M(x o castSucc)| <= K E d_k <= 3K/sqrt k` (L-del with `j = last`, `unitSquarePi_map_comp`, `integral_nnDist_eq`, `integral_nnDistTo_le`).
**Global Lipschitz (replaces P2(i) monotone and P2(ii)).** `kappa >= 2`. `N >= kappa`: `|a(N)-a(kappa)| <= sum_{i=kappa}^{N-1} C_1/sqrt i <= C_1 (N-kappa)/sqrt kappa`. `1 <= N < kappa`: `1/sqrt i <= 2(sqrt i - sqrt(i-1))` telescopes, `sum_{i=N}^{kappa-1} 1/sqrt i <= 2(sqrt(kappa-1) - sqrt(N-1)) <= 2(kappa-N)/sqrt(kappa-1) <= 2 sqrt2 (kappa-N)/sqrt kappa`. `N = 0`: `a(0) = a(1)`. So `|a(N)-a(kappa)| <= C_L |N-kappa|/sqrt kappa`, `C_L = 2 sqrt2 C_1`.
**Binomial (replaces P4a).** `N ~ Bin(n, m^{-2})`, `(kappa-1) m^2 < n <= kappa m^2`: `mu = EN in (kappa-1, kappa]`, `Var N <= mu <= kappa`. `|y| <= (sqrt kappa + y^2/sqrt kappa)/2` and `E(N-kappa)^2 = Var N + (mu-kappa)^2 <= kappa + 1` give `E|N-kappa| <= sqrt kappa + 1/2`, so `E a(N) <= a(kappa) + 2 C_L`, and
`a(n) <= m a(kappa) + (2C_L + 1 + sqrt2) m <= m a(kappa) + C_3 m kappa^{1/4}` (as `kappa^{1/4} >= 1`): exactly the `hcell` of `tendsto_of_cell_ineq`. No bad event, no Chebyshev, no "`a(N) <= C_2 sqrt N` on the tail". The scout's "+150 two-sided version of P4" is a rewrite, ~120 lines.

### 2.7 ACL and positivity (e)
`hup`: `a(n) <= E OPT_n <= C_2 sqrt n` (`mstWeight_le_tourLength`, `expectedTourLength_le_sqrt`). `hlow`: `MST >= OPT/2` (`euclidTourLength_le_two_mul_mstWeight`) so `a(n) >= (1/2) expectedTourLength n >= (c_0/2) sqrt n`, `n >= 2` (`expectedTourLength_ge`). `tendsto_of_cell_ineq` (with `c_0/2`) gives `beta in [c_0/2, C_2]`, `a(n)/sqrt n -> beta`.
Better, optional (+~80 lines, uses the proved Clark-Evans constant): `MST >= N/2` with `N = sum_i d_i` (each vertex has an incident tree edge `>= d_i`, each edge serves `<= 2` vertices; checked, min ratio `MST/N = 0.5`), so `beta >= 1/4`. Also `beta_TSP/2 <= beta <= beta_TSP` from `MST <= OPT <= 2 MST` a.s. along one sequence and `bhh_existence`.

### 2.8 Almost sure and L^2 (d)
Exactly Clark-Evans 2.5 with `D^l = d(X_l; X_{<l})` in place of the second-neighbour distance.
1. Chebyshev along `k^2`: `P(|M_{k^2} - a(k^2)| >= eps k) <= V/(eps k)^2`, summable; Borel-Cantelli (`ae_tendsto_div_k_sq_of_variance`); with `a(k^2)/k -> beta`.
2. Increments: L-del on `(X_0..X_l)`, `j = l`: `|M_{l+1} - M_l| <= K D^l`; `(X_l; X_{<l}) ~ nnLaw l` (`map_second_eq`), so `E (D^l)^2 <= 8/l` directly by P1.
3. Blocks: `W_k = sum_{l in [k^2,(k+1)^2)} D^l`, Cauchy-Schwarz `E W_k^2 <= (2k+1) sum 8/l <= 72`; `P(K W_k >= eps k) <= 72K^2/(eps k)^2` summable, so `W_k/k -> 0` a.s. (`ae_tendsto_block_sum_div`, `C = 8`).
4. `tendsto_div_sqrt_of_quasi_monotone` with `w_l = K D^l`.
5. `L^2`: `E(M_n/sqrt n - beta)^2 <= 2V/n + 2(a(n)/sqrt n - beta)^2 -> 0`.

## 3. Corrections to the scout
1. "`MST(x) <= MST(x,z) + sum_{u~z}|zu|`, `sum <= 6 * (max cone-NN distance)`" is replaced by `(|N|) d_j` with the plain NN distance (hub = nearest point). So no cone-NN tail (+300 saved), and the Clark-Evans second-neighbour correction does not arise: the MST drop is local to the NN distance because ONE tree is repaired, not many NN-terms.
2. "P4 needs a two-sided version for `N < kappa` (+150)": a single global Lipschitz bound handles both sides and removes the `kappa^{1/4}` loss.
3. "Cone lemma with tree edge exchange in `IsTree` (400-600)": exchange is done on connected edge sets (M0), no `IsTree` API. Effort moves to the reindex/`Sym2` plumbing.

## 4. Numerical checks (all pass; `R1_checks/`)
| Check | Result |
|---|---|
| L-merge `M(x) <= M(x_{-j}) + d_j` (chk1; unif, grid ties, duplicates, hex patches, clusters, star of 5-8 points; 9000 cases) | 0 violations |
| L-del `M(x_{-j}) <= M(x) + 6 d_j` (and even `+ 4 d_j`) | 0 violations; sup ratio 0.59 random, 0.92 hill-climbed (chk2); reverse sup 1.0 |
| L-deg on Kruskal MSTs with RANDOM tie-breaking: pairwise `|x_u-x_{u'}| >= max(a_u,a_{u'})`, `#{a_u>0} <= 6` | 0 violations (max 5 seen; hexagon+centre star is a valid MST of degree 6) |
| Explicit hub graph `F'` connected, `w(F') <= w(T) + |N\m_0| d`, `w(F') >= MST(x_{-j})` (chk7) | 0 violations / 3000 |
| L-cell with arbitrary assignments, sparse/few cells, `m <= 5` (chk3) | max `(M - sum)/m = 0.92 <= 2.41`; link sum `/m <= 1.6` |
| Increments along 30 paths of 400 points: `|M_{l+1}-M_l| <= 6 d` (chk4) | 0 violations, max ratio 1.0 |
| `1/sqrt` sum chain `<= 2(kappa-N)/sqrt(kappa-1) <= 2 sqrt2 (kappa-N)/sqrt kappa`; `E|N-kappa| <= sqrt kappa + 1/2` over `m <= 8, kappa < 40` (chk5) | 0 violations (max ratio 0.73) |
| `a(n)` vs `m E a(N) + (1+sqrt2) m` for (n,m) = (200,3),(320,4),(100,2),(81,3) (chk6) | holds (9.46 vs 9.58+..; 6.09 vs 5.76+..); `|a(N)-a(kappa)| sqrt kappa/|N-kappa| <= 0.76` (N,kappa<=80) |
| `MST >= N/2`, `MST <= OPT <= 2 MST` brute force n<=7 (chk8) | 0 violations |
| `(n-1) E d^2 = 0.33` (bound 8); `Var M_n` = 0.085, 0.053, 0.041, 0.044, 0.039 for n = 10..1280; `a(n)/sqrt n` = 0.66-0.69 (boundary bias; between `beta_TSP/2` and `beta_TSP ~ 0.7124`) | consistent |

## 5. Lean plan (new folder `BHHLean/RandMST/`; one import line `BHHLean.RandMST.Main` appended to `BHHLean.lean`)
Index types: all functionals on a `Fintype iota` (as `euclidTourLengthOn`), because cells are subtypes.

| File | Content | Reuse | Lines |
|---|---|---|---|
| `Defs.lean` | `Conn F`, `mstOn x := ⨅ F : {F // Conn F}, ∑ e ∈ F, edgeLen x e` (edge length via `Sym2.lift` of `euclidDist`); M0 bridge `mstOn (x : Fin n -> Pt) = mstWeight (toE ∘ x)`; nonneg; `<= tour <= n sqrt2`; `mstOn (x ∘ e) = mstOn x` for `e : kappa ≃ iota` (map edges by `Sym2.map`); smul/translate; measurability (finite `iInf` of finite sums of continuous); `mstE` on `Fin n` | `MST.lean` (`mstWeight_le_tourLength`, `euclidTourLength_le_two_mul_mstWeight`, `exists_isTree_le`), `Measurable.iInf`, `euclidDist_smul/add_right` | 300 |
| `Link.lean` | L-merge for `Sum.elim`, singleton `= 0`, insertion | `Defs` | 150 |
| `Cone.lean` | `card_le_eight_of_pair`: finset `N`, `a_u>0`, pairwise `2<p,q> <= |p||q|` => `|N| <= 8` | `cone_same_class`, `coneClass` (import `ClarkEvans.Cone`) | 80 |
| `Delete.lean` | L-deg (exchange on edge sets), `F'` construction on `Fin (m+1)` with `succAbove`, L-del two-sided `|mstE x - mstE (x ∘ succAbove j)| <= 8 nnDist x j` | `nnDist`, `exists_nnDistTo_eq`, `Cone` | 400-500 (HARD) |
| `Var.lean` | `memLp`, `variance_mst_le` | `variance_le_sum_integral_sq_sub`, `integral_nnDist_eq`, `integral_nnDistTo_sq_le`; copy of `ClarkEvans/Var.lean` | 100 |
| `Cells.lean` | L-cell by induction on cells | `snakeIdx`, `cellCentre_dist_le`, `insertCellEquiv`, copy shape of `cells_induction` | 250 |
| `Strat.lean` | P3 for `mstOn` (`integral_stratum_marginal`, `measurable_stratumTour`, `integrable_stratumTour`, `stratified_identity`, consequence) | copy-modify `Stratify.lean` (functional rename; uses `cellMap_pi_map`, `cellMap_map`, `binomial`, `cellProb`, public helpers import as-is) | 400-450 |
| `Growth.lean` | `a n`, nonneg, `a 0 = a 1 = 0`, bounds via tours, increments, global Lipschitz | `expectedTourLength_ge/_le_sqrt`, `unitSquarePi_map_comp`, `integral_nnDistTo_le` | 250 |
| `Binom.lean` | `E a(N) <= a(kappa) + 2 C_L`; `hcell` for ACL | weights part of `integral_binomial_le_of_growth` (`binW_*`, `map_card_pi_eq_binomial`) | 200 |
| `AS.lean` | a.s. and `L^2` glue | `ae_tendsto_div_k_sq_of_variance`, `ae_tendsto_block_sum_div`, `map_second_eq`, `tendsto_div_sqrt_of_quasi_monotone`, `map_firstN_eq` (all import as-is; only the glue is new) | 200 |
| `Main.lean` | `IsRandMSTConstant`, `..L2`, `randMST`, `beta` bounds, `beta_TSP/2 <= beta <= beta_TSP` | `tendsto_of_cell_ineq`, `bhh_existence` | 120 |
Total ~2.5-2.9k (+80 optional `MST >= N/2`). `Delete`, `Strat`, `Defs` are 60% of it. If the owner prefers an abstract `Functional` interface (scout item 1), `Strat`, `Cells`, `Binom`, `AS` are the parametrised part (~1k of the above).

## 6. Pitfalls
1. State `K d_j` with the PLAIN NN distance. Do not import the Clark-Evans second-neighbour correction; it is not needed here (and `nn2To` is junk for `k <= 1`).
2. Deletion needs `x_{-j}` nonempty (`m >= 1` in `Fin (m+1)`); `nnDistTo` over `Fin 0` is `0`. Singleton `MST = 0`, the lemma is then trivial.
3. The degree bound holds only for neighbours at positive distance. With duplicates `|N|` is unbounded, but then `d = 0` and `|N| d = 0`; split on `d = 0` BEFORE counting. Do not assume injectivity.
4. The pairwise inequality needs `T` to be a MINIMISER (of connected edge sets); a minimiser may contain loops `s(a,a)` or zero edges; harmless (weight 0) but `fromEdgeSet` drops loops, so use `Finset (Sym2 iota)` and compare through `edgeFinset ⊆ F`.
5. `mstWeight` is for a `PseudoMetricSpace`; `Pt = R x R` has the sup metric. Always `toE`. Define `mstOn` with `euclidDist` and bridge once (M0).
6. `mstOn` on `iota` empty: the infimum is over the single `F = ∅`, value `0` (matches `mstWeight` of `Fin 0`, whose index set of trees is empty so `iInf = 0`). Check this edge case in M0.
7. L-cell: empty cells give weight 0; connectedness of the union still needs one link per consecutive NONEMPTY cell, as in the tour proof.
8. `E|N-kappa|` needs `kappa >= 2` only for the Lipschitz constant (`sqrt(kappa-1)`); do not pass `kappa = 1`.
9. Efron-Stein `g_j` must be `MemLp 2` and satisfy `g_j (update x j b) = g_j x`; `mstE <= n sqrt2` a.e. gives it.
10. Sandwich blocks start at `k^2 >= 4`; steps `l >= 2` (`tendsto_div_sqrt_of_quasi_monotone` hypothesis).
11. The limit is an existence statement. `1/4 <= beta` needs the optional `MST >= N/2`; without it `c_0/2 = 1/(4 sqrt(2 pi)) ~ 0.0997`.
