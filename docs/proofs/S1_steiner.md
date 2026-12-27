# S1: Steiner tree length, `S_n/sqrt n -> beta_S` a.s. and in L^2 (paper proof + Lean plan)

Track S, item 1 of `ThesisNotes/projects/BHHLean/scout_F2_functionals.md`. Numerics: `docs/proofs/S1_check.py` (`python3 -I`, numpy only, ~1 min).

**Verdict.** Everything is a thin variant of the proved TSP route; no new analysis or probability. All heavy lemmas (ACL, binomial inequality, Efron-Stein, NN tail, coupling, Chebyshev/Borel-Cantelli, monotone sandwich, snake geometry) are already functional-agnostic and are imported unchanged. New: a tree-gluing lemma for MST, the Steiner definition with its 7 elementary properties, and ~600 lines of copy-modified glue. Estimate ~1.4k Lean lines (1.2-1.8k), risk low; the only fiddly part is graph/index plumbing (Fintype-indexed MST, reindexing).

Corrections to the scout: (1) the lower bound is `S >= OPT/2` (not `OPT/4`), see L5. (2) The variance step is `0 <= S(x)-S(x_{-j}) <= d_j` (constant 1, not 2); the cell constant is `(1+sqrt2) m` (not `2(1+sqrt2) m`). (3) `beta_S <= beta_MST` is NOT provable here (no MST limit theorem in the repo); provable: `beta_TSP/2 <= beta_S <= beta_TSP`.

## 1. Definitions and statement

`Pt = R x R` with `euclidDist`. **Pitfall:** `mstWeight` needs a `PseudoMetricSpace`, and `Pt` carries the sup metric; always apply it to `toE o w` (as `euclidTourLength_le_two_mul_mstWeight` does). Write `T(w) := mstWeight (toE o w)` for `w : iota -> Pt`, `iota` a finite type (tree on the index set; coincident points allowed, weight-0 edges).

For `x : iota -> Pt`:
`S(x) := inf over (m, y : Fin m -> Pt) of T(x ++ y)`   (`x ++ y : iota + Fin m -> Pt`, `Sum.elim x y`).

Steiner points are free extra vertices; `m` is unbounded. This is the Steiner minimal tree length: a planar straight-line tree through terminals `x` with extra vertices `y` has length `>= T(x++y)`, and `MST(x++y)` is itself such a tree (crossings are made vertices). Classical fact (Gilbert-Pollak): the inf is attained with `m <= n-2`; **we never use attainment**: every property below is proved by "for every `(m,y)` ... then take the inf" (`le_ciInf`, `ciInf_le`).

**L0 (well-defined).** `T >= 0`, so the inf exists in `R` (`BddBelow` by 0), `S >= 0`; `(m,y)=(0,empty)` gives `S(x) <= T(x)`; `S(x) = 0` for `|iota| <= 1` (also `T(Fin 0) = 0` since `iInf` over the empty type is 0). So the usual conventions `a(0)=a(1)=0` hold.

**Theorem (S).** Let `S_n = S(X_0..X_{n-1})`. There is `beta_S` with `beta_TSP/2 <= beta_S <= beta_TSP` (hence `1/(4 sqrt(2 pi)) <= beta_S <= 4`) such that for every probability space and iid uniform `X_i` on `[0,1]^2`: `S_n/sqrt n -> beta_S` a.s. and in L^2 (and `E S_n/sqrt n -> beta_S`). `beta_TSP` is the BHH constant of `Main.lean`.
(Literature, from memory, unchecked: Steele 1981/1988 and Yukich's book treat the Steiner tree as a subadditive monotone Euclidean functional; same statement, the constant is unknown.)

## 2. Geometry and graph lemmas (all new)

**LR (reindex).** For a bijection `e : iota ~ kappa`: `T(w o e) = T(w)`; hence `S(x o e) = S(x)`. Proof: `SimpleGraph.Iso.isTree_iff` transports spanning trees, edge sums are reindexed.

**LN (connected graphs).** If `H` is a connected graph on `iota`, then `T(w) <= weight_w(H)` (take a spanning tree `T' <= H` by `Connected.exists_isTree_le`; weights are `>= 0`, so `weight(T') <= weight(H)`; this is the argument already in `mstWeight_le_tourLength`). **Only connectivity is needed; no edge counting, no acyclicity check.**

**LM (star/gluing).** For `w : iota -> Pt`, `z : kappa -> Pt`, `j : kappa -> iota`:
`T(w ++ z) <= T(w) + sum_k |z_k - w_{j k}|`.
Proof: take an optimal tree `T0` for `w` (finitely many graphs); `H = T0.map inl  U  {s(inl (j k), inr k)}_k` is connected and spanning on `iota + kappa`; `weight(H) <= weight(T0) + sum_k |...|` (union bound for nonnegative sums); apply LN.
Special cases: *insertion* (`kappa = Unit`): `T(w, z) <= T(w) + |z - w_j|`.

**LG (merge).** `a : iota1`, `b : iota2`: `T(w1 ++ w2) <= T(w1) + T(w2) + |w1 a - w2 b|`. Proof: as LM with `H = T1.map inl U T2.map inr U {s(inl a, inr b)}`. No factor 2 (TSP's G3 has `2|a-b|`).

## 3. Properties of S

**S1 (G1, monotone).** `f : Fin m -> iota` injective (`x o f` = sub-tuple): `S(x o f) <= S(x)`.
Proof: let `D = iota \ range f`. For any `(k,y)`, use Steiner set `y' = (x|_D, y)`. Then `(x o f) ++ y'` is a re-indexing of `x ++ y` (LR), so `S(x o f) <= T((x o f) ++ y') = T(x ++ y)`. Take inf over `(k,y)`. (Deleted terminals become Steiner points. Contrast MST: equilateral triangle `MST = 2`, plus its centre `sqrt 3`, so MST is not monotone; S is, and this is why the TSP monotone sandwich applies verbatim.)

**S2 (G2', insertion).** `x : Fin n -> Pt`, `n >= 1`, `z in Pt`: `S(x, z) <= S(x) + d(z; x)`, `d(z;x) = min_i |z - x_i|`.
Proof: for any `(m,y)`: `S(x,z) <= T((x,z) ++ y) = T((x ++ y), z)` (LR) `<= T(x ++ y) + |z - x_{i*}|` (LM with `j` = nearest terminal `i*`). Inf over `(m,y)`. (Nearest among terminals `x` only; nearest among `x++y` would be even smaller.) Constant 1 (TSP: 2).

**S3 (merge).** `S(A ++ B) <= S(A) + S(B) + |a - b|` for terminal indices `a, b`.
Proof: for all `(mA,yA)`, `(mB,yB)`: `(A++B) ++ (yA ++ yB)` re-indexes `(A ++ yA) ++ (B ++ yB)`; LG with the terminal indices `a, b` gives `S(A++B) <= T(A++yA) + T(B++yB) + |a-b|`. Take the inf over `yA`, then over `yB` (two `le_ciInf`; **no near-minimiser, no attainment**).

**S4 (scaling, translation).** `lambda > 0`, `v`: `S(lambda x + v) = lambda S(x)`. Proof: `T(lambda w + v) = lambda T(w)` (edge lengths scale, translation invariant); `(m,y) -> (m, lambda y + v)` is a bijection on Steiner data (do `<=` for `(lambda, v)` and `(1/lambda, -v/lambda)`).

**S5 (tour sandwich).** `n >= 2`: `OPT(x)/2 <= S(x) <= T(x) <= OPT(x)`, `OPT = euclidTourLength`; for `x_i in [0,1]^2`, `S(x) <= n sqrt 2` and `S(x) <= 4 sqrt n + 4`.
Proof: upper: L0 and `mstWeight_le_tourLength` (T1). Lower: for any `(m,y)`, `N = n+m >= 2` and `T(x ++ y) >= OPT(x ++ y)/2` (T2/T3, `euclidTourLength_le_two_mul_mstWeight`) `>= OPT(x)/2` (tour monotonicity `euclidTourLength_comp_le` along the inclusion). Inf over `(m,y)`. [Gilbert-Pollak would give `S >= (sqrt3/2) MST`; not needed, not proved.]

**S6 (Lipschitz, continuity, measurability).** `x, x' : Fin n -> Pt`: `|S(x) - S(x')| <= sum_i |x_i - x'_i|`. Hence `S` is continuous and Borel measurable on `(Fin n -> Pt)` (second countable, so Borel = product sigma-algebra).
Proof: for `(m,y)` take terminals `x'` and Steiner set `(x, y)`: LM with `j i = (inl i)` (partner `x_i`) gives `S(x') <= T(x' ++ x ++ y) <= T(x ++ y) + sum_i |x'_i - x_i|`; inf over `(m,y)`, then swap `x, x'`. `n = 0` is trivial (`S = 0`).
*Justification of measurability despite the uncountable inf*: it is not an inf of measurable functions that we use; we prove continuity. Alternatives (both valid, not needed): (a) `S` is an inf of continuous functions `x |-> T(x++y)`, hence upper semicontinuous (`UpperSemicontinuous.measurable`, `Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean`); (b) restrict to rational `y`: `y |-> T(x++y)` is continuous so the inf is unchanged, and a countable inf of measurable functions is measurable (`Measurable.iInf`). Route S6 needs only LM, which we need anyway.

**S7 (cell inequality, G4 without the factor 2).** `m >= 1`, `c : Fin n -> Fin m x Fin m` any assignment, `|x_i - centre(c i)| <= sqrt2/(2m)`; `x^j = x|_{c = j}`:
`S(x) <= sum_j S(x^j) + (1+sqrt 2) m`.
Proof: same induction as `cells_induction`, over the nonempty cells in snake order with `s = snakeIdx`; invariant for `S0 subset cells`, `b` its max-snake cell: `S(x|_{c in S0}) <= sum_{j in S0} S(x^j) + (s_b/m + |S0| sqrt2/m)`. Step: add cell `a` with `s_a` maximal; S3 with representatives `i1` (cell `b`), `i2` (cell `a`): cost `|x_{i1} - x_{i2}| <= (s_a - s_b)/m + sqrt2/m` (triangle through centres, `cellCentre_dist_le`), so the bound becomes `s_a/m + (|S0|+1) sqrt2/m`. Base: one cell, `S(x^a) <= S(x^a) + 0`. End: `s_b <= m^2`, `|S0| <= m^2` give `(1+sqrt2) m`. (TSP: invariant carries `2 *`.)

## 4. Probabilistic part (copy of M4 with new constants)

`a(n) := E S_n` over `unitSquarePi n`; `g(n) = a(n)/sqrt n`. `C` below is the P1 constant (`integral_nnDistTo_le`: `E d(z; y_1..y_k) <= C/sqrt k`; `integral_nnDistTo_sq_le`: `E d^2 <= C'/k`).

* **P2.** (i) `a` monotone (S1 + `unitSquarePi_map_comp`). (ii) `a(k+1) <= a(k) + C/sqrt k` for `k >= 1` (S2 at `Fin.last`, exchangeability `integral_nnDist_eq`; TSP has `2C`); hence `a(k+j) <= a(k) + C j/sqrt k`. (iii) `a(k) <= 2C sqrt k`. (iv) `a(n)/sqrt n >= c0/2`, `c0 = bhhLower`, for `n >= 2` (S5 and `expectedTourLength_ge`). (v) `a_TSP/2 <= a <= a_TSP`.
* **P3 (stratified identity).** With the coupling `X_i = (J_i + Z_i)/m` (`cellMap_pi_map`, unchanged): `sum_j E S(x^j) = m E a(N)`, `N ~ Bin(n, m^-2)`; uses S4 (`lambda = 1/m`, translation) and that `(Z_i)_{i in I_j}` is iid uniform, so `E S(Z|_{I_j}) = a(|I_j|)`. With S7: `a(n) <= m E a(N) + (1+sqrt2) m`.
* **P4.** `integral_binomial_le_of_growth` (abstract in `a`; hypotheses: `a >= 0`, monotone, P2(ii), P2(iii)) gives `E a(N) <= a(kappa) + (C + 2C) kappa^{1/4}`; so `a(n) <= m a(kappa) + C3 m kappa^{1/4}` for `(kappa-1) m^2 < n <= kappa m^2`, `C3 = 3C + 1 + sqrt 2`.
* **ACL.** `tendsto_of_cell_ineq` (pure analysis, hypotheses: `g <= C2` for `n >= 1`, `g >= c0/2` for `n >= 2`, cell inequality) gives `g(n) -> beta_S >= c0/2`. Both `a_TSP/2 <= a <= a_TSP` and the two limits give `beta_TSP/2 <= beta_S <= beta_TSP <= 4`.
* **Variance.** `n >= 2`, Efron-Stein comparison form with `g_i(x) = S(x o succAbove i)` (independent of `x_i`, measurable by S6, `L^2` since `S <= n sqrt2` a.e.): by S1, S2, `0 <= S(x) - g_i(x) <= nnDist x i`. So `Var S_n <= sum_i E nnDist_i^2 = n E d^2 <= n C'/(n-1) <= 2C'` (TSP: `8C'`).
* **A.s.** Chebyshev + Borel-Cantelli along `k^2` (`ae_tendsto_div_k_sq_of_variance`, generic in `f`); `S_n(omega)` is pathwise monotone (S1 along `castSucc`) so `S_{k^2}/(k+1) <= S_n/sqrt n <= S_{(k+1)^2}/k` (`tendsto_div_sqrt_of_monotone_sq`). No quasi-monotone sandwich needed (that is what MST / nearest-neighbour sums need).
* **L^2.** `E(S_n/sqrt n - beta)^2 <= 2V/n + 2(g(n)-beta)^2 -> 0` (same algebra as `tendsto_L2_of_expectation_limit`).

## 5. What carries over (exact status)

| Item | Status for S |
|---|---|
| G1 monotone | statement unchanged, **new** proof S1 (trivial; deleted points become Steiner points) |
| G2' insertion | **new**: S2, constant 1 instead of 2; needs LM |
| G3 merge | **new**: S3 via LG, no factor 2 |
| G4 cell inequality | **new constant** `(1+sqrt2) m`; induction copy-modified (`cells_induction`), snake geometry imported |
| G5 NN lower bound | **replaced** by S5 (`S >= OPT/2`) |
| scaling / translation | **new**: S4 |
| measurability | **new**: S6 (Lipschitz => continuous); not an inf of countably many measurable maps |
| P1 NN tail (`NNTail`) | **unchanged** |
| P2 growth | same proof, constants (`C1 = C`), lower bound via S5; copy-modify of `Growth` (~150) |
| P3a coupling (`cellMap_pi_map`, `cellMap_near_centre`, `cellProb`, `binomial`) | **unchanged** |
| P3 stratified identity, `measurable_stratumTour`, `integrable_stratumTour` | same proof; copy-modify of the functional-dependent tail of `Stratify` (~200) |
| P4 `integral_binomial_le_of_growth` | **unchanged** (abstract in `a`); glue lemma `a n <= m a kappa + ...` copy (~30) |
| ACL `tendsto_of_cell_ineq` | **unchanged** |
| Efron-Stein `variance_le_sum_integral_sq_sub` | **unchanged**; T2 specialisation copy-modify (~70), constant 2C' |
| a.s. along `k^2` | **unchanged** (`ClarkEvans.ae_tendsto_div_k_sq_of_variance`, `ae_tendsto_div_zero_of_cheb`, `map_firstN_eq`) |
| monotone sandwich | **unchanged** (`tendsto_div_sqrt_of_monotone_sq`), valid because S is monotone |
| L^2 glue, final theorem | copy-modify (~150) |

## 6. Numerical checks (`S1_check.py`; `S` approximated from above by Weiszfeld descent on the MST adjacency, `m = n-2` Steiner points, 150 restarts, retried at 1000 when a check looked violated; 1 retry needed)

| Check | Result |
|---|---|
| sanity: unit square `S = 2.73205 = 1+sqrt3`; equilateral triangle `sqrt3`; tri+centre: MST `2 -> 1.732`, `S 1.732 -> 1.732` | pass |
| LM/insertion, LG/merge, scaling for MST with random Steiner sets (3000 each) | max violation `<= 6e-16` |
| `S <= MST`, `S >= OPT/2` (S5), and (not used) `S >= (sqrt3/2) MST`; n=3..6, 35 configs | all hold (smallest margins 0.005 for `OPT/2`, 0.04 for Gilbert-Pollak) |
| S1 `S(x_{-j}) <= S(x)`, S2 `S(x) <= S(x_{-j}) + d_j` (150 pairs, n<=6) | max violation `5e-13`; ratio `(S(x)-S(x_{-j}))/d_j <= 1.000` (tight) |
| S6 Lipschitz `|S(x)-S(x')| <= sum|x_i-x_i'|` (35) | holds, margin `>= 0.13` |
| S3 merge with min cross distance (20) | max violation `4e-14` |
| S7 cell inequality, snake-link form and `(1+sqrt2) m` form (24 configs, m=2,3, n=6..9) | holds (snake-link margin `0.12`, constant form margin `3.3`) |

## 7. Lean plan: copy-modify into `BHHLean/Steiner/` (do NOT refactor)

Reason: the functional-agnostic parts are already abstract (ACL, Binomial, ES, NNTail, coupling, AS generic lemma, monotone sandwich); what remains TSP-specific is ~600 lines of glue whose statements mention `euclidTourLength`, so a `Functional` structure would only be worth it for a second monotone functional (none planned: MST and NN-sums are not monotone and need the quasi-monotone sandwich). Do not touch proved files; append one `import BHHLean.Steiner.Main` line to `BHHLean.lean`.

| Module | Content | Lines |
|---|---|---|
| `Steiner/Mst.lean` | `T` on any `Fintype` index (`mstOn w := mstWeight (toE o w o equivFin.symm)`), LR, LN, LM, LG, scaling of `T` | 250 |
| `Steiner/Defs.lean` | `steinerOn`, `steinerLen` (Fin), L0, S1, S2, S3, S4, S5 | 300 |
| `Steiner/Cont.lean` | S6, `measurable_steinerLen`, `memLp_steinerLen`, bound `<= n sqrt2` | 120 |
| `Steiner/Cells.lean` | S7 (`cells_induction`, `cells_le` copy; imports `CellSubadd` snake lemmas) | 150 |
| `Steiner/Strat.lean` | `integral_steinerOn_pi`, stratum marginal, measurability/integrability, `stratified_identity`, `<= m E a(N) + (1+sqrt2) m` | 220 |
| `Steiner/Growth.lean` | `a`, P2(i)-(v) | 150 |
| `Steiner/Variance.lean` | T2 for S | 70 |
| `Steiner/Main.lean` | cell ineq glue, `beta_S` via ACL, a.s., L^2, `IsSteinerConstant`, canonical-space corollary, comparison with `beta_TSP` | 200 |

Total ~1.4k. Order of risk (low to medium): Mst (graph API), Strat (dependent subtype indices, copy of the proved pattern), the rest are routine.

## 8. Pitfalls

1. **Metric**: never `mstWeight` on `Pt` (sup metric); always `toE o w`.
2. **Index plumbing**: define `T`/`S` for any `Fintype` index with `Sum.elim x y : iota + Fin m -> Pt`; `Fin.append` brings `Fin (n+m)` casts (`n+0`). LR is used in S1, S2, S3, S7 and in the stratum reindexing.
3. **The inf**: one `ciInf` over a `Sigma` type; supply `BddBelow` (by 0) once; never choose minimisers (attainment is true but irrelevant and costs a compactness proof). Merge needs the inf in two independent slots.
4. **Empty indices**: `T(Fin 0) = 0` by `Real.iInf_of_isEmpty`; LM/LG need nonempty `iota` for partner indices (`n >= 1`); S5 lower bound needs `n >= 2` (T2 hypothesis).
5. **Boundedness is a.e.**: `S <= n sqrt2` only on `[0,1]^2`; use `MemLp.of_bound` with `ae_mem_unitSquare_pi` as in `Variance`.
6. **Name clash**: `S` is used for finsets in `Stratify`/`CellSubadd`; call the functional `steinerLen`.
7. Do not claim `beta_S <= beta_MST` or `S >= (sqrt3/2) MST` (not available). Do not prove "at most `n-2` Steiner points of degree 3".
8. Optional faithfulness lemma (not on the critical path, ~150 lines): `steinerLen x = inf` over connected planar networks (graphs on `Pt`) containing `x`, of total edge length. Without it the definition is the standard textbook one (Steiner points as extra MST vertices) and the doc above justifies it.
