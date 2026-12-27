# X1: BHH for densities in dimension d >= 2 (Dim x Dens): paper proof + Lean plan

Combines `BHHLean/Dim` (cube `[0,1]^d`, exponent `alpha = (d-1)/d`) with `BHHLean/Dens` (densities via TV coupling, step densities, path closing PS, separated superadditivity SA). Nothing here is typechecked; statements are candidates for a skeleton + review pass.
Notation: `Q = [0,1]^d`, `L` = `Dim.euclidTourLength`, `a(n) = Dim.expectedTourLength d n`, `c_S = stripConst d`, `lawTour mu n = E_{mu^n} L`, `S_m = (1/m) sum_j w_j^alpha`. Numerics: `/tmp/x1num/t1..t4.py` (`python3 -I`, scratch, not shipped).

## 0. Result

**T_X1.** `d >= 2`, `f` measurable, `f >= 0`, `int_Q f = 1`, `hbeta : a(n)/n^alpha -> beta` (beta from `Dim.exists_tendsto_expectedTourLength_div_pow`). For every iid `X_i` with law `(volume|_Q).withDensity f` on any probability space:
`L(X_<n)/n^alpha -> beta * int_Q f^alpha` a.s. and in `L^2`; also `lawTour(dens f) n / n^alpha -> same`.
Lean shape: exponent `((d:ℝ)-1)/d` (cast first), `powInt d f := int_{unitCube d} f^(alpha d)`, `powInt d 1 = 1` (same beta as `Dim.bhh_existence_dim`). Unconditional wrapper discharges `hbeta`. Not claimed: singular part, unbounded support, rates, value of beta, `d = 1`.
`d = 2` reproduces D2 with different constants; no formal bridge to `Dens.bhh_density` (`Pt = R x R` vs `Fin 2 -> R`), none planned.

## 1. Which parts are dimension-free

Reused as is (import): all `Dim.*` (G1 `euclidTourLength_comp_le`, G3 `euclidTourLength_append_le`, G4 `euclidTourLength_cells_le`, strip `euclidTourLength_unitCube_le`, scaling, `cellMap`/`cellMap_pi_map`, `tendsto_div_rpow_of_monotone_sq`, `chebyshev_exponent`, `map_firstN_eq`), `variance_le_sum_integral_sq_sub` (Efron-Stein, any law), `Dens.LimsupLE/LiminfGE/tendsto_of_limsupLE_of_liminfGE`, `Dens.integral_binomial_id`, `Binomial.binW_*`.
Forked (copy with `Pt -> Pt d`, `Fin m x Fin m -> Fin d -> Fin m`, exponent `1/2 -> alpha`): everything else in `Dens` (types are 2D; statements are not). Only these change mathematically: packing variance, PS, SA, binomial lower moment, TV constants, grid `sqrt -> ^alpha`. Below, each with its d-proof.

## 2. New proofs

### 2.1 D-Var_d (law-free variance)
Any law `mu` on `Q`, `n >= 2`: `Var_{mu^n} L <= 16 d n^((d-2)/d)` (`d=2`: 32 = D-Var).
`r_i = nnDist`. Sup-boxes `B_i = {z : |z-x_i|_inf < r_i/(2 sqrt d)}` are disjoint: a common point gives `|x_i-x_j|_2 <= sqrt d |x_i-x_j|_inf < (r_i+r_j)/2 <= max(r_i,r_j) <= |x_i-x_j|_2`. Volume `(r_i/sqrt d)^d`; `r_i <= sqrt d` puts `B_i` in `[-1/2,3/2]^d`. So `sum r_i^d <= 2^d d^(d/2)`.
Power mean (weighted AM-GM per term, `Real.geom_mean_le_arith_mean2_weighted`, `x^(2/d) s^(1-2/d) <= (2/d)x + (1-2/d)s`, `s = sum r^d/n`): `sum r_i^2 <= n^((d-2)/d) (sum r_i^d)^(2/d) <= 4d n^((d-2)/d)`.
Efron-Stein with `g_i = L(x_{-i})`, `0 <= L-g_i <= 2r_i` (`euclidTourLength_succAbove_le`, `_le_succAbove_add`): `Var <= 4 E sum r_i^2`.
A.s./`L^2` (fork of `Dim.AlmostSure` with `mu` and hypothesis `hV : Var <= V n^((d-2)/d)`): Chebyshev along `n = k^2` gives `V/(eps^2 k^2)` (`chebyshev_exponent`), then monotone sandwich.
Checked: random, lattice, corner and clustered sets, d=2,3,4: max `sum r^d/(2^d d^(d/2))` = 0.50, max `sum r^2/(4d n^((d-2)/d))` = 0.50.

### 2.2 D-TV_d
`|lawTour(dens f) n - lawTour(dens g) n| <= c_S (n TV)^alpha + 2 sqrt d`, `TV = (1/2) int_Q |f-g|`.
Same maximal coupling; `L(X) <= L(X|_{D^c}) + L(X|_D) + 2 sqrt d` (G3, diam `Q` = `sqrt d`), `L(X|_{D^c}) <= L(Y)` (G1), `L(X|_D) <= c_S |D|^alpha` (strip), `E|D|^alpha <= (n TV)^alpha` by `x^alpha t^(1-alpha) <= alpha x + (1-alpha) t`, `t = n TV` (linear, no Jensen; `TV = 0` separately).

### 2.3 D-step^+ (upper)
`nu = stepMeasure d m w`, `w : (Fin d -> Fin m) -> R`, density `m^d w_j` on cell `j`. `S1: sum_j E L(x^j) = (1/m) sum_j E a(N_j)`, `N_j ~ Bin(n,w_j)`; G4: `a_nu(n) <= (1/m) sum_j E a(N_j) + C' m^(d-1)`, `C' = cellSubaddConst d`. With `a(N) <= (beta+eps) N^alpha + B` and `E N_j^alpha <= (n w_j)^alpha` (same AM-GM): `a_nu(n) <= (beta+eps) n^alpha S_m + m^(d-1)(B + C')`. So `limsup <= beta S_m`.
`int_Q f_m^alpha = S_m` (`f_m = m^d w_j` on cell: `m^(-d) (m^d w_j)^alpha = m^(-1) w_j^alpha`).
D-grid_d: `TV(f,f_m) -> 0` (compactly supported continuous approximation, uniform continuity, `||f_m-g_m||_1 <= ||f-g||_1`). `|f^alpha-g^alpha| <= |f-g|^alpha` (`Real.rpow_add_le_add_rpow`) and `int h^alpha <= (int h)^alpha` on `vol Q = 1` give `|S(f)-S(f_m)| <= (2 TV)^alpha`. Then `limsup g_f <= beta S_m + c_S TV^alpha <= beta powInt f + (beta+c_S)(2TV)^alpha`, `m -> inf`.

### 2.4 D-PS_d (path closing), NEW counting
Runs `R_1..R_r` (nonempty point lists) in a closed cube of side `s`: some order `l` has `cc l <= sum pc R_i + sqrt d s (2d/(d-1) r^alpha + 1)`.
Greedy: with `k >= 2` runs let `g` = largest integer with `g^d < k` (`g >= 1`). Cut into `g^d` subcubes of side `s/g`; `2k > 2 g^d` slots (2 per run, a singleton has two at one point), so one subcube has `>= 3` slots, a run owns `<= 2`, two slots `p,q` of different runs lie there, `|pq| <= sqrt d s/g`. Reverse runs as needed, join through `p,q`: `pc` adds `|pq|`, `k` drops by 1. `(g+1)^d >= k` and `g >= 1` give `2g >= k^(1/d)`, so the step costs `<= 2 sqrt d s k^(-1/d)`. `sum_{k<=r} k^(-1/d) <= r^alpha/alpha` (each term `<= (k^alpha-(k-1)^alpha)/alpha`, telescopes). Closing edge `<= sqrt d s`.
No real roots needed in Lean: `g` by `Nat.find`; pigeonhole `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` on `Fin d -> Fin g` (card `g^d`).
Checked: adversarial greedy (farthest legal pair), d=2,3,4, up to 120 runs, singleton/corner/clustered runs: max ratio to the bound 0.34 / 0.52 / 0.69; per-step `|pq| <= sqrt d s/g` asserted; pigeonhole never failed.

### 2.5 D-SA_d (separated superadditivity)
Classes `c : iota -> kappa`, `M = |kappa|`, each class in a cube of side `s >= 0`, different classes `>= gamma > 0` apart:
`sum_k L(y|_k) <= L(y) + (2^d d^(d/2)/(d-1)) s^d M/gamma^(d-1) + sqrt d s M`.
Proof as D2: optimal cyclic tour rotated so the wrap edge changes class; `K` change edges, `r_k` blocks of class `k`, `sum r_k = K`, `sum_k pc(blocks) <= L - gamma K`. PS per class, `sum_k r_k^alpha <= M^(1/d) K^alpha` (power mean). With `a = sqrt d s (2d/(d-1)) M^(1/d)`: `a K^alpha <= gamma K + alpha^(d-1) a^d/(d gamma^(d-1))` (AM-GM `K^alpha theta^(1-alpha) <= alpha K + (1-alpha) theta`, `theta = (a alpha/gamma)^d`; the bound is the exact max, ratio 1.000 numerically). `d=2`: `8 s^2 M/gamma + sqrt2 s M` (D2 had `9 s^2 M/(2 gamma)` via the sharper `3 sqrt2` PS constant; X1's `c_PS` is cruder at d=2).
Checked: (i) the chain `sum_k L(y|_k) <= L(y) - gamma K + sqrt d s (c_PS sum r_k^alpha + M)` with the REAL `K, r_k` of exact optimal tours, d=2,3, n<=9, 600 clustered/interleaved instances: min slack 0.58 / 0.85, never negative; (ii) final form: max excess/bound 2.7% (d=2), 1.1% (d=3). The final bound is loose on random small data, so (ii) only rules out gross errors; correctness rests on the derivation.

### 2.6 D-step^- (lower)
`x_i = (J_i+Z_i)/m`, `eta in (0,1/2)`, core `Z in [eta,1-eta]^d`, `R` = non-core count (function of `Z`), `E R = n(1-(1-2eta)^d) <= 2 d eta n` (Bernoulli). Cells `j`, `s = 1/m`, `M = m^d`, `gamma = 2eta/m` (different cells differ in one coordinate by `>= 2eta/m`; Euclid `>=` coordinate gap, `Dim.abs_sub_le_euclidDist`).
Pointwise: `sum_j L(x^j) <= sum_j [L(V_j) + L(ring_j) + 2 sqrt d/m] <= sum_j L(V_j) + c_S R^alpha + 2 sqrt d m^(d-1)` (strip per cell scaled by `1/m`, `sum_j R_j^alpha <= m R^alpha`), `<= L(x) + c_S R^alpha + 3 sqrt d m^(d-1) + (2 d^(d/2)/(d-1)) (m/eta)^(d-1)` (SA, G1).
Expectation (S1, `E R^alpha <= (2 d eta n)^alpha`): `a_nu(n) >= (1/m) sum_j E a(N_j) - c_S (2 d eta n)^alpha - C_d m^(d-1) eta^(1-d)`, `C_d = 3 sqrt d + 2 d^(d/2)/(d-1)`.
Binomial lower: `E N^alpha >= (np)^alpha - 1`. Proof: `g(u) = 1+alpha(u-1)-u^alpha <= (u-1)^2` for `u >= 0` (numerically max 0 at `u=1`, all alpha in (0,1)), `u = N/mu`, `Var N <= mu`; trivial if `mu <= 1`. Exact binomial sums, `d=2,3,4,6`, `n<=1000`: min slack 0.73. With `a(N) >= (beta-eps) N^alpha - B`: `liminf g_nu >= (beta-eps) S_m - c_S (2 d eta)^alpha`; let `eps, eta -> 0` (`n -> inf` first, `m^(d-1) eta^(1-d)/n^alpha -> 0` since `alpha > 0`).
General `f`: reverse roles in 2.3 (`S_m >= powInt f - (2TV)^alpha`).

## 3. Lean plan (new folder `BHHLean/DimDens/`; no existing file edited; append `import BHHLean.DimDens.Final` to `BHHLean.lean` in one atomic edit)

| File | Content | Source to fork | Lines |
|---|---|---|---|
| `Defs` | `densD`, `IsDensD`, `powInt`, `lawTourD`, `powInt_one` | Dens.Defs | 200 |
| `Packing` | box packing, power mean | Dens.Packing | 180 |
| `VarianceGen` | D-Var_d | Dens.VarianceGen | 120 |
| `AlmostSureGen` | a.s./`L^2` from `hV`, any `mu` | Dim.AlmostSure | 400 |
| `Coupling`, `TVPath`, `TVCoupling` | D-TV_d | Dens same | 450 |
| `StratifyW`, `StratifyWId` | `cellLaw`, `stepMeasure`, `stepDens`, density `m^d w_j`, S1, S2 | Dens same + Dim.Stratify | 650 |
| `StepUpper` | `limsup_step_le`, AM-GM binomial | Dens.StepUpper | 250 |
| `GridApprox` | D-grid_d, `powInt` stability | Dens.GridApprox | 480 |
| `UpperDensity` | `limsup_density_le`, a.s. upper | Dens.UpperDensity | 230 |
| `PathClosing` | D-PS_d | Dens.FutureAux_PS | 450 |
| `SeparatedSuper` | D-SA_d | Dens.FutureAux_F2SA | 450 |
| `StepLower` | pointwise ring lemma, expectation, `integral_pow_binomial_ge`, `liminf_step_ge` | Dens.FutureAux_F2LS, SB, Future | 700 |
| `Future`, `Final` | `liminf_density_ge`, glue, `bhh_density_dim`, unconditional, non-vacuity | Dens.Future/Final | 350 |

Total about 4900 to 5500 lines. Upper half (through `UpperDensity`) about 3000 and needs neither PS nor SA: it gives a.s. `limsup L_n/n^alpha <= beta powInt f` alone, the fallback if the lower half stalls. Calibration: `Dens` (about 4.5k lines) was produced in the D+F swarm window of the logbook (03:10-04:30 with Dim); X1 is a fork of the same shape, so expect a comparable window, plus critic rounds. Not a promise.

## 4. Pitfalls
- `Pt d = Fin d -> R` has the sup metric: use `euclidDist` only; cube cell index `Fin d -> Fin m`, half-open cells (`Ico`) for the partition, boundaries are null.
- Cast `((d:ℝ)-1)/d` before dividing; `n^alpha` with `n = 0` is `0` (`alpha > 0`), statements are eventual or `n >= 2`.
- `E a(N_j)` uses `a` for the UNIFORM cube; `w_j = 0` and `w_j = 1` allowed (`unitInterval`).
- Keep the ring defined through `Z` only (independent of `J`), as in P3.
- PS/SA statements at universe 0 as in `Future` (`SepSuper` hypothesis trick) to avoid universe trouble in the expectation wrapper.
- Constants (`c_PS = 2d/(d-1)`, `C_d`, `16 d`) are self-derived; critic should re-derive the PS cost sum and the SA optimization, not trust the numerics.

## 5. Honest status and open items
- Paper proofs above are complete at the level of D1/D2, but only one independent derivation exists (mine); all numerics are random small instances or exact sums and test for violations, not sharpness. No Lean typechecking was done.
- Real new risk: PS counting (replaced `floor sqrt` by integer `g^d < k`, no real roots) and SA bookkeeping in `Fin d` types (cyclic blocks, empty/singleton classes, duplicate points); the d-specific parts are small, the port of 392+544 lines is the cost.
- Open (outside X1): singular part of `mu` (limit uses only the a.c. density), unbounded support, rates, value of `beta_d`, the `d = 2` bridge, kernel replay.
- Literature (from memory, not re-read): Steele 1981 for compactly supported laws in `R^d`, limit `beta_d int f_ac^((d-1)/d)`.
