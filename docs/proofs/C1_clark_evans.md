# C1: Clark-Evans exact constant, `N_n/sqrt n -> 1/2` (paper proof + Lean plan)

Track C, item 2 of `ThesisNotes/projects/BHHLean/scout_F2_functionals.md`. Python checks: `/tmp/c1/chk1..5.py` (run with `python3 -I`; numpy only).

**Correction to the scout.** The lemma `|N(x)-N(x_{-j})| <= 7 d(x_j;x_{-j})` is FALSE: `a,b` at distance `eps`, `c` at distance 1; deleting `b` moves `N` from `1+eps` to `2`, while `7 d_b = 7 eps`. It breaks for mutual nearest-neighbour pairs (deleting one makes the other jump to its second neighbour). Counterexamples in 647 of 3000 random 3..25-point configurations. Correct version (L2 below): `|Delta_j| <= 4 d_j + D_j <= 5 D_j`, with `D_j` the SECOND-nearest-neighbour distance of `x_j`. Consequence: the variance step needs `E D_2^2 = O(1/k)`, which I get from the existing P1 by splitting the sample in two halves (no new tail analysis).

## 1. Statements

`S=[0,1]^2`, `X_0,X_1,...` iid uniform on `S`. For `x : Fin n -> R^2`: `d_i(x) = min_{m != i}|x_i - x_m|`, `N(x) = sum_i d_i(x)` (`n >= 2`). `N_n = N(X_0..X_{n-1})`.
For `z in R^2`, `y : Fin k -> R^2`, `k >= 2`: `d(z;y) = min_m|z-y_m|`, `d_2(z;y)` = second smallest of the `k` distances (with multiplicity) `= max_i d(z; y_{-i})`. `D_j(x) := d_2(x_j; x_{-j})` (`n >= 3`).

* **T-E.** `E N_n / sqrt n -> 1/2`.
* **T-V.** `Var N_n <= V` for all `n >= 3` (`V = 3600` works; truth ~0.09).
* **T-AS.** `N_n/sqrt n -> 1/2` almost surely.
* **T-L2.** `E (N_n/sqrt n - 1/2)^2 -> 0`.
* **L1 (cone).** `x_j in R^2`, `Q = {i != j : a_i > 0, a_i <= |x_i - x_m| for all m not in {i,j}}`, `a_i = |x_i-x_j|`. Then `|Q| <= 6`. (Lean uses the cruder `<= 8`.)
* **L2 (deletion, all `x`, no injectivity, ties and duplicates allowed).** `n >= 3`, any `j`: `|N(x) - N(x_{-j})| <= (K-2) d_j + D_j <= (K-1) D_j`, `K = 6` sharp (so `4 d_j + D_j <= 5 D_j`), `K = 8` with the octant proof (`6 d_j + D_j <= 7 D_j`). Tight: ratio `|Delta|/(4 d_j + D_j)` reaches 1.000 numerically.
* **L3.** `k >= 2`: `E d_2(z;y)^2 <= 48/k` for `z, y_1..y_k` iid uniform on `S` (from P1 constant 8).

## 2. Proofs

### 2.1 Expectation (T-E)
`k = n-1 >= 1`. Exchangeability (`integral_nnDist_eq`): `E N_n = n E_{nnLaw k} d(z;y)`. Layer cake: `E d = int_0^inf P(d > r) dr`. Fubini over `z` and independence of the `y_m`: `P(d>r) = int_S (1 - A(z,r))^k dz`, `A(z,r) = |{p in S: |p-z| <= r}|` (equality, not just `<=`; `d>r` iff all `y_m` outside the closed disc). Substitute `r = s/sqrt n`; the prefactors `n * (1/sqrt n) * (1/sqrt n) = 1`:
`E N_n/sqrt n = int_0^inf G_n(s) ds`, `G_n(s) = int_S (1 - A(z, s/sqrt n))^{n-1} dz`.
* *Pointwise limit.* Fix `s`. For `z in (0,1)^2` and `n` with `s/sqrt n <= delta(z) = min(z_1,1-z_1,z_2,1-z_2)`, the disc lies in `S`, `A = pi s^2/n`, and `(1 - pi s^2/n)^{n-1} -> e^{-pi s^2}` (`Real.tendsto_one_add_div_pow_exp` and `(1-c/n)^{-1} -> 1`). The boundary `S \ (0,1)^2` is null, so inner dominated convergence (bound 1, probability measure) gives `G_n(s) -> e^{-pi s^2}`. No separate "boundary layer" estimate is needed: a.e. convergence plus domination replaces it.
* *Domination.* Existing tail (`jointB_tail`, uniform in `z in S`): `P(d^2 > t) <= exp(-k t/8)` for `t <= 2`; with `t = s^2/n`, `k=n-1 >= n/2`: `G_n(s) <= exp(-s^2/16)` (for `t > 2` the event is null since `d <= sqrt 2`). Integrable on `[0,inf)`.
* Outer dominated convergence, then `int_0^inf e^{-pi s^2} ds = sqrt(pi/pi)/2 = 1/2` (`integral_gaussian_Ioi`). Finite-`n` check: layer-cake formula vs Monte Carlo agree (n=5: 0.620/0.625; n=20: 0.555/0.554; n=60: 0.527/0.529). Observed `E N_n/sqrt n - 1/2 ~ 0.21/sqrt n` (boundary bias; NOT proved, not needed).

### 2.2 Geometry
**L1.** `i != i'` in `Q`, `u = x_i-x_j`, `v = x_{i'}-x_j`, `|u| <= |v|`. Since `i'` is a candidate for `i` and vice versa, `|u-v| >= |v|` (as `a_{i'} <= |x_i-x_{i'}|`). Expand: `|u|^2 >= 2<u,v>`, so `<u,v> <= |u|^2/2 <= |u||v|/2`: angle `>= 60deg`. Split `R^2 \ 0` into six half-open 60deg sectors by `arg`; two vectors in one sector have `<u,v> > |u||v|/2`; so `|Q| <= 6`. *Lean variant (no trig):* 8 classes `(sign a, sign b, |a| >= |b|)`; two vectors in one class satisfy `4<u,v>^2 > |u|^2|v|^2` (`a>=b>=0, c>=d>=0` after reflection: `4(ac+bd)^2 >= 4a^2c^2 >= (a^2+b^2)(c^2+d^2)`, equality only at the origin); gives `|Q| <= 8`. Checked: same-class pairs never satisfy `<u,v> <= |u||v|/2` (2.5M pairs incl. axis and diagonal cases).

**L2.** Fix `j`, `n >= 3`. For `i != j`: `a_i = |x_i-x_j|`, `e_i = min_{m not in {i,j}}|x_i-x_m|` (`= d_i(x_{-j})`, nonempty set), `d_i(x) = min(a_i, e_i)`. Then
`N(x) - N(x_{-j}) = d_j - sum_{i in P}(e_i - d_i)`, `P = {i != j: e_i > d_i}` (only these terms are nonzero, and `e_i - d_i >= 0`). For `i in P`: `d_i = a_i < e_i`.
Fix a nearest neighbour `m_0` of `j` (`a_{m0} = d_j`).
* *Case A: some `i_0 in P` has `a_{i0} = 0`* (coincident point). Two such `i` would give `e = 0`, so unique. Any other `i in P` has `a_i > 0` and `e_i <= |x_i - x_{i0}| = a_i = d_i`, contradiction. So `P = {i_0}`, `d_j = 0`, `Delta = -e_{i0} = -D_j`. OK.
* *Case B: all `i in P` have `a_i > 0`.* Then `P ⊆ Q` (`a_i < e_i`), `|P| <= K`. For `i in P`, `i != m_0`: `e_i <= |x_i - x_{m0}| <= a_i + d_j`, so `e_i - d_i <= d_j`. For `i = m_0 in P`: `d_i = a_i = d_j`, and with `m'` minimising `a_m` over `m not in {m_0,j}` (so `a_{m'} = D_j`): `e_i <= a_i + a_{m'}`, so `e_i - d_i <= D_j`. Hence `sum_P <= K d_j` (if `m_0 not in P`) or `(K-1) d_j + D_j`. Therefore `Delta <= d_j` and `-Delta <= (K-2) d_j + D_j` (using `d_j <= D_j`). Done.
`D_j` equals `min_{m not in {m_0,j}} a_m` for a nearest neighbour `m_0`; `d_j <= D_j` always.

### 2.3 Second-neighbour moment (L3)
`k >= 2`, split indices into `A` (first `floor(k/2)`) and `B`. Two distinct points realise `d(z;y_A)` and `d(z;y_B)`, so `d_2(z;y) <= max(d(z;y_A), d(z;y_B))`, `d_2^2 <= d(z;y_A)^2 + d(z;y_B)^2`. Marginals of iid are iid, so P1 (`E d(z;y)^2 <= 8/m` for `m` points) gives `E d_2^2 <= 8/floor(k/2) + 8/ceil(k/2) <= 48/k` (`floor(k/2) >= k/3` for `k >= 2`). Numerics: `(k-1) E d_2^2 ~ 0.5-0.8`, bound 48. Direct route (not needed): `P(d_2 > r | z) = (1-A)^k + kA(1-A)^{k-1} <= 2 exp(-(k-1) t/16)`, `t = r^2`; verified (0 violations over a grid of `k, t, A`), `1+y <= 2e^{y/2}`.

### 2.4 Variance (T-V)
Comparison-form Efron-Stein with `g_j(x) = N(x_{-j})` (independent of `x_j`), as in `Variance.lean`: `Var N_n <= sum_j E (N - g_j)^2 <= (K-1)^2 sum_j E D_j^2 = (K-1)^2 n E_{nnLaw(n-1)} d_2^2 <= 49 * 48 n/(n-1) <= 3528`, using L2 pointwise (all `x`), `integral_nnDist_eq`-style peeling, L3. Measured `Var N_n`: 0.116, 0.086, 0.074, 0.094 for n=10,100,1000,4000.

### 2.5 Almost sure and `L^2` (T-AS, T-L2)
`N_{l+1} - N_l` is L2 applied to `(X_0..X_l)`, `j = l`: `|N_{l+1} - N_l| <= c D^{(l)}`, `D^{(l)} = d_2(X_l; X_0..X_{l-1})`, `c = K-1 <= 7`, `l >= 2`. `(X_l; X_{<l}) ~ nnLaw l`, so `E (D^{(l)})^2 <= 48/l`. For `m <= n`: `|N_n - N_m| <= c sum_{l=m}^{n-1} D^{(l)}`.
1. *Along `k^2`.* Chebyshev with T-V and T-E: `P(|N_{k^2} - E N_{k^2}| >= eps k) <= V/(eps k)^2`, summable; Borel-Cantelli over `eps = 1/j`; with T-E, `N_{k^2}/k -> 1/2` a.s.
2. *Between squares.* `W_k = sum_{l=k^2}^{(k+1)^2-1} D^{(l)}` (`2k+1` terms). Cauchy-Schwarz `(sum_I D)^2 <= |I| sum_I D^2` (Minkowski unnecessary): `E W_k^2 <= (2k+1) sum_l 48/l <= (2k+1)^2 48/k^2 <= 432`. `P(c W_k >= eps k) <= 432 c^2/(eps k)^2` summable, so `W_k/k -> 0` a.s.
3. *Sandwich (deterministic).* For `k^2 <= n < (k+1)^2`, `k = floor sqrt n`: `|N_n - N_{k^2}| <= c W_k`; `|N_n/sqrt n - 1/2| <= (k/sqrt n)|N_{k^2}/k - 1/2| + c W_k/sqrt n + |1/2||k/sqrt n - 1|`, `k/sqrt n in [k/(k+1), 1]`. All three terms `-> 0`. This replaces the monotone sandwich (`N` is NOT monotone).
4. *`L^2`.* `E(N_n/sqrt n - 1/2)^2 <= 2V/n + 2 (E N_n/sqrt n - 1/2)^2 -> 0` (same algebra as `tendsto_L2_of_expectation_limit`).
Numerics: `max_{n in [k^2,(k+1)^2)} |N_n - N_{k^2}|` vs `sum D^{(l)}` over the block: ratio 0.25-0.40, block sums ~1.5 (O(1) as predicted); `N_{k^2}/k = 0.5205, 0.5114, 0.4995, 0.4991` for k=20,40,70,99. Incremental `|N_{l+1}-N_l|/(4 d + D_2) <= 0.94` along a 1500-point path.

## 3. Numerical checks (all pass)
| Check | Result |
|---|---|
| `abs Delta <= 4 d_j + D_j`, random n<=24 | 0 violations (3000 configs); scout's `7 d_j`: 647 violations |
| clustered, grid (many exact ties), hex-lattice patches (6 tied neighbours), hexagon+centre | 0 violations; `max|P|` = 4 random, 6 hex |
| coincident points (heavy duplicates, 31818 `(config,j)` pairs; and 500 configs with one duplicate pair) | 0 violations; so no injectivity hypothesis is needed |
| hill-climbed worst ratio `abs Delta/(4d+D_2)` | 0.99999 (tight); `abs Delta / D_2 <= 1.38` |
| `1+y <= 2e^{y/2}`; `D_2` binomial tail `<= 2e^{-(k-1)t/16}` | 0 violations |
| cone count: 7 directions with pairwise gap `>= 60deg` | never found (max 5 random; 6 for hex) |
| layer-cake formula vs Monte Carlo `E N_n/sqrt n` | agree to 0.5% |

## 4. Lean plan (new folder `BHHLean/ClarkEvans/`; one import line `BHHLean.ClarkEvans.Main` appended to `BHHLean.lean`)
Definitions: `nnSum (x : Fin n -> Pt) := ∑ i, ⨅ j : {j // j ≠ i}, euclidDist (x i) (x j)` (bridge to `nnDist` on `Fin (m+1)` via `succAbove`; `n <= 1` junk value 0 is harmless, limits only); `nn2To (z) (y : Fin k -> Pt) := ⨆ i, nnDistTo z (y ∘ i.succAbove)`.

| File | Content | Reuse | Lines |
|---|---|---|---|
| `Defs.lean` | `nnSum`, `nn2To`, measurability, `nnSum <= n sqrt2` on `S^n`, `d <= d_2` | `measurable_nnDistTo` | 120 |
| `Cone.lean` | 8-class lemma; `|Q| <= 8` as a `Finset.card_le` via `Finset.card_le_card_of_injOn` into the 8 classes | none | 150 |
| `Delete.lean` | L2: `|nnSum x - nnSum (x ∘ succAbove j)| <= 7 nn2To (x j) (x ∘ succAbove j)`, all `x`, `n >= 3` | `exists_nnDistTo_eq` | 350-450 (hard part: `Finset.min'`/`iInf` case analysis, cases A/B) |
| `SecondMoment.lean` | L3: halves, marginal law (`measurePreserving_sumPiEquivProdPi` with `finSumFinEquiv`), `integral_peel` (general `h`, same proof as `integral_nnDist_eq`) | `integral_nnDistTo_sq_le` (P1) | 180 |
| `Var.lean` | T-V | `variance_le_sum_integral_sq_sub`, copy shape of `variance_euclidTourLength_le` | 120 |
| `Expect.lean` | tail equality `P(d>r) = ∫_S (1-A)^k`, layer cake (`Integrable.integral_eq_integral_meas_lt`), rescale, interior disc area (`Complex.volume_closedBall` via the bridge used in `unitSquareMeasure_sqDist_lt_le`), two dominated convergences (`tendsto_integral_of_dominated_convergence`), Gaussian | `jointB_tail`, `unitSquarePi_real_tail`, `integral_nnDist_eq`, `Real.tendsto_one_add_div_pow_exp`, `integral_gaussian_Ioi` | 450-600 |
| `Sandwich.lean` | deterministic: `|ℓ n - ℓ m| <= ∑_{l∈[m,n)} w_l`, `ℓ(k²)/k -> β`, `W_k/k -> 0` => `ℓ n/√n -> β` | style of `tendsto_div_sqrt_of_monotone_sq` | 120 |
| `AS.lean` | abstract Chebyshev-along-`k²` for any `f_n` with `Var <= V` (generalise `ae_tendsto_div_k_sq`, ~150, copy); `W_k` Borel-Cantelli; law of `(X_l, X_{<l})`; L² | `map_firstN_eq`, `measure_limsup_atTop_eq_zero`, `meas_ge_le_variance_div_sq` | 350-450 |
| `Main.lean` | `clarkEvans_ae`, `clarkEvans_L2` with the `IsBHHConstantL2` hypotheses (`Ω : Type`, `iIndepFun`, `P.map (X i) = volume.restrict unitSquare`) | | 60 |

Total about 1.9-2.4k lines, almost all independent of the TSP files (`TourGeom` only for `nnDistTo`, `AlmostSure`/`Variance` for the proofs to imitate). Reused as-is: NNTail/P1, `integral_nnDist_eq`, Efron-Stein comparison form, `map_firstN_eq`.

## 5. Pitfalls
1. Do NOT state `|Delta| <= 7 d_j` (false, see top). The second-neighbour term is real: mutual nearest pairs.
2. L2 needs `n >= 3` (so `x_{-j}` has `>= 2` points and `e_i` is a real minimum); `nnDistTo` over `Fin 0` is `0`, silently wrong for `n-1 = 1`. Apply with `n = l+1`, `l >= 2`; blocks start at `k^2 >= 4`.
3. L2 holds with ties and coincident points, but only via Case A; do not assume injectivity (the a.e. fact costs ~80 extra lines and is unnecessary).
4. Cone lemma uses `<=` in `Q` (ties): the sectors must be half-open, and the contradiction is strict (`> |u||v|/2`).
5. Closed vs open discs: tail is `d > r` iff all points outside the CLOSED disc; existing P1 lemmas use `t < sqDist` (strict). Disc area equal for open/closed.
6. Pointwise limit needs `n >= n_0(z,s)`; domination must be uniform in `z in S` (existing tail is, for `z in S` a.e.).
7. Rescaling bookkeeping: `n * (1/sqrt n)^2 = 1`, exponent is `n-1`, not `n`; `(1-c/n)^{n-1} = (1-c/n)^n/(1-c/n)`.
8. `G_n` is measurable in `s` (antitone in `s`, or `measurable_measure_prodMk_left`); avoid joint measurability on `S x [0,inf)` by doing the two DCTs separately.
9. Efron-Stein: `g_j = nnSum ∘ succAbove j` must satisfy `g_j (update x j b) = g_j x` and be `MemLp 2` (bounded by `n sqrt 2` a.e.).
10. `Pt = R x R` has the sup metric; use `euclidDist` only.
11. Sandwich is Cauchy-Schwarz, not Minkowski; `W_k` has `2k+1` terms.
12. The constant `1/2` is for the uniform square in 2D, nearest neighbour `k=1`, Euclidean metric, `N = sum` (not mean).

## 6. Verdict
Mathematically sound after the correction; every inequality checked numerically including ties and duplicates. Medium difficulty: the only genuinely new Lean content is L2 (`Delete.lean`, case analysis) and the limit of expectations (`Expect.lean`); the rest is reuse of P1, Efron-Stein and the k^2 Borel-Cantelli pattern. Estimate 1.9-2.4k lines (scout said 1.5-2k; the second-neighbour correction adds ~200). Extensions: k-th nearest neighbour same shape (`d_{k+1}` replaces `D_j`, limit `int_0^inf P(Poisson(pi s^2) < k) ds = Gamma(k+1/2)/((k-1)! sqrt pi)`, equal to 1/2 at k=1); dimension `d` and densities via Dim/Dens templates (cone count becomes a packing constant, limit `Gamma(1+1/d)/omega_d^{1/d}`, densities `int f^{1-1/d}` form). Not done: rates (`~0.21/sqrt n` bias observed).
