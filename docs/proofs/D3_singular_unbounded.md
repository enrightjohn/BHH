# D3: singular part and unbounded support (paper proof + Lean plan)

Status: paper proof, nothing typechecked. Numerics in `/tmp/d3num/` (scratch, `python3 -I`, numpy only). Literature citations are from memory and UNCHECKED. Self-derived; the adversarial pass is section 7 (done by the author, not by a separate agent; a fresh critic is still recommended before a prover starts).

Existing results used (names as in the repo): `Dens.tendsto_lawTour_density` / `bhh_density` (density on S), `Dens.lawTour_le_of_coupling` (D-TV, coupling form), `Dens.variance_euclidTourLength_le_gen` (D-Var, any law on S, <= 32), `Dens.ae_tendsto_of_expectation_limit_gen` and `tendsto_L2_of_expectation_limit_gen` (a.s./L2 from the expectation limit, any law on S), `euclidTourLength_comp_le` (G1 monotone), `euclidTourLength_le_succAbove_add` (G2 insertion), `euclidTourLength_append_le` (G3 merge, `+ 2 d(A_i,B_j)`), `euclidTourLength_unitSquare_le` (strip, `4 sqrt m + 4`), `euclidTourLength_cells_le` (G4, `<= sum cells + cellSubaddConst * m`), `euclidTourLength_smul` (scaling), `stepMeasure_eq_dens`, `Dens.IsDens`, `dens`, `sqrtInt`, `integral_sqrt_binomial_ge`, Mathlib `strong_law_ae`, `integrable_one_add_norm`.

## 0. Notation
`Pt = R x R`, `|x|_inf` = Mathlib norm on `Pt` (sup norm). `L` = `euclidTourLength`. `Q_R = [-R,R]^2`. `mu` Borel probability on `Pt`. Lebesgue decomposition `mu = mu_ac + mu_s`, `f = (mu.rnDeriv volume).toReal`, `s = mu_s(Pt)`, `N` a measurable Lebesgue-null set with `mu_s(N^c) = 0` (exists by `MutuallySingular`; then `mu_ac(N) = 0`, so `mu|_{N^c} = f vol`, `mu|_N = mu_s`). `beta` from `bhh_existence`. `lawTour mu n = E L(X_1..X_n)`.

## 1. Statements

**T_A (singular part, compact support).** `mu(S^c) = 0` (S unit square), any `mu` (atoms, singular continuous, mixed). Then `lawTour mu n / sqrt n -> beta * int_S sqrt f`, and for every iid `X_i ~ mu` on any probability space: `L_n/sqrt n -> beta * int_S sqrt f` a.s. and in L2. Hypotheses: none beyond `mu(S^c) = 0`. `s = 1` gives limit 0 (`L_n = o(sqrt n)`); `s = 0` is the existing theorem. Limit uses `f` = a.c. part only, `int_S f = 1 - s`.

**T_A' (any compact square).** Same on `Q_R` (or any compact set, via the bounding square): `L_n/sqrt n -> beta * int sqrt f`. By translation and scaling `x -> (x+R)/(2R)`: `L` scales by `1/(2R)`, `int sqrt f~ = (1/(2R)) int_{Q_R} sqrt f`, so the limit is scale-free. Needs the lemma that the a.c. density of the pushforward is the rescaled `f` (`Measure.map` of an affine equivalence commutes with `rnDeriv`; check Mathlib).

**T_B^- (lower bound, NO moment hypothesis).** Any Borel probability `mu` on `Pt`: a.s. `liminf L_n/sqrt n >= beta * int_{Pt} sqrt f` (value in `[0, infty]`; use `lintegral` of `ofReal sqrt f`, see 7.1). In particular if `int sqrt f = infty`, `L_n/sqrt n -> infty` a.s.

**T_B (unbounded support, moment).** `int |x|^{2+delta} dmu < infty` for some `delta > 0`. Then `int sqrt f < infty`, and `L_n/sqrt n -> beta * int sqrt f` a.s. and in L2 (`E (L_n/sqrt n - c)^2 -> 0`). `f` is the a.c. part; singular part contributes 0 (T_A applied to the truncation).

**T_N (necessity, easy).** If `E|X|^2 = infty` then `limsup L_n/sqrt n = infty` a.s. Proof: `L_n >= 2 max_i |X_i - X_1| >= 2(|X_n| - |X_1|)`; `sum_n P(|X|^2 > K^2 n) = infty` for each K (second Borel-Cantelli, independence), so `|X_n| > K sqrt n` i.o. So `E|X|^2 < infty` is necessary for an a.s. finite limit, and T_B uses `2+delta` (a gap of exactly the borderline `delta = 0`; NOT claimed either way). In dimension d the analogous exponents are `d/(d-1)` and `d/(d-1)+delta` (unverified; Steele / Redmond-Yukich state moment conditions of this type, from memory).

## 2. Proof of T_A

### 2.1 Null-set covering by grid cells
**C1.** `nu` finite Borel measure on `Pt`, `N` Lebesgue-null measurable, `nu(N^c) = 0`, `eps > 0`. Then there are `m >= 1` and a set `Wc` of level-m grid cells (`Fin m x Fin m`, half-open, last cells closed) with `#Wc <= eps m^2` and `nu((union Wc)^c) <= eps` (here `(union Wc)^c` taken in `S`).
Proof: outer regularity of `volume`: open `U ⊇ N`, `vol(U) < eps`. For `m = 2^k` let `W_m` = union of level-m cells contained in `U`. `W_m` increases in k; every point of `U ∩ S` lies in a level-m cell of diameter `<= sqrt2/m` inside a ball in `U` for m large, so `W_{2^k} ↑ U ∩ S ⊇ N ∩ S`; `nu(W_m) -> nu(S)` by continuity from below. Area of `W_m` is `<= vol(U) < eps`, i.e. `#Wc <= eps m^2`.

### 2.2 Deterministic tour bound for points in a few cells
**C2.** Points `y_1..y_k` (any k), each in a cell of `Wc` (level m, `#Wc = r`). Then `L(y) <= 4 sqrt(r k)/m + 4 r/m + cellSubaddConst * m <= 4 sqrt(eps k) + C_1 m`.
Proof: G4 (`euclidTourLength_cells_le`) with c = cell of `y_i`: `L <= sum_{cells} L(y^c) + C m`; cells without points contribute 0; strip bound scaled to a cell of side 1/m: `L(y^c) <= (4 sqrt(k_c) + 4)/m`; Cauchy-Schwarz `sum_c sqrt k_c <= sqrt(r) sqrt(k)`, `r <= eps m^2`; `4r/m <= 4 eps m <= 4m`.
Also trivial: any k points in S: `L <= 4 sqrt k + 4`.

### 2.3 The replacement coupling (null part -> density)
Fix `eps`, take `m, Wc` from C1 with `nu = mu_s`, write `W = union Wc`. Define on `Pt x Pt` (second factor uniform on S, `U`):
`phi(x,u) = x` if `x ∉ N`; `= cellMap(cell(x), u)` (uniform point of the same cell) if `x ∈ N ∩ W`; `= u` if `x ∈ N \ W`.
`kappa = ((mu (x) U).map (x,u) |-> (x, phi(x,u)))`. Marginal 1 is `mu`. Marginal 2 is `nu_eps = dens g` with
`g = f + h`, `h = m^2 * sum_{c in Wc} mu_s(c ∩ N) 1_c + mu_s(N \ W) 1_S`
(`mu|_{N^c} = f vol` and the pushforward of `mu_s|_{c} (x) U` is `mu_s(c) Unif(c)`; the second pushforward is `stepMeasure`, `stepMeasure_eq_dens` gives its density). `int g = (1-s) + s = 1`, `g` measurable, nonnegative, integrable: `IsDens g` always (no case split on `s`).
**C3 (cost of the replacement is sqrt eps).**
`int sqrt g <= int sqrt f + int sqrt h`, and `int sqrt h <= sum_c sqrt(mu_s(c)) / m + sqrt(mu_s(N \ W)) <= sqrt(eps s) + sqrt(eps)` by Cauchy-Schwarz over `#Wc <= eps m^2` cells (`int_c sqrt(m^2 mu_s(c)) = sqrt(mu_s(c))/m`) and `mu_s(N\W) <= eps` (C1). Also `g >= f` so `int sqrt g >= int sqrt f`.
Numerics: `v2_coupling.py`, `mu = .5 Unif + .5 diagonal`: `int sqrt g` vs `int sqrt f + sqrt(eps s)` for m = 4,10,40,200: 0.926/1.061, 0.871/0.931, 0.803/0.819, 0.754/0.757 (bound holds and is nearly tight).

### 2.4 D-TV-null: tour comparison through the coupling
**C4.** For `(X_i,Y_i)` iid `kappa`, index sets by X-membership: `G = {i : X_i ∉ N}`, `D1 = {i : X_i ∈ N ∩ W}`, `D2 = {i : X_i ∈ N \ W}`. On `G`, `Y_i = X_i`. `Y_i` lies in the same cell as `X_i` for `i ∈ D1` (so in `W`), and `Y_i ∈ S` for `i ∈ D2`. Pointwise, by G1 and G3 (two merges, `<= 2 sqrt2` each):
`L(X) <= L(X_G) + L(X_{D1}) + L(X_{D2}) + 4 sqrt2`, `L(X_G) = L(Y_G) <= L(Y)`;
`L(Y) <= L(Y_G) + L(Y_{D1}) + L(Y_{D2}) + 4 sqrt2`, `L(Y_G) = L(X_G) <= L(X)`.
C2 applies to both `X_{D1}` and `Y_{D1}`; `L(.._{D2}) <= 4 sqrt|D2| + 4`. `E sqrt|D1| <= sqrt n` and `E sqrt|D2| <= sqrt(n eps)` (`|D2| ~ Bin(n, mu_s(N\W))`, AM-GM `sqrt x <= (x/t + t)/2`, no Jensen). Hence
`|lawTour mu n - lawTour (dens g) n| <= 8 sqrt(eps n) + C(m)` with `C(m) = 2C_1 m + 8 + 8 sqrt2` (independent of n; empty `D` sets are the trivial cases, handle G3's `Fin a`, `Fin b` nonempty requirement by cases).
This generalises `lawTour_le_of_coupling` (there `W = empty`, error `4 sqrt(n TV) + 7`); the new hypothesis replaces `kappa(x != y) <= s` by "differences occur only on null-set points, which sit in few cells".

### 2.5 Conclusion
`tendsto_lawTour_density`: `lawTour(dens g) n / sqrt n -> beta int sqrt g in [beta int sqrt f, beta (int sqrt f + 2 sqrt eps)]`. With C4: `limsup` and `liminf` of `lawTour mu n/sqrt n` lie in `[beta int sqrt f - 8 sqrt eps, beta int sqrt f + 2 beta sqrt eps + 8 sqrt eps]` for every eps; let eps -> 0. a.s. and L2: `ae_tendsto_of_expectation_limit_gen`, `tendsto_L2_of_expectation_limit_gen` (they need only `mu(S^c) = 0`; variance bound is law-free). QED T_A. T_A' by scaling.
Note both directions come from the same coupling; no separate lower bound argument and no mixture-conditioning (`X^{ac}` given its count) is needed. Rejected alternative: split sample into ac and singular points and condition on counts (needs a new stratification identity, ~400 more lines, and the same covering lemma).
Numerics (`v1_sing.py`, 2-opt heuristic, upper bounds for `L`): `mu = .5 Unif + .5 diagonal`, `L(mixed)/L(ac-only subsample)` = 1.091, 1.070, 1.046 at n = 400, 800, 1600; the absolute difference `L(mixed) - L(ac subsample)` stays about 1.1, 1.1, 1.0 (O(1), not growing like sqrt n), consistent with singular part contributing 0.

## 3. Proof of T_B

### 3.1 Truncation (reduces to T_A')
`R >= 1`. `Y_i = X_i` if `X_i ∈ Q_R`, else `0`. `Y_i` iid with `mu_R = mu|_{Q_R} + mu(Q_R^c) delta_0` (a compact-support law with an atom: T_A' is exactly what is needed). a.c. density of `mu_R` is `f 1_{Q_R}`.
Let `in = {i : X_i ∈ Q_R}`, `out` its complement.
**Lower (deterministic).** `L(X) >= L(X_in)` (G1), and `L(Y) <= L(X_in ∪ {0}) <= L(X_in) + 2 sqrt2 R` (copies of the point 0 are free; one insertion is G2). So `L(X) >= L(Y) - 2 sqrt2 R`. No moment used, hence T_B^-.
**Upper.** `L(X) <= L(X_in) + L(X_out) + 2 d(a,b) <= L(Y) + L(X_out) + C (R + M)`, `M = max_{i<=n} |X_i|_inf` (G3; empty `in`/`out` by cases).

### 3.2 Shell lemma (deterministic, the only new geometry)
**W.** `delta > 0`, `R >= 1`, points `x_1..x_n ∈ R^2`, `out = {|x_i|_inf > R}`. Then
`L(x_out) <= 16 A + 55 M_out`, `A <= (1 - 2^{-delta})^{-1/2} R^{-delta/2} (sum_{i∈out} |x_i|_inf^{2+delta})^{1/2}`, `M_out = max_{out} |x_i|_inf`.
Proof: shells `S_k = {2^k R < |x|_inf <= 2^{k+1}R}`, `k >= 0`, `m_k` points. Shell k fits in a square of side `2^{k+2}R`: tour `<= 2^{k+2}R (4 sqrt m_k + 4) = 16 * 2^k R sqrt m_k + 16 * 2^k R` (strip, scaled). Concatenate the nonempty shells' tours in order (G3), each connector `<= 2 sqrt2 (2^{k+1}R + 2^{k'+1}R)`; each shell is an endpoint of at most 2 connectors: total connector `<= 8 sqrt2 sum_{k nonempty} 2^k R`. `sum_{k nonempty} 2^k R <= 2 * 2^{k_max}R <= 2 M_out`. So `L <= 16 sum_k 2^k R sqrt m_k + (16 + 8 sqrt2) * 2 M_out <= 16A + 55 M_out`, `A = sum_k 2^k R sqrt m_k`.
Cauchy-Schwarz with weights `2^{-k delta}`: `A <= (sum_k 4^k R^2 2^{k delta} m_k)^{1/2} (sum_k 2^{-k delta})^{1/2}`, and `4^k R^2 2^{k delta} m_k <= R^{-delta} sum_{i∈S_k} |x_i|^{2+delta}` since `|x_i| > 2^k R`.
Numerics (`v3_shell.py`): strip tour/(4 sqrt m + 4) <= 0.31 over 2000 random m <= 300 (so the strip constant is slack); on Pareto(2.6) and Gaussian samples (n = 200, 2000; R = 1, 3) the constructive shell tour is below `16A + 55M` (e.g. 674.7 vs 2850) and `A <=` the Cauchy-Schwarz bound (119.7 vs 185.4). This checks the constants, not the strip lemma itself.

### 3.3 a.s. convergence
`p = 2 + delta`, `m_p = E|X|^p < infty`. SLLN (`strong_law_ae`) for the nonnegative integrable variables `|X_i|^p 1{|X_i| > R}` (each fixed `R ∈ N`): a.s. `(1/n) sum_{i<=n,out} |X_i|^p -> m_p(R) := E|X|^p 1{|X|_inf > R}`, and `m_p(R) -> 0`. SLLN for `|X_i|^p`: `M_n^p <= sum_{i<=n} |X_i|^p <= (m_p + 1) n` eventually, so `M_n/sqrt n <= ((m_p+1) n)^{1/p}/sqrt n -> 0` (needs `p > 2`).
Then for each `R ∈ N`, a.s.: `liminf L_n/sqrt n >= beta int_{Q_R} sqrt f` (T_A' on `Y`, lower deterministic bound, `R/sqrt n -> 0`) and
`limsup L_n/sqrt n <= beta int_{Q_R} sqrt f + 16 (1-2^{-delta})^{-1/2} R^{-delta/2} m_p(R)^{1/2} + 0`.
Countable intersection over `R`, then `R -> infty`: `int_{Q_R} sqrt f ↑ int sqrt f` (monotone convergence), the error terms -> 0. Limit `beta int sqrt f`, finite (3.5).
NOTE: Efron-Stein plus Chebyshev along `n = k^2` does NOT work directly here: packing gives `Var L_n <= C E M^2 ~ n^{2/p}`, and `sum_k k^{4/p-2} < infty` needs `p > 4` (see 7.3). The truncation route is why `p > 2` suffices.

### 3.4 L2
`T_n := (L(X) - L(Y))/sqrt n` satisfies `-2 sqrt2 R/sqrt n <= T_n <= (16A + 55 M + C(R+M))/sqrt n`. Using `A^2 <= c_delta R^{-delta} sum_{out}|X_i|^p`: `E A^2/n <= c_delta R^{-delta} m_p(R)` (linearity, no independence), `E M^2/n <= (n m_p)^{2/p}/n = m_p^{2/p} n^{2/p - 1} -> 0` (Jensen for the concave `t^{2/p}` applied to `E sum |X_i|^p`; this is the one place Jensen is used). So `limsup_n ||T_n||_2 <= c R^{-delta/2} m_p(R)^{1/2}`, and `||L(Y)/sqrt n - beta int_{Q_R} sqrt f||_2 -> 0` by T_A'. Triangle inequality in `L2`, `n -> infty` then `R -> infty`. Integrability of `L(X)^2`: `L <= sum_i 2|X_i|` bounded by a constant times `sum |X_i|`, in `L2` since `E|X|^2 < infty`.

### 3.5 `int sqrt f < infty` under the moment hypothesis
`int sqrt f <= (int (1+|x|)^{p} f)^{1/2} (int (1+|x|)^{-p} dx)^{1/2}` (Cauchy-Schwarz), second factor finite iff `p > 2 = finrank` (`integrable_one_add_norm`). Finite second moment alone does NOT suffice: `f ~ r^{-4}/log^2 r` at infinity has `E|X|^2 < infty` and `int sqrt f = infty`; then T_B^- says `L_n/sqrt n -> infty`.

## 4. What is really needed
| Result | Hypotheses | Not needed |
|---|---|---|
| T_A | `mu(S^c) = 0` | density, absolute continuity, atom control |
| T_B^- | none | moment, compact support |
| T_B | `E|X|^{2+delta} < infty` | compact support, density |
| T_N | (conclusion) `E|X|^2 < infty` necessary | |
`bhh_existence` provides the constant; all hypotheses of the existing `bhh_density` family stay as they are (those theorems are not edited).

## 5. Lean effort per step (honest, lines of Lean; new files, no edits)
| Step | Content | Reuse | Lines | Risk |
|---|---|---|---|---|
| A0 | Lebesgue split: `acDens mu`, null set `N`, `mu = f vol + mu|_N`, `IsDens`-style facts, `sqrtIntAC` (use lintegral, 7.1) | `haveLebesgueDecomposition`, `rnDeriv`, `MutuallySingular` | 250 | low-med (junk of `toReal`) |
| A1 | C1 null cover by cells | `exists_isOpen_lt_of_lt`, continuity from below | 300 | med (half-open cells, boundary atoms) |
| A2 | C2 deterministic few-cells bound | `euclidTourLength_cells_le`, strip, scaling, C-S | 350 | med (indexing by subtypes, `euclidTourLengthOn`) |
| A3 | coupling `kappa`, marginals, `g`, `IsDens g` | `stepMeasure_eq_dens`, `Measure.map` | 600 | med-high (measurability of `phi`, law of `Y`) |
| A4 | C3 `int sqrt g <= int sqrt f + sqrt(eps s) + sqrt eps` | `sqrt_add_le`, C-S | 250 | low-med |
| A5 | C4 D-TV-null (pi measure, set bookkeeping, binomial tails of `|D2|`) | clone of `TVCoupling.lean` (187 lines) | 500 | med-high |
| A6 | assembly T_A, a.s./L2 | `*_gen` lemmas | 200 | low |
| A7 | T_A' scaling + translation, `rnDeriv` of affine pushforward | `euclidTourLength_smul` | 400 | med (translation invariance of `L` is new; check) |
| B1 | T_B^- lower bound (truncation, free duplicates) | G1, G2, A7 | 500 | med |
| B2 | shell lemma W | strip, G3 induction over shells, C-S | 700 | high (dyadic bookkeeping, nonempty-shell chain) |
| B3 | a.s. assembly (SLLN, `M_n/sqrt n -> 0`, countable intersection) | `strong_law_ae` | 500 | med |
| B4 | `int sqrt f < infty` | `integrable_one_add_norm` | 150 | low |
| B5 | L2 assembly | `AlmostSureGen` style | 600 | med-high |
| B6 | T_N necessity | Borel-Cantelli 2 | 250 | low (optional) |
Total: T_A about 2900 lines (two swarm-days, plausible), T_B^- plus T_B a.s. about 1900 more, T_B L2 about 600 more, T_N optional.

## 6. Skeleton plan (statements in dependency order)
Stage A (singular, compact): independent of stage B; items 1-3 parallel.
1. `Dens/Split.lean`: `def acDens (mu : Measure Pt) : Pt → ℝ := fun x => (mu.rnDeriv volume x).toReal`; `theorem exists_null_split (mu) [IsProbabilityMeasure mu] : ∃ N, MeasurableSet N ∧ volume N = 0 ∧ mu.singularPart volume Nᶜ = 0 ∧ mu.restrict Nᶜ = (volume.withDensity (fun x => ENNReal.ofReal (acDens mu x)))`.
2. `Dens/NullCover.lean` (C1): `theorem exists_cells_cover {nu : Measure Pt} [IsFiniteMeasure nu] {N} (hN : MeasurableSet N) (h0 : volume N = 0) (hnu : nu Nᶜ = 0) (hS : nu unitSquareᶜ = 0) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, 0 < m ∧ ∃ Wc : Finset (Fin m × Fin m), (Wc.card : ℝ) ≤ ε * m ^ 2 ∧ nu ((⋃ c ∈ Wc, cellSet m c)ᶜ) ≤ ENNReal.ofReal ε` (with `cellSet`, boundary convention fixed once).
3. `Dens/CellsTour.lean` (C2): `theorem euclidTourLength_le_of_mem_cells {m} (hm : 0 < m) (Wc : Finset (Fin m × Fin m)) {k} (y : Fin k → Pt) (hy : ∀ i, ∃ c ∈ Wc, y i ∈ cellSet m c) : euclidTourLength y ≤ 4 * Real.sqrt (Wc.card * k) / m + 4 * Wc.card / m + cellSubaddConst * m`.
4. `Dens/NullCoupling.lean` (C4, pure coupling form, no replacement construction yet): `theorem abs_lawTour_sub_le_of_null_coupling (mu nu : Measure Pt) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] (hmu : mu unitSquareᶜ = 0) (hnu : nu unitSquareᶜ = 0) (kappa : Measure (Pt × Pt)) [IsProbabilityMeasure kappa] (h1 : kappa.map Prod.fst = mu) (h2 : kappa.map Prod.snd = nu) {m} (hm : 0 < m) (Wc) {ε : ℝ} (hε : 0 ≤ ε) (hW : (Wc.card : ℝ) ≤ ε * m ^ 2) (N : Set Pt) (hN : MeasurableSet N) (hdiff : ∀ᵐ p ∂kappa, p.1 ≠ p.2 → p.1 ∈ N) (hcell : ∀ᵐ p ∂kappa, p.1 ∈ N → p.1 ∈ ⋃ c ∈ Wc, cellSet m c → p.2 ∈ sameCell m p.1) (hrest : kappa {p | p.1 ∈ N ∧ p.1 ∉ ⋃ c ∈ Wc, cellSet m c} ≤ ENNReal.ofReal ε) (n : ℕ) : |lawTour mu n - lawTour nu n| ≤ 8 * Real.sqrt (n * ε) + C(m)`.
5. `Dens/NullReplace.lean` (2.3 + C3): `theorem exists_nullReplace (mu) [IsProbabilityMeasure mu] (hmu : mu unitSquareᶜ = 0) {ε} (hε : 0 < ε) : ∃ (m : ℕ) (hm : 0 < m) (Wc) (g : Pt → ℝ) (kappa : Measure (Pt × Pt)), IsDens g ∧ (hypotheses of item 4 for mu, dens g, kappa) ∧ (∀ x, acDens mu x ≤ g x) ∧ sqrtInt g ≤ sqrtInt (acDens mu) + Real.sqrt ε + Real.sqrt ε`.
6. `Dens/General.lean` (T_A): `theorem bhh_density_general {β} (hbeta : Tendsto (fun n => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) (mu) [IsProbabilityMeasure mu] (hmu : mu unitSquareᶜ = 0) : Tendsto (fun n => lawTour mu n / Real.sqrt n) atTop (𝓝 (β * sqrtInt (acDens mu)))` plus the a.s. and L2 corollaries and `bhh_density_general_unconditional`.
Stage B (after A7 scaling): 7. `bhh_general_square` (T_A'). 8. `shell_lemma` (W). 9. `bhh_lower_general` (T_B^-). 10. `bhh_moment_ae`, `bhh_moment_L2` (T_B). 11. (optional) `not_bounded_of_infinite_second_moment` (T_N).
The first five frozen statements for a swarm are items 1-5; items 2, 3 (and 1) are independent, 4 needs only their statements, 5 needs 1-4.

## 7. Adversarial pass (author's re-read; findings and resolutions)
7.1 Junk integrals. `sqrtInt` uses a Bochner integral: if `sqrt f` is not integrable on `Pt` it is `0`, which would make T_B^- false (limit infinity vs 0). Resolution: T_A is on S (`sqrt f` integrable there since `int_S sqrt f <= sqrt(int f)`), and for `Pt` state T_B^- with `lintegral` of `ofReal sqrt f`, and T_B with an explicit `Integrable` conclusion derived from the moment (3.5). Also `rnDeriv.toReal` is `0` where `rnDeriv = infty` (a null set, harmless a.e.).
7.2 Which index sets. First draft compared `X` and `Y` on the set `{X_i != Y_i}`. Replaced by sets defined from `X_i` alone (`G, D1, D2`), because `Y_i = X_i` can hold with probability 0 only, and the pointwise argument needs `Y_i ∈ same cell` for ALL `i ∈ D1`, not just differing ones. Checked: lower direction needs `Y_{D1}` in the same few cells (true by construction), not that `Y_{D1}` is null.
7.3 Variance route fails in the unbounded case for `2 < p <= 4` (3.3 note). Do not let the prover try `chebyshev along k^2` with the packing bound without truncation. The truncation route has no such restriction.
7.4 `L2` of unbounded `L`: need `L(X)^2` integrable before anything; `L <= sum 2|X_i|` (star tour) gives it from `E|X|^2 < infty`. In 3.4 Jensen is genuinely needed once (`E M^2`); it is Mathlib `ConcaveOn` of `t^{2/p}`, not a hidden cost.
7.5 Edge cases: `n = 0, 1` (`L = 0`, `/sqrt 0 = 0` junk; limits are eventual so harmless); `s = 1` (`f = 0`, `g = h`, still `IsDens`; limit 0, the theorem holds as stated); `mu(N∖W) = 0` etc. (the `D2` tail bound degenerates to 0); `in` or `out` empty in G3 (`Fin a` nonempty) handled by cases; cell boundary: atoms of `mu_s` on cell boundaries and on `x = 1` need the half-open/closed-last-cell convention fixed once in `cellSet`, with `cellMap` (existing) consistent with it.
7.6 Measurability: `N` is a measurable representative (from `MutuallySingular`, not an arbitrary null set); `phi` measurable (piecewise on measurable sets); all a.s. statements are over arbitrary `Omega` with iid `X_i` measurable (as in `bhh_density`), so truncated `Y_i` are measurable functions of `X_i`. Independence of `Y_i` from `iIndepFun X`: composition with a fixed measurable map (`iIndepFun.comp`).
7.7 a.s. vs L2: T_A uses the existing machinery whose only input is the expectation limit, so no new a.s. argument. In T_B the a.s. proof and the L2 proof are different (SLLN/countable union vs moment bounds); do not derive L2 from a.s. (no uniform integrability otherwise).
7.8 Constants: `16A + 55M` checked numerically only for consistency with a constructive tour on samples (not a proof); the `+ C(R + M)` connector constant in 3.1 is unspecified (`2 d(a,b) <= 2 sqrt2 (R + M)`-type), harmless. `C(m)` in C4 depends on m only, and `m` depends on `eps` only, so `C(m)/sqrt n -> 0`.
7.9 What I could not verify. (i) The literature claims (Steele 1981 Ann. Probab. for compact support with singular part contributing 0; Redmond-Yukich 1994 and Yukich's 1998 LNM book for moment conditions; Steele 1988 for power-weighted MST) are from memory, unchecked. (ii) T_N is proved on paper only; the numerics for tail index 1.5 vs 2.5 vs 3 (`v5_mst.py`, MST/sqrt n at n = 500, 2000, 8000: 16.2, 26.2, 22.9 / 4.1, 5.0, 5.5 / 3.2, 3.7, 4.0) are noisy and do not separate "diverges" from "slowly converges", so they are NOT evidence. (iii) Gaussian check (`v4_gauss.py`): `L_n/(sqrt n * beta_hat)` with `beta_hat` from uniform 2-opt, ratio 4.66-4.82 vs the prediction `int sqrt f = 2 sqrt(2 pi) = 5.013`; the shortfall (about 5%) is consistent with slow tail/boundary convergence and heuristic-tour bias but is not a verification. (iv) the borderline `p = 2` with `int sqrt f < infty`: unknown to me whether true; the proof gives nothing there. (v) Mathlib availability of: `rnDeriv` of an affine pushforward (A7), `exists_isOpen_lt_of_lt` form for Borel null sets, translation invariance of `euclidTourLength` (probably a short new lemma).
7.10 Open recommendation: before the swarm starts A3/A5, run a fresh critic on 2.3-2.4 (coupling law of `Y` and the pointwise G3 bookkeeping), the only place where an off-by-one in the bound could hide, and on W (3.2).

## 8. Verdict
(a) singular part, compact support: feasible for a swarm, about 2900 lines, mostly reusing proven D-TV style machinery; the new ideas are two small deterministic/measure lemmas (null cover by cells, few-cells tour bound). (b) unbounded support: feasible after (a); lower bound T_B^- with no moment hypothesis is cheap once scaling exists; a.s. T_B with `2+delta` moments adds about 1900 lines with the shell lemma as the one hard deterministic piece; L2 adds about 600. Sharp moment condition (`p = 2`) not attempted.
