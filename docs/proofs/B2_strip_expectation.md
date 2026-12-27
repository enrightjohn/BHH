# B2: strip expectation route, `β <= 2/sqrt 3` (1.1547) and `β <= (4/3)^(1/4)` (1.0746)

Status: paper proof, no Lean written. Scratch checks: `docs/proofs/B2_checks/{check,bounds}.py` (`python3 -I`, numpy only; copies of `/tmp/b2`).
Independence: nothing here uses `TourGeomAux_strip.lean`, `euclidTourLength_unitSquare_le`, `expectedTourLength_le_strip`. The only external input is the existing limit `a_n/sqrt n -> β` (`Beta.tendsto_expectedTourLength_of_isBHHConstant`, itself strip-free).

## 0. Verdict

* Both are achievable with a provable Lean plan. The proof is POISSON-FREE and BINOMIAL-FREE: strip occupancies `N_j` are never conditioned on; they enter only through "the other `n-2` iid points all avoid a region" probabilities `(1 - w t)^(n-2)`.
* L1 form: `limsup a_n/sqrt n <= 1/c + c/3`, optimum `c^2 = 3`, value `2/sqrt 3 = 1.1547`.
* Jensen/Cauchy-Schwarz form: `limsup a_n/sqrt n <= sqrt(2/c^2 + c^2/6)`, optimum `c^2 = 2 sqrt 3`, value `sqrt(2/sqrt 3) = (4/3)^(1/4) = 1.074570`. Cleaner than expected: ONE global Cauchy-Schwarz with an exactly deterministic edge count `M = n + k` (no Jensen over the Binomial counts, no variance, no Dirichlet law; the gap second moment comes from a region-avoidance integral).
* Finite-n statement (usable as a replacement of `expectedTourLength_le_strip`): for `n >= 3`, `k >= 1`, `w = 1/k`: `E L_n <= sqrt((n+k)(A_{n,k} + H_{n,k})) + 1 + sqrt 2` with explicit `A, H` (section 4); with `k = ceil(sqrt n / c)` this is `(4/3)^(1/4) sqrt n + O(1)` (numerically `+~3` at `n = 10^6`).
* Estimate: L1 route 1500-2100 Lean lines, Jensen route 1900-2600 (more than the scout's 900-1500: the sorted-walk bookkeeping is the dominant cost, see section 8). Recommendation: build the common core, take L1 first (cheap milestone), then the horizontal second moments.

## 1. Setup and notation

`n >= 3` iid uniform points `p_i = (X_i, Y_i)` in `[0,1]^2` (`unitSquarePi n`, `μ = unitSquareMeasure`). Integer `k >= 1`, `w = 1/k`.
* strip index `s(p) = min(floor(k Y), k-1)` (the clip only matters on a null set); centre `c_j = (j + 1/2) w`.
* orientation: `τ_j(x) = x` for `j` even, `1 - x` for `j` odd. For a real point `τ_i := τ_{s_i}(X_i) ∈ [0,1]`.
* virtual points per strip `j`: start `S_j` with `τ = 0`, end `E_j` with `τ = 1`, both at height `c_j` (x-coordinate: `S_j = (0,c_j)`, `E_j = (1,c_j)` for `j` even; swapped for `j` odd). All lie in the unit square.
* `D` = the full-measure event "`p_i ∈ [0,1]^2` and `X_a ≠ X_b` whenever `a ≠ b` and `s_a = s_b`" (diagonal of `ℝ^2` is Lebesgue-null; ~40 Lean lines).

**Successor pairs `P(p)`** (on `D`), a set of ordered pairs of augmented points, all inside one strip `j`:
* RR: real `a,b` with `s_a = s_b = j`, `τ_a < τ_b`, and no real `c` with `s_c = j`, `τ_a < τ_c < τ_b`.
* SR: `(S_j, b)`, `b` real with `s_b = j` and no real `c` in strip `j` with `τ_c < τ_b`.
* RE: `(a, E_j)`, `a` real in strip `j`, no real `c` in strip `j` with `τ_c > τ_a`.
* SE: `(S_j, E_j)` if strip `j` has no real point.
Each pair carries `Δτ = τ_b - τ_a >= 0` and `Δy = Y_b - Y_a` (virtual `Y = c_j`); `d(a,b) = sqrt(Δτ^2 + Δy^2)` is the Euclidean length (orientation flips the sign of `Δx` only).

**Fact C (count).** On `D`, `|P| = n + k` (strip `j` with `m_j` real points contributes the `m_j + 1` consecutive pairs of `S_j, x_(1), ..., x_(m_j), E_j`; `Σ m_j = n`).
**Fact T (telescoping).** On `D`, `Σ_{P} Δτ = k` (each strip telescopes `0 -> 1`).

## 2. Deterministic lemma (D)

**Lemma D.** On `D`: `L(p) <= Σ_{(a,b) ∈ P} d(a,b) + (k-1) w + sqrt 2`  (`(k-1)w = 1 - w < 1`).

Proof. Augmented family `q` of `N = n + 2k` points. Sort by the key `(s, τ)` lexicographic with virtual keys `(j, -1)` for `S_j` and `(j, 2)` for `E_j`; keys are pairwise distinct on `D`. In the sorted cyclic order the edges are:
(a) consecutive points of the same strip: exactly the pairs of `P`;
(b) `E_j -> S_{j+1}`, `j < k-1`: both have the same x-coordinate (`E_j` ends at the side where strip `j+1` starts, by orientation parity) so the length is `c_{j+1} - c_j = w`; there are `k-1` of them;
(c) the wrap edge `E_{k-1} -> S_0`: both in the unit square, length `<= sqrt 2`.
The cyclic order is a permutation `σ` of the augmented index set, so `L(q) <= cycleLength(σ)` (definition of the optimum). The real points are an injective subfamily, so `L(p) <= L(q)` by `euclidTourLength_comp_le` (shortcutting: the triangle inequality is already inside that lemma). Summing (a)-(c) gives the claim. ∎

Two corollaries (pointwise on `D`):
* (CS) `Σ_P d <= sqrt( (n+k) Σ_P d^2 )`, with `Σ_P d^2 = Σ_P (Δτ^2 + Δy^2) =: Z`. (Cauchy-Schwarz, `|P| = n + k` exactly.)
* (L1) `Σ_P d <= Σ_P Δτ + Σ_P |Δy| = k + V`, `V := Σ_P |Δy|`.

## 3. Distributional facts (what is exact, what is bounded)

All EXACT, none asymptotic.

**F0 (region avoidance).** For measurable `R ⊂ Pt` and `m` iid uniform points, `P(no point in R) = (1 - μ(R))^m` (`Measure.pi_pi`, same technique as `ClarkEvans.pi_tail`).

**F1 (pair formula).** For measurable `F >= 0` on `Pt × Pt` and a measurable family of regions `R(u,v)`:
`E Σ_{a ≠ b} F(p_a,p_b) · 1[∀ c ∉ {a,b}: p_c ∉ R(p_a,p_b)] = n(n-1) ∫∫ F(u,v) (1 - μ R(u,v))^{n-2} dμ(u) dμ(v)`.
One-point version: `E Σ_a F(p_a) 1[∀ c ≠ a: p_c ∉ R(p_a)] = n ∫ F(u)(1 - μ R(u))^{n-1} dμ(u)`.
Proof: exchangeability by peeling coordinates (`measurePreserving_piFinSuccAbove`, twice, as in `integral_nnDist_eq`), then F0 with `integral_fintype_prod_eq_prod` for the product of indicators over the remaining `n-2` coordinates (Fubini).

**F2 (region measure).** For `s(u) = s(v) = j`, `τ(u) < τ(v)`, `R(u,v) = {q: s(q)=j, τ_j(q_1) ∈ (τ(u), τ(v))}` has `μ R = w (τ(v) - τ(u))` (strip of height `w` times an x-interval; orientation `x -> 1-x` preserves Lebesgue measure). Similarly `μ{q: s(q)=j, τ_j(q_1) < τ} = w τ` (SR), `w(1-τ)` (RE), `μ{s(q)=j} = w` (SE).

**F3 (strip moments).** Given `s_a = s_b = j`, `Y_a, Y_b` are iid uniform on the strip, independent of `(τ_a, τ_b)` which are iid uniform on `[0,1]`; `P(s_a = s_b) = k w^2 = w`. Hence `E(Y_a - Y_b)^2 = w^2/6`, `E|Y_a-Y_b| = w/3`, and `∫∫_{same strip} (y-y')^2 = k w^4/6 = w^3/6`, `∫∫_{same strip}|y-y'| = w^2/3`. Single point: `∫_{all strips} (y - c_{s(y)})^2 dy = k w^3/12 = w^2/12`, `∫ |y - c_{s(y)}| dy = k w^2/4 = w/4`. (Interval integrals of polynomials, `k` strips summed.) And `∫∫_{0<τ<τ'<1} g(τ'-τ) = ∫_0^1 (1-t) g(t) dt`.

**What is not needed:** the law of the counts `N_j`, order-statistic densities, Dirichlet spacings, Poisson approximation.

## 4. Expectations of `Z` and `V` (all exact formulas, then closed bounds)

Apply F1/F2/F3 type by type (`I_m(g) := ∫_0^1 g(t)(1-wt)^m dt`).

`E Z = A + H`, where
* `A = E Σ_P Δτ^2 = n(n-1) w ∫_0^1 (1-t) t^2 (1-wt)^{n-2} dt + 2n ∫_0^1 τ^2 (1-wτ)^{n-1} dτ + k (1-w)^n`   (RR; SR + RE; SE with `Δτ = 1`).
* `H = E Σ_P Δy^2 = n(n-1) (w^3/6) ∫_0^1 (1-t)(1-wt)^{n-2} dt + 2n (w^2/12) ∫_0^1 (1-wτ)^{n-1} dτ`.
`E V = n(n-1)(w^2/3) J_1 + 2n (w/4) J_2` with `J_1 = ∫_0^1 (1-t)(1-wt)^{n-2}dt`, `J_2 = ∫_0^1 (1-wτ)^{n-1} dτ` (the single-point strip sum `k w^2/4 = w/4` already includes the `k` strips).

Closed bounds for `n >= 3`, using `0 <= (1-u)^m <= e^{-mu}` on `[0,1]` and `∫_0^∞ t^r e^{-λt} = r!/λ^{r+1}` (`integral_rpow_mul_exp_neg_mul_Ioi`):
* `∫_0^1 t^2 (1-wt)^{n-2} <= 2/((n-2)^3 w^3)`, `∫_0^1 τ^2 (1-wτ)^{n-1} <= 2/((n-1)^3 w^3)`, `J_1 <= 1/((n-2) w)`, `J_2 <= 1/((n-1) w)`, `(1-w)^n <= e^{-n/k}`.
* `A <= A* := 2 k^2 n(n-1)/(n-2)^3 + 4 n k^3/(n-1)^3 + k e^{-n/k}`.
* `H <= H* := n(n-1) w^2/(6(n-2)) + n w/(6(n-1))`.
* `E V <= V* := n(n-1) w/(3(n-2)) + n/(2(n-1))`.
Checked numerically (`bounds.py`): exact `A, H` (quadrature) and simulated `E Σ Δτ^2`, `E Σ Δy^2` agree to the printed digits (e.g. `n=20000, k=76`: `A = 0.5754` sim 0.58, `H = 0.5771` sim 0.576), and `A* >= A`, `H* >= H` at `n = 100..20000`.
Asymptotics for `k ~ sqrt n / c`: `A* -> 2/c^2`, `H* -> c^2/6`, `V*/sqrt n -> c/3`.

## 5. Main inequalities and constants

**Theorem J (finite n).** `n >= 3`, `k >= 1`: `E L_n <= sqrt((n+k)(A* + H*)) + 1 + sqrt 2`.
Proof. On `D` (a.e.), `L <= Σ_P d + (1 - w) + sqrt 2` (Lemma D) and `Σ_P d <= sqrt((n+k) Z)` (CS). Elementary AM-GM instead of Jensen: for any `λ > 0`, `sqrt x <= (x/λ + λ)/2`; integrate: `E sqrt((n+k)Z) <= ((n+k) E Z/λ + λ)/2`; take `λ = sqrt((n+k) E Z)`. The right side is bounded and measurable (finite sum of products of indicators of measurable sets and sqrt of polynomial), so `integral_mono` applies; `E Z = A + H <= A* + H*`. ∎

**Theorem L (finite n).** `E L_n <= k + V* + 1 + sqrt 2` (from Lemma D, (L1), Fact T, `E V <= V*`).

**Limits.** Let `k_n = ceil(sqrt n / c)`, so `k_n / sqrt n -> 1/c`.
* J: `(n + k)(A* + H*)/n -> 2/c^2 + c^2/6`, so `limsup a_n/sqrt n <= sqrt(2/c^2 + c^2/6)`. Derivative: `d/d(c^2)` of `2/c^2 + c^2/6` vanishes at `c^4 = 12`, `c^2 = 2 sqrt 3 = 3.4641`, `c = 1.8612`; there `2/c^2 = c^2/6 = 1/sqrt 3`, total `2/sqrt 3`, bound `sqrt(2/sqrt 3) = (4/3)^(1/4) = 1.074570`.
* L: `(k + V* + C)/sqrt n -> 1/c + c/3`, minimised at `c^2 = 3`: `2/sqrt 3 = 1.154701`.
Each is a `limsup` bound on `a_n/sqrt n`; with `a_n/sqrt n -> β` (Beta.tendsto_expectedTourLength_of_isBHHConstant) we get `β <= (4/3)^(1/4)` resp. `2/sqrt 3` by `le_of_tendsto_of_tendsto` (pattern of `Beta.le_two_of_isBHHConstant`, but simpler: no increment lemma).
Also a finite-n corollary: `E L_n <= (4/3)^(1/4) sqrt n + C_2` for `n >= n_0`, `C_2` explicit ~ 4 (`bounds.py`: bound/`sqrt n` = 1.0845, 1.0777, 1.0749 at `n = 10^5, 10^6, 10^8`; absolute excess about `1 + sqrt 2` plus an `O(1)` term).

## 6. Finite-n handling (occupancy, boundary, small cases)

* Occupancy: strip counts are never used. The Binomial law appears only through `(1 - w t)^{n-2}`, exactly the probability that the other points miss the band between two points. Empty and singleton strips are covered by the same definition of `P` (SE pairs; SR = RE = the lone point), so no case split `n_j = 0, 1`.
* Boundary: handled by the virtual start/end points. The horizontal gaps then sum to exactly `1` per strip (L1), or are the exactly `m_j + 1` gaps of Jensen. Their contribution to `E Σ Δτ^2` is `<= 4k^3/n^2 + k e^{-n/k} = O(n^{-1/2})`, to `E V` it is `<= 1/2 + o(1)`; the vertical connectors (`k-1` of length `w`) and wrap edge are `< 1 + sqrt 2` total.
* Strip-count integrality: `k` is a free integer parameter (no parity needed; the wrap edge is bounded by `sqrt 2` regardless). The `ceil` costs `k/sqrt n -> 1/c` only.
* `n >= 3` only because of the exponent `n-2`; small `n` irrelevant for `limsup`.

## 7. Verification (python, exact scheme, `python3 -I`, numpy)

`check.py` simulates the exact strip scheme (virtual points, snake, closing edge) with `k` even `~ sqrt n / c`, `c^2 = 2 sqrt 3`. Results (`E` over reps, divided by `sqrt n`):

| n | k | walk with virtual pts | shortcut (real) tour | proven finite-n bound (Thm J, exact A,H) | closed bound (A*,H*) |
|---|---|---|---|---|---|
| 2000 | 24 | 0.9711 | 0.9537 | 1.1307 | 1.1482 (k=25) |
| 5000 | 38 | 0.9537 | 0.9428 | 1.1103 | |
| 10000 | 54 | 0.9451 | 0.9371 | 1.1000 | 1.1062 (k=54) |
| 20000 | 76 | 0.9386 | 0.9331 | 1.0926 | 1.0968 (k=76) |

Every simulated value is below its bound; sim `E Σ Δτ^2 = 0.57-0.58`, `E Σ Δy^2 = 0.576-0.579` vs the claimed `2/c^2 = c^2/6 = 0.5774`. `Σ|Δτ| = k` and the edge count `n+k` are asserted in the simulation. The L1 pieces: sim `E Σ(|Δx|+|Δy|)` 51.91 (n=2000) vs predicted upper `k + nw/3 + kw/2 = 52.28`; 115.98 vs 116.23 (n=10000). Optimal parameters recomputed numerically: Jensen `c^2 = 3.4641`, L1 `c^2 = 3.0000`. Limits of the closed bounds: `1.0749` at `n = 10^8`, `1.0746` at `10^10` (Jensen); L1 `1.1547` at the L1-optimal `c`. The proven bound is valid but slack against the simulated value (0.93-0.94): the gap `1.0746 - 0.9213` is the price of `E sqrt <= sqrt E` (see section 10).

## 8. Reuse from the existing Lean development (names grepped)

* Tour API (`Defs.lean`, `TourGeom.lean`): `euclidTourLength`, `cycleLength`, `euclidTourLength_le_cycleLength` (L <= cyclic order), `euclidTourLength_comp_le` (G1, real subfamily of the augmented family), `euclidTourLength_comp_equiv` (reindex by the sorting permutation), `measurable_euclidTourLength`, `euclidTourLength_le_mul_sqrt_two`, `memLp_euclidTourLength`/`integrable_euclidTourLength` (integrability of `L`).
* Probability: `unitSquarePi`, `unitSquareMeasure`, `unitSquareMeasure_eq_restrict`, `ae_mem_unitSquare_pi`; peeling points: `measurePreserving_piFinSuccAbove` usage in `integral_nnDist_eq` (template for F1); `ClarkEvans.pi_tail` (template for F0: `Measure.pi_pi`, `ENNReal.toReal_prod`, `probReal_compl_eq_one_sub`); `integral_stratum_marginal` and `measurePreserving_piEquivPiSubtypeProd` (subset marginals); `unitSquarePi_map_comp` (marginals along injective reindex).
* Limit: `Beta.tendsto_expectedTourLength_of_isBHHConstant`, `expectedTourLength` (def: `∫ L ∂(unitSquarePi n)`).
* Mathlib: `Tuple.sort` / `Tuple.monotone_sort` (stable sort of a keyed family), `integral_fintype_prod_eq_prod`, `integral_rpow_mul_exp_neg_mul_Ioi`, `Real.add_one_le_exp` / `Real.one_sub_le_exp_neg`.
* NOT reused: `TourGeomAux_strip`, `expectedTourLength_le_strip`, `euclidTourLength_unitSquare_le`, `CellSubadd` snake (grid-cell machinery, different tour; could serve as a style guide only), `Stratify` (2D cells; not needed).
* Add the new theorem to `docs/proofs/strip_independence_check.lean` (axiom/dependency check that nothing imports the ported lemma).

## 9. Step list in dependency order (honest Lean-line estimates)

Common core:
1. `strip`, `τ`, augmented family, key type `ℕ ×ₗ ℝ`, `D` event, a.e. distinctness. (200)
2. Successor-pair set `P` (explicit predicates, no sorting) and Fact C (`|P| = n+k` on `D`) and Fact T. (350)
3. Lemma D: sort the augmented family by `Tuple.sort`, classify cyclic edges into (a)/(b)/(c), identify type-(a) edges with `P`, bound by `L`. Hardest bookkeeping (index arithmetic, the bijection sorted-adjacent ↔ successor-in-strip). (450-600)
4. F0/F1: region avoidance and the pair/one-point formula (generic over `F`, `R`). (300-400)
5. F2/F3: region measures, strip moment integrals, the `(1-t)` reduction `∫∫_{τ<τ'} g(τ'-τ)`. (250)
6. 1-D integral bounds: `(1-wt)^m <= e^{-mwt}`, `∫ t^r e^{-λt}`, giving `J_1, J_2` and (for J) the `t^2` ones. (L1: 80, Jensen: +150)
L1 milestone (`β <= 2/sqrt 3`):
7. Theorem L assembled (Lemma D + Fact T + `E V <= V*`), `k_n = ceil(sqrt n / sqrt 3)`, limit glue and `β <= 2/sqrt 3`. (250)
   Subtotal 1 -- 7: about 1900 (range 1500-2100).
Jensen increment (`β <= (4/3)^(1/4)`):
8. Horizontal/vertical square moments (`A`, `H` type by type) and the SR/RE/SE exact terms. (+250)
9. CS + AM-GM step, Theorem J, limit with `c^2 = 2 sqrt 3`. (+200)
   Subtotal incl. Jensen: about 2300 (range 1900-2600).
Reduce risk by proving steps 2-3 and F1 first against a toy statement (e.g. `E |P| = n + k`, tests the whole machinery).

## 10. Risks

1. Step 3 (sorted augmented walk): `Tuple.sort` permutation vs cyclic `finRotate` indexing vs key-successor; the largest slippage risk (+/-300 lines). Mitigation: state edges as "`q_{i+1}` is the key-successor of `q_i`" lemma once, generic in a linear order, then specialise.
2. F1 with labelled pairs: reindexing `Fin n ≃ {a,b} ⊔ rest`; mitigated by two uses of `measurePreserving_piFinSuccAbove` (as in `integral_nnDist_eq`) and a sum over labels via exchangeability, not by explicit combinatorics.
3. Measurability of `Z`, `V`, `G` as functions on `Fin n → Pt` (finite sums of indicators of `<`, `=` comparisons of measurable functions): routine but verbose (`measurableSet_lt`).
4. Null-set bookkeeping (`D`, the Y=1 clip, `τ = 0/1` real points coinciding with virtual coordinates; keys avoid ties by the `-1`, `2` sentinels, so only real-real X ties need `D`).
5. Closed-form `ℝ` calculus: `∫ t^2 e^{-λt}`, `A*`, `H*` algebra with `(n-1)^3` etc. Mitigation: only the `limsup` is needed, so a looser `n >= 4` and `A <= (2+ε)k^2/n` form for large `n` suffices, no need for the exact `A*`.
6. The exact strip constant (0.9213) is out of reach of this route (`E sqrt` of a non-degenerate pair); not a risk to 1.0746.

## 11. Adversarial re-read (findings)

* G1: the real tour is `<=` the augmented walk requires every virtual point be an honest point of the plane: yes (all in the unit square), so the wrap edge `<= sqrt 2` is justified; `(c_j)` lies strictly inside the strip even for the clipped top strip.
* G2: `|P| = n + k` needs distinct keys within a strip (else a point can have several successors): `D` is a genuine a.e. event; the Cauchy-Schwarz constant `n+k` is deterministic only on `D`. OK since the bound is integrated over `D` a.e.
* G3: pair labelled sum has `n(n-1)` ordered pairs but the region `τ_a < τ_b` keeps one orientation, so each unordered adjacent pair counted once; the integral `∫_0^1 (1-t)(...)` carries the `(1-t)` factor from `{τ < τ'}`. Verified against simulation (`A`, `H` agree), so no factor-2 slip.
* G4: `E Σ Δτ^2` is `O(1)` (about 0.577), not `O(n)`; the full-tour scale comes from `M = n + k` in Cauchy-Schwarz. Not a gap, but easy to misread: the bound is `sqrt(M · (A+H))`, `A + H = O(1)`.
* G5: Jensen is replaced by AM-GM with `λ = sqrt((n+k)E Z)`, valid because `E Z > 0` (take `n >= 3`).
* G6: the `(1 - t) ` factor and `(1-w t)^m <= e^{-m w t}` need `w t <= 1`: true since `t <= 1`, `w <= 1`. The `∫_0^1 <= ∫_0^∞` step uses a nonnegative integrand. The factor `(1-t) <= 1` is dropped in the closed bounds (loss negligible: `t ~ 1/(nw)`).
* G7: nothing about `a_n/sqrt n -> β` is assumed beyond the existing, strip-free limit lemma; `limsup <= (4/3)^(1/4)` plus the limit gives `β <= (4/3)^(1/4)`. For `IsBHHConstant β` one uses `Beta.tendsto_expectedTourLength_of_isBHHConstant` (no `β <= 4` conjunct).
* G8: the finite-n numeric bound (1.09 at `n = 20000`) is far above the simulated 0.93; this is not a gap, but the finite-n `C1 sqrt n + C2` form has `C1 = 1.0746` only asymptotically (i.e. `E L_n <= 1.0746 sqrt n + C_2` with `C_2` approximately 4, which should be re-derived once `A*, H*` are fixed in Lean; if a clean statement is wanted, state `E L_n <= 1.2 sqrt n + 5` for all `n >= 3` after a numeric check of the closed form over `n >= 3`, or just the limsup).
* G9: not checked by computation: the Lean-level claim `|P| = n+k` and the cyclic-edge classification (only the numerical edge count `n + k` and `Σ|Δτ| = k` are asserted by the simulation). They are straightforward combinatorially but are the first things to test in Lean (risk 1).
* G10: I did not find a mathematical gap. Open point: choose between stating the final theorem as `limsup` (cleaner) or as `E L_n <= C_1 sqrt n + C_2` for all `n`; the `limsup` suffices for `β`.
