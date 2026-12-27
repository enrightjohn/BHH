# REVIEW_BS: adversarial statement review, strip-expectation batch (`BHHLean/BetaStrip/`)

Scope: `BetaStrip/{Index,Walk,Count,Pairs,Region,Moments,L1,Jensen,Main}.lean`, `B2_strip_expectation.md`, `B2_REVIEW.md`, `SKELETON_BS.md`.
`lake build BHHLean.BetaStrip.Main` passes (log `/tmp/bs_build.log`, only `declaration uses sorry`). 52 sorries counted by file: Index 4, Walk 11, Count 3, Pairs 5, Region 7, Moments 12, L1 4, Jensen 4, Main 2 (matches the skeleton).
Scratch (independent python, `python3 -I`, numpy only): `docs/proofs/B2_checks/revBS_{walk,moments,bridge}_check.py` (copies of `/tmp/revBS`).
Pretty-printed with `pp.coercions`: every `n - 1`, `n - 2` outside an exponent is `(↑n - 1)`, `(↑n - 2)` in ℝ; ℕ subtraction occurs only as exponents `n-1`, `n-2` under `1 ≤ n` / `2 ≤ n`.

**Verdict: all 52 sorry-statements are TRUE as stated, well-typed, and usable by the proved glue. No fixes made.** The final theorems follow from the sorry statements as written and are not vacuous (every sorry statement was also checked on its own, none is false). Two honest caveats below (textual import; `sorryAx` in the closure).

## Independent recomputations

* Lemma D chain (`revBS_walk_check.py`): 1500 random instances, `n = 0..7`, `k = 1..5`, four sampling modes (uniform; points on a 3x3 grid with many duplicates, `y in {0, 1/2, 1}`; points on strip boundaries `y = j/k`; corners), plus 300 instances with points OUTSIDE the square (`y < 0` and `y > 1`, strip clipped). Asserted every time: sorted augmented walk `>=` brute-force optimal tour `L(p)`; `L(p) <= succSum dEdge + (1 - 1/k) + sqrt 2`; successor-pair count `= n + k` (also with duplicates and outside the square); `Σ|Δτ| = k` (inside the square); each connector `E_j -> S_{j+1}` has plane length exactly `1/k`; wrap `<= sqrt 2`; each within-strip edge has plane length `sqrt(Δτ² + Δy²)`; pointwise L1 `L <= k + V + 1 + sqrt 2` and pointwise J `L <= sqrt((n+k) Z) + 1 + sqrt 2`. Zero violations.
* Bridge (`revBS_bridge_check.py`): `succSum = pairSum + startSum + endSum + emptySum` (literal transcription of the Lean definitions) on 500 instances, also with points outside the square (so the bridge needs `NoTies` only, no square, as stated); with a tie `τ_a = τ_b` the identity fails (succ 3, edge 4), so `hD` is necessary.
* Constants: `Σ` of per-strip `τ`-gaps `= k` and edge count `n + k` (above); L1 limit `1/c + c/3` is minimised at `c² = 3.0000` with value `1.154701 = 2/sqrt 3`; Jensen limit `sqrt(2/c² + c²/6)` minimised at `c² = 3.464101 = 2 sqrt 3` with value `1.074570 = (4/3)^(1/4)`; the finite closed forms `bL`, `bJ` at `n = 10^10` with `k = ceil(sqrt n / c)` equal the limits to 4 digits for `c = 1, sqrt 3, sqrt(2 sqrt 3)`.
* Moments (`revBS_moments_check.py`, MC 600-2000 reps, `(n,k)` from `(3,1)` to `(200,10)`): MC `E V`, `E Z` match the exact closed forms of `integral_Vsum_eq`, `integral_Zsum_eq` (quadrature) within 1 sigma at every pair; `J1, J2, K2, K2'` bounds, `E V <= V*`, `E Z <= A* + H*` hold at every pair including `n = 3`, `k = 1, 2`. Brute-force `E L_n` (n = 3..7) lies far below both finite-n bounds.

## Verdict table

| Sorry | Edge cases checked | Result |
|---|---|---|
| `Phi_measurePreserving` (all `k : ℕ`) | `Phi` = identity on even strips, `x ↦ 1-x` on odd; maps the square to itself, involution; `k = 0`: `strip 0 y = 0`, identity; measure is restricted Lebesgue so points outside the square are irrelevant | true |
| `augIdx_injective` | `inl i ↦ i < n`, `inr (j,b) ↦ n + 2j + [b]`; disjoint ranges, `2j+b` injective | true |
| `augKey_injective`, `augGKey_injective` | `idx` is the last lex component and injective, so the whole key is (no hypothesis on `q`: ties in `τ` broken by `idx`, `τ` of real points may be anything) | true |
| `exists_sorted_equiv` | empty `ι`: `Fin 0 ≃ ι`, `StrictMono` vacuous; otherwise `Finset.orderIsoOfFin` of the image | true |
| `cycle_sum_split` | `m = 1`: LHS `g 0 0`, RHS empty sum `+ g 0 0`; `m = 2`; general `finRotate` | true |
| `sum_isSucc_reindex` | injective key, `e` strictly monotone, so `IsSucc (e i) (e j) ↔ j = i+1`; `card = 0` both sides 0 | true |
| `sorted_endpoints` | `0 < card`; `lo`, `hi` are key-minimal/maximal so equal `e 0`, `e (card-1)` by strict monotonicity (uses injectivity of `key ∘ e`, which `he` gives) | true |
| `isSucc_augGKey_iff` (`k ≥ 1`) | all strips nonempty (virtual `S_j`, `E_j`, `j < k`), real strips `≤ k-1` by the clip, `y < 0` strip 0; last of strip `j` is `E_j` (rank 2 unique), first of `j+1` is `S_{j+1}` (rank 0 unique); `k = 1`: no connectors | true |
| `succ_sum_split` | the two disjuncts are disjoint (same strip vs `j ≠ j+1`) | true |
| `augGKey_endpoints` | min is `S_0`, max is `E_{k-1}` (needs `k ≥ 1` for the clip); no tie possible with reals (rank) | true |
| `euclidDist_augPtP_same_strip` | holds for ALL `q` (not only `q = Phi ∘ p`): both points of a strip get the same reflection so `|Δx| = |Δτ|`; virtual `Phi (0, cen j)` has strip `j` (`strip_cen`) | true |
| `connector_dist` | `E_j`, `S_{j+1}` have equal plane `x` (parity), `Δy = 1/k`, so `sqrt(0 + (1/k)²) = 1/k`; independent of `q` | true |
| `wrap_dist_le` | both endpoints in the square (virtual points, `cen_mem`); `k = 1`: length 1 `<= sqrt 2` | true |
| `connector_sum_le` | actually `=`: `(k-1)/k = 1 - 1/k`; `k = 1` empty sum `0 <= 0` | true (stated `≤`, fine) |
| `succSum_one` (no square, no `NoTies`) | count is `n + k` for ALL `q`: keys injective, each strip of `m_j + 2` points has `m_j + 1` successor pairs, `Σ m_j = n` since strip `< k`; `n = 0`: `k`; ties and outside-square points tested | true |
| `succSum_abs_tau` (`hq` needed) | `τ ∈ [0,1]` so `Δτ ≥ 0` between S, reals sorted by `τ`, E: telescopes to `1` per strip; false without `hq` (rank order not `τ` order), hypothesis present | true |
| `succSum_dEdge_le` | Cauchy-Schwarz over the index set of successor pairs, `dEdge = sqrt(t²+u²)`; all `q` | true |
| `ae_noTies` | `n = 0, 1` trivial; `(q a).1 = (q b).1` is null for `a ≠ b` (any `k`) | true |
| `succSum_eq_edgeSum` (`hD` needed) | needs `NoTies` only (python: identity holds also outside the square, fails with a tie); SR=RE=lone point when strip has 1 real; SE when strip empty; strip index uses the same clip | true |
| `measurable_edgeSum` | finite sums of indicators of measurable sets (`strip ∘ snd`, `<` on first coordinates, finite `∀ c`) times `f` of measurable arguments, `cen k (strip ..)` is a function of a discrete `ℕ`-valued measurable map | true |
| `edgeSum_abs_le` | on the square all arguments of `f` have `|t|,|u| ≤ 1` (RR `Δτ,Δy ∈ [-1,1]`; SR/RE use `cen ∈ [0,1]`; SE `f 1 0`); term count `<= n(n-1) + n + n + k <= n² + 2n + k`; `hC` at `(0,0)` forces `C ≥ 0` so the product bound is not vacuous | true |
| `integrable_edgeSum` | measurable + a.e. bounded on a probability space (`ae_mem_unitSquare_pi`) | true |
| `prob_avoid` | `pi` of complements, `μ` probability, `μ.real` of the restricted measure; `n = 0`: `1 = 1` | true |
| `expect_single_avoid` (`1 ≤ n`) | exchangeability, peel one coordinate, F0 on the other `n-1`; both sides finite (`F` integrable, indicator `≤ 1`); `n - 1` exponent fine | true |
| `expect_pair_avoid` (`2 ≤ n`) | `n(n-1)` ordered pairs, exponent `n-2` (`= 0` at `n = 2`); the measurable-graph hypothesis `x.2.2 ∈ R x.1 x.2.1` matches the `(u,(v,w))` triple order; `F ≥ 0` for ALL `u v` is satisfied by `F = 1[..]·a·b` with `a, b ≥ 0`; no square hypothesis (the region measure formula is applied a.e. later) | true |
| `measure_band`, `_left`, `_right`, `measure_strip` | need `0 ≤ s ≤ t ≤ 1` (present); strip `j = k-1` includes `y ∈ [(k-1)/k, 1]`, measure still `1/k`; `x`-interval `(s,t) ⊂ [0,1]` so no clipping; false outside that range, hypotheses present | true |
| `Ystrip_one/_sq/_abs` | `k = 1`: `1`, `1/6`, `1/3`; general `Σ_j (w² · E)`: `1/k`, `1/(6k³)`, `1/(3k²)` (`E(Δ²) = w²/6`, `E|Δ| = w/3`, MC-checked indirectly through `E V`, `E Z`) | true |
| `Ycen_one/_sq/_abs` | `1`, `k w³/12 = 1/(12k²)`, `k w²/4 = 1/(4k)` | true |
| `integral_pair_factor` | `x`- and `y`-parts separate (indicator is a product of an `x`-event and a strip event); `∫∫_{x<x'} a(x'-x) = ∫(1-t)a(t)`; sign convention `b (v.2 - u.2)` matches `Ystrip`'s `b (y' - y)`; no sign hypotheses on `a, b` needed | true |
| `integral_single_factor` | `∫ a(τ) b(y - cen(strip y))` factorises, `Ycen` matches; continuity gives integrability | true |
| `expect_pairSum` (`2 ≤ n`) | region `band k (strip u.2) u.1 v.1` equals the avoidance event of `pairSum`; weight `(1 - t/k)^(n-2)` with `t = Δτ ∈ (0,1]` on the support, exponent `n-2` | true |
| `expect_startSum` (`1 ≤ n`) | region `{strip = j, τ < τ_b}`, measure `τ_b/k`, exponent `n-1`; `F u = a(u.1) b(u.2 - cen)` | true |
| `expect_endSum` (`hbe` needed, `1 ≤ n`) | region `{τ > τ_a}` has measure `(1-τ_a)/k`, `F = a(1-τ) b(cen - y)`; substitution `τ ↦ 1-τ` and `b` even give the same value as `startSum`; without `hbe` false, hypothesis present and satisfied by `1`, `u²`, `|u|` | true |
| `expect_emptySum` | `n = 0`: `k f(1,0)` (`0^0 = 1`); `k = 1`: `0^n`; no hypothesis on `f` needed (only `f 1 0` appears) | true |
| `J1_le` (`3 ≤ n`) | true with room: `∫(1-t)(1-t/k)^{n-2} <= ∫(1-t/k)^{n-2} <= k/(n-1) < k/(n-2)`; `k = 1, n = 3`: `1/4 <= 1` | true |
| `J2_le` (`2 ≤ n`) | exact `k(1 - (1-1/k)^n)/n <= k/(n-1)` | true |
| `integral_Vsum_eq` (`2 ≤ n`) | pair + 2x(start, end) terms; `emptySum` gives `f 1 0 = |0| = 0`; constants `1/(3k²)`, `1/(4k)` from `Ystrip_abs`, `Ycen_abs` | true |
| `integral_Vsum_le` (`3 ≤ n`) | `J1_le`, `J2_le` give exactly `Vstar` (`n(n-1)/(3k(n-2)) + n/(2(n-1))`); MC and quadrature checked | true |
| `K2_le` (`3 ≤ n`) | `∫ (1-t) t² e^{-(n-2)t/k} <= 2k³/(n-2)³`; numerics `n = 3, k = 1`: `1/30 <= 2` | true |
| `K2'_le` (`2 ≤ n`) | `<= 2k³/(n-1)³` | true |
| `integral_Zsum_eq` (`2 ≤ n`) | `Z = (t²·1) + (1·u²)`; `emptySum` is counted once (in the `Δτ²` group, `f 1 0 = 1`; the `Δy²` group has `f 1 0 = 0`); constants `1/k`, `1`, `1/(6k³)`, `1/(12k²)`; matches MC | true |
| `integral_Zsum_le` (`3 ≤ n`) | `A* = 2k²n(n-1)/(n-2)³ + 4nk³/(n-1)³ + k e^{-n/k}`, `H*` as defined: first two terms from `K2_le, K2'_le`, third from `empty_prob_le` (proved), `H*` from `J1_le, J2_le`; real denominators `(↑n-2)`, positive for `n ≥ 3` | true |
| `tendsto_bL` (`c > 0`) | `⌈√n/c⌉` between `√n/c` and `√n/c + 1`; `k/√n → 1/c`, `n(n-1)/(3k(n-2)√n) → c/3`, rest `→ 0`; junk at small `n` irrelevant (`atTop`) | true |
| `tendsto_bJ` (`c > 0`) | `A* → 2/c²` (`k e^{-n/k} <= (√n/c+1) e^{-c√n/(1+c/√n)} → 0`), `H* → c²/6`, `(n+k)/n → 1`, `sqrt` continuous | true |

Proved glue re-read as statements (not just compiled): `walk_le` (all `p`, `k ≥ 1`, no square, no `NoTies`), `euclidTourLength_le_aug`, `euclidTourLengthOn_le_succ_add_wrap`, `pointwise_L1` (square + `NoTies`), `pointwise_J` (`NoTies` only), `integral_sqrt_mul_le` (AM-GM, no positivity), `expectedTourLength_le_L1`, `expectedTourLength_le_J` (`3 ≤ n`, `1 ≤ k`), `const_L`, `const_J`, `beta_le_two_div_sqrt_three`, `beta_le_four_thirds_pow_quarter`, `bhh_bounds_strip_L/J`. Quantifier order `∀ β, IsBHHConstant β → ...` as in `bhh_bounds`; the limit lemma `Beta.tendsto_expectedTourLength_of_isBHHConstant` is strip-free; `kSeq c n` junk at `n = 0` is avoided by `one_le_kSeq` for `n ≥ 3`. The finals use `le_of_tendsto_of_tendsto` with an eventual inequality, so no `limsup` and no finite-n constant is needed.

## Do the finals really follow from the sorry statements?

Yes. Chain: `walk_le` (Lemma D) and the bridge give the pointwise bounds a.e.; `expect_*` and the 1-D bounds give `E V <= V*`, `E Z <= A* + H*`; `integral_comp_Phi` moves expectations from `Phi ∘ p` to `q`; `integral_mono_ae` and `integral_sqrt_mul_le` finish the finite-n theorems; `tendsto_bL`, `tendsto_bJ`, `const_L`, `const_J` give the limits. Every link is a sorry statement verified above or proved glue. `#print axioms` of the finals: `propext, sorryAx, Classical.choice, Quot.sound` (only `sorryAx` is the pending work). Sanity against the literature: `β ≈ 0.7124 <= 1.0746 <= 1.1547`; brute-force `E L_n` is far under both finite bounds.

## Strip independence

* Nothing under `BetaStrip` names the strip lemma: `grep` for `TourGeomAux_strip`, `euclidTourLength_unitSquare_le`, `expectedTourLength_le_strip` finds only docstring mentions (Index, Main).
* Textual caveat (honest): `Index.lean` imports `BHHLean.TourGeom`, which `import`s `BHHLean.TourGeomAux_strip` and hosts `euclidTourLength_comp_le`, so the strip file is compiled as a dependency of every `BetaStrip` module. Independence is a proof-term property, not an import property.
* `docs/proofs/strip_independence_check.lean` (re-run, ~35 s): DFS over `getUsedConstants` of type AND value (`allowOpaque := true`) with a visited set, so full transitive closure through Mathlib/core; tests the three strip names. Result `false` for the existing Beta finals and for `beta_le_two_div_sqrt_three`, `beta_le_four_thirds_pow_quarter`, `bhh_bounds_strip_L/J`, `expectedTourLength_le_L1/J`, `walk_le`. Positive control (my `/tmp/revBS/ctl.lean`, same walker): `true` for `expectedTourLength_le_strip` and `bhh_existence`, `false` for `euclidTourLength_comp_le`, `euclidTourLength_le_aug`, `Beta.exists_tendsto_expectedTourLength_div_sqrt_free`. Sound and discriminating.
* Weakness I closed: it only tests three marker names. I added `docs/proofs/strip_independence_modcheck.lean`, which flags ANY constant in the closure whose defining module is `BHHLean.TourGeomAux_strip` (`Environment.getModuleIdxFor?`). Result: empty for `beta_le_two_div_sqrt_three`, `beta_le_four_thirds_pow_quarter`, `walk_le`, `euclidTourLength_comp_le`, `Beta.bhh_bounds`; non-empty (full lemma chain, positive control) for `expectedTourLength_le_strip`. So no auxiliary strip lemma leaks in either.
* Limits of the check: `sorry` bodies hide dependencies, so it must be re-run after the provers finish (a prover could, in principle, `exact`-reach the strip lemma; the statements give no reason to). Optional cleanup for a real import-level guarantee: move `euclidTourLength_comp_le` to a file that does not import `TourGeomAux_strip`; not done (out of scope).

## Fixes

None. No statement was false, ill-typed or too weak to be used.

## Doubts (non-blocking, for provers)

* `expect_pair_avoid` / `expect_single_avoid` are stated with a general measurable region; applications must supply `hR` (measurable graph of `band k (strip u.2) u.1 v.1`, ok via `measurableSet_band`) and rewrite `(1 - μ.real (band ..))` using `measure_band` only a.e. on `u, v ∈ square` with `u.1 < v.1` (`integral_congr_ae` + `ae_mem_unitSquare`); off the support `F = 0` so no hypothesis is needed there.
* `succSum_one` and `succSum_abs_tau` are best proved together through a per-strip chain lemma (as the skeleton says); `isSucc_augGKey_iff` is the heaviest case analysis.
* `Ystrip_*`: the `y = 1` end point (strip `k-1`) is null; use `strip k y = k-1` on `[(k-1)/k, 1]` consistently with `Ycen`.
* `integral_Vsum_eq`/`integral_Zsum_eq` are literal re-assemblies, so state-matching up to `1 * |u|` versus `|u|` (`simp` / `show`); watch that `expect_endSum` is applied with `b` even only (`|u|`, `u²`, `1`).
* `tendsto_bJ` is the only place needing an `Real.exp` decay estimate with a ceiling index; use `k >= √n/c` and `k <= √n/c + 1`.

## Sorry'd names per file, grouped as in SKELETON_BS.md (all unchanged)

Batch 1 (leaves):
* Index: `Phi_measurePreserving augIdx_injective augKey_injective augGKey_injective`
* Walk: `exists_sorted_equiv cycle_sum_split sum_isSucc_reindex sorted_endpoints`
* Count: `succSum_dEdge_le`
* Pairs: `ae_noTies`
* Region: `prob_avoid measure_band measure_band_left measure_band_right measure_strip`
* Moments: `Ystrip_one Ystrip_sq Ystrip_abs Ycen_one Ycen_sq Ycen_abs`
* L1: `J1_le J2_le`
* Jensen: `K2_le K2'_le`
* Main: `tendsto_bL tendsto_bJ`

Batch 2 (frozen statements of batch 1 suffice):
* Walk: `isSucc_augGKey_iff succ_sum_split augGKey_endpoints euclidDist_augPtP_same_strip connector_dist wrap_dist_le connector_sum_le`
* Count: `succSum_one succSum_abs_tau`
* Pairs: `succSum_eq_edgeSum measurable_edgeSum edgeSum_abs_le integrable_edgeSum`
* Region: `expect_single_avoid expect_pair_avoid`
* Moments: `integral_pair_factor integral_single_factor`

Batch 3:
* Moments: `expect_pairSum expect_startSum expect_endSum expect_emptySum`
* L1: `integral_Vsum_eq integral_Vsum_le`
* Jensen: `integral_Zsum_eq integral_Zsum_le`

Counts 27 + 17 + 8 = 52.
