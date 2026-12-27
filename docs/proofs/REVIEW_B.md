# REVIEW_B: adversarial statement review, Beta batch (`BHHLean/Beta/`)

Scope: `Beta/{Basic,Lower,MstLower,Insert,Second,Main}.lean`, `BETA_scout.md`, `SKELETON_B.md`.
`lake build BHHLean.Beta.Main` passes (only `declaration uses sorry` warnings; log in `/tmp/beta_build.log`).
14 sorries: `Insert` 1, `Second` 13 (matches the skeleton). `Basic`, `Lower`, `MstLower`, `Main` have none.
Python scratch: `/tmp/revB/chk.py` (`python3 -I`, numpy only).

**Verdict: all 14 sorry-statements are TRUE as stated and well-typed; no fixes needed. Final theorems faithful, non-vacuous, and strip-free (checked).**

## Verdict table

| Sorry | Edge cases checked | Result |
|---|---|---|
| `limit_le_two_mul_of_increment_bound` (Insert) | `b_k` may be negative: `b_k <= (c+ε)/√k` still holds eventually (`√k>0`); needs `c>=0` only so that `c+ε>0` in the telescoped sum; `hab` only for `k>=1` so take `K>=1`; `Σ_{1<=k<n} k^{-1/2} <= 2√n` (numerics: ratio <= 0.998); `a_n/√n -> β` handles `a_0` junk | true |
| `exists_two_tour_neighbours` (Second) | `n=m+3>=3`; `σ` optimal (`exists_optimal_euclidTour`; `euclidTourLength` is a min over `Perm (Fin n)` of `cycleLength` with `finRotate`); `g(σ j)=σ(j+1)`, `f(σ j)=σ(j-1)`; `f i ≠ g i` iff `j+1 ≠ j-1` iff `n ≠ 2`; both sums equal `L` by reindexing; duplicate points irrelevant (only indices are distinct) | true |
| `measurable_nn2Sum` | `n=0` constant `0`; `n=m+1` finite sum of `measurable_nn2To ∘ (x ↦ (x i, x∘succAbove))` | true |
| `integrable_nn2Sum` | measurable + `|nn2Sum| <= n√2` a.e. (`ae_mem_unitSquare_pi`); junk `nn2To=0` for `k<=1` (`⨅` over empty is `0`, `⨆` over `Fin 0` is `0`) so the bound holds for all `n` | true |
| `measurable_tailG2` | `tail2Int` is `A ↦ (1-A)^k+kA(1-A)^{k-1}`, antitone on `[0,1]` for `k>=1` (derivative `-k(k-1)A(1-A)^{k-2} <= 0`), `A=discArea z (s/√n)` nondecreasing in `s` (`s<0`: empty disc, `A=0`); for `k<=1` (`n<=2`) `tail2Int ≡ 1`; so `tailG2 n` is antitone, hence measurable (integrand in `[0,1]`, integrable) | true |
| `tailG2_nonneg` | all `s` (including `s<0`, `n=0` where `√0=0`): integrand `>= 0` since `A∈[0,1]`; `k` cast and `ℕ` `k-1` only matter at `k=0` where the factor `k=0` kills it | true |
| `integral_nn2Sum_eq` | `k=0`: both sides `0`; `k>=1`: each summand has law `nnLaw k` by `measurePreserving_piFinSuccAbove`; sum of integrals needs integrability (bounded, measurable), available | true |
| `nnLaw_tail2_eq` (`k>=2`, `r>=0`) | `d₂ > r` iff at most one of the `k` distances is `<= r` (closed disc, with multiplicity, matches `nn2To = max_i min_{a≠i}`); conditional on `z`, count is `Bin(k,A)`, `A=discArea z r`; `P = (1-A)^k+kA(1-A)^{k-1}`; `k=2` gives `max` of the two distances, consistent | true |
| `integral_nn2To_eq_tail` (`k>=2`) | layer cake for `nn2To>=0`; for `r>=√2` and `z` in the square `A=1`, `tail2Int=0^k+k·0^{k-1}=0` (`k>=2`), so the integral over `Ioi 0` converges and equals the layer cake; the `k=1` junk case is excluded by `hk` | true |
| `expectation_nn2Sum_div_sqrt` (`n>=3`) | `n=k+1`, `k>=2`; `∫N₂ = n E d₂`; substitution `r=s/√n` gives `√n E d₂ = ∫ tailG2 n s ds` with `tailG2 n` using `k=n-1` as defined | true |
| `tailG2_le` | `∃ C` before `∀ n>=3, s>=0` (uniform in `n`, correct order). Re-derived: `A >= π min(r,1/2)²/4` (a quarter disc of radius `min(r,1/2)` always fits); for `r<=1/2` `(n-2)A >= (π/12)s²`, `kA <= π s²`, giving `<= π(1+s²)e^{-(π/12) s²}`-type bound; for `r>1/2`, `A>=π/16`, `n <= 4s²`, `e^{-(n-2)π/16}` decays like `e^{-0.098 s²}`; `s²>2n`: `A=1`, tail `0`. All dominated by `C(1+s²)e^{-s²/24}`. Numerics (disc areas on a grid, `n` in `{3,4,5,8,20,100}`): worst ratio to `π(1+s²)e^{-s²/24}` is 0.32, so `C=π` works | true |
| `tendsto_tailG2` (`s>=0`) | `s=0`: `A=0` (`{z}` null), value `1 = e^0(1+0)`; `s>0`: interior `z` (all but a null set) has `A=π s²/n` eventually; `(1-c/n)^{n-1} -> e^{-c}`, `(n-1)(c/n)(1-c/n)^{n-2} -> c e^{-c}`, `c=π s²`; dominated by `1` | true |
| `integral_exp_neg_pi_sq_mul` | `∫_0^∞ e^{-πs²} = 1/2`, `∫_0^∞ π s² e^{-πs²} = π·√π/(4π^{3/2}) = 1/4`; sum `3/4` (numeric trapezoid: 0.75000) | true |
| `tendsto_integral_tailG2` | dominated convergence on `Ioi 0` with `tailG2_le` (valid for `n>=3`, eventually), measurability from `measurable_tailG2`, pointwise limit from `tendsto_tailG2`, limit integrable | true |

Proved glue was also re-read (statements, not just that it compiles): `nn2To_le_max`, `nnDist_add_nn2To_le`, `nnSum_add_nn2Sum_le_two_mul` (`n>=3`), `integral_succ_le_of_insertion`, `expectedTourLength_succ_le_two_mul` (`k>=1`), `expectedMST_succ_le_add` (all `k`), `tendsto_sqrt_mul_integral_nnDistTo`, `nnSum_le_euclidTourLength` (all `n`), `nnSum_sub_nnd_le_mstE`, `nnSum_le_mstE_add_sqrt_two`. All as intended.

## Constants re-derived (independent of the scout)

* `beta >= 1/2` (TSP): `L = Σ e_out(i)`, `e_out(i) >= d_i`, so `L >= N`, factor 1; `E N_n/√n -> 1/2` (Clark-Evans, proved). Brute force TSP (`n=3..7`, random and 1/3-grid points with many duplicates, 1500 instances): `N <= L` never violated.
* `beta >= 5/8`: `2L = Σ(e_in+e_out)`; the two tour neighbours of `i` are distinct indices `j≠k` (needs `n>=3`), the shorter edge `>= d₁`, the longer `>= d₂` (second smallest with multiplicity), so `2L >= N+N₂`. Brute force: 0 violations in 1500 instances incl. duplicates. `n=2` would also be fine (`N₂` junk `0`) but is not claimed. `E d₂√n -> ∫_0^∞ e^{-πs²}(1+πs²) ds = 3/4`; torus Monte Carlo at `n=4000`: `d₁ 0.492`, `d₂ 0.738` (within noise of 1/2, 3/4). `β >= (1/2)(1/2+3/4) = 5/8`.
* `beta <= 2`: insertion `L_{k+1} <= L_k + 2 d_{last}` (brute force 0 violations), `a_{k+1}-a_k <= 2e_k`, `√k e_k -> 1/2` (proved: `E N_{k+1} = (k+1) e_k`, so `e_k√(k+1) -> 1/2`, then `√k/√(k+1) -> 1`), `b_k√k -> 1`, `Σ k^{-1/2} <= 2√n`, so `β <= 2·1`. Both factors 2 are honest.
* `beta_M <= 1`: insertion costs `d` (not `2d`): brute force `MST_{k+1} <= MST_k + d` 0 violations; `c = 1/2`, `β_M <= 2·(1/2) = 1`.
* `beta_M >= 1/2`: rooted charging `Σ_{v≠r} d_v <= MST`, injectivity of `v ↦ {v,p(v)}` without acyclicity (strict BFS-rank decrease). Brute force `N - d_r <= MST`: 0 violations. `d_r <= √2` on the unit square gives `N <= MST+√2`, and `√2/√n -> 0`. Statements in `MstLower` are the intended ones (`nnd` is definitionally the intrinsic `nnSum` summand, `nnSum_eq_sum_nnd := rfl`).
* `beta_S`: lower `β_S >= β_T/2 >= 5/16` (`steinerConstant_comparison`, `bhh_bounds`); upper `β_S <= β_M <= 1` via pathwise `S <= MST` (`steinerOn_le_mstOn`, `mstOn_fin`) and a.s. limits on the canonical space (`le_of_tendsto_of_tendsto`). Note `steiner_bounds` takes `βT`, `βM` from `bhh_existence_free`, `randMST_ae_L2` (existence), which is fine since `IsXConstant` is unique. Consistent with literature recollection (`β_T ≈ 0.7124`, `β_M ≈ 0.633`, `β_S ≈ 0.55`, unchecked recall).

## Faithfulness, quantifiers, vacuity

* `bhh_bounds`, `mst_bounds`, `steiner_bounds` are `∀ β, IsXConstant β → ...` over the same `IsBHHConstant`/`IsMSTConstant`/`IsSteinerConstant` as the existing theorems: arbitrary probability space `Ω : Type`, iid uniform on the unit square, a.s. limit of `X_n/√n`. Non-vacuous: `exists_iid_uniform_sequence` supplies a witness space (used in the proofs), and `*_improved` give existence of the constants inside the stated ranges. No hidden extra hypotheses.
* `*_improved` existential forms: `bhh_existence_improved` gives `5/8 <= β <= 2 ∧ IsBHHConstant β ∧ IsBHHConstantL2 β`; `randMST_improved`, `steiner_improved` additionally the comparison `βT/2 <= β <= βT` for every BHH `βT`. All meaningful.
* `limit_le_two_mul_of_increment_bound` is fully quantified over `a b β c` with limits as hypotheses; not vacuous (e.g. `a_n = 2√n`, `b_k ≈ 1/√k`).
* `Basic` strip-free limits: statements are those of the existing theorems minus the `β <= 4` conjunct; `tendsto_expectedTourLength_of_isBHHConstant` etc. are real consequences (uniqueness of the a.s. limit on the canonical space).

## Strip independence check

`docs/proofs/strip_independence_check.lean` (`lake env lean`, 33 s): `partial def collect` does a DFS over `env.find?` of each constant, adding `getUsedConstants` of both the TYPE and the VALUE (`value? (allowOpaque := true)`, so theorem proofs and defs are walked), with a visited set, i.e. a full transitive closure over all constants including Mathlib/core; then tests membership of `euclidTourLength_unitSquare_le(_aux)`, `expectedTourLength_le_strip`. Result: `false` for `bhh_bounds`, `mst_bounds`, `steiner_bounds`, `bhh_existence_improved`, `randMST_improved`, `steiner_improved`, `le_two_of_isBHHConstant`, `half_le_of_isBHHConstant`, `five_eighths_le_of_tendsto`.
Positive control I ran (`/tmp/ctl.lean`): the same walker returns `true` for `bhh_existence`, `Dens.tendsto_expectedTourLength_of_isBHHConstant`, `Steiner.steiner_existence`, `expectedTourLength_le_strip` itself, and `false` for `Beta.exists_tendsto_expectedTourLength_div_sqrt_free`. So the check is sound and discriminating.
Caveats: (i) the three names are the only strip markers (no other file of the ported strip chain, e.g. `TourGeomAux_strip.lean` helper lemmas, is flagged, but any use of those would route through the three names); (ii) `sorryAx` is in the closure (`#print axioms` for the final theorems: `propext, sorryAx, Classical.choice, Quot.sound`), so the claim is "the proved parts do not use the strip lemma"; the 14 sorries are statements about `nn2Sum`/analysis with no tour-upper-bound content, so independence will persist unless a prover chooses to import the strip lemma (do not). Re-run the check after the prove workflow.

## Fixes

None. No statement was false or ill-typed.

## Doubts (minor, non-blocking)

* `exists_two_tour_neighbours` for `n=m+3`: proof must show `finRotate` and its inverse differ for `n>=3` (true, `finRotate (m+3)` has order `m+3 > 2`). Ties/duplicates do not matter.
* `tailG2_le` is the hardest to prove (needs the `n`-uniform lower bound on `discArea` for `r` up to `√2`, not just small `r`); the existing `tailG_le` (for `nnSum`) should already encode the quarter-disc area bound, check it handles `r > 1/2` the same way before copying.
* Only the strict reading `IsBHHConstant β` (a.s. along the canonical i.i.d. sequence) is used; fine.
* README claim: "the new `*_improved` theorems do not use the strip lemma" is true for the proved parts; `bhh_existence`, `Dens.*` retain the dependence.

## Sorry'd names, unchanged (prove workflow list)

`Insert.lean`: `limit_le_two_mul_of_increment_bound`.
`Second.lean`: `exists_two_tour_neighbours`, `measurable_nn2Sum`, `integrable_nn2Sum`, `measurable_tailG2`, `tailG2_nonneg`, `integral_nn2Sum_eq`, `nnLaw_tail2_eq`, `integral_nn2To_eq_tail`, `expectation_nn2Sum_div_sqrt`, `tailG2_le`, `tendsto_tailG2`, `integral_exp_neg_pi_sq_mul`, `tendsto_integral_tailG2`.
