import BHHLean.BetaHat.Numeric
import BHHLean.Beta.Basic
import BHHLean.Beta.Lower
import BHHLean.Beta.Main

/-!
# BetaHat, module 8: the final theorem `β ≤ 0.946`

No `limsup`: `bH n → Kc` and eventually `a_n/√n ≤ bH n`, then `le_of_tendsto_of_tendsto`
(pattern of `BetaStrip.beta_le_four_thirds_pow_quarter`).
Independence: uses `Beta.tendsto_expectedTourLength_of_isBHHConstant` (strip-free) and the BetaStrip
walk machinery; never the ported strip lemma (checked by
`docs/proofs/strip_independence_check.lean` and `strip_independence_modcheck.lean`).
-/

open Filter Topology BHHLean.BetaStrip

namespace BHHLean

namespace BetaHat

noncomputable section

/-- `β ≤ Kc` (`Kc = 0.94539...`). -/
theorem beta_le_Kc {β : ℝ} (h : IsBHHConstant β) : β ≤ Kc := by
  have hlim := Beta.tendsto_expectedTourLength_of_isBHHConstant h
  refine le_of_tendsto_of_tendsto hlim tendsto_bH (eventually_atTop.2 ⟨4, fun n hn => ?_⟩)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  exact div_le_div_of_nonneg_right
    (expectedTourLength_le_H hn (one_le_kSeq (by norm_num) (by omega)) (sqrt_le_kSeq n)) hs.le

/-- **TSP constant, F5 strip-expectation route: `β ≤ 0.946`.** -/
theorem beta_le_0_946 {β : ℝ} (h : IsBHHConstant β) : β ≤ 946 / 1000 :=
  (beta_le_Kc h).trans (by have := Kc_lt; linarith)

theorem bhh_bounds_hat {β : ℝ} (h : IsBHHConstant β) : 5 / 8 ≤ β ∧ β ≤ 946 / 1000 :=
  ⟨Beta.five_eighths_le_of_tendsto (Beta.tendsto_expectedTourLength_of_isBHHConstant h),
    beta_le_0_946 h⟩

end

end BetaHat

end BHHLean
