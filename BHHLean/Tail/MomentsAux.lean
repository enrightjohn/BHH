import BHHLean.Dens.VarianceGen
import BHHLean.Tail.Pointwise

/-! Helper lemmas for `BHHLean.Tail.Moments` (ladder base and recursion). -/

open MeasureTheory

namespace BHHLean

namespace Tail

noncomputable section

/-- `x ^ (1/p) ≤ y → x ≤ y ^ p` for `x ≥ 0`, `p ≥ 1` natural. -/
theorem le_pow_of_rpow_inv_le {x y : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p)
    (h : x ^ (1 / (p : ℝ)) ≤ y) : x ≤ y ^ p := by
  have h1 : (x ^ (1 / (p : ℝ))) ^ p = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have : (p : ℝ) ≠ 0 := by positivity
    simp [this]
  calc x = (x ^ (1 / (p : ℝ))) ^ p := h1.symm
    _ ≤ y ^ p := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h p

theorem rpow_inv_pow {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p) :
    (x ^ (1 / (p : ℝ))) ^ p = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have : (p : ℝ) ≠ 0 := by positivity
  simp [this]

end

end Tail

end BHHLean
