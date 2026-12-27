import BHHLean.Growth
import BHHLean.Stratify

/-!
# P4: the binomial inequality (star) (M4 §2.5)

SKELETON v2.  Two steps:
* `integral_binomial_le_of_growth`: PURE PROBABILITY, abstract in `a : ℕ → ℝ` (monotone, increments
  `≤ C₁/√k`, `a k ≤ C₂ √k`).  `E a(N) ≤ a κ + (C₁+C₂) κ^{1/4}` for `N ∼ Bin(n, m⁻²)` with
  `(κ-1) m² < n ≤ κ m²` (Chebyshev with `q = κ^{3/4}`, `P(N > κ+q) ≤ κ^{-1/2}`, Cauchy–Schwarz on
  the bad event).
* `expectedTourLength_cell_ineq` (P4 proper): glue with P2 and the P3 consequence.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-- **P4a (abstract binomial bound).**  For `a ≥ 0` monotone with `a(k+j) ≤ a k + C₁ j/√k` (`k ≥ 1`)
and `a k ≤ C₂ √k`, and `N ∼ Bin(n, m⁻²)` with `(κ-1) m² < n ≤ κ m²`, `κ ≥ 2`, `m ≥ 1`:
`E a(N) ≤ a κ + (C₁ + C₂) κ^{1/4}`. -/
theorem integral_binomial_le_of_growth {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    (hup : ∀ k : ℕ, a k ≤ C₂ * Real.sqrt k)
    {κ n m : ℕ} (hκ : 2 ≤ κ) (hm : 1 ≤ m) (h1 : (κ - 1) * m ^ 2 < n) (h2 : n ≤ κ * m ^ 2) :
    ∫ k, a k ∂(binomial n (cellProb m)) ≤ a κ + (C₁ + C₂) * (κ : ℝ) ^ (1 / 4 : ℝ) := by
  sorry

/-- **P4 (binomial inequality (star)).**  There is an absolute `C₃ > 0` such that for all integers
`κ ≥ 2`, `n, m ≥ 1` with `(κ-1) m² < n ≤ κ m²`:
`a n ≤ m a κ + C₃ m κ^{1/4}` (`C₃ = C₁ + C₂ + C'`). -/
theorem expectedTourLength_cell_ineq : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ,
    1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      expectedTourLength n ≤
        m * expectedTourLength κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hinc⟩ := expectedTourLength_add_le
  obtain ⟨C₂, hC₂, hup⟩ := expectedTourLength_le_sqrt
  have hC' : 0 ≤ cellSubaddConst := by unfold cellSubaddConst; positivity
  refine ⟨C₁ + C₂ + cellSubaddConst, by positivity, fun κ hκ n m hn hm h1 h2 => ?_⟩
  have hP3 := expectedTourLength_le_stratified (m := m) n hm hn
  have hbin := integral_binomial_le_of_growth hC₁ hC₂ expectedTourLength_nonneg
    expectedTourLength_mono hinc hup hκ hm h1 h2
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ κ)) (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hbin hm0
  have hC'm : cellSubaddConst * m ≤ cellSubaddConst * m * (κ : ℝ) ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hκ1
  nlinarith [hP3, hmul, hC'm]

end

end BHHLean
