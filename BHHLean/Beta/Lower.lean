import BHHLean.Beta.Basic

/-!
# Beta bounds, item 1: `β ≥ 1/2` from `L ≥ N` and the Clark-Evans limit

`N(x) = ∑ᵢ dᵢ` (`nnSum`).  `L ≥ N` is G5 (`sum_nnDist_le_euclidTourLength`; factor `1`, since
`L = ∑ᵢ e_out(i)` and `e_out(i) ≥ dᵢ`).  Then `E L_n/√n ≥ E N_n/√n → 1/2`.  Pure glue, no `sorry`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Beta

noncomputable section

/-- `N ≤ L` for all `n` (`n ≤ 1`: `N = 0 ≤ L`; `n ≥ 2`: G5 via `nnSum_eq_sum_nnDist`). -/
theorem nnSum_le_euclidTourLength {n : ℕ} (x : Fin n → Pt) : nnSum x ≤ euclidTourLength x := by
  rcases n with _ | _ | n
  · have : nnSum x = 0 := by simp [nnSum]
    rw [this]; exact euclidTourLength_nonneg x
  · have : IsEmpty {j : Fin 1 // j ≠ 0} := ⟨fun ⟨j, hj⟩ => hj (Subsingleton.elim _ _)⟩
    have h0 : nnSum x = 0 := by simp [nnSum]
    rw [h0]; exact euclidTourLength_nonneg x
  · rw [nnSum_eq_sum_nnDist]
    exact sum_nnDist_le_euclidTourLength x

/-- `E N_n ≤ a n`. -/
theorem integral_nnSum_le_expectedTourLength (n : ℕ) :
    ∫ x, nnSum x ∂(unitSquarePi n) ≤ expectedTourLength n :=
  integral_mono ((memLp_nnSum n).integrable (by norm_num)) (integrable_euclidTourLength n)
    fun x => nnSum_le_euclidTourLength x

/-- **`β ≥ 1/2`** for any limit of `a n/√n` (`tendsto_expectation_nnSum`). -/
theorem half_le_of_tendsto {β : ℝ}
    (h : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) : 1 / 2 ≤ β :=
  le_of_tendsto_of_tendsto tendsto_expectation_nnSum h (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (integral_nnSum_le_expectedTourLength n) (Real.sqrt_nonneg _))

/-- **`β ≥ 1/2`** for every BHH constant (strip-free). -/
theorem half_le_of_isBHHConstant {β : ℝ} (h : IsBHHConstant β) : 1 / 2 ≤ β :=
  half_le_of_tendsto (tendsto_expectedTourLength_of_isBHHConstant h)

end

end Beta

end BHHLean
