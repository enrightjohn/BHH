import BHHLean.Tail.CompleteConv
import BHHLean.Dens.Final

/-!
# T1 §4 item 4: instances of complete convergence (`docs/proofs/T1_tail.md`)

* uniform law: `μ = unitSquareMeasure`, `β` the constant of `bhh_existence`;
* density: `μ = dens f`, centre `β · ∫_S √f` (`Dens.tendsto_lawTour_density`).

No `sorry` of its own: both are glue over `Tail.summable_prob_dev`.
-/

open MeasureTheory Filter Topology

namespace BHHLean

namespace Tail

noncomputable section

/-- Complete convergence for the uniform law, with the BHH constant of `bhh_existence`. -/
theorem summable_prob_dev_uniform :
    ∃ β : ℝ, bhhLower ≤ β ∧ β ≤ 4 ∧ IsBHHConstant β ∧ ∀ ε : ℝ, 0 < ε →
      Summable fun n : ℕ => (unitSquarePi n).real {x | ε < |euclidTourLength x / Real.sqrt n - β|} := by
  obtain ⟨β, hlow, hup, hB, -⟩ := bhh_existence
  refine ⟨β, hlow, hup, hB, fun ε hε => ?_⟩
  have hμ : unitSquareMeasure unitSquareᶜ = 0 := by
    rw [← Dens.dens_one]; exact Dens.dens_compl _
  exact summable_prob_dev unitSquareMeasure hμ (Dens.tendsto_expectedTourLength_of_isBHHConstant hB) hε

/-- Complete convergence for every density `f` on the unit square, centred at `β ∫_S √f`. -/
theorem summable_prob_dev_dens :
    ∃ β : ℝ, 0 < β ∧ ∀ f : Pt → ℝ, Dens.IsDens f → ∀ ε : ℝ, 0 < ε →
      Summable fun n : ℕ => (Measure.pi fun _ : Fin n => Dens.dens f).real
        {x | ε < |euclidTourLength x / Real.sqrt n - β * Dens.sqrtInt f|} := by
  obtain ⟨β, hlow, -, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt
  refine ⟨β, lt_of_lt_of_le bhhLower_pos hlow, fun f hf ε hε => ?_⟩
  have := hf.isProbabilityMeasure
  exact summable_prob_dev (Dens.dens f) (Dens.dens_compl f) (Dens.tendsto_lawTour_density hlim hf) hε

end

end Tail

end BHHLean
