import BHHLean.Dens.Future
import BHHLean.Dens.Unconditional
import BHHLean.Main

/-!
# Unconditional BHH for densities on the unit square

`exists_tendsto_expectedTourLength_div_sqrt` gives `β` with `E L_n/√n → β`; feeding it to
`Dens.bhh_density` removes the hypothesis.  The same `β` is the uniform constant of `bhh_existence`
(`f = 1`, `∫_S √1 = 1`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Dens

noncomputable section

theorem sqrtInt_one : sqrtInt (fun _ => (1 : ℝ)) = 1 := by
  have hvol : volume.real unitSquare = 1 := by
    rw [Measure.real, unitSquare, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  simp [sqrtInt, hvol]

/-- **Full BHH for densities on the unit square (unconditional).** -/
theorem bhh_density_unconditional :
    ∃ β : ℝ, 0 < β ∧ ∀ f : Pt → ℝ, IsDens f →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Pt), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = dens f) →
        (∀ᵐ ω ∂P, Tendsto
          (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
          atTop (𝓝 (β * sqrtInt f))) ∧
        Tendsto (fun n : ℕ =>
          ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ)
            - β * sqrtInt f) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨β, hlow, -, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt
  exact ⟨β, lt_of_lt_of_le bhhLower_pos hlow, fun f hf Ω _ P _ X hX hind hlaw =>
    bhh_density hlim hf P X hX hind hlaw⟩

/-- Same `β`: unconditional density theorem together with the uniform theorem (`f = 1`). -/
theorem bhh_density_unconditional_with_uniform :
    ∃ β : ℝ, 0 < β ∧ IsBHHConstant β ∧ IsBHHConstantL2 β ∧
      sqrtInt (fun _ => (1 : ℝ)) = 1 ∧ ∀ f : Pt → ℝ, IsDens f →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Pt), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = dens f) →
        (∀ᵐ ω ∂P, Tendsto
          (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
          atTop (𝓝 (β * sqrtInt f))) ∧
        Tendsto (fun n : ℕ =>
          ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ)
            - β * sqrtInt f) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨β, hlow, -, h1, h2⟩ := bhh_existence
  refine ⟨β, lt_of_lt_of_le bhhLower_pos hlow, h1, h2, sqrtInt_one, fun f hf Ω _ P _ X hX hind hlaw =>
    bhh_density (tendsto_expectedTourLength_of_isBHHConstant h1) hf P X hX hind hlaw⟩

end

end Dens

end BHHLean

