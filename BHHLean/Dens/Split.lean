import BHHLean.Dens.Defs

/-!
# D3(a), item 1: Lebesgue split of a probability measure with a null support set

`acDens μ = (dμ_ac/dx)` (junk-free: `toReal` of an a.e.-finite `rnDeriv`), and a measurable
Lebesgue-null set `N` carrying the singular part:
`μ|_{Nᶜ} = f · vol`, `μ|_N = μ_s`.
-/

open MeasureTheory Set

namespace BHHLean

namespace Dens

noncomputable section

/-- Density of the absolutely continuous part of `μ` w.r.t. Lebesgue measure on `Pt`. -/
def acDens (μ : Measure Pt) : Pt → ℝ := fun x => (μ.rnDeriv volume x).toReal

theorem measurable_acDens (μ : Measure Pt) : Measurable (acDens μ) :=
  (Measure.measurable_rnDeriv μ volume).ennreal_toReal

theorem acDens_nonneg (μ : Measure Pt) (x : Pt) : 0 ≤ acDens μ x := ENNReal.toReal_nonneg

/-- **Item 1 (D3 §6, with review F5).**  A probability measure splits along a measurable
Lebesgue-null set `N`: the singular part lives on `N`, and off `N`, `μ = f · vol`. -/
theorem exists_null_split (μ : Measure Pt) [IsProbabilityMeasure μ] :
    ∃ N : Set Pt, MeasurableSet N ∧ volume N = 0 ∧ μ.singularPart volume Nᶜ = 0 ∧
      μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x)) ∧
      μ.restrict N = μ.singularPart volume := by
  obtain ⟨A, hA, hsA, hvA⟩ := Measure.mutuallySingular_singularPart μ volume
  have hdec := Measure.singularPart_add_rnDeriv μ volume
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (acDens μ x)) =
      volume.withDensity (μ.rnDeriv volume) := by
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
    simp [acDens, ENNReal.ofReal_toReal hx.ne]
  have hv0 : ∀ B, volume Bᶜ = 0 → (volume.withDensity (μ.rnDeriv volume)) Bᶜ = 0 :=
    fun B hB => withDensity_absolutelyContinuous volume _ hB
  have hμB : ∀ B, μ B = μ.singularPart volume B + (volume.withDensity (μ.rnDeriv volume)) B := by
    intro B
    conv_lhs => rw [← hdec]
    rfl
  have hsAc : μ.singularPart volume Aᶜᶜ = 0 := by rw [compl_compl]; exact hsA
  refine ⟨Aᶜ, hA.compl, hvA, hsAc, ?_, ?_⟩
  · rw [compl_compl, hwd]
    refine Measure.ext fun B hB => ?_
    rw [Measure.restrict_apply hB, hμB]
    have h1 : μ.singularPart volume (B ∩ A) = 0 := measure_mono_null inter_subset_right hsA
    have h2 : (volume.withDensity (μ.rnDeriv volume)) (B ∩ A) =
        (volume.withDensity (μ.rnDeriv volume)) B :=
      measure_inter_conull (hv0 A hvA)
    rw [h1, zero_add, h2]
  · refine Measure.ext fun B hB => ?_
    rw [Measure.restrict_apply hB, hμB]
    have h2 : (volume.withDensity (μ.rnDeriv volume)) (B ∩ Aᶜ) = 0 :=
      withDensity_absolutelyContinuous volume _ (measure_mono_null inter_subset_right hvA)
    have h3 : μ.singularPart volume (B ∩ Aᶜ) = μ.singularPart volume B :=
      measure_inter_conull hsAc
    rw [h2, add_zero, h3]

end

end Dens

end BHHLean
