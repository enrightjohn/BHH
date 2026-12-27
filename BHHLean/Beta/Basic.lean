import BHHLean.Main
import BHHLean.RandMST.Main
import BHHLean.Steiner.Main
import BHHLean.ClarkEvans.Main

/-!
# Beta bounds, step 0: strip-free limit statements (B-batch, `docs/proofs/SKELETON_B.md`)

`exists_tendsto_expectedTourLength_div_sqrt`, `Dens.tendsto_expectedTourLength_of_isBHHConstant`,
`steiner_existence`, ... all depend (as proof terms) on the ported strip lemma
`TourGeomAux_strip.lean`, because their statements carry a `β ≤ 4` conjunct.  The versions here drop
that conjunct and are checked (see the doc) not to depend on the strip lemma, so that the new bounds
`β ≤ 2`, `β_M ≤ 1`, `β_S ≤ 1` are independent of it.  No `sorry`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Beta

noncomputable section

/-- `a n/√n → β` for some `β ≥ c₀`, WITHOUT the strip bound (T1 minus the `β ≤ 4` conjunct). -/
theorem exists_tendsto_expectedTourLength_div_sqrt_free :
    ∃ β : ℝ, bhhLower ≤ β ∧
      Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨C₂, hC₂, hup⟩ := expectedTourLength_le_sqrt
  obtain ⟨C₃, -, hcell⟩ := expectedTourLength_cell_ineq
  obtain ⟨β, hlow, -, hlim⟩ := tendsto_of_cell_ineq expectedTourLength C₃ bhhLower C₂ bhhLower_pos
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [div_le_iff₀ hs]; exact hup n)
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
      rw [le_div_iff₀ hs]; exact expectedTourLength_ge n hn)
    hcell
  exact ⟨β, hlow, hlim⟩

/-- Strip-free existence of the BHH constant (a.s. and `L²`), as `bhh_existence` without `β ≤ 4`. -/
theorem bhh_existence_free :
    ∃ β : ℝ, bhhLower ≤ β ∧ IsBHHConstant β ∧ IsBHHConstantL2 β := by
  obtain ⟨β, hlow, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt_free
  refine ⟨β, hlow, ?_, ?_⟩
  · intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_of_expectation_limit hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  · intro Ω _ P _ X hX hind hlaw
    exact tendsto_L2_of_expectation_limit hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)

/-- `IsBHHConstant β` forces `a n/√n → β` (strip-free copy of
`Dens.tendsto_expectedTourLength_of_isBHHConstant`). -/
theorem tendsto_expectedTourLength_of_isBHHConstant {β : ℝ} (h : IsBHHConstant β) :
    Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨β₀, -, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt_free
  have h0 : IsBHHConstant β₀ := by
    intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_of_expectation_limit hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  have hβ : β = β₀ := by
    obtain ⟨ω, hω1, hω2⟩ := (h.canonical.and h0.canonical).exists
    exact tendsto_nhds_unique hω1 hω2
  rwa [hβ]

/-- `IsMSTConstant β` forces `E M_n/√n → β` (existence of the expectation limit plus uniqueness).
Strip-free (`randMST_ae_L2` does not use the strip bound). -/
theorem tendsto_expectedMST_of_isMSTConstant {β : ℝ} (h : IsMSTConstant β) :
    Tendsto (fun n : ℕ => expectedMST n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨β₀, -, hlim⟩ := exists_tendsto_expectedMST_div_sqrt
  have hlim' : Tendsto (fun n : ℕ => (∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β₀) :=
    hlim
  have h0 : IsMSTConstant β₀ := by
    intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_mstE_of_expectation_limit hlim' P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  rwa [mstConstant_unique h h0]

/-- Strip-free `E S_n/√n → β_S` for the Steiner constant. -/
theorem exists_tendsto_expectedSteiner_div_sqrt_free :
    ∃ β : ℝ, bhhLower / 2 ≤ β ∧
      Tendsto (fun n : ℕ => Steiner.expectedSteiner n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨C₂, hC₂, hup⟩ := Steiner.expectedSteiner_le_sqrt
  obtain ⟨C₃, -, hcell⟩ := Steiner.expectedSteiner_cell_ineq
  have hc : 0 < bhhLower / 2 := half_pos bhhLower_pos
  obtain ⟨β, hlow, -, hlim⟩ := tendsto_of_cell_ineq Steiner.expectedSteiner C₃ (bhhLower / 2) C₂ hc
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [div_le_iff₀ hs]; exact hup n)
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
      rw [le_div_iff₀ hs]; exact Steiner.expectedSteiner_ge n hn)
    hcell
  exact ⟨β, hlow, hlim⟩

/-- `IsSteinerConstant β` forces `E S_n/√n → β` (strip-free). -/
theorem tendsto_expectedSteiner_of_isSteinerConstant {β : ℝ} (h : Steiner.IsSteinerConstant β) :
    Tendsto (fun n : ℕ => Steiner.expectedSteiner n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨β₀, -, hlim⟩ := exists_tendsto_expectedSteiner_div_sqrt_free
  have h0 : Steiner.IsSteinerConstant β₀ := by
    intro Ω _ P _ X hX hind hlaw
    exact Steiner.ae_tendsto_of_expectation_limit_steiner hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  rwa [Steiner.steinerConstant_unique h h0]

end

end Beta

end BHHLean
