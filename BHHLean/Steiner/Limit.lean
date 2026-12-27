import BHHLean.Steiner.Growth
import BHHLean.Steiner.Strat
import BHHLean.Binomial
import BHHLean.ACL

/-!
# Steiner, step 7: the limit `a_S n/√n → β_S` and comparison with `β_TSP` (S1 §4 P4, ACL)

SKELETON S.  Pure glue.  `integral_binomial_le_of_growth` (P4a, abstract in `a`) and
`tendsto_of_cell_ineq` (ACL, pure analysis) are imported UNCHANGED.  P4: from
`expectedSteiner_le_stratified`, `E a_S(N) ≤ a_S κ + (C₁+C₂) κ^{1/4}` gives
`a_S n ≤ m a_S κ + C₃ m κ^{1/4}`, `C₃ = C₁ + C₂ + (1+√2)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Steiner

noncomputable section

/-- **P4 (binomial inequality (star) for `S`).**  For `κ ≥ 2`, `n, m ≥ 1`, `(κ-1) m² < n ≤ κ m²`:
`a_S n ≤ m a_S κ + C₃ m κ^{1/4}`. -/
theorem expectedSteiner_cell_ineq : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ,
    1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      expectedSteiner n ≤
        m * expectedSteiner κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hinc⟩ := expectedSteiner_add_le
  obtain ⟨C₂, hC₂, hup⟩ := expectedSteiner_le_sqrt
  have hC' : 0 ≤ steinerCellConst := by unfold steinerCellConst; positivity
  refine ⟨C₁ + C₂ + steinerCellConst, by positivity, fun κ hκ n m hn hm h1 h2 => ?_⟩
  have hP3 := expectedSteiner_le_stratified (m := m) n hm
  have hbin := integral_binomial_le_of_growth hC₁ hC₂ expectedSteiner_nonneg
    expectedSteiner_mono hinc hup hκ hm h1 h2
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ κ)) (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hbin hm0
  have hC'm : steinerCellConst * m ≤ steinerCellConst * m * (κ : ℝ) ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hκ1
  nlinarith [hP3, hmul, hC'm]

/-- **T1 for `S`.** `a_S n/√n → β_S` for some `β_S ∈ [c₀/2, 4]`, `c₀ = bhhLower`
(ACL with `c₀/2` from P2(iv), `C₂` from P2(iii), cell inequality P4; the `4` from the strip bound
exactly as in `exists_tendsto_expectedTourLength_div_sqrt`). -/
theorem exists_tendsto_expectedSteiner_div_sqrt :
    ∃ β : ℝ, bhhLower / 2 ≤ β ∧ β ≤ 4 ∧
      Tendsto (fun n : ℕ => expectedSteiner n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨C₂, hC₂, hup⟩ := expectedSteiner_le_sqrt
  obtain ⟨C₃, -, hcell⟩ := expectedSteiner_cell_ineq
  have hc : 0 < bhhLower / 2 := half_pos bhhLower_pos
  obtain ⟨β, hlow, -, hlim⟩ := tendsto_of_cell_ineq expectedSteiner C₃ (bhhLower / 2) C₂ hc
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [div_le_iff₀ hs]; exact hup n)
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
      rw [le_div_iff₀ hs]; exact expectedSteiner_ge n hn)
    hcell
  refine ⟨β, hlow, ?_, hlim⟩
  have h4 : Tendsto (fun n : ℕ => 4 + 4 / Real.sqrt (n : ℝ)) atTop (𝓝 4) := by
    have : Tendsto (fun n : ℕ => 4 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using this.const_add 4
  refine le_of_tendsto_of_tendsto hlim h4 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [div_le_iff₀ hs]
  have := expectedSteiner_le_strip n
  have e : (4 + 4 / Real.sqrt (n : ℝ)) * Real.sqrt n = 4 * Real.sqrt n + 4 := by
    field_simp
  linarith

/-- **Comparison at the level of expectations** (P2(v) + `le_of_tendsto_of_tendsto`):
`β_TSP / 2 ≤ β_S ≤ β_TSP`.  (`β_S ≤ β_MST` is NOT claimed: there is no MST limit theorem here.) -/
theorem beta_steiner_comparison {β βT : ℝ}
    (hS : Tendsto (fun n : ℕ => expectedSteiner n / Real.sqrt n) atTop (𝓝 β))
    (hT : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 βT)) :
    βT / 2 ≤ β ∧ β ≤ βT := by
  have hs : ∀ n : ℕ, 0 ≤ Real.sqrt (n : ℝ) := fun n => Real.sqrt_nonneg _
  constructor
  · refine le_of_tendsto_of_tendsto (hT.div_const 2) hS (Eventually.of_forall fun n => ?_)
    show expectedTourLength n / Real.sqrt n / 2 ≤ _
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith [expectedTourLength_le_two_mul_expectedSteiner n])
      (hs n)
  · exact le_of_tendsto_of_tendsto hS hT (Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (expectedSteiner_le_expectedTourLength n) (hs n))

end

end Steiner

end BHHLean
