import BHHLean.Defs
import BHHLean.ACL
import BHHLean.Binomial
import BHHLean.AlmostSure

/-!
# Main: T1, T (existence of the BHH constant), non-vacuity (M4 §1, §3)

SKELETON v2.  No direct `sorry` in this file; everything is proved from the upstream statements:
* `exists_tendsto_expectedTourLength_div_sqrt` (T1) = ACL + P2 + P4 + the strip bound for `β ≤ 4`;
* `bhh_existence` (T) = T1 + T3 (a.s. and `L²`);
* `exists_iid_uniform_sequence` (T_exists): the canonical sequence on `ℕ → Pt` with `infinitePi`.

Deviation from the M4 text (documented): points live in `Pt = ℝ × ℝ` with `euclidDist` (Defs), the
upper bound `β ≤ C_bhh` is the explicit `β ≤ 4` (prior-art strip bound `L ≤ 4√n + 4`) rather than an
unspecified absolute constant (an existentially quantified `C` would be vacuous).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-- Lower bound constant `c₀ = 1/(2√(2π))` for `β` (M4 P2(iv)). -/
def bhhLower : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))

lemma bhhLower_pos : 0 < bhhLower := by unfold bhhLower; positivity

/-- **T1.** `a n/√n → β` for some `β ∈ [1/(2√(2π)), 4]`. -/
theorem exists_tendsto_expectedTourLength_div_sqrt :
    ∃ β : ℝ, bhhLower ≤ β ∧ β ≤ 4 ∧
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
  refine ⟨β, hlow, ?_, hlim⟩
  -- `a n/√n ≤ 4 + 4/√n → 4`
  have h4 : Tendsto (fun n : ℕ => 4 + 4 / Real.sqrt (n : ℝ)) atTop (𝓝 4) := by
    have : Tendsto (fun n : ℕ => 4 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using this.const_add 4
  refine le_of_tendsto_of_tendsto hlim h4 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [div_le_iff₀ hs]
  have := expectedTourLength_le_strip n
  have e : (4 + 4 / Real.sqrt (n : ℝ)) * Real.sqrt n = 4 * Real.sqrt n + 4 := by
    field_simp
  linarith

/-- **T (BHH existence, uniform square).**  There is `β ∈ [1/(2√(2π)), 4]` such that for every
probability space and iid uniform `X₀, X₁, …`: `L(X₀..X_{n-1})/√n → β` a.s. (`IsBHHConstant β`) and in
`L²` (`IsBHHConstantL2 β`). -/
theorem bhh_existence :
    ∃ β : ℝ, bhhLower ≤ β ∧ β ≤ 4 ∧ IsBHHConstant β ∧ IsBHHConstantL2 β := by
  obtain ⟨β, hlow, hup, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt
  refine ⟨β, hlow, hup, ?_, ?_⟩
  · intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_of_expectation_limit hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  · intro Ω _ P _ X hX hind hlaw
    exact tendsto_L2_of_expectation_limit hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)

/-- **T_exists (non-vacuity).** The canonical sequence `X i ω = ω i` on `(ℕ → Pt, unitSquareInf)`
satisfies the hypotheses of `IsBHHConstant`/`IsBHHConstantL2`. -/
theorem exists_iid_uniform_sequence :
    (∀ i : ℕ, Measurable (fun ω : ℕ → Pt => ω i)) ∧
    iIndepFun (fun (i : ℕ) (ω : ℕ → Pt) => ω i) unitSquareInf ∧
    ∀ i : ℕ, unitSquareInf.map (fun ω : ℕ → Pt => ω i) = volume.restrict unitSquare := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [unitSquareInf, Measure.infinitePi_map_eval, Measure.map_id']
  · simp only [unitSquareInf, Measure.infinitePi_map_eval]
    exact unitSquareMeasure_eq_restrict

/-- Canonical-space corollary of `bhh_existence`, on `unitSquareInf`. -/
theorem bhh_existence_canonical :
    ∃ β : ℝ, bhhLower ≤ β ∧ β ≤ 4 ∧ IsBHHConstantCanonical β := by
  obtain ⟨β, hlow, hup, h, -⟩ := bhh_existence
  exact ⟨β, hlow, hup, h.canonical⟩

end

end BHHLean
