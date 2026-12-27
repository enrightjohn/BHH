import BHHLean.RandMST.Binom
import BHHLean.RandMST.AS
import BHHLean.RandMST.Half
import BHHLean.Main

/-!
# Random Euclidean MST: `M_n/√n → β_MST` a.s. and in `L²` (R1 §1 T-main, §2.7, §5 `Main`)

For EVERY probability space and iid uniform `X₀, X₁, …` in `[0,1]²` (the SAME quantification as
`IsBHHConstant`/`IsBHHConstantL2`), `M_n = mstE (X₀..X_{n-1})` (Euclidean minimum spanning tree
weight, tree-based `mstWeight` of `MST.lean` through `toE`) satisfies `M_n/√n → β` a.s. and
`E (M_n/√n - β)² → 0`.  Existence only (no value), as for BHH.  `1/4 ≤ β ≤ 4`; and for every
`β_TSP` with `IsBHHConstant β_TSP`: `β_TSP/2 ≤ β ≤ β_TSP` (from `MST ≤ OPT ≤ 2 MST`).
Non-vacuity: `exists_iid_uniform_sequence`, `bhh_existence`.

Proved in this file from upstream skeleton statements: ACL application, a.s./`L²` assembly, the
TSP comparison, uniqueness of the constant.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-- `β` is the random-MST constant (a.s.): same hypotheses as `IsBHHConstant`, functional `mstE`. -/
def IsMSTConstant (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => mstE (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ))
      atTop (𝓝 β)

/-- `β` is the random-MST constant (`L²`): same hypotheses as `IsBHHConstantL2`. -/
def IsMSTConstantL2 (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    Tendsto (fun n : ℕ =>
      ∫ ω, (mstE (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) atTop (𝓝 0)

/-- **Expectation limit (ACL).** `a n/√n → β` with `β ≥ 1/4`: `tendsto_of_cell_ineq` with
`hup` (`expectedMST_le_sqrt`), `hlow` (`expectedMST_ge`), `hcell` (`expectedMST_cell_ineq`), and
`quarter_le_of_tendsto` (the `1/4` is the optional `Half` chunk; ACL alone gives `c₀/2`). -/
theorem exists_tendsto_expectedMST_div_sqrt :
    ∃ β : ℝ, 1 / 4 ≤ β ∧ Tendsto (fun n : ℕ => expectedMST n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨C₂, hC₂, hup⟩ := expectedMST_le_sqrt
  obtain ⟨C₃, -, hcell⟩ := expectedMST_cell_ineq
  have hc : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) / 2 := by positivity
  obtain ⟨β, -, -, hlim⟩ := tendsto_of_cell_ineq expectedMST C₃
    (1 / (2 * Real.sqrt (2 * Real.pi)) / 2) C₂ hc
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [div_le_iff₀ hs]; exact hup n)
    (fun n hn => by
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
      rw [le_div_iff₀ hs]; exact expectedMST_ge n hn)
    hcell
  exact ⟨β, quarter_le_of_tendsto hlim, hlim⟩

/-- **Random MST constant, existence (a.s. and `L²`).** -/
theorem randMST_ae_L2 :
    ∃ β : ℝ, 1 / 4 ≤ β ∧ IsMSTConstant β ∧ IsMSTConstantL2 β := by
  obtain ⟨β, hβ, hlim⟩ := exists_tendsto_expectedMST_div_sqrt
  have hlim' : Tendsto (fun n : ℕ => (∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β) :=
    hlim
  refine ⟨β, hβ, ?_, ?_⟩
  · intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_mstE_of_expectation_limit hlim' P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  · intro Ω _ P _ X hX hind hlaw
    exact tendsto_L2_mstE_of_expectation_limit hlim' P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)

/-- **MST versus TSP constants.** Along one canonical sequence, `MST ≤ OPT ≤ 2 MST` for `n ≥ 2`. -/
theorem mstConstant_tsp_bounds {β βT : ℝ} (hM : IsMSTConstant β) (hT : IsBHHConstant βT) :
    βT / 2 ≤ β ∧ β ≤ βT := by
  obtain ⟨hm, hi, hl⟩ := exists_iid_uniform_sequence
  have h1 := hM (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  have h2 := hT (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  constructor
  · have h3 := hω2.div_const 2
    refine le_of_tendsto_of_tendsto h3 hω1 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h4 := euclidTourLength_le_two_mul_mstE hn (fun i : Fin n => ω i)
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · refine le_of_tendsto_of_tendsto hω1 hω2 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (mstE_le_euclidTourLength hn _) (Real.sqrt_nonneg _)

/-- **Main theorem (R1 T-main).** There is `β` with `1/4 ≤ β ≤ 4` such that `M_n/√n → β` a.s.
(`IsMSTConstant β`) and in `L²` (`IsMSTConstantL2 β`) for every probability space and iid uniform
sequence, and `β_TSP/2 ≤ β ≤ β_TSP` for every BHH constant `β_TSP`. -/
theorem randMST :
    ∃ β : ℝ, 1 / 4 ≤ β ∧ β ≤ 4 ∧ IsMSTConstant β ∧ IsMSTConstantL2 β ∧
      ∀ βT : ℝ, IsBHHConstant βT → βT / 2 ≤ β ∧ β ≤ βT := by
  obtain ⟨β, hβ, hae, hL2⟩ := randMST_ae_L2
  obtain ⟨βT, -, hT4, hT, -⟩ := bhh_existence
  exact ⟨β, hβ, (mstConstant_tsp_bounds hae hT).2.trans hT4, hae, hL2,
    fun _ h => mstConstant_tsp_bounds hae h⟩

/-- The constant is unique (the hypotheses are satisfiable, `exists_iid_uniform_sequence`, so the
statement is not vacuous). -/
theorem mstConstant_unique {β β' : ℝ} (h : IsMSTConstant β) (h' : IsMSTConstant β') : β = β' := by
  obtain ⟨hm, hi, hl⟩ := exists_iid_uniform_sequence
  have h1 := h (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  have h2 := h' (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  exact tendsto_nhds_unique hω1 hω2

end

end BHHLean
