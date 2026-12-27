import BHHLean.ClarkEvans.Expect
import BHHLean.ClarkEvans.AS
import BHHLean.Main

/-!
# Clark–Evans theorem: `N_n/√n → 1/2` a.s. and in `L²` (C1 §1 T-E, T-AS, T-L2; §4 `Main`)

For every probability space and iid uniform `X₀, X₁, …` in `[0,1]²` (the SAME quantification as
`IsBHHConstant`/`IsBHHConstantL2`), `N(X₀..X_{n-1}) = ∑ᵢ min_{m≠i} |Xᵢ - Xₘ|` satisfies
`N_n/√n → 1/2` a.s. and `E (N_n/√n - 1/2)² → 0`.  Constant: uniform square, Euclidean metric,
nearest neighbour (`k = 1`), `N` a sum (not a mean).  Non-vacuity: reuse `exists_iid_uniform_sequence`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-- Clark–Evans statement (a.s.), mirror of `IsBHHConstant` for `nnSum`. -/
def IsClarkEvansConstant (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => nnSum (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ))
      atTop (𝓝 β)

/-- Clark–Evans statement (`L²`), mirror of `IsBHHConstantL2` for `nnSum`. -/
def IsClarkEvansConstantL2 (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    Tendsto (fun n : ℕ =>
      ∫ ω, (nnSum (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) atTop (𝓝 0)

/-- **Clark–Evans, a.s.** -/
theorem clarkEvans_ae : IsClarkEvansConstant (1 / 2) := by
  intro Ω _ P _ X hX hind hlaw
  exact ae_tendsto_nnSum_of_expectation_limit tendsto_expectation_nnSum P X hX hind
    (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)

/-- **Clark–Evans, `L²`.** -/
theorem clarkEvans_L2 : IsClarkEvansConstantL2 (1 / 2) := by
  intro Ω _ P _ X hX hind hlaw
  exact tendsto_L2_nnSum_of_expectation_limit tendsto_expectation_nnSum P X hX hind
    (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)

/-- **Main theorem (C1).** `N_n/√n → 1/2` a.s. and in `L²` for iid uniform points in `[0,1]²`. -/
theorem clarkEvans : IsClarkEvansConstant (1 / 2) ∧ IsClarkEvansConstantL2 (1 / 2) :=
  ⟨clarkEvans_ae, clarkEvans_L2⟩

/-- The constant is unique: any `β` with `IsClarkEvansConstant β` equals `1/2` (the hypotheses are
satisfiable, `exists_iid_uniform_sequence`, so the statement is not vacuous). -/
theorem clarkEvansConstant_unique {β : ℝ} (h : IsClarkEvansConstant β) : β = 1 / 2 := by
  obtain ⟨hm, hi, hl⟩ := exists_iid_uniform_sequence
  have h1 := h (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  have h2 := clarkEvans_ae (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  exact tendsto_nhds_unique hω1 hω2

end

end BHHLean
