import BHHLean.DimDens.Future
import BHHLean.Dim.Main

/-!
# Unconditional BHH for densities on `[0,1]^d`, `d ≥ 2` (X1 §0 `T_X1`, unconditional wrapper)

`Dim.exists_tendsto_expectedTourLength_div_pow` gives `β` with `E L_n/n^α → β`; feeding it to
`bhh_density_dim_of_beta` removes `hbeta`.  The same `β` is the uniform constant of
`Dim.bhh_existence_dim` (`f = 1`, `powInt d 1 = 1`), and it lies in `[2^(-2-1/d), c_S]`.
Not claimed: singular part, unbounded support, rates, the value of `β`, `d = 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- **Full BHH for densities on the unit cube (unconditional).**  For `d ≥ 2` there is `β > 0` (in
`[2^(-2-1/d), stripConst d]`) which is the uniform BHH constant (a.s. and `L²`), with `powInt d 1 = 1`,
and for every `IsDensD d f` and every iid sequence of law `densD d f` on any probability space,
`L_n/n^((d-1)/d) → β ∫_Q f^((d-1)/d)` a.s. and in `L²`. -/
theorem bhh_density_dim (hd : 2 ≤ d) :
    ∃ β : ℝ, 0 < β ∧ Dim.bhhLower d ≤ β ∧ β ≤ Dim.stripConst d ∧
      Dim.IsBHHConstant d β ∧ Dim.IsBHHConstantL2 d β ∧ powInt d (fun _ => (1 : ℝ)) = 1 ∧
      ∀ f : Dim.Pt d → ℝ, IsDensD d f →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Dim.Pt d), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = densD d f) →
        (∀ᵐ ω ∂P, Tendsto
          (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω) /
            (n : ℝ) ^ (((d : ℝ) - 1) / d))
          atTop (𝓝 (β * powInt d f))) ∧
        Tendsto (fun n : ℕ =>
          ∫ ω, (Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ (((d : ℝ) - 1) / d)
            - β * powInt d f) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨β, hlow, hup, hlim⟩ := Dim.exists_tendsto_expectedTourLength_div_pow hd
  refine ⟨β, lt_of_lt_of_le (Dim.bhhLower_pos d) hlow, hlow, hup, ?_, ?_, powInt_one, ?_⟩
  · intro Ω _ P _ X hX hind hlaw
    exact Dim.ae_tendsto_of_expectation_limit hd hlim P X hX hind
      (fun i => (hlaw i).trans (Dim.cubeMeasure_eq_restrict d).symm)
  · intro Ω _ P _ X hX hind hlaw
    exact Dim.tendsto_L2_of_expectation_limit hd hlim P X hX hind
      (fun i => (hlaw i).trans (Dim.cubeMeasure_eq_restrict d).symm)
  · intro f hf Ω _ P _ X hX hind hlaw
    exact bhh_density_dim_of_beta hd hlim hf P X hX hind hlaw

/-- Non-vacuity: `f = 1` is a density, `densD d 1` is the uniform law, and a canonical iid sequence of
law `densD d f` exists for every density. -/
theorem bhh_density_dim_nonvacuous (hd : 2 ≤ d) :
    IsDensD d (fun _ => (1 : ℝ)) ∧ densD d (fun _ => (1 : ℝ)) = Dim.cubeMeasure d ∧
    ∀ f : Dim.Pt d → ℝ, IsDensD d f → ∃ _ : IsProbabilityMeasure (densInfD d f),
      (∀ i : ℕ, Measurable (fun ω : ℕ → Dim.Pt d => ω i)) ∧
      iIndepFun (fun (i : ℕ) (ω : ℕ → Dim.Pt d) => ω i) (densInfD d f) ∧
      ∀ i : ℕ, (densInfD d f).map (fun ω : ℕ → Dim.Pt d => ω i) = densD d f :=
  ⟨isDensD_one, densD_one, fun _ hf => exists_iid_densD_sequence hf⟩

end

end DimDens

end BHHLean
