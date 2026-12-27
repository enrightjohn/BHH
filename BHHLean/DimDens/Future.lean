import BHHLean.DimDens.UpperDensity
import BHHLean.DimDens.StepLower

/-!
# Lower half for densities and the BHH equality in dimension `d` (X1 §2.6 last line, §3 `Future`)

Fork of the second half of `Dens.Future`.
* `sepSuperD_of_separated`: D-SA (`sum_tour_le_tour_add_of_separated`) in the universe-0 hypothesis form;
* `liminf_lawTourD_density_ge`: `liminf a_f(n)/n^α ≥ β ∫_Q f^α` (reverse the roles in D-up:
  `lawTourD_le_add_tvDensD` with `f, f_m` swapped, `liminf_stepD_ge`, `powInt f ≤ powInt f_m + (2TV)^α`);
* `tendsto_lawTourD_density`: `a_f(n)/n^α → β ∫_Q f^α` (proved glue);
* `bhh_density_dim_of_beta`: a.s. AND `L²` convergence of `L_n/n^α` for every iid sequence of law
  `densD d f` (proved glue from `AlmostSureGen`, `VarianceGen`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- D-SA in the universe-0 hypothesis form. -/
theorem sepSuperD_of_separated (hd : 2 ≤ d) : SepSuperD d :=
  fun {_ _} _ _ _ y c {_ _} hs hγ hbox hsep =>
    sum_tour_le_tour_add_of_separated hd y c hs hγ hbox hsep

/-- **Lower half for densities.** -/
theorem liminf_lawTourD_density_ge (hSA : SepSuperD d) (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β)
    {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    Dens.LiminfGE (fun n : ℕ => lawTourD (densD d f) n / (n : ℝ) ^ Dim.alpha d)
      (β * powInt d f) := by
  intro ε hε
  have hα0 : 0 < Dim.alpha d := Dim.alpha_pos hd
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (Dim.expectedTourLength_nonneg d n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set cS : ℝ := Dim.stripConst d with hcS
  set T : ℕ → ℝ := fun m => tvDensD d f (stepDensD d m f) with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_tvDensD_stepDensD (by omega) hf
  have hc : Continuous (fun x : ℝ => x ^ Dim.alpha d) := Real.continuous_rpow_const hα0.le
  have hφ : Tendsto (fun m : ℕ => cS * T m ^ Dim.alpha d + β * (2 * T m) ^ Dim.alpha d) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun m => T m ^ Dim.alpha d) atTop (𝓝 0) := by
      have := (hc.tendsto 0).comp hT
      rw [Real.zero_rpow hα0.ne'] at this
      exact this
    have h2 : Tendsto (fun m => (2 * T m) ^ Dim.alpha d) atTop (𝓝 0) := by
      have hc2 : Continuous (fun x : ℝ => (2 * x) ^ Dim.alpha d) :=
        hc.comp (continuous_const.mul continuous_id)
      have := (hc2.tendsto 0).comp hT
      simp only [mul_zero, Real.zero_rpow hα0.ne'] at this
      exact this
    simpa using (h1.const_mul cS).add (h2.const_mul β)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧
      cS * T m ^ Dim.alpha d + β * (2 * T m) ^ Dim.alpha d < ε / 2 :=
    ((eventually_gt_atTop 0).and
      (hφ.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))).exists
  set w := cellWeightD d m f with hwdef
  have hw : IsWeightD d m w := isWeightD_cellWeight (by omega) hm0 hf
  have hfm : IsDensD d (stepDensD d m f) := isDensD_stepDensD (by omega) hm0 hf
  have hν : stepMeasureD d m w = densD d (stepDensD d m f) :=
    stepMeasureD_eq_densD (by omega) hm0 hw
  have hSm : (1 / (m : ℝ)) * ∑ j, w j ^ Dim.alpha d = powInt d (stepDensD d m f) :=
    (powInt_stepFunD (by omega) hm0 hw).symm
  have hSle : powInt d f ≤ powInt d (stepDensD d m f) + (2 * T m) ^ Dim.alpha d := by
    have := (abs_le.1 (abs_powInt_sub_le hd hf hfm)).2
    linarith
  have hTnn : 0 ≤ T m := tvDensD_nonneg _ _
  have hstep := liminf_stepD_ge hSA hd hbeta hm0 hw (ε / 4) (by linarith)
  rw [hν, hSm] at hstep
  have h7 : ∀ᶠ n : ℕ in atTop, 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d < ε / 4 := by
    have : Tendsto (fun n : ℕ => 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)
    exact this.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  filter_upwards [hstep, h7, eventually_gt_atTop 0] with n h1 h2 hn0
  have hs : 0 < (n : ℝ) ^ Dim.alpha d := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hD := lawTourD_le_add_tvDensD hd hfm hf n
  rw [tvDensD_comm (stepDensD d m f) f] at hD
  have hmul : ((n : ℝ) * T m) ^ Dim.alpha d = (n : ℝ) ^ Dim.alpha d * T m ^ Dim.alpha d :=
    Real.mul_rpow (Nat.cast_nonneg n) hTnn
  have hdiv : lawTourD (densD d (stepDensD d m f)) n / (n : ℝ) ^ Dim.alpha d -
      cS * T m ^ Dim.alpha d - 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d ≤
      lawTourD (densD d f) n / (n : ℝ) ^ Dim.alpha d := by
    rw [← sub_nonneg]
    have e : lawTourD (densD d f) n / (n : ℝ) ^ Dim.alpha d -
        (lawTourD (densD d (stepDensD d m f)) n / (n : ℝ) ^ Dim.alpha d -
          cS * T m ^ Dim.alpha d - 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d) =
        (lawTourD (densD d f) n - lawTourD (densD d (stepDensD d m f)) n +
          cS * ((n : ℝ) ^ Dim.alpha d * T m ^ Dim.alpha d) + 2 * Real.sqrt d) /
            (n : ℝ) ^ Dim.alpha d := by
      field_simp
      ring
    rw [e]
    apply div_nonneg _ hs.le
    rw [hmul] at hD
    linarith
  have hβS : β * powInt d f - β * (2 * T m) ^ Dim.alpha d ≤ β * powInt d (stepDensD d m f) := by
    have := mul_le_mul_of_nonneg_left hSle hβ0
    linarith
  linarith

/-- **Final equality (expectation).**  `a_f(n)/n^α → β ∫_Q f^α`. -/
theorem tendsto_lawTourD_density (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β)
    {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    Tendsto (fun n : ℕ => lawTourD (densD d f) n / (n : ℝ) ^ Dim.alpha d) atTop
      (𝓝 (β * powInt d f)) :=
  Dens.tendsto_of_limsupLE_of_liminfGE (limsup_lawTourD_density_le hd hbeta hf)
    (liminf_lawTourD_density_ge (sepSuperD_of_separated hd) hd hbeta hf)

/-- **BHH for a density in dimension `d`, given the constant** (X1 §0, `T_X1`).
For `IsDensD d f`, `β` with `a(n)/n^α → β`, and every iid sequence of law `densD d f`:
`L_n/n^((d-1)/d) → β ∫_Q f^((d-1)/d)` almost surely AND in `L²`. -/
theorem bhh_density_dim_of_beta (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β)
    {f : Dim.Pt d → ℝ} (hf : IsDensD d f)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = densD d f) :
    (∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ (((d : ℝ) - 1) / d))
        atTop (𝓝 (β * powInt d f))) ∧
    Tendsto (fun n : ℕ =>
        ∫ ω, (Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ (((d : ℝ) - 1) / d) -
          β * powInt d f) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have := hf.isProbabilityMeasure
  exact ⟨ae_tendsto_of_expectation_limit_gen hd (densD d f) (densD_compl f) (varBound_densD hd hf)
      (tendsto_lawTourD_density hd hbeta hf) P X hX hind hlaw,
    tendsto_L2_of_expectation_limit_gen hd (densD d f) (densD_compl f) (varBound_densD hd hf)
      (tendsto_lawTourD_density hd hbeta hf) P X hX hind hlaw⟩

end

end DimDens

end BHHLean
