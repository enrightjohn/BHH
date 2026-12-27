import BHHLean.DimDens.AlmostSureGen
import BHHLean.DimDens.VarianceGen
import BHHLean.DimDens.TVCoupling
import BHHLean.DimDens.StepUpper
import BHHLean.DimDens.GridApprox

/-!
# D-up_d: BHH upper bound for a density in dimension `d` (X1 §2.3)

Setting: `f` a probability density on the cube (`IsDensD d f`), `β` entering through
`hbeta : BetaLim d β` (`a(n)/n^α → β`, the constant of `Dim.bhh_existence_dim`).
* `limsup_lawTourD_density_le`: `limsup a_f(n)/n^α ≤ β ∫_Q f^α`.  Proof (fork of
  `Dens.limsup_lawTour_density_le`): `w = cellWeightD m f`, `f_m = stepDensD m f`;
  `lawTourD_le_add_tvDensD` (`a_f ≤ a_{f_m} + c_S (n TV)^α + 2√d`), `stepMeasureD_eq_densD`,
  `limsup_stepD_le`, `powInt_stepFunD`, `powInt_stepDensD_le`:
  `limsup g_f ≤ β S_m + c_S TV^α ≤ β powInt f + (β + c_S)(2 TV)^α`, then `m → ∞`
  (`tendsto_tvDensD_stepDensD`).
* `ae_limsupLE_densityD`: a.s. version for ANY iid sequence of law `densD d f`
  (`ae_limsupLE_of_expectation_limsupLE` with `VarBound d _ (16 d)`).
* `exists_iid_densD_sequence`: non-vacuity (canonical sequence on `ℕ → Pt d`).
Singular part of the law is NOT covered.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- `Var L_n ≤ 16 d n^((d-2)/d)` for the law `densD d f` (from `VarianceGen`). -/
theorem varBound_densD (hd : 2 ≤ d) {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    VarBound d (densD d f) (16 * d) := by
  have := hf.isProbabilityMeasure
  intro n hn
  exact variance_euclidTourLength_le_gen hd (densD d f) (densD_compl f) hn

/-- **D-up_d (expectation).** `limsup a_f(n)/n^α ≤ β ∫_Q f^α`. -/
theorem limsup_lawTourD_density_le (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β)
    {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    Dens.LimsupLE (fun n : ℕ => lawTourD (densD d f) n / (n : ℝ) ^ Dim.alpha d)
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
  have hSle := powInt_stepDensD_le hd hm0 hf
  have hTnn : 0 ≤ T m := tvDensD_nonneg _ _
  have hstep := limsup_stepD_le hd hbeta hm0 hw (ε / 4) (by linarith)
  rw [hν, hSm] at hstep
  have h7 : ∀ᶠ n : ℕ in atTop, 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d < ε / 4 := by
    have : Tendsto (fun n : ℕ => 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)
    exact this.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  filter_upwards [hstep, h7, eventually_gt_atTop 0] with n h1 h2 hn0
  have hs : 0 < (n : ℝ) ^ Dim.alpha d := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hD := lawTourD_le_add_tvDensD hd hf hfm n
  have hmul : ((n : ℝ) * T m) ^ Dim.alpha d = (n : ℝ) ^ Dim.alpha d * T m ^ Dim.alpha d :=
    Real.mul_rpow (Nat.cast_nonneg n) hTnn
  have hdiv : lawTourD (densD d f) n / (n : ℝ) ^ Dim.alpha d ≤
      lawTourD (densD d (stepDensD d m f)) n / (n : ℝ) ^ Dim.alpha d + cS * T m ^ Dim.alpha d +
        2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d := by
    rw [div_le_iff₀ hs]
    have e : (lawTourD (densD d (stepDensD d m f)) n / (n : ℝ) ^ Dim.alpha d +
        cS * T m ^ Dim.alpha d + 2 * Real.sqrt d / (n : ℝ) ^ Dim.alpha d) * (n : ℝ) ^ Dim.alpha d =
        lawTourD (densD d (stepDensD d m f)) n + cS * ((n : ℝ) ^ Dim.alpha d * T m ^ Dim.alpha d) +
          2 * Real.sqrt d := by
      field_simp
    rw [e]
    rw [hmul] at hD
    linarith
  have hβS : β * powInt d (stepDensD d m f) ≤
      β * powInt d f + β * (2 * T m) ^ Dim.alpha d := by
    have := mul_le_mul_of_nonneg_left hSle hβ0
    linarith
  linarith

/-- **D-up_d (a.s.).**  For every iid sequence `X` of law `densD d f` on any probability space:
a.s. `limsup L(X₀..X_{n-1})/n^α ≤ β ∫_Q f^α` (junk-free form). -/
theorem ae_limsupLE_densityD (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β)
    {f : Dim.Pt d → ℝ} (hf : IsDensD d f)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = densD d f) :
    ∀ᵐ ω ∂P, Dens.LimsupLE
      (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d)
      (β * powInt d f) := by
  have := hf.isProbabilityMeasure
  exact ae_limsupLE_of_expectation_limsupLE hd (densD d f) (densD_compl f) (varBound_densD hd hf)
    (limsup_lawTourD_density_le hd hbeta hf) P X hX hind hlaw

/-- Canonical iid sequence with law `densD d f` (non-vacuity of the hypotheses). -/
def densInfD (d : ℕ) (f : Dim.Pt d → ℝ) : Measure (ℕ → Dim.Pt d) :=
  Measure.infinitePi fun _ : ℕ => densD d f

theorem isProbabilityMeasure_densInfD {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    IsProbabilityMeasure (densInfD d f) := by
  have := hf.isProbabilityMeasure
  unfold densInfD; infer_instance

theorem exists_iid_densD_sequence {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    ∃ _ : IsProbabilityMeasure (densInfD d f),
    (∀ i : ℕ, Measurable (fun ω : ℕ → Dim.Pt d => ω i)) ∧
    iIndepFun (fun (i : ℕ) (ω : ℕ → Dim.Pt d) => ω i) (densInfD d f) ∧
    ∀ i : ℕ, (densInfD d f).map (fun ω : ℕ → Dim.Pt d => ω i) = densD d f := by
  have := hf.isProbabilityMeasure
  have := isProbabilityMeasure_densInfD hf
  refine ⟨this, fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [densInfD, Measure.infinitePi_map_eval, Measure.map_id']
  · simp only [densInfD, Measure.infinitePi_map_eval]

end

end DimDens

end BHHLean
