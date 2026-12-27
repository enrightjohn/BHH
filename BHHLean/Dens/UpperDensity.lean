import BHHLean.Dens.Defs
import BHHLean.Dens.AlmostSureGen
import BHHLean.Dens.TVCoupling
import BHHLean.Dens.StratifyW
import BHHLean.Dens.StepUpper
import BHHLean.Dens.GridApprox
import BHHLean.Main

/-!
# D-up: BHH upper bound for a density (D2 doc §1 D-up, §2.4, §2.6)

Setting: `f` a probability density on the unit square (`IsDens f`), `β` the uniform BHH constant,
entering through `hbeta : a(n)/√n → β` (not an existential), or `IsBHHConstant β` (equivalent:
`tendsto_expectedTourLength_of_isBHHConstant`).

* `limsup_lawTour_density_le`:  `limsup a_f(n)/√n ≤ β ∫_S √f`.
  Proof (doc §2.4): `w = cellWeight m f`, `f_m = stepDens m f`; `lawTour_le_add_tvDens`
  (D-TV, `a_f ≤ a_{f_m} + 4√(n TV) + 7`) with `dens f_m = stepMeasure m w`
  (`stepMeasure_eq_dens`), `limsup_step_le`, `sqrtInt_stepFun`, `sqrtInt_stepDens_le`:
  `limsup g_f ≤ β S_m + 4 √TV ≤ β ∫√f + β √(2 TV) + 4 √TV`, then `m → ∞`
  (`tendsto_tvDens_stepDens`).  (The doc drops the factor `β` in front of `√(2 TV)`; harmless.)
* `ae_limsupLE_density`, `ae_limsup_density_le`: a.s. version for ANY iid sequence of law `dens f`
  (`ae_limsupLE_of_expectation_limsupLE`, `variance_euclidTourLength_le_gen`).
* `bhh_density_upper`: with `IsBHHConstant β`; `bhh_density_upper_exists`: gives the pair
  (`β`, `bhhLower ≤ β ≤ 4`, `IsBHHConstant β`) together with the density statement.
* `exists_iid_dens_sequence`: non-vacuity (canonical sequence on `ℕ → Pt`).

The singular part of `μ` is NOT covered: the theorem is for `μ = dens f`, `f ∈ L¹(S)`, `∫_S f = 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Dens

noncomputable section

/-- **D-up (expectation).** `limsup a_f(n)/√n ≤ β ∫_S √f`. -/
theorem limsup_lawTour_density_le {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f) :
    LimsupLE (fun n : ℕ => lawTour (dens f) n / Real.sqrt n) (β * sqrtInt f) := by
  intro ε hε
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)
  set T : ℕ → ℝ := fun m => tvDens f (stepDens m f) with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_tvDens_stepDens hf
  have hφ : Tendsto (fun m : ℕ => 4 * Real.sqrt (T m) + β * Real.sqrt (2 * T m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (T m)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hT
      rw [Real.sqrt_zero] at this
      exact this
    have h2 : Tendsto (fun m => Real.sqrt (2 * T m)) atTop (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => Real.sqrt (2 * x)) :=
        Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      have := (hc.tendsto 0).comp hT
      simp only [mul_zero, Real.sqrt_zero] at this
      exact this
    simpa using (h1.const_mul 4).add (h2.const_mul β)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧
      4 * Real.sqrt (T m) + β * Real.sqrt (2 * T m) < ε / 2 :=
    ((eventually_gt_atTop 0).and (hφ.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))).exists
  set w := cellWeight m f with hwdef
  have hw : IsWeight w := isWeight_cellWeight hm0 hf
  have hfm : IsDens (stepDens m f) := isDens_stepDens hm0 hf
  have hν : stepMeasure m w = dens (stepDens m f) := stepMeasure_eq_dens hm0 hw
  have hSm : (1 / (m : ℝ)) * ∑ j, Real.sqrt (w j) = sqrtInt (stepDens m f) :=
    (sqrtInt_stepFun hm0 hw).symm
  have hSle := sqrtInt_stepDens_le hm0 hf
  have hTnn : 0 ≤ T m := tvDens_nonneg _ _
  have hstep := limsup_step_le hbeta hm0 hw (ε / 4) (by linarith)
  rw [hν, hSm] at hstep
  have h7 : ∀ᶠ n : ℕ in atTop, 7 / Real.sqrt (n : ℝ) < ε / 4 := by
    have : Tendsto (fun n : ℕ => 7 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact this.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  filter_upwards [hstep, h7, eventually_gt_atTop 0] with n h1 h2 hn0
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hD := lawTour_le_add_tvDens hf hfm n
  have hsq : Real.sqrt ((n : ℝ) * T m) = Real.sqrt n * Real.sqrt (T m) :=
    Real.sqrt_mul (Nat.cast_nonneg n) _
  have hdiv : lawTour (dens f) n / Real.sqrt n ≤
      lawTour (dens (stepDens m f)) n / Real.sqrt n + 4 * Real.sqrt (T m) + 7 / Real.sqrt n := by
    rw [div_le_iff₀ hs]
    have e : (lawTour (dens (stepDens m f)) n / Real.sqrt n + 4 * Real.sqrt (T m) +
        7 / Real.sqrt n) * Real.sqrt n =
        lawTour (dens (stepDens m f)) n + 4 * (Real.sqrt n * Real.sqrt (T m)) + 7 := by
      field_simp
    rw [e]
    rw [hsq] at hD
    linarith
  have hβS : β * sqrtInt (stepDens m f) ≤ β * sqrtInt f + β * Real.sqrt (2 * T m) := by
    have := mul_le_mul_of_nonneg_left hSle hβ0
    linarith
  linarith

/-- **D-up (a.s.).**  For every iid sequence `X` of law `dens f` on any probability space:
a.s. `limsup L(X₀..X_{n-1})/√n ≤ β ∫_S √f` (junk-free form). -/
theorem ae_limsupLE_density {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = dens f) :
    ∀ᵐ ω ∂P, LimsupLE
      (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n) (β * sqrtInt f) := by
  have := hf.isProbabilityMeasure
  exact ae_limsupLE_of_expectation_limsupLE (dens f) (dens_compl f)
    (limsup_lawTour_density_le hbeta hf) P X hX hind hlaw

/-- **D-up (a.s., `Filter.limsup` form).**  The sequence `L_n/√n ≤ 4 + 4/√n` is bounded and `≥ 0`,
so `Filter.limsup` is the genuine limsup. -/
theorem ae_limsup_density_le {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = dens f) :
    ∀ᵐ ω ∂P, limsup
      (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n) atTop
        ≤ β * sqrtInt f := by
  have := hf.isProbabilityMeasure
  have hmain := ae_limsupLE_density hbeta hf P X hX hind hlaw
  have hmem : ∀ i : ℕ, ∀ᵐ ω ∂P, X i ω ∈ unitSquare := fun i => by
    have h0 : P (X i ⁻¹' unitSquareᶜ) = 0 := by
      rw [← Measure.map_apply (hX i) measurableSet_unitSquare.compl, hlaw i]
      exact dens_compl f
    rw [ae_iff]; exact h0
  filter_upwards [hmain, ae_all_iff.2 hmem] with ω h1 h2
  refine h1.limsup_le ⟨8, fun n => ⟨?_, ?_⟩⟩
  · exact div_nonneg (euclidTourLength_nonneg _) (Real.sqrt_nonneg _)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [euclidTourLength_fin_zero]
    · have hs : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.one_le_sqrt]; exact_mod_cast hn
      have hL := euclidTourLength_unitSquare_le (fun i : Fin n => X i ω) (fun i => h2 i)
      rw [div_le_iff₀ (by linarith)]
      nlinarith

/-- `IsBHHConstant β` (a.s. convergence for the uniform law) forces `a(n)/√n → β`
(bounded convergence on the canonical space, or uniqueness of the limit given `bhh_existence`). -/
theorem tendsto_expectedTourLength_of_isBHHConstant {β : ℝ} (h : IsBHHConstant β) :
    Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β) := by
  obtain ⟨β₀, -, -, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt
  have h0 : IsBHHConstant β₀ := by
    intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_of_expectation_limit hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  have hβ : β = β₀ := by
    have h1 := h.canonical
    have h2 := h0.canonical
    obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
    exact tendsto_nhds_unique hω1 hω2
  rwa [hβ]

/-- **D-up, final form (for every `β` with `IsBHHConstant β`).** -/
theorem bhh_density_upper {β : ℝ} (hβ : IsBHHConstant β)
    {f : Pt → ℝ} (hf : IsDens f)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = dens f) :
    ∀ᵐ ω ∂P, limsup
      (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n) atTop
        ≤ β * sqrtInt f :=
  ae_limsup_density_le (tendsto_expectedTourLength_of_isBHHConstant hβ) hf P X hX hind hlaw

/-- Canonical iid sequence with law `dens f` (non-vacuity of the hypotheses of `bhh_density_upper`). -/
def densInf (f : Pt → ℝ) : Measure (ℕ → Pt) := Measure.infinitePi fun _ : ℕ => dens f

theorem isProbabilityMeasure_densInf {f : Pt → ℝ} (hf : IsDens f) :
    IsProbabilityMeasure (densInf f) := by
  have := hf.isProbabilityMeasure
  unfold densInf; infer_instance

theorem exists_iid_dens_sequence {f : Pt → ℝ} (hf : IsDens f) :
    ∃ _ : IsProbabilityMeasure (densInf f), (∀ i : ℕ, Measurable (fun ω : ℕ → Pt => ω i)) ∧
    iIndepFun (fun (i : ℕ) (ω : ℕ → Pt) => ω i) (densInf f) ∧
    ∀ i : ℕ, (densInf f).map (fun ω : ℕ → Pt => ω i) = dens f := by
  have := hf.isProbabilityMeasure
  have := isProbabilityMeasure_densInf hf
  refine ⟨this, fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [densInf, Measure.infinitePi_map_eval, Measure.map_id']
  · simp only [densInf, Measure.infinitePi_map_eval]

end

end Dens

end BHHLean
