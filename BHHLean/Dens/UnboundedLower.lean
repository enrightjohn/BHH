import BHHLean.Dens.Truncate

/-!
# D3(b), item 9: T_B^- (lower bound, NO moment hypothesis)

For every Borel probability `μ` on `Pt = ℝ²` and `0 < β`: for every real `c` with
`ofReal c < ofReal β * ∫⁻ ofReal √f`, almost surely `c < L_n/√n` eventually.  The integral is an
`ENNReal` `lintegral` over all of `Pt` (`sqrtInt` is over `S` only, and a Bochner integral would be
junk `0` when `√f` is not integrable).  In particular `∫⁻ = ∞` gives `L_n/√n → ∞` a.s.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

/-- `∫⁻_{Pt} √f` as an extended nonnegative real (`f = acDens μ`). -/
def sqrtLint (μ : Measure Pt) : ENNReal := ∫⁻ x, ENNReal.ofReal (Real.sqrt (acDens μ x))

/-- `√f` is integrable on `Q_R` for any probability `μ` (no support hypothesis). -/
theorem integrableOn_sqrt_acDens_sqR {R : ℝ} (μ : Measure Pt) [IsProbabilityMeasure μ] :
    IntegrableOn (fun x => Real.sqrt (acDens μ x)) (sqR R) := by
  have hf : Integrable (acDens μ) volume := Measure.integrable_toReal_rnDeriv
  have hfin : volume (sqR R) < ⊤ := by
    unfold sqR
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [ENNReal.mul_lt_top]
  have h1 : IntegrableOn (fun x => 1 + acDens μ x) (sqR R) :=
    (integrableOn_const hfin.ne).add hf.integrableOn
  refine Integrable.mono' h1 ((measurable_acDens μ).sqrt.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have := acDens_nonneg μ x
  nlinarith [Real.sq_sqrt this, sq_nonneg (Real.sqrt (acDens μ x) - 1)]

theorem sqR_mono {R S : ℝ} (h : R ≤ S) : sqR R ⊆ sqR S := by
  intro x hx
  rw [mem_sqR_iff] at hx ⊢
  linarith

theorem iUnion_sqR_nat : (⋃ R : ℕ, sqR (R : ℝ)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  exact mem_iUnion.2 ⟨N, (mem_sqR_iff).2 hN⟩

theorem volume_real_sqR_pos {R : ℝ} (hR : 0 < R) : 0 < (volume : Measure Pt).real (sqR R) := by
  unfold sqR
  rw [Measure.volume_eq_prod, Measure.real, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
  nlinarith

theorem integral_sqrt_sub_const {R : ℝ} (μ : Measure Pt) [IsProbabilityMeasure μ] (ε : ℝ) :
    ∫ x in sqR R, (Real.sqrt (acDens μ x) - ε) =
      (∫ x in sqR R, Real.sqrt (acDens μ x)) - (volume : Measure Pt).real (sqR R) * ε := by
  have hfin : volume (sqR R) < ⊤ := by
    unfold sqR
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [ENNReal.mul_lt_top]
  rw [integral_sub (integrableOn_sqrt_acDens_sqR μ) (integrableOn_const hfin.ne), setIntegral_const]
  simp [smul_eq_mul]

/-- Truncated a.s. lower bound: for each fixed `R > 0`, a.s. `liminf L_n/√n ≥ β ∫_{Q_R} √f`.
From T_A' on `Y_i = truncR R (X_i)` and `L(X) ≥ L(Y) - 2√2 R`, `R/√n → 0`. -/
theorem ae_liminf_trunc {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {R : ℝ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      β * ∫ x in sqR R, Real.sqrt (acDens μ x) - ε ≤
        euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n := by
  have hY : ∀ i, Measurable (fun ω => truncR R (X i ω)) :=
    fun i => (measurable_truncR R).comp (hX i)
  have hindY : iIndepFun (fun i ω => truncR R (X i ω)) P :=
    hind.comp (fun _ => truncR R) (fun _ => measurable_truncR R)
  have hlawY : ∀ i, P.map (fun ω => truncR R (X i ω)) = truncMeasure μ R := by
    intro i
    unfold truncMeasure
    rw [← hlaw i, Measure.map_map (measurable_truncR R) (hX i)]
    rfl
  have h := bhh_density_general_square hbeta hR (truncMeasure μ R) (truncMeasure_carried hR.le μ)
    P _ hY hindY hlawY
  rw [integral_sqrt_acDens_truncMeasure hR μ] at h
  have hae := h.1
  have hβ0 : 0 ≤ β :=
    ge_of_tendsto hbeta (Eventually.of_forall fun n =>
      div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _))
  have hvol := volume_real_sqR_pos hR
  set c := β * ∫ x in sqR R, Real.sqrt (acDens μ x) with hc
  filter_upwards [hae] with ω hω ε hε
  have hint := integral_sqrt_sub_const (R := R) μ ε
  have hkey : ∀ γ > 0, ∀ᶠ n : ℕ in atTop, c - γ ≤
      euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n := by
    intro γ hγ
    have h1 : ∀ᶠ n : ℕ in atTop, c - γ / 2 <
        euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n :=
      hω.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hγ)))
    have h2 : Tendsto (fun n : ℕ => 2 * Real.sqrt 2 * R / Real.sqrt n) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact this.const_div_atTop _
    have h3 : ∀ᶠ n : ℕ in atTop, 2 * Real.sqrt 2 * R / Real.sqrt n < γ / 2 :=
      h2.eventually (gt_mem_nhds (half_pos hγ))
    filter_upwards [h1, h3, eventually_gt_atTop 0] with n hn1 hn3 hn0
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have hle := euclidTourLength_trunc_le (fun i : Fin n => X i ω) hR.le
    have : euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n ≤
        euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n +
          2 * Real.sqrt 2 * R / Real.sqrt n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hle hs.le
    linarith
  rw [hint]
  rcases hβ0.eq_or_lt with h0 | hpos
  · refine Eventually.of_forall fun n => ?_
    rw [← h0]
    simpa using div_nonneg (euclidTourLength_nonneg (fun i : Fin n => X i ω)) (Real.sqrt_nonneg _)
  · filter_upwards [hkey (β * (((volume : Measure Pt).real (sqR R)) * ε)) (by positivity)] with n hn
    rw [hc] at hn
    nlinarith [hn]

/-- Monotone convergence over `R ∈ ℕ`: some `Q_R` already carries more than any `a < β ∫⁻ √f`. -/
theorem exists_nat_sqR_lt {a : ENNReal} {β : ℝ} (μ : Measure Pt)
    (ha : a < ENNReal.ofReal β * sqrtLint μ) :
    ∃ R : ℕ, 0 < R ∧ a < ENNReal.ofReal β * ∫⁻ x in sqR R, ENNReal.ofReal (Real.sqrt (acDens μ x)) := by
  have hmono : Monotone (fun R : ℕ => ∫⁻ x in sqR (R : ℝ), ENNReal.ofReal (Real.sqrt (acDens μ x))) :=
    fun R S h => lintegral_mono_set (sqR_mono (by exact_mod_cast h))
  have hsup : sqrtLint μ = ⨆ R : ℕ,
      ∫⁻ x in sqR (R : ℝ), ENNReal.ofReal (Real.sqrt (acDens μ x)) := by
    unfold sqrtLint
    have hg : Measurable fun x => ENNReal.ofReal (Real.sqrt (acDens μ x)) :=
      ENNReal.measurable_ofReal.comp (measurable_acDens μ).sqrt
    have hpt : (fun x => ENNReal.ofReal (Real.sqrt (acDens μ x))) =
        fun x => ⨆ R : ℕ, (sqR (R : ℝ)).indicator
          (fun x => ENNReal.ofReal (Real.sqrt (acDens μ x))) x := by
      funext x
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine le_antisymm ?_ (iSup_le fun R => Set.indicator_le_self _ _ x)
      refine le_iSup_of_le N ?_
      rw [Set.indicator_of_mem ((mem_sqR_iff).2 hN)]
    conv_lhs => rw [hpt]
    rw [lintegral_iSup]
    · congr 1; funext R
      rw [lintegral_indicator (measurableSet_sqR _)]
    · exact fun R => hg.indicator (measurableSet_sqR _)
    · intro R S h x
      exact Set.indicator_le_indicator_of_subset (sqR_mono (by exact_mod_cast h))
        (fun _ => bot_le) x
  rw [hsup, ENNReal.mul_iSup, lt_iSup_iff] at ha
  obtain ⟨R, hR⟩ := ha
  refine ⟨R + 1, Nat.succ_pos _, lt_of_lt_of_le hR ?_⟩
  gcongr
  have hle : (R : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact sqR_mono hle

/-- On `Q_R` the lintegral is the (finite) Bochner integral. -/
theorem ofReal_setIntegral_sqrt_acDens {R : ℝ} (hR : 0 < R) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hμ : μ (sqR R)ᶜ = 0) :
    ENNReal.ofReal (∫ x in sqR R, Real.sqrt (acDens μ x)) =
      ∫⁻ x in sqR R, ENNReal.ofReal (Real.sqrt (acDens μ x)) :=
  ofReal_integral_eq_lintegral_ofReal (integrableOn_sqrt_acDens_square hR μ hμ)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

/-- **T_B^-** (a.s. lower bound, no moment hypothesis, no compact support). -/
theorem bhh_lower_general {β : ℝ} (hβ : 0 < β)
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    (μ : Measure Pt) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ c : ℝ, ENNReal.ofReal c < ENNReal.ofReal β * sqrtLint μ →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        c < euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n := by
  intro c hc
  obtain ⟨R, hRpos, hR⟩ := exists_nat_sqR_lt μ hc
  have hR' : (0 : ℝ) < R := by exact_mod_cast hRpos
  set I := ∫ x in sqR (R : ℝ), Real.sqrt (acDens μ x) with hI
  have hlint : ENNReal.ofReal I = ∫⁻ x in sqR (R : ℝ), ENNReal.ofReal (Real.sqrt (acDens μ x)) :=
    ofReal_integral_eq_lintegral_ofReal (integrableOn_sqrt_acDens_sqR μ)
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  rw [← hlint, ← ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_lt_ofReal_iff'] at hR
  have hlt : c < β * I := hR.1
  have hvol := volume_real_sqR_pos hR'
  set V := (volume : Measure Pt).real (sqR (R : ℝ)) with hV
  have hε : 0 < (β * I - c) / (2 * (β * V)) := by
    have : 0 < β * V := mul_pos hβ hvol
    have : 0 < β * I - c := by linarith
    positivity
  filter_upwards [ae_liminf_trunc hbeta hR' μ P X hX hind hlaw] with ω hω
  filter_upwards [hω _ hε] with n hn
  rw [integral_sqrt_sub_const] at hn
  have e : β * V * ((β * I - c) / (2 * (β * V))) = (β * I - c) / 2 := by
    field_simp
  nlinarith [hn, e]

/-- Corollary: `∫⁻ √f = ∞` forces `L_n/√n → ∞` a.s. -/
theorem tendsto_atTop_of_sqrtLint_eq_top {β : ℝ} (hβ : 0 < β)
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    (μ : Measure Pt) [IsProbabilityMeasure μ] (hinf : sqrtLint μ = ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop atTop := by
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (k : ℝ) < euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n := by
    rw [ae_all_iff]
    intro k
    refine bhh_lower_general hβ hbeta μ P X hX hind hlaw k ?_
    rw [hinf, ENNReal.mul_top (by simpa using hβ)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [hae] with ω hω
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt b
  filter_upwards [hω k] with n hn
  linarith

end

end Dens

end BHHLean
