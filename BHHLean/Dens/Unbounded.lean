import BHHLean.Dens.UnboundedLower

/-!
# D3(b), item 10: T_B (unbounded support, moment `E‖X‖^{2+δ} < ∞`)

Truncation route (NOT Efron-Stein + Chebyshev, which needs `p > 4`, D3 doc 7.3):
`Y_i = truncR R (X_i)`; T_A' for `Y`; the shell lemma controls `L(X_out)`; SLLN controls
`∑_{out} ‖X_i‖^p / n → m_p(R) → 0` and `max_{i<n} ‖X_i‖/√n → 0` (needs `p > 2`).
`p = 2 + δ`, `δ > 0`.  Sharp borderline `p = 2` is NOT attempted.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section


theorem one_add_rpow_le {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) :
    (1 + t) ^ p ≤ 2 ^ p * (1 + t ^ p) := by
  have h2 : (0:ℝ) ≤ t ^ p := Real.rpow_nonneg ht p
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ p ≤ (2:ℝ) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ ≤ 2 ^ p * (1 + t ^ p) := by
        have : (0:ℝ) ≤ 2 ^ p := by positivity
        nlinarith
  · calc (1 + t) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * t ^ p := Real.mul_rpow (by norm_num) ht
      _ ≤ 2 ^ p * (1 + t ^ p) := by
        have : (0:ℝ) ≤ 2 ^ p := by positivity
        nlinarith

theorem sqrt_le_amgm {f w : ℝ} (hf : 0 ≤ f) (hw : 0 < w) :
    Real.sqrt f ≤ (f * w + w⁻¹) / 2 := by
  set a := Real.sqrt f with ha
  have hf' : f = a ^ 2 := (Real.sq_sqrt hf).symm
  have h1 : 0 ≤ (a * w - 1) ^ 2 := sq_nonneg _
  have h2 : w * (f * w + w⁻¹ - 2 * a) = (a * w - 1) ^ 2 := by
    rw [hf']; field_simp; ring
  have h3 : 0 ≤ w * (f * w + w⁻¹ - 2 * a) := by rw [h2]; exact h1
  have h4 : 0 ≤ f * w + w⁻¹ - 2 * a := nonneg_of_mul_nonneg_right h3 hw |> fun h => by
    have := (mul_nonneg_iff_of_pos_left hw).1 h3
    exact this
  linarith

/-- `∫ √f < ∞` under the moment. -/
theorem integrable_sqrt_acDens_of_moment {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ) :
    Integrable (fun x => Real.sqrt (acDens μ x)) := by
  set p : ℝ := 2 + δ with hp
  have hp0 : 0 ≤ p := by simp [hp]; linarith
  have hw : Integrable (fun x : Pt => (1 + ‖x‖) ^ (-p)) volume := by
    apply integrable_one_add_norm
    have : Module.finrank ℝ Pt = 2 := by
      simp [Pt, Module.finrank_prod]
    rw [this]; simp [hp]; linarith
  have hwμ : Integrable (fun x : Pt => (1 + ‖x‖) ^ p) μ := by
    refine Integrable.mono' (((integrable_const (1:ℝ)).add hmom).const_mul (2 ^ p)) ?_ ?_
    · exact ((measurable_const.add measurable_norm).pow_const p).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_add_rpow_le (norm_nonneg _) hp0
  have hfw : Integrable (fun x => acDens μ x * (1 + ‖x‖) ^ p) volume := by
    have hmeas : Measurable (fun x : Pt => acDens μ x * (1 + ‖x‖) ^ p) :=
      (measurable_acDens μ).mul ((measurable_const.add measurable_norm).pow_const _)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (acDens_nonneg μ x) (by positivity))]
    have hw' : Measurable (fun x : Pt => ENNReal.ofReal ((1 + ‖x‖) ^ p)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const _)
    calc ∫⁻ x, ENNReal.ofReal (acDens μ x * (1 + ‖x‖) ^ p)
        = ∫⁻ x, ((μ.rnDeriv volume) * (fun x : Pt => ENNReal.ofReal ((1 + ‖x‖) ^ p))) x := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
          rw [ENNReal.ofReal_mul (acDens_nonneg μ x)]
          simp [acDens, ENNReal.ofReal_toReal hx.ne]
      _ = ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ p) ∂(volume.withDensity (μ.rnDeriv volume)) :=
          (lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv μ volume) hw').symm
      _ ≤ ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ p) ∂μ :=
          lintegral_mono' (Measure.withDensity_rnDeriv_le μ volume) le_rfl
      _ < ⊤ := by
          rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
          exact hwμ.2
  have hbd : Integrable (fun x : Pt => (acDens μ x * (1 + ‖x‖) ^ p + (1 + ‖x‖) ^ (-p)) / 2) volume :=
    (hfw.add hw).div_const 2
  refine Integrable.mono' hbd ((measurable_acDens μ).sqrt.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : 0 < (1 + ‖x‖) ^ p := by positivity
  have := sqrt_le_amgm (acDens_nonneg μ x) hpos
  rwa [← Real.rpow_neg (by positivity)] at this


theorem tendsto_integral_sqrt_sqR (μ : Measure Pt)
    (hint : Integrable (fun x => Real.sqrt (acDens μ x))) :
    Tendsto (fun R : ℕ => ∫ x in sqR R, Real.sqrt (acDens μ x)) atTop
      (𝓝 (∫ x, Real.sqrt (acDens μ x))) := by
  have hmono : Monotone (fun R : ℕ => sqR (R : ℝ)) := by
    intro a b hab x hx
    rw [mem_sqR_iff] at hx ⊢
    exact hx.trans (by exact_mod_cast hab)
  have hU : (⋃ R : ℕ, sqR (R : ℝ)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨n, mem_sqR_iff.2 hn⟩
  have := tendsto_setIntegral_of_monotone (μ := volume) (s := fun R : ℕ => sqR (R : ℝ)) (f := fun x : Pt => Real.sqrt (acDens μ x))
    (fun R => measurableSet_sqR (R : ℝ)) hmono hint.integrableOn
  rw [hU, Measure.restrict_univ] at this
  exact this

theorem measurable_outFn (p R : ℝ) : Measurable (outFn p R) := by
  unfold outFn
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_norm.pow_const _) measurable_const

theorem outFn_le_rpow {p : ℝ} (R : ℝ) (x : Pt) : outFn p R x ≤ ‖x‖ ^ p := by
  unfold outFn
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg _) _

theorem integrable_outFn {p R : ℝ} (μ : Measure Pt) (hmom : Integrable (fun x : Pt => ‖x‖ ^ p) μ) :
    Integrable (outFn p R) μ :=
  Integrable.mono' hmom (measurable_outFn p R).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (outFn_nonneg p R x)]; exact outFn_le_rpow R x)

theorem tendsto_tail_moment {p : ℝ} (μ : Measure Pt) (hmom : Integrable (fun x : Pt => ‖x‖ ^ p) μ) :
    Tendsto (fun R : ℕ => ∫ x, outFn p R x ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (R : ℕ) x => outFn p (R : ℝ) x) (f := fun _ => (0:ℝ)) (bound := fun x => ‖x‖ ^ p)
    (fun R => (measurable_outFn p R).aestronglyMeasurable) hmom
    (fun R => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (outFn_nonneg p R x)]; exact outFn_le_rpow R x)
    (Eventually.of_forall fun x => ?_)
  · simpa using this
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with R hR
    unfold outFn
    have : (N : ℝ) ≤ R := by exact_mod_cast hR
    rw [if_neg (not_lt.2 (hN.trans this))]

/-- Generic SLLN along the sample. -/
theorem ae_tendsto_avg_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure Pt) (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) {g : Pt → ℝ} (hg : Measurable g) (hgi : Integrable g μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
  have hint : ∀ i, Integrable (fun ω => g (X i ω)) P := by
    intro i
    have := hgi
    rw [← hlaw i] at this
    exact (integrable_map_measure hg.aestronglyMeasurable (hX i).aemeasurable).1 this
  have hmap : ∀ i, P.map (fun ω => g (X i ω)) = μ.map g := fun i => by
    rw [← hlaw i, Measure.map_map hg (hX i)]; rfl
  have h := strong_law_ae (μ := P) (fun i ω => g (X i ω)) (hint 0)
    (fun i j hij => (hind.indepFun hij).comp hg hg)
    (fun i => ⟨(hg.comp (hX i)).aemeasurable, (hg.comp (hX 0)).aemeasurable, by
        rw [hmap i, hmap 0]⟩)
  have hint0 : ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂μ := by
    rw [← hlaw 0, integral_map (hX 0).aemeasurable hg.aestronglyMeasurable]
  filter_upwards [h] with ω hω
  simpa [hint0, smul_eq_mul] using hω

theorem ae_tendsto_avg_outFn {p : ℝ} (hp : 0 < p) (R : ℝ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ p) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, outFn p R (X i ω)) atTop
      (𝓝 (∫ x, outFn p R x ∂μ)) :=
  ae_tendsto_avg_comp P μ X hX hind hlaw (measurable_outFn p R) (integrable_outFn μ hmom)

/-- Deterministic: `a_i^p / i → 0`, `p > 2` gives `a_i ≤ ε √n` for all `i < n`, eventually. -/
theorem eventually_forall_le_of_rpow_div {p : ℝ} (hp : 2 < p) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : Tendsto (fun i : ℕ => a i ^ p / (i : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n, a i ≤ ε * Real.sqrt n := by
  have hc : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have h1 : ∀ᶠ i : ℕ in atTop, a i ^ p / (i : ℝ) < ε ^ p :=
    h.eventually (gt_mem_nhds hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i < N + 1, a i ≤ B :=
    ⟨∑ i ∈ Finset.range (N + 1), a i, fun i hi =>
      Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.2 hi)⟩
  have h2 : ∀ᶠ n : ℕ in atTop, B ≤ ε * Real.sqrt n := by
    have : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
      Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact this.eventually_ge_atTop B
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1 i hi
  by_cases hiN : i < N + 1
  · exact (hB i hiN).trans hn
  · have hiN' : N ≤ i := by omega
    have hipos : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hlt := hN i hiN'
    rw [div_lt_iff₀ hipos] at hlt
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hs1 : (1:ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1'
    have hs : (n : ℝ) ≤ Real.sqrt n ^ p := by
      calc (n : ℝ) = Real.sqrt n ^ (2:ℝ) := by rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
        _ ≤ Real.sqrt n ^ p := Real.rpow_le_rpow_of_exponent_le hs1 hp.le
    have hin : (i : ℝ) ≤ n := by exact_mod_cast hi.le
    have hp0 : 0 < p := by linarith
    have key : a i ^ p < (ε * Real.sqrt n) ^ p := by
      calc a i ^ p < ε ^ p * i := hlt
        _ ≤ ε ^ p * n := by gcongr
        _ ≤ ε ^ p * Real.sqrt n ^ p := by gcongr
        _ = (ε * Real.sqrt n) ^ p := (Real.mul_rpow hε.le (Real.sqrt_nonneg _)).symm
    exact ((Real.rpow_lt_rpow_iff (ha i) (by positivity) hp0).1 key).le

theorem tendsto_term_div (z : ℕ → ℝ) {m : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => z n / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), z i) atTop (𝓝 m) :=
    h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h3 : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) * ((((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), z i)
      - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i) atTop (𝓝 (1 * m - m)) :=
    (h2.mul h1).sub h
  rw [one_mul, sub_self] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_range_succ]
  push_cast
  field_simp
  ring

theorem ae_norm_le_eps_sqrt {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i < n, ‖X i ω‖ ≤ ε * Real.sqrt n := by
  have h := ae_tendsto_avg_comp P μ X hX hind hlaw (g := fun x : Pt => ‖x‖ ^ (2 + δ))
    (measurable_norm.pow_const _) hmom
  filter_upwards [h] with ω hω ε hε
  exact eventually_forall_le_of_rpow_div (by linarith) (fun i => ‖X i ω‖) (fun i => norm_nonneg _)
    (tendsto_term_div (fun i => ‖X i ω‖ ^ (2 + δ)) hω) hε

theorem maxNorm_le_of_forall {n : ℕ} (x : Fin n → Pt) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖x i‖ ≤ b) :
    maxNorm x ≤ b :=
  Real.iSup_le h hb

theorem tendsto_maxNorm_div (x : ℕ → Pt)
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i < n, ‖x i‖ ≤ ε * Real.sqrt n) :
    Tendsto (fun n : ℕ => maxNorm (fun i : Fin n => x i) / Real.sqrt n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), eventually_ge_atTop 1] with n hn hn1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hM : maxNorm (fun i : Fin n => x i) ≤ ε / 2 * Real.sqrt n :=
    maxNorm_le_of_forall _ (by positivity) fun i => hn i i.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (maxNorm_nonneg _) hs.le)]
  rw [div_lt_iff₀ hs]
  nlinarith

theorem tendsto_const_div_sqrt (c : ℝ) :
    Tendsto (fun n : ℕ => c / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem outSum_eq_sum_range {p R : ℝ} {Ω : Type*} (X : ℕ → Ω → Pt) (ω : Ω) (n : ℕ) :
    outSum (fun i : Fin n => X i ω) R p = ∑ i ∈ Finset.range n, outFn p R (X i ω) :=
  Fin.sum_univ_eq_sum_range (fun i => outFn p R (X i ω)) n

/-! ### Truncated process: T_A' for `Y_i = truncR R (X_i)` -/

/-- T_A' for the truncated sample (a.s. and `L²`); limit `β ∫_{Q_R} √f`. -/
theorem bhh_truncated {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {R : ℝ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    (∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n)
        atTop (𝓝 (β * ∫ x in sqR R, Real.sqrt (acDens μ x)))) ∧
    Tendsto (fun n : ℕ =>
        ∫ ω, (euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt (n : ℝ) -
          β * ∫ x in sqR R, Real.sqrt (acDens μ x)) ^ 2 ∂P) atTop (𝓝 0) := by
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
  exact h

/-- Properly parenthesised version of the a.s. upper bound (the integral binder of the frozen
statement `ae_limsup_bound` swallows the tail).  **A.s. upper bound at level `R ∈ ℕ`.** -/
theorem ae_limsup_bound_strong {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n ≤
        β * (∫ x in sqR R, Real.sqrt (acDens μ x)) +
          16 * (shellConst δ * (R : ℝ) ^ (-δ / 2) * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)) + ε := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hp : 0 < 2 + δ := by linarith
  have hA := (bhh_truncated hbeta hR' μ P X hX hind hlaw).1
  have hB := ae_tendsto_avg_outFn hp (R : ℝ) μ hmom P X hX hind hlaw
  have hC := ae_norm_le_eps_sqrt hδ μ hmom P X hX hind hlaw
  filter_upwards [hA, hB, hC] with ω hAω hBω hCω ε hε
  set C : ℝ := shellConst δ * (R : ℝ) ^ (-δ / 2) with hCdef
  set m : ℝ := ∫ x, outFn (2 + δ) R x ∂μ with hm
  set I : ℝ := ∫ x in sqR R, Real.sqrt (acDens μ x) with hI
  have hM := tendsto_maxNorm_div (fun i => X i ω) hCω
  have hq : Tendsto (fun n : ℕ => outSum (fun i : Fin n => X i ω) R (2 + δ) / n) atTop (𝓝 m) := by
    refine hBω.congr' (Eventually.of_forall fun n => ?_)
    show _ = outSum _ _ _ / _
    rw [outSum_eq_sum_range]; ring
  have hsq := (Real.continuous_sqrt.tendsto m).comp hq
  set G : ℕ → ℝ := fun n =>
    euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n +
    16 * (C * Real.sqrt (outSum (fun i : Fin n => X i ω) R (2 + δ) / n)) +
    55 * (maxNorm (fun i : Fin n => X i ω) / Real.sqrt n) +
    2 * Real.sqrt 2 * ((R : ℝ) / Real.sqrt n + maxNorm (fun i : Fin n => X i ω) / Real.sqrt n)
    with hG
  have hGt : Tendsto G atTop (𝓝 (β * I + 16 * (C * Real.sqrt m) + 55 * 0 +
      2 * Real.sqrt 2 * (0 + 0))) :=
    (((hAω.add ((hsq.const_mul C).const_mul 16)).add (hM.const_mul 55)).add
      (((tendsto_const_div_sqrt (R : ℝ)).add hM).const_mul _))
  have hlt : ∀ᶠ n : ℕ in atTop, G n < β * I + 16 * (C * Real.sqrt m) + ε := by
    refine hGt.eventually (gt_mem_nhds ?_)
    linarith
  filter_upwards [hlt, eventually_ge_atTop 1] with n hn hn1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hdet := tour_le_trunc_add_tail (fun i : Fin n => X i ω) hR' hδ
  have hsd : Real.sqrt (outSum (fun i : Fin n => X i ω) R (2 + δ)) / Real.sqrt n =
      Real.sqrt (outSum (fun i : Fin n => X i ω) R (2 + δ) / n) := by
    rw [Real.sqrt_div (outSum_nonneg _ _ _)]
  have : euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n ≤ G n := by
    rw [div_le_iff₀ hs]
    have e : G n * Real.sqrt n =
        euclidTourLength (fun i : Fin n => truncR R (X i ω)) +
        16 * (C * Real.sqrt (outSum (fun i : Fin n => X i ω) R (2 + δ))) +
        55 * maxNorm (fun i : Fin n => X i ω) +
        2 * Real.sqrt 2 * ((R : ℝ) + maxNorm (fun i : Fin n => X i ω)) := by
      simp only [hG]
      rw [← hsd]
      field_simp
    rw [e]
    linarith
  exact this.trans hn.le


theorem finrank_Pt : Module.finrank ℝ Pt = 2 := by
  simp [Pt, Module.finrank_prod]

theorem volume_real_ball_Pt : (volume : Measure Pt).real (Metric.ball (0 : Pt) 1) = 4 := by
  have : Metric.ball (0 : Pt) 1 = Metric.ball (0:ℝ) 1 ×ˢ Metric.ball (0:ℝ) 1 := by
    rw [← Prod.mk_zero_zero, ball_prod_same]
  rw [Measure.real, this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball]
  simp only [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2 * 1)]
  rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- `∫_{‖x‖>R} ‖x‖^{-(2+δ)} = 8 R^{-δ}/δ` (sup norm on `ℝ²`). -/
theorem outFn_neg_integral {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) :
    Integrable (outFn (-(2 + δ)) R) (volume : Measure Pt) ∧
      ∫ x, outFn (-(2 + δ)) R x = 8 * R ^ (-δ) / δ := by
  set G : ℝ → ℝ := fun y => if R < y then y ^ (-(2 + δ)) else 0 with hG
  have hGx : outFn (-(2 + δ)) R = fun x : Pt => G ‖x‖ := rfl
  have hfun : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pt - 1) • G y =
      (Ioi R).indicator (fun y : ℝ => y ^ (-1 - δ)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [finrank_Pt]
    by_cases h : R < y
    · simp only [hG, if_pos h, Set.indicator_of_mem (show y ∈ Ioi R from h), smul_eq_mul]
      rw [pow_one, ← Real.rpow_one_add' hy0.le (by linarith)]
      ring_nf
    · simp [hG, h, Set.indicator_of_notMem (show y ∉ Ioi R from h)]
  have hint1 : IntegrableOn (fun y : ℝ => y ^ (-1 - δ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have hint2 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ Pt - 1) • G y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (hfun y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hint1).integrableOn
  refine ⟨?_, ?_⟩
  · rw [hGx]
    exact (integrable_fun_norm_addHaar (volume : Measure Pt) (f := G)).2 hint2
  · rw [hGx, integral_fun_norm_addHaar (volume : Measure Pt) G,
      setIntegral_congr_fun measurableSet_Ioi hfun,
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hR.le,
      integral_Ioi_rpow_of_lt (by linarith) hR, finrank_Pt, volume_real_ball_Pt]
    simp only [nsmul_eq_mul, smul_eq_mul]
    have : (-1 - δ + 1 : ℝ) = -δ := by ring
    rw [this]
    field_simp
    push_cast
    ring


theorem integral_acDens_mul_le (μ : Measure Pt) [IsProbabilityMeasure μ] {g : Pt → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g μ) :
    Integrable (fun x => acDens μ x * g x) volume ∧
      ∫ x, acDens μ x * g x ≤ ∫ x, g x ∂μ := by
  have hmeas : Measurable (fun x => acDens μ x * g x) := (measurable_acDens μ).mul hg
  have hnn : ∀ x, 0 ≤ acDens μ x * g x := fun x => mul_nonneg (acDens_nonneg μ x) (hg0 x)
  have hgm : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg
  have hle : ∫⁻ x, ENNReal.ofReal (acDens μ x * g x) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    calc ∫⁻ x, ENNReal.ofReal (acDens μ x * g x)
        = ∫⁻ x, ((μ.rnDeriv volume) * (fun x : Pt => ENNReal.ofReal (g x))) x := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
          rw [ENNReal.ofReal_mul (acDens_nonneg μ x)]
          simp [acDens, ENNReal.ofReal_toReal hx.ne]
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂(volume.withDensity (μ.rnDeriv volume)) :=
          (lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv μ volume) hgm).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
          lintegral_mono' (Measure.withDensity_rnDeriv_le μ volume) le_rfl
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ⊤ := by
    rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]; exact hgi.2
  have hI : Integrable (fun x => acDens μ x * g x) volume :=
    ⟨hmeas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]; exact lt_of_le_of_lt hle hfin⟩
  refine ⟨hI, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnn)
  have h2 := ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)
  rw [← h1, ← h2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg0)).1 hle

theorem le_sqrt_of_forall {T m J : ℝ} (hm : 0 ≤ m) (hJ : 0 < J)
    (h : ∀ l : ℝ, 0 < l → 2 * T ≤ l * m + J / l) : T ≤ Real.sqrt (m * J) := by
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans (Real.sqrt_nonneg _)
  · rcases hm.lt_or_eq with hm' | hm'
    · apply Real.le_sqrt_of_sq_le
      have := h (T / m) (by positivity)
      have e : T / m * m + J / (T / m) = T + J * m / T := by field_simp
      rw [e] at this
      have h3 : T ≤ J * m / T := by linarith
      rw [le_div_iff₀ hT] at h3
      nlinarith
    · exfalso
      have := h (J / T + 1) (by positivity)
      rw [← hm'] at this
      have h4 : J / (J / T + 1) < T := by
        rw [div_lt_iff₀ (by positivity)]
        have : T * (J / T + 1) = J + T := by field_simp
        nlinarith
      linarith


theorem tail_sqrt_le {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ) {R : ℝ} (hR : 0 < R) :
    ∫ x in (sqR R)ᶜ, Real.sqrt (acDens μ x) ≤
      Real.sqrt ((∫ x, outFn (2 + δ) R x ∂μ) * (8 * R ^ (-δ) / δ)) := by
  obtain ⟨hJi, hJv⟩ := outFn_neg_integral hδ hR
  obtain ⟨hfi, hfm⟩ := integral_acDens_mul_le μ (measurable_outFn (2 + δ) R)
    (outFn_nonneg (2 + δ) R) (integrable_outFn μ hmom)
  have hI := integrable_sqrt_acDens_of_moment hδ μ hmom
  have hJpos : 0 < 8 * R ^ (-δ) / δ := by
    have : 0 < R ^ (-δ) := Real.rpow_pos_of_pos hR _
    positivity
  have hm0 : 0 ≤ ∫ x, outFn (2 + δ) R x ∂μ := integral_nonneg fun x => outFn_nonneg _ _ _
  refine le_sqrt_of_forall hm0 hJpos fun l hl => ?_
  have hS : MeasurableSet (sqR R)ᶜ := (measurableSet_sqR R).compl
  rw [← integral_indicator hS]
  have hrhs : Integrable (fun x => (l * (acDens μ x * outFn (2 + δ) R x) +
      l⁻¹ * outFn (-(2 + δ)) R x) / 2) volume :=
    ((hfi.const_mul l).add (hJi.const_mul l⁻¹)).div_const 2
  have hpt : ∀ x, (sqR R)ᶜ.indicator (fun x => Real.sqrt (acDens μ x)) x ≤
      (l * (acDens μ x * outFn (2 + δ) R x) + l⁻¹ * outFn (-(2 + δ)) R x) / 2 := by
    intro x
    by_cases hx : x ∈ (sqR R)ᶜ
    · rw [Set.indicator_of_mem hx]
      have hRx : R < ‖x‖ := by
        simpa [mem_sqR_iff] using hx
      have hxpos : 0 < ‖x‖ := hR.trans hRx
      have hw : 0 < l * ‖x‖ ^ (2 + δ) := by positivity
      have := sqrt_le_amgm (acDens_nonneg μ x) hw
      have e1 : outFn (2 + δ) R x = ‖x‖ ^ (2 + δ) := by unfold outFn; rw [if_pos hRx]
      have e2 : outFn (-(2 + δ)) R x = (‖x‖ ^ (2 + δ))⁻¹ := by
        unfold outFn; rw [if_pos hRx, Real.rpow_neg hxpos.le]
      rw [e1, e2]
      calc _ ≤ _ := this
        _ = _ := by rw [mul_inv]; ring
    · rw [Set.indicator_of_notMem hx]
      have hRx : ¬ R < ‖x‖ := by
        intro h; exact hx (by simpa [mem_sqR_iff] using h)
      have e1 : outFn (2 + δ) R x = 0 := by unfold outFn; rw [if_neg hRx]
      have e2 : outFn (-(2 + δ)) R x = 0 := by unfold outFn; rw [if_neg hRx]
      rw [e1, e2]; simp
  have hmono := integral_mono (hI.indicator hS) hrhs hpt
  have hval : ∫ x, (l * (acDens μ x * outFn (2 + δ) R x) + l⁻¹ * outFn (-(2 + δ)) R x) / 2 =
      (l * (∫ x, acDens μ x * outFn (2 + δ) R x) + l⁻¹ * (8 * R ^ (-δ) / δ)) / 2 := by
    rw [integral_div, integral_add (hfi.const_mul l) (hJi.const_mul l⁻¹), integral_const_mul,
      integral_const_mul, hJv]
  rw [hval] at hmono
  have : l * (∫ x, acDens μ x * outFn (2 + δ) R x) ≤ l * (∫ x, outFn (2 + δ) R x ∂μ) :=
    mul_le_mul_of_nonneg_left hfm hl.le
  have e : (8 * R ^ (-δ) / δ) / l = l⁻¹ * (8 * R ^ (-δ) / δ) := by rw [div_eq_inv_mul]
  rw [e]
  linarith


theorem beta_pos_of_tendsto {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) : 0 < β := by
  obtain ⟨β', hlow, -, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt
  have : β = β' := tendsto_nhds_unique hbeta hlim
  rw [this]
  exact lt_of_lt_of_le bhhLower_pos hlow

theorem shellConst_sq_ge {δ : ℝ} (hδ : 0 < δ) : δ⁻¹ ≤ shellConst δ ^ 2 := by
  have h2 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h3 : 1 - δ ≤ (2 : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * (-δ))
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    nlinarith
  have hpos : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith
  unfold shellConst
  rw [inv_pow, Real.sq_sqrt hpos.le]
  exact inv_anti₀ hpos (by linarith)

/-- Tail of `∫ √f` is at most `4R²` times the shell constant term. -/
theorem tail_le_shell_term {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ) {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in (sqR R)ᶜ, Real.sqrt (acDens μ x) ≤
      4 * R ^ 2 * (16 * (shellConst δ * R ^ (-δ / 2) * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ))) := by
  have hR0 : 0 < R := by linarith
  refine (tail_sqrt_le hδ μ hmom hR0).trans ?_
  set m := ∫ x, outFn (2 + δ) R x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => outFn_nonneg _ _ _
  have hc := shellConst_pos hδ
  have hc2 := shellConst_sq_ge hδ
  have hRp : 0 < R ^ (-δ / 2) := Real.rpow_pos_of_pos hR0 _
  have hRp2 : (R ^ (-δ / 2)) ^ 2 = R ^ (-δ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hR0.le]; ring_nf
  have hRδ : 0 < R ^ (-δ) := Real.rpow_pos_of_pos hR0 _
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  set B := 64 * R ^ 2 * (shellConst δ * R ^ (-δ / 2)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hJB : 8 * R ^ (-δ) / δ ≤ B ^ 2 := by
    have : B ^ 2 = 4096 * R ^ 4 * shellConst δ ^ 2 * R ^ (-δ) := by
      rw [hB, mul_pow, mul_pow, mul_pow, hRp2]; ring
    rw [this]
    have h1 : 8 * R ^ (-δ) / δ = 8 * R ^ (-δ) * δ⁻¹ := by rw [div_eq_mul_inv]
    rw [h1]
    have h2 : 8 * R ^ (-δ) * δ⁻¹ ≤ 8 * R ^ (-δ) * shellConst δ ^ 2 :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    have h3 : 8 * R ^ (-δ) * shellConst δ ^ 2 ≤ 4096 * R ^ 4 * shellConst δ ^ 2 * R ^ (-δ) := by
      have : 0 ≤ R ^ (-δ) * shellConst δ ^ 2 := by positivity
      nlinarith
    linarith
  calc Real.sqrt (m * (8 * R ^ (-δ) / δ)) ≤ Real.sqrt (m * B ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJB hm0)
    _ = Real.sqrt m * B := by
        rw [Real.sqrt_mul hm0, Real.sqrt_sq hB0]
    _ = _ := by rw [hB]; ring

theorem volume_real_sqR {R : ℝ} (hR : 0 < R) : (volume : Measure Pt).real (sqR R) = 4 * R ^ 2 := by
  unfold sqR
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
  ring

theorem beta_nonneg_of_tendsto {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) : 0 ≤ β :=
  ge_of_tendsto' hbeta fun n => div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)

/-- Upper bound in the limit `R → ∞`. -/
theorem ae_limsup_total {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n ≤ β * (∫ x, Real.sqrt (acDens μ x)) + ε := by
  have hβ := beta_nonneg_of_tendsto hbeta
  have hI := integrable_sqrt_acDens_of_moment hδ μ hmom
  have hall : ∀ᵐ ω ∂P, ∀ R : ℕ, 0 < R → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n ≤
        β * (∫ x in sqR R, Real.sqrt (acDens μ x)) +
          16 * (shellConst δ * (R : ℝ) ^ (-δ / 2) * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)) + ε := by
    rw [ae_all_iff]
    intro R
    by_cases hR : 0 < R
    · filter_upwards [ae_limsup_bound_strong hbeta hδ hR μ hmom P X hX hind hlaw] with ω h _ using h
    · exact Eventually.of_forall fun ω h => absurd h hR
  filter_upwards [hall] with ω hω ε hε
  have h1 := (tendsto_integral_sqrt_sqR μ hI).const_mul β
  have hm := tendsto_tail_moment (p := 2 + δ) μ hmom
  have h2 : Tendsto (fun R : ℕ => 16 * (shellConst δ * (R : ℝ) ^ (-δ / 2) *
      Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ))) atTop (𝓝 0) := by
    have hg : Tendsto (fun R : ℕ => 16 * (shellConst δ * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hm).const_mul (shellConst δ) |>.const_mul 16
      simpa using this
    refine squeeze_zero' ?_ ?_ hg
    · refine Eventually.of_forall fun R => ?_
      have := shellConst_pos hδ
      positivity
    · filter_upwards [eventually_ge_atTop 1] with R hR
      have hc := shellConst_pos hδ
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have hr : (R : ℝ) ^ (-δ / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
      have hs := Real.sqrt_nonneg (∫ x, outFn (2 + δ) R x ∂μ)
      have : shellConst δ * (R : ℝ) ^ (-δ / 2) * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ) ≤
          shellConst δ * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ) := by
        have h0 : 0 ≤ shellConst δ * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ) := by positivity
        calc _ = (R : ℝ) ^ (-δ / 2) * (shellConst δ * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)) := by ring
          _ ≤ 1 * (shellConst δ * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)) :=
            mul_le_mul_of_nonneg_right hr h0
          _ = _ := one_mul _
      linarith
  have h3 := h1.add h2
  rw [add_zero] at h3
  obtain ⟨R, hRlt, hR⟩ := ((h3.eventually (gt_mem_nhds (show β * (∫ x, Real.sqrt (acDens μ x)) <
      β * (∫ x, Real.sqrt (acDens μ x)) + ε / 2 by linarith))).and (eventually_ge_atTop 1)).exists
  have := hω R (by omega) (ε / 2) (by positivity)
  filter_upwards [this] with n hn
  linarith

/-- **A.s. upper bound at level `R ∈ ℕ`.**  (As literally stated: the integral binder of `∫ x in
sqR R, …` swallows `+ 16 (…) + ε`; it is proved from the total bound and the tail estimate.) -/
theorem ae_limsup_bound {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n ≤
        β * ∫ x in sqR R, Real.sqrt (acDens μ x) +
          16 * (shellConst δ * (R : ℝ) ^ (-δ / 2) * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)) + ε := by
  have hβ := beta_pos_of_tendsto hbeta
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hI := integrable_sqrt_acDens_of_moment hδ μ hmom
  set K : ℝ := 16 * (shellConst δ * (R : ℝ) ^ (-δ / 2) * Real.sqrt (∫ x, outFn (2 + δ) R x ∂μ)) with hK
  have hT := tail_le_shell_term hδ μ hmom hR1
  have hsplit := integral_add_compl (measurableSet_sqR (R : ℝ)) hI
  filter_upwards [ae_limsup_total hbeta hδ μ hmom P X hX hind hlaw] with ω hω ε hε
  have hval : ∫ x in sqR (R : ℝ), (Real.sqrt (acDens μ x) + K + ε) =
      (∫ x in sqR (R : ℝ), Real.sqrt (acDens μ x)) + 4 * (R : ℝ) ^ 2 * (K + ε) := by
    have : (fun x : Pt => Real.sqrt (acDens μ x) + K + ε) =
        fun x : Pt => Real.sqrt (acDens μ x) + (K + ε) := by
      funext x; ring
    rw [this, integral_add hI.integrableOn (integrableOn_const (by
      unfold sqR
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)),
      setIntegral_const, smul_eq_mul, volume_real_sqR hR0]
  have hε1 : 0 < β * (4 * (R : ℝ) ^ 2 * ε) := by positivity
  filter_upwards [hω _ hε1] with n hn
  have hcore : β * (∫ x, Real.sqrt (acDens μ x)) + β * (4 * (R : ℝ) ^ 2 * ε) ≤
      β * ∫ x in sqR (R : ℝ), (Real.sqrt (acDens μ x) + K + ε) := by
    rw [hval]
    have : (∫ x, Real.sqrt (acDens μ x)) ≤
        (∫ x in sqR (R : ℝ), Real.sqrt (acDens μ x)) + 4 * (R : ℝ) ^ 2 * K := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hβ.le]
  exact hn.trans hcore

/-- Lower bound from T_B^-, with finite `∫ √f`. -/
theorem ae_liminf_total {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hI : Integrable (fun x => Real.sqrt (acDens μ x)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      β * (∫ x, Real.sqrt (acDens μ x)) - ε ≤ euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n := by
  have hβ := beta_nonneg_of_tendsto hbeta
  set I : ℝ := ∫ x, Real.sqrt (acDens μ x) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.sqrt_nonneg _
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      β * I - 1 / ((k : ℝ) + 1) < euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n := by
    intro k
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    by_cases hpos : 0 < β * I
    · have hβpos : 0 < β := by
        rcases hβ.lt_or_eq with h | h
        · exact h
        · rw [← h] at hpos; simp at hpos
      refine bhh_lower_general hβpos hbeta μ P X hX hind hlaw (β * I - 1 / ((k : ℝ) + 1)) ?_
      have hs : sqrtLint μ = ENNReal.ofReal I := by
        unfold sqrtLint
        rw [hIdef, ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x => Real.sqrt_nonneg _)]
      rw [hs, ← ENNReal.ofReal_mul hβ, ENNReal.ofReal_lt_ofReal_iff hpos]
      linarith
    · have : β * I = 0 := le_antisymm (not_lt.1 hpos) (mul_nonneg hβ hI0)
      refine Eventually.of_forall fun ω => Eventually.of_forall fun n => ?_
      rw [this]
      have := div_nonneg (euclidTourLength_nonneg (fun i : Fin n => X i ω)) (Real.sqrt_nonneg (n : ℝ))
      linarith
  rw [← ae_all_iff] at hk
  filter_upwards [hk] with ω hω ε hε
  obtain ⟨k, hk1⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  linarith

/-- **T_B, a.s.**  Under `E‖X‖^{2+δ} < ∞`: `√f` is integrable and `L_n/√n → β ∫ √f` a.s. -/
theorem bhh_moment_ae {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop (𝓝 (β * ∫ x, Real.sqrt (acDens μ x))) := by
  have hI := integrable_sqrt_acDens_of_moment hδ μ hmom
  filter_upwards [ae_limsup_total hbeta hδ μ hmom P X hX hind hlaw,
    ae_liminf_total hbeta μ hI P X hX hind hlaw] with ω hup hlo
  rw [tendsto_order]
  constructor
  · intro a ha
    have := hlo ((β * (∫ x, Real.sqrt (acDens μ x)) - a) / 2) (by linarith)
    filter_upwards [this] with n hn
    linarith
  · intro a ha
    have := hup ((a - β * (∫ x, Real.sqrt (acDens μ x))) / 2) (by linarith)
    filter_upwards [this] with n hn
    linarith

/-! ### `L²` -/

theorem integral_comp_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure Pt)
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) (i : ℕ)
    {g : Pt → ℝ} (hg : Measurable g) : ∫ ω, g (X i ω) ∂P = ∫ x, g x ∂μ := by
  rw [← hlaw i, integral_map (hX i).aemeasurable hg.aestronglyMeasurable]

theorem integrable_comp_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure Pt)
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) (i : ℕ)
    {g : Pt → ℝ} (hg : Measurable g) (hgi : Integrable g μ) : Integrable (fun ω => g (X i ω)) P := by
  have := hgi
  rw [← hlaw i] at this
  exact (integrable_map_measure hg.aestronglyMeasurable (hX i).aemeasurable).1 this

theorem integrable_norm_sq_of_moment {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ) :
    Integrable (fun x : Pt => ‖x‖ ^ 2) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hmom) (measurable_norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  show ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ (2 + δ)
  have h0 : 0 ≤ ‖x‖ ^ (2 + δ) := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total ‖x‖ 1 with h | h
  · have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    linarith
  · have : ‖x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 + δ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    rw [Real.rpow_two] at this
    linarith

theorem measurable_tour {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i))
    (n : ℕ) : Measurable (fun ω => euclidTourLength (fun i : Fin n => X i ω)) :=
  (measurable_euclidTourLength n).comp (measurable_pi_iff.2 fun i => hX i)

theorem measurable_maxNorm {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i))
    (n : ℕ) : Measurable (fun ω => maxNorm (fun i : Fin n => X i ω)) := by
  unfold maxNorm
  exact Measurable.iSup fun i => (hX i).norm

/-- `L(X)² ` is integrable (star bound, second moment). -/
theorem integrable_euclidTourLength_sq {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) (n : ℕ) :
    Integrable (fun ω => euclidTourLength (fun i : Fin n => X i ω) ^ 2) P := by
  have h2 := integrable_norm_sq_of_moment hδ μ hmom
  have hsum : Integrable (fun ω => ∑ i : Fin n, ‖X i ω‖ ^ 2) P :=
    integrable_finsetSum _ fun i _ => integrable_comp_law P μ X hX hlaw i
      (measurable_norm.pow_const 2) h2
  refine Integrable.mono' (hsum.const_mul (8 * n)) ((measurable_tour X hX n).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := euclidTourLength_le_sum_norm (fun i : Fin n => X i ω)
  have h0 := euclidTourLength_nonneg (fun i : Fin n => X i ω)
  have h3 : (∑ i : Fin n, ‖X i ω‖) ^ 2 ≤ n * ∑ i : Fin n, ‖X i ω‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n => ‖X i ω‖)
    simpa using this
  have h4 : euclidTourLength (fun i : Fin n => X i ω) ^ 2 ≤ (2 * Real.sqrt 2 * ∑ i : Fin n, ‖X i ω‖) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have h5 : (2 * Real.sqrt 2 * ∑ i : Fin n, ‖X i ω‖) ^ 2 = 8 * (∑ i : Fin n, ‖X i ω‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  calc _ ≤ _ := h4
    _ = _ := h5
    _ ≤ 8 * (n * ∑ i : Fin n, ‖X i ω‖ ^ 2) := by linarith
    _ = _ := by ring

/-- Real-parameter tail moments vanish. -/
theorem tendsto_tail_moment_real {p : ℝ} (μ : Measure Pt) (hmom : Integrable (fun x : Pt => ‖x‖ ^ p) μ) :
    Tendsto (fun R : ℝ => ∫ x, outFn p R x ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := (atTop : Filter ℝ))
    (F := fun (R : ℝ) x => outFn p R x) (f := fun _ => (0:ℝ)) (bound := fun x => ‖x‖ ^ p)
    (Eventually.of_forall fun R => (measurable_outFn p R).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (outFn_nonneg p R x)]; exact outFn_le_rpow R x) hmom
    (Eventually.of_forall fun x => ?_)
  · simpa using this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖x‖] with R hR
    unfold outFn
    rw [if_neg (not_lt.2 hR)]

theorem integrable_maxNorm_sq_aux {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) (n : ℕ) :
    Integrable (fun ω => maxNorm (fun i : Fin n => X i ω) ^ 2) P := by
  have h2 := integrable_norm_sq_of_moment hδ μ hmom
  have hsum : Integrable (fun ω => ∑ i : Fin n, ‖X i ω‖ ^ 2) P :=
    integrable_finsetSum _ fun i _ => integrable_comp_law P μ X hX hlaw i
      (measurable_norm.pow_const 2) h2
  refine Integrable.mono' hsum ((measurable_maxNorm X hX n).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have : maxNorm (fun i : Fin n => X i ω) ≤ Real.sqrt (∑ i : Fin n, ‖X i ω‖ ^ 2) :=
    maxNorm_le_of_forall _ (Real.sqrt_nonneg _) fun i => by
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun j : Fin n => ‖X j ω‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
  calc _ ≤ (Real.sqrt (∑ i : Fin n, ‖X i ω‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (maxNorm_nonneg _) this 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)

/-- `E (max_{i<n} ‖X_i‖)² / n → 0` (elementary truncation at level `ε √n`, no Jensen). -/
theorem tendsto_integral_maxNorm_sq {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) :
    Tendsto (fun n : ℕ => (∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ∂P) / n) atTop (𝓝 0) := by
  have h2 : Integrable (fun x : Pt => ‖x‖ ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_two] using integrable_norm_sq_of_moment hδ μ hmom
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := Real.sqrt (η / 2) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = η / 2 := Real.sq_sqrt (by positivity)
  have htail : Tendsto (fun n : ℕ => ∫ x, outFn 2 (ε * Real.sqrt n) x ∂μ) atTop (𝓝 0) :=
    (tendsto_tail_moment_real μ h2).comp
      (Tendsto.const_mul_atTop hε0 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [htail.eventually (gt_mem_nhds (show (0:ℝ) < η / 2 by positivity)),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hint : ∀ i : Fin n, Integrable (fun ω => outFn 2 (ε * Real.sqrt n) (X i ω)) P := fun i =>
    integrable_comp_law P μ X hX hlaw i (measurable_outFn _ _) (integrable_outFn μ h2)
  have hB : Integrable (fun ω => ε ^ 2 * n + ∑ i : Fin n, outFn 2 (ε * Real.sqrt n) (X i ω)) P :=
    (integrable_const _).add (integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hint i)
  have hpt : ∀ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ≤
      ε ^ 2 * n + ∑ i : Fin n, outFn 2 (ε * Real.sqrt n) (X i ω) := by
    intro ω
    have hS : 0 ≤ ∑ i : Fin n, outFn 2 (ε * Real.sqrt n) (X i ω) :=
      Finset.sum_nonneg fun i _ => outFn_nonneg _ _ _
    have hBn : 0 ≤ ε ^ 2 * n + ∑ i : Fin n, outFn 2 (ε * Real.sqrt n) (X i ω) := by positivity
    have : maxNorm (fun i : Fin n => X i ω) ≤
        Real.sqrt (ε ^ 2 * n + ∑ i : Fin n, outFn 2 (ε * Real.sqrt n) (X i ω)) :=
      maxNorm_le_of_forall _ (Real.sqrt_nonneg _) fun i => by
        apply Real.le_sqrt_of_sq_le
        have hi : outFn 2 (ε * Real.sqrt n) (X i ω) ≤
            ∑ j : Fin n, outFn 2 (ε * Real.sqrt n) (X j ω) :=
          Finset.single_le_sum (f := fun j : Fin n => outFn 2 (ε * Real.sqrt n) (X j ω))
            (fun j _ => outFn_nonneg _ _ _) (Finset.mem_univ i)
        by_cases hx : ε * Real.sqrt n < ‖X i ω‖
        · have : outFn 2 (ε * Real.sqrt n) (X i ω) = ‖X i ω‖ ^ 2 := by
            unfold outFn; rw [if_pos hx, Real.rpow_two]
          have h3 : 0 ≤ ε ^ 2 * n := by positivity
          linarith
        · push Not at hx
          have : ‖X i ω‖ ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx 2
          have h4 : (ε * Real.sqrt n) ^ 2 = ε ^ 2 * n := by
            rw [mul_pow, Real.sq_sqrt hn0.le]
          have := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => outFn_nonneg 2 (ε * Real.sqrt n) (X j ω))
          linarith
    calc _ ≤ _ := pow_le_pow_left₀ (maxNorm_nonneg _) this 2
      _ = _ := Real.sq_sqrt hBn
  have hmaxi := integrable_maxNorm_sq_aux hδ μ hmom P X hX hlaw n
  have hle : ∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ∂P ≤
      ε ^ 2 * n + n * ∫ x, outFn 2 (ε * Real.sqrt n) x ∂μ := by
    calc _ ≤ ∫ ω, (ε ^ 2 * n + ∑ i : Fin n, outFn 2 (ε * Real.sqrt n) (X i ω)) ∂P :=
          integral_mono hmaxi hB hpt
      _ = _ := by
        have e : ∀ i : Fin n, ∫ ω, outFn 2 (ε * Real.sqrt n) (X i ω) ∂P =
            ∫ x, outFn 2 (ε * Real.sqrt n) x ∂μ := fun i =>
          integral_comp_law P μ X hX hlaw i (measurable_outFn _ _)
        rw [integral_add (integrable_const _) (integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hint i),
          integral_finsetSum _ fun i _ => hint i]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, e]
        simp
  have hnn : 0 ≤ ∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn hn0.le), div_lt_iff₀ hn0]
  have : ε ^ 2 * n + n * ∫ x, outFn 2 (ε * Real.sqrt n) x ∂μ < η * n := by
    rw [hε2]; nlinarith
  linarith

/-- Linearity of expectation for the shell term (no independence). -/
theorem integral_outSum_div_le {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) {n : ℕ} (hn : 0 < n) :
    (∫ ω, outSum (fun i : Fin n => X i ω) R (2 + δ) ∂P) / n = ∫ x, outFn (2 + δ) R x ∂μ := by
  have hint : ∀ i : Fin n, Integrable (fun ω => outFn (2 + δ) R (X i ω)) P := fun i =>
    integrable_comp_law P μ X hX hlaw i (measurable_outFn _ _) (integrable_outFn μ hmom)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold outSum
  have e : ∀ i : Fin n, ∫ ω, outFn (2 + δ) R (X i ω) ∂P = ∫ x, outFn (2 + δ) R x ∂μ := fun i =>
    integral_comp_law P μ X hX hlaw i (measurable_outFn _ _)
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sq_three {u v w : ℝ} : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]

/-- Pointwise `L²` comparison between `L(x)` and the truncated tour. -/
theorem tour_sq_bound {n : ℕ} (hn : 0 < n) (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) {δ : ℝ}
    (hδ : 0 < δ) (c cR : ℝ) :
    (euclidTourLength x / Real.sqrt n - c) ^ 2 ≤
      3 * (euclidTourLength (fun i => truncR R (x i)) / Real.sqrt n - cR) ^ 2 + 96 * R ^ 2 / n +
      2304 * (shellConst δ * R ^ (-δ / 2)) ^ 2 * (outSum x R (2 + δ) / n) +
      30300 * (maxNorm x ^ 2 / n) + 3 * (cR - c) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have h1 := euclidTourLength_trunc_le x hR.le
  have h2 := tour_le_trunc_add_tail x hR hδ
  set Lx := euclidTourLength x
  set Ly := euclidTourLength (fun i => truncR R (x i))
  set S := outSum x R (2 + δ) with hS
  set M := maxNorm x
  set C := shellConst δ * R ^ (-δ / 2) with hC
  have hS0 : 0 ≤ S := outSum_nonneg _ _ _
  have hM0 : 0 ≤ M := maxNorm_nonneg _
  have hC0 : 0 ≤ C := by
    have := shellConst_pos hδ
    positivity
  have hq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hq1 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  have hsS0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  set a := 16 * (C * Real.sqrt S) with ha
  set r := 2 * Real.sqrt 2 * R with hr
  set b := (55 + 2 * Real.sqrt 2) * M with hb
  have ha0 : 0 ≤ a := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hD1 : -r ≤ Lx - Ly := by linarith
  have hD2 : Lx - Ly ≤ a + b + r := by
    have : 55 * M + 2 * Real.sqrt 2 * (R + M) = b + r := by rw [hb, hr]; ring
    linarith
  have hD : (Lx - Ly) ^ 2 ≤ r ^ 2 + (a + b + r) ^ 2 := by
    rcases le_total 0 (Lx - Ly) with h | h
    · nlinarith [sq_nonneg r]
    · nlinarith [sq_nonneg (a + b + r)]
  have h3 : (a + b + r) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + r ^ 2) := sq_three
  have ha2 : a ^ 2 = 256 * C ^ 2 * S := by rw [ha, mul_pow, mul_pow, hsS]; ring
  have hr2 : r ^ 2 = 8 * R ^ 2 := by rw [hr, mul_pow, mul_pow, hq2]; ring
  have hb2 : b ^ 2 ≤ 3364 * M ^ 2 := by
    have : 55 + 2 * Real.sqrt 2 ≤ 58 := by linarith
    have hb' : b ≤ 58 * M := by rw [hb]; exact mul_le_mul_of_nonneg_right this hM0
    calc b ^ 2 ≤ (58 * M) ^ 2 := pow_le_pow_left₀ hb0 hb' 2
      _ = 3364 * M ^ 2 := by ring
  have hDD : (Lx - Ly) ^ 2 ≤ 32 * R ^ 2 + 768 * C ^ 2 * S + 10100 * M ^ 2 := by
    nlinarith [sq_nonneg M]
  -- divide
  have hv : ((Lx - Ly) / Real.sqrt n) ^ 2 ≤
      (32 * R ^ 2 + 768 * C ^ 2 * S + 10100 * M ^ 2) / n := by
    rw [div_pow, hss]
    exact div_le_div_of_nonneg_right hDD hn0.le
  have hsplit : Lx / Real.sqrt n - c =
      (Ly / Real.sqrt n - cR) + (Lx - Ly) / Real.sqrt n + (cR - c) := by
    field_simp; ring
  rw [hsplit]
  refine (sq_three).trans ?_
  have e : (32 * R ^ 2 + 768 * C ^ 2 * S + 10100 * M ^ 2) / n =
      32 * R ^ 2 / n + 768 * C ^ 2 * (S / n) + 10100 * (M ^ 2 / n) := by ring
  rw [e] at hv
  have e2 : 96 * R ^ 2 / (n : ℝ) = 3 * (32 * R ^ 2 / n) := by ring
  rw [e2]
  nlinarith [hv]

/-- `L(Y)` is bounded by the star bound, `‖Y_i‖ ≤ R`. -/
theorem tour_trunc_le_const {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 ≤ R) :
    euclidTourLength (fun i => truncR R (x i)) ≤ 2 * Real.sqrt 2 * (n * R) := by
  refine (euclidTourLength_le_sum_norm _).trans ?_
  have : ∑ i : Fin n, ‖truncR R (x i)‖ ≤ ∑ _i : Fin n, R :=
    Finset.sum_le_sum fun i _ => mem_sqR_iff.1 (truncR_mem hR (x i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h0 : 0 ≤ 2 * Real.sqrt 2 := by positivity
  exact mul_le_mul_of_nonneg_left this h0

/-- For fixed `R`, `limsup E (L_n/√n - c)² ≤ Φ(R)`. -/
theorem L2_limsup_R {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (c : ℝ) {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - c) ^ 2 ∂P ≤
        2304 * (shellConst δ * (R : ℝ) ^ (-δ / 2)) ^ 2 * ∫ x, outFn (2 + δ) R x ∂μ +
        3 * (β * (∫ x in sqR R, Real.sqrt (acDens μ x)) - c) ^ 2 + ε := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set cR : ℝ := β * ∫ x in sqR R, Real.sqrt (acDens μ x) with hcR
  set C : ℝ := shellConst δ * (R : ℝ) ^ (-δ / 2) with hC
  set m : ℝ := ∫ x, outFn (2 + δ) R x ∂μ with hm
  have hT := (bhh_truncated hbeta hR' μ P X hX hind hlaw).2
  have hM := tendsto_integral_maxNorm_sq hδ μ hmom P X hX hlaw
  have hk : Tendsto (fun n : ℕ => 96 * (R : ℝ) ^ 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbr : Tendsto (fun n : ℕ => 3 * (∫ ω, (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
      Real.sqrt (n : ℝ) - cR) ^ 2 ∂P) + 96 * (R : ℝ) ^ 2 / n +
      30300 * ((∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ∂P) / n)) atTop (𝓝 (3 * 0 + 0 + 30300 * 0)) :=
    ((hT.const_mul 3).add hk).add (hM.const_mul 30300)
  filter_upwards [hbr.eventually (gt_mem_nhds (show (3 : ℝ) * 0 + 0 + 30300 * 0 < ε by linarith)),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  -- integrability
  have hint : ∀ i : Fin n, Integrable (fun ω => outFn (2 + δ) R (X i ω)) P := fun i =>
    integrable_comp_law P μ X hX hlaw i (measurable_outFn _ _) (integrable_outFn μ hmom)
  have hSint : Integrable (fun ω => outSum (fun i : Fin n => X i ω) R (2 + δ) / n) P := by
    unfold outSum
    exact (integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hint i).div_const _
  have hMint : Integrable (fun ω => maxNorm (fun i : Fin n => X i ω) ^ 2 / n) P :=
    (integrable_maxNorm_sq_aux hδ μ hmom P X hX hlaw n).div_const _
  have hYmeas : Measurable (fun ω => (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
      Real.sqrt (n : ℝ) - cR) ^ 2) :=
    (((measurable_euclidTourLength n).comp (measurable_pi_iff.2 fun i =>
      (measurable_truncR R).comp (hX i))).div_const _ |>.sub_const _).pow_const 2
  have hYint : Integrable (fun ω => (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
      Real.sqrt (n : ℝ) - cR) ^ 2) P := by
    refine Integrable.mono' (integrable_const ((2 * Real.sqrt 2 * (n * R) / Real.sqrt n + |cR|) ^ 2))
      hYmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 := euclidTourLength_nonneg (fun i : Fin n => truncR R (X i ω))
    have h1 := tour_trunc_le_const (fun i : Fin n => X i ω) hR'.le
    have h2 : euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n ≤
        2 * Real.sqrt 2 * (n * R) / Real.sqrt n := div_le_div_of_nonneg_right h1 hs.le
    have h3 : 0 ≤ euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n :=
      div_nonneg h0 hs.le
    have h4 : |euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n - cR| ≤
        2 * Real.sqrt 2 * (n * R) / Real.sqrt n + |cR| := by
      calc _ ≤ |euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n| + |cR| :=
            abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg h3]; linarith
    calc _ = |euclidTourLength (fun i : Fin n => truncR R (X i ω)) / Real.sqrt n - cR| ^ 2 :=
          (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h4 2
  set k : ℝ := 96 * (R : ℝ) ^ 2 / n + 3 * (cR - c) ^ 2 with hkdef
  set G : Ω → ℝ := fun ω => ((3 * (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
      Real.sqrt (n : ℝ) - cR) ^ 2 + k) + 2304 * C ^ 2 * (outSum (fun i : Fin n => X i ω) R (2 + δ) / n)) +
      30300 * (maxNorm (fun i : Fin n => X i ω) ^ 2 / n) with hG
  have hGint : Integrable G P :=
    ((((hYint.const_mul 3).add (integrable_const k)).add (hSint.const_mul _))).add (hMint.const_mul _)
  have hpt : ∀ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - c) ^ 2 ≤ G ω := by
    intro ω
    have := tour_sq_bound hn1 (fun i : Fin n => X i ω) hR' hδ c cR
    simp only [hG, hkdef]
    linarith
  have hLmeas : Measurable (fun ω => (euclidTourLength (fun i : Fin n => X i ω) /
      Real.sqrt (n : ℝ) - c) ^ 2) :=
    (((measurable_tour X hX n).div_const _).sub_const _).pow_const 2
  have hLint : Integrable (fun ω => (euclidTourLength (fun i : Fin n => X i ω) /
      Real.sqrt (n : ℝ) - c) ^ 2) P :=
    Integrable.mono' hGint hLmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hSm : ∫ ω, outSum (fun i : Fin n => X i ω) R (2 + δ) / n ∂P = m := by
    rw [integral_div]
    exact integral_outSum_div_le hδ hR' μ hmom P X hX hlaw hn1
  have hMm : ∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 / n ∂P =
      (∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ∂P) / n := integral_div _ _
  have hGv : ∫ ω, G ω ∂P = 3 * (∫ ω, (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
      Real.sqrt (n : ℝ) - cR) ^ 2 ∂P) + k + 2304 * C ^ 2 * m +
      30300 * ((∫ ω, maxNorm (fun i : Fin n => X i ω) ^ 2 ∂P) / n) := by
    have h1 : Integrable (fun ω => 3 * (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
        Real.sqrt (n : ℝ) - cR) ^ 2) P := hYint.const_mul 3
    have h12 : Integrable (fun ω => 3 * (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
        Real.sqrt (n : ℝ) - cR) ^ 2 + k) P := h1.add (integrable_const k)
    have h3 : Integrable (fun ω => 2304 * C ^ 2 *
        (outSum (fun i : Fin n => X i ω) R (2 + δ) / n)) P := hSint.const_mul _
    have h123 : Integrable (fun ω => 3 * (euclidTourLength (fun i : Fin n => truncR R (X i ω)) /
        Real.sqrt (n : ℝ) - cR) ^ 2 + k + 2304 * C ^ 2 *
        (outSum (fun i : Fin n => X i ω) R (2 + δ) / n)) P := h12.add h3
    have h4 : Integrable (fun ω => 30300 * (maxNorm (fun i : Fin n => X i ω) ^ 2 / n)) P :=
      hMint.const_mul _
    simp only [hG]
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 (integrable_const k),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, hSm, hMm]
    simp
  have := integral_mono hLint hGint hpt
  rw [hGv] at this
  simp only [hkdef] at this
  linarith

/-- `Φ(R) → 0`. -/
theorem tendsto_Phi {β : ℝ} {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ) :
    Tendsto (fun R : ℕ => 2304 * (shellConst δ * (R : ℝ) ^ (-δ / 2)) ^ 2 * ∫ x, outFn (2 + δ) R x ∂μ +
      3 * (β * (∫ x in sqR R, Real.sqrt (acDens μ x)) - β * ∫ x, Real.sqrt (acDens μ x)) ^ 2)
      atTop (𝓝 0) := by
  have hI := integrable_sqrt_acDens_of_moment hδ μ hmom
  have h1 : Tendsto (fun R : ℕ => 3 * (β * (∫ x in sqR R, Real.sqrt (acDens μ x)) -
      β * ∫ x, Real.sqrt (acDens μ x)) ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_integral_sqrt_sqR μ hI).const_mul β).sub_const (β * ∫ x, Real.sqrt (acDens μ x))
    have h2 := (this.pow 2).const_mul 3
    simpa using h2
  have hm := tendsto_tail_moment (p := 2 + δ) μ hmom
  have h2 : Tendsto (fun R : ℕ => 2304 * (shellConst δ * (R : ℝ) ^ (-δ / 2)) ^ 2 *
      ∫ x, outFn (2 + δ) R x ∂μ) atTop (𝓝 0) := by
    have hg : Tendsto (fun R : ℕ => 2304 * (shellConst δ) ^ 2 * ∫ x, outFn (2 + δ) R x ∂μ)
        atTop (𝓝 0) := by simpa using hm.const_mul (2304 * (shellConst δ) ^ 2)
    refine squeeze_zero' ?_ ?_ hg
    · refine Eventually.of_forall fun R => ?_
      have := integral_nonneg (μ := μ) (fun x => outFn_nonneg (2 + δ) (R : ℝ) x)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with R hR
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have hr : (R : ℝ) ^ (-δ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
      have hr0 : 0 ≤ (R : ℝ) ^ (-δ / 2) := Real.rpow_nonneg (by linarith) _
      have hc := shellConst_pos hδ
      have hm0 := integral_nonneg (μ := μ) (fun x => outFn_nonneg (2 + δ) (R : ℝ) x)
      have : (shellConst δ * (R : ℝ) ^ (-δ / 2)) ^ 2 ≤ shellConst δ ^ 2 := by
        rw [mul_pow]
        have : ((R : ℝ) ^ (-δ / 2)) ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
        nlinarith [sq_nonneg (shellConst δ)]
      have h3 : 2304 * (shellConst δ * (R : ℝ) ^ (-δ / 2)) ^ 2 ≤ 2304 * shellConst δ ^ 2 := by
        linarith
      exact mul_le_mul_of_nonneg_right h3 hm0
  simpa using h2.add h1

/-- **T_B, `L²`.**  `E (L_n/√n - β ∫ √f)² → 0`. -/
theorem bhh_moment_L2 {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hmom : Integrable (fun x : Pt => ‖x‖ ^ (2 + δ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    Tendsto (fun n : ℕ =>
        ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) -
          β * ∫ x, Real.sqrt (acDens μ x)) ^ 2 ∂P) atTop (𝓝 0) := by
  have hΦ := tendsto_Phi (β := β) hδ μ hmom
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨R, hRΦ, hR⟩ := ((hΦ.eventually (gt_mem_nhds (show (0:ℝ) < η / 2 by positivity))).and
    (eventually_ge_atTop 1)).exists
  filter_upwards [L2_limsup_R hbeta hδ μ hmom P X hX hind hlaw (β * ∫ x, Real.sqrt (acDens μ x))
    (R := R) hR (ε := η / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  linarith

end

end Dens

end BHHLean
