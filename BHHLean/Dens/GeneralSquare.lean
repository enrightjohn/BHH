import BHHLean.Dens.General

/-!
# D3(a), item 7 (T_A'): any compact square `Q_R = [-R, R]²`

Reduction to `General` by the affine map `T_R x = (2R)⁻¹ (x + (R,R))`, `Q_R → S`:
`L (T_R x) = (2R)⁻¹ L x` (scaling + translation, both proved), and
`∫_S √(acDens (μ ∘ T_R⁻¹)) = (2R)⁻¹ ∫_{Q_R} √(acDens μ)` (the only new analytic fact: `rnDeriv` of
an affine pushforward).  The limit `β ∫_{Q_R} √f` is scale-free.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

/-- The square `Q_R = [-R, R]²`. -/
def sqR (R : ℝ) : Set Pt := Icc (-R) R ×ˢ Icc (-R) R

/-- The affine map `Q_R → S`. -/
def affToUnit (R : ℝ) (x : Pt) : Pt := (2 * R)⁻¹ • (x + (R, R))

theorem measurable_affToUnit (R : ℝ) : Measurable (affToUnit R) :=
  show Measurable (fun x : Pt => ((2 * R)⁻¹ * (x.1 + R), (2 * R)⁻¹ * (x.2 + R))) from
    ((measurable_fst.add_const R).const_mul _).prodMk ((measurable_snd.add_const R).const_mul _)

theorem euclidTourLength_affToUnit {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin n → Pt) :
    euclidTourLength (fun i => affToUnit R (x i)) = (2 * R)⁻¹ * euclidTourLength x := by
  unfold affToUnit
  rw [euclidTourLength_smul _ (by positivity) (fun i => x i + (R, R)), euclidTourLength_translate]

theorem affToUnit_mem {R : ℝ} (hR : 0 < R) {x : Pt} (hx : x ∈ sqR R) : affToUnit R x ∈ unitSquare := by
  have h2 : 0 < 2 * R := by positivity
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hx
  have e1 : (affToUnit R x).1 = (2 * R)⁻¹ * (x.1 + R) := rfl
  have e2 : (affToUnit R x).2 = (2 * R)⁻¹ * (x.2 + R) := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e1]; exact mul_nonneg (inv_nonneg.2 h2.le) (by linarith)
  · rw [e1, inv_mul_le_iff₀ h2]; linarith
  · rw [e2]; exact mul_nonneg (inv_nonneg.2 h2.le) (by linarith)
  · rw [e2, inv_mul_le_iff₀ h2]; linarith


/-- `T_R` as a homeomorphism. -/
def affHomeo (R : ℝ) (hR : 0 < R) : Pt ≃ₜ Pt :=
  (Homeomorph.addRight ((R, R) : Pt)).trans (Homeomorph.smulOfNeZero (2 * R)⁻¹ (by positivity))

theorem affHomeo_apply {R : ℝ} (hR : 0 < R) (x : Pt) : affHomeo R hR x = affToUnit R x := rfl

theorem measurableEmbedding_affToUnit {R : ℝ} (hR : 0 < R) : MeasurableEmbedding (affToUnit R) :=
  (affHomeo R hR).measurableEmbedding

theorem map_volume_affToUnit {R : ℝ} (hR : 0 < R) :
    (volume : Measure Pt).map (affToUnit R) = ENNReal.ofReal ((2 * R) ^ 2) • volume := by
  have h1 : affToUnit R = (fun y : Pt => (2 * R)⁻¹ • y) ∘ (fun x : Pt => x + (R, R)) := rfl
  rw [h1, ← Measure.map_map (measurable_const_smul _) (measurable_add_const _),
    map_add_right_eq_self,
    Measure.map_addHaar_smul volume (inv_ne_zero (by positivity))]
  congr 2
  rw [Module.finrank_prod, Module.finrank_self]
  rw [inv_pow, inv_inv, abs_of_nonneg (by positivity)]

theorem preimage_unitSquare {R : ℝ} (hR : 0 < R) : affToUnit R ⁻¹' unitSquare = sqR R := by
  have h2 : 0 < 2 * R := by positivity
  ext x
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    have e1 : (affToUnit R x).1 = (2 * R)⁻¹ * (x.1 + R) := rfl
    have e2 : (affToUnit R x).2 = (2 * R)⁻¹ * (x.2 + R) := rfl
    rw [e1] at a1 a2; rw [e2] at b1 b2
    rw [inv_mul_le_iff₀ h2] at a2 b2
    have a1' := (mul_nonneg_iff_of_pos_left (inv_pos.2 h2)).1 a1
    have b1' := (mul_nonneg_iff_of_pos_left (inv_pos.2 h2)).1 b1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact fun hx => affToUnit_mem hR hx

/-- **(S1)** The pushforward of a law carried by `Q_R` is carried by `S`. -/
theorem map_affToUnit_carried {R : ℝ} (hR : 0 < R) (μ : Measure Pt) (hμ : μ (sqR R)ᶜ = 0) :
    (μ.map (affToUnit R)) unitSquareᶜ = 0 := by
  rw [Measure.map_apply (measurable_affToUnit R) measurableSet_unitSquare.compl]
  refine measure_mono_null (fun x hx => ?_) hμ
  exact fun hxQ => hx (affToUnit_mem hR hxQ)

/-- **(S2)** `lawTour` scales: `lawTour (μ ∘ T_R⁻¹) n = (2R)⁻¹ lawTour μ n`. -/
theorem lawTour_map_affToUnit {R : ℝ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ]
    (n : ℕ) : lawTour (μ.map (affToUnit R)) n = (2 * R)⁻¹ * lawTour μ n := by
  unfold lawTour
  have hm : (Measure.pi fun _ : Fin n => μ.map (affToUnit R)) =
      (Measure.pi fun _ : Fin n => μ).map (fun x i => affToUnit R (x i)) :=
    (Measure.pi_map_pi (fun _ => (measurable_affToUnit R).aemeasurable)).symm
  have hmeas : Measurable (fun (x : Fin n → Pt) i => affToUnit R (x i)) :=
    measurable_pi_iff.2 fun i => (measurable_affToUnit R).comp (measurable_pi_apply i)
  rw [hm, integral_map hmeas.aemeasurable (measurable_euclidTourLength n).aestronglyMeasurable]
  simp_rw [euclidTourLength_affToUnit hR]
  exact integral_const_mul _ _

/-- **(S3)** The only new analytic fact: `rnDeriv` of an affine pushforward.
`∫_S √(acDens (μ ∘ T_R⁻¹)) = (2R)⁻¹ ∫_{Q_R} √(acDens μ)` (Bochner integrals on both sides). -/
theorem sqrtInt_acDens_map_affToUnit {R : ℝ} (hR : 0 < R) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hμ : μ (sqR R)ᶜ = 0) :
    sqrtInt (acDens (μ.map (affToUnit R))) =
      (2 * R)⁻¹ * ∫ x in sqR R, Real.sqrt (acDens μ x) := by
  have h2 : 0 < 2 * R := by positivity
  have hk : 0 < (2 * R) ^ 2 := by positivity
  have hemb := measurableEmbedding_affToUnit hR
  have hmap := map_volume_affToUnit hR
  have hae : ∀ᵐ x ∂(volume : Measure Pt),
      acDens (μ.map (affToUnit R)) (affToUnit R x) = (2 * R) ^ 2 * acDens μ x := by
    have h1 := hemb.rnDeriv_map μ volume
    have hr : ((2 * R) ^ 2).toNNReal ≠ 0 := by
      intro h; rw [Real.toNNReal_eq_zero] at h; linarith
    have h3 := Measure.rnDeriv_smul_right' (μ.map (affToUnit R)) (volume : Measure Pt) hr
    have hac : (volume : Measure Pt).map (affToUnit R) ≪ volume := by
      rw [hmap]; exact Measure.smul_absolutelyContinuous
    have h4 : ∀ᵐ y ∂((volume : Measure Pt).map (affToUnit R)),
        (μ.map (affToUnit R)).rnDeriv (((2 * R) ^ 2).toNNReal • volume) y =
          ((2 * R) ^ 2).toNNReal⁻¹ • (μ.map (affToUnit R)).rnDeriv volume y := by
      refine hac.ae_le ?_
      exact h3
    rw [hemb.ae_map_iff] at h4
    filter_upwards [h1, h4, Measure.rnDeriv_lt_top μ volume] with x hx1 hx4 hx5
    have e : (volume : Measure Pt).map (affToUnit R) =
        ((2 * R) ^ 2).toNNReal • (volume : Measure Pt) := by
      rw [hmap]; rfl
    rw [e] at hx1
    rw [hx1] at hx4
    have hx6 : (μ.map (affToUnit R)).rnDeriv volume (affToUnit R x) =
        ((2 * R) ^ 2).toNNReal • μ.rnDeriv volume x := by
      rw [hx4]
      exact (smul_inv_smul₀ hr _).symm
    unfold acDens
    rw [hx6]
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hk.le]
  have hsq : Real.sqrt ((2 * R) ^ 2) = 2 * R := Real.sqrt_sq h2.le
  have key : ∫ y in unitSquare, Real.sqrt (acDens (μ.map (affToUnit R)) y) ∂((volume : Measure Pt).map (affToUnit R)) =
      (2 * R) * ∫ x in sqR R, Real.sqrt (acDens μ x) := by
    rw [hemb.setIntegral_map, preimage_unitSquare hR, ← hsq, ← integral_const_mul]
    refine setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) ?_
    filter_upwards [hae] with x hx _
    rw [hx, Real.sqrt_mul hk.le, hsq]
  rw [hmap, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hk.le,
    smul_eq_mul] at key
  unfold sqrtInt
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h2.ne']
  refine mul_left_cancel₀ h2.ne' ?_
  nlinarith [key]

/-- `√f` is integrable on `Q_R` (so the limit below is a genuine integral). -/
theorem integrableOn_sqrt_acDens_square {R : ℝ} (hR : 0 < R) (μ : Measure Pt)
    [IsProbabilityMeasure μ] (hμ : μ (sqR R)ᶜ = 0) :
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

/-- **T_A' (expectation).**  `μ` carried by `Q_R`. -/
theorem tendsto_lawTour_general_square {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {R : ℝ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ (sqR R)ᶜ = 0) :
    Tendsto (fun n : ℕ => lawTour μ n / Real.sqrt n) atTop
      (𝓝 (β * ∫ x in sqR R, Real.sqrt (acDens μ x))) := by
  haveI : IsProbabilityMeasure (μ.map (affToUnit R)) :=
    ⟨by rw [Measure.map_apply (measurable_affToUnit R) MeasurableSet.univ]; simp⟩
  have h := tendsto_lawTour_general hbeta (μ.map (affToUnit R)) (map_affToUnit_carried hR μ hμ)
  rw [sqrtInt_acDens_map_affToUnit hR μ hμ] at h
  have h2 := h.const_mul (2 * R)
  have e : ∀ n : ℕ, lawTour μ n / Real.sqrt n =
      (2 * R) * (lawTour (μ.map (affToUnit R)) n / Real.sqrt n) := by
    intro n
    rw [lawTour_map_affToUnit hR μ n]
    field_simp
  simp_rw [e]
  convert h2 using 2
  field_simp

/-- **T_A' (a.s. and `L²`).**  `X_i ∼ μ` iid, `μ` carried by `Q_R`.  Proof: apply
`bhh_density_general` to `Y_i = T_R X_i` (measurable, iid by `iIndepFun.comp`, law `μ ∘ T_R⁻¹`) and
`L(X) = 2R L(Y)` pointwise. -/
theorem bhh_density_general_square {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {R : ℝ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ (sqR R)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
        atTop (𝓝 (β * ∫ x in sqR R, Real.sqrt (acDens μ x)))) ∧
    Tendsto (fun n : ℕ =>
        ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) -
          β * ∫ x in sqR R, Real.sqrt (acDens μ x)) ^ 2 ∂P) atTop (𝓝 0) := by
  have h2 : 0 < 2 * R := by positivity
  haveI : IsProbabilityMeasure (μ.map (affToUnit R)) :=
    ⟨by rw [Measure.map_apply (measurable_affToUnit R) MeasurableSet.univ]; simp⟩
  have hY : ∀ i, Measurable (fun ω => affToUnit R (X i ω)) :=
    fun i => (measurable_affToUnit R).comp (hX i)
  have hindY : iIndepFun (fun i ω => affToUnit R (X i ω)) P :=
    hind.comp (fun _ => affToUnit R) (fun _ => measurable_affToUnit R)
  have hlawY : ∀ i, P.map (fun ω => affToUnit R (X i ω)) = μ.map (affToUnit R) := by
    intro i
    rw [← hlaw i, Measure.map_map (measurable_affToUnit R) (hX i)]
    rfl
  have h := bhh_density_general hbeta (μ.map (affToUnit R)) (map_affToUnit_carried hR μ hμ) P
    _ hY hindY hlawY
  have hS := sqrtInt_acDens_map_affToUnit hR μ hμ
  have hc : β * ∫ x in sqR R, Real.sqrt (acDens μ x) =
      (2 * R) * (β * sqrtInt (acDens (μ.map (affToUnit R)))) := by
    rw [hS]; field_simp
  have hL : ∀ (n : ℕ) ω, euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n -
      β * ∫ x in sqR R, Real.sqrt (acDens μ x) =
      (2 * R) * (euclidTourLength (fun i : Fin n => affToUnit R (X i ω)) / Real.sqrt n -
        β * sqrtInt (acDens (μ.map (affToUnit R)))) := by
    intro n ω
    have := euclidTourLength_affToUnit hR (fun i : Fin n => X i ω)
    rw [hc]
    have e : euclidTourLength (fun i : Fin n => X i ω) =
        (2 * R) * euclidTourLength (fun i : Fin n => affToUnit R (X i ω)) := by
      rw [this]; field_simp
    rw [e]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1] with ω hω
    have := hω.const_mul (2 * R)
    rw [← hc] at this
    refine this.congr fun n => ?_
    have := hL n ω
    linarith
  · have h0 := h.2.const_mul ((2 * R) ^ 2)
    rw [mul_zero] at h0
    refine h0.congr fun n => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hL n ω]
    ring

end

end Dens

end BHHLean
