import BHHLean.Defs
import BHHLean.TourGeom

open MeasureTheory

namespace BHHLean

noncomputable section

lemma exists_interval_aux (w s : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) (hs0 : 0 ≤ s) (hs : s ≤ 1/2) :
    ∃ c, Set.Icc c (c+s) ⊆ Set.Icc (0:ℝ) 1 ∧ w ∈ Set.Icc c (c+s) := by
  by_cases h : w ≤ 1/2
  · exact ⟨w, fun y hy => ⟨by linarith [hy.1, hw.1], by linarith [hy.2]⟩,
      ⟨le_rfl, by linarith⟩⟩
  · exact ⟨w - s, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2, hw.2]⟩,
      ⟨by linarith, by linarith⟩⟩

lemma measurableSet_sqDist_le (z : Pt) (t : ℝ) : MeasurableSet {p : Pt | sqDist z p ≤ t} := by
  unfold sqDist
  exact measurableSet_le (by fun_prop) measurable_const

lemma measurableSet_sqDist_lt (z : Pt) (t : ℝ) : MeasurableSet {p : Pt | sqDist z p < t} := by
  unfold sqDist
  exact measurableSet_lt (by fun_prop) measurable_const

/-- Area lower bound: for `z` in the square and `0 ≤ t ≤ 2`, the set `{sqDist z p ≤ t}` has
`unitSquareMeasure ≥ t / 8` (it contains a square of side `√(t/8) ≤ 1/2` inside `[0,1]²`). -/
lemma le_unitSquareMeasure_sqDist_le (z : Pt) (hz : z ∈ unitSquare) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ 2) :
    ENNReal.ofReal (t / 8) ≤ unitSquareMeasure {p | sqDist z p ≤ t} := by
  set s := Real.sqrt (t / 8) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = t / 8 := Real.mul_self_sqrt (by positivity)
  have hs2 : s ≤ 1 / 2 := by nlinarith
  obtain ⟨c1, h1, h1z⟩ := exists_interval_aux z.1 s hz.1 hs0 hs2
  obtain ⟨c2, h2, h2z⟩ := exists_interval_aux z.2 s hz.2 hs0 hs2
  set Q : Set Pt := Set.Icc c1 (c1 + s) ×ˢ Set.Icc c2 (c2 + s) with hQ
  have hQsq : Q ⊆ unitSquare := Set.prod_mono h1 h2
  have hQd : Q ⊆ {p | sqDist z p ≤ t} := by
    intro p hp
    have a1 : (p.1 - z.1) ^ 2 ≤ s ^ 2 := by
      have e1 : 0 ≤ s - (p.1 - z.1) := by linarith [hp.1.1, hp.1.2, h1z.1, h1z.2]
      have e2 : 0 ≤ s + (p.1 - z.1) := by linarith [hp.1.1, hp.1.2, h1z.1, h1z.2]
      nlinarith [mul_nonneg e1 e2]
    have a2 : (p.2 - z.2) ^ 2 ≤ s ^ 2 := by
      have e1 : 0 ≤ s - (p.2 - z.2) := by linarith [hp.2.1, hp.2.2, h2z.1, h2z.2]
      have e2 : 0 ≤ s + (p.2 - z.2) := by linarith [hp.2.1, hp.2.2, h2z.1, h2z.2]
      nlinarith [mul_nonneg e1 e2]
    show sqDist z p ≤ t
    unfold sqDist
    nlinarith
  have hvol : unitSquareMeasure Q = ENNReal.ofReal (t / 8) := by
    rw [unitSquareMeasure_eq_restrict, Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      Set.inter_eq_left.2 hQsq, hQ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    simp only [add_sub_cancel_left]
    exact hss
  rw [← hvol]
  exact measure_mono hQd

/-- Disc area upper bound. -/
lemma unitSquareMeasure_sqDist_lt_le (z : Pt) (r : ℝ) (hr : 0 ≤ r) :
    unitSquareMeasure {p | sqDist z p < r ^ 2} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  have h1 : unitSquareMeasure {p | sqDist z p < r ^ 2} ≤ volume {p : Pt | sqDist z p < r ^ 2} := by
    rw [unitSquareMeasure_eq_restrict]; exact Measure.restrict_le_self _
  refine h1.trans ?_
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have : (Complex.measurableEquivRealProd ⁻¹' {p : Pt | sqDist z p < r ^ 2}) =
      Metric.ball (⟨z.1, z.2⟩ : ℂ) r := by
    ext w
    have e : Complex.measurableEquivRealProd w = (w.re, w.im) := rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_ball, Complex.dist_eq_re_im, e]
    rw [Real.sqrt_lt (by positivity) hr]
    unfold sqDist
    constructor <;> intro h <;> nlinarith [h]
  rw [this, Complex.volume_ball]
  rw [← ENNReal.ofReal_pow hr]
  have : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [this, ← ENNReal.ofReal_mul (by positivity), mul_comm]



/-- Fiber tail for a single uniform point. -/
lemma unitSquareMeasure_real_tail (z : Pt) (hz : z ∈ unitSquare) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ 2) : unitSquareMeasure.real {p | t < sqDist z p} ≤ 1 - t / 8 := by
  have hc : {p : Pt | t < sqDist z p} = {p | sqDist z p ≤ t}ᶜ := by ext; simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_sqDist_le z t)]
  have := le_unitSquareMeasure_sqDist_le z hz t ht0 ht
  have h2 : t / 8 ≤ unitSquareMeasure.real {p | sqDist z p ≤ t} := by
    rw [measureReal_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this
  linarith

lemma unitSquarePi_real_tail (k : ℕ) (z : Pt) (hz : z ∈ unitSquare) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ 2) :
    (unitSquarePi k).real {x | t < nnDistTo z x ^ 2} ≤ Real.exp (-(k * t / 8)) := by
  have hsub : {x : Fin k → Pt | t < nnDistTo z x ^ 2} ⊆
      Set.pi Set.univ (fun _ : Fin k => {p : Pt | t < sqDist z p}) := by
    intro x hx j _
    have h1 : nnDistTo z x ≤ euclidDist z (x j) := nnDistTo_le z x j
    have h2 : 0 ≤ nnDistTo z x := nnDistTo_nonneg z x
    have h3 : nnDistTo z x ^ 2 ≤ euclidDist z (x j) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : euclidDist z (x j) ^ 2 = sqDist z (x j) := Real.sq_sqrt (sqDist_nonneg _ _)
    show t < sqDist z (x j)
    linarith [show t < nnDistTo z x ^ 2 from hx]
  have hpi : (unitSquarePi k).real (Set.pi Set.univ (fun _ : Fin k => {p : Pt | t < sqDist z p}))
      = (unitSquareMeasure.real {p | t < sqDist z p}) ^ k := by
    rw [measureReal_def, unitSquarePi, Measure.pi_pi, ENNReal.toReal_prod]
    simp [measureReal_def]
  have hb := unitSquareMeasure_real_tail z hz t ht0 ht
  have hb0 : 0 ≤ unitSquareMeasure.real {p | t < sqDist z p} := measureReal_nonneg
  calc (unitSquarePi k).real {x | t < nnDistTo z x ^ 2}
      ≤ (unitSquarePi k).real (Set.pi Set.univ (fun _ : Fin k => {p : Pt | t < sqDist z p})) :=
        measureReal_mono hsub
    _ = _ := hpi
    _ ≤ (1 - t / 8) ^ k := pow_le_pow_left₀ hb0 hb k
    _ ≤ (Real.exp (-(t / 8))) ^ k :=
        pow_le_pow_left₀ (by linarith) (by simpa using Real.one_sub_le_exp_neg (t / 8)) k
    _ = Real.exp (-(k * t / 8)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring


/-- The joint law of `(z, x)` (same as `nnLaw k` in `NNTail`). -/
abbrev jointB (k : ℕ) : Measure (Pt × (Fin k → Pt)) := unitSquareMeasure.prod (unitSquarePi k)

lemma jointB_tail (k : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2) :
    (jointB k).real {p | t < nnDistTo p.1 p.2 ^ 2} ≤ Real.exp (-(k * t / 8)) := by
  have hms : MeasurableSet {p : Pt × (Fin k → Pt) | t < nnDistTo p.1 p.2 ^ 2} :=
    measurableSet_lt measurable_const ((measurable_nnDistTo k).pow_const 2)
  rw [measureReal_def, Measure.prod_apply hms]
  have hae : ∀ᵐ z ∂unitSquareMeasure,
      unitSquarePi k (Prod.mk z ⁻¹' {p : Pt × (Fin k → Pt) | t < nnDistTo p.1 p.2 ^ 2})
        ≤ ENNReal.ofReal (Real.exp (-(k * t / 8))) := by
    filter_upwards [ae_mem_unitSquare] with z hz
    have h := unitSquarePi_real_tail k z hz t ht0 ht
    rw [measureReal_def] at h
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h
  have h2 := lintegral_mono_ae hae
  rw [lintegral_const, measure_univ, mul_one] at h2
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h2

lemma sqDist_le_two (z p : Pt) (hz : z ∈ unitSquare) (hp : p ∈ unitSquare) : sqDist z p ≤ 2 := by
  unfold sqDist
  nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2, hp.1.1, hp.1.2, hp.2.1, hp.2.2]

lemma ae_nnDistTo_sq_le (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ p ∂(jointB k), 0 ≤ nnDistTo p.1 p.2 ∧ nnDistTo p.1 p.2 ^ 2 ≤ 2 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := unitSquareMeasure)
    (ν := unitSquarePi k)).ae ae_mem_unitSquare
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := unitSquareMeasure)
    (ν := unitSquarePi k)).ae (ae_mem_unitSquare_pi k)
  filter_upwards [h1, h2] with p hp1 hp2
  refine ⟨nnDistTo_nonneg _ _, ?_⟩
  have j : Fin k := ⟨0, hk⟩
  have h3 := nnDistTo_le p.1 p.2 ⟨0, hk⟩
  have h4 : euclidDist p.1 (p.2 ⟨0, hk⟩) ^ 2 ≤ 2 := by
    rw [euclidDist, Real.sq_sqrt (sqDist_nonneg _ _)]
    exact sqDist_le_two _ _ hp1 (hp2 _)
  have h5 := pow_le_pow_left₀ (nnDistTo_nonneg p.1 p.2) h3 2
  linarith

lemma integrable_d_B (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun p : Pt × (Fin k → Pt) => nnDistTo p.1 p.2) (jointB k) := by
  refine Integrable.of_bound (C := 2) (measurable_nnDistTo k).aestronglyMeasurable ?_
  filter_upwards [ae_nnDistTo_sq_le k hk] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
  nlinarith [hp.1, hp.2]

lemma integrable_d2_B (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun p : Pt × (Fin k → Pt) => nnDistTo p.1 p.2 ^ 2) (jointB k) := by
  refine Integrable.of_bound (C := 2)
    ((measurable_nnDistTo k).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_nnDistTo_sq_le k hk] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hp.2

lemma integral_d2_le_B (k : ℕ) (hk : 1 ≤ k) :
    ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(jointB k) ≤ 8 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [(integrable_d2_B k hk).integral_eq_integral_meas_lt
    (by filter_upwards [ae_nnDistTo_sq_le k hk] with p hp using by positivity)]
  have hint := integrableOn_exp_mul_Ioi (a := -(k / 8 : ℝ)) (by linarith) 0
  have hval := integral_exp_mul_Ioi (a := -(k / 8 : ℝ)) (by linarith) 0
  have h8 : - Real.exp (-(k / 8 : ℝ) * 0) / (-(k / 8 : ℝ)) = 8 / k := by
    simp
  calc ∫ t in Set.Ioi (0 : ℝ), (jointB k).real {a | t < nnDistTo a.1 a.2 ^ 2}
      ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(k / 8 : ℝ) * t) := by
        refine integral_mono_of_nonneg ?_ hint ?_
        · exact Filter.Eventually.of_forall fun t => measureReal_nonneg
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
          have ht' : (0:ℝ) < t := ht
          by_cases h2 : t ≤ 2
          · have := jointB_tail k t ht'.le h2
            calc _ ≤ _ := this
              _ = _ := by congr 1; ring
          · replace h2 : 2 < t := not_le.1 h2
            have : (jointB k).real {a | t < nnDistTo a.1 a.2 ^ 2} = 0 := by
              rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; left
              refine measure_mono_null (t := {a | ¬ (0 ≤ nnDistTo a.1 a.2 ∧ nnDistTo a.1 a.2 ^ 2 ≤ 2)}) ?_ ?_
              · intro a ha hb; simp only [Set.mem_ofPred_eq] at ha; linarith [hb.2]
              · exact ae_iff.1 (ae_nnDistTo_sq_le k hk)
            show (jointB k).real {a | t < nnDistTo a.1 a.2 ^ 2} ≤ _
            rw [this]; exact (Real.exp_pos _).le
    _ = 8 / k := by rw [hval, h8]


lemma integral_d_le_B (k : ℕ) (hk : 1 ≤ k) :
    ∫ p, nnDistTo p.1 p.2 ∂(jointB k) ≤ Real.sqrt (8 / k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set s := Real.sqrt (8 / k) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s * s = 8 / k := Real.mul_self_sqrt (by positivity)
  have hI2 := integrable_d2_B k hk
  have hpt : ∀ p : Pt × (Fin k → Pt),
      nnDistTo p.1 p.2 ≤ (nnDistTo p.1 p.2 ^ 2 / s + s) / 2 := by
    intro p
    have : nnDistTo p.1 p.2 * (2 * s) ≤ nnDistTo p.1 p.2 ^ 2 + s * s := by
      nlinarith [sq_nonneg (nnDistTo p.1 p.2 - s)]
    rw [div_add' _ _ _ hs0.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : ∫ p, nnDistTo p.1 p.2 ∂(jointB k) ≤
      ∫ p, (nnDistTo p.1 p.2 ^ 2 / s + s) / 2 ∂(jointB k) :=
    integral_mono (integrable_d_B k hk) (((hI2.div_const s).add (integrable_const s)).div_const 2)
      hpt
  have h2 : ∫ p, (nnDistTo p.1 p.2 ^ 2 / s + s) / 2 ∂(jointB k) =
      ((∫ p, nnDistTo p.1 p.2 ^ 2 ∂(jointB k)) / s + s) / 2 := by
    rw [integral_div, integral_add (hI2.div_const s) (integrable_const s), integral_div,
      integral_const]
    simp
  have h3 := integral_d2_le_B k hk
  have h4 : (∫ p, nnDistTo p.1 p.2 ^ 2 ∂(jointB k)) / s ≤ s := by
    rw [div_le_iff₀ hs0]; linarith
  linarith

lemma jointB_lt_le (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r) :
    (jointB k).real {p | nnDistTo p.1 p.2 < r} ≤ k * (Real.pi * r ^ 2) := by
  have : NeZero k := ⟨by omega⟩
  have hsub : {p : Pt × (Fin k → Pt) | nnDistTo p.1 p.2 < r} ⊆
      ⋃ j : Fin k, {p | sqDist p.1 (p.2 j) < r ^ 2} := by
    intro p hp
    obtain ⟨j, hj⟩ := exists_nnDistTo_eq p.1 p.2
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨j, ?_⟩
    have h1 : euclidDist p.1 (p.2 j) < r := hj ▸ hp
    have h2 : sqDist p.1 (p.2 j) = euclidDist p.1 (p.2 j) ^ 2 :=
      (Real.sq_sqrt (sqDist_nonneg _ _)).symm
    rw [h2]
    exact pow_lt_pow_left₀ h1 (euclidDist_nonneg _ _) (by norm_num)
  have hfib : ∀ j : Fin k, jointB k {p | sqDist p.1 (p.2 j) < r ^ 2} ≤
      ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro j
    have hms : MeasurableSet {p : Pt × (Fin k → Pt) | sqDist p.1 (p.2 j) < r ^ 2} := by
      unfold sqDist
      exact measurableSet_lt (by fun_prop) measurable_const
    rw [Measure.prod_apply hms]
    have hz : ∀ z : Pt, unitSquarePi k (Prod.mk z ⁻¹' {p : Pt × (Fin k → Pt) |
        sqDist p.1 (p.2 j) < r ^ 2}) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
      intro z
      have : Prod.mk z ⁻¹' {p : Pt × (Fin k → Pt) | sqDist p.1 (p.2 j) < r ^ 2} =
          (fun x : Fin k → Pt => x j) ⁻¹' {p : Pt | sqDist z p < r ^ 2} := rfl
      rw [this, unitSquarePi,
        (measurePreserving_eval (fun _ : Fin k => unitSquareMeasure) j).measure_preimage
          (measurableSet_sqDist_lt z _).nullMeasurableSet]
      exact unitSquareMeasure_sqDist_lt_le z r hr
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (Real.pi * r ^ 2) ∂unitSquareMeasure := lintegral_mono hz
      _ = _ := by simp
  have h1 : jointB k {p | nnDistTo p.1 p.2 < r} ≤ ENNReal.ofReal (k * (Real.pi * r ^ 2)) := by
    calc _ ≤ jointB k (⋃ j : Fin k, {p | sqDist p.1 (p.2 j) < r ^ 2}) := measure_mono hsub
      _ ≤ ∑ j : Fin k, jointB k {p | sqDist p.1 (p.2 j) < r ^ 2} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin k, ENNReal.ofReal (Real.pi * r ^ 2) := Finset.sum_le_sum fun j _ => hfib j
      _ = ENNReal.ofReal (k * (Real.pi * r ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

lemma integral_d_ge_B (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * Real.sqrt (2 * Real.pi * (k + 1))) ≤ ∫ p, nnDistTo p.1 p.2 ∂(jointB k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  set r := 1 / Real.sqrt (2 * Real.pi * (k + 1)) with hr
  have hsq : 0 < Real.sqrt (2 * Real.pi * (k + 1)) := Real.sqrt_pos.2 (by positivity)
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = 1 / (2 * Real.pi * (k + 1)) := by
    rw [hr, div_pow, Real.sq_sqrt (by positivity)]; simp
  have hlt := jointB_lt_le k hk r hr0.le
  have hk2 : (k : ℝ) * (Real.pi * r ^ 2) ≤ 1 / 2 := by
    rw [hr2]
    have : (k : ℝ) * (Real.pi * (1 / (2 * Real.pi * (k + 1)))) = k / (2 * (k + 1)) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hc : {p : Pt × (Fin k → Pt) | r ≤ nnDistTo p.1 p.2} =
      {p | nnDistTo p.1 p.2 < r}ᶜ := by ext; simp
  have hms : MeasurableSet {p : Pt × (Fin k → Pt) | nnDistTo p.1 p.2 < r} :=
    measurableSet_lt (measurable_nnDistTo k) measurable_const
  have hge : 1 / 2 ≤ (jointB k).real {p | r ≤ nnDistTo p.1 p.2} := by
    rw [hc, probReal_compl_eq_one_sub hms]; linarith
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := jointB k)
    (f := fun p : Pt × (Fin k → Pt) => nnDistTo p.1 p.2)
    (Filter.Eventually.of_forall fun p => nnDistTo_nonneg _ _) (integrable_d_B k hk) r
  have : 1 / (2 * Real.sqrt (2 * Real.pi * (k + 1))) = r * (1 / 2) := by rw [hr]; field_simp
  rw [this]
  calc r * (1 / 2) ≤ r * (jointB k).real {p | r ≤ nnDistTo p.1 p.2} :=
        mul_le_mul_of_nonneg_left hge hr0.le
    _ ≤ _ := hM

end

end BHHLean
