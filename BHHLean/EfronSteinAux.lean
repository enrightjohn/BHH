import Mathlib

open MeasureTheory ProbabilityTheory Function

namespace BHHLean.ES

variable {Ω : Type*} [MeasurableSpace Ω]

section MP
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}

lemma measurable_upd (i : Fin n) :
    Measurable (fun q : (Fin n → Ω) × Ω => update q.1 i q.2) := by
  classical
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

lemma mp_upd (i : Fin n) :
    MeasurePreserving (fun q : (Fin n → Ω) × Ω => update q.1 i q.2)
      ((Measure.pi fun _ : Fin n => μ).prod μ) (Measure.pi fun _ : Fin n => μ) := by
  classical
  refine ⟨measurable_upd i, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_upd i) (MeasurableSet.univ_pi hs)]
  have : (fun q : (Fin n → Ω) × Ω => update q.1 i q.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨x, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [this, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => μ (s j)) (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, μ (update s i Set.univ j) = ∏ j ∈ Finset.univ.erase i, μ (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; simp [mul_comm]

lemma mp_resample (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → Ω) × (Fin n → Ω) => (p.1, p.2 i))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))
      ((Measure.pi fun _ : Fin n => μ).prod μ) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : Fin n => μ) i)

end MP

lemma integrable_of_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X}
    {m' : Measure Y} {φ : X → Y} (h : MeasurePreserving φ m m') {g : Y → ℝ}
    (hg : Integrable g m') : Integrable (fun x => g (φ x)) m := by
  rw [← h.map_eq] at hg
  exact hg.comp_measurable h.measurable

/-- `(∫ h)² ≤ ∫ h²` on a probability space. -/
lemma sq_integral_le {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {h : X → ℝ} (hh : MemLp h 2 m) : (∫ x, h x ∂m) ^ 2 ≤ ∫ x, h x ^ 2 ∂m := by
  have := variance_eq_sub hh
  have h0 := variance_nonneg h m
  simp only [Pi.pow_apply] at this
  linarith

section Prod
variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ν : Measure Y) [IsProbabilityMeasure ν]

/-- partial mean over the first variable -/
noncomputable def Amean (F : Ω × Y → ℝ) (y : Y) : ℝ := ∫ a, F (a, y) ∂μ

/-- partial second moment -/
noncomputable def Bmom (F : Ω × Y → ℝ) (y : Y) : ℝ := ∫ a, F (a, y) ^ 2 ∂μ

variable {μ ν} {F : Ω × Y → ℝ}

lemma sec_memLp (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun a => F (a, y)) 2 μ := by
  filter_upwards [hL.integrable_sq.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq (hF.comp measurable_prodMk_right).aestronglyMeasurable).2 hy

lemma Bmom_integrable (hL : MemLp F 2 (μ.prod ν)) : Integrable (Bmom μ F) ν :=
  hL.integrable_sq.integral_prod_right

lemma Amean_meas (hF : Measurable F) : Measurable (Amean μ F) :=
  (StronglyMeasurable.integral_prod_left (μ := μ) (f := fun a y => F (a, y))
    hF.stronglyMeasurable).measurable

lemma Amean_sq_le (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, Amean μ F y ^ 2 ≤ Bmom μ F y := by
  filter_upwards [sec_memLp hF hL] with y hy
  exact sq_integral_le hy

lemma Amean_memLp (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) : MemLp (Amean μ F) 2 ν := by
  refine (memLp_two_iff_integrable_sq (Amean_meas hF).aestronglyMeasurable).2 ?_
  refine (Bmom_integrable hL).mono' ((Amean_meas hF).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [Amean_sq_le hF hL] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy

lemma integral_Amean (hL : MemLp F 2 (μ.prod ν)) :
    ∫ y, Amean μ F y ∂ν = ∫ q, F q ∂(μ.prod ν) := by
  rw [integral_prod_symm F (hL.integrable one_le_two)]; rfl

lemma integral_sq_eq (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q, F q ^ 2 ∂(μ.prod ν) = ∫ y, Bmom μ F y ∂ν :=
  integral_prod_symm (fun q => F q ^ 2) hL.integrable_sq

lemma integral_F_mul_Amean (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q, F q * Amean μ F q.2 ∂(μ.prod ν) = ∫ y, Amean μ F y ^ 2 ∂ν := by
  have hA : MemLp (fun q : Ω × Y => Amean μ F q.2) 2 (μ.prod ν) :=
    (Amean_memLp hF hL).comp_measurePreserving measurePreserving_snd
  have hint : Integrable (fun q => F q * Amean μ F q.2) (μ.prod ν) := hL.integrable_mul hA
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [integral_mul_const, Amean, sq]

lemma integral_Bmom_snd (hL : MemLp F 2 (μ.prod ν)) (hF : Measurable F) :
    ∫ q : Ω × Y, Bmom μ F q.2 ∂(μ.prod ν) = ∫ y, Bmom μ F y ∂ν := by
  have hi : Integrable (fun q : Ω × Y => Bmom μ F q.2) (μ.prod ν) :=
    integrable_of_mp measurePreserving_snd (Bmom_integrable hL)
  rw [integral_prod_symm _ hi]; simp

lemma inner_expand (u : ℝ) (v : Ω → ℝ) (hv : MemLp v 2 μ) :
    ∫ b, (u - v b) ^ 2 ∂μ = u ^ 2 - 2 * u * ∫ b, v b ∂μ + ∫ b, v b ^ 2 ∂μ := by
  have h1 : Integrable v μ := hv.integrable one_le_two
  have h2 : Integrable (fun b => v b ^ 2) μ := hv.integrable_sq
  have : ∀ b, (u - v b) ^ 2 = (u ^ 2 - 2 * u * v b) + v b ^ 2 := fun b => by ring
  simp_rw [this]
  have h3 : Integrable (fun b => u ^ 2 - 2 * u * v b) μ :=
    (integrable_const _).sub (h1.const_mul _)
  rw [integral_add h3 h2, integral_sub (integrable_const _) (h1.const_mul _), integral_const,
    integral_const_mul]
  simp

/-- the key identity: ∫∫ (F q - F (b, q.2))² = 2 ∫ F² - 2 ∫ A². -/
lemma inner_identity (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q, ∫ b, (F q - F (b, q.2)) ^ 2 ∂μ ∂(μ.prod ν)
      = 2 * ∫ q, F q ^ 2 ∂(μ.prod ν) - 2 * ∫ y, Amean μ F y ^ 2 ∂ν := by
  have hA : MemLp (fun q : Ω × Y => Amean μ F q.2) 2 (μ.prod ν) :=
    (Amean_memLp hF hL).comp_measurePreserving measurePreserving_snd
  have hint : Integrable (fun q => F q * Amean μ F q.2) (μ.prod ν) := hL.integrable_mul hA
  have hB : Integrable (fun q : Ω × Y => Bmom μ F q.2) (μ.prod ν) :=
    integrable_of_mp measurePreserving_snd (Bmom_integrable hL)
  have hae : ∀ᵐ q ∂(μ.prod ν), ∫ b, (F q - F (b, q.2)) ^ 2 ∂μ
      = F q ^ 2 - 2 * (F q * Amean μ F q.2) + Bmom μ F q.2 := by
    have := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (sec_memLp hF hL)
    filter_upwards [this] with q hq
    rw [inner_expand _ _ hq]; simp only [Amean, Bmom]; ring
  have h4 : Integrable (fun q => F q ^ 2 - 2 * (F q * Amean μ F q.2)) (μ.prod ν) :=
    hL.integrable_sq.sub (hint.const_mul 2)
  rw [integral_congr_ae hae, integral_add h4 hB,
    integral_sub hL.integrable_sq (hint.const_mul 2), integral_const_mul,
    integral_F_mul_Amean hF hL, integral_Bmom_snd hL hF, ← integral_sq_eq hL]
  ring

/-- Total variance decomposition (inequality-free form). -/
lemma variance_split (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    variance F (μ.prod ν)
      = (1 / 2) * ∫ q, ∫ b, (F q - F (b, q.2)) ^ 2 ∂μ ∂(μ.prod ν) + variance (Amean μ F) ν := by
  rw [inner_identity hF hL, variance_eq_sub hL, variance_eq_sub (Amean_memLp hF hL),
    integral_Amean hL]
  simp only [Pi.pow_apply]
  ring
end Prod

lemma integral_transport {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] {m : Measure X}
    {m' : Measure X'} {φ : X → X'} (hφ : MeasurePreserving φ m m') {g : X' → ℝ}
    (hg : Measurable g) : ∫ x, g (φ x) ∂m = ∫ x', g x' ∂m' := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Jensen-type pointwise bound for differences of means. -/
lemma sq_integral_sub_le {u v : Ω → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hd : Integrable (fun a => (u a - v a) ^ 2) μ) (hu : Measurable u) (hv : Measurable v) :
    (∫ a, u a ∂μ - ∫ a, v a ∂μ) ^ 2 ≤ ∫ a, (u a - v a) ^ 2 ∂μ := by
  have hdL : MemLp (fun a => u a - v a) 2 μ :=
    (memLp_two_iff_integrable_sq (hu.sub hv).aestronglyMeasurable).2 hd
  by_cases hi : Integrable u μ
  · have hj : Integrable v μ := by
      refine (hi.sub (hdL.integrable one_le_two)).congr ?_
      filter_upwards with a; simp
    have := sq_integral_le hdL
    rwa [integral_sub hi hj] at this
  · have hj : ¬ Integrable v μ := fun hj => hi (by
      refine ((hdL.integrable one_le_two).add hj).congr ?_
      filter_upwards with a; simp)
    rw [integral_undef hi, integral_undef hj]
    simpa using integral_nonneg fun a => sq_nonneg (u a - v a)

section Fin
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}

/-- `S i f = ∫∫ (f x - f (x with coordinate i replaced by b))² d(P ⊗ μ)`. -/
noncomputable def S (i : Fin n) (f : (Fin n → Ω) → ℝ) : ℝ :=
  ∫ q, (f q.1 - f (update q.1 i q.2)) ^ 2 ∂((Measure.pi fun _ : Fin n => μ).prod μ)

omit [IsProbabilityMeasure μ] in
lemma S_nonneg (i : Fin n) (f : (Fin n → Ω) → ℝ) : 0 ≤ S μ i f :=
  integral_nonneg fun _ => sq_nonneg _

lemma integrable_S (i : Fin n) {f : (Fin n → Ω) → ℝ}
    (hL : MemLp f 2 (Measure.pi fun _ : Fin n => μ)) :
    Integrable (fun q : (Fin n → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2)
      ((Measure.pi fun _ : Fin n => μ).prod μ) := by
  have h1 : MemLp (fun q : (Fin n → Ω) × Ω => f q.1) 2
      ((Measure.pi fun _ : Fin n => μ).prod μ) := hL.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun q : (Fin n → Ω) × Ω => f (update q.1 i q.2)) 2
      ((Measure.pi fun _ : Fin n => μ).prod μ) := hL.comp_measurePreserving (mp_upd μ i)
  exact (h1.sub h2).integrable_sq

lemma S_eq_resample (i : Fin n) {f : (Fin n → Ω) → ℝ} (hf : Measurable f) :
    ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2
      ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) = S μ i f := by
  have hg : Measurable (fun q : (Fin n → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_upd i))).pow_const 2
  exact integral_transport (g := fun q : (Fin n → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2)
    (mp_resample μ i) hg

end Fin

section Step
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}

lemma measurable_cons :
    Measurable (fun q : Ω × (Fin n → Ω) => (Fin.cons q.1 q.2 : Fin (n + 1) → Ω)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply k).comp measurable_snd

lemma mp_cons :
    MeasurePreserving (fun q : Ω × (Fin n → Ω) => (Fin.cons q.1 q.2 : Fin (n + 1) → Ω))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n + 1) => μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  convert h using 1
  ext q
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- ((a,y),b) ↦ (cons a y, b) -/
lemma mp_cons2 :
    MeasurePreserving
      (fun r : (Ω × (Fin n → Ω)) × Ω => ((Fin.cons r.1.1 r.1.2 : Fin (n + 1) → Ω), r.2))
      ((μ.prod (Measure.pi fun _ : Fin n => μ)).prod μ)
      ((Measure.pi fun _ : Fin (n + 1) => μ).prod μ) :=
  (mp_cons μ).prod (MeasurePreserving.id μ)

/-- (a,(y,b)) ↦ (cons a y, b) -/
lemma mp_cons3 :
    MeasurePreserving
      (fun r : Ω × ((Fin n → Ω) × Ω) => ((Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω), r.2.2))
      (μ.prod ((Measure.pi fun _ : Fin n => μ).prod μ))
      ((Measure.pi fun _ : Fin (n + 1) => μ).prod μ) :=
  (mp_cons2 μ).comp (measurePreserving_prodAssoc μ _ μ).symm


lemma S_zero_eq {f : (Fin (n + 1) → Ω) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) => μ)) :
    S μ 0 f = ∫ q, ∫ b, (f (Fin.cons q.1 q.2) - f (Fin.cons b q.2)) ^ 2 ∂μ
      ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  have hg : Measurable (fun q : (Fin (n + 1) → Ω) × Ω =>
      (f q.1 - f (update q.1 0 q.2)) ^ 2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_upd 0))).pow_const 2
  have h1 := integral_transport (mp_cons2 μ) hg
  have hint := integrable_of_mp (mp_cons2 μ) (integrable_S μ 0 hL)
  unfold S
  rw [← h1, integral_prod _ hint]
  simp only [Fin.update_cons_zero]

lemma S_succ_ge {f : (Fin (n + 1) → Ω) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) => μ)) (j : Fin n) :
    S μ j (Amean μ (fun q : Ω × (Fin n → Ω) => f (Fin.cons q.1 q.2))) ≤ S μ j.succ f := by
  set ν := Measure.pi fun _ : Fin n => μ with hν
  set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
  have hFm : Measurable F := hf.comp measurable_cons
  have hFL : MemLp F 2 (μ.prod ν) := hL.comp_measurePreserving (mp_cons μ)
  set H : Ω × ((Fin n → Ω) × Ω) → ℝ :=
    fun r => (F (r.1, r.2.1) - F (r.1, update r.2.1 j r.2.2)) ^ 2 with hH
  have hg : Measurable (fun q : (Fin (n + 1) → Ω) × Ω =>
      (f q.1 - f (update q.1 j.succ q.2)) ^ 2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_upd j.succ))).pow_const 2
  have h1 := integral_transport (mp_cons3 μ) hg
  have hHeq : (fun r : Ω × ((Fin n → Ω) × Ω) =>
      (f (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) -
        f (update (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) j.succ r.2.2)) ^ 2) = H := by
    funext r
    simp only [hH, hFdef, Fin.cons_update]
  have hHint : Integrable H (μ.prod (ν.prod μ)) := by
    have := integrable_of_mp (mp_cons3 μ) (integrable_S μ j.succ hL)
    rwa [show (fun r : Ω × ((Fin n → Ω) × Ω) =>
      (f (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) -
        f (update (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) j.succ r.2.2)) ^ 2) = H from hHeq] at this
  have hS : S μ j.succ f = ∫ r, H r ∂(μ.prod (ν.prod μ)) := by
    unfold S
    rw [← h1]
    exact congrArg _ hHeq
  rw [hS, integral_prod_symm _ hHint]
  unfold S
  refine integral_mono_ae (integrable_S μ j (Amean_memLp hFm hFL)) hHint.integral_prod_right ?_
  filter_upwards [hHint.prod_left_ae] with r hr
  exact sq_integral_sub_le μ (u := fun a => F (a, r.1))
    (v := fun a => F (a, update r.1 j r.2)) hr (hFm.comp measurable_prodMk_right)
    (hFm.comp measurable_prodMk_right)


/-- Efron-Stein by induction, in the `S`-form. -/
theorem es_main (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : (Fin n → Ω) → ℝ), Measurable f →
      MemLp f 2 (Measure.pi fun _ : Fin n => μ) →
      variance f (Measure.pi fun _ : Fin n => μ) ≤ (1 / 2) * ∑ i : Fin n, S μ i f := by
  intro n
  induction n with
  | zero =>
    intro f hf hL
    rw [variance_eq_sub hL, Measure.pi_of_empty]
    simp
  | succ n ih =>
    intro f hf hL
    set ν := Measure.pi fun _ : Fin n => μ with hν
    set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
    have hFm : Measurable F := hf.comp measurable_cons
    have hFL : MemLp F 2 (μ.prod ν) := hL.comp_measurePreserving (mp_cons μ)
    have hvar : variance f (Measure.pi fun _ : Fin (n + 1) => μ) = variance F (μ.prod ν) :=
      ((mp_cons μ).variance_fun_comp hf.aemeasurable).symm
    have hA := ih (Amean μ F) (Amean_meas hFm) (Amean_memLp hFm hFL)
    rw [hvar, variance_split hFm hFL, Fin.sum_univ_succ, ← S_zero_eq μ hf hL]
    have hsum : ∑ j : Fin n, S μ j (Amean μ F) ≤ ∑ j : Fin n, S μ j.succ f :=
      Finset.sum_le_sum fun j _ => S_succ_ge μ hf hL j
    nlinarith [hA, hsum]


/-- Efron-Stein in the independent-copy (resample) form. -/
theorem efronStein_aux (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi fun _ : Fin n => μ)) :
    variance f (Measure.pi fun _ : Fin n => μ)
      ≤ (1 / 2) * ∑ i : Fin n,
          ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2
            ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := by
  simp_rw [S_eq_resample μ _ hf]
  exact es_main μ n f hf hL

end Step
end BHHLean.ES
