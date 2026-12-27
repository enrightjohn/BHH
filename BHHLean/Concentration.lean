import Mathlib
import BHHLean.EfronSteinAux

/-!
# Concentration on finite product spaces (skeleton)

Mathlib already has Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`) and Azuma-Hoeffding
(`measure_sum_ge_le_of_hasCondSubgaussianMGF`); we do not restate them.  Missing, stated here:

* `BoundedDiff f c`: `c i`-bounded differences in coordinate `i`.
* `mcdiarmid_hasSubgaussianMGF`, `mcdiarmid_upper/lower/two_sided`: McDiarmid's inequality
  `P(f - E f ≥ t) ≤ exp(-2 t² / ∑ c_i²)` for `Measure.pi (fun _ => μ)`.
* `efronStein`: `Var f ≤ ½ ∑ᵢ E[(f x - f (x with coordinate i resampled from x'))²]`.
* `variance_le_sum_resample`: the weaker corollary `Var f ≤ ∑ᵢ E[Δᵢ²]`.
-/

open MeasureTheory ProbabilityTheory Real Function
open scoped NNReal

namespace BHHLean

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- `f : (Fin n → Ω) → ℝ` has `c i`-bounded differences: changing only coordinate `i` changes `f`
by at most `c i`. -/
def BoundedDiff (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → Ω) (a : Ω), |f x - f (update x i a)| ≤ c i

omit [MeasurableSpace Ω] in
lemma BoundedDiff.abs_sub_le {f : (Fin n → Ω) → ℝ} {c : Fin n → ℝ} (hc : BoundedDiff f c)
    (x y : Fin n → Ω) : |f x - f y| ≤ ∑ i, c i := by
  have key : ∀ s : Finset (Fin n), |f x - f (fun i => if i ∈ s then y i else x i)| ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : (fun i => if i ∈ insert j s then y i else x i)
          = update (fun i => if i ∈ s then y i else x i) j (y j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have h2 := hc j (fun i => if i ∈ s then y i else x i) (y j)
      rw [Finset.sum_insert hj, h1]
      have h3 : |f x - f (update (fun i => if i ∈ s then y i else x i) j (y j))| ≤
          |f x - f (fun i => if i ∈ s then y i else x i)| +
          |f (fun i => if i ∈ s then y i else x i) - f (update (fun i => if i ∈ s then y i else x i) j (y j))| := by
        have := abs_add_le (f x - f (fun i => if i ∈ s then y i else x i))
          (f (fun i => if i ∈ s then y i else x i) - f (update (fun i => if i ∈ s then y i else x i) j (y j)))
        simpa using this
      linarith
  have := key Finset.univ
  simpa using this

omit [MeasurableSpace Ω] in
lemma BoundedDiff.exists_bound {f : (Fin n → Ω) → ℝ} {c : Fin n → ℝ} (hc : BoundedDiff f c) :
    ∃ M, ∀ x, |f x| ≤ M := by
  rcases isEmpty_or_nonempty (Fin n → Ω) with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (h.false x).elim⟩
  · refine ⟨|f x₀| + ∑ i, c i, fun x => ?_⟩
    have := hc.abs_sub_le x x₀
    have h2 : |f x| ≤ |f x - f x₀| + |f x₀| := by
      have := abs_add_le (f x - f x₀) (f x₀); simpa using this
    linarith

lemma integral_pi_succ (μ : Measure Ω) [IsProbabilityMeasure μ] (h : (Fin (n+1) → Ω) → ℝ) :
    ∫ x, h x ∂(Measure.pi fun _ : Fin (n+1) => μ)
      = ∫ p, h (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have := hmp.integral_comp' (g := fun p => h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at this
  rw [this]
  congr 1
  funext p
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove]

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {h : α → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) : Integrable h ν :=
  Integrable.of_bound hh.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
    simpa using hM x)

lemma integrable_exp_of_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {h : α → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) (t k : ℝ) :
    Integrable (fun x => exp (t * (h x - k))) ν := by
  refine Integrable.of_bound (by fun_prop) (exp (|t| * (M + |k|))) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  apply exp_le_exp.2
  calc t * (h x - k) ≤ |t * (h x - k)| := le_abs_self _
    _ = |t| * |h x - k| := abs_mul _ _
    _ ≤ |t| * (M + |k|) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := abs_sub (h x) k
      linarith [hM x]

lemma measurable_cons : Measurable (fun p : Ω × (Fin n → Ω) => (Fin.cons p.1 p.2 : Fin (n+1) → Ω)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

lemma slice_bd {f : (Fin (n+1) → Ω) → ℝ} {c : Fin (n+1) → ℝ} (hc : BoundedDiff f c)
    (x' : Fin n → Ω) (a b : Ω) : |f (Fin.cons a x') - f (Fin.cons b x')| ≤ c 0 := by
  have := hc 0 (Fin.cons a x') b
  simpa [Fin.update_cons_zero] using this

lemma tail_bd {f : (Fin (n+1) → Ω) → ℝ} {c : Fin (n+1) → ℝ} (hc : BoundedDiff f c)
    (x' : Fin n → Ω) (a : Ω) (j : Fin n) (b : Ω) :
    |f (Fin.cons a x') - f (Fin.cons a (update x' j b))| ≤ c j.succ := by
  have := hc j.succ (Fin.cons a x') b
  rw [Fin.cons_update]
  exact this


/-- Hoeffding on one slice. -/
lemma slice_mgf (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    {c0 : ℝ≥0} (hb : ∀ a b, |h a - h b| ≤ c0) (t : ℝ) :
    ∫ a, exp (t * (h a - ∫ b, h b ∂μ)) ∂μ ≤ exp ((c0 / 2) ^ 2 * t ^ 2 / 2) := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a₀⟩ := hne
  have : Nonempty Ω := ⟨a₀⟩
  have hbdd : BddBelow (Set.range h) := ⟨h a₀ - c0, by
    rintro _ ⟨a, rfl⟩
    have := hb a₀ a
    rw [abs_le] at this; linarith [this.2]⟩
  set m := ⨅ a, h a with hm
  have hlow : ∀ a, m ≤ h a := fun a => ciInf_le hbdd a
  have hup : ∀ a, h a ≤ m + c0 := by
    intro a
    have : (h a - c0) ≤ m := le_ciInf fun b => by
      have := hb a b
      rw [abs_le] at this; linarith [this.2]
    linarith
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := h) (a := m) (b := m + c0)
    hh.aemeasurable (Filter.Eventually.of_forall fun a => ⟨hlow a, hup a⟩)
  have h1 := hsub.mgf_le t
  have h2 : ‖m + c0 - m‖₊ = c0 := by
    rw [show m + (c0:ℝ) - m = c0 by ring]; ext; simp
  rw [h2] at h1
  simpa [mgf] using h1

lemma exists_bound_g {f : (Fin (n+1) → Ω) → ℝ} {c : Fin (n+1) → ℝ} (hc : BoundedDiff f c) :
    ∃ M, ∀ x, |f x| ≤ M := hc.exists_bound


theorem mcdiarmid_mgf_aux (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ≥0), Measurable f →
      BoundedDiff f (fun i => (c i : ℝ)) → ∀ t : ℝ,
      ∫ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)))
          ∂(Measure.pi fun _ : Fin n => μ)
        ≤ exp ((∑ i, (c i : ℝ) ^ 2 / 4) * t ^ 2 / 2) := by
  intro n
  induction n with
  | zero =>
    intro f c hf hc t
    have hx : ∀ x, ∫ y, f y ∂(Measure.pi fun _ : Fin 0 => μ) = f x := by
      intro x
      have : f = fun _ => f x := funext fun y => by congr 1; exact Subsingleton.elim _ _
      rw [this]; simp
    have h1 : ∀ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi fun _ : Fin 0 => μ))) = 1 := fun x => by
      rw [hx x]; simp
    simp [h1]
  | succ n ih =>
    intro f c hf hc t
    set ν : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n => μ with hν
    set F : Ω × (Fin n → Ω) → ℝ := fun p => f (Fin.cons p.1 p.2) with hFdef
    have hF : Measurable F := hf.comp measurable_cons
    obtain ⟨M, hM⟩ := hc.exists_bound
    have hslice_meas : ∀ x' : Fin n → Ω, Measurable (fun a => f (Fin.cons a x' : Fin (n+1) → Ω)) :=
      fun x' => hf.comp (measurable_cons.comp (measurable_id.prodMk measurable_const))
    set g : (Fin n → Ω) → ℝ := fun x' => ∫ a, f (Fin.cons a x') ∂μ with hg
    have hgmeas : Measurable g :=
      (StronglyMeasurable.integral_prod_left (μ := μ) (f := fun a x' => f (Fin.cons a x'))
        hF.stronglyMeasurable).measurable
    have hgBD : BoundedDiff g (fun j => ((c j.succ : ℝ≥0) : ℝ)) := by
      intro j x' b
      have i1 : Integrable (fun a => f (Fin.cons a x' : Fin (n+1) → Ω)) μ :=
        integrable_of_bdd (hslice_meas x') (fun a => hM _)
      have i2 : Integrable (fun a => f (Fin.cons a (update x' j b) : Fin (n+1) → Ω)) μ :=
        integrable_of_bdd (hslice_meas _) (fun a => hM _)
      simp only [hg]
      rw [← integral_sub i1 i2]
      have := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun a => f (Fin.cons a x' : Fin (n+1) → Ω) - f (Fin.cons a (update x' j b)))
        (C := (c j.succ : ℝ)) (ae_of_all _ fun a => by
          simpa [Real.norm_eq_abs] using tail_bd hc x' a j b)
      simpa using this
    have hE : ∫ y, f y ∂(Measure.pi fun _ : Fin (n+1) => μ) = ∫ x', g x' ∂ν := by
      rw [integral_pi_succ]
      exact integral_prod_symm F (integrable_of_bdd hF (fun p => hM _))
    have hIH := ih g (fun j => c j.succ) hgmeas hgBD
    rw [hE]
    rw [integral_pi_succ μ (fun x => exp (t * (f x - ∫ x', g x' ∂ν)))]
    have hint : Integrable (fun p : Ω × (Fin n → Ω) => exp (t * (F p - ∫ x', g x' ∂ν)))
        (μ.prod ν) := integrable_exp_of_bdd hF (fun p => hM _) t _
    rw [integral_prod_symm _ hint]
    have hgM : ∃ M', ∀ x', |g x'| ≤ M' := hgBD.exists_bound
    obtain ⟨M', hM'⟩ := hgM
    calc ∫ x', ∫ a, exp (t * (F (a, x') - ∫ x', g x' ∂ν)) ∂μ ∂ν
        ≤ ∫ x', exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * exp (t * (g x' - ∫ x', g x' ∂ν)) ∂ν := by
          refine integral_mono hint.integral_prod_right ?_ (fun x' => ?_)
          · exact (integrable_exp_of_bdd hgmeas hM' t _).const_mul _
          · have e1 : ∫ a, exp (t * (F (a, x') - ∫ x', g x' ∂ν)) ∂μ
                = exp (t * (g x' - ∫ x', g x' ∂ν)) *
                  ∫ a, exp (t * (f (Fin.cons a x' : Fin (n+1) → Ω) - g x')) ∂μ := by
              rw [← integral_const_mul]
              congr 1; funext a
              rw [← exp_add]; simp only [hFdef]; congr 1; ring
            rw [e1, mul_comm]
            apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
            exact slice_mgf μ (hslice_meas x') (c0 := c 0)
              (fun a b => slice_bd hc x' a b) t
      _ = exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * ∫ x', exp (t * (g x' - ∫ x', g x' ∂ν)) ∂ν :=
          integral_const_mul _ _
      _ ≤ exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * exp ((∑ j : Fin n, (c j.succ : ℝ) ^ 2 / 4) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hIH t) (exp_nonneg _)
      _ = _ := by
          rw [← exp_add, Fin.sum_univ_succ]
          congr 1
          ring



/-- McDiarmid, sub-Gaussian form: `f - E f` is sub-Gaussian with variance proxy `∑ c_i² / 4`. -/
theorem mcdiarmid_hasSubgaussianMGF (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BoundedDiff f (fun i => (c i : ℝ))) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ))
      ((∑ i, c i ^ 2) / 4) (Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨M, hM⟩ := hc.exists_bound
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact integrable_exp_of_bdd hf hM t _
  · have := mcdiarmid_mgf_aux μ n f c hf hc t
    simp only [mgf]
    convert this using 2
    push_cast
    simp [Finset.sum_div]

/-- **McDiarmid's inequality** (upper tail). -/
theorem mcdiarmid_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BoundedDiff f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  have h := (mcdiarmid_hasSubgaussianMGF μ hf hc).measure_ge_le ht
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  rcases eq_or_ne (∑ i, (c i : ℝ) ^ 2) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp; ring

/-- **McDiarmid's inequality** (lower tail). -/
theorem mcdiarmid_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BoundedDiff f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ) - f x}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  have h := (mcdiarmid_hasSubgaussianMGF μ hf hc).neg.measure_ge_le ht
  have e : {x | t ≤ ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ) - f x} =
      {ω | t ≤ (-(fun x => f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ))) ω} := by
    ext x; simp
  rw [e]
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  rcases eq_or_ne (∑ i, (c i : ℝ) ^ 2) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp; ring

/-- **McDiarmid's inequality** (two-sided; factor 2). -/
theorem mcdiarmid_two_sided (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BoundedDiff f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)|}
      ≤ 2 * exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  have hu := mcdiarmid_upper μ hf hc ht
  have hl := mcdiarmid_lower μ hf hc ht
  have hsub : {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)|} ⊆
      {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)} ∪
      {x | t ≤ ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ) - f x} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right; linarith
    · left; linarith
  calc _ ≤ (Measure.pi fun _ : Fin n => μ).real
        ({x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)} ∪
        {x | t ≤ ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ) - f x}) :=
        measureReal_mono hsub
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- Resampling coordinate `i` of `x` using the value from an independent copy `x'`. -/
def resample (i : Fin n) (p : (Fin n → Ω) × (Fin n → Ω)) : Fin n → Ω :=
  update p.1 i (p.2 i)

/-- **Efron–Stein inequality**: `Var f ≤ ½ ∑ᵢ E[(f X - f X⁽ⁱ⁾)²]` where `X⁽ⁱ⁾` is `X` with
coordinate `i` replaced by an independent copy. -/
theorem efronStein (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f)
    (hL2 : MemLp f 2 (Measure.pi fun _ : Fin n => μ)) :
    variance f (Measure.pi fun _ : Fin n => μ)
      ≤ (1 / 2) * ∑ i : Fin n,
          ∫ p, (f p.1 - f (resample i p)) ^ 2
            ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := by
  exact BHHLean.ES.efronStein_aux μ hf hL2

/-- Corollary `Var f ≤ ∑ᵢ E[Δᵢ²]` with `Δᵢ = f X - f X⁽ⁱ⁾` (weaker than `efronStein` by a
factor 2; this is the form usually used for tour lengths). -/
theorem variance_le_sum_resample (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f)
    (hL2 : MemLp f 2 (Measure.pi fun _ : Fin n => μ)) :
    variance f (Measure.pi fun _ : Fin n => μ)
      ≤ ∑ i : Fin n,
          ∫ p, (f p.1 - f (resample i p)) ^ 2
            ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := by
  have h := efronStein μ hf hL2
  have hnn : 0 ≤ ∑ i : Fin n,
      ∫ p, (f p.1 - f (resample i p)) ^ 2
        ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  linarith

end BHHLean
