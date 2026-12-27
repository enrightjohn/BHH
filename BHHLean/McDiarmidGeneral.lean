/-
Copyright (c) 2026 Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TODO
-/
import Mathlib
import BHHLean.Concentration

/-!
# McDiarmid's inequality and Efron-Stein for independent coordinates

Let `μ : ι → Measure Ω` be a family of probability measures and `P = Measure.pi μ` the law of
independent coordinates `X i ∼ μ i`.  For `f : (ι → Ω) → ℝ` with `c`-bounded differences
(changing coordinate `i` alone changes `f` by at most `c i`) we prove:

* `mcdiarmid_pi_hasSubgaussianMGF`: `f - E f` is sub-Gaussian with variance proxy `∑ c i ^ 2 / 4`;
* `mcdiarmid_pi_upper`, `mcdiarmid_pi_lower`, `mcdiarmid_pi_two_sided`: the tail bounds
  `P (f - E f ≥ t) ≤ exp (-2 t² / ∑ c i²)` (and the lower and two-sided versions);
* `variance_pi_le_of_boundedDiff`: `Var f ≤ ∑ c i ^ 2 / 4`;
* `efronStein_pi`: `Var f ≤ ½ ∑ i, E (f X - f X⁽ⁱ⁾)²`, where `X⁽ⁱ⁾` resamples coordinate `i`.

The statements for `ι = Fin n` use `BHHLean.BoundedDiff`; the `_fintype` variants hold for an
arbitrary finite index type and use `BoundedDiffOn`.  Efron-Stein is stated for `Fin n` only.

## References

* [C. McDiarmid, *On the method of bounded differences*, 1989][mcdiarmid1989]
* [S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, Thm. 6.2 (bounded differences)
  and Thm. 3.1 (Efron-Stein)][boucheron2013]
-/

open MeasureTheory ProbabilityTheory Real Function
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

section Peel

/-- Splitting off the first coordinate is measure preserving for a product measure. -/
lemma measurePreserving_cons_pi (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun q : Ω × (Fin n → Ω) => (Fin.cons q.1 q.2 : Fin (n + 1) → Ω))
      ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  have e : (fun j : Fin n => μ j.succ) = fun j => μ (Fin.succAbove 0 j) := by
    funext j; simp
  rw [e]
  convert h using 1
  ext q
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Integral over `Measure.pi μ` on `Fin (n + 1) → Ω` as an iterated integral over the first
coordinate and the rest. -/
lemma integral_pi_succ' (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (h : (Fin (n + 1) → Ω) → ℝ) :
    ∫ x, h x ∂(Measure.pi μ)
      = ∫ p, h (Fin.cons p.1 p.2) ∂((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
  have hmp := measurePreserving_piFinSuccAbove μ 0
  have := hmp.integral_comp'
    (g := fun p => h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at this
  rw [this]
  congr 1
  funext p
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove]

omit [MeasurableSpace Ω] in
/-- An oscillation bound `|h a - h b| ≤ c0` confines `h` to an interval of length `c0`. -/
lemma exists_Icc_of_osc {h : Ω → ℝ} [Nonempty Ω] {c0 : ℝ} (hb : ∀ a b, |h a - h b| ≤ c0) :
    ∃ m, ∀ a, h a ∈ Set.Icc m (m + c0) := by
  obtain ⟨a₀⟩ := ‹Nonempty Ω›
  have hbdd : BddBelow (Set.range h) := ⟨h a₀ - c0, by
    rintro _ ⟨a, rfl⟩
    have := hb a₀ a
    rw [abs_le] at this; linarith [this.2]⟩
  refine ⟨⨅ a, h a, fun a => ⟨ciInf_le hbdd a, ?_⟩⟩
  have : (h a - c0) ≤ ⨅ a, h a := le_ciInf fun b => by
    have := hb a b
    rw [abs_le] at this; linarith [this.2]
  linarith

end Peel

/-- Core induction for McDiarmid with independent, non-identical marginals. -/
theorem mcdiarmid_pi_mgf_aux :
    ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ≥0), Measurable f →
      BHHLean.BoundedDiff f (fun i => (c i : ℝ)) → ∀ t : ℝ,
      ∫ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))) ∂(Measure.pi μ)
        ≤ exp ((∑ i, (c i : ℝ) ^ 2 / 4) * t ^ 2 / 2) := by
  intro n
  induction n with
  | zero =>
    intro μ _ f c hf hc t
    have hx : ∀ x, ∫ y, f y ∂(Measure.pi μ) = f x := by
      intro x
      have : f = fun _ => f x := funext fun y => by congr 1; exact Subsingleton.elim _ _
      rw [this]; simp
    have h1 : ∀ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))) = 1 := fun x => by
      rw [hx x]; simp
    simp [h1]
  | succ n ih =>
    intro μ _ f c hf hc t
    set ν : Measure (Fin n → Ω) := Measure.pi fun j : Fin n => μ j.succ with hν
    have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
    set F : Ω × (Fin n → Ω) → ℝ := fun p => f (Fin.cons p.1 p.2) with hFdef
    have hF : Measurable F := hf.comp BHHLean.measurable_cons
    obtain ⟨M, hM⟩ := hc.exists_bound
    have hslice_meas : ∀ x' : Fin n → Ω, Measurable (fun a => f (Fin.cons a x' : Fin (n+1) → Ω)) :=
      fun x' => hf.comp (BHHLean.measurable_cons.comp (measurable_id.prodMk measurable_const))
    set g : (Fin n → Ω) → ℝ := fun x' => ∫ a, f (Fin.cons a x') ∂(μ 0) with hg
    have hgmeas : Measurable g :=
      (StronglyMeasurable.integral_prod_left (μ := μ 0) (f := fun a x' => f (Fin.cons a x'))
        hF.stronglyMeasurable).measurable
    have hgBD : BHHLean.BoundedDiff g (fun j => ((c j.succ : ℝ≥0) : ℝ)) := by
      intro j x' b
      have i1 : Integrable (fun a => f (Fin.cons a x' : Fin (n+1) → Ω)) (μ 0) :=
        BHHLean.integrable_of_bdd (hslice_meas x') (fun a => hM _)
      have i2 : Integrable (fun a => f (Fin.cons a (update x' j b) : Fin (n+1) → Ω)) (μ 0) :=
        BHHLean.integrable_of_bdd (hslice_meas _) (fun a => hM _)
      simp only [hg]
      rw [← integral_sub i1 i2]
      have := norm_integral_le_of_norm_le_const (μ := μ 0)
        (f := fun a => f (Fin.cons a x' : Fin (n+1) → Ω) - f (Fin.cons a (update x' j b)))
        (C := (c j.succ : ℝ)) (ae_of_all _ fun a => by
          simpa [Real.norm_eq_abs] using BHHLean.tail_bd hc x' a j b)
      simpa using this
    have hE : ∫ y, f y ∂(Measure.pi μ) = ∫ x', g x' ∂ν := by
      rw [integral_pi_succ']
      exact integral_prod_symm F (BHHLean.integrable_of_bdd hF (fun p => hM _))
    have hIH := ih (fun j => μ j.succ) g (fun j => c j.succ) hgmeas hgBD
    rw [hE]
    rw [integral_pi_succ' μ (fun x => exp (t * (f x - ∫ x', g x' ∂ν)))]
    have hint : Integrable (fun p : Ω × (Fin n → Ω) => exp (t * (F p - ∫ x', g x' ∂ν)))
        ((μ 0).prod ν) := BHHLean.integrable_exp_of_bdd hF (fun p => hM _) t _
    rw [integral_prod_symm _ hint]
    have hgM : ∃ M', ∀ x', |g x'| ≤ M' := hgBD.exists_bound
    obtain ⟨M', hM'⟩ := hgM
    calc ∫ x', ∫ a, exp (t * (F (a, x') - ∫ x', g x' ∂ν)) ∂(μ 0) ∂ν
        ≤ ∫ x', exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * exp (t * (g x' - ∫ x', g x' ∂ν)) ∂ν := by
          refine integral_mono hint.integral_prod_right ?_ (fun x' => ?_)
          · exact (BHHLean.integrable_exp_of_bdd hgmeas hM' t _).const_mul _
          · have e1 : ∫ a, exp (t * (F (a, x') - ∫ x', g x' ∂ν)) ∂(μ 0)
                = exp (t * (g x' - ∫ x', g x' ∂ν)) *
                  ∫ a, exp (t * (f (Fin.cons a x' : Fin (n+1) → Ω) - g x')) ∂(μ 0) := by
              rw [← integral_const_mul]
              congr 1; funext a
              rw [← exp_add]; simp only [hFdef]; congr 1; ring
            rw [e1, mul_comm]
            apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
            exact BHHLean.slice_mgf (μ 0) (hslice_meas x') (c0 := c 0)
              (fun a b => BHHLean.slice_bd hc x' a b) t
      _ = exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) * ∫ x', exp (t * (g x' - ∫ x', g x' ∂ν)) ∂ν :=
          integral_const_mul _ _
      _ ≤ exp ((c 0 / 2) ^ 2 * t ^ 2 / 2) *
            exp ((∑ j : Fin n, (c j.succ : ℝ) ^ 2 / 4) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hIH t) (exp_nonneg _)
      _ = _ := by
          rw [← exp_add, Fin.sum_univ_succ]
          congr 1
          ring

/-- **McDiarmid's inequality, sub-Gaussian form**, for independent (not necessarily identically
distributed) coordinates: `f - E f` is sub-Gaussian with variance proxy `∑ c_i² / 4`. -/
theorem mcdiarmid_pi_hasSubgaussianMGF (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BHHLean.BoundedDiff f (fun i => (c i : ℝ))) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(Measure.pi μ)) ((∑ i, c i ^ 2) / 4)
      (Measure.pi μ) := by
  obtain ⟨M, hM⟩ := hc.exists_bound
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact BHHLean.integrable_exp_of_bdd hf hM t _
  · have := mcdiarmid_pi_mgf_aux n μ f c hf hc t
    simp only [mgf]
    convert this using 2
    push_cast
    simp [Finset.sum_div]

section Tails

variable {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → ℝ} {s : ℝ≥0}

private lemma neg_sq_div_subgaussian (s : ℝ≥0) (t : ℝ) :
    -t ^ 2 / (2 * ((s / 4 : ℝ≥0) : ℝ)) = -2 * t ^ 2 / s := by
  rcases eq_or_ne s 0 with rfl | h
  · simp
  · have : (s : ℝ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp
    ring

private lemma upper_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (h : HasSubgaussianMGF X (s / 4) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ X x} ≤ exp (-2 * t ^ 2 / s) :=
  (neg_sq_div_subgaussian s t ▸ h.measure_ge_le ht :)

private lemma lower_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (h : HasSubgaussianMGF X (s / 4) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ -X x} ≤ exp (-2 * t ^ 2 / s) :=
  upper_of_hasSubgaussianMGF (X := -X) h.neg ht

private lemma abs_tail_le [IsProbabilityMeasure P]
    (h : HasSubgaussianMGF X (s / 4) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ |X x|} ≤ 2 * exp (-2 * t ^ 2 / s) := by
  have hu := upper_of_hasSubgaussianMGF h ht
  have hl := lower_of_hasSubgaussianMGF h ht
  calc P.real {x | t ≤ |X x|}
      ≤ P.real ({x | t ≤ X x} ∪ {x | t ≤ -X x}) := by
        refine measureReal_mono fun x hx => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        rcases le_abs'.1 hx with h | h
        · right; linarith
        · left; exact h
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end Tails

/-- **McDiarmid's inequality** (upper tail) for independent coordinates. -/
theorem mcdiarmid_pi_upper (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BHHLean.BoundedDiff f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂(Measure.pi μ)}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using upper_of_hasSubgaussianMGF (mcdiarmid_pi_hasSubgaussianMGF μ hf hc) ht

/-- **McDiarmid's inequality** (lower tail) for independent coordinates. -/
theorem mcdiarmid_pi_lower (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BHHLean.BoundedDiff f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ ∫ y, f y ∂(Measure.pi μ) - f x}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using lower_of_hasSubgaussianMGF (mcdiarmid_pi_hasSubgaussianMGF μ hf hc) ht

/-- **McDiarmid's inequality** (two-sided, factor 2) for independent coordinates. -/
theorem mcdiarmid_pi_two_sided (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BHHLean.BoundedDiff f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi μ)|}
      ≤ 2 * exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using abs_tail_le (mcdiarmid_pi_hasSubgaussianMGF μ hf hc) ht

/-! ### Variance bound -/

/-- Variance of a function with `c`-bounded differences, by induction on the number of
coordinates (law of total variance plus Popoviciu on the first slice). -/
theorem variance_pi_le_aux :
    ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ≥0), Measurable f →
      BHHLean.BoundedDiff f (fun i => (c i : ℝ)) →
      variance f (Measure.pi μ) ≤ ∑ i, (c i : ℝ) ^ 2 / 4 := by
  intro n
  induction n with
  | zero =>
    intro μ _ f c hf hc
    have hx : ∀ x, ∫ y, f y ∂(Measure.pi μ) = f x := by
      intro x
      have : f = fun _ => f x := funext fun y => by congr 1; exact Subsingleton.elim _ _
      rw [this]; simp
    have : variance f (Measure.pi μ) = 0 := by
      obtain ⟨M, hM⟩ := hc.exists_bound
      have hL : MemLp f 2 (Measure.pi μ) :=
        memLp_of_bounded (a := -M) (b := M) (Filter.Eventually.of_forall fun x => by
          rw [Set.mem_Icc]; exact abs_le.1 (hM x)) hf.aestronglyMeasurable 2
      rw [variance_eq_sub hL]
      have e1 : ∫ y, f y ∂(Measure.pi μ) = f (fun i => i.elim0) := hx _
      have e2 : ∫ y, (f ^ 2) y ∂(Measure.pi μ) = f (fun i => i.elim0) ^ 2 := by
        have : (f ^ 2) = fun _ => f (fun i => i.elim0) ^ 2 :=
          funext fun y => by simp [Pi.pow_apply, show y = (fun i => i.elim0) from
            Subsingleton.elim _ _]
        rw [this]; simp
      rw [e1, e2]; ring
    simp [this]
  | succ n ih =>
    intro μ _ f c hf hc
    set ν : Measure (Fin n → Ω) := Measure.pi fun j : Fin n => μ j.succ with hν
    have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
    set F : Ω × (Fin n → Ω) → ℝ := fun p => f (Fin.cons p.1 p.2) with hFdef
    have hF : Measurable F := hf.comp BHHLean.measurable_cons
    obtain ⟨M, hM⟩ := hc.exists_bound
    have hFL : MemLp F 2 ((μ 0).prod ν) :=
      memLp_of_bounded (a := -M) (b := M) (Filter.Eventually.of_forall fun x => by
        rw [Set.mem_Icc]; exact abs_le.1 (hM _)) hF.aestronglyMeasurable 2
    have hvar : variance f (Measure.pi μ) = variance F ((μ 0).prod ν) :=
      ((measurePreserving_cons_pi μ).variance_fun_comp hf.aemeasurable).symm
    have hslice_meas : ∀ x' : Fin n → Ω, Measurable (fun a => f (Fin.cons a x' : Fin (n+1) → Ω)) :=
      fun x' => hf.comp (BHHLean.measurable_cons.comp (measurable_id.prodMk measurable_const))
    have hgmeas : Measurable (BHHLean.ES.Amean (μ 0) F) := BHHLean.ES.Amean_meas hF
    have hgBD : BHHLean.BoundedDiff (BHHLean.ES.Amean (μ 0) F)
        (fun j => ((c j.succ : ℝ≥0) : ℝ)) := by
      intro j x' b
      have i1 : Integrable (fun a => f (Fin.cons a x' : Fin (n+1) → Ω)) (μ 0) :=
        BHHLean.integrable_of_bdd (hslice_meas x') (fun a => hM _)
      have i2 : Integrable (fun a => f (Fin.cons a (update x' j b) : Fin (n+1) → Ω)) (μ 0) :=
        BHHLean.integrable_of_bdd (hslice_meas _) (fun a => hM _)
      simp only [BHHLean.ES.Amean, hFdef]
      rw [← integral_sub i1 i2]
      have := norm_integral_le_of_norm_le_const (μ := μ 0)
        (f := fun a => f (Fin.cons a x' : Fin (n+1) → Ω) - f (Fin.cons a (update x' j b)))
        (C := (c j.succ : ℝ)) (ae_of_all _ fun a => by
          simpa [Real.norm_eq_abs] using BHHLean.tail_bd hc x' a j b)
      simpa using this
    have hIH := ih (fun j => μ j.succ) (BHHLean.ES.Amean (μ 0) F) (fun j => c j.succ) hgmeas hgBD
    -- total variance: Var F = Var A + ∫ Var(slice)
    have hAL : MemLp (BHHLean.ES.Amean (μ 0) F) 2 ν := BHHLean.ES.Amean_memLp hF hFL
    have hslice : ∀ y, variance (fun a => F (a, y)) (μ 0) ≤ (c 0 / 2) ^ 2 := by
      intro y
      have : Nonempty Ω := nonempty_of_isProbabilityMeasure (μ 0)
      obtain ⟨m, hm⟩ := exists_Icc_of_osc (c0 := (c 0 : ℝ))
        (h := fun a => F (a, y)) (fun a b => BHHLean.slice_bd hc y a b)
      have := variance_le_sq_of_bounded (μ := μ 0) (X := fun a => F (a, y)) (a := m)
        (b := m + c 0) (Filter.Eventually.of_forall hm)
        (hF.comp measurable_prodMk_right).aemeasurable
      simpa using this
    have hVar : variance F ((μ 0).prod ν)
        = variance (BHHLean.ES.Amean (μ 0) F) ν
          + ∫ y, variance (fun a => F (a, y)) (μ 0) ∂ν := by
      have hB := BHHLean.ES.Bmom_integrable hFL
      have hsl : ∀ᵐ y ∂ν, variance (fun a => F (a, y)) (μ 0)
          = BHHLean.ES.Bmom (μ 0) F y - BHHLean.ES.Amean (μ 0) F y ^ 2 := by
        filter_upwards [BHHLean.ES.sec_memLp hF hFL] with y hy
        rw [variance_eq_sub hy]; rfl
      have hA2 : Integrable (fun y => BHHLean.ES.Amean (μ 0) F y ^ 2) ν := hAL.integrable_sq
      rw [integral_congr_ae hsl, integral_sub hB hA2, variance_eq_sub hFL, variance_eq_sub hAL,
        BHHLean.ES.integral_Amean hFL, ← BHHLean.ES.integral_sq_eq hFL]
      simp only [Pi.pow_apply]
      ring
    have hInt : ∫ y, variance (fun a => F (a, y)) (μ 0) ∂ν ≤ (c 0 / 2) ^ 2 := by
      calc _ ≤ ∫ _, (c 0 / 2 : ℝ) ^ 2 ∂ν := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun y => variance_nonneg _ _)
              (integrable_const _) (Filter.Eventually.of_forall hslice)
        _ = _ := by simp
    rw [hvar, hVar, Fin.sum_univ_succ]
    have : ((c 0 : ℝ) / 2) ^ 2 = (c 0 : ℝ) ^ 2 / 4 := by ring
    linarith [hIH, hInt]

/-- **Variance bound under bounded differences** (independent coordinates):
`Var f ≤ (∑ c_i²) / 4`. -/
theorem variance_pi_le_of_boundedDiff (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : BHHLean.BoundedDiff f (fun i => (c i : ℝ))) :
    variance f (Measure.pi μ) ≤ (∑ i, (c i : ℝ) ^ 2) / 4 := by
  have := variance_pi_le_aux n μ f c hf hc
  simpa [Finset.sum_div] using this

/-! ### Efron-Stein for independent, non-identical coordinates -/

namespace EfronSteinPi

open BHHLean.ES (Amean Amean_meas Amean_memLp variance_split integral_transport integrable_of_mp
  sq_integral_sub_le measurable_upd)

/-- `S μ i f = ∫∫ (f x - f (x with coordinate i replaced by b))² d(P ⊗ μ i)`. -/
noncomputable def S (μ : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) : ℝ :=
  ∫ q, (f q.1 - f (update q.1 i q.2)) ^ 2 ∂((Measure.pi μ).prod (μ i))

/-- Replacing coordinate `i` by an independent `μ i`-sample preserves the product measure. -/
lemma mp_upd (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    MeasurePreserving (fun q : (Fin n → Ω) × Ω => update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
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
    ← Finset.mul_prod_erase _ (fun j => μ j (s j)) (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, μ j (update s i Set.univ j)
      = ∏ j ∈ Finset.univ.erase i, μ j (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; simp [mul_comm]

/-- Projecting a pair of independent samples to `(x, y i)` has law `P ⊗ μ i`. -/
lemma mp_resample (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → Ω) × (Fin n → Ω) => (p.1, p.2 i))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (μ i)) :=
  (MeasurePreserving.id _).prod (measurePreserving_eval μ i)

/-- The integrand defining `S` is integrable for `f ∈ L²`. -/
lemma integrable_S (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → Ω) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) :
    Integrable (fun q : (Fin n → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) := by
  have h1 : MemLp (fun q : (Fin n → Ω) × Ω => f q.1) 2 ((Measure.pi μ).prod (μ i)) :=
    hL.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun q : (Fin n → Ω) × Ω => f (update q.1 i q.2)) 2
      ((Measure.pi μ).prod (μ i)) := hL.comp_measurePreserving (mp_upd μ i)
  exact (h1.sub h2).integrable_sq

/-- `S` as an integral over two independent copies of the whole vector. -/
lemma S_eq_resample (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) :
    ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ))
      = S μ i f := by
  have hg : Measurable (fun q : (Fin n → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_upd i))).pow_const 2
  exact integral_transport (g := fun q : (Fin n → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2)
    (mp_resample μ i) hg

/-- `Fin.cons` on the first factor, as a measure-preserving map (pair version). -/
lemma mp_cons2 (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Measure Ω) [IsProbabilityMeasure m] :
    MeasurePreserving
      (fun r : (Ω × (Fin n → Ω)) × Ω => ((Fin.cons r.1.1 r.1.2 : Fin (n + 1) → Ω), r.2))
      (((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).prod m)
      ((Measure.pi μ).prod m) :=
  (measurePreserving_cons_pi μ).prod (MeasurePreserving.id m)

/-- `Fin.cons` on the first factor, as a measure-preserving map (triple version). -/
lemma mp_cons3 (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Measure Ω) [IsProbabilityMeasure m] :
    MeasurePreserving
      (fun r : Ω × ((Fin n → Ω) × Ω) => ((Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω), r.2.2))
      ((μ 0).prod ((Measure.pi fun j : Fin n => μ j.succ).prod m))
      ((Measure.pi μ).prod m) :=
  (mp_cons2 μ m).comp (measurePreserving_prodAssoc (μ 0) _ m).symm

/-- The `S`-term of the first coordinate, as an iterated integral. -/
lemma S_zero_eq (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n + 1) → Ω) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    S μ 0 f = ∫ q, ∫ b, (f (Fin.cons q.1 q.2) - f (Fin.cons b q.2)) ^ 2 ∂(μ 0)
      ∂((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
  have hg : Measurable (fun q : (Fin (n + 1) → Ω) × Ω =>
      (f q.1 - f (update q.1 0 q.2)) ^ 2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_upd 0))).pow_const 2
  have h1 := integral_transport (mp_cons2 μ (μ 0)) hg
  have hint := integrable_of_mp (mp_cons2 μ (μ 0)) (integrable_S μ 0 hL)
  unfold S
  rw [← h1, integral_prod _ hint]
  simp only [Fin.update_cons_zero]

/-- Conditioning on the first coordinate does not increase the `S`-terms of the others
(Jensen). -/
lemma S_succ_ge (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n + 1) → Ω) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ))
    (j : Fin n) :
    S (fun k : Fin n => μ k.succ) j
        (Amean (μ 0) (fun q : Ω × (Fin n → Ω) => f (Fin.cons q.1 q.2))) ≤ S μ j.succ f := by
  set ν : Measure (Fin n → Ω) := Measure.pi fun k : Fin n => μ k.succ with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
  have hFm : Measurable F := hf.comp BHHLean.measurable_cons
  have hFL : MemLp F 2 ((μ 0).prod ν) := hL.comp_measurePreserving (measurePreserving_cons_pi μ)
  set H : Ω × ((Fin n → Ω) × Ω) → ℝ :=
    fun r => (F (r.1, r.2.1) - F (r.1, update r.2.1 j r.2.2)) ^ 2 with hH
  have hg : Measurable (fun q : (Fin (n + 1) → Ω) × Ω =>
      (f q.1 - f (update q.1 j.succ q.2)) ^ 2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_upd j.succ))).pow_const 2
  have h1 := integral_transport (mp_cons3 μ (μ j.succ)) hg
  have hHeq : (fun r : Ω × ((Fin n → Ω) × Ω) =>
      (f (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) -
        f (update (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) j.succ r.2.2)) ^ 2) = H := by
    funext r
    simp only [hH, hFdef, Fin.cons_update]
  have hHint : Integrable H ((μ 0).prod (ν.prod (μ j.succ))) := by
    have := integrable_of_mp (mp_cons3 μ (μ j.succ)) (integrable_S μ j.succ hL)
    rwa [show (fun r : Ω × ((Fin n → Ω) × Ω) =>
      (f (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) -
        f (update (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) j.succ r.2.2)) ^ 2) = H from hHeq] at this
  have hS : S μ j.succ f = ∫ r, H r ∂((μ 0).prod (ν.prod (μ j.succ))) := by
    unfold S
    rw [← h1]
    exact congrArg _ hHeq
  rw [hS, integral_prod_symm _ hHint]
  unfold S
  refine integral_mono_ae (integrable_S (fun k : Fin n => μ k.succ) j (Amean_memLp hFm hFL))
    hHint.integral_prod_right ?_
  filter_upwards [hHint.prod_left_ae] with r hr
  exact sq_integral_sub_le (μ 0) (u := fun a => F (a, r.1))
    (v := fun a => F (a, update r.1 j r.2)) hr (hFm.comp measurable_prodMk_right)
    (hFm.comp measurable_prodMk_right)

/-- Efron-Stein by induction on `n`, in the `S`-form. -/
theorem es_main :
    ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin n → Ω) → ℝ), Measurable f → MemLp f 2 (Measure.pi μ) →
      variance f (Measure.pi μ) ≤ (1 / 2) * ∑ i : Fin n, S μ i f := by
  intro n
  induction n with
  | zero =>
    intro μ _ f hf hL
    rw [variance_eq_sub hL, Measure.pi_of_empty]
    simp
  | succ n ih =>
    intro μ _ f hf hL
    set ν : Measure (Fin n → Ω) := Measure.pi fun k : Fin n => μ k.succ with hν
    have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
    set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
    have hFm : Measurable F := hf.comp BHHLean.measurable_cons
    have hFL : MemLp F 2 ((μ 0).prod ν) := hL.comp_measurePreserving (measurePreserving_cons_pi μ)
    have hvar : variance f (Measure.pi μ) = variance F ((μ 0).prod ν) :=
      ((measurePreserving_cons_pi μ).variance_fun_comp hf.aemeasurable).symm
    have hA := ih (fun k : Fin n => μ k.succ) (Amean (μ 0) F) (Amean_meas hFm)
      (Amean_memLp hFm hFL)
    rw [hvar, variance_split hFm hFL, Fin.sum_univ_succ, ← S_zero_eq μ hf hL]
    have hsum : ∑ j : Fin n, S (fun k : Fin n => μ k.succ) j (Amean (μ 0) F)
        ≤ ∑ j : Fin n, S μ j.succ f :=
      Finset.sum_le_sum fun j _ => S_succ_ge μ hf hL j
    nlinarith [hA, hsum]

end EfronSteinPi

/-- **Efron-Stein inequality** for independent (not necessarily identically distributed)
coordinates: `Var f ≤ ½ ∑ᵢ E[(f X - f X⁽ⁱ⁾)²]`, where `X⁽ⁱ⁾` is `X` with coordinate `i` replaced
by the `i`-th coordinate of an independent copy. -/
theorem efronStein_pi (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) (hL2 : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ)
      ≤ (1 / 2) * ∑ i : Fin n,
          ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  simp_rw [EfronSteinPi.S_eq_resample μ _ hf]
  exact EfronSteinPi.es_main n μ f hf hL2

/-- Corollary `Var f ≤ ∑ᵢ E[(f X - f X⁽ⁱ⁾)²]` (weaker than `efronStein_pi` by a factor 2). -/
theorem variance_pi_le_sum_resample (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) (hL2 : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ)
      ≤ ∑ i : Fin n,
          ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  have h := efronStein_pi μ hf hL2
  have hnn : 0 ≤ ∑ i : Fin n,
      ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ### General finite index type -/

section Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f : (ι → Ω) → ℝ` has `c i`-bounded differences: changing only coordinate `i` changes `f` by
at most `c i`.  (For `ι = Fin n` this is `BHHLean.BoundedDiff`.) -/
def BoundedDiffOn (f : (ι → Ω) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (x : ι → Ω) (a : Ω), |f x - f (update x i a)| ≤ c i

/-- Transport of a function on `ι → Ω` to `Fin (card ι) → Ω`. -/
private noncomputable def toFin (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω] :
    (Fin (Fintype.card ι) → Ω) ≃ᵐ (ι → Ω) :=
  MeasurableEquiv.piCongrLeft (fun _ : ι => Ω) (Fintype.equivFin ι).symm

private lemma toFin_boundedDiff {f : (ι → Ω) → ℝ} {c : ι → ℝ} (hc : BoundedDiffOn f c) :
    BHHLean.BoundedDiff (f ∘ toFin ι Ω) (fun j => c ((Fintype.equivFin ι).symm j)) := by
  intro j y a
  have h := hc ((Fintype.equivFin ι).symm j) (toFin ι Ω y) a
  have e : toFin ι Ω (update y j a)
      = update (toFin ι Ω y) ((Fintype.equivFin ι).symm j) a := by
    funext i
    obtain ⟨k, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
    unfold toFin
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne
        ((Fintype.equivFin ι).symm.injective.ne hk), MeasurableEquiv.piCongrLeft_apply_apply]
  simpa [Function.comp, e] using h

omit [DecidableEq ι] in
private lemma toFin_mp (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (toFin ι Ω)
      (Measure.pi fun j => μ ((Fintype.equivFin ι).symm j)) (Measure.pi μ) :=
  measurePreserving_piCongrLeft μ (Fintype.equivFin ι).symm

/-- **McDiarmid's inequality, sub-Gaussian form**, on a general finite index type. -/
theorem mcdiarmid_pi_hasSubgaussianMGF_fintype (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → Ω) → ℝ} (hf : Measurable f) {c : ι → ℝ≥0}
    (hc : BoundedDiffOn f (fun i => (c i : ℝ))) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(Measure.pi μ)) ((∑ i, c i ^ 2) / 4)
      (Measure.pi μ) := by
  classical
  have hmp := toFin_mp μ
  have hg : Measurable (f ∘ toFin ι Ω) := hf.comp (toFin ι Ω).measurable
  have hbd := toFin_boundedDiff hc
  have key := mcdiarmid_pi_hasSubgaussianMGF (fun j => μ ((Fintype.equivFin ι).symm j)) hg
    (c := fun j => c ((Fintype.equivFin ι).symm j)) (by simpa using hbd)
  have hsum : ∑ j, c ((Fintype.equivFin ι).symm j) ^ 2 = ∑ i, c i ^ 2 :=
    (Fintype.equivFin ι).symm.sum_comp (fun i => c i ^ 2)
  have hE : ∫ y, (f ∘ toFin ι Ω) y ∂(Measure.pi fun j => μ ((Fintype.equivFin ι).symm j))
      = ∫ x, f x ∂(Measure.pi μ) := hmp.integral_comp' (g := f)
  rw [hsum] at key
  have hmap : (Measure.pi μ).map (toFin ι Ω).symm
      = Measure.pi fun j => μ ((Fintype.equivFin ι).symm j) :=
    (MeasurePreserving.symm (toFin ι Ω) hmp).map_eq
  have := HasSubgaussianMGF.of_map (μ := Measure.pi μ) (Y := (toFin ι Ω).symm)
    (X := fun y => (f ∘ toFin ι Ω) y - ∫ y, (f ∘ toFin ι Ω) y
      ∂(Measure.pi fun j => μ ((Fintype.equivFin ι).symm j)))
    (toFin ι Ω).symm.measurable.aemeasurable (by rwa [hmap])
  convert this using 1
  funext x
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  exact congrArg (f x - ·) hE.symm

/-- **McDiarmid's inequality** (upper tail), on a general finite index type. -/
theorem mcdiarmid_pi_upper_fintype (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → Ω) → ℝ} (hf : Measurable f) {c : ι → ℝ≥0}
    (hc : BoundedDiffOn f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂(Measure.pi μ)}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using upper_of_hasSubgaussianMGF (mcdiarmid_pi_hasSubgaussianMGF_fintype μ hf hc) ht

/-- **McDiarmid's inequality** (lower tail), on a general finite index type. -/
theorem mcdiarmid_pi_lower_fintype (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → Ω) → ℝ} (hf : Measurable f) {c : ι → ℝ≥0}
    (hc : BoundedDiffOn f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ ∫ y, f y ∂(Measure.pi μ) - f x}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using lower_of_hasSubgaussianMGF (mcdiarmid_pi_hasSubgaussianMGF_fintype μ hf hc) ht

/-- **McDiarmid's inequality** (two-sided), on a general finite index type. -/
theorem mcdiarmid_pi_two_sided_fintype (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (ι → Ω) → ℝ} (hf : Measurable f) {c : ι → ℝ≥0}
    (hc : BoundedDiffOn f (fun i => (c i : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi μ)|}
      ≤ 2 * exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using abs_tail_le (mcdiarmid_pi_hasSubgaussianMGF_fintype μ hf hc) ht

/-- **Variance bound under bounded differences**, on a general finite index type. -/
theorem variance_pi_le_of_boundedDiff_fintype (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → Ω) → ℝ} (hf : Measurable f) {c : ι → ℝ≥0}
    (hc : BoundedDiffOn f (fun i => (c i : ℝ))) :
    variance f (Measure.pi μ) ≤ (∑ i, (c i : ℝ) ^ 2) / 4 := by
  classical
  have hmp := toFin_mp μ
  have hg : Measurable (f ∘ toFin ι Ω) := hf.comp (toFin ι Ω).measurable
  have key := variance_pi_le_of_boundedDiff (fun j => μ ((Fintype.equivFin ι).symm j)) hg
    (c := fun j => c ((Fintype.equivFin ι).symm j)) (by simpa using toFin_boundedDiff hc)
  have hsum : ∑ j, (c ((Fintype.equivFin ι).symm j) : ℝ) ^ 2 = ∑ i, (c i : ℝ) ^ 2 :=
    (Fintype.equivFin ι).symm.sum_comp (fun i => (c i : ℝ) ^ 2)
  have hv : variance (f ∘ toFin ι Ω) (Measure.pi fun j => μ ((Fintype.equivFin ι).symm j))
      = variance f (Measure.pi μ) := hmp.variance_fun_comp hf.aemeasurable
  rw [hsum, hv] at key
  exact key

end Fintype

end ProbabilityTheory
