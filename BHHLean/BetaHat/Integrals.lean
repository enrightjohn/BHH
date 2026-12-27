import BHHLean.BetaHat.Hats

/-!
# BetaHat, module 4: one-dimensional integrals

* `∫₀^∞ (x-a)₊ e^{-λx} = e^{-λa}/λ²`, hence the closed form `Jc j λ = ∫₀^∞ A_j(x) e^{-λx} dx`.
* The comparison `∫₀¹ (1-t)(c A(s t))(1-t/k)^m ≤ (c/s) ∫₀^∞ A e^{-λx}` with `λ = m/(k s)`
  (`1 - t/k ≤ e^{-t/k}`, `(1-t) ≤ 1`, `∫₀¹ ≤ ∫₀^∞` for nonnegative integrands; substitution `x = s t`).
-/

open MeasureTheory

namespace BHHLean

namespace BetaHat

noncomputable section

/-- Closed form of `∫₀^∞ A_j(x) e^{-λx} dx`. -/
def Jc (j : Fin 3) (lam : ℝ) : ℝ :=
  qTab 0 j / lam +
    ∑ i : Fin 4, slope j i * (Real.exp (-lam * nodeX i.castSucc) - Real.exp (-lam * nodeX i.succ)) /
      lam ^ 2 +
    (if j = 0 then Real.exp (-lam * 2) / lam ^ 2 else 0)

private theorem Integrals_ztail_int {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun z : ℝ => z * Real.exp (-lam * z)) (Set.Ioi (0 : ℝ)) ∧
      ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (-lam * z) = 1 / lam ^ 2 := by
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := lam) (by norm_num) hl
  have e : (fun z : ℝ => z * Real.exp (-lam * z)) =
      fun z : ℝ => z ^ ((2 : ℝ) - 1) * Real.exp (-(lam * z)) := by
    funext z; norm_num [neg_mul]
  rw [e]
  have hg : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have hv : ∫ z in Set.Ioi (0 : ℝ), z ^ ((2 : ℝ) - 1) * Real.exp (-(lam * z)) = 1 / lam ^ 2 := by
    rw [key, hg]; norm_num [Real.rpow_two]
  refine ⟨.of_integral_ne_zero (by rw [hv]; positivity), hv⟩

private theorem Integrals_ramp_eq (a lam x : ℝ) :
    ramp a x * Real.exp (-lam * x) = Real.exp (-lam * a) *
      (Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ => z * Real.exp (-lam * z)) (x - a)) := by
  unfold ramp
  by_cases h : a < x
  · have h1 : max (x - a) 0 = x - a := max_eq_left (by linarith)
    rw [Set.indicator_of_mem (by simpa using h), h1]
    have : Real.exp (-lam * x) = Real.exp (-lam * a) * Real.exp (-lam * (x - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · have h1 : max (x - a) 0 = 0 := max_eq_right (by linarith)
    rw [Set.indicator_of_notMem (by simpa using (by linarith : x - a ≤ 0)), h1]; simp

/-- (S) `∫₀^∞ (x-a)₊ e^{-λx} dx = e^{-λa}/λ²` (`a ≥ 0`, `λ > 0`): integrate by parts or substitute
`x = a + z` and use `∫₀^∞ z e^{-λz} = 1/λ²` (`integral_rpow_mul_exp_neg_mul_Ioi`). -/
theorem integral_ramp_exp {a lam : ℝ} (ha : 0 ≤ a) (hl : 0 < lam) :
    ∫ x in Set.Ioi (0 : ℝ), ramp a x * Real.exp (-lam * x) = Real.exp (-lam * a) / lam ^ 2 := by
  obtain ⟨hi, hv⟩ := Integrals_ztail_int hl
  have hK : ∫ z, Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ => z * Real.exp (-lam * z)) z =
      1 / lam ^ 2 := by
    rw [integral_indicator measurableSet_Ioi]; exact hv
  simp_rw [Integrals_ramp_eq a lam]
  rw [integral_const_mul]
  have : ∫ x in Set.Ioi (0 : ℝ),
      Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ => z * Real.exp (-lam * z)) (x - a) =
      ∫ x, Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ => z * Real.exp (-lam * z)) (x - a) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [Set.mem_Ioi, not_lt] at hx
    exact Set.indicator_of_notMem (by simp; linarith) _
  rw [this, integral_sub_right_eq_self
    (fun z => Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ => z * Real.exp (-lam * z)) z) a, hK]
  ring

/-- (S) -/
theorem integrableOn_ramp_exp {a lam : ℝ} (ha : 0 ≤ a) (hl : 0 < lam) :
    IntegrableOn (fun x => ramp a x * Real.exp (-lam * x)) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨hi, -⟩ := Integrals_ztail_int hl
  have h1 : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ => z * Real.exp (-lam * z))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hi
  have h2 := (h1.comp_sub_right a).const_mul (Real.exp (-lam * a))
  simp_rw [Integrals_ramp_eq a lam]
  exact h2.integrableOn

/-- (S) `∫₀^∞ e^{-λx} = 1/λ` (Mathlib `integral_exp_neg_Ioi`-type) and integrability. -/
theorem integral_exp_Ioi {lam : ℝ} (hl : 0 < lam) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-lam * x) = 1 / lam := by
  rw [integral_exp_mul_Ioi (by linarith : -lam < 0)]
  simp

/-- (S) -/
theorem integrableOn_exp_Ioi {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun x => Real.exp (-lam * x)) (Set.Ioi (0 : ℝ)) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

/-- (S) `A_j` is a combination of `1` and ramps (`Afun` is ramp form), so
`∫₀^∞ A_j e^{-λx} = Jc j λ`.  Uses the three integral lemmas above and linearity. -/
theorem integral_Afun_exp (j : Fin 3) {lam : ℝ} (hl : 0 < lam) :
    ∫ x in Set.Ioi (0 : ℝ), Afun j x * Real.exp (-lam * x) = Jc j lam := by
  have hr : ∀ i : Fin 5, IntegrableOn (fun x => ramp (nodeX i) x * Real.exp (-lam * x))
      (Set.Ioi (0 : ℝ)) := by
    intro i
    refine integrableOn_ramp_exp ?_ hl
    fin_cases i <;> simp [nodeX]
  have hr' : ∀ i : Fin 5, ∫ x in Set.Ioi (0 : ℝ), ramp (nodeX i) x * Real.exp (-lam * x) =
      Real.exp (-lam * nodeX i) / lam ^ 2 := by
    intro i
    refine integral_ramp_exp ?_ hl
    fin_cases i <;> simp [nodeX]
  have e : (fun x => Afun j x * Real.exp (-lam * x)) = fun x =>
      qTab 0 j * Real.exp (-lam * x) +
      (∑ i : Fin 4, slope j i * (ramp (nodeX i.castSucc) x * Real.exp (-lam * x) -
          ramp (nodeX i.succ) x * Real.exp (-lam * x)) +
        if j = 0 then ramp 2 x * Real.exp (-lam * x) else 0) := by
    funext x
    unfold Afun interpA
    simp only [Finset.sum_mul, add_mul]
    rw [add_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => by ring
    · split_ifs <;> simp
  have hI : ∀ i : Fin 4, IntegrableOn (fun x => slope j i * (ramp (nodeX i.castSucc) x *
      Real.exp (-lam * x) - ramp (nodeX i.succ) x * Real.exp (-lam * x))) (Set.Ioi (0 : ℝ)) :=
    fun i => ((hr _).sub (hr _)).const_mul _
  have hT : IntegrableOn (fun x => if j = 0 then ramp 2 x * Real.exp (-lam * x) else 0)
      (Set.Ioi (0 : ℝ)) := by
    split_ifs
    · exact integrableOn_ramp_exp (by norm_num) hl
    · exact integrableOn_zero
  have hS : IntegrableOn (fun x => ∑ i : Fin 4, slope j i * (ramp (nodeX i.castSucc) x *
      Real.exp (-lam * x) - ramp (nodeX i.succ) x * Real.exp (-lam * x))) (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun i _ => hI i
  have hST : IntegrableOn (fun x => (∑ i : Fin 4, slope j i * (ramp (nodeX i.castSucc) x *
      Real.exp (-lam * x) - ramp (nodeX i.succ) x * Real.exp (-lam * x))) +
        if j = 0 then ramp 2 x * Real.exp (-lam * x) else 0) (Set.Ioi (0 : ℝ)) := hS.add hT
  rw [e]
  rw [integral_add ((integrableOn_exp_Ioi hl).const_mul _) hST]
  rw [integral_add hS hT, integral_const_mul, integral_exp_Ioi hl, integral_finsetSum _ fun i _ => hI i]
  unfold Jc
  have h2 : (∫ x in Set.Ioi (0 : ℝ), if j = 0 then ramp 2 x * Real.exp (-lam * x) else 0) =
      if j = 0 then Real.exp (-lam * 2) / lam ^ 2 else 0 := by
    split_ifs
    · exact integral_ramp_exp (by norm_num) hl
    · simp
  rw [h2]
  have h3 : ∀ i : Fin 4, ∫ x in Set.Ioi (0 : ℝ), slope j i * (ramp (nodeX i.castSucc) x *
      Real.exp (-lam * x) - ramp (nodeX i.succ) x * Real.exp (-lam * x)) =
      slope j i * (Real.exp (-lam * nodeX i.castSucc) - Real.exp (-lam * nodeX i.succ)) /
        lam ^ 2 := by
    intro i
    rw [integral_const_mul, integral_sub (hr _) (hr _), hr', hr']; ring
  simp_rw [h3]
  ring

/-- (S) -/
theorem integrableOn_Afun_exp (j : Fin 3) {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun x => Afun j x * Real.exp (-lam * x)) (Set.Ioi (0 : ℝ)) := by
  have hr : ∀ i : Fin 5, IntegrableOn (fun x => ramp (nodeX i) x * Real.exp (-lam * x))
      (Set.Ioi (0 : ℝ)) := by
    intro i
    refine integrableOn_ramp_exp ?_ hl
    fin_cases i <;> simp [nodeX]
  have e : (fun x => Afun j x * Real.exp (-lam * x)) = fun x =>
      qTab 0 j * Real.exp (-lam * x) +
      (∑ i : Fin 4, slope j i * (ramp (nodeX i.castSucc) x * Real.exp (-lam * x) -
          ramp (nodeX i.succ) x * Real.exp (-lam * x)) +
        if j = 0 then ramp 2 x * Real.exp (-lam * x) else 0) := by
    funext x
    unfold Afun interpA
    simp only [Finset.sum_mul, add_mul]
    rw [add_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => by ring
    · split_ifs <;> simp
  have hI : ∀ i : Fin 4, IntegrableOn (fun x => slope j i * (ramp (nodeX i.castSucc) x *
      Real.exp (-lam * x) - ramp (nodeX i.succ) x * Real.exp (-lam * x))) (Set.Ioi (0 : ℝ)) :=
    fun i => ((hr _).sub (hr _)).const_mul _
  have hT : IntegrableOn (fun x => if j = 0 then ramp 2 x * Real.exp (-lam * x) else 0)
      (Set.Ioi (0 : ℝ)) := by
    split_ifs
    · exact integrableOn_ramp_exp (by norm_num) hl
    · exact integrableOn_zero
  have hS : IntegrableOn (fun x => ∑ i : Fin 4, slope j i * (ramp (nodeX i.castSucc) x *
      Real.exp (-lam * x) - ramp (nodeX i.succ) x * Real.exp (-lam * x))) (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun i _ => hI i
  rw [e]
  exact ((integrableOn_exp_Ioi hl).const_mul _).add (hS.add hT)

private theorem Integrals_single_aux {A : ℝ → ℝ} (hA : Continuous A) (hA0 : ∀ x, 0 ≤ A x)
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hint : IntegrableOn (fun x => A x * Real.exp (-((m : ℝ) / (k * s)) * x)) (Set.Ioi (0 : ℝ))) :
    ∫ t in (0 : ℝ)..1, c * A (s * t) * (1 - t / k) ^ m ≤
      (c / s) * ∫ x in Set.Ioi (0 : ℝ), A x * Real.exp (-((m : ℝ) / (k * s)) * x) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set g : ℝ → ℝ := fun x => A x * Real.exp (-((m : ℝ) / (k * s)) * x) with hg
  have hgs : ∀ t, g (s * t) = A (s * t) * Real.exp (-((m : ℝ) / k) * t) := by
    intro t; simp only [hg]; congr 2; field_simp
  have hint2 : IntegrableOn (fun t => g (s * t)) (Set.Ioi (0 : ℝ)) := by
    have := (integrableOn_Ioi_comp_mul_left_iff g 0 hs).2 (by simpa using hint)
    exact this
  have hcont : Continuous fun t => g (s * t) := by
    simp only [hg]; fun_prop
  -- pointwise
  have step1 : ∫ t in (0 : ℝ)..1, c * A (s * t) * (1 - t / k) ^ m ≤
      ∫ t in (0 : ℝ)..1, c * g (s * t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; exact continuous_const.mul hcont
    · intro t ht
      rw [hgs, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (hA0 _))
      have h0 : 0 ≤ 1 - t / k := by
        have : t / k ≤ 1 := by rw [div_le_one hk0]; linarith [ht.2]
        linarith
      have h1 : 1 - t / k ≤ Real.exp (-(t / k)) := by
        have := Real.add_one_le_exp (-(t / k)); linarith
      calc (1 - t / k) ^ m ≤ (Real.exp (-(t / k))) ^ m := pow_le_pow_left₀ h0 h1 m
        _ = Real.exp (-((m : ℝ) / k) * t) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  refine step1.trans ?_
  have step2 : ∫ t in (0 : ℝ)..1, c * g (s * t) ≤ ∫ t in Set.Ioi (0 : ℝ), c * g (s * t) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_mono_set (hint2.const_mul c)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp only [hg]
      exact mul_nonneg hc (mul_nonneg (hA0 _) (Real.exp_pos _).le)
    · exact Set.Ioc_subset_Ioi_self.eventuallySubset
  refine step2.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hs]
  simp only [mul_zero, smul_eq_mul]
  field_simp

/-- (S) **Weighted comparison, one-point version** (start/end edges):
`∫₀¹ c A(st) (1-t/k)^m ≤ (c/s) ∫₀^∞ A e^{-λx}`, `λ = m/(ks)`.  Steps: `(1-t/k)^m ≤ e^{-mt/k}` for
`t ≤ 1 ≤ k`; `∫₀¹ ≤ ∫₀^∞` (nonneg integrand); substitution `x = s t`. -/
theorem int_weight_single_le {A : ℝ → ℝ} (hA : Continuous A) (hA0 : ∀ x, 0 ≤ A x) {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hint : IntegrableOn (fun x => A x * Real.exp (-((m : ℝ) / (k * s)) * x)) (Set.Ioi (0 : ℝ))) :
    ∫ t in (0 : ℝ)..1, c * A (s * t) * (1 - t / k) ^ m ≤
      (c / s) * ∫ x in Set.Ioi (0 : ℝ), A x * Real.exp (-((m : ℝ) / (k * s)) * x) :=
  Integrals_single_aux hA hA0 hc hs hk hm hint

/-- (S) **Weighted comparison, pair version** (extra factor `(1-t) ≤ 1`). -/
theorem int_weight_pair_le {A : ℝ → ℝ} (hA : Continuous A) (hA0 : ∀ x, 0 ≤ A x) {c s : ℝ}
    (hc : 0 ≤ c) (hs : 0 < s) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hint : IntegrableOn (fun x => A x * Real.exp (-((m : ℝ) / (k * s)) * x)) (Set.Ioi (0 : ℝ))) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (c * A (s * t) * (1 - t / k) ^ m) ≤
      (c / s) * ∫ x in Set.Ioi (0 : ℝ), A x * Real.exp (-((m : ℝ) / (k * s)) * x) := by
  refine le_trans ?_ (Integrals_single_aux hA hA0 hc hs hk hm hint)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · intro t ht
    have h0 : 0 ≤ 1 - t / k := by
      have : t / k ≤ 1 := by rw [div_le_one hk0]; linarith [ht.2]
      linarith
    have : 0 ≤ c * A (s * t) * (1 - t / k) ^ m :=
      mul_nonneg (mul_nonneg hc (hA0 _)) (pow_nonneg h0 _)
    nlinarith [ht.1, ht.2]

end

end BetaHat

end BHHLean
