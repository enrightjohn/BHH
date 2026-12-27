import BHHLean.BetaStrip.L1

/-!
# BetaStrip, module 8: the Jensen / Cauchy-Schwarz route (milestone 2, `β ≤ (4/3)^(1/4)`)

Theorem J (finite `n`): `E L_n ≤ √((n+k)(A* + H*)) + 1 + √2`, with
`A* = 2k²n(n-1)/(n-2)³ + 4nk³/(n-1)³ + k e^{-n/k}`,
`H* = n(n-1)/(6k²(n-2)) + n/(6k(n-1))`.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

def Astar (n k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ 2 * n * (n - 1) / ((n : ℝ) - 2) ^ 3 + 4 * n * (k : ℝ) ^ 3 / ((n : ℝ) - 1) ^ 3 +
    k * Real.exp (-(n : ℝ) / k)

def Hstar (n k : ℕ) : ℝ :=
  n * (n - 1) / (6 * (k : ℝ) ^ 2 * ((n : ℝ) - 2)) + n / (6 * k * ((n : ℝ) - 1))

section Aux
variable {n : ℕ}

private lemma meas_s (k : ℕ) (i : Fin n) : Measurable fun q : Fin n → Pt => strip k (q i).2 :=
  (measurable_strip k).comp (measurable_snd.comp (measurable_pi_apply i))
private lemma meas_1 (i : Fin n) : Measurable fun q : Fin n → Pt => (q i).1 :=
  measurable_fst.comp (measurable_pi_apply i)
private lemma meas_2 (i : Fin n) : Measurable fun q : Fin n → Pt => (q i).2 :=
  measurable_snd.comp (measurable_pi_apply i)


private lemma ms_all {α : Type*} [MeasurableSpace α] {P : Fin n → α → Prop}
    (h : ∀ c, MeasurableSet {a | P c a}) : MeasurableSet {a | ∀ c, P c a} := by
  have : {a | ∀ c, P c a} = ⋂ c, {a | P c a} := by ext; simp
  rw [this]; exact MeasurableSet.iInter h

theorem measurable_pairSum (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (pairSum (n := n) k f) := by
  unfold pairSum
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  have hs := meas_s (n := n) k
  have h1 := meas_1 (n := n)
  refine Measurable.ite ?_ ?_ measurable_const
  · simp only [Set.ofPred_and]
    refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · exact measurableSet_eq_fun (hs a) (hs b)
    · exact measurableSet_lt (h1 a) (h1 b)
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
      exact (MeasurableSet.inter (measurableSet_eq_fun (hs c) (hs a))
        (MeasurableSet.inter (measurableSet_lt (h1 a) (h1 c)) (measurableSet_lt (h1 c) (h1 b)))).compl
  · exact hf.comp ((h1 b |>.sub (h1 a)).prodMk ((meas_2 b).sub (meas_2 a)))

theorem measurable_startSum (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (startSum (n := n) k f) := by
  unfold startSum
  refine Finset.measurable_sum _ fun b _ => ?_
  have hs := meas_s (n := n) k
  have h1 := meas_1 (n := n)
  refine Measurable.ite ?_ ?_ measurable_const
  · refine ms_all fun c => ?_
    by_cases h : c = b
    · simp [h]
    · exact MeasurableSet.congr (MeasurableSet.inter (measurableSet_eq_fun (hs c) (hs b)) (measurableSet_lt (h1 c) (h1 b))).compl (by ext a; simp [h, imp_iff_not_or])
  · refine hf.comp ((h1 b).prodMk ((meas_2 b).sub ?_))
    exact (measurable_cen k).comp (hs b)

theorem measurable_endSum (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (endSum (n := n) k f) := by
  unfold endSum
  refine Finset.measurable_sum _ fun b _ => ?_
  have hs := meas_s (n := n) k
  have h1 := meas_1 (n := n)
  refine Measurable.ite ?_ ?_ measurable_const
  · refine ms_all fun c => ?_
    by_cases h : c = b
    · simp [h]
    · exact MeasurableSet.congr (MeasurableSet.inter (measurableSet_eq_fun (hs c) (hs b)) (measurableSet_lt (h1 b) (h1 c))).compl (by ext a; simp [h, imp_iff_not_or])
  · refine hf.comp ((measurable_const.sub (h1 b)).prodMk (((measurable_cen k).comp (hs b)).sub (meas_2 b)))

theorem measurable_emptySum (k : ℕ) {f : ℝ → ℝ → ℝ} :
    Measurable (emptySum (n := n) k f) := by
  unfold emptySum
  refine Finset.measurable_sum _ fun j _ => ?_
  have hs := meas_s (n := n) k
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun c => (measurableSet_eq_fun (hs c) measurable_const).compl

private lemma ite_nn (s : Prop) [Decidable s] (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (if s then x else 0) := by
  split_ifs <;> simp [hx]

theorem pairSum_nonneg (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : ∀ t u, 0 ≤ f t u) (q : Fin n → Pt) :
    0 ≤ pairSum k f q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ite_nn _ _ (hf _ _)
theorem startSum_nonneg (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : ∀ t u, 0 ≤ f t u) (q : Fin n → Pt) :
    0 ≤ startSum k f q :=
  Finset.sum_nonneg fun _ _ => ite_nn _ _ (hf _ _)
theorem endSum_nonneg (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : ∀ t u, 0 ≤ f t u) (q : Fin n → Pt) :
    0 ≤ endSum k f q :=
  Finset.sum_nonneg fun _ _ => ite_nn _ _ (hf _ _)
theorem emptySum_nonneg (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : ∀ t u, 0 ≤ f t u) (q : Fin n → Pt) :
    0 ≤ emptySum k f q :=
  Finset.sum_nonneg fun _ _ => ite_nn _ _ (hf _ _)

/-- Integral of the edge sum splits into the four components (nonneg bounded weight). -/
theorem integral_edgeSum_split {n : ℕ} (k : ℕ) {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : Measurable (Function.uncurry f)) (hC : ∀ t u, |t| ≤ 1 → |u| ≤ 1 → |f t u| ≤ C)
    (hf0 : ∀ t u, 0 ≤ f t u) :
    ∫ q, edgeSum k f q ∂(unitSquarePi n) =
      ∫ q, pairSum k f q ∂(unitSquarePi n) + ∫ q, startSum k f q ∂(unitSquarePi n) +
        ∫ q, endSum k f q ∂(unitSquarePi n) + ∫ q, emptySum k f q ∂(unitSquarePi n) := by
  have hE := integrable_edgeSum (n := n) k hf hC
  have P := pairSum_nonneg (n := n) k hf0
  have S := startSum_nonneg (n := n) k hf0
  have E := endSum_nonneg (n := n) k hf0
  have Z := emptySum_nonneg (n := n) k hf0
  have mP := measurable_pairSum (n := n) k hf
  have mS := measurable_startSum (n := n) k hf
  have mE := measurable_endSum (n := n) k hf
  have mZ := measurable_emptySum (n := n) (f := f) k
  have iP : Integrable (pairSum (n := n) k f) (unitSquarePi n) := by
    refine hE.mono' mP.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (P q)]
    unfold edgeSum; linarith [S q, E q, Z q]
  have iS : Integrable (startSum (n := n) k f) (unitSquarePi n) := by
    refine hE.mono' mS.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (S q)]
    unfold edgeSum; linarith [P q, E q, Z q]
  have iE : Integrable (endSum (n := n) k f) (unitSquarePi n) := by
    refine hE.mono' mE.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (E q)]
    unfold edgeSum; linarith [P q, S q, Z q]
  have iZ : Integrable (emptySum (n := n) k f) (unitSquarePi n) := by
    refine hE.mono' mZ.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Z q)]
    unfold edgeSum; linarith [P q, S q, E q]
  unfold edgeSum
  rw [integral_add (f := fun q => pairSum k f q + startSum k f q + endSum k f q)
      (g := fun q => emptySum k f q) ((iP.add iS).add iE) iZ,
    integral_add (f := fun q => pairSum k f q + startSum k f q) (g := fun q => endSum k f q)
      (iP.add iS) iE,
    integral_add (f := fun q => pairSum k f q) (g := fun q => startSum k f q) iP iS]

end Aux

theorem t2_pow_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t / k) ^ m ≤ 2 * (k : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < (m : ℝ) / k := by positivity
  have h1 := intervalIntegral_pow_mul_exp_neg_le (k := 2) (M := 1) (c := (m : ℝ) / k) zero_le_one hc
  refine le_trans ?_ (h1.trans_eq ?_)
  · refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ 2 * (1 - t / k) ^ m).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ 2 * Real.exp (-((m : ℝ) / k * t))).intervalIntegrable _ _
    · intro t ht
      have h0 : 0 ≤ 1 - t / k := by
        rw [sub_nonneg, div_le_one hk0]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [ht.2]
      have h2 : 1 - t / k ≤ Real.exp (-(t / k)) := by
        have := Real.add_one_le_exp (-(t / k)); linarith
      have h3 : (1 - t / k) ^ m ≤ Real.exp (-((m : ℝ) / k * t)) := by
        calc (1 - t / k) ^ m ≤ (Real.exp (-(t / k))) ^ m := pow_le_pow_left₀ h0 h2 m
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · simp only [Nat.factorial, Nat.succ_eq_add_one]
    rw [div_pow]
    norm_num
    field_simp

/-- `∫_0^1 (1-t) t² (1-wt)^{n-2} ≤ 2/((n-2)³ w³)`. -/
theorem K2_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (t ^ 2 * (1 - t / k) ^ (n - 2)) ≤
      2 * (k : ℝ) ^ 3 / ((n : ℝ) - 2) ^ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have := t2_pow_le (m := n - 2) (k := k) (by omega) hk
  rw [hc] at this
  refine le_trans ?_ this
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ => (1 - t) * (t ^ 2 * (1 - t / k) ^ (n - 2))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ => t ^ 2 * (1 - t / k) ^ (n - 2)).intervalIntegrable _ _
  · intro t ht
    have h0 : 0 ≤ 1 - t / k := by
      rw [sub_nonneg, div_le_one hk0]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [ht.2]
    have : 0 ≤ t ^ 2 * (1 - t / k) ^ (n - 2) := by positivity
    nlinarith [ht.1]

/-- `∫_0^1 t² (1-wt)^{n-1} ≤ 2/((n-1)³ w³)`. -/
theorem K2'_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t / k) ^ (n - 1) ≤ 2 * (k : ℝ) ^ 3 / ((n : ℝ) - 1) ^ 3 := by
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have := t2_pow_le (m := n - 1) (k := k) (by omega) hk
  rwa [hc] at this

/-- `(1 - 1/k)^n ≤ e^{-n/k}`. -/
theorem empty_prob_le {n k : ℕ} (hk : 1 ≤ k) :
    (1 - 1 / (k : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) / k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hk'
  have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ))); linarith
  calc (1 - 1 / (k : ℝ)) ^ n ≤ (Real.exp (-(1 / (k : ℝ)))) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-(n : ℝ) / k) := by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- Exact expectation of `Z`: `A + H` (RR + SR + RE + SE for `Δτ²`, then for `Δy²`). -/
theorem integral_Zsum_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∫ q, Zsum k q ∂(unitSquarePi n) =
      (n * (n - 1) * ((∫ t in (0 : ℝ)..1, (1 - t) * (t ^ 2 * (1 - t / k) ^ (n - 2))) * (1 / (k : ℝ))) +
        2 * (n * ((∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t / k) ^ (n - 1)) * 1)) +
        k * (1 - 1 / (k : ℝ)) ^ n) +
      (n * (n - 1) * ((∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2)) *
          (1 / (6 * (k : ℝ) ^ 3))) +
        2 * (n * ((∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 1)) * (1 / (12 * (k : ℝ) ^ 2))))) := by
  have hn1 : 1 ≤ n := by omega
  have e1 : ∀ q : Fin n → Pt, Zsum k q =
      edgeSum k (fun t u => t ^ 2 * (fun _ : ℝ => (1 : ℝ)) u) q +
        edgeSum k (fun t u => (fun _ : ℝ => (1 : ℝ)) t * u ^ 2) q := by
    intro q
    rw [← edgeSum_add]; unfold Zsum; congr 1; funext t u; ring
  have hm1 : Measurable (Function.uncurry fun t u : ℝ => t ^ 2 * (fun _ : ℝ => (1 : ℝ)) u) := by
    fun_prop
  have hm2 : Measurable (Function.uncurry fun t u : ℝ => (fun _ : ℝ => (1 : ℝ)) t * u ^ 2) := by
    fun_prop
  have hC1 : ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ 1 → |t ^ 2 * (fun _ : ℝ => (1 : ℝ)) u| ≤ 1 := by
    intro t u ht _
    simp only [mul_one, abs_pow, sq_abs]; nlinarith [abs_nonneg t, sq_abs t]
  have hC2 : ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ 1 → |(fun _ : ℝ => (1 : ℝ)) t * u ^ 2| ≤ 1 := by
    intro t u _ hu
    simp only [one_mul, abs_pow, sq_abs]; nlinarith [abs_nonneg u, sq_abs u]
  have hn1' : ∀ t u : ℝ, 0 ≤ t ^ 2 * (fun _ : ℝ => (1 : ℝ)) u := fun t u => by positivity
  have hn2' : ∀ t u : ℝ, 0 ≤ (fun _ : ℝ => (1 : ℝ)) t * u ^ 2 := fun t u => by positivity
  have i1 := integrable_edgeSum (n := n) k hm1 hC1
  have i2 := integrable_edgeSum (n := n) k hm2 hC2
  simp_rw [e1]
  rw [integral_add i1 i2, integral_edgeSum_split k hm1 hC1 hn1', integral_edgeSum_split k hm2 hC2 hn2']
  have P1 := expect_pairSum (n := n) (k := k) hn hk (a := fun t => t ^ 2) (b := fun _ => 1)
    (by fun_prop) (by fun_prop) (fun t => by positivity) (fun _ => zero_le_one)
  have S1 := expect_startSum (n := n) (k := k) hn1 hk (a := fun t => t ^ 2) (b := fun _ => 1)
    (by fun_prop) (by fun_prop) (fun t => by positivity) (fun _ => zero_le_one)
  have E1 := expect_endSum (n := n) (k := k) hn1 hk (a := fun t => t ^ 2) (b := fun _ => 1)
    (by fun_prop) (by fun_prop) (fun t => by positivity) (fun _ => zero_le_one) (fun _ => rfl)
  have Z1 := expect_emptySum (n := n) hk (fun t u : ℝ => t ^ 2 * (fun _ : ℝ => (1 : ℝ)) u)
  have P2 := expect_pairSum (n := n) (k := k) hn hk (a := fun _ => 1) (b := fun u => u ^ 2)
    (by fun_prop) (by fun_prop) (fun _ => zero_le_one) (fun t => by positivity)
  have S2 := expect_startSum (n := n) (k := k) hn1 hk (a := fun _ => 1) (b := fun u => u ^ 2)
    (by fun_prop) (by fun_prop) (fun _ => zero_le_one) (fun t => by positivity)
  have E2 := expect_endSum (n := n) (k := k) hn1 hk (a := fun _ => 1) (b := fun u => u ^ 2)
    (by fun_prop) (by fun_prop) (fun _ => zero_le_one) (fun t => by positivity)
    (fun u => by simp)
  have Z2 := expect_emptySum (n := n) hk (fun t u : ℝ => (fun _ : ℝ => (1 : ℝ)) t * u ^ 2)
  have y1 := Ystrip_one hk
  have y2 := Ystrip_sq hk
  have c1 := Ycen_one hk
  have c2 := Ycen_sq hk
  simp only at P1 S1 E1 Z1 P2 S2 E2 Z2
  rw [P1, S1, E1, Z1, P2, S2, E2, Z2, y1, y2, c1, c2]
  simp only [one_mul, mul_one]
  ring

/-- `E Z ≤ A* + H*`. -/
theorem integral_Zsum_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∫ q, Zsum k q ∂(unitSquarePi n) ≤ Astar n k + Hstar n k := by
  rw [integral_Zsum_eq (by omega) hk]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have k2 := K2_le hn hk
  have k2' := K2'_le (n := n) (by omega) hk
  have j1 := J1_le hn hk
  have j2 := J2_le (n := n) (by omega) hk
  have ep := empty_prob_le (n := n) hk
  have hnn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  unfold Astar Hstar
  have a1 : (n : ℝ) * ((n : ℝ) - 1) *
      ((∫ t in (0 : ℝ)..1, (1 - t) * (t ^ 2 * (1 - t / k) ^ (n - 2))) * (1 / (k : ℝ))) ≤
      2 * (k : ℝ) ^ 2 * n * (n - 1) / ((n : ℝ) - 2) ^ 3 := by
    calc _ ≤ (n : ℝ) * ((n : ℝ) - 1) * ((2 * (k : ℝ) ^ 3 / ((n : ℝ) - 2) ^ 3) * (1 / (k : ℝ))) := by
          gcongr
      _ = _ := by field_simp
  have a2 : 2 * ((n : ℝ) * ((∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t / k) ^ (n - 1)) * 1)) ≤
      4 * n * (k : ℝ) ^ 3 / ((n : ℝ) - 1) ^ 3 := by
    calc _ ≤ 2 * ((n : ℝ) * ((2 * (k : ℝ) ^ 3 / ((n : ℝ) - 1) ^ 3) * 1)) := by gcongr
      _ = _ := by ring
  have a3 : (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n ≤ k * Real.exp (-(n : ℝ) / k) := by gcongr
  have h1 : (n : ℝ) * ((n : ℝ) - 1) *
      ((∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2)) * (1 / (6 * (k : ℝ) ^ 3))) ≤
      n * (n - 1) / (6 * (k : ℝ) ^ 2 * ((n : ℝ) - 2)) := by
    calc _ ≤ (n : ℝ) * ((n : ℝ) - 1) * (((k : ℝ) / ((n : ℝ) - 2)) * (1 / (6 * (k : ℝ) ^ 3))) := by
          gcongr
      _ = _ := by field_simp
  have h2 : 2 * ((n : ℝ) * ((∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 1)) * (1 / (12 * (k : ℝ) ^ 2)))) ≤
      n / (6 * k * ((n : ℝ) - 1)) := by
    calc _ ≤ 2 * ((n : ℝ) * (((k : ℝ) / ((n : ℝ) - 1)) * (1 / (12 * (k : ℝ) ^ 2)))) := by gcongr
      _ = _ := by field_simp; ring
  linarith

/-- AM-GM replacement of Jensen: `E √(M Z) ≤ √(M E Z)` for integrable `Z ≥ 0`, `M ≥ 0`. -/
theorem integral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (hZ0 : ∀ ω, 0 ≤ Z ω) :
    ∫ ω, Real.sqrt (M * Z ω) ∂μ ≤ Real.sqrt (M * ∫ ω, Z ω ∂μ) := by
  have hE : 0 ≤ ∫ ω, Z ω ∂μ := integral_nonneg hZ0
  by_cases hmz : M * ∫ ω, Z ω ∂μ = 0
  · rw [hmz, Real.sqrt_zero]
    rcases mul_eq_zero.1 hmz with h | h
    · simp [h]
    · have : Z =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hZ0 hZ).1 h
      have : (fun ω => Real.sqrt (M * Z ω)) =ᵐ[μ] 0 := by
        filter_upwards [this] with ω hω
        simp [hω]
      rw [integral_congr_ae this]; simp
  · have hpos : 0 < M * ∫ ω, Z ω ∂μ := lt_of_le_of_ne (mul_nonneg hM hE) (Ne.symm hmz)
    set lam := Real.sqrt (M * ∫ ω, Z ω ∂μ) with hlam
    have hl : 0 < lam := Real.sqrt_pos.2 hpos
    have hl2 : lam ^ 2 = M * ∫ ω, Z ω ∂μ := Real.sq_sqrt hpos.le
    have hpt : ∀ ω, Real.sqrt (M * Z ω) ≤ (M / lam * Z ω + lam) / 2 := by
      intro ω
      have h0 : 0 ≤ M * Z ω := mul_nonneg hM (hZ0 ω)
      have hsq := Real.sq_sqrt h0
      have : M / lam * Z ω = M * Z ω / lam := by ring
      rw [this, div_add' _ _ _ hl.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt (M * Z ω) - lam)]
    have hint : Integrable (fun ω => (M / lam * Z ω + lam) / 2) μ :=
      ((hZ.const_mul (M / lam)).add (integrable_const lam)).div_const 2
    by_cases hi : Integrable (fun ω => Real.sqrt (M * Z ω)) μ
    · refine (integral_mono hi hint hpt).trans ?_
      rw [integral_div, integral_add (hZ.const_mul (M / lam)) (integrable_const lam),
        integral_const_mul]
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
      have : (M / lam * ∫ ω, Z ω ∂μ + lam) / 2 = lam := by
        field_simp; nlinarith
      linarith
    · rw [integral_undef hi]; exact Real.sqrt_nonneg _

/-- **Theorem J (finite `n`).** -/
theorem expectedTourLength_le_J {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    expectedTourLength n ≤
      Real.sqrt (((n : ℝ) + k) * (Astar n k + Hstar n k)) + 1 + Real.sqrt 2 := by
  have hZ := integrable_comp_Phi n k (integrable_Zsum (n := n) k)
  have hM : (0 : ℝ) ≤ (n : ℝ) + k := by positivity
  have hZ0 : ∀ p : Fin n → Pt, 0 ≤ Zsum k (fun i => Phi k (p i)) :=
    fun p => edgeSum_nonneg k (fun t u => by positivity) _
  have hs := integral_sqrt_mul_le (unitSquarePi n) hM hZ hZ0
  have hsi : Integrable (fun p => Real.sqrt (((n : ℝ) + k) * Zsum k (fun i => Phi k (p i))))
      (unitSquarePi n) := by
    have hmeas : Measurable (fun p : Fin n → Pt => Zsum k (fun i => Phi k (p i))) :=
      (measurable_edgeSum k (by fun_prop)).comp
        (measurable_pi_iff.mpr fun i => (measurable_Phi k).comp (measurable_pi_apply i))
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hZ.const_mul ((n : ℝ) + k)))
      (by fun_prop : Measurable fun p : Fin n → Pt =>
        Real.sqrt (((n : ℝ) + k) * Zsum k (fun i => Phi k (p i)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have h0 := hZ0 p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt (mul_nonneg hM h0), Real.sqrt_nonneg (((n : ℝ) + k) * Zsum k (fun i => Phi k (p i)))]
  have hae : ∀ᵐ p ∂(unitSquarePi n), euclidTourLength p ≤
      Real.sqrt (((n : ℝ) + k) * Zsum k (fun i => Phi k (p i))) + (1 + Real.sqrt 2) := by
    filter_upwards [ae_noTies_Phi n k] with p hD
    have := pointwise_J hk p hD
    linarith
  have h1 := integral_mono_ae (integrable_euclidTourLength n) (hsi.add (integrable_const _)) hae
  simp only [Pi.add_apply] at h1
  rw [integral_add hsi (integrable_const _)] at h1
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
  have h2 : ∫ p, Zsum k (fun i => Phi k (p i)) ∂(unitSquarePi n) =
      ∫ q, Zsum k q ∂(unitSquarePi n) :=
    integral_comp_Phi n k _ (measurable_edgeSum k (by fun_prop))
  rw [h2] at hs
  have h3 := integral_Zsum_le hn hk
  have h4 : Real.sqrt (((n : ℝ) + k) * ∫ q, Zsum k q ∂(unitSquarePi n)) ≤
      Real.sqrt (((n : ℝ) + k) * (Astar n k + Hstar n k)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 hM)
  unfold expectedTourLength
  linarith

end

end BetaStrip

end BHHLean
