import BHHLean.BetaStrip.Main
import BHHLean.BetaHat.Assembly

/-!
# BetaHat, module 6: the limit `Hbound / √n → Kc` along `k_n = ⌈√n/(7/4)⌉`

`Kc = Σ_j (7/4) ((7/4)^j / cden_j) Jc_j(7/4)`, `cden = (1, 3, 6)`.  Only the pair (RR) term survives;
start/end and empty terms are `O(1)`, hence `o(√n)`.
-/

open Filter Topology BHHLean.BetaStrip

namespace BHHLean

namespace BetaHat

noncomputable section

/-- `(1, 3, 6)`: denominators of `E y^j` in units of `c^j`. -/
def cden : Fin 3 → ℝ := ![1, 3, 6]

/-- The limit constant. -/
def Kc : ℝ := ∑ j : Fin 3, (7 / 4 : ℝ) * ((7 / 4 : ℝ) ^ (j : ℕ) / cden j) * Jc j (7 / 4)

/-- The bound divided by `√n`. -/
def bH (n : ℕ) : ℝ := (1 + Real.sqrt 2 + Hbound n (kSeq (7 / 4) n)) / Real.sqrt n

theorem sqrt_le_kSeq (n : ℕ) : Real.sqrt n ≤ 7 / 4 * kSeq (7 / 4) n := by
  have h := Nat.le_ceil (Real.sqrt n / (7 / 4))
  unfold kSeq
  linarith [h, show Real.sqrt n / (7 / 4) = 4 / 7 * Real.sqrt n by ring]

/-- `√n / k_n → 7/4`. -/
theorem Limit_tendsto_sk :
    Tendsto (fun n : ℕ => Real.sqrt n / (kSeq (7 / 4) n : ℝ)) atTop (𝓝 (7 / 4)) := by
  have h := (tendsto_kr (c := 7 / 4) (by norm_num)).inv₀ (by norm_num)
  have e : ((1 / (7 / 4 : ℝ)))⁻¹ = 7 / 4 := by norm_num
  rw [e] at h
  refine h.congr fun n => ?_
  simp [inv_div]

/-- (S) `λ_n^{(m)} = (n-m)/(k_n √n) → 7/4` for fixed `m` (`tendsto_kr`, `tendsto_ratio1`). -/
theorem tendsto_lam (m : ℕ) :
    Tendsto (fun n : ℕ => lam n (kSeq (7 / 4) n) m) atTop (𝓝 (7 / 4)) := by
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) - m) / (n : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - (m : ℝ) * ((n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (m : ℝ) |>.const_sub 1
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 := h2.mul Limit_tendsto_sk
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have hk : (kSeq (7 / 4) n : ℝ) ≠ 0 := by
    have := one_le_kSeq (c := 7 / 4) (by norm_num) hn
    positivity
  unfold lam
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- (S) `Jc j` is continuous at `7/4` (explicit expression, `λ ≠ 0`). -/
theorem continuousAt_Jc (j : Fin 3) : ContinuousAt (Jc j) (7 / 4) := by
  have h0 : ContinuousAt (fun l : ℝ => qTab 0 j / l) (7 / 4) :=
    ContinuousAt.div continuousAt_const continuousAt_id (by norm_num)
  have h1 : ∀ i : Fin 4, ContinuousAt (fun l : ℝ => slope j i *
      (Real.exp (-l * nodeX i.castSucc) - Real.exp (-l * nodeX i.succ)) / l ^ 2) (7 / 4) := by
    intro i
    have hn : ContinuousAt (fun l : ℝ => slope j i *
      (Real.exp (-l * nodeX i.castSucc) - Real.exp (-l * nodeX i.succ))) (7 / 4) := by fun_prop
    have hd : ContinuousAt (fun l : ℝ => l ^ 2) (7 / 4) := by fun_prop
    exact hn.div hd (by norm_num)
  have h2 : ContinuousAt (fun l : ℝ => ∑ i : Fin 4, slope j i *
      (Real.exp (-l * nodeX i.castSucc) - Real.exp (-l * nodeX i.succ)) / l ^ 2) (7 / 4) :=
    tendsto_finsetSum _ fun i _ => h1 i
  have h3 : ContinuousAt (fun l : ℝ => if j = 0 then Real.exp (-l * 2) / l ^ 2 else 0) (7 / 4) := by
    by_cases h : j = 0
    · simp only [h, ite_true]
      have hn : ContinuousAt (fun l : ℝ => Real.exp (-l * 2)) (7 / 4) := by fun_prop
      have hd : ContinuousAt (fun l : ℝ => l ^ 2) (7 / 4) := by fun_prop
      exact hn.div hd (by norm_num)
    · simp only [h, ite_false]; exact continuousAt_const
  exact (h0.add h2).add h3

theorem tendsto_Jc_lam (j : Fin 3) (m : ℕ) :
    Tendsto (fun n : ℕ => Jc j (lam n (kSeq (7 / 4) n) m)) atTop (𝓝 (Jc j (7 / 4))) :=
  (continuousAt_Jc j).tendsto.comp (tendsto_lam m)

theorem Limit_pair_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ((n : ℝ) * (n - 1) * (dcoef n j * Jc j (lam n k 2) * Ystr j k)) / Real.sqrt n =
      Jc j (lam n k 2) * (lam n k 1 * (Real.sqrt n / k) ^ (j : ℕ) / cden j) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  fin_cases j
  · simp only [dcoef, Ystr, cden, lam]
    simp
    field_simp
  · simp only [dcoef, Ystr, cden, lam]
    simp
    field_simp
    try rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    try ring
  · simp only [dcoef, Ystr, cden, lam]
    simp
    field_simp
    try rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    try ring

/-- (S) RR term: `n(n-1) c_j Jc_j(λ_n) Y_j / √n → (7/4)((7/4)^j/cden_j) Jc_j(7/4)`.  Algebra:
`n(n-1) (s^j/n) Y_j/s = ((n-1)/(k s)) (s/k)^j / cden_j`, `(n-1)/(ks) → 7/4`, `s/k → 7/4`. -/
theorem tendsto_pairTerm (j : Fin 3) :
    Tendsto (fun n : ℕ => ((n : ℝ) * (n - 1) *
        (dcoef n j * Jc j (lam n (kSeq (7 / 4) n) 2) * Ystr j (kSeq (7 / 4) n))) / Real.sqrt n)
      atTop (𝓝 ((7 / 4 : ℝ) * ((7 / 4 : ℝ) ^ (j : ℕ) / cden j) * Jc j (7 / 4))) := by
  have h := (tendsto_Jc_lam j 2).mul
    (((tendsto_lam 1).mul (Limit_tendsto_sk.pow (j : ℕ))).div_const (cden j))
  have e : Jc j (7 / 4) * (7 / 4 * (7 / 4) ^ (j : ℕ) / cden j) =
      (7 / 4 : ℝ) * ((7 / 4 : ℝ) ^ (j : ℕ) / cden j) * Jc j (7 / 4) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Limit_pair_eq hn (one_le_kSeq (c := 7 / 4) (by norm_num) hn) j).symm

theorem Limit_bdry_j (j : Fin 3) :
    Tendsto (fun n : ℕ => Jc j (lam n (kSeq (7 / 4) n) 1) *
      ((Real.sqrt n / (kSeq (7 / 4) n : ℝ)) ^ (j : ℕ) * (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
  have h := (tendsto_Jc_lam j 1).mul ((Limit_tendsto_sk.pow (j : ℕ)).mul tendsto_inv_sqrt_nat)
  simpa using h

theorem Limit_bdry_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (2 * (n : ℝ) * ∑ j : Fin 3, dcoef n j * Jc j (lam n k 1) * Ycn j k) / Real.sqrt n =
      ∑ j : Fin 3, (![2, 1 / 2, 1 / 6] : Fin 3 → ℝ) j *
        (Jc j (lam n k 1) * ((Real.sqrt n / k) ^ (j : ℕ) * (Real.sqrt n)⁻¹)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  simp only [Fin.sum_univ_three, dcoef, Ycn]
  simp
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- (S) Start/end term is `o(√n)`: `2n Σ_j c_j Jc_j(λ'_n) Ȳ_j / √n → 0`. (`Jc` bounded along the
sequence by `tendsto_Jc_lam`, `n c_j Ȳ_j = s^j Ȳ_j = O(1)`.) -/
theorem tendsto_bdryTerm :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) * ∑ j : Fin 3, dcoef n j * Jc j (lam n (kSeq (7 / 4) n) 1) *
        Ycn j (kSeq (7 / 4) n)) / Real.sqrt n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ∑ j : Fin 3, (![2, 1 / 2, 1 / 6] : Fin 3 → ℝ) j *
        (Jc j (lam n (kSeq (7 / 4) n) 1) *
          ((Real.sqrt n / (kSeq (7 / 4) n : ℝ)) ^ (j : ℕ) * (Real.sqrt n)⁻¹))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
      (Limit_bdry_j j).const_mul ((![2, 1 / 2, 1 / 6] : Fin 3 → ℝ) j)
    simpa using this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Limit_bdry_eq hn (one_le_kSeq (c := 7 / 4) (by norm_num) hn)).symm

/-- (S) Empty term is `o(√n)`: `k(1-1/k)^n (q + s)/s / s → 0` (`(1-1/k)^n ≤ e^{-n/k}`,
`tendsto_k_exp`). -/
theorem tendsto_emptyTerm :
    Tendsto (fun n : ℕ => ((kSeq (7 / 4) n : ℝ) * (1 - 1 / (kSeq (7 / 4) n : ℝ)) ^ n *
        ((qTab 4 0 + Real.sqrt n) / Real.sqrt n)) / Real.sqrt n) atTop (𝓝 0) := by
  have hA : Tendsto (fun n : ℕ => (kSeq (7 / 4) n : ℝ) * (1 - 1 / (kSeq (7 / 4) n : ℝ)) ^ n)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_k_exp (c := 7 / 4) (by norm_num))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hk : (1 : ℝ) ≤ kSeq (7 / 4) n := by exact_mod_cast one_le_kSeq (c := 7 / 4) (by norm_num) hn
      have : 0 ≤ 1 - 1 / (kSeq (7 / 4) n : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hk
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hk : (1 : ℝ) ≤ kSeq (7 / 4) n := by exact_mod_cast one_le_kSeq (c := 7 / 4) (by norm_num) hn
      have h0 : 0 ≤ 1 - 1 / (kSeq (7 / 4) n : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hk
      have h1 : 1 - 1 / (kSeq (7 / 4) n : ℝ) ≤ Real.exp (-(1 / (kSeq (7 / 4) n : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / (kSeq (7 / 4) n : ℝ)))
        linarith
      have h2 := pow_le_pow_left₀ h0 h1 n
      rw [← Real.exp_natCast_mul] at h2
      have e : (n : ℝ) * -(1 / (kSeq (7 / 4) n : ℝ)) = -(n : ℝ) / kSeq (7 / 4) n := by ring
      rw [e] at h2
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have hh : Tendsto (fun n : ℕ => (qTab 4 0 * (Real.sqrt n)⁻¹ + 1) * (Real.sqrt n)⁻¹)
      atTop (𝓝 0) := by
    have := ((tendsto_inv_sqrt_nat.const_mul (qTab 4 0)).add_const 1).mul tendsto_inv_sqrt_nat
    simpa using this
  have := hA.mul hh
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [mul_div_assoc]
  congr 1
  field_simp

theorem tendsto_constTerm : Tendsto (fun n : ℕ => (1 + Real.sqrt 2) / Real.sqrt n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_inv_sqrt_nat.const_mul (1 + Real.sqrt 2)

/-- Glue: `bH → Kc`. -/
theorem tendsto_bH : Tendsto bH atTop (𝓝 Kc) := by
  have hP : Tendsto (fun n : ℕ => ∑ j : Fin 3, ((n : ℝ) * (n - 1) *
        (dcoef n j * Jc j (lam n (kSeq (7 / 4) n) 2) * Ystr j (kSeq (7 / 4) n))) / Real.sqrt n)
      atTop (𝓝 Kc) :=
    tendsto_finsetSum _ fun j _ => tendsto_pairTerm j
  have hsum := ((tendsto_constTerm.add hP).add tendsto_bdryTerm).add tendsto_emptyTerm
  simp only [add_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  unfold bH Hbound
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  field_simp
  ring

end

end BetaHat

end BHHLean
