import BHHLean.BetaStrip.Jensen
import BHHLean.BetaHat.Pointwise
import BHHLean.BetaHat.Integrals

/-!
# BetaHat, module 5: expectation of the majorant edge sum and the finite-`n` theorem

`Hbound n k` is the explicit upper bound for `E edgeSum k (fH n)`; with `s = √n`, `λ_n = (n-2)/(k s)`,
`λ'_n = (n-1)/(k s)`, `c_j = s^j/n`:

`Hbound = n(n-1) Σ_j c_j Jc_j(λ_n) Y_j + 2n Σ_j c_j Jc_j(λ'_n) Ȳ_j + k(1-1/k)^n (q_{4,0} + s)/s`,
`Y = (1/k, 1/(3k²), 1/(6k³))` (`Ystrip`), `Ȳ = (1, 1/(4k), 1/(12k²))` (`Ycen`).
-/

open MeasureTheory BHHLean.BetaStrip

namespace BHHLean

namespace BetaHat

noncomputable section

open scoped Classical

/-- `c_j = s^j / n`. -/
def dcoef (n : ℕ) (j : Fin 3) : ℝ := Real.sqrt n ^ (j : ℕ) / n

/-- `Ystrip k (bB j)`. -/
def Ystr (j : Fin 3) (k : ℕ) : ℝ := ![1 / (k : ℝ), 1 / (3 * (k : ℝ) ^ 2), 1 / (6 * (k : ℝ) ^ 3)] j

/-- `Ycen k (bB j)`. -/
def Ycn (j : Fin 3) (k : ℕ) : ℝ := ![1, 1 / (4 * (k : ℝ)), 1 / (12 * (k : ℝ) ^ 2)] j

/-- `λ = (n - m)/(k √n)`. -/
def lam (n k m : ℕ) : ℝ := ((n : ℝ) - m) / (k * Real.sqrt n)

/-- Empty-strip contribution per term (only `j = 0` survives since `bB j 0 = 0` for `j ≥ 1`). -/
def empTerm (n k : ℕ) (j : Fin 3) : ℝ :=
  if j = 0 then (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n * ((qTab 4 0 + Real.sqrt n) / Real.sqrt n) else 0

/-- The finite-`n` bound on `E edgeSum k (fH n)`. -/
def Hbound (n k : ℕ) : ℝ :=
  (n : ℝ) * (n - 1) * ∑ j : Fin 3, dcoef n j * Jc j (lam n k 2) * Ystr j k +
    2 * n * ∑ j : Fin 3, dcoef n j * Jc j (lam n k 1) * Ycn j k +
    (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n * ((qTab 4 0 + Real.sqrt n) / Real.sqrt n)

/-! ## Moments (glue) -/

theorem Ystr_eq {k : ℕ} (hk : 1 ≤ k) (j : Fin 3) : Ystrip k (bB j) = Ystr j k := by
  fin_cases j
  · simpa [bB, Ystr] using Ystrip_one hk
  · simpa [bB, Ystr] using Ystrip_abs hk
  · simpa [bB, Ystr] using Ystrip_sq hk

theorem Ycn_eq {k : ℕ} (hk : 1 ≤ k) (j : Fin 3) : Ycen k (bB j) = Ycn j k := by
  fin_cases j
  · simpa [bB, Ycn] using Ycen_one hk
  · simpa [bB, Ycn] using Ycen_abs hk
  · simpa [bB, Ycn] using Ycen_sq hk

theorem exists_bound_term (n : ℕ) (j : Fin 3) :
    ∃ C, ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ 1 → |aA n j t * bB j u| ≤ C := by
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_cont (continuous_aA n j)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_cont (continuous_bB j)
  refine ⟨Ca * Cb, fun t u ht hu => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCa t ht) (hCb u hu) (abs_nonneg _) hCa0

theorem exists_bound_fH (n : ℕ) : ∃ C, ∀ t u : ℝ, |t| ≤ 1 → |u| ≤ 1 → |fH n t u| ≤ C := by
  choose C hC using exists_bound_term n
  refine ⟨∑ j, C j, fun t u ht hu => ?_⟩
  unfold fH
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => hC j t u ht hu)

/-! ## Expectations of the four sums for one term -/

private theorem HAsm_pair_int {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (aA n j t * (1 - t / k) ^ (n - 2)) ≤
      dcoef n j * Jc j (lam n k 2) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hl : 0 < lam n k 2 := by
    unfold lam
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    apply div_pos (by linarith) (by positivity)
  have hint := integrableOn_Afun_exp j hl
  have key := int_weight_pair_le (continuous_Afun j) (Afun_nonneg j)
    (c := Real.sqrt n ^ (j : ℕ) / Real.sqrt n) (s := Real.sqrt n)
    (div_nonneg (pow_nonneg hs.le _) hs.le) hs hk (m := n - 2) (by omega)
    (by
      have e : (((n - 2 : ℕ) : ℝ) / (k * Real.sqrt n)) = lam n k 2 := by
        unfold lam; rw [Nat.cast_sub (by omega)]
      rw [e]; exact hint)
  have e : (((n - 2 : ℕ) : ℝ) / (k * Real.sqrt n)) = lam n k 2 := by
    unfold lam; rw [Nat.cast_sub (by omega)]
  rw [e, integral_Afun_exp j hl] at key
  have hd : Real.sqrt n ^ (j : ℕ) / Real.sqrt n / Real.sqrt n = dcoef n j := by
    unfold dcoef
    rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hd] at key
  simpa [aA, mul_assoc] using key

private theorem HAsm_single_int {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ t in (0 : ℝ)..1, aA n j t * (1 - t / k) ^ (n - 1) ≤
      dcoef n j * Jc j (lam n k 1) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have e : (((n - 1 : ℕ) : ℝ) / (k * Real.sqrt n)) = lam n k 1 := by
    unfold lam; rw [Nat.cast_sub (by omega)]
  have hl : 0 < lam n k 1 := by
    unfold lam
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    apply div_pos (by linarith) (by positivity)
  have hint := integrableOn_Afun_exp j hl
  have key := int_weight_single_le (continuous_Afun j) (Afun_nonneg j)
    (c := Real.sqrt n ^ (j : ℕ) / Real.sqrt n) (s := Real.sqrt n)
    (div_nonneg (pow_nonneg hs.le _) hs.le) hs hk (m := n - 1) (by omega)
    (by rw [e]; exact hint)
  rw [e, integral_Afun_exp j hl] at key
  have hd : Real.sqrt n ^ (j : ℕ) / Real.sqrt n / Real.sqrt n = dcoef n j := by
    unfold dcoef
    rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hd] at key
  simpa [aA, mul_assoc] using key

private theorem HAsm_dcoef_nonneg (n : ℕ) (j : Fin 3) : 0 ≤ dcoef n j := by
  unfold dcoef; positivity

private theorem HAsm_Jc_nonneg {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) (m : ℕ)
    (_hm : 1 ≤ m) (hmn : m ≤ 2) : 0 ≤ Jc j (lam n k m) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hl : 0 < lam n k m := by
    unfold lam
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have : (m : ℝ) ≤ 2 := by exact_mod_cast hmn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    apply div_pos (by linarith) (by positivity)
  rw [← integral_Afun_exp j hl]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (Afun_nonneg j x) (Real.exp_pos _).le

private theorem HAsm_Ystr_nonneg {k : ℕ} (j : Fin 3) : 0 ≤ Ystr j k := by
  fin_cases j <;> simp [Ystr]

private theorem HAsm_Ycn_nonneg {k : ℕ} (j : Fin 3) : 0 ≤ Ycn j k := by
  fin_cases j <;> simp [Ycn]


/-- (S) `expect_pairSum` + `int_weight_pair_le (c := √n^j/√n)` with `m = n - 2`, `s = √n`
(`(c/s) = dcoef n j` since `s² = n`), `integral_Afun_exp`, `Ystr_eq`. -/
theorem E_pair_le {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ q, pairSum k (fun t u => aA n j t * bB j u) q ∂(unitSquarePi n) ≤
      (n : ℝ) * (n - 1) * (dcoef n j * Jc j (lam n k 2) * Ystr j k) := by
  have hk0 := HAsm_Ystr_nonneg (k := k) j
  rw [expect_pairSum (by omega) hk (continuous_aA n j) (continuous_bB j) (aA_nonneg n j) (bB_nonneg j),
    Ystr_eq hk]
  have h := HAsm_pair_int hn hk j
  have hn1 : (0 : ℝ) ≤ (n : ℝ) * (n - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hk0) hn1
  simpa [mul_assoc] using this

/-- (S) `expect_startSum` + `int_weight_single_le` with `m = n - 1`, `Ycn_eq`. -/
theorem E_start_le {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ q, startSum k (fun t u => aA n j t * bB j u) q ∂(unitSquarePi n) ≤
      (n : ℝ) * (dcoef n j * Jc j (lam n k 1) * Ycn j k) := by
  have hk0 := HAsm_Ycn_nonneg (k := k) j
  rw [expect_startSum (by omega) hk (continuous_aA n j) (continuous_bB j) (aA_nonneg n j) (bB_nonneg j),
    Ycn_eq hk]
  have h := HAsm_single_int hn hk j
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_right h hk0]

/-- (S) `expect_endSum` (needs `bB_even`) + `int_weight_single_le`. -/
theorem E_end_le {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ q, endSum k (fun t u => aA n j t * bB j u) q ∂(unitSquarePi n) ≤
      (n : ℝ) * (dcoef n j * Jc j (lam n k 1) * Ycn j k) := by
  have hk0 := HAsm_Ycn_nonneg (k := k) j
  rw [expect_endSum (by omega) hk (continuous_aA n j) (continuous_bB j) (aA_nonneg n j) (bB_nonneg j) (bB_even j),
    Ycn_eq hk]
  have h := HAsm_single_int hn hk j
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_right h hk0]

/-- (S) `expect_emptySum`: value `k(1-1/k)^n · aA n j 1 · bB j 0`; `bB j 0 = 0` for `j ≥ 1`, and
`aA n 0 1 = A₀(√n)/√n = (q₄₀ + √n - 2)/√n ≤ (q₄₀ + √n)/√n` (`Afun_tail`, `√n ≥ 2`). -/
theorem E_empty_le {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ q, emptySum k (fun t u => aA n j t * bB j u) q ∂(unitSquarePi n) ≤ empTerm n k j := by
  rw [expect_emptySum hk]
  fin_cases j
  · have hs2 : (2 : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hs : 0 < Real.sqrt n := by linarith
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hq := Afun_tail 0 (x := Real.sqrt n * 1) (by linarith)
    have hpos : 0 ≤ (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n := by
      have : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg]; exact (div_le_one (by linarith)).2 hk'
      positivity
    have hle : aA n 0 1 * bB 0 0 ≤ (qTab 4 0 + Real.sqrt n) / Real.sqrt n := by
      simp only [aA, bB, hq]
      simp
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    simp only [empTerm, ite_true]
    exact mul_le_mul_of_nonneg_left hle hpos
  · simp [empTerm, bB]
  · simp [empTerm, bB]

/-- Glue: one term of `fH`, all four sums (`integral_edgeSum_split`). -/
theorem integral_edgeSum_term_le {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (j : Fin 3) :
    ∫ q, edgeSum k (fun t u => aA n j t * bB j u) q ∂(unitSquarePi n) ≤
      (n : ℝ) * (n - 1) * (dcoef n j * Jc j (lam n k 2) * Ystr j k) +
        (n : ℝ) * (dcoef n j * Jc j (lam n k 1) * Ycn j k) +
        (n : ℝ) * (dcoef n j * Jc j (lam n k 1) * Ycn j k) + empTerm n k j := by
  obtain ⟨C, hC⟩ := exists_bound_term n j
  have hm : Measurable (Function.uncurry fun t u => aA n j t * bB j u) :=
    ((continuous_aA n j).comp continuous_fst |>.mul ((continuous_bB j).comp continuous_snd)).measurable
  rw [integral_edgeSum_split k hm hC (fun t u => mul_nonneg (aA_nonneg n j t) (bB_nonneg j u))]
  have := E_pair_le hn hk j
  have := E_start_le hn hk j
  have := E_end_le hn hk j
  have := E_empty_le hn hk j
  linarith

theorem integrable_edgeSum_term {n k : ℕ} (j : Fin 3) :
    Integrable (edgeSum (n := n) k (fun t u => aA n j t * bB j u)) (unitSquarePi n) := by
  obtain ⟨C, hC⟩ := exists_bound_term n j
  exact integrable_edgeSum k
    (((continuous_aA n j).comp continuous_fst |>.mul ((continuous_bB j).comp continuous_snd)).measurable)
    hC

theorem integrable_edgeSum_fH {n k : ℕ} : Integrable (edgeSum (n := n) k (fH n)) (unitSquarePi n) := by
  obtain ⟨C, hC⟩ := exists_bound_fH n
  exact integrable_edgeSum k (continuous_fH n).measurable hC

/-- Glue: `E edgeSum k (fH n) ≤ Hbound n k`. -/
theorem integral_edgeSum_fH_le {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    ∫ q, edgeSum k (fH n) q ∂(unitSquarePi n) ≤ Hbound n k := by
  have hfun : ∀ q : Fin n → Pt, edgeSum k (fH n) q =
      ∑ j : Fin 3, edgeSum k (fun t u => aA n j t * bB j u) q := fun q =>
    edgeSum_finsetSum k Finset.univ (fun j t u => aA n j t * bB j u) q
  simp_rw [hfun]
  rw [integral_finsetSum _ fun j _ => integrable_edgeSum_term j]
  refine (Finset.sum_le_sum fun j _ => integral_edgeSum_term_le hn hk j).trans (le_of_eq ?_)
  unfold Hbound
  have hemp : ∑ j : Fin 3, empTerm n k j =
      (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n * ((qTab 4 0 + Real.sqrt n) / Real.sqrt n) := by
    simp [empTerm, Fin.sum_univ_three]
  rw [← hemp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Finite-`n` theorem (F5).** -/
theorem expectedTourLength_le_H {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hsk : Real.sqrt n ≤ 7 / 4 * k) :
    expectedTourLength n ≤ 1 + Real.sqrt 2 + Hbound n k := by
  have hV := integrable_comp_Phi n k (integrable_edgeSum_fH (n := n) (k := k))
  have hae : ∀ᵐ p ∂(unitSquarePi n), euclidTourLength p ≤
      edgeSum k (fH n) (fun i => Phi k (p i)) + (1 + Real.sqrt 2) := by
    filter_upwards [ae_mem_unitSquare_pi n, ae_noTies_Phi n k] with p hp hD
    have := pointwise_H (by omega) hk hsk p hp hD
    linarith
  have h1 := integral_mono_ae (integrable_euclidTourLength n) (hV.add (integrable_const _)) hae
  have h2 : ∫ p, edgeSum k (fH n) (fun i => Phi k (p i)) ∂(unitSquarePi n) =
      ∫ q, edgeSum k (fH n) q ∂(unitSquarePi n) :=
    integral_comp_Phi n k _ (measurable_edgeSum k (continuous_fH n).measurable)
  simp only [Pi.add_apply] at h1
  rw [integral_add hV (integrable_const _), h2] at h1
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
  have h3 := integral_edgeSum_fH_le hn hk
  unfold expectedTourLength
  linarith

end

end BetaHat

end BHHLean
