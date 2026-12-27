import BHHLean.BetaStrip.Moments
import BHHLean.Growth

/-!
# BetaStrip, module 7: the L1 route (milestone 1, `β ≤ 2/√3`)

Theorem L (finite `n`): `E L_n ≤ k + V* + 1 + √2` with
`V* = n(n-1)/(3k(n-2)) + n/(2(n-1))`.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

/-- `V* = n(n-1) w/(3(n-2)) + n/(2(n-1))`, `w = 1/k`. -/
def Vstar (n k : ℕ) : ℝ := n * (n - 1) / (3 * k * (n - 2)) + n / (2 * (n - 1))

theorem integral_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t / k) ^ m ≤ k / ((m : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -((k : ℝ) / ((m : ℝ) + 1)) * (1 - t / k) ^ (m + 1))
        ((1 - t / k) ^ m) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t / k) (-(1 / (k : ℝ))) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const (k : ℝ)⁻¹).const_sub 1
    have h2 := (h1.pow (m + 1)).const_mul (-((k : ℝ) / ((m : ℝ) + 1)))
    convert h2 using 1
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h0 : (0 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ (m + 1) := by
    apply pow_nonneg
    have : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk0]; exact_mod_cast hk
    linarith
  simp only [zero_div, sub_zero, one_pow, mul_one]
  have : 0 ≤ (k : ℝ) / ((m : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ (m + 1) := by positivity
  nlinarith

/-- `J₁ ≤ 1/((n-2) w)`: `∫_0^1 (1-t)(1-wt)^{n-2} ≤ ∫_0^∞ e^{-(n-2)wt}`. -/
theorem J1_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2) ≤ k / ((n : ℝ) - 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2) ≤
      ∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 2) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro t ht
      have h2 : 0 ≤ (1 - t / k) ^ (n - 2) := by
        apply pow_nonneg
        have : t / k ≤ 1 := by
          rw [div_le_one hk0]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith [ht.2]
        linarith
      nlinarith [ht.1]
  refine h1.trans ((integral_pow_le hk (n - 2)).trans ?_)
  have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [this]
  apply div_le_div_of_nonneg_left hk0.le (by linarith) (by linarith)

/-- `J₂ ≤ 1/((n-1) w)`. -/
theorem J2_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 1) ≤ k / ((n : ℝ) - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine (integral_pow_le hk (n - 1)).trans ?_
  have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [this]
  apply div_le_div_of_nonneg_left hk0.le (by linarith) (by linarith)

/-- Exact expectation of `V` (all four sums; `emptySum` vanishes since `|0| = 0`). -/
theorem integral_Vsum_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∫ q, Vsum k q ∂(unitSquarePi n) =
      n * (n - 1) * ((∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2)) * (1 / (3 * (k : ℝ) ^ 2))) +
        2 * (n * ((∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 1)) * (1 / (4 * (k : ℝ))))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : Continuous (fun u : ℝ => |u|) := continuous_abs
  have ha : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hP := expect_pairSum (n := n) hn hk ha hb (fun _ => zero_le_one) (fun u => abs_nonneg u)
  have hS := expect_startSum (n := n) (by omega) hk ha hb (fun _ => zero_le_one) (fun u => abs_nonneg u)
  have hE := expect_endSum (n := n) (by omega) hk ha hb (fun _ => zero_le_one)
    (fun u => abs_nonneg u) (fun u => abs_neg u)
  simp only [one_mul] at hP hS hE
  rw [Ystrip_abs hk] at hP
  rw [Ycen_abs hk] at hS hE
  have hEm : ∀ q : Fin n → Pt, emptySum k (fun _ u => |u|) q = 0 := by
    intro q; simp [emptySum]
  have hJ1 : 0 < ∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable; fun_prop
    · intro t ht
      have h1 : t / k < 1 := by
        rw [div_lt_one hk0]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [ht.2]
      have : 0 < 1 - t := by linarith [ht.2]
      have : 0 < (1 - t / k) ^ (n - 2) := pow_pos (by linarith) _
      positivity
    · norm_num
  have hJ2 : 0 < ∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 1) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable; fun_prop
    · intro t ht
      have h1 : t / k < 1 := by
        rw [div_lt_one hk0]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [ht.2]
      exact pow_pos (by linarith) _
    · norm_num
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hPne : ∫ q, pairSum k (fun _ u => |u|) q ∂(unitSquarePi n) ≠ 0 := by
    rw [hP]; positivity
  have hSne : ∫ q, startSum k (fun _ u => |u|) q ∂(unitSquarePi n) ≠ 0 := by
    rw [hS]; positivity
  have hEne : ∫ q, endSum k (fun _ u => |u|) q ∂(unitSquarePi n) ≠ 0 := by
    rw [hE]; positivity
  have iP := Integrable.of_integral_ne_zero hPne
  have iS := Integrable.of_integral_ne_zero hSne
  have iE := Integrable.of_integral_ne_zero hEne
  have : ∀ q : Fin n → Pt, Vsum k q = pairSum k (fun _ u => |u|) q + startSum k (fun _ u => |u|) q
      + endSum k (fun _ u => |u|) q := by
    intro q; simp [Vsum, edgeSum, hEm]
  simp_rw [this]
  have h1 := integral_add (iP.add iS) iE
  have h2 := integral_add iP iS
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2, hP, hS, hE]
  ring

/-- `E V ≤ V*`. -/
theorem integral_Vsum_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∫ q, Vsum k q ∂(unitSquarePi n) ≤ Vstar n k := by
  rw [integral_Vsum_eq (by omega) hk]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ1 := J1_le hn hk
  have hJ2 := J2_le (by omega : 2 ≤ n) hk
  have hJ1n : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (1 - t / k) ^ (n - 2) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have : t / k ≤ 1 := by
      rw [div_le_one hk0]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [ht.2]
    have : 0 ≤ (1 - t / k) ^ (n - 2) := pow_nonneg (by linarith) _
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  have hJ2n : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t / k) ^ (n - 1) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have : t / k ≤ 1 := by
      rw [div_le_one hk0]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [ht.2]
    exact pow_nonneg (by linarith) _
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have e1 : (n : ℝ) * (n - 1) * (k / ((n : ℝ) - 2) * (1 / (3 * (k : ℝ) ^ 2))) =
      n * (n - 1) / (3 * k * (n - 2)) := by field_simp
  have e2 : 2 * ((n : ℝ) * (k / ((n : ℝ) - 1) * (1 / (4 * (k : ℝ))))) = n / (2 * (n - 1)) := by
    field_simp; ring
  unfold Vstar
  rw [← e1, ← e2]
  have c1 : 0 ≤ (n : ℝ) * (n - 1) := by positivity
  gcongr


/-- **Theorem L (finite `n`).** -/
theorem expectedTourLength_le_L1 {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    expectedTourLength n ≤ k + Vstar n k + 1 + Real.sqrt 2 := by
  have hV := integrable_comp_Phi n k (integrable_Vsum (n := n) k)
  have hae : ∀ᵐ p ∂(unitSquarePi n), euclidTourLength p ≤
      Vsum k (fun i => Phi k (p i)) + ((k : ℝ) + 1 + Real.sqrt 2) := by
    filter_upwards [ae_mem_unitSquare_pi n, ae_noTies_Phi n k] with p hp hD
    have := pointwise_L1 hk p hp hD
    linarith
  have h1 := integral_mono_ae (integrable_euclidTourLength n) (hV.add (integrable_const _)) hae
  have h2 : ∫ p, Vsum k (fun i => Phi k (p i)) ∂(unitSquarePi n) =
      ∫ q, Vsum k q ∂(unitSquarePi n) :=
    integral_comp_Phi n k _ (measurable_edgeSum k (by fun_prop))
  simp only [Pi.add_apply] at h1
  rw [integral_add hV (integrable_const _), h2] at h1
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
  have h3 := integral_Vsum_le hn hk
  unfold expectedTourLength
  linarith

end

end BetaStrip

end BHHLean
