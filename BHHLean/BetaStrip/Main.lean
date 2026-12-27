import BHHLean.BetaStrip.Jensen
import BHHLean.Beta.Basic
import BHHLean.Beta.Lower
import BHHLean.Beta.Main

/-!
# BetaStrip, module 9: limits and the final theorems

* `β ≤ 2/√3` (L1 route, `c² = 3`), `β ≤ (4/3)^(1/4)` (Jensen/Cauchy-Schwarz route,
  `c² = 2√3`), for every `IsBHHConstant β`.
* No `limsup`: `b_n → const` and eventually `a_n/√n ≤ b_n`, then `le_of_tendsto_of_tendsto`.
* Independence: this module uses `Beta.tendsto_expectedTourLength_of_isBHHConstant` (strip-free),
  never `TourGeomAux_strip`, `euclidTourLength_unitSquare_le(_aux)`, `expectedTourLength_le_strip`.
-/

open MeasureTheory Filter Topology

namespace BHHLean

namespace BetaStrip

noncomputable section

/-- Number of strips `k_n = ⌈√n / c⌉`. -/
def kSeq (c : ℝ) (n : ℕ) : ℕ := ⌈Real.sqrt n / c⌉₊

theorem one_le_kSeq {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ kSeq c n := by
  unfold kSeq
  have : 0 < Real.sqrt n / c := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'

/-- L1 bound divided by `√n`. -/
def bL (c : ℝ) (n : ℕ) : ℝ :=
  ((kSeq c n : ℝ) + Vstar n (kSeq c n) + 1 + Real.sqrt 2) / Real.sqrt n

/-- Jensen/CS bound divided by `√n`. -/
def bJ (c : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (((n : ℝ) + kSeq c n) * (Astar n (kSeq c n) + Hstar n (kSeq c n))) + 1 +
    Real.sqrt 2) / Real.sqrt n

theorem tendsto_sqrt_nat : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  (Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop

theorem tendsto_inv_sqrt_nat : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_sqrt_nat

/-- `k_n/√n → 1/c`. -/
theorem tendsto_kr {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (kSeq c n : ℝ) / Real.sqrt n) atTop (𝓝 (1 / c)) := by
  have hup : Tendsto (fun n : ℕ => 1 / c + (Real.sqrt n)⁻¹) atTop (𝓝 (1 / c)) := by
    simpa using tendsto_inv_sqrt_nat.const_add (1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [le_div_iff₀ hs]
    have := Nat.le_ceil (Real.sqrt n / c)
    unfold kSeq
    calc 1 / c * Real.sqrt n = Real.sqrt n / c := by ring
      _ ≤ _ := this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [div_le_iff₀ hs]
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt n / c by positivity)
    unfold kSeq
    calc ((⌈Real.sqrt n / c⌉₊ : ℕ) : ℝ) ≤ Real.sqrt n / c + 1 := this.le
      _ = (1 / c + (Real.sqrt n)⁻¹) * Real.sqrt n := by field_simp

theorem tendsto_ratio1 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + ((n : ℝ) - 2)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_inv_atTop_zero.comp h1).const_add 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) - 2 ≠ 0 := by linarith
  field_simp; ring

theorem tendsto_ratio2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + ((n : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_inv_atTop_zero.comp h1).const_add 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

/-- `√n/(n-1) → 0`. -/
theorem tendsto_sqrt_div : Tendsto (fun n : ℕ => Real.sqrt n / ((n : ℝ) - 1)) atTop (𝓝 0) := by
  have h := tendsto_ratio2.mul tendsto_inv_sqrt_nat
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  field_simp
  nlinarith

/-- `k e^{-n/k} → 0` (the decay estimate). -/
theorem tendsto_k_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (kSeq c n : ℝ) * Real.exp (-(n : ℝ) / kSeq c n)) atTop (𝓝 0) := by
  have hkr := tendsto_kr hc
  have hev : ∀ᶠ n : ℕ in atTop, (kSeq c n : ℝ) / Real.sqrt n ≤ 2 / c := by
    have : ∀ᶠ n : ℕ in atTop, (kSeq c n : ℝ) / Real.sqrt n < 2 / c :=
      hkr.eventually (gt_mem_nhds (by have : 1 / c < 2 / c := by gcongr; norm_num
                                      exact this))
    exact this.mono fun n h => h.le
  -- bound g n = (2/c) * s * exp(-(c/2) s)
  have hg : Tendsto (fun n : ℕ => (2 / c) * (Real.sqrt n * Real.exp (-(c / 2 * Real.sqrt n))))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun x : ℝ => (c / 2 * x)) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h3 := (h1.comp h2).comp tendsto_sqrt_nat
    have h4 := h3.const_mul (2 / c * (2 / c))
    rw [mul_zero] at h4
    refine h4.congr (fun n => ?_)
    simp only [Function.comp, pow_one]
    field_simp
  refine squeeze_zero' ?_ ?_ hg
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    have hk1 : 1 ≤ kSeq c n := one_le_kSeq hc hn1
    have hkpos : (0 : ℝ) < kSeq c n := by exact_mod_cast hk1
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    have hkle : (kSeq c n : ℝ) ≤ 2 / c * Real.sqrt n := by
      rw [div_le_iff₀ hs] at hn; linarith
    have hexp : Real.exp (-(n : ℝ) / kSeq c n) ≤ Real.exp (-(c / 2 * Real.sqrt n)) := by
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hkpos]
      have : -(c / 2 * Real.sqrt n) * kSeq c n ≥ -(c / 2 * Real.sqrt n) * (2 / c * Real.sqrt n) := by
        apply mul_le_mul_of_nonpos_left hkle
        have : 0 ≤ c / 2 * Real.sqrt n := by positivity
        linarith
      have e : -(c / 2 * Real.sqrt n) * (2 / c * Real.sqrt n) = -(n : ℝ) := by
        have : -(c / 2 * Real.sqrt n) * (2 / c * Real.sqrt n) = -(Real.sqrt n * Real.sqrt n) := by
          field_simp
        rw [this, hsq]
      linarith
    calc (kSeq c n : ℝ) * Real.exp (-(n : ℝ) / kSeq c n)
        ≤ (2 / c * Real.sqrt n) * Real.exp (-(c / 2 * Real.sqrt n)) :=
          mul_le_mul hkle hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

/-- Real analysis (`k_n/√n → 1/c`, `V*/√n → c/3`). -/
theorem tendsto_bL {c : ℝ} (hc : 0 < c) : Tendsto (bL c) atTop (𝓝 (1 / c + c / 3)) := by
  have hkr := tendsto_kr hc
  have hc' : (1 / c) ≠ 0 := by positivity
  have hV1 : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / ((n : ℝ) - 2) *
      (1 / (3 * ((kSeq c n : ℝ) / Real.sqrt n)))) atTop (𝓝 (1 * (1 / (3 * (1 / c))))) :=
    tendsto_ratio1.mul ((tendsto_const_nhds.div (tendsto_const_nhds.mul hkr)
      (by positivity)))
  have hV2 := tendsto_sqrt_div.div_const 2
  have hrest : Tendsto (fun n : ℕ => (1 + Real.sqrt 2) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_nat.const_mul (1 + Real.sqrt 2)
  have hsum := (hkr.add (hV1.add hV2)).add hrest
  have hlim : 1 / c + (1 * (1 / (3 * (1 / c))) + 0 / 2) + 0 = 1 / c + c / 3 := by
    field_simp
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 1 ≤ kSeq c n := one_le_kSeq hc (by omega)
  have hkpos : (0 : ℝ) < kSeq c n := by exact_mod_cast hk1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  simp only [bL, Vstar]
  generalize Real.sqrt n = s at *
  generalize (kSeq c n : ℝ) = k at *
  rw [← hsq] at h1 h2 ⊢
  field_simp
  ring

/-- Real analysis (`A* → 2/c²`, `H* → c²/6`, `(n+k)/n → 1`). -/
theorem tendsto_bJ {c : ℝ} (hc : 0 < c) :
    Tendsto (bJ c) atTop (𝓝 (Real.sqrt (2 / c ^ 2 + c ^ 2 / 6))) := by
  have hkr := tendsto_kr hc
  have hkr2 : Tendsto (fun n : ℕ => ((kSeq c n : ℝ) / Real.sqrt n) ^ 2) atTop (𝓝 ((1 / c) ^ 2)) :=
    hkr.pow 2
  have hkr3 : Tendsto (fun n : ℕ => ((kSeq c n : ℝ) / Real.sqrt n) ^ 3) atTop (𝓝 ((1 / c) ^ 3)) :=
    hkr.pow 3
  -- A* pieces
  have hr1 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))) atTop
      (𝓝 (1 ^ 2 * 1)) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
      have h' : Tendsto (fun n : ℕ => 1 + 2 * ((n : ℝ) - 2)⁻¹) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa using ((tendsto_inv_atTop_zero.comp h1).const_mul 2).const_add 1
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : (n : ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    exact (h.pow 2).mul tendsto_ratio1
  have hA1 : Tendsto (fun n : ℕ => 2 * (((kSeq c n : ℝ) / Real.sqrt n) ^ 2 *
      (((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))))) atTop
      (𝓝 (2 * ((1 / c) ^ 2 * (1 ^ 2 * 1)))) :=
    (hkr2.mul hr1).const_mul 2
  have hr2 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) ^ 3 * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_ratio2.pow 3).mul tendsto_inv_sqrt_nat
  have hA2 : Tendsto (fun n : ℕ => 4 * (((kSeq c n : ℝ) / Real.sqrt n) ^ 3 *
      (((n : ℝ) / ((n : ℝ) - 1)) ^ 3 * (Real.sqrt n)⁻¹))) atTop (𝓝 (4 * ((1 / c) ^ 3 * 0))) :=
    (hkr3.mul hr2).const_mul 4
  have hA3 := tendsto_k_exp hc
  have hA := (hA1.add hA2).add hA3
  -- H* pieces
  have hH1 : Tendsto (fun n : ℕ => (((n : ℝ) - 1) / ((n : ℝ) - 2)) *
      (1 / (6 * ((kSeq c n : ℝ) / Real.sqrt n) ^ 2))) atTop
      (𝓝 (1 * (1 / (6 * (1 / c) ^ 2)))) :=
    tendsto_ratio1.mul (tendsto_const_nhds.div (tendsto_const_nhds.mul hkr2) (by positivity))
  have hH2 : Tendsto (fun n : ℕ => Real.sqrt n / ((n : ℝ) - 1) *
      (1 / (6 * ((kSeq c n : ℝ) / Real.sqrt n)))) atTop (𝓝 (0 * (1 / (6 * (1 / c))))) :=
    tendsto_sqrt_div.mul (tendsto_const_nhds.div (tendsto_const_nhds.mul hkr) (by positivity))
  have hH := hH1.add hH2
  -- (n+k)/n
  have hN : Tendsto (fun n : ℕ => 1 + ((kSeq c n : ℝ) / Real.sqrt n) * (Real.sqrt n)⁻¹) atTop
      (𝓝 (1 + (1 / c) * 0)) :=
    (hkr.mul tendsto_inv_sqrt_nat).const_add 1
  have hprod := hN.mul (hA.add hH)
  have hroot := (hprod.sqrt).add (tendsto_inv_sqrt_nat.const_mul (1 + Real.sqrt 2))
  have hlim : (1 + 1 / c * 0) * ((2 * ((1 / c) ^ 2 * (1 ^ 2 * 1)) + 4 * ((1 / c) ^ 3 * 0) + 0) +
      (1 * (1 / (6 * (1 / c) ^ 2)) + 0 * (1 / (6 * (1 / c))))) = 2 / c ^ 2 + c ^ 2 / 6 := by
    field_simp
    ring
  rw [hlim, mul_zero, add_zero] at hroot
  refine hroot.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 1 ≤ kSeq c n := one_le_kSeq hc (by omega)
  have hkpos : (0 : ℝ) < kSeq c n := by exact_mod_cast hk1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hY : ((n : ℝ) + kSeq c n) * (Astar n (kSeq c n) + Hstar n (kSeq c n)) / n =
      (1 + (kSeq c n : ℝ) / Real.sqrt n * (Real.sqrt n)⁻¹) *
      ((2 * (((kSeq c n : ℝ) / Real.sqrt n) ^ 2 *
        (((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)))) +
        4 * (((kSeq c n : ℝ) / Real.sqrt n) ^ 3 *
        (((n : ℝ) / ((n : ℝ) - 1)) ^ 3 * (Real.sqrt n)⁻¹)) +
        (kSeq c n : ℝ) * Real.exp (-(n : ℝ) / kSeq c n)) +
       ((((n : ℝ) - 1) / ((n : ℝ) - 2)) * (1 / (6 * ((kSeq c n : ℝ) / Real.sqrt n) ^ 2)) +
        Real.sqrt n / ((n : ℝ) - 1) * (1 / (6 * ((kSeq c n : ℝ) / Real.sqrt n))))) := by
    simp only [Astar, Hstar]
    generalize Real.exp (-(n : ℝ) / kSeq c n) = e
    generalize Real.sqrt n = s at *
    generalize (kSeq c n : ℝ) = k at *
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    rw [← hsq] at h1 h2 hn0 ⊢
    field_simp
  have hbJ : bJ c n = Real.sqrt (((n : ℝ) + kSeq c n) * (Astar n (kSeq c n) + Hstar n (kSeq c n)) / n)
      + (1 + Real.sqrt 2) * (Real.sqrt n)⁻¹ := by
    unfold bJ
    rw [Real.sqrt_div' _ (by positivity)]
    field_simp
    ring
  rw [hbJ, hY]


theorem const_L : 1 / Real.sqrt 3 + Real.sqrt 3 / 3 = 2 / Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

theorem const_J :
    Real.sqrt (2 / (Real.sqrt (2 * Real.sqrt 3)) ^ 2 + (Real.sqrt (2 * Real.sqrt 3)) ^ 2 / 6) =
      (4 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc2 : (Real.sqrt (2 * Real.sqrt 3)) ^ 2 = 2 * Real.sqrt 3 := Real.sq_sqrt (by positivity)
  rw [hc2]
  have hL : 2 / (2 * Real.sqrt 3) + 2 * Real.sqrt 3 / 6 = 2 / Real.sqrt 3 := by
    field_simp; nlinarith
  rw [hL]
  have hR : ((4 / 3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 2 / Real.sqrt 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [this]
  rw [← hR]
  exact Real.sqrt_sq (by positivity)

theorem beta_le_two_div_sqrt_three {β : ℝ} (h : IsBHHConstant β) : β ≤ 2 / Real.sqrt 3 := by
  have hc : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hlim := Beta.tendsto_expectedTourLength_of_isBHHConstant h
  have hb := tendsto_bL hc
  rw [const_L] at hb
  refine le_of_tendsto_of_tendsto hlim hb (eventually_atTop.2 ⟨3, fun n hn => ?_⟩)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  exact div_le_div_of_nonneg_right
    (expectedTourLength_le_L1 hn (one_le_kSeq hc (by omega))) hs.le

theorem beta_le_four_thirds_pow_quarter {β : ℝ} (h : IsBHHConstant β) :
    β ≤ (4 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  have hc : (0 : ℝ) < Real.sqrt (2 * Real.sqrt 3) := Real.sqrt_pos.2 (by positivity)
  have hlim := Beta.tendsto_expectedTourLength_of_isBHHConstant h
  have hb := tendsto_bJ hc
  rw [const_J] at hb
  refine le_of_tendsto_of_tendsto hlim hb (eventually_atTop.2 ⟨3, fun n hn => ?_⟩)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  exact div_le_div_of_nonneg_right
    (expectedTourLength_le_J hn (one_le_kSeq hc (by omega))) hs.le

/-- TSP constant, strip range 1: `5/8 ≤ β ≤ 2/√3`. -/
theorem bhh_bounds_strip_L {β : ℝ} (h : IsBHHConstant β) : 5 / 8 ≤ β ∧ β ≤ 2 / Real.sqrt 3 :=
  ⟨Beta.five_eighths_le_of_tendsto (Beta.tendsto_expectedTourLength_of_isBHHConstant h),
    beta_le_two_div_sqrt_three h⟩

/-- TSP constant, strip range 2: `5/8 ≤ β ≤ (4/3)^(1/4)`. -/
theorem bhh_bounds_strip_J {β : ℝ} (h : IsBHHConstant β) :
    5 / 8 ≤ β ∧ β ≤ (4 / 3 : ℝ) ^ (1 / 4 : ℝ) :=
  ⟨Beta.five_eighths_le_of_tendsto (Beta.tendsto_expectedTourLength_of_isBHHConstant h),
    beta_le_four_thirds_pow_quarter h⟩

end

end BetaStrip

end BHHLean
