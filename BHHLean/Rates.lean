import BHHLean.Main
import BHHLean.Tail.Tail

/-!
# Rates: one-sided bias `E L_n ≥ β √n - C` and the lower tail (`docs/proofs/RATES_scout.md`, B and C)

SKELETON.  Dependency order (see `docs/proofs/SKELETON_R.md`):
1. `p4a_pointwise'`           -- pure real analysis (sorry)
2. `p4a_abstract'`            -- glue from 1 (proved)
3. `integral_binomial_le_of_growth'` -- glue from 2 + binomial moments (proved)
4. `expectedTourLength_cell_ineq'`   -- glue (proved)             [frozen statement 1]
5. `acl_alg'`                 -- pure real algebra (sorry)
6. `acl_key'`                 -- glue from 5 (proved)
7. `beta_le_ratio_add`        -- limit argument (proved)
8. `expectedTourLength_ge_beta_sub`  -- glue                       [frozen statement 2]
9. `lowerTail_tourLength`     -- glue with `Tail.tail_exp`         [frozen statement 3]
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-! ### Step 1-3: sharper binomial bound `E a(N) ≤ a κ + C₁` -/

/-- Pointwise bound (no `κ^{1/4}`, no `C₂`): `a k ≤ a κ + C₁/2 + C₁ (k-μ)²/(2κ)` for `μ ≤ κ`.
Proof: `k ≤ κ` by monotonicity; `k = κ + j`: `a k ≤ a κ + C₁ j/√κ`, `j ≤ k - μ ≤ ((k-μ)²/√κ + √κ)/2`. -/
lemma p4a_pointwise' {a : ℕ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    {κ : ℕ} (hκ : 2 ≤ κ) {μ : ℝ} (hμ : μ ≤ κ) (k : ℕ) :
    a k ≤ a κ + C₁ / 2 + C₁ * ((k : ℝ) - μ) ^ 2 / (2 * κ) := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hs : 0 < Real.sqrt (κ : ℝ) := Real.sqrt_pos.2 hκ0
  have hsq : Real.sqrt (κ : ℝ) ^ 2 = κ := Real.sq_sqrt hκ0.le
  have hextra : 0 ≤ C₁ / 2 + C₁ * ((k : ℝ) - μ) ^ 2 / (2 * κ) := by positivity
  by_cases hkκ : k ≤ κ
  · have := hmono hkκ; linarith
  · rw [not_le] at hkκ
    obtain ⟨j, rfl⟩ : ∃ j, k = κ + j := ⟨k - κ, by omega⟩
    have h1 := hinc κ (by omega) j
    set s := Real.sqrt (κ : ℝ)
    set x : ℝ := ((κ + j : ℕ) : ℝ) - μ with hx
    have hj : (j : ℝ) ≤ x := by rw [hx]; push_cast; linarith
    have h2 : C₁ * j / s ≤ C₁ / 2 + C₁ * x ^ 2 / (2 * κ) := by
      rw [div_le_iff₀ hs]
      have : 2 * s * x ≤ κ + x ^ 2 := by nlinarith [sq_nonneg (s - x)]
      have hxj : C₁ * j * (2 * κ) ≤ C₁ * x * (2 * κ) := by gcongr
      have e : (C₁ / 2 + C₁ * x ^ 2 / (2 * κ)) * s * (2 * κ)
          = C₁ * s * (κ + x ^ 2) := by field_simp
      have : C₁ * j * (2 * κ) ≤ (C₁ / 2 + C₁ * x ^ 2 / (2 * κ)) * s * (2 * κ) := by
        rw [e]
        have h3 : C₁ * x * (2 * κ) = C₁ * s * (2 * s * x) := by rw [← hsq]; ring
        nlinarith [mul_le_mul_of_nonneg_left ‹2 * s * x ≤ κ + x ^ 2› (mul_pos hC₁ hs).le]
      exact le_of_mul_le_mul_right this (by positivity)
    linarith

/-- Abstract weighted sum: `∑ w k a k ≤ a κ + C₁` when `∑ w = 1`, `∑ w k = μ ≤ κ`, variance `≤ κ`. -/
lemma p4a_abstract' {a : ℕ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    {κ : ℕ} (hκ : 2 ≤ κ) {μ : ℝ} (hμ : μ ≤ κ)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1)
    (hw3 : ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 ≤ κ) :
    ∑ k ∈ s, w k * a k ≤ a κ + C₁ := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have key : ∀ k ∈ s, w k * a k ≤ w k * (a κ + C₁ / 2)
      + C₁ / (2 * κ) * (w k * ((k : ℝ) - μ) ^ 2) := by
    intro k _
    have := mul_le_mul_of_nonneg_left (p4a_pointwise' hC₁ hmono hinc hκ hμ k) (hw k)
    calc w k * a k ≤ _ := this
      _ = _ := by field_simp
  calc ∑ k ∈ s, w k * a k
      ≤ ∑ k ∈ s, (w k * (a κ + C₁ / 2) + C₁ / (2 * κ) * (w k * ((k : ℝ) - μ) ^ 2)) :=
        Finset.sum_le_sum key
    _ = (a κ + C₁ / 2) + C₁ / (2 * κ) * ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, ← Finset.mul_sum]; ring
    _ ≤ (a κ + C₁ / 2) + C₁ / (2 * κ) * κ := by
        have := mul_le_mul_of_nonneg_left hw3 (by positivity : 0 ≤ C₁ / (2 * κ))
        linarith
    _ = a κ + C₁ := by field_simp; ring

/-- Sharper P4a: `E a(N) ≤ a κ + C₁` for `N ∼ Bin(n, m⁻²)`, `(κ-1) m² < n ≤ κ m²`. -/
theorem integral_binomial_le_of_growth' {a : ℕ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    {κ n m : ℕ} (hκ : 2 ≤ κ) (hm : 1 ≤ m) (h1 : (κ - 1) * m ^ 2 < n) (h2 : n ≤ κ * m ^ 2) :
    ∫ k, a k ∂(binomial n (cellProb m)) ≤ a κ + C₁ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : 2 ≤ n := by
    have : 1 ≤ (κ - 1) * m ^ 2 := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by positivity))
    omega
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  set p : ℝ := ((m : ℝ) ^ 2)⁻¹ with hp
  have hcp : ((cellProb m : unitInterval) : ℝ) = p := coe_cellProb hm
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hmu : ((r + 2 : ℕ) : ℝ) * p ≤ κ := by
    have h2' : ((r + 2 : ℕ) : ℝ) ≤ κ * (m : ℝ) ^ 2 := by exact_mod_cast h2
    rw [hp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h2'
  set w : ℕ → ℝ := fun k => ((r + 2).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 2 - k) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    have : 0 ≤ 1 - p := by linarith
    simp only [hw]; positivity
  have hsum : ∫ k, a k ∂(binomial (r + 2) (cellProb m)) = ∑ k ∈ Finset.range (r + 3), w k * a k := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcp]; simp [hw, smul_eq_mul]
  have hw1 : ∑ k ∈ Finset.range (r + 3), w k = 1 := by
    have := binW_zeroth (r + 2) p (1 - p)
    simpa [hw] using this
  have hw2 : ∑ k ∈ Finset.range (r + 3), w k * k = ((r + 2 : ℕ) : ℝ) * p := by
    have := binW_first (r + 1) p (1 - p)
    simp only [hw]
    rw [show r + 1 + 1 = r + 2 from rfl] at this
    rw [show r + 1 + 2 = r + 3 from rfl] at this
    rw [this]; simp; left; ring
  have hw2' : ∑ k ∈ Finset.range (r + 3), w k * ((k : ℝ) * ((k : ℝ) - 1))
      = ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ 2 := by
    have := binW_second r p (1 - p)
    simp only [hw]
    rw [this]; simp
  set μ : ℝ := ((r + 2 : ℕ) : ℝ) * p with hμ
  have hw3 : ∑ k ∈ Finset.range (r + 3), w k * ((k : ℝ) - μ) ^ 2 ≤ κ := by
    have e : ∀ k ∈ Finset.range (r + 3), w k * ((k : ℝ) - μ) ^ 2
        = w k * ((k : ℝ) * ((k : ℝ) - 1)) + (1 - 2 * μ) * (w k * k) + μ ^ 2 * w k := by
      intro k _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, hw2',
      ← Finset.mul_sum, ← Finset.mul_sum, hw2, hw1]
    have : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ 2 + (1 - 2 * μ) * μ + μ ^ 2 * 1
        = μ - ((r + 2 : ℕ) : ℝ) * p ^ 2 := by
      simp only [hμ]; push_cast; ring
    rw [this]
    have : 0 ≤ ((r + 2 : ℕ) : ℝ) * p ^ 2 := by positivity
    linarith
  rw [hsum]
  exact p4a_abstract' hC₁ hmono hinc hκ hmu _ w hw0 hw1 hw3

/-- **Frozen statement 1.**  Sharper cell inequality: `a n ≤ m a κ + C m` (no `κ^{1/4}`). -/
theorem expectedTourLength_cell_ineq' : ∃ C : ℝ, 0 < C ∧ ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ,
    1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      expectedTourLength n ≤ m * expectedTourLength κ + C * m := by
  obtain ⟨C₁, hC₁, hinc⟩ := expectedTourLength_add_le
  have hC' : 0 ≤ cellSubaddConst := by unfold cellSubaddConst; positivity
  refine ⟨C₁ + cellSubaddConst, by positivity, fun κ hκ n m hn hm h1 h2 => ?_⟩
  have hP3 := expectedTourLength_le_stratified (m := m) n hm hn
  have hbin := integral_binomial_le_of_growth' hC₁ expectedTourLength_mono hinc hκ hm h1 h2
  have hmul := mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith [hP3, hmul]

/-! ### Step 5-8: ACL with the sharper cell inequality, then the bias bound -/

/-- Algebra: `(g t + D)/s ≤ g + 2C/x + 2D/t` for `t = √x`, `s = √(x-1)`, `0 ≤ g ≤ C`, `D ≥ 0`, `x ≥ 2`. -/
lemma acl_alg' (x t s g C D : ℝ) (ht : 0 < t) (ht2 : t ^ 2 = x) (hs : 0 < s)
    (hs2 : s ^ 2 = x - 1) (hx : 2 ≤ x) (hg0 : 0 ≤ g) (hgC : g ≤ C) (hD : 0 ≤ D) :
    (g * t + D) / s ≤ g + 2 * C / x + 2 * D / t := by
  have hC : 0 ≤ C := le_trans hg0 hgC
  have hx0 : 0 < x := by linarith
  have hts : t ≤ 2 * s := by
    by_contra h
    push Not at h
    have : (2 * s) ^ 2 < t ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    nlinarith
  have hA : D ≤ 2 * D / t * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith [mul_nonneg hD (sub_nonneg.2 hts)]
  have hd : (t - s) * t ^ 2 ≤ 2 * s := by
    have h1 : (t - s) * (t + s) = 1 := by nlinarith
    have h2 : t ^ 2 ≤ 2 * s * (t + s) := by nlinarith
    have h3 : (t - s) * t ^ 2 ≤ (t - s) * (2 * s * (t + s)) :=
      mul_le_mul_of_nonneg_left h2 (by nlinarith)
    nlinarith
  have hts' : s ≤ t := by nlinarith
  have hB : g * t ≤ (g + 2 * C / x) * s := by
    have h1 : g * (t - s) ≤ C * (t - s) := mul_le_mul_of_nonneg_right hgC (by linarith)
    have h2 : C * (t - s) ≤ 2 * C / x * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx0, ← ht2]
      nlinarith [mul_le_mul_of_nonneg_left hd hC]
    nlinarith
  rw [div_le_iff₀ hs]
  nlinarith

/-- ACL with the cell inequality `a n ≤ m a κ + C₃ m`: `g n ≤ g κ + 2 C₂/κ + 2 C₃/√κ` for `n ≥ 4 κ³`. -/
lemma acl_key' (a : ℕ → ℝ) (C₃ c₀ C₂ : ℝ) (hC₃ : 0 ≤ C₃) (hc₀ : 0 < c₀)
    (hup : ∀ n : ℕ, 1 ≤ n → a n / Real.sqrt n ≤ C₂)
    (hlow : ∀ n : ℕ, 2 ≤ n → c₀ ≤ a n / Real.sqrt n)
    (hcell : ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      a n ≤ m * a κ + C₃ * m)
    (κ n : ℕ) (hκ : 2 ≤ κ) (hn : 4 * κ ^ 3 ≤ n) :
    a n / Real.sqrt n ≤ a κ / Real.sqrt κ + 2 * C₂ / κ + 2 * C₃ / Real.sqrt κ := by
  obtain ⟨m, hm1, hm2, hm3⟩ := acl_cover κ n hκ hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ κ ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have H := hcell κ hκ n m hn1 hm1 hm2 hm3
  have hκr : (2:ℝ) ≤ κ := by exact_mod_cast hκ
  have hκpos : (0:ℝ) < κ := by linarith
  set t : ℝ := Real.sqrt κ with htdef
  have ht : 0 < t := Real.sqrt_pos.2 hκpos
  have ht2 : t ^ 2 = κ := Real.sq_sqrt hκpos.le
  set s : ℝ := Real.sqrt ((κ : ℝ) - 1) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = (κ : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hmr : (0:ℝ) < m := by exact_mod_cast hm1
  have hms : (m:ℝ) * s ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have hc : ((κ - 1 : ℕ) : ℝ) = (κ:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have : (((κ - 1) * m ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm2.le
    push_cast [hc] at this
    nlinarith
  have haκ : 0 < a κ := by
    have := hlow κ hκ
    rw [le_div_iff₀ ht] at this
    have := mul_pos hc₀ ht
    linarith
  have hg0 : 0 ≤ a κ / t := div_nonneg haκ.le ht.le
  have hgC : a κ / t ≤ C₂ := hup κ (by omega)
  have hP : 0 ≤ a κ + C₃ := by positivity
  have h1 : a n ≤ m * (a κ + C₃) := by nlinarith
  have h2 : a n / Real.sqrt n ≤ (a κ + C₃) / s := by
    rw [div_le_div_iff₀ hsn hs]
    calc a n * s ≤ m * (a κ + C₃) * s := mul_le_mul_of_nonneg_right h1 hs.le
      _ = (m * s) * (a κ + C₃) := by ring
      _ ≤ Real.sqrt n * (a κ + C₃) := mul_le_mul_of_nonneg_right hms hP
      _ = (a κ + C₃) * Real.sqrt n := by ring
  refine h2.trans ?_
  have := acl_alg' κ t s (a κ / t) C₂ C₃ ht ht2 hs hs2 hκr hg0 hgC hC₃
  have e : a κ / t * t = a κ := by field_simp
  rw [e] at this
  exact this

/-- Limit step: if `a n/√n → β` then `β ≤ g κ + 2 C₂/κ + 2 C₃/√κ` for every `κ ≥ 2`. -/
lemma beta_le_ratio_add {a : ℕ → ℝ} {β C₂ C₃ : ℝ}
    (hlim : Tendsto (fun n : ℕ => a n / Real.sqrt n) atTop (𝓝 β)) {κ : ℕ}
    (h : ∀ n : ℕ, 4 * κ ^ 3 ≤ n →
      a n / Real.sqrt n ≤ a κ / Real.sqrt κ + 2 * C₂ / κ + 2 * C₃ / Real.sqrt κ) :
    β ≤ a κ / Real.sqrt κ + 2 * C₂ / κ + 2 * C₃ / Real.sqrt κ := by
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (4 * κ ^ 3)] with n hn using h n hn

/-- **Frozen statement 2.**  One-sided bias: `E L_n ≥ β √n - C` for all `n` (any `β` that is the
limit of `E L_n/√n`; `β` from `exists_tendsto_expectedTourLength_div_sqrt`). -/
theorem expectedTourLength_ge_beta_sub {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, β * Real.sqrt n - C ≤ expectedTourLength n := by
  obtain ⟨C₂, hC₂, hup⟩ := expectedTourLength_le_sqrt
  obtain ⟨C', hC', hcell⟩ := expectedTourLength_cell_ineq'
  have hup' : ∀ n : ℕ, 1 ≤ n → expectedTourLength n / Real.sqrt n ≤ C₂ := fun n hn => by
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [div_le_iff₀ hs]; exact hup n
  have hβC : β ≤ C₂ := by
    refine le_of_tendsto hβ ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using hup' n hn
  refine ⟨3 * C₂ + 2 * C', by positivity, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [expectedTourLength_zero]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_sub]
      linarith
    · simp [expectedTourLength_one]; linarith
  · have hκr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hs0 : 0 < Real.sqrt (n : ℝ) := by linarith
    have key := beta_le_ratio_add (C₂ := C₂) (C₃ := C') hβ (κ := n) fun m hm =>
      acl_key' expectedTourLength C' bhhLower C₂ hC'.le bhhLower_pos hup'
        (fun k hk => by
          have hk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
          rw [le_div_iff₀ hk0]; exact expectedTourLength_ge k hk)
        hcell n m hn hm
    have e1 : 2 * C₂ / (n : ℝ) ≤ 2 * C₂ / Real.sqrt n := by
      apply div_le_div_of_nonneg_left (by positivity) hs0
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)]
    have e2 : 2 * C₂ / Real.sqrt n ≤ 2 * C₂ := by
      rw [div_le_iff₀ hs0]; nlinarith
    have h3 : β * Real.sqrt n ≤ expectedTourLength n + 2 * C₂ / Real.sqrt n * Real.sqrt n / Real.sqrt n * 0
        + (2 * C₂ / n + 2 * C' / Real.sqrt n) * Real.sqrt n := by
      have := mul_le_mul_of_nonneg_right key hs0.le
      have e : expectedTourLength n / Real.sqrt n * Real.sqrt n = expectedTourLength n := by
        field_simp
      nlinarith
    have e3 : 2 * C' / Real.sqrt n * Real.sqrt n = 2 * C' := by field_simp
    have e4 : 2 * C₂ / (n : ℝ) * Real.sqrt n ≤ 2 * C₂ := by
      calc _ ≤ 2 * C₂ / Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right e1 hs0.le
        _ = 2 * C₂ := by field_simp
    nlinarith

/-! ### Step 9: lower tail -/

/-- **Frozen statement 3.**  Lower tail below `β √n - C`: exponential, uniform in `n ≥ 2`, `t ≥ 0`. -/
theorem lowerTail_tourLength {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 ≤ t →
      (unitSquarePi n).real {x | euclidTourLength x ≤ β * Real.sqrt n - C - t}
        ≤ K * Real.exp (-t / K) := by
  obtain ⟨C, hC, hbias⟩ := expectedTourLength_ge_beta_sub hβ
  obtain ⟨K, hK, htail⟩ := Tail.tail_exp
  have hμ : unitSquareMeasure unitSquareᶜ = 0 := by
    rw [← Dens.dens_one]; exact Dens.dens_compl _
  refine ⟨C, K, hC, hK, fun n hn t ht => ?_⟩
  refine le_trans (measureReal_mono ?_) (htail unitSquareMeasure hμ hn ht)
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  have h := hbias n
  have : expectedTourLength n = ∫ y, euclidTourLength y ∂(Measure.pi fun _ : Fin n => unitSquareMeasure) := rfl
  rw [← this]
  rw [abs_of_nonpos (by linarith)]
  linarith

end

end BHHLean
