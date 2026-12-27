import BHHLean.Growth
import BHHLean.Stratify

/-!
# P4: the binomial inequality (star) (M4 §2.5)

SKELETON v2.  Two steps:
* `integral_binomial_le_of_growth`: PURE PROBABILITY, abstract in `a : ℕ → ℝ` (monotone, increments
  `≤ C₁/√k`, `a k ≤ C₂ √k`).  `E a(N) ≤ a κ + (C₁+C₂) κ^{1/4}` for `N ∼ Bin(n, m⁻²)` with
  `(κ-1) m² < n ≤ κ m²` (Chebyshev with `q = κ^{3/4}`, `P(N > κ+q) ≤ κ^{-1/2}`, Cauchy–Schwarz on
  the bad event).
* `expectedTourLength_cell_ineq` (P4 proper): glue with P2 and the P3 consequence.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-! ### Elementary helpers for P4a -/

section P4aAux

lemma binW_zeroth (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * y ^ (n - k) = (x + y) ^ n := by
  rw [add_pow]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma binW_first (r : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range (r + 2), ((r + 1).choose k : ℝ) * x ^ k * y ^ (r + 1 - k) * (k : ℝ)
      = (r + 1) * x * (x + y) ^ r := by
  rw [Finset.sum_range_succ' _ (r + 1)]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have : ∀ j ∈ Finset.range (r + 1),
      ((r + 1).choose (j + 1) : ℝ) * x ^ (j + 1) * y ^ (r + 1 - (j + 1)) * ((j + 1 : ℕ) : ℝ)
        = (r + 1) * x * ((r.choose j : ℝ) * x ^ j * y ^ (r - j)) := by
    intro j _
    have h := Nat.add_one_mul_choose_eq r j
    have h' : ((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ)
        = ((r + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.add_sub_add_right]
    push_cast at h' ⊢
    linear_combination (-(x ^ (j + 1) * y ^ (r - j))) * h'
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, binW_zeroth]

lemma binW_second (r : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range (r + 3), ((r + 2).choose k : ℝ) * x ^ k * y ^ (r + 2 - k)
        * ((k : ℝ) * ((k : ℝ) - 1)) = (r + 2) * (r + 1) * x ^ 2 * (x + y) ^ r := by
  rw [Finset.sum_range_succ' _ (r + 2), Finset.sum_range_succ' _ (r + 1)]
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, add_zero, sub_self]
  have : ∀ j ∈ Finset.range (r + 1),
      ((r + 2).choose (j + 1 + 1) : ℝ) * x ^ (j + 1 + 1) * y ^ (r + 2 - (j + 1 + 1))
        * (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1))
        = (r + 2) * (r + 1) * x ^ 2 * ((r.choose j : ℝ) * x ^ j * y ^ (r - j)) := by
    intro j _
    have h1 := Nat.add_one_mul_choose_eq (r + 1) (j + 1)
    have h2 := Nat.add_one_mul_choose_eq r j
    have h1' : ((r + 1 + 1 : ℕ) : ℝ) * ((r + 1).choose (j + 1) : ℝ)
        = ((r + 2).choose (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2' : ((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ)
        = ((r + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : r + 2 - (j + 1 + 1) = r - j := by omega
    rw [e]
    push_cast at h1' h2' ⊢
    have hc : ((r + 2).choose (j + 2) : ℝ) * ((j : ℝ) + 2) * ((j : ℝ) + 1)
        = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.choose j : ℝ) := by
      have a1 : ((r + 2).choose (j + 1 + 1) : ℝ) * ((j : ℝ) + 1 + 1)
          = ((r : ℝ) + 1 + 1) * ((r + 1).choose (j + 1) : ℝ) := h1'.symm
      calc ((r + 2).choose (j + 2) : ℝ) * ((j : ℝ) + 2) * ((j : ℝ) + 1)
          = (((r + 2).choose (j + 1 + 1) : ℝ) * ((j : ℝ) + 1 + 1)) * ((j : ℝ) + 1) := by
            ring_nf
        _ = ((r : ℝ) + 1 + 1) * (((r + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)) := by
            rw [a1]; ring
        _ = _ := by rw [← h2']; ring
    have : x ^ (j + 1 + 1) = x ^ 2 * x ^ j := by ring
    rw [this]
    have e2 : ((j : ℝ) + 1 + 1 - 1) = (j : ℝ) + 1 := by ring
    rw [e2]
    calc _ = (((r + 2).choose (j + 2) : ℝ) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) * (x ^ 2 * x ^ j * y ^ (r - j)) := by
          ring_nf
      _ = _ := by rw [hc]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, binW_zeroth]

lemma p4a_pointwise {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    (hup : ∀ k : ℕ, a k ≤ C₂ * Real.sqrt k)
    {κ : ℕ} (hκ : 2 ≤ κ) {t μ : ℝ} (ht : 0 < t) (ht4 : t ^ 4 = κ) (hμ : μ ≤ κ) (k : ℕ) :
    a k ≤ (a κ + C₁ * t) + C₂ * ((k : ℝ) + ((k : ℝ) - μ) ^ 2) / (2 * t ^ 3) := by
  have ht3 : 0 < t ^ 3 := by positivity
  have hB : 0 ≤ a κ + C₁ * t := by have := hnn κ; positivity
  have hextra : 0 ≤ C₂ * ((k : ℝ) + ((k : ℝ) - μ) ^ 2) / (2 * t ^ 3) := by positivity
  by_cases hk : (k : ℝ) ≤ κ + t ^ 3
  · have : a k ≤ a κ + C₁ * t := by
      by_cases hkκ : k ≤ κ
      · have := hmono hkκ; linarith [mul_pos hC₁ ht]
      · rw [not_le] at hkκ
        obtain ⟨j, rfl⟩ : ∃ j, k = κ + j := ⟨k - κ, by omega⟩
        have h1 := hinc κ (by omega) j
        have hs : Real.sqrt (κ : ℝ) = t ^ 2 := by
          rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        rw [hs] at h1
        have hj : (j : ℝ) ≤ t ^ 3 := by push_cast at hk; linarith
        have : C₁ * j / t ^ 2 ≤ C₁ * t := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hj hC₁.le]
        linarith
    linarith
  · rw [not_le] at hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := hup k
    have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0
    have h2 : 2 * Real.sqrt k * t ^ 3 ≤ k + t ^ 6 := by
      nlinarith [sq_nonneg (Real.sqrt k - t ^ 3)]
    have h3 : t ^ 6 ≤ ((k : ℝ) - μ) ^ 2 := by
      have : t ^ 3 ≤ (k : ℝ) - μ := by linarith
      calc t ^ 6 = (t ^ 3) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ ht3.le this 2
    have h4 : Real.sqrt k ≤ ((k : ℝ) + ((k : ℝ) - μ) ^ 2) / (2 * t ^ 3) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc a k ≤ C₂ * Real.sqrt k := h1
      _ ≤ C₂ * (((k : ℝ) + ((k : ℝ) - μ) ^ 2) / (2 * t ^ 3)) := by gcongr
      _ = C₂ * ((k : ℝ) + ((k : ℝ) - μ) ^ 2) / (2 * t ^ 3) := by ring
      _ ≤ _ := by linarith

lemma p4a_abstract {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    (hup : ∀ k : ℕ, a k ≤ C₂ * Real.sqrt k)
    {κ : ℕ} (hκ : 2 ≤ κ) {t μ : ℝ} (ht : 0 < t) (ht4 : t ^ 4 = κ) (hμ : μ ≤ κ)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1)
    (hw2 : ∑ k ∈ s, w k * k = μ) (hw3 : ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 ≤ κ) :
    ∑ k ∈ s, w k * a k ≤ a κ + (C₁ + C₂) * t := by
  have ht3 : 0 < t ^ 3 := by positivity
  have key : ∀ k ∈ s, w k * a k ≤ w k * (a κ + C₁ * t)
      + C₂ / (2 * t ^ 3) * (w k * k + w k * ((k : ℝ) - μ) ^ 2) := by
    intro k _
    have := p4a_pointwise hC₁ hC₂ hnn hmono hinc hup hκ ht ht4 hμ k
    have h := mul_le_mul_of_nonneg_left this (hw k)
    calc w k * a k ≤ _ := h
      _ = _ := by field_simp
  calc ∑ k ∈ s, w k * a k
      ≤ ∑ k ∈ s, (w k * (a κ + C₁ * t)
        + C₂ / (2 * t ^ 3) * (w k * k + w k * ((k : ℝ) - μ) ^ 2)) := Finset.sum_le_sum key
    _ = (a κ + C₁ * t) + C₂ / (2 * t ^ 3) * (μ + ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, ← Finset.mul_sum,
          Finset.sum_add_distrib, hw2]; ring
    _ ≤ (a κ + C₁ * t) + C₂ / (2 * t ^ 3) * (t ^ 4 + t ^ 4) := by
        have : μ + ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 ≤ t ^ 4 + t ^ 4 := by
          rw [ht4]; linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C₂ / (2 * t ^ 3))
        linarith
    _ = a κ + (C₁ + C₂) * t := by field_simp; ring

end P4aAux

/-- **P4a (abstract binomial bound).**  For `a ≥ 0` monotone with `a(k+j) ≤ a k + C₁ j/√k` (`k ≥ 1`)
and `a k ≤ C₂ √k`, and `N ∼ Bin(n, m⁻²)` with `(κ-1) m² < n ≤ κ m²`, `κ ≥ 2`, `m ≥ 1`:
`E a(N) ≤ a κ + (C₁ + C₂) κ^{1/4}`. -/
theorem integral_binomial_le_of_growth {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j / Real.sqrt k)
    (hup : ∀ k : ℕ, a k ≤ C₂ * Real.sqrt k)
    {κ n m : ℕ} (hκ : 2 ≤ κ) (hm : 1 ≤ m) (h1 : (κ - 1) * m ^ 2 < n) (h2 : n ≤ κ * m ^ 2) :
    ∫ k, a k ∂(binomial n (cellProb m)) ≤ a κ + (C₁ + C₂) * (κ : ℝ) ^ (1 / 4 : ℝ) := by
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
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have ht : 0 < (κ : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hκ0 _
  have ht4 : ((κ : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  rw [hsum]
  exact p4a_abstract hC₁ hC₂ hnn hmono hinc hup hκ ht ht4 hmu _ w hw0 hw1 hw2 hw3

/-- **P4 (binomial inequality (star)).**  There is an absolute `C₃ > 0` such that for all integers
`κ ≥ 2`, `n, m ≥ 1` with `(κ-1) m² < n ≤ κ m²`:
`a n ≤ m a κ + C₃ m κ^{1/4}` (`C₃ = C₁ + C₂ + C'`). -/
theorem expectedTourLength_cell_ineq : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ,
    1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      expectedTourLength n ≤
        m * expectedTourLength κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hinc⟩ := expectedTourLength_add_le
  obtain ⟨C₂, hC₂, hup⟩ := expectedTourLength_le_sqrt
  have hC' : 0 ≤ cellSubaddConst := by unfold cellSubaddConst; positivity
  refine ⟨C₁ + C₂ + cellSubaddConst, by positivity, fun κ hκ n m hn hm h1 h2 => ?_⟩
  have hP3 := expectedTourLength_le_stratified (m := m) n hm hn
  have hbin := integral_binomial_le_of_growth hC₁ hC₂ expectedTourLength_nonneg
    expectedTourLength_mono hinc hup hκ hm h1 h2
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ κ)) (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hbin hm0
  have hC'm : cellSubaddConst * m ≤ cellSubaddConst * m * (κ : ℝ) ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hκ1
  nlinarith [hP3, hmul, hC'm]

end

end BHHLean
