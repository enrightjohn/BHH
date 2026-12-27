import BHHLean.RandMST.Strat
import BHHLean.Binomial

/-!
# Random Euclidean MST, binomial step (R1 §2.6 "Binomial", `hcell` of `tendsto_of_cell_ineq`)

SKELETON.  Replaces P4a: the global Lipschitz bound (`expectedMST_lipschitz`) makes a monotone
`a` and a "bad event" unnecessary.  `N ∼ Bin(n, m⁻²)`, `(κ-1) m² < n ≤ κ m²`: `μ = E N ∈ (κ-1, κ]`,
`Var N ≤ κ`, `E(N-κ)² ≤ κ + 1`, `|y| ≤ (√κ + y²/√κ)/2` gives `E|N-κ| ≤ √κ + 1/2`, so
`E a(N) ≤ a κ + 2 C_L`.  Reuse `binW_zeroth/first/second` and `map_card_pi_eq_binomial`.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-- **Binomial bound (abstract).** `a` globally Lipschitz in the sense of `expectedMST_lipschitz`:
`E a(N) ≤ a κ + 2 C_L` for `N ∼ Bin(n, m⁻²)`, `κ ≥ 2`, `m ≥ 1`, `(κ-1) m² < n ≤ κ m²`. -/
theorem integral_binomial_le_of_lipschitz {a : ℕ → ℝ} {C_L : ℝ} (hCL : 0 < C_L)
    (hlip : ∀ N κ : ℕ, 2 ≤ κ → |a N - a κ| ≤ C_L * |(N : ℝ) - κ| / Real.sqrt κ)
    {κ n m : ℕ} (hκ : 2 ≤ κ) (hm : 1 ≤ m) (h1 : (κ - 1) * m ^ 2 < n) (h2 : n ≤ κ * m ^ 2) :
    ∫ k, a k ∂(binomial n (cellProb m)) ≤ a κ + 2 * C_L := by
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
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hmu : ((r + 2 : ℕ) : ℝ) * p ≤ κ := by
    have h2' : ((r + 2 : ℕ) : ℝ) ≤ κ * (m : ℝ) ^ 2 := by exact_mod_cast h2
    rw [hp, ← div_eq_mul_inv, div_le_iff₀ hm2]; exact h2'
  have hmu' : (κ : ℝ) - 1 < ((r + 2 : ℕ) : ℝ) * p := by
    have h1' : ((κ - 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 < ((r + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega)] at h1'
    rw [hp, ← div_eq_mul_inv, lt_div_iff₀ hm2]; push_cast at h1' ⊢; linarith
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
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  -- second moment about κ
  have hS : ∑ k ∈ Finset.range (r + 3), w k * ((k : ℝ) - κ) ^ 2 ≤ κ + 1 := by
    have e : ∀ k ∈ Finset.range (r + 3), w k * ((k : ℝ) - κ) ^ 2
        = w k * ((k : ℝ) * ((k : ℝ) - 1)) + (1 - 2 * κ) * (w k * k) + (κ : ℝ) ^ 2 * w k := by
      intro k _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, hw2',
      ← Finset.mul_sum, ← Finset.mul_sum, hw2, hw1]
    have : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ 2 + (1 - 2 * κ) * μ + (κ : ℝ) ^ 2 * 1
        = (μ - κ) ^ 2 + μ - ((r + 2 : ℕ) : ℝ) * p ^ 2 := by
      simp only [hμ]; push_cast; ring
    rw [this]
    have : 0 ≤ ((r + 2 : ℕ) : ℝ) * p ^ 2 := by positivity
    nlinarith
  have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ0
  have hsq2 : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0.le
  -- pointwise bound
  have pw : ∀ k : ℕ, a k ≤ a κ + C_L / 2 * (1 + ((k : ℝ) - κ) ^ 2 / κ) := by
    intro k
    have h := hlip k κ hκ
    have h' : a k - a κ ≤ C_L * |(k : ℝ) - κ| / Real.sqrt κ := (le_abs_self _).trans h
    have hy : C_L * |(k : ℝ) - κ| / Real.sqrt κ ≤ C_L / 2 * (1 + ((k : ℝ) - κ) ^ 2 / κ) := by
      rw [div_le_iff₀ hsq]
      have key : |(k : ℝ) - κ| * (2 * Real.sqrt κ) ≤ κ * (1 + ((k : ℝ) - κ) ^ 2 / κ) := by
        have : κ * (1 + ((k : ℝ) - κ) ^ 2 / κ) = κ + ((k : ℝ) - κ) ^ 2 := by
          field_simp
        rw [this]
        nlinarith [sq_nonneg (|(k : ℝ) - κ| - Real.sqrt κ), sq_abs ((k : ℝ) - κ)]
      have key2 : 2 * |(k : ℝ) - κ| ≤ Real.sqrt κ * (1 + ((k : ℝ) - κ) ^ 2 / κ) := by
        refine le_of_mul_le_mul_right ?_ hsq
        have e : Real.sqrt κ * (1 + ((k : ℝ) - κ) ^ 2 / κ) * Real.sqrt κ
            = κ * (1 + ((k : ℝ) - κ) ^ 2 / κ) := by
          linear_combination (1 + ((k : ℝ) - κ) ^ 2 / κ) * hsq2
        rw [e]; linarith [key]
      nlinarith [mul_le_mul_of_nonneg_left key2 hCL.le]
    linarith
  rw [hsum]
  calc ∑ k ∈ Finset.range (r + 3), w k * a k
      ≤ ∑ k ∈ Finset.range (r + 3), (w k * (a κ + C_L / 2)
          + C_L / (2 * κ) * (w k * ((k : ℝ) - κ) ^ 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have := mul_le_mul_of_nonneg_left (pw k) (hw0 k)
        calc w k * a k ≤ _ := this
          _ = _ := by field_simp; ring
    _ = (a κ + C_L / 2) + C_L / (2 * κ) * ∑ k ∈ Finset.range (r + 3), w k * ((k : ℝ) - κ) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, ← Finset.mul_sum]; ring
    _ ≤ (a κ + C_L / 2) + C_L / (2 * κ) * (κ + 1) := by
        gcongr
    _ ≤ a κ + 2 * C_L := by
        have : C_L / (2 * κ) * (κ + 1) = C_L / 2 + C_L / (2 * κ) := by field_simp
        have h3 : C_L / (2 * κ) ≤ C_L / 2 := by
          apply div_le_div_of_nonneg_left hCL.le (by norm_num)
          have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
          linarith
        linarith

/-- **`hcell` for ACL (R1 §2.6).** `a n ≤ m a κ + C₃ m κ^{1/4}` whenever `κ ≥ 2`,
`(κ-1) m² < n ≤ κ m²`: exactly the hypothesis of `tendsto_of_cell_ineq`. -/
theorem expectedMST_cell_ineq : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ,
    1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      expectedMST n ≤ m * expectedMST κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C_L, hCL, hlip⟩ := expectedMST_lipschitz
  have hC' : 0 ≤ mstCellConst := by unfold mstCellConst; positivity
  refine ⟨2 * C_L + mstCellConst, by positivity, fun κ hκ n m hn hm h1 h2 => ?_⟩
  have hP3 := expectedMST_le_stratified (m := m) n hm hn
  have hbin := integral_binomial_le_of_lipschitz hCL hlip hκ hm h1 h2
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ κ)) (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hbin hm0
  have hC'm : (2 * C_L + mstCellConst) * m ≤ (2 * C_L + mstCellConst) * m * (κ : ℝ) ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_right (by positivity) hκ1
  nlinarith [hP3, hmul, hC'm]

end

end BHHLean
