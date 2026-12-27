import BHHLean.Dim.Defs
import BHHLean.Dim.Growth
import BHHLean.Dim.Stratify
import BHHLean.Binomial

/-!
# P4: the binomial inequality (star) in dimension `d` (D1 §1.6, HÖLDER-FREE route)

SKELETON.  `N ∼ Bin(n, m^{-d})`, `(κ-1) m^d < n ≤ κ m^d`, `μ = E N = n/m^d ∈ (κ-1, κ]`,
`Var N ≤ μ ≤ κ`.  Error exponent `ν = α - θ = 1 - 3/(2d)` with `θ = 1/(2d)` (`errExp d`).

CORRECTION to D1 §1.6 (as instructed): D1 uses Hölder (`p = 1/α`, `q = d`) for the bad event.
A purely POINTWISE bound suffices and keeps the 2D proof architecture (only the first two moments of
`N` are used, no Hölder / Jensen).  With `q = κ^{3/4}`, `λ = q² = κ^{3/2}`, weighted AM-GM
`k^α ≤ α k λ^{α-1} + (1-α) λ^α` and, on `k ≥ κ + q` (`(k-μ)² ≥ λ`),
`k^α ≤ λ^{α-1} (α k + (1-α)(k-μ)²)`.  Hence for ALL `k ∈ ℕ`

  `a k ≤ (a κ + C₁ κ^ν) + C₂ κ^{(3/2)(α-1)} (α k + (1-α)(k-μ)²)`            (`p4a_pointwise`)

(for `k ≤ κ + q`: `a k ≤ a κ + C₁ q κ^{-1/d} = a κ + C₁ κ^{3/4-1/d}` and `3/4 - 1/d ≤ ν` iff `d ≥ 2`;
the extra term is `≥ 0`).  Summing against the binomial weights,
`E[α N + (1-α)(N-μ)²] ≤ α μ + (1-α) κ ≤ κ`, and `κ · κ^{(3/2)(α-1)} = κ^ν`
(`(3/2)(α-1) + 1 = 1 - 3/(2d) = ν`).  At `d = 2` this is exactly the 2D `p4a_pointwise` (`t = κ^{1/4}`).
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- The error exponent `ν = α - θ = (d-1)/d - 1/(2d)` (`θ = 1/(2d)`); `ν = 1/4` at `d = 2`. -/
def errExp (d : ℕ) : ℝ := alpha d - 1 / (2 * (d : ℝ))

lemma errExp_nonneg (hd : 2 ≤ d) : 0 ≤ errExp d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  unfold errExp alpha
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `κ^ν ≥ 1` for `κ ≥ 1`, `d ≥ 2`. -/
lemma one_le_rpow_errExp (hd : 2 ≤ d) {κ : ℕ} (hκ : 1 ≤ κ) : 1 ≤ (κ : ℝ) ^ errExp d :=
  Real.one_le_rpow (by exact_mod_cast hκ) (errExp_nonneg hd)

/-- The exponent identity `(3/2)(α-1) + 1 = ν`. -/
lemma errExp_eq (hd : 1 ≤ d) : (3 / 2 : ℝ) * (alpha d - 1) + 1 = errExp d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold errExp alpha
  field_simp
  ring

/-- **P4a pointwise (Hölder-free).**  See the module docstring.  `μ ≤ κ` is the only hypothesis on
`μ` (no lower bound is needed). -/
lemma p4a_pointwise (hd : 2 ≤ d) {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j * (k : ℝ) ^ (-(1 / (d : ℝ))))
    (hup : ∀ k : ℕ, a k ≤ C₂ * (k : ℝ) ^ alpha d)
    {κ : ℕ} (hκ : 2 ≤ κ) {μ : ℝ} (hμ : μ ≤ κ) (k : ℕ) :
    a k ≤ (a κ + C₁ * (κ : ℝ) ^ errExp d) +
      C₂ * (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) *
        (alpha d * k + (1 - alpha d) * ((k : ℝ) - μ) ^ 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hκr : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  have hα0 : 0 < alpha d := alpha_pos hd
  have hα1 : alpha d < 1 := alpha_lt_one (by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set B : ℝ := a κ + C₁ * (κ : ℝ) ^ errExp d with hB
  have hKn : 0 ≤ C₂ * (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) :=
    mul_nonneg hC₂.le (Real.rpow_nonneg hκ0.le _)
  have hB0 : 0 ≤ B := by
    have := hnn κ
    have : 0 ≤ C₁ * (κ : ℝ) ^ errExp d := mul_nonneg hC₁.le (Real.rpow_nonneg hκ0.le _)
    linarith
  have hex : 0 ≤ C₂ * (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) *
      (alpha d * k + (1 - alpha d) * ((k : ℝ) - μ) ^ 2) :=
    mul_nonneg hKn (by have : 0 ≤ 1 - alpha d := by linarith
                       positivity)
  set q : ℝ := (κ : ℝ) ^ (3 / 4 : ℝ) with hq
  set lam : ℝ := (κ : ℝ) ^ (3 / 2 : ℝ) with hlam
  have hq0 : 0 < q := Real.rpow_pos_of_pos hκ0 _
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hκ0 _
  have hq2 : q ^ 2 = lam := by
    rw [hq, hlam, ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have hexp : (3 / 4 : ℝ) + -(1 / (d : ℝ)) ≤ errExp d := by
    have e1 : 1 / (2 * (d : ℝ)) = (1 / (d : ℝ)) / 2 := by field_simp
    have hinv : 1 / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith
    unfold errExp
    rw [alpha_eq_one_sub (by omega), e1]
    linarith
  by_cases hk : (k : ℝ) ≤ κ + q
  · -- near `κ`: monotone / increment bound
    have hBk : a k ≤ B := by
      by_cases hkκ : k ≤ κ
      · have := hmono hkκ
        have : 0 ≤ C₁ * (κ : ℝ) ^ errExp d := mul_nonneg hC₁.le (Real.rpow_nonneg hκ0.le _)
        linarith
      · rw [not_le] at hkκ
        obtain ⟨j, rfl⟩ : ∃ j, k = κ + j := ⟨k - κ, by omega⟩
        have h1 := hinc κ (by omega) j
        have hj : (j : ℝ) ≤ q := by push_cast at hk; linarith
        have h2 : C₁ * j * (κ : ℝ) ^ (-(1 / (d : ℝ))) ≤ C₁ * (κ : ℝ) ^ errExp d := by
          have h3 : (j : ℝ) * (κ : ℝ) ^ (-(1 / (d : ℝ))) ≤ (κ : ℝ) ^ errExp d := by
            calc (j : ℝ) * (κ : ℝ) ^ (-(1 / (d : ℝ))) ≤ q * (κ : ℝ) ^ (-(1 / (d : ℝ))) :=
                  mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hκ0.le _)
              _ = (κ : ℝ) ^ ((3 / 4 : ℝ) + -(1 / (d : ℝ))) := by
                  rw [hq, Real.rpow_add hκ0]
              _ ≤ (κ : ℝ) ^ errExp d := Real.rpow_le_rpow_of_exponent_le hκ1 hexp
          calc C₁ * j * (κ : ℝ) ^ (-(1 / (d : ℝ))) = C₁ * ((j : ℝ) * (κ : ℝ) ^ (-(1 / (d : ℝ)))) := by ring
            _ ≤ C₁ * (κ : ℝ) ^ errExp d := mul_le_mul_of_nonneg_left h3 hC₁.le
        linarith
    linarith
  · -- far from `κ`: AM-GM
    rw [not_le] at hk
    have hBk : a k ≤ C₂ * (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) *
        (alpha d * k + (1 - alpha d) * ((k : ℝ) - μ) ^ 2) := by
      have hkμ : q ≤ (k : ℝ) - μ := by linarith
      have hsq : lam ≤ ((k : ℝ) - μ) ^ 2 := by
        rw [← hq2]; exact pow_le_pow_left₀ hq0.le hkμ 2
      have hkpos : 0 < (k : ℝ) := by linarith
      have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := alpha d) (w₂ := 1 - alpha d)
        (p₁ := (k : ℝ) / lam) (p₂ := 1) hα0.le (by linarith) (by positivity) zero_le_one
        (by ring)
      rw [Real.div_rpow hkpos.le hlam0.le, Real.one_rpow, mul_one, mul_one] at hw
      have hlamα : lam ^ alpha d = lam ^ (alpha d - 1) * lam := by
        rw [Real.rpow_sub_one hlam0.ne']; field_simp
      have hkα : (k : ℝ) ^ alpha d ≤ lam ^ (alpha d - 1) * (alpha d * k + (1 - alpha d) * lam) := by
        have hlp : 0 < lam ^ alpha d := Real.rpow_pos_of_pos hlam0 _
        rw [div_le_iff₀ hlp] at hw
        calc (k : ℝ) ^ alpha d ≤ (alpha d * ((k : ℝ) / lam) + (1 - alpha d)) * lam ^ alpha d := hw
          _ = lam ^ (alpha d - 1) * (alpha d * k + (1 - alpha d) * lam) := by
              rw [hlamα]; field_simp
      have hlexp : lam ^ (alpha d - 1) = (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) := by
        rw [hlam, ← Real.rpow_mul hκ0.le]
      have hl0 : 0 ≤ lam ^ (alpha d - 1) := Real.rpow_nonneg hlam0.le _
      calc a k ≤ C₂ * (k : ℝ) ^ alpha d := hup k
        _ ≤ C₂ * (lam ^ (alpha d - 1) * (alpha d * k + (1 - alpha d) * lam)) :=
            mul_le_mul_of_nonneg_left hkα hC₂.le
        _ ≤ C₂ * (lam ^ (alpha d - 1) * (alpha d * k + (1 - alpha d) * ((k : ℝ) - μ) ^ 2)) := by
            gcongr
        _ = _ := by rw [hlexp]; ring
    linarith

/-- **P4a (weighted form).** Weights `w` on a finite set `s` of naturals (a probability vector with
mean `μ ≤ κ` and `∑ w (k-μ)² ≤ κ`): `∑ w k a k ≤ a κ + (C₁ + C₂) κ^ν`.
(`κ · κ^{(3/2)(α-1)} = κ^ν`.) -/
lemma p4a_abstract (hd : 2 ≤ d) {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j * (k : ℝ) ^ (-(1 / (d : ℝ))))
    (hup : ∀ k : ℕ, a k ≤ C₂ * (k : ℝ) ^ alpha d)
    {κ : ℕ} (hκ : 2 ≤ κ) {μ : ℝ} (hμ : μ ≤ κ)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1)
    (hw2 : ∑ k ∈ s, w k * k = μ) (hw3 : ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 ≤ κ) :
    ∑ k ∈ s, w k * a k ≤ a κ + (C₁ + C₂) * (κ : ℝ) ^ errExp d := by
  have hκr : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hα0 : 0 < alpha d := alpha_pos hd
  have hα1 : alpha d < 1 := alpha_lt_one (by omega)
  set K : ℝ := C₂ * (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) with hK
  have hK0 : 0 ≤ K := mul_nonneg hC₂.le (Real.rpow_nonneg hκ0.le _)
  set B : ℝ := a κ + C₁ * (κ : ℝ) ^ errExp d with hB
  have key : ∀ k ∈ s, w k * a k ≤ w k * B + K * alpha d * (w k * k) +
      K * (1 - alpha d) * (w k * ((k : ℝ) - μ) ^ 2) := by
    intro k _
    have := p4a_pointwise hd hC₁ hC₂ hnn hmono hinc hup hκ hμ k
    have h := mul_le_mul_of_nonneg_left this (hw k)
    calc w k * a k ≤ _ := h
      _ = _ := by rw [← hB, ← hK]; ring
  have hKκ : K * κ = C₂ * (κ : ℝ) ^ errExp d := by
    have h : (κ : ℝ) ^ ((3 / 2 : ℝ) * (alpha d - 1)) * κ = (κ : ℝ) ^ errExp d := by
      conv_rhs => rw [← errExp_eq (by omega : 1 ≤ d)]
      rw [Real.rpow_add hκ0, Real.rpow_one]
    rw [hK, mul_assoc, h]
  calc ∑ k ∈ s, w k * a k
      ≤ ∑ k ∈ s, (w k * B + K * alpha d * (w k * k) +
          K * (1 - alpha d) * (w k * ((k : ℝ) - μ) ^ 2)) := Finset.sum_le_sum key
    _ = B + K * alpha d * μ + K * (1 - alpha d) * ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
          ← Finset.mul_sum, hw2, ← Finset.mul_sum]; ring
    _ ≤ B + K * alpha d * κ + K * (1 - alpha d) * κ := by
        have h1 : K * alpha d * μ ≤ K * alpha d * κ :=
          mul_le_mul_of_nonneg_left hμ (by positivity)
        have h2 : K * (1 - alpha d) * ∑ k ∈ s, w k * ((k : ℝ) - μ) ^ 2 ≤ K * (1 - alpha d) * κ :=
          mul_le_mul_of_nonneg_left hw3 (mul_nonneg hK0 (by linarith))
        linarith
    _ = B + K * κ := by ring
    _ = a κ + (C₁ + C₂) * (κ : ℝ) ^ errExp d := by rw [hKκ, hB]; ring

/-- **P4a (abstract binomial bound).**  For `a ≥ 0` monotone with `a(k+j) ≤ a k + C₁ j k^{-1/d}`
(`k ≥ 1`) and `a k ≤ C₂ k^α`, and `N ∼ Bin(n, m^{-d})` with `(κ-1) m^d < n ≤ κ m^d`, `κ ≥ 2`, `m ≥ 1`:
`E a(N) ≤ a κ + (C₁ + C₂) κ^ν`.  PURE PROBABILITY; moments via `BHHLean.binW_zeroth/first/second`
(unchanged, as in 2D) with `p = (m^d)⁻¹`. -/
theorem integral_binomial_le_of_growth (hd : 2 ≤ d) {a : ℕ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hnn : ∀ k, 0 ≤ a k) (hmono : Monotone a)
    (hinc : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, a (k + j) ≤ a k + C₁ * j * (k : ℝ) ^ (-(1 / (d : ℝ))))
    (hup : ∀ k : ℕ, a k ≤ C₂ * (k : ℝ) ^ alpha d)
    {κ n m : ℕ} (hκ : 2 ≤ κ) (hm : 1 ≤ m) (h1 : (κ - 1) * m ^ d < n) (h2 : n ≤ κ * m ^ d) :
    ∫ k, a k ∂(binomial n (cellProb d m)) ≤ a κ + (C₁ + C₂) * (κ : ℝ) ^ errExp d := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmd : (1 : ℝ) ≤ (m : ℝ) ^ d := one_le_pow₀ hm1
  have hn2 : 2 ≤ n := by
    have : 1 ≤ (κ - 1) * m ^ d := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by positivity))
    omega
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  set p : ℝ := ((m : ℝ) ^ d)⁻¹ with hp
  have hcp : ((cellProb d m : unitInterval) : ℝ) = p := coe_cellProb (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ hmd
  have hmu : ((r + 2 : ℕ) : ℝ) * p ≤ κ := by
    have h2' : ((r + 2 : ℕ) : ℝ) ≤ κ * (m : ℝ) ^ d := by exact_mod_cast h2
    rw [hp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h2'
  set w : ℕ → ℝ := fun k => ((r + 2).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 2 - k) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    have : 0 ≤ 1 - p := by linarith
    simp only [hw]; positivity
  have hsum : ∫ k, a k ∂(binomial (r + 2) (cellProb d m)) =
      ∑ k ∈ Finset.range (r + 3), w k * a k := by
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
  exact p4a_abstract hd hC₁ hC₂ hnn hmono hinc hup hκ hmu _ w hw0 hw1 hw2 hw3

/-- **P4 (binomial inequality (star), dimension `d`).**  There is an absolute `C₃ > 0` such that for
all integers `κ ≥ 2`, `n, m ≥ 1` with `(κ-1) m^d < n ≤ κ m^d`:
`a n ≤ m^(d-1) a κ + C₃ m^(d-1) κ^ν`, `ν = α - 1/(2d)` (`C₃ = C₁ + C₂ + C'_d`).  PROVED from the
growth lemmas, the P3 consequence and `integral_binomial_le_of_growth`. -/
theorem expectedTourLength_cell_ineq (hd : 2 ≤ d) : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ : ℕ, 2 ≤ κ →
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ - 1) * m ^ d < n → n ≤ κ * m ^ d →
      expectedTourLength d n ≤
        (m : ℝ) ^ (d - 1) * expectedTourLength d κ +
          C₃ * (m : ℝ) ^ (d - 1) * (κ : ℝ) ^ errExp d := by
  obtain ⟨C₁, hC₁, hinc⟩ := expectedTourLength_add_le hd
  obtain ⟨C₂, hC₂, hup⟩ := expectedTourLength_le_pow hd
  have hC' : 0 ≤ cellSubaddConst d := cellSubaddConst_nonneg d
  refine ⟨C₁ + C₂ + cellSubaddConst d, by positivity, fun κ hκ n m hn hm h1 h2 => ?_⟩
  have hP3 := expectedTourLength_le_stratified (d := d) (by omega) (m := m) n hm hn
  have hbin := integral_binomial_le_of_growth hd hC₁ hC₂ (expectedTourLength_nonneg d)
    (expectedTourLength_mono d) hinc hup hκ hm h1 h2
  have hκ1 := one_le_rpow_errExp hd (by omega : 1 ≤ κ)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbin hm0
  have hC'm : cellSubaddConst d * (m : ℝ) ^ (d - 1) ≤
      cellSubaddConst d * (m : ℝ) ^ (d - 1) * (κ : ℝ) ^ errExp d :=
    le_mul_of_one_le_right (by positivity) hκ1
  nlinarith [hP3, hmul, hC'm]

end

end Dim

end BHHLean
