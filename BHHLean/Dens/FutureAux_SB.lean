import BHHLean.Binomial
import BHHLean.Dens.StepUpper

/-!
# Aux for `integral_sqrt_binomial_ge`

Pointwise `√k ≥ t - 1/2 - (k-μ)²/(2μ)` (`t = √μ`) and the binomial variance bound `Var ≤ μ`.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

namespace Dens

noncomputable section

/-- Pointwise quadratic lower bound for the square root. -/
theorem sqrt_ge_quad (μ : ℝ) (hμ : 0 < μ) (k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt μ - 1 / 2 - (k - μ) ^ 2 / (2 * μ) ≤ Real.sqrt k := by
  set t := Real.sqrt μ with ht
  set s := Real.sqrt k with hs
  have ht0 : 0 < t := Real.sqrt_pos.2 hμ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have htt : t ^ 2 = μ := Real.sq_sqrt hμ.le
  have hss : s ^ 2 = k := Real.sq_sqrt hk
  rw [← htt, ← hss]
  have h1 : (s ^ 2 - t ^ 2) ^ 2 / (2 * t ^ 2) ≥ (s - t) ^ 2 / 2 := by
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (s ^ 2 - t ^ 2) ^ 2 = (s - t) ^ 2 * (s + t) ^ 2 := by ring
    rw [this]
    have h3 : t ^ 2 ≤ (s + t) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (s - t), mul_le_mul_of_nonneg_left h3 (sq_nonneg (s - t))]
  nlinarith [sq_nonneg (s - t + 1)]

/-- Variance bound for the binomial: `E (N - n p)² ≤ n p`. -/
theorem integral_sq_sub_binomial_le (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - n * p) ^ 2 ∂(binomial n p) ≤ n * (p : ℝ) := by
  rcases n with _ | _ | r
  · simp [binomial_zero]
  · have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    rw [integral_binomial]
    simp [Finset.Iic_eq_Icc, Finset.sum_Icc_succ_top]
    nlinarith
  · have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    set q : ℝ := (p : ℝ) with hq
    set w : ℕ → ℝ := fun k => ((r + 2).choose k : ℝ) * q ^ k * (1 - q) ^ (r + 2 - k) with hw
    have hsum : ∀ g : ℕ → ℝ, ∫ k, g k ∂(binomial (r + 2) p) = ∑ k ∈ Finset.range (r + 3), w k * g k := by
      intro g
      rw [integral_binomial, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hw, hq, smul_eq_mul]
    have hw1 : ∑ k ∈ Finset.range (r + 3), w k = 1 := by
      have := binW_zeroth (r + 2) q (1 - q)
      simpa [hw] using this
    have hw2 : ∑ k ∈ Finset.range (r + 3), w k * k = ((r + 2 : ℕ) : ℝ) * q := by
      have := binW_first (r + 1) q (1 - q)
      simp only [hw]
      rw [show r + 1 + 1 = r + 2 from rfl] at this
      rw [show r + 1 + 2 = r + 3 from rfl] at this
      rw [this]; simp; left; ring
    have hw2' : ∑ k ∈ Finset.range (r + 3), w k * ((k : ℝ) * ((k : ℝ) - 1))
        = ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * q ^ 2 := by
      have := binW_second r q (1 - q)
      simp only [hw]
      rw [this]; simp
    rw [hsum]
    set μ : ℝ := ((r + 2 : ℕ) : ℝ) * q with hμ
    have e : ∀ k ∈ Finset.range (r + 3), w k * ((k : ℝ) - μ) ^ 2
        = w k * ((k : ℝ) * ((k : ℝ) - 1)) + (1 - 2 * μ) * (w k * k) + μ ^ 2 * w k := by
      intro k _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, hw2',
      ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw2]
    simp only [hμ]
    push_cast
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (r + 2 : ℝ)) (sq_nonneg q)]

/-- Lower binomial moment (aux form). -/
theorem integral_sqrt_binomial_ge_aux (n : ℕ) (p : unitInterval) :
    Real.sqrt (n * (p : ℝ)) - 1 ≤ ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hm0 : 0 ≤ (n : ℝ) * p := by positivity
  have hnn : 0 ≤ ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) :=
    integral_nonneg fun k => Real.sqrt_nonneg _
  by_cases hμ : (n : ℝ) * p ≤ 1
  · have : Real.sqrt ((n : ℝ) * p) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hμ
    linarith
  · push Not at hμ
    have hμ0 : 0 < (n : ℝ) * p := by linarith
    set μ := (n : ℝ) * p with hμdef
    have hI : Integrable (fun k : ℕ => (k : ℝ)) (binomial n p) := integrable_binomial _
    have hI2 : Integrable (fun k : ℕ => ((k : ℝ) - μ) ^ 2) (binomial n p) := integrable_binomial _
    have hle : ∫ k : ℕ, (Real.sqrt μ - 1 / 2 - ((k : ℝ) - μ) ^ 2 / (2 * μ)) ∂(binomial n p)
        ≤ ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) := by
      refine integral_mono ((integrable_const _).sub (hI2.div_const _)) (integrable_binomial _) ?_
      intro k
      exact sqrt_ge_quad μ hμ0 k (Nat.cast_nonneg k)
    have hv := integral_sq_sub_binomial_le n p
    have hc : ∫ k : ℕ, (Real.sqrt μ - 1 / 2 - ((k : ℝ) - μ) ^ 2 / (2 * μ)) ∂(binomial n p)
        = Real.sqrt μ - 1 / 2 - (∫ k : ℕ, ((k : ℝ) - μ) ^ 2 ∂(binomial n p)) / (2 * μ) := by
      rw [integral_sub (integrable_const _) (hI2.div_const _), integral_div]
      simp
    have : (∫ k : ℕ, ((k : ℝ) - μ) ^ 2 ∂(binomial n p)) / (2 * μ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

end

end Dens

end BHHLean
