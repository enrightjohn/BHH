import BHHLean.BetaHat.Limit

/-!
# BetaHat, module 7: the numeric lemma `Kc < 0.9455`

With `c₀ = 7/4` and `t = exp(-7/16)`: `exp(-(7/4) x_i) = t^{0,1,2,4,8}` for the nodes `0,1/4,1/2,1,2`, so
`Kc = Pt8 t` is an explicit rational polynomial with POSITIVE coefficients (increasing in `t`).
`Kc = 0.945389...`, `t = 0.645648...`; bound used: `t < 0.6457`, giving `Pt8 < 0.945406`, margin
`9.4e-5` below `0.9455` (margin `6e-4` below the stated final constant `0.946`).
-/

namespace BHHLean

namespace BetaHat

noncomputable section

/-- `Kc` as a polynomial in `t = exp(-7/16)` (exact rational coefficients). -/
def Pt8 (t : ℝ) : ℝ :=
  1753 / 3000 + 10217 / 42000 + 581 / 6000 * t + 71 / 750 * t ^ 2 + 651 / 8000 * t ^ 4 +
    1327 / 24000 * t ^ 8

/-- (S) Unfold `Kc`, `Jc`, `slope`, `qTab`, `nodeX`, `Fin.sum_univ_succ`; rewrite
`exp(-(7/4)·x_i)` as `t^m` (`Real.exp_nat_mul`, `Real.exp_add`); `ring`. -/
theorem Kc_eq_poly : Kc = Pt8 (Real.exp (-(7 / 16))) := by
  have e : ∀ m : ℕ, Real.exp ((m : ℝ) * (-(7 / 16))) = Real.exp (-(7 / 16)) ^ m := by
    intro m
    rw [Real.exp_natCast_mul]
  have e2 := e 2
  have e4 := e 4
  have e8 := e 8
  norm_num at e2 e4 e8
  set t := Real.exp (-(7 / 16)) with ht
  unfold Kc Jc Pt8 slope
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nodeX, qTab, cden]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ, Fin.castSucc]
  norm_num
  have f2 : Real.exp (-(7 / 8)) = t ^ 2 := e2
  have f3 : Real.exp (-(7 / 4)) = t ^ 4 := e4
  have f4 : Real.exp (-(7 / 2)) = t ^ 8 := e8
  rw [f2, f3, f4]
  ring

/-- (S) `exp(-7/16) < 0.6457` (true value `0.6456485...`; margin `5e-5`): `Real.exp_bound`-type
Taylor bound for `exp(7/16)` from below, `exp(7/16) > 1/0.6457 = 1.548707...`; the Taylor polynomial needs degree >= 5 (degree 4 gives only 1.548686, too small). -/
theorem exp_neg_seven_sixteenths_lt : Real.exp (-(7 / 16)) < 6457 / 10000 := by
  have h : (1 : ℝ) + 7/16 + (7/16)^2/2 + (7/16)^3/6 + (7/16)^4/24 + (7/16)^5/120 ≤ Real.exp (7/16) := by
    have := Real.sum_le_exp_of_nonneg (x := (7/16 : ℝ)) (by norm_num) 6
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  refine lt_of_lt_of_le ?_ h
  norm_num

/-- `Pt8` is increasing on `[0,∞)`; `Pt8 (6457/10000) = 0.945406... < 0.9455`. -/
theorem Pt8_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 6457 / 10000) : Pt8 t < 9455 / 10000 := by
  have h2 : Pt8 t ≤ Pt8 (6457 / 10000) := by unfold Pt8; gcongr
  have h3 : Pt8 (6457 / 10000) < 9455 / 10000 := by unfold Pt8; norm_num
  linarith

theorem Kc_lt : Kc < 9455 / 10000 := by
  rw [Kc_eq_poly]
  exact Pt8_lt (Real.exp_pos _).le exp_neg_seven_sixteenths_lt.le

end

end BetaHat

end BHHLean
