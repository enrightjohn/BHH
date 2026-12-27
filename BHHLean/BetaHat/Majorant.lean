import BHHLean.BetaHat.Hats

/-!
# BetaHat, module 2: the pointwise majorant `√(x²+y²) ≤ A₀(x) + A₁(x) y + A₂(x) y²`

Numeric part: five per-node quartic inequalities on `y ∈ [0, 7/4]` (thin margin ~6e-4 at nodes 1/4 and 1:
split `[0, 7/4]` into at most 3 subintervals and give product hints such as `mul_nonneg (y-a) (b-y)`;
plain `nlinarith` is NOT safe).  Convexity part: chord (Minkowski) + 1-Lipschitz tail.
-/

namespace BHHLean

namespace BetaHat

noncomputable section

/-! ## Numeric certificate (five independent sorries) -/

/-- (S) node `x = 0`: `Q(y) = 0.001 + 1.000 y`. -/
theorem node0_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 4) :
    (0 : ℝ) ^ 2 + y ^ 2 ≤ (1 / 1000 + 1 * y + 0 * y ^ 2) ^ 2 := by
  nlinarith

/-- (S) node `x = 1/4`: `Q(y) = 0.251 + 0.543 y + 0.241 y²` (min margin 6.1e-4 at `y ≈ 0.867`). -/
theorem node1_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 4) :
    (1 / 4 : ℝ) ^ 2 + y ^ 2 ≤ (251 / 1000 + 543 / 1000 * y + 241 / 1000 * y ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (y^2 + 11/10*y - 87/100*1), mul_nonneg h0 (sq_nonneg (y - 87/100)), sq_nonneg (y-87/100), sq_nonneg (y^2-3/4), mul_nonneg h0 (sq_nonneg (y^2 - 3/4)), sq_nonneg (y^2+y-1)]

/-- (S) node `x = 1/2`: `Q(y) = 0.501 + 0.289 y + 0.333 y²`. -/
theorem node2_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 4) :
    (1 / 2 : ℝ) ^ 2 + y ^ 2 ≤ (501 / 1000 + 289 / 1000 * y + 333 / 1000 * y ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (y^2 + 11/10*y - 87/100*1), mul_nonneg h0 (sq_nonneg (y - 87/100)), sq_nonneg (y-87/100), sq_nonneg (y^2-3/4), mul_nonneg h0 (sq_nonneg (y^2 - 3/4)), sq_nonneg (y^2+y-1)]

/-- (S) node `x = 1`: `Q(y) = 1.001 + 0.091 y + 0.325 y²` (min margin 6.8e-4 at `y ≈ 0.869`). -/
theorem node3_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 4) :
    (1 : ℝ) ^ 2 + y ^ 2 ≤ (1001 / 1000 + 91 / 1000 * y + 325 / 1000 * y ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (y^2 + 11/10*y - 87/100*1), mul_nonneg h0 (sq_nonneg (y - 87/100)), sq_nonneg (y-87/100), sq_nonneg (y^2-3/4), mul_nonneg h0 (sq_nonneg (y^2 - 3/4)), sq_nonneg (y^2+y-1)]

/-- (S) node `x = 2`: `Q(y) = 2.001 + 0.017 y + 0.220 y²`. -/
theorem node4_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 4) :
    (2 : ℝ) ^ 2 + y ^ 2 ≤ (2001 / 1000 + 17 / 1000 * y + 220 / 1000 * y ^ 2) ^ 2 := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0), mul_nonneg h0 (mul_nonneg h0 (mul_nonneg h0 h0)), sq_nonneg (y-1/2), sq_nonneg (y - 1)]

/-- Glue: the node inequality in `√` form (proved from the five polynomial lemmas). -/
theorem node_sqrt_le (i : Fin 5) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 7 / 4) :
    Real.sqrt (nodeX i ^ 2 + y ^ 2) ≤ qTab i 0 + qTab i 1 * y + qTab i 2 * y ^ 2 := by
  have key : ∀ q0 q1 q2 a : ℝ, 0 ≤ q0 → 0 ≤ q1 → 0 ≤ q2 →
      a ^ 2 + y ^ 2 ≤ (q0 + q1 * y + q2 * y ^ 2) ^ 2 →
      Real.sqrt (a ^ 2 + y ^ 2) ≤ q0 + q1 * y + q2 * y ^ 2 := by
    intro q0 q1 q2 a h0' h1' h2' h
    exact Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  fin_cases i
  · simpa [nodeX, qTab] using key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (node0_poly h0 h1)
  · simpa [nodeX, qTab] using key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (node1_poly h0 h1)
  · simpa [nodeX, qTab] using key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (node2_poly h0 h1)
  · simpa [nodeX, qTab] using key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (node3_poly h0 h1)
  · simpa [nodeX, qTab] using key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (node4_poly h0 h1)

/-! ## Convexity in `x` -/

/-- (S) Chord (Minkowski): `√(((1-s)a + s b)² + y²) ≤ (1-s)√(a²+y²) + s√(b²+y²)`, `s ∈ [0,1]`. -/
theorem chord_sqrt {a b y s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.sqrt (((1 - s) * a + s * b) ^ 2 + y ^ 2) ≤
      (1 - s) * Real.sqrt (a ^ 2 + y ^ 2) + s * Real.sqrt (b ^ 2 + y ^ 2) := by
  have hA := Real.sqrt_nonneg (a ^ 2 + y ^ 2)
  have hB := Real.sqrt_nonneg (b ^ 2 + y ^ 2)
  have hA2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hB2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + y ^ 2 by positivity)
  have hprod : a * b + y ^ 2 ≤ Real.sqrt (a ^ 2 + y ^ 2) * Real.sqrt (b ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a * y - b * y)]
  apply Real.sqrt_le_iff.2
  refine ⟨by have := sub_nonneg.2 hs1; positivity, ?_⟩
  have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hprod)]

/-- (S) 1-Lipschitz in `x`: `√(x²+y²) ≤ √(a²+y²) + |x - a|`. -/
theorem sqrt_lipschitz_x (x a y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (a ^ 2 + y ^ 2) + |x - a| := by
  have hA := Real.sqrt_nonneg (a ^ 2 + y ^ 2)
  have hA2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hab : |a| ≤ Real.sqrt (a ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have h3 : a * (x - a) ≤ Real.sqrt (a ^ 2 + y ^ 2) * |x - a| := by
    calc a * (x - a) ≤ |a * (x - a)| := le_abs_self _
      _ = |a| * |x - a| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have := sq_abs (x - a)
  nlinarith [abs_nonneg (x - a)]

/-- (S) **Pointwise majorant.**  Cases: `x ≥ 2` (`interpA_tail`, `sqrt_lipschitz_x`, `node_sqrt_le 4`);
`x` in cell `i` (`interpA_cell`, `chord_sqrt` with `s = cellS i x`, `node_sqrt_le`). -/
theorem dist_le_hat {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 7 / 4) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ Afun 0 x + Afun 1 x * y + Afun 2 x * y ^ 2 := by
  have hS : ∀ i : Fin 5, Real.sqrt (nodeX i ^ 2 + y ^ 2) ≤ qTab i 0 + qTab i 1 * y + qTab i 2 * y ^ 2 :=
    fun i => node_sqrt_le i hy0 hy1
  by_cases h2 : 2 ≤ x
  · have e : ∀ j : Fin 3, Afun j x = qTab 4 j + if j = 0 then x - 2 else 0 := fun j => Afun_tail j h2
    rw [e 0, e 1, e 2]
    have := sqrt_lipschitz_x x 2 y
    have h4 : Real.sqrt ((2:ℝ) ^ 2 + y ^ 2) ≤ qTab 4 0 + qTab 4 1 * y + qTab 4 2 * y ^ 2 := by
      have := hS 4
      simpa [nodeX] using this
    have habs : |x - 2| = x - 2 := abs_of_nonneg (by linarith)
    rw [habs] at this
    have n1 : (1 : Fin 3) ≠ 0 := by decide
    have n2 : (2 : Fin 3) ≠ 0 := by decide
    simp only [ite_true, if_neg n1, if_neg n2, add_zero]
    linarith
  · rw [not_le] at h2
    have hA : ∀ j : Fin 3, Afun j x = interpA j x := by
      intro j
      have : ramp 2 x = 0 := by unfold ramp; exact max_eq_right (by linarith)
      unfold Afun; split_ifs <;> simp [this]
    rw [hA 0, hA 1, hA 2]
    have cell : ∀ i : Fin 4, nodeX i.castSucc ≤ x → x ≤ nodeX i.succ →
        Real.sqrt (x ^ 2 + y ^ 2) ≤ interpA 0 x + interpA 1 x * y + interpA 2 x * y ^ 2 := by
      intro i h1 h2'
      have hw : nodeX i.castSucc < nodeX i.succ := by fin_cases i <;> simp [nodeX] <;> norm_num
      have hs0 : 0 ≤ cellS i x := div_nonneg (by linarith) (by linarith)
      have hs1 : cellS i x ≤ 1 := by
        unfold cellS; rw [div_le_one (by linarith)]; linarith
      have hx' : x = (1 - cellS i x) * nodeX i.castSucc + cellS i x * nodeX i.succ := by
        unfold cellS; field_simp; ring
      have hc := chord_sqrt (a := nodeX i.castSucc) (b := nodeX i.succ) (y := y) hs0 hs1
      rw [← hx'] at hc
      have a1 := hS i.castSucc
      have a2 := hS i.succ
      rw [interpA_cell i 0 h1 h2', interpA_cell i 1 h1 h2', interpA_cell i 2 h1 h2']
      have m1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hs1)
      have m2 := mul_le_mul_of_nonneg_left a2 hs0
      nlinarith
    by_cases c1 : x ≤ 1 / 4
    · exact cell 0 hx (by simpa [nodeX] using c1)
    by_cases c2 : x ≤ 1 / 2
    · exact cell 1 (by simp [nodeX]; linarith) (by simpa [nodeX] using c2)
    by_cases c3 : x ≤ 1
    · exact cell 2 (by simp [nodeX]; linarith) (by simpa [nodeX] using c3)
    · exact cell 3 (by simp [nodeX]; linarith) (by simp [nodeX]; linarith)

end

end BetaHat

end BHHLean
