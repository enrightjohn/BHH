import BHHLean.RandMST.Var
import BHHLean.Growth

/-!
# Random Euclidean MST, growth of `a(n) = E M_n` (R1 §2.6 increments + global Lipschitz, §2.7)

SKELETON.  `a n = ∫ mstE ∂(unitSquarePi n)`, `a 0 = a 1 = 0`.
* increments `|a(k+1) - a k| ≤ C₁/√k` (L-del with `j = last`, `unitSquarePi_map_comp`,
  `integral_nnDist_eq`, `integral_nnDistTo_le`);
* **global Lipschitz** `|a N - a κ| ≤ C_L |N - κ|/√κ` for ALL `N ≥ 0`, `κ ≥ 2` (replaces the
  monotonicity and `P2(ii)` used for tours): pure analysis (`abs_sub_le_of_succ_le`) + glue;
* bounds `(c₀/2) √n ≤ a n ≤ C₂ √n` from `MST ≤ OPT ≤ 2 MST` (proved glue).
-/

open MeasureTheory Filter

namespace BHHLean

noncomputable section

/-- `a n = E M_n`: expected Euclidean MST weight of `n` iid uniform points in `[0,1]²`. -/
def expectedMST (n : ℕ) : ℝ := ∫ x, mstE x ∂(unitSquarePi n)

lemma expectedMST_nonneg (n : ℕ) : 0 ≤ expectedMST n :=
  integral_nonneg fun _ => mstE_nonneg _

lemma expectedMST_zero : expectedMST 0 = 0 := by
  have : ∀ x : Fin 0 → Pt, mstE x = 0 := mstE_of_le_one (by norm_num)
  simp [expectedMST, this]

lemma expectedMST_one : expectedMST 1 = 0 := by
  have : ∀ x : Fin 1 → Pt, mstE x = 0 := mstE_of_le_one (by norm_num)
  simp [expectedMST, this]

theorem integrable_mstE (n : ℕ) : Integrable (fun x : Fin n → Pt => mstE x) (unitSquarePi n) :=
  (memLp_mstE n).integrable (by norm_num)

/-- **Increments (R1 §2.6).** `|a(k+1) - a k| ≤ E|M(x) - M(x ∘ castSucc)| ≤ 8 E d_k ≤ C₁/√k`. -/
theorem expectedMST_succ_sub_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k →
    |expectedMST (k + 1) - expectedMST k| ≤ C₁ / Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := integral_nnDistTo_le
  refine ⟨8 * C, by positivity, fun k hk => ?_⟩
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := unitSquarePi_map_comp (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_mstE k).aestronglyMeasurable (μ := (unitSquarePi (k + 1)).map
    (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt => mstE (x ∘ Fin.castSucc))
      (unitSquarePi (k + 1)) := by
    have h := integrable_mstE k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  have hk0 : expectedMST k = ∫ x, mstE (x ∘ Fin.castSucc) ∂(unitSquarePi (k + 1)) := by
    unfold expectedMST
    rw [← hmap, integral_map hmeas.aemeasurable hasm]
  have hd := integrable_nnDist k (Fin.last k)
  have hdiff : expectedMST (k + 1) - expectedMST k =
      ∫ x, (mstE x - mstE (x ∘ Fin.castSucc)) ∂(unitSquarePi (k + 1)) := by
    rw [integral_sub (integrable_mstE (k + 1)) hint, hk0]; rfl
  have hle : |expectedMST (k + 1) - expectedMST k| ≤
      ∫ x, 8 * nnDist x (Fin.last k) ∂(unitSquarePi (k + 1)) := by
    rw [hdiff]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono ((integrable_mstE (k + 1)).sub hint).abs (hd.const_mul 8) fun x => ?_
    have := abs_mstE_sub_le x (Fin.last k)
    simpa [Fin.succAbove_last] using this
  rw [integral_const_mul] at hle
  have h2 := h k hk
  have h3 := integral_nnDist_eq k (Fin.last k) id measurable_id
  simp only [id] at h3
  rw [h3] at hle
  calc _ ≤ _ := hle
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith

/-- upward increments: `|a (κ+j) - a κ| ≤ C j/√κ`. -/
lemma abs_sub_up_le {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hinc : ∀ k : ℕ, 1 ≤ k → |a (k + 1) - a k| ≤ C / Real.sqrt k) (κ : ℕ) (hκ : 1 ≤ κ) (j : ℕ) :
    |a (κ + j) - a κ| ≤ C * j / Real.sqrt κ := by
  have hk' : (0 : ℝ) < Real.sqrt κ := Real.sqrt_pos.2 (by exact_mod_cast hκ)
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hinc (κ + j) (le_trans hκ (Nat.le_add_right _ _))
    have h2 : C / Real.sqrt ((κ + j : ℕ) : ℝ) ≤ C / Real.sqrt κ := by
      apply div_le_div_of_nonneg_left hC hk'
      exact Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have h3 : |a (κ + (j + 1)) - a κ| ≤ |a (κ + j + 1) - a (κ + j)| + |a (κ + j) - a κ| := by
      rw [← add_assoc]; exact abs_sub_le _ _ _
    calc _ ≤ _ := h3
      _ ≤ C / Real.sqrt κ + C * j / Real.sqrt κ := by linarith
      _ = C * ((j + 1 : ℕ) : ℝ) / Real.sqrt κ := by push_cast; ring

/-- downward: `|a (N+j) - a N| ≤ 2C(√(N-1+j) - √(N-1))`. -/
lemma abs_sub_down_le {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hinc : ∀ k : ℕ, 1 ≤ k → |a (k + 1) - a k| ≤ C / Real.sqrt k) (N : ℕ) (hN : 1 ≤ N) (j : ℕ) :
    |a (N + j) - a N| ≤ 2 * C * (Real.sqrt ((N : ℝ) - 1 + j) - Real.sqrt ((N : ℝ) - 1)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hinc (N + j) (le_trans hN (Nat.le_add_right _ _))
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    set s := Real.sqrt (((N + j : ℕ) : ℝ)) with hs
    set t := Real.sqrt ((N : ℝ) - 1 + j) with ht
    have hM : ((N + j : ℕ) : ℝ) = (N : ℝ) - 1 + j + 1 := by push_cast; ring
    have hs2 : s ^ 2 = (N : ℝ) - 1 + j + 1 := by
      rw [hs, Real.sq_sqrt (by positivity), hM]
    have ht2 : t ^ 2 = (N : ℝ) - 1 + j := Real.sq_sqrt (by linarith)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hkey : 1 ≤ 2 * s * (s - t) := by nlinarith [sq_nonneg (s - t)]
    have h2 : C / s ≤ 2 * C * (s - t) := by
      rw [div_le_iff₀ hs0]; nlinarith
    have h3 : |a (N + (j + 1)) - a N| ≤ |a (N + j + 1) - a (N + j)| + |a (N + j) - a N| := by
      rw [← add_assoc]; exact abs_sub_le _ _ _
    have e : Real.sqrt ((N : ℝ) - 1 + ((j + 1 : ℕ) : ℝ)) = s := by
      rw [hs, hM]; congr 1; push_cast; ring
    rw [e]
    linarith

/-- **Pure analysis (R1 §2.6, "Global Lipschitz").** From increments `≤ C/√k` (`k ≥ 1`) and
`a 0 = a 1`: for `N ≥ κ` sum `C/√i ≤ C (N-κ)/√κ`; for `1 ≤ N < κ` use
`1/√i ≤ 2(√i - √(i-1))` telescoping and `√(κ-1) ≥ √κ/√2`; `N = 0` is `a 0 = a 1`. -/
theorem abs_sub_le_of_succ_le {a : ℕ → ℝ} {C : ℝ} (h01 : a 0 = a 1)
    (hinc : ∀ k : ℕ, 1 ≤ k → |a (k + 1) - a k| ≤ C / Real.sqrt k) (N κ : ℕ) (hκ : 2 ≤ κ) :
    |a N - a κ| ≤ 2 * Real.sqrt 2 * C * |(N : ℝ) - κ| / Real.sqrt κ := by
  have hC : 0 ≤ C := by
    have h := hinc 1 le_rfl
    simp at h
    exact le_trans (abs_nonneg _) h
  have hκ1 : 1 ≤ κ := by omega
  have hκr : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.2 (by linarith)
  have h2pos : (0:ℝ) < Real.sqrt 2 := by positivity
  have h2ge : 1 ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  -- the downward case for `1 ≤ N ≤ κ`
  have down : ∀ N : ℕ, 1 ≤ N → N ≤ κ →
      |a N - a κ| ≤ 2 * Real.sqrt 2 * C * ((κ : ℝ) - N) / Real.sqrt κ := by
    intro N hN hNκ
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNκ
    have hd := abs_sub_down_le hC hinc N hN j
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [abs_sub_comm]
    set u := Real.sqrt ((N : ℝ) - 1 + j) with hu
    set v := Real.sqrt ((N : ℝ) - 1) with hv
    have hu2 : u ^ 2 = (N : ℝ) - 1 + j := Real.sq_sqrt (by linarith)
    have hv2 : v ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt (by linarith)
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have huv : v ≤ u := Real.sqrt_le_sqrt (by linarith)
    have hκeq : ((N + j : ℕ) : ℝ) = (N : ℝ) + j := by push_cast; ring
    have hsq : Real.sqrt ((N + j : ℕ) : ℝ) ≤ Real.sqrt 2 * u := by
      rw [← Real.sqrt_mul_self hu0, ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      rw [hκeq]
      nlinarith [hκr, show (2:ℝ) ≤ (N : ℝ) + j by rw [← hκeq]; exact hκr]
    have hmul : (u - v) * u ≤ (j : ℝ) := by nlinarith
    have hfin : (u - v) * Real.sqrt ((N + j : ℕ) : ℝ) ≤ Real.sqrt 2 * j := by
      calc _ ≤ (u - v) * (Real.sqrt 2 * u) := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = Real.sqrt 2 * ((u - v) * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmul h2pos.le
    have : ((N + j : ℕ) : ℝ) - N = j := by push_cast; ring
    rw [this, le_div_iff₀ hsκ]
    calc _ ≤ 2 * C * (u - v) * Real.sqrt ((N + j : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hsκ.le
          linarith
      _ = 2 * C * ((u - v) * Real.sqrt ((N + j : ℕ) : ℝ)) := by ring
      _ ≤ 2 * C * (Real.sqrt 2 * j) := mul_le_mul_of_nonneg_left hfin (by linarith)
      _ = _ := by ring
  rcases le_total κ N with hN | hN
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
    have := abs_sub_up_le hC hinc κ hκ1 j
    have e : |((κ + j : ℕ) : ℝ) - κ| = j := by
      rw [abs_of_nonneg (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])]; push_cast; ring
    rw [e]
    refine this.trans ?_
    rw [div_le_div_iff_of_pos_right hsκ]
    have : (0:ℝ) ≤ C * j := by positivity
    nlinarith
  · rcases Nat.eq_zero_or_pos N with rfl | hN0
    · have h := down 1 le_rfl (by omega)
      rw [h01]
      refine h.trans ?_
      simp only [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
      rw [div_le_div_iff_of_pos_right hsκ]
      have : (0:ℝ) ≤ Real.sqrt 2 * C := by positivity
      nlinarith
    · have h := down N hN0 hN
      have hNκ : (N:ℝ) ≤ κ := by exact_mod_cast hN
      rw [abs_of_nonpos (by linarith : (N:ℝ) - κ ≤ 0), neg_sub]
      exact h

/-- **Global Lipschitz bound** for `a`, all `N`, `κ ≥ 2`. -/
theorem expectedMST_lipschitz : ∃ C_L : ℝ, 0 < C_L ∧ ∀ N κ : ℕ, 2 ≤ κ →
    |expectedMST N - expectedMST κ| ≤ C_L * |(N : ℝ) - κ| / Real.sqrt κ := by
  obtain ⟨C₁, hC₁, hinc⟩ := expectedMST_succ_sub_le
  refine ⟨2 * Real.sqrt 2 * C₁, by positivity, fun N κ hκ => ?_⟩
  exact abs_sub_le_of_succ_le (expectedMST_zero.trans expectedMST_one.symm) hinc N κ hκ

/-- `MST ≤ OPT` pointwise, all `n`. -/
lemma mstE_le_euclidTourLength' {n : ℕ} (x : Fin n → Pt) : mstE x ≤ euclidTourLength x := by
  rcases le_or_gt 2 n with hn | hn
  · exact mstE_le_euclidTourLength hn x
  · rw [mstE_of_le_one (by omega)]; exact euclidTourLength_nonneg x

lemma expectedMST_le_expectedTourLength (n : ℕ) : expectedMST n ≤ expectedTourLength n :=
  integral_mono (integrable_mstE n) (integrable_euclidTourLength n) fun x =>
    mstE_le_euclidTourLength' x

/-- **Upper bound** `a k ≤ C₂ √k` (`MST ≤ OPT`, `expectedTourLength_le_sqrt`). -/
theorem expectedMST_le_sqrt : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℕ, expectedMST k ≤ C₂ * Real.sqrt k := by
  obtain ⟨C₂, hC₂, h⟩ := expectedTourLength_le_sqrt
  exact ⟨C₂, hC₂, fun k => (expectedMST_le_expectedTourLength k).trans (h k)⟩

/-- **Lower bound** `a n ≥ (c₀/2) √n`, `n ≥ 2` (`OPT ≤ 2 MST`, `expectedTourLength_ge`). -/
theorem expectedMST_ge (n : ℕ) (hn : 2 ≤ n) :
    1 / (2 * Real.sqrt (2 * Real.pi)) / 2 * Real.sqrt n ≤ expectedMST n := by
  have h1 : expectedTourLength n ≤ 2 * expectedMST n := by
    have := integral_mono (integrable_euclidTourLength n) ((integrable_mstE n).const_mul 2)
      fun x => euclidTourLength_le_two_mul_mstE hn x
    rwa [integral_const_mul] at this
  have h2 := expectedTourLength_ge n hn
  linarith

end

end BHHLean
