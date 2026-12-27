import BHHLean.Steiner.Cont
import BHHLean.Growth
import BHHLean.Main

/-!
# Steiner, step 5: growth of `a_S(n) = E S_n` (S1 §4 P2)

SKELETON S.  Copy-modify of `BHHLean/Growth.lean` with constants `C₁ = C` (TSP: `2C`), the lower
bound via S5 (`S ≥ OPT/2`, so `a_S ≥ a_TSP/2 ≥ c₀ √n / 2`) and the comparison
`a_TSP/2 ≤ a_S ≤ a_TSP` (P2(v)).  The nearest-neighbour tail (`NNTail`), exchangeability
(`integral_nnDist_eq`) and `unitSquarePi_map_comp` are reused unchanged.
-/

open MeasureTheory Filter

namespace BHHLean

namespace Steiner

noncomputable section

/-- **P2(i).** `a_S k ≤ a_S (k+1)` (S1 along `Fin.castSucc` and `unitSquarePi_map_comp`). -/
theorem expectedSteiner_succ_ge (k : ℕ) : expectedSteiner k ≤ expectedSteiner (k + 1) := by
  unfold expectedSteiner
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := unitSquarePi_map_comp (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_steinerLen k).aestronglyMeasurable (μ := (unitSquarePi (k + 1)).map
    (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt => steinerLen (x ∘ Fin.castSucc))
      (unitSquarePi (k + 1)) := by
    have h := integrable_steinerLen k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  rw [← hmap, integral_map hmeas.aemeasurable hasm]
  exact integral_mono hint (integrable_steinerLen (k + 1))
    fun x => steinerLen_comp_le x _ (Fin.castSucc_injective k)

/-- **P2(i).** `a_S` is monotone. -/
theorem expectedSteiner_mono : Monotone expectedSteiner :=
  monotone_nat_of_le_succ expectedSteiner_succ_ge

/-- **P2(ii).** `a_S (k+1) ≤ a_S k + C₁/√k` for `k ≥ 1` (S2 at `Fin.last`, exchangeability, P1;
constant `C₁ = C`, TSP has `2C`). -/
theorem expectedSteiner_succ_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k →
    expectedSteiner (k + 1) ≤ expectedSteiner k + C₁ / Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := integral_nnDistTo_le
  refine ⟨C, hC, fun k hk => ?_⟩
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := unitSquarePi_map_comp (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_steinerLen k).aestronglyMeasurable (μ := (unitSquarePi (k + 1)).map
    (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt => steinerLen (x ∘ Fin.castSucc))
      (unitSquarePi (k + 1)) := by
    have h := integrable_steinerLen k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  have hk0 : expectedSteiner k =
      ∫ x, steinerLen (x ∘ Fin.castSucc) ∂(unitSquarePi (k + 1)) := by
    unfold expectedSteiner
    rw [← hmap, integral_map hmeas.aemeasurable hasm]
  have hd := integrable_nnDist k (Fin.last k)
  have hle : expectedSteiner (k + 1) ≤
      ∫ x, (steinerLen (x ∘ Fin.castSucc) + nnDist x (Fin.last k))
        ∂(unitSquarePi (k + 1)) := by
    unfold expectedSteiner
    refine integral_mono (integrable_steinerLen (k + 1)) (hint.add hd) fun x => ?_
    have := steinerLen_le_succAbove_add hk x (Fin.last k)
    simpa [Fin.succAbove_last, Function.comp_def] using this
  rw [integral_add hint hd, ← hk0,
    ] at hle
  have h2 := h k hk
  have h3 := integral_nnDist_eq k (Fin.last k) id measurable_id
  simp only [id] at h3
  rw [h3] at hle
  calc _ ≤ _ := hle
    _ ≤ _ := by linarith

/-- **P2(ii), `j` steps.** `a_S (k+j) ≤ a_S k + C₁ j/√k` (induction from the one-step version). -/
theorem expectedSteiner_add_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ,
    expectedSteiner (k + j) ≤ expectedSteiner k + C₁ * j / Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := expectedSteiner_succ_le
  refine ⟨C, hC, fun k hk j => ?_⟩
  have hk' : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (k + j) (le_trans hk (Nat.le_add_right _ _))
    have h2 : C / Real.sqrt ((k + j : ℕ) : ℝ) ≤ C / Real.sqrt k := by
      apply div_le_div_of_nonneg_left hC.le hk'
      exact Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have h3 : C * ((j + 1 : ℕ) : ℝ) / Real.sqrt k = C * j / Real.sqrt k + C / Real.sqrt k := by
      push_cast; ring
    rw [← add_assoc, h3]
    linarith

/-- **P2(iii).** `a_S k ≤ C₂ √k` (from monotonicity, one-step increments, `a_S 0 = a_S 1 = 0`). -/
theorem expectedSteiner_le_sqrt : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℕ,
    expectedSteiner k ≤ C₂ * Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := expectedSteiner_succ_le
  have key : ∀ k : ℕ, 1 ≤ k → expectedSteiner (k + 1) ≤ 2 * C * Real.sqrt k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have := h 1 le_rfl
      simp only [expectedSteiner_one, Nat.cast_one, Real.sqrt_one, div_one, zero_add] at this ⊢
      linarith
    | succ k hk ih =>
      have h1 := h (k + 1) (by omega)
      have hs : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have htq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have ht0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have h2 : C / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * C * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * C * Real.sqrt k := by
        rw [div_le_iff₀ hs]
        nlinarith [sq_nonneg (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k), mul_pos hC hs]
      linarith
  refine ⟨2 * C, by positivity, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [expectedSteiner_zero]
  · exact (expectedSteiner_succ_ge k).trans (key k hk)

/-- **P2(v), upper.** `a_S n ≤ a_TSP n` (S5 upper, integrated). -/
theorem expectedSteiner_le_expectedTourLength (n : ℕ) :
    expectedSteiner n ≤ expectedTourLength n :=
  integral_mono (integrable_steinerLen n) (integrable_euclidTourLength n)
    fun x => steinerLen_le_euclidTourLength x

/-- **P2(v), lower.** `a_TSP n ≤ 2 a_S n` (S5 lower, integrated). -/
theorem expectedTourLength_le_two_mul_expectedSteiner (n : ℕ) :
    expectedTourLength n ≤ 2 * expectedSteiner n := by
  unfold expectedTourLength expectedSteiner
  rw [← integral_const_mul]
  exact integral_mono (integrable_euclidTourLength n) ((integrable_steinerLen n).const_mul 2)
    fun x => euclidTourLength_le_two_mul_steinerLen x

/-- **P2(iv).** `a_S n ≥ (c₀/2) √n` for `n ≥ 2`, `c₀ = bhhLower = 1/(2√(2π))`
(`expectedTourLength_ge` and P2(v)). -/
theorem expectedSteiner_ge (n : ℕ) (hn : 2 ≤ n) :
    bhhLower / 2 * Real.sqrt n ≤ expectedSteiner n := by
  have h1 := expectedTourLength_ge n hn
  have h2 := expectedTourLength_le_two_mul_expectedSteiner n
  have : bhhLower = 1 / (2 * Real.sqrt (2 * Real.pi)) := rfl
  rw [this]
  linarith

/-- Strip bound `a_S n ≤ 4 √n + 4` (P2(v) and `expectedTourLength_le_strip`); gives `β_S ≤ 4`. -/
theorem expectedSteiner_le_strip (n : ℕ) : expectedSteiner n ≤ 4 * Real.sqrt n + 4 :=
  (expectedSteiner_le_expectedTourLength n).trans (expectedTourLength_le_strip n)

end

end Steiner

end BHHLean
