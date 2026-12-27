import BHHLean.RandMST.Delete
import BHHLean.Variance

/-!
# Random Euclidean MST, variance bound (R1 §2.4, `L-var`)

Comparison-form Efron–Stein (`variance_le_sum_integral_sq_sub`) with `g_j(x) = M(x ∘ succAbove j)`
(free of `x_j`, `≤ n√2`): `Var M_n ≤ ∑_j E (M - g_j)² ≤ 64 ∑_j E d_j² = 64 n E_{nnLaw(n-1)} d²`
by `abs_mstE_sub_le`, `integral_nnDist_eq`, `integral_nnDistTo_sq_le`.  Copy of
`variance_euclidTourLength_le` (`K = 8` replaces `2`); no second-neighbour/`L3` argument.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-- `M_n` is `L²` (measurable, `≤ n√2` a.e.). -/
theorem memLp_mstE (n : ℕ) : MemLp (fun x : Fin n → Pt => mstE x) 2 (unitSquarePi n) := by
  refine MemLp.of_bound (measurable_mstE n).aestronglyMeasurable (n * Real.sqrt 2) ?_
  filter_upwards [ae_mem_unitSquare_pi n] with x hx
  rw [Real.norm_of_nonneg (mstE_nonneg _)]
  exact mstE_le_mul_sqrt_two x hx

/-- **L-var.** `Var M_n ≤ V` for all `n ≥ 2`, an absolute constant (truth `≈ 0.04`). -/
theorem variance_mstE_le : ∃ V : ℝ, 0 < V ∧ ∀ n : ℕ, 2 ≤ n →
    variance (fun x : Fin n → Pt => mstE x) (unitSquarePi n) ≤ V := by
  obtain ⟨C, hC, hCk⟩ := integral_nnDistTo_sq_le
  refine ⟨128 * C, by positivity, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set g : Fin (k + 1) → (Fin (k + 1) → Pt) → ℝ := fun i x => mstE (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (measurable_mstE k).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_mstE (k + 1)
  have hgL : ∀ i, MemLp (g i) 2 (Measure.pi fun _ : Fin (k + 1) => unitSquareMeasure) := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (k * Real.sqrt 2) ?_
    filter_upwards [ae_mem_unitSquare_pi (k + 1)] with x hx
    rw [Real.norm_of_nonneg (mstE_nonneg _)]
    exact mstE_le_mul_sqrt_two _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := variance_le_sum_integral_sq_sub unitSquareMeasure
    (measurable_mstE (k + 1)) hfL g hgm hgL hg
  have hpt : ∀ i : Fin (k + 1), ∫ x, (mstE x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
      64 * (C / k) := by
    intro i
    have h1 : ∫ x, (mstE x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
        ∫ x, 64 * nnDist x i ^ 2 ∂(unitSquarePi (k + 1)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        ((integrable_nnDist_sq k i).const_mul 64) (Filter.Eventually.of_forall fun x => ?_)
      have a := abs_mstE_sub_le x i
      have c := nnDist_nonneg x i
      simp only [hgdef]
      have : (mstE x - mstE (x ∘ i.succAbove)) ^ 2 = |mstE x - mstE (x ∘ i.succAbove)| ^ 2 :=
        (sq_abs _).symm
      rw [this]
      nlinarith [abs_nonneg (mstE x - mstE (x ∘ i.succAbove))]
    have h2 : ∫ x, 64 * nnDist x i ^ 2 ∂(unitSquarePi (k + 1)) =
        64 * ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw k) := by
      rw [integral_const_mul]
      congr 1
      exact integral_nnDist_eq k i (fun t => t ^ 2) (measurable_id.pow_const 2)
    have h3 := hCk k hk
    linarith
  have hsum : ∑ i : Fin (k + 1), ∫ x, (mstE x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
      (k + 1 : ℕ) * (64 * (C / k)) := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    simp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  calc _ ≤ _ := hES
    _ ≤ _ := hsum
    _ ≤ (2 * k) * (64 * (C / k)) := by gcongr
    _ = 128 * C := by field_simp; ring

end

end BHHLean
