import BHHLean.Steiner.Cont
import BHHLean.Variance

/-!
# Steiner, step 8: `Var S_n ≤ V` (S1 §4 Variance)

SKELETON S.  Efron–Stein in comparison form (`variance_le_sum_integral_sq_sub`, UNCHANGED) with
`gᵢ(x) = S (x ∘ succAbove i)` (independent of `xᵢ`, measurable by S6, `L²` by
`memLp_steinerLen`).  By S1 and S2: `0 ≤ S x - gᵢ x ≤ nnDist x i` (constant `1`, TSP: `2`), so
`Var S_n ≤ ∑ᵢ E nnDistᵢ² = n E d² ≤ n C'/(n-1) ≤ 2 C'` (TSP: `8 C'`), `C'` from
`integral_nnDistTo_sq_le`.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

namespace Steiner

noncomputable section

/-- **T2 for `S`.** `Var S_n ≤ V` for all `n ≥ 2` (`V = 2 C'`). -/
theorem variance_steinerLen_le : ∃ V : ℝ, 0 < V ∧ ∀ n : ℕ, 2 ≤ n →
    variance (fun x : Fin n → Pt => steinerLen x) (unitSquarePi n) ≤ V := by
  obtain ⟨C, hC, hCk⟩ := integral_nnDistTo_sq_le
  refine ⟨2 * C, by positivity, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set g : Fin (k + 1) → (Fin (k + 1) → Pt) → ℝ := fun i x => steinerLen (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (measurable_steinerLen k).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_steinerLen (k + 1)
  have hgL : ∀ i, MemLp (g i) 2 (Measure.pi fun _ : Fin (k + 1) => unitSquareMeasure) := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (k * Real.sqrt 2) ?_
    filter_upwards [ae_mem_unitSquare_pi (k + 1)] with x hx
    rw [Real.norm_of_nonneg (steinerLen_nonneg _)]
    exact steinerLen_le_mul_sqrt_two _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := variance_le_sum_integral_sq_sub unitSquareMeasure
    (measurable_steinerLen (k + 1)) hfL g hgm hgL hg
  have hpt : ∀ i : Fin (k + 1), ∫ x, (steinerLen x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
      C / k := by
    intro i
    have h1 : ∫ x, (steinerLen x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
        ∫ x, nnDist x i ^ 2 ∂(unitSquarePi (k + 1)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (integrable_nnDist_sq k i) (Filter.Eventually.of_forall fun x => ?_)
      have a := steinerLen_succAbove_le x i
      have b := steinerLen_le_succAbove_add hk x i
      have c := nnDist_nonneg x i
      simp only [hgdef]
      nlinarith
    have h2 : ∫ x, nnDist x i ^ 2 ∂(unitSquarePi (k + 1)) =
        ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw k) :=
      integral_nnDist_eq k i (fun t => t ^ 2) (measurable_id.pow_const 2)
    have h3 := hCk k hk
    linarith
  have hsum : ∑ i : Fin (k + 1), ∫ x, (steinerLen x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
      (k + 1 : ℕ) * (C / k) := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    simp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  calc _ ≤ _ := hES
    _ ≤ _ := hsum
    _ ≤ (2 * k) * (C / k) := by gcongr
    _ = 2 * C := by field_simp

end

end Steiner

end BHHLean
