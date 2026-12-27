import BHHLean.Dens.Defs
import BHHLean.Dens.Packing
import BHHLean.Variance

/-!
# D-Var, part 2: `Var L_n ≤ 32` for EVERY law on the unit square (D2 doc §2.1)

Efron–Stein in comparison form (`variance_le_sum_integral_sq_sub`, valid for any `μ`) with
`gᵢ = L(x_{-i})`, `0 ≤ L - gᵢ ≤ 2 nnDist x i` (G1 `euclidTourLength_succAbove_le`, G2
`euclidTourLength_le_succAbove_add`), and the packing bound `∑ᵢ nnDist² ≤ 8`: hence
`Var L ≤ ∑ᵢ E (L - gᵢ)² ≤ E ∑ᵢ 4 nnDist² ≤ 32`.  No density, no `E d² ≤ C/n`, no exchangeability.
-/

open MeasureTheory ProbabilityTheory Function

namespace BHHLean

namespace Dens

noncomputable section

/-- **D-Var.**  Any probability law `μ` carried by the unit square, `n ≥ 2`:
`Var_{μ^n} L ≤ 32`. -/
theorem variance_euclidTourLength_le_gen (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0) {n : ℕ} (hn : 2 ≤ n) :
    variance (fun x : Fin n → Pt => euclidTourLength x) (Measure.pi fun _ : Fin n => μ) ≤ 32 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set π : Measure (Fin (k + 1) → Pt) := Measure.pi fun _ : Fin (k + 1) => μ with hπ
  set g : Fin (k + 1) → (Fin (k + 1) → Pt) → ℝ := fun i x => euclidTourLength (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (measurable_euclidTourLength k).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_euclidTourLength_gen μ hμ (k + 1)
  have hae := ae_mem_unitSquare_pi_gen μ hμ (k + 1)
  have hgL : ∀ i, MemLp (g i) 2 π := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (k * Real.sqrt 2) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (euclidTourLength_nonneg _)]
    exact euclidTourLength_le_mul_sqrt_two _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := variance_le_sum_integral_sq_sub μ
    (measurable_euclidTourLength (k + 1)) hfL g hgm hgL hg
  have hint : ∀ i, Integrable (fun x => (euclidTourLength x - g i x) ^ 2) π :=
    fun i => (hfL.sub (hgL i)).integrable_sq
  have hsum : ∑ i, ∫ x, (euclidTourLength x - g i x) ^ 2 ∂π ≤ 32 := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    calc ∫ x, ∑ i, (euclidTourLength x - g i x) ^ 2 ∂π ≤ ∫ _x, (32 : ℝ) ∂π := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            Finset.sum_nonneg fun i _ => sq_nonneg _) (integrable_const _) ?_
          filter_upwards [hae] with x hx
          have hpack := sum_nnDist_sq_le hk x hx
          calc ∑ i, (euclidTourLength x - g i x) ^ 2 ≤ ∑ i, 4 * nnDist x i ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have a := euclidTourLength_succAbove_le x i
                have b := euclidTourLength_le_succAbove_add hk x i
                have c := nnDist_nonneg x i
                simp only [hgdef]
                nlinarith
            _ = 4 * ∑ i, nnDist x i ^ 2 := by rw [Finset.mul_sum]
            _ ≤ 32 := by linarith
      _ = 32 := by simp
  exact hES.trans hsum

end

end Dens

end BHHLean
