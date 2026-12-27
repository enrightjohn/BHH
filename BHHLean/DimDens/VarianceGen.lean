import BHHLean.DimDens.Defs
import BHHLean.DimDens.Packing
import BHHLean.Variance

/-!
# D-Var_d, part 2: `Var L_n ≤ 16 d n^((d-2)/d)` for EVERY law on the cube (X1 §2.1)

Fork of `Dens.VarianceGen`.  Efron-Stein in comparison form (`BHHLean.variance_le_sum_integral_sq_sub`,
any law) with `gᵢ = L(x_{-i})`, `0 ≤ L - gᵢ ≤ 2 nnDist x i` (`Dim.euclidTourLength_succAbove_le`,
`Dim.euclidTourLength_le_succAbove_add`) and the packing bound `∑ᵢ nnDist² ≤ 4 d n^((d-2)/d)`:
`Var L ≤ ∑ᵢ E (L - gᵢ)² ≤ E ∑ᵢ 4 nnDist² ≤ 16 d n^((d-2)/d)`.  (`d = 2`: 32.)
-/

open MeasureTheory ProbabilityTheory Function

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- **D-Var_d.**  Any probability law `μ` carried by the cube, `d ≥ 2`, `n ≥ 2`:
`Var_{μ^n} L ≤ 16 d n^((d-2)/d)`. -/
theorem variance_euclidTourLength_le_gen (hd : 2 ≤ d) (μ : Measure (Dim.Pt d))
    [IsProbabilityMeasure μ] (hμ : μ (Dim.unitCube d)ᶜ = 0) {n : ℕ} (hn : 2 ≤ n) :
    variance (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x) (Measure.pi fun _ : Fin n => μ) ≤
      16 * d * (n : ℝ) ^ (((d : ℝ) - 2) / d) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set π : Measure (Fin (k + 1) → Dim.Pt d) := Measure.pi fun _ : Fin (k + 1) => μ with hπ
  set g : Fin (k + 1) → (Fin (k + 1) → Dim.Pt d) → ℝ := fun i x => Dim.euclidTourLength (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (Dim.measurable_euclidTourLength k).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_euclidTourLength_gen μ hμ (k + 1)
  have hae := ae_mem_unitCube_pi_gen μ hμ (k + 1)
  have hgL : ∀ i, MemLp (g i) 2 π := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (k * Real.sqrt d) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Dim.euclidTourLength_nonneg _)]
    exact Dim.euclidTourLength_le_mul_sqrt_dim _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := variance_le_sum_integral_sq_sub μ
    (Dim.measurable_euclidTourLength (k + 1)) hfL g hgm hgL hg
  have hint : ∀ i, Integrable (fun x => (Dim.euclidTourLength x - g i x) ^ 2) π :=
    fun i => (hfL.sub (hgL i)).integrable_sq
  have hsum : ∑ i, ∫ x, (Dim.euclidTourLength x - g i x) ^ 2 ∂π ≤ (16 * d * ((k + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / d)) := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    calc ∫ x, ∑ i, (Dim.euclidTourLength x - g i x) ^ 2 ∂π ≤ ∫ _x, ((16 * d * ((k + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / d)) : ℝ) ∂π := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            Finset.sum_nonneg fun i _ => sq_nonneg _) (integrable_const _) ?_
          filter_upwards [hae] with x hx
          have hpack := sum_nnDist_sq_le hd hk x hx
          calc ∑ i, (Dim.euclidTourLength x - g i x) ^ 2 ≤ ∑ i, 4 * Dim.nnDist x i ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have a := Dim.euclidTourLength_succAbove_le x i
                have b := Dim.euclidTourLength_le_succAbove_add hk x i
                have c := Dim.nnDist_nonneg x i
                simp only [hgdef]
                nlinarith
            _ = 4 * ∑ i, Dim.nnDist x i ^ 2 := by rw [Finset.mul_sum]
            _ ≤ (16 * d * ((k + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / d)) := by linarith
      _ = (16 * d * ((k + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / d)) := by simp
  exact hES.trans hsum



end

end DimDens

end BHHLean
