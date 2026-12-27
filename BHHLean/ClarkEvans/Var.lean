import BHHLean.ClarkEvans.Delete
import BHHLean.ClarkEvans.SecondMoment
import BHHLean.Variance

/-!
# Clark–Evans, variance T-V (C1 §2.4, §4 `Var`)

Comparison-form Efron–Stein (`variance_le_sum_integral_sq_sub`) with `gⱼ(x) = N(x₋ⱼ)` (independent of
`xⱼ`): `Var N_n ≤ ∑ⱼ E (N - gⱼ)² ≤ 49 ∑ⱼ E Dⱼ² = 49 n E_{nnLaw(n-1)} d₂² ≤ 49·48·n/(n-1) ≤ 3528`
by `nnSum_sub_le_seven`, `integral_nn2To_sq_peel`, `integral_nn2To_sq_le`.  Shape: copy of
`variance_euclidTourLength_le`.  Pitfall: `gⱼ` must satisfy `gⱼ(update x j b) = gⱼ x`, be `MemLp 2`.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-- `N` is `L²` (measurable, `≤ n √2` a.e.). -/
theorem memLp_nnSum (n : ℕ) :
    MemLp (fun x : Fin n → Pt => nnSum x) 2 (unitSquarePi n) := by
  refine MemLp.of_bound (measurable_nnSum n).aestronglyMeasurable (n * Real.sqrt 2) ?_
  filter_upwards [ae_mem_unitSquare_pi n] with x hx
  rw [Real.norm_of_nonneg (nnSum_nonneg _)]
  exact nnSum_le_of_mem x hx

/-- **T-V.** `Var N_n ≤ 3600` for all `n ≥ 3` (C1 §2.4; truth `≈ 0.09`). -/
theorem variance_nnSum_le (n : ℕ) (hn : 3 ≤ n) :
    variance (fun x : Fin n → Pt => nnSum x) (unitSquarePi n) ≤ 3600 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  set g : Fin (m + 1) → (Fin (m + 1) → Pt) → ℝ := fun i x => nnSum (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (measurable_nnSum m).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_nnSum (m + 1)
  have hgL : ∀ i, MemLp (g i) 2 (Measure.pi fun _ : Fin (m + 1) => unitSquareMeasure) := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (m * Real.sqrt 2) ?_
    filter_upwards [ae_mem_unitSquare_pi (m + 1)] with x hx
    rw [Real.norm_of_nonneg (nnSum_nonneg _)]
    exact nnSum_le_of_mem _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := variance_le_sum_integral_sq_sub unitSquareMeasure
    (measurable_nnSum (m + 1)) hfL g hgm hgL hg
  have hpt : ∀ i : Fin (m + 1), ∫ x, (nnSum x - g i x) ^ 2 ∂(unitSquarePi (m + 1)) ≤
      49 * (48 / m) := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => unitSquareMeasure) i
    have hint : Integrable (fun x : Fin (m + 1) → Pt => nn2To (x i) (x ∘ i.succAbove) ^ 2)
        (unitSquarePi (m + 1)) :=
      hmp.integrable_comp_of_integrable (g := fun q : Pt × (Fin m → Pt) => nn2To q.1 q.2 ^ 2)
        (integrable_nn2To_sq m)
    have h1 : ∫ x, (nnSum x - g i x) ^ 2 ∂(unitSquarePi (m + 1)) ≤
        ∫ x, 49 * nn2To (x i) (x ∘ i.succAbove) ^ 2 ∂(unitSquarePi (m + 1)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (hint.const_mul 49) (Filter.Eventually.of_forall fun x => ?_)
      have a := nnSum_sub_le_seven hm x i
      have b : 0 ≤ nn2To (x i) (x ∘ i.succAbove) := by
        unfold nn2To
        exact Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => euclidDist_nonneg _ _
      have c : (nnSum x - g i x) ^ 2 = |nnSum x - nnSum (x ∘ i.succAbove)| ^ 2 := by
        rw [sq_abs]
      simp only [hgdef]
      rw [c]
      nlinarith [abs_nonneg (nnSum x - nnSum (x ∘ i.succAbove))]
    have h2 : ∫ x, 49 * nn2To (x i) (x ∘ i.succAbove) ^ 2 ∂(unitSquarePi (m + 1)) =
        49 * ∫ p, nn2To p.1 p.2 ^ 2 ∂(nnLaw m) := by
      rw [integral_const_mul, integral_nn2To_sq_peel]
    have h3 := integral_nn2To_sq_le m hm
    linarith
  have hsum : ∑ i : Fin (m + 1), ∫ x, (nnSum x - g i x) ^ 2 ∂(unitSquarePi (m + 1)) ≤
      (m + 1 : ℕ) * (49 * (48 / m)) := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    simp
  have hmpos : (0 : ℝ) < m := by positivity
  have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 3 / 2 * m := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    linarith
  calc _ ≤ _ := hES
    _ ≤ _ := hsum
    _ ≤ (3 / 2 * m) * (49 * (48 / m)) := by gcongr
    _ = 3528 := by field_simp; norm_num
    _ ≤ 3600 := by norm_num

end

end BHHLean
