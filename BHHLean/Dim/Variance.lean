import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeom
import BHHLean.Dim.NNTail
import BHHLean.Variance

/-!
# Efron–Stein bridge and `Var L_n ≤ V n^((d-2)/d)` in dimension `d` (D1 §1.8, T2_d)

SKELETON.  Efron–Stein in comparison form is DIMENSION-FREE and is reused unchanged by import:
`BHHLean.variance_le_sum_integral_sq_sub` (generic measurable space, `MemLp 2`, `gᵢ` independent of
coordinate `i`).  Here `f = L`, `gᵢ = L(x_{-i})` (`n ≥ 2`), `0 ≤ f - gᵢ ≤ 2 dᵢ` (G1, G2), so
`Var L_n ≤ 4 n E d₁² ≤ 4 C_d² n (n-1)^{-2/d} ≤ 8 C_d² n^((d-2)/d)` using `(n/(n-1))^{2/d} ≤ 2`.
For `d = 2` the exponent is `0` (the 2D `V`); for `d ≥ 3` the variance is NOT bounded, so the
hypothesis is kept as `V * n^((d-2)/d)` (D1 §4).  Exponent `(d-2)/d` is cast before dividing.
-/

open MeasureTheory ProbabilityTheory Function

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- Real-exponent bookkeeping: `(k+1) k^{-2/d} ≤ 2 (k+1)^((d-2)/d)` for `k ≥ 1`, `d ≥ 2`. -/
lemma succ_mul_rpow_le (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) * (k : ℝ) ^ (-(2 / (d : ℝ))) ≤ 2 * ((k : ℝ) + 1) ^ (((d : ℝ) - 2) / d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set e : ℝ := 2 / (d : ℝ) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one hd0]; exact hd'
  have hexp : ((d : ℝ) - 2) / d = 1 - e := by rw [he]; field_simp
  have hA : 0 < (k : ℝ) ^ e := Real.rpow_pos_of_pos hk0 _
  have hB : 0 < ((k : ℝ) + 1) ^ e := Real.rpow_pos_of_pos (by linarith) _
  have h1 : ((k : ℝ) + 1) ^ e ≤ 2 * (k : ℝ) ^ e := by
    calc ((k : ℝ) + 1) ^ e ≤ (2 * (k : ℝ)) ^ e :=
          Real.rpow_le_rpow (by linarith) (by linarith) he0.le
      _ = 2 ^ e * (k : ℝ) ^ e := Real.mul_rpow (by norm_num) hk0.le
      _ ≤ 2 * (k : ℝ) ^ e := by
          refine mul_le_mul_of_nonneg_right ?_ hA.le
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  have h2 : ((k : ℝ) ^ e)⁻¹ ≤ 2 * (((k : ℝ) + 1) ^ e)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hA hB]
    linarith
  rw [hexp, Real.rpow_neg hk0.le, Real.rpow_sub (by linarith), Real.rpow_one]
  calc ((k : ℝ) + 1) * ((k : ℝ) ^ e)⁻¹ ≤ ((k : ℝ) + 1) * (2 * (((k : ℝ) + 1) ^ e)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 2 * (((k : ℝ) + 1) / ((k : ℝ) + 1) ^ e) := by ring

/-- **T2_d.** `Var L_n ≤ V n^((d-2)/d)` for all `n ≥ 2`, `d ≥ 2` (D1 §1.8: `V = 8 C_d²`). -/
theorem variance_euclidTourLength_le (hd : 2 ≤ d) : ∃ V : ℝ, 0 < V ∧ ∀ n : ℕ, 2 ≤ n →
    variance (fun x : Fin n → Pt d => euclidTourLength x) (cubePi d n) ≤
      V * (n : ℝ) ^ (((d : ℝ) - 2) / d) := by
  obtain ⟨C, hC, hCk⟩ := integral_nnDistTo_sq_le (d := d) hd
  refine ⟨8 * C, by positivity, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set g : Fin (k + 1) → (Fin (k + 1) → Pt d) → ℝ := fun i x => euclidTourLength (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (measurable_euclidTourLength k).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_euclidTourLength (d := d) (k + 1)
  have hgL : ∀ i, MemLp (g i) 2 (Measure.pi fun _ : Fin (k + 1) => cubeMeasure d) := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (k * Real.sqrt d) ?_
    filter_upwards [ae_mem_unitCube_pi (d := d) (k + 1)] with x hx
    rw [Real.norm_of_nonneg (euclidTourLength_nonneg _)]
    exact euclidTourLength_le_mul_sqrt_dim _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := BHHLean.variance_le_sum_integral_sq_sub (cubeMeasure d)
    (measurable_euclidTourLength (k + 1)) hfL g hgm hgL hg
  have hpt : ∀ i : Fin (k + 1), ∫ x, (euclidTourLength x - g i x) ^ 2 ∂(cubePi d (k + 1)) ≤
      4 * (C * (k : ℝ) ^ (-(2 / (d : ℝ)))) := by
    intro i
    have h1 : ∫ x, (euclidTourLength x - g i x) ^ 2 ∂(cubePi d (k + 1)) ≤
        ∫ x, 4 * nnDist x i ^ 2 ∂(cubePi d (k + 1)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        ((integrable_nnDist_sq k i).const_mul 4) (Filter.Eventually.of_forall fun x => ?_)
      have a := euclidTourLength_succAbove_le x i
      have b := euclidTourLength_le_succAbove_add hk x i
      have c := nnDist_nonneg x i
      simp only [hgdef]
      nlinarith
    have h2 : ∫ x, 4 * nnDist x i ^ 2 ∂(cubePi d (k + 1)) =
        4 * ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw d k) := by
      rw [integral_const_mul]
      congr 1
      exact integral_nnDist_eq k i (fun t => t ^ 2) (measurable_id.pow_const 2)
    have h3 := hCk k hk
    linarith
  have hsum : ∑ i : Fin (k + 1), ∫ x, (euclidTourLength x - g i x) ^ 2 ∂(cubePi d (k + 1)) ≤
      (k + 1 : ℕ) * (4 * (C * (k : ℝ) ^ (-(2 / (d : ℝ))))) := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    simp
  have hrp := succ_mul_rpow_le hd hk
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  calc _ ≤ _ := hES
    _ ≤ _ := hsum
    _ = 4 * C * (((k : ℝ) + 1) * (k : ℝ) ^ (-(2 / (d : ℝ)))) := by rw [hcast]; ring
    _ ≤ 4 * C * (2 * ((k : ℝ) + 1) ^ (((d : ℝ) - 2) / d)) :=
        mul_le_mul_of_nonneg_left hrp (by positivity)
    _ = 8 * C * ((k + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / d) := by rw [hcast]; ring

end

end Dim

end BHHLean
