import BHHLean.Tail.Moments

/-!
# T1 §3.5 "Tail": the sub-exponential tail of `L_n` (**S1**) (`docs/proofs/T1_tail.md`)

Markov on `a^(2k)` with `k = ⌊t/14⌋` and `‖a‖_{2k} ≤ 7k` (`lpNorm_cen_le`):
`P(|L_n - E L_n| ≥ t) ≤ 4 · 2^(-t/7) = 4 exp(-t/C)`, `C = 7/ln 2 < 10.1`, two-sided, uniform in `n ≥ 2`
and in the law `μ` on the unit square.  NOT a Gaussian tail (T1 §6).

SKELETON: `tail_le` is `sorry`; `tail_exp` is glue.
-/

open MeasureTheory

namespace BHHLean

namespace Tail

noncomputable section

/-- **S1, base-2 form** (T1 §1).  For `t ≥ 0`, `n ≥ 2`, every law `μ` on the unit square:
`P(|L_n - E L_n| ≥ t) ≤ 4 · 2^(-t/7)`. -/
theorem tail_le (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {x | t ≤ |cen μ n x|} ≤ 4 * (2 : ℝ) ^ (-t / 7) := by
  set P := Measure.pi fun _ : Fin n => μ with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  by_cases h14 : t < 14
  · have h1 : P.real {x | t ≤ |cen μ n x|} ≤ 1 := measureReal_le_one
    have h2 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-t / 7) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  · rw [not_lt] at h14
    have htpos : 0 < t := by linarith
    set k := ⌊t / 14⌋₊ with hk
    have hk1 : 1 ≤ k := by
      rw [hk]; exact Nat.le_floor (by norm_num; linarith)
    set f : (Fin n → Pt) → ℝ := fun x => |cen μ n x| ^ (2 * k) with hf
    have hcm : Measurable (cen μ n) :=
      (measurable_euclidTourLength n).sub measurable_const
    have hfint : Integrable f P := by
      refine Integrable.of_bound (C := (n * Real.sqrt 2 + Dens.lawTour μ n) ^ (2 * k)) ?_ ?_
      · exact ((hcm.abs).pow_const _).aestronglyMeasurable
      · filter_upwards [Dens.ae_mem_unitSquare_pi_gen μ hμ n] with x hx
        have hL := euclidTourLength_le_mul_sqrt_two x hx
        have hL0 := euclidTourLength_nonneg x
        have hm0 := Dens.lawTour_nonneg μ n
        rw [Real.norm_of_nonneg (by positivity)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [abs_le]; unfold cen; constructor <;> nlinarith
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => (by positivity : 0 ≤ f x)) hfint (t ^ (2 * k))
    have hsub : {x | t ≤ |cen μ n x|} ⊆ {x | t ^ (2 * k) ≤ f x} := by
      intro x hx
      exact pow_le_pow_left₀ htpos.le hx _
    have hmono : P.real {x | t ≤ |cen μ n x|} ≤ P.real {x | t ^ (2 * k) ≤ f x} :=
      measureReal_mono hsub
    have hE : ∫ x, f x ∂P ≤ (7 * (k : ℝ)) ^ (2 * k) := by
      have hl := lpNorm_cen_le μ hμ hn hk1
      have hE0 : 0 ≤ ∫ x, f x ∂P := integral_nonneg fun x => by positivity
      have hkpos : (0 : ℝ) < 2 * k := by positivity
      have : ∫ x, f x ∂P = ((∫ x, f x ∂P) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hE0]
        have : 1 / (2 * (k : ℝ)) * ((2 * k : ℕ) : ℝ) = 1 := by
          push_cast; field_simp
        rw [this, Real.rpow_one]
      rw [this]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hE0 _) hl _
    have htk : 0 < t ^ (2 * k) := by positivity
    have hP1 : P.real {x | t ≤ |cen μ n x|} ≤ (7 * (k : ℝ) / t) ^ (2 * k) := by
      rw [div_pow, le_div_iff₀ htk]
      calc P.real {x | t ≤ |cen μ n x|} * t ^ (2 * k)
          ≤ P.real {x | t ^ (2 * k) ≤ f x} * t ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hmono htk.le
        _ = t ^ (2 * k) * P.real {x | t ^ (2 * k) ≤ f x} := by ring
        _ ≤ _ := hmark.trans hE
    exact hP1.trans (tail_numeric t h14)

/-- **S1, exponential form.**  There is an absolute constant `C > 0` such that for every law `μ` on
the unit square, `n ≥ 2` and `t ≥ 0`:
`P(|L_n - E L_n| ≥ t) ≤ C exp(-t/C)` (`C = 11` works). -/
theorem tail_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Pt) [IsProbabilityMeasure μ], μ unitSquareᶜ = 0 →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 ≤ t →
        (Measure.pi fun _ : Fin n => μ).real
            {x | t ≤ |euclidTourLength x - ∫ y, euclidTourLength y ∂(Measure.pi fun _ : Fin n => μ)|}
          ≤ C * Real.exp (-t / C) := by
  refine ⟨11, by norm_num, fun μ _ hμ n hn t ht => ?_⟩
  refine (tail_le μ hμ hn ht).trans ?_
  have h2 : (2 : ℝ) ^ (-t / 7) = Real.exp (Real.log 2 * (-t / 7)) :=
    Real.rpow_def_of_pos (by norm_num) _
  have hlog := Real.log_two_gt_d9
  have : Real.exp (Real.log 2 * (-t / 7)) ≤ Real.exp (-t / 11) := by
    apply Real.exp_le_exp.2
    nlinarith
  rw [h2]
  have := Real.exp_nonneg (-t / 11)
  nlinarith

end

end Tail

end BHHLean
