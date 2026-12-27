import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.NNTailAux_B

/-!
# P1: nearest-neighbour distances for iid uniform points (M4 §2.2)

SKELETON v2.  All statements are about the law `unitSquareMeasure ⊗ unitSquarePi k` of a fresh
point `z` and `k` iid uniform points `x`, and the random variable `d(z; x) = nnDistTo z x`.
Proof (M4 §2.2): quarter disc of area `≥ π r²/4` inside the square for `r ≤ 1/2`,
`P(d > r) ≤ (1 - π r²/4)^k`, layer cake; lower bound by the union bound `P(d < r) ≤ k π r²`.
-/

open MeasureTheory

namespace BHHLean

noncomputable section

/-- The joint law of `(z, x)`: a fresh uniform point and `k` iid uniform points. -/
def nnLaw (k : ℕ) : Measure (Pt × (Fin k → Pt)) :=
  unitSquareMeasure.prod (unitSquarePi k)

instance (k : ℕ) : IsProbabilityMeasure (nnLaw k) := by unfold nnLaw; infer_instance

/-- **Bridge / exchangeability.** For `x ∼ unitSquarePi (k+1)` and any index `i`, `φ (d_i)` has the
same expectation as `φ (d(z; x))` under `nnLaw k` (peel coordinate `i`,
`measurePreserving_piFinSuccAbove`).  Covers `φ = id` and `φ = (·)²`. -/
theorem integral_nnDist_eq (k : ℕ) (i : Fin (k + 1)) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ x, φ (nnDist x i) ∂(unitSquarePi (k + 1)) = ∫ p, φ (nnDistTo p.1 p.2) ∂(nnLaw k) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => unitSquareMeasure) i
  exact hmp.integral_comp' (g := fun q : Pt × (Fin k → Pt) => φ (nnDistTo q.1 q.2))

lemma measurable_nnDist_aux (k : ℕ) (i : Fin (k + 1)) :
    Measurable (fun x : Fin (k + 1) → Pt => nnDist x i) := by
  have h2 : Measurable (fun x : Fin (k + 1) → Pt => ((x i, x ∘ i.succAbove) : Pt × (Fin k → Pt))) :=
    Measurable.prodMk (measurable_pi_apply i)
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (i.succAbove j))
  exact ((measurable_nnDistTo k).comp h2 :)

lemma ae_nnDist_le_aux (k : ℕ) (i : Fin (k + 1)) :
    ∀ᵐ x ∂unitSquarePi (k + 1), 0 ≤ nnDist x i ∧ nnDist x i ≤ Real.sqrt 2 := by
  filter_upwards [ae_mem_unitSquare_pi (k + 1)] with x hx
  refine ⟨nnDist_nonneg x i, ?_⟩
  cases k with
  | zero => simp [nnDist, nnDistTo]
  | succ m =>
    exact (nnDistTo_le _ _ 0).trans (euclidDist_le_sqrt_two (hx _) (hx _))

/-- `d_i` is integrable for `unitSquarePi (k+1)` (measurable, `≤ √2` a.e.); needed to split
integrals in P2(ii), P2(iv), T2. -/
theorem integrable_nnDist (k : ℕ) (i : Fin (k + 1)) :
    Integrable (fun x : Fin (k + 1) → Pt => nnDist x i) (unitSquarePi (k + 1)) := by
  refine Integrable.of_bound (C := Real.sqrt 2) (measurable_nnDist_aux k i).aestronglyMeasurable ?_
  filter_upwards [ae_nnDist_le_aux k i] with x hx
  rw [Real.norm_of_nonneg hx.1]; exact hx.2

/-- `d_i²` is integrable for `unitSquarePi (k+1)`. -/
theorem integrable_nnDist_sq (k : ℕ) (i : Fin (k + 1)) :
    Integrable (fun x : Fin (k + 1) → Pt => nnDist x i ^ 2) (unitSquarePi (k + 1)) := by
  refine Integrable.of_bound (C := 2)
    ((measurable_nnDist_aux k i).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_nnDist_le_aux k i] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith [hx.1, hx.2]

/-- **P1 (NN tail, second moment).** `E d(z; x₁…x_k)² ≤ C/k` for `k ≥ 1`, absolute constant `C`
(M4: `C = C_d²`).  -/
theorem integral_nnDistTo_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw k) ≤ C / k :=
  ⟨8, by norm_num, fun k hk => integral_d2_le_B k hk⟩

/-- **P1 (NN tail, first moment).** `E d(z; x₁…x_k) ≤ C/√k` for `k ≥ 1` (Cauchy–Schwarz). -/
theorem integral_nnDistTo_le : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) ≤ C / Real.sqrt k := by
  refine ⟨3, by norm_num, fun k hk => ?_⟩
  have h := integral_d_le_B k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have : Real.sqrt (8 / k) ≤ 3 / Real.sqrt k := by
    rw [Real.sqrt_div (by norm_num)]
    exact div_le_div_of_nonneg_right h8 (Real.sqrt_nonneg _)
  exact h.trans this

/-- **P1' (NN lower bound, M4 P2(iv)).** With `n = k+1 ≥ 2` points,
`E d ≥ r/2` for `r = 1/√(2π n)`, i.e. `E d(z; x₁…x_k) ≥ 1 / (2 √(2π (k+1)))`. -/
theorem integral_nnDistTo_ge (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * Real.sqrt (2 * Real.pi * (k + 1))) ≤ ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) :=
  integral_d_ge_B k hk

end

end BHHLean
