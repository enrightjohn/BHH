import BHHLean.Steiner.Defs

/-!
# Steiner, step 3: Lipschitz continuity, measurability, `L²`, and `a_S(n) = E S_n` (S1 S6)

SKELETON S.  `S` is not an infimum of countably many measurable maps, so measurability is derived
from continuity, itself from the Lipschitz bound S6
`|S x - S x'| ≤ ∑ᵢ |xᵢ - x'ᵢ|` (LM with `κ = ι`, partner `x i`: for any `(m, y)` take terminals `x'`
and Steiner family `(x, y)`; inf over `(m, y)`; swap `x, x'`).  Alternatives (not used):
`S` is an inf of continuous maps, hence upper semicontinuous (`UpperSemicontinuous.measurable`).
-/

open MeasureTheory

namespace BHHLean

namespace Steiner

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- **S6 (Lipschitz).** `|S x - S x'| ≤ ∑ᵢ |xᵢ - x'ᵢ|`. -/
theorem abs_steinerOn_sub_le (x x' : ι → Pt) :
    |steinerOn x - steinerOn x'| ≤ ∑ i, euclidDist (x i) (x' i) := by
  have key : ∀ x x' : ι → Pt, steinerOn x' ≤ steinerOn x + ∑ i, euclidDist (x' i) (x i) := by
    intro x x'
    have : steinerOn x' - ∑ i, euclidDist (x' i) (x i) ≤ steinerOn x := by
      refine le_steinerOn fun m y => ?_
      have h1 : steinerOn x' ≤ mstOn (Sum.elim x' (Sum.elim x y)) :=
        steinerOn_le_mstOn_sumElim x' (Sum.elim x y)
      have h2 : mstOn (Sum.elim x' (Sum.elim x y)) = mstOn (Sum.elim (Sum.elim x y) x') := by
        have := mstOn_comp_equiv (Equiv.sumComm ι (ι ⊕ Fin m)) (Sum.elim (Sum.elim x y) x')
        rw [← this]
        congr 1
        funext a
        cases a <;> rfl
      have h3 := mstOn_sumElim_le_star (Sum.elim x y) x' (fun k => Sum.inl k)
      simp only [Sum.elim_inl] at h3
      linarith
    linarith
  rw [abs_le]
  have a := key x x'
  have b := key x' x
  simp only [euclidDist_comm (x' _) (x _)] at a
  constructor <;> linarith

/-- `S` is continuous on `ι → Pt` (S6). -/
theorem continuous_steinerOn : Continuous (fun x : ι → Pt => steinerOn x) := by
  have hle : ∀ a b : Pt, euclidDist a b ≤ 2 * dist a b := by
    intro a b
    have h1 : |a.1 - b.1| ≤ dist a b := by
      simpa [Real.dist_eq] using
        (Prod.dist_eq (x := a) (y := b) ▸ le_max_left _ _ : dist a.1 b.1 ≤ dist a b)
    have h2 : |a.2 - b.2| ≤ dist a b := by
      simpa [Real.dist_eq] using
        (Prod.dist_eq (x := a) (y := b) ▸ le_max_right _ _ : dist a.2 b.2 ≤ dist a b)
    unfold euclidDist sqDist
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : (a.1 - b.1) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 : (a.2 - b.2) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [dist_nonneg (x := a) (y := b)]
  rw [Metric.continuous_iff]
  intro x ε hε
  have hc : (0 : ℝ) < 2 * Fintype.card ι + 1 := by positivity
  refine ⟨ε / (2 * Fintype.card ι + 1), by positivity, fun x' hx' => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (abs_steinerOn_sub_le x x') ?_
  have hi : ∀ i, euclidDist (x i) (x' i) ≤ 2 * (ε / (2 * Fintype.card ι + 1)) := by
    intro i
    refine (hle _ _).trans ?_
    have := (dist_le_pi_dist x' x i).trans_lt hx'
    rw [dist_comm] at this
    linarith
  calc ∑ i, euclidDist (x i) (x' i)
      ≤ ∑ _i : ι, 2 * (ε / (2 * Fintype.card ι + 1)) := Finset.sum_le_sum fun i _ => hi i
    _ = 2 * Fintype.card ι * (ε / (2 * Fintype.card ι + 1)) := by
        simp [Finset.sum_const]; ring
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ hc]; nlinarith

/-- `S` is Borel measurable on `ι → Pt` (continuous; `Pt` is second countable). -/
theorem measurable_steinerOn (ι : Type*) [Fintype ι] :
    Measurable (fun x : ι → Pt => steinerOn x) :=
  continuous_steinerOn.measurable

theorem measurable_steinerLen (n : ℕ) : Measurable (fun x : Fin n → Pt => steinerLen x) :=
  measurable_steinerOn (Fin n)

/-- `S ∈ L²(unitSquarePi n)`: measurable and `≤ n √2` a.e. (`MemLp.of_bound`,
`ae_mem_unitSquare_pi`, `steinerLen_le_mul_sqrt_two`; S1 pitfall 5). -/
theorem memLp_steinerLen (n : ℕ) :
    MemLp (fun x : Fin n → Pt => steinerLen x) 2 (unitSquarePi n) := by
  refine MemLp.of_bound (measurable_steinerLen n).aestronglyMeasurable (n * Real.sqrt 2) ?_
  filter_upwards [ae_mem_unitSquare_pi n] with x hx
  rw [Real.norm_of_nonneg (steinerLen_nonneg x)]
  exact steinerLen_le_mul_sqrt_two x hx

theorem integrable_steinerLen (n : ℕ) :
    Integrable (fun x : Fin n → Pt => steinerLen x) (unitSquarePi n) :=
  (memLp_steinerLen n).integrable (by norm_num)

/-- `a_S n = E S_n`: expected Steiner tree length of `n` iid uniform points in `[0,1]²`. -/
def expectedSteiner (n : ℕ) : ℝ :=
  ∫ x, steinerLen x ∂(unitSquarePi n)

lemma expectedSteiner_nonneg (n : ℕ) : 0 ≤ expectedSteiner n :=
  integral_nonneg fun _ => steinerLen_nonneg _

lemma expectedSteiner_zero : expectedSteiner 0 = 0 := by
  simp [expectedSteiner, steinerLen_fin_zero]

lemma expectedSteiner_one : expectedSteiner 1 = 0 := by
  simp [expectedSteiner, steinerLen_fin_one]

end

end Steiner

end BHHLean
