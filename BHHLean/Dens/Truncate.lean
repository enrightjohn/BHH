import BHHLean.Dens.Shell

/-!
# D3(b), truncation to `Q_R` (reduces to T_A')

`Y_i = X_i` if `X_i ∈ Q_R`, else `0`: iid with law `truncMeasure μ R = μ|_{Q_R} + μ(Q_Rᶜ) δ_0`,
carried by `Q_R`, with a.c. part `f 1_{Q_R}` (an atom at `0` is exactly what T_A' handles).
Deterministic comparison of `L(X)` and `L(Y)` (G1, G2, G3) plus the star-tour bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

theorem measurableSet_sqR (R : ℝ) : MeasurableSet (sqR R) :=
  measurableSet_Icc.prod measurableSet_Icc

open Classical in
/-- Truncation: keep the point inside `Q_R`, send it to `0` outside. -/
def truncR (R : ℝ) (x : Pt) : Pt := if x ∈ sqR R then x else 0

theorem measurable_truncR (R : ℝ) : Measurable (truncR R) :=
  Measurable.ite (measurableSet_sqR R) measurable_id measurable_const

theorem truncR_of_mem {R : ℝ} {x : Pt} (hx : x ∈ sqR R) : truncR R x = x := by
  classical
  simp [truncR, hx]

theorem truncR_of_not_mem {R : ℝ} {x : Pt} (hx : x ∉ sqR R) : truncR R x = 0 := by
  classical
  simp [truncR, hx]

theorem truncR_mem {R : ℝ} (hR : 0 ≤ R) (x : Pt) : truncR R x ∈ sqR R := by
  classical
  by_cases hx : x ∈ sqR R
  · rwa [truncR_of_mem hx]
  · rw [truncR_of_not_mem hx]
    exact mem_sqR_iff.2 (by simpa using hR)

/-- Law of `Y_i`: `μ|_{Q_R} + μ(Q_Rᶜ) δ_0`. -/
def truncMeasure (μ : Measure Pt) (R : ℝ) : Measure Pt := μ.map (truncR R)

instance (μ : Measure Pt) [IsProbabilityMeasure μ] (R : ℝ) :
    IsProbabilityMeasure (truncMeasure μ R) :=
  ⟨by unfold truncMeasure; rw [Measure.map_apply (measurable_truncR R) MeasurableSet.univ]; simp⟩

theorem truncMeasure_carried {R : ℝ} (hR : 0 ≤ R) (μ : Measure Pt) :
    truncMeasure μ R (sqR R)ᶜ = 0 := by
  unfold truncMeasure
  rw [Measure.map_apply (measurable_truncR R) (measurableSet_sqR R).compl]
  have : truncR R ⁻¹' (sqR R)ᶜ = ∅ := by
    ext x; simp [truncR_mem hR x]
  rw [this]; simp

/-- The a.c. part of the truncated law is `f 1_{Q_R}` (a.e.). -/
theorem acDens_truncMeasure {R : ℝ} (hR : 0 < R) (μ : Measure Pt) [IsProbabilityMeasure μ] :
    acDens (truncMeasure μ R) =ᵐ[volume] (sqR R).indicator (acDens μ) := by
  classical
  set c : NNReal := (μ (sqR R)ᶜ).toNNReal with hc
  have hcfin : (c : ENNReal) = μ (sqR R)ᶜ := ENNReal.coe_toNNReal (measure_ne_top μ _)
  have hdec : truncMeasure μ R = μ.restrict (sqR R) + c • Measure.dirac (0 : Pt) := by
    refine Measure.ext fun s hs => ?_
    unfold truncMeasure
    rw [Measure.map_apply (measurable_truncR R) hs, add_apply,
      Measure.restrict_apply hs, smul_apply, Measure.dirac_apply' _ hs,
      ENNReal.smul_def, smul_eq_mul, hcfin]
    by_cases h0 : (0 : Pt) ∈ s
    · have : truncR R ⁻¹' s = (s ∩ sqR R) ∪ (sqR R)ᶜ := by
        ext x
        by_cases hx : x ∈ sqR R
        · simp [truncR_of_mem hx, hx]
        · simp [truncR_of_not_mem hx, hx, h0]
      rw [this, measure_union _ (measurableSet_sqR R).compl]
      · simp [Set.indicator_of_mem h0]
      · exact Set.disjoint_left.2 fun x hx hx' => hx' hx.2
    · have : truncR R ⁻¹' s = s ∩ sqR R := by
        ext x
        by_cases hx : x ∈ sqR R
        · simp [truncR_of_mem hx, hx]
        · simp [truncR_of_not_mem hx, hx, h0]
      rw [this]; simp [Set.indicator_of_notMem h0]
  have hsing : (c • Measure.dirac (0 : Pt)) ⟂ₘ (volume : Measure Pt) :=
    Measure.MutuallySingular.smul _ (mutuallySingular_dirac _ _)
  have h0 : (c • Measure.dirac (0 : Pt)).rnDeriv volume =ᵐ[volume] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl
  have h1 := Measure.rnDeriv_restrict μ volume (measurableSet_sqR R)
  have h2 := Measure.rnDeriv_add (μ.restrict (sqR R)) (c • Measure.dirac (0 : Pt)) volume
  rw [hdec]
  filter_upwards [h2, h0, h1] with x hx2 hx0 hx1
  simp only [acDens]
  rw [hx2, Pi.add_apply, hx0, hx1]
  by_cases hx : x ∈ sqR R <;> simp [Set.indicator, hx, acDens]

/-- The limit functional is unchanged by truncation. -/
theorem integral_sqrt_acDens_truncMeasure {R : ℝ} (hR : 0 < R) (μ : Measure Pt)
    [IsProbabilityMeasure μ] :
    ∫ x in sqR R, Real.sqrt (acDens (truncMeasure μ R) x) =
      ∫ x in sqR R, Real.sqrt (acDens μ x) := by
  refine setIntegral_congr_ae (measurableSet_sqR R) ?_
  filter_upwards [acDens_truncMeasure hR μ] with x hx hxm
  rw [hx, Set.indicator_of_mem hxm]

/-- `max_i ‖x_i‖` (`0` for the empty tuple). -/
def maxNorm {n : ℕ} (x : Fin n → Pt) : ℝ := ⨆ i, ‖x i‖

theorem norm_le_maxNorm {n : ℕ} (x : Fin n → Pt) (i : Fin n) : ‖x i‖ ≤ maxNorm x :=
  le_ciSup (f := fun i : Fin n => ‖x i‖) (Set.finite_range _).bddAbove i

theorem maxNorm_nonneg {n : ℕ} (x : Fin n → Pt) : 0 ≤ maxNorm x :=
  Real.iSup_nonneg fun _ => norm_nonneg _


theorem euclidTourLength_const {n : ℕ} (c : Pt) : euclidTourLength (fun _ : Fin n => c) = 0 := by
  refine le_antisymm ?_ (euclidTourLength_nonneg _)
  refine (euclidTourLength_le_cycleLength _ 1).trans ?_
  simp [cycleLength, euclidDist_self]

theorem euclidTourLengthOn_nonneg {ι : Type*} [Fintype ι] (y : ι → Pt) :
    0 ≤ euclidTourLengthOn y := euclidTourLength_nonneg _

theorem euclidTourLengthOn_const {ι : Type*} [Fintype ι] (c : Pt) :
    euclidTourLengthOn (fun _ : ι => c) = 0 := euclidTourLength_const c

theorem euclidTourLengthOn_val_le {n : ℕ} (y : Fin n → Pt) (p : Fin n → Prop) [DecidablePred p] :
    euclidTourLengthOn (fun i : {i // p i} => y i) ≤ euclidTourLength y := by
  unfold euclidTourLengthOn
  exact euclidTourLength_comp_le y (fun k => ((Fintype.equivFin {i // p i}).symm k).val)
    (fun a b h => (Fintype.equivFin {i // p i}).symm.injective (Subtype.ext h))

/-- Split a tour along a predicate, joined by one connector of length `≤ c`. -/
theorem euclidTourLength_split_le {n : ℕ} (y : Fin n → Pt) (p : Fin n → Prop) [DecidablePred p]
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, p i → ¬ p j → euclidDist (y i) (y j) ≤ c) :
    euclidTourLength y ≤ euclidTourLengthOn (fun i : {i // p i} => y i) +
      euclidTourLengthOn (fun i : {i // ¬ p i} => y i) + 2 * c := by
  set A : {i // p i} → Pt := fun i => y i with hA
  set B : {i // ¬ p i} → Pt := fun i => y i with hB
  have key : euclidTourLength y = euclidTourLengthOn (Sum.elim A B) := by
    rw [← euclidTourLengthOn_fin, ← euclidTourLengthOn_comp_equiv (Equiv.sumCompl p).symm
      (Sum.elim A B)]
    congr 1
    funext i
    simp only [Function.comp]
    by_cases hi : p i
    · simp [Equiv.sumCompl, hi, hA]
    · simp [Equiv.sumCompl, hi, hB]
  rw [key]
  rcases isEmpty_or_nonempty {i // p i} with hAe | ⟨⟨i, hi⟩⟩
  · have : Sum.elim A B = B ∘ (Equiv.emptySum {i // p i} {i // ¬ p i}) := by
      funext z; cases z with
      | inl a => exact (hAe.false a).elim
      | inr b => rfl
    rw [this, euclidTourLengthOn_comp_equiv]
    have := euclidTourLengthOn_nonneg A
    linarith
  · rcases isEmpty_or_nonempty {i // ¬ p i} with hBe | ⟨⟨j, hj⟩⟩
    · have : Sum.elim A B = A ∘ (Equiv.sumEmpty {i // p i} {i // ¬ p i}) := by
        funext z; cases z with
        | inl a => rfl
        | inr b => exact (hBe.false b).elim
      rw [this, euclidTourLengthOn_comp_equiv]
      have := euclidTourLengthOn_nonneg B
      linarith
    · refine (euclidTourLengthOn_sum_le A B ⟨i, hi⟩ ⟨j, hj⟩).trans ?_
      have := h i j hi hj
      simp only [hA, hB]
      linarith

/-- **Lower comparison (deterministic, no moment).**  `L(Y) ≤ L(X_in) + 2√2 R ≤ L(X) + 2√2 R`
(G1, and G2 for the single insertion of `0`; copies of `0` are free). -/
theorem euclidTourLength_trunc_le {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 ≤ R) :
    euclidTourLength (fun i => truncR R (x i)) ≤ euclidTourLength x + 2 * Real.sqrt 2 * R := by
  classical
  set y : Fin n → Pt := fun i => truncR R (x i) with hy
  have hs : 0 ≤ Real.sqrt 2 * R := by positivity
  have h := euclidTourLength_split_le y (fun i => x i ∈ sqR R) hs (by
    intro i j hi hj
    have hyi : y i = x i := truncR_of_mem hi
    have hyj : y j = 0 := truncR_of_not_mem hj
    rw [hyi, hyj]
    refine (euclidDist_zero_le _).trans ?_
    exact mul_le_mul_of_nonneg_left (mem_sqR_iff.1 hi) (Real.sqrt_nonneg _))
  have h1 : euclidTourLengthOn (fun i : {i // x i ∈ sqR R} => y i) ≤ euclidTourLength x := by
    have : (fun i : {i // x i ∈ sqR R} => y i) = fun i => x i.1 := by
      funext i; exact truncR_of_mem i.2
    rw [this]; exact euclidTourLengthOn_val_le x _
  have h2 : euclidTourLengthOn (fun i : {i // ¬ x i ∈ sqR R} => y i) = 0 := by
    have : (fun i : {i // ¬ x i ∈ sqR R} => y i) = fun _ => (0 : Pt) := by
      funext i; exact truncR_of_not_mem i.2
    rw [this]; exact euclidTourLengthOn_const _
  linarith

/-- **Upper comparison (deterministic).**  `L(X) ≤ L(Y) + L(X_out) + 2√2 (R + M)` for any `M`
bounding all norms (G1 for `X_in ⊆ Y`, one G3 merge with connector `≤ √2 (R + M)`). -/
theorem euclidTourLength_le_trunc_add {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 ≤ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i, ‖x i‖ ≤ M) :
    euclidTourLength x ≤
      euclidTourLength (fun i => truncR R (x i)) + outTour x R + 2 * Real.sqrt 2 * (R + M) := by
  classical
  set y : Fin n → Pt := fun i => truncR R (x i) with hy
  have hs : 0 ≤ Real.sqrt 2 * (R + M) := by positivity
  have h := euclidTourLength_split_le x (fun i => ¬ R < ‖x i‖) hs (by
    intro i j hi hj
    have hj' : R < ‖x j‖ := not_not.1 hj
    refine (euclidDist_le_norm_add _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have := hM j
    have : ‖x i‖ ≤ R := not_lt.1 hi
    linarith)
  have h1 : euclidTourLengthOn (fun i : {i // ¬ R < ‖x i‖} => x i) ≤
      euclidTourLength y := by
    have : (fun i : {i // ¬ R < ‖x i‖} => x i) = fun i => y i.1 := by
      funext i
      exact (truncR_of_mem (mem_sqR_iff.2 (not_lt.1 i.2))).symm
    rw [this]; exact euclidTourLengthOn_val_le y _
  have h2 : euclidTourLengthOn (fun i : {i // ¬ ¬ R < ‖x i‖} => x i) = outTour x R := by
    unfold outTour
    exact euclidTourLengthOn_comp_equiv (Equiv.subtypeEquivRight (fun i => not_not))
      (fun i : {i : Fin n // R < ‖x i‖} => x i)
  linarith

/-- Star bound `L(x) ≤ 2√2 ∑ ‖x_i‖` (closed tour in index order; `d(a,b) ≤ √2 (‖a‖ + ‖b‖)`).
Used for integrability of `L²` under a second moment. -/
theorem euclidTourLength_le_sum_norm {n : ℕ} (x : Fin n → Pt) :
    euclidTourLength x ≤ 2 * Real.sqrt 2 * ∑ i, ‖x i‖ := by
  refine (euclidTourLength_le_cycleLength x 1).trans ?_
  simp only [cycleLength, Equiv.Perm.coe_one, id]
  calc ∑ i, euclidDist (x i) (x (finRotate n i))
      ≤ ∑ i, Real.sqrt 2 * (‖x i‖ + ‖x (finRotate n i)‖) :=
        Finset.sum_le_sum fun i _ => euclidDist_le_norm_add _ _
    _ = Real.sqrt 2 * (∑ i, ‖x i‖ + ∑ i, ‖x (finRotate n i)‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * Real.sqrt 2 * ∑ i, ‖x i‖ := by
        rw [Equiv.sum_comp (finRotate n) (fun i => ‖x i‖)]; ring

/-- Combined deterministic bound used by T_B: truncation error plus the shell lemma. -/
theorem tour_le_trunc_add_tail {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) {δ : ℝ}
    (hδ : 0 < δ) :
    euclidTourLength x ≤ euclidTourLength (fun i => truncR R (x i)) +
      16 * (shellConst δ * R ^ (-δ / 2) * Real.sqrt (outSum x R (2 + δ))) +
      55 * maxNorm x + 2 * Real.sqrt 2 * (R + maxNorm x) := by
  have h1 := euclidTourLength_le_trunc_add x hR.le (maxNorm_nonneg x) (norm_le_maxNorm x)
  have h2 := outTour_le x hR hδ (maxNorm_nonneg x) (fun i _ => norm_le_maxNorm x i)
  linarith

end

end Dens

end BHHLean
