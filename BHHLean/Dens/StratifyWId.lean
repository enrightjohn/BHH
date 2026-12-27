import BHHLean.Dens.StratifyW

/-!
# StratifyWId: weighted stratified cell identity (D2 doc §2.3, (S1), (S2))

Copy of `Stratify.stratified_identity` / `expectedTourLength_le_stratified` with `cellUniform m`
replaced by `cellLaw w` (`StratifyW`).  Per-cell reduction (`integral_stratum_z` of `Stratify`):
swap `Fin n → (Fin m × Fin m) × Pt ≃ (Fin n → Fin m × Fin m) × (Fin n → Pt)`, condition on `J`,
the `Z`-marginal on `{i | Jᵢ = j}` has mean `a(card)` (`integral_stratum_marginal`), and
`card {i | Jᵢ = j} ∼ Bin(n, wⱼ)` (`map_card_pi_eq_binomial`, `cellLaw_singleton`).
`1/m` comes from `euclidTourLengthOn_smul` + `_translate`.  PROVED here: `cellMap_pi_map_w`,
`integrable_stratumTour_w`, `lawTour_stepMeasure_le` (from `stratified_identity_w` and G4).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BHHLean

namespace Dens

noncomputable section

/-! ### Weighted stratification -/

/-- `n` iid cell-pairs `(Jᵢ, Zᵢ) ∼ cellPairW` pushed by `Φ` give iid `stepMeasure` points. -/
theorem cellMap_pi_map_w {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : IsWeight w) (n : ℕ) :
    (Measure.pi fun _ : Fin n => cellPairW m w).map (fun ω i => cellMap m (ω i)) =
      Measure.pi fun _ : Fin n => stepMeasure m w := by
  have := isProbabilityMeasure_stepMeasure hw
  have : SigmaFinite (Measure.map (cellMap m) (cellPairW m w)) := by
    unfold stepMeasure at *; infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => cellPairW m w)
    (f := fun _ => cellMap m) (fun _ => (measurable_cellMap m).aemeasurable)
  exact h

/-- The weighted-stratum integrand is integrable (measurable and `≤ n √2` a.e.). -/
theorem integrable_stratumTour_w {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w)
    (n : ℕ) (j : Fin m × Fin m) :
    Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)))
      (Measure.pi fun _ : Fin n => cellPairW m w) := by
  classical
  have := isProbabilityMeasure_cellLaw hw
  have : IsProbabilityMeasure (cellPairW m w) := by unfold cellPairW; infer_instance
  refine Integrable.of_bound (measurable_stratumTour j).aestronglyMeasurable (n * Real.sqrt 2) ?_
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cellPairW m w), ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairW m w) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLaw w) (ν := unitSquareMeasure)).ae
      ae_mem_unitSquare
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (by unfold euclidTourLengthOn; exact euclidTourLength_nonneg _)]
  unfold euclidTourLengthOn
  refine (euclidTourLength_le_mul_sqrt_two _ fun k => cellMap_mem_unitSquare hm _ (hω _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

/-- **(S1) weighted P3.**  `∑ⱼ E L(x^j) = (1/m) ∑ⱼ E a(Nⱼ)`, `Nⱼ ∼ Bin(n, wⱼ)`. -/
theorem stratified_identity_w {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w)
    (n : ℕ) :
    ∑ j : Fin m × Fin m,
      ∫ ω, euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPairW m w) =
      (1 / (m : ℝ)) * ∑ j : Fin m × Fin m,
        ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hprob := isProbabilityMeasure_cellLaw hw
  have hpt : ∀ (j : Fin m × Fin m) (ω : Fin n → (Fin m × Fin m) × Pt),
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) =
        (1 / (m : ℝ)) *
          euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2) := by
    intro j ω
    have : (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) =
        fun i : {i : Fin n // (ω i).1 = j} =>
          (1 / (m : ℝ)) • ((ω i).2 + (((j.1 : ℕ) : ℝ), ((j.2 : ℕ) : ℝ))) := by
      funext i
      have h := i.2
      simp only [cellMap, h]
      ext <;> simp [div_eq_inv_mul] <;> ring
    rw [this, euclidTourLengthOn_smul _ (by positivity),
      euclidTourLengthOn_translate (ι := {i : Fin n // (ω i).1 = j}) _ (fun i => (ω i).2)]
  have hz : ∀ j : Fin m × Fin m,
      ∫ ω : Fin n → (Fin m × Fin m) × Pt,
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPairW m w) =
      ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) := by
    intro j
    let H : (Fin n → Fin m × Fin m) × (Fin n → Pt) → ℝ := fun q =>
      euclidTourLengthOn (fun i : {i : Fin n // q.1 i = j} => q.2 i)
    have hmp' : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow (Fin m × Fin m) Pt (Fin n))
        (Measure.pi fun _ : Fin n => cellPairW m w)
        ((Measure.pi fun _ : Fin n => cellLaw w).prod
          (Measure.pi fun _ : Fin n => unitSquareMeasure)) :=
      measurePreserving_arrowProdEquivProdArrow (Fin m × Fin m) Pt (Fin n)
        (fun _ => cellLaw w) (fun _ => unitSquareMeasure)
    have hint : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2))
        (Measure.pi fun _ : Fin n => cellPairW m w) := by
      have h := (integrable_stratumTour_w hm hw n j).const_mul (m : ℝ)
      refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hpt j ω]
      field_simp
    have h1 := hmp'.integral_comp' (g := H)
    have hH : Integrable H ((Measure.pi fun _ : Fin n => cellLaw w).prod
        (Measure.pi fun _ : Fin n => unitSquareMeasure)) :=
      (hmp'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).1 hint
    have h2 : ∫ ω : Fin n → (Fin m × Fin m) × Pt,
          euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
          ∂(Measure.pi fun _ : Fin n => cellPairW m w) =
        ∫ q, H q ∂((Measure.pi fun _ : Fin n => cellLaw w).prod
          (Measure.pi fun _ : Fin n => unitSquareMeasure)) := h1
    rw [h2, integral_prod _ hH]
    have h3 : ∀ J : Fin n → Fin m × Fin m,
        ∫ Z, H (J, Z) ∂(Measure.pi fun _ : Fin n => unitSquareMeasure) =
          expectedTourLength (Fintype.card {i : Fin n // J i = j}) := fun J =>
      integral_stratum_marginal (fun i => J i = j)
    simp_rw [h3]
    have hlaw := map_card_pi_eq_binomial (cellLaw w) j (cellProbW w j) (cellLaw_singleton hw j) n
    rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [hpt j]
  rw [integral_const_mul, hz j]

/-- **(S2) weighted P3 consequence.**  `a_ν(n) ≤ (1/m) ∑ⱼ E a(Nⱼ) + C' m`
(proved from `stratified_identity_w`, `cellMap_pi_map_w` and G4). -/
theorem lawTour_stepMeasure_le {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w)
    (n : ℕ) :
    lawTour (stepMeasure m w) n ≤
      (1 / (m : ℝ)) * ∑ j : Fin m × Fin m,
        ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) + cellSubaddConst * m := by
  classical
  have hprob := isProbabilityMeasure_cellLaw hw
  have hP : IsProbabilityMeasure (cellPairW m w) := by unfold cellPairW; infer_instance
  have hν := isProbabilityMeasure_stepMeasure hw
  set P : Measure (Fin n → (Fin m × Fin m) × Pt) := Measure.pi fun _ : Fin n => cellPairW m w
    with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map_w hw n
  have hνc : stepMeasure m w unitSquareᶜ = 0 := by
    rw [stepMeasure_eq_dens hm hw]; exact dens_compl _
  have hL : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLength (fun i => cellMap m (ω i))) P := by
    have : Integrable (fun x : Fin n → Pt => euclidTourLength x)
        (Measure.map (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_euclidTourLength_gen _ hνc n
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : lawTour (stepMeasure m w) n =
      ∫ ω, euclidTourLength (fun i => cellMap m (ω i)) ∂P := by
    unfold lawTour
    rw [← hmap, integral_map hmeas.aemeasurable (measurable_euclidTourLength n).aestronglyMeasurable]
  have hF : ∀ j : Fin m × Fin m, Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) P :=
    fun j => integrable_stratumTour_w hm hw n j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairW m w) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLaw w) (ν := unitSquareMeasure)).ae
      ae_mem_unitSquare
  have hle : ∫ ω, euclidTourLength (fun i => cellMap m (ω i)) ∂P ≤
      ∫ ω, (∑ j : Fin m × Fin m,
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) +
          cellSubaddConst * m) ∂P := by
    refine integral_mono_ae hL ((integrable_finsetSum _ fun j _ => hF j).add
      (integrable_const _)) ?_
    filter_upwards [hae] with ω hω
    exact euclidTourLength_cells_le m n hm (fun i => (ω i).1) (fun i => cellMap m (ω i))
      (fun i => cellMap_near_centre hm _ (hω i))
  rw [integral_add (integrable_finsetSum _ fun j _ => hF j) (integrable_const _),
    integral_finsetSum _ fun j _ => hF j] at hle
  have hstrat := stratified_identity_w hm hw n
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

end

end Dens

end BHHLean
