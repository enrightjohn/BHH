import BHHLean.DimDens.StratifyW
import BHHLean.Dim.Stratify
import BHHLean.Dim.CellSubadd

/-!
# Weighted stratified identity S1 and its consequence S2 (X1 §2.3, §3 `StratifyWId`)

Fork of `Dens.StratifyWId`.  `(J_i, Z_i) ∼ cellPairWD m w` iid, `X_i = (J_i + Z_i)/m ∼ stepMeasureD`.
* `cellMap_pi_map_wD`: the iid law of `(cellMap (ωᵢ))ᵢ` is `stepMeasureD^n`;
* **S1** `stratified_identity_wD`:  `∑ⱼ E L(x^j) = (1/m) ∑ⱼ E a(Nⱼ)`, `Nⱼ ∼ Bin(n, wⱼ)`
  (scaling `L((J+z)/m) = L(z)/m`, one-cell marginal `integral_stratum_z`-style);
* **S2** `lawTourD_stepMeasureD_le`: `a_ν(n) ≤ (1/m) ∑ⱼ E a(Nⱼ) + C' m^(d-1)`, `C' = cellSubaddConst d`
  (S1 and G4 `Dim.euclidTourLength_cells_le` with `c = J`).
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

theorem cellMap_pi_map_wD {m : ℕ} {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) (n : ℕ) :
    (Measure.pi fun _ : Fin n => cellPairWD d m w).map
        (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d => fun i => Dim.cellMap d m (ω i)) =
      Measure.pi fun _ : Fin n => stepMeasureD d m w := by
  have := isProbabilityMeasure_stepMeasureD hw
  have : SigmaFinite (Measure.map (Dim.cellMap d m) (cellPairWD d m w)) := by
    unfold stepMeasureD at *; infer_instance
  exact Measure.pi_map_pi (μ := fun _ : Fin n => cellPairWD d m w)
    (f := fun _ => Dim.cellMap d m) (fun _ => (Dim.measurable_cellMap d m).aemeasurable)

/-- The weighted-stratum integrand is integrable (measurable and `≤ n √d` a.e.). -/
theorem integrable_stratumTour_wD {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) (n : ℕ) (j : Fin d → Fin m) :
    Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)))
      (Measure.pi fun _ : Fin n => cellPairWD d m w) := by
  classical
  have := isProbabilityMeasure_cellLawD hw
  have : IsProbabilityMeasure (cellPairWD d m w) := by unfold cellPairWD; infer_instance
  refine Integrable.of_bound (Dim.measurable_stratumTour j).aestronglyMeasurable
    (n * Real.sqrt d) ?_
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cellPairWD d m w),
      ∀ i, (ω i).2 ∈ Dim.unitCube d := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairWD d m w) i).ae
      (p := fun q : (Fin d → Fin m) × Dim.Pt d => q.2 ∈ Dim.unitCube d) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLawD d m w)
      (ν := Dim.cubeMeasure d)).ae Dim.ae_mem_unitCube
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (by unfold Dim.euclidTourLengthOn; exact Dim.euclidTourLength_nonneg _)]
  unfold Dim.euclidTourLengthOn
  refine (Dim.euclidTourLength_le_mul_sqrt_dim _
    fun k => Dim.cellMap_mem_unitCube hm _ (hω _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

/-- **(S1) weighted P3.**  `∑ⱼ E L(x^j) = (1/m) ∑ⱼ E a(Nⱼ)`, `Nⱼ ∼ Bin(n, wⱼ)`. -/
theorem stratified_identity_wD (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) (n : ℕ) :
    ∑ j : Fin d → Fin m,
      ∫ ω, Dim.euclidTourLengthOn
          (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPairWD d m w) =
      (1 / (m : ℝ)) * ∑ j : Fin d → Fin m,
        ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hprob := isProbabilityMeasure_cellLawD hw
  have hpt : ∀ (j : Fin d → Fin m) (ω : Fin n → (Fin d → Fin m) × Dim.Pt d),
      Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)) =
        (1 / (m : ℝ)) *
          Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2) := by
    intro j ω
    have : (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)) =
        fun i : {i : Fin n // (ω i).1 = j} =>
          (1 / (m : ℝ)) • ((ω i).2 + (fun l : Fin d => ((j l : ℕ) : ℝ))) := by
      funext i
      have h := i.2
      funext l
      simp only [Dim.cellMap, h, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [this, Dim.euclidTourLengthOn_smul _ (by positivity),
      Dim.euclidTourLengthOn_translate (ι := {i : Fin n // (ω i).1 = j})
        (fun l : Fin d => ((j l : ℕ) : ℝ)) (fun i => (ω i).2)]
  have hz : ∀ j : Fin d → Fin m,
      ∫ ω : Fin n → (Fin d → Fin m) × Dim.Pt d,
        Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPairWD d m w) =
      ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) := by
    intro j
    let H : (Fin n → Fin d → Fin m) × (Fin n → Dim.Pt d) → ℝ := fun q =>
      Dim.euclidTourLengthOn (fun i : {i : Fin n // q.1 i = j} => q.2 i)
    have hmp' : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → Fin m) (Dim.Pt d) (Fin n))
        (Measure.pi fun _ : Fin n => cellPairWD d m w)
        ((Measure.pi fun _ : Fin n => cellLawD d m w).prod
          (Measure.pi fun _ : Fin n => Dim.cubeMeasure d)) :=
      measurePreserving_arrowProdEquivProdArrow (Fin d → Fin m) (Dim.Pt d) (Fin n)
        (fun _ => cellLawD d m w) (fun _ => Dim.cubeMeasure d)
    have hint : Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
        Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2))
        (Measure.pi fun _ : Fin n => cellPairWD d m w) := by
      have h := (integrable_stratumTour_wD hm hw n j).const_mul (m : ℝ)
      refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hpt j ω]
      field_simp
    have h1 := hmp'.integral_comp' (g := H)
    have hH : Integrable H ((Measure.pi fun _ : Fin n => cellLawD d m w).prod
        (Measure.pi fun _ : Fin n => Dim.cubeMeasure d)) :=
      (hmp'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).1 hint
    have h2 : ∫ ω : Fin n → (Fin d → Fin m) × Dim.Pt d,
          Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
          ∂(Measure.pi fun _ : Fin n => cellPairWD d m w) =
        ∫ q, H q ∂((Measure.pi fun _ : Fin n => cellLawD d m w).prod
          (Measure.pi fun _ : Fin n => Dim.cubeMeasure d)) := h1
    rw [h2, integral_prod _ hH]
    have h3 : ∀ J : Fin n → Fin d → Fin m,
        ∫ Z, H (J, Z) ∂(Measure.pi fun _ : Fin n => Dim.cubeMeasure d) =
          Dim.expectedTourLength d (Fintype.card {i : Fin n // J i = j}) := fun J =>
      Dim.integral_stratum_marginal (fun i => J i = j)
    simp_rw [h3]
    have hlaw := map_card_pi_eq_binomial (cellLawD d m w) j (cellProbWD w j)
      (cellLawD_singleton hw j) n
    rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [hpt j]
  rw [integral_const_mul, hz j]

/-- **(S2) weighted P3 consequence.**  `a_ν(n) ≤ (1/m) ∑ⱼ E a(Nⱼ) + C' m^(d-1)`. -/
theorem lawTourD_stepMeasureD_le (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) (n : ℕ) :
    lawTourD (stepMeasureD d m w) n ≤
      (1 / (m : ℝ)) * ∑ j : Fin d → Fin m,
        ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) +
          Dim.cellSubaddConst d * (m : ℝ) ^ (d - 1) := by
  classical
  have hprob := isProbabilityMeasure_cellLawD hw
  have hP : IsProbabilityMeasure (cellPairWD d m w) := by unfold cellPairWD; infer_instance
  have hν := isProbabilityMeasure_stepMeasureD hw
  set P : Measure (Fin n → (Fin d → Fin m) × Dim.Pt d) :=
    Measure.pi fun _ : Fin n => cellPairWD d m w with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      fun i => Dim.cellMap d m (ω i)) :=
    measurable_pi_iff.2 fun i => (Dim.measurable_cellMap d m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map_wD hw n
  have hνc : stepMeasureD d m w (Dim.unitCube d)ᶜ = 0 := by
    unfold stepMeasureD
    rw [Measure.map_apply (Dim.measurable_cellMap d m)
      (Dim.measurableSet_unitCube d).compl]
    have hae : ∀ᵐ q ∂(cellPairWD d m w), q.2 ∈ Dim.unitCube d :=
      (Measure.quasiMeasurePreserving_snd (μ := cellLawD d m w)
        (ν := Dim.cubeMeasure d)).ae Dim.ae_mem_unitCube
    have h2 : ∀ᵐ q ∂(cellPairWD d m w), Dim.cellMap d m q ∈ Dim.unitCube d := by
      filter_upwards [hae] with q hq
      exact Dim.cellMap_mem_unitCube hm q.1 hq
    rw [ae_iff] at h2
    exact h2
  have hL : Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i))) P := by
    have : Integrable (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x)
        (Measure.map (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
          fun i => Dim.cellMap d m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_euclidTourLength_gen _ hνc n
    exact (integrable_map_measure (Dim.measurable_euclidTourLength n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : lawTourD (stepMeasureD d m w) n =
      ∫ ω, Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i)) ∂P := by
    unfold lawTourD
    rw [← hmap, integral_map hmeas.aemeasurable
      (Dim.measurable_euclidTourLength n).aestronglyMeasurable]
  have hF : ∀ j : Fin d → Fin m, Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLengthOn
        (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i))) P :=
    fun j => integrable_stratumTour_wD hm hw n j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ Dim.unitCube d := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairWD d m w) i).ae
      (p := fun q : (Fin d → Fin m) × Dim.Pt d => q.2 ∈ Dim.unitCube d) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLawD d m w)
      (ν := Dim.cubeMeasure d)).ae Dim.ae_mem_unitCube
  have hle : ∫ ω, Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i)) ∂P ≤
      ∫ ω, (∑ j : Fin d → Fin m,
        Dim.euclidTourLengthOn
          (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)) +
          Dim.cellSubaddConst d * (m : ℝ) ^ (d - 1)) ∂P := by
    refine integral_mono_ae hL ((integrable_finsetSum _ fun j _ => hF j).add
      (integrable_const _)) ?_
    filter_upwards [hae] with ω hω
    exact Dim.euclidTourLength_cells_le hd m n hm (fun i => (ω i).1)
      (fun i => Dim.cellMap d m (ω i))
      (fun i => Dim.cellMap_near_centre hm _ (hω i))
  rw [integral_add (integrable_finsetSum _ fun j _ => hF j) (integrable_const _),
    integral_finsetSum _ fun j _ => hF j] at hle
  have hstrat := stratified_identity_wD hd hm hw n
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

end

end DimDens

end BHHLean
