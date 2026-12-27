import BHHLean.Steiner.Cont
import BHHLean.Steiner.Cells
import BHHLean.Stratify

/-!
# Steiner, step 6: stratified identity and `a_S n ≤ m E a_S(N) + (1+√2) m` (S1 §4 P3)

SKELETON S.  Copy-modify of the functional-dependent tail of `BHHLean/Stratify.lean`
(`integral_euclidTourLengthOn_pi` … `expectedTourLength_le_stratified`).  UNCHANGED and imported:
the coupling `cellMap`, `cellMap_pi_map`, `cellMap_near_centre`, `cellMap_mem_unitSquare`,
`cellProb`, `isProbabilityMeasure_cellUniform`, `cellUniform_singleton`, Mathlib's `binomial`.
New inputs: scaling and translation S4 (`steinerOn_smul` with `1/m`, `steinerOn_translate`) and
the cell inequality S7 (`steinerLen_cells_le`).
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

namespace Steiner

noncomputable section

/-- Interface: the mean of `steinerOn` over iid uniform points indexed by `ι` is `a (card ι)`. -/
theorem integral_steinerOn_pi (ι : Type*) [Fintype ι] :
    ∫ z : ι → Pt, steinerOn z ∂(Measure.pi fun _ : ι => unitSquareMeasure) =
      expectedSteiner (Fintype.card ι) := by
  classical
  let e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (Fintype.card ι) => Pt)
    (fun _ => unitSquareMeasure) e
  have := hmp.integral_comp' (g := fun w : Fin (Fintype.card ι) → Pt => steinerLen w)
  unfold expectedSteiner unitSquarePi
  rw [← this]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Pt) e) z = z ∘ e.symm := by
    funext k
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  show steinerOn z = steinerLen ((MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Pt) e) z)
  rw [h1]
  exact (steinerOn_comp_equiv e.symm z).symm

lemma integral_steinerOn_marginal {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∫ Z : Fin n → Pt, steinerOn (fun i : {i // p i} => Z i)
        ∂(Measure.pi fun _ : Fin n => unitSquareMeasure) =
      expectedSteiner (Fintype.card {i // p i}) := by
  have hmp := (measurePreserving_fst (μ := Measure.pi fun i : {i // p i} => unitSquareMeasure)
    (ν := Measure.pi fun i : {i // ¬ p i} => unitSquareMeasure)).comp
    (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin n => Pt)
      (fun _ => unitSquareMeasure) p)
  rw [← integral_steinerOn_pi, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (measurable_steinerOn _).aestronglyMeasurable]
  rfl

/-- Per-cell identity for the `Z`-part of the stratum tour. -/
lemma integral_stratum_z_steiner {m n : ℕ} (hm : 0 < m) (j : Fin m × Fin m)
    (hint : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      steinerOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2))
      (Measure.pi fun _ : Fin n => cellPair m)) :
    ∫ ω : Fin n → (Fin m × Fin m) × Pt,
        steinerOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      ∫ k, expectedSteiner k ∂(binomial n (cellProb m)) := by
  classical
  have hprob := isProbabilityMeasure_cellUniform hm
  let H : (Fin n → Fin m × Fin m) × (Fin n → Pt) → ℝ := fun q =>
    steinerOn (fun i : {i : Fin n // q.1 i = j} => q.2 i)
  have hmp := measurePreserving_arrowProdEquivProdArrow (Fin m × Fin m) Pt (Fin n)
    (fun _ => cellUniform m) (fun _ => unitSquareMeasure)
  have hmp' : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Fin m × Fin m) Pt (Fin n))
      (Measure.pi fun _ : Fin n => cellPair m)
      ((Measure.pi fun _ : Fin n => cellUniform m).prod
        (Measure.pi fun _ : Fin n => unitSquareMeasure)) := hmp
  have h1 := hmp'.integral_comp' (g := H)
  have hH : Integrable H ((Measure.pi fun _ : Fin n => cellUniform m).prod
        (Measure.pi fun _ : Fin n => unitSquareMeasure)) :=
    (hmp'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).1 hint
  have h2 : ∫ ω : Fin n → (Fin m × Fin m) × Pt,
        steinerOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      ∫ q, H q ∂((Measure.pi fun _ : Fin n => cellUniform m).prod
        (Measure.pi fun _ : Fin n => unitSquareMeasure)) := h1
  rw [h2, integral_prod _ hH]
  have h3 : ∀ J : Fin n → Fin m × Fin m,
      ∫ Z, H (J, Z) ∂(Measure.pi fun _ : Fin n => unitSquareMeasure) =
        expectedSteiner (Fintype.card {i : Fin n // J i = j}) := fun J =>
    integral_steinerOn_marginal (fun i => J i = j)
  simp_rw [h3]
  have hlaw := map_card_pi_eq_binomial (cellUniform m) j (cellProb m) (cellUniform_singleton hm j) n
  rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

/-- The integrand of P3 is measurable in `ω` (its index type `{i // (ω i).1 = j}` depends on `ω`;
without this the Bochner integral in `stratified_identity_steiner` could be junk `0`). -/
theorem measurable_stratumSteiner {m n : ℕ} (j : Fin m × Fin m) :
    Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) := by
  classical
  let G : (Fin n → Bool) × (Fin n → Pt) → ℝ := fun q =>
    steinerOn (fun i : {i : Fin n // q.1 i = true} => q.2 i)
  have hG : Measurable G := by
    refine measurable_from_prod_countable_right fun b => ?_
    exact (measurable_steinerOn {i : Fin n // b i = true}).comp
      (measurable_pi_iff.2 fun k : {i : Fin n // b i = true} => measurable_pi_apply (k : Fin n))
  have hb : Measurable fun ω : Fin n → (Fin m × Fin m) × Pt =>
      (fun i => decide ((ω i).1 = j)) :=
    measurable_pi_iff.2 fun i =>
      (measurable_of_countable (fun a : Fin m × Fin m => decide (a = j))).comp
        ((measurable_fst).comp (measurable_pi_apply i))
  have hy : Measurable fun ω : Fin n → (Fin m × Fin m) × Pt => (fun i => cellMap m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap m).comp (measurable_pi_apply i)
  have heq : (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) =
      fun ω => G ((fun i => decide ((ω i).1 = j)), (fun i => cellMap m (ω i))) := by
    funext ω
    let e : {i : Fin n // decide ((ω i).1 = j) = true} ≃ {i : Fin n // (ω i).1 = j} :=
      Equiv.subtypeEquivRight (fun i => by simp)
    exact (steinerOn_comp_equiv e
      (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))).symm
  have hc : Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      G ((fun i => decide ((ω i).1 = j)), (fun i => cellMap m (ω i)))) :=
    hG.comp (hb.prodMk hy)
  rw [heq]
  exact hc

lemma steinerOn_le_card_sqrt_two {ι : Type*} [Fintype ι] (x : ι → Pt)
    (hx : ∀ i, x i ∈ unitSquare) : steinerOn x ≤ Fintype.card ι * Real.sqrt 2 := by
  let e := Fintype.equivFin ι
  have h := steinerOn_comp_equiv e.symm x
  have h2 := steinerLen_le_mul_sqrt_two (x ∘ e.symm) fun k => hx _
  rw [← h]
  exact h2

/-- The integrand of P3 is integrable (measurable and `≤ n √2` a.e.). -/
theorem integrable_stratumSteiner {m : ℕ} (n : ℕ) (hm : 0 < m) (j : Fin m × Fin m) :
    Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)))
      (Measure.pi fun _ : Fin n => cellPair m) := by
  classical
  have := isProbabilityMeasure_cellUniform hm
  have : IsProbabilityMeasure (cellPair m) := by unfold cellPair; infer_instance
  refine Integrable.of_bound (measurable_stratumSteiner j).aestronglyMeasurable (n * Real.sqrt 2) ?_
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cellPair m), ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPair m) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellUniform m) (ν := unitSquareMeasure)).ae
      ae_mem_unitSquare
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (steinerOn_nonneg _)]
  refine (steinerOn_le_card_sqrt_two _ fun k => cellMap_mem_unitSquare hm _ (hω _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

/-- **P3 (stratified cell identity).** `m ≥ 1`, `n ≥ 1`,
`∑ⱼ E L((Φ(ω i))_{i : J_i = j}) = m · E a(N)`, `N ∼ Bin(n, m⁻²)`. -/
theorem stratified_identity_steiner {m : ℕ} (n : ℕ) (hm : 0 < m) :
    ∑ j : Fin m × Fin m,
      ∫ ω, steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      m * ∫ k, expectedSteiner k ∂(binomial n (cellProb m)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ (j : Fin m × Fin m) (ω : Fin n → (Fin m × Fin m) × Pt),
      steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) =
        (1 / (m : ℝ)) *
          steinerOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2) := by
    intro j ω
    have : (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) =
        fun i : {i : Fin n // (ω i).1 = j} =>
          (1 / (m : ℝ)) • ((ω i).2 + (((j.1 : ℕ) : ℝ), ((j.2 : ℕ) : ℝ))) := by
      funext i
      have h := i.2
      simp only [cellMap, h]
      ext <;> simp [div_eq_inv_mul] <;> ring
    rw [this, steinerOn_smul _ (by positivity),
      steinerOn_translate (ι := {i : Fin n // (ω i).1 = j}) _ (fun i => (ω i).2)]
  have hj : ∀ j : Fin m × Fin m,
      ∫ ω, steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      (1 / (m : ℝ)) * ∫ k, expectedSteiner k ∂(binomial n (cellProb m)) := by
    intro j
    simp_rw [hpt j]
    rw [integral_const_mul]
    congr 1
    refine integral_stratum_z_steiner hm j ?_
    have h := (integrable_stratumSteiner n hm j).const_mul (m : ℝ)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hpt j ω]
    field_simp
  simp_rw [hj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp


/-- **Consequence.** -/
theorem expectedSteiner_le_stratified {m : ℕ} (n : ℕ) (hm : 0 < m) :
    expectedSteiner n ≤ m * ∫ k, expectedSteiner k ∂(binomial n (cellProb m)) + steinerCellConst * m := by
  classical
  have hprob := isProbabilityMeasure_cellUniform hm
  have hP : IsProbabilityMeasure (cellPair m) := by unfold cellPair; infer_instance
  set P : Measure (Fin n → (Fin m × Fin m) × Pt) := Measure.pi fun _ : Fin n => cellPair m with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map hm n
  have hL : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      steinerLen (fun i => cellMap m (ω i))) P := by
    have : Integrable (fun x : Fin n → Pt => steinerLen x)
        (Measure.map (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_steinerLen n
    exact (integrable_map_measure (measurable_steinerLen n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : expectedSteiner n =
      ∫ ω, steinerLen (fun i => cellMap m (ω i)) ∂P := by
    unfold expectedSteiner
    rw [← hmap, integral_map hmeas.aemeasurable (measurable_steinerLen n).aestronglyMeasurable]
  have hF : ∀ j : Fin m × Fin m, Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) P :=
    fun j => integrable_stratumSteiner n hm j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPair m) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellUniform m) (ν := unitSquareMeasure)).ae
      ae_mem_unitSquare
  have hle : ∫ ω, steinerLen (fun i => cellMap m (ω i)) ∂P ≤
      ∫ ω, (∑ j : Fin m × Fin m,
        steinerOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) +
          steinerCellConst * m) ∂P := by
    refine integral_mono_ae hL ((integrable_finsetSum _ fun j _ => hF j).add
      (integrable_const _)) ?_
    filter_upwards [hae] with ω hω
    exact steinerLen_cells_le m n hm (fun i => (ω i).1) (fun i => cellMap m (ω i))
      (fun i => cellMap_near_centre hm _ (hω i))
  rw [integral_add (integrable_finsetSum _ fun j _ => hF j) (integrable_const _),
    integral_finsetSum _ fun j _ => hF j] at hle
  have hstrat := stratified_identity_steiner (m := m) n hm
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

end

end Steiner

end BHHLean
