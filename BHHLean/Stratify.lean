import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.CellSubadd
import BHHLean.Growth
import BHHLean.StratifyAux_A

/-!
# P3a, P3: the coupling `X = (J + Z)/m` and the stratified cell identity (M4 §2.4)

SKELETON v2.
* `cellMap m (J, z) = (J + z)/m` coordinatewise; **P3a** `Φ_*(Unif ⊗ U) = U`.
* **P3** `∑ⱼ E L(x^j) = m · E a(N)`, `N ∼ Bin(n, m⁻²)`, where `x^j` is the subtuple with cell index
  `J_i = j`; only the marginal law of ONE cell count is used (no independence across cells).
* Consequence `a n ≤ m E a(N) + C' m` (P3a + P3 + G4 with `c = J`).

The binomial law is Mathlib's `ProbabilityTheory.binomial n p` (`p : unitInterval`); `cellProb m`
is `m⁻²` clamped to `[0,1]` so that no hypothesis is needed to form it.
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean

noncomputable section

/-- The coupling map `Φ(J, z) = (J + z)/m` (coordinatewise), `J ∈ {0..m-1}²`, `z ∈ [0,1]²`. -/
def cellMap (m : ℕ) (q : (Fin m × Fin m) × Pt) : Pt :=
  (((q.1.1 : ℕ) + q.2.1) / m, ((q.1.2 : ℕ) + q.2.2) / m)

/-- Uniform probability on the `m²` cell indices (`m⁻² · counting`; a probability iff `m ≥ 1`). -/
def cellUniform (m : ℕ) : Measure (Fin m × Fin m) :=
  (((m : ENNReal) ^ 2)⁻¹) • Measure.count

/-- Law of the pair `(J, Z)`: uniform cell index times uniform point of the square. -/
def cellPair (m : ℕ) : Measure ((Fin m × Fin m) × Pt) :=
  (cellUniform m).prod unitSquareMeasure

/-- `m⁻²` as an element of the unit interval (clamped, so `cellProb 0 = 1` is junk). -/
def cellProb (m : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((m : ℝ) ^ 2)⁻¹)

lemma vol_slice (m : ℕ) (hm : 0 < m) (j : ℕ) (s : Set ℝ) :
    volume {z : ℝ | z ∈ Set.Ico (0:ℝ) 1 ∧ ((j:ℝ) + z) / m ∈ s} =
      (m : ENNReal) * volume (s ∩ Set.Ico ((j:ℝ)/m) (((j:ℝ)+1)/m)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : {z : ℝ | z ∈ Set.Ico (0:ℝ) 1 ∧ ((j:ℝ) + z) / m ∈ s} =
      (fun z : ℝ => z + j) ⁻¹' ((fun y : ℝ => (m:ℝ)⁻¹ * y) ⁻¹' (s ∩ Set.Ico ((j:ℝ)/m) (((j:ℝ)+1)/m))) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
    have e : (m:ℝ)⁻¹ * (z + j) = ((j:ℝ) + z) / m := by field_simp; ring
    rw [e]
    constructor
    · rintro ⟨⟨h0, h1⟩, hs⟩
      refine ⟨hs, ?_, ?_⟩
      · rw [div_le_div_iff_of_pos_right hm']; linarith
      · rw [div_lt_div_iff_of_pos_right hm']; linarith
    · rintro ⟨hs, h0, h1⟩
      rw [div_le_div_iff_of_pos_right hm'] at h0
      rw [div_lt_div_iff_of_pos_right hm'] at h1
      exact ⟨⟨by linarith, by linarith⟩, hs⟩
  rw [this, measure_preimage_add_right, Real.volume_preimage_mul_left (by positivity)]
  rw [inv_inv, abs_of_pos hm', ENNReal.ofReal_natCast]

lemma vol_union (m : ℕ) (hm : 0 < m) (s : Set ℝ) (hs : MeasurableSet s) :
    ∑ j : Fin m, volume (s ∩ Set.Ico (((j:ℕ):ℝ)/m) ((((j:ℕ):ℝ)+1)/m)) =
      volume (s ∩ Set.Ico 0 1) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hU : (s ∩ Set.Ico 0 1) = ⋃ j : Fin m, s ∩ Set.Ico (((j:ℕ):ℝ)/m) ((((j:ℕ):ℝ)+1)/m) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨hx, h0, h1⟩
      have hx1 : x * m < m := by nlinarith
      have hfl : ⌊x * m⌋₊ < m := by
        rw [Nat.floor_lt (by positivity)]; exact_mod_cast hx1
      refine ⟨⟨⌊x*m⌋₊, hfl⟩, hx, ?_, ?_⟩
      · rw [div_le_iff₀ hm']; exact Nat.floor_le (by positivity)
      · rw [lt_div_iff₀ hm']; exact Nat.lt_floor_add_one _
    · rintro ⟨j, hx, h0, h1⟩
      rw [div_le_iff₀ hm'] at h0
      rw [lt_div_iff₀ hm'] at h1
      have hj : (j:ℕ) + 1 ≤ m := j.2
      have hj' : ((j:ℕ):ℝ) + 1 ≤ m := by exact_mod_cast hj
      refine ⟨hx, ?_, ?_⟩
      · have : (0:ℝ) ≤ ((j:ℕ):ℝ) := Nat.cast_nonneg _
        nlinarith
      · by_contra h; push_neg at h; nlinarith
  rw [hU, measure_iUnion]
  · rw [tsum_fintype]
  · intro i k hik
    refine Set.disjoint_left.2 ?_
    rintro x ⟨_, h0, h1⟩ ⟨_, h0', h1'⟩
    rw [div_le_iff₀ hm'] at h0 h0'
    rw [lt_div_iff₀ hm'] at h1 h1'
    have : (i:ℕ) ≠ k := fun h => hik (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · have : ((i:ℕ):ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith
    · have : ((k:ℕ):ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith
  · intro j; exact hs.inter measurableSet_Ico

lemma restrict_Icc_apply (X : Set ℝ) (hX : MeasurableSet X) :
    (volume.restrict (Set.Icc (0:ℝ) 1)) X = volume (X ∩ Set.Ico 0 1) := by
  rw [Measure.restrict_apply hX]
  exact measure_congr (Filter.EventuallyEq.inter (show X =ᵐ[volume] X from Filter.Eventually.of_forall fun _ => Iff.rfl) Ico_ae_eq_Icc.symm)

lemma key1D (m : ℕ) (hm : 0 < m) (s : Set ℝ) (hs : MeasurableSet s) :
    ∑ j : Fin m, ((m : ENNReal))⁻¹ *
      (volume.restrict (Set.Icc (0:ℝ) 1)) {z : ℝ | ((((j:ℕ):ℝ)) + z) / m ∈ s} =
      (volume.restrict (Set.Icc (0:ℝ) 1)) s := by
  have hmeas : ∀ j : Fin m, MeasurableSet {z : ℝ | ((((j:ℕ):ℝ)) + z) / m ∈ s} := fun j =>
    hs.preimage (by fun_prop)
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hmt : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [restrict_Icc_apply s hs, ← vol_union m hm s hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [restrict_Icc_apply _ (hmeas j)]
  have := vol_slice m hm j s
  rw [show {z : ℝ | ((((j:ℕ):ℝ)) + z) / m ∈ s} ∩ Set.Ico 0 1 = {z : ℝ | z ∈ Set.Ico (0:ℝ) 1 ∧ ((j:ℝ) + z) / m ∈ s} by
    ext z; simp [and_comm], this, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmt, one_mul]


lemma measurable_cellMap (m : ℕ) : Measurable (cellMap m) := by
  unfold cellMap
  fun_prop


lemma coe_cellProb {m : ℕ} (hm : 0 < m) : (cellProb m : ℝ) = ((m : ℝ) ^ 2)⁻¹ := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold cellProb
  rw [Set.projIcc_of_mem _ ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩]

lemma isProbabilityMeasure_cellUniform {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (cellUniform m) := by
  constructor
  simp only [cellUniform, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card]
  simp [Fintype.card_prod, sq]
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hmt : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  exact ENNReal.inv_mul_cancel (mul_ne_zero hm0 hm0) (ENNReal.mul_ne_top hmt hmt)

/-- For `z` in the square, `Φ(J, z)` lies within `√2/(2m)` of the centre of cell `J`
(so `J` is a legitimate assignment for G4). -/
lemma cellMap_near_centre {m : ℕ} (hm : 0 < m) (J : Fin m × Fin m) {z : Pt}
    (hz : z ∈ unitSquare) :
    euclidDist (cellMap m (J, z)) (cellCentre m J) ≤ Real.sqrt 2 / (2 * m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
  unfold euclidDist sqDist cellMap cellCentre
  simp only
  rw [show Real.sqrt 2 / (2 * m) = Real.sqrt (2 / (2*m)^2) by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have e1 : (((J.1:ℕ):ℝ) + z.1) / m - (((J.1:ℕ):ℝ) + 1/2) / m = (z.1 - 1/2) / m := by ring
  have e2 : (((J.2:ℕ):ℝ) + z.2) / m - (((J.2:ℕ):ℝ) + 1/2) / m = (z.2 - 1/2) / m := by ring
  rw [e1, e2, div_pow, div_pow, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (z.1 - 1/2)^2 + (z.2 - 1/2)^2 ≤ 1/2 := by nlinarith
  have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
  nlinarith

/-- **P3a (coupling lemma).** `Φ_*(Unif{0..m-1}² ⊗ U) = U` for `m ≥ 1`. -/
theorem cellMap_map {m : ℕ} (hm : 0 < m) :
    (cellPair m).map (cellMap m) = unitSquareMeasure := by
  symm
  refine Measure.prod_eq ?_
  intro s t hs ht
  rw [Measure.map_apply (measurable_cellMap m) (hs.prod ht), cellPair,
    Measure.prod_apply ((measurable_cellMap m) (hs.prod ht))]
  have hpre : ∀ J : Fin m × Fin m, Prod.mk J ⁻¹' (cellMap m ⁻¹' (s ×ˢ t)) =
      {z : ℝ | ((((J.1:ℕ):ℝ)) + z) / m ∈ s} ×ˢ {z : ℝ | ((((J.2:ℕ):ℝ)) + z) / m ∈ t} := by
    intro J; ext z; simp [cellMap]
  simp_rw [hpre]
  unfold unitSquareMeasure
  simp_rw [Measure.prod_prod]
  rw [cellUniform, lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_prod_type]
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hmt : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [← key1D m hm s hs, ← key1D m hm t ht, Finset.sum_mul_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sq, ENNReal.mul_inv (Or.inl hm0) (Or.inl hmt)]
  ring

/-- **P3a for `n` iid copies**: `(Φ(ω i))ᵢ ∼ unitSquarePi n` when `ω ∼ pi (cellPair m)`;
hence `a n = ∫ L (Φ ∘ ω)`. -/
theorem cellMap_pi_map {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (Measure.pi fun _ : Fin n => cellPair m).map (fun ω i => cellMap m (ω i)) =
      unitSquarePi n := by
  haveI : SigmaFinite ((cellPair m).map (cellMap m)) := by
    rw [cellMap_map hm]; infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => cellPair m)
    (f := fun _ => cellMap m) (fun _ => (measurable_cellMap m).aemeasurable)
  rw [unitSquarePi, ← cellMap_map hm]
  exact h

/-- Interface for P3 (and its consumers): the mean of `L_on` over iid uniform points indexed by a
finite type `ι` is `a (card ι)` (reindex `ι ≃ Fin (card ι)`, measure preserving, then
`euclidTourLengthOn_fin`). -/
theorem integral_euclidTourLengthOn_pi (ι : Type*) [Fintype ι] :
    ∫ z : ι → Pt, euclidTourLengthOn z ∂(Measure.pi fun _ : ι => unitSquareMeasure) =
      expectedTourLength (Fintype.card ι) := by
  classical
  let e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (Fintype.card ι) => Pt)
    (fun _ => unitSquareMeasure) e
  have := hmp.integral_comp' (g := fun w : Fin (Fintype.card ι) → Pt => euclidTourLength w)
  unfold expectedTourLength unitSquarePi
  rw [← this]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [euclidTourLengthOn]
  congr 1
  funext k
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

lemma cellMap_mem_unitSquare {m : ℕ} (hm : 0 < m) (J : Fin m × Fin m) {z : Pt}
    (hz : z ∈ unitSquare) : cellMap m (J, z) ∈ unitSquare := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((J.1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast J.1.2
  have h2 : ((J.2 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast J.2.2
  have h1' : (0 : ℝ) ≤ ((J.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2' : (0 : ℝ) ≤ ((J.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact div_nonneg (by linarith) hm'.le
  · exact (div_le_one hm').2 (by linarith)
  · exact div_nonneg (by linarith) hm'.le
  · exact (div_le_one hm').2 (by linarith)

lemma measurable_euclidTourLengthOn (ι : Type*) [Fintype ι] :
    Measurable (fun z : ι → Pt => euclidTourLengthOn z) :=
  (measurable_euclidTourLength _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)

/-- Marginal: the tour through the coordinates in a subset has mean `a (card)`. -/
lemma integral_stratum_marginal {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∫ Z : Fin n → Pt, euclidTourLengthOn (fun i : {i // p i} => Z i)
        ∂(Measure.pi fun _ : Fin n => unitSquareMeasure) =
      expectedTourLength (Fintype.card {i // p i}) := by
  have hmp := (measurePreserving_fst (μ := Measure.pi fun i : {i // p i} => unitSquareMeasure)
    (ν := Measure.pi fun i : {i // ¬ p i} => unitSquareMeasure)).comp
    (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin n => Pt)
      (fun _ => unitSquareMeasure) p)
  rw [← integral_euclidTourLengthOn_pi, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (measurable_euclidTourLengthOn _).aestronglyMeasurable]
  rfl

lemma cellUniform_singleton {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) :
    cellUniform m {j} = ENNReal.ofReal (cellProb m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [coe_cellProb hm, cellUniform, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hm'.le,
    ENNReal.ofReal_natCast]

/-- Per-cell identity for the `Z`-part of the stratum tour. -/
lemma integral_stratum_z {m n : ℕ} (hm : 0 < m) (j : Fin m × Fin m)
    (hint : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2))
      (Measure.pi fun _ : Fin n => cellPair m)) :
    ∫ ω : Fin n → (Fin m × Fin m) × Pt,
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      ∫ k, expectedTourLength k ∂(binomial n (cellProb m)) := by
  classical
  have hprob := isProbabilityMeasure_cellUniform hm
  let H : (Fin n → Fin m × Fin m) × (Fin n → Pt) → ℝ := fun q =>
    euclidTourLengthOn (fun i : {i : Fin n // q.1 i = j} => q.2 i)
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
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      ∫ q, H q ∂((Measure.pi fun _ : Fin n => cellUniform m).prod
        (Measure.pi fun _ : Fin n => unitSquareMeasure)) := h1
  rw [h2, integral_prod _ hH]
  have h3 : ∀ J : Fin n → Fin m × Fin m,
      ∫ Z, H (J, Z) ∂(Measure.pi fun _ : Fin n => unitSquareMeasure) =
        expectedTourLength (Fintype.card {i : Fin n // J i = j}) := fun J =>
    integral_stratum_marginal (fun i => J i = j)
  simp_rw [h3]
  have hlaw := map_card_pi_eq_binomial (cellUniform m) j (cellProb m) (cellUniform_singleton hm j) n
  rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

/-- The integrand of P3 is measurable in `ω` (its index type `{i // (ω i).1 = j}` depends on `ω`;
without this the Bochner integral in `stratified_identity` could be junk `0`). -/
theorem measurable_stratumTour {m n : ℕ} (j : Fin m × Fin m) :
    Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) := by
  classical
  let G : (Fin n → Bool) × (Fin n → Pt) → ℝ := fun q =>
    euclidTourLengthOn (fun i : {i : Fin n // q.1 i = true} => q.2 i)
  have hG : Measurable G := by
    refine measurable_from_prod_countable_right fun b => ?_
    have : (fun y : Fin n → Pt => G (b, y)) = fun y : Fin n → Pt =>
        euclidTourLength (fun k : Fin (Fintype.card {i : Fin n // b i = true}) =>
          y ((Fintype.equivFin {i : Fin n // b i = true}).symm k).1) := rfl
    rw [this]
    exact (measurable_euclidTourLength _).comp
      (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have hb : Measurable fun ω : Fin n → (Fin m × Fin m) × Pt =>
      (fun i => decide ((ω i).1 = j)) :=
    measurable_pi_iff.2 fun i =>
      (measurable_of_countable (fun a : Fin m × Fin m => decide (a = j))).comp
        ((measurable_fst).comp (measurable_pi_apply i))
  have hy : Measurable fun ω : Fin n → (Fin m × Fin m) × Pt => (fun i => cellMap m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap m).comp (measurable_pi_apply i)
  have heq : (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) =
      fun ω => G ((fun i => decide ((ω i).1 = j)), (fun i => cellMap m (ω i))) := by
    funext ω
    let e : {i : Fin n // decide ((ω i).1 = j) = true} ≃ {i : Fin n // (ω i).1 = j} :=
      Equiv.subtypeEquivRight (fun i => by simp)
    exact (euclidTourLengthOn_comp_equiv e
      (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))).symm
  rw [heq]
  exact hG.comp (hb.prodMk hy)

/-- The integrand of P3 is integrable (measurable and `≤ n √2` a.e.). -/
theorem integrable_stratumTour {m : ℕ} (n : ℕ) (hm : 0 < m) (j : Fin m × Fin m) :
    Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)))
      (Measure.pi fun _ : Fin n => cellPair m) := by
  classical
  have := isProbabilityMeasure_cellUniform hm
  have : IsProbabilityMeasure (cellPair m) := by unfold cellPair; infer_instance
  refine Integrable.of_bound (measurable_stratumTour j).aestronglyMeasurable (n * Real.sqrt 2) ?_
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cellPair m), ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPair m) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellUniform m) (ν := unitSquareMeasure)).ae
      ae_mem_unitSquare
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (by unfold euclidTourLengthOn; exact euclidTourLength_nonneg _)]
  unfold euclidTourLengthOn
  refine (euclidTourLength_le_mul_sqrt_two _ fun k => cellMap_mem_unitSquare hm _ (hω _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

/-- **P3 (stratified cell identity).** `m ≥ 1`, `n ≥ 1`,
`∑ⱼ E L((Φ(ω i))_{i : J_i = j}) = m · E a(N)`, `N ∼ Bin(n, m⁻²)`. -/
theorem stratified_identity {m : ℕ} (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    ∑ j : Fin m × Fin m,
      ∫ ω, euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      m * ∫ k, expectedTourLength k ∂(binomial n (cellProb m)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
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
  have hj : ∀ j : Fin m × Fin m,
      ∫ ω, euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair m) =
      (1 / (m : ℝ)) * ∫ k, expectedTourLength k ∂(binomial n (cellProb m)) := by
    intro j
    simp_rw [hpt j]
    rw [integral_const_mul]
    congr 1
    refine integral_stratum_z hm j ?_
    have h := (integrable_stratumTour n hm j).const_mul (m : ℝ)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hpt j ω]
    field_simp
  simp_rw [hj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **P3 consequence.** `a n ≤ m · E a(N) + C' m` (`C' = cellSubaddConst`),
for `N ∼ Bin(n, m⁻²)`. -/
theorem expectedTourLength_le_stratified {m : ℕ} (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    expectedTourLength n ≤
      m * ∫ k, expectedTourLength k ∂(binomial n (cellProb m)) + cellSubaddConst * m := by
  classical
  have hprob := isProbabilityMeasure_cellUniform hm
  have hP : IsProbabilityMeasure (cellPair m) := by unfold cellPair; infer_instance
  set P : Measure (Fin n → (Fin m × Fin m) × Pt) := Measure.pi fun _ : Fin n => cellPair m with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map hm n
  have hL : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLength (fun i => cellMap m (ω i))) P := by
    have : Integrable (fun x : Fin n → Pt => euclidTourLength x)
        (Measure.map (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_euclidTourLength n
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : expectedTourLength n =
      ∫ ω, euclidTourLength (fun i => cellMap m (ω i)) ∂P := by
    unfold expectedTourLength
    rw [← hmap, integral_map hmeas.aemeasurable (measurable_euclidTourLength n).aestronglyMeasurable]
  have hF : ∀ j : Fin m × Fin m, Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) P :=
    fun j => integrable_stratumTour n hm j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPair m) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellUniform m) (ν := unitSquareMeasure)).ae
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
  have hstrat := stratified_identity (m := m) n hm hn
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

end

end BHHLean
