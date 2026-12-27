import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeom
import BHHLean.Dim.CellSubadd
import BHHLean.Dim.Growth
import BHHLean.Stratify

/-!
# P3a, P3: the coupling `X = (J + Z)/m` and the stratified cell identity (D1 §1.5)

Dimension `d`, `m^d` cells `J : Fin d → Fin m`.
* `cellMap d m (J, z) = (J + z)/m` coordinatewise; **P3a** `Φ_*(Unif ⊗ U) = U`
  (`cellMap_map`; proved directly via `Measure.pi_eq` and the existing 1D statement
  `BHHLean.key1D` coordinatewise).
* **P3** `∑ⱼ E L(x^j) = m^(d-1) · E a(N)`, `N ∼ Bin(n, m^{-d})`, where `x^j` is the subtuple with
  cell index `J_i = j`; only the marginal law of ONE cell count is used.  Scaling
  `L((J+z)/m) = L(z)/m` gives `m^d · (1/m)`.  Reuses `BHHLean.map_card_pi_eq_binomial` unchanged
  (`α = Fin d → Fin m`).
* Consequence `a n ≤ m^(d-1) E a(N) + C'_d m^(d-1)` (P3a + P3 + G4 with `c = J`).

The binomial law is Mathlib's `ProbabilityTheory.binomial n p`; `cellProb d m` is `m^{-d}` clamped to
`[0,1]` so that no hypothesis is needed to form it (junk at `m = 0`).
-/

open MeasureTheory ProbabilityTheory

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- The coupling map `Φ(J, z) = (J + z)/m` (coordinatewise), `J ∈ {0..m-1}^d`, `z ∈ [0,1]^d`. -/
def cellMap (d m : ℕ) (q : (Fin d → Fin m) × Pt d) : Pt d :=
  fun i => (((q.1 i : ℕ) : ℝ) + q.2 i) / m

/-- Uniform probability on the `m^d` cell indices (`m^{-d} · counting`; a probability iff `m ≥ 1`). -/
def cellUniform (d m : ℕ) : Measure (Fin d → Fin m) :=
  (((m : ENNReal) ^ d)⁻¹) • Measure.count

/-- Law of the pair `(J, Z)`: uniform cell index times uniform point of the cube. -/
def cellPair (d m : ℕ) : Measure ((Fin d → Fin m) × Pt d) :=
  (cellUniform d m).prod (cubeMeasure d)

/-- `m^{-d}` as an element of the unit interval (clamped, so `cellProb d 0 = 1` is junk for `d ≥ 1`). -/
def cellProb (d m : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((m : ℝ) ^ d)⁻¹)

lemma measurable_cellMap (d m : ℕ) : Measurable (cellMap d m) := by
  unfold cellMap
  fun_prop

lemma coe_cellProb {m : ℕ} (hm : 0 < m) : (cellProb d m : ℝ) = ((m : ℝ) ^ d)⁻¹ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold cellProb
  rw [Set.projIcc_of_mem _ ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hm1)⟩]

lemma isProbabilityMeasure_cellUniform {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (cellUniform d m) := by
  constructor
  simp only [cellUniform, smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hmt : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  have e : (((m ^ d : ℕ) : ℕ∞) : ENNReal) = (m : ENNReal) ^ d := by simp
  rw [e]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ hm0) (ENNReal.pow_ne_top hmt)

/-- For `z` in the cube, `Φ(J, z)` lies within `√d/(2m)` of the centre of cell `J`
(so `J` is a legitimate assignment for G4). -/
lemma cellMap_near_centre {m : ℕ} (hm : 0 < m) (J : Fin d → Fin m) {z : Pt d}
    (hz : z ∈ unitCube d) :
    euclidDist (cellMap d m (J, z)) (cellCentre d m J) ≤ Real.sqrt d / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcoord : ∀ i, |cellMap d m (J, z) i - cellCentre d m J i| ≤ 1 / (2 * m) := by
    intro i
    obtain ⟨h0, h1⟩ := hz i (Set.mem_univ i)
    unfold cellMap cellCentre
    have hu : (((J i : ℕ) : ℝ) + z i) / m - (((J i : ℕ) : ℝ) + 1 / 2) / m =
        (2 * z i - 1) / (2 * m) := by
      field_simp
      ring
    rw [hu, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m),
      div_le_div_iff_of_pos_right (by positivity)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ Real.sqrt d * (1 / (2 * m)) :=
        euclidDist_le_sqrt_mul _ _ (by positivity) hcoord
    _ = _ := by ring

lemma cellMap_mem_unitCube {m : ℕ} (hm : 0 < m) (J : Fin d → Fin m) {z : Pt d}
    (hz : z ∈ unitCube d) : cellMap d m (J, z) ∈ unitCube d := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro i _
  obtain ⟨h0, h1⟩ := hz i (Set.mem_univ i)
  have h2 : ((J i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (J i).2
  have h3 : (0 : ℝ) ≤ ((J i : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨div_nonneg (by linarith) hm'.le, ?_⟩
  exact (div_le_one hm').2 (by linarith)

/-- **P3a (coupling lemma).** `Φ_*(Unif{0..m-1}^d ⊗ U) = U` for `m ≥ 1`
(`Measure.pi_eq` on boxes; the cell sum factorises as a product of 1D sums, each given by
`BHHLean.key1D`). -/
theorem cellMap_map {m : ℕ} (hm : 0 < m) :
    (cellPair d m).map (cellMap d m) = cubeMeasure d := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_cellMap d m) (MeasurableSet.univ_pi hs), cellPair,
    Measure.prod_apply ((measurable_cellMap d m) (MeasurableSet.univ_pi hs))]
  have hpre : ∀ J : Fin d → Fin m, Prod.mk J ⁻¹' (cellMap d m ⁻¹' Set.univ.pi s) =
      Set.univ.pi (fun i => {z : ℝ | ((((J i : ℕ) : ℝ)) + z) / m ∈ s i}) := by
    intro J; ext z; simp [cellMap]
  simp_rw [hpre]
  unfold cubeMeasure
  simp_rw [Measure.pi_pi]
  rw [cellUniform, lintegral_smul_measure, lintegral_count, tsum_fintype]
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hmt : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hsum : ∀ i, ∑ j : Fin m, (volume.restrict (Set.Icc (0:ℝ) 1))
      {z : ℝ | ((((j : ℕ) : ℝ)) + z) / m ∈ s i} =
      (m : ENNReal) * (volume.restrict (Set.Icc (0:ℝ) 1)) (s i) := by
    intro i
    have := key1D m hm (s i) (hs i)
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
  have hprod := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin m)))
    (fun i j => (volume.restrict (Set.Icc (0:ℝ) 1)) {z : ℝ | ((((j : ℕ) : ℝ)) + z) / m ∈ s i})
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  simp_rw [hsum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hm0) (ENNReal.pow_ne_top hmt), one_mul]

/-- **P3a for `n` iid copies**: `(Φ(ω i))ᵢ ∼ cubePi d n` when `ω ∼ pi (cellPair d m)`;
hence `a n = ∫ L (Φ ∘ ω)`. -/
theorem cellMap_pi_map {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (Measure.pi fun _ : Fin n => cellPair d m).map (fun ω i => cellMap d m (ω i)) =
      cubePi d n := by
  haveI : SigmaFinite ((cellPair d m).map (cellMap d m)) := by
    rw [cellMap_map (d := d) hm]; infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => cellPair d m)
    (f := fun _ => cellMap d m) (fun _ => (measurable_cellMap d m).aemeasurable)
  rw [cubePi, ← cellMap_map (d := d) hm]
  exact h

/-- Interface for P3 (and its consumers): the mean of `L_on` over iid uniform points indexed by a
finite type `ι` is `a (card ι)` (reindex `ι ≃ Fin (card ι)`, measure preserving, then
`euclidTourLengthOn_fin`). -/
theorem integral_euclidTourLengthOn_pi (ι : Type*) [Fintype ι] :
    ∫ z : ι → Pt d, euclidTourLengthOn z ∂(Measure.pi fun _ : ι => cubeMeasure d) =
      expectedTourLength d (Fintype.card ι) := by
  classical
  let e := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (Fintype.card ι) => Pt d)
    (fun _ => cubeMeasure d) e
  have := hmp.integral_comp' (g := fun w : Fin (Fintype.card ι) → Pt d => euclidTourLength w)
  unfold expectedTourLength cubePi
  rw [← this]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [euclidTourLengthOn]
  congr 1
  funext k
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

lemma measurable_euclidTourLengthOn (ι : Type*) [Fintype ι] :
    Measurable (fun z : ι → Pt d => euclidTourLengthOn z) :=
  (measurable_euclidTourLength _).comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)

/-- Marginal: the tour through the coordinates in a subset has mean `a (card)`. -/
lemma integral_stratum_marginal {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∫ Z : Fin n → Pt d, euclidTourLengthOn (fun i : {i // p i} => Z i)
        ∂(Measure.pi fun _ : Fin n => cubeMeasure d) =
      expectedTourLength d (Fintype.card {i // p i}) := by
  have hmp := (measurePreserving_fst (μ := Measure.pi fun i : {i // p i} => cubeMeasure d)
    (ν := Measure.pi fun i : {i // ¬ p i} => cubeMeasure d)).comp
    (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin n => Pt d)
      (fun _ => cubeMeasure d) p)
  rw [← integral_euclidTourLengthOn_pi, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (measurable_euclidTourLengthOn _).aestronglyMeasurable]
  rfl

lemma cellUniform_singleton {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    cellUniform d m {j} = ENNReal.ofReal (cellProb d m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [coe_cellProb hm, cellUniform, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hm'.le,
    ENNReal.ofReal_natCast]

/-- Per-cell identity for the `Z`-part of the stratum tour. -/
lemma integral_stratum_z {m n : ℕ} (hm : 0 < m) (j : Fin d → Fin m)
    (hint : Integrable (fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2))
      (Measure.pi fun _ : Fin n => cellPair d m)) :
    ∫ ω : Fin n → (Fin d → Fin m) × Pt d,
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPair d m) =
      ∫ k, expectedTourLength d k ∂(binomial n (cellProb d m)) := by
  classical
  have hprob := isProbabilityMeasure_cellUniform (d := d) hm
  let H : (Fin n → Fin d → Fin m) × (Fin n → Pt d) → ℝ := fun q =>
    euclidTourLengthOn (fun i : {i : Fin n // q.1 i = j} => q.2 i)
  have hmp := measurePreserving_arrowProdEquivProdArrow (Fin d → Fin m) (Pt d) (Fin n)
    (fun _ => cellUniform d m) (fun _ => cubeMeasure d)
  have hmp' : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → Fin m) (Pt d) (Fin n))
      (Measure.pi fun _ : Fin n => cellPair d m)
      ((Measure.pi fun _ : Fin n => cellUniform d m).prod
        (Measure.pi fun _ : Fin n => cubeMeasure d)) := hmp
  have h1 := hmp'.integral_comp' (g := H)
  have hH : Integrable H ((Measure.pi fun _ : Fin n => cellUniform d m).prod
        (Measure.pi fun _ : Fin n => cubeMeasure d)) :=
    (hmp'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).1 hint
  have h2 : ∫ ω : Fin n → (Fin d → Fin m) × Pt d,
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2)
        ∂(Measure.pi fun _ : Fin n => cellPair d m) =
      ∫ q, H q ∂((Measure.pi fun _ : Fin n => cellUniform d m).prod
        (Measure.pi fun _ : Fin n => cubeMeasure d)) := h1
  rw [h2, integral_prod _ hH]
  have h3 : ∀ J : Fin n → Fin d → Fin m,
      ∫ Z, H (J, Z) ∂(Measure.pi fun _ : Fin n => cubeMeasure d) =
        expectedTourLength d (Fintype.card {i : Fin n // J i = j}) := fun J =>
    integral_stratum_marginal (fun i => J i = j)
  simp_rw [h3]
  have hlaw := map_card_pi_eq_binomial (cellUniform d m) j (cellProb d m) (cellUniform_singleton hm j) n
  rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

/-- The integrand of P3 is measurable in `ω` (its index type `{i // (ω i).1 = j}` depends on `ω`;
without this the Bochner integral in `stratified_identity` could be junk `0`). -/
theorem measurable_stratumTour {m n : ℕ} (j : Fin d → Fin m) :
    Measurable (fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i))) := by
  classical
  let G : (Fin n → Bool) × (Fin n → Pt d) → ℝ := fun q =>
    euclidTourLengthOn (fun i : {i : Fin n // q.1 i = true} => q.2 i)
  have hG : Measurable G := by
    refine measurable_from_prod_countable_right fun b => ?_
    have : (fun y : Fin n → Pt d => G (b, y)) = fun y : Fin n → Pt d =>
        euclidTourLength (fun k : Fin (Fintype.card {i : Fin n // b i = true}) =>
          y ((Fintype.equivFin {i : Fin n // b i = true}).symm k).1) := rfl
    rw [this]
    exact (measurable_euclidTourLength _).comp
      (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have hb : Measurable fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      (fun i => decide ((ω i).1 = j)) :=
    measurable_pi_iff.2 fun i =>
      (measurable_of_countable (fun a : Fin d → Fin m => decide (a = j))).comp
        ((measurable_fst).comp (measurable_pi_apply i))
  have hy : Measurable fun ω : Fin n → (Fin d → Fin m) × Pt d => (fun i => cellMap d m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap d m).comp (measurable_pi_apply i)
  have heq : (fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i))) =
      fun ω => G ((fun i => decide ((ω i).1 = j)), (fun i => cellMap d m (ω i))) := by
    funext ω
    let e : {i : Fin n // decide ((ω i).1 = j) = true} ≃ {i : Fin n // (ω i).1 = j} :=
      Equiv.subtypeEquivRight (fun i => by simp)
    exact (euclidTourLengthOn_comp_equiv e
      (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i))).symm
  rw [heq]
  exact hG.comp (hb.prodMk hy)

/-- The integrand of P3 is integrable (measurable and `≤ n √2` a.e.). -/
theorem integrable_stratumTour {m : ℕ} (n : ℕ) (hm : 0 < m) (j : Fin d → Fin m) :
    Integrable (fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i)))
      (Measure.pi fun _ : Fin n => cellPair d m) := by
  classical
  have := isProbabilityMeasure_cellUniform (d := d) hm
  have : IsProbabilityMeasure (cellPair d m) := by unfold cellPair; infer_instance
  refine Integrable.of_bound (measurable_stratumTour j).aestronglyMeasurable (n * Real.sqrt d) ?_
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cellPair d m), ∀ i, (ω i).2 ∈ unitCube d := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPair d m) i).ae
      (p := fun q : (Fin d → Fin m) × Pt d => q.2 ∈ unitCube d) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellUniform d m) (ν := cubeMeasure d)).ae
      ae_mem_unitCube
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (by unfold euclidTourLengthOn; exact euclidTourLength_nonneg _)]
  unfold euclidTourLengthOn
  refine (euclidTourLength_le_mul_sqrt_dim _ fun k => cellMap_mem_unitCube hm _ (hω _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

/-- **P3 (stratified cell identity).** `d, m ≥ 1`, `n ≥ 1`,
`∑ⱼ E L((Φ(ω i))_{i : J_i = j}) = m^(d-1) · E a(N)`, `N ∼ Bin(n, m^{-d})`. -/
theorem stratified_identity (hd : 1 ≤ d) {m : ℕ} (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    ∑ j : Fin d → Fin m,
      ∫ ω, euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair d m) =
      (m : ℝ) ^ (d - 1) * ∫ k, expectedTourLength d k ∂(binomial n (cellProb d m)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ (j : Fin d → Fin m) (ω : Fin n → (Fin d → Fin m) × Pt d),
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i)) =
        (1 / (m : ℝ)) *
          euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => (ω i).2) := by
    intro j ω
    have : (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i)) =
        fun i : {i : Fin n // (ω i).1 = j} =>
          (1 / (m : ℝ)) • ((ω i).2 + (fun l : Fin d => ((j l : ℕ) : ℝ))) := by
      funext i
      have h := i.2
      funext l
      simp only [cellMap, h, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [this, euclidTourLengthOn_smul _ (by positivity),
      euclidTourLengthOn_translate (ι := {i : Fin n // (ω i).1 = j})
        (fun l : Fin d => ((j l : ℕ) : ℝ)) (fun i => (ω i).2)]
  have hj : ∀ j : Fin d → Fin m,
      ∫ ω, euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i))
        ∂(Measure.pi fun _ : Fin n => cellPair d m) =
      (1 / (m : ℝ)) * ∫ k, expectedTourLength d k ∂(binomial n (cellProb d m)) := by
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
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmd : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  push_cast
  rw [hmd]
  field_simp

/-- **P3 consequence.** `a n ≤ m^(d-1) · E a(N) + C'_d m^(d-1)` (`C'_d = cellSubaddConst d`),
for `N ∼ Bin(n, m^{-d})`. -/
theorem expectedTourLength_le_stratified (hd : 1 ≤ d) {m : ℕ} (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n) :
    expectedTourLength d n ≤
      (m : ℝ) ^ (d - 1) * ∫ k, expectedTourLength d k ∂(binomial n (cellProb d m)) +
        cellSubaddConst d * (m : ℝ) ^ (d - 1) := by
  classical
  have hprob := isProbabilityMeasure_cellUniform (d := d) hm
  have hP : IsProbabilityMeasure (cellPair d m) := by unfold cellPair; infer_instance
  set P : Measure (Fin n → (Fin d → Fin m) × Pt d) := Measure.pi fun _ : Fin n => cellPair d m with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin d → Fin m) × Pt d => fun i => cellMap d m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap d m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map (d := d) hm n
  have hL : Integrable (fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      euclidTourLength (fun i => cellMap d m (ω i))) P := by
    have : Integrable (fun x : Fin n → Pt d => euclidTourLength x)
        (Measure.map (fun ω : Fin n → (Fin d → Fin m) × Pt d => fun i => cellMap d m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_euclidTourLength n
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : expectedTourLength d n =
      ∫ ω, euclidTourLength (fun i => cellMap d m (ω i)) ∂P := by
    unfold expectedTourLength
    rw [← hmap, integral_map hmeas.aemeasurable (measurable_euclidTourLength n).aestronglyMeasurable]
  have hF : ∀ j : Fin d → Fin m, Integrable (fun ω : Fin n → (Fin d → Fin m) × Pt d =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i))) P :=
    fun j => integrable_stratumTour n hm j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ unitCube d := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPair d m) i).ae
      (p := fun q : (Fin d → Fin m) × Pt d => q.2 ∈ unitCube d) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellUniform d m) (ν := cubeMeasure d)).ae
      ae_mem_unitCube
  have hle : ∫ ω, euclidTourLength (fun i => cellMap d m (ω i)) ∂P ≤
      ∫ ω, (∑ j : Fin d → Fin m,
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap d m (ω i)) +
          cellSubaddConst d * (m : ℝ) ^ (d - 1)) ∂P := by
    refine integral_mono_ae hL ((integrable_finsetSum _ fun j _ => hF j).add
      (integrable_const _)) ?_
    filter_upwards [hae] with ω hω
    exact euclidTourLength_cells_le hd m n hm (fun i => (ω i).1) (fun i => cellMap d m (ω i))
      (fun i => cellMap_near_centre hm _ (hω i))
  rw [integral_add (integrable_finsetSum _ fun j _ => hF j) (integrable_const _),
    integral_finsetSum _ fun j _ => hF j] at hle
  have hstrat := stratified_identity hd (m := m) n hm hn
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

end

end Dim

end BHHLean
