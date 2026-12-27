import BHHLean.Dens.Split
import BHHLean.Dens.NullCover
import BHHLean.Dens.NullCoupling
import BHHLean.Dens.StratifyW
import BHHLean.Dens.GridApprox

/-!
# D3(a), item 5 (§2.3 + C3): the replacement coupling

Given the split `μ|_{Nᶜ} = f vol`, `μ|_N = μ_s` and a cell cover `Wc` of the singular part
(`NullCover`), replace each singular point `x ∈ N` by an independent uniform point of its own cell
(if the cell is in `Wc`) or of `S` (otherwise).  This is the coupling `κ` of `NullCoupling`; its
second marginal is `dens g` with `g = f + s · stepFun m w` (D3 review F3: `stepMeasure_eq_dens`
needs `IsWeight w`, so the mass `s = μ(N)` is factored out; for `s = 0` the weights are junk `x/0 = 0`
and `g = f` automatically, so the statements below need NO case split; the PROOF of
`nullKappa_map_snd` / `isDens_repDens` / `sqrtInt_repDens_le` splits `s = 0` vs `s > 0`).

Construction (all definitions are explicit; `cellIdx`, `cellMap` conventions from `CellIdx`):
* `nullPhi N m Wc (x,u) = x` if `x ∉ N`; `cellMap m (cellIdx m x, u)` if `x ∈ N` and `cellIdx m x ∈ Wc`;
  `u` otherwise;
* `nullKappa μ N m Wc = ((μ ⊗ U).map (x,u) ↦ (x, nullPhi (x,u)))`, `U = unitSquareMeasure`;
* `repWeight`: `w_j = (μ(N ∩ cell_j)·1[j ∈ Wc] + μ(N ∩ {cell ∉ Wc})/m²) / μ(N)`;
* `repDens μ N m Wc = acDens μ + μ(N) · stepFun m (repWeight …)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace BHHLean

namespace Dens

noncomputable section

open Classical in
/-- The replacement map `φ`. -/
def nullPhi (N : Set Pt) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) (p : Pt × Pt) : Pt :=
  if p.1 ∉ N then p.1
  else if cellIdx m p.1 ∈ Wc then cellMap m (cellIdx m p.1, p.2) else p.2

/-- The replacement coupling `κ`. -/
def nullKappa (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    Measure (Pt × Pt) :=
  (μ.prod unitSquareMeasure).map (fun p => (p.1, nullPhi N m Wc p))

/-- Cell weights of the replacement mass (junk `0` when `μ N = 0`). -/
def repWeight (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    Fin m × Fin m → ℝ := fun j =>
  (((if j ∈ Wc then (μ (N ∩ {x | cellIdx m x = j})).toReal else 0) +
      (μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal / (m : ℝ) ^ 2) / (μ N).toReal)

/-- The replaced density `g = f + μ(N) · stepFun`. -/
def repDens (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    Pt → ℝ := fun x => acDens μ x + (μ N).toReal * stepFun m (repWeight μ N m Wc) x

/-! ### Step 1: the coupling (glue, mostly measurability) -/

theorem measurable_nullPhi {N : Set Pt} (hN : MeasurableSet N) (m : ℕ) [NeZero m]
    (Wc : Finset (Fin m × Fin m)) : Measurable (nullPhi N m Wc) := by
  classical
  unfold nullPhi
  have hc : Measurable (fun p : Pt × Pt => cellIdx m p.1) := (measurable_cellIdx m).comp measurable_fst
  refine Measurable.ite (measurable_fst hN.compl) measurable_fst ?_
  refine Measurable.ite (hc (MeasurableSet.of_discrete (s := (Wc : Set (Fin m × Fin m))))) ?_
    measurable_snd
  exact (measurable_cellMap m).comp (hc.prodMk measurable_snd)

theorem measurable_nullPsi {N : Set Pt} (hN : MeasurableSet N) (m : ℕ) [NeZero m]
    (Wc : Finset (Fin m × Fin m)) : Measurable (fun p : Pt × Pt => (p.1, nullPhi N m Wc p)) :=
  measurable_fst.prodMk (measurable_nullPhi hN m Wc)

theorem nullKappa_isProbabilityMeasure (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt}
    (hN : MeasurableSet N) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    IsProbabilityMeasure (nullKappa μ N m Wc) :=
  ⟨by unfold nullKappa; rw [Measure.map_apply (measurable_nullPsi hN m Wc) MeasurableSet.univ]; simp⟩

/-- First marginal is `μ`. -/
theorem nullKappa_map_fst (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt}
    (hN : MeasurableSet N) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    (nullKappa μ N m Wc).map Prod.fst = μ := by
  unfold nullKappa
  rw [Measure.map_map measurable_fst (measurable_nullPsi hN m Wc)]
  have : (Prod.fst ∘ fun p : Pt × Pt => (p.1, nullPhi N m Wc p)) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod]
  simp

/-- Differences only on `N`. -/
theorem nullKappa_hdiff (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt}
    (hN : MeasurableSet N) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    ∀ᵐ p ∂(nullKappa μ N m Wc), p.1 ≠ p.2 → p.1 ∈ N := by
  classical
  unfold nullKappa
  refine (ae_map_iff (measurable_nullPsi hN m Wc).aemeasurable ?_).2 (ae_of_all _ fun q hq => ?_)
  · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.imp (measurable_fst hN)
  · by_contra hqN
    apply hq
    simp [nullPhi, hqN]

/-- Singular points in `Wc`-cells are sent into the closed square of their cell. -/
theorem nullKappa_hcell (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt}
    (hN : MeasurableSet N) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    ∀ᵐ p ∂(nullKappa μ N m Wc),
      p.1 ∈ N → cellIdx m p.1 ∈ Wc → inCell m (cellIdx m p.1) p.2 := by
  classical
  unfold nullKappa
  have hc : Measurable (fun p : Pt × Pt => cellIdx m p.1) := (measurable_cellIdx m).comp measurable_fst
  refine (ae_map_iff (measurable_nullPsi hN m Wc).aemeasurable ?_).2 ?_
  · have c1 : Measurable (fun p : Pt × Pt => (cellCentre m (cellIdx m p.1)).1) :=
      (Measurable.of_discrete (f := fun j : Fin m × Fin m => (cellCentre m j).1)).comp hc
    have c2 : Measurable (fun p : Pt × Pt => (cellCentre m (cellIdx m p.1)).2) :=
      (Measurable.of_discrete (f := fun j : Fin m × Fin m => (cellCentre m j).2)).comp hc
    have hI : MeasurableSet {p : Pt × Pt | inCell m (cellIdx m p.1) p.2} :=
      (measurableSet_le (measurable_snd.fst.sub c1).abs measurable_const).inter
        (measurableSet_le (measurable_snd.snd.sub c2).abs measurable_const)
    exact (measurable_fst hN).imp
      ((hc (MeasurableSet.of_discrete (s := (Wc : Set (Fin m × Fin m))))).imp hI)
  · have hu : ∀ᵐ q ∂(μ.prod unitSquareMeasure), q.2 ∈ unitSquare :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := unitSquareMeasure)).ae
        (p := fun u : Pt => u ∈ unitSquare) ae_mem_unitSquare
    filter_upwards [hu] with q hq h1 h2
    simp only [nullPhi, h1, h2, ite_true, not_true_eq_false, ite_false]
    exact inCell_cellMap (NeZero.pos m) _ hq

/-- Mass of singular points outside `Wc`-cells. -/
theorem nullKappa_hrest (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt}
    (hN : MeasurableSet N) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) {ε : ℝ}
    (h : μ (N ∩ {x | cellIdx m x ∉ Wc}) ≤ ENNReal.ofReal ε) :
    (nullKappa μ N m Wc) {p | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc} ≤ ENNReal.ofReal ε := by
  have hc : Measurable (fun p : Pt × Pt => cellIdx m p.1) := (measurable_cellIdx m).comp measurable_fst
  have hms : MeasurableSet {p : Pt × Pt | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc} :=
    (measurable_fst hN).inter
      (hc (MeasurableSet.of_discrete (s := (Wc : Set (Fin m × Fin m))))).compl
  unfold nullKappa
  rw [Measure.map_apply (measurable_nullPsi hN m Wc) hms]
  have : (fun p : Pt × Pt => (p.1, nullPhi N m Wc p)) ⁻¹' {p : Pt × Pt | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc}
      = (N ∩ {x | cellIdx m x ∉ Wc}) ×ˢ (univ : Set Pt) := by
    ext q; simp
  rw [this, Measure.prod_prod]
  simpa using h

/-! ### Step 2: the replaced density `g = repDens` -/

theorem repWeight_nonneg (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m]
    (Wc : Finset (Fin m × Fin m)) (j : Fin m × Fin m) : 0 ≤ repWeight μ N m Wc j := by
  unfold repWeight
  refine div_nonneg (add_nonneg ?_ (div_nonneg ENNReal.toReal_nonneg (by positivity)))
    ENNReal.toReal_nonneg
  split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl

theorem stepFun_nonneg_of_nonneg {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (x : Pt) :
    0 ≤ stepFun m w x := by
  unfold stepFun
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hx : x ∈ cellSet m j
  · rw [Set.indicator_of_mem hx]; positivity [hw j]
  · rw [Set.indicator_of_notMem hx]

theorem measurable_repDens (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m]
    (Wc : Finset (Fin m × Fin m)) : Measurable (repDens μ N m Wc) :=
  (measurable_acDens μ).add ((measurable_stepFun m _).const_mul _)

/-- `g ≥ f` pointwise. -/
theorem acDens_le_repDens (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m]
    (Wc : Finset (Fin m × Fin m)) (x : Pt) : acDens μ x ≤ repDens μ N m Wc x := by
  unfold repDens
  have := stepFun_nonneg_of_nonneg (repWeight_nonneg μ N m Wc) x
  have h2 : 0 ≤ (μ N).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **(M1)** Mass of the a.c. part on `S`: `∫_S f = 1 - μ(N)`, `f` integrable on `S`
(`μ|_{Nᶜ} = f vol`, `μ(Sᶜ) = 0`). -/
theorem acDens_setIntegral (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {N : Set Pt} (hN : MeasurableSet N)
    (hsplit : μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x))) :
    IntegrableOn (acDens μ) unitSquare ∧ ∫ x in unitSquare, acDens μ x = 1 - (μ N).toReal := by
  have hl : ∫⁻ x in unitSquare, ENNReal.ofReal (acDens μ x) = μ Nᶜ := by
    rw [← withDensity_apply _ measurableSet_unitSquare, ← hsplit, Measure.restrict_apply
      measurableSet_unitSquare]
    rw [inter_comm]; exact measure_inter_conull hμ
  have hfin : μ Nᶜ ≠ ⊤ := measure_ne_top _ _
  have hint : IntegrableOn (acDens μ) unitSquare := by
    refine ⟨(measurable_acDens μ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (acDens_nonneg μ)), hl]
    exact hfin.lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (acDens_nonneg μ))
    (measurable_acDens μ).aestronglyMeasurable, hl]
  rw [prob_compl_eq_one_sub hN, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

/-- Law of the cell index of a point of `N` (unnormalised). -/
def nuN (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m] : Measure (Fin m × Fin m) :=
  (μ.restrict N).map (cellIdx m)

theorem nuN_singleton (μ : Measure Pt) (N : Set Pt) (m : ℕ) [NeZero m] (j : Fin m × Fin m) :
    nuN μ N m {j} = μ (N ∩ {x | cellIdx m x = j}) := by
  unfold nuN
  rw [Measure.map_apply (measurable_cellIdx m) (measurableSet_singleton j),
    Measure.restrict_apply (measurable_cellIdx m (measurableSet_singleton j)), inter_comm]
  rfl

theorem nuN_compl (μ : Measure Pt) {N : Set Pt} (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    nuN μ N m (Wc : Set (Fin m × Fin m))ᶜ = μ (N ∩ {x | cellIdx m x ∉ Wc}) := by
  unfold nuN
  rw [Measure.map_apply (measurable_cellIdx m) (MeasurableSet.of_discrete),
    Measure.restrict_apply (measurable_cellIdx m MeasurableSet.of_discrete), inter_comm]
  rfl

theorem nuN_univ (μ : Measure Pt) {N : Set Pt} (m : ℕ) [NeZero m] :
    nuN μ N m Set.univ = μ N := by
  unfold nuN
  rw [Measure.map_apply (measurable_cellIdx m) MeasurableSet.univ]
  simp [Measure.restrict_apply]

instance (μ : Measure Pt) [IsFiniteMeasure μ] (N : Set Pt) (m : ℕ) [NeZero m] :
    IsFiniteMeasure (nuN μ N m) := by unfold nuN; infer_instance

/-- `∑_{j ∈ Wc} μ(N ∩ cell_j) + μ(N ∩ {cell ∉ Wc}) = μ N` (real form). -/
theorem sum_nuN_add (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt} (hN : MeasurableSet N)
    (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    ∑ j ∈ Wc, (μ (N ∩ {x | cellIdx m x = j})).toReal + (μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal
      = (μ N).toReal := by
  have h1 : ∑ j ∈ Wc, μ (N ∩ {x | cellIdx m x = j}) = nuN μ N m (Wc : Set _) := by
    rw [← sum_measure_singleton]
    exact Finset.sum_congr rfl fun j _ => (nuN_singleton μ N m j).symm
  rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), h1, ← nuN_compl μ m Wc,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← nuN_univ μ m, ← measure_add_measure_compl (MeasurableSet.of_discrete (s := (Wc : Set (Fin m × Fin m))))]

/-- **(M2)** `repWeight` is a weight vector when `μ(N) ≠ 0` (fibers `cellIdx⁻¹{j}` partition `Pt`). -/
theorem isWeight_repWeight (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt}
    (hN : MeasurableSet N) (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) (hs : μ N ≠ 0) :
    IsWeight (repWeight μ N m Wc) := by
  classical
  refine ⟨repWeight_nonneg μ N m Wc, ?_⟩
  have hμN : (μ N).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hs, measure_ne_top _ _⟩
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.pos m).ne'
  unfold repWeight
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have e : ((m * m : ℕ) : ℝ) * ((μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal / (m : ℝ) ^ 2)
      = (μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal := by
    push_cast; field_simp
  rw [e, sum_nuN_add μ hN m Wc, div_self hμN]

theorem repDens_of_null (μ : Measure Pt) {N : Set Pt} (m : ℕ) [NeZero m]
    (Wc : Finset (Fin m × Fin m)) (h : μ N = 0) : repDens μ N m Wc = acDens μ := by
  funext x; simp [repDens, h]

/-- **(M3)** `g = f + s · stepFun(w)` is a probability density on `S` (`∫_S g = (1-s) + s`).
Proof splits `s = 0` (`g = f`, `∫_S f = 1`) and `s > 0` (`(M2)`, `∫_S stepFun m w = ∑ w = 1`). -/
theorem isDens_repDens (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {N : Set Pt} (hN : MeasurableSet N)
    (hsplit : μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x)))
    (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) : IsDens (repDens μ N m Wc) := by
  obtain ⟨hint, hI⟩ := acDens_setIntegral μ hμ hN hsplit
  by_cases hs : μ N = 0
  · rw [repDens_of_null μ m Wc hs]
    refine ⟨measurable_acDens μ, acDens_nonneg μ, hint, ?_⟩
    rw [hI, hs]; simp
  · have hw := isWeight_repWeight μ hN m Wc hs
    have hD := isDens_stepFun (NeZero.pos m) hw
    refine ⟨measurable_repDens μ N m Wc, fun x => ?_, ?_, ?_⟩
    · unfold repDens
      exact add_nonneg (acDens_nonneg μ x) (mul_nonneg ENNReal.toReal_nonneg (hD.nonneg x))
    · exact hint.add (hD.integrableOn.const_mul _)
    · unfold repDens
      rw [integral_add hint (hD.integrableOn.const_mul _), integral_const_mul, hD.integral_eq_one, hI]
      ring

/-! ### M4 helpers: slices of the uniform measure along cell maps -/

/-- `U(cellMap_j⁻¹ A)`: the uniform point of cell `j` lies in `A`. -/
def slice (m : ℕ) (j : Fin m × Fin m) (A : Set Pt) : ℝ≥0∞ :=
  unitSquareMeasure ((fun z : Pt => cellMap m (j, z)) ⁻¹' A)

theorem stepMeasure_apply_sum {m : ℕ} {w : Fin m × Fin m → ℝ} {A : Set Pt}
    (hA : MeasurableSet A) :
    stepMeasure m w A = ∑ j, ENNReal.ofReal (w j) * slice m j A := by
  have hmeas : Measurable (cellMap m) := measurable_cellMap m
  unfold stepMeasure cellPairW
  rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA)]
  unfold cellLaw
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

theorem unit_apply_sum {m : ℕ} (hm : 0 < m) {A : Set Pt} (hA : MeasurableSet A) :
    unitSquareMeasure A = ∑ j : Fin m × Fin m, ((m : ℝ≥0∞) ^ 2)⁻¹ * slice m j A := by
  have hmeas : Measurable (cellMap m) := measurable_cellMap m
  conv_lhs => rw [← cellMap_map hm]
  rw [Measure.map_apply hmeas hA]
  unfold cellPair
  rw [Measure.prod_apply (hmeas hA)]
  unfold cellUniform
  rw [lintegral_smul_measure, lintegral_fintype, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [slice]
  rfl

theorem map_nullPhi_N_apply (μ : Measure Pt) {N : Set Pt} (hN : MeasurableSet N) (m : ℕ)
    [NeZero m] (Wc : Finset (Fin m × Fin m)) {A : Set Pt} (hA : MeasurableSet A) :
    (((μ.restrict N).prod unitSquareMeasure).map (nullPhi N m Wc)) A =
      ∑ j, (if j ∈ Wc then slice m j A else unitSquareMeasure A) * nuN μ N m {j} := by
  classical
  have hφ := measurable_nullPhi hN m Wc
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA)]
  have hH : Measurable (fun j : Fin m × Fin m =>
      if j ∈ Wc then slice m j A else unitSquareMeasure A) := Measurable.of_discrete
  have : ∀ᵐ x ∂(μ.restrict N), unitSquareMeasure (Prod.mk x ⁻¹' (nullPhi N m Wc ⁻¹' A)) =
      (fun j : Fin m × Fin m => if j ∈ Wc then slice m j A else unitSquareMeasure A) (cellIdx m x) := by
    filter_upwards [ae_restrict_mem hN] with x hx
    by_cases h : cellIdx m x ∈ Wc
    · have e : Prod.mk x ⁻¹' (nullPhi N m Wc ⁻¹' A) =
          (fun z => cellMap m (cellIdx m x, z)) ⁻¹' A := by
        ext z; simp [nullPhi, hx, h]
      simp [e, h, slice]
    · have e : Prod.mk x ⁻¹' (nullPhi N m Wc ⁻¹' A) = A := by
        ext z; simp [nullPhi, hx, h]
      simp [e, h]
  rw [lintegral_congr_ae this, ← lintegral_map hH (measurable_cellIdx m), lintegral_fintype]
  rfl

theorem ofReal_mul_repWeight (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt} (m : ℕ)
    [NeZero m] (Wc : Finset (Fin m × Fin m)) (hs : μ N ≠ 0) (j : Fin m × Fin m) :
    ENNReal.ofReal ((μ N).toReal * repWeight μ N m Wc j) =
      (if j ∈ Wc then nuN μ N m {j} else 0) +
        nuN μ N m (Wc : Set (Fin m × Fin m))ᶜ * ((m : ℝ≥0∞) ^ 2)⁻¹ := by
  classical
  have hμN : (μ N).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hs, measure_ne_top _ _⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have e : (μ N).toReal * repWeight μ N m Wc j = (if j ∈ Wc then (nuN μ N m {j}).toReal else 0) +
      (nuN μ N m (Wc : Set (Fin m × Fin m))ᶜ).toReal / (m : ℝ) ^ 2 := by
    unfold repWeight; rw [nuN_singleton, nuN_compl]; field_simp
  rw [e, ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity)]
  congr 1
  · split_ifs
    · exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    · simp
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_pow hm.le, ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem dens_const_mul (c : ℝ) (hc : 0 ≤ c) (g : Pt → ℝ) :
    dens (fun x => c * g x) = ENNReal.ofReal c • dens g := by
  unfold dens
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext x
  simp [ENNReal.ofReal_mul hc]

theorem dens_add {f h : Pt → ℝ} (hf : Measurable f) (hh : Measurable h) (f0 : ∀ x, 0 ≤ f x)
    (h0 : ∀ x, 0 ≤ h x) : dens (fun x => f x + h x) = dens f + dens h := by
  unfold dens
  rw [← withDensity_add_left hf.ennreal_ofReal]
  congr 1; funext x
  simp [ENNReal.ofReal_add (f0 x) (h0 x)]

theorem map_phi_N (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt} (hN : MeasurableSet N)
    (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    (((μ.restrict N).prod unitSquareMeasure).map (nullPhi N m Wc)) =
      dens (fun x => (μ N).toReal * stepFun m (repWeight μ N m Wc) x) := by
  classical
  by_cases hs : μ N = 0
  · have h0 : μ.restrict N = 0 := by rw [Measure.restrict_eq_zero]; exact hs
    have : (fun x => (μ N).toReal * stepFun m (repWeight μ N m Wc) x) = fun _ => 0 := by
      funext x; simp [hs]
    rw [h0, this]
    simp [dens]
  · have hw := isWeight_repWeight μ hN m Wc hs
    have hms : 0 ≤ (μ N).toReal := ENNReal.toReal_nonneg
    rw [dens_const_mul _ hms, ← stepMeasure_eq_dens (NeZero.pos m) hw]
    refine Measure.ext fun A hA => ?_
    rw [map_nullPhi_N_apply μ hN m Wc hA, Measure.smul_apply, smul_eq_mul,
      stepMeasure_apply_sum hA, Finset.mul_sum]
    have hr : ENNReal.ofReal (μ N).toReal = μ N := ENNReal.ofReal_toReal (measure_ne_top _ _)
    have h1 : ∀ j, ENNReal.ofReal (μ N).toReal * (ENNReal.ofReal (repWeight μ N m Wc j) * slice m j A)
        = ((if j ∈ Wc then nuN μ N m {j} else 0) +
          nuN μ N m (Wc : Set (Fin m × Fin m))ᶜ * ((m : ℝ≥0∞) ^ 2)⁻¹) * slice m j A := by
      intro j
      rw [← mul_assoc, ← ENNReal.ofReal_mul hms, ofReal_mul_repWeight μ m Wc hs]
    simp_rw [h1, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hU := unit_apply_sum (NeZero.pos m) hA
    rw [← Finset.mul_sum] at hU
    rw [← hU]
    have h2 : ∑ j : Fin m × Fin m, (if j ∈ Wc then slice m j A else unitSquareMeasure A) * nuN μ N m {j}
        = ∑ j : Fin m × Fin m, (if j ∈ Wc then nuN μ N m {j} else 0) * slice m j A +
          ∑ j : Fin m × Fin m, (if j ∈ Wc then 0 else nuN μ N m {j}) * unitSquareMeasure A := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [h2]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    have : ∀ j : Fin m × Fin m, (if j ∈ Wc then (0 : ℝ≥0∞) else nuN μ N m {j}) =
        if j ∈ Wcᶜ then nuN μ N m {j} else 0 := by
      intro j; by_cases h : j ∈ Wc <;> simp [h]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, sum_measure_singleton, Finset.coe_compl]

theorem restrict_compl_eq_dens (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {N : Set Pt} (hsplit : μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x))) :
    μ.restrict Nᶜ = dens (acDens μ) := by
  unfold dens
  rw [← restrict_withDensity measurableSet_unitSquare, ← hsplit]
  symm
  refine Measure.restrict_eq_self_of_ae_mem ?_
  exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hμ |>.mono fun x hx => by simpa using hx)

theorem map_phi_compl (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {N : Set Pt} (hN : MeasurableSet N)
    (hsplit : μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x)))
    (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    (((μ.restrict Nᶜ).prod unitSquareMeasure).map (nullPhi N m Wc)) = dens (acDens μ) := by
  have h1 : ((μ.restrict Nᶜ).prod unitSquareMeasure).map (nullPhi N m Wc) =
      ((μ.restrict Nᶜ).prod unitSquareMeasure).map Prod.fst := by
    refine Measure.map_congr ?_
    have : ∀ᵐ p ∂((μ.restrict Nᶜ).prod unitSquareMeasure), p.1 ∈ Nᶜ :=
      (Measure.quasiMeasurePreserving_fst (μ := μ.restrict Nᶜ) (ν := unitSquareMeasure)).ae
        (p := fun x : Pt => x ∈ Nᶜ) (ae_restrict_mem hN.compl)
    filter_upwards [this] with p hp
    have hp' : p.1 ∉ N := hp
    simp [nullPhi, hp']
  rw [h1, Measure.map_fst_prod, measure_univ, one_smul, restrict_compl_eq_dens μ hμ hsplit]

/-- **(M4)** Second marginal of the replacement coupling: `dens g`.
Proof: pushforward of `μ|_{Nᶜ} ⊗ U` is `μ|_{Nᶜ} = dens f` (`μ(Sᶜ)=0`); of `μ|_{N ∩ cell_j} ⊗ U` under
`cellMap (j,·)` is `μ(N ∩ cell_j)·Unif(cell_j)`; of `μ|_{N ∩ {cell ∉ Wc}} ⊗ U` under `snd` is
`μ(N ∩ {cell ∉ Wc})·U`; sum is `dens f + s · stepMeasure m w`, then `stepMeasure_eq_dens`
(case `s > 0`) / `s = 0` trivial. -/
theorem nullKappa_map_snd (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {N : Set Pt} (hN : MeasurableSet N)
    (hsplit : μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x)))
    (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) :
    (nullKappa μ N m Wc).map Prod.snd = dens (repDens μ N m Wc) := by
  unfold nullKappa
  rw [Measure.map_map measurable_snd (measurable_nullPsi hN m Wc)]
  have e : Prod.snd ∘ (fun p : Pt × Pt => (p.1, nullPhi N m Wc p)) = nullPhi N m Wc := rfl
  rw [e]
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hN]
  rw [Measure.add_prod, Measure.map_add _ _ (measurable_nullPhi hN m Wc),
    map_phi_N μ hN m Wc, map_phi_compl μ hμ hN hsplit m Wc, add_comm]
  unfold repDens
  rw [dens_add (measurable_acDens μ) ((measurable_stepFun m _).const_mul _) (acDens_nonneg μ)
    (fun x => mul_nonneg ENNReal.toReal_nonneg
      (stepFun_nonneg_of_nonneg (repWeight_nonneg μ N m Wc) x))]

/-! ### C3 helpers -/

theorem sqrt_add_le_add_sqrt' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hx
  have := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

theorem sqrt_cell_sum_le {m : ℕ} (hm : 0 < m) (Wc : Finset (Fin m × Fin m))
    (a : Fin m × Fin m → ℝ) (b s ε : ℝ) (ha : ∀ j, 0 ≤ a j) (hb0 : 0 ≤ b) (hbε : b ≤ ε)
    (hε : 0 ≤ ε) (hsum : ∑ j ∈ Wc, a j + b = s) (hs1 : s ≤ 1)
    (hW : (Wc.card : ℝ) ≤ ε * (m : ℝ) ^ 2) :
    (1 / (m : ℝ)) * ∑ j, Real.sqrt ((if j ∈ Wc then a j else 0) + b / (m : ℝ) ^ 2)
      ≤ Real.sqrt ε + Real.sqrt ε := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hite : ∀ j, 0 ≤ (if j ∈ Wc then a j else 0) := fun j => by split_ifs <;> simp [ha j]
  have h1 : ∑ j : Fin m × Fin m, Real.sqrt ((if j ∈ Wc then a j else 0) + b / (m : ℝ) ^ 2) ≤
      ∑ j ∈ Wc, Real.sqrt (a j) + (m : ℝ) * Real.sqrt b := by
    calc _ ≤ ∑ j : Fin m × Fin m, (Real.sqrt (if j ∈ Wc then a j else 0) +
          Real.sqrt (b / (m : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun j _ => sqrt_add_le_add_sqrt' (hite j) (by positivity)
      _ = ∑ j ∈ Wc, Real.sqrt (a j) + (m : ℝ) * Real.sqrt b := by
          rw [Finset.sum_add_distrib]
          congr 1
          · have : ∀ j : Fin m × Fin m, Real.sqrt (if j ∈ Wc then a j else 0) =
                if j ∈ Wc then Real.sqrt (a j) else 0 := fun j => by split_ifs <;> simp
            simp_rw [this]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Real.sqrt_div hb0, Real.sqrt_sq hm'.le]
            push_cast
            field_simp
  have h2 : ∑ j ∈ Wc, Real.sqrt (a j) ≤ Real.sqrt ε * m := by
    have := Real.sum_sqrt_mul_sqrt_le Wc (f := fun _ => (1 : ℝ)) (g := a) (fun _ => zero_le_one) ha
    simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans ?_
    have hsa : ∑ j ∈ Wc, a j ≤ 1 := by linarith
    have e1 : Real.sqrt (∑ j ∈ Wc, a j) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hsa
    have e2 : Real.sqrt (Wc.card : ℝ) ≤ Real.sqrt ε * m := by
      calc _ ≤ Real.sqrt (ε * (m : ℝ) ^ 2) := Real.sqrt_le_sqrt hW
        _ = _ := by rw [Real.sqrt_mul hε, Real.sqrt_sq hm'.le]
    calc _ ≤ Real.sqrt (Wc.card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left e1 (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact e2
  have h3 : Real.sqrt b ≤ Real.sqrt ε := Real.sqrt_le_sqrt hbε
  calc (1 / (m : ℝ)) * ∑ j, Real.sqrt ((if j ∈ Wc then a j else 0) + b / (m : ℝ) ^ 2)
      ≤ (1 / (m : ℝ)) * (Real.sqrt ε * m + m * Real.sqrt ε) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [Real.sqrt_nonneg b]
    _ = _ := by field_simp

/-- **C3 (cost of replacement is `√ε`).**  `∫_S √g ≤ ∫_S √f + √(ε s) + √ε` with `s ≤ 1`:
`√(f + h) ≤ √f + √h`; `∫_S √h = ∑_j √(s w_j)/m ≤ (1/m) ∑_{j ∈ Wc} √(μ(N ∩ cell_j)) + √(μ(N ∩ {cell ∉ Wc}))
≤ √(#Wc) √s / m + √ε`, Cauchy-Schwarz and `#Wc ≤ ε m²`. -/
theorem mul_repWeight_eq (μ : Measure Pt) [IsProbabilityMeasure μ] {N : Set Pt} (m : ℕ)
    [NeZero m] (Wc : Finset (Fin m × Fin m)) (hs : μ N ≠ 0) (j : Fin m × Fin m) :
    (μ N).toReal * repWeight μ N m Wc j =
      (if j ∈ Wc then (μ (N ∩ {x | cellIdx m x = j})).toReal else 0) +
        (μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal / (m : ℝ) ^ 2 := by
  classical
  have hμN : (μ N).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hs, measure_ne_top _ _⟩
  unfold repWeight; field_simp

theorem integrableOn_sqrt_of {g : Pt → ℝ} (hg : Measurable g) (g0 : ∀ x, 0 ≤ g x)
    (hi : IntegrableOn g unitSquare) : IntegrableOn (fun x => Real.sqrt (g x)) unitSquare := by
  haveI : IsFiniteMeasure (volume.restrict unitSquare) := by
    rw [← unitSquareMeasure_eq_restrict]; infer_instance
  have hb : Integrable (fun x => (1 / 2 : ℝ) + g x / 2) (volume.restrict unitSquare) :=
    (integrable_const _).add (hi.div_const 2)
  refine hb.mono' hg.sqrt.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt (g0 x), sq_nonneg (Real.sqrt (g x) - 1)]

theorem sqrtInt_repDens_le (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {N : Set Pt} (hN : MeasurableSet N)
    (hsplit : μ.restrict Nᶜ = volume.withDensity (fun x => ENNReal.ofReal (acDens μ x)))
    (m : ℕ) [NeZero m] (Wc : Finset (Fin m × Fin m)) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : (Wc.card : ℝ) ≤ ε * (m : ℝ) ^ 2)
    (hrest : μ (N ∩ {x | cellIdx m x ∉ Wc}) ≤ ENNReal.ofReal ε) :
    sqrtInt (repDens μ N m Wc) ≤ sqrtInt (acDens μ) + Real.sqrt ε + Real.sqrt ε := by
  classical
  obtain ⟨hint, hI⟩ := acDens_setIntegral μ hμ hN hsplit
  have hsqf := integrableOn_sqrt_of (measurable_acDens μ) (acDens_nonneg μ) hint
  by_cases hs : μ N = 0
  · rw [repDens_of_null μ m Wc hs]; linarith [Real.sqrt_nonneg ε]
  · have hw := isWeight_repWeight μ hN m Wc hs
    have hm' : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hD := isDens_stepFun (NeZero.pos m) hw
    have hsq2 := integrableOn_sqrt_of (measurable_stepFun m _) hD.nonneg hD.integrableOn
    have hS0 : 0 ≤ (μ N).toReal := ENNReal.toReal_nonneg
    have hle : ∫ x in unitSquare, Real.sqrt (repDens μ N m Wc x) ≤
        ∫ x in unitSquare, (Real.sqrt (acDens μ x) +
          Real.sqrt (μ N).toReal * Real.sqrt (stepFun m (repWeight μ N m Wc) x)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => Real.sqrt_nonneg _)
        (hsqf.add (hsq2.const_mul _)) (ae_of_all _ fun x => ?_)
      show Real.sqrt (repDens μ N m Wc x) ≤ Real.sqrt (acDens μ x) +
        Real.sqrt (μ N).toReal * Real.sqrt (stepFun m (repWeight μ N m Wc) x)
      unfold repDens
      rw [← Real.sqrt_mul hS0]
      exact sqrt_add_le_add_sqrt' (acDens_nonneg μ x)
        (mul_nonneg hS0 (hD.nonneg x))
    rw [integral_add hsqf (hsq2.const_mul _), integral_const_mul] at hle
    have hst : ∫ x in unitSquare, Real.sqrt (stepFun m (repWeight μ N m Wc) x) =
        (1 / (m : ℝ)) * ∑ j, Real.sqrt (repWeight μ N m Wc j) :=
      sqrtInt_stepFun (NeZero.pos m) hw
    rw [hst] at hle
    have hkey : Real.sqrt (μ N).toReal * ((1 / (m : ℝ)) * ∑ j, Real.sqrt (repWeight μ N m Wc j))
        = (1 / (m : ℝ)) * ∑ j, Real.sqrt ((if j ∈ Wc then (μ (N ∩ {x | cellIdx m x = j})).toReal
            else 0) + (μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal / (m : ℝ) ^ 2) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.sqrt_mul hS0, mul_repWeight_eq μ m Wc hs j]
    have hbε : (μ (N ∩ {x | cellIdx m x ∉ Wc})).toReal ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε hrest
    have hs1 : (μ N).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hfin := sqrt_cell_sum_le (NeZero.pos m) Wc
      (fun j => (μ (N ∩ {x | cellIdx m x = j})).toReal) _ _ ε (fun j => ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg hbε hε (sum_nuN_add μ hN m Wc) hs1 hW
    unfold sqrtInt
    linarith

/-! ### Step 3: assembly -/

/-- **Item 5.**  For every `ε > 0` and every `μ` carried by `S`: a null set `N`, a grid `m` with at
most `ε m²` cells `Wc`, a density `g ≥ f` with `∫√g ≤ ∫√f + 2√ε`, and a coupling `κ` of
`(μ, dens g)` satisfying the hypotheses of `abs_lawTour_sub_le_of_null_coupling`. -/
theorem exists_nullReplace (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Set Pt) (m : ℕ) (_ : NeZero m) (Wc : Finset (Fin m × Fin m)) (g : Pt → ℝ)
      (κ : Measure (Pt × Pt)),
      MeasurableSet N ∧ volume N = 0 ∧ IsDens g ∧ IsProbabilityMeasure κ ∧
      κ.map Prod.fst = μ ∧ κ.map Prod.snd = dens g ∧
      (Wc.card : ℝ) ≤ ε * (m : ℝ) ^ 2 ∧
      (∀ᵐ p ∂κ, p.1 ≠ p.2 → p.1 ∈ N) ∧
      (∀ᵐ p ∂κ, p.1 ∈ N → cellIdx m p.1 ∈ Wc → inCell m (cellIdx m p.1) p.2) ∧
      κ {p | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc} ≤ ENNReal.ofReal ε ∧
      (∀ x, acDens μ x ≤ g x) ∧
      sqrtInt g ≤ sqrtInt (acDens μ) + Real.sqrt ε + Real.sqrt ε := by
  obtain ⟨N, hN, hvol, hspN, hsplit, hrestN⟩ := exists_null_split μ
  have hnuS : μ.singularPart volume unitSquareᶜ = 0 :=
    le_antisymm ((Measure.le_iff'.1 (Measure.singularPart_le μ volume) _).trans hμ.le) bot_le
  obtain ⟨m, hm, Wc, hcard, hcover⟩ := exists_cells_cover hN hvol hspN hnuS hε
  have hT : MeasurableSet {x | cellIdx m x ∉ Wc} :=
    (measurable_cellIdx m) (MeasurableSet.of_discrete (s := (Wc : Set (Fin m × Fin m)))).compl
  have hrest : μ (N ∩ {x | cellIdx m x ∉ Wc}) ≤ ENNReal.ofReal ε := by
    have h1 : μ (N ∩ {x | cellIdx m x ∉ Wc}) = μ.singularPart volume {x | cellIdx m x ∉ Wc} := by
      rw [← hrestN, Measure.restrict_apply hT, inter_comm]
    rw [h1]
    refine le_trans (measure_mono ?_) hcover
    intro x hx hx'
    simp only [mem_iUnion, exists_prop] at hx'
    obtain ⟨c, hc, hxc⟩ := hx'
    exact hx (hxc.2 ▸ hc)
  exact ⟨N, m, hm, Wc, repDens μ N m Wc, nullKappa μ N m Wc, hN, hvol,
    isDens_repDens μ hμ hN hsplit m Wc, nullKappa_isProbabilityMeasure μ hN m Wc,
    nullKappa_map_fst μ hN m Wc, nullKappa_map_snd μ hμ hN hsplit m Wc, hcard,
    nullKappa_hdiff μ hN m Wc, nullKappa_hcell μ hN m Wc, nullKappa_hrest μ hN m Wc hrest,
    acDens_le_repDens μ N m Wc, sqrtInt_repDens_le μ hμ hN hsplit m Wc hε.le hcard hrest⟩

end

end Dens

end BHHLean
