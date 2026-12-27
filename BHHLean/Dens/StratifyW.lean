import BHHLean.Dens.Defs
import BHHLean.Stratify
import BHHLean.CellSubadd

/-!
# StratifyW: weighted stratification, step densities (D2 doc §2.3, §3 `StratifyW`)

`Stratify.lean` with the uniform cell law `cellUniform m` replaced by a weight vector `w` on the
`m × m` cells (`IsWeight w`: `0 ≤ w`, `∑ w = 1`).

* `cellLaw w`, `cellPairW m w = cellLaw w ⊗ U`, `stepMeasure m w = (cellPairW m w).map (cellMap m)`:
  density `m² wⱼ` on the cell `Qⱼ` (`stepFun m w`).
* `stepDens m f = stepFun m (cellWeight m f)`, the grid average of `f` (`cellWeight m f j = ∫_{Qⱼ} f`).
* Cell counts `Nⱼ = #{i | Jᵢ = j} ∼ Bin(n, wⱼ)` (`map_card_pi_eq_binomial` of `StratifyAux_A`, with
  `cellProbW w j = wⱼ` clamped into `unitInterval`: `w j = 0` and `w j = 1` are allowed).
* (S1) `∑ⱼ E L(x^j) = (1/m) ∑ⱼ E a(Nⱼ)` and (S2) `a_ν(n) ≤ (1/m) ∑ⱼ E a(Nⱼ) + C' m`
  (`C' = cellSubaddConst`, G4 with the ARBITRARY assignment `c = J`) live in `StratifyWId`.

Pitfalls: boundaries are null, so `Qⱼ` are half-open boxes `Ico × Ico` (do not use `floor`);
`cellSet m j` is disjoint for distinct `j` and `⋃ⱼ cellSet m j = Ico 0 1 ×ˢ Ico 0 1 =ᵐ unitSquare`.
For the density, mirror `cellMap_map` (P3a) with `vol_slice`, `key1D`, replacing the factor `m⁻²`
by `ofReal (wⱼ)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BHHLean

namespace Dens

noncomputable section

/-- A weight vector on the `m × m` grid cells (a probability vector). -/
structure IsWeight {m : ℕ} (w : Fin m × Fin m → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  sum_eq_one : ∑ j, w j = 1

/-- The probability law on the cell indices with weights `w`. -/
def cellLaw {m : ℕ} (w : Fin m × Fin m → ℝ) : Measure (Fin m × Fin m) :=
  ∑ j, ENNReal.ofReal (w j) • Measure.dirac j

/-- Law of `(J, Z)`: cell index `∼ w`, independent uniform point of the square. -/
def cellPairW (m : ℕ) (w : Fin m × Fin m → ℝ) : Measure ((Fin m × Fin m) × Pt) :=
  (cellLaw w).prod unitSquareMeasure

/-- `ν = stepMeasure m w`: the point `(J + Z)/m` with `J ∼ w`, `Z` uniform. -/
def stepMeasure (m : ℕ) (w : Fin m × Fin m → ℝ) : Measure Pt :=
  (cellPairW m w).map (cellMap m)

/-- `wⱼ` as an element of `unitInterval` (clamped; no hypothesis needed to form it). -/
def cellProbW {m : ℕ} (w : Fin m × Fin m → ℝ) (j : Fin m × Fin m) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (w j)

/-- The half-open grid cell `Qⱼ = [j₁/m, (j₁+1)/m) × [j₂/m, (j₂+1)/m)`. -/
def cellSet (m : ℕ) (j : Fin m × Fin m) : Set Pt :=
  Ico (((j.1 : ℕ) : ℝ) / m) ((((j.1 : ℕ) : ℝ) + 1) / m) ×ˢ
    Ico (((j.2 : ℕ) : ℝ) / m) ((((j.2 : ℕ) : ℝ) + 1) / m)

/-- The step density `m² wⱼ` on `Qⱼ` (and `0` elsewhere). -/
def stepFun (m : ℕ) (w : Fin m × Fin m → ℝ) : Pt → ℝ :=
  fun x => ∑ j, (cellSet m j).indicator (fun _ => (m : ℝ) ^ 2 * w j) x

/-- Cell masses `∫_{Qⱼ} f`. -/
def cellWeight (m : ℕ) (f : Pt → ℝ) (j : Fin m × Fin m) : ℝ := ∫ y in cellSet m j, f y

/-- Grid average of `f` on the `m × m` grid. -/
def stepDens (m : ℕ) (f : Pt → ℝ) : Pt → ℝ := stepFun m (cellWeight m f)

/-! ### Law of the cell index -/

theorem isProbabilityMeasure_cellLaw {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    IsProbabilityMeasure (cellLaw w) := by
  constructor
  simp only [cellLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw.nonneg j), hw.sum_eq_one]
  simp

theorem coe_cellProbW {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : IsWeight w) (j : Fin m × Fin m) :
    (cellProbW w j : ℝ) = w j := by
  have h1 : w j ≤ 1 := by
    rw [← hw.sum_eq_one]
    exact Finset.single_le_sum (f := w) (fun i _ => hw.nonneg i) (Finset.mem_univ j)
  unfold cellProbW
  rw [Set.projIcc_of_mem _ ⟨hw.nonneg j, h1⟩]

theorem cellLaw_singleton {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : IsWeight w) (j : Fin m × Fin m) :
    cellLaw w {j} = ENNReal.ofReal (cellProbW w j) := by
  rw [coe_cellProbW hw j]
  simp only [cellLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton j), smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- Consistency with the uniform case (`w ≡ m⁻²`): `cellLaw` is `cellUniform` of `Stratify`. -/
theorem cellLaw_const {m : ℕ} (hm : 0 < m) :
    cellLaw (fun _ : Fin m × Fin m => ((m : ℝ) ^ 2)⁻¹) = cellUniform m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : IsWeight (fun _ : Fin m × Fin m => ((m : ℝ) ^ 2)⁻¹) :=
    ⟨fun _ => by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp⟩
  refine Measure.ext_of_singleton fun j => ?_
  rw [cellLaw_singleton hw j, cellUniform_singleton hm j]
  rfl

theorem isProbabilityMeasure_stepMeasure {m : ℕ} {w : Fin m × Fin m → ℝ}
    (hw : IsWeight w) : IsProbabilityMeasure (stepMeasure m w) := by
  have := isProbabilityMeasure_cellLaw hw
  have : IsProbabilityMeasure (cellPairW m w) := by unfold cellPairW; infer_instance
  unfold stepMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_cellMap m).aemeasurable).2 this

/-! ### The density of `stepMeasure` -/

/-! ### Cell geometry and the density of `stepMeasure` -/

theorem measurableSet_cellSet (m : ℕ) (j : Fin m × Fin m) : MeasurableSet (cellSet m j) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem measurable_stepFun (m : ℕ) (w : Fin m × Fin m → ℝ) : Measurable (stepFun m w) := by
  unfold stepFun
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (measurableSet_cellSet m j)

theorem stepFun_nonneg {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : IsWeight w) (x : Pt) :
    0 ≤ stepFun m w x :=
  Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (hw.nonneg j)) x

theorem idx_eq_of_mem_Ico {m : ℕ} (hm : 0 < m) {a b : Fin m} {x : ℝ}
    (ha : x ∈ Ico ((a : ℕ) / (m : ℝ)) (((a : ℕ) + 1) / (m : ℝ)))
    (hb : x ∈ Ico ((b : ℕ) / (m : ℝ)) (((b : ℕ) + 1) / (m : ℝ))) : a = b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((a : ℕ) : ℝ) < (b : ℕ) + 1 :=
    (div_lt_div_iff_of_pos_right hm').1 (lt_of_le_of_lt ha.1 hb.2)
  have h2 : ((b : ℕ) : ℝ) < (a : ℕ) + 1 :=
    (div_lt_div_iff_of_pos_right hm').1 (lt_of_le_of_lt hb.1 ha.2)
  have h1' : (a : ℕ) < (b : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (b : ℕ) < (a : ℕ) + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

theorem exists_idx_of_mem_Ico {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ a : Fin m, x ∈ Ico ((a : ℕ) / (m : ℝ)) (((a : ℕ) + 1) / (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx1 : x * m < m := by nlinarith [hx.1, hx.2]
  have hfl : ⌊x * m⌋₊ < m := by
    rw [Nat.floor_lt (by nlinarith [hx.1])]; exact_mod_cast hx1
  refine ⟨⟨⌊x * m⌋₊, hfl⟩, ?_, ?_⟩
  · show ((⌊x * m⌋₊ : ℕ) : ℝ) / m ≤ x
    rw [div_le_iff₀ hm']; exact Nat.floor_le (by nlinarith [hx.1])
  · show x < (((⌊x * m⌋₊ : ℕ) : ℝ) + 1) / m
    rw [lt_div_iff₀ hm']; exact Nat.lt_floor_add_one _

theorem cellSet_disjoint {m : ℕ} (hm : 0 < m) {j k : Fin m × Fin m} {x : Pt}
    (hj : x ∈ cellSet m j) (hk : x ∈ cellSet m k) : j = k :=
  Prod.ext (idx_eq_of_mem_Ico hm hj.1 hk.1) (idx_eq_of_mem_Ico hm hj.2 hk.2)

theorem cellSet_subset {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) :
    cellSet m j ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ a : Fin m, Ico ((a : ℕ) / (m : ℝ)) (((a : ℕ) + 1) / (m : ℝ)) ⊆ Ico (0 : ℝ) 1 := by
    intro a x hx
    have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.2
    refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    rw [div_le_one hm']; exact ha
  exact Set.prod_mono (key _) (key _)

theorem iUnion_cellSet {m : ℕ} (hm : 0 < m) :
    (⋃ j, cellSet m j) = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset (cellSet_subset hm)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨a, ha⟩ := exists_idx_of_mem_Ico hm hx
  obtain ⟨b, hb⟩ := exists_idx_of_mem_Ico hm hy
  exact Set.mem_iUnion.2 ⟨(a, b), ha, hb⟩

theorem volume_cellSet {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) :
    (volume (cellSet m j)).toReal = 1 / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cellSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hm'.le),
    ENNReal.toReal_ofReal (by
      apply mul_nonneg <;> (rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hm'.le))]
  field_simp
  ring

theorem stepFun_eq_of_mem {m : ℕ} (hm : 0 < m) (w : Fin m × Fin m → ℝ) {j : Fin m × Fin m}
    {x : Pt} (hx : x ∈ cellSet m j) : stepFun m w x = (m : ℝ) ^ 2 * w j := by
  unfold stepFun
  rw [Finset.sum_eq_single j]
  · simp [hx]
  · intro k _ hkj
    have : x ∉ cellSet m k := fun h => hkj (cellSet_disjoint hm hx h).symm
    simp [this]
  · simp

theorem stepFun_eq_zero {m : ℕ} (w : Fin m × Fin m → ℝ) {x : Pt} (hx : ∀ j, x ∉ cellSet m j) :
    stepFun m w x = 0 := by
  unfold stepFun
  simp [hx]

/-- `g ∘ stepFun` is the sum of indicators (for `g 0 = 0`). -/
theorem comp_stepFun {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : 0 < m)
    (w : Fin m × Fin m → ℝ) (g : ℝ → β) (hg : g 0 = 0) (x : Pt) :
    g (stepFun m w x) = ∑ j, (cellSet m j).indicator (fun _ => g ((m : ℝ) ^ 2 * w j)) x := by
  by_cases h : ∃ j, x ∈ cellSet m j
  · obtain ⟨j, hj⟩ := h
    rw [stepFun_eq_of_mem hm w hj, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      have : x ∉ cellSet m k := fun h => hkj (cellSet_disjoint hm hj h).symm
      simp [this]
    · simp
  · push Not at h
    rw [stepFun_eq_zero w h, hg]
    simp [h]

theorem slice_map (m : ℕ) (hm : 0 < m) (j : Fin m × Fin m) :
    unitSquareMeasure.map (fun z : Pt => cellMap m (j, z)) =
      ((m : NNReal) ^ 2) • volume.restrict (cellSet m j) := by
  have hmeas : Measurable (fun z : Pt => cellMap m (j, z)) := by unfold cellMap; fun_prop
  have h1 : ((m : NNReal) ^ 2) • volume.restrict (cellSet m j) =
      ((m : NNReal) • volume.restrict (Ico (((j.1 : ℕ) : ℝ) / m) ((((j.1 : ℕ) : ℝ) + 1) / m))).prod
      ((m : NNReal) • volume.restrict (Ico (((j.2 : ℕ) : ℝ) / m) ((((j.2 : ℕ) : ℝ) + 1) / m))) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, cellSet, Measure.volume_eq_prod,
      Measure.prod_restrict, smul_smul, sq]
  rw [h1]
  symm
  refine Measure.prod_eq ?_
  intro s t hs ht
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hpre : (fun z : Pt => cellMap m (j, z)) ⁻¹' (s ×ˢ t) =
      {z : ℝ | ((((j.1:ℕ):ℝ)) + z) / m ∈ s} ×ˢ {z : ℝ | ((((j.2:ℕ):ℝ)) + z) / m ∈ t} := by
    ext z; simp [cellMap]
  rw [hpre]
  unfold unitSquareMeasure
  have hs' : MeasurableSet {z : ℝ | ((((j.1:ℕ):ℝ)) + z) / m ∈ s} := hs.preimage (by fun_prop)
  have ht' : MeasurableSet {z : ℝ | ((((j.2:ℕ):ℝ)) + z) / m ∈ t} := ht.preimage (by fun_prop)
  rw [Measure.prod_prod, restrict_Icc_apply _ hs', restrict_Icc_apply _ ht']
  have e : ∀ (a : ℕ) (u : Set ℝ), volume ({z : ℝ | ((a:ℝ) + z) / m ∈ u} ∩ Set.Ico 0 1) =
      (m : ℝ≥0∞) * volume (u ∩ Set.Ico ((a:ℝ)/m) (((a:ℝ)+1)/m)) := by
    intro a u
    rw [← vol_slice m hm a u]
    congr 1; ext z; simp [and_comm]
  rw [e, e]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply hs,
    Measure.restrict_apply ht]
  rfl

/-- **StratifyW, density.**  `stepMeasure m w = dens (stepFun m w)` (density `m² wⱼ` on `Qⱼ`). -/
theorem stepMeasure_eq_dens {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    stepMeasure m w = dens (stepFun m w) := by
  refine Measure.ext fun A hA => ?_
  have hmeas : Measurable (cellMap m) := measurable_cellMap m
  -- left side
  have hL : stepMeasure m w A = ∑ j, ENNReal.ofReal (w j) *
      (((m : NNReal) ^ 2) • volume.restrict (cellSet m j)) A := by
    unfold stepMeasure cellPairW
    rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA)]
    unfold cellLaw
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, ← slice_map m hm j,
      Measure.map_apply (by unfold cellMap; fun_prop) hA]
    rfl
  -- right side
  have hR : dens (stepFun m w) A = ∑ j, ENNReal.ofReal (w j) *
      (((m : NNReal) ^ 2) • volume.restrict (cellSet m j)) A := by
    unfold dens
    rw [withDensity_apply _ hA]
    simp_rw [comp_stepFun hm w ENNReal.ofReal (by simp)]
    rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (measurableSet_cellSet m j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_const (measurableSet_cellSet m j), Measure.restrict_apply
      (measurableSet_cellSet m j), Measure.restrict_apply
      ((measurableSet_cellSet m j).inter hA)]
    have hsub : cellSet m j ∩ A ∩ unitSquare = cellSet m j ∩ A := by
      refine Set.inter_eq_left.2 (Set.inter_subset_left.trans ?_)
      refine (cellSet_subset hm j).trans ?_
      exact Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
    rw [hsub, ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply hA,
      inter_comm A]
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp only [ENNReal.coe_pow, ENNReal.coe_natCast]
    ring
  rw [hL, hR]

/-- (Proved from `stepMeasure_eq_dens`.) -/
theorem isDens_stepFun {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    IsDens (stepFun m w) := by
  have hp : IsProbabilityMeasure (dens (stepFun m w)) := by
    rw [← stepMeasure_eq_dens hm hw]; exact isProbabilityMeasure_stepMeasure hw
  have hlin : ∫⁻ x in unitSquare, ENNReal.ofReal (stepFun m w x) = 1 := by
    have := hp.measure_univ
    unfold dens at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hint : IntegrableOn (stepFun m w) unitSquare := by
    refine ⟨(measurable_stepFun m w).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (stepFun_nonneg hw))]
    rw [hlin]; exact ENNReal.one_lt_top
  refine ⟨measurable_stepFun m w, stepFun_nonneg hw, hint, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (stepFun_nonneg hw))
  rw [hlin] at this
  exact (ENNReal.ofReal_eq_one.1 this)

/-- `∫_S √(stepFun m w) = (1/m) ∑ⱼ √wⱼ`  (`= S_m` of the doc). -/
theorem sqrtInt_stepFun {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    sqrtInt (stepFun m w) = (1 / (m : ℝ)) * ∑ j, Real.sqrt (w j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold sqrtInt
  haveI : IsFiniteMeasure (volume.restrict unitSquare) := by
    rw [← unitSquareMeasure_eq_restrict]; infer_instance
  have hS : volume.restrict unitSquare = volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    unfold unitSquare
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  simp_rw [comp_stepFun hm w Real.sqrt (by simp)]
  rw [integral_finsetSum]
  · have : ∀ j : Fin m × Fin m, ∫ x in unitSquare,
        (cellSet m j).indicator (fun _ => Real.sqrt ((m : ℝ) ^ 2 * w j)) x =
        (1 / (m : ℝ) ^ 2) * Real.sqrt ((m : ℝ) ^ 2 * w j) := by
      intro j
      rw [integral_indicator_const _ (measurableSet_cellSet m j), hS]
      simp only [Measure.real, Measure.restrict_apply (measurableSet_cellSet m j), smul_eq_mul]
      rw [Set.inter_eq_left.2 (cellSet_subset hm j), volume_cellSet hm]
    simp_rw [this]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm'.le]
    field_simp
  · intro j _
    exact (integrable_const _).indicator (measurableSet_cellSet m j)

/-- Grid cell masses of a density form a weight vector (cells partition `[0,1)²`, a.e. `S`). -/
theorem isWeight_cellWeight {m : ℕ} (hm : 0 < m) {f : Pt → ℝ} (hf : IsDens f) :
    IsWeight (cellWeight m f) := by
  have hQ : volume.restrict unitSquare = volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    unfold unitSquare
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  have hint : IntegrableOn f (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    have := hf.integrableOn
    unfold IntegrableOn at this ⊢
    rwa [hQ] at this
  refine ⟨fun j => setIntegral_nonneg (measurableSet_cellSet m j) fun x _ => hf.nonneg x, ?_⟩
  unfold cellWeight
  rw [← integral_biUnion_finset Finset.univ (fun j _ => measurableSet_cellSet m j)
    (fun j _ k _ hjk => Set.disjoint_left.2 fun x hj hk => hjk (cellSet_disjoint hm hj hk))
    (fun j _ => hint.mono_set ((cellSet_subset hm j)))]
  have hU : (⋃ j ∈ (Finset.univ : Finset (Fin m × Fin m)), cellSet m j) =
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    rw [← iUnion_cellSet hm]; simp
  rw [hU, ← hQ]
  exact hf.integral_eq_one

theorem isDens_stepDens {m : ℕ} (hm : 0 < m) {f : Pt → ℝ} (hf : IsDens f) :
    IsDens (stepDens m f) :=
  isDens_stepFun hm (isWeight_cellWeight hm hf)

end

end Dens

end BHHLean
