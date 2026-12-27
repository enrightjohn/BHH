import BHHLean.DimDens.Defs
import BHHLean.Dim.Stratify

/-!
# Weighted cell coupling and step densities in dimension `d` (X1 §2.3, §3 `StratifyW`)

Fork of `Dens.StratifyW` with cell indices `j : Fin d → Fin m` (`m^d` cells) and density `m^d w_j`:
* `IsWeightD d m w`: a probability vector on the `m^d` cells;
* `cellLawD`, `cellPairWD = cellLawD ⊗ cubeMeasure`, `stepMeasureD = (cellPairWD).map Dim.cellMap`;
* `cellSetD`: half-open cell `∏ᵢ [jᵢ/m, (jᵢ+1)/m)` (`Ico`, so cells partition `[0,1)^d`; boundaries
  are null, X1 §4);
* `stepFunD m w = m^d w_j` on cell `j`; `cellWeightD m f j = ∫_{cell j} f`; `stepDensD m f` the
  grid average of `f`.
Key facts: `stepMeasureD m w = densD (stepFunD m w)` (density), and the exponent bookkeeping
`powInt d (stepFunD m w) = (1/m) ∑ⱼ wⱼ^α` (`m^(-d) (m^d wⱼ)^α = m^(-1) wⱼ^α`, `d α = d - 1`).
All statements carry `1 ≤ d` and `0 < m`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- A weight vector on the `m^d` grid cells (a probability vector). -/
structure IsWeightD (d m : ℕ) (w : (Fin d → Fin m) → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  sum_eq_one : ∑ j, w j = 1

/-- The probability law on the cell indices with weights `w`. -/
def cellLawD (d m : ℕ) (w : (Fin d → Fin m) → ℝ) : Measure (Fin d → Fin m) :=
  ∑ j, ENNReal.ofReal (w j) • Measure.dirac j

/-- Law of `(J, Z)`: cell index `∼ w`, independent uniform point of the cube. -/
def cellPairWD (d m : ℕ) (w : (Fin d → Fin m) → ℝ) : Measure ((Fin d → Fin m) × Dim.Pt d) :=
  (cellLawD d m w).prod (Dim.cubeMeasure d)

/-- `ν = stepMeasureD d m w`: the point `(J + Z)/m` with `J ∼ w`, `Z` uniform. -/
def stepMeasureD (d m : ℕ) (w : (Fin d → Fin m) → ℝ) : Measure (Dim.Pt d) :=
  (cellPairWD d m w).map (Dim.cellMap d m)

/-- `wⱼ` as an element of `unitInterval` (clamped; no hypothesis needed to form it). -/
def cellProbWD {m : ℕ} (w : (Fin d → Fin m) → ℝ) (j : Fin d → Fin m) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (w j)

/-- The half-open grid cell `∏ᵢ [jᵢ/m, (jᵢ+1)/m)`. -/
def cellSetD (d m : ℕ) (j : Fin d → Fin m) : Set (Dim.Pt d) :=
  Set.univ.pi fun i => Ico (((j i : ℕ) : ℝ) / m) ((((j i : ℕ) : ℝ) + 1) / m)

/-- The step density `m^d wⱼ` on cell `j` (and `0` elsewhere). -/
def stepFunD (d m : ℕ) (w : (Fin d → Fin m) → ℝ) : Dim.Pt d → ℝ :=
  fun x => ∑ j, (cellSetD d m j).indicator (fun _ => (m : ℝ) ^ d * w j) x

/-- Cell masses `∫_{cell j} f`. -/
def cellWeightD (d m : ℕ) (f : Dim.Pt d → ℝ) (j : Fin d → Fin m) : ℝ := ∫ y in cellSetD d m j, f y

/-- Grid average of `f` on the `m^d` grid. -/
def stepDensD (d m : ℕ) (f : Dim.Pt d → ℝ) : Dim.Pt d → ℝ := stepFunD d m (cellWeightD d m f)

/-! ### Law of the cell index -/

theorem isProbabilityMeasure_cellLawD {m : ℕ} {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) :
    IsProbabilityMeasure (cellLawD d m w) := by
  constructor
  simp only [cellLawD, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw.nonneg j), hw.sum_eq_one]
  simp

theorem coe_cellProbWD {m : ℕ} {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w)
    (j : Fin d → Fin m) : (cellProbWD w j : ℝ) = w j := by
  have h1 : w j ≤ 1 := by
    rw [← hw.sum_eq_one]
    exact Finset.single_le_sum (f := w) (fun i _ => hw.nonneg i) (Finset.mem_univ j)
  unfold cellProbWD
  rw [Set.projIcc_of_mem _ ⟨hw.nonneg j, h1⟩]

theorem cellLawD_singleton {m : ℕ} {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w)
    (j : Fin d → Fin m) : cellLawD d m w {j} = ENNReal.ofReal (cellProbWD w j) := by
  rw [coe_cellProbWD hw j]
  simp only [cellLawD, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton j), smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- Consistency with the uniform case (`w ≡ m^(-d)`): `cellLawD` is `Dim.cellUniform`. -/
theorem cellLawD_const {m : ℕ} (hm : 0 < m) :
    cellLawD d m (fun _ : Fin d → Fin m => ((m : ℝ) ^ d)⁻¹) = Dim.cellUniform d m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : IsWeightD d m (fun _ : Fin d → Fin m => ((m : ℝ) ^ d)⁻¹) :=
    ⟨fun _ => by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp⟩
  refine Measure.ext_of_singleton fun j => ?_
  rw [cellLawD_singleton hw j, Dim.cellUniform_singleton hm j]
  rfl

theorem isProbabilityMeasure_stepMeasureD {m : ℕ} {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) : IsProbabilityMeasure (stepMeasureD d m w) := by
  have := isProbabilityMeasure_cellLawD hw
  have : IsProbabilityMeasure (cellPairWD d m w) := by unfold cellPairWD; infer_instance
  unfold stepMeasureD
  exact (Measure.isProbabilityMeasure_map_iff (Dim.measurable_cellMap d m).aemeasurable).2 this

/-! ### Cell geometry -/

theorem measurableSet_cellSetD (m : ℕ) (j : Fin d → Fin m) : MeasurableSet (cellSetD d m j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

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

/-- Distinct cells are disjoint. -/
theorem cellSetD_disjoint {m : ℕ} (hm : 0 < m) {j k : Fin d → Fin m} {x : Dim.Pt d}
    (hj : x ∈ cellSetD d m j) (hk : x ∈ cellSetD d m k) : j = k := by
  funext i
  exact idx_eq_of_mem_Ico hm (hj i (mem_univ i)) (hk i (mem_univ i))

theorem cellSetD_subset_Ico {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    cellSetD d m j ⊆ Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro x hx i _
  have ha : (((j i : ℕ) : ℝ)) + 1 ≤ m := by exact_mod_cast (j i).2
  have hxi := hx i (mem_univ i)
  exact ⟨le_trans (by positivity) hxi.1, lt_of_lt_of_le hxi.2 ((div_le_one hm').2 ha)⟩

/-- The cells partition the half-open cube `[0,1)^d`. -/
theorem iUnion_cellSetD {m : ℕ} (hm : 0 < m) :
    (⋃ j, cellSetD d m j) = Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j => cellSetD_subset_Ico hm j) ?_
  intro x hx
  choose a ha using fun i => exists_idx_of_mem_Ico hm (hx i (mem_univ i))
  exact Set.mem_iUnion.2 ⟨a, fun i _ => ha i⟩

theorem cellSetD_subset {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    cellSetD d m j ⊆ Dim.unitCube d := fun x hx i hi =>
  Ico_subset_Icc_self (cellSetD_subset_Ico hm j hx i hi)

theorem volume_cellSetD {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    (volume (cellSetD d m j)).toReal = 1 / (m : ℝ) ^ d := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cellSetD
  rw [volume_pi_pi]
  simp only [Real.volume_Ico]
  have : ∀ i : Fin d, ((((j i : ℕ) : ℝ) + 1) / m - ((j i : ℕ) : ℝ) / m) = 1 / m := fun i => by
    field_simp; ring
  simp only [this]
  rw [ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal, hm'.le]

theorem stepFunD_eq_of_mem {m : ℕ} (hm : 0 < m) (w : (Fin d → Fin m) → ℝ) {j : Fin d → Fin m}
    {x : Dim.Pt d} (hx : x ∈ cellSetD d m j) : stepFunD d m w x = (m : ℝ) ^ d * w j := by
  unfold stepFunD
  rw [Finset.sum_eq_single j]
  · simp [hx]
  · intro k _ hkj
    have : x ∉ cellSetD d m k := fun h => hkj (cellSetD_disjoint hm hx h).symm
    simp [this]
  · simp

theorem measurable_stepFunD (m : ℕ) (w : (Fin d → Fin m) → ℝ) : Measurable (stepFunD d m w) := by
  unfold stepFunD
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_const.indicator (measurableSet_cellSetD m j))

theorem slice1 {m : ℕ} (hm : 0 < m) (a : ℕ) :
    (volume.restrict (Icc (0:ℝ) 1)).map (fun z : ℝ => ((a : ℝ) + z) / m) =
      (m : ℝ≥0) • volume.restrict (Ico ((a : ℝ) / m) (((a : ℝ) + 1) / m)) := by
  refine Measure.ext fun s hs => ?_
  have hmeas : Measurable (fun z : ℝ => ((a : ℝ) + z) / m) := by fun_prop
  rw [Measure.map_apply hmeas hs, restrict_Icc_apply _ (hs.preimage hmeas)]
  have := vol_slice m hm a s
  rw [show (fun z : ℝ => ((a : ℝ) + z) / m) ⁻¹' s ∩ Set.Ico 0 1 =
    {z : ℝ | z ∈ Set.Ico (0:ℝ) 1 ∧ ((a:ℝ) + z) / m ∈ s} by ext z; simp [and_comm], this]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply hs,
    ENNReal.coe_natCast]

theorem slice_mapD {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    (Dim.cubeMeasure d).map (fun z : Dim.Pt d => Dim.cellMap d m (j, z)) =
      ((m : ℝ≥0) ^ d) • volume.restrict (cellSetD d m j) := by
  have hmeas : Measurable (fun z : Dim.Pt d => Dim.cellMap d m (j, z)) := by
    unfold Dim.cellMap; fun_prop
  let ν : Fin d → Measure ℝ := fun i =>
    (m : ℝ≥0) • volume.restrict (Ico (((j i : ℕ) : ℝ) / m) ((((j i : ℕ) : ℝ) + 1) / m))
  have : ∀ i, SigmaFinite (ν i) := fun i => by
    have : IsFiniteMeasure (volume.restrict (Ico (((j i : ℕ) : ℝ) / m) ((((j i : ℕ) : ℝ) + 1) / m))) := by
      rw [isFiniteMeasure_restrict]; simp
    infer_instance
  have h1 : Measure.pi ν = (Dim.cubeMeasure d).map (fun z : Dim.Pt d => Dim.cellMap d m (j, z)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : Dim.Pt d => Dim.cellMap d m (j, z)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i => {z : ℝ | ((((j i : ℕ) : ℝ)) + z) / m ∈ s i}) := by
      ext z; simp [Dim.cellMap]
    rw [hpre]
    unfold Dim.cubeMeasure
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrArg (fun μ => μ (s i)) (slice1 hm (j i : ℕ))
    rw [Measure.map_apply (by fun_prop : Measurable (fun z : ℝ => (((j i : ℕ) : ℝ) + z) / m)) (hs i)] at this
    exact this
  have h2 : Measure.pi ν = ((m : ℝ≥0) ^ d) • volume.restrict (cellSetD d m j) := by
    refine Measure.pi_eq fun s hs => ?_
    unfold cellSetD
    simp only [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    rw [← Set.pi_inter_distrib, volume_pi_pi]
    simp only [ν, smul_apply, Measure.restrict_apply (hs _)]
    simp only [ENNReal.smul_def, smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    simp
  rw [← h1, h2]

/-- `g ∘ stepFunD` is the sum of indicators (for `g 0 = 0`). -/
theorem comp_stepFunD {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : 0 < m)
    (w : (Fin d → Fin m) → ℝ) (g : ℝ → β) (hg : g 0 = 0) (x : Dim.Pt d) :
    g (stepFunD d m w x) = ∑ j, (cellSetD d m j).indicator (fun _ => g ((m : ℝ) ^ d * w j)) x := by
  by_cases h : ∃ j, x ∈ cellSetD d m j
  · obtain ⟨j, hj⟩ := h
    rw [stepFunD_eq_of_mem hm w hj, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      have : x ∉ cellSetD d m k := fun h => hkj (cellSetD_disjoint hm hj h).symm
      simp [this]
    · simp
  · push Not at h
    have : stepFunD d m w x = 0 := by unfold stepFunD; simp [h]
    rw [this, hg]
    simp [h]

theorem stepFunD_nonneg {m : ℕ} {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) (x : Dim.Pt d) :
    0 ≤ stepFunD d m w x := by
  unfold stepFunD
  exact Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (hw.nonneg j)) _

/-! ### The density of `stepMeasureD` -/

/-- **StratifyW, density.**  `stepMeasureD d m w = densD d (stepFunD d m w)` (density `m^d wⱼ` on cell `j`).
Proof: slice map `cellMap_map`-style per cell, `Dim.cellMap_map` for the coordinatewise `key1D`. -/
theorem stepMeasureD_eq_densD (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) : stepMeasureD d m w = densD d (stepFunD d m w) := by
  refine Measure.ext fun A hA => ?_
  have hmeas : Measurable (Dim.cellMap d m) := Dim.measurable_cellMap d m
  have hL : stepMeasureD d m w A = ∑ j, ENNReal.ofReal (w j) *
      (((m : ℝ≥0) ^ d) • volume.restrict (cellSetD d m j)) A := by
    unfold stepMeasureD cellPairWD
    rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA)]
    unfold cellLawD
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, ← slice_mapD hm,
      Measure.map_apply (by unfold Dim.cellMap; fun_prop) hA]
    rfl
  have hR : densD d (stepFunD d m w) A = ∑ j, ENNReal.ofReal (w j) *
      (((m : ℝ≥0) ^ d) • volume.restrict (cellSetD d m j)) A := by
    unfold densD
    rw [withDensity_apply _ hA]
    simp_rw [comp_stepFunD hm w ENNReal.ofReal (by simp)]
    rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (measurableSet_cellSetD m j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_const (measurableSet_cellSetD m j), Measure.restrict_apply
      (measurableSet_cellSetD m j), Measure.restrict_apply
      ((measurableSet_cellSetD m j).inter hA)]
    have hsub : cellSetD d m j ∩ A ∩ Dim.unitCube d = cellSetD d m j ∩ A :=
      Set.inter_eq_left.2 (Set.inter_subset_left.trans (cellSetD_subset hm j))
    rw [hsub, ENNReal.ofReal_mul (by positivity)]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply hA,
      inter_comm A]
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp only [ENNReal.coe_pow, ENNReal.coe_natCast]
    ring
  rw [hL, hR]

theorem isDensD_stepFunD (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) : IsDensD d (stepFunD d m w) := by
  have hp : IsProbabilityMeasure (densD d (stepFunD d m w)) := by
    rw [← stepMeasureD_eq_densD hd hm hw]; exact isProbabilityMeasure_stepMeasureD hw
  have hlin : ∫⁻ x in Dim.unitCube d, ENNReal.ofReal (stepFunD d m w x) = 1 := by
    have := hp.measure_univ
    unfold densD at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hint : IntegrableOn (stepFunD d m w) (Dim.unitCube d) := by
    refine ⟨(measurable_stepFunD m w).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (stepFunD_nonneg hw))]
    rw [hlin]; exact ENNReal.one_lt_top
  refine ⟨measurable_stepFunD m w, stepFunD_nonneg hw, hint, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (stepFunD_nonneg hw))
  rw [hlin] at this
  exact (ENNReal.ofReal_eq_one.1 this)

/-- **Exponent bookkeeping.**  `∫_Q f_m^α = (1/m) ∑ⱼ wⱼ^α` (`m^(-d) (m^d wⱼ)^α = m^(-1) wⱼ^α`,
`d α = d - 1`; note `0^α = 0` for `d ≥ 2`; for `d = 1`, `α = 0` and both sides are `1`). -/
theorem powInt_stepFunD (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) :
    powInt d (stepFunD d m w) = (1 / (m : ℝ)) * ∑ j, w j ^ Dim.alpha d := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold powInt
  have hα : 0 ≤ Dim.alpha d := by
    unfold Dim.alpha
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)
  have hcard : (Finset.univ : Finset (Fin d → Fin m)).card = m ^ d := by
    simp [Fintype.card_pi]
  rcases Nat.eq_or_lt_of_le hd with h1 | h2
  · -- d = 1: α = 0
    subst h1
    have hα0 : Dim.alpha 1 = 0 := by simp [Dim.alpha]
    simp only [hα0, Real.rpow_zero, Finset.sum_const, hcard, nsmul_eq_mul]
    simp [volume_real_unitCube]
    field_simp
  · have hα' : Dim.alpha d ≠ 0 := by
      have := Dim.alpha_pos (d := d) h2
      exact this.ne'
    simp_rw [comp_stepFunD hm w (fun y => y ^ Dim.alpha d) (Real.zero_rpow hα')]
    rw [integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator_const _ (measurableSet_cellSetD m j)]
      have hv : (volume.restrict (Dim.unitCube d)).real (cellSetD d m j) = 1 / (m : ℝ) ^ d := by
        rw [Measure.real, Measure.restrict_apply (measurableSet_cellSetD m j),
          Set.inter_eq_left.2 (cellSetD_subset hm j)]
        exact volume_cellSetD hm j
      rw [hv, smul_eq_mul, Real.mul_rpow (by positivity) (hw.nonneg j)]
      have hp : ((m : ℝ) ^ d) ^ Dim.alpha d = (m : ℝ) ^ (d - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm'.le]
        have : (d : ℝ) * Dim.alpha d = (d : ℝ) - 1 := by
          unfold Dim.alpha
          have : (d : ℝ) ≠ 0 := by positivity
          field_simp
        rw [this, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hd, Real.rpow_natCast]
      rw [hp]
      have : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * m := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [this]
      field_simp
    · intro j _
      have : IsFiniteMeasure (volume.restrict (Dim.unitCube d)) := by
        rw [← Dim.cubeMeasure_eq_restrict]; infer_instance
      exact (integrable_const _).indicator (measurableSet_cellSetD m j)

theorem isWeightD_cellWeight (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {f : Dim.Pt d → ℝ}
    (hf : IsDensD d f) : IsWeightD d m (cellWeightD d m f) := by
  have hQ : volume.restrict (Dim.unitCube d) =
      volume.restrict (Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) := by
    unfold Dim.unitCube
    have e1 : (volume : Measure (Dim.Pt d)).restrict (Set.univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) =
        Measure.pi fun _ : Fin d => volume.restrict (Icc (0 : ℝ) 1) := Measure.restrict_pi_pi _ _
    have e2 : (volume : Measure (Dim.Pt d)).restrict (Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) =
        Measure.pi fun _ : Fin d => volume.restrict (Ico (0 : ℝ) 1) := Measure.restrict_pi_pi _ _
    rw [e1, e2]
    congr 1
    funext i
    exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  have hint : IntegrableOn f (Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1) := by
    have := hf.integrableOn
    unfold IntegrableOn at this ⊢
    rwa [hQ] at this
  refine ⟨fun j => setIntegral_nonneg (measurableSet_cellSetD m j) fun x _ => hf.nonneg x, ?_⟩
  unfold cellWeightD
  rw [← integral_biUnion_finset Finset.univ (fun j _ => measurableSet_cellSetD m j)
    (fun j _ k _ hjk => Set.disjoint_left.2 fun x hj hk => hjk (cellSetD_disjoint hm hj hk))
    (fun j _ => hint.mono_set (cellSetD_subset_Ico hm j))]
  have hU : (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin m)), cellSetD d m j) =
      Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1 := by
    rw [← iUnion_cellSetD hm]; simp
  rw [hU, ← hQ]
  exact hf.integral_eq_one

theorem isDensD_stepDensD (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {f : Dim.Pt d → ℝ}
    (hf : IsDensD d f) : IsDensD d (stepDensD d m f) :=
  isDensD_stepFunD hd hm (isWeightD_cellWeight hd hm hf)

end

end DimDens

end BHHLean
