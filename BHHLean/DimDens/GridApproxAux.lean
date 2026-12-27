import BHHLean.DimDens.StratifyW

/-!
# Helpers for `DimDens.GridApprox` (D-grid_d)

Fork of the helper block of `Dens.GridApprox`: half-open cube `gridUD`, cell integrals,
`L¹` contraction of cell averaging, oscillation estimate.
-/

open MeasureTheory Filter Topology Set

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

theorem rpow_le_one_add {x α : ℝ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    x ^ α ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hα0
    linarith
  · have : x ^ α ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hα1
    rw [Real.rpow_one] at this
    linarith

/-- The half-open cube `[0,1)^d`. -/
def gridUD (d : ℕ) : Set (Dim.Pt d) := Set.univ.pi fun _ : Fin d => Ico (0 : ℝ) 1

theorem measurableSet_gridUD : MeasurableSet (gridUD d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem gridUD_subset : gridUD d ⊆ Dim.unitCube d :=
  fun _ hx i hi => Ico_subset_Icc_self (hx i hi)

theorem volume_unitCube' : volume (Dim.unitCube d) = 1 := by
  have h := (Dim.cubeMeasure_eq_restrict d) ▸ (measure_univ : Dim.cubeMeasure d Set.univ = 1)
  simpa using h

theorem gridUD_ae_eq : gridUD d =ᵐ[volume] Dim.unitCube d := by
  unfold gridUD Dim.unitCube
  have := Measure.pi_Ico_ae_eq_pi_Icc (μ := fun _ : Fin d => (volume : Measure ℝ)) (s := Set.univ)
    (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ))
  rwa [← volume_pi] at this

theorem restrict_unitCube_eq_gridUD :
    (volume : Measure (Dim.Pt d)).restrict (Dim.unitCube d) = volume.restrict (gridUD d) :=
  (Measure.restrict_congr_set gridUD_ae_eq).symm

theorem setIntegral_unitCube_eq_gridUD (F : Dim.Pt d → ℝ) :
    ∫ x in Dim.unitCube d, F x = ∫ x in gridUD d, F x := by
  rw [restrict_unitCube_eq_gridUD]

theorem volume_gridUD : volume (gridUD d) = 1 := by
  rw [measure_congr gridUD_ae_eq, volume_unitCube']

theorem volume_cellSetD_lt_top {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    volume (cellSetD d m j) < ⊤ :=
  lt_of_le_of_lt (measure_mono (cellSetD_subset hm j)) (by rw [volume_unitCube']; exact ENNReal.one_lt_top)

theorem volume_real_cellSetD {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    volume.real (cellSetD d m j) = 1 / (m : ℝ) ^ d := volume_cellSetD hm j

theorem cellSetD_subset_gridUD {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) :
    cellSetD d m j ⊆ gridUD d := by
  rw [gridUD, ← iUnion_cellSetD hm]; exact subset_iUnion (fun j => cellSetD d m j) j

theorem gridCellD_disjoint {m : ℕ} (hm : 0 < m) {i j : Fin d → Fin m} (hij : i ≠ j) :
    Disjoint (cellSetD d m i) (cellSetD d m j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij (cellSetD_disjoint hm hxi hxj)

theorem integrable_stepFunD {m : ℕ} (hm : 0 < m) (w : (Fin d → Fin m) → ℝ) :
    Integrable (stepFunD d m w) := by
  unfold stepFunD
  refine integrable_finsetSum _ fun j _ => ?_
  rw [integrable_indicator_iff (measurableSet_cellSetD m j)]
  exact integrableOn_const (volume_cellSetD_lt_top hm j).ne

theorem integral_gridUD_eq_sum {m : ℕ} (hm : 0 < m) {F : Dim.Pt d → ℝ}
    (hF : IntegrableOn F (gridUD d)) :
    ∫ x in gridUD d, F x = ∑ j, ∫ x in cellSetD d m j, F x := by
  have := integral_biUnion_finset (μ := volume) (f := F) Finset.univ
    (fun j _ => measurableSet_cellSetD m j)
    (fun i _ j _ hij => gridCellD_disjoint hm hij)
    (fun j _ => hF.mono_set (cellSetD_subset_gridUD hm j))
  have e : (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin m)), cellSetD d m j) = gridUD d := by
    rw [gridUD, ← iUnion_cellSetD hm]; simp
  rw [e] at this
  exact this

/-- Averaging is an `L¹` contraction. -/
theorem integral_abs_stepDensD_sub_le {m : ℕ} (hm : 0 < m) {f g : Dim.Pt d → ℝ}
    (hf : IntegrableOn f (gridUD d)) (hg : IntegrableOn g (gridUD d)) :
    ∫ x in gridUD d, |stepDensD d m g x - stepDensD d m f x| ≤ ∫ x in gridUD d, |g x - f x| := by
  have hI : IntegrableOn (fun x => |stepDensD d m g x - stepDensD d m f x|) (gridUD d) :=
    (((integrable_stepFunD hm _).sub (integrable_stepFunD hm _)).abs).integrableOn
  have hJ : IntegrableOn (fun x => |g x - f x|) (gridUD d) := (hg.sub hf).abs
  rw [integral_gridUD_eq_sum hm hI, integral_gridUD_eq_sum hm hJ]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcf : IntegrableOn f (cellSetD d m j) := hf.mono_set (cellSetD_subset_gridUD hm j)
  have hcg : IntegrableOn g (cellSetD d m j) := hg.mono_set (cellSetD_subset_gridUD hm j)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∫ x in cellSetD d m j, |stepDensD d m g x - stepDensD d m f x| =
      |cellWeightD d m g j - cellWeightD d m f j| := by
    have : ∫ x in cellSetD d m j, |stepDensD d m g x - stepDensD d m f x| =
        ∫ x in cellSetD d m j, (m : ℝ) ^ d * |cellWeightD d m g j - cellWeightD d m f j| := by
      refine setIntegral_congr_fun (measurableSet_cellSetD m j) fun x hx => ?_
      show |stepFunD d m (cellWeightD d m g) x - stepFunD d m (cellWeightD d m f) x| = _
      rw [stepFunD_eq_of_mem hm _ hx, stepFunD_eq_of_mem hm _ hx, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity)]
    rw [this, setIntegral_const, smul_eq_mul, volume_real_cellSetD hm]
    field_simp
  rw [e]
  unfold cellWeightD
  rw [← integral_sub hcg hcf]
  exact abs_integral_le_integral_abs

/-- If `g` oscillates by at most `ε` on each cell, the grid average is within `ε` of `g`. -/
theorem abs_sub_stepDensD_le {m : ℕ} (hm : 0 < m) {g : Dim.Pt d → ℝ} (hg : Integrable g) {ε : ℝ}
    (hε : ∀ j, ∀ x ∈ cellSetD d m j, ∀ y ∈ cellSetD d m j, |g y - g x| ≤ ε) {x : Dim.Pt d}
    (hx : x ∈ gridUD d) : |g x - stepDensD d m g x| ≤ ε := by
  have hx' : x ∈ ⋃ j, cellSetD d m j := by rw [iUnion_cellSetD hm]; exact hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcg : IntegrableOn g (cellSetD d m j) := hg.integrableOn
  have hfin : volume (cellSetD d m j) ≠ ⊤ := (volume_cellSetD_lt_top hm j).ne
  have h1 : cellWeightD d m g j - volume.real (cellSetD d m j) * g x =
      ∫ y in cellSetD d m j, (g y - g x) := by
    rw [integral_sub hcg (integrableOn_const hfin), setIntegral_const, smul_eq_mul]; rfl
  have h2 : ‖∫ y in cellSetD d m j, (g y - g x)‖ ≤ ε * volume.real (cellSetD d m j) :=
    norm_setIntegral_le_of_norm_le_const (volume_cellSetD_lt_top hm j)
      (fun y hy => by simpa [Real.norm_eq_abs] using hε j x hj y hy)
  rw [← h1, Real.norm_eq_abs, volume_real_cellSetD hm] at h2
  have h3 : g x - stepDensD d m g x =
      -((m : ℝ) ^ d) * (cellWeightD d m g j - 1 / (m : ℝ) ^ d * g x) := by
    show g x - stepFunD d m (cellWeightD d m g) x = _
    rw [stepFunD_eq_of_mem hm _ hj]
    field_simp
    ring
  rw [h3, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc (m : ℝ) ^ d * |cellWeightD d m g j - 1 / (m : ℝ) ^ d * g x|
      ≤ (m : ℝ) ^ d * (ε * (1 / (m : ℝ) ^ d)) := by gcongr
    _ = ε := by field_simp

/-- Points of one cell are `1/m`-close (sup metric). -/
theorem dist_lt_of_mem_cellSetD {m : ℕ} (hm : 0 < m) {j : Fin d → Fin m} {x y : Dim.Pt d}
    (hx : x ∈ cellSetD d m j) (hy : y ∈ cellSetD d m j) : dist x y < 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ k : ℕ, ((k : ℝ) + 1) / m = (k : ℝ) / m + 1 / m := fun k => by ring
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  have a1 := hx i (mem_univ i)
  have a2 := hy i (mem_univ i)
  rw [Real.dist_eq, abs_sub_lt_iff]
  have := a1.1; have := a1.2; have := a2.1; have := a2.2
  rw [e] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem integral_abs_sub_stepDensD_le {m : ℕ} (hm : 0 < m) {g : Dim.Pt d → ℝ}
    (hg : Integrable g) {ε : ℝ}
    (hε : ∀ j, ∀ x ∈ cellSetD d m j, ∀ y ∈ cellSetD d m j, |g y - g x| ≤ ε) :
    ∫ x in gridUD d, |g x - stepDensD d m g x| ≤ ε := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := gridUD d) (C := ε)
    (f := fun x => |g x - stepDensD d m g x|) (by rw [volume_gridUD]; exact ENNReal.one_lt_top)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_sub_stepDensD_le hm hg hε hx)
  rw [Real.norm_eq_abs, Measure.real, volume_gridUD] at h
  simp only [ENNReal.toReal_one, mul_one] at h
  exact (le_abs_self _).trans h

end

end DimDens

end BHHLean
