import BHHLean.Dim.Growth
import BHHLean.Dens.Defs

/-!
# Track X (BHH for densities in dimension `d ≥ 2`): definitions (X1 §0, §3 `Defs`)

Everything lives in `BHHLean.DimDens`.  Fork of `BHHLean.Dens.Defs` to the cube `[0,1]^d`.
Names of `BHHLean.Dim` are always written with the prefix `Dim.` (the root `BHHLean` also has
`Pt`, `euclidTourLength`, … for `d = 2`, so `open Dim` would be ambiguous).

* `lawTourD μ n = E_{μ^n} L`  (for `μ = cubeMeasure d` this is `Dim.expectedTourLength d n`);
* `densD d f = (volume|_Q).withDensity (ofReal ∘ f)`, `Q = [0,1]^d`; `IsDensD d f`;
* `tvDensD d f g = ½ ∫_Q |f - g|`;  `powInt d f = ∫_Q f^α`, `α = (d-1)/d` (`Dim.alpha`);
* `BetaLim d β`: `a(n)/n^α → β`, the form in which the BHH constant enters (`hbeta` of X1 §0);
* `Dens.LimsupLE`, `Dens.LiminfGE`, `Dens.tendsto_of_limsupLE_of_liminfGE` are reused unchanged.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- `lawTourD μ n = E_{μ^n} L_n`: expected optimal tour length of `n` iid points of law `μ`. -/
def lawTourD (μ : Measure (Dim.Pt d)) (n : ℕ) : ℝ :=
  ∫ x, Dim.euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)

/-- The probability law on `[0,1]^d` with density `f` (w.r.t. Lebesgue measure on the cube). -/
def densD (d : ℕ) (f : Dim.Pt d → ℝ) : Measure (Dim.Pt d) :=
  (volume.restrict (Dim.unitCube d)).withDensity (fun x => ENNReal.ofReal (f x))

/-- `f` is a probability density on the unit cube. -/
structure IsDensD (d : ℕ) (f : Dim.Pt d → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integrableOn : IntegrableOn f (Dim.unitCube d)
  integral_eq_one : ∫ x in Dim.unitCube d, f x = 1

/-- Total variation `½ ∫_Q |f - g|`. -/
def tvDensD (d : ℕ) (f g : Dim.Pt d → ℝ) : ℝ := (1 / 2) * ∫ x in Dim.unitCube d, |f x - g x|

/-- `∫_Q f^α`, `α = (d-1)/d`: the functional in the BHH limit `β_d ∫ f^((d-1)/d)`. -/
def powInt (d : ℕ) (f : Dim.Pt d → ℝ) : ℝ := ∫ x in Dim.unitCube d, f x ^ Dim.alpha d

/-- `a(n)/n^α → β` (`a n = E L_n` for the uniform law): how the BHH constant `β_d` enters. -/
def BetaLim (d : ℕ) (β : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Dim.expectedTourLength d n / (n : ℝ) ^ Dim.alpha d) atTop (𝓝 β)

/-! ### Basic facts (proved) -/

theorem lawTourD_cubeMeasure (n : ℕ) :
    lawTourD (Dim.cubeMeasure d) n = Dim.expectedTourLength d n := rfl

theorem tvDensD_comm (f g : Dim.Pt d → ℝ) : tvDensD d f g = tvDensD d g f := by
  unfold tvDensD
  simp_rw [abs_sub_comm (f _)]

theorem tvDensD_nonneg (f g : Dim.Pt d → ℝ) : 0 ≤ tvDensD d f g := by
  unfold tvDensD
  exact mul_nonneg (by norm_num)
    (setIntegral_nonneg (Dim.measurableSet_unitCube d) fun _ _ => abs_nonneg _)

theorem tvDensD_self (f : Dim.Pt d → ℝ) : tvDensD d f f = 0 := by simp [tvDensD]

theorem volume_unitCube : volume (Dim.unitCube d) = 1 := by
  have h := (Dim.cubeMeasure_eq_restrict d) ▸ (measure_univ : Dim.cubeMeasure d Set.univ = 1)
  simpa using h

theorem volume_real_unitCube : volume.real (Dim.unitCube d) = 1 := by
  simp [Measure.real, volume_unitCube]

/-- `densD d f` is a probability measure when `f` is a density. -/
theorem IsDensD.isProbabilityMeasure {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    IsProbabilityMeasure (densD d f) := by
  refine ⟨?_⟩
  unfold densD
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hf.nonneg),
    hf.integral_eq_one]
  simp

/-- The law `densD d f` is carried by the unit cube. -/
theorem densD_compl (f : Dim.Pt d → ℝ) : densD d f (Dim.unitCube d)ᶜ = 0 := by
  unfold densD
  rw [withDensity_apply _ (Dim.measurableSet_unitCube d).compl,
    Measure.restrict_restrict (Dim.measurableSet_unitCube d).compl]
  simp

/-- Non-vacuity: the constant density `1` is a density, and `densD d 1` is the uniform law. -/
theorem isDensD_one : IsDensD d (fun _ => (1 : ℝ)) where
  measurable := measurable_const
  nonneg _ := zero_le_one
  integrableOn := by
    refine integrableOn_const ?_ ?_
    · rw [volume_unitCube]; simp
    · simp
  integral_eq_one := by simp [volume_real_unitCube]

theorem densD_one : densD d (fun _ => (1 : ℝ)) = Dim.cubeMeasure d := by
  unfold densD
  simp [Dim.cubeMeasure_eq_restrict]

/-- `∫_Q 1^α = 1` (same `β` as `Dim.bhh_existence_dim`). -/
theorem powInt_one : powInt d (fun _ => (1 : ℝ)) = 1 := by
  simp [powInt, volume_real_unitCube]

/-- A.s. all `n` iid points of a law carried by the cube lie in the cube. -/
theorem ae_mem_unitCube_pi_gen (μ : Measure (Dim.Pt d)) [IsProbabilityMeasure μ]
    (hμ : μ (Dim.unitCube d)ᶜ = 0) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ Dim.unitCube d := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae
    (p := fun z : Dim.Pt d => z ∈ Dim.unitCube d) (by rw [ae_iff]; exact hμ)

/-- `L ∈ L²(μ^n)` for every law `μ` carried by the cube (bounded by `n √d` a.e.). -/
theorem memLp_euclidTourLength_gen (μ : Measure (Dim.Pt d)) [IsProbabilityMeasure μ]
    (hμ : μ (Dim.unitCube d)ᶜ = 0) (n : ℕ) :
    MemLp (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x) 2 (Measure.pi fun _ : Fin n => μ) := by
  refine MemLp.of_bound (Dim.measurable_euclidTourLength n).aestronglyMeasurable
    (n * Real.sqrt d) ?_
  filter_upwards [ae_mem_unitCube_pi_gen μ hμ n] with x hx
  rw [Real.norm_of_nonneg (Dim.euclidTourLength_nonneg x)]
  exact Dim.euclidTourLength_le_mul_sqrt_dim x hx

theorem integrable_euclidTourLength_gen (μ : Measure (Dim.Pt d)) [IsProbabilityMeasure μ]
    (hμ : μ (Dim.unitCube d)ᶜ = 0) (n : ℕ) :
    Integrable (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x)
      (Measure.pi fun _ : Fin n => μ) :=
  (memLp_euclidTourLength_gen μ hμ n).integrable (by norm_num)

theorem lawTourD_nonneg (μ : Measure (Dim.Pt d)) (n : ℕ) : 0 ≤ lawTourD μ n :=
  integral_nonneg fun _ => Dim.euclidTourLength_nonneg _

/-- Strip bound for every law carried by the cube: `lawTourD μ n ≤ c_S n^α`. -/
theorem lawTourD_le_strip (hd : 2 ≤ d) (μ : Measure (Dim.Pt d)) [IsProbabilityMeasure μ]
    (hμ : μ (Dim.unitCube d)ᶜ = 0) (n : ℕ) :
    lawTourD μ n ≤ Dim.stripConst d * (n : ℝ) ^ Dim.alpha d := by
  unfold lawTourD
  have h := integral_mono_ae (integrable_euclidTourLength_gen μ hμ n)
    (integrable_const (Dim.stripConst d * (n : ℝ) ^ Dim.alpha d))
    (by
      filter_upwards [ae_mem_unitCube_pi_gen μ hμ n] with x hx
      exact Dim.euclidTourLength_unitCube_le hd x hx)
  simpa using h

end

end DimDens

end BHHLean
