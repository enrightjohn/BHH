import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.Growth

/-!
# Track F (nonuniform density): definitions (D2 doc §0, §3 `DensDefs`)

Everything lives in the namespace `BHHLean.Dens`.

* `lawTour μ n = ∫ L d(μ^n)`   (for `μ = unitSquareMeasure` this is `expectedTourLength n`);
* `dens f = (volume|_S).withDensity (ofReal ∘ f)`, `S = unitSquare`;
* `IsDens f`: `f` measurable, `0 ≤ f`, integrable on `S`, `∫_S f = 1`;
* `tvDens f g = ½ ∫_S |f - g|`, `sqrtInt f = ∫_S √f`;
* `LimsupLE u c`: the junk-free form of "`limsup u ≤ c`" (`∀ ε > 0, eventually u n ≤ c + ε`);
  for sequences bounded below this is equivalent to `limsup u ≤ c`, and it avoids the junk value
  of `Filter.limsup` for unbounded real sequences.
* law-free infrastructure used by every later module: a.e. membership in `S`, `L²`-boundedness of
  `L` under `μ^n` for every law `μ` carried by `S`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace BHHLean

namespace Dens

noncomputable section

/-- `lawTour μ n = E_{μ^n} L_n`: expected optimal tour length of `n` iid points of law `μ`. -/
def lawTour (μ : Measure Pt) (n : ℕ) : ℝ :=
  ∫ x, euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)

/-- The probability law on the unit square with density `f` (w.r.t. Lebesgue measure on `S`). -/
def dens (f : Pt → ℝ) : Measure Pt :=
  (volume.restrict unitSquare).withDensity (fun x => ENNReal.ofReal (f x))

/-- `f` is a probability density on the unit square. -/
structure IsDens (f : Pt → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integrableOn : IntegrableOn f unitSquare
  integral_eq_one : ∫ x in unitSquare, f x = 1

/-- Total variation `½ ∫_S |f - g|` between two densities. -/
def tvDens (f g : Pt → ℝ) : ℝ := (1 / 2) * ∫ x in unitSquare, |f x - g x|

/-- `∫_S √f`, the functional in the BHH limit `β ∫ √f`. -/
def sqrtInt (f : Pt → ℝ) : ℝ := ∫ x in unitSquare, Real.sqrt (f x)

/-- Junk-free "`limsup u ≤ c`". -/
def LimsupLE (u : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, u n ≤ c + ε

/-- Junk-free "`c ≤ liminf u`". -/
def LiminfGE (u : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, c - ε ≤ u n

/-! ### Basic facts (all proved) -/

/-- `lawTour` for the uniform law is the expected tour length `a n` of `Growth`. -/
theorem lawTour_unitSquareMeasure (n : ℕ) : lawTour unitSquareMeasure n = expectedTourLength n :=
  rfl

theorem tvDens_comm (f g : Pt → ℝ) : tvDens f g = tvDens g f := by
  unfold tvDens
  simp_rw [abs_sub_comm (f _)]

theorem tvDens_nonneg (f g : Pt → ℝ) : 0 ≤ tvDens f g := by
  unfold tvDens
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_unitSquare' fun _ _ => abs_nonneg _)
where
  measurableSet_unitSquare' : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc

theorem tvDens_self (f : Pt → ℝ) : tvDens f f = 0 := by simp [tvDens]

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- `dens f` is a probability measure when `f` is a density. -/
theorem IsDens.isProbabilityMeasure {f : Pt → ℝ} (hf : IsDens f) : IsProbabilityMeasure (dens f) := by
  refine ⟨?_⟩
  unfold dens
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hf.nonneg),
    hf.integral_eq_one]
  simp

/-- The law `dens f` is carried by the unit square. -/
theorem dens_compl (f : Pt → ℝ) : dens f unitSquareᶜ = 0 := by
  unfold dens
  rw [withDensity_apply _ measurableSet_unitSquare.compl, Measure.restrict_restrict
    measurableSet_unitSquare.compl]
  simp

/-- Non-vacuity: the constant density `1` is a density, and `dens 1` is the uniform law. -/
theorem isDens_one : IsDens (fun _ => (1 : ℝ)) where
  measurable := measurable_const
  nonneg _ := zero_le_one
  integrableOn := by
    refine (integrableOn_const ?_ ?_)
    · rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod]; simp
    · simp
  integral_eq_one := by
    have : IsProbabilityMeasure (volume.restrict unitSquare) := by
      rw [← unitSquareMeasure_eq_restrict]; infer_instance
    simp

theorem dens_one : dens (fun _ => (1 : ℝ)) = unitSquareMeasure := by
  unfold dens
  simp [unitSquareMeasure_eq_restrict]

/-- A.s. all `n` iid points of a law carried by `S` lie in `S`. -/
theorem ae_mem_unitSquare_pi_gen (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ unitSquare := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae
    (p := fun z : Pt => z ∈ unitSquare) (by
      rw [ae_iff]; exact hμ)


theorem LimsupLE.of_tendsto {u : ℕ → ℝ} {c : ℝ} (h : Tendsto u atTop (𝓝 c)) : LimsupLE u c := by
  intro ε hε
  exact (h.eventually (Iio_mem_nhds (by linarith : c < c + ε))).mono fun n hn => hn.le

theorem LiminfGE.of_tendsto {u : ℕ → ℝ} {c : ℝ} (h : Tendsto u atTop (𝓝 c)) : LiminfGE u c := by
  intro ε hε
  exact (h.eventually (Ioi_mem_nhds (by linarith : c - ε < c))).mono fun n hn => hn.le

/-- `limsup ≤ c` and `liminf ≥ c` give the limit. -/
theorem tendsto_of_limsupLE_of_liminfGE {u : ℕ → ℝ} {c : ℝ} (h1 : LimsupLE u c)
    (h2 : LiminfGE u c) : Tendsto u atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (h1 (ε / 2) (by linarith))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (h2 (ε / 2) (by linarith))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a := hN1 n (le_trans (le_max_left _ _) hn)
  have b := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For a sequence bounded below and above, `LimsupLE u c` gives `Filter.limsup u ≤ c`
(the `Filter.limsup` of a real sequence is junk unless it is bounded). -/
theorem LimsupLE.limsup_le {u : ℕ → ℝ} {c : ℝ} (h : LimsupLE u c) (hb : ∃ B, ∀ n, 0 ≤ u n ∧ u n ≤ B) :
    limsup u atTop ≤ c := by
  obtain ⟨B, hB⟩ := hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n => (hB n).1)) ?_
  exact h ε hε

/-- `L ∈ L²(μ^n)` for every law `μ` carried by `S` (bounded by `n √2` a.e.). -/
theorem memLp_euclidTourLength_gen (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0) (n : ℕ) :
    MemLp (fun x : Fin n → Pt => euclidTourLength x) 2 (Measure.pi fun _ : Fin n => μ) := by
  refine MemLp.of_bound (measurable_euclidTourLength n).aestronglyMeasurable (n * Real.sqrt 2) ?_
  filter_upwards [ae_mem_unitSquare_pi_gen μ hμ n] with x hx
  rw [Real.norm_of_nonneg (euclidTourLength_nonneg x)]
  exact euclidTourLength_le_mul_sqrt_two x hx

theorem integrable_euclidTourLength_gen (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0) (n : ℕ) :
    Integrable (fun x : Fin n → Pt => euclidTourLength x) (Measure.pi fun _ : Fin n => μ) :=
  (memLp_euclidTourLength_gen μ hμ n).integrable (by norm_num)

/-- `0 ≤ lawTour μ n`. -/
theorem lawTour_nonneg (μ : Measure Pt) (n : ℕ) : 0 ≤ lawTour μ n :=
  integral_nonneg fun _ => euclidTourLength_nonneg _

/-- Strip bound for every law carried by `S`: `lawTour μ n ≤ 4 √n + 4`. -/
theorem lawTour_le_strip (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    (n : ℕ) : lawTour μ n ≤ 4 * Real.sqrt n + 4 := by
  unfold lawTour
  have h := integral_mono_ae (integrable_euclidTourLength_gen μ hμ n) (integrable_const (4 * Real.sqrt n + 4))
    (by
      filter_upwards [ae_mem_unitSquare_pi_gen μ hμ n] with x hx
      exact euclidTourLength_unitSquare_le x hx)
  simpa using h

end

end Dens

end BHHLean
