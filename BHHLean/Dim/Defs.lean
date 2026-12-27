import BHHLean.Defs

/-!
# Track D (dimension `d ≥ 2`): shared definitions (D1 §0, §3, §4)

Fork of `BHHLean.Defs` to the cube `[0,1]^d`.  Nothing in `BHHLean/*.lean` is modified; only the
dimension-free tour machinery `tourLengthWith` / `cycleLength` is imported from `BHHLean.Defs`.

* `Pt d := Fin d → ℝ` with the EXPLICIT Euclidean distance `euclidDist` (Mathlib's `Fin d → ℝ`
  carries the sup metric, so `dist` is never used on `Pt d`; D1 §4 pitfall).  The bridge to
  `EuclideanSpace ℝ (Fin d)` is `toE` (`euclidDist_eq_dist_toE`, `euclidTourLength_eq_tourLength_toE`,
  volume transport `measurePreserving_toE`).
* `unitCube d`, `cubeMeasure d` (`Measure.pi` of the uniform `[0,1]` law), `cubePi d n`, `cubeInf d`.
* `alpha d = (d-1)/d`, cast BEFORE dividing (D1 §4: ℕ-division would give `0`).
* `IsBHHConstant d β` (same statement as `BHHLean.IsBHHConstant`, exponent `n^((d-1)/d)`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace BHHLean
namespace Dim

noncomputable section

/-! ## The Euclidean space `ℝ^d` -/

/-- A point of `ℝ^d`, with `volume` = product Lebesgue measure. -/
abbrev Pt (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- Squared Euclidean distance on `ℝ^d`. -/
def sqDist (a b : Pt d) : ℝ := ∑ i, (a i - b i) ^ 2

/-- Euclidean distance on `ℝ^d` (never `dist`: that is the sup metric on `Fin d → ℝ`). -/
def euclidDist (a b : Pt d) : ℝ := Real.sqrt (sqDist a b)

/-- The identification `(Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`, on points. -/
def toE (d : ℕ) (a : Pt d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a

lemma euclidDist_eq_dist_toE (a b : Pt d) : euclidDist a b = dist (toE d a) (toE d b) := by
  simp [euclidDist, sqDist, toE, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

lemma sqDist_nonneg (a b : Pt d) : 0 ≤ sqDist a b := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclidDist_nonneg (a b : Pt d) : 0 ≤ euclidDist a b := Real.sqrt_nonneg _

lemma euclidDist_comm (a b : Pt d) : euclidDist a b = euclidDist b a := by
  simp only [euclidDist, sqDist]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma euclidDist_self (a : Pt d) : euclidDist a a = 0 := by simp [euclidDist, sqDist]

lemma euclidDist_triangle (a b c : Pt d) : euclidDist a c ≤ euclidDist a b + euclidDist b c := by
  simp only [euclidDist_eq_dist_toE]; exact dist_triangle _ _ _

/-- Shortest closed tour through `x 0, …, x (n-1)` in Euclidean `ℝ^d`. -/
def euclidTourLength {n : ℕ} (x : Fin n → Pt d) : ℝ := tourLengthWith euclidDist x

lemma euclidTourLength_eq_tourLength_toE {n : ℕ} (x : Fin n → Pt d) :
    euclidTourLength x = tourLength (fun i => toE d (x i)) := by
  unfold euclidTourLength tourLength tourLengthWith cycleLength
  simp only [euclidDist_eq_dist_toE]

lemma euclidTourLength_nonneg {n : ℕ} (x : Fin n → Pt d) : 0 ≤ euclidTourLength x :=
  tourLengthWith_nonneg euclidDist_nonneg x

lemma euclidTourLength_le_cycleLength {n : ℕ} (x : Fin n → Pt d) (σ : Equiv.Perm (Fin n)) :
    euclidTourLength x ≤ cycleLength euclidDist x σ :=
  tourLengthWith_le_cycleLength euclidDist_nonneg x σ

lemma exists_optimal_euclidTour {n : ℕ} (x : Fin n → Pt d) :
    ∃ σ : Equiv.Perm (Fin n), cycleLength euclidDist x σ = euclidTourLength x :=
  exists_optimal_tour x

lemma euclidTourLength_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → Pt d) :
    euclidTourLength (x ∘ e) = euclidTourLength x := tourLengthWith_comp_equiv e x

/-! ## The exponent -/

/-- The BHH exponent `α = (d-1)/d`, cast to `ℝ` BEFORE dividing. -/
def alpha (d : ℕ) : ℝ := ((d : ℝ) - 1) / d

lemma alpha_def (d : ℕ) : alpha d = ((d : ℝ) - 1) / d := rfl

lemma alpha_pos (hd : 2 ≤ d) : 0 < alpha d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold alpha; apply div_pos <;> linarith

lemma alpha_lt_one (hd : 1 ≤ d) : alpha d < 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold alpha; rw [div_lt_one (by linarith)]; linarith

lemma alpha_eq_one_sub (hd : 1 ≤ d) : alpha d = 1 - 1 / (d : ℝ) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold alpha; field_simp

/-! ## Uniform sample space on the cube -/

/-- The closed unit cube `[0, 1]^d`. -/
def unitCube (d : ℕ) : Set (Pt d) := Set.univ.pi fun _ => Icc (0 : ℝ) 1

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Uniform probability measure on `[0, 1]^d` (product of uniform `[0, 1]` measures). -/
def cubeMeasure (d : ℕ) : Measure (Pt d) :=
  Measure.pi fun _ : Fin d => volume.restrict (Icc (0 : ℝ) 1)

lemma cubeMeasure_eq_restrict (d : ℕ) : cubeMeasure d = volume.restrict (unitCube d) := by
  unfold cubeMeasure unitCube
  rw [volume_pi, Measure.restrict_pi_pi]

instance (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure
  have : ∀ _ : Fin d, IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := fun _ => by
    constructor; simp
  infer_instance

/-- Product probability measure for `n` i.i.d. uniform points in `[0, 1]^d`. -/
def cubePi (d n : ℕ) : Measure (Fin n → Pt d) := Measure.pi fun _ : Fin n => cubeMeasure d

/-- Law of an infinite i.i.d. uniform sequence in `[0, 1]^d` (canonical space `ℕ → Pt d`). -/
def cubeInf (d : ℕ) : Measure (ℕ → Pt d) := Measure.infinitePi fun _ : ℕ => cubeMeasure d

instance (d n : ℕ) : IsProbabilityMeasure (cubePi d n) := by unfold cubePi; infer_instance

instance (d : ℕ) : IsProbabilityMeasure (cubeInf d) := by unfold cubeInf; infer_instance

/-- A uniform point lies in the unit cube almost surely. -/
lemma ae_mem_unitCube : ∀ᵐ z ∂cubeMeasure d, z ∈ unitCube d := by
  rw [cubeMeasure_eq_restrict]
  exact ae_restrict_mem (measurableSet_unitCube d)

/-- Almost surely all `n` iid uniform points lie in the unit cube. -/
lemma ae_mem_unitCube_pi (n : ℕ) : ∀ᵐ x ∂cubePi d n, ∀ i, x i ∈ unitCube d := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cubeMeasure d) i).ae
    ae_mem_unitCube

/-! ## Bridge to `EuclideanSpace` (volume) -/

/-- `toE` is volume preserving (so `cubeMeasure d` is Lebesgue measure on the cube of
`EuclideanSpace ℝ (Fin d)`). -/
lemma measurePreserving_toE (d : ℕ) :
    MeasurePreserving (toE d) (volume : Measure (Pt d)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))

/-! ## The BHH statements -/

/-- `β` is the Beardwood–Halton–Hammersley constant of dimension `d`: for every sequence of i.i.d.
uniform random points `X_0, X_1, …` in `[0, 1]^d` (on any probability space),
`L(X_0, …, X_{n-1}) / n^((d-1)/d) → β` a.s.  Same statement as `BHHLean.IsBHHConstant`
(`d = 2` gives exponent `1/2`). -/
def IsBHHConstant (d : ℕ) (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt d),
    (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict (unitCube d)) →
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ (((d : ℝ) - 1) / d))
      Filter.atTop (nhds β)

/-- Canonical-space form of the BHH statement: a.s. convergence on `(ℕ → Pt d, cubeInf d)`. -/
def IsBHHConstantCanonical (d : ℕ) (β : ℝ) : Prop :=
  ∀ᵐ ω ∂cubeInf d, Filter.Tendsto
    (fun n : ℕ => euclidTourLength (fun i : Fin n => ω i) / (n : ℝ) ^ (((d : ℝ) - 1) / d))
    Filter.atTop (nhds β)

/-- The general statement implies the canonical one. -/
lemma IsBHHConstant.canonical {β : ℝ} (h : IsBHHConstant d β) : IsBHHConstantCanonical d β := by
  refine h (ℕ → Pt d) (cubeInf d) (fun i ω => ω i) (fun i => measurable_pi_apply i) ?_ ?_
  · rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [cubeInf, Measure.infinitePi_map_eval, Measure.map_id']
  · intro i
    simp only [cubeInf, Measure.infinitePi_map_eval]
    exact cubeMeasure_eq_restrict d

end

end Dim

end BHHLean
