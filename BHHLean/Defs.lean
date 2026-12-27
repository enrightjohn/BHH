import Mathlib

/-!
# Shared definitions for the BHH project

* `cycleLength d x σ`, `tourLengthWith d x`: closed-tour length for an arbitrary distance function
  `d`; `tourLength x` is the case `d = dist` in a pseudo-metric space.
* `Pt := ℝ × ℝ` with explicit Euclidean distance `euclidDist`.  We do not use `EuclideanSpace ℝ
  (Fin 2)` because the Mathlib metric on `ℝ × ℝ` is the sup metric (so we cannot use `dist`), while
  `ℝ × ℝ` gives `volume` = product Lebesgue and the prior-art repository
  (`devinokeefe/travelling-salesman-constant-bounds`) uses exactly this, so theorems transfer.
  `euclidTourLength` there is called `tourLength`; the definitions are propositionally equal
  (`euclidTourLength` unfolds to the same `⨅ σ, ∑ i, euclidDist ..`).
* Conventions: `n = 0, 1` give tour length `0`; `n = 2` gives `2 * d`.
* `unitSquareMeasure`, `unitSquarePi n` (finite iid), `unitSquareInf` (`Measure.infinitePi`),
  and `IsBHHConstant β` (same statement as prior art) and a canonical-space variant.
-/

open MeasureTheory Set
open scoped ENNReal

namespace BHHLean

noncomputable section

/-! ## Tours in a general distance -/

/-- Length of the closed tour `x (σ 0) → x (σ 1) → ⋯ → x (σ (n-1)) → x (σ 0)` for distance `d`. -/
def cycleLength {X : Type*} (d : X → X → ℝ) {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, d (x (σ i)) (x (σ (finRotate n i)))

/-- Length of a shortest closed tour through `x 0, …, x (n-1)` for the distance function `d`. -/
def tourLengthWith {X : Type*} (d : X → X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin n), cycleLength d x σ

/-- Shortest closed tour length in a pseudo-metric space. -/
def tourLength {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X) : ℝ :=
  tourLengthWith dist x

section general

variable {X Y : Type*} {d : X → X → ℝ} {n : ℕ}

lemma cycleLength_nonneg (hd : ∀ a b, 0 ≤ d a b) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    0 ≤ cycleLength d x σ :=
  Finset.sum_nonneg fun _ _ => hd _ _

lemma bddBelow_cycleLength (hd : ∀ a b, 0 ≤ d a b) (x : Fin n → X) :
    BddBelow (Set.range fun σ : Equiv.Perm (Fin n) => cycleLength d x σ) :=
  ⟨0, by rintro _ ⟨σ, rfl⟩; exact cycleLength_nonneg hd x σ⟩

lemma tourLengthWith_nonneg (hd : ∀ a b, 0 ≤ d a b) (x : Fin n → X) : 0 ≤ tourLengthWith d x :=
  le_ciInf fun σ => cycleLength_nonneg hd x σ

lemma tourLengthWith_le_cycleLength (hd : ∀ a b, 0 ≤ d a b) (x : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : tourLengthWith d x ≤ cycleLength d x σ :=
  ciInf_le (bddBelow_cycleLength hd x) σ

/-- A shortest tour exists (finitely many permutations). -/
lemma exists_optimal_tour (x : Fin n → X) :
    ∃ σ : Equiv.Perm (Fin n), cycleLength d x σ = tourLengthWith d x :=
  exists_eq_ciInf_of_finite

lemma tourLengthWith_le_iff (x : Fin n → X) (c : ℝ) :
    tourLengthWith d x ≤ c ↔ ∃ σ : Equiv.Perm (Fin n), cycleLength d x σ ≤ c := by
  obtain ⟨σ, hσ⟩ := exists_optimal_tour (d := d) x
  constructor
  · intro h; exact ⟨σ, hσ ▸ h⟩
  · rintro ⟨τ, hτ⟩
    exact le_trans (ciInf_le (Set.finite_range _).bddBelow τ) hτ

lemma tourLengthWith_zero (x : Fin 0 → X) : tourLengthWith d x = 0 := by
  obtain ⟨σ, hσ⟩ := exists_optimal_tour (d := d) x
  rw [← hσ]; simp [cycleLength]

lemma cycleLength_comp_equiv (e : Fin n ≃ Fin n) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    cycleLength d (x ∘ e) σ = cycleLength d x (σ.trans e) := rfl

/-- Reindexing the points by an equivalence does not change the tour length. -/
lemma tourLengthWith_comp_equiv (e : Fin n ≃ Fin n) (x : Fin n → X) :
    tourLengthWith d (x ∘ e) = tourLengthWith d x := by
  unfold tourLengthWith
  simp only [cycleLength_comp_equiv]
  exact Equiv.iInf_comp (g := fun τ => cycleLength d x τ) (Equiv.mulLeft e)

/-- Tour length is monotone under maps that do not increase the distance. -/
lemma tourLengthWith_map_le {d' : Y → Y → ℝ} (hd' : ∀ a b, 0 ≤ d' a b) (f : X → Y)
    (hf : ∀ a b, d' (f a) (f b) ≤ d a b) (x : Fin n → X) :
    tourLengthWith d' (f ∘ x) ≤ tourLengthWith d x := by
  obtain ⟨σ, hσ⟩ := exists_optimal_tour (d := d) x
  rw [← hσ]
  refine le_trans (tourLengthWith_le_cycleLength hd' _ σ) ?_
  exact Finset.sum_le_sum fun i _ => hf _ _

/-- Tour length is monotone in the distance function. -/
lemma tourLengthWith_mono {d' : X → X → ℝ} (hd : ∀ a b, 0 ≤ d a b) (h : ∀ a b, d a b ≤ d' a b)
    (x : Fin n → X) : tourLengthWith d x ≤ tourLengthWith d' x := by
  simpa using tourLengthWith_map_le (d := d') hd id h x

end general

section metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {n : ℕ}

lemma tourLength_nonneg (x : Fin n → X) : 0 ≤ tourLength x :=
  tourLengthWith_nonneg (fun _ _ => dist_nonneg) x

lemma tourLength_le_cycleLength (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    tourLength x ≤ cycleLength dist x σ :=
  tourLengthWith_le_cycleLength (fun _ _ => dist_nonneg) x σ

lemma exists_optimal_tourLength (x : Fin n → X) :
    ∃ σ : Equiv.Perm (Fin n), cycleLength dist x σ = tourLength x :=
  exists_optimal_tour x

lemma tourLength_zero (x : Fin 0 → X) : tourLength x = 0 := tourLengthWith_zero x

lemma tourLength_one (x : Fin 1 → X) : tourLength x = 0 := by
  obtain ⟨σ, hσ⟩ := exists_optimal_tourLength x
  rw [← hσ]; simp [cycleLength]

lemma cycleLength_two (x : Fin 2 → X) (σ : Equiv.Perm (Fin 2)) :
    cycleLength dist x σ = 2 * dist (x 0) (x 1) := by
  have h : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    revert σ; decide
  have hr : ∀ i : Fin 2, finRotate 2 i = i + 1 := by decide
  rcases h with rfl | rfl <;>
    simp [cycleLength, Fin.sum_univ_two, hr, dist_comm] <;> ring

lemma tourLength_two (x : Fin 2 → X) : tourLength x = 2 * dist (x 0) (x 1) := by
  obtain ⟨σ, hσ⟩ := exists_optimal_tourLength x
  rw [← hσ, cycleLength_two]

lemma tourLength_comp_equiv (e : Fin n ≃ Fin n) (x : Fin n → X) :
    tourLength (x ∘ e) = tourLength x := tourLengthWith_comp_equiv e x

/-- Tour length is monotone under `1`-Lipschitz maps. -/
lemma tourLength_map_le (f : X → Y) (hf : LipschitzWith 1 f) (x : Fin n → X) :
    tourLength (f ∘ x) ≤ tourLength x :=
  tourLengthWith_map_le (fun _ _ => dist_nonneg) f
    (fun a b => by simpa using hf.dist_le_mul a b) x

end metric

/-! ## Tours of a finite set -/

/-- Shortest closed tour through the points of a finite set (in any enumeration). -/
def finsetTourLength {X : Type*} [PseudoMetricSpace X] (S : Finset X) : ℝ :=
  tourLength (fun i : Fin S.card => (S.equivFin.symm i : X))

lemma finsetTourLength_nonneg {X : Type*} [PseudoMetricSpace X] (S : Finset X) :
    0 ≤ finsetTourLength S := tourLength_nonneg _

/-- For an injective family, the tour length is that of its range, as a `Finset`. -/
lemma tourLength_eq_finsetTourLength {X : Type*} [PseudoMetricSpace X] {n : ℕ} [DecidableEq X]
    (x : Fin n → X) (hx : Function.Injective x) :
    tourLength x = finsetTourLength (Finset.univ.image x) := by
  have hn : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx]; simp
  generalize hS : Finset.univ.image x = S at hn ⊢
  subst hn
  have hmem : ∀ i, x i ∈ S := fun i => hS ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
  let f : Fin S.card → Fin S.card := fun i => S.equivFin ⟨x i, hmem i⟩
  have hf : Function.Injective f := fun i j h => by
    have := S.equivFin.injective h
    exact hx (congrArg Subtype.val this)
  let e : Fin S.card ≃ Fin S.card := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have : x = (fun i : Fin S.card => (S.equivFin.symm i : X)) ∘ e := by
    funext i; simp [e, f]
  rw [finsetTourLength]
  conv_lhs => rw [this]
  exact tourLength_comp_equiv e _

/-! ## The Euclidean plane -/

/-- A point of the plane `ℝ²`, with product Lebesgue measure `volume`. -/
abbrev Pt := ℝ × ℝ

/-- Squared Euclidean distance on `ℝ²`. -/
def sqDist (a b : Pt) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- Euclidean distance on `ℝ²`. -/
def euclidDist (a b : Pt) : ℝ := Real.sqrt (sqDist a b)

/-- The identification `ℝ × ℝ ≃ EuclideanSpace ℝ (Fin 2)`, on points. -/
def toE (a : Pt) : EuclideanSpace ℝ (Fin 2) := !₂[a.1, a.2]

lemma euclidDist_eq_dist_toE (a b : Pt) : euclidDist a b = dist (toE a) (toE b) := by
  simp [euclidDist, sqDist, toE, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma sqDist_nonneg (a b : Pt) : 0 ≤ sqDist a b := by unfold sqDist; positivity

lemma sqDist_comm (a b : Pt) : sqDist a b = sqDist b a := by unfold sqDist; ring

lemma sqDist_self (a : Pt) : sqDist a a = 0 := by unfold sqDist; ring

lemma euclidDist_nonneg (a b : Pt) : 0 ≤ euclidDist a b := Real.sqrt_nonneg _

lemma euclidDist_comm (a b : Pt) : euclidDist a b = euclidDist b a := by
  simp [euclidDist, sqDist_comm a b]

lemma euclidDist_self (a : Pt) : euclidDist a a = 0 := by simp [euclidDist, sqDist_self]

lemma euclidDist_triangle (a b c : Pt) : euclidDist a c ≤ euclidDist a b + euclidDist b c := by
  simp only [euclidDist_eq_dist_toE]; exact dist_triangle _ _ _

/-- Shortest closed tour through `x 0, …, x (n-1)` in the Euclidean plane
(called `tourLength` in the prior-art repository). -/
def euclidTourLength {n : ℕ} (x : Fin n → Pt) : ℝ := tourLengthWith euclidDist x

lemma euclidTourLength_eq_tourLength_toE {n : ℕ} (x : Fin n → Pt) :
    euclidTourLength x = tourLength (fun i => toE (x i)) := by
  unfold euclidTourLength tourLength tourLengthWith cycleLength
  simp only [euclidDist_eq_dist_toE]

lemma euclidTourLength_nonneg {n : ℕ} (x : Fin n → Pt) : 0 ≤ euclidTourLength x :=
  tourLengthWith_nonneg euclidDist_nonneg x

lemma euclidTourLength_le_cycleLength {n : ℕ} (x : Fin n → Pt) (σ : Equiv.Perm (Fin n)) :
    euclidTourLength x ≤ cycleLength euclidDist x σ :=
  tourLengthWith_le_cycleLength euclidDist_nonneg x σ

lemma exists_optimal_euclidTour {n : ℕ} (x : Fin n → Pt) :
    ∃ σ : Equiv.Perm (Fin n), cycleLength euclidDist x σ = euclidTourLength x :=
  exists_optimal_tour x

lemma euclidTourLength_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → Pt) :
    euclidTourLength (x ∘ e) = euclidTourLength x := tourLengthWith_comp_equiv e x

/-- Shortest closed tour through a finite set of planar points. -/
def euclidFinsetTourLength (S : Finset Pt) : ℝ :=
  euclidTourLength (fun i : Fin S.card => (S.equivFin.symm i : Pt))

/-! ## Uniform sample space -/

/-- The closed unit square `[0, 1]²`. -/
def unitSquare : Set Pt := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Uniform probability measure on `[0, 1]²` (product of uniform `[0, 1]` measures). -/
def unitSquareMeasure : Measure Pt :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))

lemma unitSquareMeasure_eq_restrict : unitSquareMeasure = volume.restrict unitSquare := by
  unfold unitSquareMeasure unitSquare
  rw [Measure.prod_restrict]; rfl

instance : IsProbabilityMeasure unitSquareMeasure := by
  constructor
  rw [unitSquareMeasure_eq_restrict, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- Product probability measure for `n` i.i.d. uniform points in `[0, 1]²`. -/
def unitSquarePi (n : ℕ) : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n => unitSquareMeasure

/-- Law of an infinite i.i.d. uniform sequence in `[0, 1]²` (canonical sample space `ℕ → Pt`). -/
def unitSquareInf : Measure (ℕ → Pt) := Measure.infinitePi fun _ : ℕ => unitSquareMeasure

instance : IsProbabilityMeasure (unitSquarePi n) := by unfold unitSquarePi; infer_instance

instance : IsProbabilityMeasure unitSquareInf := by unfold unitSquareInf; infer_instance

/-- A uniform point lies in the unit square almost surely. -/
lemma ae_mem_unitSquare : ∀ᵐ z ∂unitSquareMeasure, z ∈ unitSquare := by
  rw [unitSquareMeasure_eq_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- Almost surely all `n` iid uniform points lie in the unit square. -/
lemma ae_mem_unitSquare_pi (n : ℕ) : ∀ᵐ x ∂unitSquarePi n, ∀ i, x i ∈ unitSquare := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => unitSquareMeasure) i).ae
    ae_mem_unitSquare

/-- `β` is the Beardwood–Halton–Hammersley constant: for every sequence of i.i.d. uniform random
points `X_0, X_1, …` in `[0, 1]²` (on any probability space), `L(X_0, …, X_{n-1}) / √n → β` a.s.
Same statement as the prior-art `IsBHHConstant`. -/
def IsBHHConstant (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds β)

/-- Canonical-space form of the BHH statement: a.s. convergence on `(ℕ → Pt, unitSquareInf)`. -/
def IsBHHConstantCanonical (β : ℝ) : Prop :=
  ∀ᵐ ω ∂unitSquareInf, Filter.Tendsto
    (fun n : ℕ => euclidTourLength (fun i : Fin n => ω i) / Real.sqrt (n : ℝ))
    Filter.atTop (nhds β)

/-- The general statement implies the canonical one. -/
lemma IsBHHConstant.canonical {β : ℝ} (h : IsBHHConstant β) : IsBHHConstantCanonical β := by
  refine h (ℕ → Pt) unitSquareInf (fun i ω => ω i) (fun i => measurable_pi_apply i) ?_ ?_
  · rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [unitSquareInf, Measure.infinitePi_map_eval, Measure.map_id']
  · intro i
    simp only [unitSquareInf, Measure.infinitePi_map_eval]
    exact unitSquareMeasure_eq_restrict

end

end BHHLean
