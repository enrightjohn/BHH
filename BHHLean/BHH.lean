import BHHLean.Defs

/-!
# Beardwood–Halton–Hammersley theorem: top-level statements (SKELETON, DRAFT)

All proof bodies are `sorry`. Intended proof DAG (Steele 1981/1997; Rhee–Talagrand):
`geometry` (monotonicity, `O(√n)` bounds) + `concentration` (McDiarmid/Efron–Stein)
→ existence of `lim E L_n/√n` (Poissonization + approximate subadditivity)
→ convergence in probability → a.s. (Borel–Cantelli along a subsequence + monotonicity).

Geometry/concentration lemmas that will live in `Geometry.lean` / `Concentration.lean` are declared
here for the DAG (names suffixed `_dag`); they should be moved/replaced when those files exist.
Note: `Geometry.lean` and `Concentration.lean` did not exist when this file was written, so only
`Defs` is imported.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BHHLean

noncomputable section

/-! ## Expected tour length and the random variables -/

/-- `E L_n`: expected optimal tour length of `n` i.i.d. uniform points in `[0,1]²`. -/
def expectedTourLength (n : ℕ) : ℝ :=
  ∫ x, euclidTourLength x ∂(unitSquarePi n)

/-- Optimal tour length of the first `n` coordinates of an infinite sequence. -/
def firstTourLength (n : ℕ) (ω : ℕ → Pt) : ℝ :=
  euclidTourLength (fun i : Fin n => ω i)

/-- The expectation can be computed on the infinite canonical space. -/
lemma expectedTourLength_eq_integral_inf (n : ℕ) :
    expectedTourLength n = ∫ ω, firstTourLength n ω ∂unitSquareInf := by
  sorry

/-! ## Geometric inputs (DAG; to move to `Geometry.lean`) -/

/-- Adding a point cannot shorten the optimal tour (triangle inequality). -/
lemma tourLength_castSucc_le_dag {n : ℕ} (x : Fin (n + 1) → Pt) :
    euclidTourLength (fun i : Fin n => x i.castSucc) ≤ euclidTourLength x := by
  sorry

/-- Adding a point in `[0,1]²` increases the optimal tour by at most `2√2`. -/
lemma tourLength_le_castSucc_add_dag {n : ℕ} (x : Fin (n + 1) → Pt)
    (hx : ∀ i, x i ∈ unitSquare) :
    euclidTourLength x ≤ euclidTourLength (fun i : Fin n => x i.castSucc) + 2 * Real.sqrt 2 := by
  sorry

/-- Deterministic upper bound: `L(x) ≤ C √n` for `n` points in `[0,1]²` (space-filling curve). -/
lemma exists_tourLength_le_sqrt_dag :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → Pt), (∀ i, x i ∈ unitSquare) →
      euclidTourLength x ≤ C * Real.sqrt n := by
  sorry

/-- `E L_n ≥ c √n` for `n ≥ 1` (nearest-neighbour distance lower bound). -/
lemma exists_expectedTourLength_ge_dag :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * Real.sqrt n ≤ expectedTourLength n := by
  sorry

/-- `E L_n ≤ C √n` for all `n`. -/
lemma exists_expectedTourLength_le_dag :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, expectedTourLength n ≤ C * Real.sqrt n := by
  sorry

/-! ## (ii) Existence of the limit of expectations -/

/-- (Steele) `E L_n / √n` converges, to a strictly positive limit. -/
theorem exists_tendsto_expectedTourLength_div_sqrt :
    ∃ β : ℝ, 0 < β ∧
      Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β) := by
  sorry

/-! ## (iii) Concentration -/

/-- Gaussian-type concentration of `L_n` about its mean at scale `O(1)` (Rhee–Talagrand;
via M1 bounded differences and M3 geometry). The constant is universal. -/
theorem tourLength_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      (unitSquarePi n {x | t ≤ |euclidTourLength x - expectedTourLength n|}).toReal
        ≤ 2 * Real.exp (-t ^ 2 / C) := by
  sorry

/-- Variance bound `Var L_n ≤ C`, uniformly in `n` (Steele; Efron–Stein). -/
theorem tourLength_variance_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∫ x, (euclidTourLength x - expectedTourLength n) ^ 2 ∂(unitSquarePi n) ≤ C := by
  sorry

/-- Concentration at scale `ε √n`: explicit exponential bound, a consequence of
`tourLength_concentration` with `t = ε √n`. -/
theorem tourLength_concentration_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε →
      (unitSquarePi n {x | ε * Real.sqrt n ≤ |euclidTourLength x - expectedTourLength n|}).toReal
        ≤ 2 * Real.exp (-(ε ^ 2) * n / C) := by
  sorry

/-! ## Staged fallbacks -/

/-- Fallback 1: convergence of expectations to a positive constant (same as (ii)). -/
theorem bhh_convergence_of_expectations :
    ∃ β : ℝ, 0 < β ∧
      Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β) :=
  exists_tendsto_expectedTourLength_div_sqrt

/-- Fallback 2: convergence in probability, `P(|L_n/√n - β| > ε) → 0` for every `ε > 0`. -/
theorem bhh_convergence_in_probability :
    ∃ β : ℝ, 0 < β ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        unitSquarePi n {x | ε < |euclidTourLength x / Real.sqrt n - β|}) atTop (𝓝 0) := by
  sorry

/-- Fallback 3: complete convergence, `∑_n P(|L_n/√n - β| > ε) < ∞` (implies a.s. by
Borel–Cantelli; this is the exact intermediate step used for the main theorem). -/
theorem bhh_complete_convergence :
    ∃ β : ℝ, 0 < β ∧ ∀ ε : ℝ, 0 < ε →
      ∑' n : ℕ, unitSquarePi n {x | ε < |euclidTourLength x / Real.sqrt n - β|} ≠ ∞ := by
  sorry

/-- Fallback 4: convergence in `L¹`, `E|L_n/√n - β| → 0`. -/
theorem bhh_convergence_L1 :
    ∃ β : ℝ, 0 < β ∧ Tendsto (fun n : ℕ =>
      ∫ x, |euclidTourLength x / Real.sqrt n - β| ∂(unitSquarePi n)) atTop (𝓝 0) := by
  sorry

/-- Complete convergence on the canonical space implies the a.s. statement (Borel–Cantelli step). -/
lemma canonical_of_complete_convergence {β : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      ∑' n : ℕ, unitSquarePi n {x | ε < |euclidTourLength x / Real.sqrt n - β|} ≠ ∞) :
    IsBHHConstantCanonical β := by
  sorry

/-! ## (iv) Main theorem -/

/-- **Beardwood–Halton–Hammersley.** There is `β > 0` such that for i.i.d. uniform points
`X_1, X_2, …` in `[0,1]²`, `L(X_1,…,X_n)/√n → β` almost surely. -/
theorem bhh_theorem : ∃ β : ℝ, 0 < β ∧ IsBHHConstant β := by
  sorry

/-- Canonical-space form. -/
theorem bhh_theorem_canonical : ∃ β : ℝ, 0 < β ∧ IsBHHConstantCanonical β := by
  sorry

/-- The BHH constant is unique. -/
theorem IsBHHConstantCanonical.unique {β β' : ℝ}
    (h : IsBHHConstantCanonical β) (h' : IsBHHConstantCanonical β') : β = β' := by
  sorry

theorem IsBHHConstant.unique {β β' : ℝ} (h : IsBHHConstant β) (h' : IsBHHConstant β') :
    β = β' :=
  IsBHHConstantCanonical.unique h.canonical h'.canonical

/-- The constant `β` of `bhh_theorem`, chosen. -/
def bhhConstant : ℝ := Classical.choose bhh_theorem

lemma bhhConstant_pos : 0 < bhhConstant := (Classical.choose_spec bhh_theorem).1

lemma isBHHConstant_bhhConstant : IsBHHConstant bhhConstant := (Classical.choose_spec bhh_theorem).2

/-- Corollary: any result proved under the hypothesis `IsBHHConstant β` (e.g. the prior-art
bounds on `β`) holds unconditionally for `bhhConstant`. -/
theorem unconditional_of_conditional {Q : ℝ → Prop} (h : ∀ β, IsBHHConstant β → Q β) :
    Q bhhConstant :=
  h _ isBHHConstant_bhhConstant

/-- Existential form: a conditional bound `∀ β, IsBHHConstant β → Q β` yields `∃ β, IsBHHConstant β ∧ Q β`. -/
theorem exists_of_conditional {Q : ℝ → Prop} (h : ∀ β, IsBHHConstant β → Q β) :
    ∃ β, IsBHHConstant β ∧ Q β :=
  ⟨bhhConstant, isBHHConstant_bhhConstant, unconditional_of_conditional h⟩

end

end BHHLean
