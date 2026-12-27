import BHHLean.Steiner.Limit
import BHHLean.Steiner.AlmostSure

/-!
# Steiner, step 10: the Steiner constant `β_S` (S1 §1 Theorem (S), §4)

SKELETON S.  `IsSteinerConstant β` / `IsSteinerConstantL2 β` are the mirrors of `IsBHHConstant` /
`IsBHHConstantL2` for the Steiner functional `steinerLen` (SAME quantification: every probability
space and every iid uniform sequence in `[0,1]²`).  Constant: uniform square, Euclidean metric,
`S_n` the Steiner minimal tree length (a SUM of edge lengths, not a mean).

**Theorem (S)** `steiner_existence`: there is `β_S ∈ [c₀/2, 4]` (`c₀ = bhhLower = 1/(2√(2π))`,
so `β_S ≥ 1/(4√(2π))`) with `S_n/√n → β_S` a.s. and in `L²`, and `β_TSP/2 ≤ β_S ≤ β_TSP` for every
BHH constant `β_TSP`.  NOT claimed: `β_S ≤ β_MST` (no MST limit theorem here), the numerical value.
Non-vacuity: `exists_iid_uniform_sequence` satisfies the hypotheses (used in the uniqueness proof).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Steiner

noncomputable section

/-- Steiner version of `IsBHHConstant`: `S(X₀..X_{n-1})/√n → β` a.s., for every iid uniform
sequence in `[0,1]²` on any probability space. -/
def IsSteinerConstant (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => steinerLen (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ))
      atTop (𝓝 β)

/-- Steiner version of `IsBHHConstantL2`: `E (S_n/√n - β)² → 0`. -/
def IsSteinerConstantL2 (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    Tendsto (fun n : ℕ =>
      ∫ ω, (steinerLen (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P)
      atTop (𝓝 0)

/-- Canonical-space form: a.s. convergence on `(ℕ → Pt, unitSquareInf)`. -/
def IsSteinerConstantCanonical (β : ℝ) : Prop :=
  ∀ᵐ ω ∂unitSquareInf, Tendsto (fun n : ℕ => steinerLen (fun i : Fin n => ω i) / Real.sqrt (n : ℝ))
    atTop (𝓝 β)

/-- The general statement implies the canonical one (same proof as `IsBHHConstant.canonical`). -/
lemma IsSteinerConstant.canonical {β : ℝ} (h : IsSteinerConstant β) :
    IsSteinerConstantCanonical β := by
  refine h (ℕ → Pt) unitSquareInf (fun i ω => ω i) (fun i => measurable_pi_apply i) ?_ ?_
  · rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    simp only [unitSquareInf, Measure.infinitePi_map_eval, Measure.map_id']
  · intro i
    simp only [unitSquareInf, Measure.infinitePi_map_eval]
    exact unitSquareMeasure_eq_restrict

/-- **Uniqueness.**  Any `β` with `IsSteinerConstant β` is determined by the canonical sequence
(two a.s. limits along the same path agree); the hypotheses are satisfiable
(`exists_iid_uniform_sequence`), so the statement is not vacuous. -/
theorem steinerConstant_unique {β β' : ℝ} (h : IsSteinerConstant β) (h' : IsSteinerConstant β') :
    β = β' := by
  obtain ⟨hm, hi, hl⟩ := exists_iid_uniform_sequence
  have h1 := h (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  have h2 := h' (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  exact tendsto_nhds_unique hω1 hω2

/-- **Comparison with TSP, pathwise.**  `β_TSP / 2 ≤ β_S ≤ β_TSP`, from `S ≤ OPT ≤ 2 S` (S5) along
the canonical sequence (both limits exist a.s.). -/
theorem steinerConstant_comparison {β βT : ℝ} (hS : IsSteinerConstant β) (hT : IsBHHConstant βT) :
    βT / 2 ≤ β ∧ β ≤ βT := by
  obtain ⟨hm, hi, hl⟩ := exists_iid_uniform_sequence
  have h1 := hS (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  have h2 := hT (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  constructor
  · refine le_of_tendsto_of_tendsto (hω2.div_const 2) hω1 (Eventually.of_forall fun n => ?_)
    have := euclidTourLength_le_two_mul_steinerLen (fun i : Fin n => ω i)
    show _ / Real.sqrt n / 2 ≤ _
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · refine le_of_tendsto_of_tendsto hω1 hω2 (Eventually.of_forall fun n => ?_)
    exact div_le_div_of_nonneg_right (steinerLen_le_euclidTourLength _) (Real.sqrt_nonneg _)

/-- **Theorem (S).**  There is `β_S ∈ [c₀/2, 4]`, `c₀ = bhhLower`, such that for every probability
space and iid uniform `X₀, X₁, …` in `[0,1]²`: `S_n/√n → β_S` a.s. (`IsSteinerConstant`) and in
`L²` (`IsSteinerConstantL2`), and `β_TSP/2 ≤ β_S ≤ β_TSP` for every BHH constant `β_TSP`. -/
theorem steiner_existence :
    ∃ β : ℝ, bhhLower / 2 ≤ β ∧ β ≤ 4 ∧ IsSteinerConstant β ∧ IsSteinerConstantL2 β ∧
      ∀ βT : ℝ, IsBHHConstant βT → βT / 2 ≤ β ∧ β ≤ βT := by
  obtain ⟨β, hlow, hup, hlim⟩ := exists_tendsto_expectedSteiner_div_sqrt
  have hA : IsSteinerConstant β := by
    intro Ω _ P _ X hX hind hlaw
    exact ae_tendsto_of_expectation_limit_steiner hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  refine ⟨β, hlow, hup, hA, ?_, fun βT hT => steinerConstant_comparison hA hT⟩
  intro Ω _ P _ X hX hind hlaw
  exact tendsto_L2_of_expectation_limit_steiner hlim P X hX hind
    (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)

/-- Canonical-space corollary of `steiner_existence`, on `unitSquareInf`. -/
theorem steiner_existence_canonical :
    ∃ β : ℝ, bhhLower / 2 ≤ β ∧ β ≤ 4 ∧ IsSteinerConstantCanonical β := by
  obtain ⟨β, hlow, hup, h, -⟩ := steiner_existence
  exact ⟨β, hlow, hup, h.canonical⟩

end

end Steiner

end BHHLean
