import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.Growth
import BHHLean.Variance

/-!
# T3: almost sure and `L²` convergence from the limit of expectations (M4 §2.8)

SKELETON v2.  `T1` (the limit `β` of `a n/√n`) is NOT imported here; it enters as the hypothesis
`hβ`, and `Main` supplies it.  Statements are for an abstract probability space with iid uniform
`X₀, X₁, …` (`Ω : Type*`), exactly the hypotheses of `IsBHHConstant`.

Pieces (each independent):
* `map_firstN_eq`: law transfer `(X₀..X_{n-1}) ∼ unitSquarePi n` (`iIndepFun_iff_map_fun_eq_pi_map`);
* `tendsto_div_sqrt_of_monotone_sq`: deterministic monotone sandwich (pure analysis);
* `ae_tendsto_div_k_sq`: Chebyshev + Borel–Cantelli along `n = k²`;
* `ae_tendsto_of_expectation_limit` (a.s., glue, proved from the pieces) and
  `tendsto_L2_of_expectation_limit`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-- `L²`-form of the BHH statement (same hypotheses as `IsBHHConstant`):
`E (L_n/√n - β)² → 0` for every iid uniform sequence. -/
def IsBHHConstantL2 (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict unitSquare) →
    Tendsto (fun n : ℕ =>
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P)
      atTop (𝓝 0)

/-- **Law transfer.** For iid uniform `X`, the first `n` coordinates have law `unitSquarePi n`. -/
theorem map_firstN_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) (n : ℕ) :
    P.map (fun ω (i : Fin n) => X i ω) = unitSquarePi n := by
  sorry

/-- **Monotone sandwich (pure analysis).** `ℓ` monotone, `≥ 0`, `ℓ(k²)/k → β` ⟹ `ℓ n/√n → β`
(`ℓ(k²)/(k+1) ≤ ℓ n/√n ≤ ℓ((k+1)²)/k` for `k² ≤ n < (k+1)²`). -/
theorem tendsto_div_sqrt_of_monotone_sq {ℓ : ℕ → ℝ} (hmono : Monotone ℓ) (hnn : ∀ n, 0 ≤ ℓ n)
    {β : ℝ} (h : Tendsto (fun k : ℕ => ℓ (k ^ 2) / k) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ℓ n / Real.sqrt n) atTop (𝓝 β) := by
  sorry

/-- **A.s. convergence along `n = k²`** (Chebyshev with `Var L_{k²} ≤ V` from T2, summable
`V/(ε² k²)`, `measure_limsup_atTop_eq_zero`, `ε = 1/j`). -/
theorem ae_tendsto_div_k_sq {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / k)
      atTop (𝓝 β) := by
  sorry

/-- **T3 (a.s.).**  If `a n/√n → β` then `L(X₀..X_{n-1})/√n → β` a.s. (glue: G1 gives pathwise
monotonicity; sandwich applied on the a.e. set of `ae_tendsto_div_k_sq`). -/
theorem ae_tendsto_of_expectation_limit {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop (𝓝 β) := by
  filter_upwards [ae_tendsto_div_k_sq hβ P X hX hind hlaw] with ω hω
  refine tendsto_div_sqrt_of_monotone_sq (ℓ := fun n => euclidTourLength (fun i : Fin n => X i ω))
    (monotone_nat_of_le_succ fun n => ?_) (fun n => euclidTourLength_nonneg _) hω
  exact euclidTourLength_comp_le (fun i : Fin (n + 1) => X i ω) Fin.castSucc
    (Fin.castSucc_injective n)

/-- **T3 (`L²`).**  If `a n/√n → β` then `E (L_n/√n - β)² → 0`
(`≤ 2V/n + 2 (a n/√n - β)²`, T2 and law transfer). -/
theorem tendsto_L2_of_expectation_limit {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P)
      atTop (𝓝 0) := by
  sorry

end

end BHHLean
