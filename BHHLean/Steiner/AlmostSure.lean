import BHHLean.Steiner.Limit
import BHHLean.Steiner.Variance
import BHHLean.ClarkEvans.AS
import BHHLean.AlmostSure

/-!
# Steiner, step 9: a.s. and `L²` convergence from the limit of expectations (S1 §4 A.s., L²)

SKELETON S.  `β` enters as the hypothesis `a_S n/√n → β` (as in `AlmostSure.lean`), supplied by
`Limit`.  Reused UNCHANGED: `map_firstN_eq` (law transfer), `tendsto_div_sqrt_of_monotone_sq`
(deterministic monotone sandwich; valid because S is pathwise monotone by S1; the quasi-monotone
sandwich of `ClarkEvans` is NOT needed), and the functional-agnostic Chebyshev + Borel–Cantelli
along `k²`, `ae_tendsto_div_k_sq_of_variance`.  The `L²` glue is a copy of
`tendsto_L2_nnSum_of_expectation_limit` with the constant `V` of `variance_steinerLen_le`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Steiner

noncomputable section

/-- A.s. convergence along `n = k²`: `S_{k²}/k → β` (Chebyshev + Borel–Cantelli,
`ae_tendsto_div_k_sq_of_variance` with `f n = steinerLen`, `Var ≤ V`). -/
theorem ae_tendsto_div_k_sq_steiner {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedSteiner n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => steinerLen (fun i : Fin (k ^ 2) => X i ω) / k)
      atTop (𝓝 β) := by
  obtain ⟨V, hV, hVar⟩ := variance_steinerLen_le
  exact ae_tendsto_div_k_sq_of_variance (f := fun n => fun x : Fin n → Pt => steinerLen x)
    (V := V) measurable_steinerLen memLp_steinerLen (fun n hn => hVar n (by omega)) hβ
    P X hX hind hlaw

/-- **T3 for `S` (a.s.).**  If `a_S n/√n → β` then `S(X₀..X_{n-1})/√n → β` a.s. (S1 gives pathwise
monotonicity along `Fin.castSucc`; monotone sandwich on the a.e. set above). -/
theorem ae_tendsto_of_expectation_limit_steiner {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedSteiner n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => steinerLen (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop (𝓝 β) := by
  filter_upwards [ae_tendsto_div_k_sq_steiner hβ P X hX hind hlaw] with ω hω
  refine tendsto_div_sqrt_of_monotone_sq (ℓ := fun n => steinerLen (fun i : Fin n => X i ω))
    (monotone_nat_of_le_succ fun n => ?_) (fun n => steinerLen_nonneg _) hω
  exact steinerLen_comp_le (fun i : Fin (n + 1) => X i ω) Fin.castSucc (Fin.castSucc_injective n)

/-- **T3 for `S` (`L²`).**  If `a_S n/√n → β` then `E (S_n/√n - β)² → 0`
(`≤ 2V/n + 2 (a_S n/√n - β)²`, T2 for `S` and law transfer). -/
theorem tendsto_L2_of_expectation_limit_steiner {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedSteiner n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (steinerLen (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨V, hV, hVar⟩ := variance_steinerLen_le
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, (steinerLen (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P ≤
        2 * V / n + 2 * (expectedSteiner n / Real.sqrt n - β) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    have hs2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hmeas : Measurable (fun x : Fin n → Pt => (steinerLen x / Real.sqrt (n : ℝ) - β) ^ 2) :=
      (((measurable_steinerLen n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq P X hX hind hlaw n] at hmap
    rw [show (∫ ω, (steinerLen (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) =
      ∫ x, (steinerLen x / Real.sqrt (n : ℝ) - β) ^ 2 ∂(unitSquarePi n) from hmap.symm]
    set π := unitSquarePi n
    set a := expectedSteiner n with ha
    have hL := memLp_steinerLen n
    have hI1 : Integrable (fun x : Fin n → Pt => (steinerLen x / Real.sqrt (n : ℝ) - β) ^ 2) π :=
      (by
        have h5 : MemLp (fun x : Fin n → Pt => (Real.sqrt (n : ℝ))⁻¹ * steinerLen x - β) 2 π :=
          (hL.const_mul (Real.sqrt (n : ℝ))⁻¹).sub (memLp_const β)
        have h6 : MemLp (fun x : Fin n → Pt => steinerLen x / Real.sqrt (n : ℝ) - β) 2 π := by
          simpa [div_eq_inv_mul] using h5
        exact h6.integrable_sq)
    have hI2 : Integrable (fun x : Fin n → Pt => (steinerLen x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (steinerLen x - a) ^ 2 ∂π = variance (fun x => steinerLen x) π := by
      rw [variance_eq_integral (measurable_steinerLen n).aemeasurable]
      rfl
    calc ∫ x, (steinerLen x / Real.sqrt (n : ℝ) - β) ^ 2 ∂π
        ≤ ∫ x, (2 / (n : ℝ) * (steinerLen x - a) ^ 2 + 2 * (a / Real.sqrt n - β) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : steinerLen x / Real.sqrt (n : ℝ) - β =
              (steinerLen x - a) / Real.sqrt n + (a / Real.sqrt n - β) := by ring
          rw [this]
          have h3 : ((steinerLen x - a) / Real.sqrt n) ^ 2 =
              (steinerLen x - a) ^ 2 / n := by rw [div_pow, hs2]
          have h4 : 2 / (n : ℝ) * (steinerLen x - a) ^ 2 =
              2 * ((steinerLen x - a) / Real.sqrt n) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((steinerLen x - a) / Real.sqrt n - (a / Real.sqrt n - β))]
      _ = 2 / (n : ℝ) * variance (fun x => steinerLen x) π + 2 * (a / Real.sqrt n - β) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have := hVar n hn
          have h2 : 2 / (n : ℝ) * variance (fun x => steinerLen x) π ≤ 2 / (n : ℝ) * V :=
            mul_le_mul_of_nonneg_left this (by positivity)
          calc _ ≤ 2 / (n : ℝ) * V + 2 * (a / Real.sqrt n - β) ^ 2 := by linarith
            _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * V / n +
      2 * (expectedSteiner n / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * V / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ =>
        2 * (expectedSteiner n / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
      have := ((hβ.sub_const β).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn using key n hn

end

end Steiner

end BHHLean
