import BHHLean.RandMST.Var
import BHHLean.ClarkEvans.AS
import BHHLean.ClarkEvans.Sandwich

/-!
# Random Euclidean MST, almost sure and `L²` convergence (R1 §2.8, `AS`)

Exactly Clark–Evans §2.5 with `D^l = d(X_l; X_{<l})` (plain nearest neighbour) in place of the
second-neighbour distance.  Abstract in the limit: if `E M_n/√n → β` then `M_n/√n → β` a.s. and in
`L²`, for every probability space and iid uniform sequence (hypotheses as in `IsBHHConstant`).
1. Chebyshev along `k²` (`ae_tendsto_div_k_sq_of_variance`, `variance_mstE_le`).
2. Increments `|M_{l+1} - M_l| ≤ 8 D^l` (`abs_mstE_succ_sub_le`); `(X_l; X_{<l}) ∼ nnLaw l`
   (`map_second_eq`), so `E (D^l)² ≤ C/l` (`integral_nnDistTo_sq_le`).
3. Blocks `∑_{l∈[k²,(k+1)²)} D^l / k → 0` a.s. (`ae_tendsto_block_sum_div`).
4. `tendsto_div_sqrt_of_quasi_monotone` with `w l = 8 D^l`.
5. `L²`: `E (M_n/√n - β)² ≤ 2V/n + 2 (E M_n/√n - β)² → 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-- `d(z; y)²` is integrable for `nnLaw k` (measurable, `≤ 2` a.e.). -/
theorem integrable_nnDistTo_sq (k : ℕ) :
    Integrable (fun p : Pt × (Fin k → Pt) => nnDistTo p.1 p.2 ^ 2) (nnLaw k) := by
  refine Integrable.of_bound (C := 2)
    ((measurable_nnDistTo k).pow_const 2).aestronglyMeasurable ?_
  have h1 : ∀ᵐ p ∂(nnLaw k), p.1 ∈ unitSquare :=
    (measurePreserving_fst (μ := unitSquareMeasure) (ν := unitSquarePi k)).quasiMeasurePreserving.ae
      ae_mem_unitSquare
  have h2 : ∀ᵐ p ∂(nnLaw k), ∀ i, p.2 i ∈ unitSquare :=
    (measurePreserving_snd (μ := unitSquareMeasure) (ν := unitSquarePi k)).quasiMeasurePreserving.ae
      (ae_mem_unitSquare_pi k)
  filter_upwards [h1, h2] with p hp1 hp2
  have h0 := nnDistTo_nonneg p.1 p.2
  have hle : nnDistTo p.1 p.2 ≤ Real.sqrt 2 := by
    cases k with
    | zero => simp [nnDistTo]
    | succ m => exact (nnDistTo_le _ _ 0).trans (euclidDist_le_sqrt_two hp1 (hp2 _))
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith

/-- `E (D^l)² ≤ C/l` for `D^l = d(X_l; X_{<l})`, `l ≥ 1` (`map_second_eq`, P1). -/
theorem integral_first_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 1 ≤ l →
      ∫ ω, nnDistTo (X l ω) (fun i : Fin l => X i ω) ^ 2 ∂P ≤ C / l := by
  obtain ⟨C, hC, hCk⟩ := integral_nnDistTo_sq_le
  refine ⟨C, hC, fun l hl => ?_⟩
  have hm : Measurable (fun ω => (X l ω, fun i : Fin l => X i ω)) :=
    (hX l).prodMk (measurable_pi_iff.2 fun i => hX i)
  have hmeas : Measurable (fun p : Pt × (Fin l → Pt) => nnDistTo p.1 p.2 ^ 2) :=
    (measurable_nnDistTo l).pow_const 2
  have := integral_map (μ := P) hm.aemeasurable hmeas.aestronglyMeasurable
  rw [map_second_eq P X hX hind hlaw l] at this
  rw [show (∫ ω, nnDistTo (X l ω) (fun i : Fin l => X i ω) ^ 2 ∂P) = _ from this.symm]
  exact hCk l hl

/-- **T-AS (a.s., glue).** If `E M_n/√n → β` then `M(X₀..X_{n-1})/√n → β` a.s. -/
theorem ae_tendsto_mstE_of_expectation_limit {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => mstE (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop (𝓝 β) := by
  obtain ⟨V, -, hV⟩ := variance_mstE_le
  have h1 := ae_tendsto_div_k_sq_of_variance (f := fun n => fun x : Fin n → Pt => mstE x) (V := V)
    measurable_mstE memLp_mstE (fun n hn => hV n (by omega)) hβ P X hX hind hlaw
  obtain ⟨C, hC, hCl⟩ := integral_first_sq_le P X hX hind hlaw
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → Ω → ℝ,
      D = fun l ω => nnDistTo (X l ω) (fun i : Fin l => X i ω) := ⟨_, rfl⟩
  have hDm : ∀ l, Measurable (D l) := fun l => by
    subst hDdef
    have hm : Measurable (fun ω => (X l ω, fun i : Fin l => X i ω)) :=
      (hX l).prodMk (measurable_pi_iff.2 fun i : Fin l => hX i)
    have := (measurable_nnDistTo l).comp hm
    exact this
  have hDi : ∀ l, Integrable (fun ω => D l ω ^ 2) P := by
    intro l
    subst hDdef
    have hm : Measurable (fun ω => (X l ω, fun i : Fin l => X i ω)) :=
      (hX l).prodMk (measurable_pi_iff.2 fun i : Fin l => hX i)
    have := integrable_nnDistTo_sq l
    rw [← map_second_eq P X hX hind hlaw l] at this
    have h3 := (integrable_map_measure ((measurable_nnDistTo l).pow_const 2).aestronglyMeasurable
      hm.aemeasurable).1 this
    exact h3
  have h2 := ae_tendsto_block_sum_div P (D := D) (C := C) hDm
    (fun l ω => by subst hDdef; exact nnDistTo_nonneg _ _) hDi
    (fun l hl => by subst hDdef; exact hCl l (by omega))
  filter_upwards [h1, h2] with ω h1ω h2ω
  refine tendsto_div_sqrt_of_quasi_monotone (ℓ := fun n => mstE (fun i : Fin n => X i ω))
    (w := fun l => 8 * D l ω)
    (fun l => by
      have := nnDistTo_nonneg (X l ω) (fun i : Fin l => X i ω); subst hDdef; simp only; linarith)
    (fun l _ => by subst hDdef; exact abs_mstE_succ_sub_le (fun i => X i ω) l) h1ω ?_
  have := h2ω.const_mul 8
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  rw [← Finset.mul_sum]; ring

/-- **T-L2 (glue).** `E (M_n/√n - β)² ≤ 2V/n + 2 (E M_n/√n - β)² → 0` 
(same algebra as `tendsto_L2_of_expectation_limit`, `variance_mstE_le`, `map_firstN_eq`). -/
theorem tendsto_L2_mstE_of_expectation_limit {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (mstE (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨V, -, hV⟩ := variance_mstE_le
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 3 ≤ n →
      ∫ ω, (mstE (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P ≤
        2 * V / n + 2 * ((∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n - β) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    have hs2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hmeas : Measurable (fun x : Fin n → Pt => (mstE x / Real.sqrt (n : ℝ) - β) ^ 2) :=
      (((measurable_mstE n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq P X hX hind hlaw n] at hmap
    rw [show (∫ ω, (mstE (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) =
      ∫ x, (mstE x / Real.sqrt (n : ℝ) - β) ^ 2 ∂(unitSquarePi n) from hmap.symm]
    set π := unitSquarePi n
    set a := ∫ x, mstE x ∂π with ha
    have hL := memLp_mstE n
    have hI1 : Integrable (fun x : Fin n → Pt => (mstE x / Real.sqrt (n : ℝ) - β) ^ 2) π :=
      (by
        have h5 : MemLp (fun x : Fin n → Pt => (Real.sqrt (n : ℝ))⁻¹ * mstE x - β) 2 π :=
          (hL.const_mul (Real.sqrt (n : ℝ))⁻¹).sub (memLp_const β)
        have h6 : MemLp (fun x : Fin n → Pt => mstE x / Real.sqrt (n : ℝ) - β) 2 π := by
          simpa [div_eq_inv_mul] using h5
        exact h6.integrable_sq)
    have hI2 : Integrable (fun x : Fin n → Pt => (mstE x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (mstE x - a) ^ 2 ∂π = variance (fun x => mstE x) π := by
      rw [variance_eq_integral (measurable_mstE n).aemeasurable]
    calc ∫ x, (mstE x / Real.sqrt (n : ℝ) - β) ^ 2 ∂π
        ≤ ∫ x, (2 / (n : ℝ) * (mstE x - a) ^ 2 + 2 * (a / Real.sqrt n - β) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : mstE x / Real.sqrt (n : ℝ) - β =
              (mstE x - a) / Real.sqrt n + (a / Real.sqrt n - β) := by ring
          rw [this]
          have h3 : ((mstE x - a) / Real.sqrt n) ^ 2 =
              (mstE x - a) ^ 2 / n := by rw [div_pow, hs2]
          have h4 : 2 / (n : ℝ) * (mstE x - a) ^ 2 =
              2 * ((mstE x - a) / Real.sqrt n) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((mstE x - a) / Real.sqrt n - (a / Real.sqrt n - β))]
      _ = 2 / (n : ℝ) * variance (fun x => mstE x) π + 2 * (a / Real.sqrt n - β) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have := hV n (by omega)
          have h2 : 2 / (n : ℝ) * variance (fun x => mstE x) π ≤ 2 / (n : ℝ) * V :=
            mul_le_mul_of_nonneg_left this (by positivity)
          calc _ ≤ 2 / (n : ℝ) * V + 2 * (a / Real.sqrt n - β) ^ 2 := by linarith
            _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * V / n +
      2 * ((∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * V / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ =>
        2 * ((∫ x, mstE x ∂(unitSquarePi n)) / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
      have := ((hβ.sub_const β).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn using key n hn

end

end BHHLean
