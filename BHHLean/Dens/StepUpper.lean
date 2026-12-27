import BHHLean.Dens.Defs
import BHHLean.Dens.StratifyW
import BHHLean.Dens.StratifyWId
import BHHLean.Binomial
import BHHLean.Growth

/-!
# D-step⁺: upper half for step densities (D2 doc §2.3)

`ν = stepMeasure m w`.  From (S2) `a_ν(n) ≤ (1/m) ∑ⱼ E a(Nⱼ) + C' m`, `Nⱼ ∼ Bin(n, wⱼ)`:
given `ε > 0` pick `N₀` with `a(N) ≤ (β+ε)√N` for `N ≥ N₀` (from `hbeta`); with
`a(N) ≤ C₂ √N` (`expectedTourLength_le_sqrt`) for `N < N₀`, so
`a(N) ≤ (β+ε)√N + C₂ √N₀` for ALL `N`.  The AM-GM trick `√N ≤ (N/t + t)/2`, `t = √(n wⱼ)`,
gives `E √Nⱼ ≤ √(n wⱼ)` (no Jensen).  Hence
`a_ν(n) ≤ (β+ε) √n S_m + m C₂ √N₀ + C' m`,  `S_m = (1/m) ∑ⱼ √wⱼ`  (cells with `wⱼ = 0` contribute 0).
Divide by `√n`; `S_m ≤ 1` (Cauchy–Schwarz) absorbs `ε`.  Here `β` enters ONLY through
`hbeta : a(n)/√n → β` (the constant of `bhh_existence`); `β ≥ 0` follows since `a ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Dens

noncomputable section

/-- Mean of the binomial law on `ℕ`: `∫ k ∂Bin(n,p) = n p`. -/
theorem integral_binomial_id (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂(binomial n p) = n * (p : ℝ) := by
  have h : HasLaw (fun k : ℕ => (k : ℝ)) ((binomial n p).map (Nat.cast : ℕ → ℝ)) (binomial n p) :=
    ⟨(measurable_of_countable _).aemeasurable, rfl⟩
  have := integral_of_hasLaw_binomial (n := n) (p := p) (P := binomial n p)
    (X := fun k : ℕ => (k : ℝ)) h
  rw [mul_comm]; exact this

/-- `∑ⱼ √wⱼ ≤ m` for a weight vector on `m²` cells (Cauchy–Schwarz). -/
theorem sum_sqrt_weight_le {m : ℕ} {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    ∑ j, Real.sqrt (w j) ≤ m := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (w j)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h2 : ∑ j, Real.sqrt (w j) ^ 2 = 1 := by
    rw [← hw.sum_eq_one]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hw.nonneg j)
  rw [h2] at h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (∑ j, Real.sqrt (w j)) ^ 2 ≤ (m : ℝ) ^ 2 := by
    calc _ ≤ _ := h
      _ = (m : ℝ) ^ 2 := by push_cast; ring
  exact abs_le_of_sq_le_sq' this hm |>.2

/-- AM-GM bound on the binomial: `E √N ≤ √(n p)` for `N ∼ Bin(n, p)` (any `p ∈ [0,1]`,
including `p = 0`). -/
theorem integral_sqrt_binomial_le (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) ≤ Real.sqrt (n * (p : ℝ)) := by
  have hmean := integral_binomial_id n p
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hm0 : 0 ≤ (n : ℝ) * p := by positivity
  have key : ∀ t : ℝ, 0 < t →
      ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) ≤ (n * (p : ℝ) / t + t) / 2 := by
    intro t ht
    have hI : Integrable (fun k : ℕ => (k : ℝ) / t) (binomial n p) := integrable_binomial _
    have hle : ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) ≤
        ∫ k : ℕ, ((k : ℝ) / t + t) / 2 ∂(binomial n p) := by
      refine integral_mono (integrable_binomial _) ((hI.add (integrable_const t)).div_const 2) ?_
      intro k
      have hk := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have : Real.sqrt (k : ℝ) ≤ ((k : ℝ) / t + t) / 2 := by
        generalize Real.sqrt (k : ℝ) = r at hk ⊢
        rw [← hk, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have e : r ^ 2 / t + t - r * 2 = (r - t) ^ 2 / t := by field_simp; ring
        have h2 : 0 ≤ (r - t) ^ 2 / t := by positivity
        linarith
      exact this
    refine hle.trans (le_of_eq ?_)
    rw [integral_div, integral_add hI (integrable_const t), integral_div, hmean]
    simp
  by_cases hpos : 0 < (n : ℝ) * p
  · have hs := Real.sqrt_pos.2 hpos
    have := key _ hs
    have e : ((n : ℝ) * p / Real.sqrt (n * p) + Real.sqrt (n * p)) / 2 = Real.sqrt (n * p) := by
      field_simp
      rw [Real.sq_sqrt hm0]; ring
    rwa [e] at this
  · have h0 : (n : ℝ) * p = 0 := le_antisymm (not_lt.1 hpos) hm0
    rw [h0, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (2 * ε) (by linarith)
    rw [h0] at this
    simp only [zero_div, zero_add] at this
    linarith

/-- From `hbeta`: `a(N) ≤ (β+ε) √N + B` for all `N` (`B = C₂ √N₀`). -/
theorem expectedTourLength_le_affine_sqrt {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, expectedTourLength N ≤ (β + ε) * Real.sqrt N + B := by
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)
  obtain ⟨C₂, hC₂, hup⟩ := expectedTourLength_le_sqrt
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hbeta.eventually (Iio_mem_nhds (by linarith : β < β + ε)))
  refine ⟨C₂ * Real.sqrt N₀, by positivity, fun N => ?_⟩
  have hpos : 0 ≤ (β + ε) * Real.sqrt N := by positivity
  by_cases hN : N₀ ≤ N
  · rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp [expectedTourLength_zero]
      positivity
    · have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h0)
      have := hN₀ N hN
      rw [div_lt_iff₀ hs] at this
      have : 0 ≤ C₂ * Real.sqrt N₀ := by positivity
      linarith
  · rw [not_le] at hN
    have h1 := hup N
    have h2 : Real.sqrt (N : ℝ) ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast hN.le)
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₂.le]

/-- **D-step⁺, non-asymptotic form.**  For all `n`:
`a_ν(n) ≤ (β+ε) √n S_m + B`, `ν = stepMeasure m w`, `S_m = (1/m) ∑ⱼ √wⱼ`, with `B` independent
of `n` (`B = m C₂ √N₀ + C' m`). -/
theorem lawTour_stepMeasure_le_sqrt {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ n : ℕ, lawTour (stepMeasure m w) n ≤
      (β + ε) * Real.sqrt n * ((1 / (m : ℝ)) * ∑ j, Real.sqrt (w j)) + B := by
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)
  obtain ⟨B₀, hB₀, hB⟩ := expectedTourLength_le_affine_sqrt hbeta hε
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m * B₀ + cellSubaddConst * m, fun n => ?_⟩
  have hS2 := lawTour_stepMeasure_le hm hw n
  have hcell : ∀ j : Fin m × Fin m,
      ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) ≤
        (β + ε) * (Real.sqrt n * Real.sqrt (w j)) + B₀ := by
    intro j
    have hI : Integrable (fun k : ℕ => Real.sqrt (k : ℝ)) (binomial n (cellProbW w j)) :=
      integrable_binomial _
    have hI2 : Integrable (fun k : ℕ => (β + ε) * Real.sqrt (k : ℝ) + B₀)
        (binomial n (cellProbW w j)) := (hI.const_mul (β + ε)).add (integrable_const B₀)
    have h1 : ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) ≤
        ∫ k : ℕ, ((β + ε) * Real.sqrt (k : ℝ) + B₀) ∂(binomial n (cellProbW w j)) :=
      integral_mono (integrable_binomial _) hI2 hB
    rw [integral_add (hI.const_mul (β + ε)) (integrable_const B₀), integral_const_mul] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 := integral_sqrt_binomial_le n (cellProbW w j)
    rw [coe_cellProbW hw j, Real.sqrt_mul (Nat.cast_nonneg n)] at h2
    have : 0 ≤ β + ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  have hsum : ∑ j : Fin m × Fin m, ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) ≤
      (β + ε) * Real.sqrt n * (∑ j, Real.sqrt (w j)) + m * m * B₀ := by
    refine (Finset.sum_le_sum fun j _ => hcell j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  calc lawTour (stepMeasure m w) n
      ≤ (1 / (m : ℝ)) * ∑ j : Fin m × Fin m,
        ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) + cellSubaddConst * m := hS2
    _ ≤ (1 / (m : ℝ)) * ((β + ε) * Real.sqrt n * (∑ j, Real.sqrt (w j)) + m * m * B₀) +
          cellSubaddConst * m := by
        gcongr
    _ = _ := by field_simp; ring

/-- **D-step⁺.**  `limsup a_ν(n)/√n ≤ β S_m`, i.e. `lawTour (stepMeasure m w) n / √n ≤ β S_m + ε`
eventually, for every `ε > 0`. -/
theorem limsup_step_le {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    LimsupLE (fun n : ℕ => lawTour (stepMeasure m w) n / Real.sqrt n)
      (β * ((1 / (m : ℝ)) * ∑ j, Real.sqrt (w j))) := by
  intro ε hε
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S : ℝ := (1 / (m : ℝ)) * ∑ j, Real.sqrt (w j) with hS
  have hS1 : S ≤ 1 := by
    rw [hS, one_div, inv_mul_le_iff₀ hm']
    simpa using sum_sqrt_weight_le hw
  have hS0 : 0 ≤ S := by
    rw [hS]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  obtain ⟨B, hB⟩ := lawTour_stepMeasure_le_sqrt hbeta hm hw (ε := ε / 2) (by linarith)
  have hlim : Tendsto (fun n : ℕ => B / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)
  have h1 := hB n
  rw [div_le_iff₀ hs]
  have h2 : B / Real.sqrt (n : ℝ) < ε / 2 := hn
  rw [div_lt_iff₀ hs] at h2
  have h3 : ε / 2 * S ≤ ε / 2 := mul_le_of_le_one_right (by linarith) hS1
  have h4 : (ε / 2 * S) * Real.sqrt n ≤ ε / 2 * Real.sqrt n :=
    mul_le_mul_of_nonneg_right h3 hs.le
  nlinarith

end

end Dens

end BHHLean
