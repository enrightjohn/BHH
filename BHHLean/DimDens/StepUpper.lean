import BHHLean.DimDens.StratifyWId
import BHHLean.Dens.StepUpper

/-!
# D-step⁺_d: upper half for step densities (X1 §2.3)

Fork of `Dens.StepUpper`, `√ ↦ (·)^α`.  `ν = stepMeasureD d m w`, `S_m = (1/m) ∑ⱼ wⱼ^α`.
From (S2) `a_ν(n) ≤ (1/m) ∑ⱼ E a(Nⱼ) + C' m^(d-1)` and `a(N) ≤ (β+ε) N^α + B` (from `BetaLim`;
`N < N₀` handled by `Dim.expectedTourLength_le_pow`), plus the AM-GM trick
`N^α t^(1-α) ≤ α N + (1-α) t`, `t = n wⱼ` (no Jensen), giving `E Nⱼ^α ≤ (n wⱼ)^α`:
`a_ν(n) ≤ (β+ε) n^α S_m + B'`.  `S_m ≤ 1` (power mean, `∑ⱼ wⱼ^α ≤ (m^d)^(1-α) = m`) absorbs `ε`.
`β ≥ 0` follows from `a ≥ 0`.  `Dens.integral_binomial_id` is reused as is.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- `E N^a ≤ (n p)^a` for `N ∼ Bin(n,p)`, `a ∈ [0,1]` (weighted AM-GM per point). -/
theorem integral_rpow_binomial_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ^ a ∂(binomial n p) ≤ ((n : ℝ) * (p : ℝ)) ^ a := by
  have hmean := Dens.integral_binomial_id n p
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hm0 : 0 ≤ (n : ℝ) * p := by positivity
  set E := ∫ k : ℕ, (k : ℝ) ^ a ∂(binomial n p) with hE
  -- key: E * t^(1-a) ≤ a μ + (1-a) t
  have key : ∀ t : ℝ, 0 < t → E * t ^ (1 - a) ≤ a * ((n : ℝ) * p) + (1 - a) * t := by
    intro t ht
    have hI : Integrable (fun k : ℕ => (k : ℝ)) (binomial n p) := integrable_binomial _
    have hle : ∫ k : ℕ, (k : ℝ) ^ a * t ^ (1 - a) ∂(binomial n p) ≤
        ∫ k : ℕ, (a * (k : ℝ) + (1 - a) * t) ∂(binomial n p) := by
      refine integral_mono ((integrable_binomial _)) ?_ ?_
      · exact (hI.const_mul a).add (integrable_const _)
      · intro k
        exact Real.geom_mean_le_arith_mean2_weighted ha0 (by linarith) (Nat.cast_nonneg k)
          ht.le (by ring)
    rw [integral_mul_const] at hle
    rw [integral_add (hI.const_mul a) (integrable_const _), integral_const_mul, hmean] at hle
    simpa using hle
  rcases ha0.eq_or_lt with h0 | hapos
  · subst h0; rw [hE]; simp
  by_cases hpos : 0 < (n : ℝ) * p
  · have := key _ hpos
    have e : ((n : ℝ) * p) ^ (1 - a) * ((n : ℝ) * p) ^ a = (n : ℝ) * p := by
      rw [← Real.rpow_add hpos]; simp
    have hpa : 0 < ((n : ℝ) * p) ^ a := Real.rpow_pos_of_pos hpos _
    have hq : 0 < ((n : ℝ) * p) ^ (1 - a) := Real.rpow_pos_of_pos hpos _
    have : E * ((n : ℝ) * p) ^ (1 - a) ≤ ((n : ℝ) * p) ^ a * ((n : ℝ) * p) ^ (1 - a) := by
      calc _ ≤ _ := this
        _ = ((n : ℝ) * p) := by ring
        _ = _ := by
          have := mul_comm (((n : ℝ) * p) ^ a) (((n : ℝ) * p) ^ (1 - a))
          linarith
    exact le_of_mul_le_mul_right this hq
  · have h0 : (n : ℝ) * p = 0 := le_antisymm (not_lt.1 hpos) hm0
    rw [h0, Real.zero_rpow hapos.ne']
    have hlim : Tendsto (fun t : ℝ => (1 - a) * t ^ a) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun t : ℝ => (1 - a) * t ^ a) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha0))
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Real.zero_rpow hapos.ne'] using h
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := key t ht
    rw [h0] at this
    have ht' : 0 < t ^ (1 - a) := Real.rpow_pos_of_pos ht _
    have e : t = t ^ (1 - a) * t ^ a := by rw [← Real.rpow_add ht]; simp
    have : E * t ^ (1 - a) ≤ (1 - a) * t ^ a * t ^ (1 - a) := by
      calc _ ≤ _ := by simpa using this
        _ = _ := by
          conv_lhs => rw [e]
          ring
    exact le_of_mul_le_mul_right this ht'

/-- `S_m ≤ 1`: `∑ⱼ wⱼ^α ≤ m` for a weight vector on `m^d` cells (power mean). -/
theorem sum_rpow_weight_le (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) : ∑ j, w j ^ Dim.alpha d ≤ m := by
  have hα0 := (Dim.alpha_pos hd).le
  have hα1 := (Dim.alpha_lt_one (d := d) (by omega)).le
  set M : ℝ := ((m : ℝ) ^ d) with hM
  have hcard : (Fintype.card (Fin d → Fin m) : ℝ) = M := by simp [hM]
  have hMpos : 0 < M := by positivity
  have hJ := (Real.concaveOn_rpow hα0 hα1).le_map_sum (t := Finset.univ)
    (w := fun _ : Fin d → Fin m => 1 / M) (p := w)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const]; rw [← hM]; field_simp)
    (fun j _ => hw.nonneg j)
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, hw.sum_eq_one, mul_one] at hJ
  have h1 : ∑ j, w j ^ Dim.alpha d ≤ M * (1 / M) ^ Dim.alpha d := by
    have := mul_le_mul_of_nonneg_left hJ hMpos.le
    rwa [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul] at this
  refine h1.trans (le_of_eq ?_)
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hda : (d : ℝ) * Dim.alpha d = d - 1 := by unfold Dim.alpha; field_simp
  have hMα : M ^ Dim.alpha d = (m : ℝ) ^ ((d : ℝ) - 1) := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hmpos.le, hda]
  have hm1 : (m : ℝ) ^ ((d : ℝ) - 1) * m = M := by
    rw [← Real.rpow_add_one hmpos.ne', hM, ← Real.rpow_natCast]; ring_nf
  have hpos : 0 < (m : ℝ) ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hmpos _
  rw [one_div, Real.inv_rpow hMpos.le, hMα, ← hm1]
  field_simp

/-- From `BetaLim`: `a(N) ≤ (β+ε) N^α + B` for all `N`. -/
theorem expectedTourLength_le_affine_pow (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, Dim.expectedTourLength d N ≤ (β + ε) * (N : ℝ) ^ Dim.alpha d + B := by
  have hα := Dim.alpha_pos hd
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (Dim.expectedTourLength_nonneg d n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨C₂, hC₂, hup⟩ := Dim.expectedTourLength_le_pow hd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hbeta.eventually (Iio_mem_nhds (by linarith : β < β + ε)))
  refine ⟨C₂ * (N₀ : ℝ) ^ Dim.alpha d, by positivity, fun N => ?_⟩
  have hpos : 0 ≤ (β + ε) * (N : ℝ) ^ Dim.alpha d := by positivity
  by_cases hN : N₀ ≤ N
  · rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp [Dim.expectedTourLength_zero, Real.zero_rpow hα.ne']
      positivity
    · have hs : 0 < (N : ℝ) ^ Dim.alpha d := Real.rpow_pos_of_pos (by exact_mod_cast h0) _
      have := hN₀ N hN
      rw [div_lt_iff₀ hs] at this
      have : 0 ≤ C₂ * (N₀ : ℝ) ^ Dim.alpha d := by positivity
      linarith
  · rw [not_le] at hN
    have h1 := hup N
    have h2 : (N : ℝ) ^ Dim.alpha d ≤ (N₀ : ℝ) ^ Dim.alpha d :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN.le) hα.le
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₂.le]

/-- **D-step⁺_d, non-asymptotic form.**  For all `n`:
`a_ν(n) ≤ (β+ε) n^α S_m + B`, `B` independent of `n` (`B = m^d B₀ /m + C' m^(d-1)`). -/
theorem lawTourD_stepMeasureD_le_pow (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β) {m : ℕ}
    (hm : 0 < m) {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ n : ℕ, lawTourD (stepMeasureD d m w) n ≤
      (β + ε) * (n : ℝ) ^ Dim.alpha d * ((1 / (m : ℝ)) * ∑ j, w j ^ Dim.alpha d) + B := by
  have hα := Dim.alpha_pos hd
  have hα1 := (Dim.alpha_lt_one (d := d) (by omega)).le
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (Dim.expectedTourLength_nonneg d n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨B₀, hB₀, hB⟩ := expectedTourLength_le_affine_pow hd hbeta hε
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(1 / (m : ℝ)) * ((m : ℝ) ^ d * B₀) + Dim.cellSubaddConst d * (m : ℝ) ^ (d - 1),
    fun n => ?_⟩
  have hS2 := lawTourD_stepMeasureD_le (by omega) hm hw n
  have hcard : (Fintype.card (Fin d → Fin m) : ℝ) = (m : ℝ) ^ d := by simp
  have hcell : ∀ j : Fin d → Fin m,
      ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) ≤
        (β + ε) * ((n : ℝ) ^ Dim.alpha d * w j ^ Dim.alpha d) + B₀ := by
    intro j
    have hI : Integrable (fun k : ℕ => (k : ℝ) ^ Dim.alpha d) (binomial n (cellProbWD w j)) :=
      integrable_binomial _
    have hI2 : Integrable (fun k : ℕ => (β + ε) * (k : ℝ) ^ Dim.alpha d + B₀)
        (binomial n (cellProbWD w j)) := (hI.const_mul (β + ε)).add (integrable_const B₀)
    have h1 : ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) ≤
        ∫ k : ℕ, ((β + ε) * (k : ℝ) ^ Dim.alpha d + B₀) ∂(binomial n (cellProbWD w j)) :=
      integral_mono (integrable_binomial _) hI2 hB
    rw [integral_add (hI.const_mul (β + ε)) (integrable_const B₀), integral_const_mul] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 := integral_rpow_binomial_le hα.le hα1 n (cellProbWD w j)
    rw [coe_cellProbWD hw j, Real.mul_rpow (Nat.cast_nonneg n) (hw.nonneg j)] at h2
    have : 0 ≤ β + ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  have hsum : ∑ j : Fin d → Fin m, ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) ≤
      (β + ε) * (n : ℝ) ^ Dim.alpha d * (∑ j, w j ^ Dim.alpha d) + (m : ℝ) ^ d * B₀ := by
    refine (Finset.sum_le_sum fun j _ => hcell j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    linarith
  calc lawTourD (stepMeasureD d m w) n
      ≤ (1 / (m : ℝ)) * ∑ j : Fin d → Fin m,
        ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) +
          Dim.cellSubaddConst d * (m : ℝ) ^ (d - 1) := hS2
    _ ≤ (1 / (m : ℝ)) * ((β + ε) * (n : ℝ) ^ Dim.alpha d * (∑ j, w j ^ Dim.alpha d) +
          (m : ℝ) ^ d * B₀) + Dim.cellSubaddConst d * (m : ℝ) ^ (d - 1) := by
        gcongr
    _ = _ := by ring

/-- **D-step⁺_d.**  `limsup a_ν(n)/n^α ≤ β S_m`, junk-free form. -/
theorem limsup_stepD_le (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β) {m : ℕ} (hm : 0 < m)
    {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) :
    Dens.LimsupLE (fun n : ℕ => lawTourD (stepMeasureD d m w) n / (n : ℝ) ^ Dim.alpha d)
      (β * ((1 / (m : ℝ)) * ∑ j, w j ^ Dim.alpha d)) := by
  intro ε hε
  have hα := Dim.alpha_pos hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S : ℝ := (1 / (m : ℝ)) * ∑ j, w j ^ Dim.alpha d with hS
  have hS1 : S ≤ 1 := by
    rw [hS, one_div, inv_mul_le_iff₀ hm']
    simpa using sum_rpow_weight_le hd hm hw
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hw.nonneg j) _)
  obtain ⟨B, hB⟩ := lawTourD_stepMeasureD_le_pow hd hbeta hm hw (ε := ε / 2) (by linarith)
  have hlim : Tendsto (fun n : ℕ => B / (n : ℝ) ^ Dim.alpha d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < (n : ℝ) ^ Dim.alpha d := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (Dim.expectedTourLength_nonneg d n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h1 := hB n
  rw [div_le_iff₀ hs]
  have h2 : B / (n : ℝ) ^ Dim.alpha d < ε / 2 := hn
  rw [div_lt_iff₀ hs] at h2
  have h3 : ε / 2 * S ≤ ε / 2 := mul_le_of_le_one_right (by linarith) hS1
  have h4 : (ε / 2 * S) * (n : ℝ) ^ Dim.alpha d ≤ ε / 2 * (n : ℝ) ^ Dim.alpha d :=
    mul_le_mul_of_nonneg_right h3 hs.le
  nlinarith

end

end DimDens

end BHHLean
