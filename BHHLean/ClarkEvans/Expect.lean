import BHHLean.ClarkEvans.ExpectTail

/-!
# Clark–Evans, expectation limit T-E (C1 §2.1, §4 `Expect`, part 2)

`E N_n/√n → 1/2`.  Pointwise: for `z ∈ (0,1)²` and `n` with `s/√n ≤ δ(z)` the disc lies in the square,
`A = π s²/n`, `(1 - π s²/n)^{n-1} → e^{-π s²}` (`Real.tendsto_one_add_div_pow_exp` and
`(1 - c/n)^{-1} → 1`); the boundary is null, so inner dominated convergence (bound `1`, probability
measure) gives `Gₙ(s) → e^{-π s²}`.  No boundary-layer estimate is needed.  Outer dominated
convergence with `tailG_le`, then `∫₀^∞ e^{-π s²} ds = 1/2` (`integral_gaussian_Ioi`).
Two DCTs done separately (no joint measurability).  Not proved, not needed: `E N_n/√n - 1/2 ≈ 0.21/√n`.
-/

open MeasureTheory Filter Topology

namespace BHHLean

noncomputable section

/-- A disc of radius `r` inside the open square has area `π r²`. -/
theorem discArea_eq_pi_mul_sq (z : Pt) (r : ℝ) (hr : 0 ≤ r) (h1 : r ≤ z.1) (h2 : z.1 + r ≤ 1)
    (h3 : r ≤ z.2) (h4 : z.2 + r ≤ 1) : discArea z r = Real.pi * r ^ 2 := by
  have hsub : {p : Pt | euclidDist z p ≤ r} ⊆ unitSquare := by
    intro p hp
    have hp' : euclidDist z p ≤ r := hp
    have h5 : sqDist z p ≤ r ^ 2 := by
      have := Real.sqrt_le_left hr |>.1 hp'
      exact this
    unfold sqDist at h5
    have a1 : |p.1 - z.1| ≤ r := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.2 - z.2)]) hr |> fun h => abs_le.2 h
    have a2 : |p.2 - z.2| ≤ r := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.1 - z.1)]) hr |> fun h => abs_le.2 h
    rw [abs_le] at a1 a2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hms : MeasurableSet {p : Pt | euclidDist z p ≤ r} := by
    unfold euclidDist sqDist
    exact measurableSet_le (by fun_prop) measurable_const
  unfold discArea
  rw [measureReal_def, unitSquareMeasure_eq_restrict, Measure.restrict_apply hms,
    Set.inter_eq_left.2 hsub, ← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have : (Complex.measurableEquivRealProd ⁻¹' {p : Pt | euclidDist z p ≤ r}) =
      Metric.closedBall (⟨z.1, z.2⟩ : ℂ) r := by
    ext w
    have e : Complex.measurableEquivRealProd w = (w.re, w.im) := rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, Complex.dist_eq_re_im, e]
    unfold euclidDist sqDist
    simp only []
    rw [show (z.1 - w.re) ^ 2 + (z.2 - w.im) ^ 2 = (w.re - z.1) ^ 2 + (w.im - z.2) ^ 2 by ring]
  rw [this, Complex.volume_closedBall, ← ENNReal.ofReal_pow hr]
  have : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [this, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Pointwise limit `Gₙ(s) → e^{-π s²}` for `s ≥ 0`. -/
theorem tendsto_tailG (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => tailG n s) atTop (𝓝 (Real.exp (-(Real.pi * s ^ 2)))) := by
  have hint : Tendsto (fun n : ℕ => ∫ z, (1 - discArea z (s / Real.sqrt n)) ^ (n - 1) ∂unitSquareMeasure)
      atTop (𝓝 (∫ _z, Real.exp (-(Real.pi * s ^ 2)) ∂unitSquareMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (((measurable_discArea _).const_sub 1).pow_const _).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      have h0 := sub_nonneg.2 (discArea_le_one z (s / Real.sqrt n))
      have h1 : 1 - discArea z (s / Real.sqrt n) ≤ 1 := by linarith [discArea_nonneg z (s / Real.sqrt n)]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_one₀ h0 h1
    · have hae : ∀ᵐ z ∂unitSquareMeasure, z ∈ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1 := by
        rw [ae_iff, unitSquareMeasure_eq_restrict, Measure.restrict_apply' (by
          unfold unitSquare; exact measurableSet_Icc.prod measurableSet_Icc)]
        refine measure_mono_null ?_ (show (volume : Measure Pt) (({0} ∪ {1} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ∪
            (Set.univ : Set ℝ) ×ˢ ({0} ∪ {1} : Set ℝ)) = 0 by
          refine measure_union_null ?_ ?_ <;>
          · rw [Measure.volume_eq_prod, Measure.prod_prod,
              (Set.toFinite ({0} ∪ {1} : Set ℝ)).measure_zero]
            simp)
        rintro ⟨x, y⟩ ⟨hxy, hmem⟩
        simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo, not_and, not_lt] at hxy
        obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hmem
        simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
          true_and]
        by_cases hx : 0 < x ∧ x < 1
        · right
          by_contra hc
          push_neg at hc
          have := hxy hx
          have hy' : 0 < y ∧ y < 1 := ⟨lt_of_le_of_ne hy0 (Ne.symm hc.1), lt_of_le_of_ne hy1 hc.2⟩
          linarith [hy'.2, this hy'.1]
        · left
          rcases not_and_or.1 hx with h | h
          · left; exact le_antisymm (not_lt.1 h) hx0
          · right; exact le_antisymm hx1 (not_lt.1 h)
      filter_upwards [hae] with z hz
      obtain ⟨⟨hz1, hz1'⟩, hz2, hz2'⟩ := hz
      set δ := min (min z.1 (1 - z.1)) (min z.2 (1 - z.2)) with hδ
      have hδpos : 0 < δ := lt_min (lt_min hz1 (by linarith)) (lt_min hz2 (by linarith))
      have hsq : Tendsto (fun n : ℕ => s / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hev : ∀ᶠ n : ℕ in atTop, s / Real.sqrt n ≤ δ := hsq.eventually (ge_mem_nhds hδpos)
      have hlim : Tendsto (fun n : ℕ => (1 + (-(Real.pi * s ^ 2)) / n) ^ (n - 1)) atTop
          (𝓝 (Real.exp (-(Real.pi * s ^ 2)))) := by
        have h1 := Real.tendsto_one_add_div_pow_exp (-(Real.pi * s ^ 2))
        have h2 : Tendsto (fun n : ℕ => 1 + (-(Real.pi * s ^ 2)) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
        have h3 := h1.div h2 (by norm_num)
        rw [add_zero, div_one] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_ge_atTop 1, h2.eventually_ne (by norm_num : (1:ℝ) + 0 ≠ 0)] with n hn hne
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp only [Pi.div_apply, Nat.add_sub_cancel]
        rw [pow_succ, mul_div_cancel_right₀ _ hne]
      refine hlim.congr' ?_
      filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
      have hd := discArea_eq_pi_mul_sq z (s / Real.sqrt n) (div_nonneg hs (Real.sqrt_nonneg _))
        (hn.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by have := hn.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith)
        (hn.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by have := hn.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith)
      rw [hd, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      congr 1
      ring
  unfold tailG
  simpa using hint

/-- Outer dominated convergence: `∫₀^∞ Gₙ → ∫₀^∞ e^{-π s²}`. -/
theorem tendsto_integral_tailG :
    Tendsto (fun n : ℕ => ∫ s in Set.Ioi (0 : ℝ), tailG n s) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi * s ^ 2)))) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  refine tendsto_integral_of_dominated_convergence (fun s => Real.exp (-(s ^ 2 / 16))) ?_ ?_ ?_ ?_
  · intro n
    exact (measurable_tailG (n + 2)).aestronglyMeasurable
  · have := (integrable_exp_neg_mul_sq (b := 1 / 16) (by norm_num)).integrableOn (s := Set.Ioi (0:ℝ))
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only; congr 1; ring
  · intro n
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tailG_nonneg _ s)]
    exact tailG_le (n + 2) (by omega) s (le_of_lt hs)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    exact (tendsto_add_atTop_iff_nat 2).2 (tendsto_tailG s (le_of_lt hs))

/-- `∫₀^∞ e^{-π s²} ds = 1/2` (`integral_gaussian_Ioi`). -/
theorem integral_exp_neg_pi_sq : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi * s ^ 2)) = 1 / 2 := by
  have h := integral_gaussian_Ioi Real.pi
  simp only [neg_mul] at h
  rw [h, div_self Real.pi_pos.ne', Real.sqrt_one]

/-- **T-E.** `E N_n/√n → 1/2` for `n` iid uniform points in `[0,1]²`. -/
theorem tendsto_expectation_nnSum :
    Tendsto (fun n : ℕ => (∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_tailG
  rw [integral_exp_neg_pi_sq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (expectation_nnSum_div_sqrt n hn).symm

end

end BHHLean
