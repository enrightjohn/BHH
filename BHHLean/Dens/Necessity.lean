import BHHLean.Dens.Unbounded
import BHHLean.NearestNeighbor

/-!
# D3(b), item 11 (optional): T_N, necessity of a finite second moment

If `E‖X‖² = ∞` then a.s. `L_n > K √n` infinitely often, for every `K`; so `L_n/√n` has no finite
a.s. limit.  Proof: `L_n ≥ 2 d(X_{n-1}, X_0)`, second Borel-Cantelli on the independent events
`{‖X_n‖ > K'√n}` (`∑_n P(‖X‖² > K'^2 n) ≥ E‖X‖²/K'^2 - 1 = ∞`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

/-- Two points of a tour: `2 d(x_i, x_j) ≤ L(x)`. -/
theorem two_mul_euclidDist_le_euclidTourLength {n : ℕ} (x : Fin n → Pt) (i j : Fin n) :
    2 * euclidDist (x i) (x j) ≤ euclidTourLength x := by
  obtain ⟨σ, hσ⟩ := exists_optimal_euclidTour x
  rw [← hσ]
  by_cases hij : i = j
  · subst hij
    rw [euclidDist_self, mul_zero]
    exact cycleLength_nonneg euclidDist_nonneg x σ
  · have h := two_mul_dist_le_cycleLength (fun k => toE (x k)) σ hij
    have hc : cycleLength euclidDist x σ = cycleLength dist (fun k => toE (x k)) σ := by
      simp only [cycleLength, euclidDist_eq_dist_toE]
    rw [hc, euclidDist_eq_dist_toE]
    exact h

/-- Sup norm is at most the Euclidean norm. -/
theorem norm_sub_le_euclidDist (a b : Pt) : ‖a - b‖ ≤ euclidDist a b := by
  rw [Prod.norm_def, euclidDist, sqDist]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le (Real.abs_le_sqrt ?_) (Real.abs_le_sqrt ?_)
  · nlinarith [sq_nonneg (a.2 - b.2)]
  · nlinarith [sq_nonneg (a.1 - b.1)]

/-- Pointwise counting bound: `‖x‖² ≤ K² · #{n : K √n < ‖x‖}` (as a series). -/
lemma ofReal_norm_sq_le_tsum {K : ℝ} (hK : 0 < K) (x : Pt) :
    ENNReal.ofReal (‖x‖ ^ 2) ≤
      ∑' n : ℕ, ENNReal.ofReal (K ^ 2) * ({y : Pt | K * Real.sqrt n < ‖y‖}).indicator 1 x := by
  set t : ℝ := ‖x‖ ^ 2 / K ^ 2 with ht
  have hmem : ∀ n ∈ Finset.range ⌈t⌉₊, x ∈ {y : Pt | K * Real.sqrt n < ‖y‖} := by
    intro n hn
    have hn' : (n : ℝ) < t := Nat.lt_ceil.1 (Finset.mem_range.1 hn)
    have h1 : (n : ℝ) * K ^ 2 < ‖x‖ ^ 2 := by
      rw [ht, lt_div_iff₀ (by positivity)] at hn'; exact hn'
    show K * Real.sqrt n < ‖x‖
    have : (K * Real.sqrt n) ^ 2 < ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) this
  calc ENNReal.ofReal (‖x‖ ^ 2)
      ≤ ∑ n ∈ Finset.range ⌈t⌉₊, ENNReal.ofReal (K ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
        rw [ht, div_le_iff₀ (by positivity)] at this
        linarith
    _ = ∑ n ∈ Finset.range ⌈t⌉₊, ENNReal.ofReal (K ^ 2) *
          ({y : Pt | K * Real.sqrt n < ‖y‖}).indicator 1 x := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Set.indicator_of_mem (hmem n hn)]; simp
    _ ≤ _ := sum_le_tsum _

/-- The tail series diverges when the second moment is infinite. -/
lemma tsum_tail_eq_top {μ : Measure Pt} [IsProbabilityMeasure μ]
    (hmom : ¬ Integrable (fun x : Pt => ‖x‖ ^ (2 : ℕ)) μ) {K : ℝ} (hK : 0 < K) :
    ∑' n : ℕ, μ {y : Pt | K * Real.sqrt n < ‖y‖} = ⊤ := by
  by_contra hfin
  apply hmom
  have hmeas : ∀ n : ℕ, MeasurableSet {y : Pt | K * Real.sqrt n < ‖y‖} := fun n =>
    measurableSet_lt measurable_const measurable_norm
  have hle : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (K ^ 2) * ∑' n : ℕ, μ {y : Pt | K * Real.sqrt n < ‖y‖} := by
    calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ
        ≤ ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (K ^ 2) *
            ({y : Pt | K * Real.sqrt n < ‖y‖}).indicator 1 x ∂μ :=
          lintegral_mono fun x => ofReal_norm_sq_le_tsum hK x
      _ = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (K ^ 2) *
            ({y : Pt | K * Real.sqrt n < ‖y‖}).indicator 1 x ∂μ := by
          refine lintegral_tsum fun n => ?_
          exact (measurable_const.mul ((measurable_one.indicator (hmeas n)))).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (K ^ 2) * μ {y : Pt | K * Real.sqrt n < ‖y‖} := by
          refine tsum_congr fun n => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hmeas n)),
            lintegral_indicator_one (hmeas n)]
      _ = _ := ENNReal.tsum_mul_left
  have hlt : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ < ⊤ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin))
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
  · simpa using hlt
  
/-- Second Borel-Cantelli: a.s. `‖X_n‖ > K √n` infinitely often when `E‖X‖² = ∞`. -/
theorem ae_frequently_norm_gt {μ : Measure Pt} [IsProbabilityMeasure μ]
    (hmom : ¬ Integrable (fun x : Pt => ‖x‖ ^ (2 : ℕ)) μ) (K : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, K * Real.sqrt n < ‖X n ω‖ := by
  set K' : ℝ := max K 1 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set B : ℕ → Set Pt := fun n => {y : Pt | K' * Real.sqrt n < ‖y‖} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    measurableSet_lt measurable_const measurable_norm
  set A : ℕ → Set Ω := fun n => X n ⁻¹' B n with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => hX n (hBm n)
  have hPA : ∀ n, P (A n) = μ (B n) := by
    intro n
    rw [← hlaw n, Measure.map_apply (hX n) (hBm n)]
  have hind' : iIndepSet A P := by
    rw [iIndepSet_iff_meas_biInter hAm]
    intro s
    refine hind.meas_biInter (m := fun _ => inferInstance) (fun i _ => ?_)
    exact ⟨B i, hBm i, rfl⟩
  have hsum : ∑' n, P (A n) = ⊤ := by
    simp_rw [hPA]; exact tsum_tail_eq_top hmom hK'pos
  have h1 := measure_limsup_eq_one hAm hind' hsum
  have hlim : limsup A atTop = ⋂ n : ℕ, ⋃ i, ⋃ (_ : n ≤ i), A i := by
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, ge_iff_le]
  have hlimm : MeasurableSet (limsup A atTop) := by
    rw [hlim]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hAm i
  have h2 : ∀ᵐ ω ∂P, ω ∈ limsup A atTop := by
    rw [ae_iff]
    have : P {ω | ¬ ω ∈ limsup A atTop} = 0 := by
      rw [← compl_def, measure_compl (hlimm) (measure_ne_top _ _), h1]; simp
    exact this
  filter_upwards [h2] with ω hω
  rw [hlim, Set.mem_iInter] at hω
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hnω⟩ := by
    have := hω N
    simpa [Set.mem_iUnion] using this
  refine ⟨n, hn, ?_⟩
  have : K' * Real.sqrt n < ‖X n ω‖ := hnω
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) this

/-- **T_N.**  `E‖X‖² = ∞` implies `limsup L_n/√n = ∞` a.s. (for every `K`, `L_n > K √n` i.o.). -/
theorem not_bounded_of_infinite_second_moment {μ : Measure Pt} [IsProbabilityMeasure μ]
    (hmom : ¬ Integrable (fun x : Pt => ‖x‖ ^ (2 : ℕ)) μ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (K : ℝ) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      K * Real.sqrt n < euclidTourLength (fun i : Fin n => X i ω) := by
  filter_upwards [ae_frequently_norm_gt hmom (|K| + 1) P X hX hind hlaw] with ω hω
  have hev : ∀ᶠ n : ℕ in atTop, |K| + 2 * ‖X 0 ω‖ < (|K| + 2) * Real.sqrt n := by
    have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have := (ht.const_mul_atTop (show (0:ℝ) < |K| + 2 by positivity)).eventually_gt_atTop
      (|K| + 2 * ‖X 0 ω‖)
    exact this
  have hmain : ∃ᶠ n : ℕ in atTop, K * Real.sqrt ((n + 1 : ℕ) : ℝ) <
      euclidTourLength (fun i : Fin (n + 1) => X i ω) := by
    refine (hω.and_eventually hev).mono ?_
    rintro n ⟨h1, h2⟩
    have hd := two_mul_euclidDist_le_euclidTourLength (fun i : Fin (n + 1) => X i ω)
      (Fin.last n) 0
    have hn := norm_sub_le_euclidDist (X n ω) (X 0 ω)
    have htri : ‖X n ω‖ - ‖X 0 ω‖ ≤ ‖X n ω - X 0 ω‖ := norm_sub_norm_le _ _
    simp only [Fin.val_last, Fin.val_zero] at hd
    have hs : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt n + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ)]
    have hK1 : K * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |K| * (Real.sqrt n + 1) := by
      calc K * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ |K| * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg K)
    nlinarith [abs_nonneg K, norm_nonneg (X 0 ω), Real.sqrt_nonneg (n : ℝ)]
  have ht : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  exact ht.frequently (p := fun m : ℕ => K * Real.sqrt m <
      euclidTourLength (fun i : Fin m => X i ω)) hmain

end

end Dens

end BHHLean
