import BHHLean.Tail.Tail

/-!
# T1 §3.4 (S0'): complete convergence of `L_n/√n` (`docs/proofs/T1_tail.md`)

For a law `μ` on the unit square and `β` with `E L_n/√n → β` (`hβ`; `β` is `bhh_existence`'s constant
for uniform, `β ∫√f` for a density, see `Tail.Instances`):

* `prob_dev_le_fourth`: Markov with S0, `P(|L_n/√n - β| > ε) ≤ 163840/(ε⁴ n²)` for large `n`;
* `prob_dev_le_exp` (S1 corollary): `P(...) ≤ 4 · 2^(-ε√n/14)` for large `n`;
* `summable_prob_dev` / `tsum_prob_dev_lt_top` (**S0'**): `∑ₙ P(|L_n/√n - β| > ε) < ∞`.  Probabilities
  are of a probability measure, so the real and `ENNReal` forms are both junk-free;
* `ae_tendsto_array`: for ANY array `X n : Ω → (Fin n → Pt)` with `X n ~ μ^n` (no nesting, no
  independence across `n`), `L(X n)/√n → β` a.s. (first Borel-Cantelli).

All declarations proved (see SKELETON_T.md).
-/

open MeasureTheory Filter Topology

namespace BHHLean

namespace Tail

noncomputable section

/-- Markov with S0 for the centred length: `μ^n(t < |a|) ≤ 10240/t⁴`. -/
theorem markov_cen (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => μ).real {x | t < |cen μ n x|} ≤ 10240 / t ^ 4 := by
  set π := Measure.pi fun _ : Fin n => μ
  have hm : Measurable (fun x : Fin n → Pt => cen μ n x) :=
    (measurable_euclidTourLength n).sub measurable_const
  have hint : Integrable (fun x => cen μ n x ^ 4) π := by
    refine Integrable.of_bound (C := (n * Real.sqrt 2 + |Dens.lawTour μ n|) ^ 4)
      (hm.pow_const 4).aestronglyMeasurable ?_
    filter_upwards [Dens.ae_mem_unitSquare_pi_gen μ hμ n] with x hx
    have h1 := euclidTourLength_le_mul_sqrt_two x hx
    have h0 := euclidTourLength_nonneg x
    have hb : |cen μ n x| ≤ n * Real.sqrt 2 + |Dens.lawTour μ n| := by
      unfold cen
      calc |euclidTourLength x - Dens.lawTour μ n| ≤ |euclidTourLength x| + |Dens.lawTour μ n| :=
            abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg h0]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc cen μ n x ^ 4 = |cen μ n x| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hb 4
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := π) (f := fun x => cen μ n x ^ 4)
    (Filter.Eventually.of_forall fun x => by positivity) hint (t ^ 4)
  have hS := fourth_moment_le μ hμ hn
  have hsub : π.real {x | t < |cen μ n x|} ≤ π.real {x | t ^ 4 ≤ cen μ n x ^ 4} := by
    refine measureReal_mono (fun x hx => ?_)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    calc t ^ 4 ≤ |cen μ n x| ^ 4 := pow_le_pow_left₀ ht.le hx.le 4
      _ = cen μ n x ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have ht4 : 0 < t ^ 4 := by positivity
  rw [le_div_iff₀ ht4]
  nlinarith [hM, hS, hsub, measureReal_nonneg (μ := π) (s := {x | t < |cen μ n x|})]

/-- Deviation set containment: if `|E L_n/√n - β| ≤ ε/2` then
`{ε < |L/√n - β|} ⊆ {ε√n/2 < |a|}`. -/
theorem dev_subset (μ : Measure Pt) {n : ℕ} (hn : 1 ≤ n) {β ε : ℝ}
    (h : |Dens.lawTour μ n / Real.sqrt n - β| ≤ ε / 2) :
    {x : Fin n → Pt | ε < |euclidTourLength x / Real.sqrt n - β|} ⊆
      {x | ε * Real.sqrt n / 2 < |cen μ n x|} := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : euclidTourLength x / Real.sqrt n - β =
      cen μ n x / Real.sqrt n + (Dens.lawTour μ n / Real.sqrt n - β) := by
    unfold cen; ring
  have h2 := abs_add_le (cen μ n x / Real.sqrt n) (Dens.lawTour μ n / Real.sqrt n - β)
  rw [← e] at h2
  rw [abs_div, abs_of_pos hs] at h2
  have : ε / 2 < |cen μ n x| / Real.sqrt n := by linarith
  rw [lt_div_iff₀ hs] at this
  linarith

/-- T1 §3.4: Markov with S0.  For `ε > 0` there is `n₀` with, for `n ≥ n₀`,
`P(|L_n/√n - β| > ε) ≤ 163840/(ε⁴ n²)`. -/
theorem prob_dev_le_fourth (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)) / Real.sqrt n)
      atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (Measure.pi fun _ : Fin n => μ).real {x | ε < |euclidTourLength x / Real.sqrt n - β|} ≤
        163840 / (ε ^ 4 * (n : ℝ) ^ 2) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hβ (ε / 2) (by positivity)
  refine ⟨max N 2, le_max_right _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have h := (hN n hnN).le
  rw [Real.dist_eq] at h
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  refine (measureReal_mono (dev_subset μ (by omega) h) (measure_ne_top _ _)).trans ?_
  refine (markov_cen μ hμ hn2 (by positivity)).trans (le_of_eq ?_)
  have h4 : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have : (n : ℝ) ≠ 0 := by positivity
  rw [div_pow, mul_pow, h4]
  field_simp
  norm_num

/-- T1 §1 (S1 corollary): `P(|L_n/√n - β| > ε) ≤ 4 · 2^(-ε√n/14)` for large `n`. -/
theorem prob_dev_le_exp (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)) / Real.sqrt n)
      atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (Measure.pi fun _ : Fin n => μ).real {x | ε < |euclidTourLength x / Real.sqrt n - β|} ≤
        4 * (2 : ℝ) ^ (-(ε * Real.sqrt n) / 14) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hβ (ε / 2) (by positivity)
  refine ⟨max N 2, le_max_right _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have h := (hN n hnN).le
  rw [Real.dist_eq] at h
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hsub : {x : Fin n → Pt | ε * Real.sqrt n / 2 < |cen μ n x|} ⊆
      {x | ε * Real.sqrt n / 2 ≤ |cen μ n x|} := fun x (hx : ε * Real.sqrt n / 2 < |cen μ n x|) =>
        show ε * Real.sqrt n / 2 ≤ |cen μ n x| from le_of_lt hx
  refine (measureReal_mono ((dev_subset μ (by omega) h).trans hsub) (measure_ne_top _ _)).trans ?_
  refine (tail_le μ hμ hn2 (by positivity)).trans (le_of_eq ?_)
  congr 2
  ring

/-- **S0' (complete convergence), real form.**  `∑ₙ P(|L_n/√n - β| > ε) < ∞` for every `ε > 0`. -/
theorem summable_prob_dev (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)) / Real.sqrt n)
      atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ =>
      (Measure.pi fun _ : Fin n => μ).real {x | ε < |euclidTourLength x / Real.sqrt n - β|} := by
  obtain ⟨n₀, -, h⟩ := prob_dev_le_fourth μ hμ hβ hε
  have hg : Summable fun n : ℕ => 163840 / ε ^ 4 * (1 / ((n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n hn hn0
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine (h n hn).trans (le_of_eq ?_)
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **S0' (complete convergence), `ENNReal` form** of `summable_prob_dev`. -/
theorem tsum_prob_dev_lt_top (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)) / Real.sqrt n)
      atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ, (Measure.pi fun _ : Fin n => μ) {x | ε < |euclidTourLength x / Real.sqrt n - β|} < ⊤ := by
  have hs := summable_prob_dev μ hμ hβ hε
  have : ∀ n : ℕ, (Measure.pi fun _ : Fin n => μ) {x | ε < |euclidTourLength x / Real.sqrt n - β|} =
      ENNReal.ofReal ((Measure.pi fun _ : Fin n => μ).real
        {x | ε < |euclidTourLength x / Real.sqrt n - β|}) := fun n =>
    (ofReal_measureReal (measure_ne_top _ _)).symm
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
  exact ENNReal.ofReal_lt_top

/-- **S0', array form** (T1 §1, §3.4).  For ANY probability space and ANY array
`X n : Ω → (Fin n → Pt)` of measurable maps with `X n ~ μ^n` (no nesting, no independence between
different `n`): `L(X n)/√n → β` a.s.  First Borel-Cantelli (`measure_limsup_atTop_eq_zero`) over
`ε = 1/j` and `summable_prob_dev`. -/
theorem ae_tendsto_array (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, euclidTourLength x ∂(Measure.pi fun _ : Fin n => μ)) / Real.sqrt n)
      atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ∀ n : ℕ, Ω → (Fin n → Pt)) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, P.map (X n) = Measure.pi fun _ : Fin n => μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (X n ω) / Real.sqrt n) atTop (𝓝 β) := by
  have hset : ∀ n (j : ℕ), MeasurableSet {x : Fin n → Pt |
      1 / ((j : ℝ) + 1) < |euclidTourLength x / Real.sqrt n - β|} :=
    fun n j => measurableSet_lt measurable_const
      (((measurable_euclidTourLength n).div_const _).sub_const _).abs
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ¬ (1 / ((j : ℝ) + 1) < |euclidTourLength (X n ω) / Real.sqrt n - β|) := by
    intro j
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hT := tsum_prob_dev_lt_top μ hμ hβ hε
    refine ae_eventually_notMem (s := fun n => {ω | 1 / ((j : ℝ) + 1) <
      |euclidTourLength (X n ω) / Real.sqrt n - β|}) ?_
    have : ∀ n, P {ω | 1 / ((j : ℝ) + 1) < |euclidTourLength (X n ω) / Real.sqrt n - β|} =
        (Measure.pi fun _ : Fin n => μ) {x | 1 / ((j : ℝ) + 1) <
          |euclidTourLength x / Real.sqrt n - β|} := by
      intro n
      rw [← hlaw n, Measure.map_apply (hX n) (hset n j)]
      rfl
    simp_rw [this]
    exact hT.ne
  rw [← ae_all_iff] at hj
  filter_upwards [hj] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have := hN n hn
  push Not at this
  linarith

end

end Tail

end BHHLean
