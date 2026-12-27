import BHHLean.ClarkEvans.Var
import BHHLean.ClarkEvans.Sandwich
import BHHLean.AlmostSure

/-!
# Clark–Evans, almost sure and `L²` convergence from the expectation limit (C1 §2.5, §4 `AS`)

Mirror of `AlmostSure.lean` (`ae_tendsto_of_expectation_limit`, `tendsto_L2_of_expectation_limit`) with
three differences: (1) Chebyshev along `k²` is stated for an abstract family `fₙ` with bounded
variance (generalising `ae_tendsto_div_k_sq`); (2) `N` is not monotone, so the between-squares step
uses `W_k = ∑_{l∈[k²,(k+1)²)} Dˡ` (`2k+1` terms) with Cauchy–Schwarz (NOT Minkowski):
`E W_k² ≤ (2k+1) ∑ 48/l ≤ 432`, Borel–Cantelli, then `Sandwich`; (3) `Dˡ = d₂(X_l; X_{<l})`
has `E (Dˡ)² ≤ 48/l` since `(X_l; X_{<l}) ∼ nnLaw l`.  Blocks start at `k² ≥ 4`, so `l ≥ 2` (C1
pitfall 2).  Hypotheses as in `IsBHHConstant`, with `hlaw` in the `unitSquareMeasure` form.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

noncomputable section

/-- Abstract Chebyshev + Borel–Cantelli: if `P(ε k ≤ |g_k|) ≤ M/(εk)²` for all `ε > 0`, `k ≥ 2`,
then `g_k / k → 0` a.s. -/
theorem ae_tendsto_div_zero_of_cheb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : ℕ → Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * k ≤ |g k ω|} ≤ ENNReal.ofReal (M / (ε * k) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => g k ω / k) atTop (𝓝 0) := by
  have hε : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |g (k + 2) ω| < 1 / ((j : ℝ) + 1) * ((k + 2 : ℕ) : ℝ) := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hsum : Summable (fun k : ℕ => M / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)) := by
      refine (Summable.mul_left _ ?_)
      have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        (add_left_injective 2)
      refine this.congr fun k => ?_
      simp
    have := ae_eventually_notMem (μ := P)
      (s := fun k : ℕ => {ω | ε * ((k + 2 : ℕ) : ℝ) ≤ |g (k + 2) ω|})
      (by
        refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal (M / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)))
          ?_ (tsum_le_tsum fun k => ?_)
        · rw [← ENNReal.ofReal_tsum_of_nonneg ?_ hsum]
          · exact ENNReal.ofReal_ne_top
          · intro k; positivity
        · refine (cheb ε hj (k + 2) (by omega)).trans (le_of_eq ?_)
          congr 1
          push_cast
          field_simp)
    filter_upwards [this] with ω hω
    filter_upwards [hω] with k hk
    simpa using hk
  have hall := ae_all_iff.2 hε
  filter_upwards [hall] with ω hω
  rw [← tendsto_add_atTop_iff_nat 2]
  rw [Metric.tendsto_atTop]
  intro ε hε0
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
  refine ⟨N, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
  refine (hN k hk).trans ?_
  exact mul_lt_mul_of_pos_right hj hk0

/-- **Chebyshev along `n = k²`** for any family `fₙ` with `Var fₙ ≤ V` and `E fₙ/√n → β`. -/
theorem ae_tendsto_div_k_sq_of_variance {f : ∀ n : ℕ, (Fin n → Pt) → ℝ} {V β : ℝ}
    (hf : ∀ n, Measurable (f n)) (hL : ∀ n, MemLp (f n) 2 (unitSquarePi n))
    (hV : ∀ n, 3 ≤ n → variance (f n) (unitSquarePi n) ≤ V)
    (hβ : Tendsto (fun n : ℕ => (∫ x, f n x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => f (k ^ 2) (fun i : Fin (k ^ 2) => X i ω) / k)
      atTop (𝓝 β) := by
  have hF : ∀ k : ℕ, Measurable (fun ω (i : Fin (k ^ 2)) => X i ω) :=
    fun k => measurable_pi_iff.2 (fun i => hX i)
  have hV0 : 0 ≤ V := le_trans (variance_nonneg _ _) (hV 3 le_rfl)
  have cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * k ≤ |f (k ^ 2) (fun i : Fin (k ^ 2) => X i ω) - ∫ x, f (k ^ 2) x ∂(unitSquarePi (k ^ 2))|}
        ≤ ENNReal.ofReal (V / (ε * k) ^ 2) := by
    intro ε hε k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hset : {ω | ε * k ≤ |f (k ^ 2) (fun i : Fin (k ^ 2) => X i ω)
          - ∫ x, f (k ^ 2) x ∂(unitSquarePi (k ^ 2))|} =
        (fun ω (i : Fin (k ^ 2)) => X i ω) ⁻¹'
          {x | ε * k ≤ |f (k ^ 2) x - ∫ y, f (k ^ 2) y ∂(unitSquarePi (k ^ 2))|} := rfl
    have hm : MeasurableSet {x : Fin (k ^ 2) → Pt |
        ε * k ≤ |f (k ^ 2) x - ∫ y, f (k ^ 2) y ∂(unitSquarePi (k ^ 2))|} :=
      measurableSet_le measurable_const
        ((hf _).sub measurable_const).abs
    rw [hset, ← Measure.map_apply (hF k) hm, map_firstN_eq P X hX hind hlaw]
    refine (meas_ge_le_variance_div_sq (hL _) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right (hV _ ?_) (by positivity)
    nlinarith [(by omega : 2 ≤ k)]
  have h0 := ae_tendsto_div_zero_of_cheb P
    (fun k ω => f (k ^ 2) (fun i : Fin (k ^ 2) => X i ω) - ∫ x, f (k ^ 2) x ∂(unitSquarePi (k ^ 2)))
    V hV0 cheb
  filter_upwards [h0] with ω hω
  have hβ' : Tendsto (fun k : ℕ => (∫ x, f (k ^ 2) x ∂(unitSquarePi (k ^ 2))) / (k : ℝ))
      atTop (𝓝 β) := by
    have hk : Tendsto (fun k : ℕ => k ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    refine (hβ.comp hk).congr fun k => ?_
    simp only [Function.comp]
    rw [show (((k ^ 2 : ℕ)) : ℝ) = (k : ℝ) ^ 2 by push_cast; ring, Real.sqrt_sq (by positivity)]
  have := hω.add hβ'
  rw [zero_add] at this
  refine this.congr fun k => ?_
  ring

/-- **Law of `(X_l; X_{<l})`** is `nnLaw l` (independence of `X_l` from `(X_i)_{i<l}`, `map_firstN_eq`). -/
theorem map_second_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) (l : ℕ) :
    P.map (fun ω => (X l ω, fun i : Fin l => X i ω)) = nnLaw l := by
  have hdisj : Disjoint ({l} : Finset ℕ) (Finset.range l) := by simp
  have h1 := hind.indepFun_finset {l} (Finset.range l) hdisj hX
  have hl : l ∈ ({l} : Finset ℕ) := by simp
  have hφ : Measurable (fun g : ↥({l} : Finset ℕ) → Pt => g ⟨l, hl⟩) := measurable_pi_apply _
  have hψ : Measurable (fun g : ↥(Finset.range l) → Pt => fun i : Fin l => g ⟨i, by simp⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h2 := h1.comp (φ := fun g : ({l} : Finset ℕ) → Pt => g ⟨l, hl⟩)
    (ψ := fun g : ↥(Finset.range l) → Pt => fun i : Fin l => g ⟨i, by simp⟩)
    hφ hψ
  have hXl : AEMeasurable (X l) P := (hX l).aemeasurable
  have hV : AEMeasurable (fun ω (i : Fin l) => X i ω) P :=
    (measurable_pi_iff.2 fun i : Fin l => hX i).aemeasurable
  have := (indepFun_iff_map_prod_eq_prod_map_map hXl hV).1 h2
  unfold nnLaw
  rw [← hlaw l, ← map_firstN_eq P X hX hind hlaw l]
  exact this

/-- `E (Dˡ)² ≤ 48/l` for `Dˡ = d₂(X_l; X_{<l})`, `l ≥ 2` (`map_second_eq` and `integral_nn2To_sq_le`). -/
theorem integral_second_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) {l : ℕ} (hl : 2 ≤ l) :
    ∫ ω, nn2To (X l ω) (fun i : Fin l => X i ω) ^ 2 ∂P ≤ 48 / l := by
  have hm : Measurable (fun ω => (X l ω, fun i : Fin l => X i ω)) :=
    (hX l).prodMk (measurable_pi_iff.2 fun i => hX i)
  have hmeas : Measurable (fun p : Pt × (Fin l → Pt) => nn2To p.1 p.2 ^ 2) :=
    (measurable_nn2To l).pow_const 2
  have := integral_map (μ := P) hm.aemeasurable hmeas.aestronglyMeasurable
  rw [map_second_eq P X hX hind hlaw l] at this
  rw [show (∫ ω, nn2To (X l ω) (fun i : Fin l => X i ω) ^ 2 ∂P) = _ from this.symm]
  exact integral_nn2To_sq_le l hl

/-- **Block sums.** For measurable `Dˡ ≥ 0` with `E (Dˡ)² ≤ C/l` (`l ≥ 2`), a.s.
`(∑_{l∈[k²,(k+1)²)} Dˡ)/k → 0`. -/
theorem ae_tendsto_block_sum_div {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ} {C : ℝ} (hDm : ∀ l, Measurable (D l))
    (hD0 : ∀ l ω, 0 ≤ D l ω) (hDi : ∀ l, Integrable (fun ω => D l ω ^ 2) P)
    (hD : ∀ l, 2 ≤ l → ∫ ω, D l ω ^ 2 ∂P ≤ C / l) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), D l ω) / k)
      atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    have h1 := hD 2 le_rfl
    have h2 : 0 ≤ ∫ ω, D 2 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have : 0 ≤ C / ((2 : ℕ) : ℝ) := h2.trans h1
    have h3 : (((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [h3] at this
    linarith
  set W : ℕ → Ω → ℝ := fun k ω => ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), D l ω with hW
  have hWm : ∀ k, Measurable (W k) := fun k => Finset.measurable_sum _ fun l _ => hDm l
  have hW0 : ∀ k ω, 0 ≤ W k ω := fun k ω => Finset.sum_nonneg fun l _ => hD0 l ω
  have hcs : ∀ k ω, W k ω ^ 2 ≤ (2 * k + 1 : ℝ) *
      ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), D l ω ^ 2 := by
    intro k ω
    have := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (k ^ 2) ((k + 1) ^ 2)) (f := fun l => D l ω)
    simp only [Nat.card_Ico] at this
    have hc : (((k + 1) ^ 2 - k ^ 2 : ℕ) : ℝ) = 2 * k + 1 := by
      rw [show (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 by
        have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        omega]
      push_cast; ring
    rw [hc] at this
    exact this
  have hsumI : ∀ k, Integrable (fun ω => ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), D l ω ^ 2) P :=
    fun k => integrable_finsetSum _ fun l _ => hDi l
  have hWi : ∀ k, Integrable (fun ω => W k ω ^ 2) P := by
    intro k
    refine ((hsumI k).const_mul (2 * k + 1 : ℝ)).mono' ((hWm k).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hcs k ω
  have hEW : ∀ k : ℕ, 2 ≤ k → ∫ ω, W k ω ^ 2 ∂P ≤ 9 * C := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    calc ∫ ω, W k ω ^ 2 ∂P
        ≤ ∫ ω, (2 * k + 1 : ℝ) * ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), D l ω ^ 2 ∂P :=
          integral_mono (hWi k) ((hsumI k).const_mul _) (fun ω => hcs k ω)
      _ = (2 * k + 1 : ℝ) * ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), ∫ ω, D l ω ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun l _ => hDi l]
      _ ≤ (2 * k + 1 : ℝ) * ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), C / (k : ℝ) ^ 2 := by
          gcongr with l hl
          refine (hD l (by simp at hl; nlinarith [hl.1])).trans ?_
          have hl1 := (Finset.mem_Ico.1 hl).1
          have hl' : ((k : ℝ) ^ 2) ≤ l := by exact_mod_cast hl1
          exact div_le_div_of_nonneg_left hC (by positivity) hl'
      _ = (2 * k + 1 : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * (C / (k : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Ico]
          have : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
            have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
            omega
          rw [this, nsmul_eq_mul]
      _ ≤ 9 * C := by
          push_cast
          rw [show (2 * (k : ℝ) + 1) * ((2 * k + 1) * (C / (k : ℝ) ^ 2)) =
            ((2 * k + 1) / k) ^ 2 * C by field_simp]
          have : (2 * (k : ℝ) + 1) / k ≤ 3 := by
            rw [div_le_iff₀ hk0]; linarith
          have h0 : 0 ≤ (2 * (k : ℝ) + 1) / k := by positivity
          have : ((2 * (k : ℝ) + 1) / k) ^ 2 ≤ 9 := by nlinarith
          nlinarith
  have cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * k ≤ |W k ω|} ≤ ENNReal.ofReal ((9 * C) / (ε * k) ^ 2) := by
    intro ε hε k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hpos : 0 < (ε * k) ^ 2 := by positivity
    have hset : {ω | ε * k ≤ |W k ω|} = {ω | (ε * k) ^ 2 ≤ W k ω ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs]
    rw [hset]
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => W k ω ^ 2)
      (Eventually.of_forall fun ω => sq_nonneg _) (hWi k) ((ε * k) ^ 2)
    rw [← ofReal_measureReal]
    · apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hpos, mul_comm]
      exact hmk.trans (hEW k hk)
  have := ae_tendsto_div_zero_of_cheb P (fun k ω => W k ω) (9 * C) (by positivity) cheb
  exact this


/-- **T-AS (a.s., glue).** If `E N_n/√n → β` then `N(X₀..X_{n-1})/√n → β` a.s.
(Chebyshev along `k²` with `variance_nnSum_le`; blocks with `nnSum_succ_sub_le`,
`integral_second_sq_le`; `tendsto_div_sqrt_of_quasi_monotone` with `w l = 7 d₂(X_l; X_{<l})`). -/
theorem ae_tendsto_nnSum_of_expectation_limit {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => nnSum (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop (𝓝 β) := by
  have h1 := ae_tendsto_div_k_sq_of_variance (f := fun n => fun x : Fin n → Pt => nnSum x) (V := 3600)
    measurable_nnSum memLp_nnSum (fun n hn => variance_nnSum_le n hn) hβ P X hX hind hlaw
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → Ω → ℝ, D = fun l ω => nn2To (X l ω) (fun i : Fin l => X i ω) := ⟨_, rfl⟩
  have hDm : ∀ l, Measurable (D l) := fun l => by
    subst hDdef
    have hm : Measurable (fun ω => (X l ω, fun i : Fin l => X i ω)) :=
      (hX l).prodMk (measurable_pi_iff.2 fun i : Fin l => hX i)
    have := (measurable_nn2To l).comp hm
    exact this
  have hDi : ∀ l, Integrable (fun ω => D l ω ^ 2) P := by
    intro l
    subst hDdef
    have hm : Measurable (fun ω => (X l ω, fun i : Fin l => X i ω)) :=
      (hX l).prodMk (measurable_pi_iff.2 fun i : Fin l => hX i)
    have := (integrable_nn2To_sq l)
    rw [← map_second_eq P X hX hind hlaw l] at this
    have h3 := (integrable_map_measure ((measurable_nn2To l).pow_const 2).aestronglyMeasurable
      hm.aemeasurable).1 this
    exact h3
  have h2 := ae_tendsto_block_sum_div P (D := D) (C := 48) hDm
    (fun l ω => by subst hDdef; exact nn2To_nonneg _ _) hDi
    (fun l hl => by subst hDdef; exact integral_second_sq_le P X hX hind hlaw hl)
  filter_upwards [h1, h2] with ω h1ω h2ω
  refine tendsto_div_sqrt_of_quasi_monotone (ℓ := fun n => nnSum (fun i : Fin n => X i ω))
    (w := fun l => 7 * D l ω) (fun l => by have := nn2To_nonneg (X l ω) (fun i : Fin l => X i ω); subst hDdef; linarith)
    (fun l hl => by subst hDdef; exact nnSum_succ_sub_le (fun i => X i ω) hl) h1ω ?_
  have := h2ω.const_mul 7
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  rw [← Finset.mul_sum]; ring

/-- **T-L2 (glue).** `E (N_n/√n - β)² ≤ 2V/n + 2 (E N_n/√n - β)² → 0` with `V = 3600`
(same algebra as `tendsto_L2_of_expectation_limit`, `variance_nnSum_le`, `map_firstN_eq`). -/
theorem tendsto_L2_nnSum_of_expectation_limit {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => (∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (nnSum (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) atTop (𝓝 0) := by
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 3 ≤ n →
      ∫ ω, (nnSum (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P ≤
        2 * 3600 / n + 2 * ((∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n - β) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    have hs2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hmeas : Measurable (fun x : Fin n → Pt => (nnSum x / Real.sqrt (n : ℝ) - β) ^ 2) :=
      (((measurable_nnSum n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq P X hX hind hlaw n] at hmap
    rw [show (∫ ω, (nnSum (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) =
      ∫ x, (nnSum x / Real.sqrt (n : ℝ) - β) ^ 2 ∂(unitSquarePi n) from hmap.symm]
    set π := unitSquarePi n
    set a := ∫ x, nnSum x ∂π with ha
    have hL := memLp_nnSum n
    have hI1 : Integrable (fun x : Fin n → Pt => (nnSum x / Real.sqrt (n : ℝ) - β) ^ 2) π :=
      (by
        have h5 : MemLp (fun x : Fin n → Pt => (Real.sqrt (n : ℝ))⁻¹ * nnSum x - β) 2 π :=
          (hL.const_mul (Real.sqrt (n : ℝ))⁻¹).sub (memLp_const β)
        have h6 : MemLp (fun x : Fin n → Pt => nnSum x / Real.sqrt (n : ℝ) - β) 2 π := by
          simpa [div_eq_inv_mul] using h5
        exact h6.integrable_sq)
    have hI2 : Integrable (fun x : Fin n → Pt => (nnSum x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (nnSum x - a) ^ 2 ∂π = variance (fun x => nnSum x) π := by
      rw [variance_eq_integral (measurable_nnSum n).aemeasurable]
    calc ∫ x, (nnSum x / Real.sqrt (n : ℝ) - β) ^ 2 ∂π
        ≤ ∫ x, (2 / (n : ℝ) * (nnSum x - a) ^ 2 + 2 * (a / Real.sqrt n - β) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : nnSum x / Real.sqrt (n : ℝ) - β =
              (nnSum x - a) / Real.sqrt n + (a / Real.sqrt n - β) := by ring
          rw [this]
          have h3 : ((nnSum x - a) / Real.sqrt n) ^ 2 =
              (nnSum x - a) ^ 2 / n := by rw [div_pow, hs2]
          have h4 : 2 / (n : ℝ) * (nnSum x - a) ^ 2 =
              2 * ((nnSum x - a) / Real.sqrt n) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((nnSum x - a) / Real.sqrt n - (a / Real.sqrt n - β))]
      _ = 2 / (n : ℝ) * variance (fun x => nnSum x) π + 2 * (a / Real.sqrt n - β) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have := variance_nnSum_le n hn
          have h2 : 2 / (n : ℝ) * variance (fun x => nnSum x) π ≤ 2 / (n : ℝ) * 3600 :=
            mul_le_mul_of_nonneg_left this (by positivity)
          calc _ ≤ 2 / (n : ℝ) * 3600 + 2 * (a / Real.sqrt n - β) ^ 2 := by linarith
            _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * 3600 / n +
      2 * ((∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * 3600 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ =>
        2 * ((∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
      have := ((hβ.sub_const β).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn using key n hn

end

end BHHLean
