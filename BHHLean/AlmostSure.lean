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
  have h1 : iIndepFun (fun (i : Fin n) => X i) P := hind.precomp Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (f := fun (i : Fin n) => X i)
    (fun i => (hX i).aemeasurable)).1 h1
  refine h2.trans ?_
  unfold unitSquarePi
  congr 1
  ext i : 1
  exact hlaw i

/-- **Monotone sandwich (pure analysis).** `ℓ` monotone, `≥ 0`, `ℓ(k²)/k → β` ⟹ `ℓ n/√n → β`
(`ℓ(k²)/(k+1) ≤ ℓ n/√n ≤ ℓ((k+1)²)/k` for `k² ≤ n < (k+1)²`). -/
theorem tendsto_div_sqrt_of_monotone_sq {ℓ : ℕ → ℝ} (hmono : Monotone ℓ) (hnn : ∀ n, 0 ≤ ℓ n)
    {β : ℝ} (h : Tendsto (fun k : ℕ => ℓ (k ^ 2) / k) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ℓ n / Real.sqrt n) atTop (𝓝 β) := by
  have hk : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have h1 : Tendsto (fun k : ℕ => ℓ ((k + 1) ^ 2) / (k + 1 : ℕ)) atTop (𝓝 β) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hr' : Tendsto (fun k : ℕ => (k : ℝ) / (k + 1)) atTop (𝓝 1) := by
    have := hr.inv₀ one_ne_zero
    simpa using this
  have hup : Tendsto (fun k : ℕ => ℓ ((k + 1) ^ 2) / k) atTop (𝓝 β) := by
    have := h1.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hlo : Tendsto (fun k : ℕ => ℓ (k ^ 2) / (k + 1 : ℝ)) atTop (𝓝 β) := by
    have := h.mul hr'
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hup' := hup.comp hk
  have hlo' := hlo.comp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hup' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    set k := Nat.sqrt n with hkdef
    have hkn : k * k ≤ n := Nat.sqrt_le n
    have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hs : Real.sqrt n < (k : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast (by nlinarith : n < (k + 1) ^ 2)
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    calc ℓ (k ^ 2) / ((k : ℝ) + 1) ≤ ℓ (k ^ 2) / Real.sqrt n :=
          div_le_div_of_nonneg_left (hnn _) hs0 hs.le
      _ ≤ ℓ n / Real.sqrt n :=
          div_le_div_of_nonneg_right (hmono (by nlinarith)) hs0.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    set k := Nat.sqrt n with hkdef
    have hkn : k * k ≤ n := Nat.sqrt_le n
    have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hk0 : 0 < k := Nat.sqrt_pos.2 hn
    have hs : (k : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast (by nlinarith : k ^ 2 ≤ n)
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    calc ℓ n / Real.sqrt n ≤ ℓ ((k + 1) ^ 2) / Real.sqrt n :=
          div_le_div_of_nonneg_right (hmono (by nlinarith)) (Real.sqrt_nonneg _)
      _ ≤ ℓ ((k + 1) ^ 2) / k :=
          div_le_div_of_nonneg_left (hnn _) hk0' hs

/-- **A.s. convergence along `n = k²`** (Chebyshev with `Var L_{k²} ≤ V` from T2, summable
`V/(ε² k²)`, `measure_limsup_atTop_eq_zero`, `ε = 1/j`). -/
theorem ae_tendsto_div_k_sq {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = unitSquareMeasure) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / k)
      atTop (𝓝 β) := by
  obtain ⟨V, hV, hVar⟩ := variance_euclidTourLength_le
  have hF : ∀ k : ℕ, Measurable (fun ω (i : Fin (k ^ 2)) => X i ω) :=
    fun k => measurable_pi_iff.2 (fun i => hX i)
  -- Chebyshev
  have cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * k ≤ |euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - expectedTourLength (k ^ 2)|}
        ≤ ENNReal.ofReal (V / (ε * k) ^ 2) := by
    intro ε hε k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hset : {ω | ε * k ≤ |euclidTourLength (fun i : Fin (k ^ 2) => X i ω)
          - expectedTourLength (k ^ 2)|} =
        (fun ω (i : Fin (k ^ 2)) => X i ω) ⁻¹'
          {x | ε * k ≤ |euclidTourLength x - ∫ y, euclidTourLength y ∂(unitSquarePi (k ^ 2))|} := rfl
    have hm : MeasurableSet {x : Fin (k ^ 2) → Pt |
        ε * k ≤ |euclidTourLength x - ∫ y, euclidTourLength y ∂(unitSquarePi (k ^ 2))|} :=
      measurableSet_le measurable_const
        ((measurable_euclidTourLength _).sub measurable_const).abs
    rw [hset, ← Measure.map_apply (hF k) hm, map_firstN_eq P X hX hind hlaw]
    refine (meas_ge_le_variance_div_sq (memLp_euclidTourLength _) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right (hVar _ ?_) (by positivity)
    nlinarith [(by omega : 2 ≤ k)]
  have hε : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - expectedTourLength ((k + 2) ^ 2)|
        < 1 / ((j : ℝ) + 1) * ((k + 2 : ℕ) : ℝ) := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hsum : Summable (fun k : ℕ => V / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)) := by
      refine (Summable.mul_left _ ?_)
      have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        (add_left_injective 2)
      refine this.congr fun k => ?_
      simp
    have := ae_eventually_notMem (μ := P)
      (s := fun k : ℕ => {ω | ε * ((k + 2 : ℕ) : ℝ) ≤
        |euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - expectedTourLength ((k + 2) ^ 2)|})
      (by
        refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal (V / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)))
          ?_ (tsum_le_tsum fun k => ?_)
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
          exact ENNReal.ofReal_ne_top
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
  have h0 : Tendsto (fun k : ℕ =>
      (euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - expectedTourLength ((k + 2) ^ 2))
        / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε0
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
    refine ⟨N, fun k hk => ?_⟩
    have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
    refine (hN k hk).trans ?_
    exact mul_lt_mul_of_pos_right hj hk0
  have hβ' : Tendsto (fun k : ℕ => expectedTourLength ((k + 2) ^ 2) / ((k + 2 : ℕ) : ℝ))
      atTop (𝓝 β) := by
    have hk : Tendsto (fun k : ℕ => (k + 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp (tendsto_add_atTop_nat 2)
    refine (hβ.comp hk).congr fun k => ?_
    simp only [Function.comp]
    rw [show (((k + 2) ^ 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) ^ 2 by push_cast; ring,
      Real.sqrt_sq (by positivity)]
  have := h0.add hβ'
  rw [zero_add] at this
  refine this.congr fun k => ?_
  ring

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
  obtain ⟨V, hV, hVar⟩ := variance_euclidTourLength_le
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P ≤
        2 * V / n + 2 * (expectedTourLength n / Real.sqrt n - β) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    have hs2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hmeas : Measurable (fun x : Fin n → Pt => (euclidTourLength x / Real.sqrt (n : ℝ) - β) ^ 2) :=
      (((measurable_euclidTourLength n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq P X hX hind hlaw n] at hmap
    rw [show (∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β) ^ 2 ∂P) =
      ∫ x, (euclidTourLength x / Real.sqrt (n : ℝ) - β) ^ 2 ∂(unitSquarePi n) from hmap.symm]
    set π := unitSquarePi n
    set a := expectedTourLength n with ha
    have hL := memLp_euclidTourLength n
    have hI1 : Integrable (fun x : Fin n → Pt => (euclidTourLength x / Real.sqrt (n : ℝ) - β) ^ 2) π :=
      (by
        have h5 : MemLp (fun x : Fin n → Pt => (Real.sqrt (n : ℝ))⁻¹ * euclidTourLength x - β) 2 π :=
          (hL.const_mul (Real.sqrt (n : ℝ))⁻¹).sub (memLp_const β)
        have h6 : MemLp (fun x : Fin n → Pt => euclidTourLength x / Real.sqrt (n : ℝ) - β) 2 π := by
          simpa [div_eq_inv_mul] using h5
        exact h6.integrable_sq)
    have hI2 : Integrable (fun x : Fin n → Pt => (euclidTourLength x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (euclidTourLength x - a) ^ 2 ∂π = variance (fun x => euclidTourLength x) π := by
      rw [variance_eq_integral (measurable_euclidTourLength n).aemeasurable]; rfl
    calc ∫ x, (euclidTourLength x / Real.sqrt (n : ℝ) - β) ^ 2 ∂π
        ≤ ∫ x, (2 / (n : ℝ) * (euclidTourLength x - a) ^ 2 + 2 * (a / Real.sqrt n - β) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : euclidTourLength x / Real.sqrt (n : ℝ) - β =
              (euclidTourLength x - a) / Real.sqrt n + (a / Real.sqrt n - β) := by ring
          rw [this]
          have h3 : ((euclidTourLength x - a) / Real.sqrt n) ^ 2 =
              (euclidTourLength x - a) ^ 2 / n := by rw [div_pow, hs2]
          have h4 : 2 / (n : ℝ) * (euclidTourLength x - a) ^ 2 =
              2 * ((euclidTourLength x - a) / Real.sqrt n) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((euclidTourLength x - a) / Real.sqrt n - (a / Real.sqrt n - β))]
      _ = 2 / (n : ℝ) * variance (fun x => euclidTourLength x) π + 2 * (a / Real.sqrt n - β) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have := hVar n hn
          have h2 : 2 / (n : ℝ) * variance (fun x => euclidTourLength x) π ≤ 2 / (n : ℝ) * V :=
            mul_le_mul_of_nonneg_left this (by positivity)
          calc _ ≤ 2 / (n : ℝ) * V + 2 * (a / Real.sqrt n - β) ^ 2 := by linarith
            _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * V / n + 2 * (expectedTourLength n / Real.sqrt n - β) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * V / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (expectedTourLength n / Real.sqrt n - β) ^ 2) atTop (𝓝 0) := by
      have := ((hβ.sub_const β).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn using key n hn

end

end BHHLean
