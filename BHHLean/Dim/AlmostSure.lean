import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeom
import BHHLean.Dim.Growth
import BHHLean.Dim.Variance

/-!
# T3_d: almost sure and `L²` convergence from the limit of expectations (D1 §1.9)

SKELETON.  `T1_d` (the limit `β` of `a n/n^α`) is NOT imported here; it enters as the hypothesis
`hβ`, and `Dim.Main` supplies it.  Statements are for an abstract probability space with iid uniform
`X₀, X₁, …` (`Ω : Type*`), exactly the hypotheses of `IsBHHConstant`.

The subsequence stays `n = k²` for ALL `d ≥ 2` (D1 §1.9, checked): Chebyshev with
`Var L_n ≤ V n^((d-2)/d)` gives `P(|L_n - a n| > ε n^α) ≤ V/(ε² n)` because
`(d-2)/d - 2α = -1` EXACTLY (`chebyshev_exponent`), summable along `k²`; the monotone sandwich
needs only `((k+1)/k)^{2α} → 1`.

Pieces (each independent):
* `map_firstN_eq`: law transfer `(X₀..X_{n-1}) ∼ cubePi d n` (proved; generic);
* `chebyshev_exponent`: `n^((d-2)/d) / (n^α)² = 1/n`;
* `tendsto_div_rpow_of_monotone_sq`: deterministic monotone sandwich (pure analysis, any `α ≥ 0`);
* `ae_tendsto_div_k_sq`: Chebyshev + Borel–Cantelli along `n = k²`;
* `ae_tendsto_of_expectation_limit` (a.s., glue, proved from the pieces) and
  `tendsto_L2_of_expectation_limit`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- `L²`-form of the BHH statement in dimension `d` (same hypotheses as `IsBHHConstant`):
`E (L_n/n^α - β)² → 0` for every iid uniform sequence. -/
def IsBHHConstantL2 (d : ℕ) (β : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Pt d),
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = volume.restrict (unitCube d)) →
    Tendsto (fun n : ℕ =>
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ (((d : ℝ) - 1) / d) - β) ^ 2 ∂P)
      atTop (𝓝 0)

/-- **Law transfer.** For iid uniform `X`, the first `n` coordinates have law `cubePi d n`. -/
theorem map_firstN_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = cubeMeasure d) (n : ℕ) :
    P.map (fun ω (i : Fin n) => X i ω) = cubePi d n := by
  have h1 : iIndepFun (fun (i : Fin n) => X i) P := hind.precomp Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (f := fun (i : Fin n) => X i)
    (fun i => (hX i).aemeasurable)).1 h1
  refine h2.trans ?_
  unfold cubePi
  congr 1
  ext i : 1
  exact hlaw i

/-- **The exponent cancellation** (D1 §1.9): `n^((d-2)/d) / (n^α)² = 1/n` for `n ≥ 1`
(`(d-2)/d - 2(d-1)/d = -1`). -/
lemma chebyshev_exponent (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (((d : ℝ) - 2) / d) / ((n : ℝ) ^ alpha d) ^ 2 = 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.rpow_natCast ((n : ℝ) ^ alpha d) 2, ← Real.rpow_mul hn0.le,
    ← Real.rpow_sub hn0]
  have : ((d : ℝ) - 2) / d - alpha d * ((2 : ℕ) : ℝ) = -1 := by
    unfold alpha; push_cast; field_simp; ring
  rw [this, Real.rpow_neg_one, one_div]

/-- **Monotone sandwich (pure analysis).** `α ≥ 0`, `ℓ` monotone, `≥ 0`,
`ℓ(k²)/k^{2α} → β` ⟹ `ℓ n/n^α → β`
(`ℓ(k²)/(k+1)^{2α} ≤ ℓ n/n^α ≤ ℓ((k+1)²)/k^{2α}` for `k² ≤ n < (k+1)²`, and
`((k+1)/k)^{2α} → 1`). -/
lemma sq_rpow_eq {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : (x ^ 2) ^ α = x ^ (2 * α) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num

theorem tendsto_div_rpow_of_monotone_sq {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ → ℝ} (hmono : Monotone ℓ)
    (hnn : ∀ n, 0 ≤ ℓ n) {β : ℝ}
    (h : Tendsto (fun k : ℕ => ℓ (k ^ 2) / (k : ℝ) ^ (2 * α)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ℓ n / (n : ℝ) ^ α) atTop (𝓝 β) := by
  have hk : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have h1 : Tendsto (fun k : ℕ => ℓ ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ (2 * α)) atTop (𝓝 β) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun k : ℕ => (((k : ℝ) + 1) / k) ^ (2 * α)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have : (k : ℝ) ≠ 0 := by positivity
      field_simp
    have h3 := h2.rpow_const (p := 2 * α) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h3
  have hr' : Tendsto (fun k : ℕ => ((k : ℝ) / (k + 1)) ^ (2 * α)) atTop (𝓝 1) := by
    have := hr.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr fun k => ?_
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hup : Tendsto (fun k : ℕ => ℓ ((k + 1) ^ 2) / (k : ℝ) ^ (2 * α)) atTop (𝓝 β) := by
    have := h1.mul hr
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.div_rpow (by positivity) hk0.le]
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by positivity) _
    have h4 : (0 : ℝ) < (k : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hk0 _
    push_cast at this ⊢
    field_simp
  have hlo : Tendsto (fun k : ℕ => ℓ (k ^ 2) / ((k : ℝ) + 1) ^ (2 * α)) atTop (𝓝 β) := by
    have := h.mul hr'
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.div_rpow hk0.le (by positivity)]
    have : (0 : ℝ) < ((k : ℝ) + 1) ^ (2 * α) := Real.rpow_pos_of_pos (by positivity) _
    have h4 : (0 : ℝ) < (k : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hk0 _
    field_simp
  have hup' := hup.comp hk
  have hlo' := hlo.comp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hup' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    set k := Nat.sqrt n with hkdef
    have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hkn : k * k ≤ n := Nat.sqrt_le n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (n : ℝ) ^ α ≤ ((k : ℝ) + 1) ^ (2 * α) := by
      rw [← sq_rpow_eq (by positivity)]
      exact Real.rpow_le_rpow hn0.le (by exact_mod_cast (by nlinarith : n ≤ (k + 1) ^ 2)) hα
    have hs0 : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
    calc ℓ (k ^ 2) / ((k : ℝ) + 1) ^ (2 * α) ≤ ℓ (k ^ 2) / (n : ℝ) ^ α :=
          div_le_div_of_nonneg_left (hnn _) hs0 hs
      _ ≤ ℓ n / (n : ℝ) ^ α :=
          div_le_div_of_nonneg_right (hmono (by nlinarith)) hs0.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    set k := Nat.sqrt n with hkdef
    have hkn : k * k ≤ n := Nat.sqrt_le n
    have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hk0 : 0 < k := Nat.sqrt_pos.2 hn
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (k : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ α := by
      rw [← sq_rpow_eq hk0'.le]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by nlinarith : k ^ 2 ≤ n)) hα
    have hs0 : 0 < (k : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hk0' _
    calc ℓ n / (n : ℝ) ^ α ≤ ℓ ((k + 1) ^ 2) / (n : ℝ) ^ α :=
          div_le_div_of_nonneg_right (hmono (by nlinarith)) (Real.rpow_nonneg hn0.le _)
      _ ≤ ℓ ((k + 1) ^ 2) / (k : ℝ) ^ (2 * α) :=
          div_le_div_of_nonneg_left (hnn _) hs0 hs

/-- **A.s. convergence along `n = k²`** (Chebyshev with `Var L_{k²} ≤ V (k²)^((d-2)/d)` from T2_d,
`chebyshev_exponent` gives the summable bound `V/(ε² k²)`, `ae_eventually_notMem`, `ε = 1/j`). -/
theorem ae_tendsto_div_k_sq (hd : 2 ≤ d) {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength d n / (n : ℝ) ^ alpha d) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = cubeMeasure d) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ => euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / (k : ℝ) ^ (2 * alpha d))
      atTop (𝓝 β) := by
  obtain ⟨V, hV, hVar⟩ := variance_euclidTourLength_le hd
  have hF : ∀ k : ℕ, Measurable (fun ω (i : Fin (k ^ 2)) => X i ω) :=
    fun k => measurable_pi_iff.2 (fun i => hX i)
  have hpow : ∀ k : ℕ, (((k ^ 2 : ℕ) : ℝ)) ^ alpha d = (k : ℝ) ^ (2 * alpha d) := by
    intro k
    rw [show (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) ^ 2 by push_cast; ring]
    exact sq_rpow_eq (Nat.cast_nonneg k) _
  -- Chebyshev
  have cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * (k : ℝ) ^ (2 * alpha d) ≤
          |euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - expectedTourLength d (k ^ 2)|}
        ≤ ENNReal.ofReal (V / ε ^ 2 * (1 / (k : ℝ) ^ 2)) := by
    intro ε hε k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hc : 0 < ε * (k : ℝ) ^ (2 * alpha d) := mul_pos hε (Real.rpow_pos_of_pos hk0 _)
    have hset : {ω | ε * (k : ℝ) ^ (2 * alpha d) ≤
          |euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - expectedTourLength d (k ^ 2)|} =
        (fun ω (i : Fin (k ^ 2)) => X i ω) ⁻¹'
          {x | ε * (k : ℝ) ^ (2 * alpha d) ≤
            |euclidTourLength x - ∫ y, euclidTourLength y ∂(cubePi d (k ^ 2))|} := rfl
    have hm : MeasurableSet {x : Fin (k ^ 2) → Pt d |
        ε * (k : ℝ) ^ (2 * alpha d) ≤
          |euclidTourLength x - ∫ y, euclidTourLength y ∂(cubePi d (k ^ 2))|} :=
      measurableSet_le measurable_const
        ((measurable_euclidTourLength _).sub measurable_const).abs
    rw [hset, ← Measure.map_apply (hF k) hm, map_firstN_eq P X hX hind hlaw]
    refine (meas_ge_le_variance_div_sq (memLp_euclidTourLength _) hc).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hN : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hce := chebyshev_exponent (d := d) (by omega) (k ^ 2) hN
    have hVk := hVar (k ^ 2) (by nlinarith)
    have hNpos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hN
    have hNe : (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) ^ 2 := by push_cast; ring
    calc variance (fun x : Fin (k ^ 2) → Pt d => euclidTourLength x) (cubePi d (k ^ 2)) /
          (ε * (k : ℝ) ^ (2 * alpha d)) ^ 2
        ≤ V * (((k ^ 2 : ℕ) : ℝ)) ^ (((d : ℝ) - 2) / d) / (ε * (k : ℝ) ^ (2 * alpha d)) ^ 2 :=
          div_le_div_of_nonneg_right hVk (by positivity)
      _ = V / ε ^ 2 * ((((k ^ 2 : ℕ) : ℝ)) ^ (((d : ℝ) - 2) / d) /
            ((((k ^ 2 : ℕ) : ℝ)) ^ alpha d) ^ 2) := by
          rw [hpow k, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (2 * alpha d)) 2]
          have : 0 < ((k : ℝ) ^ (2 * alpha d)) ^ (2 : ℝ) := by
            exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hk0 _) _
          have h2 : ((k : ℝ) ^ (2 * alpha d)) ^ ((2 : ℕ) : ℝ) =
              ((k : ℝ) ^ (2 * alpha d)) ^ 2 := by rw [Real.rpow_natCast]
          rw [h2]
          field_simp
      _ = V / ε ^ 2 * (1 / (k : ℝ) ^ 2) := by rw [hce, hNe]
  have hε : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - expectedTourLength d ((k + 2) ^ 2)|
        < 1 / ((j : ℝ) + 1) * ((k + 2 : ℕ) : ℝ) ^ (2 * alpha d) := by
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
      (s := fun k : ℕ => {ω | ε * ((k + 2 : ℕ) : ℝ) ^ (2 * alpha d) ≤
        |euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) -
          expectedTourLength d ((k + 2) ^ 2)|})
      (by
        refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal (V / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)))
          ?_ (tsum_le_tsum fun k => ?_)
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
          exact ENNReal.ofReal_ne_top
        · refine (cheb ε hj (k + 2) (by omega)).trans (le_of_eq ?_)
          congr 2
          push_cast
          ring_nf)
    filter_upwards [this] with ω hω
    filter_upwards [hω] with k hk
    simpa using hk
  have hall := ae_all_iff.2 hε
  filter_upwards [hall] with ω hω
  rw [← tendsto_add_atTop_iff_nat 2]
  have h0 : Tendsto (fun k : ℕ =>
      (euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - expectedTourLength d ((k + 2) ^ 2))
        / ((k + 2 : ℕ) : ℝ) ^ (2 * alpha d)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε0
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
    refine ⟨N, fun k hk => ?_⟩
    have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) ^ (2 * alpha d) :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
    refine (hN k hk).trans ?_
    exact mul_lt_mul_of_pos_right hj hk0
  have hβ' : Tendsto (fun k : ℕ => expectedTourLength d ((k + 2) ^ 2) /
      ((k + 2 : ℕ) : ℝ) ^ (2 * alpha d)) atTop (𝓝 β) := by
    have hk : Tendsto (fun k : ℕ => (k + 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp (tendsto_add_atTop_nat 2)
    refine (hβ.comp hk).congr fun k => ?_
    simp only [Function.comp]
    rw [hpow (k + 2)]
  have := h0.add hβ'
  rw [zero_add] at this
  refine this.congr fun k => ?_
  ring

/-- **T3_d (a.s.).**  If `a n/n^α → β` then `L(X₀..X_{n-1})/n^α → β` a.s. (glue: G1 gives pathwise
monotonicity; sandwich applied on the a.e. set of `ae_tendsto_div_k_sq`). -/
theorem ae_tendsto_of_expectation_limit (hd : 2 ≤ d) {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength d n / (n : ℝ) ^ alpha d) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = cubeMeasure d) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ alpha d)
      atTop (𝓝 β) := by
  filter_upwards [ae_tendsto_div_k_sq hd hβ P X hX hind hlaw] with ω hω
  refine tendsto_div_rpow_of_monotone_sq (alpha_pos hd).le
    (ℓ := fun n => euclidTourLength (fun i : Fin n => X i ω))
    (monotone_nat_of_le_succ fun n => ?_) (fun n => euclidTourLength_nonneg _) hω
  exact euclidTourLength_comp_le (fun i : Fin (n + 1) => X i ω) Fin.castSucc
    (Fin.castSucc_injective n)

/-- **T3_d (`L²`).**  If `a n/n^α → β` then `E (L_n/n^α - β)² → 0`
(`≤ 2V/n + 2 (a n/n^α - β)²`, T2_d, `chebyshev_exponent` and law transfer). -/
theorem tendsto_L2_of_expectation_limit (hd : 2 ≤ d) {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => expectedTourLength d n / (n : ℝ) ^ alpha d) atTop (𝓝 β))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = cubeMeasure d) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ alpha d - β) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨V, hV, hVar⟩ := variance_euclidTourLength_le hd
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ alpha d - β) ^ 2 ∂P ≤
        2 * V / n + 2 * (expectedTourLength d n / (n : ℝ) ^ alpha d - β) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < (n : ℝ) ^ alpha d := Real.rpow_pos_of_pos hn0 _
    have hmeas : Measurable (fun x : Fin n → Pt d =>
        (euclidTourLength x / (n : ℝ) ^ alpha d - β) ^ 2) :=
      (((measurable_euclidTourLength n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq P X hX hind hlaw n] at hmap
    rw [show (∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ alpha d - β) ^ 2 ∂P) =
      ∫ x, (euclidTourLength x / (n : ℝ) ^ alpha d - β) ^ 2 ∂(cubePi d n) from hmap.symm]
    set π := cubePi d n
    set a := expectedTourLength d n with ha
    have hL := memLp_euclidTourLength (d := d) n
    have hI1 : Integrable (fun x : Fin n → Pt d =>
        (euclidTourLength x / (n : ℝ) ^ alpha d - β) ^ 2) π :=
      (by
        have h5 : MemLp (fun x : Fin n → Pt d =>
            ((n : ℝ) ^ alpha d)⁻¹ * euclidTourLength x - β) 2 π :=
          (hL.const_mul ((n : ℝ) ^ alpha d)⁻¹).sub (memLp_const β)
        have h6 : MemLp (fun x : Fin n → Pt d =>
            euclidTourLength x / (n : ℝ) ^ alpha d - β) 2 π := by
          simpa [div_eq_inv_mul] using h5
        exact h6.integrable_sq)
    have hI2 : Integrable (fun x : Fin n → Pt d => (euclidTourLength x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (euclidTourLength x - a) ^ 2 ∂π =
        variance (fun x => euclidTourLength x) π := by
      rw [variance_eq_integral (measurable_euclidTourLength n).aemeasurable]; rfl
    calc ∫ x, (euclidTourLength x / (n : ℝ) ^ alpha d - β) ^ 2 ∂π
        ≤ ∫ x, (2 / ((n : ℝ) ^ alpha d) ^ 2 * (euclidTourLength x - a) ^ 2 +
            2 * (a / (n : ℝ) ^ alpha d - β) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : euclidTourLength x / (n : ℝ) ^ alpha d - β =
              (euclidTourLength x - a) / (n : ℝ) ^ alpha d + (a / (n : ℝ) ^ alpha d - β) := by
            ring
          rw [this]
          have h3 : ((euclidTourLength x - a) / (n : ℝ) ^ alpha d) ^ 2 =
              (euclidTourLength x - a) ^ 2 / ((n : ℝ) ^ alpha d) ^ 2 := by rw [div_pow]
          have h4 : 2 / ((n : ℝ) ^ alpha d) ^ 2 * (euclidTourLength x - a) ^ 2 =
              2 * ((euclidTourLength x - a) / (n : ℝ) ^ alpha d) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((euclidTourLength x - a) / (n : ℝ) ^ alpha d -
            (a / (n : ℝ) ^ alpha d - β))]
      _ = 2 / ((n : ℝ) ^ alpha d) ^ 2 * variance (fun x => euclidTourLength x) π +
            2 * (a / (n : ℝ) ^ alpha d - β) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have := hVar n hn
          have hsq : 0 < ((n : ℝ) ^ alpha d) ^ 2 := by positivity
          have h2 : 2 / ((n : ℝ) ^ alpha d) ^ 2 * variance (fun x => euclidTourLength x) π ≤
              2 / ((n : ℝ) ^ alpha d) ^ 2 * (V * (n : ℝ) ^ (((d : ℝ) - 2) / d)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          have h3 : 2 / ((n : ℝ) ^ alpha d) ^ 2 * (V * (n : ℝ) ^ (((d : ℝ) - 2) / d)) =
              2 * V / n := by
            have := chebyshev_exponent (d := d) (by omega) n (by omega)
            calc _ = 2 * V * ((n : ℝ) ^ (((d : ℝ) - 2) / d) / ((n : ℝ) ^ alpha d) ^ 2) := by ring
              _ = 2 * V / n := by rw [this]; ring
          linarith
  have hlim : Tendsto (fun n : ℕ => 2 * V / n +
      2 * (expectedTourLength d n / (n : ℝ) ^ alpha d - β) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * V / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ =>
        2 * (expectedTourLength d n / (n : ℝ) ^ alpha d - β) ^ 2) atTop (𝓝 0) := by
      have := ((hβ.sub_const β).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn using key n hn

end

end Dim

end BHHLean
