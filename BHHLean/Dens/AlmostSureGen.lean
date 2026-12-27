import BHHLean.Dens.Defs
import BHHLean.Dens.VarianceGen
import BHHLean.AlmostSure

/-!
# AlmostSureGen: a.s. / `L²` machinery for a general law `μ` on the square (D2 doc §2.6)

Mirror of `AlmostSure.lean` with `unitSquareMeasure` replaced by a law `μ` carried by the unit
square and `V = 32` (`variance_euclidTourLength_le_gen`).

DEVIATION FROM THE DOC TABLE (see SKELETON_F.md): the doc lists only the `Tendsto` form
(`ae_tendsto_of_expectation_limit_gen`).  The one-day target D-up needs only
`limsup a_μ(n)/√n ≤ c`, so the machinery is stated in three forms:
* centring: `(L_{k²} - a_μ(k²))/k → 0` a.s. (needs NO hypothesis on `a_μ`);
* limsup / liminf forms (`LimsupLE`, `LiminfGE`) and the `Tendsto` form, each derived from the
  centring and the pathwise monotone sandwich (G1).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Dens

noncomputable section

/-- **Law transfer.** For iid `X` of law `μ`, the first `n` coordinates have law `μ^n`. -/
theorem map_firstN_eq_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure Pt) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (n : ℕ) :
    P.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ : Fin n => μ := by
  have h1 : iIndepFun (fun (i : Fin n) => X i) P := hind.precomp Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (f := fun (i : Fin n) => X i)
    (fun i => (hX i).aemeasurable)).1 h1
  refine h2.trans ?_
  congr 1
  ext i : 1
  exact hlaw i

/-- **Centring along `n = k²`** (Chebyshev with `Var ≤ 32`, Borel–Cantelli): a.s.
`(L(X₀..X_{k²-1}) - a_μ(k²))/k → 0`.  No assumption on the growth of `a_μ`. -/
theorem ae_tendsto_sub_div_k_sq_gen (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ => (euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTour μ (k ^ 2)) / k)
      atTop (𝓝 0) := by
  have hF : ∀ k : ℕ, Measurable (fun ω (i : Fin (k ^ 2)) => X i ω) :=
    fun k => measurable_pi_iff.2 (fun i => hX i)
  -- Chebyshev
  have cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * k ≤ |euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTour μ (k ^ 2)|}
        ≤ ENNReal.ofReal (32 / (ε * k) ^ 2) := by
    intro ε hε k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hset : {ω | ε * k ≤ |euclidTourLength (fun i : Fin (k ^ 2) => X i ω)
          - lawTour μ (k ^ 2)|} =
        (fun ω (i : Fin (k ^ 2)) => X i ω) ⁻¹'
          {x | ε * k ≤ |euclidTourLength x -
            ∫ y, euclidTourLength y ∂(Measure.pi fun _ : Fin (k ^ 2) => μ)|} := rfl
    have hm : MeasurableSet {x : Fin (k ^ 2) → Pt |
        ε * k ≤ |euclidTourLength x - ∫ y, euclidTourLength y ∂(Measure.pi fun _ : Fin (k ^ 2) => μ)|} :=
      measurableSet_le measurable_const
        ((measurable_euclidTourLength _).sub measurable_const).abs
    rw [hset, ← Measure.map_apply (hF k) hm, map_firstN_eq_gen P μ X hX hind hlaw]
    refine (meas_ge_le_variance_div_sq (memLp_euclidTourLength_gen μ hμ _) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right (variance_euclidTourLength_le_gen μ hμ ?_) (by positivity)
    nlinarith [(by omega : 2 ≤ k)]
  have hε : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - lawTour μ ((k + 2) ^ 2)|
        < 1 / ((j : ℝ) + 1) * ((k + 2 : ℕ) : ℝ) := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hsum : Summable (fun k : ℕ => 32 / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)) := by
      refine (Summable.mul_left _ ?_)
      have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        (add_left_injective 2)
      refine this.congr fun k => ?_
      simp
    have := ae_eventually_notMem (μ := P)
      (s := fun k : ℕ => {ω | ε * ((k + 2 : ℕ) : ℝ) ≤
        |euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - lawTour μ ((k + 2) ^ 2)|})
      (by
        refine ne_top_of_le_ne_top
          (b := ∑' k : ℕ, ENNReal.ofReal (32 / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)))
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
  rw [Metric.tendsto_atTop]
  intro ε hε0
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
  refine ⟨N, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
  refine (hN k hk).trans ?_
  exact mul_lt_mul_of_pos_right hj hk0

/-- Deterministic sandwich, `limsup` form: `ℓ` monotone and `≥ 0`, `limsup ℓ(k²)/k ≤ c` ⟹
`limsup ℓ(n)/√n ≤ c` (`ℓ(n)/√n ≤ ℓ((k+1)²)/k` for `k² ≤ n < (k+1)²`). -/
theorem limsupLE_div_sqrt_of_monotone_sq {ℓ : ℕ → ℝ} (hmono : Monotone ℓ) (hnn : ∀ n, 0 ≤ ℓ n)
    {c : ℝ} (h : LimsupLE (fun k : ℕ => ℓ (k ^ 2) / k) c) :
    LimsupLE (fun n : ℕ => ℓ n / Real.sqrt n) c := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (h (ε / 2) hδ)
  obtain ⟨K1, hK1⟩ := exists_nat_ge ((|c| + ε / 2) / (ε / 2))
  refine eventually_atTop.2 ⟨(max (max K0 K1) 1) * (max (max K0 K1) 1), fun n hn => ?_⟩
  set M := max (max K0 K1) 1 with hM
  set k := Nat.sqrt n with hk
  have hkM : M ≤ k := Nat.le_sqrt.2 hn
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkM
  have hkK0 : K0 ≤ k + 1 := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkM; omega
  have hkK1 : K1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkM
  have hkn : k * k ≤ n := Nat.sqrt_le n
  have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hks : (k : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by nlinarith : k ^ 2 ≤ n)
  have hmon : ℓ n ≤ ℓ ((k + 1) ^ 2) := hmono (by nlinarith)
  have hA : ℓ n / Real.sqrt n ≤ ℓ ((k + 1) ^ 2) / k :=
    calc ℓ n / Real.sqrt n ≤ ℓ ((k + 1) ^ 2) / Real.sqrt n :=
          div_le_div_of_nonneg_right hmon (Real.sqrt_nonneg _)
      _ ≤ ℓ ((k + 1) ^ 2) / k := div_le_div_of_nonneg_left (hnn _) hk0 hks
  have hB : ℓ ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ≤ c + ε / 2 := hK0 (k + 1) hkK0
  have hC : ℓ ((k + 1) ^ 2) / k =
      (ℓ ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ)) * (((k : ℝ) + 1) / k) := by
    push_cast; field_simp
  have hD : (|c| + ε / 2) / (ε / 2) ≤ k := le_trans hK1 (by exact_mod_cast hkK1)
  have hE : |c| + ε / 2 ≤ (ε / 2) * k := by
    rw [div_le_iff₀ hδ] at hD; linarith
  have hF : (c + ε / 2) * (((k : ℝ) + 1) / k) ≤ c + ε := by
    have : (c + ε / 2) * (((k : ℝ) + 1) / k) = (c + ε / 2) + (c + ε / 2) / k := by
      field_simp
    rw [this]
    have h1 : (c + ε / 2) / k ≤ ε / 2 := by
      rw [div_le_iff₀ hk0]
      have := le_abs_self c
      have := neg_abs_le c
      nlinarith [abs_nonneg c]
    linarith
  calc ℓ n / Real.sqrt n ≤ ℓ ((k + 1) ^ 2) / k := hA
    _ = _ := hC
    _ ≤ (c + ε / 2) * (((k : ℝ) + 1) / k) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ ≤ c + ε := hF

/-- Deterministic sandwich, `liminf` form (for the lower bound; `ℓ(n)/√n ≥ ℓ(k²)/(k+1)`). -/
theorem liminfGE_div_sqrt_of_monotone_sq {ℓ : ℕ → ℝ} (hmono : Monotone ℓ) (hnn : ∀ n, 0 ≤ ℓ n)
    {c : ℝ} (h : LiminfGE (fun k : ℕ => ℓ (k ^ 2) / k) c) :
    LiminfGE (fun n : ℕ => ℓ n / Real.sqrt n) c := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (h (ε / 2) hδ)
  obtain ⟨K1, hK1⟩ := exists_nat_ge ((|c| + ε / 2) / (ε / 2))
  refine eventually_atTop.2 ⟨(max (max K0 K1) 1) * (max (max K0 K1) 1), fun n hn => ?_⟩
  set M := max (max K0 K1) 1 with hM
  set k := Nat.sqrt n with hk
  have hkM : M ≤ k := Nat.le_sqrt.2 hn
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkM
  have hkK0 : K0 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkM
  have hkK1 : K1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkM
  have hkn : k * k ≤ n := Nat.sqrt_le n
  have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by
    have : 0 < n := lt_of_lt_of_le (by nlinarith) hkn
    exact_mod_cast this)
  have hs : Real.sqrt n < (k : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast (by nlinarith : n < (k + 1) ^ 2)
  have hmon : ℓ (k ^ 2) ≤ ℓ n := hmono (by nlinarith)
  have hA : ℓ (k ^ 2) / ((k : ℝ) + 1) ≤ ℓ n / Real.sqrt n :=
    calc ℓ (k ^ 2) / ((k : ℝ) + 1) ≤ ℓ (k ^ 2) / Real.sqrt n :=
          div_le_div_of_nonneg_left (hnn _) hs0 hs.le
      _ ≤ ℓ n / Real.sqrt n := div_le_div_of_nonneg_right hmon hs0.le
  have hB : c - ε / 2 ≤ ℓ (k ^ 2) / k := hK0 k hkK0
  have hC : ℓ (k ^ 2) / ((k : ℝ) + 1) = (ℓ (k ^ 2) / k) * ((k : ℝ) / (k + 1)) := by
    field_simp
  have hD : (|c| + ε / 2) / (ε / 2) ≤ k := le_trans hK1 (by exact_mod_cast hkK1)
  have hE : |c| + ε / 2 ≤ (ε / 2) * k := by
    rw [div_le_iff₀ hδ] at hD; linarith
  have hF : c - ε ≤ (c - ε / 2) * ((k : ℝ) / (k + 1)) := by
    have : (c - ε / 2) * ((k : ℝ) / (k + 1)) = (c - ε / 2) - (c - ε / 2) / (k + 1) := by
      field_simp; ring
    rw [this]
    have h1 : (c - ε / 2) / ((k : ℝ) + 1) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := le_abs_self c
      have := neg_abs_le c
      nlinarith [abs_nonneg c]
    linarith
  calc c - ε ≤ (c - ε / 2) * ((k : ℝ) / (k + 1)) := hF
    _ ≤ (ℓ (k ^ 2) / k) * ((k : ℝ) / (k + 1)) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := hC.symm
    _ ≤ ℓ n / Real.sqrt n := hA

/-- `√(k²) = k` as a real number. -/
theorem sqrt_natCast_sq (k : ℕ) : Real.sqrt (((k ^ 2 : ℕ) : ℝ)) = k := by
  rw [show (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) ^ 2 by push_cast; ring, Real.sqrt_sq (Nat.cast_nonneg k)]

/-- Pathwise monotonicity of `n ↦ L(X₀..X_{n-1})` (G1). -/
theorem monotone_tour_prefix {Ω : Type*} (X : ℕ → Ω → Pt) (ω : Ω) :
    Monotone (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω)) :=
  monotone_nat_of_le_succ fun n =>
    euclidTourLength_comp_le (fun i : Fin (n + 1) => X i ω) Fin.castSucc (Fin.castSucc_injective n)

/-- **Upper half, a.s.** If `limsup a_μ(n)/√n ≤ c` then a.s. `limsup L_n/√n ≤ c`. -/
theorem ae_limsupLE_of_expectation_limsupLE {c : ℝ} (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0)
    (hc : LimsupLE (fun n : ℕ => lawTour μ n / Real.sqrt n) c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, LimsupLE (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n) c := by
  filter_upwards [ae_tendsto_sub_div_k_sq_gen μ hμ P X hX hind hlaw] with ω hω
  refine limsupLE_div_sqrt_of_monotone_sq (monotone_tour_prefix X ω)
    (fun n => euclidTourLength_nonneg _) ?_
  intro ε hε
  have h1 := hc (ε / 2) (by linarith)
  have h2 := (Metric.tendsto_atTop.1 hω) (ε / 2) (by linarith)
  have h1' : ∀ᶠ k : ℕ in atTop, lawTour μ (k ^ 2) / k ≤ c + ε / 2 := by
    have := (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num)).eventually h1
    filter_upwards [this] with k hk
    simpa [sqrt_natCast_sq] using hk
  obtain ⟨N, hN⟩ := h2
  filter_upwards [h1', eventually_ge_atTop N, eventually_gt_atTop 0] with k hk hkN hk0
  have := hN k hkN
  rw [Real.dist_eq, sub_zero] at this
  have h3 := (abs_lt.1 this).2
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have : euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / k =
      (euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTour μ (k ^ 2)) / k +
        lawTour μ (k ^ 2) / k := by ring
  linarith

/-- **Lower half, a.s.** If `liminf a_μ(n)/√n ≥ c` then a.s. `liminf L_n/√n ≥ c`. -/
theorem ae_liminfGE_of_expectation_liminfGE {c : ℝ} (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0)
    (hc : LiminfGE (fun n : ℕ => lawTour μ n / Real.sqrt n) c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, LiminfGE (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n) c := by
  filter_upwards [ae_tendsto_sub_div_k_sq_gen μ hμ P X hX hind hlaw] with ω hω
  refine liminfGE_div_sqrt_of_monotone_sq (monotone_tour_prefix X ω)
    (fun n => euclidTourLength_nonneg _) ?_
  intro ε hε
  have h1 := hc (ε / 2) (by linarith)
  have h2 := (Metric.tendsto_atTop.1 hω) (ε / 2) (by linarith)
  have h1' : ∀ᶠ k : ℕ in atTop, c - ε / 2 ≤ lawTour μ (k ^ 2) / k := by
    have := (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num)).eventually h1
    filter_upwards [this] with k hk
    simpa [sqrt_natCast_sq] using hk
  obtain ⟨N, hN⟩ := h2
  filter_upwards [h1', eventually_ge_atTop N, eventually_gt_atTop 0] with k hk hkN hk0
  have := hN k hkN
  rw [Real.dist_eq, sub_zero] at this
  have h3 := (abs_lt.1 this).1
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have : euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / k =
      (euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTour μ (k ^ 2)) / k +
        lawTour μ (k ^ 2) / k := by ring
  linarith

/-- **T3 (a.s.), general law.** `a_μ(n)/√n → c` ⟹ `L_n/√n → c` a.s. -/
theorem ae_tendsto_of_expectation_limit_gen {c : ℝ} (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0)
    (hc : Tendsto (fun n : ℕ => lawTour μ n / Real.sqrt n) atTop (𝓝 c))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
      atTop (𝓝 c) := by
  filter_upwards [ae_limsupLE_of_expectation_limsupLE μ hμ (LimsupLE.of_tendsto hc) P X hX hind hlaw,
    ae_liminfGE_of_expectation_liminfGE μ hμ (LiminfGE.of_tendsto hc) P X hX hind hlaw]
    with ω h1 h2
  exact tendsto_of_limsupLE_of_liminfGE h1 h2

/-- **T3 (`L²`), general law.** `a_μ(n)/√n → c` ⟹ `E (L_n/√n - c)² → 0`
(`≤ 64/n + 2 (a_μ(n)/√n - c)²`). -/
theorem tendsto_L2_of_expectation_limit_gen {c : ℝ} (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0)
    (hc : Tendsto (fun n : ℕ => lawTour μ n / Real.sqrt n) atTop (𝓝 c))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - c) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - c) ^ 2 ∂P ≤
        2 * 32 / n + 2 * (lawTour μ n / Real.sqrt n - c) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
    have hs2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hmeas : Measurable (fun x : Fin n → Pt => (euclidTourLength x / Real.sqrt (n : ℝ) - c) ^ 2) :=
      (((measurable_euclidTourLength n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq_gen P μ X hX hind hlaw n] at hmap
    rw [show (∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - c) ^ 2 ∂P) =
      ∫ x, (euclidTourLength x / Real.sqrt (n : ℝ) - c) ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
        from hmap.symm]
    set π : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n => μ with hπ
    set a := lawTour μ n with ha
    have hL : MemLp (fun x : Fin n → Pt => euclidTourLength x) 2 π :=
      memLp_euclidTourLength_gen μ hμ n
    have hI1 : Integrable (fun x : Fin n → Pt => (euclidTourLength x / Real.sqrt (n : ℝ) - c) ^ 2) π :=
      (by
        have h5 : MemLp (fun x : Fin n → Pt => (Real.sqrt (n : ℝ))⁻¹ * euclidTourLength x - c) 2 π :=
          (hL.const_mul (Real.sqrt (n : ℝ))⁻¹).sub (memLp_const c)
        have h6 : MemLp (fun x : Fin n → Pt => euclidTourLength x / Real.sqrt (n : ℝ) - c) 2 π := by
          simpa [div_eq_inv_mul] using h5
        exact h6.integrable_sq)
    have hI2 : Integrable (fun x : Fin n → Pt => (euclidTourLength x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (euclidTourLength x - a) ^ 2 ∂π = variance (fun x => euclidTourLength x) π := by
      rw [variance_eq_integral (measurable_euclidTourLength n).aemeasurable]; rfl
    calc ∫ x, (euclidTourLength x / Real.sqrt (n : ℝ) - c) ^ 2 ∂π
        ≤ ∫ x, (2 / (n : ℝ) * (euclidTourLength x - a) ^ 2 + 2 * (a / Real.sqrt n - c) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : euclidTourLength x / Real.sqrt (n : ℝ) - c =
              (euclidTourLength x - a) / Real.sqrt n + (a / Real.sqrt n - c) := by ring
          rw [this]
          have h3 : ((euclidTourLength x - a) / Real.sqrt n) ^ 2 =
              (euclidTourLength x - a) ^ 2 / n := by rw [div_pow, hs2]
          have h4 : 2 / (n : ℝ) * (euclidTourLength x - a) ^ 2 =
              2 * ((euclidTourLength x - a) / Real.sqrt n) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((euclidTourLength x - a) / Real.sqrt n - (a / Real.sqrt n - c))]
      _ = 2 / (n : ℝ) * variance (fun x => euclidTourLength x) π + 2 * (a / Real.sqrt n - c) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have := variance_euclidTourLength_le_gen μ hμ hn
          have h2 : 2 / (n : ℝ) * variance (fun x => euclidTourLength x) π ≤ 2 / (n : ℝ) * 32 :=
            mul_le_mul_of_nonneg_left this (by positivity)
          calc _ ≤ 2 / (n : ℝ) * 32 + 2 * (a / Real.sqrt n - c) ^ 2 := by linarith
            _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * 32 / n + 2 * (lawTour μ n / Real.sqrt n - c) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * 32 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (lawTour μ n / Real.sqrt n - c) ^ 2) atTop (𝓝 0) := by
      have := ((hc.sub_const c).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn using key n hn

end

end Dens

end BHHLean
