import BHHLean.DimDens.Defs
import BHHLean.Dim.AlmostSure

/-!
# A.s. and `L²` convergence from the expectation, any law on the cube (X1 §2.1 last paragraph)

Fork of `Dens.AlmostSureGen` with `√n ↦ n^α`, `α = (d-1)/d`, and the variance hypothesis
`VarBound d μ V` (`Var L_n ≤ V n^((d-2)/d)`, supplied by `VarianceGen` with `V = 16 d`).
Chebyshev along `n = k²` gives the summable bound `V/(ε² k²)` (`Dim.chebyshev_exponent`:
`n^((d-2)/d) / (n^α)² = 1/n`); the deterministic sandwich uses G1 (pathwise monotonicity).
Junk-free `LimsupLE`/`LiminfGE` forms are used because `a_μ` is only known to satisfy one-sided
bounds in the upper/lower halves (cf. SKELETON_F, doubt 1).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- `Var_{μ^n} L ≤ V n^((d-2)/d)` for all `n ≥ 2` (the hypothesis of X1 §2.1). -/
def VarBound (d : ℕ) (μ : Measure (Dim.Pt d)) (V : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    variance (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x) (Measure.pi fun _ : Fin n => μ) ≤
      V * (n : ℝ) ^ (((d : ℝ) - 2) / d)

/-- Law transfer: for iid `X` of law `μ`, the first `n` coordinates have law `μ^n`. -/
theorem map_firstN_eq_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Dim.Pt d)) (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = μ) (n : ℕ) :
    P.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ : Fin n => μ := by
  have h1 : iIndepFun (fun (i : Fin n) => X i) P := hind.precomp Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (f := fun (i : Fin n) => X i)
    (fun i => (hX i).aemeasurable)).1 h1
  refine h2.trans ?_
  congr 1
  ext i : 1
  exact hlaw i

/-- **Centring along `n = k²`** (Chebyshev with `VarBound`, Borel-Cantelli): a.s.
`(L(X₀..X_{k²-1}) - a_μ(k²))/k^(2α) → 0`.  No assumption on the growth of `a_μ`. -/
theorem ae_tendsto_sub_div_k_sq_gen (hd : 2 ≤ d) (μ : Measure (Dim.Pt d)) [IsProbabilityMeasure μ]
    (hμ : μ (Dim.unitCube d)ᶜ = 0) {V : ℝ} (hV : VarBound d μ V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ => (Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTourD μ (k ^ 2)) /
        (k : ℝ) ^ (2 * Dim.alpha d))
      atTop (𝓝 0) := by
  have hF : ∀ k : ℕ, Measurable (fun ω (i : Fin (k ^ 2)) => X i ω) :=
    fun k => measurable_pi_iff.2 (fun i => hX i)
  have hpow : ∀ k : ℕ, (((k ^ 2 : ℕ) : ℝ)) ^ Dim.alpha d = (k : ℝ) ^ (2 * Dim.alpha d) := by
    intro k
    rw [show (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) ^ 2 by push_cast; ring]
    exact Dim.sq_rpow_eq (Nat.cast_nonneg k) _
  have cheb : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 2 ≤ k →
      P {ω | ε * (k : ℝ) ^ (2 * Dim.alpha d) ≤
          |Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTourD μ (k ^ 2)|}
        ≤ ENNReal.ofReal (V / ε ^ 2 * (1 / (k : ℝ) ^ 2)) := by
    intro ε hε k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hc : 0 < ε * (k : ℝ) ^ (2 * Dim.alpha d) := mul_pos hε (Real.rpow_pos_of_pos hk0 _)
    have hset : {ω | ε * (k : ℝ) ^ (2 * Dim.alpha d) ≤
          |Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTourD μ (k ^ 2)|} =
        (fun ω (i : Fin (k ^ 2)) => X i ω) ⁻¹'
          {x | ε * (k : ℝ) ^ (2 * Dim.alpha d) ≤
            |Dim.euclidTourLength x -
              ∫ y, Dim.euclidTourLength y ∂(Measure.pi fun _ : Fin (k ^ 2) => μ)|} := rfl
    have hm : MeasurableSet {x : Fin (k ^ 2) → Dim.Pt d |
        ε * (k : ℝ) ^ (2 * Dim.alpha d) ≤
          |Dim.euclidTourLength x -
            ∫ y, Dim.euclidTourLength y ∂(Measure.pi fun _ : Fin (k ^ 2) => μ)|} :=
      measurableSet_le measurable_const
        ((Dim.measurable_euclidTourLength _).sub measurable_const).abs
    rw [hset, ← Measure.map_apply (hF k) hm, map_firstN_eq_gen P μ X hX hind hlaw]
    refine (meas_ge_le_variance_div_sq (memLp_euclidTourLength_gen μ hμ _) hc).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hN : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hce := Dim.chebyshev_exponent (d := d) (by omega) (k ^ 2) hN
    have hVk := hV (k ^ 2) (by nlinarith)
    have hNe : (((k ^ 2 : ℕ) : ℝ)) = (k : ℝ) ^ 2 := by push_cast; ring
    calc variance (fun x : Fin (k ^ 2) → Dim.Pt d => Dim.euclidTourLength x)
          (Measure.pi fun _ : Fin (k ^ 2) => μ) / (ε * (k : ℝ) ^ (2 * Dim.alpha d)) ^ 2
        ≤ V * (((k ^ 2 : ℕ) : ℝ)) ^ (((d : ℝ) - 2) / d) /
            (ε * (k : ℝ) ^ (2 * Dim.alpha d)) ^ 2 :=
          div_le_div_of_nonneg_right hVk (by positivity)
      _ = V / ε ^ 2 * ((((k ^ 2 : ℕ) : ℝ)) ^ (((d : ℝ) - 2) / d) /
            ((((k ^ 2 : ℕ) : ℝ)) ^ Dim.alpha d) ^ 2) := by
          rw [hpow k, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (2 * Dim.alpha d)) 2]
          have : 0 < ((k : ℝ) ^ (2 * Dim.alpha d)) ^ (2 : ℝ) := by
            exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hk0 _) _
          have h2 : ((k : ℝ) ^ (2 * Dim.alpha d)) ^ ((2 : ℕ) : ℝ) =
              ((k : ℝ) ^ (2 * Dim.alpha d)) ^ 2 := by rw [Real.rpow_natCast]
          rw [h2]
          field_simp
      _ = V / ε ^ 2 * (1 / (k : ℝ) ^ 2) := by rw [hce, hNe]
  have hε : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |Dim.euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) - lawTourD μ ((k + 2) ^ 2)|
        < 1 / ((j : ℝ) + 1) * ((k + 2 : ℕ) : ℝ) ^ (2 * Dim.alpha d) := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hsum : Summable (fun k : ℕ => V / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)) := by
      refine (Summable.mul_left _ ?_)
      have := (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        (add_left_injective 2)
      refine this.congr fun k => ?_
      simp
    have hVnn : 0 ≤ V := by
      have h2 := hV 2 le_rfl
      have h3 : 0 ≤ variance (fun x : Fin 2 → Dim.Pt d => Dim.euclidTourLength x)
          (Measure.pi fun _ : Fin 2 => μ) := variance_nonneg _ _
      have h4 : (0 : ℝ) < (2 : ℕ) ^ (((d : ℝ) - 2) / d) :=
        Real.rpow_pos_of_pos (by norm_num) _
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg h4]
    have := ae_eventually_notMem (μ := P)
      (s := fun k : ℕ => {ω | ε * ((k + 2 : ℕ) : ℝ) ^ (2 * Dim.alpha d) ≤
        |Dim.euclidTourLength (fun i : Fin ((k + 2) ^ 2) => X i ω) -
          lawTourD μ ((k + 2) ^ 2)|})
      (by
        refine ne_top_of_le_ne_top
          (b := ∑' k : ℕ, ENNReal.ofReal (V / ε ^ 2 * (1 / ((k : ℝ) + 2) ^ 2)))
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
  rw [Metric.tendsto_atTop]
  intro ε hε0
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
  refine ⟨N, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) ^ (2 * Dim.alpha d) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
  refine (hN k hk).trans ?_
  exact mul_lt_mul_of_pos_right hj hk0

/-- ratio `((k+1)/k)^(2α) → 1`. -/
lemma tendsto_ratio_rpow (α : ℝ) :
    Tendsto (fun k : ℕ => (((k : ℝ) + 1) / k) ^ (2 * α)) atTop (𝓝 1) := by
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

lemma tendsto_ratio_rpow' (α : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) / (k + 1)) ^ (2 * α)) atTop (𝓝 1) := by
  have := (tendsto_ratio_rpow α).inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr fun k => ?_
  rw [← Real.inv_rpow (by positivity), inv_div]

/-- Deterministic sandwich, `limsup` form: `ℓ` monotone, `≥ 0`, `limsup ℓ(k²)/k^(2α) ≤ c` ⟹
`limsup ℓ(n)/n^α ≤ c` (`ℓ(n)/n^α ≤ ℓ((k+1)²)/k^(2α)` for `k² ≤ n < (k+1)²`). -/
theorem limsupLE_div_rpow_of_monotone_sq {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ → ℝ} (hmono : Monotone ℓ)
    (hnn : ∀ n, 0 ≤ ℓ n) {c : ℝ}
    (h : Dens.LimsupLE (fun k : ℕ => ℓ (k ^ 2) / (k : ℝ) ^ (2 * α)) c) :
    Dens.LimsupLE (fun n : ℕ => ℓ n / (n : ℝ) ^ α) c := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hk : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have h1 : ∀ᶠ k : ℕ in atTop, ℓ ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ (2 * α) ≤ c + ε / 2 :=
    (tendsto_add_atTop_nat 1).eventually (h (ε / 2) hδ)
  have h2 : ∀ᶠ k : ℕ in atTop, (c + ε / 2) * (((k : ℝ) + 1) / k) ^ (2 * α) ≤ c + ε := by
    have := ((tendsto_ratio_rpow α).const_mul (c + ε / 2))
    rw [mul_one] at this
    filter_upwards [this.eventually_lt_const (show c + ε / 2 < c + ε by linarith)]
      with k hk using hk.le
  have h3 := hk.eventually (h1.and (h2.and (eventually_gt_atTop 0)))
  filter_upwards [h3, eventually_gt_atTop 0] with n ⟨hA, hB, hk0⟩ hn
  set k := Nat.sqrt n with hkdef
  have hkn : k * k ≤ n := Nat.sqrt_le n
  have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (k : ℝ) ^ (2 * α) ≤ (n : ℝ) ^ α := by
    rw [← Dim.sq_rpow_eq hk0'.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by nlinarith : k ^ 2 ≤ n)) hα
  have hs0 : 0 < (k : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hk0' _
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by positivity) _
  have hC : ℓ ((k + 1) ^ 2) / (k : ℝ) ^ (2 * α) =
      (ℓ ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ (2 * α)) * (((k : ℝ) + 1) / k) ^ (2 * α) := by
    rw [Real.div_rpow (by positivity) hk0'.le]
    push_cast at hpos ⊢
    field_simp
  calc ℓ n / (n : ℝ) ^ α ≤ ℓ ((k + 1) ^ 2) / (n : ℝ) ^ α :=
        div_le_div_of_nonneg_right (hmono (by nlinarith)) (Real.rpow_nonneg hn0.le _)
    _ ≤ ℓ ((k + 1) ^ 2) / (k : ℝ) ^ (2 * α) :=
        div_le_div_of_nonneg_left (hnn _) hs0 hs
    _ = _ := hC
    _ ≤ (c + ε / 2) * (((k : ℝ) + 1) / k) ^ (2 * α) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by positivity) _)
    _ ≤ c + ε := hB

/-- Deterministic sandwich, `liminf` form (`ℓ(n)/n^α ≥ ℓ(k²)/(k+1)^(2α)`). -/
theorem liminfGE_div_rpow_of_monotone_sq {α : ℝ} (hα : 0 ≤ α) {ℓ : ℕ → ℝ} (hmono : Monotone ℓ)
    (hnn : ∀ n, 0 ≤ ℓ n) {c : ℝ}
    (h : Dens.LiminfGE (fun k : ℕ => ℓ (k ^ 2) / (k : ℝ) ^ (2 * α)) c) :
    Dens.LiminfGE (fun n : ℕ => ℓ n / (n : ℝ) ^ α) c := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hk : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have h1 := h (ε / 2) hδ
  have h2 : ∀ᶠ k : ℕ in atTop, c - ε ≤ (c - ε / 2) * ((k : ℝ) / (k + 1)) ^ (2 * α) := by
    have := ((tendsto_ratio_rpow' α).const_mul (c - ε / 2))
    rw [mul_one] at this
    filter_upwards [this.eventually_const_lt (show c - ε < c - ε / 2 by linarith)]
      with k hk using hk.le
  have h3 := hk.eventually (h1.and (h2.and (eventually_gt_atTop 0)))
  filter_upwards [h3, eventually_gt_atTop 0] with n ⟨hA, hB, hk0⟩ hn
  set k := Nat.sqrt n with hkdef
  have hkn : k * k ≤ n := Nat.sqrt_le n
  have hn' : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (n : ℝ) ^ α ≤ ((k : ℝ) + 1) ^ (2 * α) := by
    rw [← Dim.sq_rpow_eq (by positivity)]
    exact Real.rpow_le_rpow hn0.le (by exact_mod_cast (by nlinarith : n ≤ (k + 1) ^ 2)) hα
  have hs0 : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ (2 * α) := Real.rpow_pos_of_pos (by positivity) _
  have hk2 : (0 : ℝ) < (k : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos hk0' _
  have hC : ℓ (k ^ 2) / ((k : ℝ) + 1) ^ (2 * α) =
      (ℓ (k ^ 2) / (k : ℝ) ^ (2 * α)) * ((k : ℝ) / (k + 1)) ^ (2 * α) := by
    rw [Real.div_rpow hk0'.le (by positivity)]
    field_simp
  calc c - ε ≤ (c - ε / 2) * ((k : ℝ) / (k + 1)) ^ (2 * α) := hB
    _ ≤ (ℓ (k ^ 2) / (k : ℝ) ^ (2 * α)) * ((k : ℝ) / (k + 1)) ^ (2 * α) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by positivity) _)
    _ = _ := hC.symm
    _ ≤ ℓ (k ^ 2) / (n : ℝ) ^ α :=
        div_le_div_of_nonneg_left (hnn _) hs0 hs
    _ ≤ ℓ n / (n : ℝ) ^ α :=
        div_le_div_of_nonneg_right (hmono (by nlinarith)) hs0.le

/-- `n ↦ L(X₀..X_{n-1})` is monotone (G1). -/
theorem monotone_tour_prefix {Ω : Type*} (X : ℕ → Ω → Dim.Pt d) (ω : Ω) :
    Monotone (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω)) :=
  monotone_nat_of_le_succ fun n =>
    Dim.euclidTourLength_comp_le (fun i : Fin (n + 1) => X i ω) Fin.castSucc
      (Fin.castSucc_injective n)

/-- **Upper half, a.s.** If `limsup a_μ(n)/n^α ≤ c` then a.s. `limsup L_n/n^α ≤ c`. -/
theorem ae_limsupLE_of_expectation_limsupLE (hd : 2 ≤ d) {c : ℝ} (μ : Measure (Dim.Pt d))
    [IsProbabilityMeasure μ] (hμ : μ (Dim.unitCube d)ᶜ = 0) {V : ℝ} (hV : VarBound d μ V)
    (hc : Dens.LimsupLE (fun n : ℕ => lawTourD μ n / (n : ℝ) ^ Dim.alpha d) c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Dens.LimsupLE
      (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d) c := by
  filter_upwards [ae_tendsto_sub_div_k_sq_gen hd μ hμ hV P X hX hind hlaw] with ω hω
  refine limsupLE_div_rpow_of_monotone_sq (by unfold Dim.alpha; apply div_nonneg <;> norm_num; omega) (monotone_tour_prefix X ω)
    (fun n => Dim.euclidTourLength_nonneg _) ?_
  intro ε hε
  have h1 := hc (ε / 2) (by linarith)
  have h2 := (Metric.tendsto_atTop.1 hω) (ε / 2) (by linarith)
  have h1' : ∀ᶠ k : ℕ in atTop, lawTourD μ (k ^ 2) / (k : ℝ) ^ (2 * Dim.alpha d) ≤ c + ε / 2 := by
    have := (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num)).eventually h1
    filter_upwards [this] with k hk
    simpa [Dim.sq_rpow_eq (Nat.cast_nonneg k)] using hk
  obtain ⟨N, hN⟩ := h2
  filter_upwards [h1', eventually_ge_atTop N] with k hk hkN
  have := hN k hkN
  rw [Real.dist_eq, sub_zero] at this
  have h3 := (abs_lt.1 this).2
  have : Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / (k : ℝ) ^ (2 * Dim.alpha d) =
      (Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTourD μ (k ^ 2)) /
        (k : ℝ) ^ (2 * Dim.alpha d) + lawTourD μ (k ^ 2) / (k : ℝ) ^ (2 * Dim.alpha d) := by ring
  linarith

/-- **Lower half, a.s.** If `liminf a_μ(n)/n^α ≥ c` then a.s. `liminf L_n/n^α ≥ c`. -/
theorem ae_liminfGE_of_expectation_liminfGE (hd : 2 ≤ d) {c : ℝ} (μ : Measure (Dim.Pt d))
    [IsProbabilityMeasure μ] (hμ : μ (Dim.unitCube d)ᶜ = 0) {V : ℝ} (hV : VarBound d μ V)
    (hc : Dens.LiminfGE (fun n : ℕ => lawTourD μ n / (n : ℝ) ^ Dim.alpha d) c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Dens.LiminfGE
      (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d) c := by
  filter_upwards [ae_tendsto_sub_div_k_sq_gen hd μ hμ hV P X hX hind hlaw] with ω hω
  refine liminfGE_div_rpow_of_monotone_sq (by unfold Dim.alpha; apply div_nonneg <;> norm_num; omega) (monotone_tour_prefix X ω)
    (fun n => Dim.euclidTourLength_nonneg _) ?_
  intro ε hε
  have h1 := hc (ε / 2) (by linarith)
  have h2 := (Metric.tendsto_atTop.1 hω) (ε / 2) (by linarith)
  have h1' : ∀ᶠ k : ℕ in atTop, c - ε / 2 ≤ lawTourD μ (k ^ 2) / (k : ℝ) ^ (2 * Dim.alpha d) := by
    have := (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num)).eventually h1
    filter_upwards [this] with k hk
    simpa [Dim.sq_rpow_eq (Nat.cast_nonneg k)] using hk
  obtain ⟨N, hN⟩ := h2
  filter_upwards [h1', eventually_ge_atTop N] with k hk hkN
  have := hN k hkN
  rw [Real.dist_eq, sub_zero] at this
  have h3 := (abs_lt.1 this).1
  have : Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) / (k : ℝ) ^ (2 * Dim.alpha d) =
      (Dim.euclidTourLength (fun i : Fin (k ^ 2) => X i ω) - lawTourD μ (k ^ 2)) /
        (k : ℝ) ^ (2 * Dim.alpha d) + lawTourD μ (k ^ 2) / (k : ℝ) ^ (2 * Dim.alpha d) := by ring
  linarith

/-- **T3 (a.s.), general law.** `a_μ(n)/n^α → c` ⟹ `L_n/n^α → c` a.s. -/
theorem ae_tendsto_of_expectation_limit_gen (hd : 2 ≤ d) {c : ℝ} (μ : Measure (Dim.Pt d))
    [IsProbabilityMeasure μ] (hμ : μ (Dim.unitCube d)ᶜ = 0) {V : ℝ} (hV : VarBound d μ V)
    (hc : Tendsto (fun n : ℕ => lawTourD μ n / (n : ℝ) ^ Dim.alpha d) atTop (𝓝 c))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d)
      atTop (𝓝 c) := by
  filter_upwards [ae_limsupLE_of_expectation_limsupLE hd μ hμ hV (Dens.LimsupLE.of_tendsto hc)
      P X hX hind hlaw,
    ae_liminfGE_of_expectation_liminfGE hd μ hμ hV (Dens.LiminfGE.of_tendsto hc) P X hX hind hlaw]
    with ω h1 h2
  exact Dens.tendsto_of_limsupLE_of_liminfGE h1 h2

/-- **T3 (`L²`), general law.** `a_μ(n)/n^α → c` ⟹ `E (L_n/n^α - c)² → 0`
(`≤ 2V/n + 2 (a_μ(n)/n^α - c)²`). -/
theorem tendsto_L2_of_expectation_limit_gen (hd : 2 ≤ d) {c : ℝ} (μ : Measure (Dim.Pt d))
    [IsProbabilityMeasure μ] (hμ : μ (Dim.unitCube d)ᶜ = 0) {V : ℝ} (hV : VarBound d μ V)
    (hc : Tendsto (fun n : ℕ => lawTourD μ n / (n : ℝ) ^ Dim.alpha d) atTop (𝓝 c))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Dim.Pt d) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d - c) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hF : ∀ n : ℕ, Measurable (fun ω (i : Fin n) => X i ω) :=
    fun n => measurable_pi_iff.2 (fun i => hX i)
  have key : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, (Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d - c) ^ 2 ∂P ≤
        2 * V / n + 2 * (lawTourD μ n / (n : ℝ) ^ Dim.alpha d - c) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < (n : ℝ) ^ Dim.alpha d := Real.rpow_pos_of_pos hn0 _
    have hmeas : Measurable (fun x : Fin n → Dim.Pt d =>
        (Dim.euclidTourLength x / (n : ℝ) ^ Dim.alpha d - c) ^ 2) :=
      (((Dim.measurable_euclidTourLength n).div_const _).sub_const _).pow_const 2
    have hmap := integral_map (μ := P) (hF n).aemeasurable hmeas.aestronglyMeasurable
    rw [map_firstN_eq_gen P μ X hX hind hlaw n] at hmap
    rw [show (∫ ω, (Dim.euclidTourLength (fun i : Fin n => X i ω) / (n : ℝ) ^ Dim.alpha d - c) ^ 2
        ∂P) =
      ∫ x, (Dim.euclidTourLength x / (n : ℝ) ^ Dim.alpha d - c) ^ 2
        ∂(Measure.pi fun _ : Fin n => μ) from hmap.symm]
    set π : Measure (Fin n → Dim.Pt d) := Measure.pi fun _ : Fin n => μ with hπ
    set a := lawTourD μ n with ha
    set s := (n : ℝ) ^ Dim.alpha d with hsdef
    have hL : MemLp (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x) 2 π :=
      memLp_euclidTourLength_gen μ hμ n
    have hI1 : Integrable (fun x : Fin n → Dim.Pt d =>
        (Dim.euclidTourLength x / s - c) ^ 2) π := by
      have h5 : MemLp (fun x : Fin n → Dim.Pt d => s⁻¹ * Dim.euclidTourLength x - c) 2 π :=
        (hL.const_mul s⁻¹).sub (memLp_const c)
      have h6 : MemLp (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x / s - c) 2 π := by
        simpa [div_eq_inv_mul] using h5
      exact h6.integrable_sq
    have hI2 : Integrable (fun x : Fin n → Dim.Pt d => (Dim.euclidTourLength x - a) ^ 2) π :=
      ((hL.sub (memLp_const a)).integrable_sq)
    have hvar : ∫ x, (Dim.euclidTourLength x - a) ^ 2 ∂π =
        variance (fun x => Dim.euclidTourLength x) π := by
      rw [variance_eq_integral (Dim.measurable_euclidTourLength n).aemeasurable]; rfl
    calc ∫ x, (Dim.euclidTourLength x / s - c) ^ 2 ∂π
        ≤ ∫ x, (2 / s ^ 2 * (Dim.euclidTourLength x - a) ^ 2 + 2 * (a / s - c) ^ 2) ∂π := by
          refine integral_mono hI1 (hI2.const_mul _ |>.add (integrable_const _)) fun x => ?_
          simp only
          have : Dim.euclidTourLength x / s - c =
              (Dim.euclidTourLength x - a) / s + (a / s - c) := by ring
          rw [this]
          have h3 : ((Dim.euclidTourLength x - a) / s) ^ 2 =
              (Dim.euclidTourLength x - a) ^ 2 / s ^ 2 := by rw [div_pow]
          have h4 : 2 / s ^ 2 * (Dim.euclidTourLength x - a) ^ 2 =
              2 * ((Dim.euclidTourLength x - a) / s) ^ 2 := by rw [h3]; ring
          rw [h4]
          nlinarith [sq_nonneg ((Dim.euclidTourLength x - a) / s - (a / s - c))]
      _ = 2 / s ^ 2 * variance (fun x => Dim.euclidTourLength x) π + 2 * (a / s - c) ^ 2 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul, hvar,
            integral_const]
          simp
      _ ≤ _ := by
          have hVk := hV n hn
          have hce := Dim.chebyshev_exponent (d := d) (by omega) n (by omega)
          have h2 : 2 / s ^ 2 * variance (fun x => Dim.euclidTourLength x) π ≤
              2 / s ^ 2 * (V * (n : ℝ) ^ (((d : ℝ) - 2) / d)) :=
            mul_le_mul_of_nonneg_left hVk (by positivity)
          have h3 : 2 / s ^ 2 * (V * (n : ℝ) ^ (((d : ℝ) - 2) / d)) = 2 * V / n := by
            have : (n : ℝ) ^ (((d : ℝ) - 2) / d) / s ^ 2 = 1 / n := hce
            calc 2 / s ^ 2 * (V * (n : ℝ) ^ (((d : ℝ) - 2) / d))
                = 2 * V * ((n : ℝ) ^ (((d : ℝ) - 2) / d) / s ^ 2) := by ring
              _ = 2 * V / n := by rw [this]; ring
          linarith
  have hlim : Tendsto (fun n : ℕ => 2 * V / n + 2 * (lawTourD μ n / (n : ℝ) ^ Dim.alpha d - c) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * V / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (lawTourD μ n / (n : ℝ) ^ Dim.alpha d - c) ^ 2)
        atTop (𝓝 0) := by
      have := ((hc.sub_const c).pow 2).const_mul 2
      simpa using this
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun ω => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn using key n hn

end

end DimDens

end BHHLean
