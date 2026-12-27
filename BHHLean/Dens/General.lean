import BHHLean.Dens.NullReplace
import BHHLean.Dens.Future
import BHHLean.Main

/-!
# D3(a), item 6: BHH for compactly supported measures with a singular part (T_A)

For every Borel probability `μ` on `S` (atoms, singular continuous, mixed): `L_n/√n → β ∫_S √f`
with `f = acDens μ` the a.c. part (`∫_S f = 1 - s`), a.s. and in `L²`.  The singular part
contributes `0`.  Assembled from `exists_nullReplace` (coupling), `abs_lawTour_sub_le_of_null_coupling`
(D-TV-null) and the proved density theorem `tendsto_lawTour_density`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

/-- `sqrtInt` is monotone along pointwise-dominated nonnegative measurable `f ≤ g`, `g` a density. -/
theorem sqrtInt_le_sqrtInt {f g : Pt → ℝ} (hg : IsDens g) (hfm : Measurable f)
    (hfg : ∀ x, f x ≤ g x) : sqrtInt f ≤ sqrtInt g := by
  unfold sqrtInt
  refine setIntegral_mono_on ?_ (integrableOn_sqrt hg) measurableSet_unitSquare fun x _ =>
    Real.sqrt_le_sqrt (hfg x)
  refine (integrableOn_sqrt hg).mono' (hfm.sqrt).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hfg x)

/-- **T_A, expectation form.**  `μ` any Borel probability carried by `S`. -/
theorem tendsto_lawTour_general {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) :
    Tendsto (fun n : ℕ => lawTour μ n / Real.sqrt n) atTop (𝓝 (β * sqrtInt (acDens μ))) := by
  have hβ0 : 0 ≤ β := by
    refine ge_of_tendsto hbeta (Eventually.of_forall fun n => div_nonneg ?_ (Real.sqrt_nonneg _))
    have := lawTour_nonneg unitSquareMeasure n
    rwa [lawTour_unitSquareMeasure] at this
  set f := acDens μ with hf
  set c := β * sqrtInt f with hc
  -- the key two-sided estimate for each δ
  have key : ∀ δ > 0, (∀ᶠ n : ℕ in atTop, lawTour μ n / Real.sqrt n ≤ c + δ) ∧
      (∀ᶠ n : ℕ in atTop, c - δ ≤ lawTour μ n / Real.sqrt n) := by
    intro δ hδ
    set r : ℝ := δ / (4 * (β + 8)) with hr
    have hr0 : 0 < r := by positivity
    have hrδ : (2 * β + 16) * r = δ / 2 := by
      rw [hr]; field_simp; ring
    obtain ⟨N, m, hm, Wc, g, κ, hN, -, hgI, hκ, h1, h2, hcard, hdiff, hcell, hrest, hfg, hsq⟩ :=
      exists_nullReplace μ hμ (by positivity : 0 < r ^ 2)
    rw [Real.sqrt_sq hr0.le] at hsq
    have := hgI.isProbabilityMeasure
    have hab := fun n => abs_lawTour_sub_le_of_null_coupling μ (dens g) hμ (dens_compl g) κ h1 h2
      Wc (sq_nonneg r) hcard hN hdiff hcell hrest n
    set C : ℝ := 8 * Wc.card / m + 2 * cellSubaddConst * m + 8 + 8 * Real.sqrt 2 with hC
    have hab' : ∀ n : ℕ, |lawTour μ n - lawTour (dens g) n| ≤ 16 * (Real.sqrt n * r) + C := by
      intro n
      have := hab n
      rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr0.le] at this
    have hv := tendsto_lawTour_density hbeta hgI
    have hCn : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hgf : sqrtInt f ≤ sqrtInt g := sqrtInt_le_sqrtInt hgI (measurable_acDens μ) hfg
    have e1 := hv.eventually (Iio_mem_nhds (lt_add_of_pos_right (β * sqrtInt g) (by linarith : 0 < δ / 4)))
    have e2 := hv.eventually (Ioi_mem_nhds (sub_lt_self (β * sqrtInt g) (by linarith : 0 < δ / 4)))
    have e3 := hCn.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 4))
    have e5 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
    have hβg : β * sqrtInt f ≤ β * sqrtInt g := mul_le_mul_of_nonneg_left hgf hβ0
    have hβs : β * sqrtInt g ≤ β * (sqrtInt f + r + r) := mul_le_mul_of_nonneg_left hsq hβ0
    have hβr : 0 ≤ β * r := mul_nonneg hβ0 hr0.le
    constructor
    · filter_upwards [e1, e3, e5] with n a1 a3 a5
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast a5)
      have := (abs_le.1 (hab' n)).2
      have h3 : lawTour μ n / Real.sqrt n ≤ lawTour (dens g) n / Real.sqrt n + (16 * r + C / Real.sqrt n) := by
        rw [← sub_le_iff_le_add', ← sub_div]
        calc (lawTour μ n - lawTour (dens g) n) / Real.sqrt n
            ≤ (16 * (Real.sqrt n * r) + C) / Real.sqrt n :=
              div_le_div_of_nonneg_right (by linarith) hs.le
          _ = 16 * r + C / Real.sqrt n := by field_simp
      linarith
    · filter_upwards [e2, e3, e5] with n a2 a4 a5
      have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast a5)
      have := (abs_le.1 (hab' n)).1
      have h3 : lawTour (dens g) n / Real.sqrt n - (16 * r + C / Real.sqrt n) ≤
          lawTour μ n / Real.sqrt n := by
        have hq : (lawTour (dens g) n - lawTour μ n) / Real.sqrt n ≤ 16 * r + C / Real.sqrt n :=
          calc (lawTour (dens g) n - lawTour μ n) / Real.sqrt n
              ≤ (16 * (Real.sqrt n * r) + C) / Real.sqrt n :=
                div_le_div_of_nonneg_right (by linarith) hs.le
            _ = 16 * r + C / Real.sqrt n := by field_simp
        rw [sub_div] at hq
        linarith
      linarith
  exact tendsto_of_limsupLE_of_liminfGE (fun δ hδ => (key δ hδ).1) (fun δ hδ => (key δ hδ).2)

/-- `√f` is integrable on `S` (so `sqrtInt (acDens μ)` is a genuine integral, not a junk `0`). -/
theorem integrableOn_sqrt_acDens (μ : Measure Pt) [IsProbabilityMeasure μ]
    (hμ : μ unitSquareᶜ = 0) :
    IntegrableOn (fun x => Real.sqrt (acDens μ x)) unitSquare := by
  obtain ⟨-, -, -, -, g, -, -, -, hgI, -, -, -, -, -, -, -, hfg, -⟩ :=
    exists_nullReplace μ hμ (by norm_num : (0 : ℝ) < 1)
  refine (integrableOn_sqrt hgI).mono' ((measurable_acDens μ).sqrt).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hfg x)

/-- **T_A (a.s. and `L²`).**  `μ` any Borel probability carried by `S`; iid `X_i ∼ μ`. -/
theorem bhh_density_general {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
        atTop (𝓝 (β * sqrtInt (acDens μ)))) ∧
    Tendsto (fun n : ℕ =>
        ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) -
          β * sqrtInt (acDens μ)) ^ 2 ∂P) atTop (𝓝 0) :=
  ⟨ae_tendsto_of_expectation_limit_gen μ hμ (tendsto_lawTour_general hbeta μ hμ) P X hX hind hlaw,
    tendsto_L2_of_expectation_limit_gen μ hμ (tendsto_lawTour_general hbeta μ hμ) P X hX hind hlaw⟩

/-- **Unconditional T_A.**  Same quantification as `bhh_density_unconditional`, for every Borel
probability `μ` on the unit square with arbitrary singular part:
`L_n/√n → β ∫_S √f_ac` a.s. and in `L²`. -/
theorem bhh_density_general_unconditional :
    ∃ β : ℝ, 0 < β ∧ ∀ (μ : Measure Pt) [IsProbabilityMeasure μ], μ unitSquareᶜ = 0 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Pt), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = μ) →
        (∀ᵐ ω ∂P, Tendsto
          (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
          atTop (𝓝 (β * sqrtInt (acDens μ)))) ∧
        Tendsto (fun n : ℕ =>
          ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ)
            - β * sqrtInt (acDens μ)) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨β, hlow, -, hlim⟩ := exists_tendsto_expectedTourLength_div_sqrt
  exact ⟨β, lt_of_lt_of_le bhhLower_pos hlow, fun μ _ hμ Ω _ P _ X hX hind hlaw =>
    bhh_density_general hlim μ hμ P X hX hind hlaw⟩

/-- **Consistency (non-vacuity).**  On genuine densities the new functional agrees with `sqrtInt`:
`acDens (dens f) = f` a.e. on `S`. -/
theorem sqrtInt_acDens_dens {f : Pt → ℝ} (hf : IsDens f) :
    sqrtInt (acDens (dens f)) = sqrtInt f := by
  have hd : dens f = volume.withDensity (unitSquare.indicator fun x => ENNReal.ofReal (f x)) := by
    unfold dens
    rw [withDensity_indicator measurableSet_unitSquare]
  have hae : (dens f).rnDeriv volume =ᵐ[volume]
      unitSquare.indicator fun x => ENNReal.ofReal (f x) := by
    rw [hd]
    exact Measure.rnDeriv_withDensity volume
      ((hf.measurable.ennreal_ofReal).indicator measurableSet_unitSquare)
  unfold sqrtInt
  refine setIntegral_congr_ae measurableSet_unitSquare ?_
  filter_upwards [hae] with x hx hxS
  have : acDens (dens f) x = f x := by
    unfold acDens
    rw [hx, Set.indicator_of_mem hxS, ENNReal.toReal_ofReal (hf.nonneg x)]
  rw [this]

end

end Dens

end BHHLean
