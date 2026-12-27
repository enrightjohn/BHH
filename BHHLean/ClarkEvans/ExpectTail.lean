import BHHLean.ClarkEvans.Defs

/-!
# Clark–Evans, expectation: exact tail formula and rescaling (C1 §2.1, §4 `Expect`, part 1)

`E N_n = n E_{nnLaw(n-1)} d(z; y)` (exchangeability, `integral_nnDist_eq`); layer cake
`E d = ∫₀^∞ P(d > r) dr`; Fubini over `z` and independence of the `yₘ`:
`P(d > r) = ∫_S (1 - A(z,r))^k dz` (EQUALITY: `d > r` iff all `yₘ` outside the CLOSED disc);
rescale `r = s/√n` (prefactors `n · (1/√n) · (1/√n) = 1`, exponent `n - 1`, not `n`):
`E N_n/√n = ∫₀^∞ Gₙ(s) ds`, `Gₙ(s) = ∫_S (1 - A(z, s/√n))^{n-1} dz`;
domination `Gₙ(s) ≤ exp(-s²/16)` from existing `jointB_tail` (`P(d² > t) ≤ exp(-k t/8)`, `t ≤ 2`,
`k = n-1 ≥ n/2`; null for `t > 2` since `d ≤ √2`).
-/

open MeasureTheory

namespace BHHLean

noncomputable section

/-- `A(z, r)`: area of the closed disc of radius `r` about `z` inside the unit square. -/
def discArea (z : Pt) (r : ℝ) : ℝ := unitSquareMeasure.real {p : Pt | euclidDist z p ≤ r}

/-- `Gₙ(s) = ∫_S (1 - A(z, s/√n))^{n-1} dz` (C1 §2.1). -/
def tailG (n : ℕ) (s : ℝ) : ℝ :=
  ∫ z, (1 - discArea z (s / Real.sqrt n)) ^ (n - 1) ∂unitSquareMeasure

lemma discArea_nonneg (z : Pt) (r : ℝ) : 0 ≤ discArea z r := measureReal_nonneg

lemma discArea_le_one (z : Pt) (r : ℝ) : discArea z r ≤ 1 := by
  unfold discArea; exact measureReal_le_one

lemma measurableSet_disc (r : ℝ) :
    MeasurableSet {q : Pt × Pt | euclidDist q.1 q.2 ≤ r} := by
  refine measurableSet_le ?_ measurable_const
  unfold euclidDist sqDist
  fun_prop

lemma measurableSet_disc_slice (z : Pt) (r : ℝ) :
    MeasurableSet {p : Pt | euclidDist z p ≤ r} := by
  refine measurableSet_le ?_ measurable_const
  unfold euclidDist sqDist
  fun_prop

lemma measurable_discArea (r : ℝ) : Measurable (fun z => discArea z r) := by
  have h := measurable_measure_prodMk_left (ν := unitSquareMeasure) (measurableSet_disc r)
  unfold discArea
  simp only [measureReal_def]
  exact h.ennreal_toReal

lemma measurable_tailInt (k : ℕ) (r : ℝ) :
    Measurable (fun z => (1 - discArea z r) ^ k) :=
  ((measurable_const.sub (measurable_discArea r))).pow_const k

lemma integrable_tailInt (k : ℕ) (r : ℝ) :
    Integrable (fun z => (1 - discArea z r) ^ k) unitSquareMeasure := by
  refine Integrable.of_bound (C := 1) (measurable_tailInt k r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ 1 - discArea z r := sub_nonneg.2 (discArea_le_one z r)
  have h1 : 1 - discArea z r ≤ 1 := by linarith [discArea_nonneg z r]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
  exact pow_le_one₀ h0 h1

lemma pi_tail (k : ℕ) (hk : 1 ≤ k) (z : Pt) (r : ℝ) :
    (unitSquarePi k).real {y | r < nnDistTo z y} = (1 - discArea z r) ^ k := by
  haveI : NeZero k := ⟨by omega⟩
  have hset : {y : Fin k → Pt | r < nnDistTo z y} =
      Set.pi Set.univ (fun _ : Fin k => {p : Pt | r < euclidDist z p}) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j; exact lt_of_lt_of_le h (nnDistTo_le z y j)
    · intro h
      obtain ⟨j, hj⟩ := exists_nnDistTo_eq z y
      rw [hj]; exact h j
  rw [hset, measureReal_def, unitSquarePi, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def]
  have hc : {p : Pt | r < euclidDist z p} = {p : Pt | euclidDist z p ≤ r}ᶜ := by
    ext p; simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_disc_slice z r)]
  simp [discArea]

/-- Exact tail: `P(d(z; y) > r) = ∫_S (1 - A(z, r))^k dz` for `k ≥ 1`, `r ≥ 0`. -/
theorem nnLaw_tail_eq (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r) :
    (nnLaw k).real {p | r < nnDistTo p.1 p.2} =
      ∫ z, (1 - discArea z r) ^ k ∂unitSquareMeasure := by
  have hms : MeasurableSet {p : Pt × (Fin k → Pt) | r < nnDistTo p.1 p.2} :=
    measurableSet_lt measurable_const (measurable_nnDistTo k)
  have hm := measurable_measure_prodMk_left (ν := unitSquarePi k) hms
  rw [measureReal_def, nnLaw, Measure.prod_apply hms,
    ← integral_toReal hm.aemeasurable (Filter.Eventually.of_forall fun z => measure_lt_top _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have := pi_tail k hk z r
  rw [measureReal_def] at this
  simpa using this

/-- Layer cake: `E d = ∫₀^∞ ∫_S (1 - A(z, r))^k dz dr` (`Integrable.integral_eq_integral_meas_lt`). -/
theorem integral_nnDistTo_eq_tail (k : ℕ) (hk : 1 ≤ k) :
    ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) =
      ∫ r in Set.Ioi (0 : ℝ), ∫ z, (1 - discArea z r) ^ k ∂unitSquareMeasure := by
  have hI : Integrable (fun p : Pt × (Fin k → Pt) => nnDistTo p.1 p.2) (nnLaw k) :=
    integrable_d_B k hk
  have hnn : 0 ≤ᵐ[nnLaw k] fun p : Pt × (Fin k → Pt) => nnDistTo p.1 p.2 := by
    filter_upwards [ae_nnDistTo_sq_le k hk] with p hp using hp.1
  rw [hI.integral_eq_integral_meas_lt hnn]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => nnLaw_tail_eq k hk r (le_of_lt hr)

/-- Exchangeability: `E N_{k+1} = (k+1) E_{nnLaw k} d` (`nnSum_eq_sum_nnDist`, `integral_nnDist_eq`). -/
theorem integral_nnSum_eq (k : ℕ) :
    ∫ x, nnSum x ∂(unitSquarePi (k + 1)) = (k + 1) * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) := by
  simp_rw [nnSum_eq_sum_nnDist]
  rw [integral_finsetSum _ (fun i _ => integrable_nnDist k i)]
  have h := fun i : Fin (k + 1) => integral_nnDist_eq k i id measurable_id
  simp only [id] at h
  simp [h]

/-- `s ↦ Gₙ(s)` is measurable (antitone in `s`, or `measurable_measure_prodMk_left`); avoids joint
measurability on `S × [0,∞)` (C1 pitfall 8). -/
theorem measurable_tailG (n : ℕ) : Measurable (tailG n) := by
  refine Antitone.measurable fun s s' hss' => ?_
  unfold tailG
  refine integral_mono (integrable_tailInt _ _) (integrable_tailInt _ _) fun z => ?_
  have h1 : s / Real.sqrt n ≤ s' / Real.sqrt n :=
    div_le_div_of_nonneg_right hss' (Real.sqrt_nonneg _)
  have h2 : discArea z (s / Real.sqrt n) ≤ discArea z (s' / Real.sqrt n) := by
    unfold discArea
    refine measureReal_mono (fun p hp => ?_)
    exact le_trans hp h1
  exact pow_le_pow_left₀ (sub_nonneg.2 (discArea_le_one z _)) (by linarith) _

/-- Rescaled layer cake: `E N_n/√n = ∫₀^∞ Gₙ(s) ds` for `n ≥ 2`. -/
theorem expectation_nnSum_div_sqrt (n : ℕ) (hn : 2 ≤ n) :
    (∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n = ∫ s in Set.Ioi (0 : ℝ), tailG n s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [integral_nnSum_eq, integral_nnDistTo_eq_tail k hk]
  set g : ℝ → ℝ := fun r => ∫ z, (1 - discArea z r) ^ k ∂unitSquareMeasure with hg
  have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  set b : ℝ := (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ with hb
  have hbpos : 0 < b := inv_pos.2 hpos
  have htail : ∀ s, tailG (k + 1) s = g (b * s) := by
    intro s
    simp only [tailG, hg, hb, Nat.add_sub_cancel, inv_mul_eq_div]
  simp_rw [htail]
  rw [integral_comp_mul_left_Ioi g 0 hbpos, mul_zero, hb, inv_inv, smul_eq_mul]
  have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  rw [div_eq_iff hpos.ne']
  push_cast at hsq ⊢
  linear_combination (-(∫ r in Set.Ioi (0 : ℝ), g r)) * hsq

/-- Domination, uniform in `n ≥ 2`, from `jointB_tail`: `Gₙ(s) ≤ exp(-s²/16)` for `s ≥ 0`. -/
theorem tailG_le (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 0 ≤ s) :
    tailG n s ≤ Real.exp (-(s ^ 2 / 16)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  set r : ℝ := s / Real.sqrt ((k + 1 : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := div_nonneg hs hpos.le
  have hrr : r ^ 2 * ((k + 1 : ℕ) : ℝ) = s ^ 2 := by
    rw [hr, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have htail : tailG (k + 1) s = (jointB k).real {p | r ^ 2 < nnDistTo p.1 p.2 ^ 2} := by
    have : tailG (k + 1) s = ∫ z, (1 - discArea z r) ^ k ∂unitSquareMeasure := by
      simp [tailG, hr]
    rw [this, ← nnLaw_tail_eq k hk r hr0]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    exact (pow_lt_pow_iff_left₀ hr0 (nnDistTo_nonneg _ _) two_ne_zero).symm
  rw [htail]
  by_cases h2 : r ^ 2 ≤ 2
  · refine (jointB_tail k (r ^ 2) (sq_nonneg r) h2).trans (Real.exp_le_exp.2 ?_)
    have hkk : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    have h3 : s ^ 2 / 16 ≤ k * r ^ 2 / 8 := by
      have : s ^ 2 ≤ 2 * k * r ^ 2 := by
        rw [← hrr]; nlinarith [sq_nonneg r]
      linarith
    linarith
  · have h0 : (jointB k).real {p | r ^ 2 < nnDistTo p.1 p.2 ^ 2} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; left
      refine measure_mono_null (t := {a | ¬ (0 ≤ nnDistTo a.1 a.2 ∧ nnDistTo a.1 a.2 ^ 2 ≤ 2)}) ?_
        (ae_iff.1 (ae_nnDistTo_sq_le k hk))
      intro a ha hb; simp only [Set.mem_ofPred_eq] at ha; linarith [hb.2, not_le.1 h2]
    rw [h0]; exact (Real.exp_pos _).le

lemma tailG_nonneg (n : ℕ) (s : ℝ) : 0 ≤ tailG n s :=
  integral_nonneg fun z => pow_nonneg (sub_nonneg.2 (discArea_le_one z _)) _

end

end BHHLean
