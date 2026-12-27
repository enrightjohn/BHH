import BHHLean.BetaStrip.Region

/-!
# BetaStrip, module 6: strip moments (F3) and expectations of the edge sums

Generic expectation formulas for weights of product form `f t u = a t * b u` (`a`, `b` continuous),
shared by the L1 route and the Jensen route.  `w = 1/k`; `(1 - t/k)^m` is the avoidance weight.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

lemma strip_eq_of_mem {k j : ℕ} (hj : j < k) {y : ℝ} (h1 : (j : ℝ) / k ≤ y)
    (h2 : y < ((j : ℝ) + 1) / k) : strip k y = j := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have a1 := (div_le_iff₀ hk).1 h1
  have a2 := (lt_div_iff₀ hk).1 h2
  have hy : 0 ≤ (k : ℝ) * y := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  unfold strip
  have : ⌊(k : ℝ) * y⌋₊ = j := by
    rw [Nat.floor_eq_iff hy]; constructor <;> nlinarith
  rw [this]; omega

lemma integral_strip_decomp {k : ℕ} (hk : 1 ≤ k) (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hG : ∀ j, Continuous (G j))
    (hFG : ∀ j < k, ∀ y : ℝ, (j : ℝ) / k ≤ y → y < ((j : ℝ) + 1) / k → F y = G j y) :
    ∫ y in (0 : ℝ)..1, F y =
      ∑ j ∈ Finset.range k, ∫ y in (j : ℝ) / k..((j : ℝ) + 1) / k, G j y := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hint : ∀ j < k, IntervalIntegrable F volume ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k) := by
    intro j hj'
    have hle : (j : ℝ) / k ≤ (((j + 1 : ℕ) : ℝ) / k) := by
      gcongr; push_cast; linarith
    refine (intervalIntegrable_congr_uIoo (μ := volume) (f := G j) (g := F) ?_).1
      ((hG j).intervalIntegrable _ _)
    intro x hx
    rw [Set.uIoo_of_le hle] at hx
    symm
    apply hFG j hj' x hx.1.le
    have := hx.2
    push_cast at this
    exact this
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := F) (a := fun j : ℕ => (j : ℝ) / k) (n := k) hint
  simp only [Nat.cast_zero, zero_div, div_self hkne] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.1 hj
  have hle : (j : ℝ) / k ≤ ((j : ℝ) + 1) / k := by gcongr; linarith
  push_cast
  symm
  apply intervalIntegral.integral_congr_ae
  have : ∀ᵐ x : ℝ, x ≠ (((j : ℝ) + 1) / k) := by
    simp [ae_iff, Measure.real]
  filter_upwards [this] with x hx hxI
  rw [Set.uIoc_of_le hle] at hxI
  symm
  apply hFG j hj' x hxI.1.le
  exact lt_of_le_of_ne hxI.2 hx

/-- `∫∫_{[0,1]², same strip} b (y' - y)`. -/
def Ystrip (k : ℕ) (b : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, if strip k y = strip k y' then b (y' - y) else 0

/-- `∫_0^1 b (y - cen (strip y)) dy`. -/
def Ycen (k : ℕ) (b : ℝ → ℝ) : ℝ := ∫ y in (0 : ℝ)..1, b (y - cen k (strip k y))

lemma Ycen_eq {k : ℕ} (hk : 1 ≤ k) {b : ℝ → ℝ} (hb : Continuous b) :
    Ycen k b = ∑ _j ∈ Finset.range k, ∫ x in (-(1 / (2 * (k : ℝ))))..(1 / (2 * (k : ℝ))), b x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold Ycen
  rw [integral_strip_decomp hk _ (fun j y => b (y - cen k j)) (fun j => by fun_prop)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_comp_sub_right (fun x => b x)]
    have e1 : (j : ℝ) / k - cen k j = -(1 / (2 * (k : ℝ))) := by
      unfold cen; field_simp; ring
    have e2 : ((j : ℝ) + 1) / k - cen k j = 1 / (2 * (k : ℝ)) := by
      unfold cen; field_simp; ring
    rw [e1, e2]
  · intro j hj y h1 h2
    rw [strip_eq_of_mem hj h1 h2]

theorem Ycen_one {k : ℕ} (hk : 1 ≤ k) : Ycen k (fun _ => 1) = 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Ycen_eq hk continuous_const]
  simp
  field_simp
  norm_num

theorem Ycen_sq {k : ℕ} (hk : 1 ≤ k) : Ycen k (fun u => u ^ 2) = 1 / (12 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Ycen_eq hk (by fun_prop)]
  simp [integral_pow]
  field_simp
  ring

lemma integral_abs_symm (c : ℝ) (hc : 0 ≤ c) : ∫ x in (-c)..c, |x| = c ^ 2 := by
  have h1 : ∫ x in (-c)..0, |x| = c ^ 2 / 2 := by
    have : ∫ x in (-c)..0, |x| = ∫ x in (-c)..0, -x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [abs_of_nonpos hx.2]
    rw [this, intervalIntegral.integral_neg, integral_id]; ring
  have h2 : ∫ x in (0:ℝ)..c, |x| = c ^ 2 / 2 := by
    have : ∫ x in (0:ℝ)..c, |x| = ∫ x in (0:ℝ)..c, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hc] at hx
      simp only [abs_of_nonneg hx.1]
    rw [this]; simp [integral_id]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), h1, h2]
  ring

theorem Ycen_abs {k : ℕ} (hk : 1 ≤ k) : Ycen k (fun u => |u|) = 1 / (4 * (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Ycen_eq hk (by fun_prop)]
  rw [integral_abs_symm _ (by positivity), Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  field_simp
  ring

lemma Ystrip_eq {k : ℕ} (hk : 1 ≤ k) {b : ℝ → ℝ} (hb : Continuous b) :
    Ystrip k b = ∑ j ∈ Finset.range k, ∫ y in (j : ℝ) / k..((j : ℝ) + 1) / k,
      ∫ y' in (j : ℝ) / k..((j : ℝ) + 1) / k, b (y' - y) := by
  unfold Ystrip
  rw [integral_strip_decomp hk _ (fun j y => ∫ y' in (j : ℝ) / k..((j : ℝ) + 1) / k, b (y' - y))]
  · intro j
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y y' => b (y' - y)) (by fun_prop) _ _
  · intro j hj y h1 h2
    have hs := strip_eq_of_mem hj h1 h2
    simp only [hs]
    rw [integral_strip_decomp hk _ (fun i y' => if i = j then b (y' - y) else 0)]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro h; exact absurd (Finset.mem_range.2 hj) h
    · intro i
      by_cases h : i = j <;> simp [h] <;> fun_prop
    · intro i hi y' h1' h2'
      rw [strip_eq_of_mem hi h1' h2']
      simp [eq_comm]

lemma sq_term (a b : ℝ) :
    ∫ y in a..b, ∫ y' in a..b, (y' - y) ^ 2 = (b - a) ^ 4 / 6 := by
  have h1 : ∀ y : ℝ, ∫ y' in a..b, (y' - y) ^ 2 = ((b - y) ^ 3 - (a - y) ^ 3) / 3 := by
    intro y
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
    norm_num
  simp only [h1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 3), intervalIntegral.integral_comp_sub_left (fun x => x ^ 3), integral_pow, integral_pow]
  ring

lemma abs_term (a b : ℝ) (hab : a ≤ b) :
    ∫ y in a..b, ∫ y' in a..b, |y' - y| = (b - a) ^ 3 / 3 := by
  have h1 : ∀ y ∈ Set.uIcc a b, ∫ y' in a..b, |y' - y| = ((b - y) ^ 2 + (a - y) ^ 2) / 2 := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    rw [intervalIntegral.integral_comp_sub_right (fun x => |x|)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    have e1 : ∫ x in (a - y)..0, |x| = ∫ x in (a - y)..0, -x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith [hy.1])] at hx
      simp only [abs_of_nonpos hx.2]
    have e2 : ∫ x in (0:ℝ)..(b - y), |x| = ∫ x in (0:ℝ)..(b - y), x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith [hy.2])] at hx
      simp only [abs_of_nonneg hx.1]
    rw [e1, e2, intervalIntegral.integral_neg, integral_id, integral_id]
    ring
  rw [intervalIntegral.integral_congr h1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2), intervalIntegral.integral_comp_sub_left (fun x => x ^ 2), integral_pow, integral_pow]
  ring

theorem Ystrip_one {k : ℕ} (hk : 1 ≤ k) : Ystrip k (fun _ => 1) = 1 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Ystrip_eq hk continuous_const]
  have : ∀ j ∈ Finset.range k, ∫ y in (j : ℝ) / k..((j : ℝ) + 1) / k,
      ∫ y' in (j : ℝ) / k..((j : ℝ) + 1) / k, (1 : ℝ) = 1 / (k : ℝ) ^ 2 := by
    intro j _
    simp
    field_simp
    ring
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

theorem Ystrip_sq {k : ℕ} (hk : 1 ≤ k) : Ystrip k (fun u => u ^ 2) = 1 / (6 * (k : ℝ) ^ 3) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Ystrip_eq hk (by fun_prop)]
  have : ∀ j ∈ Finset.range k, ∫ y in (j : ℝ) / k..((j : ℝ) + 1) / k,
      ∫ y' in (j : ℝ) / k..((j : ℝ) + 1) / k, (y' - y) ^ 2 = 1 / (6 * (k : ℝ) ^ 4) := by
    intro j _
    rw [sq_term]
    field_simp
    ring
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

theorem Ystrip_abs {k : ℕ} (hk : 1 ≤ k) : Ystrip k (fun u => |u|) = 1 / (3 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Ystrip_eq hk (by fun_prop)]
  have : ∀ j ∈ Finset.range k, ∫ y in (j : ℝ) / k..((j : ℝ) + 1) / k,
      ∫ y' in (j : ℝ) / k..((j : ℝ) + 1) / k, |y' - y| = 1 / (3 * (k : ℝ) ^ 3) := by
    intro j _
    rw [abs_term _ _ (by gcongr; linarith)]
    field_simp
    ring
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

lemma integral_Icc_unit (f : ℝ → ℝ) :
    ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma integral_triangle {a : ℝ → ℝ} (ha : Continuous a) :
    ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - x), a t = ∫ t in (0 : ℝ)..1, (1 - t) * a t := by
  have h1 : ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - x), a t =
      ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..x, a t := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun x => ∫ t in (0 : ℝ)..x, a t) 1
    simpa using this
  rw [h1]
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x => ∫ t in (0 : ℝ)..x, a t) (u' := a) (v := fun x => x - 1) (v' := fun _ => 1)
    (fun x _ => (ha.integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x _ => (hasDerivAt_id x).sub_const 1)
    (ha.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  simp only [mul_one, sub_self, mul_zero, zero_sub, intervalIntegral.integral_same, zero_mul,
    sub_zero] at h2
  rw [h2, ← intervalIntegral.integral_neg]
  congr 1; ext t; ring

lemma pair_inner {a : ℝ → ℝ} (ha : Continuous a) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x' in (0 : ℝ)..1, (if x < x' then a (x' - x) else 0) = ∫ t in (0 : ℝ)..(1 - x), a t := by
  have h1 : ∫ x' in (0 : ℝ)..x, (if x < x' then a (x' - x) else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [Set.uIcc_of_le hx.1] at hy
      simp [not_lt.2 hy.2]
  have h2 : ∫ x' in x..1, (if x < x' then a (x' - x) else 0) = ∫ x' in x..1, a (x' - x) := by
    apply intervalIntegral.integral_congr_ae
    have : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
    filter_upwards [this] with y hy hyI
    rw [Set.uIoc_of_le hx.2] at hyI
    simp [hyI.1]
  have i1 : IntervalIntegrable (fun x' => if x < x' then a (x' - x) else 0) volume 0 x := by
    refine (intervalIntegrable_congr_uIoo (μ := volume) (f := fun _ => (0 : ℝ)) ?_).1
      intervalIntegrable_const
    intro y hy
    rw [Set.uIoo_of_le hx.1] at hy
    simp [not_lt.2 hy.2.le]
  have i2 : IntervalIntegrable (fun x' => if x < x' then a (x' - x) else 0) volume x 1 := by
    refine (intervalIntegrable_congr_uIoo (μ := volume) (f := fun x' => a (x' - x)) ?_).1
      ((ha.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    intro y hy
    rw [Set.uIoo_of_le hx.2] at hy
    simp [hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) i1 i2, h1, h2, zero_add,
    intervalIntegral.integral_comp_sub_right (fun t => a t)]
  simp

/-- `∫∫_{τ<τ'} g(τ'-τ) = ∫_0^1 (1-t) g(t)`, times the strip factor (independence of `τ` and `y`). -/
theorem integral_pair_factor {k : ℕ} (hk : 1 ≤ k) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) :
    ∫ u, ∫ v, (if strip k u.2 = strip k v.2 ∧ u.1 < v.1 then a (v.1 - u.1) * b (v.2 - u.2) else 0)
        ∂unitSquareMeasure ∂unitSquareMeasure =
      (∫ t in (0 : ℝ)..1, (1 - t) * a t) * Ystrip k b := by
  have key : ∀ u v : Pt, (if strip k u.2 = strip k v.2 ∧ u.1 < v.1 then a (v.1 - u.1) * b (v.2 - u.2)
      else 0) = (if u.1 < v.1 then a (v.1 - u.1) else 0) *
        (if strip k u.2 = strip k v.2 then b (v.2 - u.2) else 0) := by
    intro u v
    by_cases h1 : strip k u.2 = strip k v.2 <;> by_cases h2 : u.1 < v.1 <;> simp [h1, h2]
  simp_rw [key]
  have inner : ∀ u : Pt, ∫ v, (if u.1 < v.1 then a (v.1 - u.1) else 0) *
        (if strip k u.2 = strip k v.2 then b (v.2 - u.2) else 0) ∂unitSquareMeasure =
      (∫ x' in (0 : ℝ)..1, if u.1 < x' then a (x' - u.1) else 0) *
        ∫ y' in (0 : ℝ)..1, if strip k u.2 = strip k y' then b (y' - u.2) else 0 := by
    intro u
    unfold unitSquareMeasure
    rw [integral_prod_mul (fun x' => if u.1 < x' then a (x' - u.1) else 0)
      (fun y' => if strip k u.2 = strip k y' then b (y' - u.2) else 0), integral_Icc_unit,
      integral_Icc_unit]
  simp_rw [inner]
  unfold unitSquareMeasure
  rw [integral_prod_mul (fun x => ∫ x' in (0 : ℝ)..1, if x < x' then a (x' - x) else 0)
    (fun y => ∫ y' in (0 : ℝ)..1, if strip k y = strip k y' then b (y' - y) else 0),
    integral_Icc_unit, integral_Icc_unit]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun x => ∫ t in (0 : ℝ)..(1 - x), a t)]
  · exact integral_triangle ha
  · intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact pair_inner ha hx

/-- One-point factorisation: `∫ a(τ) b(y - c_{strip y}) = (∫ a) · Ycen b`. -/
theorem integral_single_factor {k : ℕ} (hk : 1 ≤ k) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) :
    ∫ u, a u.1 * b (u.2 - cen k (strip k u.2)) ∂unitSquareMeasure =
      (∫ t in (0 : ℝ)..1, a t) * Ycen k b := by
  unfold unitSquareMeasure Ycen
  rw [integral_prod_mul (fun x => a x) (fun y => b (y - cen k (strip k y))), integral_Icc_unit,
    integral_Icc_unit]

lemma exists_bound_cont {a : ℝ → ℝ} (ha : Continuous a) : ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ 1 → |a t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have := hC t (by rw [Set.mem_Icc]; constructor <;> linarith [abs_le.1 ht])
  exact le_trans (by simpa using this) (le_max_left _ _)

lemma measurable_cen (k : ℕ) : Measurable (cen k) := measurable_from_nat

lemma abs_sub_le_one_of_mem {u v : Pt} (hu : u ∈ unitSquare) (hv : v ∈ unitSquare) :
    |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
  simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hu hv
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2, hv.1.1, hv.1.2, hv.2.1, hv.2.2]

lemma abs_sub_cen_le_one {k : ℕ} (hk : 1 ≤ k) {u : Pt} (hu : u ∈ unitSquare) :
    |u.2 - cen k (strip k u.2)| ≤ 1 ∧ |cen k (strip k u.2) - u.2| ≤ 1 := by
  have h := cen_mem (strip_lt hk u.2)
  simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hu h
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hu.2.1, hu.2.2, h.1, h.2]

lemma ae_prod_mem : ∀ᵐ x ∂(unitSquareMeasure.prod unitSquareMeasure),
    x.1 ∈ unitSquare ∧ x.2 ∈ unitSquare := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := unitSquareMeasure) (ν := unitSquareMeasure)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := unitSquareMeasure) (ν := unitSquareMeasure)
  filter_upwards [h1.ae ae_mem_unitSquare, h2.ae ae_mem_unitSquare] with x hx1 hx2 using ⟨hx1, hx2⟩

/-! ## Expectations of the four edge sums for product weights `a t * b u` -/

theorem expect_pairSum {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ u, 0 ≤ b u) :
    ∫ q, pairSum k (fun t u => a t * b u) q ∂(unitSquarePi n) =
      n * (n - 1) *
        ((∫ t in (0 : ℝ)..1, (1 - t) * (a t * (1 - t / k) ^ (n - 2))) * Ystrip k b) := by
  set F : Pt → Pt → ℝ := fun u v =>
    if strip k u.2 = strip k v.2 ∧ u.1 < v.1 then a (v.1 - u.1) * b (v.2 - u.2) else 0 with hF
  set R : Pt → Pt → Set Pt := fun u v => band k (strip k u.2) u.1 v.1 with hRdef
  have hset : MeasurableSet {x : Pt × Pt | strip k x.1.2 = strip k x.2.2 ∧ x.1.1 < x.2.1} :=
    (measurableSet_eq_fun ((measurable_strip k).comp (measurable_snd.comp measurable_fst))
      ((measurable_strip k).comp (measurable_snd.comp measurable_snd))).inter
      (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.ite hset ?_ measurable_const
    fun_prop
  have hF0 : ∀ u v, 0 ≤ F u v := by
    intro u v; simp only [hF]; split_ifs
    · exact mul_nonneg (ha0 _) (hb0 _)
    · exact le_rfl
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_cont ha
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_cont hb
  have hFi : Integrable (Function.uncurry F) (unitSquareMeasure.prod unitSquareMeasure) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (Ca * Cb) ?_
    filter_upwards [ae_prod_mem] with x hx
    obtain ⟨h1, h2⟩ := abs_sub_le_one_of_mem hx.1 hx.2
    simp only [Function.uncurry, hF]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCa _ h1) (hCb _ h2) (abs_nonneg _) hCa0
    · simpa using mul_nonneg hCa0 hCb0
  have hR : MeasurableSet {x : Pt × Pt × Pt | x.2.2 ∈ R x.1 x.2.1} := by
    have : {x : Pt × Pt × Pt | x.2.2 ∈ R x.1 x.2.1} =
        {x | strip k x.2.2.2 = strip k x.1.2} ∩ ({x | x.1.1 < x.2.2.1} ∩ {x | x.2.2.1 < x.2.1.1}) := by
      ext x; simp [hRdef, band]
    rw [this]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_eq_fun ((measurable_strip k).comp (by fun_prop))
        ((measurable_strip k).comp (by fun_prop))
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
  have h := expect_pair_avoid n hn F R hFm hF0 hFi hR
  have hL : ∀ q : Fin n → Pt, pairSum k (fun t u => a t * b u) q =
      ∑ a : Fin n, ∑ b : Fin n,
        if a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → q c ∉ R (q a) (q b) then F (q a) (q b) else 0 := by
    intro q
    unfold pairSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    by_cases h1 : i ≠ i'
    · by_cases h2 : strip k (q i).2 = strip k (q i').2 ∧ (q i).1 < (q i').1
      · simp [hF, hRdef, band, h1, h2]
      · have e : F (q i) (q i') = 0 := by simp only [hF]; rw [if_neg h2]
        rw [e, if_neg]
        · simp
        · rintro ⟨_, h3, h4, _⟩; exact h2 ⟨h3, h4⟩
    · simp [h1]
  simp_rw [hL]
  rw [h]
  congr 1
  have h2 : ∫ u, ∫ v, F u v * (1 - unitSquareMeasure.real (R u v)) ^ (n - 2) ∂unitSquareMeasure
      ∂unitSquareMeasure = ∫ u, ∫ v, (if strip k u.2 = strip k v.2 ∧ u.1 < v.1 then
        (a (v.1 - u.1) * (1 - (v.1 - u.1) / k) ^ (n - 2)) * b (v.2 - u.2) else 0)
        ∂unitSquareMeasure ∂unitSquareMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare] with u hu
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare] with v hv
    by_cases h : strip k u.2 = strip k v.2 ∧ u.1 < v.1
    · simp only [hF, hRdef, h, and_self, if_true]
      rw [measure_band hk (strip_lt hk _) hu.1.1 h.2.le hv.1.2]
      ring
    · simp [hF, h]
  rw [h2, integral_pair_factor hk (a := fun t => a t * (1 - t / k) ^ (n - 2)) (by fun_prop) hb]

theorem expect_startSum {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ u, 0 ≤ b u) :
    ∫ q, startSum k (fun t u => a t * b u) q ∂(unitSquarePi n) =
      n * ((∫ t in (0 : ℝ)..1, a t * (1 - t / k) ^ (n - 1)) * Ycen k b) := by
  set F : Pt → ℝ := fun u => a u.1 * b (u.2 - cen k (strip k u.2)) with hF
  obtain ⟨R, hRdef⟩ : ∃ R : Pt → Set Pt, R = fun u => {z | strip k z.2 = strip k u.2 ∧ z.1 < u.1} := ⟨_, rfl⟩
  have hFm : Measurable F := by
    have : Measurable fun u : Pt => u.2 - cen k (strip k u.2) :=
      measurable_snd.sub ((measurable_cen k).comp ((measurable_strip k).comp measurable_snd))
    exact (ha.measurable.comp measurable_fst).mul (hb.measurable.comp this)
  have hF0 : ∀ u, 0 ≤ F u := fun u => mul_nonneg (ha0 _) (hb0 _)
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_cont ha
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_cont hb
  have hFi : Integrable F unitSquareMeasure := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (Ca * Cb) ?_
    filter_upwards [ae_mem_unitSquare] with u hu
    rw [Real.norm_eq_abs, hF, abs_mul]
    exact mul_le_mul (hCa _ (by simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hu
                                rw [abs_le]; constructor <;> linarith [hu.1.1, hu.1.2]))
      (hCb _ (abs_sub_cen_le_one hk hu).1 |> fun h => h) (abs_nonneg _) hCa0
  have hR : MeasurableSet {x : Pt × Pt | x.2 ∈ R x.1} := by
    rw [hRdef]
    show MeasurableSet ({x : Pt × Pt | strip k x.2.2 = strip k x.1.2} ∩ {x | x.2.1 < x.1.1})
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun ((measurable_strip k).comp (by fun_prop))
        ((measurable_strip k).comp (by fun_prop))
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
  have h := expect_single_avoid n hn F R hFm hF0 hFi hR
  have hL : ∀ q : Fin n → Pt, startSum k (fun t u => a t * b u) q =
      ∑ a : Fin n, if ∀ c, c ≠ a → q c ∉ R (q a) then F (q a) else 0 := by
    intro q
    unfold startSum
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ ?_ rfl
    · simp [hRdef]
    · simp [hF]
  rw [integral_congr_ae (Filter.Eventually.of_forall hL), h]
  congr 1
  have h2 : ∫ u, F u * (1 - unitSquareMeasure.real (R u)) ^ (n - 1) ∂unitSquareMeasure =
      ∫ u, (a u.1 * (1 - u.1 / k) ^ (n - 1)) * b (u.2 - cen k (strip k u.2)) ∂unitSquareMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare] with u hu
    simp only [hF, hRdef]
    rw [measure_band_left hk (strip_lt hk _) hu.1.1 hu.1.2]
    ring
  rw [h2, integral_single_factor hk (a := fun t => a t * (1 - t / k) ^ (n - 1)) (by fun_prop) hb]

/-- Same value as `startSum` (reflection `τ ↦ 1 - τ`; `b` even so `c - y` ↔ `y - c`). -/
theorem expect_endSum {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ u, 0 ≤ b u) (hbe : ∀ u, b (-u) = b u) :
    ∫ q, endSum k (fun t u => a t * b u) q ∂(unitSquarePi n) =
      n * ((∫ t in (0 : ℝ)..1, a t * (1 - t / k) ^ (n - 1)) * Ycen k b) := by
  set F : Pt → ℝ := fun u => a (1 - u.1) * b (cen k (strip k u.2) - u.2) with hF
  obtain ⟨R, hRdef⟩ : ∃ R : Pt → Set Pt, R = fun u => {z | strip k z.2 = strip k u.2 ∧ u.1 < z.1} := ⟨_, rfl⟩
  have hFm : Measurable F := by
    have : Measurable fun u : Pt => cen k (strip k u.2) - u.2 :=
      ((measurable_cen k).comp ((measurable_strip k).comp measurable_snd)).sub measurable_snd
    exact (ha.measurable.comp (measurable_const.sub measurable_fst)).mul (hb.measurable.comp this)
  have hF0 : ∀ u, 0 ≤ F u := fun u => mul_nonneg (ha0 _) (hb0 _)
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_cont ha
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_cont hb
  have hFi : Integrable F unitSquareMeasure := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (Ca * Cb) ?_
    filter_upwards [ae_mem_unitSquare] with u hu
    rw [Real.norm_eq_abs, hF, abs_mul]
    exact mul_le_mul (hCa _ (by simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hu
                                rw [abs_le]; constructor <;> linarith [hu.1.1, hu.1.2]))
      (hCb _ (abs_sub_cen_le_one hk hu).2) (abs_nonneg _) hCa0
  have hR : MeasurableSet {x : Pt × Pt | x.2 ∈ R x.1} := by
    rw [hRdef]
    show MeasurableSet ({x : Pt × Pt | strip k x.2.2 = strip k x.1.2} ∩ {x | x.1.1 < x.2.1})
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun ((measurable_strip k).comp (by fun_prop))
        ((measurable_strip k).comp (by fun_prop))
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
  have h := expect_single_avoid n hn F R hFm hF0 hFi hR
  have hL : ∀ q : Fin n → Pt, endSum k (fun t u => a t * b u) q =
      ∑ a : Fin n, if ∀ c, c ≠ a → q c ∉ R (q a) then F (q a) else 0 := by
    intro q
    unfold endSum
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ ?_ rfl
    · simp [hRdef]
    · simp [hF]
  rw [integral_congr_ae (Filter.Eventually.of_forall hL), h]
  congr 1
  have h2 : ∫ u, F u * (1 - unitSquareMeasure.real (R u)) ^ (n - 1) ∂unitSquareMeasure =
      ∫ u, (a (1 - u.1) * (1 - (1 - u.1) / k) ^ (n - 1)) * b (u.2 - cen k (strip k u.2))
        ∂unitSquareMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare] with u hu
    simp only [hF, hRdef]
    rw [measure_band_right hk (strip_lt hk _) hu.1.1 hu.1.2]
    have : b (cen k (strip k u.2) - u.2) = b (u.2 - cen k (strip k u.2)) := by
      rw [← hbe (u.2 - cen k (strip k u.2))]; congr 1; ring
    rw [this]; ring
  rw [h2, integral_single_factor hk
    (a := fun t => a (1 - t) * (1 - (1 - t) / k) ^ (n - 1)) (by fun_prop) hb]
  congr 1
  have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t => a t * (1 - t / k) ^ (n - 1)) 1
  simpa using this

theorem expect_emptySum {n k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ → ℝ) :
    ∫ q, emptySum k f q ∂(unitSquarePi n) = k * (1 - 1 / (k : ℝ)) ^ n * f 1 0 := by
  have hset : ∀ j : ℕ, MeasurableSet {q : Fin n → Pt | ∀ c, q c ∉ {z : Pt | strip k z.2 = j}} := by
    intro j
    have : {q : Fin n → Pt | ∀ c, q c ∉ {z : Pt | strip k z.2 = j}} =
        ⋂ c, (fun q : Fin n → Pt => q c) ⁻¹' {z : Pt | strip k z.2 = j}ᶜ := by
      ext q; simp
    rw [this]
    refine MeasurableSet.iInter fun c => ?_
    exact (measurable_pi_apply c) (((measurable_strip k).comp measurable_snd)
      (measurableSet_singleton j)).compl
  have hterm : ∀ j : Fin k, ∫ q, (if ∀ c, strip k (q c).2 ≠ j.val then f 1 0 else 0)
      ∂(unitSquarePi n) = (1 - 1 / (k : ℝ)) ^ n * f 1 0 := by
    intro j
    have e : (fun q : Fin n → Pt => if ∀ c, strip k (q c).2 ≠ j.val then f 1 0 else 0) =
        Set.indicator {q : Fin n → Pt | ∀ c, q c ∉ {z : Pt | strip k z.2 = j.val}}
          (fun _ => f 1 0) := by
      ext q
      simp [Set.indicator]
    rw [e, integral_indicator_const _ (hset j.val), smul_eq_mul,
      prob_avoid n (R := {z : Pt | strip k z.2 = j.val})
      (measurableSet_eq_fun ((measurable_strip k).comp measurable_snd) measurable_const),
      measure_strip hk j.2]
  unfold emptySum
  rw [integral_finsetSum]
  · simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro j _
    have e : (fun q : Fin n → Pt => if ∀ c, strip k (q c).2 ≠ j.val then f 1 0 else 0) =
        Set.indicator {q : Fin n → Pt | ∀ c, q c ∉ {z : Pt | strip k z.2 = j.val}}
          (fun _ => f 1 0) := by
      ext q
      simp [Set.indicator]
    rw [e]
    exact (integrable_const (f 1 0)).indicator (hset j.val)

end

end BetaStrip

end BHHLean
