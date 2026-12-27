import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeom
import BHHLean.NNTailAux_B

/-!
# P1, P1': nearest-neighbour distances for iid uniform points of the cube (D1 §1.3)

SKELETON.  Joint law `cubeMeasure d ⊗ cubePi d k` of a fresh point `z` and `k` iid uniform points,
`d(z; x) = nnDistTo z x`.  D1 proof:

* ball volume in the cube: for `r ≤ 1/2` and `z ∈ Q` the box `z + ∏ᵢ sᵢ[0, r/√d]` (direction `sᵢ`
  towards the farther face) lies in `Q ∩ B(z, r)`, so `vol ≥ d^(-d/2) r^d` (`cube_ball_measure_ge`);
  upper: the ball is inside the box `z + [-r, r]^d` (`cube_ball_measure_le`);
* tail `P(d > r) ≤ exp(-k d^(-d/2) r^d)` (`nnLaw_tail_le`), layer cake with `e^{-y} ≤ y^{-2}` on
  `s ≤ 1/4` and `e^{-y} ≤ y^{-2/d}` on `s ∈ (1/4, d]` gives `E d² ≤ d(4d+2) k^{-2/d}` (`d ≥ 2`);
* lower: union bound `P(d < r) ≤ k (2r)^d`, `r = (2(k+1))^{-1/d}/2` gives `E d ≥ r/2`.
Exponents are `rpow` with the real exponent `-(2/d)` cast before dividing.
-/

open MeasureTheory

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- The joint law of `(z, x)`: a fresh uniform point and `k` iid uniform points. -/
def nnLaw (d k : ℕ) : Measure (Pt d × (Fin k → Pt d)) :=
  (cubeMeasure d).prod (cubePi d k)

instance (d k : ℕ) : IsProbabilityMeasure (nnLaw d k) := by unfold nnLaw; infer_instance

/-- **Bridge / exchangeability.** For `x ∼ cubePi d (k+1)` and any index `i`, `φ (d_i)` has the
same expectation as `φ (d(z; x))` under `nnLaw d k` (`measurePreserving_piFinSuccAbove`). -/
theorem integral_nnDist_eq (k : ℕ) (i : Fin (k + 1)) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ x, φ (nnDist x i) ∂(cubePi d (k + 1)) = ∫ p, φ (nnDistTo p.1 p.2) ∂(nnLaw d k) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => cubeMeasure d) i
  exact hmp.integral_comp' (g := fun q : Pt d × (Fin k → Pt d) => φ (nnDistTo q.1 q.2))

lemma measurable_nnDist_aux (k : ℕ) (i : Fin (k + 1)) :
    Measurable (fun x : Fin (k + 1) → Pt d => nnDist x i) := by
  have h2 : Measurable (fun x : Fin (k + 1) → Pt d => ((x i, x ∘ i.succAbove) : Pt d × (Fin k → Pt d))) :=
    Measurable.prodMk (measurable_pi_apply i)
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (i.succAbove j))
  exact ((measurable_nnDistTo k).comp h2 :)

lemma ae_nnDist_le_aux (k : ℕ) (i : Fin (k + 1)) :
    ∀ᵐ x ∂cubePi d (k + 1), 0 ≤ nnDist x i ∧ nnDist x i ≤ Real.sqrt d := by
  filter_upwards [ae_mem_unitCube_pi (d := d) (k + 1)] with x hx
  refine ⟨nnDist_nonneg x i, ?_⟩
  cases k with
  | zero => simp [nnDist, nnDistTo]
  | succ m =>
    exact (nnDistTo_le _ _ 0).trans (euclidDist_le_sqrt_dim (hx _) (hx _))

/-- `d_i` is integrable for `cubePi d (k+1)` (measurable, `≤ √d` a.e.). -/
theorem integrable_nnDist (k : ℕ) (i : Fin (k + 1)) :
    Integrable (fun x : Fin (k + 1) → Pt d => nnDist x i) (cubePi d (k + 1)) := by
  refine Integrable.of_bound (C := Real.sqrt d) (measurable_nnDist_aux k i).aestronglyMeasurable ?_
  filter_upwards [ae_nnDist_le_aux (d := d) k i] with x hx
  rw [Real.norm_of_nonneg hx.1]; exact hx.2

/-- `d_i²` is integrable for `cubePi d (k+1)`. -/
theorem integrable_nnDist_sq (k : ℕ) (i : Fin (k + 1)) :
    Integrable (fun x : Fin (k + 1) → Pt d => nnDist x i ^ 2) (cubePi d (k + 1)) := by
  refine Integrable.of_bound (C := d)
    ((measurable_nnDist_aux k i).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_nnDist_le_aux (d := d) k i] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)
  nlinarith [hx.1, hx.2]

lemma ae_nnDistTo_le (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ p ∂(nnLaw d k), 0 ≤ nnDistTo p.1 p.2 ∧ nnDistTo p.1 p.2 ≤ Real.sqrt d := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := cubeMeasure d)
    (ν := cubePi d k)).ae ae_mem_unitCube
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := cubeMeasure d)
    (ν := cubePi d k)).ae (ae_mem_unitCube_pi (d := d) k)
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨nnDistTo_nonneg _ _,
    (nnDistTo_le p.1 p.2 ⟨0, hk⟩).trans (euclidDist_le_sqrt_dim hp1 (hp2 _))⟩

lemma integrable_nnDistTo (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun p : Pt d × (Fin k → Pt d) => nnDistTo p.1 p.2) (nnLaw d k) := by
  refine Integrable.of_bound (C := Real.sqrt d) (measurable_nnDistTo k).aestronglyMeasurable ?_
  filter_upwards [ae_nnDistTo_le (d := d) k hk] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
  exact hp.2

lemma integrable_nnDistTo_sq (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun p : Pt d × (Fin k → Pt d) => nnDistTo p.1 p.2 ^ 2) (nnLaw d k) := by
  refine Integrable.of_bound (C := d)
    ((measurable_nnDistTo k).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_nnDistTo_le (d := d) k hk] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)
  nlinarith [hp.1, hp.2]

/-! ### Ball volumes in the cube -/

lemma abs_sub_le_euclidDist (a b : Pt d) (i : Fin d) : |a i - b i| ≤ euclidDist a b := by
  unfold euclidDist sqDist
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => (a i - b i) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma cubeMeasure_pi_Icc (c s : Fin d → ℝ) :
    cubeMeasure d (Set.univ.pi fun i => Set.Icc (c i) (c i + s i)) ≤
      ∏ i, ENNReal.ofReal (s i) := by
  unfold cubeMeasure
  rw [Measure.pi_pi]
  refine Finset.prod_le_prod' fun i _ => ?_
  calc (volume.restrict (Set.Icc (0:ℝ) 1)) (Set.Icc (c i) (c i + s i)) ≤ volume (Set.Icc (c i) (c i + s i)) :=
        Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (s i) := by rw [Real.volume_Icc]; congr 1; ring

/-- **Ball volume, lower bound (D1 §1.3).** `z ∈ Q`, `0 < r ≤ 1/2`:
`vol(B(z,r) ∩ Q) ≥ d^(-d/2) r^d` (box `z + ∏ sᵢ[0, r/√d]`). -/
theorem cube_ball_measure_ge (hd : 1 ≤ d) {z : Pt d} (hz : z ∈ unitCube d) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1 / 2) :
    ((d : ℝ) ^ ((d : ℝ) / 2))⁻¹ * r ^ d ≤ (cubeMeasure d).real {y | euclidDist z y ≤ r} := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd1
  set s := r / Real.sqrt d with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ 1 / 2 := by
    calc s ≤ r := div_le_self hr0.le hsd
      _ ≤ 1/2 := hr
  have hex : ∀ i, ∃ c, Set.Icc c (c+s) ⊆ Set.Icc (0:ℝ) 1 ∧ z i ∈ Set.Icc c (c+s) := fun i =>
    BHHLean.exists_interval_aux (z i) s (by simpa [unitCube] using hz i (Set.mem_univ i)) hs0.le hs2
  choose c hc1 hc2 using hex
  set B : Set (Pt d) := Set.univ.pi fun i => Set.Icc (c i) (c i + s) with hB
  have hBsub : B ⊆ {y | euclidDist z y ≤ r} := by
    intro y hy
    show euclidDist z y ≤ r
    have : euclidDist z y ≤ Real.sqrt d * s := by
      refine euclidDist_le_sqrt_mul z y hs0.le fun i => ?_
      have h1 := hy i (Set.mem_univ i)
      have h2 := hc2 i
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc euclidDist z y ≤ Real.sqrt d * s := this
      _ = r := by rw [hs]; field_simp
  have hBmeas : cubeMeasure d B = ∏ _i : Fin d, ENNReal.ofReal s := by
    unfold cubeMeasure
    rw [hB, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr (hc1 i), Real.volume_Icc]
    congr 1; ring
  have hB' : (cubeMeasure d).real B = s ^ d := by
    rw [measureReal_def, hBmeas, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow hs0.le, ENNReal.toReal_ofReal (by positivity)]
  have hsd' : s ^ d = ((d : ℝ) ^ ((d : ℝ) / 2))⁻¹ * r ^ d := by
    rw [hs, div_pow, div_eq_inv_mul]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [← hsd', ← hB']
  exact measureReal_mono hBsub

/-- **Ball volume, upper bound (D1 §1.3, P1').** For every `z`, `r ≥ 0`:
`vol(B(z,r) ∩ Q) ≤ (2r)^d` (the ball lies in the box `z + [-r, r]^d`). -/
theorem cube_ball_measure_le (z : Pt d) {r : ℝ} (hr : 0 ≤ r) :
    (cubeMeasure d).real {y | euclidDist z y < r} ≤ (2 * r) ^ d := by
  have hsub : {y : Pt d | euclidDist z y < r} ⊆
      Set.univ.pi fun i => Set.Icc (z i - r) ((z i - r) + 2 * r) := by
    intro y hy i _
    have := abs_sub_le_euclidDist z y i
    have h2 : |z i - y i| < r := lt_of_le_of_lt this hy
    rw [abs_lt] at h2
    constructor <;> linarith
  have h1 := (measure_mono hsub).trans (cubeMeasure_pi_Icc (fun i => z i - r) (fun _ => 2 * r))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (h1.trans (by rw [← ENNReal.ofReal_pow (by positivity)]))

/-- **NN tail (D1 §1.3).** `k ≥ 1`, `0 < r ≤ 1/2`: `P(d(z;x) > r) ≤ exp(-k d^(-d/2) r^d)` under
`nnLaw d k` (`(1 - p)^k ≤ e^{-kp}` and `cube_ball_measure_ge`, for a.e. `z ∈ Q`). -/
theorem nnLaw_tail_le (hd : 1 ≤ d) (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    (nnLaw d k).real {p | r < nnDistTo p.1 p.2} ≤
      Real.exp (-((k : ℝ) * ((d : ℝ) ^ ((d : ℝ) / 2))⁻¹ * r ^ d)) := by
  set c : ℝ := ((d : ℝ) ^ ((d : ℝ) / 2))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hmeas : ∀ z : Pt d, Measurable fun y : Pt d => euclidDist z y := fun z => by
    unfold euclidDist sqDist; fun_prop
  have key : ∀ z ∈ unitCube d, (cubePi d k).real {x | r < nnDistTo z x} ≤
      Real.exp (-((k : ℝ) * c * r ^ d)) := by
    intro z hz
    set A : Set (Pt d) := {y | r < euclidDist z y} with hA
    have hBm : MeasurableSet {y : Pt d | euclidDist z y ≤ r} :=
      measurableSet_le (hmeas z) measurable_const
    have hsub : {x : Fin k → Pt d | r < nnDistTo z x} ⊆ Set.univ.pi fun _ => A := by
      intro x hx j _
      exact lt_of_lt_of_le hx (nnDistTo_le z x j)
    have h1 : cubePi d k (Set.univ.pi fun _ => A) = (cubeMeasure d A) ^ k := by
      unfold cubePi
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hAc : (cubeMeasure d).real A = 1 - (cubeMeasure d).real {y | euclidDist z y ≤ r} := by
      have : A = {y | euclidDist z y ≤ r}ᶜ := by ext y; simp [hA]
      rw [this, probReal_compl_eq_one_sub hBm]
    have hp := cube_ball_measure_ge hd hz hr0 hr
    have hq : (cubeMeasure d).real A ≤ Real.exp (-(c * r ^ d)) := by
      rw [hAc]
      calc 1 - (cubeMeasure d).real {y | euclidDist z y ≤ r}
          ≤ Real.exp (-(cubeMeasure d).real {y | euclidDist z y ≤ r}) := by
            linarith [Real.add_one_le_exp (-(cubeMeasure d).real {y | euclidDist z y ≤ r})]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    calc (cubePi d k).real {x | r < nnDistTo z x}
        ≤ (cubePi d k).real (Set.univ.pi fun _ => A) := measureReal_mono hsub
      _ = ((cubeMeasure d).real A) ^ k := by
          rw [measureReal_def, h1, ENNReal.toReal_pow]; rfl
      _ ≤ (Real.exp (-(c * r ^ d))) ^ k := pow_le_pow_left₀ measureReal_nonneg hq k
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hS : MeasurableSet {p : Pt d × (Fin k → Pt d) | r < nnDistTo p.1 p.2} :=
    measurableSet_lt measurable_const (measurable_nnDistTo k)
  rw [measureReal_def]
  have hle : nnLaw d k {p : Pt d × (Fin k → Pt d) | r < nnDistTo p.1 p.2} ≤
      ENNReal.ofReal (Real.exp (-((k : ℝ) * c * r ^ d))) := by
    unfold nnLaw
    rw [Measure.prod_apply hS]
    calc ∫⁻ z, cubePi d k (Prod.mk z ⁻¹' {p : Pt d × (Fin k → Pt d) | r < nnDistTo p.1 p.2})
          ∂cubeMeasure d
        ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (-((k : ℝ) * c * r ^ d))) ∂cubeMeasure d := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_unitCube] with z hz
          have := key z hz
          rw [measureReal_def] at this
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
            (Real.exp_pos _).le).mpr this
      _ = _ := by simp
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hle

/-- **NN lower tail (D1 §1.3, P1').** `k ≥ 1`, `r ≥ 0`: `P(d(z;x) < r) ≤ k (2r)^d`
(union bound over the `k` points and `cube_ball_measure_le`). -/
theorem nnLaw_lt_le (k : ℕ) (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    (nnLaw d k).real {p | nnDistTo p.1 p.2 < r} ≤ k * (2 * r) ^ d := by
  have : NeZero k := ⟨by omega⟩
  have hmeas : ∀ z : Pt d, Measurable fun y : Pt d => euclidDist z y := fun z => by
    unfold euclidDist sqDist; fun_prop
  have hmj : ∀ j : Fin k, MeasurableSet {p : Pt d × (Fin k → Pt d) | euclidDist p.1 (p.2 j) < r} :=
    fun j => measurableSet_lt (by unfold euclidDist sqDist; fun_prop) measurable_const
  have hsub : {p : Pt d × (Fin k → Pt d) | nnDistTo p.1 p.2 < r} ⊆
      ⋃ j : Fin k, {p | euclidDist p.1 (p.2 j) < r} := by
    intro p hp
    obtain ⟨j, hj⟩ := exists_nnDistTo_eq p.1 p.2
    exact Set.mem_iUnion.mpr ⟨j, by simpa [hj] using hp⟩
  have hone : ∀ j : Fin k, nnLaw d k {p | euclidDist p.1 (p.2 j) < r} ≤
      ENNReal.ofReal ((2 * r) ^ d) := by
    intro j
    unfold nnLaw
    rw [Measure.prod_apply (hmj j)]
    calc ∫⁻ z, cubePi d k (Prod.mk z ⁻¹' {p : Pt d × (Fin k → Pt d) | euclidDist p.1 (p.2 j) < r})
          ∂cubeMeasure d
        ≤ ∫⁻ _z, ENNReal.ofReal ((2 * r) ^ d) ∂cubeMeasure d := by
          refine lintegral_mono fun z => ?_
          have hB : MeasurableSet {y : Pt d | euclidDist z y < r} :=
            measurableSet_lt (hmeas z) measurable_const
          have : cubePi d k (Prod.mk z ⁻¹' {p : Pt d × (Fin k → Pt d) |
              euclidDist p.1 (p.2 j) < r}) = cubeMeasure d {y | euclidDist z y < r} := by
            have := (measurePreserving_eval (fun _ : Fin k => cubeMeasure d) j).measure_preimage
              hB.nullMeasurableSet
            exact this
          rw [this]
          have h2 := cube_ball_measure_le (d := d) z hr
          rw [measureReal_def] at h2
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
            (by positivity)).mpr h2
      _ = _ := by simp
  have hle : nnLaw d k {p | nnDistTo p.1 p.2 < r} ≤ ENNReal.ofReal ((k : ℝ) * (2 * r) ^ d) := by
    calc nnLaw d k {p | nnDistTo p.1 p.2 < r}
        ≤ nnLaw d k (⋃ j : Fin k, {p | euclidDist p.1 (p.2 j) < r}) := measure_mono hsub
      _ ≤ ∑ j : Fin k, nnLaw d k {p | euclidDist p.1 (p.2 j) < r} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin k, ENNReal.ofReal ((2 * r) ^ d) := Finset.sum_le_sum fun j _ => hone j
      _ = ENNReal.ofReal ((k : ℝ) * (2 * r) ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-! ### P1 and P1' -/

/-- Tail bound for all `t > 0`: `P(D > t) ≤ exp(-κ t^d)` with `κ = k c / (2√d)^d`, `c = d^(-d/2)`
(`nnLaw_tail_le` at `r = t/(2√d) ≤ 1/2` for `t ≤ √d`; the event is null for `t > √d`). -/
lemma nnLaw_tail_all (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    (nnLaw d k).real {p | t < nnDistTo p.1 p.2} ≤
      Real.exp (-((k : ℝ) * (((d : ℝ) ^ ((d : ℝ) / 2))⁻¹ / (2 * Real.sqrt d) ^ d) *
        t ^ (d : ℝ))) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd1
  by_cases h : t ≤ Real.sqrt d
  · set r := t / (2 * Real.sqrt d) with hr
    have hr0 : 0 < r := by positivity
    have hr2 : r ≤ 1 / 2 := by
      rw [hr, div_le_iff₀ (by positivity)]; nlinarith
    have hrt : r ≤ t := by
      rw [hr, div_le_iff₀ (by positivity)]; nlinarith
    have h1 := nnLaw_tail_le (d := d) hd k hr0 hr2
    refine le_trans (measureReal_mono (fun p hp => lt_of_le_of_lt hrt hp) ) (h1.trans ?_)
    apply le_of_eq
    congr 1
    rw [Real.rpow_natCast, hr, div_pow]
    field_simp
  · push_neg at h
    have hz : (nnLaw d k).real {p | t < nnDistTo p.1 p.2} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      have := ae_nnDistTo_le (d := d) k hk
      rw [ae_iff] at this
      refine measure_mono_null (fun p hp => ?_) this
      simp only [Set.mem_setOf_eq] at hp ⊢
      intro hh
      linarith [hh.2]
    rw [hz]; exact (Real.exp_pos _).le

/-- **P1 (NN tail, second moment).** `d ≥ 2`: `E d(z; x₁…x_k)² ≤ C_d² k^{-2/d}` for `k ≥ 1`
(layer cake with `g t = 2t`, tail `exp(-κ t^d)`, and the Gamma integral
`∫₀^∞ t exp(-κ t^d) dt = κ^(-2/d) Γ(2/d) / d`). -/
theorem integral_nnDistTo_sq_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw d k) ≤ C * (k : ℝ) ^ (-(2 / (d : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
  have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  set a : ℝ := ((d : ℝ) ^ ((d : ℝ) / 2))⁻¹ / (2 * Real.sqrt d) ^ d with ha
  have ha0 : 0 < a := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
    rw [ha]; positivity
  have hG : 0 < Real.Gamma (2 / (d : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨2 * (a ^ (-(2 / (d : ℝ))) * (1 / (d : ℝ)) * Real.Gamma (2 / (d : ℝ))), by positivity, ?_⟩
  intro k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set κ : ℝ := (k : ℝ) * a with hκ
  have hκ0 : 0 < κ := mul_pos hk0 ha0
  set μ := nnLaw d k with hμ
  set f : Pt d × (Fin k → Pt d) → ℝ := fun p => nnDistTo p.1 p.2 with hf
  have hfm : Measurable f := measurable_nnDistTo k
  have hfn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun p => nnDistTo_nonneg _ _
  have hgi : ∀ t > (0:ℝ), IntervalIntegrable (fun t : ℝ => 2 * t) MeasureTheory.volume 0 t :=
    fun t _ => (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hgn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))), 0 ≤ 2 * t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact by have : (0:ℝ) < t := ht; positivity
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ hfn hfm.aemeasurable hgi hgn
  have hLHS : ∀ p, (∫ t in (0:ℝ)..f p, 2 * t) = f p ^ 2 := by
    intro p
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hLHS] at hlc
  -- integrability of the Gamma-type integrand
  have hint : IntegrableOn (fun t : ℝ => t ^ (1:ℝ) * Real.exp (-κ * t ^ (d:ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by exact_mod_cast hd0) hκ0
  have hint2 : IntegrableOn (fun t : ℝ => 2 * (t ^ (1:ℝ) * Real.exp (-κ * t ^ (d:ℝ))))
      (Set.Ioi 0) := hint.const_mul 2
  have hval : ∫ t in Set.Ioi (0:ℝ), 2 * (t ^ (1:ℝ) * Real.exp (-κ * t ^ (d:ℝ))) =
      2 * (κ ^ (-(2 / (d : ℝ))) * (1 / (d : ℝ)) * Real.Gamma (2 / (d : ℝ))) := by
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hd0 (by norm_num) hκ0]
    have e1 : (-((1:ℝ) + 1)) / (d : ℝ) = -(2 / (d : ℝ)) := by ring
    have e2 : ((1:ℝ) + 1) / (d : ℝ) = 2 / (d : ℝ) := by norm_num
    rw [e1, e2]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t : ℝ => 2 * (t ^ (1:ℝ) * Real.exp (-κ * t ^ (d:ℝ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : (0:ℝ) < t := ht
    positivity
  have hbound : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * (κ ^ (-(2 / (d : ℝ))) * (1 / (d : ℝ)) * Real.Gamma (2 / (d : ℝ)))) := by
    rw [hlc, ← hval, ofReal_integral_eq_lintegral_ofReal hint2 hnn]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := ht
    have h1 := nnLaw_tail_all (d := d) hd1 k hk ht'
    rw [measureReal_def] at h1
    have h2 : μ {p | t < f p} ≤ ENNReal.ofReal (Real.exp (-κ * t ^ (d:ℝ))) := by
      refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr ?_
      refine h1.trans (le_of_eq ?_)
      rw [neg_mul, hκ, ha]
    calc μ {p | t < f p} * ENNReal.ofReal (2 * t)
        ≤ ENNReal.ofReal (Real.exp (-κ * t ^ (d:ℝ))) * ENNReal.ofReal (2 * t) :=
          by gcongr
      _ = ENNReal.ofReal (2 * (t ^ (1:ℝ) * Real.exp (-κ * t ^ (d:ℝ)))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.rpow_one]
          congr 1; ring
  have hfint : ∫ p, f p ^ 2 ∂μ = (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => by positivity) (hfm.pow_const 2).aestronglyMeasurable]
  have hpos : 0 ≤ 2 * (κ ^ (-(2 / (d : ℝ))) * (1 / (d : ℝ)) * Real.Gamma (2 / (d : ℝ))) := by
    positivity
  have h3 : ∫ p, f p ^ 2 ∂μ ≤
      2 * (κ ^ (-(2 / (d : ℝ))) * (1 / (d : ℝ)) * Real.Gamma (2 / (d : ℝ))) := by
    rw [hfint]
    exact ENNReal.toReal_le_of_le_ofReal hpos hbound
  have h4 : κ ^ (-(2 / (d : ℝ))) = (k : ℝ) ^ (-(2 / (d : ℝ))) * a ^ (-(2 / (d : ℝ))) := by
    rw [hκ, Real.mul_rpow hk0.le ha0.le]
  calc ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw d k) = ∫ p, f p ^ 2 ∂μ := rfl
    _ ≤ _ := h3
    _ = _ := by rw [h4]; ring

/-- **P1 (NN tail, first moment).** `d ≥ 2`: `E d(z; x₁…x_k) ≤ C_d k^{-1/d}` for `k ≥ 1`
(PROVED from the second moment: `d ≤ (d²/s + s)/2` with `s = √C k^{-1/d}`). -/
theorem integral_nnDistTo_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∫ p, nnDistTo p.1 p.2 ∂(nnLaw d k) ≤ C * (k : ℝ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C, hC, h⟩ := integral_nnDistTo_sq_le (d := d) hd
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun k hk => ?_⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set s := Real.sqrt C * (k : ℝ) ^ (-(1 / (d : ℝ))) with hs
  have hs0 : 0 < s := mul_pos (Real.sqrt_pos.2 hC) (Real.rpow_pos_of_pos hkpos _)
  have hss : s * s = C * (k : ℝ) ^ (-(2 / (d : ℝ))) := by
    have e : (k : ℝ) ^ (-(1 / (d : ℝ))) * (k : ℝ) ^ (-(1 / (d : ℝ))) = (k : ℝ) ^ (-(2 / (d : ℝ))) := by
      rw [← Real.rpow_add hkpos]; congr 1; ring
    calc s * s = (Real.sqrt C * Real.sqrt C) *
          ((k : ℝ) ^ (-(1 / (d : ℝ))) * (k : ℝ) ^ (-(1 / (d : ℝ)))) := by rw [hs]; ring
      _ = _ := by rw [Real.mul_self_sqrt hC.le, e]
  have hI2 := integrable_nnDistTo_sq (d := d) k hk
  have hpt : ∀ p : Pt d × (Fin k → Pt d),
      nnDistTo p.1 p.2 ≤ (nnDistTo p.1 p.2 ^ 2 / s + s) / 2 := by
    intro p
    have : nnDistTo p.1 p.2 * (2 * s) ≤ nnDistTo p.1 p.2 ^ 2 + s * s := by
      nlinarith [sq_nonneg (nnDistTo p.1 p.2 - s)]
    rw [div_add' _ _ _ hs0.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : ∫ p, nnDistTo p.1 p.2 ∂(nnLaw d k) ≤
      ∫ p, (nnDistTo p.1 p.2 ^ 2 / s + s) / 2 ∂(nnLaw d k) :=
    integral_mono (integrable_nnDistTo (d := d) k hk)
      (((hI2.div_const s).add (integrable_const s)).div_const 2) hpt
  have h2 : ∫ p, (nnDistTo p.1 p.2 ^ 2 / s + s) / 2 ∂(nnLaw d k) =
      ((∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw d k)) / s + s) / 2 := by
    rw [integral_div, integral_add (hI2.div_const s) (integrable_const s), integral_div,
      integral_const]
    simp
  have h3 := h k hk
  have h4 : (∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw d k)) / s ≤ s := by
    rw [div_le_iff₀ hs0]; linarith
  linarith

/-- **P1' (NN lower bound, D1 §1.3).** With `n = k+1 ≥ 2` points,
`E d ≥ r/2` for `r = (2n)^{-1/d}/2`, i.e. `E d(z; x₁…x_k) ≥ (1/4) (2(k+1))^{-1/d}`. -/
theorem integral_nnDistTo_ge (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (1 / 4) * (2 * ((k : ℝ) + 1)) ^ (-(1 / (d : ℝ))) ≤ ∫ p, nnDistTo p.1 p.2 ∂(nnLaw d k) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set T : ℝ := (2 * ((k : ℝ) + 1)) ^ (-(1 / (d : ℝ))) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  set r : ℝ := T / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  -- `(2 r)^d = 1/(2(k+1))`
  have h2r : (2 * r) ^ d = 1 / (2 * ((k : ℝ) + 1)) := by
    have : 2 * r = T := by rw [hr]; ring
    rw [this, hT, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one, one_div]
  have hlt := nnLaw_lt_le (d := d) k hk hr0
  rw [h2r] at hlt
  have hP : (nnLaw d k).real {p | nnDistTo p.1 p.2 < r} ≤ 1 / 2 := by
    refine hlt.trans ?_
    have e : (k : ℝ) * (1 / (2 * ((k : ℝ) + 1))) = k / (2 * ((k : ℝ) + 1)) := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmeas : MeasurableSet {p : Pt d × (Fin k → Pt d) | nnDistTo p.1 p.2 < r} :=
    measurableSet_lt (measurable_nnDistTo k) measurable_const
  have hcompl : (nnLaw d k).real {p | r ≤ nnDistTo p.1 p.2} =
      1 - (nnLaw d k).real {p | nnDistTo p.1 p.2 < r} := by
    rw [← probReal_compl_eq_one_sub hmeas]
    congr 1
    ext p; simp
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := nnLaw d k) (f := fun p => nnDistTo p.1 p.2)
    (Filter.Eventually.of_forall fun p => nnDistTo_nonneg _ _) (integrable_nnDistTo (d := d) k hk) r
  rw [hcompl] at hmk
  have : r * (1 / 2) ≤ r * (1 - (nnLaw d k).real {p | nnDistTo p.1 p.2 < r}) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  linarith

end

end Dim

end BHHLean
