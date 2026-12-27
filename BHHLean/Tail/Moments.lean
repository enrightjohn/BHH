import BHHLean.Dens.VarianceGen
import BHHLean.Tail.Pointwise
import BHHLean.Tail.MomentsAux

/-!
# T1 §3.2, §3.3, §3.5: the moment ladder (S0, then S1) (`docs/proofs/T1_tail.md`)

Efron-Stein in comparison form (`variance_le_sum_integral_sq_sub`) applied to `a^k`, `a = L - E L`,
for any probability law `μ` carried by the unit square.

* `lyapunov_integral`, `minkowski_shift`: the two `L^p` facts (T1 §3.5 Ladder);
* `moment_step` (E): `E a^(2k) ≤ (E a^k)² + 32 k² E(|a| + 2√2)^(2k-2)` (T1 §3.2);
* `fourth_moment_le` (**S0**): `E a⁴ ≤ 10240` (T1 §3.3);
* `Nk_one_le`, `Nk_step`, `lpNorm_cen_le` (**S1**): `‖a‖_{2k} ≤ 7k` (T1 §3.5).

SKELETON: bodies are `sorry` except the glue `Nk_nonneg`, `lpNorm_cen_le` (SKELETON_T.md).
All statements assume `2 ≤ n` (T1 §6: the guard needed for `n - 1 ≥ 1`).
-/

open MeasureTheory

namespace BHHLean

namespace Tail

noncomputable section

/-- The centred tour length `a = L(x) - E_{μ^n} L`.  The same `m = E L` centres `L(x_{-i})` in the
proof (T1 §6, first pitfall). -/
def cen (μ : Measure Pt) (n : ℕ) (x : Fin n → Pt) : ℝ :=
  euclidTourLength x - Dens.lawTour μ n

/-- `N_k = ‖a‖_{2k} = (E a^(2k))^(1/(2k))` for the law `μ^n` (T1 §3.5). -/
def Nk (μ : Measure Pt) (n k : ℕ) : ℝ :=
  (∫ x, |cen μ n x| ^ (2 * k) ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / (2 * (k : ℝ)))

theorem Nk_nonneg (μ : Measure Pt) (n k : ℕ) : 0 ≤ Nk μ n k :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

/-- Lyapunov (T1 §3.5): on a probability space, `‖f‖_p ≤ ‖f‖_q` for `0 < p ≤ q`
(a.e. bounded `f`, so all integrals are finite). -/
theorem lyapunov_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) ≤ (∫ ω, |f ω| ^ q ∂μ) ^ (1 / q) := by
  have hm : MeasureTheory.AEStronglyMeasurable (fun ω => |f ω|) μ := hf.norm
  have hC' : ∀ᵐ ω ∂μ, |f ω| ≤ |C| := hC.mono fun ω h => h.trans (le_abs_self C)
  have hbd : ∀ r : ℝ, 0 < r → Integrable (fun ω => |f ω| ^ r) μ := by
    intro r hr
    refine Integrable.of_bound (C := |C| ^ r) ?_ ?_
    · exact (hm.aemeasurable.pow_const r).aestronglyMeasurable
    · filter_upwards [hC'] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) h hr.le
  have hq : 0 < q := hp.trans_le hpq
  have hr : 1 ≤ q / p := (one_le_div hp).2 hpq
  set g : ℝ → ℝ := fun t => t ^ (q / p)
  have hJ := (convexOn_rpow hr).map_integral_le (μ := μ) (f := fun ω => |f ω| ^ p)
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))) isClosed_Ici
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hbd p hp) (by
      have := hbd q hq
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp, ← Real.rpow_mul (abs_nonneg (f ω))]
      rw [mul_div_cancel₀ _ hp.ne'])
  have hJ' : (∫ ω, |f ω| ^ p ∂μ) ^ (q / p) ≤ ∫ ω, |f ω| ^ q ∂μ := by
    refine hJ.trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [← Real.rpow_mul (abs_nonneg (f ω))]
    rw [mul_div_cancel₀ _ hp.ne']
  have h0 : 0 ≤ ∫ ω, |f ω| ^ p ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  calc (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) = ((∫ ω, |f ω| ^ p ∂μ) ^ (q / p)) ^ (1 / q) := by
        rw [← Real.rpow_mul h0]; congr 1; field_simp
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hJ' (by positivity)

/-- Minkowski with a constant (T1 §3.5, needs a PROBABILITY measure): for `p ≥ 1`, `b ≥ 0`,
`‖|f| + b‖_p ≤ ‖f‖_p + b`. -/
theorem minkowski_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) {p b : ℝ}
    (hp : 1 ≤ p) (hb : 0 ≤ b) :
    (∫ ω, (|f ω| + b) ^ p ∂μ) ^ (1 / p) ≤ (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) + b := by
  have hp0 : 0 < p := by linarith
  have hC' : ∀ᵐ ω ∂μ, |f ω| ≤ |C| := hC.mono fun ω h => h.trans (le_abs_self C)
  have hmem : ∀ g : Ω → ℝ, AEStronglyMeasurable g μ → (∀ᵐ ω ∂μ, ‖g ω‖ ≤ |C| + b) →
      MemLp g (ENNReal.ofReal p) μ := fun g hg hb =>
    MemLp.of_bound hg _ hb
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfm : AEStronglyMeasurable (fun ω => |f ω|) μ := hf.norm
  have h1 : MemLp (fun ω => |f ω|) (ENNReal.ofReal p) μ := hmem _ hfm (by
    filter_upwards [hC'] with ω h
    rw [Real.norm_eq_abs, abs_abs]; linarith)
  have h2 : MemLp (fun _ : Ω => b) (ENNReal.ofReal p) μ := hmem _ aestronglyMeasurable_const (by
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg hb]; linarith [abs_nonneg C])
  have h12 : MemLp (fun ω => |f ω| + b) (ENNReal.ofReal p) μ := h1.add h2
  have key := eLpNorm_add_le (μ := μ) (p := ENNReal.ofReal p) (by simpa using hp) (f := fun ω => |f ω|) (g := fun _ : Ω => b)
  have e1 := h1.eLpNorm_eq_integral_rpow_norm hpne hptop
  have e2 := h12.eLpNorm_eq_integral_rpow_norm hpne hptop
  have e3 : eLpNorm (fun _ : Ω => b) (ENNReal.ofReal p) μ = ENNReal.ofReal b := by
    rw [eLpNorm_const _ hpne (IsProbabilityMeasure.ne_zero μ)]; simp [Real.eNorm_eq_ofReal hb]
  rw [ENNReal.toReal_ofReal hp0.le] at e1 e2
  have e1' : eLpNorm (fun ω => |f ω|) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ ω, |f ω| ^ p ∂μ) ^ (1 / p)) := by
    rw [e1]; simp only [Real.norm_eq_abs, abs_abs, one_div]
  have e2' : eLpNorm (fun ω => |f ω| + b) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ ω, (|f ω| + b) ^ p ∂μ) ^ (1 / p)) := by
    rw [e2]; simp only [one_div]; congr 3; ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have key' : eLpNorm (fun ω => |f ω| + b) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω => |f ω|) (ENNReal.ofReal p) μ + eLpNorm (fun _ : Ω => b) (ENNReal.ofReal p) μ := by
    simpa [Pi.add_def] using key
  rw [e1', e2', e3, ← ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) hb] at key'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key'

/-- **(E)** one ladder step (T1 §3.2): for every law `μ` on the unit square, `n ≥ 2`, `k ≥ 1`,
`E a^(2k) ≤ (E a^k)² + 32 k² E(|a| + 2√2)^(2k-2)`.  Efron-Stein with `f = a^k`,
`g_i = (L(x_{-i}) - m)^k`, and (P) pointwise. -/
theorem moment_step (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, cen μ n x ^ (2 * k) ∂(Measure.pi fun _ : Fin n => μ) ≤
      (∫ x, cen μ n x ^ k ∂(Measure.pi fun _ : Fin n => μ)) ^ 2 +
        32 * (k : ℝ) ^ 2 *
          ∫ x, (|cen μ n x| + 2 * Real.sqrt 2) ^ (2 * k - 2) ∂(Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  set π : Measure (Fin (j + 1) → Pt) := Measure.pi fun _ : Fin (j + 1) => μ with hπ
  set m : ℝ := Dens.lawTour μ (j + 1) with hmdef
  set B : ℝ := ((j : ℝ) + 1) * Real.sqrt 2 with hB
  have hae := Dens.ae_mem_unitSquare_pi_gen μ hμ (j + 1)
  have hfL := Dens.memLp_euclidTourLength_gen μ hμ (j + 1)
  have hLm := measurable_euclidTourLength (j + 1)
  have hm0 : 0 ≤ m := Dens.lawTour_nonneg μ _
  have hLB : ∀ᵐ x ∂π, euclidTourLength x ≤ B := by
    filter_upwards [hae] with x hx
    simpa [hB] using euclidTourLength_le_mul_sqrt_two x hx
  have hm1 : m ≤ B := by
    have : ∫ x, euclidTourLength x ∂π ≤ ∫ _x, B ∂π :=
      integral_mono_ae (hfL.integrable (by norm_num)) (integrable_const _) hLB
    simpa [hmdef, Dens.lawTour] using this
  have hcenm : Measurable (fun x : Fin (j + 1) → Pt => cen μ (j + 1) x) :=
    hLm.sub measurable_const
  have hcenB : ∀ᵐ x ∂π, |cen μ (j + 1) x| ≤ B := by
    filter_upwards [hLB] with x hx
    have := euclidTourLength_nonneg x
    rw [abs_le]; unfold cen; constructor <;> linarith
  set g : Fin (j + 1) → (Fin (j + 1) → Pt) → ℝ :=
    fun i x => (euclidTourLength (x ∘ i.succAbove) - m) ^ k with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (((measurable_euclidTourLength j).comp
      (Measurable.of_eval fun l => measurable_pi_apply _)).sub measurable_const).pow_const k
  have hgL : ∀ i, MemLp (g i) 2 π := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (B ^ k) ?_
    filter_upwards [hLB] with x hx
    have h1 := euclidTourLength_succAbove_le x i
    have h2 := euclidTourLength_nonneg (x ∘ i.succAbove)
    rw [Real.norm_eq_abs, hgdef]
    simp only [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    rw [abs_le]; constructor <;> linarith
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 2
    congr 1
    funext l
    simp
  have hfm : Measurable (fun x : Fin (j + 1) → Pt => cen μ (j + 1) x ^ k) := hcenm.pow_const k
  have hfL2 : MemLp (fun x : Fin (j + 1) → Pt => cen μ (j + 1) x ^ k) 2 π := by
    refine MemLp.of_bound hfm.aestronglyMeasurable (B ^ k) ?_
    filter_upwards [hcenB] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx k
  have hES := variance_le_sum_integral_sq_sub μ hfm hfL2 g hgm hgL hg
  have hvar := ProbabilityTheory.variance_eq_sub hfL2
  have hint : ∀ i, Integrable (fun x => (cen μ (j + 1) x ^ k - g i x) ^ 2) π :=
    fun i => (hfL2.sub (hgL i)).integrable_sq
  set R : (Fin (j + 1) → Pt) → ℝ :=
    fun x => 32 * (k : ℝ) ^ 2 * (|cen μ (j + 1) x| + 2 * Real.sqrt 2) ^ (2 * k - 2) with hR
  have hRint : Integrable (fun x => (|cen μ (j + 1) x| + 2 * Real.sqrt 2) ^ (2 * k - 2)) π := by
    refine Integrable.of_bound (C := (B + 2 * Real.sqrt 2) ^ (2 * k - 2))
      ((hcenm.abs.add_const _).pow_const _).aestronglyMeasurable ?_
    filter_upwards [hcenB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hsum : ∑ i, ∫ x, (cen μ (j + 1) x ^ k - g i x) ^ 2 ∂π ≤
      32 * (k : ℝ) ^ 2 * ∫ x, (|cen μ (j + 1) x| + 2 * Real.sqrt 2) ^ (2 * k - 2) ∂π := by
    rw [← integral_finsetSum _ (fun i _ => hint i), ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hint i) (hRint.const_mul _) ?_
    filter_upwards [hae] with x hx
    have hp := Dens.sum_nnDist_sq_le hj x hx
    have hδ0 : ∀ i : Fin (j + 1), 0 ≤ euclidTourLength x - euclidTourLength (x ∘ i.succAbove) :=
      fun i => sub_nonneg.2 (euclidTourLength_succAbove_le x i)
    have hδ1 : ∀ i : Fin (j + 1), euclidTourLength x - euclidTourLength (x ∘ i.succAbove) ≤
        2 * Real.sqrt 2 := by
      intro i
      have a := euclidTourLength_le_succAbove_add hj x i
      have b := Dens.nnDist_le_sqrt_two hj x hx i
      linarith
    have hδ2 : ∑ i : Fin (j + 1), (euclidTourLength x - euclidTourLength (x ∘ i.succAbove)) ^ 2 ≤ 32 := by
      calc _ ≤ ∑ i, 4 * nnDist x i ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have a := euclidTourLength_le_succAbove_add hj x i
            have c := nnDist_nonneg x i
            have d := hδ0 i
            nlinarith
        _ = 4 * ∑ i, nnDist x i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 32 := by linarith
    have hP := sum_sq_pow_sub_le (cen μ (j + 1) x) (2 * Real.sqrt 2) (by positivity)
      (fun i : Fin (j + 1) => euclidTourLength x - euclidTourLength (x ∘ i.succAbove)) hδ0 hδ1 hδ2 k hk
    refine le_trans (le_of_eq ?_) hP
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hgdef, cen]
    congr 3
    ring
  have h2k : ∀ x : Fin (j + 1) → Pt, cen μ (j + 1) x ^ (2 * k) = (cen μ (j + 1) x ^ k) ^ 2 := by
    intro x; rw [← pow_mul, mul_comm]
  simp only [h2k]
  have hvar2 : ∫ x, (cen μ (j + 1) x ^ k) ^ 2 ∂π - (∫ x, cen μ (j + 1) x ^ k ∂π) ^ 2 ≤ _ :=
    hvar ▸ hES
  linarith

/-- **S0** (T1 §1, §3.3): `E (L_n - E L_n)^4 ≤ 10240` for every law on the unit square, `n ≥ 2`.
Constant is far from sharp (T1 §5). -/
theorem fourth_moment_le (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) :
    ∫ x, cen μ n x ^ 4 ∂(Measure.pi fun _ : Fin n => μ) ≤ 10240 := by
  set π : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n => μ with hπ
  have hfL := Dens.memLp_euclidTourLength_gen μ hμ n
  have hvar := Dens.variance_euclidTourLength_le_gen μ hμ hn
  have hcL : MemLp (fun x : Fin n → Pt => cen μ n x) 2 π := by
    have := hfL.sub (memLp_const (Dens.lawTour μ n))
    exact this
  have hA : ∫ x, cen μ n x ^ 2 ∂π ≤ 32 := by
    have h := ProbabilityTheory.variance_eq_integral hfL.aemeasurable
    refine le_trans (le_of_eq ?_) (h ▸ hvar)
    rfl
  have hA0 : 0 ≤ ∫ x, cen μ n x ^ 2 ∂π := integral_nonneg fun _ => sq_nonneg _
  have hI2 : Integrable (fun x => cen μ n x ^ 2) π := hcL.integrable_sq
  have hE := moment_step μ hμ hn (k := 2) (by norm_num)
  have hB : ∫ x, (|cen μ n x| + 2 * Real.sqrt 2) ^ (2 * 2 - 2) ∂π ≤ 72 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    calc ∫ x, (|cen μ n x| + 2 * Real.sqrt 2) ^ (2 * 2 - 2) ∂π
        ≤ ∫ x, (3 / 2 * cen μ n x ^ 2 + 24) ∂π := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            ((hI2.const_mul _).add (integrable_const _)) (Filter.Eventually.of_forall fun x => ?_)
          have h1 : 0 ≤ (|cen μ n x| - 4 * Real.sqrt 2) ^ 2 := sq_nonneg _
          have h2 : |cen μ n x| ^ 2 = cen μ n x ^ 2 := sq_abs _
          norm_num
          nlinarith
      _ ≤ 72 := by
          rw [integral_add (hI2.const_mul _) (integrable_const _), integral_const_mul]
          simp
          linarith
  have h2 : (∫ x, cen μ n x ^ 2 ∂π) ^ 2 ≤ 1024 := by nlinarith
  norm_num at hE hB
  rw [hπ]
  nlinarith

/-- Base of the ladder (T1 §3.3, k = 1): `N_1 = √Var L ≤ √32 = 4√2`, from
`Dens.variance_euclidTourLength_le_gen`. -/
theorem Nk_one_le (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) : Nk μ n 1 ≤ 4 * Real.sqrt 2 := by
  have hv := Dens.variance_euclidTourLength_le_gen μ hμ hn
  have hL := Dens.memLp_euclidTourLength_gen μ hμ n
  have hvar : ProbabilityTheory.variance (fun x : Fin n → Pt => euclidTourLength x)
      (Measure.pi fun _ : Fin n => μ) =
      ∫ x, |cen μ n x| ^ (2 * 1) ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [ProbabilityTheory.variance_eq_integral (measurable_euclidTourLength n).aemeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [cen, Dens.lawTour, sq_abs]
  unfold Nk
  rw [← hvar]
  have h32 : (4 * Real.sqrt 2) ^ 2 = 32 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have : ProbabilityTheory.variance (fun x : Fin n → Pt => euclidTourLength x)
      (Measure.pi fun _ : Fin n => μ) ≤ (4 * Real.sqrt 2) ^ 2 := by rw [h32]; exact hv
  calc _ = Real.sqrt (ProbabilityTheory.variance (fun x : Fin n → Pt => euclidTourLength x)
        (Measure.pi fun _ : Fin n => μ)) := by
        rw [Real.sqrt_eq_rpow]; norm_num
    _ ≤ 4 * Real.sqrt 2 := Real.sqrt_le_iff.mpr ⟨by positivity, this⟩

/-- The recursion `(*)` (T1 §3.5): `N_k^(2k) ≤ N_{k-1}^(2k) + 32 k² (N_{k-1} + 2√2)^(2k-2)`, `k ≥ 2`.
From `moment_step`, `|E a^k| ≤ E|a|^k`, `lyapunov_integral` (`k ≤ 2k-2`) and `minkowski_shift`. -/
theorem Nk_step (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    Nk μ n k ^ (2 * k) ≤
      Nk μ n (k - 1) ^ (2 * k) + 32 * (k : ℝ) ^ 2 * (Nk μ n (k - 1) + 2 * Real.sqrt 2) ^ (2 * k - 2) := by
  set π : Measure (Fin n → Pt) := Measure.pi fun _ : Fin n => μ with hπ
  have : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hk1 : m + 2 - 1 = m + 1 := by omega
  have hk2 : 2 * (m + 2) - 2 = 2 * (m + 1) := by omega
  rw [hk1, hk2]
  have hmom := moment_step μ hμ hn (k := m + 2) (by omega)
  rw [hk2] at hmom
  -- measurability and boundedness
  have hmeas : Measurable (cen μ n) :=
    (measurable_euclidTourLength n).sub measurable_const
  have hbd : ∀ᵐ x ∂π, |cen μ n x| ≤ n * Real.sqrt 2 + (4 * Real.sqrt n + 4) := by
    filter_upwards [Dens.ae_mem_unitSquare_pi_gen μ hμ n] with x hx
    have h1 := euclidTourLength_le_mul_sqrt_two x hx
    have h2 := euclidTourLength_nonneg x
    have h3 := Dens.lawTour_nonneg μ n
    have h4 := Dens.lawTour_le_strip μ hμ n
    rw [abs_le]; unfold cen; constructor <;> nlinarith
  set N := Nk μ n (m + 1) with hN
  set I : ℕ → ℝ := fun j => ∫ x, |cen μ n x| ^ j ∂π with hI
  have hI0 : ∀ j, 0 ≤ I j := fun j => integral_nonneg fun _ => by positivity
  have hNdef : N = (I (2 * (m + 1))) ^ (1 / (2 * ((m + 1 : ℕ) : ℝ))) := rfl
  have hNpow : N ^ (2 * (m + 1)) = I (2 * (m + 1)) := by
    rw [hNdef]
    have := rpow_inv_pow (hI0 (2 * (m + 1))) (p := 2 * (m + 1)) (by omega)
    convert this using 3
    push_cast; ring
  have hN0 : 0 ≤ N := Nk_nonneg μ n _
  -- LHS
  have hlhs : Nk μ n (m + 2) ^ (2 * (m + 2)) = ∫ x, cen μ n x ^ (2 * (m + 2)) ∂π := by
    have h := rpow_inv_pow (hI0 (2 * (m + 2))) (p := 2 * (m + 2)) (by omega)
    have h' : Nk μ n (m + 2) ^ (2 * (m + 2)) = I (2 * (m + 2)) := by
      unfold Nk
      convert h using 3
      push_cast; ring
    rw [h']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (Even.pow_abs ⟨m + 2, by ring⟩ _)
  rw [hlhs]
  -- Lyapunov step
  have hly := lyapunov_integral π (f := cen μ n) hmeas.aestronglyMeasurable hbd
    (p := ((m + 2 : ℕ) : ℝ)) (q := ((2 * (m + 1) : ℕ) : ℝ)) (by positivity)
    (by exact_mod_cast (by omega : m + 2 ≤ 2 * (m + 1)))
  simp only [Real.rpow_natCast] at hly
  have hq : (1 : ℝ) / ((2 * (m + 1) : ℕ) : ℝ) = 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [hq] at hly
  have hA : I (m + 2) ≤ N ^ (m + 2) := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg (hI0 (m + 2)) _) hly (m + 2)
    rw [rpow_inv_pow (hI0 (m + 2)) (by omega)] at this
    exact this
  have hB : |∫ x, cen μ n x ^ (m + 2) ∂π| ≤ N ^ (m + 2) := by
    refine le_trans ?_ hA
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    simp only [hI, abs_pow]
  have hB2 : (∫ x, cen μ n x ^ (m + 2) ∂π) ^ 2 ≤ N ^ (2 * (m + 2)) := by
    rw [← sq_abs, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  -- Minkowski step
  have hmk := minkowski_shift π (f := cen μ n) hmeas.aestronglyMeasurable hbd
    (p := ((2 * (m + 1) : ℕ) : ℝ)) (b := 2 * Real.sqrt 2)
    (by exact_mod_cast (by omega : 1 ≤ 2 * (m + 1))) (by positivity)
  simp only [Real.rpow_natCast] at hmk
  rw [hq] at hmk
  have hC : ∫ x, (|cen μ n x| + 2 * Real.sqrt 2) ^ (2 * (m + 1)) ∂π ≤
      (N + 2 * Real.sqrt 2) ^ (2 * (m + 1)) := by
    refine le_pow_of_rpow_inv_le (integral_nonneg fun _ => by positivity) (by omega) ?_
    rw [hq]
    exact hmk
  have h32 : 0 ≤ 32 * ((m + 2 : ℕ) : ℝ) ^ 2 := by positivity
  calc _ ≤ _ := hmom
    _ ≤ _ := by
      gcongr

/-- **S1, moment form** (T1 §1): `‖L_n - E L_n‖_{2k} ≤ 7k`, uniformly in `n ≥ 2` and `μ`. -/
theorem lpNorm_cen_le (μ : Measure Pt) [IsProbabilityMeasure μ] (hμ : μ unitSquareᶜ = 0) {n : ℕ}
    (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, |cen μ n x| ^ (2 * k) ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / (2 * (k : ℝ))) ≤ 7 * k :=
  ladder_le (Nk μ n) (Nk_nonneg μ n) (Nk_one_le μ hμ hn)
    (fun _ hk => Nk_step μ hμ hn hk) k hk

end

end Tail

end BHHLean
