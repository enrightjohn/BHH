import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.NNTail
import BHHLean.Concentration

/-!
# Efron–Stein bridge and `Var L_n ≤ V` (M4 ES, §2.7, T2)

SKELETON v2.  Part A (FULLY PROVED, no `sorry`): from `Concentration.efronStein` (resample form,
constant `1/2`) derive the comparison form used by BHH:
`Var f ≤ ∑ᵢ ∫ (f - gᵢ)²` for `gᵢ` independent of coordinate `i`.

The proof does NOT use `E(f - f⁽ⁱ⁾)² = 2 E(f - gᵢ)²` (that equality is false in general).  The correct
identity is `E(f - f⁽ⁱ⁾)² = 2 E(f-gᵢ)² - 2 E(E_i (f-gᵢ))²`, hence `≤ 2 E(f - gᵢ)²`; in Lean this is
`BHHLean.ES.inner_identity` (peeling coordinate `i` with `Fin.insertNth`).

Part B: `T2`, `Var L_n ≤ V` for `n ≥ 2` (proved; uses upstream `integrable_nnDist_sq`).
-/

open MeasureTheory ProbabilityTheory Function

namespace BHHLean

namespace ES

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Peeling coordinate `i`: `(a, y) ↦ Fin.insertNth i a y` is measure preserving. -/
lemma mp_insertNth {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (fun q : Ω × (Fin n → Ω) => (Fin.insertNth i q.1 q.2 : Fin (n + 1) → Ω))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n + 1) => μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm
  convert h using 1
  ext q
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- `S_i h ≤ 2 ∫ h²` (the cross term `E (E_i h)²` is non-negative). -/
lemma S_le_two_integral_sq {n : ℕ} (i : Fin n) {h : (Fin n → Ω) → ℝ} (hm : Measurable h)
    (hL : MemLp h 2 (Measure.pi fun _ : Fin n => μ)) :
    S μ i h ≤ 2 * ∫ x, h x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  set ν := Measure.pi fun _ : Fin n => μ with hν
  set H : Ω × (Fin n → Ω) → ℝ := fun q => h (Fin.insertNth i q.1 q.2) with hH
  have hmp := mp_insertNth μ i
  have hHm : Measurable H := hm.comp hmp.measurable
  have hHL : MemLp H 2 (μ.prod ν) := hL.comp_measurePreserving hmp
  have hmp2 : MeasurePreserving
      (fun r : (Ω × (Fin n → Ω)) × Ω => ((Fin.insertNth i r.1.1 r.1.2 : Fin (n + 1) → Ω), r.2))
      ((μ.prod ν).prod μ) ((Measure.pi fun _ : Fin (n + 1) => μ).prod μ) :=
    hmp.prod (MeasurePreserving.id μ)
  have hg : Measurable (fun q : (Fin (n + 1) → Ω) × Ω =>
      (h q.1 - h (update q.1 i q.2)) ^ 2) :=
    ((hm.comp measurable_fst).sub (hm.comp (measurable_upd i))).pow_const 2
  have h1 := integral_transport hmp2 hg
  have hint := integrable_of_mp hmp2 (integrable_S μ i hL)
  have hS : S μ i h = ∫ q, ∫ b, (H q - H (b, q.2)) ^ 2 ∂μ ∂(μ.prod ν) := by
    unfold S
    rw [← h1, integral_prod _ hint]
    simp only [hH, Fin.update_insertNth]
  rw [hS, inner_identity hHm hHL, integral_transport hmp (g := fun x => h x ^ 2)
    (hm.pow_const 2)]
  have : 0 ≤ ∫ y, Amean μ H y ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  linarith

end ES

/-- **Efron–Stein, comparison form (M4 ES / M1 T5').**  `f` measurable and `L²`;
`g i` measurable, `L²`, and independent of coordinate `i`
(`g i (update x i b) = g i x`).  Then `Var f ≤ ∑ᵢ ∫ (f - g i)²`. -/
theorem variance_le_sum_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {f : (Fin n → Ω) → ℝ} (hf : Measurable f)
    (hfL : MemLp f 2 (Measure.pi fun _ : Fin n => μ)) (g : Fin n → (Fin n → Ω) → ℝ)
    (hgm : ∀ i, Measurable (g i)) (hgL : ∀ i, MemLp (g i) 2 (Measure.pi fun _ : Fin n => μ))
    (hg : ∀ i x b, g i (update x i b) = g i x) :
    variance f (Measure.pi fun _ : Fin n => μ) ≤
      ∑ i, ∫ x, (f x - g i x) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
  have hES := efronStein μ hf hfL
  have hterm : ∀ i : Fin n,
      ∫ p, (f p.1 - f (resample i p)) ^ 2
          ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) ≤
        2 * ∫ x, (f x - g i x) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
    intro i
    have h1 : ∫ p, (f p.1 - f (resample i p)) ^ 2
          ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) =
        ES.S μ i f := ES.S_eq_resample μ i hf
    have h2 : ES.S μ i f = ES.S μ i (fun x => f x - g i x) := by
      unfold ES.S
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [hg]
      ring
    rw [h1, h2]
    exact ES.S_le_two_integral_sq μ i (hf.sub (hgm i)) (hfL.sub (hgL i))
  calc variance f (Measure.pi fun _ : Fin n => μ)
      ≤ (1 / 2) * ∑ i : Fin n, ∫ p, (f p.1 - f (resample i p)) ^ 2
          ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := hES
    _ ≤ (1 / 2) * ∑ i : Fin n, 2 * ∫ x, (f x - g i x) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
        gcongr with i hi
        exact hterm i
    _ = ∑ i, ∫ x, (f x - g i x) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
        rw [← Finset.mul_sum]; ring

/-- **T2.** `Var L_n ≤ V` for all `n ≥ 2` (M4 §2.7: `V = 8 C_d²`; ES with `gᵢ = L x_{-i}`,
`0 ≤ L - gᵢ ≤ 2 dᵢ` by G1+G2, `∑ᵢ E dᵢ² = n E d² ≤ n C_d²/(n-1)` by P1 and `integral_nnDist_eq`). -/
theorem variance_euclidTourLength_le : ∃ V : ℝ, 0 < V ∧ ∀ n : ℕ, 2 ≤ n →
    variance (fun x : Fin n → Pt => euclidTourLength x) (unitSquarePi n) ≤ V := by
  obtain ⟨C, hC, hCk⟩ := integral_nnDistTo_sq_le
  refine ⟨8 * C, by positivity, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set g : Fin (k + 1) → (Fin (k + 1) → Pt) → ℝ := fun i x => euclidTourLength (x ∘ i.succAbove)
    with hgdef
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (measurable_euclidTourLength k).comp (Measurable.of_eval fun j => measurable_pi_apply _)
  have hfL := memLp_euclidTourLength (k + 1)
  have hgL : ∀ i, MemLp (g i) 2 (Measure.pi fun _ : Fin (k + 1) => unitSquareMeasure) := by
    intro i
    refine MemLp.of_bound (hgm i).aestronglyMeasurable (k * Real.sqrt 2) ?_
    filter_upwards [ae_mem_unitSquare_pi (k + 1)] with x hx
    rw [Real.norm_of_nonneg (euclidTourLength_nonneg _)]
    exact euclidTourLength_le_mul_sqrt_two _ (fun j => hx _)
  have hg : ∀ i x b, g i (Function.update x i b) = g i x := by
    intro i x b
    simp only [hgdef]
    congr 1
    funext j
    simp
  have hES := variance_le_sum_integral_sq_sub unitSquareMeasure
    (measurable_euclidTourLength (k + 1)) hfL g hgm hgL hg
  have hpt : ∀ i : Fin (k + 1), ∫ x, (euclidTourLength x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
      4 * (C / k) := by
    intro i
    have h1 : ∫ x, (euclidTourLength x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
        ∫ x, 4 * nnDist x i ^ 2 ∂(unitSquarePi (k + 1)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
        ((integrable_nnDist_sq k i).const_mul 4) (Filter.Eventually.of_forall fun x => ?_)
      have a := euclidTourLength_succAbove_le x i
      have b := euclidTourLength_le_succAbove_add hk x i
      have c := nnDist_nonneg x i
      simp only [hgdef]
      nlinarith
    have h2 : ∫ x, 4 * nnDist x i ^ 2 ∂(unitSquarePi (k + 1)) =
        4 * ∫ p, nnDistTo p.1 p.2 ^ 2 ∂(nnLaw k) := by
      rw [integral_const_mul]
      congr 1
      exact integral_nnDist_eq k i (fun t => t ^ 2) (measurable_id.pow_const 2)
    have h3 := hCk k hk
    linarith
  have hsum : ∑ i : Fin (k + 1), ∫ x, (euclidTourLength x - g i x) ^ 2 ∂(unitSquarePi (k + 1)) ≤
      (k + 1 : ℕ) * (4 * (C / k)) := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    simp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  calc _ ≤ _ := hES
    _ ≤ _ := hsum
    _ ≤ (2 * k) * (4 * (C / k)) := by gcongr
    _ = 8 * C := by field_simp; ring

end BHHLean
