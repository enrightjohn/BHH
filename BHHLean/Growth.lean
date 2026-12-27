import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.NNTail

/-!
# P2: growth of `a(n) = E L_n` (M4 §2.3)

SKELETON v2.  `a n := ∫ L ∂(unitSquarePi n)` with `a 0 = a 1 = 0`.  Items:
(i) monotone, (ii) increment `≤ C₁/√k`, (iii) `a k ≤ C₂ √k`, (iv) `a n ≥ c₀ √n`, `c₀ = 1/(2√(2π))`.
Glue from G1, G2, G5, P1 (`NNTail`) and exchangeability; the strip bound is NOT needed.
-/

open MeasureTheory Filter

namespace BHHLean

noncomputable section

/-- `a n = E L_n`: expected optimal tour length of `n` iid uniform points in `[0,1]²`. -/
def expectedTourLength (n : ℕ) : ℝ :=
  ∫ x, euclidTourLength x ∂(unitSquarePi n)

/-- `a n ≥ 0`. -/
lemma expectedTourLength_nonneg (n : ℕ) : 0 ≤ expectedTourLength n :=
  integral_nonneg fun _ => euclidTourLength_nonneg _

/-- Convention `a 0 = 0`. -/
lemma expectedTourLength_zero : expectedTourLength 0 = 0 := by
  simp [expectedTourLength, euclidTourLength_fin_zero]

/-- Convention `a 1 = 0`. -/
lemma expectedTourLength_one : expectedTourLength 1 = 0 := by
  simp [expectedTourLength, euclidTourLength_fin_one]

/-- `L` is integrable for `unitSquarePi n` (measurable, and `≤ n√2` a.e.). -/
theorem integrable_euclidTourLength (n : ℕ) :
    Integrable (fun x : Fin n → Pt => euclidTourLength x) (unitSquarePi n) :=
  (memLp_euclidTourLength n).integrable (by norm_num)

/-- Marginals of the iid uniform law along an injective reindex: `x ∘ f ∼ unitSquarePi m`. -/
theorem unitSquarePi_map_comp {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    (unitSquarePi n).map (fun x : Fin n → Pt => x ∘ f) = unitSquarePi m := by
  have hmeas : Measurable (fun x : Fin n → Pt => x ∘ f) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hind : ProbabilityTheory.iIndepFun (fun (i : Fin n) (ω : Fin n → Pt) => id (ω i))
      (unitSquarePi n) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => unitSquareMeasure)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind2 := hind.precomp hf
  have hset : (fun x : Fin n → Pt => x ∘ f) ⁻¹' Set.univ.pi s =
      ⋂ i : Fin m, (fun ω : Fin n → Pt => id (ω (f i))) ⁻¹' (s i) := by
    ext x; simp
  rw [hset, hind2.meas_iInter]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have := (measurePreserving_eval (fun _ : Fin n => unitSquareMeasure) (f i)).measure_preimage
      (hs i).nullMeasurableSet
    simpa [unitSquarePi] using this
  · intro i
    exact ⟨s i, hs i, rfl⟩

/-- **P2(i).** `a k ≤ a (k+1)` (G1 along `Fin.castSucc` and `unitSquarePi_map_comp`). -/
theorem expectedTourLength_succ_ge (k : ℕ) : expectedTourLength k ≤ expectedTourLength (k + 1) := by
  unfold expectedTourLength
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := unitSquarePi_map_comp (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_euclidTourLength k).aestronglyMeasurable (μ := (unitSquarePi (k + 1)).map
    (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt => euclidTourLength (x ∘ Fin.castSucc))
      (unitSquarePi (k + 1)) := by
    have h := integrable_euclidTourLength k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  rw [← hmap, integral_map hmeas.aemeasurable hasm]
  exact integral_mono hint (integrable_euclidTourLength (k + 1))
    fun x => euclidTourLength_comp_le x _ (Fin.castSucc_injective k)

/-- **P2(i).** `a` is monotone. -/
theorem expectedTourLength_mono : Monotone expectedTourLength :=
  monotone_nat_of_le_succ expectedTourLength_succ_ge

/-- **P2(ii).** `a (k+1) - a k ≤ C₁/√k` for `k ≥ 1`
(G2 at `Fin.last`, exchangeability `integral_nnDist_eq`, P1). -/
theorem expectedTourLength_succ_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k →
    expectedTourLength (k + 1) ≤ expectedTourLength k + C₁ / Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := integral_nnDistTo_le
  refine ⟨2 * C, by positivity, fun k hk => ?_⟩
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := unitSquarePi_map_comp (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_euclidTourLength k).aestronglyMeasurable (μ := (unitSquarePi (k + 1)).map
    (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt => euclidTourLength (x ∘ Fin.castSucc))
      (unitSquarePi (k + 1)) := by
    have h := integrable_euclidTourLength k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  have hk0 : expectedTourLength k =
      ∫ x, euclidTourLength (x ∘ Fin.castSucc) ∂(unitSquarePi (k + 1)) := by
    unfold expectedTourLength
    rw [← hmap, integral_map hmeas.aemeasurable hasm]
  have hd := integrable_nnDist k (Fin.last k)
  have hle : expectedTourLength (k + 1) ≤
      ∫ x, (euclidTourLength (x ∘ Fin.castSucc) + 2 * nnDist x (Fin.last k))
        ∂(unitSquarePi (k + 1)) := by
    unfold expectedTourLength
    refine integral_mono (integrable_euclidTourLength (k + 1)) (hint.add (hd.const_mul 2)) fun x => ?_
    have := euclidTourLength_le_succAbove_add hk x (Fin.last k)
    simpa [Fin.succAbove_last, Function.comp_def] using this
  rw [integral_add hint (hd.const_mul 2), integral_const_mul, ← hk0,
    ] at hle
  have h2 := h k hk
  have h3 := integral_nnDist_eq k (Fin.last k) id measurable_id
  simp only [id] at h3
  rw [h3] at hle
  calc _ ≤ _ := hle
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith

/-- **P2(ii), `j` steps.** `a (k+j) ≤ a k + C₁ j/√k` (same `C₁`; `1/√·` is decreasing; PROVED from the one-step version). -/
theorem expectedTourLength_add_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ,
    expectedTourLength (k + j) ≤ expectedTourLength k + C₁ * j / Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := expectedTourLength_succ_le
  refine ⟨C, hC, fun k hk j => ?_⟩
  have hk' : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (k + j) (le_trans hk (Nat.le_add_right _ _))
    have h2 : C / Real.sqrt ((k + j : ℕ) : ℝ) ≤ C / Real.sqrt k := by
      apply div_le_div_of_nonneg_left hC.le hk'
      exact Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have h3 : C * ((j + 1 : ℕ) : ℝ) / Real.sqrt k = C * j / Real.sqrt k + C / Real.sqrt k := by
      push_cast; ring
    rw [← add_assoc, h3]
    linarith

/-- **P2(iii).** `a k ≤ C₂ √k` for all `k` (`C₂ = 2C₁`; PROVED from P2(i), P2(ii) and `a 0 = a 1 = 0`). -/
theorem expectedTourLength_le_sqrt : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℕ,
    expectedTourLength k ≤ C₂ * Real.sqrt k := by
  obtain ⟨C, hC, h⟩ := expectedTourLength_succ_le
  have key : ∀ k : ℕ, 1 ≤ k → expectedTourLength (k + 1) ≤ 2 * C * Real.sqrt k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have := h 1 le_rfl
      simp only [expectedTourLength_one, Nat.cast_one, Real.sqrt_one, div_one, zero_add] at this ⊢
      linarith
    | succ k hk ih =>
      have h1 := h (k + 1) (by omega)
      have hs : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have htq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have ht0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have h2 : C / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * C * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * C * Real.sqrt k := by
        rw [div_le_iff₀ hs]
        nlinarith [sq_nonneg (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k), mul_pos hC hs]
      linarith
  refine ⟨2 * C, by positivity, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [expectedTourLength_zero]
  · exact (expectedTourLength_succ_ge k).trans (key k hk)

/-- **P2(iv).** `a n ≥ c₀ √n` for `n ≥ 2`, `c₀ = 1/(2√(2π))` (G5, exchangeability, P1'). -/
theorem expectedTourLength_ge (n : ℕ) (hn : 2 ≤ n) :
    1 / (2 * Real.sqrt (2 * Real.pi)) * Real.sqrt n ≤ expectedTourLength n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hP := integral_nnDistTo_ge (k + 1) (by omega)
  have hsum : ∑ i : Fin (k + 2), ∫ x, nnDist x i ∂(unitSquarePi (k + 2)) ≤
      expectedTourLength (k + 2) := by
    rw [← MeasureTheory.integral_finsetSum _ fun i _ => integrable_nnDist (k + 1) i]
    exact integral_mono (integrable_finsetSum _ fun i _ => integrable_nnDist (k + 1) i)
      (integrable_euclidTourLength _) fun x => sum_nnDist_le_euclidTourLength x
  have heq : ∀ i : Fin (k + 2), ∫ x, nnDist x i ∂(unitSquarePi (k + 2)) =
      ∫ p, nnDistTo p.1 p.2 ∂(nnLaw (k + 1)) := fun i => by
    simpa using integral_nnDist_eq (k + 1) i id measurable_id
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have hpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hm : Real.sqrt (2 * Real.pi * (((k + 1 : ℕ) : ℝ) + 1)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) :=
    Real.sqrt_mul (by positivity) _
  have hs : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 hN
  have hss : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ^ 2 = ((k + 1 : ℕ) : ℝ) + 1 :=
    Real.sq_sqrt hN.le
  have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have key : 1 / (2 * Real.sqrt (2 * Real.pi)) * Real.sqrt ((k + 2 : ℕ) : ℝ) =
      ((k + 2 : ℕ) : ℝ) * (1 / (2 * Real.sqrt (2 * Real.pi * (((k + 1 : ℕ) : ℝ) + 1)))) := by
    rw [hm, hcast]
    field_simp
    nlinarith [hss]
  rw [key]
  have : ((k + 2 : ℕ) : ℝ) * (1 / (2 * Real.sqrt (2 * Real.pi * (((k + 1 : ℕ) : ℝ) + 1)))) ≤
      ((k + 2 : ℕ) : ℝ) * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw (k + 1)) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  push_cast at hsum this ⊢
  linarith

/-- Explicit crude upper bound from the prior-art strip bound: `a n ≤ 4√n + 4`.  REQUIRED: used
for the explicit `β ≤ 4` in `Main`. -/
theorem expectedTourLength_le_strip (n : ℕ) :
    expectedTourLength n ≤ 4 * Real.sqrt n + 4 := by
  unfold expectedTourLength
  calc ∫ x, euclidTourLength x ∂(unitSquarePi n) ≤ ∫ _x : Fin n → Pt, (4 * Real.sqrt n + 4)
        ∂(unitSquarePi n) :=
        integral_mono_ae (integrable_euclidTourLength n) (integrable_const _)
          ((ae_mem_unitSquare_pi n).mono fun x hx => euclidTourLength_unitSquare_le x hx)
    _ = _ := by simp

end

end BHHLean
