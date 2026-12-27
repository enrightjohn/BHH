import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeom
import BHHLean.Dim.NNTail
import BHHLean.Dim.CellSubadd

/-!
# P2: growth of `a(n) = E L_n` in dimension `d` (D1 §1.4)

SKELETON.  `a d n := ∫ L ∂(cubePi d n)`, `a 0 = a 1 = 0`.  Items:
(i) monotone (G1), (ii) increment `a(k+1) - a(k) ≤ C₁ k^{-1/d}` (G2 + P1 first moment) and the
`j`-step form, (iii) `a k ≤ C₂ k^α` (D1: "or from S": here `C₂ = stripConst d`, so the rpow concavity
induction is not needed), (iv) `a n ≥ c₀ n^α`, `c₀ = 2^(-2-1/d)` (G5 + P1').
-/

open MeasureTheory Filter

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- `a d n = E L_n`: expected optimal tour length of `n` iid uniform points in `[0,1]^d`. -/
def expectedTourLength (d n : ℕ) : ℝ :=
  ∫ x, euclidTourLength x ∂(cubePi d n)

lemma expectedTourLength_nonneg (d n : ℕ) : 0 ≤ expectedTourLength d n :=
  integral_nonneg fun _ => euclidTourLength_nonneg _

lemma expectedTourLength_zero (d : ℕ) : expectedTourLength d 0 = 0 := by
  simp [expectedTourLength, euclidTourLength_fin_zero]

lemma expectedTourLength_one (d : ℕ) : expectedTourLength d 1 = 0 := by
  simp [expectedTourLength, euclidTourLength_fin_one]

/-- `L` is integrable for `cubePi d n` (measurable, and `≤ n√d` a.e.). -/
theorem integrable_euclidTourLength (n : ℕ) :
    Integrable (fun x : Fin n → Pt d => euclidTourLength x) (cubePi d n) :=
  (memLp_euclidTourLength n).integrable (by norm_num)

/-- Marginals of the iid uniform law along an injective reindex: `x ∘ f ∼ cubePi d m`. -/
theorem cubePi_map_comp {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    (cubePi d n).map (fun x : Fin n → Pt d => x ∘ f) = cubePi d m := by
  have hmeas : Measurable (fun x : Fin n → Pt d => x ∘ f) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hind : ProbabilityTheory.iIndepFun (fun (i : Fin n) (ω : Fin n → Pt d) => id (ω i))
      (cubePi d n) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => cubeMeasure d)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind2 := hind.precomp hf
  have hset : (fun x : Fin n → Pt d => x ∘ f) ⁻¹' Set.univ.pi s =
      ⋂ i : Fin m, (fun ω : Fin n → Pt d => id (ω (f i))) ⁻¹' (s i) := by
    ext x; simp
  rw [hset, hind2.meas_iInter]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have := (measurePreserving_eval (fun _ : Fin n => cubeMeasure d) (f i)).measure_preimage
      (hs i).nullMeasurableSet
    simpa [cubePi] using this
  · intro i
    exact ⟨s i, hs i, rfl⟩

/-- **P2(i).** `a k ≤ a (k+1)` (G1 along `Fin.castSucc` and `cubePi_map_comp`). -/
theorem expectedTourLength_succ_ge (d k : ℕ) :
    expectedTourLength d k ≤ expectedTourLength d (k + 1) := by
  unfold expectedTourLength
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt d => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := cubePi_map_comp (d := d) (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_euclidTourLength (d := d) k).aestronglyMeasurable
    (μ := (cubePi d (k + 1)).map (fun x : Fin (k + 1) → Pt d => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt d => euclidTourLength (x ∘ Fin.castSucc))
      (cubePi d (k + 1)) := by
    have h := integrable_euclidTourLength (d := d) k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  rw [← hmap, integral_map hmeas.aemeasurable hasm]
  exact integral_mono hint (integrable_euclidTourLength (k + 1))
    fun x => euclidTourLength_comp_le x _ (Fin.castSucc_injective k)

/-- **P2(i).** `a` is monotone. -/
theorem expectedTourLength_mono (d : ℕ) : Monotone (expectedTourLength d) :=
  monotone_nat_of_le_succ (expectedTourLength_succ_ge d)

/-- **P2(ii).** `a (k+1) - a k ≤ C₁ k^{-1/d}` for `k ≥ 1`, `d ≥ 2`
(G2 at `Fin.last`, exchangeability `integral_nnDist_eq`, P1 first moment; `C₁ = 2 C_d`). -/
theorem expectedTourLength_succ_le (hd : 2 ≤ d) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k →
    expectedTourLength d (k + 1) ≤ expectedTourLength d k + C₁ * (k : ℝ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C, hC, h⟩ := integral_nnDistTo_le (d := d) hd
  refine ⟨2 * C, by positivity, fun k hk => ?_⟩
  have hmeas : Measurable (fun x : Fin (k + 1) → Pt d => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := cubePi_map_comp (d := d) (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (measurable_euclidTourLength (d := d) k).aestronglyMeasurable
    (μ := (cubePi d (k + 1)).map (fun x : Fin (k + 1) → Pt d => x ∘ Fin.castSucc))
  have hint : Integrable (fun x : Fin (k + 1) → Pt d => euclidTourLength (x ∘ Fin.castSucc))
      (cubePi d (k + 1)) := by
    have h := integrable_euclidTourLength (d := d) k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas.aemeasurable).1 h
  have hk0 : expectedTourLength d k =
      ∫ x, euclidTourLength (x ∘ Fin.castSucc) ∂(cubePi d (k + 1)) := by
    unfold expectedTourLength
    rw [← hmap, integral_map hmeas.aemeasurable hasm]
  have hd' := integrable_nnDist (d := d) k (Fin.last k)
  have hle : expectedTourLength d (k + 1) ≤
      ∫ x, (euclidTourLength (x ∘ Fin.castSucc) + 2 * nnDist x (Fin.last k))
        ∂(cubePi d (k + 1)) := by
    unfold expectedTourLength
    refine integral_mono (integrable_euclidTourLength (k + 1)) (hint.add (hd'.const_mul 2)) fun x => ?_
    have := euclidTourLength_le_succAbove_add hk x (Fin.last k)
    simpa [Fin.succAbove_last, Function.comp_def] using this
  rw [integral_add hint (hd'.const_mul 2), integral_const_mul, ← hk0] at hle
  have h2 := h k hk
  have h3 := integral_nnDist_eq (d := d) k (Fin.last k) id measurable_id
  simp only [id] at h3
  rw [h3] at hle
  calc _ ≤ _ := hle
    _ ≤ _ := by linarith

/-- **P2(ii), `j` steps.** `a (k+j) ≤ a k + C₁ j k^{-1/d}` (same `C₁`; `k ↦ k^{-1/d}` is
antitone; PROVED from the one-step version). -/
theorem expectedTourLength_add_le (hd : 2 ≤ d) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ,
    expectedTourLength d (k + j) ≤
      expectedTourLength d k + C₁ * j * (k : ℝ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C, hC, h⟩ := expectedTourLength_succ_le hd
  refine ⟨C, hC, fun k hk j => ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hanti : ∀ j : ℕ, ((k + j : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) ≤ (k : ℝ) ^ (-(1 / (d : ℝ))) := by
    intro j
    apply Real.rpow_le_rpow_of_nonpos hk'
    · push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    · have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      linarith
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (k + j) (le_trans hk (Nat.le_add_right _ _))
    have h2 := mul_le_mul_of_nonneg_left (hanti j) hC.le
    rw [← add_assoc]
    push_cast
    linarith

/-- **P2(iii).** `a k ≤ stripConst d · k^α` for all `k` (from the strip bound S). -/
theorem expectedTourLength_le_strip (hd : 2 ≤ d) (n : ℕ) :
    expectedTourLength d n ≤ stripConst d * (n : ℝ) ^ alpha d := by
  unfold expectedTourLength
  calc ∫ x, euclidTourLength x ∂(cubePi d n) ≤
        ∫ _x : Fin n → Pt d, (stripConst d * (n : ℝ) ^ alpha d) ∂(cubePi d n) :=
        integral_mono_ae (integrable_euclidTourLength n) (integrable_const _)
          ((ae_mem_unitCube_pi n).mono fun x hx => euclidTourLength_unitCube_le hd x hx)
    _ = _ := by simp

/-- **P2(iii).** `a k ≤ C₂ k^α` for all `k`, `C₂ > 0` (`C₂ = stripConst d`). -/
theorem expectedTourLength_le_pow (hd : 2 ≤ d) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℕ,
    expectedTourLength d k ≤ C₂ * (k : ℝ) ^ alpha d :=
  ⟨stripConst d, stripConst_pos d, expectedTourLength_le_strip hd⟩

/-- **P2(iv).** `a n ≥ c₀ n^α` for `n ≥ 2`, `c₀ = 2^(-2-1/d)` (G5, exchangeability, P1'). -/
theorem expectedTourLength_ge (hd : 1 ≤ d) (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℝ) ^ (-2 - 1 / (d : ℝ)) * (n : ℝ) ^ alpha d ≤ expectedTourLength d n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hP := integral_nnDistTo_ge (d := d) hd (k + 1) (by omega)
  have hsum : ∑ i : Fin (k + 2), ∫ x, nnDist x i ∂(cubePi d (k + 2)) ≤
      expectedTourLength d (k + 2) := by
    rw [← MeasureTheory.integral_finsetSum _ fun i _ => integrable_nnDist (d := d) (k + 1) i]
    exact integral_mono (integrable_finsetSum _ fun i _ => integrable_nnDist (d := d) (k + 1) i)
      (integrable_euclidTourLength _) fun x => sum_nnDist_le_euclidTourLength x
  have heq : ∀ i : Fin (k + 2), ∫ x, nnDist x i ∂(cubePi d (k + 2)) =
      ∫ p, nnDistTo p.1 p.2 ∂(nnLaw d (k + 1)) := fun i => by
    simpa using integral_nnDist_eq (d := d) (k + 1) i id measurable_id
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hP
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have key : (2 : ℝ) ^ (-2 - 1 / (d : ℝ)) * ((k + 2 : ℕ) : ℝ) ^ alpha d =
      ((k + 2 : ℕ) : ℝ) * ((1 / 4) * (2 * ((k + 2 : ℕ) : ℝ)) ^ (-(1 / (d : ℝ)))) := by
    rw [Real.mul_rpow (by norm_num) hN.le, alpha_eq_one_sub hd,
      show (1 : ℝ) - 1 / (d : ℝ) = 1 + -(1 / (d : ℝ)) by ring,
      Real.rpow_add hN, Real.rpow_one,
      show (-2 - 1 / (d : ℝ)) = -2 + -(1 / (d : ℝ)) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    rw [h2]; ring
  rw [key]
  have : ((k + 2 : ℕ) : ℝ) * ((1 / 4) * (2 * ((k + 2 : ℕ) : ℝ)) ^ (-(1 / (d : ℝ)))) ≤
      ((k + 2 : ℕ) : ℝ) * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw d (k + 1)) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  push_cast at hsum this ⊢
  linarith

end

end Dim

end BHHLean
