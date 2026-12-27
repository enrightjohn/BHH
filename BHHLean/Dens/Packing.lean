import BHHLean.Dens.Defs

/-!
# D-Var, part 1: the deterministic packing bound (D2 doc §2.1, G7)

For `n ≥ 2` points of the unit square, the squared nearest-neighbour distances satisfy
`∑ᵢ rᵢ² ≤ 8` deterministically (no law, no exchangeability, no tail estimates).

Proof sketch (doc §2.1): `Bᵢ = {z : ‖z - xᵢ‖_∞ < rᵢ/(2√2)}` are pairwise disjoint, have area `rᵢ²/2`
(`Real.volume_Ioo`, `Measure.prod_prod`) and lie in `[-1/2, 3/2]²` (area 4) because `rᵢ ≤ √2`.
Disjointness: `‖xᵢ - xⱼ‖_∞ < (rᵢ+rⱼ)/(2√2) ≤ max(rᵢ,rⱼ)/√2 ≤ ‖xᵢ - xⱼ‖₂/√2 ≤ ‖xᵢ - xⱼ‖_∞`.
`Pt = ℝ × ℝ` carries the SUP metric in Mathlib: convert to `euclidDist` by hand
(`‖·‖₂ ≤ √2 ‖·‖_∞`).  Coincident points have `rᵢ = 0` and an empty box, so duplicates are harmless.
-/

open MeasureTheory

namespace BHHLean

namespace Dens

noncomputable section

/-- Box `Bᵢ` of the packing proof. -/
def pBox (x : Pt) (r : ℝ) : Set Pt :=
  Set.Ioo (x.1 - r / (2 * Real.sqrt 2)) (x.1 + r / (2 * Real.sqrt 2)) ×ˢ
    Set.Ioo (x.2 - r / (2 * Real.sqrt 2)) (x.2 + r / (2 * Real.sqrt 2))

lemma measurableSet_pBox (x : Pt) (r : ℝ) : MeasurableSet (pBox x r) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma volume_pBox (x : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume (pBox x r) = ENNReal.ofReal (r ^ 2 / 2) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [pBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by have : 0 ≤ r / (2 * Real.sqrt 2) := by positivity
                             linarith)]
  congr 1
  field_simp
  nlinarith [hs]

lemma pBox_disjoint {x y : Pt} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrd : r ≤ euclidDist x y) (hsd : s ≤ euclidDist x y) :
    Disjoint (pBox x r) (pBox y s) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩
  have h2p : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : 0 ≤ euclidDist x y := euclidDist_nonneg _ _
  have hd2 : euclidDist x y ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    unfold euclidDist sqDist; exact Real.sq_sqrt (by positivity)
  -- |x.1 - y.1| < d / √2
  have hk : (r + s) / (2 * Real.sqrt 2) ≤ euclidDist x y / Real.sqrt 2 := by
    rw [div_le_div_iff₀ (by positivity) h2p]; nlinarith
  have ha : |x.1 - y.1| < euclidDist x y / Real.sqrt 2 := by
    have : r / (2 * Real.sqrt 2) + s / (2 * Real.sqrt 2) = (r + s) / (2 * Real.sqrt 2) := by ring
    rw [abs_lt]; constructor <;> linarith
  have hb : |x.2 - y.2| < euclidDist x y / Real.sqrt 2 := by
    have : r / (2 * Real.sqrt 2) + s / (2 * Real.sqrt 2) = (r + s) / (2 * Real.sqrt 2) := by ring
    rw [abs_lt]; constructor <;> linarith
  have hsqd : (euclidDist x y / Real.sqrt 2) ^ 2 = euclidDist x y ^ 2 / 2 := by
    rw [div_pow, hsq]
  have ha2 : (x.1 - y.1) ^ 2 < euclidDist x y ^ 2 / 2 := by
    rw [← hsqd, ← sq_abs]; exact pow_lt_pow_left₀ ha (abs_nonneg _) (by norm_num)
  have hb2 : (x.2 - y.2) ^ 2 < euclidDist x y ^ 2 / 2 := by
    rw [← hsqd, ← sq_abs]; exact pow_lt_pow_left₀ hb (abs_nonneg _) (by norm_num)
  linarith

lemma nnDist_le_euclidDist {k : ℕ} (x : Fin (k + 1) → Pt) {i j : Fin (k + 1)} (h : i ≠ j) :
    nnDist x i ≤ euclidDist (x i) (x j) := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h.symm
  exact nnDistTo_le (x i) (x ∘ i.succAbove) l

lemma nnDist_le_sqrt_two {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → Pt)
    (hx : ∀ i, x i ∈ unitSquare) (i : Fin (k + 1)) : nnDist x i ≤ Real.sqrt 2 := by
  have : ∃ j : Fin (k + 1), j ≠ i := by
    by_cases h : i = 0
    · exact ⟨1, by subst h; simp [Fin.ext_iff]; omega⟩
    · exact ⟨0, fun h0 => h h0.symm⟩
  obtain ⟨j, hj⟩ := this
  refine (nnDist_le_euclidDist x hj.symm).trans ?_
  have hi := hx i; have hj' := hx j
  simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hi hj'
  unfold euclidDist sqDist
  apply Real.sqrt_le_sqrt
  nlinarith [hi.1.1, hi.1.2, hi.2.1, hi.2.2, hj'.1.1, hj'.1.2, hj'.2.1, hj'.2.2]

/-- **D-Var / G7 (packing).**  `x₀, …, x_k ∈ [0,1]²` with `k ≥ 1` (so `n = k+1 ≥ 2` points):
`∑ᵢ d(xᵢ; x_{-i})² ≤ 8`.  (`nnDist x i` is the distance from `x i` to the nearest OTHER point.) -/
theorem sum_nnDist_sq_le {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → Pt)
    (hx : ∀ i, x i ∈ unitSquare) : ∑ i, nnDist x i ^ 2 ≤ 8 := by
  have h2p : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set B : Fin (k + 1) → Set Pt := fun i => pBox (x i) (nnDist x i) with hB
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k + 1)))) B := by
    intro i _ j _ hij
    exact pBox_disjoint (nnDist_nonneg _ _) (nnDist_nonneg _ _)
      (nnDist_le_euclidDist x hij) (by rw [euclidDist_comm]; exact nnDist_le_euclidDist x hij.symm)
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), B i) ⊆
      Set.Ioo (-1/2 : ℝ) (3/2) ×ˢ Set.Ioo (-1/2 : ℝ) (3/2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, -, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    have hi := hx i
    simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hi
    have hr := nnDist_le_sqrt_two hk x hx i
    have hr0 := nnDist_nonneg x i
    have hc : nnDist x i / (2 * Real.sqrt 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hi.1.1, hi.1.2, hi.2.1, hi.2.2]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), MeasurableSet (B i) :=
    fun i _ => measurableSet_pBox _ _
  have h1 : volume (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), B i) =
      ∑ i, ENNReal.ofReal (nnDist x i ^ 2 / 2) := by
    rw [measure_biUnion_finset hdisj hmeas]
    exact Finset.sum_congr rfl fun i _ => volume_pBox _ (nnDist_nonneg _ _)
  have h2 : volume (Set.Ioo (-1/2 : ℝ) (3/2) ×ˢ Set.Ioo (-1/2 : ℝ) (3/2)) = ENNReal.ofReal 4 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 := (measure_mono hsub).trans_eq h2
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h3
  rw [← Finset.sum_div] at h4
  linarith

end

end Dens

end BHHLean
