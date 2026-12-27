import BHHLean.DimDens.Defs

/-!
# D-Var_d, geometry: nearest-neighbour packing in `[0,1]^d` (X1 §2.1)  [fork of `Dens.Packing`]

`r_i = Dim.nnDist x i`.  The sup-boxes `B_i = {z : |z-x_i|_∞ < r_i/(2√d)}` (`pBox`) are pairwise
disjoint (a common point gives `|x_i-x_j|₂ ≤ √d |x_i-x_j|_∞ < (r_i+r_j)/2 ≤ max(r_i,r_j) ≤ |x_i-x_j|₂`),
have volume `(r_i/√d)^d`, and lie in `[-1/2,3/2]^d` since `r_i ≤ √d`.  Hence
`∑ r_i^d ≤ 2^d (√d)^d`, and the power mean gives `∑ r_i² ≤ n^((d-2)/d) (∑ r_i^d)^(2/d) ≤ 4d n^((d-2)/d)`.
`d = 2`: `∑ r_i² ≤ 8` (`Dens.sum_nnDist_sq_le`).
-/

open MeasureTheory Set

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- Sup-box of half-width `r/(2√d)` around `x`. -/
def pBox (x : Dim.Pt d) (r : ℝ) : Set (Dim.Pt d) :=
  {z | ∀ i, |z i - x i| < r / (2 * Real.sqrt d)}

lemma pBox_eq_pi (x : Dim.Pt d) (r : ℝ) :
    pBox x r = Set.univ.pi fun i => Ioo (x i - r / (2 * Real.sqrt d)) (x i + r / (2 * Real.sqrt d)) := by
  ext z
  simp only [pBox, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma measurableSet_pBox (x : Dim.Pt d) (r : ℝ) : MeasurableSet (pBox x r) := by
  rw [pBox_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- `vol (pBox x r) = (r/√d)^d`. -/
lemma volume_pBox (hd : 1 ≤ d) (x : Dim.Pt d) {r : ℝ} (hr : 0 ≤ r) :
    volume (pBox x r) = ENNReal.ofReal ((r / Real.sqrt d) ^ d) := by
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rw [pBox_eq_pi, volume_pi_pi]
  simp only [Real.volume_Ioo]
  have e : ∀ i : Fin d, (x i + r / (2 * Real.sqrt d) - (x i - r / (2 * Real.sqrt d))) = r / Real.sqrt d := by
    intro i; field_simp; ring
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Boxes of radii `r, s ≤ |x-y|₂` around `x ≠ y` are disjoint. -/
lemma pBox_disjoint (hd : 1 ≤ d) {x y : Dim.Pt d} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrd : r ≤ Dim.euclidDist x y) (hsd : s ≤ Dim.euclidDist x y) :
    Disjoint (pBox x r) (pBox y s) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hd0 : 0 < d := hd
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
  set D := Dim.euclidDist x y with hD
  set δ := (r + s) / (2 * Real.sqrt d) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hi : ∀ i, (x i - y i) ^ 2 < δ ^ 2 := by
    intro i
    have a := hz1 i
    have b := hz2 i
    have : |x i - y i| < δ := by
      have e : δ = r / (2 * Real.sqrt d) + s / (2 * Real.sqrt d) := by rw [hδ]; ring
      rw [e]
      calc |x i - y i| = |(z i - y i) - (z i - x i)| := by ring_nf
        _ ≤ |z i - y i| + |z i - x i| := abs_sub _ _
        _ = |z i - x i| + |z i - y i| := add_comm _ _
        _ < _ := add_lt_add a b
    rw [← sq_abs (x i - y i)]
    exact pow_lt_pow_left₀ this (abs_nonneg _) (by norm_num)
  have hsum : Dim.sqDist x y < d * δ ^ 2 := by
    unfold Dim.sqDist
    calc ∑ i, (x i - y i) ^ 2 < ∑ _i : Fin d, δ ^ 2 :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ fun i _ => hi i
      _ = d * δ ^ 2 := by simp
  have hD2 : D ^ 2 = Dim.sqDist x y := Real.sq_sqrt (Dim.sqDist_nonneg _ _)
  have hdδ : (d : ℝ) * δ ^ 2 = ((r + s) / 2) ^ 2 := by
    rw [hδ, div_pow, mul_pow, hsq]; field_simp
  have h1 : (r + s) / 2 ≤ D := by linarith
  have h2 : ((r + s) / 2) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  linarith

lemma nnDist_le_euclidDist {k : ℕ} (x : Fin (k + 1) → Dim.Pt d) {i j : Fin (k + 1)} (h : i ≠ j) :
    Dim.nnDist x i ≤ Dim.euclidDist (x i) (x j) := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h.symm
  exact Dim.nnDistTo_le (x i) (x ∘ i.succAbove) l

lemma nnDist_le_sqrt_dim {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → Dim.Pt d)
    (hx : ∀ i, x i ∈ Dim.unitCube d) (i : Fin (k + 1)) : Dim.nnDist x i ≤ Real.sqrt d := by
  have : ∃ j : Fin (k + 1), j ≠ i := by
    by_cases h : i = 0
    · exact ⟨1, by subst h; simp [Fin.ext_iff]; omega⟩
    · exact ⟨0, fun h0 => h h0.symm⟩
  obtain ⟨j, hj⟩ := this
  exact (nnDist_le_euclidDist x hj.symm).trans (Dim.euclidDist_le_sqrt_dim (hx i) (hx j))

/-- **Packing (`∑ r_i^d` form).**  `d ≥ 2`, `k ≥ 1`, `k+1` points of the cube. -/
theorem sum_nnDist_pow_le (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → Dim.Pt d)
    (hx : ∀ i, x i ∈ Dim.unitCube d) :
    ∑ i, Dim.nnDist x i ^ d ≤ 2 ^ d * Real.sqrt d ^ d := by
  have hd1 : 1 ≤ d := by omega
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by positivity)
  set B : Fin (k + 1) → Set (Dim.Pt d) := fun i => pBox (x i) (Dim.nnDist x i) with hB
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k + 1)))) B := by
    intro i _ j _ hij
    exact pBox_disjoint hd1 (Dim.nnDist_nonneg _ _) (Dim.nnDist_nonneg _ _)
      (nnDist_le_euclidDist x hij)
      (by rw [Dim.euclidDist_comm]; exact nnDist_le_euclidDist x hij.symm)
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), B i) ⊆
      Set.univ.pi fun _ : Fin d => Ioo (-1/2 : ℝ) (3/2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, -, hzi⟩ := hz
    intro l _
    have h1 := hzi l
    have hi := hx i l (Set.mem_univ _)
    have hr := nnDist_le_sqrt_dim hk x hx i
    have hr0 := Dim.nnDist_nonneg x i
    have hc : Dim.nnDist x i / (2 * Real.sqrt d) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [abs_lt] at h1
    obtain ⟨hi0, hi1⟩ := hi
    constructor <;> linarith [h1.1, h1.2]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), MeasurableSet (B i) :=
    fun i _ => measurableSet_pBox _ _
  have h1 : volume (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), B i) =
      ∑ i, ENNReal.ofReal ((Dim.nnDist x i / Real.sqrt d) ^ d) := by
    rw [measure_biUnion_finset hdisj hmeas]
    exact Finset.sum_congr rfl fun i _ => volume_pBox hd1 _ (Dim.nnDist_nonneg _ _)
  have h2 : volume (Set.univ.pi fun _ : Fin d => Ioo (-1/2 : ℝ) (3/2)) = ENNReal.ofReal (2 ^ d) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have h3 := (measure_mono hsub).trans_eq h2
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := Dim.nnDist_nonneg x i; positivity)] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  simp only [div_pow] at h4
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)] at h4
  linarith

/-- Power mean: `r_i ≥ 0`, `d ≥ 2`: `∑ r_i² ≤ n^((d-2)/d) (∑ r_i^d)^(2/d)`
(weighted AM-GM per term, `x^(2/d) s^(1-2/d) ≤ (2/d) x + (1-2/d) s`, `s = ∑ r^d/n`). -/
theorem sum_sq_le_pow_mean (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∑ i, r i ^ 2 ≤ (n : ℝ) ^ (((d : ℝ) - 2) / d) * (∑ i, r i ^ d) ^ (2 / (d : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set A := ∑ i, r i ^ 2 with hA
  set B := ∑ i, r i ^ d with hBdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => pow_nonneg (hr i) _
  -- Jensen for `t ↦ t^(d/2)`
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin n))
    (fun _ => 1 / (n : ℝ)) (fun i => r i ^ 2) (fun _ _ => by positivity)
    (by simp; field_simp) (fun i _ => by positivity) (p := (d : ℝ) / 2) (by linarith)
  have e1 : ∑ i, 1 / (n : ℝ) * r i ^ 2 = A / n := by rw [← Finset.mul_sum]; field_simp; rfl
  have e2 : ∀ i, (r i ^ 2) ^ ((d : ℝ) / 2) = r i ^ d := by
    intro i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr i)]
    have : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℕ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have e3 : ∑ i, 1 / (n : ℝ) * (r i ^ 2) ^ ((d : ℝ) / 2) = B / n := by
    simp only [e2]; rw [← Finset.mul_sum]; field_simp; rfl
  rw [e1, e3] at hJ
  have hq : (A / n) ≤ (B / n) ^ (2 / (d : ℝ)) := by
    have := Real.rpow_le_rpow (by positivity) hJ (show 0 ≤ 2 / (d : ℝ) by positivity)
    rwa [← Real.rpow_mul (by positivity), div_mul_div_comm, mul_comm (d : ℝ) 2,
      div_self (by positivity), Real.rpow_one] at this
  rw [Real.div_rpow hB0 hnpos.le] at hq
  have hexp : (((d : ℝ) - 2) / d) = 1 - 2 / (d : ℝ) := by field_simp
  rw [hexp, Real.rpow_sub hnpos, Real.rpow_one]
  have hp : 0 < (n : ℝ) ^ (2 / (d : ℝ)) := by positivity
  rw [div_le_iff₀ hnpos] at hq
  calc A ≤ B ^ (2 / (d : ℝ)) / (n : ℝ) ^ (2 / (d : ℝ)) * n := hq
    _ = _ := by ring

/-- **D-Var_d geometry.**  `∑ r_i² ≤ 4 d n^((d-2)/d)` for `n = k + 1` points of the cube. -/
theorem sum_nnDist_sq_le (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k) (x : Fin (k + 1) → Dim.Pt d)
    (hx : ∀ i, x i ∈ Dim.unitCube d) :
    ∑ i, Dim.nnDist x i ^ 2 ≤ 4 * d * ((k + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 2) / d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm := sum_sq_le_pow_mean hd (Nat.succ_pos k) (fun i => Dim.nnDist x i)
    (fun i => Dim.nnDist_nonneg x i)
  have hp := sum_nnDist_pow_le hd hk x hx
  have hB0 : 0 ≤ ∑ i, Dim.nnDist x i ^ d :=
    Finset.sum_nonneg fun i _ => pow_nonneg (Dim.nnDist_nonneg x i) _
  have hs0 : (0 : ℝ) ≤ Real.sqrt d := Real.sqrt_nonneg _
  have h1 : (∑ i, Dim.nnDist x i ^ d) ^ (2 / (d : ℝ)) ≤ ((2 * Real.sqrt d) ^ d) ^ (2 / (d : ℝ)) := by
    apply Real.rpow_le_rpow hB0 _ (by positivity)
    rw [mul_pow]; exact hp
  have h2 : ((2 * Real.sqrt d) ^ d) ^ (2 / (d : ℝ)) = 4 * d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (d : ℝ) * (2 / d) = 2 := by field_simp
    rw [show ((d : ℕ) : ℝ) * (2 / (d : ℝ)) = 2 from this]
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast, mul_pow, hsq]
    norm_num
  have hn : 0 ≤ (((k + 1 : ℕ) : ℝ)) ^ (((d : ℝ) - 2) / d) := by positivity
  calc ∑ i, Dim.nnDist x i ^ 2 ≤ _ := hm
    _ ≤ (((k + 1 : ℕ) : ℝ)) ^ (((d : ℝ) - 2) / d) * (4 * d) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hn
    _ = _ := by ring

end

end DimDens

end BHHLean
