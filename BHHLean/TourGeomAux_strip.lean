import BHHLean.Defs

/-!
# Strip bound: any `n` points of the unit square have a tour of length `≤ 4 √n + 4`

Ported from `BHHBounds.Asymptotics.tourLength_unitSquare_le` of
`devinokeefe/travelling-salesman-constant-bounds` (Devin O'Keefe, MIT License,
Copyright (c) 2026 Devin O'Keefe), adapted to `euclidTourLength`.
-/

open Set Finset

namespace BHHLean

noncomputable section

lemma euclidDist_le_l1 (a b : Pt) : euclidDist a b ≤ |a.1 - b.1| + |a.2 - b.2| := by
  unfold euclidDist sqDist
  rw [Real.sqrt_le_left (by positivity)]
  rw [← sq_abs (a.1 - b.1), ← sq_abs (a.2 - b.2)]
  nlinarith [abs_nonneg (a.1 - b.1), abs_nonneg (a.2 - b.2)]

private lemma euclidDist_unitSquare_le_two {a b : Pt} (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) :
    euclidDist a b ≤ 2 := by
  have hx : |a.1 - b.1| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [ha.1.2, hb.1.1], by linarith [hb.1.2, ha.1.1]⟩
  have hy : |a.2 - b.2| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [ha.2.2, hb.2.1], by linarith [hb.2.2, ha.2.1]⟩
  linarith [euclidDist_le_l1 a b]

private lemma fin_sum_telescope : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0
  | 0, _ => by simp
  | m' + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have h4 : ∀ i : Fin m', i.castSucc.succ = i.succ.castSucc := fun i => Fin.ext (by simp)
    simp_rw [h4]
    rw [fin_sum_telescope m' (fun j => f j.castSucc)]
    have h2 : (Fin.last m').succ = Fin.last (m' + 1) := Fin.ext (by simp)
    have h3 : (0 : Fin (m' + 1)).castSucc = (0 : Fin (m' + 2)) := rfl
    rw [h2, h3]; ring

private lemma finRotate_castSucc_eq {m : ℕ} (i : Fin m) :
    finRotate (m + 1) i.castSucc = i.succ := by
  rw [finRotate_apply]
  exact Fin.ext (by simp)

/-- Any `n` points in `[0, 1]²` admit a closed tour of length at most `4 * √n + 4`. -/
theorem euclidTourLength_unitSquare_le_aux {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    euclidTourLength x ≤ 4 * Real.sqrt (n : ℝ) + 4 := by
  cases n with
  | zero =>
    have h0 : euclidTourLength x ≤ 0 := by simpa [cycleLength] using euclidTourLength_le_cycleLength x 1
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add]
    linarith
  | succ m =>
    let n := m + 1
    let k : ℕ := Nat.sqrt n + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    let strip : Fin n → ℕ := fun i => min (k - 1) ⌊(k : ℝ) * (x i).2⌋₊
    have hstrip_lt : ∀ i, strip i < k := fun i => by dsimp only [strip]; omega
    have hstrip_y : ∀ i, ((strip i : ℕ) : ℝ) / (k : ℝ) ≤ (x i).2 ∧
        (x i).2 ≤ (((strip i : ℕ) + 1 : ℕ) : ℝ) / (k : ℝ) := by
      intro i
      have hy0 : 0 ≤ (x i).2 := (hx i).2.1
      have hy1 : (x i).2 ≤ 1 := (hx i).2.2
      dsimp only [strip]
      by_cases hle : ⌊(k : ℝ) * (x i).2⌋₊ ≤ k - 1
      · rw [min_eq_right hle]
        constructor
        · rw [div_le_iff₀ hkR_pos]
          linarith [Nat.floor_le (mul_nonneg (le_of_lt hkR_pos) hy0)]
        · rw [le_div_iff₀ hkR_pos]
          have := Nat.lt_floor_add_one ((k : ℝ) * (x i).2)
          push_cast; linarith
      · rw [min_eq_left (by omega)]
        have hfl : k ≤ ⌊(k : ℝ) * (x i).2⌋₊ := by omega
        have hksub : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        constructor
        · rw [div_le_iff₀ hkR_pos, hksub]
          have := (Nat.le_floor_iff (mul_nonneg (le_of_lt hkR_pos) hy0)).mp hfl
          linarith
        · rw [le_div_iff₀ hkR_pos]
          have : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
          rw [this]; nlinarith
    let key : Fin n → ℕ ×ₗ ℝ := fun i => toLex (strip i, (x i).1)
    let σ : Equiv.Perm (Fin n) := Tuple.sort key
    have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
    refine (euclidTourLength_le_cycleLength x σ).trans ?_
    unfold cycleLength
    rw [Fin.sum_univ_castSucc]
    have hclose : euclidDist (x (σ (Fin.last m))) (x (σ (finRotate n (Fin.last m)))) ≤ 2 :=
      euclidDist_unitSquare_le_two (hx _) (hx _)
    have hstep_uni : ∀ i : Fin m,
        euclidDist (x (σ i.castSucc)) (x (σ (finRotate n i.castSucc))) ≤
          ((x (σ i.succ)).1 - (x (σ i.castSucc)).1) + 1 / (k : ℝ) +
            3 * ((strip (σ i.succ) : ℝ) - (strip (σ i.castSucc) : ℝ)) := by
      intro i
      rw [finRotate_castSucc_eq i]
      have hmi := hmono (show i.castSucc ≤ i.succ by simp [Fin.le_def])
      have hs_le : strip (σ i.castSucc) ≤ strip (σ i.succ) := by
        rcases (Prod.Lex.le_iff.mp hmi) with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      by_cases heq : strip (σ i.castSucc) = strip (σ i.succ)
      · have hx_le : (x (σ i.castSucc)).1 ≤ (x (σ i.succ)).1 := by
          rcases (Prod.Lex.le_iff.mp hmi) with hlt | ⟨_, hle⟩
          · exact absurd heq (ne_of_lt hlt)
          · exact hle
        have hxa : |(x (σ i.castSucc)).1 - (x (σ i.succ)).1| =
            (x (σ i.succ)).1 - (x (σ i.castSucc)).1 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx_le)]
        have hy1 := hstrip_y (σ i.castSucc)
        have hy2 := hstrip_y (σ i.succ)
        rw [heq] at hy1
        have hya : |(x (σ i.castSucc)).2 - (x (σ i.succ)).2| ≤ 1 / (k : ℝ) := by
          rw [abs_sub_le_iff]
          have hstep_div :
              (((strip (σ i.succ) + 1 : ℕ) : ℝ) / (k : ℝ)) -
                ((strip (σ i.succ) : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
            push_cast; ring
          constructor <;> linarith
        rw [heq]
        linarith [euclidDist_le_l1 (x (σ i.castSucc)) (x (σ i.succ))]
      · have hsdiff : (1 : ℝ) ≤ (strip (σ i.succ) : ℝ) - (strip (σ i.castSucc) : ℝ) := by
          have : ((strip (σ i.castSucc) + 1 : ℕ) : ℝ) ≤ (strip (σ i.succ) : ℝ) := by
            exact_mod_cast (by omega : strip (σ i.castSucc) + 1 ≤ strip (σ i.succ))
          push_cast at this; linarith
        have hx1 := (hx (σ i.succ)).1
        have hx0 := (hx (σ i.castSucc)).1
        have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
        linarith [euclidDist_unitSquare_le_two (hx (σ i.castSucc)) (hx (σ i.succ)), hx1.1, hx0.2]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_uni i
    have hsum_eval : ∑ i : Fin m, (((x (σ i.succ)).1 - (x (σ i.castSucc)).1) + 1 / (k : ℝ) +
          3 * ((strip (σ i.succ) : ℝ) - (strip (σ i.castSucc) : ℝ))) =
        ((x (σ (Fin.last m))).1 - (x (σ 0)).1) + (m : ℝ) / (k : ℝ) +
          3 * ((strip (σ (Fin.last m)) : ℝ) - (strip (σ 0) : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        fin_sum_telescope m (fun i => (x (σ i)).1),
        fin_sum_telescope m (fun i => (strip (σ i) : ℝ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    rw [hsum_eval] at hsum_le
    have hxdiff : (x (σ (Fin.last m))).1 - (x (σ 0)).1 ≤ 1 := by
      linarith [(hx (σ (Fin.last m))).1.2, (hx (σ 0)).1.1]
    have hsdiff : (strip (σ (Fin.last m)) : ℝ) - (strip (σ 0) : ℝ) ≤ (k : ℝ) - 1 := by
      have h1 : (strip (σ (Fin.last m)) : ℝ) ≤ (k : ℝ) - 1 := by
        have : ((strip (σ (Fin.last m)) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast hstrip_lt (σ (Fin.last m))
        push_cast at this; linarith
      have h0 : (0 : ℝ) ≤ (strip (σ 0) : ℝ) := Nat.cast_nonneg _
      linarith
    have hk_le : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le n
      dsimp only [k]; push_cast; linarith
    have hmk_le : (m : ℝ) / (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hkR_pos]
      have hlt : (n : ℝ) < (k : ℝ) ^ 2 := by
        have : n < k * k := by dsimp only [k]; exact Nat.lt_succ_sqrt n
        rw [sq]; exact_mod_cast this
      have hsn_le : Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
        rw [Real.sqrt_le_left (le_of_lt hkR_pos)]
        exact le_of_lt hlt
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by dsimp only [n]; push_cast; linarith
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    linarith


end

end BHHLean
