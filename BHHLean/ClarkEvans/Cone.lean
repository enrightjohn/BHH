import BHHLean.ClarkEvans.Defs

/-!
# Clark–Evans, cone lemma L1 (C1 §2.2, §4 `Cone`)

`Q = {i ≠ j : aᵢ > 0, aᵢ ≤ |xᵢ - xₘ| ∀ m ∉ {i, j}}`, `aᵢ = |xᵢ - xⱼ|`.  Paper: `|Q| ≤ 6`
(60° sectors).  Lean uses the trig-free crude bound `|Q| ≤ 8` (8 classes
`(sign a, sign b, |a| ≥ |b|)`), which makes the deletion constant `K = 8`, i.e. `6 dⱼ + Dⱼ ≤ 7 Dⱼ`
in `Delete`.  Ties are allowed (`≤` in `Q`), so the contradiction in the same-class lemma is strict.
-/

namespace BHHLean

noncomputable section

open scoped Classical in
/-- `Q` of C1 L1, for the point `x j`. -/
def coneSet {n : ℕ} (x : Fin n → Pt) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    i ≠ j ∧ 0 < euclidDist (x i) (x j) ∧
      ∀ m, m ≠ i → m ≠ j → euclidDist (x i) (x j) ≤ euclidDist (x i) (x m)

/-- The 8 classes `(0 ≤ a, 0 ≤ b, |b| ≤ |a|)` of `u = (a, b)` (C1 §2.2, Lean variant). -/
def coneClass (u : ℝ × ℝ) : Bool × Bool × Bool :=
  (decide (0 ≤ u.1), decide (0 ≤ u.2), decide (|u.2| ≤ |u.1|))

lemma cone_aux_ineq (A B C D : ℝ) (hB : 0 ≤ B) (hBA : B ≤ A) (hD : 0 ≤ D) (hDC : D ≤ C)
    (hA : 0 < A) (hC : 0 < C) :
    (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) < 4 * (A * C + B * D) ^ 2 := by
  have h1 : A ^ 2 * D ^ 2 ≤ A ^ 2 * C ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); nlinarith
  have h2 : B ^ 2 * C ^ 2 ≤ A ^ 2 * C ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); nlinarith
  have h3 : 0 < A ^ 2 * C ^ 2 := by positivity
  have h4 : 0 ≤ A * B * C * D := by positivity
  have h5 : 0 ≤ B ^ 2 * D ^ 2 := by positivity
  nlinarith

/-- Two nonzero vectors in one class make an angle `< 60°`: `|u||v| < 2⟨u,v⟩`
(`a ≥ b ≥ 0, c ≥ d ≥ 0` after reflection: `4(ac+bd)² > (a²+b²)(c²+d²)`, equality only at `0`). -/
theorem cone_same_class (u v : ℝ × ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (h : coneClass u = coneClass v) :
    Real.sqrt ((u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2)) < 2 * (u.1 * v.1 + u.2 * v.2) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [coneClass, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3 hu hv ⊢
  have hac : a * c = |a| * |c| := by
    rcases le_or_gt 0 a with ha | ha
    · have hc := h1.1 ha
      rw [abs_of_nonneg ha, abs_of_nonneg hc]
    · have hc : c < 0 := lt_of_not_ge (fun hc => absurd (h1.2 hc) (not_le.2 ha))
      rw [abs_of_neg ha, abs_of_neg hc]; ring
  have hbd : b * d = |b| * |d| := by
    rcases le_or_gt 0 b with ha | ha
    · have hc := h2.1 ha
      rw [abs_of_nonneg ha, abs_of_nonneg hc]
    · have hc : d < 0 := lt_of_not_ge (fun hc => absurd (h2.2 hc) (not_le.2 ha))
      rw [abs_of_neg ha, abs_of_neg hc]; ring
  have hS : a * c + b * d = |a| * |c| + |b| * |d| := by rw [hac, hbd]
  rw [hS]
  have hsa : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have hsb : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  have hsc : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  have hsd : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
  rw [hsa, hsb, hsc, hsd]
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  have hc0 := abs_nonneg c
  have hd0 := abs_nonneg d
  by_cases hba : |b| ≤ |a|
  · have hdc : |d| ≤ |c| := h3.1 hba
    have hA : 0 < |a| := by
      rcases eq_or_ne a 0 with rfl | ha
      · have : b = 0 := by simpa using hba
        exact absurd (by simp [this]) hu
      · exact abs_pos.2 ha
    have hC : 0 < |c| := by
      rcases eq_or_ne c 0 with rfl | hc
      · have : d = 0 := by simpa using hdc
        exact absurd (by simp [this]) hv
      · exact abs_pos.2 hc
    have key := cone_aux_ineq |a| |b| |c| |d| hb0 hba hd0 hdc hA hC
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · have hdc : ¬ |d| ≤ |c| := fun h => hba (h3.2 h)
    have hab := (not_le.1 hba).le
    have hcd := (not_le.1 hdc).le
    have hB : 0 < |b| := lt_of_le_of_lt ha0 (not_le.1 hba)
    have hD : 0 < |d| := lt_of_le_of_lt hc0 (not_le.1 hdc)
    have key := cone_aux_ineq |b| |a| |d| |c| ha0 hab hc0 hcd hB hD
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith

/-- Two distinct members of `Q` make an angle `≥ 60°` (`i'` is a candidate for `i` and vice versa,
so `|u - v| ≥ max(|u|,|v|)`; expand). -/
theorem cone_pair {n : ℕ} (x : Fin n → Pt) (j i i' : Fin n) (hi : i ∈ coneSet x j)
    (hi' : i' ∈ coneSet x j) (hne : i ≠ i') :
    2 * (((x i).1 - (x j).1) * ((x i').1 - (x j).1) + ((x i).2 - (x j).2) * ((x i').2 - (x j).2))
      ≤ euclidDist (x i) (x j) * euclidDist (x i') (x j) := by
  simp only [coneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  have e1 := hi.2.2 i' (Ne.symm hne) hi'.1
  have e2 := hi'.2.2 i hne hi.1
  have s1 := (Real.sqrt_le_sqrt_iff (sqDist_nonneg _ _)).1 e1
  have s2 := (Real.sqrt_le_sqrt_iff (sqDist_nonneg _ _)).1 e2
  have hp : euclidDist (x i) (x j) ^ 2 = sqDist (x i) (x j) :=
    Real.sq_sqrt (sqDist_nonneg _ _)
  have hq : euclidDist (x i') (x j) ^ 2 = sqDist (x i') (x j) :=
    Real.sq_sqrt (sqDist_nonneg _ _)
  have p0 := euclidDist_nonneg (x i) (x j)
  have q0 := euclidDist_nonneg (x i') (x j)
  unfold sqDist at s1 s2 hp hq
  generalize euclidDist (x i) (x j) = p at *
  generalize euclidDist (x i') (x j) = q at *
  rcases le_total p q with h | h
  · nlinarith
  · nlinarith

/-- **L1 (cone), Lean form.** `|Q| ≤ 8` (the paper's `6` is sharp, see header). -/
theorem cone_card_le {n : ℕ} (x : Fin n → Pt) (j : Fin n) : (coneSet x j).card ≤ 8 := by
  classical
  let c : Fin n → Bool × Bool × Bool := fun i =>
    coneClass ((x i).1 - (x j).1, (x i).2 - (x j).2)
  have hinj : Set.InjOn c (coneSet x j : Set (Fin n)) := by
    intro i hi i' hi' hc
    by_contra hne
    have hi1 := hi
    have hi1' := hi'
    simp only [coneSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi1 hi1'
    have hu : ((x i).1 - (x j).1, (x i).2 - (x j).2) ≠ 0 := by
      intro h0
      have := hi1.2.1
      simp only [euclidDist, sqDist] at this
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2] at this
      simp at this
    have hv : ((x i').1 - (x j).1, (x i').2 - (x j).2) ≠ 0 := by
      intro h0
      have := hi1'.2.1
      simp only [euclidDist, sqDist] at this
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2] at this
      simp at this
    have h1 := cone_same_class _ _ hu hv hc
    have h2 := cone_pair x j i i' (by simpa using hi) (by simpa using hi') hne
    have h3 : euclidDist (x i) (x j) * euclidDist (x i') (x j) =
        Real.sqrt (((((x i).1 - (x j).1) ^ 2 + ((x i).2 - (x j).2) ^ 2)) *
          (((x i').1 - (x j).1) ^ 2 + ((x i').2 - (x j).2) ^ 2)) := by
      rw [euclidDist, euclidDist, ← Real.sqrt_mul (sqDist_nonneg _ _)]
      rfl
    simp only at h1
    linarith
  calc (coneSet x j).card ≤ (Finset.univ : Finset (Bool × Bool × Bool)).card :=
        Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _) hinj
    _ = 8 := by decide

end

end BHHLean
