import BHHLean.Defs
import BHHLean.TourGeom

/-!
# G4: cell subadditivity for an ARBITRARY assignment into closed cells (M4 §1, §2.1)

SKELETON v2.  `m × m` grid on `[0,1]²`, cell `j = (j₁, j₂)` has centre `((j₁+½)/m, (j₂+½)/m)`.
A point is "in the closed cell `j`" if it is within `√2/(2m)` of the centre (this disc contains the
closed cell, so the hypothesis is implied by `x_i ∈ closed cell c(i)` and the statement is at least
as strong as M4's).  No floor clipping and no null-set argument is needed.

Proof (M4 §2.1): order the non-empty cells along the boustrophedon, merge by G3, telescope the
centre distances: `Σ_k |x^{(k)} - x^{(k+1)}| ≤ (1+√2) m`, constant `2(1+√2)`.
-/

namespace BHHLean

noncomputable section

/-- Centre `((j₁ + ½)/m, (j₂ + ½)/m)` of the grid cell `j`. -/
def cellCentre (m : ℕ) (j : Fin m × Fin m) : Pt :=
  (((j.1 : ℕ) + 1 / 2 : ℝ) / m, ((j.2 : ℕ) + 1 / 2 : ℝ) / m)

/-- The cell-subadditivity constant `C' = 2 (1 + √2)` of M4 G4. -/
def cellSubaddConst : ℝ := 2 * (1 + Real.sqrt 2)

def snakeCol (m a u : ℕ) : ℕ := if Even a then u else m - 1 - u
def snakeIdx (m a u : ℕ) : ℕ := a * m + snakeCol m a u

lemma snakeIdx_lt {m a u : ℕ} (ha : a < m) (hu : u < m) : snakeIdx m a u < m * m := by
  unfold snakeIdx snakeCol
  have : (if Even a then u else m - 1 - u) ≤ m - 1 := by split_ifs <;> omega
  have h2 : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right _ ha
  have : a * m + (m - 1) < (a+1) * m := by rw [add_mul]; omega
  omega

lemma snake_lip_le {m a a' u u' : ℕ} (haa : a ≤ a') (ha' : a' < m) (hu : u < m) (hu' : u' < m) :
    |(a:ℤ) - a'| + |(u:ℤ) - u'| ≤ |(snakeIdx m a u : ℤ) - snakeIdx m a' u'| := by
  unfold snakeIdx snakeCol
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haa
  have h1 : |(a:ℤ) - ((a + d : ℕ) : ℤ)| = d := by
    rw [abs_sub_comm]; push_cast; simp
  rw [h1]
  have hmul : (a + d) * m = a * m + d * m := add_mul _ _ _
  rw [hmul]
  generalize a * m = P
  have hpar : Even (a + d) ↔ (Even a ↔ Even d) := by
    rw [Nat.even_add]
  rcases Nat.lt_or_ge d 2 with hd | hd
  · have hQ : d * m = 0 ∨ d * m = m := by
      interval_cases d <;> simp
    rcases hQ with hQ | hQ
    · have : d = 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact h
        · exfalso; have : 0 < d * m := Nat.mul_pos h (by omega); omega
      subst this
      simp only [add_zero, zero_mul, Nat.cast_zero]
      by_cases hp : Even a <;> simp only [hp, ite_true, ite_false] <;>
      rcases abs_cases ((u:ℤ) - u') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rw [le_abs] <;> omega
    · have : d = 1 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; simp at hQ; omega
        · omega
      subst this
      clear hQ
      have hq : Even (a + 1) ↔ ¬ Even a := by rw [Nat.even_add_one]
      by_cases hp : Even a <;> simp only [one_mul, hq, hp, ite_true, ite_false, not_true, not_false_eq_true] <;>
      rcases abs_cases ((u:ℤ) - u') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rw [le_abs] <;> omega
  · have hQ : d + 2 * (m - 1) ≤ d * m := by
      have h2 := Nat.mul_le_mul_right (m - 1) hd
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h2 ⊢
      nlinarith
    generalize d * m = Q at *
    by_cases hp : Even a <;> by_cases hq : Even (a + d) <;> simp only [hp, hq, ite_true, ite_false] <;>
    rcases abs_cases ((u:ℤ) - u') with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> rw [le_abs] <;> omega

lemma cellCentre_dist_le {m : ℕ} (hm : 0 < m) (j j' : Fin m × Fin m) :
    euclidDist (cellCentre m j) (cellCentre m j') ≤
      |(snakeIdx m j.1 j.2 : ℝ) - snakeIdx m j'.1 j'.2| / m := by
  have key : ∀ j j' : Fin m × Fin m, (j.1 : ℕ) ≤ j'.1 → euclidDist (cellCentre m j) (cellCentre m j') ≤
      |(snakeIdx m j.1 j.2 : ℝ) - snakeIdx m j'.1 j'.2| / m := by
    intro j j' h
    have h1 := snake_lip_le (m := m) h j'.1.2 j.2.2 j'.2.2
    have h2 : |((j.1 : ℕ) : ℝ) - (j'.1 : ℕ)| + |((j.2 : ℕ) : ℝ) - (j'.2 : ℕ)| ≤
        |(snakeIdx m j.1 j.2 : ℝ) - snakeIdx m j'.1 j'.2| := by exact_mod_cast h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    unfold euclidDist sqDist cellCentre
    simp only
    have e1 : (((j.1 : ℕ) : ℝ) + 1 / 2) / m - (((j'.1 : ℕ) : ℝ) + 1 / 2) / m
        = (((j.1 : ℕ) : ℝ) - (j'.1 : ℕ)) / m := by ring
    have e2 : (((j.2 : ℕ) : ℝ) + 1 / 2) / m - (((j'.2 : ℕ) : ℝ) + 1 / 2) / m
        = (((j.2 : ℕ) : ℝ) - (j'.2 : ℕ)) / m := by ring
    rw [e1, e2]
    set X := (((j.1 : ℕ) : ℝ) - (j'.1 : ℕ)) / m
    set Y := (((j.2 : ℕ) : ℝ) - (j'.2 : ℕ)) / m
    have hXY : |X| + |Y| ≤ |(snakeIdx m j.1 j.2 : ℝ) - snakeIdx m j'.1 j'.2| / m := by
      simp only [X, Y, abs_div, abs_of_pos hm', ← add_div]
      exact div_le_div_of_nonneg_right h2 hm'.le
    refine le_trans ?_ hXY
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg X, abs_nonneg Y, sq_abs X, sq_abs Y]
  rcases le_total (j.1 : ℕ) (j'.1 : ℕ) with h | h
  · exact key j j' h
  · rw [euclidDist_comm, abs_sub_comm]; exact key j' j h

lemma snakeIdx_le (m : ℕ) (j : Fin m × Fin m) : snakeIdx m j.1 j.2 ≤ m * m :=
  (snakeIdx_lt j.1.2 j.2.2).le

lemma euclidTourLengthOn_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (y : ι → Pt) :
    euclidTourLengthOn y = 0 := by
  have := euclidTourLengthOn_comp_equiv (Equiv.equivOfIsEmpty ι (Fin 0)) (fun k : Fin 0 => ((0:ℝ),(0:ℝ)))
  have h2 : (fun k : Fin 0 => ((0:ℝ),(0:ℝ))) ∘ (Equiv.equivOfIsEmpty ι (Fin 0)) = y := by
    funext i; exact isEmptyElim i
  rw [h2] at this
  rw [this, euclidTourLengthOn_fin, euclidTourLength_fin_zero]

/-- Insertion of a cell `a ∉ S`. -/
def insertCellEquiv {m n : ℕ} (c : Fin n → Fin m × Fin m) (S : Finset (Fin m × Fin m))
    (a : Fin m × Fin m) (ha : a ∉ S) :
    {i // c i ∈ S} ⊕ {i // c i = a} ≃ {i // c i ∈ insert a S} where
  toFun := Sum.elim (fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
    (fun i => ⟨i.1, by rw [i.2]; exact Finset.mem_insert_self _ _⟩)
  invFun := fun i => if h : c i.1 = a then Sum.inr ⟨i.1, h⟩ else
    Sum.inl ⟨i.1, by have := i.2; rw [Finset.mem_insert] at this; tauto⟩
  left_inv := by
    rintro (i | i)
    · have : c i.1 ≠ a := fun h => ha (h ▸ i.2)
      simp [this]
    · simp [i.2]
  right_inv := by
    rintro ⟨i, hi⟩
    by_cases h : c i = a <;> simp [h]

lemma cells_induction (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin m × Fin m)
    (x : Fin n → Pt) (hx : ∀ i, euclidDist (x i) (cellCentre m (c i)) ≤ Real.sqrt 2 / (2 * m))
    (s : Fin m × Fin m → ℕ)
    (hs : ∀ j j', euclidDist (cellCentre m j) (cellCentre m j') ≤ |(s j : ℝ) - s j'| / m)
    (S : Finset (Fin m × Fin m)) :
    (∀ j ∈ S, ∃ i, c i = j) → ∀ b ∈ S, (∀ j ∈ S, s j ≤ s b) →
      euclidTourLengthOn (fun i : {i // c i ∈ S} => x i) ≤
        ∑ j ∈ S, euclidTourLengthOn (fun i : {i // c i = j} => x i) +
          2 * ((s b : ℝ) / m + S.card * Real.sqrt 2 / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  induction S using Finset.induction_on_max_value s with
  | empty => intro _ b hb; simp at hb
  | insert a S ha hmax ih =>
    intro hne b' hb' hmax'
    have hsb' : s b' = s a := by
      refine le_antisymm ?_ (hmax' a (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.mp hb' with h | h
      · rw [h]
      · exact hmax b' h
    rw [hsb', Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hxa : euclidTourLengthOn (fun i : {i // c i ∈ insert a S} => x i) =
        euclidTourLengthOn (Sum.elim (fun i : {i // c i ∈ S} => x i)
          (fun i : {i // c i = a} => x i)) := by
      rw [← euclidTourLengthOn_comp_equiv (insertCellEquiv c S a ha)]
      congr 1
      funext i; rcases i with i | i <;> rfl
    rw [hxa]
    have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · -- single cell
      have hE : IsEmpty {i // c i ∈ (∅ : Finset (Fin m × Fin m))} := ⟨fun i => by simpa using i.2⟩
      have h1 := euclidTourLengthOn_comp_equiv (Equiv.emptySum {i // c i ∈ (∅ : Finset (Fin m × Fin m))} {i // c i = a})
        (fun i : {i // c i = a} => x i)
      have h2 : ((fun i : {i // c i = a} => x i) ∘ (Equiv.emptySum {i // c i ∈ (∅ : Finset (Fin m × Fin m))} {i // c i = a})) =
          Sum.elim (fun i : {i // c i ∈ (∅ : Finset (Fin m × Fin m))} => x i) (fun i : {i // c i = a} => x i) := by
        funext i; rcases i with i | i
        · exact isEmptyElim i
        · rfl
      rw [h2] at h1
      rw [h1]
      have : (0:ℝ) ≤ (s b' : ℝ) := Nat.cast_nonneg _
      simp only [Finset.sum_empty, add_zero, Finset.card_empty, zero_add, Nat.cast_one, one_mul]
      have : 0 ≤ (s a : ℝ) / m + Real.sqrt 2 / m := by positivity
      linarith
    · obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S s hSne
      have ih' := ih (fun j hj => hne j (Finset.mem_insert_of_mem hj)) b hbS hbmax
      obtain ⟨i₁, hi₁⟩ := hne b (Finset.mem_insert_of_mem hbS)
      obtain ⟨i₂, hi₂⟩ := hne a (Finset.mem_insert_self _ _)
      have hmerge := euclidTourLengthOn_sum_le (fun i : {i // c i ∈ S} => x i)
        (fun i : {i // c i = a} => x i) ⟨i₁, by rw [hi₁]; exact hbS⟩ ⟨i₂, hi₂⟩
      have hd : euclidDist (x i₁) (x i₂) ≤ (s a - s b : ℝ) / m + Real.sqrt 2 / m := by
        have t1 := hx i₁
        have t2 := hx i₂
        rw [hi₁] at t1
        rw [hi₂] at t2
        have t3 := hs b a
        have hba : (s b : ℝ) ≤ s a := by exact_mod_cast hmax b hbS
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at t3
        have := euclidDist_triangle (x i₁) (cellCentre m b) (x i₂)
        have := euclidDist_triangle (cellCentre m b) (cellCentre m a) (x i₂)
        have h4 : euclidDist (cellCentre m a) (x i₂) ≤ Real.sqrt 2 / (2 * m) := by
          rw [euclidDist_comm]; exact t2
        have h5 : Real.sqrt 2 / (2 * m) + Real.sqrt 2 / (2 * m) = Real.sqrt 2 / m := by
          field_simp; ring
        linarith [euclidDist_triangle (x i₁) (cellCentre m b) (x i₂),
          euclidDist_triangle (cellCentre m b) (cellCentre m a) (x i₂)]
      have hdiv : (s a - s b : ℝ) / m + Real.sqrt 2 / m = ((s a : ℝ) - s b + Real.sqrt 2) / m := by ring
      push_cast
      have : 2 * euclidDist (x i₁) (x i₂) ≤ 2 * ((s a - s b : ℝ) / m + Real.sqrt 2 / m) := by linarith
      have e3 : ((s a : ℝ) / m + (↑S.card + 1) * Real.sqrt 2 / m) =
          ((s b : ℝ) / m + S.card * Real.sqrt 2 / m) + ((s a - s b : ℝ) / m + Real.sqrt 2 / m) := by ring
      simp only [] at hmerge
      linarith

/-- **G4 (cell subadditivity, arbitrary assignment).** `m ≥ 1`, `n ≥ 0`, `c : Fin n → Fin m × Fin m`
ANY assignment, every `x i` within `√2/(2m)` of the centre of `c i`.  Then
`L x ≤ ∑ⱼ L (x restricted to {i | c i = j}) + 2(1+√2) m`. -/
theorem euclidTourLength_cells_le (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin m × Fin m)
    (x : Fin n → Pt) (hx : ∀ i, euclidDist (x i) (cellCentre m (c i)) ≤ Real.sqrt 2 / (2 * m)) :
    euclidTourLength x ≤
      ∑ j : Fin m × Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) +
        cellSubaddConst * m := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  set s : Fin m × Fin m → ℕ := fun j => snakeIdx m j.1 j.2 with hs_def
  have hs : ∀ j j', euclidDist (cellCentre m j) (cellCentre m j') ≤ |(s j : ℝ) - s j'| / m :=
    fun j j' => cellCentre_dist_le hm j j'
  have hnonneg : 0 ≤ ∑ j : Fin m × Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) :=
    Finset.sum_nonneg fun j _ => euclidTourLength_nonneg _
  have hconst : 0 ≤ cellSubaddConst * m := by unfold cellSubaddConst; positivity
  set T : Finset (Fin m × Fin m) := Finset.univ.filter (fun j => ∃ i, c i = j) with hT
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · have hn : n = 0 := by
      by_contra h
      have i : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
      have : c i ∈ T := by simp [hT]
      rw [hTe] at this; simp at this
    subst hn
    rw [euclidTourLength_fin_zero]
    linarith
  · obtain ⟨b, hbT, hbmax⟩ := Finset.exists_max_image T s hTne
    have key := cells_induction m n hm c x hx s hs T
      (fun j hj => by simpa [hT] using hj) b hbT hbmax
    have hall : ∀ i, c i ∈ T := fun i => by simp [hT]
    have hL : euclidTourLengthOn (fun i : {i // c i ∈ T} => x i) = euclidTourLength x := by
      have := euclidTourLengthOn_comp_equiv (Equiv.subtypeUnivEquiv hall) x
      rw [euclidTourLengthOn_fin] at this
      exact this
    have hsum : ∑ j ∈ T, euclidTourLengthOn (fun i : {i // c i = j} => x i) =
        ∑ j : Fin m × Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have : IsEmpty {i // c i = j} := ⟨fun i => hj (by simp [hT]; exact ⟨i.1, i.2⟩)⟩
      exact euclidTourLengthOn_isEmpty _
    rw [hL, hsum] at key
    have hsb : (s b : ℝ) ≤ m * m := by exact_mod_cast snakeIdx_le m b
    have hcard : (T.card : ℝ) ≤ m * m := by
      have := Finset.card_le_univ T
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : (s b : ℝ) / m ≤ m := by rw [div_le_iff₀ hm']; linarith
    have h2 : (T.card : ℝ) * Real.sqrt 2 / m ≤ Real.sqrt 2 * m := by
      rw [div_le_iff₀ hm']; nlinarith
    unfold cellSubaddConst
    nlinarith


end

end BHHLean
