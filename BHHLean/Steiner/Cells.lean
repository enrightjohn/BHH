import BHHLean.Steiner.Defs
import BHHLean.CellSubadd

/-!
# Steiner, step 4: cell inequality S7 (G4 without the factor 2) (S1 §3 S7)

SKELETON S.  Same induction as `cells_induction` (non-empty cells in snake order, `s = snakeIdx`),
over `steinerOn`, the merge being S3 (`steinerOn_sumElim_le`) which has no factor `2`.
Invariant for `S0 ⊆ cells`, `b` its max-snake cell:
`S (x|_{c ∈ S0}) ≤ ∑_{j ∈ S0} S (x^j) + (s_b/m + |S0| √2/m)`.  Step: add the cell `a` with `s_a`
maximal; S3 with representatives `i₁` (cell `b`), `i₂` (cell `a`); cost
`|x i₁ - x i₂| ≤ (s_a - s_b)/m + √2/m` by the triangle inequality through the centres
(`cellCentre_dist_le`).  Snake geometry (`cellCentre`, `snakeIdx`, `insertCellEquiv`) is imported
unchanged from `CellSubadd`.  End: `s_b ≤ m²`, `|S0| ≤ m²` give `(1 + √2) m`.
-/

namespace BHHLean

namespace Steiner

noncomputable section

/-- The Steiner cell constant `1 + √2` (TSP: `cellSubaddConst = 2 (1 + √2)`). -/
def steinerCellConst : ℝ := 1 + Real.sqrt 2

lemma steinerCellConst_le_cellSubaddConst : steinerCellConst ≤ cellSubaddConst := by
  unfold steinerCellConst cellSubaddConst
  nlinarith [Real.sqrt_nonneg 2]

/-- Induction step of S7 (copy-modify of `cells_induction`, constants without `2 *`). -/
lemma steinerOn_cells_induction (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin m × Fin m)
    (x : Fin n → Pt) (hx : ∀ i, euclidDist (x i) (cellCentre m (c i)) ≤ Real.sqrt 2 / (2 * m))
    (s : Fin m × Fin m → ℕ)
    (hs : ∀ j j', euclidDist (cellCentre m j) (cellCentre m j') ≤ |(s j : ℝ) - s j'| / m)
    (S : Finset (Fin m × Fin m)) :
    (∀ j ∈ S, ∃ i, c i = j) → ∀ b ∈ S, (∀ j ∈ S, s j ≤ s b) →
      steinerOn (fun i : {i // c i ∈ S} => x i) ≤
        ∑ j ∈ S, steinerOn (fun i : {i // c i = j} => x i) +
          ((s b : ℝ) / m + S.card * Real.sqrt 2 / m) := by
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
    have hxa : steinerOn (fun i : {i // c i ∈ insert a S} => x i) =
        steinerOn (Sum.elim (fun i : {i // c i ∈ S} => x i)
          (fun i : {i // c i = a} => x i)) := by
      rw [← steinerOn_comp_equiv (insertCellEquiv c S a ha)]
      congr 1
      funext i; rcases i with i | i <;> rfl
    rw [hxa]
    have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have hE : IsEmpty {i // c i ∈ (∅ : Finset (Fin m × Fin m))} := ⟨fun i => by simpa using i.2⟩
      have h1 := steinerOn_comp_equiv (Equiv.emptySum {i // c i ∈ (∅ : Finset (Fin m × Fin m))} {i // c i = a})
        (fun i : {i // c i = a} => x i)
      have h2 : ((fun i : {i // c i = a} => x i) ∘ (Equiv.emptySum {i // c i ∈ (∅ : Finset (Fin m × Fin m))} {i // c i = a})) =
          Sum.elim (fun i : {i // c i ∈ (∅ : Finset (Fin m × Fin m))} => x i) (fun i : {i // c i = a} => x i) := by
        funext i; rcases i with i | i
        · exact isEmptyElim i
        · rfl
      rw [h2] at h1
      rw [h1]
      simp only [Finset.sum_empty, add_zero, Finset.card_empty, zero_add, Nat.cast_one, one_mul]
      have : 0 ≤ (s a : ℝ) / m + Real.sqrt 2 / m := by positivity
      linarith
    · obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S s hSne
      have ih' := ih (fun j hj => hne j (Finset.mem_insert_of_mem hj)) b hbS hbmax
      obtain ⟨i₁, hi₁⟩ := hne b (Finset.mem_insert_of_mem hbS)
      obtain ⟨i₂, hi₂⟩ := hne a (Finset.mem_insert_self _ _)
      have hmerge := steinerOn_sumElim_le (fun i : {i // c i ∈ S} => x i)
        (fun i : {i // c i = a} => x i) ⟨i₁, by rw [hi₁]; exact hbS⟩ ⟨i₂, hi₂⟩
      have hd : euclidDist (x i₁) (x i₂) ≤ (s a - s b : ℝ) / m + Real.sqrt 2 / m := by
        have t1 := hx i₁
        have t2 := hx i₂
        rw [hi₁] at t1
        rw [hi₂] at t2
        have t3 := hs b a
        have hba : (s b : ℝ) ≤ s a := by exact_mod_cast hmax b hbS
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at t3
        have h4 : euclidDist (cellCentre m a) (x i₂) ≤ Real.sqrt 2 / (2 * m) := by
          rw [euclidDist_comm]; exact t2
        have h5 : Real.sqrt 2 / (2 * m) + Real.sqrt 2 / (2 * m) = Real.sqrt 2 / m := by
          field_simp; ring
        linarith [euclidDist_triangle (x i₁) (cellCentre m b) (x i₂),
          euclidDist_triangle (cellCentre m b) (cellCentre m a) (x i₂)]
      push_cast
      have e3 : ((s a : ℝ) / m + (↑S.card + 1) * Real.sqrt 2 / m) =
          ((s b : ℝ) / m + S.card * Real.sqrt 2 / m) + ((s a - s b : ℝ) / m + Real.sqrt 2 / m) := by ring
      simp only [] at hmerge
      linarith

/-- **S7 (cell inequality).** `m ≥ 1`, ANY assignment `c : Fin n → Fin m × Fin m` with every `x i`
within `√2/(2m)` of the centre of `c i`:
`S x ≤ ∑ⱼ S (x restricted to {i | c i = j}) + (1 + √2) m`. -/
theorem steinerLen_cells_le (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin m × Fin m)
    (x : Fin n → Pt) (hx : ∀ i, euclidDist (x i) (cellCentre m (c i)) ≤ Real.sqrt 2 / (2 * m)) :
    steinerLen x ≤
      ∑ j : Fin m × Fin m, steinerOn (fun i : {i // c i = j} => x i) + steinerCellConst * m := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  set s : Fin m × Fin m → ℕ := fun j => snakeIdx m j.1 j.2 with hs_def
  have hs : ∀ j j', euclidDist (cellCentre m j) (cellCentre m j') ≤ |(s j : ℝ) - s j'| / m :=
    fun j j' => cellCentre_dist_le hm j j'
  have hnonneg : 0 ≤ ∑ j : Fin m × Fin m, steinerOn (fun i : {i // c i = j} => x i) :=
    Finset.sum_nonneg fun j _ => steinerOn_nonneg _
  have hconst : 0 ≤ steinerCellConst * m := by unfold steinerCellConst; positivity
  set T : Finset (Fin m × Fin m) := Finset.univ.filter (fun j => ∃ i, c i = j) with hT
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · have hn : n = 0 := by
      by_contra h
      have i : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
      have : c i ∈ T := by simp [hT]
      rw [hTe] at this; simp at this
    subst hn
    rw [steinerLen_fin_zero x]
    linarith
  · obtain ⟨b, hbT, hbmax⟩ := Finset.exists_max_image T s hTne
    have key := steinerOn_cells_induction m n hm c x hx s hs T
      (fun j hj => by simpa [hT] using hj) b hbT hbmax
    have hall : ∀ i, c i ∈ T := fun i => by simp [hT]
    have hL : steinerOn (fun i : {i // c i ∈ T} => x i) = steinerLen x :=
      steinerOn_comp_equiv (Equiv.subtypeUnivEquiv hall) x
    have hsum : ∑ j ∈ T, steinerOn (fun i : {i // c i = j} => x i) =
        ∑ j : Fin m × Fin m, steinerOn (fun i : {i // c i = j} => x i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have : IsEmpty {i // c i = j} := ⟨fun i => hj (by simp [hT]; exact ⟨i.1, i.2⟩)⟩
      exact steinerOn_isEmpty _
    rw [hL, hsum] at key
    have hsb : (s b : ℝ) ≤ m * m := by exact_mod_cast snakeIdx_le m b
    have hcard : (T.card : ℝ) ≤ m * m := by
      have := Finset.card_le_univ T
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : (s b : ℝ) / m ≤ m := by rw [div_le_iff₀ hm']; linarith
    have h2 : (T.card : ℝ) * Real.sqrt 2 / m ≤ Real.sqrt 2 * m := by
      rw [div_le_iff₀ hm']; nlinarith
    unfold steinerCellConst
    nlinarith

end

end Steiner

end BHHLean
