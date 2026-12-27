import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeom

/-!
# G4 and the strip bound S in dimension `d` (D1 §1.1, §1.2)

SKELETON.  `m^d` grid cells `j : Fin d → Fin m` of `[0,1]^d`, cell `j` has centre `(j + ½)/m`.  A point
is "in the closed cell `j`" if it is within `√d/(2m)` of the centre (this ball contains the closed
cell, so the hypothesis is implied by `x_i ∈ cell c(i)`).

* `exists_cell_index` (D1 §1.2 "Lean-friendlier variant"): a REAL index `ψ` of the cells with
  `0 ≤ ψ ≤ 2 m^(d-1)` and `|c_j - c_j'| ≤ |ψ j - ψ j'|` (last coordinate fastest,
  `w_d = 1/m`, `w_i = 1/m + (d-i)(m-1)/m + (m-1) ∑_{l>i} w_l`; verified exhaustively `d ≤ 4`, `m ≤ 5`).
  The snake index (`2(1+√d)`) is also admissible but not required.
* `cells_induction`: port of the 2D induction (abstract in the index `ψ`); here `ψ` is real, the
  merge costs are in distance units, so the bound is `2(ψ b + #S √d / m)`.
* **G4** `euclidTourLength_cells_le`: `L x ≤ ∑ⱼ L(x^j) + C'_d m^(d-1)` with
  `C'_d = 2(2+√d)` (DEVIATION from D1: the lexicographic-index constant; the snake gives
  `2(1+√d) ≤ 2(2+√d)`, so this statement holds for either route and nothing downstream depends on
  the size of the constant).
* **S** `euclidTourLength_unitCube_le`: `L ≤ c_S n^α` on the cube, `c_S = √d + 2^d (2+√d)`
  (D1 §1.1 with `C'_d = 2(2+√d)`; D1's `√d + 2^d(1+√d)` for the snake).
-/

open MeasureTheory Set

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-- Centre `((j_i + ½)/m)_i` of the grid cell `j`. -/
def cellCentre (d m : ℕ) (j : Fin d → Fin m) : Pt d := fun i => (((j i : ℕ) : ℝ) + 1 / 2) / m

/-- The cell-subadditivity constant `C'_d = 2 (2 + √d)` (D1 G4, lexicographic-index version). -/
def cellSubaddConst (d : ℕ) : ℝ := 2 * (2 + Real.sqrt d)

/-- The strip constant `c_S = √d + 2^d (2 + √d)` (`= √d + 2^(d-1) C'_d`). -/
def stripConst (d : ℕ) : ℝ := Real.sqrt d + 2 ^ d * (2 + Real.sqrt d)

lemma cellSubaddConst_nonneg (d : ℕ) : 0 ≤ cellSubaddConst d := by unfold cellSubaddConst; positivity

lemma stripConst_pos (d : ℕ) : 0 < stripConst d := by unfold stripConst; positivity

/-- Partial sums of the cell-index weights: `S 0 = 0`, `S (r+1) = M S r + 1/M + r (M-1)/M`. -/
def idxS (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => M * idxS M r + (1 / M + r * (M - 1) / M)

/-- Weight of the coordinate with `r` coordinates after it. -/
def idxW (M : ℝ) (r : ℕ) : ℝ := idxS M (r + 1) - idxS M r

lemma idxS_nonneg {M : ℝ} (hM : 1 ≤ M) (r : ℕ) : 0 ≤ idxS M r := by
  have hM0 : 0 < M := by linarith
  induction r with
  | zero => simp [idxS]
  | succ r ih =>
    simp only [idxS]
    have : 0 ≤ (r : ℝ) * (M - 1) / M := by
      apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hM0.le
    have : 0 ≤ 1 / M := by positivity
    have := mul_nonneg hM0.le ih
    linarith

lemma idxW_eq {M : ℝ} (hM : 1 ≤ M) (r : ℕ) :
    idxW M r = (M - 1) * idxS M r + (1 / M + r * (M - 1) / M) := by
  unfold idxW; simp only [idxS]; ring

lemma idxW_ge {M : ℝ} (hM : 1 ≤ M) (r : ℕ) : 1 / M ≤ idxW M r := by
  have hM0 : 0 < M := by linarith
  rw [idxW_eq hM]
  have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ M - 1) (idxS_nonneg hM r)
  have : 0 ≤ (r : ℝ) * (M - 1) / M :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hM0.le
  linarith

/-- Closed form of the total weight. -/
lemma idxS_closed {M : ℝ} (hM : 1 ≤ M) (t : ℕ) :
    (M - 1) * idxS M (t + 1) = 2 * M ^ t - (M - 1) * t / M - (M + 1) / M := by
  have hM0 : 0 < M := by linarith
  induction t with
  | zero => simp [idxS]; field_simp; ring
  | succ t ih =>
    have e : idxS M (t + 1 + 1) = M * idxS M (t + 1) + (1 / M + ((t + 1 : ℕ) : ℝ) * (M - 1) / M) := rfl
    rw [e]
    have : (M - 1) * (M * idxS M (t + 1) + (1 / M + ((t + 1 : ℕ) : ℝ) * (M - 1) / M)) =
        M * ((M - 1) * idxS M (t + 1)) + (M - 1) * (1 / M + ((t + 1 : ℕ) : ℝ) * (M - 1) / M) := by ring
    rw [this, ih]
    push_cast
    field_simp
    ring

lemma idxS_range {M : ℝ} (hM : 1 ≤ M) (t : ℕ) : (M - 1) * idxS M (t + 1) ≤ 2 * M ^ t := by
  have hM0 : 0 < M := by linarith
  rw [idxS_closed hM]
  have : 0 ≤ (M - 1) * t / M := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hM0.le
  have : 0 ≤ (M + 1) / M := by positivity
  linarith

/-- Weights on `Fin d`: coordinate `i` has `d - 1 - i` coordinates after it. -/
def idxWt (M : ℝ) (d : ℕ) (i : Fin d) : ℝ := idxW M (d - 1 - i)

lemma idxWt_zero (M : ℝ) (d : ℕ) : idxWt M (d + 1) 0 = idxW M d := by simp [idxWt]

lemma idxWt_succ (M : ℝ) (d : ℕ) (i : Fin d) : idxWt M (d + 1) i.succ = idxWt M d i := by
  unfold idxWt; congr 1; simp only [Fin.val_succ]; omega

lemma sum_idxWt {M : ℝ} (hM : 1 ≤ M) (d : ℕ) : ∑ i, idxWt M d i = idxS M d := by
  induction d with
  | zero => simp [idxS]
  | succ d ih =>
    rw [Fin.sum_univ_succ, idxWt_zero]
    simp only [idxWt_succ]
    rw [ih]; unfold idxW; ring

lemma idxWt_nonneg {M : ℝ} (hM : 1 ≤ M) (d : ℕ) (i : Fin d) : 0 ≤ idxWt M d i := by
  have := idxW_ge hM (d - 1 - i)
  have : 0 < 1 / M := by apply one_div_pos.2; linarith
  unfold idxWt; linarith

/-- Lipschitz property of the lexicographic index (in `ℓ¹`). -/
lemma idx_lip {m : ℕ} (hm : 0 < m) :
    ∀ (d : ℕ) (a b : Fin d → Fin m),
      (∑ i, |((a i : ℕ) : ℝ) - ((b i : ℕ) : ℝ)|) / m ≤
        |∑ i, idxWt (m : ℝ) d i * ((a i : ℕ) : ℝ) - ∑ i, idxWt (m : ℝ) d i * ((b i : ℕ) : ℝ)| := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  intro d
  induction d with
  | zero => intro a b; simp
  | succ d ih =>
    intro a b
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [idxWt_zero, idxWt_succ]
    set a' : Fin d → Fin m := fun i => a i.succ
    set b' : Fin d → Fin m := fun i => b i.succ
    have key := ih a' b'
    set T := ∑ i, idxWt (m : ℝ) d i * ((a' i : ℕ) : ℝ) - ∑ i, idxWt (m : ℝ) d i * ((b' i : ℕ) : ℝ)
      with hT
    have e : idxW (m : ℝ) d * ((a 0 : ℕ) : ℝ) + ∑ i : Fin d, idxWt (m : ℝ) d i * ((a i.succ : ℕ) : ℝ) -
        (idxW (m : ℝ) d * ((b 0 : ℕ) : ℝ) + ∑ i : Fin d, idxWt (m : ℝ) d i * ((b i.succ : ℕ) : ℝ)) =
        idxW (m : ℝ) d * (((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ)) + T := by
      rw [hT]; simp only [a', b']; ring
    rw [e]
    by_cases h0 : (a 0 : ℕ) = (b 0 : ℕ)
    · rw [h0]; simpa [a', b'] using key
    · -- top coordinate differs
      have hδ : 1 ≤ |((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ)| := by
        have : ((a 0 : ℕ) : ℝ) ≠ ((b 0 : ℕ) : ℝ) := by exact_mod_cast h0
        obtain ⟨z, hz⟩ : ∃ z : ℤ, ((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ) = z := ⟨(a 0 : ℕ) - (b 0 : ℕ), by push_cast; ring⟩
        rw [hz]
        have hz0 : z ≠ 0 := by rintro rfl; apply this; simpa [sub_eq_zero] using hz
        have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
        have h2 : (1 : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast this
        simpa using h2
      set δ := |((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ)| with hδdef
      have hbd : ∀ i : Fin d, |((a' i : ℕ) : ℝ) - ((b' i : ℕ) : ℝ)| ≤ (m : ℝ) - 1 := by
        intro i
        have h1 : ((a' i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (a' i).2
        have h2 : ((b' i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (b' i).2
        have h3 : (0 : ℝ) ≤ ((a' i : ℕ) : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ ((b' i : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      have hl1 : ∑ i : Fin d, |((a' i : ℕ) : ℝ) - ((b' i : ℕ) : ℝ)| ≤ d * ((m : ℝ) - 1) := by
        calc _ ≤ ∑ _i : Fin d, ((m : ℝ) - 1) := Finset.sum_le_sum fun i _ => hbd i
          _ = _ := by simp; ring
      have hT' : |T| ≤ ((m : ℝ) - 1) * idxS (m : ℝ) d := by
        have : T = ∑ i, idxWt (m : ℝ) d i * (((a' i : ℕ) : ℝ) - ((b' i : ℕ) : ℝ)) := by
          rw [hT, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]
        calc _ ≤ ∑ i, |idxWt (m : ℝ) d i * (((a' i : ℕ) : ℝ) - ((b' i : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, idxWt (m : ℝ) d i * ((m : ℝ) - 1) := by
              apply Finset.sum_le_sum; intro i _
              rw [abs_mul, abs_of_nonneg (idxWt_nonneg hM d i)]
              exact mul_le_mul_of_nonneg_left (hbd i) (idxWt_nonneg hM d i)
          _ = _ := by rw [← Finset.sum_mul, sum_idxWt hM]; ring
      have hW := idxW_ge hM d
      have hWe := idxW_eq hM d
      have hlow : idxW (m : ℝ) d * δ - |T| ≤
          |idxW (m : ℝ) d * (((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ)) + T| := by
        have := abs_sub_abs_le_abs_sub (idxW (m : ℝ) d * (((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ))) (-T)
        rw [abs_mul, abs_of_nonneg (by linarith [one_div_pos.2 hM0] : 0 ≤ idxW (m : ℝ) d), abs_neg,
          sub_neg_eq_add] at this
        exact this
      have hprod : (δ - 1) * (1 / (m : ℝ)) ≤ (δ - 1) * idxW (m : ℝ) d :=
        mul_le_mul_of_nonneg_left hW (by linarith)
      rw [div_le_iff₀ hM0]
      have hfin : (δ + d * ((m : ℝ) - 1)) / m ≤ idxW (m : ℝ) d * δ - |T| := by
        have : (δ + d * ((m : ℝ) - 1)) / m = δ * (1 / m) + d * (m - 1) / m := by ring
        have e2 : (δ - 1) * (1 / (m : ℝ)) = δ * (1 / m) - 1 / m := by ring
        nlinarith
      have h5 : (δ + ∑ i : Fin d, |((a' i : ℕ) : ℝ) - ((b' i : ℕ) : ℝ)|) / m ≤
          (δ + d * ((m : ℝ) - 1)) / m := by
        apply div_le_div_of_nonneg_right _ hM0.le; linarith
      have h6 : (δ + ∑ i : Fin d, |((a' i : ℕ) : ℝ) - ((b' i : ℕ) : ℝ)|) / m ≤
          |idxW (m : ℝ) d * (((a 0 : ℕ) : ℝ) - ((b 0 : ℕ) : ℝ)) + T| := by linarith
      rw [div_le_iff₀ hM0] at h6
      exact h6

lemma euclidDist_le_l1 {d : ℕ} (a b : Pt d) :
    euclidDist a b ≤ ∑ i, |a i - b i| := by
  unfold euclidDist sqDist
  apply Real.sqrt_le_iff.2
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  calc ∑ i, (a i - b i) ^ 2 = ∑ i, |a i - b i| ^ 2 := by simp [sq_abs]
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- **Cell index (D1 §1.2).** A real Lipschitz index of the `m^d` cells, with range `≤ 2 m^(d-1)`. -/
theorem exists_cell_index (hd : 1 ≤ d) (m : ℕ) (hm : 0 < m) :
    ∃ ψ : (Fin d → Fin m) → ℝ, (∀ j, 0 ≤ ψ j ∧ ψ j ≤ 2 * (m : ℝ) ^ (d - 1)) ∧
      ∀ j j', euclidDist (cellCentre d m j) (cellCentre d m j') ≤ |ψ j - ψ j'| := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  refine ⟨fun j => ∑ i, idxWt (m : ℝ) d i * ((j i : ℕ) : ℝ), fun j => ⟨?_, ?_⟩, fun j j' => ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (idxWt_nonneg hM d i) (Nat.cast_nonneg _)
  · obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    have h1 : ∀ i : Fin (t + 1), idxWt (m : ℝ) (t + 1) i * ((j i : ℕ) : ℝ) ≤
        idxWt (m : ℝ) (t + 1) i * ((m : ℝ) - 1) := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (idxWt_nonneg hM _ i)
      have : ((j i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (j i).2
      linarith
    calc _ ≤ ∑ i, idxWt (m : ℝ) (t + 1) i * ((m : ℝ) - 1) := Finset.sum_le_sum fun i _ => h1 i
      _ = (m - 1) * idxS (m : ℝ) (t + 1) := by rw [← Finset.sum_mul, sum_idxWt hM]; ring
      _ ≤ 2 * (m : ℝ) ^ (t + 1 - 1) := by simpa using idxS_range hM t
  · have h1 := idx_lip hm d (j) (j')
    refine le_trans ?_ h1
    refine le_trans (euclidDist_le_l1 _ _) (le_of_eq ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cellCentre
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hM0]

lemma euclidTourLengthOn_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (y : ι → Pt d) :
    euclidTourLengthOn y = 0 := by
  have := euclidTourLengthOn_comp_equiv (Equiv.equivOfIsEmpty ι (Fin 0)) (fun k : Fin 0 => (0 : Pt d))
  have h2 : (fun k : Fin 0 => (0 : Pt d)) ∘ (Equiv.equivOfIsEmpty ι (Fin 0)) = y := by
    funext i; exact isEmptyElim i
  rw [h2] at this
  rw [this, euclidTourLengthOn_fin, euclidTourLength_fin_zero]

/-- Insertion of a cell `a ∉ S`. -/
def insertCellEquiv {m n : ℕ} (c : Fin n → Fin d → Fin m) (S : Finset (Fin d → Fin m))
    (a : Fin d → Fin m) (ha : a ∉ S) :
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

/-- Port of the 2D `cells_induction`: merging the non-empty cells of `S` in the order of `s`
along `G3` costs `2 (s b + #S √d / m)`; `b` is a cell of `S` of maximal index. -/
lemma cells_induction (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin d → Fin m)
    (x : Fin n → Pt d)
    (hx : ∀ i, euclidDist (x i) (cellCentre d m (c i)) ≤ Real.sqrt d / (2 * m))
    (s : (Fin d → Fin m) → ℝ) (hs0 : ∀ j, 0 ≤ s j)
    (hs : ∀ j j', euclidDist (cellCentre d m j) (cellCentre d m j') ≤ |s j - s j'|)
    (S : Finset (Fin d → Fin m)) :
    (∀ j ∈ S, ∃ i, c i = j) → ∀ b ∈ S, (∀ j ∈ S, s j ≤ s b) →
      euclidTourLengthOn (fun i : {i // c i ∈ S} => x i) ≤
        ∑ j ∈ S, euclidTourLengthOn (fun i : {i // c i = j} => x i) +
          2 * (s b + S.card * Real.sqrt d / m) := by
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
    have hsqrt : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · -- single cell
      have hE : IsEmpty {i // c i ∈ (∅ : Finset (Fin d → Fin m))} := ⟨fun i => by simpa using i.2⟩
      have h1 := euclidTourLengthOn_comp_equiv
        (Equiv.emptySum {i // c i ∈ (∅ : Finset (Fin d → Fin m))} {i // c i = a})
        (fun i : {i // c i = a} => x i)
      have h2 : ((fun i : {i // c i = a} => x i) ∘
          (Equiv.emptySum {i // c i ∈ (∅ : Finset (Fin d → Fin m))} {i // c i = a})) =
          Sum.elim (fun i : {i // c i ∈ (∅ : Finset (Fin d → Fin m))} => x i)
            (fun i : {i // c i = a} => x i) := by
        funext i; rcases i with i | i
        · exact isEmptyElim i
        · rfl
      rw [h2] at h1
      rw [h1]
      have := hs0 a
      simp only [Finset.sum_empty, add_zero, Finset.card_empty, zero_add, Nat.cast_one, one_mul]
      have : 0 ≤ s a + Real.sqrt d / m := by positivity
      linarith
    · obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S s hSne
      have ih' := ih (fun j hj => hne j (Finset.mem_insert_of_mem hj)) b hbS hbmax
      obtain ⟨i₁, hi₁⟩ := hne b (Finset.mem_insert_of_mem hbS)
      obtain ⟨i₂, hi₂⟩ := hne a (Finset.mem_insert_self _ _)
      have hmerge := euclidTourLengthOn_sum_le (fun i : {i // c i ∈ S} => x i)
        (fun i : {i // c i = a} => x i) ⟨i₁, by rw [hi₁]; exact hbS⟩ ⟨i₂, hi₂⟩
      have hd : euclidDist (x i₁) (x i₂) ≤ (s a - s b) + Real.sqrt d / m := by
        have t1 := hx i₁
        have t2 := hx i₂
        rw [hi₁] at t1
        rw [hi₂] at t2
        have t3 := hs b a
        have hba : s b ≤ s a := hmax b hbS
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at t3
        have h4 : euclidDist (cellCentre d m a) (x i₂) ≤ Real.sqrt d / (2 * m) := by
          rw [euclidDist_comm]; exact t2
        have h5 : Real.sqrt d / (2 * m) + Real.sqrt d / (2 * m) = Real.sqrt d / m := by
          field_simp; ring
        linarith [euclidDist_triangle (x i₁) (cellCentre d m b) (x i₂),
          euclidDist_triangle (cellCentre d m b) (cellCentre d m a) (x i₂)]
      push_cast
      have : 2 * euclidDist (x i₁) (x i₂) ≤ 2 * ((s a - s b) + Real.sqrt d / m) := by linarith
      have e3 : (s a + (↑S.card + 1) * Real.sqrt d / m) =
          ((s b + S.card * Real.sqrt d / m) + ((s a - s b) + Real.sqrt d / m)) := by ring
      simp only [] at hmerge
      linarith

/-- **G4 (cell subadditivity, arbitrary assignment, dimension `d`).**  `d, m ≥ 1`, `n ≥ 0`,
`c : Fin n → (Fin d → Fin m)` ANY assignment, every `x i` within `√d/(2m)` of the centre of `c i`.
Then `L x ≤ ∑ⱼ L (x restricted to {i | c i = j}) + C'_d m^(d-1)`, `C'_d = cellSubaddConst d`. -/
theorem euclidTourLength_cells_le (hd : 1 ≤ d) (m n : ℕ) (hm : 0 < m)
    (c : Fin n → Fin d → Fin m) (x : Fin n → Pt d)
    (hx : ∀ i, euclidDist (x i) (cellCentre d m (c i)) ≤ Real.sqrt d / (2 * m)) :
    euclidTourLength x ≤
      ∑ j : Fin d → Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) +
        cellSubaddConst d * (m : ℝ) ^ (d - 1) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  obtain ⟨s, hs0, hs⟩ := exists_cell_index hd m hm
  have hnonneg : 0 ≤ ∑ j : Fin d → Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) :=
    Finset.sum_nonneg fun j _ => euclidTourLength_nonneg _
  have hmd : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
  have hconst : 0 ≤ cellSubaddConst d * (m : ℝ) ^ (d - 1) :=
    mul_nonneg (cellSubaddConst_nonneg d) hmd.le
  set T : Finset (Fin d → Fin m) := Finset.univ.filter (fun j => ∃ i, c i = j) with hT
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
    have key := cells_induction m n hm c x hx s (fun j => (hs0 j).1) hs T
      (fun j hj => by simpa [hT] using hj) b hbT hbmax
    have hall : ∀ i, c i ∈ T := fun i => by simp [hT]
    have hL : euclidTourLengthOn (fun i : {i // c i ∈ T} => x i) = euclidTourLength x := by
      have := euclidTourLengthOn_comp_equiv (Equiv.subtypeUnivEquiv hall) x
      rw [euclidTourLengthOn_fin] at this
      exact this
    have hsum : ∑ j ∈ T, euclidTourLengthOn (fun i : {i // c i = j} => x i) =
        ∑ j : Fin d → Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have : IsEmpty {i // c i = j} := ⟨fun i => hj (by simp [hT]; exact ⟨i.1, i.2⟩)⟩
      exact euclidTourLengthOn_isEmpty _
    rw [hL, hsum] at key
    have hsb : s b ≤ 2 * (m : ℝ) ^ (d - 1) := (hs0 b).2
    have hcard : (T.card : ℝ) ≤ (m : ℝ) ^ d := by
      have := Finset.card_le_univ T
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hmd' : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : (T.card : ℝ) * Real.sqrt d / m ≤ Real.sqrt d * (m : ℝ) ^ (d - 1) := by
      rw [div_le_iff₀ hm']
      have := mul_le_mul_of_nonneg_right hcard hsq
      rw [hmd'] at this
      nlinarith
    unfold cellSubaddConst
    nlinarith

/-! ### Strip / space-filling bound S (D1 §1.1) -/

/-- The cell of a point of the cube: `j_i = min ⌊x_i m⌋ (m-1)`. -/
def cellOf (m : ℕ) (hm : 0 < m) (x : Pt d) : Fin d → Fin m :=
  fun i => ⟨min ⌊x i * m⌋₊ (m - 1), by omega⟩

/-- A point of the cube is within `√d/(2m)` of the centre of its cell. -/
lemma cellOf_near_centre (m : ℕ) (hm : 0 < m) {x : Pt d} (hx : x ∈ unitCube d) :
    euclidDist x (cellCentre d m (cellOf m hm x)) ≤ Real.sqrt d / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcoord : ∀ i, |x i - cellCentre d m (cellOf m hm x) i| ≤ 1 / (2 * m) := by
    intro i
    obtain ⟨h0, h1⟩ := hx i (Set.mem_univ i)
    have hxm0 : 0 ≤ x i * m := by positivity
    have hxm1 : x i * m ≤ m := by nlinarith
    set j : ℕ := min ⌊x i * m⌋₊ (m - 1) with hj
    have hjv : ((cellOf m hm x i : Fin m) : ℕ) = j := rfl
    have hjl : (j : ℝ) ≤ x i * m :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hxm0)
    have hju : x i * m ≤ (j : ℝ) + 1 := by
      rcases min_choice ⌊x i * m⌋₊ (m - 1) with h | h
      · rw [hj, h]; exact (Nat.lt_floor_add_one _).le
      · rw [hj, h]
        have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
    unfold cellCentre
    simp only [hjv]
    have hu : x i - (((j : ℕ) : ℝ) + 1 / 2) / m = (2 * (x i * m - j) - 1) / (2 * m) := by
      field_simp
      ring
    rw [hu, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m),
      div_le_div_iff_of_pos_right (by positivity)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ Real.sqrt d * (1 / (2 * m)) :=
        euclidDist_le_sqrt_mul _ _ (by positivity) hcoord
    _ = _ := by ring

/-- A tuple of `k` points of mutual distance `≤ δ` has `L ≤ k δ`. -/
lemma euclidTourLength_le_card_mul {k : ℕ} (y : Fin k → Pt d) {δ : ℝ}
    (hy : ∀ i j, euclidDist (y i) (y j) ≤ δ) : euclidTourLength y ≤ k * δ := by
  refine le_trans (euclidTourLength_le_cycleLength y 1) ?_
  unfold cycleLength
  calc _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ => hy _ _
    _ = k * δ := by simp

/-- **S (strip bound, dimension `d`).**  Any `n` points of `[0,1]^d` (`d ≥ 2`) have
`L ≤ c_S n^((d-1)/d)`, `c_S = stripConst d` (D1 §1.1: `m = ⌈n^(1/d)⌉`, G4 with the floor-cell
assignment `cellOf`, each cell tuple has `L ≤ n_j √d/m`, `n/m ≤ n^α`, `m^(d-1) ≤ 2^(d-1) n^α`). -/
theorem euclidTourLength_unitCube_le (hd : 2 ≤ d) {n : ℕ} (x : Fin n → Pt d)
    (hx : ∀ i, x i ∈ unitCube d) :
    euclidTourLength x ≤ stripConst d * (n : ℝ) ^ alpha d := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [euclidTourLength_fin_zero, Nat.cast_zero, Real.zero_rpow (alpha_pos hd).ne', mul_zero]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / d) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hn1 (by positivity)
  have hrd : r ^ d = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [one_div_mul_cancel hdpos.ne', Real.rpow_one]
  have hna : (n : ℝ) ^ alpha d = r ^ (d - 1) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), alpha_def]
    congr 1
    rw [Nat.cast_sub hd1]; push_cast; field_simp
  set m : ℕ := ⌈r⌉₊ with hm
  have hmr : r ≤ m := Nat.le_ceil r
  have hmr2 : (m : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ r)
    linarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set c : Fin n → Fin d → Fin m := fun i => cellOf m hm0 (x i) with hc
  have hG := euclidTourLength_cells_le hd1 m n hm0 c x
    (fun i => cellOf_near_centre m hm0 (hx i))
  have hcell : ∀ j : Fin d → Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) ≤
      (Fintype.card {i // c i = j} : ℝ) * (Real.sqrt d / m) := by
    intro j
    unfold euclidTourLengthOn
    apply euclidTourLength_le_card_mul
    intro a b
    have h1 := cellOf_near_centre m hm0 (hx ((Fintype.equivFin {i // c i = j}).symm a).1)
    have h2 := cellOf_near_centre m hm0 (hx ((Fintype.equivFin {i // c i = j}).symm b).1)
    have ha := ((Fintype.equivFin {i // c i = j}).symm a).2
    have hb := ((Fintype.equivFin {i // c i = j}).symm b).2
    simp only [hc] at ha hb
    rw [ha] at h1
    rw [hb] at h2
    have h3 : (1:ℝ) = 1 := rfl
    have := euclidDist_triangle (x ((Fintype.equivFin {i // c i = j}).symm a).1) (cellCentre d m j)
      (x ((Fintype.equivFin {i // c i = j}).symm b).1)
    rw [euclidDist_comm (cellCentre d m j)] at this
    have h5 : Real.sqrt d / (2 * m) + Real.sqrt d / (2 * m) = Real.sqrt d / m := by
      field_simp; ring
    linarith
  have hcard : ∑ j : Fin d → Fin m, (Fintype.card {i // c i = j} : ℝ) = n := by
    have := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
    rw [Fintype.card_sigma, Fintype.card_fin] at this
    exact_mod_cast this
  have hsum : ∑ j : Fin d → Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) ≤
      n * (Real.sqrt d / m) := by
    calc _ ≤ ∑ j : Fin d → Fin m, (Fintype.card {i // c i = j} : ℝ) * (Real.sqrt d / m) :=
          Finset.sum_le_sum fun j _ => hcell j
      _ = _ := by rw [← Finset.sum_mul, hcard]
  have hA : (n : ℝ) * (Real.sqrt d / m) ≤ Real.sqrt d * r ^ (d - 1) := by
    have hrpos : 0 < r := by linarith
    have : (n : ℝ) = r * r ^ (d - 1) := by
      rw [← hrd, ← pow_succ']; congr 1; omega
    rw [this]
    calc r * r ^ (d - 1) * (Real.sqrt d / m) = Real.sqrt d * r ^ (d - 1) * (r / m) := by ring
      _ ≤ Real.sqrt d * r ^ (d - 1) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hm']; exact hmr
      _ = _ := by ring
  have hB : (m : ℝ) ^ (d - 1) ≤ 2 ^ (d - 1) * r ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hm'.le hmr2 _
  have hC := cellSubaddConst_nonneg d
  have h2d : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hna]
  have : cellSubaddConst d * (m : ℝ) ^ (d - 1) ≤ cellSubaddConst d * (2 ^ (d - 1) * r ^ (d - 1)) :=
    mul_le_mul_of_nonneg_left hB hC
  unfold stripConst
  unfold cellSubaddConst at this hG
  rw [h2d]
  nlinarith

end

end Dim

end BHHLean
