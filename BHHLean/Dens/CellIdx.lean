import BHHLean.Dens.Defs
import BHHLean.Stratify
import BHHLean.CellSubadd

/-!
# D3(a) common definitions: clamped cell index, closed-last-cell partition, `inCell`

Fixes the grid convention ONCE (D3 review F1, F4).  The existing `cellSet` (`Dens/StratifyW`) is
`Ico × Ico` for all cells, so the lines `x = 1`, `y = 1` lie in no cell; the covering lemma needs a
partition of `S`.  Here

* `cellIdx m x = (min ⌊m x₁⌋₊ (m-1), min ⌊m x₂⌋₊ (m-1))` (clamped floor; needs `[NeZero m]`);
* `cellSetC m j = {x ∈ S | cellIdx m x = j}`: a partition of `S`, last cells closed;
* `inCell m j y`: `y` lies in the CLOSED square of side `1/m` around `cellCentre m j`
  (sup-norm form; implies the Euclidean bound `√2/(2m)` consumed by `euclidTourLength_cells_le`,
  and holds for `cellMap` images and for points of `cellSetC`).
-/

open MeasureTheory Set

namespace BHHLean

namespace Dens

noncomputable section

/-- Clamped-floor cell index. -/
def cellIdx (m : ℕ) [NeZero m] (x : Pt) : Fin m × Fin m :=
  (⟨min ⌊x.1 * m⌋₊ (m - 1), lt_of_le_of_lt (min_le_right _ _) (by have := NeZero.pos m; omega)⟩,
   ⟨min ⌊x.2 * m⌋₊ (m - 1), lt_of_le_of_lt (min_le_right _ _) (by have := NeZero.pos m; omega)⟩)

/-- The cell `j` as a subset of the unit square (a partition of `S`; last cells are closed). -/
def cellSetC (m : ℕ) [NeZero m] (j : Fin m × Fin m) : Set Pt :=
  {x | x ∈ unitSquare ∧ cellIdx m x = j}

/-- `y` lies in the closed square of side `1/m` centred at `cellCentre m j`. -/
def inCell (m : ℕ) (j : Fin m × Fin m) (y : Pt) : Prop :=
  |y.1 - (cellCentre m j).1| ≤ 1 / (2 * m) ∧ |y.2 - (cellCentre m j).2| ≤ 1 / (2 * m)

theorem measurable_cellIdx (m : ℕ) [NeZero m] : Measurable (cellIdx m) := by
  have h1 : Measurable (fun x : Pt => ⌊x.1 * m⌋₊) :=
    Nat.measurable_floor.comp (measurable_fst.mul_const _)
  have h2 : Measurable (fun x : Pt => ⌊x.2 * m⌋₊) :=
    Nat.measurable_floor.comp (measurable_snd.mul_const _)
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_from_nat (f := fun k : ℕ => (⟨min k (m - 1),
      lt_of_le_of_lt (min_le_right _ _) (by have := NeZero.pos m; omega)⟩ : Fin m))).comp h1
  · exact (measurable_from_nat (f := fun k : ℕ => (⟨min k (m - 1),
      lt_of_le_of_lt (min_le_right _ _) (by have := NeZero.pos m; omega)⟩ : Fin m))).comp h2

theorem measurableSet_cellSetC (m : ℕ) [NeZero m] (j : Fin m × Fin m) :
    MeasurableSet (cellSetC m j) :=
  (measurableSet_unitSquare).inter (measurable_cellIdx m (measurableSet_singleton j))

theorem iUnion_cellSetC (m : ℕ) [NeZero m] : (⋃ j, cellSetC m j) = unitSquare := by
  ext x
  simp only [mem_iUnion, cellSetC, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨cellIdx m x, h, rfl⟩⟩

theorem pairwise_disjoint_cellSetC (m : ℕ) [NeZero m] : Pairwise (Function.onFun Disjoint (cellSetC m)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hxi hxj => hij ?_
  exact hxi.2.symm.trans hxj.2

/-- Every point of the unit square lies in the closed square of its cell. -/
theorem inCell_cellIdx {m : ℕ} [NeZero m] {x : Pt} (hx : x ∈ unitSquare) :
    inCell m (cellIdx m x) x := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have aux : ∀ (t k : ℝ), k ≤ t * m → t * m ≤ k + 1 → |t - (k + 1 / 2) / m| ≤ 1 / (2 * m) := by
    intro t k h1 h2
    have e : t - (k + 1 / 2) / m = (t * m - k - 1 / 2) / m := by field_simp; ring
    have e2 : 1 / (2 * (m : ℝ)) = (1 / 2) / m := by field_simp
    rw [e, e2, abs_div, abs_of_pos hm, div_le_div_iff_of_pos_right hm, abs_le]
    constructor <;> linarith
  have key : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      |t - (((min ⌊t * m⌋₊ (m - 1) : ℕ) : ℝ) + 1 / 2) / m| ≤ 1 / (2 * m) := by
    intro t ht
    have ht0 := ht.1
    have ht1 := ht.2
    have htm0 : 0 ≤ t * m := by positivity
    have htm1 : t * m ≤ m := by nlinarith
    have hmm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have := NeZero.pos m
      rw [Nat.cast_sub (by omega)]; simp
    rcases le_or_gt ⌊t * m⌋₊ (m - 1) with h | h
    · rw [min_eq_left h]
      exact aux t _ (Nat.floor_le htm0) (Nat.lt_floor_add_one (t * m)).le
    · rw [min_eq_right h.le, hmm]
      refine aux t _ ?_ (by linarith)
      have h' : m ≤ ⌊t * m⌋₊ := by have := NeZero.pos m; omega
      have h'' : (m : ℝ) ≤ ⌊t * m⌋₊ := by exact_mod_cast h'
      have := Nat.floor_le htm0
      linarith
  exact ⟨by simpa [cellIdx, cellCentre] using key x.1 ⟨hx.1.1, hx.1.2⟩,
    by simpa [cellIdx, cellCentre] using key x.2 ⟨hx.2.1, hx.2.2⟩⟩

/-- `inCell` gives the Euclidean bound consumed by `euclidTourLength_cells_le`. -/
theorem euclidDist_le_of_inCell {m : ℕ} (hm : 0 < m) {j : Fin m × Fin m} {y : Pt}
    (h : inCell m j y) : euclidDist y (cellCentre m j) ≤ Real.sqrt 2 / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold euclidDist
  have hr : Real.sqrt 2 / (2 * m) = Real.sqrt (2 * (1 / (2 * (m : ℝ))) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    field_simp
  rw [hr]
  apply Real.sqrt_le_sqrt
  unfold sqDist
  have a := sq_le_sq' (abs_le.1 h.1).1 (abs_le.1 h.1).2
  have b := sq_le_sq' (abs_le.1 h.2).1 (abs_le.1 h.2).2
  nlinarith

/-- `cellMap` images lie in the closed square of their cell. -/
theorem inCell_cellMap {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) {z : Pt} (hz : z ∈ unitSquare) :
    inCell m j (cellMap m (j, z)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have aux : ∀ (k z : ℝ), z ∈ Icc (0 : ℝ) 1 →
      |(k + z) / m - (k + 1 / 2) / m| ≤ 1 / (2 * m) := by
    intro k z hz
    have e : (k + z) / m - (k + 1 / 2) / m = (z - 1 / 2) / m := by field_simp; ring
    have e2 : 1 / (2 * (m : ℝ)) = (1 / 2) / m := by field_simp
    rw [e, e2, abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm', abs_le]
    constructor <;> linarith [hz.1, hz.2]
  exact ⟨by simpa [cellMap, cellCentre] using aux _ _ ⟨hz.1.1, hz.1.2⟩,
    by simpa [cellMap, cellCentre] using aux _ _ ⟨hz.2.1, hz.2.2⟩⟩

/-- Points of `cellSetC m j` lie in the closed square of cell `j`. -/
theorem inCell_of_mem_cellSetC {m : ℕ} [NeZero m] {j : Fin m × Fin m} {x : Pt}
    (hx : x ∈ cellSetC m j) : inCell m j x := by
  have := inCell_cellIdx (m := m) hx.1
  rwa [hx.2] at this

end

end Dens

end BHHLean
