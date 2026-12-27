import BHHLean.Defs
import Mathlib

/-!
# Deterministic unit-square geometry (skeleton, DRAFT statements)

All bodies are `sorry`.  Tours are `euclidTourLength` (= prior art's `tourLength`).
Absolute constants are stated existentially (`∃ C`), as in the literature.
* `strip_bound`, `tourLength_unitSquare_le` (prior art, cited as prerequisite),
* removal / insertion lemmas (`Fin.succAbove` removes index `i`),
* scaling, translation, `nnDist` and the packing lemma,
* Steele-type grid subadditivity over `m²` cells.
-/

open Set Finset

namespace BHHLean

noncomputable section

/-! ## Prerequisite from prior art -/

/-- Prior art (`BHHBounds.Asymptotics.tourLength_unitSquare_le`), restated for `euclidTourLength`.
Any `n` points in `[0,1]²` admit a tour of length `≤ 4√n + 4`. -/
theorem euclidTourLength_unitSquare_le {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    euclidTourLength x ≤ 4 * Real.sqrt (n : ℝ) + 4 := by
  sorry

/-- Strip (boustrophedon) bound: tour `≤ √(2n) + C` for points in the unit square. -/
theorem strip_bound : ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → Pt), (∀ i, x i ∈ unitSquare) →
    euclidTourLength x ≤ Real.sqrt (2 * (n : ℝ)) + C := by
  sorry

/-! ## Insertion / removal -/

/-- Removing a point does not increase the optimal tour length (triangle inequality). -/
theorem euclidTourLength_removal_le {n : ℕ} (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) :
    euclidTourLength (x ∘ i.succAbove) ≤ euclidTourLength x := by
  sorry

/-- Inserting `x i` next to any other point `x j` costs at most `2 · dist (x i) (x j)`. -/
theorem euclidTourLength_insertion_le {n : ℕ} (x : Fin (n + 1) → Pt) (i j : Fin (n + 1))
    (hij : j ≠ i) :
    euclidTourLength x ≤ euclidTourLength (x ∘ i.succAbove) + 2 * euclidDist (x i) (x j) := by
  sorry

/-- Distance from `x i` to the nearest other point (`0` if there is no other point). -/
def nnDist {n : ℕ} (x : Fin n → Pt) (i : Fin n) : ℝ :=
  ⨅ j : {j : Fin n // j ≠ i}, euclidDist (x i) (x j.1)

lemma nnDist_nonneg {n : ℕ} (x : Fin n → Pt) (i : Fin n) : 0 ≤ nnDist x i := by
  sorry

/-- Nearest-neighbour insertion: `tour x ≤ tour (x minus i) + 2 · nnDist x i` (needs `n ≥ 2` points
so that a nearest other point exists). -/
theorem euclidTourLength_insertion_nn_le {n : ℕ} (x : Fin (n + 2) → Pt) (i : Fin (n + 2)) :
    euclidTourLength x ≤ euclidTourLength (x ∘ i.succAbove) + 2 * nnDist x i := by
  sorry

/-! ## Scaling and translation -/

/-- Scaling: `tour (s • x) = s * tour x` for `s ≥ 0`. -/
theorem euclidTourLength_smul {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x : Fin n → Pt) :
    euclidTourLength (fun i => s • x i) = s * euclidTourLength x := by
  sorry

/-- Translation invariance. -/
theorem euclidTourLength_translate {n : ℕ} (v : Pt) (x : Fin n → Pt) :
    euclidTourLength (fun i => x i + v) = euclidTourLength x := by
  sorry

/-! ## Packing lemma -/

/-- Packing: `∑ᵢ (nearest-other distance)² ≤ C` for points in the unit square (disjoint discs of
radius `nnDist/2` fit in the enlarged square). -/
theorem sum_nnDist_sq_le : ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → Pt), (∀ i, x i ∈ unitSquare) →
    ∑ i, nnDist x i ^ 2 ≤ C := by
  sorry

/-! ## Steele-type grid subadditivity -/

/-- Cell `(a, b)` (`0 ≤ a, b < m`) of the `m × m` grid containing `p ∈ [0,1]²`; the top/right
boundary is assigned to the last cell. -/
def cellOf (m : ℕ) (p : Pt) : ℕ × ℕ :=
  (min ⌊p.1 * m⌋₊ (m - 1), min ⌊p.2 * m⌋₊ (m - 1))

/-- Optimal tour through the sub-family of `x` indexed by the finset `T` (in increasing index
order; the order is irrelevant for the optimal tour). -/
def subTourLength {n : ℕ} (x : Fin n → Pt) (T : Finset (Fin n)) : ℝ :=
  euclidTourLength fun k : Fin T.card => x (T.orderEmbOfFin rfl k)

/-- Sum over the cells of the optimal tour through the points in each cell. -/
def cellTourSum {n : ℕ} (m : ℕ) (x : Fin n → Pt) : ℝ :=
  ∑ c ∈ range m ×ˢ range m, subTourLength x (univ.filter fun i => cellOf m (x i) = c)

/-- Steele subadditivity over a grid: `tour x ≤ Σ_cells tour(cell points) + C m`. -/
theorem tourLength_le_cellTourSum_add : ∃ C : ℝ, ∀ (m n : ℕ), 1 ≤ m → ∀ x : Fin n → Pt,
    (∀ i, x i ∈ unitSquare) → euclidTourLength x ≤ cellTourSum m x + C * m := by
  sorry

end

end BHHLean
