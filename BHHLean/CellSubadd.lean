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

/-- **G4 (cell subadditivity, arbitrary assignment).** `m ≥ 1`, `n ≥ 0`, `c : Fin n → Fin m × Fin m`
ANY assignment, every `x i` within `√2/(2m)` of the centre of `c i`.  Then
`L x ≤ ∑ⱼ L (x restricted to {i | c i = j}) + 2(1+√2) m`. -/
theorem euclidTourLength_cells_le (m n : ℕ) (hm : 0 < m) (c : Fin n → Fin m × Fin m)
    (x : Fin n → Pt) (hx : ∀ i, euclidDist (x i) (cellCentre m (c i)) ≤ Real.sqrt 2 / (2 * m)) :
    euclidTourLength x ≤
      ∑ j : Fin m × Fin m, euclidTourLengthOn (fun i : {i // c i = j} => x i) +
        cellSubaddConst * m := by
  sorry

end

end BHHLean
