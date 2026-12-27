import BHHLean.Defs
import BHHLean.TourGeom
import BHHLean.NNTail

/-!
# Clark–Evans, definitions (C1 §1, §4 `Defs`)

* `nnSum x = ∑ᵢ dᵢ(x)`, the sum of nearest-neighbour distances (`dᵢ = minₘ≠ᵢ |xᵢ - xₘ|`);
  `0` for `n ≤ 1` (empty `iInf`), harmless since only limits `n → ∞` are used.
* `nn2To z y = d₂(z; y)`, the second smallest of the `k` distances `|z - yₘ|` (with multiplicity),
  written as `maxᵢ d(z; y_{-i})` (C1 §1).  `k ≤ 1` gives junk `0`; every use has `k ≥ 2`.
-/

open MeasureTheory

namespace BHHLean

noncomputable section

/-- `N(x) = ∑ᵢ min_{m ≠ i} |xᵢ - xₘ|` (C1 §1). -/
def nnSum {n : ℕ} (x : Fin n → Pt) : ℝ :=
  ∑ i : Fin n, ⨅ j : {j : Fin n // j ≠ i}, euclidDist (x i) (x j)

/-- `d₂(z; y) = maxᵢ d(z; y_{-i})` = second smallest distance from `z` to the `k` points `y`
(C1 §1; junk `0` unless `k ≥ 2`). -/
def nn2To {k : ℕ} (z : Pt) (y : Fin k → Pt) : ℝ :=
  ⨆ i : Fin k, ⨅ a : {a : Fin k // a ≠ i}, euclidDist z (y a)

lemma nnSum_nonneg {n : ℕ} (x : Fin n → Pt) : 0 ≤ nnSum x :=
  Finset.sum_nonneg fun _ _ => Real.iInf_nonneg fun _ => euclidDist_nonneg _ _

/-- Bridge to the existing `nnDist` (C1 §4: via `succAbove`). -/
theorem nnSum_eq_sum_nnDist {m : ℕ} (x : Fin (m + 1) → Pt) :
    nnSum x = ∑ i, nnDist x i := by
  unfold nnSum nnDist nnDistTo
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.iInf_congr (finSuccAboveEquiv i).symm (fun a => by
    have := congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply a)
    simp only [finSuccAboveEquiv_apply] at this
    simp [← this])

/-- Bridge: `d₂(z; y) = maxᵢ nnDistTo z (y_{-i})`. -/
theorem nn2To_eq {m : ℕ} (z : Pt) (y : Fin (m + 1) → Pt) :
    nn2To z y = ⨆ i : Fin (m + 1), nnDistTo z (y ∘ i.succAbove) := by
  unfold nn2To nnDistTo
  refine iSup_congr fun i => ?_
  exact Equiv.iInf_congr (finSuccAboveEquiv i).symm (fun a => by
    have := congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply a)
    simp only [finSuccAboveEquiv_apply] at this
    simp [← this])

lemma nn2To_nonneg {k : ℕ} (z : Pt) (y : Fin k → Pt) : 0 ≤ nn2To z y :=
  Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => euclidDist_nonneg _ _

/-- `d ≤ d₂` (needs `k ≥ 2`; for `k = 1`, `d₂ = 0`). -/
theorem nnDistTo_le_nn2To {k : ℕ} (hk : 2 ≤ k) (z : Pt) (y : Fin k → Pt) :
    nnDistTo z y ≤ nn2To z y := by
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin k, i0 = ⟨0, by omega⟩ := ⟨_, rfl⟩
  have hne : Nonempty {a : Fin k // a ≠ i0} :=
    ⟨⟨⟨1, by omega⟩, by simp [hi0, Fin.ext_iff]⟩⟩
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove i0)
  exact le_ciInf fun a => nnDistTo_le z y a.1

/-- Measurability of `nnSum` (finite sums of finite infima of continuous functions). -/
theorem measurable_nnSum (n : ℕ) : Measurable (fun x : Fin n → Pt => nnSum x) := by
  unfold nnSum
  refine Finset.measurable_sum _ fun i _ => Measurable.iInf fun j => ?_
  exact measurable_edge i j.1

/-- Measurability of `(z, y) ↦ d₂(z; y)`. -/
theorem measurable_nn2To (k : ℕ) : Measurable (fun p : Pt × (Fin k → Pt) => nn2To p.1 p.2) := by
  unfold nn2To
  refine Measurable.iSup fun i => Measurable.iInf fun a => ?_
  unfold euclidDist sqDist
  fun_prop

/-- Trivial bound `N ≤ n √2` on the unit square (C1 §4 `Defs`). -/
theorem nnSum_le_of_mem {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    nnSum x ≤ n * Real.sqrt 2 := by
  unfold nnSum
  calc ∑ i : Fin n, ⨅ j : {j : Fin n // j ≠ i}, euclidDist (x i) (x j)
      ≤ ∑ _i : Fin n, Real.sqrt 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hne : Nonempty {j : Fin n // j ≠ i}
        · obtain ⟨j⟩ := hne
          exact (ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩ j).trans
            (euclidDist_le_sqrt_two (hx _) (hx _))
        · rw [not_nonempty_iff] at hne
          simp
    _ = n * Real.sqrt 2 := by simp

end

end BHHLean
