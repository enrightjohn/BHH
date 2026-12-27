import BHHLean.RandMST.Growth
import BHHLean.ClarkEvans.Expect
import BHHLean.ClarkEvans.Var

/-!
# Random Euclidean MST, `β ≥ 1/4` (R1 §2.7 "Better, optional")

SKELETON.  `MST ≥ N/2` with `N = ∑_i d_i` (`nnSum`): every vertex has an incident tree edge of
length `≥ d_i`, and each edge serves at most two vertices.  With the proved Clark–Evans limit
`E N_n/√n → 1/2` (`tendsto_expectation_nnSum`) this gives `β ≥ 1/4`; without it the ACL lower bound
is only `c₀/2 = 1/(4√(2π)) ≈ 0.0997`.  Optional chunk (+~80 lines); everything else is glue.
-/

open MeasureTheory Filter Topology

namespace BHHLean

noncomputable section

/-- **`N ≤ 2 MST`.**  Take a minimum connected edge set `T` (`exists_isConnEdges_eq_mstOn`); charge
each vertex to one incident edge of `T` (length `≥ d_i`); each edge is charged at most twice.
True for all `n` (`n ≤ 1`: `N = 0`). -/
theorem nnSum_le_two_mul_mstE {n : ℕ} (x : Fin n → Pt) : nnSum x ≤ 2 * mstE x := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : nnSum x = 0 := by
      interval_cases n
      · simp [nnSum]
      · have : IsEmpty {j : Fin 1 // j ≠ 0} := ⟨fun ⟨j, hj⟩ => hj (Subsingleton.elim _ _)⟩
        simp [nnSum]
    rw [h1]; linarith [mstE_nonneg x]
  obtain ⟨T, hT, hw⟩ := exists_isConnEdges_eq_mstOn x
  rw [← mstOn_eq_mstE, ← hw]
  -- each vertex has an incident non-loop edge of `T`
  have hex : ∀ i : Fin n, ∃ u : Fin n, u ≠ i ∧ s(i, u) ∈ T := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
    obtain ⟨p⟩ := hT i j
    cases p with
    | nil => exact absurd rfl hj
    | cons h _ =>
      rename_i w _
      rw [SimpleGraph.fromEdgeSet_adj] at h
      exact ⟨w, fun e => h.2 e.symm, by simpa using h.1⟩
  choose f hf1 hf2 using hex
  have hterm : ∀ i, (⨅ j : {j : Fin n // j ≠ i}, euclidDist (x i) (x j)) ≤ edgeLen x s(i, f i) := by
    intro i
    exact ciInf_le (⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩ :
      BddBelow (Set.range fun j : {j : Fin n // j ≠ i} => euclidDist (x i) (x j))) ⟨f i, hf1 i⟩
  have h1 : nnSum x ≤ ∑ i : Fin n, edgeLen x s(i, f i) := Finset.sum_le_sum fun i _ => hterm i
  have h2 : ∑ i : Fin n, edgeLen x s(i, f i) ≤ 2 * connWeight x T := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T)
      (g := fun i : Fin n => s(i, f i)) (fun i _ => hf2 i)]
    unfold connWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hfib : ∀ i ∈ Finset.univ.filter (fun i : Fin n => s(i, f i) = e), edgeLen x s(i, f i) = edgeLen x e := by
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun i : Fin n => s(i, f i) = e)).card : ℝ) ≤ 2 := by
      have hsub : Finset.univ.filter (fun i : Fin n => s(i, f i) = e) ⊆ (e : Sym2 (Fin n)).toFinset := by
        intro i hi
        rw [Sym2.mem_toFinset, ← (Finset.mem_filter.1 hi).2]
        simp
      have := Finset.card_le_card hsub
      rw [Sym2.card_toFinset] at this
      split_ifs at this <;> exact_mod_cast (by omega : _ ≤ 2)
    exact mul_le_mul_of_nonneg_right hc (edgeLen_nonneg x e)
  linarith

/-- `E N_n ≤ 2 a n`. -/
lemma integral_nnSum_le_two_mul_expectedMST (n : ℕ) :
    ∫ x, nnSum x ∂(unitSquarePi n) ≤ 2 * expectedMST n := by
  have := integral_mono ((memLp_nnSum n).integrable (by norm_num)) ((integrable_mstE n).const_mul 2)
    fun x => nnSum_le_two_mul_mstE x
  rwa [integral_const_mul] at this

/-- **`β ≥ 1/4`** for any limit of `a n/√n` (glue: `tendsto_expectation_nnSum`). -/
theorem quarter_le_of_tendsto {β : ℝ}
    (h : Tendsto (fun n : ℕ => expectedMST n / Real.sqrt n) atTop (𝓝 β)) : 1 / 4 ≤ β := by
  have h1 : Tendsto (fun n : ℕ => (∫ x, nnSum x ∂(unitSquarePi n)) / Real.sqrt n / 2)
      atTop (𝓝 (1 / 2 / 2)) := tendsto_expectation_nnSum.div_const 2
  have h2 := le_of_tendsto_of_tendsto h1 h (Eventually.of_forall fun n => by
    dsimp only
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith [integral_nnSum_le_two_mul_expectedMST n])
      (Real.sqrt_nonneg _))
  linarith

end

end BHHLean
