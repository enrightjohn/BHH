import BHHLean.RandMST.Defs

/-!
# Random Euclidean MST, merge and insertion (R1 §2.1, `L-merge`)

SKELETON.  `F_A`, `F_B` minimisers; `F_A ∪ F_B ∪ {s(i,k)}` is connected on `A ⊔ B`, weight
`M(A) + M(B) + |A_i - B_k|`.  Taking `B = {z}` (a singleton has `M = 0`) and `k` the nearest point
gives the lower half of the deletion lemma: `M(x) ≤ M(x_{-j}) + d_j` (no factor `2`, unlike tours).
-/

namespace BHHLean

noncomputable section

/-- **L-merge (R1 §2.1).** `M(A ⊔ B) ≤ M(A) + M(B) + |A_i - B_k|` for any `i`, `k`. -/
theorem mstOn_sum_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : ι₁ → Pt) (B : ι₂ → Pt)
    (i : ι₁) (k : ι₂) :
    mstOn (Sum.elim A B) ≤ mstOn A + mstOn B + euclidDist (A i) (B k) := by
  classical
  obtain ⟨FA, hFA, hwA⟩ := exists_isConnEdges_eq_mstOn A
  obtain ⟨FB, hFB, hwB⟩ := exists_isConnEdges_eq_mstOn B
  set F : Finset (Sym2 (ι₁ ⊕ ι₂)) :=
    (FA.image (Sym2.map Sum.inl) ∪ FB.image (Sym2.map Sum.inr)) ∪ {s(Sum.inl i, Sum.inr k)} with hF
  have hconn : IsConnEdges F := by
    have hA : ∀ a b : ι₁, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι₁ ⊕ ι₂)))).Reachable
        (Sum.inl a) (Sum.inl b) := by
      intro a b
      let φ : SimpleGraph.fromEdgeSet (FA : Set (Sym2 ι₁)) →g
          SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι₁ ⊕ ι₂))) :=
        ⟨Sum.inl, fun {u v} h => by
          simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h ⊢
          refine ⟨?_, by simpa using h.2⟩
          simp only [hF, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
          exact Or.inl (Or.inl ⟨_, h.1, rfl⟩)⟩
      exact (hFA a b).map φ
    have hB : ∀ a b : ι₂, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι₁ ⊕ ι₂)))).Reachable
        (Sum.inr a) (Sum.inr b) := by
      intro a b
      let φ : SimpleGraph.fromEdgeSet (FB : Set (Sym2 ι₂)) →g
          SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι₁ ⊕ ι₂))) :=
        ⟨Sum.inr, fun {u v} h => by
          simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h ⊢
          refine ⟨?_, by simpa using h.2⟩
          simp only [hF, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
          exact Or.inl (Or.inr ⟨_, h.1, rfl⟩)⟩
      exact (hFB a b).map φ
    have hlink : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι₁ ⊕ ι₂)))).Reachable
        (Sum.inl i) (Sum.inr k) := by
      apply SimpleGraph.Adj.reachable
      simp [hF]
    have hAB : ∀ a : ι₁, ∀ b : ι₂, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι₁ ⊕ ι₂)))).Reachable
        (Sum.inl a) (Sum.inr b) := fun a b => ((hA a i).trans hlink).trans (hB k b)
    intro u v
    rcases u with a | a <;> rcases v with b | b
    · exact hA a b
    · exact hAB a b
    · exact (hAB b a).symm
    · exact hB a b
  refine (mstOn_le_connWeight _ hconn).trans ?_
  unfold connWeight
  have hu : ∀ (s t : Finset (Sym2 (ι₁ ⊕ ι₂))),
      ∑ e ∈ s ∪ t, edgeLen (Sum.elim A B) e ≤
        ∑ e ∈ s, edgeLen (Sum.elim A B) e + ∑ e ∈ t, edgeLen (Sum.elim A B) e := by
    intro s t
    have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := edgeLen (Sum.elim A B))
    have h0 : 0 ≤ ∑ e ∈ s ∩ t, edgeLen (Sum.elim A B) e :=
      Finset.sum_nonneg fun e _ => edgeLen_nonneg _ e
    linarith
  have hA' : ∑ e ∈ FA.image (Sym2.map Sum.inl), edgeLen (Sum.elim A B) e = connWeight A FA := by
    rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective Sum.inl_injective h)]
    unfold connWeight
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => simp
  have hB' : ∑ e ∈ FB.image (Sym2.map Sum.inr), edgeLen (Sum.elim A B) e = connWeight B FB := by
    rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective Sum.inr_injective h)]
    unfold connWeight
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => simp
  calc ∑ e ∈ F, edgeLen (Sum.elim A B) e
      ≤ (∑ e ∈ FA.image (Sym2.map Sum.inl), edgeLen (Sum.elim A B) e
          + ∑ e ∈ FB.image (Sym2.map Sum.inr), edgeLen (Sum.elim A B) e)
        + ∑ e ∈ ({s(Sum.inl i, Sum.inr k)} : Finset _), edgeLen (Sum.elim A B) e :=
        (hu _ _).trans (by gcongr; exact hu _ _)
    _ ≤ _ := by
        rw [hA', hB', hwA, hwB, Finset.sum_singleton]; simp

/-- **Insertion (lower half of L-del).** Adding the point `x j` to `x_{-j}` raises the MST by at
most `d_j` (the plain nearest-neighbour distance).  True for all `m` (`m = 0`: both sides `0`). -/
theorem mstE_le_add_nnDist {m : ℕ} (x : Fin (m + 1) → Pt) (j : Fin (m + 1)) :
    mstE x ≤ mstE (x ∘ j.succAbove) + nnDist x j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mstE_of_le_one (by omega) x, mstE_of_le_one (by omega)]
    have : nnDist x j = 0 := by
      unfold nnDist nnDistTo; exact Real.iInf_of_isEmpty _
    rw [this]; simp
  · have : NeZero m := ⟨by omega⟩
    obtain ⟨i, hi⟩ := exists_nnDistTo_eq (x j) (x ∘ j.succAbove)
    let e : Fin m ⊕ PUnit.{1} ≃ Fin (m + 1) :=
      (Equiv.optionEquivSumPUnit (Fin m)).symm.trans (finSuccEquiv' j).symm
    have hxe : x ∘ e = Sum.elim (x ∘ j.succAbove) (fun _ : PUnit.{1} => x j) := by
      funext s
      rcases s with a | a <;> simp [e, Equiv.optionEquivSumPUnit]
    have h1 := mstOn_sum_le (x ∘ j.succAbove) (fun _ : PUnit.{1} => x j) i PUnit.unit
    rw [← hxe, mstOn_comp_equiv e x, mstOn_of_subsingleton (fun _ : PUnit.{1} => x j), add_zero] at h1
    rw [← mstOn_eq_mstE, ← mstOn_eq_mstE]
    unfold nnDist
    rw [hi]
    simpa [euclidDist_comm] using h1

end

end BHHLean
