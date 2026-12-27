import BHHLean.MST
import BHHLean.TourGeom

/-!
# Steiner, step 1: the MST weight on an arbitrary finite index set (S1 §2, §7 `Mst`)

SKELETON S.  `mstOn w` is the weight of a minimum spanning tree of the points `w i`, `i : ι`, with
`ι` any finite type (tree on the INDEX set; coincident points are allowed and give weight-`0` edges).
It is `mstWeight` applied to `toE ∘ w ∘ equivFin.symm` (S1 pitfall 1: `mstWeight` needs a
`PseudoMetricSpace`; `Pt` carries the sup metric, so it is always applied to `toE ∘ w`).

Doc labels: `mstOn_comp_equiv` = LR, `mstOn_le_graphLen` = LN, `mstOn_sumElim_le_star` = LM,
`mstOn_sumElim_le_merge` = LG; `mstOn_smul`/`mstOn_translate` = scaling of `T` (for S4).
-/

namespace BHHLean

namespace Steiner

noncomputable section

/-- `T(w)`: weight of a minimum spanning tree of the points `w i` (`i` in the finite type `ι`),
Euclidean metric (S1 §1). -/
def mstOn {ι : Type*} [Fintype ι] (w : ι → Pt) : ℝ :=
  mstWeight (fun k : Fin (Fintype.card ι) => toE (w ((Fintype.equivFin ι).symm k)))

open Classical in
/-- Total Euclidean length of the edges of a graph `H` on the index set `ι` (S1 LN). -/
def graphLen {ι : Type*} [Fintype ι] (w : ι → Pt) (H : SimpleGraph ι) : ℝ :=
  ∑ e ∈ H.edgeFinset,
    Sym2.lift ⟨fun u v => euclidDist (w u) (w v), fun _ _ => euclidDist_comm _ _⟩ e


/-! ### Auxiliary: minimum over connected edge sets (private; ideas of `RandMST/Defs`, `Link`) -/

section Aux

open Classical

private def sLen {ι : Type*} (w : ι → Pt) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun u v => euclidDist (w u) (w v), fun _ _ => euclidDist_comm _ _⟩

@[simp] private lemma sLen_mk {ι : Type*} (w : ι → Pt) (u v : ι) :
    sLen w s(u, v) = euclidDist (w u) (w v) := rfl

private lemma sLen_nonneg {ι : Type*} (w : ι → Pt) (e : Sym2 ι) : 0 ≤ sLen w e := by
  induction e using Sym2.ind with
  | _ u v => exact euclidDist_nonneg _ _

private def SConn {ι : Type*} (F : Finset (Sym2 ι)) : Prop :=
  (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).Preconnected

private def sW {ι : Type*} (w : ι → Pt) (F : Finset (Sym2 ι)) : ℝ := ∑ e ∈ F, sLen w e

private def sM {ι : Type*} [Fintype ι] (w : ι → Pt) : ℝ :=
  ⨅ F : {F : Finset (Sym2 ι) // SConn F}, sW w F.1

private lemma sW_nonneg {ι : Type*} (w : ι → Pt) (F : Finset (Sym2 ι)) : 0 ≤ sW w F :=
  Finset.sum_nonneg fun e _ => sLen_nonneg w e

private lemma sM_nonneg {ι : Type*} [Fintype ι] (w : ι → Pt) : 0 ≤ sM w :=
  Real.iInf_nonneg fun F => sW_nonneg w F.1

private lemma sM_le {ι : Type*} [Fintype ι] (w : ι → Pt) {F : Finset (Sym2 ι)} (hF : SConn F) :
    sM w ≤ sW w F :=
  ciInf_le (⟨0, by rintro _ ⟨G, rfl⟩; exact sW_nonneg w G.1⟩ :
    BddBelow (Set.range fun G : {F : Finset (Sym2 ι) // SConn F} => sW w G.1)) ⟨F, hF⟩

private lemma sM_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (w : ι → Pt) : sM w = 0 := by
  refine le_antisymm ?_ (sM_nonneg w)
  have := sM_le w (F := (∅ : Finset (Sym2 ι))) (fun u v => by rw [Subsingleton.elim u v])
  simpa [sW] using this

private lemma exists_sM {ι : Type*} [Fintype ι] (w : ι → Pt) :
    ∃ F : Finset (Sym2 ι), SConn F ∧ sW w F = sM w := by
  have hne : Nonempty {F : Finset (Sym2 ι) // SConn F} := ⟨⟨Finset.univ, fun u v => by
    by_cases h : u = v
    · rw [h]
    · exact SimpleGraph.Adj.reachable (by simp [h])⟩⟩
  obtain ⟨F, hF⟩ := exists_eq_ciInf_of_finite
    (f := fun G : {F : Finset (Sym2 ι) // SConn F} => sW w G.1)
  exact ⟨F.1, F.2, hF⟩

private lemma sM_fin {n : ℕ} (x : Fin n → Pt) : sM x = mstWeight (fun i => toE (x i)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : sM x = 0 := sM_subsingleton x
    have h2 : mstWeight (fun i => toE (x i)) = 0 := by
      unfold mstWeight
      have : IsEmpty {G : SimpleGraph (Fin 0) // G.IsTree} :=
        ⟨fun T => by
          have := T.2.1.nonempty
          exact (this.elim fun i => i.elim0)⟩
      exact Real.iInf_of_isEmpty _
    rw [h1, h2]
  · apply le_antisymm
    · obtain ⟨G, hG, hw⟩ := exists_isTree_treeWeight_eq_mstWeight (X := EuclideanSpace ℝ (Fin 2))
        hn (fun i => toE (x i))
      have hc : SConn G.edgeFinset := by
        unfold SConn
        have : SimpleGraph.fromEdgeSet ((G.edgeFinset : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
            = G := by simp
        rw [this]; exact hG.1.preconnected
      have := sM_le x hc
      have he : sW x G.edgeFinset = treeWeight (fun i => toE (x i)) G := by
        unfold sW treeWeight
        refine Finset.sum_congr rfl fun e _ => ?_
        induction e using Sym2.ind with
        | _ u v => simp [edgeDist_mk, euclidDist_eq_dist_toE]
      rw [← hw, ← he]; exact this
    · obtain ⟨F, hF, hw⟩ := exists_sM x
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hconn : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).Connected :=
        ⟨hF⟩
      obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
      have hsub : T.edgeFinset ⊆ F := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        have := SimpleGraph.edgeSet_mono hle he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at this
        exact_mod_cast this.1
      have h1 : treeWeight (fun i => toE (x i)) T ≤ sW x F := by
        unfold treeWeight sW
        calc ∑ e ∈ T.edgeFinset, edgeDist (fun i => toE (x i)) e
            = ∑ e ∈ T.edgeFinset, sLen x e := by
              refine Finset.sum_congr rfl fun e _ => ?_
              induction e using Sym2.ind with
              | _ u v => simp [edgeDist_mk, euclidDist_eq_dist_toE]
          _ ≤ ∑ e ∈ F, sLen x e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => sLen_nonneg x e
      rw [← hw]
      exact (mstWeight_le_treeWeight _ hT).trans h1

private lemma sM_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (w : κ → Pt) :
    sM (w ∘ e) ≤ sM w := by
  obtain ⟨F, hF, hw⟩ := exists_sM w
  have hconn : SConn (F.image (Sym2.map e.symm)) := by
    intro u v
    obtain ⟨p⟩ := hF (e u) (e v)
    let φ : SimpleGraph.fromEdgeSet (F : Set (Sym2 κ)) →g
        SimpleGraph.fromEdgeSet ((F.image (Sym2.map e.symm) : Finset (Sym2 ι)) : Set (Sym2 ι)) :=
      ⟨e.symm, fun {a b} h => by
        simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image] at h ⊢
        refine ⟨⟨_, h.1, ?_⟩, fun hh => h.2 (e.symm.injective hh)⟩
        simp⟩
    have := (SimpleGraph.Reachable.map φ ⟨p⟩)
    have h2 : (φ (e u)) = u := by simp [φ]
    have h3 : (φ (e v)) = v := by simp [φ]
    rwa [h2, h3] at this
  refine (sM_le _ hconn).trans ?_
  unfold sW
  rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective e.symm.injective h)]
  rw [← hw]
  refine le_of_eq (Finset.sum_congr rfl fun f _ => ?_)
  induction f using Sym2.ind with
  | _ u v => simp

private lemma sM_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (w : κ → Pt) :
    sM (w ∘ e) = sM w := by
  refine le_antisymm (sM_comp_le e w) ?_
  have := sM_comp_le e.symm (w ∘ e)
  simpa [Function.comp_def] using this

private lemma mstOn_eq_sM {ι : Type*} [Fintype ι] (w : ι → Pt) : mstOn w = sM w := by
  unfold mstOn
  rw [← sM_fin, ← sM_comp (Fintype.equivFin ι).symm w]
  rfl

end Aux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]


section Aux2

open Classical

private lemma sW_union_le {ι : Type*} [DecidableEq (Sym2 ι)] (w : ι → Pt) (s t : Finset (Sym2 ι)) :
    sW w (s ∪ t) ≤ sW w s + sW w t := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := sLen w)
  have h0 : 0 ≤ ∑ e ∈ s ∩ t, sLen w e := Finset.sum_nonneg fun e _ => sLen_nonneg w e
  unfold sW
  linarith

private lemma sW_map_inl {ι κ : Type*} [DecidableEq (Sym2 (ι ⊕ κ))] (w : ι → Pt) (z : κ → Pt) (F : Finset (Sym2 ι)) :
    sW (Sum.elim w z) (F.image (Sym2.map Sum.inl)) = sW w F := by
  unfold sW
  rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective Sum.inl_injective h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => simp

private lemma sW_map_inr {ι κ : Type*} [DecidableEq (Sym2 (ι ⊕ κ))] (w : ι → Pt) (z : κ → Pt) (F : Finset (Sym2 κ)) :
    sW (Sum.elim w z) (F.image (Sym2.map Sum.inr)) = sW z F := by
  unfold sW
  rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective Sum.inr_injective h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => simp

private lemma reach_inl {ι κ : Type*} [DecidableEq (Sym2 (ι ⊕ κ))] {F : Finset (Sym2 (ι ⊕ κ))} {FA : Finset (Sym2 ι)}
    (hFA : SConn FA) (hsub : FA.image (Sym2.map Sum.inl) ⊆ F) (a b : ι) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ)))).Reachable (Sum.inl a) (Sum.inl b) := by
  let φ : SimpleGraph.fromEdgeSet (FA : Set (Sym2 ι)) →g
      SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ))) :=
    ⟨Sum.inl, fun {u v} h => by
      simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h ⊢
      refine ⟨?_, by simpa using h.2⟩
      exact hsub (Finset.mem_image.2 ⟨_, h.1, rfl⟩)⟩
  exact (hFA a b).map φ

private lemma reach_inr {ι κ : Type*} [DecidableEq (Sym2 (ι ⊕ κ))] {F : Finset (Sym2 (ι ⊕ κ))} {FB : Finset (Sym2 κ)}
    (hFB : SConn FB) (hsub : FB.image (Sym2.map Sum.inr) ⊆ F) (a b : κ) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ)))).Reachable (Sum.inr a) (Sum.inr b) := by
  let φ : SimpleGraph.fromEdgeSet (FB : Set (Sym2 κ)) →g
      SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ))) :=
    ⟨Sum.inr, fun {u v} h => by
      simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h ⊢
      refine ⟨?_, by simpa using h.2⟩
      exact hsub (Finset.mem_image.2 ⟨_, h.1, rfl⟩)⟩
  exact (hFB a b).map φ

end Aux2

/-- `T ≥ 0`. -/
theorem mstOn_nonneg (w : ι → Pt) : 0 ≤ mstOn w := mstWeight_nonneg _

/-- Agreement with `mstWeight` on `Fin n`-indexed families. -/
theorem mstOn_fin {n : ℕ} (w : Fin n → Pt) : mstOn w = mstWeight (fun i => toE (w i)) := by
  rw [mstOn_eq_sM, sM_fin]

/-- **LR (reindex).** `T (w ∘ e) = T w` for a bijection `e : ι ≃ κ`
(`SimpleGraph.Iso.isTree_iff`; edge sums reindexed). -/
theorem mstOn_comp_equiv (e : ι ≃ κ) (w : κ → Pt) : mstOn (w ∘ e) = mstOn w := by
  rw [mstOn_eq_sM, mstOn_eq_sM, sM_comp]

/-- `T = 0` for an empty index type (`iInf` over the empty type of trees is `0`). -/
theorem mstOn_isEmpty [IsEmpty ι] (w : ι → Pt) : mstOn w = 0 := by
  rw [mstOn_eq_sM]; exact sM_subsingleton w

/-- `T = 0` for at most one point (the unique tree on one vertex has no edge). -/
theorem mstOn_eq_zero_of_card_le_one (h : Fintype.card ι ≤ 1) (w : ι → Pt) : mstOn w = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h
  rw [mstOn_eq_sM]; exact sM_subsingleton w

/-- **LN (connected graphs).** For a connected graph `H` on `ι`, `T w ≤` total length of `H`
(a spanning tree `T' ≤ H` exists, `Connected.exists_isTree_le`, weights are `≥ 0`).  Only
connectivity is needed: no edge counting, no acyclicity. -/
theorem mstOn_le_graphLen (w : ι → Pt) {H : SimpleGraph ι} (hH : H.Connected) :
    mstOn w ≤ graphLen w H := by
  classical
  rw [mstOn_eq_sM]
  have hc : SConn H.edgeFinset := by
    unfold SConn
    have : SimpleGraph.fromEdgeSet ((H.edgeFinset : Finset (Sym2 ι)) : Set (Sym2 ι)) = H := by simp
    rw [this]; exact hH.preconnected
  refine (sM_le w hc).trans (le_of_eq ?_)
  unfold sW graphLen
  exact Finset.sum_congr rfl fun e _ => by
    induction e using Sym2.ind with
    | _ u v => rfl

/-- **LM (star gluing).** Attaching extra points `z k` by an edge to terminals `w (j k)`:
`T (w ⊔ z) ≤ T w + ∑ₖ |z k - w (j k)|`.  Special case `κ = Unit`: insertion of one point.
(`H = T0.map inl ∪ {s(inl (j k), inr k)}ₖ` is connected, then LN.) -/
theorem mstOn_sumElim_le_star (w : ι → Pt) (z : κ → Pt) (j : κ → ι) :
    mstOn (Sum.elim w z) ≤ mstOn w + ∑ k, euclidDist (z k) (w (j k)) := by
  classical
  rw [mstOn_eq_sM, mstOn_eq_sM]
  obtain ⟨FA, hFA, hwA⟩ := exists_sM w
  set S : Finset (Sym2 (ι ⊕ κ)) := Finset.univ.image (fun k => s(Sum.inl (j k), Sum.inr k)) with hS
  set F : Finset (Sym2 (ι ⊕ κ)) := FA.image (Sym2.map Sum.inl) ∪ S with hF
  have hsub : FA.image (Sym2.map Sum.inl) ⊆ F := Finset.subset_union_left
  have hk : ∀ k, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ)))).Reachable
      (Sum.inr k) (Sum.inl (j k)) := by
    intro k
    apply SimpleGraph.Adj.reachable
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, hF, hS, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨Or.inr ⟨k, ?_⟩, by simp⟩
    exact Sym2.eq_swap
  have hx : ∀ x : ι ⊕ κ, ∃ a, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ)))).Reachable
      x (Sum.inl a) := by
    intro x
    rcases x with a | k
    · exact ⟨a, SimpleGraph.Reachable.refl _⟩
    · exact ⟨j k, hk k⟩
  have hconn : SConn F := by
    intro u v
    obtain ⟨a, ha⟩ := hx u
    obtain ⟨b, hb⟩ := hx v
    exact ha.trans ((reach_inl hFA hsub a b).trans hb.symm)
  refine (sM_le _ hconn).trans ?_
  have h1 := sW_union_le (Sum.elim w z) (FA.image (Sym2.map Sum.inl)) S
  rw [sW_map_inl, hwA] at h1
  have h2 : sW (Sum.elim w z) S ≤ ∑ k, euclidDist (z k) (w (j k)) := by
    unfold sW
    refine (Finset.sum_image_le_of_nonneg (fun e _ => sLen_nonneg _ e)).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    simp [euclidDist_comm]
  rw [hF]
  linarith

/-- **LG (merge).** `T (w₁ ⊔ w₂) ≤ T w₁ + T w₂ + |w₁ a - w₂ b|` for any `a`, `b`
(no factor `2`, in contrast with TSP's G3). -/
theorem mstOn_sumElim_le_merge (w₁ : ι → Pt) (w₂ : κ → Pt) (a : ι) (b : κ) :
    mstOn (Sum.elim w₁ w₂) ≤ mstOn w₁ + mstOn w₂ + euclidDist (w₁ a) (w₂ b) := by
  classical
  rw [mstOn_eq_sM, mstOn_eq_sM, mstOn_eq_sM]
  obtain ⟨FA, hFA, hwA⟩ := exists_sM w₁
  obtain ⟨FB, hFB, hwB⟩ := exists_sM w₂
  set F : Finset (Sym2 (ι ⊕ κ)) :=
    (FA.image (Sym2.map Sum.inl) ∪ FB.image (Sym2.map Sum.inr)) ∪ {s(Sum.inl a, Sum.inr b)} with hF
  have hsA : FA.image (Sym2.map Sum.inl) ⊆ F := fun e he => by
    simp only [hF, Finset.mem_union]; exact Or.inl (Or.inl he)
  have hsB : FB.image (Sym2.map Sum.inr) ⊆ F := fun e he => by
    simp only [hF, Finset.mem_union]; exact Or.inl (Or.inr he)
  have hlink : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ)))).Reachable
      (Sum.inl a) (Sum.inr b) := by
    apply SimpleGraph.Adj.reachable
    simp [hF]
  have hAB : ∀ a' : ι, ∀ b' : κ, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (ι ⊕ κ)))).Reachable
      (Sum.inl a') (Sum.inr b') := fun a' b' =>
    ((reach_inl hFA hsA a' a).trans hlink).trans (reach_inr hFB hsB b b')
  have hconn : SConn F := by
    intro u v
    rcases u with x | x <;> rcases v with y | y
    · exact reach_inl hFA hsA x y
    · exact hAB x y
    · exact (hAB y x).symm
    · exact reach_inr hFB hsB x y
  refine (sM_le _ hconn).trans ?_
  have h1 := sW_union_le (Sum.elim w₁ w₂) (FA.image (Sym2.map Sum.inl) ∪ FB.image (Sym2.map Sum.inr))
    {s(Sum.inl a, Sum.inr b)}
  have h2 := sW_union_le (Sum.elim w₁ w₂) (FA.image (Sym2.map Sum.inl)) (FB.image (Sym2.map Sum.inr))
  rw [sW_map_inl, sW_map_inr, hwA, hwB] at h2
  have h3 : sW (Sum.elim w₁ w₂) {s(Sum.inl a, Sum.inr b)} = euclidDist (w₁ a) (w₂ b) := by
    simp [sW]
  rw [hF]
  linarith

/-- Scaling of `T`: `T (s • w) = s * T w` for `s ≥ 0` (edge lengths scale, trees are unchanged). -/
theorem mstOn_smul (s : ℝ) (hs : 0 ≤ s) (w : ι → Pt) :
    mstOn (fun i => s • w i) = s * mstOn w := by
  classical
  rw [mstOn_eq_sM, mstOn_eq_sM]
  have key : ∀ (t : ℝ), 0 ≤ t → ∀ (u : ι → Pt), sM (fun i => t • u i) ≤ t * sM u := by
    intro t ht u
    obtain ⟨F, hF, hw⟩ := exists_sM u
    refine (sM_le _ hF).trans ?_
    rw [← hw]
    unfold sW
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
    induction e using Sym2.ind with
    | _ x y => simp [euclidDist_smul t ht]
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have := key 0 le_rfl w
    have h2 := sM_nonneg (fun i => (0:ℝ) • w i)
    simp only [zero_mul] at this ⊢
    linarith
  · refine le_antisymm (key s hs w) ?_
    have h := key s⁻¹ (inv_nonneg.2 hs) (fun i => s • w i)
    have e : (fun i => s⁻¹ • s • w i) = w := by
      funext i; rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [e] at h
    have : s * sM w ≤ s * (s⁻¹ * sM (fun i => s • w i)) := by gcongr
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

/-- Translation invariance of `T`. -/
theorem mstOn_translate (v : Pt) (w : ι → Pt) : mstOn (fun i => w i + v) = mstOn w := by
  classical
  rw [mstOn_eq_sM, mstOn_eq_sM]
  have key : ∀ (v : Pt) (u : ι → Pt), sM (fun i => u i + v) ≤ sM u := by
    intro v u
    obtain ⟨F, hF, hw⟩ := exists_sM u
    refine (sM_le _ hF).trans ?_
    rw [← hw]
    unfold sW
    refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
    induction e using Sym2.ind with
    | _ x y => simp [euclidDist_add_right]
  refine le_antisymm (key v w) ?_
  have h := key (-v) (fun i => w i + v)
  simpa using h

/-- **T1 for `mstOn`.** `T w ≤ L w` (`L = euclidTourLengthOn`), at least two points
(`mstWeight_le_tourLength`). -/
theorem mstOn_le_euclidTourLengthOn (h : 2 ≤ Fintype.card ι) (w : ι → Pt) :
    mstOn w ≤ euclidTourLengthOn w := by
  have hn : 2 ≤ Fintype.card ι := h
  have e1 : euclidTourLengthOn w =
      euclidTourLength fun k : Fin (Fintype.card ι) => w ((Fintype.equivFin ι).symm k) := rfl
  rw [e1]
  exact (euclidTourLength_le_two_mul_mstWeight hn _).1

/-- **T3 for `mstOn`.** `L w ≤ 2 T w`, at least two points (`euclidTourLength_le_two_mul_mstWeight`). -/
theorem euclidTourLengthOn_le_two_mul_mstOn (h : 2 ≤ Fintype.card ι) (w : ι → Pt) :
    euclidTourLengthOn w ≤ 2 * mstOn w := by
  have e1 : euclidTourLengthOn w =
      euclidTourLength fun k : Fin (Fintype.card ι) => w ((Fintype.equivFin ι).symm k) := rfl
  rw [e1]
  exact (euclidTourLength_le_two_mul_mstWeight h _).2

end

end Steiner

end BHHLean
