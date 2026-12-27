import BHHLean.Defs

/-!
# Minimum spanning tree weight and the double-tree 2-approximation (statements)

Fully proved (no `sorry`).

For `x : Fin n → X` in a pseudo-metric space, `mstWeight x` is the minimum, over spanning trees
`G` of the complete graph on `Fin n` (Mathlib `SimpleGraph.IsTree` on the vertex set `Fin n`), of
`treeWeight x G = ∑ e ∈ G.edgeFinset, dist (x u) (x v)` (edge `e = s(u, v)`).  A spanning tree
of the complete graph is exactly a tree on `Fin n`, so no extra `≤ ⊤` condition is needed; by
`SimpleGraph.Connected.exists_isTree_le` every connected graph contains one.  Coincident points
give weight-`0` edges; the tree is on indices, not on points.

* `mstWeight_le_tourLength` (T1): drop one edge of an optimal closed tour.
* `tourLength_le_two_mul_mstWeight` (T2): double the tree, walk the Euler tour, shortcut repeats
  (triangle inequality), i.e. Hamiltonian cycle of length `≤ 2 * treeWeight`.
* `euclidTourLength_le_two_mul_mstWeight` (T3): the same for `Pt = ℝ × ℝ` with `euclidDist`.

All of T1, T2 are also true (trivially) for `n < 2`; we assume `2 ≤ n` as in the usual statement.
`iInf` over the empty index type is `0` in `ℝ`, so `mstWeight` of `Fin 0` is `0`.
-/

open Classical

namespace BHHLean

noncomputable section

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Edge length `dist (x u) (x v)` of the unordered pair `s(u, v)`. -/
def edgeDist (x : Fin n → X) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => dist (x u) (x v), fun _ _ => dist_comm _ _⟩

/-- Total edge length of a graph on the index set `Fin n`. -/
def treeWeight (x : Fin n → X) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeDist x e

/-- Weight of a minimum spanning tree of the complete graph on the points `x 0, …, x (n-1)`. -/
def mstWeight (x : Fin n → X) : ℝ :=
  ⨅ T : {G : SimpleGraph (Fin n) // G.IsTree}, treeWeight x T.1

@[simp] lemma edgeDist_mk (x : Fin n → X) (u v : Fin n) : edgeDist x s(u, v) = dist (x u) (x v) :=
  rfl

lemma edgeDist_nonneg (x : Fin n → X) (e : Sym2 (Fin n)) : 0 ≤ edgeDist x e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

lemma treeWeight_nonneg (x : Fin n → X) (G : SimpleGraph (Fin n)) : 0 ≤ treeWeight x G := by
  refine Finset.sum_nonneg fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

/-- There is a spanning tree (`n ≥ 1`), by `Connected.exists_isTree_le` applied to `⊤`. -/
lemma exists_isTree (hn : 1 ≤ n) : ∃ G : SimpleGraph (Fin n), G.IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top (V := Fin n)).exists_isTree_le
  exact ⟨T, hT⟩

lemma mstWeight_le_treeWeight (x : Fin n → X) {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    mstWeight x ≤ treeWeight x G :=
  ciInf_le (⟨0, by rintro _ ⟨T, rfl⟩; exact treeWeight_nonneg x T.1⟩ :
    BddBelow (Set.range fun T : {G : SimpleGraph (Fin n) // G.IsTree} => treeWeight x T.1))
    ⟨G, hG⟩

/-- The minimum is attained (finitely many graphs on `Fin n`). -/
lemma exists_isTree_treeWeight_eq_mstWeight (hn : 1 ≤ n) (x : Fin n → X) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ treeWeight x G = mstWeight x := by
  obtain ⟨G, hG⟩ := exists_isTree hn
  have : Nonempty {G : SimpleGraph (Fin n) // G.IsTree} := ⟨⟨G, hG⟩⟩
  obtain ⟨T, hT⟩ := exists_eq_ciInf_of_finite
    (f := fun T : {G : SimpleGraph (Fin n) // G.IsTree} => treeWeight x T.1)
  exact ⟨T.1, T.2, hT⟩

lemma mstWeight_nonneg (x : Fin n → X) : 0 ≤ mstWeight x :=
  Real.iInf_nonneg fun T => treeWeight_nonneg x T.1

/-- The closed-tour graph of `σ`. -/
def cycleGraph (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => ∃ i, a = σ i ∧ b = σ (finRotate n i))

lemma cycleGraph_connected (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : (cycleGraph σ).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hreach : ∀ i : Fin (m+1), (cycleGraph σ).Reachable (σ 0) (σ i) := by
    intro i
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      have hne : (⟨k, by omega⟩ : Fin (m+1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hrot : finRotate (m+1) ⟨k, by omega⟩ = ⟨k+1, hi⟩ := by
        ext; rw [coe_finRotate_of_ne_last hne]
      rw [cycleGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ⟨⟨k, by omega⟩, rfl, by rw [hrot]⟩⟩
      intro h
      have := σ.injective h
      have := congrArg Fin.val this
      simp at this
  have : Nonempty (Fin (m+1)) := ⟨0⟩
  refine ⟨fun a b => ?_⟩
  have ha := hreach (σ.symm a)
  have hb := hreach (σ.symm b)
  simp only [Equiv.apply_symm_apply] at ha hb
  exact ha.symm.trans hb

lemma treeWeight_cycleGraph_le (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    treeWeight x (cycleGraph σ) ≤ cycleLength dist x σ := by
  unfold treeWeight cycleLength
  calc ∑ e ∈ (cycleGraph σ).edgeFinset, edgeDist x e
      ≤ ∑ e ∈ Finset.univ.image (fun i : Fin n => s(σ i, σ (finRotate n i))), edgeDist x e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet, cycleGraph, SimpleGraph.fromRel_adj] at he
            rcases he.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
            · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, Sym2.eq_swap⟩
        · intro e _ _; exact edgeDist_nonneg x e
    _ ≤ ∑ i : Fin n, edgeDist x s(σ i, σ (finRotate n i)) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => edgeDist_nonneg x _)
    _ = _ := by simp


/-- Path length of a list of indices. -/
def pl (x : Fin n → X) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => dist (x a) (x b) + pl x (b :: t)

lemma pl_insert (x : Fin n → X) (p v : Fin n) (K : List (Fin n)) (hK : K ≠ []) :
    ∀ A : List (Fin n), pl x (A ++ p :: v :: K) ≤ pl x (A ++ p :: K) + 2 * dist (x p) (x v) := by
  intro A
  induction A with
  | nil =>
    obtain ⟨q, K', rfl⟩ := List.exists_cons_of_ne_nil hK
    simp only [List.nil_append, pl]
    have h1 := dist_triangle (x v) (x p) (x q)
    have h2 := dist_comm (x v) (x p)
    linarith
  | cons a A ih =>
    cases A with
    | nil =>
      obtain ⟨q, K', rfl⟩ := List.exists_cons_of_ne_nil hK
      simp only [List.nil_append, List.cons_append, pl]
      have h1 := dist_triangle (x v) (x p) (x q)
      have h2 := dist_comm (x v) (x p)
      linarith
    | cons b A' =>
      simp only [List.cons_append, pl] at ih ⊢
      linarith

lemma pl_eq_sum (x : Fin n → X) (r : Fin n) :
    ∀ M : List (Fin n), pl x M = ∑ i ∈ Finset.range (M.length - 1),
      dist (x (M.getD i r)) (x (M.getD (i + 1) r))
  | [] => by simp [pl]
  | [a] => by simp [pl]
  | a :: b :: t => by
    have ih := pl_eq_sum x r (b :: t)
    simp only [pl, ih, List.length_cons, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.zero_add]
    rw [add_comm]

lemma exists_tour_list (x : Fin n → X) {H : SimpleGraph (Fin n)} (hH : H.Connected) (r : Fin n) :
    ∀ k, k + 1 ≤ n → ∃ t : List (Fin n), (r :: t).Nodup ∧ (r :: t).length = k + 1 ∧
      ∃ F : Finset (Sym2 (Fin n)), F ⊆ H.edgeFinset ∧ (∀ e ∈ F, ∀ u ∈ e, u ∈ r :: t) ∧
        pl x ((r :: t) ++ [r]) ≤ 2 * ∑ e ∈ F, edgeDist x e := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], by simp, by simp, ∅, by simp, by simp, ?_⟩
    simp [pl]
  | succ k ih =>
    intro hk
    obtain ⟨t, hnd, hlen, F, hF, hFmem, hcost⟩ := ih (by omega)
    set L := r :: t with hL
    -- some vertex outside `L`
    have hex : ∃ v0, v0 ∉ L := by
      by_contra hcon
      have hcon : ∀ u, u ∈ L := fun u => by_contra fun h => hcon ⟨u, h⟩
      have : L.toFinset = Finset.univ := Finset.eq_univ_of_forall fun u => List.mem_toFinset.2 (hcon u)
      have h2 := List.toFinset_card_of_nodup hnd
      rw [this, Finset.card_univ, Fintype.card_fin, hlen] at h2
      omega
    obtain ⟨v0, hv0⟩ := hex
    obtain ⟨w⟩ := hH.preconnected r v0
    obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {u | u ∈ L} (by simp [hL]) hv0
    set p := d.fst
    set v := d.snd
    have hadj : H.Adj p v := d.adj
    have hpL : p ∈ L := hd1
    have hvL : v ∉ L := hd2
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hpL
    have hperm : (A ++ p :: v :: B).Perm (v :: L) := by
      rw [hAB]
      exact ((List.Perm.swap v p B).append_left A).trans (List.perm_middle)
    have hmem : ∀ u, u ∈ A ++ p :: v :: B ↔ u = v ∨ u ∈ L := fun u => by
      rw [hperm.mem_iff]; simp
    have hnd' : (A ++ p :: v :: B).Nodup := hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hvL, hnd⟩)
    have hlen' : (A ++ p :: v :: B).length = k + 1 + 1 := by
      rw [hperm.length_eq]; simp [hlen]
    -- shape
    have hshape : ∃ t', A ++ p :: v :: B = r :: t' := by
      cases A with
      | nil =>
        have : r = p := (by simpa [hL] using hAB : r = p ∧ t = B).1
        exact ⟨v :: B, by simp [this]⟩
      | cons a A' =>
        have : r = a := (by simpa [hL] using hAB : r = a ∧ t = A' ++ p :: B).1
        exact ⟨A' ++ p :: v :: B, by simp [this]⟩
    obtain ⟨t', ht'⟩ := hshape
    have hcost' : pl x (A ++ p :: v :: B ++ [r]) ≤ pl x (L ++ [r]) + 2 * dist (x p) (x v) := by
      have := pl_insert x p v (B ++ [r]) (by simp) A
      have e : L ++ [r] = A ++ p :: (B ++ [r]) := by rw [hAB]; simp
      rw [e]
      simpa using this
    have hvF : s(p, v) ∉ F := fun h => hvL (hFmem _ h v (by simp))
    refine ⟨t', ?_, ?_, insert s(p, v) F, ?_, ?_, ?_⟩
    · rw [← ht']; exact hnd'
    · rw [← ht']; exact hlen'
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · rw [SimpleGraph.mem_edgeFinset]; exact hadj
      · exact hF he
    · intro e he u hu
      rw [← ht', hmem]
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hu with rfl | rfl
        · right; exact hpL
        · left; rfl
      · right; exact hFmem e he u hu
    · rw [Finset.sum_insert hvF, ← ht']
      simp only [edgeDist_mk]
      linarith

lemma exists_cycleLength_le_of_connected (hn : 1 ≤ n) (x : Fin n → X) {H : SimpleGraph (Fin n)}
    (hH : H.Connected) : ∃ σ : Equiv.Perm (Fin n), cycleLength dist x σ ≤ 2 * treeWeight x H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set r : Fin (m+1) := 0
  obtain ⟨t, hnd, hlen, F, hF, -, hcost⟩ := exists_tour_list x hH r m (le_refl _)
  set L := r :: t with hL
  have hget : ∀ i : Fin (m+1), L.getD i r = L[i.val]'(by rw [hlen]; exact i.2) := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact i.2)]
    rfl
  have hinj : Function.Injective (fun i : Fin (m+1) => L.getD i r) := by
    intro i j hij
    simp only [hget] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  let σ : Equiv.Perm (Fin (m+1)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ i, σ i = L.getD i r := fun i => rfl
  refine ⟨σ, ?_⟩
  have happ : ∀ j, j ≤ m + 1 → (L ++ [r]).getD j r = L.getD j r := by
    intro j hj
    rcases Nat.lt_or_ge j (m+1) with h | h
    · have : j < L.length := by rw [hlen]; exact h
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    · have : j = L.length := by rw [hlen]; omega
      subst this
      simp
  have h1 : cycleLength dist x σ = pl x (L ++ [r]) := by
    rw [pl_eq_sum x r, List.length_append, hlen]
    simp only [List.length_singleton, Nat.add_sub_cancel]
    rw [cycleLength, ← Fin.sum_univ_eq_sum_range
      (fun i => dist (x ((L ++ [r]).getD i r)) (x ((L ++ [r]).getD (i + 1) r)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hσ]
    rw [happ _ (by omega), happ _ (by omega)]
    have key : L.getD (finRotate (m+1) i).val r = L.getD (i.val + 1) r := by
      by_cases hi : i = Fin.last m
      · subst hi
        rw [finRotate_last]
        have h0 : L.getD 0 r = r := by simp [hL]
        have h1 : L.getD (m + 1) r = r := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen])]; rfl
        show L.getD 0 r = L.getD (m + 1) r
        rw [h0, h1]
      · rw [coe_finRotate_of_ne_last hi]
    rw [key]
  rw [h1]
  refine hcost.trans ?_
  have : ∑ e ∈ F, edgeDist x e ≤ treeWeight x H :=
    Finset.sum_le_sum_of_subset_of_nonneg hF (fun e _ _ => edgeDist_nonneg x e)
  linarith


/-- **T1.**  The MST is no longer than a shortest closed tour. -/
theorem mstWeight_le_tourLength (hn : 2 ≤ n) (x : Fin n → X) : mstWeight x ≤ tourLength x := by
  obtain ⟨σ, hσ⟩ := exists_optimal_tour (d := dist) x
  have hc := cycleGraph_connected (by omega) σ
  obtain ⟨T, hTH, hT⟩ := hc.exists_isTree_le
  have : treeWeight x T ≤ treeWeight x (cycleGraph σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hTH)
      (fun e _ _ => edgeDist_nonneg x e)
  calc mstWeight x ≤ treeWeight x T := mstWeight_le_treeWeight x hT
    _ ≤ _ := this
    _ ≤ cycleLength dist x σ := treeWeight_cycleGraph_le x σ
    _ = tourLength x := hσ

/-- Double-tree step: every spanning tree gives a closed tour of length `≤ 2 * treeWeight`. -/
theorem exists_cycleLength_le_two_mul_treeWeight (hn : 2 ≤ n) (x : Fin n → X)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    ∃ σ : Equiv.Perm (Fin n), cycleLength dist x σ ≤ 2 * treeWeight x G :=
  exists_cycleLength_le_of_connected (by omega) x hG.1

/-- **T2.**  Double tree plus shortcutting: `tourLength ≤ 2 * mstWeight` (metric TSP
2-approximation). -/
theorem tourLength_le_two_mul_mstWeight (hn : 2 ≤ n) (x : Fin n → X) :
    tourLength x ≤ 2 * mstWeight x := by
  obtain ⟨G, hG, hw⟩ := exists_isTree_treeWeight_eq_mstWeight (by omega) x
  obtain ⟨σ, hσ⟩ := exists_cycleLength_le_two_mul_treeWeight hn x hG
  exact (tourLengthWith_le_cycleLength (fun _ _ => dist_nonneg) x σ).trans (hw ▸ hσ)

/-- Sandwich form of T1 and T2. -/
theorem mstWeight_le_tourLength_le_two_mul (hn : 2 ≤ n) (x : Fin n → X) :
    mstWeight x ≤ tourLength x ∧ tourLength x ≤ 2 * mstWeight x :=
  ⟨mstWeight_le_tourLength hn x, tourLength_le_two_mul_mstWeight hn x⟩

/-- **T3.**  Euclidean plane (`Pt = ℝ × ℝ`, `euclidDist`): the MST is taken in
`EuclideanSpace ℝ (Fin 2)` via `toE`, where `dist (toE a) (toE b) = euclidDist a b`. -/
theorem euclidTourLength_le_two_mul_mstWeight (hn : 2 ≤ n) (x : Fin n → Pt) :
    mstWeight (fun i => toE (x i)) ≤ euclidTourLength x ∧
      euclidTourLength x ≤ 2 * mstWeight (fun i => toE (x i)) := by
  rw [euclidTourLength_eq_tourLength_toE]
  exact mstWeight_le_tourLength_le_two_mul hn _

end

end BHHLean
