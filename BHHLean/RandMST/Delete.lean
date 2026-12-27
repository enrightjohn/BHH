import BHHLean.RandMST.Link
import BHHLean.RandMST.Cone

/-!
# Random Euclidean MST, degree lemma and two-sided deletion (R1 §2.2, §2.3; HARD file)

SKELETON.  `T` a minimum connected edge set, `N = {u ≠ j : s(j,u) ∈ T}`, `a_u = |x_u - x_j|`.
* **L-deg** (`deg_pair`): for `u ≠ u'` in `N` with `a_u ≤ a_u'`, the exchange
  `T' = T \ {s(j,u')} ∪ {s(u,u')}` stays connected, so minimality gives `a_u' ≤ |x_u - x_u'|`.
  Hence at most 8 neighbours at positive distance (`card_posNbrs_le_eight`, glue with `Cone`).
* **L-del** (`mstE_succAbove_le_add`): with `m_0` a nearest neighbour of `x_j` in `x_{-j}`,
  `F' = {e ∈ T : j ∉ e} ∪ {s(u, m_0) : u ∈ N \ {m_0}}` is connected on `ι \ {j}`, weight
  `≤ w(T) + |N \ {m_0}| d_j`; split on `d_j = 0` BEFORE counting (duplicates make `|N|` unbounded).
  Constant `K = 8` (paper: 6).  Plain nearest-neighbour distance, not Clark–Evans' second neighbour.
* Glue (proved): the two-sided bound and the incremental form on sequences.
-/

namespace BHHLean

noncomputable section

/-- Neighbours of `j` in the edge set `T` at positive distance. -/
def posNbrs {ι : Type*} [Fintype ι] (x : ι → Pt) (T : Finset (Sym2 ι)) (j : ι) : Finset ι :=
  open Classical in
  Finset.univ.filter fun u => u ≠ j ∧ s(j, u) ∈ T ∧ 0 < euclidDist (x u) (x j)


/-- Transfer of reachability along a map `π`: if every edge of the connected set `T` is sent to a
reachable pair in `G'`, then all pairs are. -/
lemma reach_transfer {ι κ : Type*} {T : Finset (Sym2 ι)} (hT : IsConnEdges T)
    {G' : SimpleGraph κ} (π : ι → κ)
    (h : ∀ a b, a ≠ b → s(a, b) ∈ T → G'.Reachable (π a) (π b)) (a b : ι) :
    G'.Reachable (π a) (π b) := by
  obtain ⟨p⟩ := hT a b
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact (h _ _ hadj.2 hadj.1).trans ih

lemma isConnEdges_of_adj {ι : Type*} {T T' : Finset (Sym2 ι)} (hT : IsConnEdges T)
    (h : ∀ a b, a ≠ b → s(a, b) ∈ T →
      (SimpleGraph.fromEdgeSet (T' : Set (Sym2 ι))).Reachable a b) : IsConnEdges T' :=
  fun u v => reach_transfer hT (G' := SimpleGraph.fromEdgeSet (T' : Set (Sym2 ι))) id h u v

lemma edgeLen_map {ι κ : Type*} (x : κ → Pt) (f : ι → κ) (e : Sym2 ι) :
    edgeLen x (Sym2.map f e) = edgeLen (x ∘ f) e := by
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.map_mk]

/-- **L-deg (R1 §2.2).** `T` a minimiser; `u ≠ u'` two neighbours of `j` with `a_u ≤ a_u'`:
`a_u' ≤ |x_u - x_u'|`.  (Loops and zero edges in `T` are harmless.) -/
theorem deg_pair {ι : Type*} [Fintype ι] (x : ι → Pt) {T : Finset (Sym2 ι)}
    (hT : IsConnEdges T) (hmin : connWeight x T = mstOn x) {j u u' : ι}
    (hu : u ≠ j) (hu' : u' ≠ j) (huT : s(j, u) ∈ T) (hu'T : s(j, u') ∈ T) (hne : u ≠ u')
    (hle : euclidDist (x u) (x j) ≤ euclidDist (x u') (x j)) :
    euclidDist (x u') (x j) ≤ euclidDist (x u) (x u') := by
  classical
  set T' : Finset (Sym2 ι) := insert s(u, u') (T.erase s(j, u')) with hT'
  have hconn : IsConnEdges T' := by
    refine isConnEdges_of_adj hT ?_
    intro a b hab hmem
    by_cases h : s(a, b) = s(j, u')
    · have h1 : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 ι))).Adj j u := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, hu.symm⟩
        have : s(j, u) ∈ T.erase s(j, u') := by
          refine Finset.mem_erase.2 ⟨?_, huT⟩
          intro h2
          have := (Sym2.congr_right.1 h2)
          exact hne this
        exact Finset.mem_insert_of_mem this
      have h2 : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 ι))).Adj u u' := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨by simp [hT'], hne⟩
      have hr := h1.reachable.trans h2.reachable
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact hr.symm
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by simp [hT', Finset.mem_erase, h, hmem], hab⟩
  have hle := mstOn_le_connWeight x hconn
  rw [← hmin] at hle
  have hsum : connWeight x T' ≤ connWeight x T - euclidDist (x j) (x u') + euclidDist (x u) (x u') := by
    have hE : connWeight x T = connWeight x (T.erase s(j, u')) + euclidDist (x j) (x u') := by
      unfold connWeight
      rw [← Finset.sum_erase_add T _ hu'T]; simp
    have hne0 : 0 ≤ euclidDist (x u) (x u') := euclidDist_nonneg _ _
    by_cases hm : s(u, u') ∈ T.erase s(j, u')
    · have : T' = T.erase s(j, u') := by simp [hT', Finset.insert_eq_of_mem hm]
      rw [this]; linarith
    · have : connWeight x T' = euclidDist (x u) (x u') + connWeight x (T.erase s(j, u')) := by
        unfold connWeight; rw [hT', Finset.sum_insert hm]; simp
      linarith
  rw [euclidDist_comm (x u') (x j)]
  linarith

/-- **L-deg, counting.** A minimiser has at most 8 neighbours at positive distance from `x j`
(`deg_pair` + `card_le_eight_of_pair` applied to `p u = x u - x j`). -/
theorem card_posNbrs_le_eight {ι : Type*} [Fintype ι] (x : ι → Pt) {T : Finset (Sym2 ι)}
    (hT : IsConnEdges T) (hmin : connWeight x T = mstOn x) (j : ι) :
    (posNbrs x T j).card ≤ 8 := by
  classical
  refine card_le_eight_of_pair (posNbrs x T j)
    (fun u => ((x u).1 - (x j).1, (x u).2 - (x j).2)) ?_ ?_
  · intro u hu hz
    simp only [posNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have h1 : (x u).1 = (x j).1 := by
      have := congrArg Prod.fst hz; simp at this; linarith
    have h2 : (x u).2 = (x j).2 := by
      have := congrArg Prod.snd hz; simp at this; linarith
    have : x u = x j := Prod.ext h1 h2
    have := hu.2.2
    rw [‹x u = x j›, euclidDist_self] at this
    exact lt_irrefl _ this
  · intro u hu u' hu' hne hle
    simp only [posNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    have h1 : euclidDist (x u) (x j) ≤ euclidDist (x u') (x j) :=
      Real.sqrt_le_sqrt (by unfold sqDist; linarith)
    have h2 := deg_pair x hT hmin hu.1 hu'.1 hu.2.1 hu'.2.1 hne h1
    unfold euclidDist at h2
    have h3 := (Real.sqrt_le_sqrt_iff (sqDist_nonneg _ _)).1 h2
    unfold sqDist at h3
    nlinarith

/-- **L-del, upper half (R1 §2.3).** Deleting `x j` raises the MST by at most `8 d_j`.  True for all
`m` (`m = 0`: `mstE` of `Fin 0` is `0`).  The hard lemma of Track M. -/
theorem mstE_succAbove_le_add {m : ℕ} (x : Fin (m + 1) → Pt) (j : Fin (m + 1)) :
    mstE (x ∘ j.succAbove) ≤ mstE x + 8 * nnDist x j := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := mstE_of_le_one (n := 0) (by omega) (x ∘ j.succAbove)
    have := mstE_nonneg x
    have := nnDist_nonneg x j
    rw [h0]; linarith
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨m0, hm0⟩ := exists_nnDistTo_eq (x j) (x ∘ j.succAbove)
  set d := nnDist x j with hd_def
  have hd0 : 0 ≤ d := nnDist_nonneg x j
  have hdm : d = euclidDist (x j) (x (j.succAbove m0)) := hm0
  have hd : ∀ v : Fin m, d ≤ euclidDist (x j) (x (j.succAbove v)) := fun v => nnDistTo_le _ _ v
  obtain ⟨T, hT, hTw⟩ := exists_isConnEdges_eq_mstOn x
  set sa := j.succAbove with hsa
  have hsa_inj : Function.Injective sa := Fin.succAbove_right_injective
  have hsa_ne : ∀ v, sa v ≠ j := fun v => Fin.succAbove_ne j v
  let N0 : Finset (Fin m) := Finset.univ.filter fun v => s(j, sa v) ∈ T
  let F0 : Finset (Sym2 (Fin m)) := Finset.univ.filter fun e => Sym2.map sa e ∈ T
  let H : Finset (Sym2 (Fin m)) := (N0.erase m0).image fun v => s(v, m0)
  let F' : Finset (Sym2 (Fin m)) := F0 ∪ H
  have hmapinj : Function.Injective (Sym2.map sa) := Sym2.map.injective hsa_inj
  -- (W1)
  have W1 : connWeight (x ∘ sa) F0 + ∑ v ∈ N0, euclidDist (x j) (x (sa v)) ≤ connWeight x T := by
    set A := F0.image (Sym2.map sa)
    set B := N0.image (fun v => s(j, sa v))
    have hA : A ⊆ T := by
      intro e he
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
      simpa [F0] using he0
    have hB : B ⊆ T := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
      simpa [N0] using hv
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 heA
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 heB
      have : j ∈ Sym2.map sa e0 := by rw [← hv]; exact Sym2.mem_mk_left _ _
      obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 this
      exact hsa_ne a ha
    have h1 : ∑ e ∈ A ∪ B, edgeLen x e ≤ connWeight x T :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hA hB)
        (fun e _ _ => edgeLen_nonneg x e)
    rw [Finset.sum_union hdisj] at h1
    have h2 : ∑ e ∈ A, edgeLen x e = connWeight (x ∘ sa) F0 := by
      rw [Finset.sum_image (fun a _ b _ h => hmapinj h)]
      exact Finset.sum_congr rfl fun e _ => edgeLen_map x sa e
    have h3 : ∑ e ∈ B, edgeLen x e = ∑ v ∈ N0, euclidDist (x j) (x (sa v)) := by
      rw [Finset.sum_image]
      · simp
      · intro a _ b _ h
        exact hsa_inj (Sym2.congr_right.1 h)
    linarith
  -- count
  have hcount : d ≠ 0 → N0.card ≤ 8 := by
    intro hd0'
    have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd0')
    have hmaps : ∀ v ∈ N0, sa v ∈ posNbrs x T j := by
      intro v hv
      simp only [N0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [posNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hsa_ne v, hv, ?_⟩
      rw [euclidDist_comm]; exact lt_of_lt_of_le hpos (hd v)
    calc N0.card ≤ (posNbrs x T j).card :=
          Finset.card_le_card_of_injOn sa hmaps (fun a _ b _ h => hsa_inj h)
      _ ≤ 8 := card_posNbrs_le_eight x hT hTw j
  -- (W2)
  have W2 : connWeight (x ∘ sa) F' ≤ connWeight (x ∘ sa) F0 +
      ∑ v ∈ N0.erase m0, (euclidDist (x j) (x (sa v)) + d) := by
    have h1 : connWeight (x ∘ sa) F' ≤ connWeight (x ∘ sa) F0 + connWeight (x ∘ sa) H := by
      unfold connWeight
      have := Finset.sum_union_inter (s₁ := F0) (s₂ := H) (f := edgeLen (x ∘ sa))
      have h0 : 0 ≤ ∑ e ∈ F0 ∩ H, edgeLen (x ∘ sa) e :=
        Finset.sum_nonneg fun e _ => edgeLen_nonneg _ e
      linarith
    have h2 : connWeight (x ∘ sa) H ≤ ∑ v ∈ N0.erase m0, (euclidDist (x j) (x (sa v)) + d) := by
      unfold connWeight
      refine (Finset.sum_image_le_of_nonneg (fun e _ => edgeLen_nonneg _ e)).trans ?_
      refine Finset.sum_le_sum fun v _ => ?_
      simp only [edgeLen_mk, Function.comp]
      have := euclidDist_triangle (x (sa v)) (x j) (x (sa m0))
      rw [euclidDist_comm (x (sa v)) (x j), ← hdm] at this
      exact this
    linarith
  -- weight bound
  have W3 : connWeight (x ∘ sa) F' ≤ connWeight x T + 8 * d := by
    have h1 : ∑ v ∈ N0.erase m0, (euclidDist (x j) (x (sa v)) + d)
        = ∑ v ∈ N0.erase m0, euclidDist (x j) (x (sa v)) + (N0.erase m0).card * d := by
      rw [Finset.sum_add_distrib]; simp
    have h2 : ∑ v ∈ N0.erase m0, euclidDist (x j) (x (sa v))
        ≤ ∑ v ∈ N0, euclidDist (x j) (x (sa v)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => euclidDist_nonneg _ _)
    have h3 : ((N0.erase m0).card : ℝ) * d ≤ 8 * d := by
      by_cases hz : d = 0
      · simp [hz]
      · have : (N0.erase m0).card ≤ 8 := (Finset.card_erase_le).trans (hcount hz)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hd0
    linarith
  -- connectivity
  have hconn : IsConnEdges F' := by
    obtain ⟨π, hπj, hπs⟩ : ∃ π : Fin (m + 1) → Fin m, π j = m0 ∧ ∀ v, π (sa v) = v := by
      refine ⟨fun a => if h : a = j then m0 else Classical.choose (Fin.exists_succAbove_eq h), ?_, ?_⟩
      · simp
      · intro v
        simp only [dif_neg (hsa_ne v)]
        exact hsa_inj (Classical.choose_spec (Fin.exists_succAbove_eq (hsa_ne v)))
    have hjr : ∀ b', s(j, sa b') ∈ T →
        (SimpleGraph.fromEdgeSet (F' : Set (Sym2 (Fin m)))).Reachable m0 b' := by
      intro b' hb'
      by_cases hb : b' = m0
      · rw [hb]
      · refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, Ne.symm hb⟩
        have : s(m0, b') ∈ H := by
          refine Finset.mem_image.2 ⟨b', Finset.mem_erase.2 ⟨hb, by simpa [N0] using hb'⟩, ?_⟩
          exact Sym2.eq_swap
        simp [F', this]
    have key := reach_transfer hT (G' := SimpleGraph.fromEdgeSet (F' : Set (Sym2 (Fin m)))) π ?_
    · intro v w
      have := key (sa v) (sa w)
      rwa [hπs, hπs] at this
    · intro a b hab hmem
      by_cases ha : a = j
      · subst ha
        have hb : b ≠ a := Ne.symm hab
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
        rw [hπj, hπs]; exact hjr b' hmem
      by_cases hb : b = j
      · subst hb
        obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
        rw [hπj, hπs]; exact (hjr a' (by rwa [Sym2.eq_swap] at hmem)).symm
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
      rw [hπs, hπs]
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, fun h => hab (by rw [h])⟩
      have : s(a', b') ∈ F0 := by simpa [F0, Sym2.map_mk] using hmem
      simp [F', this]
  have := mstOn_le_connWeight (x ∘ sa) hconn
  rw [mstOn_eq_mstE] at this
  rw [← mstOn_eq_mstE x, ← hTw]
  linarith

/-- **L-del (two-sided).** `|MST(x) - MST(x_{-j})| ≤ 8 d_j`, all `x`, ties and duplicates allowed. -/
theorem abs_mstE_sub_le {m : ℕ} (x : Fin (m + 1) → Pt) (j : Fin (m + 1)) :
    |mstE x - mstE (x ∘ j.succAbove)| ≤ 8 * nnDist x j := by
  have h1 := mstE_le_add_nnDist x j
  have h2 := mstE_succAbove_le_add x j
  have h3 := nnDist_nonneg x j
  rw [abs_le]
  constructor <;> linarith

/-- Incremental form for a sequence `y : ℕ → Pt`: adding `y l` to `y₀..y_{l-1}` changes the MST by
at most `8 d(y_l; y_{<l})` (used with `D^l = d(X_l; X_{<l})` in `AS`). -/
theorem abs_mstE_succ_sub_le (y : ℕ → Pt) (l : ℕ) :
    |mstE (fun i : Fin (l + 1) => y i) - mstE (fun i : Fin l => y i)| ≤
      8 * nnDistTo (y l) (fun i : Fin l => y i) := by
  have h := abs_mstE_sub_le (fun i : Fin (l + 1) => y i) (Fin.last l)
  simpa [Function.comp_def, Fin.succAbove_last, nnDist_last] using h

end

end BHHLean
