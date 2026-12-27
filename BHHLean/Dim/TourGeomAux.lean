import BHHLean.Dim.Defs

/-!
# Auxiliary list-based tour lemmas for `Dim.TourGeom` (G1, G2, G3), dimension `d`

Mechanical port of `BHHLean.TourGeomAux_a` (`Pt` ↦ `Pt d`, `euclidDist` ↦ `Dim.euclidDist`).

`pc l` is the path cost of the list `l`; `cc l` the closed (cyclic) cost.  A tour length is
`≤ cc l` for any list `l` that is a permutation of the point list (`tour_le_of_perm`), and is attained.
-/

namespace BHHLean
namespace Dim
namespace TGAux

noncomputable section

variable {d : ℕ}

open List

/-- Path cost. -/
def pc : List (Pt d) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => euclidDist a b + pc (b :: t)

/-- Closed cost. -/
def cc : List (Pt d) → ℝ
  | [] => 0
  | a :: t => pc ((a :: t) ++ [a])

lemma pc_nonneg : ∀ l : List (Pt d), 0 ≤ pc l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: t => by
    simp only [pc]; exact add_nonneg (euclidDist_nonneg _ _) (pc_nonneg (b :: t))

lemma cc_nonneg (l : List (Pt d)) : 0 ≤ cc l := by
  cases l with
  | nil => exact le_rfl
  | cons a t => exact pc_nonneg _

lemma pc_append (a : Pt d) (s : List (Pt d)) (b : Pt d) (t : List (Pt d)) :
    pc ((a :: s) ++ (b :: t)) =
      pc (a :: s) + euclidDist (s.getLastD a) b + pc (b :: t) := by
  induction s generalizing a with
  | nil => simp [pc]
  | cons c s ih =>
    have := ih c
    have h1 : pc (a :: c :: (s ++ b :: t)) = euclidDist a c + pc (c :: (s ++ b :: t)) := rfl
    have h2 : pc (a :: c :: s) = euclidDist a c + pc (c :: s) := rfl
    simp only [List.cons_append] at this ⊢
    rw [h1, h2, this, List.getLastD_cons]
    ring

lemma cc_singleton (a : Pt d) : cc [a] = 0 := by simp [cc, pc, euclidDist_self]

lemma cc_rotate (a : Pt d) (t : List (Pt d)) : cc (a :: t) = cc (t ++ [a]) := by
  cases t with
  | nil => simp [cc_singleton]
  | cons b t =>
    have e1 : cc (a :: b :: t) = euclidDist a b + pc (b :: (t ++ [a])) := by
      simp [cc, pc]
    have e2 : cc (b :: t ++ [a]) = pc (b :: (t ++ [a])) + euclidDist a b := by
      have := pc_append b (t ++ [a]) b []
      simp only [cc, List.cons_append, List.append_assoc, List.nil_append] at this ⊢
      rw [this]
      simp [pc]
    rw [e1, show b :: t ++ [a] = b :: (t ++ [a]) from rfl] at *
    rw [e2]; ring

lemma cc_rotate_eq (u : List (Pt d)) (z : Pt d) (v : List (Pt d)) :
    cc (u ++ z :: v) = cc (z :: (v ++ u)) := by
  induction u generalizing v with
  | nil => simp
  | cons c u ih =>
    rw [List.cons_append, cc_rotate, show u ++ z :: v ++ [c] = u ++ z :: (v ++ [c]) by simp, ih]
    simp

lemma perm_rotate (u : List (Pt d)) (z : Pt d) (v : List (Pt d)) : (u ++ z :: v).Perm (z :: (v ++ u)) :=
  List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)


/-! ## Bridge to `euclidTourLength` -/

lemma pc_ofFn : ∀ {n : ℕ} (y : Fin (n + 1) → Pt d),
    pc (List.ofFn y) = ∑ i : Fin n, euclidDist (y i.castSucc) (y i.succ)
  | 0, y => by simp [pc]
  | n + 1, y => by
    have ih := pc_ofFn (fun i : Fin (n + 1) => y i.succ)
    set z : Fin (n + 1) → Pt d := fun i => y i.succ with hzdef
    have hz : List.ofFn z = z 0 :: List.ofFn (fun i : Fin n => z i.succ) := List.ofFn_succ
    have hy : List.ofFn y = y 0 :: List.ofFn z := List.ofFn_succ
    have : pc (List.ofFn y) = euclidDist (y 0) (z 0) + pc (List.ofFn z) := by
      rw [hy, hz]; rfl
    rw [this, ih, Fin.sum_univ_succ]
    simp [hzdef]

lemma cc_ofFn {n : ℕ} (y : Fin n → Pt d) :
    cc (List.ofFn y) = ∑ i, euclidDist (y i) (y (finRotate n i)) := by
  cases n with
  | zero => simp [cc]
  | succ n =>
    set y' : Fin (n + 2) → Pt d := Fin.snoc (α := fun _ => Pt d) y (y 0) with hy'
    have h1 : List.ofFn y' = List.ofFn y ++ [y 0] := by
      rw [List.ofFn_succ']
      simp [hy', Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : cc (List.ofFn y) = pc (List.ofFn y') := by
      rw [h1, List.ofFn_succ]
      simp only [cc, List.cons_append]
    rw [h2, pc_ofFn, Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [hy', finRotate_apply, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.coeSucc_eq_succ]
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]

lemma tour_le_cc_aux {n : ℕ} (x : Fin n → Pt d) (l : List (Pt d)) (h : l.Perm (List.ofFn x)) :
    ∃ σ : Equiv.Perm (Fin n), l = List.ofFn (x ∘ σ) := by
  have key : ∀ l1 l2 : List (Pt d), l1.Perm l2 → ∀ L : List (Fin n), l2 = L.map x →
      ∃ L' : List (Fin n), L'.Perm L ∧ l1 = L'.map x := by
    intro l1 l2 hp
    induction hp with
    | nil => intro L hL; exact ⟨[], by cases L <;> simp_all, by simp⟩
    | cons a hp ih =>
      intro L hL
      cases L with
      | nil => simp at hL
      | cons b L0 =>
        simp only [List.map_cons, List.cons.injEq] at hL
        obtain ⟨L', h1, h2⟩ := ih L0 hL.2
        exact ⟨b :: L', h1.cons b, by simp [h2, hL.1]⟩
    | swap a b t =>
      intro L hL
      match L, hL with
      | p :: q :: L0, hL =>
        simp only [List.map_cons, List.cons.injEq] at hL
        exact ⟨q :: p :: L0, List.Perm.swap _ _ _, by simp [hL.1, hL.2.1, hL.2.2]⟩
    | trans h1 h2 ih1 ih2 =>
      intro L hL
      obtain ⟨L2, hp2, e2⟩ := ih2 L hL
      obtain ⟨L1, hp1, e1⟩ := ih1 L2 e2
      exact ⟨L1, hp1.trans hp2, e1⟩
  obtain ⟨L', hL', hl⟩ := key l _ h (List.finRange n) (by simp [List.ofFn_eq_map])
  have hnd : L'.Nodup := hL'.nodup_iff.2 (List.nodup_finRange n)
  have hlen : L'.length = n := by simpa using hL'.length_eq
  let g : Fin n → Fin n := fun i => L'.get (i.cast hlen.symm)
  have hg : Function.Injective g := by
    intro i j hij
    have := (List.Nodup.get_inj_iff hnd).1 hij
    simpa using this
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), ?_⟩
  rw [hl, List.ofFn_eq_map, ← List.map_map]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro k h1 h2
  simp [g]

lemma tour_le_of_perm {n : ℕ} (x : Fin n → Pt d) (l : List (Pt d)) (h : l.Perm (List.ofFn x)) :
    euclidTourLength x ≤ cc l := by
  obtain ⟨σ, rfl⟩ := tour_le_cc_aux x l h
  rw [cc_ofFn]
  exact euclidTourLength_le_cycleLength x σ

lemma exists_perm_cc_eq {n : ℕ} (x : Fin n → Pt d) :
    ∃ l : List (Pt d), l.Perm (List.ofFn x) ∧ cc l = euclidTourLength x := by
  obtain ⟨σ, hσ⟩ := exists_optimal_euclidTour x
  refine ⟨List.ofFn (x ∘ σ), Equiv.Perm.ofFn_comp_perm σ x, ?_⟩
  rw [cc_ofFn, ← hσ]; rfl


/-! ## Shortcutting (G1) -/

lemma pc_ins (a c : Pt d) (R : List (Pt d)) (hR : R ≠ []) : pc (a :: R) ≤ pc (a :: c :: R) := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r R =>
    have h1 : pc (a :: c :: r :: R) = euclidDist a c + (euclidDist c r + pc (r :: R)) := rfl
    have h2 : pc (a :: r :: R) = euclidDist a r + pc (r :: R) := rfl
    rw [h1, h2]
    have := euclidDist_triangle a c r
    linarith

lemma pc_sublist {t s : List (Pt d)} (h : t.Sublist s) :
    ∀ a b, pc (a :: (t ++ [b])) ≤ pc (a :: (s ++ [b])) := by
  induction h with
  | slnil => intro a b; exact le_rfl
  | cons c h ih =>
    intro a b
    rename_i t' s'
    refine (ih a b).trans ?_
    exact pc_ins a c (s' ++ [b]) (by simp)
  | cons_cons c h ih =>
    intro a b
    rename_i t' s'
    have h1 : pc (a :: ((c :: t') ++ [b])) = euclidDist a c + pc (c :: (t' ++ [b])) := by
      cases t' <;> rfl
    have h2 : pc (a :: ((c :: s') ++ [b])) = euclidDist a c + pc (c :: (s' ++ [b])) := by
      cases s' <;> rfl
    rw [h1, h2]
    have := ih c b
    linarith

lemma cc_sublist {l' l : List (Pt d)} (h : l'.Sublist l) : cc l' ≤ cc l := by
  cases l' with
  | nil => exact cc_nonneg l
  | cons a t' =>
    obtain ⟨r1, r2, rfl, ha, ht⟩ := List.cons_sublist_iff.1 h
    obtain ⟨u, w, rfl⟩ := List.append_of_mem ha
    have e : u ++ a :: w ++ r2 = u ++ a :: (w ++ r2) := by simp
    rw [e, cc_rotate_eq]
    have hs : t'.Sublist ((w ++ r2) ++ u) :=
      ht.trans ((List.sublist_append_right w r2).trans (List.sublist_append_left _ _))
    exact pc_sublist hs a a

/-! ## Insertion (G2) -/

lemma cc_insert (z p : Pt d) (r : List (Pt d)) :
    cc (z :: p :: r) ≤ cc (z :: r) + 2 * euclidDist p z := by
  cases r with
  | nil =>
    have : cc [z, p] = euclidDist z p + euclidDist p z := by simp [cc, pc]
    rw [this, cc_singleton, euclidDist_comm z p]; linarith
  | cons b m =>
    have e1 : cc (z :: p :: b :: m) =
        euclidDist z p + (euclidDist p b + pc (b :: (m ++ [z]))) := by
      simp [cc, pc]
    have e2 : cc (z :: b :: m) = euclidDist z b + pc (b :: (m ++ [z])) := by
      simp [cc, pc]
    rw [e1, e2]
    have := euclidDist_triangle p z b
    rw [euclidDist_comm z p]
    linarith

lemma exists_rotate (l : List (Pt d)) (a : Pt d) (ha : a ∈ l) :
    ∃ s, l.Perm (a :: s) ∧ cc (a :: s) = cc l := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  exact ⟨v ++ u, perm_rotate u a v, (cc_rotate_eq u a v).symm⟩

lemma perm_ofFn_succAbove {n : ℕ} (x : Fin (n + 1) → Pt d) (i : Fin (n + 1)) :
    (List.ofFn x).Perm (x i :: List.ofFn (x ∘ i.succAbove)) := by
  have h : (List.finRange (n + 1)).Perm (i :: (List.finRange n).map i.succAbove) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).2 ?_
    · refine List.nodup_cons.2 ⟨?_, (List.nodup_finRange n).map Fin.succAbove_right_injective⟩
      simp [Fin.succAbove_ne]
    · intro k
      simp only [List.mem_finRange, List.mem_cons, List.mem_map, true_iff]
      by_cases hk : k = i
      · exact Or.inl hk
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
        exact Or.inr ⟨j, trivial, hj⟩
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  exact h.map x

/-! ## Merge (G3) -/

lemma cc_merge (a : Pt d) (s : List (Pt d)) (b : Pt d) (t : List (Pt d)) :
    cc ((a :: s) ++ (b :: t)) ≤ cc (a :: s) + cc (b :: t) + 2 * euclidDist a b := by
  have e1 : cc ((a :: s) ++ (b :: t)) =
      pc (a :: s) + euclidDist (s.getLastD a) b + (pc (b :: t) + euclidDist (t.getLastD b) a) := by
    have h0 : cc ((a :: s) ++ (b :: t)) = pc ((a :: s) ++ (b :: (t ++ [a]))) := by
      simp [cc]
    rw [h0, pc_append]
    have := pc_append b t a []
    have h3 : pc [a] = 0 := rfl
    rw [show b :: (t ++ [a]) = (b :: t) ++ [a] by simp, this, h3]
    ring
  have e2 : cc (a :: s) = pc (a :: s) + euclidDist (s.getLastD a) a := by
    have := pc_append a s a []
    simp only [cc]
    rw [this]; simp [pc]
  have e3 : cc (b :: t) = pc (b :: t) + euclidDist (t.getLastD b) b := by
    have := pc_append b t b []
    simp only [cc]
    rw [this]; simp [pc]
  rw [e1, e2, e3]
  have t1 := euclidDist_triangle (s.getLastD a) a b
  have t2 := euclidDist_triangle (t.getLastD b) b a
  rw [euclidDist_comm b a] at t2
  linarith

lemma tour_merge_le {n a b : ℕ} (x : Fin n → Pt d) (A : Fin a → Pt d) (B : Fin b → Pt d)
    (h : (List.ofFn x).Perm (List.ofFn A ++ List.ofFn B)) (i : Fin a) (j : Fin b) :
    euclidTourLength x ≤ euclidTourLength A + euclidTourLength B + 2 * euclidDist (A i) (B j) := by
  obtain ⟨lA, hpA, hcA⟩ := exists_perm_cc_eq A
  obtain ⟨lB, hpB, hcB⟩ := exists_perm_cc_eq B
  obtain ⟨sA, hA, hA'⟩ := exists_rotate lA (A i) (hpA.symm.subset (List.mem_ofFn.2 ⟨i, rfl⟩))
  obtain ⟨sB, hB, hB'⟩ := exists_rotate lB (B j) (hpB.symm.subset (List.mem_ofFn.2 ⟨j, rfl⟩))
  have hperm : ((A i :: sA) ++ (B j :: sB)).Perm (List.ofFn x) :=
    ((hA.symm.append hB.symm).trans (hpA.append hpB)).trans h.symm
  refine (tour_le_of_perm x _ hperm).trans ?_
  refine (cc_merge _ _ _ _).trans ?_
  rw [hA', hB', hcA, hcB]


/-! ## Final statements -/

theorem comp_le {m n : ℕ} (x : Fin n → Pt d) (f : Fin m → Fin n) (hf : Function.Injective f) :
    euclidTourLength (x ∘ f) ≤ euclidTourLength x := by
  obtain ⟨l, hl, hc⟩ := exists_perm_cc_eq x
  have h1 : (List.ofFn (x ∘ f)).Subperm (List.ofFn x) := by
    have : (List.ofFn f).Subperm (List.finRange n) :=
      (List.nodup_ofFn.2 hf).subperm (fun k _ => List.mem_finRange k)
    have h2 : (List.map x (List.ofFn f)).Subperm (List.map x (List.finRange n)) := by
      obtain ⟨l, hp, hs⟩ := this
      exact ⟨l.map x, hp.map x, hs.map x⟩
    rw [List.ofFn_eq_map, List.ofFn_eq_map] at *
    simpa [List.map_map, List.ofFn_eq_map] using h2
  obtain ⟨l'', hp, hs⟩ := h1.trans hl.symm.subperm
  refine (tour_le_of_perm (x ∘ f) l'' hp).trans ?_
  rw [← hc]
  exact cc_sublist hs

theorem le_succAbove_add {n : ℕ} (x : Fin (n + 1) → Pt d) (i : Fin (n + 1)) (j : Fin n) :
    euclidTourLength x ≤ euclidTourLength (x ∘ i.succAbove) +
      2 * euclidDist (x i) (x (i.succAbove j)) := by
  obtain ⟨l, hl, hc⟩ := exists_perm_cc_eq (x ∘ i.succAbove)
  have hz : x (i.succAbove j) ∈ l :=
    hl.symm.subset (List.mem_ofFn.2 ⟨j, rfl⟩)
  obtain ⟨s, hs, hcs⟩ := exists_rotate l _ hz
  have hperm : (x (i.succAbove j) :: x i :: s).Perm (List.ofFn x) := by
    exact (List.Perm.swap (x i) _ s).trans
      (((hs.symm.trans hl).cons (x i)).trans (perm_ofFn_succAbove x i).symm)
  refine (tour_le_of_perm x _ hperm).trans ?_
  refine (cc_insert _ _ _).trans ?_
  rw [hcs, hc]

lemma coe_ofFn_equiv {ι : Type*} [Fintype ι] {k : ℕ} (e : Fin k ≃ ι) (g : ι → Pt d) :
    ((List.ofFn (fun r => g (e r)) : List (Pt d)) : Multiset (Pt d)) = Finset.univ.val.map g := by
  have h : ((Finset.univ : Finset (Fin k)).map e.toEmbedding) = Finset.univ :=
    Finset.univ_map_equiv_to_embedding e
  rw [← Fin.univ_val_map, ← h, Finset.map_val, Multiset.map_map]
  rfl

theorem on_sum_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : ι₁ → Pt d) (B : ι₂ → Pt d)
    (i : ι₁) (j : ι₂) :
    euclidTourLength (fun k : Fin (Fintype.card (ι₁ ⊕ ι₂)) =>
        Sum.elim A B ((Fintype.equivFin (ι₁ ⊕ ι₂)).symm k)) ≤
      euclidTourLength (fun k : Fin (Fintype.card ι₁) => A ((Fintype.equivFin ι₁).symm k)) +
      euclidTourLength (fun k : Fin (Fintype.card ι₂) => B ((Fintype.equivFin ι₂).symm k)) +
      2 * euclidDist (A i) (B j) := by
  have h := tour_merge_le
    (fun k : Fin (Fintype.card (ι₁ ⊕ ι₂)) => Sum.elim A B ((Fintype.equivFin (ι₁ ⊕ ι₂)).symm k))
    (fun k : Fin (Fintype.card ι₁) => A ((Fintype.equivFin ι₁).symm k))
    (fun k : Fin (Fintype.card ι₂) => B ((Fintype.equivFin ι₂).symm k))
    ?_ (Fintype.equivFin ι₁ i) (Fintype.equivFin ι₂ j)
  · simpa using h
  · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add,
      coe_ofFn_equiv (Fintype.equivFin (ι₁ ⊕ ι₂)).symm (Sum.elim A B),
      coe_ofFn_equiv (Fintype.equivFin ι₁).symm A, coe_ofFn_equiv (Fintype.equivFin ι₂).symm B]
    rw [← Finset.univ_disjSum_univ]
    simp [Finset.disjSum, Multiset.map_disjSum]

end
end TGAux
end Dim
end BHHLean
