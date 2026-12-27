import BHHLean.TourGeomAux_a
import BHHLean.TourGeom
import BHHLean.CellSubadd

/-!
# Helper lemmas for D-SA (separated superadditivity)

Proof: take an optimal cyclic tour as a list of indices, rotate so the wrap edge changes class,
cut at class changes into runs, apply D-PS (taken as a hypothesis `PSStmt`) to each class's runs,
and optimise `3 √2 s √r ≤ γ r + 9 s²/(2γ)` per class.
-/

open Set

namespace BHHLean
namespace Dens
namespace SAAux

open TGAux

noncomputable section

/-- The statement of D-PS (`exists_closing`), as a hypothesis. -/
def PSStmt : Prop :=
  ∀ (a : Pt) (s : ℝ) (runs : List (List Pt)), runs ≠ [] → (∀ R ∈ runs, R ≠ []) →
    (∀ R ∈ runs, ∀ p ∈ R, p ∈ Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s)) →
    ∃ l : List Pt, l.Perm runs.flatten ∧
      TGAux.cc l ≤ (runs.map TGAux.pc).sum +
        Real.sqrt 2 * s * (3 * Real.sqrt (runs.length : ℝ) + 1)

variable {ι κ : Type*}

/-- Path cost of a list of indices. -/
def pcI (y : ι → Pt) (l : List ι) : ℝ := pc (l.map y)

/-- Runs: nonempty, each of a single class. -/
def Uni (c : ι → κ) (runs : List (List ι)) : Prop :=
  ∀ R ∈ runs, R ≠ [] ∧ ∃ k, ∀ i ∈ R, c i = k

lemma decomp (y : ι → Pt) (c : ι → κ) {γ : ℝ}
    (hsep : ∀ i j, c i ≠ c j → γ ≤ euclidDist (y i) (y j)) :
    ∀ (t : List ι) (a : ι), ∃ runs : List (List ι), Uni c runs ∧ runs.flatten = a :: t ∧
      (runs.map (pcI y)).sum + γ * ((runs.length : ℝ) - 1) ≤ pcI y (a :: t) := by
  intro t
  induction t with
  | nil =>
    intro a
    refine ⟨[[a]], ?_, by simp, ?_⟩
    · intro R hR
      simp only [List.mem_singleton] at hR
      subst hR
      exact ⟨by simp, c a, by simp⟩
    · simp [pcI, pc]
  | cons b t ih =>
    intro a
    obtain ⟨runs, hU, hfl, hcost⟩ := ih b
    cases runs with
    | nil => simp at hfl
    | cons R0 rest =>
      obtain ⟨hR0ne, k0, hk0⟩ := hU R0 (by simp)
      cases R0 with
      | nil => exact absurd rfl hR0ne
      | cons b' R0' =>
        have hb' : b' = b := by
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl
          exact hfl.1
        subst hb'
        have hkb : c b' = k0 := hk0 _ (by simp)
        by_cases hab : c a = c b'
        · refine ⟨(a :: b' :: R0') :: rest, ?_, ?_, ?_⟩
          · intro R hR
            rcases List.mem_cons.1 hR with rfl | hR
            · refine ⟨by simp, k0, ?_⟩
              intro i hi
              rcases List.mem_cons.1 hi with rfl | hi
              · rw [hab, hkb]
              · exact hk0 i hi
            · exact hU R (List.mem_cons_of_mem _ hR)
          · simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl ⊢
            simp [hfl.2]
          · have h1 : pcI y (a :: b' :: R0') = euclidDist (y a) (y b') + pcI y (b' :: R0') := rfl
            have h2 : ∀ t' : List ι, pcI y (a :: b' :: t') =
                euclidDist (y a) (y b') + pcI y (b' :: t') := fun _ => rfl
            have h3 := hcost
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one] at h3 ⊢
            rw [h2 t, h1]
            nlinarith [euclidDist_nonneg (y a) (y b')]
        · refine ⟨[a] :: (b' :: R0') :: rest, ?_, ?_, ?_⟩
          · intro R hR
            rcases List.mem_cons.1 hR with rfl | hR
            · exact ⟨by simp, c a, by simp⟩
            · exact hU R hR
          · simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl ⊢
            simp [hfl.2]
          · have h2 : ∀ t' : List ι, pcI y (a :: b' :: t') =
                euclidDist (y a) (y b') + pcI y (b' :: t') := fun _ => rfl
            have h3 := hcost
            have hg := hsep a b' hab
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one] at h3 ⊢
            rw [h2 t]
            have : pcI y [a] = 0 := by simp [pcI, pc]
            rw [show (pcI y [a]) = 0 from this]
            nlinarith

lemma sum_filter_class [Fintype κ] [DecidableEq κ] (c : ι → κ) (g : List ι → ℝ) :
    ∀ runs : List (List ι), Uni c runs →
      ∑ k : κ, ((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).map g).sum =
        (runs.map g).sum := by
  intro runs
  induction runs with
  | nil => intro _; simp
  | cons R rest ih =>
    intro hU
    obtain ⟨hRne, k0, hk0⟩ := hU R (by simp)
    have hrest : Uni c rest := fun R' hR' => hU R' (List.mem_cons_of_mem _ hR')
    have key : ∀ k : κ, (((R :: rest).filter (fun R => decide (∀ i ∈ R, c i = k))).map g).sum =
        (if k = k0 then g R else 0) +
          ((rest.filter (fun R => decide (∀ i ∈ R, c i = k))).map g).sum := by
      intro k
      rw [List.filter_cons]
      by_cases hk : k = k0
      · subst hk
        have h : (decide (∀ i ∈ R, c i = k)) = true := by simpa using hk0
        simp [h]
      · have : ¬ (∀ i ∈ R, c i = k) := by
          intro h
          obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hRne
          exact hk ((h i hi).symm.trans (hk0 i hi) |>.symm ▸ rfl)
        simp [this, hk]
    simp_rw [key]
    rw [Finset.sum_add_distrib, ih hrest]
    simp

lemma flatten_filter_class [DecidableEq κ] (c : ι → κ) (k : κ) :
    ∀ runs : List (List ι), Uni c runs →
      (runs.filter (fun R => decide (∀ i ∈ R, c i = k))).flatten =
        runs.flatten.filter (fun i => decide (c i = k)) := by
  intro runs
  induction runs with
  | nil => intro _; simp
  | cons R rest ih =>
    intro hU
    obtain ⟨hRne, k0, hk0⟩ := hU R (by simp)
    have hrest : Uni c rest := fun R' hR' => hU R' (List.mem_cons_of_mem _ hR')
    rw [List.filter_cons, List.flatten_cons, List.filter_append, ← ih hrest]
    by_cases hk : ∀ i ∈ R, c i = k
    · have : R.filter (fun i => decide (c i = k)) = R := by
        rw [List.filter_eq_self]; intro i hi; simpa using hk i hi
      have h : (decide (∀ i ∈ R, c i = k)) = true := by simpa using hk
      simp [h, this]
    · have : R.filter (fun i => decide (c i = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        have h1 := hk0 i hi
        have : k0 ≠ k := by
          intro hh; subst hh; exact hk hk0
        simpa [h1] using this
      have h : (decide (∀ i ∈ R, c i = k)) = false := by simpa using hk
      simp [h, this]

lemma tourOn_le_cc [DecidableEq κ] (y : ι → Pt) (c : ι → κ) (k : κ) [Fintype ι]
    (Q : List ι) (hQ : Q.Nodup) (hmem : ∀ i, i ∈ Q ↔ c i = k) (l : List Pt)
    (hl : l.Perm (Q.map y)) :
    euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤ cc l := by
  let e : Fin Q.length ≃ {i // c i = k} := Equiv.ofBijective
    (fun r => ⟨Q.get r, (hmem _).1 (List.get_mem _ _)⟩) (by
      constructor
      · intro r r' h
        simp only [Subtype.mk.injEq] at h
        exact (List.Nodup.get_inj_iff hQ).1 h
      · rintro ⟨i, hi⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.1 ((hmem i).2 hi)
        exact ⟨r, Subtype.ext hr⟩)
  have h1 := euclidTourLengthOn_comp_equiv e (fun i : {i // c i = k} => y i)
  rw [← h1, euclidTourLengthOn_fin]
  have hp : l.Perm (List.ofFn ((fun i : {i // c i = k} => y i) ∘ e)) := by
    refine hl.trans ?_
    have : List.ofFn ((fun i : {i // c i = k} => y i) ∘ e) = Q.map y := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp [e]
    rw [this]
  exact tour_le_of_perm _ l hp

lemma find_change (c : ι → κ) : ∀ (t : List ι) (a : ι), (∃ i ∈ t, c i ≠ c a) →
    ∃ u x z v, a :: t = u ++ x :: z :: v ∧ c x ≠ c z := by
  intro t
  induction t with
  | nil => rintro a ⟨i, hi, _⟩; simp at hi
  | cons b t ih =>
    rintro a ⟨i, hi, hne⟩
    by_cases hab : c b ≠ c a
    · exact ⟨[], a, b, t, rfl, fun h => hab h.symm⟩
    · push Not at hab
      have : ∃ i ∈ t, c i ≠ c b := by
        rcases List.mem_cons.1 hi with h | hi'
        · exact absurd (by rw [h]; exact hab) hne
        · exact ⟨i, hi', by rwa [hab]⟩
      obtain ⟨u, x, z, v, h1, h2⟩ := ih b this
      exact ⟨a :: u, x, z, v, by simp [h1], h2⟩

lemma exists_opt_list [Fintype ι] (y : ι → Pt) :
    ∃ P : List ι, P.Nodup ∧ (∀ i, i ∈ P) ∧ cc (P.map y) = euclidTourLengthOn y := by
  let e := Fintype.equivFin ι
  obtain ⟨σ, hσ⟩ := exists_optimal_euclidTour (fun k : Fin (Fintype.card ι) => y (e.symm k))
  refine ⟨(List.ofFn σ).map e.symm, ?_, ?_, ?_⟩
  · exact (List.nodup_ofFn.2 σ.injective).map e.symm.injective
  · intro i
    simp only [List.mem_map, List.mem_ofFn]
    exact ⟨e i, ⟨σ.symm (e i), by simp⟩, by simp⟩
  · rw [List.map_map, List.map_ofFn, cc_ofFn]
    unfold euclidTourLengthOn
    rw [← hσ]
    rfl

lemma cc_cons_eq (a : Pt) (s : List Pt) : cc (a :: s) = pc (a :: s) + euclidDist (s.getLastD a) a := by
  have := pc_append a s a []
  simp only [cc]
  rw [this]; simp [pc]

lemma sq_aux (s γ r : ℝ) (hγ : 0 < γ) (hr : 0 ≤ r) :
    3 * Real.sqrt 2 * s * Real.sqrt r ≤ γ * r + 9 * s ^ 2 / (2 * γ) := by
  set u := Real.sqrt r with hu
  have hu2 : u ^ 2 = r := Real.sq_sqrt hr
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h' : (Real.sqrt 2 * γ * u - 3 * s) ^ 2 =
      2 * γ ^ 2 * u ^ 2 - 6 * Real.sqrt 2 * γ * s * u + 9 * s ^ 2 := by
    have : (Real.sqrt 2 * γ * u - 3 * s) ^ 2 =
        Real.sqrt 2 ^ 2 * γ ^ 2 * u ^ 2 - 6 * Real.sqrt 2 * γ * s * u + 9 * s ^ 2 := by ring
    rw [this, h2]
  have h0 := sq_nonneg (Real.sqrt 2 * γ * u - 3 * s)
  rw [h'] at h0
  rw [← hu2]
  have : 3 * Real.sqrt 2 * s * u * (2 * γ) ≤ (γ * u ^ 2 + 9 * s ^ 2 / (2 * γ)) * (2 * γ) := by
    have : (γ * u ^ 2 + 9 * s ^ 2 / (2 * γ)) * (2 * γ) = 2 * γ ^ 2 * u ^ 2 + 9 * s ^ 2 := by
      field_simp
    rw [this]; nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

theorem sa_aux [Fintype ι] [Fintype κ] [DecidableEq κ] (PS : PSStmt)
    (y : ι → Pt) (c : ι → κ) {s γ : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ)
    (hbox : ∀ k : κ, ∃ a : Pt, ∀ i, c i = k →
      y i ∈ Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s))
    (hsep : ∀ i j, c i ≠ c j → γ ≤ euclidDist (y i) (y j)) :
    ∑ k : κ, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      euclidTourLengthOn y + 9 * s ^ 2 * (Fintype.card κ : ℝ) / (2 * γ) +
        Real.sqrt 2 * s * (Fintype.card κ : ℝ) := by
  have hextra : 0 ≤ 9 * s ^ 2 * (Fintype.card κ : ℝ) / (2 * γ) +
      Real.sqrt 2 * s * (Fintype.card κ : ℝ) := by positivity
  have hL0 : 0 ≤ euclidTourLengthOn y := by
    unfold euclidTourLengthOn; exact euclidTourLength_nonneg _
  by_cases hdiff : ∃ i j, c i ≠ c j
  swap
  · push Not at hdiff
    by_cases hne : Nonempty ι
    · obtain ⟨i0⟩ := hne
      rw [Finset.sum_eq_single (c i0)]
      · have e := euclidTourLengthOn_comp_equiv
          (Equiv.subtypeUnivEquiv (p := fun i => c i = c i0) (fun i => hdiff i i0)) y
        have h2 : (fun i : {i // c i = c i0} => y i) =
            y ∘ (Equiv.subtypeUnivEquiv (p := fun i => c i = c i0) (fun i => hdiff i i0)) := rfl
        rw [h2, e]; linarith
      · intro k _ hk
        have : IsEmpty {i // c i = k} := ⟨fun ⟨i, hi⟩ => hk (hi.symm.trans (hdiff i i0))⟩
        exact euclidTourLengthOn_isEmpty _
      · simp
    · have : IsEmpty ι := not_nonempty_iff.1 hne
      have : ∀ k : κ, euclidTourLengthOn (fun i : {i // c i = k} => y i) = 0 :=
        fun k => euclidTourLengthOn_isEmpty _
      simp only [this, Finset.sum_const_zero]
      linarith
  obtain ⟨i1, j1, hij⟩ := hdiff
  obtain ⟨P, hnd, hall, hcc⟩ := exists_opt_list y
  obtain ⟨a, t, hP⟩ : ∃ a t, P = a :: t := by
    cases P with
    | nil => exact absurd (hall i1) (by simp)
    | cons a t => exact ⟨a, t, rfl⟩
  have hint : ∀ i, c i ≠ c a → i ∈ t := by
    intro i hi
    have := hall i
    rw [hP] at this
    rcases List.mem_cons.1 this with h | h
    · exact absurd (by rw [h]) hi
    · exact h
  have hex : ∃ i ∈ t, c i ≠ c a := by
    by_cases h1 : c i1 = c a
    · have : c j1 ≠ c a := fun h => hij (h1.trans h.symm)
      exact ⟨j1, hint j1 this, this⟩
    · exact ⟨i1, hint i1 h1, h1⟩
  obtain ⟨u, x, z, v, hsplit, hxz⟩ := find_change c t a hex
  -- rotated optimal tour
  set w : List ι := v ++ (u ++ [x]) with hw
  have hperm : (z :: w).Perm P := by
    have h1 : P = (u ++ [x]) ++ z :: v := by rw [hP, hsplit]; simp
    rw [h1]
    exact (List.Perm.cons _ List.perm_append_comm).trans List.perm_middle.symm
  have hnd' : (z :: w).Nodup := hperm.nodup_iff.2 hnd
  have hall' : ∀ i, i ∈ z :: w := fun i => hperm.mem_iff.2 (hall i)
  have hcc' : cc ((z :: w).map y) = euclidTourLengthOn y := by
    rw [← hcc, hP, hsplit]
    have := cc_rotate_eq ((u.map y) ++ [y x]) (y z) (v.map y)
    simp only [hw, List.map_cons, List.map_append, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] at this ⊢
    rw [← this]
  have hwrap : pcI y (z :: w) + γ ≤ euclidTourLengthOn y := by
    rw [← hcc']
    simp only [List.map_cons]
    rw [cc_cons_eq]
    have hl : ((w.map y)).getLastD (y z) = y x := by
      simp [hw]
    rw [hl]
    have := hsep x z hxz
    unfold pcI
    simp only [List.map_cons]
    linarith
  obtain ⟨runs, hU, hfl, hcost⟩ := decomp y c hsep w z
  have hsumS := sum_filter_class c (pcI y) runs hU
  have hsumR : ∑ k : κ, (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ) =
      (runs.length : ℝ) := by
    have := sum_filter_class c (fun _ => (1 : ℝ)) runs hU
    simpa [List.map_const', List.sum_replicate] using this
  have hper : ∀ k : κ, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      ((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).map (pcI y)).sum +
      Real.sqrt 2 * s * (3 * Real.sqrt
        (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ) + 1) := by
    intro k
    set rk := runs.filter (fun R => decide (∀ i ∈ R, c i = k)) with hrk
    have hflat : rk.flatten = (z :: w).filter (fun i => decide (c i = k)) := by
      rw [hrk, flatten_filter_class c k runs hU, hfl]
    by_cases hnil : rk = []
    · rw [hnil] at hflat
      have hemp : IsEmpty {i // c i = k} := by
        refine ⟨fun ⟨i, hi⟩ => ?_⟩
        have : i ∈ (z :: w).filter (fun i => decide (c i = k)) := by
          simp [List.mem_filter, hall' i, hi]
        rw [← hflat] at this
        simp at this
      rw [euclidTourLengthOn_isEmpty, hnil]
      simp
      positivity
    · obtain ⟨a0, ha0⟩ := hbox k
      have hrkU : ∀ R ∈ rk, R ∈ runs ∧ ∀ i ∈ R, c i = k := by
        intro R hR
        rw [hrk, List.mem_filter] at hR
        exact ⟨hR.1, by simpa using hR.2⟩
      obtain ⟨l, hlperm, hlcc⟩ := PS a0 s (rk.map (List.map y))
        (by simpa using hnil)
        (by
          intro R' hR'
          obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hR'
          have := (hU R (hrkU R hR).1).1
          simpa using this)
        (by
          intro R' hR' p hp
          obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hR'
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
          exact ha0 i ((hrkU R hR).2 i hi))
      have hQ : ((z :: w).filter (fun i => decide (c i = k))).Nodup := hnd'.filter _
      have hmem : ∀ i, i ∈ (z :: w).filter (fun i => decide (c i = k)) ↔ c i = k := by
        intro i; simp [List.mem_filter, hall' i]
      have hperm2 : l.Perm (((z :: w).filter (fun i => decide (c i = k))).map y) := by
        rw [← hflat, List.map_flatten]
        exact hlperm
      have h1 := tourOn_le_cc y c k _ hQ hmem l hperm2
      refine h1.trans (hlcc.trans ?_)
      simp only [List.map_map, List.length_map]
      apply le_of_eq
      rfl
  have hper2 : ∀ k : κ, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      ((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).map (pcI y)).sum +
      γ * (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ) +
      (9 * s ^ 2 / (2 * γ) + Real.sqrt 2 * s) := by
    intro k
    refine (hper k).trans ?_
    have := sq_aux s γ (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ)
      hγ (Nat.cast_nonneg _)
    nlinarith
  refine (Finset.sum_le_sum (fun k _ => hper2 k)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsumS, hsumR, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hw1 : (runs.map (pcI y)).sum + γ * ((runs.length : ℝ) - 1) ≤ pcI y (z :: w) := hcost
  have : (Fintype.card κ : ℝ) * (9 * s ^ 2 / (2 * γ) + Real.sqrt 2 * s) =
      9 * s ^ 2 * (Fintype.card κ : ℝ) / (2 * γ) + Real.sqrt 2 * s * (Fintype.card κ : ℝ) := by
    ring
  nlinarith

end
end SAAux
end Dens
end BHHLean
