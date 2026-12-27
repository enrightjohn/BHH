import BHHLean.DimDens.PathClosing
import BHHLean.Dim.TourGeom

/-!
# D-SA_d (separated superadditivity) (X1 §2.5)  [fork of `Dens.FutureAux_F2SA`]

Classes `c : ι → κ` (`M = |κ|`), each class in a cube of side `s ≥ 0`, points of different classes
`≥ γ > 0` apart:
`∑ₖ L(y|ₖ) ≤ L(y) + (2^d d^(d/2)/(d-1)) s^d M/γ^(d-1) + √d s M`.

Proof as in D2: optimal cyclic tour rotated so that the wrap edge changes class; `K` change edges, blocks
`r_k` of class `k`, `∑ r_k = K`, `∑ₖ pc(blocks) ≤ L - γ K` (`decomp`).  D-PS (`exists_closing`) per class
gives `L(y|ₖ) ≤ ∑ pc(blocks of k) + √d s (c_PS r_k^α + 1)`, `c_PS = 2d/(d-1)`.  Power mean:
`∑ₖ r_k^α ≤ M^(1/d) K^α`.  With `a = √d s c_PS M^(1/d)`:
`a K^α ≤ γ K + α^(d-1) a^d/(d γ^(d-1))` (AM-GM `K^α θ^(1-α) ≤ α K + (1-α) θ`, `θ = (aα/γ)^d`; this is the
exact maximum over `K`), and `α^(d-1) a^d/(d γ^(d-1)) = 2^d d^(d/2) s^d M/((d-1) γ^(d-1))`.
`d = 2`: `8 s² M/γ + √2 s M` (the 2D file has `9 s² M/(2γ)` from the sharper PS constant).
Edge cases: empty/singleton classes, duplicate points, `ι` empty (needs `0 ≤ s`, cf. SKELETON_F doubt 2).
-/

open Set

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- Optimization step: `a K^α ≤ γ K + α^(d-1) a^d / (d γ^(d-1))` for `a, K ≥ 0`, `γ > 0`. -/
theorem rpow_mul_le_linear_add (hd : 2 ≤ d) {a K γ : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hγ : 0 < γ) :
    a * K ^ Dim.alpha d ≤ γ * K + Dim.alpha d ^ (d - 1) * a ^ d / (d * γ ^ (d - 1)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hα := Dim.alpha_pos hd
  set α := Dim.alpha d with hαdef
  have hαd : α + 1 / (d : ℝ) = 1 := by rw [hαdef, Dim.alpha_def]; field_simp; ring
  set x := γ / α with hx
  have hxpos : 0 < x := div_pos hγ hα
  set T := a ^ d / x ^ (d - 1) with hT
  have hT0 : 0 ≤ T := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted hα.le (by positivity) (mul_nonneg hxpos.le hK) hT0 hαd
  have e1 : (x * K) ^ α * T ^ (1 / (d : ℝ)) = a * K ^ α := by
    have hTd : T ^ (1 / (d : ℝ)) = a / x ^ α := by
      rw [hT, Real.div_rpow (by positivity) (by positivity)]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
        rw [mul_one_div_cancel hdpos.ne']; simp
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
        congr 1
        rw [hαdef, Dim.alpha_def]
        have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]; field_simp
    rw [hTd, Real.mul_rpow hxpos.le hK]
    field_simp
  have e2 : α * (x * K) + 1 / (d : ℝ) * T =
      γ * K + α ^ (d - 1) * a ^ d / (d * γ ^ (d - 1)) := by
    rw [hT, hx, div_pow]
    have hxa : α * (γ / α * K) = γ * K := by field_simp
    rw [hxa]
    congr 1
    field_simp
  rw [← e1, ← e2]; exact h

/-- Power mean over the classes: `∑ₖ r_k^α ≤ M^(1/d) (∑ₖ r_k)^α`, `M = |κ|`. -/
theorem sum_rpow_le_card_rpow_mul {κ : Type*} [Fintype κ] (hd : 2 ≤ d) (r : κ → ℝ)
    (hr : ∀ k, 0 ≤ r k) :
    ∑ k, r k ^ Dim.alpha d ≤ (Fintype.card κ : ℝ) ^ (1 / (d : ℝ)) * (∑ k, r k) ^ Dim.alpha d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hc := Real.HolderConjugate.conjExponent (p := (d : ℝ)) (by linarith)
  have hq : Real.conjExponent (d : ℝ) = 1 / Dim.alpha d := by
    rw [Real.conjExponent, Dim.alpha_def]; field_simp
  rw [hq] at hc
  have h := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset κ) (fun _ => (1 : ℝ))
    (fun k => r k ^ Dim.alpha d) hc
  have hα := Dim.alpha_pos hd
  simp only [one_mul, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  have e : ∀ k, |r k ^ Dim.alpha d| ^ (1 / Dim.alpha d) = r k := by
    intro k
    rw [abs_of_nonneg (Real.rpow_nonneg (hr k) _), ← Real.rpow_mul (hr k)]
    rw [mul_one_div_cancel hα.ne']; simp
  simp only [e] at h
  rw [one_div_one_div] at h
  exact h

/-- Constant bookkeeping: with `a = √d s (2d/(d-1)) M^(1/d)`,
`α^(d-1) a^d/(d γ^(d-1)) = 2^d d^(d/2) s^d M / ((d-1) γ^(d-1))`. -/
theorem sa_constant_eq (hd : 2 ≤ d) {s γ M : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ) (hM : 0 ≤ M) :
    Dim.alpha d ^ (d - 1) *
        (Real.sqrt d * s * (2 * d / ((d : ℝ) - 1)) * M ^ (1 / (d : ℝ))) ^ d / (d * γ ^ (d - 1)) =
      2 ^ d * Real.sqrt d ^ d / ((d : ℝ) - 1) * s ^ d * M / γ ^ (d - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hMd : (M ^ (1 / (d : ℝ))) ^ d = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM, one_div_mul_cancel hdpos.ne']; simp
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : (1 : ℝ) ≤ n := by push_cast at hd'; linarith
  rw [Dim.alpha_def]
  simp only [Nat.add_sub_cancel]
  push_cast at *
  have hn1 : ((n : ℝ) + 1 - 1) = n := by ring
  rw [hn1] at *
  rw [mul_pow, mul_pow, mul_pow, hMd, div_pow, div_pow, mul_pow]
  have : (n : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

section Aux

open Dim.TGAux

variable {ι κ : Type*}

/-- Path cost of a list of indices. -/
def pcI (y : ι → Dim.Pt d) (l : List ι) : ℝ := pc (l.map y)

/-- Runs: nonempty, each of a single class. -/
def Uni (c : ι → κ) (runs : List (List ι)) : Prop :=
  ∀ R ∈ runs, R ≠ [] ∧ ∃ k, ∀ i ∈ R, c i = k

lemma decomp (y : ι → Dim.Pt d) (c : ι → κ) {γ : ℝ}
    (hsep : ∀ i j, c i ≠ c j → γ ≤ Dim.euclidDist (y i) (y j)) :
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
          · have h1 : pcI y (a :: b' :: R0') = Dim.euclidDist (y a) (y b') + pcI y (b' :: R0') := rfl
            have h2 : ∀ t' : List ι, pcI y (a :: b' :: t') =
                Dim.euclidDist (y a) (y b') + pcI y (b' :: t') := fun _ => rfl
            have h3 := hcost
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one] at h3 ⊢
            rw [h2 t, h1]
            nlinarith [Dim.euclidDist_nonneg (y a) (y b')]
        · refine ⟨[a] :: (b' :: R0') :: rest, ?_, ?_, ?_⟩
          · intro R hR
            rcases List.mem_cons.1 hR with rfl | hR
            · exact ⟨by simp, c a, by simp⟩
            · exact hU R hR
          · simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl ⊢
            simp [hfl.2]
          · have h2 : ∀ t' : List ι, pcI y (a :: b' :: t') =
                Dim.euclidDist (y a) (y b') + pcI y (b' :: t') := fun _ => rfl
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

lemma tourOn_le_cc [DecidableEq κ] (y : ι → Dim.Pt d) (c : ι → κ) (k : κ) [Fintype ι]
    (Q : List ι) (hQ : Q.Nodup) (hmem : ∀ i, i ∈ Q ↔ c i = k) (l : List (Dim.Pt d))
    (hl : l.Perm (Q.map y)) :
    Dim.euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤ cc l := by
  let e : Fin Q.length ≃ {i // c i = k} := Equiv.ofBijective
    (fun r => ⟨Q.get r, (hmem _).1 (List.get_mem _ _)⟩) (by
      constructor
      · intro r r' h
        simp only [Subtype.mk.injEq] at h
        exact (List.Nodup.get_inj_iff hQ).1 h
      · rintro ⟨i, hi⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.1 ((hmem i).2 hi)
        exact ⟨r, Subtype.ext hr⟩)
  have h1 := Dim.euclidTourLengthOn_comp_equiv e (fun i : {i // c i = k} => y i)
  rw [← h1, Dim.euclidTourLengthOn_fin]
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

lemma exists_opt_list [Fintype ι] (y : ι → Dim.Pt d) :
    ∃ P : List ι, P.Nodup ∧ (∀ i, i ∈ P) ∧ cc (P.map y) = Dim.euclidTourLengthOn y := by
  let e := Fintype.equivFin ι
  obtain ⟨σ, hσ⟩ := Dim.exists_optimal_euclidTour (fun k : Fin (Fintype.card ι) => y (e.symm k))
  refine ⟨(List.ofFn σ).map e.symm, ?_, ?_, ?_⟩
  · exact (List.nodup_ofFn.2 σ.injective).map e.symm.injective
  · intro i
    simp only [List.mem_map, List.mem_ofFn]
    exact ⟨e i, ⟨σ.symm (e i), by simp⟩, by simp⟩
  · rw [List.map_map, List.map_ofFn, cc_ofFn]
    unfold Dim.euclidTourLengthOn
    rw [← hσ]
    rfl

lemma cc_cons_eq (a : Dim.Pt d) (s : List (Dim.Pt d)) : cc (a :: s) = pc (a :: s) + Dim.euclidDist (s.getLastD a) a := by
  have := pc_append a s a []
  simp only [cc]
  rw [this]; simp [pc]


/-- **D-SA_d (separated superadditivity).**  Labels `c : ι → κ` (`M = |κ|` classes), each class in a cube of
side `s ≥ 0`, points of different classes `≥ γ > 0` apart. -/
theorem sum_tour_le_tour_add_of_separated (hd : 2 ≤ d) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (y : ι → Dim.Pt d) (c : ι → κ) {s γ : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ)
    (hbox : ∀ k : κ, ∃ a : Dim.Pt d, ∀ i, c i = k → ∀ j, y i j ∈ Icc (a j) (a j + s))
    (hsep : ∀ i j, c i ≠ c j → γ ≤ Dim.euclidDist (y i) (y j)) :
    ∑ k : κ, Dim.euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      Dim.euclidTourLengthOn y +
        2 ^ d * Real.sqrt d ^ d / ((d : ℝ) - 1) * s ^ d * (Fintype.card κ : ℝ) / γ ^ (d - 1) +
          Real.sqrt d * s * (Fintype.card κ : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hextra : 0 ≤ 2 ^ d * Real.sqrt d ^ d / ((d : ℝ) - 1) * s ^ d * (Fintype.card κ : ℝ) / γ ^ (d - 1) +
      Real.sqrt d * s * (Fintype.card κ : ℝ) := by positivity
  have hL0 : 0 ≤ Dim.euclidTourLengthOn y := by
    unfold Dim.euclidTourLengthOn; exact Dim.euclidTourLength_nonneg _
  by_cases hdiff : ∃ i j, c i ≠ c j
  swap
  · push Not at hdiff
    by_cases hne : Nonempty ι
    · obtain ⟨i0⟩ := hne
      rw [Finset.sum_eq_single (c i0)]
      · have e := Dim.euclidTourLengthOn_comp_equiv
          (Equiv.subtypeUnivEquiv (p := fun i => c i = c i0) (fun i => hdiff i i0)) y
        have h2 : (fun i : {i // c i = c i0} => y i) =
            y ∘ (Equiv.subtypeUnivEquiv (p := fun i => c i = c i0) (fun i => hdiff i i0)) := rfl
        rw [h2, e]; linarith
      · intro k _ hk
        have : IsEmpty {i // c i = k} := ⟨fun ⟨i, hi⟩ => hk (hi.symm.trans (hdiff i i0))⟩
        exact Dim.euclidTourLengthOn_isEmpty _
      · simp
    · have : IsEmpty ι := not_nonempty_iff.1 hne
      have : ∀ k : κ, Dim.euclidTourLengthOn (fun i : {i // c i = k} => y i) = 0 :=
        fun k => Dim.euclidTourLengthOn_isEmpty _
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
  have hcc' : cc ((z :: w).map y) = Dim.euclidTourLengthOn y := by
    rw [← hcc, hP, hsplit]
    have := cc_rotate_eq ((u.map y) ++ [y x]) (y z) (v.map y)
    simp only [hw, List.map_cons, List.map_append, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] at this ⊢
    rw [← this]
  have hwrap : pcI y (z :: w) + γ ≤ Dim.euclidTourLengthOn y := by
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
  have hper : ∀ k : κ, Dim.euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      ((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).map (pcI y)).sum +
      Real.sqrt d * s * (2 * d / ((d : ℝ) - 1) *
        (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ) ^ Dim.alpha d + 1) := by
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
      rw [Dim.euclidTourLengthOn_isEmpty, hnil]
      simp
      positivity
    · obtain ⟨a0, ha0⟩ := hbox k
      have hrkU : ∀ R ∈ rk, R ∈ runs ∧ ∀ i ∈ R, c i = k := by
        intro R hR
        rw [hrk, List.mem_filter] at hR
        exact ⟨hR.1, by simpa using hR.2⟩
      obtain ⟨l, hlperm, hlcc⟩ := exists_closing hd a0 hs (rk.map (List.map y))
        (by simpa using hnil)
        (by
          intro R' hR'
          obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hR'
          have := (hU R (hrkU R hR).1).1
          simpa using this)
        (by
          intro R' hR' p hp j
          obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hR'
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
          exact ha0 i ((hrkU R hR).2 i hi) j)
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
  set c0 : ℝ := 2 * d / ((d : ℝ) - 1) with hc0
  have hper2 : ∀ k : κ, Dim.euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      ((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).map (pcI y)).sum +
      Real.sqrt d * s * c0 * (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ) ^ Dim.alpha d +
      Real.sqrt d * s := by
    intro k
    have := hper k
    linarith
  refine (Finset.sum_le_sum (fun k _ => hper2 k)).trans ?_
  have hpm := sum_rpow_le_card_rpow_mul (κ := κ) hd
    (fun k => (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ))
    (fun k => Nat.cast_nonneg _)
  rw [hsumR] at hpm
  have hopt := rpow_mul_le_linear_add hd (a := Real.sqrt d * s * c0 * (Fintype.card κ : ℝ) ^ (1 / (d : ℝ)))
    (K := (runs.length : ℝ)) (γ := γ) (by positivity) (Nat.cast_nonneg _) hγ
  have hconst := sa_constant_eq hd hs hγ (Nat.cast_nonneg (Fintype.card κ))
  have hsum1 : ∑ k : κ, Real.sqrt d * s * c0 *
      (((runs.filter (fun R => decide (∀ i ∈ R, c i = k))).length : ℕ) : ℝ) ^ Dim.alpha d ≤
      Real.sqrt d * s * c0 * ((Fintype.card κ : ℝ) ^ (1 / (d : ℝ)) * (runs.length : ℝ) ^ Dim.alpha d) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hpm (by positivity)
  simp only [Finset.sum_add_distrib, hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hw1 : (runs.map (pcI y)).sum + γ * ((runs.length : ℝ) - 1) ≤ pcI y (z :: w) := hcost
  rw [← hc0] at hconst
  nlinarith

end Aux

end

end DimDens

end BHHLean
