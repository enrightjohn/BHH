import BHHLean.TourGeomAux_a

/-!
# Auxiliary lemmas for `exists_closing` (D-PS, greedy pigeonhole path closing)
-/

open Set

namespace BHHLean
namespace Dens
namespace PSAux

open TGAux

noncomputable section

lemma pc_reverse : ∀ l : List Pt, pc l.reverse = pc l
  | [] => rfl
  | [_] => rfl
  | a :: b :: u => by
    have ih := pc_reverse (b :: u)
    obtain ⟨c, w, hcw⟩ : ∃ c w, (b :: u).reverse = c :: w := by
      cases h : (b :: u).reverse with
      | nil => simp at h
      | cons c w => exact ⟨c, w, rfl⟩
    have hlast : w.getLastD c = b := by
      have : ((b :: u).reverse).getLast? = some b := by simp
      rw [hcw] at this
      have h2 : (c :: w).getLastD c = b := by
        rw [List.getLastD_eq_getLast?, this]; rfl
      rwa [List.getLastD_cons] at h2
    have h1 : (a :: b :: u).reverse = (c :: w) ++ [a] := by
      rw [List.reverse_cons, ← hcw]
    rw [h1, pc_append c w a [], ← hcw, ih, hlast, euclidDist_comm]
    simp [pc, add_comm]

/-- The two end slots of a run. -/
def slot (a₀ : Pt) (R : List Pt) (b : Bool) : Pt := if b then R.getLastD a₀ else R.headD a₀

lemma slot_mem (a₀ : Pt) {R : List Pt} (hR : R ≠ []) (b : Bool) : slot a₀ R b ∈ R := by
  cases b
  · simp only [slot, Bool.false_eq_true, if_false]
    cases R with
    | nil => exact absurd rfl hR
    | cons x t => simp
  · simp only [slot, if_true]
    rw [List.getLastD_eq_getLast?]
    obtain ⟨x, hx⟩ : ∃ x, R.getLast? = some x := by
      cases h : R.getLast? with
      | none => simp [List.getLast?_eq_none_iff] at h; exact absurd h hR
      | some x => exact ⟨x, rfl⟩
    rw [hx]; exact List.mem_of_getLast? hx

lemma orient_last (a₀ : Pt) {R : List Pt} (hR : R ≠ []) (b : Bool) :
    ∃ R', R' ≠ [] ∧ R'.Perm R ∧ pc R' = pc R ∧ R'.getLastD a₀ = slot a₀ R b := by
  cases b
  · refine ⟨R.reverse, by simpa using hR, List.reverse_perm _, pc_reverse R, ?_⟩
    simp [slot, List.getLastD_eq_getLast?, List.headD_eq_head?]
  · exact ⟨R, hR, List.Perm.refl _, rfl, by simp [slot]⟩

lemma orient_head (a₀ : Pt) {R : List Pt} (hR : R ≠ []) (b : Bool) :
    ∃ R', R' ≠ [] ∧ R'.Perm R ∧ pc R' = pc R ∧ R'.headD a₀ = slot a₀ R b := by
  cases b
  · exact ⟨R, hR, List.Perm.refl _, rfl, by simp [slot]⟩
  · refine ⟨R.reverse, by simpa using hR, List.reverse_perm _, pc_reverse R, ?_⟩
    simp [slot, List.getLastD_eq_getLast?, List.headD_eq_head?]

lemma pc_append_ne (a₀ : Pt) {A B : List Pt} (hA : A ≠ []) (hB : B ≠ []) :
    pc (A ++ B) = pc A + euclidDist (A.getLastD a₀) (B.headD a₀) + pc B := by
  cases A with
  | nil => exact absurd rfl hA
  | cons x s =>
    cases B with
    | nil => exact absurd rfl hB
    | cons y t =>
      rw [pc_append, List.getLastD_cons]
      rfl

lemma exists_perm_two {α : Type*} [DecidableEq α] (l : List α) (i j : Fin l.length) (hij : i ≠ j) :
    ∃ rest, l.Perm (l[i] :: l[j] :: rest) := by
  induction l with
  | nil => exact i.elim0
  | cons x t ih =>
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    have hij' : i ≠ j := fun h => hij (Fin.ext h)
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij'
    · have hjt : j < t.length := by simpa using hj
      have hm : t[j] ∈ t := List.getElem_mem hjt
      refine ⟨t.erase t[j], ?_⟩
      simpa using (List.perm_cons_erase hm).cons x
    · have hit : i < t.length := by simpa using hi
      have hm : t[i] ∈ t := List.getElem_mem hit
      refine ⟨t.erase t[i], ?_⟩
      exact ((List.perm_cons_erase hm).cons x).trans (List.Perm.swap _ _ _)
    · have hit : i < t.length := by simpa using hi
      have hjt : j < t.length := by simpa using hj
      obtain ⟨rest, hr⟩ := ih ⟨i, hit⟩ ⟨j, hjt⟩ (fun h => hij' (by simpa using h))
      refine ⟨x :: rest, ?_⟩
      exact (hr.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))


/-- The closed square of side `s` at `a`. -/
def box (a : Pt) (s : ℝ) : Set Pt := Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s)

lemma euclidDist_le_of_abs_le {p q : Pt} {δ : ℝ} (hδ : 0 ≤ δ) (h1 : |p.1 - q.1| ≤ δ)
    (h2 : |p.2 - q.2| ≤ δ) : euclidDist p q ≤ Real.sqrt 2 * δ := by
  unfold euclidDist sqDist
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e1 : (p.1 - q.1) ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [abs_le.1 h1]) (by linarith [abs_le.1 h1])
  have e2 : (p.2 - q.2) ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [abs_le.1 h2]) (by linarith [abs_le.1 h2])
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

lemma euclidDist_le_box {a : Pt} {s : ℝ} {p q : Pt} (hp : p ∈ box a s) (hq : q ∈ box a s) :
    euclidDist p q ≤ Real.sqrt 2 * s := by
  obtain ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩⟩ := hp
  obtain ⟨⟨hq1, hq1'⟩, ⟨hq2, hq2'⟩⟩ := hq
  have hs : 0 ≤ s := by linarith
  exact euclidDist_le_of_abs_le hs (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩)

lemma idx_bounds (g : ℕ) (hg : 1 ≤ g) (t : ℝ) (h0 : 0 ≤ t) (hg' : t ≤ g) :
    ((min (g - 1) ⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ ((min (g - 1) ⌊t⌋₊ : ℕ) : ℝ) + 1 := by
  constructor
  · exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le h0)
  · rcases min_choice (g - 1) ⌊t⌋₊ with h | h
    · rw [h]
      have : ((g - 1 : ℕ) : ℝ) + 1 = g := by
        rw [Nat.cast_sub hg]; simp
      linarith
    · rw [h]; exact (Nat.lt_floor_add_one t).le

lemma coord_close (c s : ℝ) (g : ℕ) (hg : 1 ≤ g) (hs : 0 ≤ s) (x y : ℝ)
    (hx : x ∈ Icc c (c + s)) (hy : y ∈ Icc c (c + s))
    (h : min (g - 1) ⌊(x - c) * g / s⌋₊ = min (g - 1) ⌊(y - c) * g / s⌋₊) :
    |x - y| ≤ s / g := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have : x = c := le_antisymm (by linarith [hx.2]) hx.1
    have : y = c := le_antisymm (by linarith [hy.2]) hy.1
    simp [*]
  · have key : ∀ u ∈ Icc c (c + s), 0 ≤ (u - c) * g / s ∧ (u - c) * g / s ≤ g := by
      intro u hu
      refine ⟨by have := hu.1; positivity, ?_⟩
      rw [div_le_iff₀ hpos]
      nlinarith [hu.2]
    obtain ⟨hx1, hx2⟩ := idx_bounds g hg _ (key x hx).1 (key x hx).2
    obtain ⟨hy1, hy2⟩ := idx_bounds g hg _ (key y hy).1 (key y hy).2
    rw [h] at hx1 hx2
    have h1 : |(x - c) * g / s - (y - c) * g / s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : (x - c) * g / s - (y - c) * g / s = (x - y) * g / s := by ring
    rw [h2, abs_div, abs_mul, abs_of_pos hg0, abs_of_pos hpos, div_le_one hpos] at h1
    rw [le_div_iff₀ hg0]
    linarith

lemma Nat_sqrt_small : Nat.sqrt 1 = 1 ∧ Nat.sqrt 2 = 1 ∧ Nat.sqrt 3 = 1 :=
  ⟨(Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm, (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm,
    (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm⟩

/-- The cumulated merge cost. -/
def F (k : ℕ) : ℝ := ∑ u ∈ Finset.range k, 1 / (Nat.sqrt (u + 1) : ℝ)

lemma F_succ (k : ℕ) : F (k + 1) = F k + 1 / (Nat.sqrt (k + 1) : ℝ) := by
  simp [F, Finset.sum_range_succ]

lemma F_step (k : ℕ) (hk : 3 ≤ k) :
    1 / (Nat.sqrt (k + 1) : ℝ) ≤ 3 * Real.sqrt ((k : ℝ) + 1 + 1) - 3 * Real.sqrt ((k : ℝ) + 1) := by
  set t := Nat.sqrt (k + 1) with ht
  have ht2 : 2 ≤ t := Nat.le_sqrt.2 (by omega)
  have hlt : k + 1 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (k + 1)
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hlt' : ((k : ℝ) + 1 + 1) ≤ ((t : ℝ) + 1) ^ 2 := by
    have : k + 1 + 1 ≤ (t + 1) * (t + 1) := hlt
    have h' : ((k + 1 + 1 : ℕ) : ℝ) ≤ (((t + 1) * (t + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; nlinarith
  set u := Real.sqrt ((k : ℝ) + 1) with hu
  set v := Real.sqrt ((k : ℝ) + 1 + 1) with hv
  have hu2 : u ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = (k : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hvle : v ≤ (t : ℝ) + 1 := by
    rw [hv]; exact Real.sqrt_le_iff.2 ⟨by positivity, hlt'⟩
  have huv : u ≤ v := by nlinarith
  have hule : u ≤ (t : ℝ) + 1 := huv.trans hvle
  have hprod : (v - u) * (v + u) = 1 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma F_le_aux (k : ℕ) (hk : 3 ≤ k) : F k ≤ 3 * Real.sqrt ((k : ℝ) + 1) - 3 := by
  obtain ⟨h1, h2, h3⟩ := Nat_sqrt_small
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  induction k, hk using Nat.le_induction with
  | base =>
    have : F 3 = 3 := by
      simp [F, Finset.sum_range_succ, h1, h2, h3]; norm_num
    rw [this]; norm_num [s4]
  | succ k hk ih =>
    rw [F_succ]
    have := F_step k hk
    push_cast
    linarith

lemma F_le (k : ℕ) : F k ≤ 3 * Real.sqrt ((k : ℝ) + 1) - 3 := by
  obtain ⟨h1, h2, h3⟩ := Nat_sqrt_small
  have s2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s3 : (5 : ℝ) / 3 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  by_cases hk : k < 3
  · interval_cases k
    · simp [F]
    · simp [F, h1]; norm_num; linarith
    · simp [F, Finset.sum_range_succ, h1, h2]; norm_num; linarith
  · exact F_le_aux k (by omega)

lemma merge_step (a : Pt) (s : ℝ) (hs : 0 ≤ s) (runs : List (List Pt)) (k : ℕ)
    (hlen : runs.length = k + 2) (hR : ∀ R ∈ runs, R ≠ [])
    (hbox : ∀ p ∈ runs.flatten, p ∈ box a s) :
    ∃ runs' : List (List Pt), runs'.length = k + 1 ∧ (∀ R ∈ runs', R ≠ []) ∧
      runs'.flatten.Perm runs.flatten ∧
      (runs'.map pc).sum ≤ (runs.map pc).sum + Real.sqrt 2 * s / (Nat.sqrt (k + 1) : ℕ) := by
  classical
  set g := Nat.sqrt (k + 1) with hgdef
  have hg1 : 1 ≤ g := Nat.sqrt_pos.2 (by omega)
  have hgg : g * g ≤ k + 1 := Nat.sqrt_le (k + 1)
  let sp : Fin runs.length × Bool → Pt := fun x => slot a (runs[x.1]) x.2
  have hsp_box : ∀ x, sp x ∈ box a s := fun x =>
    hbox _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, slot_mem a (hR _ (List.getElem_mem _)) x.2⟩)
  let idx : ℝ → ℝ → ℕ := fun c v => min (g - 1) ⌊(v - c) * g / s⌋₊
  let f : Fin runs.length × Bool → ℕ × ℕ := fun x => (idx a.1 (sp x).1, idx a.2 (sp x).2)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin runs.length × Bool)),
      f x ∈ Finset.range g ×ˢ Finset.range g := by
    intro x _
    simp only [Finset.mem_product, Finset.mem_range, f, idx]
    exact ⟨lt_of_le_of_lt (min_le_left _ _) (by omega), lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  have hcard : (Finset.range g ×ˢ Finset.range g).card * 2 <
      (Finset.univ : Finset (Fin runs.length × Bool)).card := by
    simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    nlinarith
  obtain ⟨y, hy, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  set F := Finset.filter (fun x => f x = y) Finset.univ with hF
  have hdiff : ∃ x1 ∈ F, ∃ x2 ∈ F, x1.1 ≠ x2.1 := by
    by_contra hcon
    push Not at hcon
    have : F.card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
      intro x1 hx1 x2 hx2 h
      exact Prod.ext (hcon x1 hx1 x2 hx2) h
    simp at this; omega
  obtain ⟨x1, hx1, x2, hx2, hne⟩ := hdiff
  have e1 : f x1 = y := (Finset.mem_filter.1 hx1).2
  have e2 : f x2 = y := (Finset.mem_filter.1 hx2).2
  have e12 : f x1 = f x2 := e1.trans e2.symm
  have hd : euclidDist (sp x1) (sp x2) ≤ Real.sqrt 2 * s / g := by
    have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
    have c1 := coord_close a.1 s g hg1 hs _ _ (hsp_box x1).1 (hsp_box x2).1
      (congrArg Prod.fst e12)
    have c2 := coord_close a.2 s g hg1 hs _ _ (hsp_box x1).2 (hsp_box x2).2
      (congrArg Prod.snd e12)
    have := euclidDist_le_of_abs_le (div_nonneg hs hgpos.le) c1 c2
    calc _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨rest, hperm⟩ := exists_perm_two runs x1.1 x2.1 (fun h => hne (by simpa using h))
  have hRi : runs[x1.1] ≠ [] := hR _ (List.getElem_mem _)
  have hRj : runs[x2.1] ≠ [] := hR _ (List.getElem_mem _)
  obtain ⟨A', hA'ne, hA'p, hA'pc, hA'last⟩ := orient_last a hRi x1.2
  obtain ⟨B', hB'ne, hB'p, hB'pc, hB'head⟩ := orient_head a hRj x2.2
  have hlenp := hperm.length_eq
  simp only [List.length_cons] at hlenp
  refine ⟨(A' ++ B') :: rest, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · intro R hRm
    rcases List.mem_cons.1 hRm with rfl | h
    · simp [hA'ne]
    · exact hR R (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  · refine List.Perm.trans ?_ hperm.flatten.symm
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (hA'p.append hB'p).append (List.Perm.refl _)
  · have hsum : (runs.map pc).sum = pc runs[x1.1] + pc runs[x2.1] + (rest.map pc).sum := by
      rw [(hperm.map pc).sum_eq]; simp [add_assoc]
    have hpc := pc_append_ne a hA'ne hB'ne
    rw [hA'last, hB'head] at hpc
    simp only [List.map_cons, List.sum_cons]
    rw [hpc, hA'pc, hB'pc, hsum]
    have : euclidDist (slot a runs[x1.1] x1.2) (slot a runs[x2.1] x2.2) ≤ Real.sqrt 2 * s / g := hd
    linarith

lemma merge_all (a : Pt) (s : ℝ) (hs : 0 ≤ s) : ∀ (k : ℕ) (runs : List (List Pt)),
    runs.length = k + 1 → (∀ R ∈ runs, R ≠ []) → (∀ p ∈ runs.flatten, p ∈ box a s) →
    ∃ R : List Pt, R.Perm runs.flatten ∧ pc R ≤ (runs.map pc).sum + Real.sqrt 2 * s * PSAux.F k := by
  intro k
  induction k with
  | zero =>
    intro runs hlen _ _
    obtain ⟨R, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact ⟨R, by simp, by simp [F]⟩
  | succ k ih =>
    intro runs hlen hR hbox
    obtain ⟨runs', hl', hR', hp', hc'⟩ := merge_step a s hs runs k (by omega) hR hbox
    obtain ⟨R, hRp, hRc⟩ := ih runs' hl' hR' (fun p hp => hbox p (hp'.subset hp))
    refine ⟨R, hRp.trans hp', ?_⟩
    rw [F_succ]
    have : Real.sqrt 2 * s * (F k + 1 / (Nat.sqrt (k + 1) : ℝ)) =
        Real.sqrt 2 * s * F k + Real.sqrt 2 * s / (Nat.sqrt (k + 1) : ℕ) := by
      push_cast; ring
    linarith

theorem closing_main (a : Pt) (s : ℝ) (runs : List (List Pt)) (hne : runs ≠ [])
    (hR : ∀ R ∈ runs, R ≠ [])
    (hbox : ∀ R ∈ runs, ∀ p ∈ R, p ∈ Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s)) :
    ∃ l : List Pt, l.Perm runs.flatten ∧
      cc l ≤ (runs.map pc).sum + Real.sqrt 2 * s * (3 * Real.sqrt (runs.length : ℝ) + 1) := by
  have hbox' : ∀ p ∈ runs.flatten, p ∈ box a s := fun p hp => by
    obtain ⟨R, hRm, hpR⟩ := List.mem_flatten.1 hp
    exact hbox R hRm p hpR
  obtain ⟨R0, hR0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ (hR R0 hR0)
  have hs : 0 ≤ s := by
    have := hbox R0 hR0 p0 hp0
    linarith [this.1.1, this.1.2]
  obtain ⟨k, hk⟩ : ∃ k, runs.length = k + 1 := by
    cases h : runs.length with
    | zero => exact absurd (List.length_eq_zero_iff.1 h) hne
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨R, hRp, hRc⟩ := merge_all a s hs k runs hk hR hbox'
  have hRne : R ≠ [] := by
    intro h
    rw [h] at hRp
    have := hRp.symm.eq_nil
    have hm : p0 ∈ runs.flatten := List.mem_flatten.2 ⟨R0, hR0, hp0⟩
    rw [this] at hm; simp at hm
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hRne
  refine ⟨x :: t, hRp, ?_⟩
  have hmem : ∀ q ∈ x :: t, q ∈ box a s := fun q hq => hbox' q (hRp.subset hq)
  have hcc : cc (x :: t) = pc (x :: t) + euclidDist (t.getLastD x) x := by
    simp only [cc]
    rw [pc_append x t x []]; simp [pc]
  have hlast : t.getLastD x ∈ x :: t := by
    have h := slot_mem x hRne true
    simp only [slot, ite_true, List.getLastD_cons] at h
    exact h
  have hcl := euclidDist_le_box (hmem _ hlast) (hmem x (List.mem_cons_self))
  have hF := F_le k
  have hrk : (runs.length : ℝ) = k + 1 := by exact_mod_cast hk
  rw [hrk]
  have h2 : 0 ≤ Real.sqrt 2 * s := by positivity
  nlinarith

end

end PSAux
end Dens
end BHHLean
