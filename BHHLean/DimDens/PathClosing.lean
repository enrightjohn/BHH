import BHHLean.DimDens.Defs
import BHHLean.Dim.TourGeomAux

/-!
# D-PS_d (path closing), NEW counting (X1 §2.4)  [fork of `Dens.FutureAux_PS`]

Runs `R₁..R_r` (nonempty point lists) in a closed cube of side `s`: some ordering `l` of all their
points has `cc l ≤ ∑ pc Rᵢ + √d s (2d/(d-1) r^α + 1)`  (`pc` path cost, `cc` closed cost,
`Dim.TGAux`).  `d = 2`: `√2 s (4 √r + 1)` (the 2D file has the sharper `3 √r`).

Greedy merge: with `k ≥ 2` runs let `g` = largest integer with `g^d < k` (`g ≥ 1`, `Nat.find`, no real
roots).  Cut the cube into `g^d` subcubes of side `s/g` (index `Fin d → Fin g`); `2k > 2 g^d` slots
(2 per run: head and last, a singleton has both at one point), so by pigeonhole
(`Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to`) one subcube has `≥ 3` slots; a run owns
`≤ 2`, so two slots `p, q` of different runs lie there, `|pq| ≤ √d s/g`.  Reverse runs as needed and
join through `p, q`: `pc` grows by `|pq|`, `k` drops by one.  `(g+1)^d ≥ k`, `g ≥ 1` give `2g ≥ k^(1/d)`,
so the step costs `≤ 2√d s k^(-1/d)`.  `∑_{u=2}^r u^(-1/d) ≤ r^α/α` (each term
`≤ (u^α - (u-1)^α)/α`, telescopes), `1/α = d/(d-1)`.  The closing edge costs `≤ √d s`.
-/

open Set

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

open Dim.TGAux

/-! ### Helpers (forked from `Dens.FutureAux_PS`) -/

lemma pc_reverse : ∀ l : List (Dim.Pt d), pc l.reverse = pc l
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
    rw [h1, pc_append c w a [], ← hcw, ih, hlast, Dim.euclidDist_comm]
    simp [pc, add_comm]

/-- The two end slots of a run. -/
def slot (a₀ : Dim.Pt d) (R : List (Dim.Pt d)) (b : Bool) : Dim.Pt d :=
  if b then R.getLastD a₀ else R.headD a₀

lemma slot_mem (a₀ : Dim.Pt d) {R : List (Dim.Pt d)} (hR : R ≠ []) (b : Bool) : slot a₀ R b ∈ R := by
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

lemma orient_last (a₀ : Dim.Pt d) {R : List (Dim.Pt d)} (hR : R ≠ []) (b : Bool) :
    ∃ R', R' ≠ [] ∧ R'.Perm R ∧ pc R' = pc R ∧ R'.getLastD a₀ = slot a₀ R b := by
  cases b
  · refine ⟨R.reverse, by simpa using hR, List.reverse_perm _, pc_reverse R, ?_⟩
    simp [slot, List.getLastD_eq_getLast?, List.headD_eq_head?]
  · exact ⟨R, hR, List.Perm.refl _, rfl, by simp [slot]⟩

lemma orient_head (a₀ : Dim.Pt d) {R : List (Dim.Pt d)} (hR : R ≠ []) (b : Bool) :
    ∃ R', R' ≠ [] ∧ R'.Perm R ∧ pc R' = pc R ∧ R'.headD a₀ = slot a₀ R b := by
  cases b
  · exact ⟨R, hR, List.Perm.refl _, rfl, by simp [slot]⟩
  · refine ⟨R.reverse, by simpa using hR, List.reverse_perm _, pc_reverse R, ?_⟩
    simp [slot, List.getLastD_eq_getLast?, List.headD_eq_head?]

lemma pc_append_ne (a₀ : Dim.Pt d) {A B : List (Dim.Pt d)} (hA : A ≠ []) (hB : B ≠ []) :
    pc (A ++ B) = pc A + Dim.euclidDist (A.getLastD a₀) (B.headD a₀) + pc B := by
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

lemma euclidDist_le_of_abs_le {p q : Dim.Pt d} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |p i - q i| ≤ δ) :
    Dim.euclidDist p q ≤ Real.sqrt d * δ := by
  unfold Dim.euclidDist Dim.sqDist
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : ∀ i, (p i - q i) ^ 2 ≤ δ ^ 2 := fun i =>
    sq_le_sq' (by linarith [abs_le.1 (h i)]) (by linarith [abs_le.1 (h i)])
  calc ∑ i, (p i - q i) ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ => e i
    _ = (Real.sqrt d * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; simp [mul_comm]

lemma euclidDist_le_box {a : Dim.Pt d} {s : ℝ} (hs : 0 ≤ s) {p q : Dim.Pt d} (hp : ∀ i, p i ∈ Icc (a i) (a i + s))
    (hq : ∀ i, q i ∈ Icc (a i) (a i + s)) : Dim.euclidDist p q ≤ Real.sqrt d * s := by
  exact euclidDist_le_of_abs_le hs fun i =>
    abs_le.2 ⟨by linarith [(hp i).1, (hp i).2, (hq i).1, (hq i).2],
      by linarith [(hp i).1, (hp i).2, (hq i).1, (hq i).2]⟩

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

/-- Largest `g` with `g^d < k`: `1 ≤ g`, `g^d < k ≤ (g+1)^d` (`k ≥ 2`, `d ≥ 1`). -/
theorem exists_pigeon_g (hd : 1 ≤ d) {k : ℕ} (hk : 2 ≤ k) :
    ∃ g : ℕ, 1 ≤ g ∧ g ^ d < k ∧ k ≤ (g + 1) ^ d := by
  classical
  have hex : ∃ g : ℕ, k ≤ (g + 1) ^ d :=
    ⟨k, (Nat.le_succ k).trans (Nat.le_self_pow (by omega) (k + 1))⟩
  have hspec := Nat.find_spec hex
  set g := Nat.find hex with hg
  have hg1 : 1 ≤ g := by
    by_contra h
    have : g = 0 := by omega
    rw [this] at hspec; simp at hspec; omega
  refine ⟨g, hg1, ?_, hspec⟩
  have := Nat.find_min hex (m := g - 1) (by omega)
  rw [Nat.sub_add_cancel hg1] at this
  omega

/-- `k^(1/d) ≤ g + 1 ≤ 2 g` for `g` as above (`k ≥ 2`; false for `k = 0` since `0^(-x) = 0`), i.e. `(k:ℝ)^(-(1/d)) * 2 ≥ 1/g`. -/
theorem inv_g_le (hd : 1 ≤ d) {k g : ℕ} (hg : 1 ≤ g) (hk1 : 2 ≤ k) (hk : k ≤ (g + 1) ^ d) :
    1 / (g : ℝ) ≤ 2 * (k : ℝ) ^ (-(1 / (d : ℝ))) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (k : ℝ) ≤ (2 * g : ℝ) ^ d := by
    have : (k : ℝ) ≤ ((g : ℝ) + 1) ^ d := by exact_mod_cast hk
    refine this.trans (pow_le_pow_left₀ (by positivity) (by
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg
      linarith) d)
  have h2 : (k : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * g := by
    calc (k : ℝ) ^ (1 / (d : ℝ)) ≤ ((2 * g : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow hk0.le h1 (by positivity)
      _ = 2 * g := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd0.ne',
          Real.rpow_one]
  have hx : 0 < (k : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hk0 _
  rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv, div_le_div_iff₀ hg0 hx]
  linarith

/-- `∑_{u=2}^r u^(-1/d) ≤ r^α / α` (`α = (d-1)/d`). -/
theorem sum_rpow_neg_le (hd : 2 ≤ d) (r : ℕ) :
    ∑ u ∈ Finset.Icc 2 r, (u : ℝ) ^ (-(1 / (d : ℝ))) ≤ (r : ℝ) ^ Dim.alpha d / Dim.alpha d := by
  have hα := Dim.alpha_pos hd
  have hα1 := Dim.alpha_lt_one (d := d) (by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hαe : Dim.alpha d = 1 - 1 / (d : ℝ) := Dim.alpha_eq_one_sub (by omega)
  induction r with
  | zero =>
    simp; positivity
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    · have hsum : ∑ u ∈ Finset.Icc 2 (n + 1), (u : ℝ) ^ (-(1 / (d : ℝ))) =
          ∑ u ∈ Finset.Icc 2 n, (u : ℝ) ^ (-(1 / (d : ℝ))) + ((n + 1 : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hsum]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((n + 1 : ℕ) : ℝ))
        (p := Dim.alpha d) (by
          rw [le_div_iff₀ (by positivity)]; push_cast; linarith) hα.le hα1.le
      set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
      have hN1 : (1 : ℝ) < N := by rw [hN]; push_cast; linarith
      have hN0 : 0 < N := by linarith
      have hnN : (n : ℝ) = N * (1 + -1 / N) := by
        rw [hN]; push_cast; field_simp; ring
      have hpos : 0 ≤ 1 + -1 / N := by
        have : 1 / N ≤ 1 := (div_le_one hN0).2 hN1.le
        rw [neg_div]; linarith
      have e1 : (n : ℝ) ^ Dim.alpha d = N ^ Dim.alpha d * (1 + -1 / N) ^ Dim.alpha d := by
        rw [hnN, Real.mul_rpow hN0.le hpos]
      have e2 : N ^ (-(1 / (d : ℝ))) = N ^ Dim.alpha d / N := by
        rw [← Real.rpow_sub_one hN0.ne']; congr 1; rw [hαe]; ring
      have hNa : 0 < N ^ Dim.alpha d := Real.rpow_pos_of_pos hN0 _
      have h3 : N ^ Dim.alpha d * (1 + -1 / N) ^ Dim.alpha d ≤
          N ^ Dim.alpha d * (1 + Dim.alpha d * (-1 / N)) := mul_le_mul_of_nonneg_left hb hNa.le
      have h4 : Dim.alpha d * N ^ (-(1 / (d : ℝ))) ≤ N ^ Dim.alpha d - (n : ℝ) ^ Dim.alpha d := by
        rw [e1, e2]
        have : Dim.alpha d * (N ^ Dim.alpha d / N) = N ^ Dim.alpha d * (-(Dim.alpha d * (-1 / N))) := by
          field_simp
          try ring
        rw [this]; linarith
      have h5 : N ^ (-(1 / (d : ℝ))) ≤ (N ^ Dim.alpha d - (n : ℝ) ^ Dim.alpha d) / Dim.alpha d := by
        rw [le_div_iff₀ hα]; linarith
      have h6 : (N ^ Dim.alpha d - (n : ℝ) ^ Dim.alpha d) / Dim.alpha d + (n : ℝ) ^ Dim.alpha d / Dim.alpha d
          = N ^ Dim.alpha d / Dim.alpha d := by ring
      linarith

/-- **One greedy merge.**  `k ≥ 2` nonempty runs in a box of side `s`: merge two of them into one
(a permutation of the same points) at path cost `≤ 2√d s k^(-1/d)`. -/
theorem merge_step (hd : 2 ≤ d) (a : Dim.Pt d) {s : ℝ} (hs : 0 ≤ s)
    (runs : List (List (Dim.Pt d))) (hk : 2 ≤ runs.length) (hR : ∀ R ∈ runs, R ≠ [])
    (hbox : ∀ R ∈ runs, ∀ p ∈ R, ∀ i, p i ∈ Icc (a i) (a i + s)) :
    ∃ runs' : List (List (Dim.Pt d)), runs'.length = runs.length - 1 ∧ (∀ R ∈ runs', R ≠ []) ∧
      runs'.flatten.Perm runs.flatten ∧
      (runs'.map Dim.TGAux.pc).sum ≤ (runs.map Dim.TGAux.pc).sum +
        2 * Real.sqrt d * s * (runs.length : ℝ) ^ (-(1 / (d : ℝ))) := by
  classical
  obtain ⟨g, hg1, hgk, hkg⟩ := exists_pigeon_g (by omega : 1 ≤ d) hk
  let sp : Fin runs.length × Bool → Dim.Pt d := fun x => slot a (runs[x.1]) x.2
  have hsp_box : ∀ x i, sp x i ∈ Icc (a i) (a i + s) := fun x =>
    hbox _ (List.getElem_mem _) _ (slot_mem a (hR _ (List.getElem_mem _)) x.2)
  let idx : ℝ → ℝ → Fin g := fun c v =>
    ⟨min (g - 1) ⌊(v - c) * g / s⌋₊, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  let f : Fin runs.length × Bool → (Fin d → Fin g) := fun x i => idx (a i) (sp x i)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin runs.length × Bool)),
      f x ∈ (Finset.univ : Finset (Fin d → Fin g)) := fun _ _ => Finset.mem_univ _
  have hcard : (Finset.univ : Finset (Fin d → Fin g)).card * 2 <
      (Finset.univ : Finset (Fin runs.length × Bool)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega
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
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg1
  have hd : Dim.euclidDist (sp x1) (sp x2) ≤ Real.sqrt d * (s / g) := by
    refine euclidDist_le_of_abs_le (div_nonneg hs hgpos.le) fun i => ?_
    have hi := congrArg Fin.val (congrFun e12 i)
    exact coord_close (a i) s g hg1 hs _ _ (hsp_box x1 i) (hsp_box x2 i) hi
  have hinv := inv_g_le (by omega : 1 ≤ d) hg1 hk hkg
  have hd2 : Dim.euclidDist (sp x1) (sp x2) ≤
      2 * Real.sqrt d * s * (runs.length : ℝ) ^ (-(1 / (d : ℝ))) := by
    refine hd.trans ?_
    have : Real.sqrt d * (s / g) = Real.sqrt d * s * (1 / g) := by ring
    rw [this]
    have h0 : 0 ≤ Real.sqrt d * s := by positivity
    calc Real.sqrt d * s * (1 / g) ≤ Real.sqrt d * s * (2 * (runs.length : ℝ) ^ (-(1 / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinv h0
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
    have : Dim.euclidDist (slot a runs[x1.1] x1.2) (slot a runs[x2.1] x2.2) ≤ _ := hd2
    linarith

/-- Iterating `merge_step` down to one run. -/
theorem merge_all (hd : 2 ≤ d) (a : Dim.Pt d) {s : ℝ} (hs : 0 ≤ s)
    (runs : List (List (Dim.Pt d))) (hne : runs ≠ []) (hR : ∀ R ∈ runs, R ≠ [])
    (hbox : ∀ R ∈ runs, ∀ p ∈ R, ∀ i, p i ∈ Icc (a i) (a i + s)) :
    ∃ l : List (Dim.Pt d), l.Perm runs.flatten ∧ Dim.TGAux.pc l ≤ (runs.map Dim.TGAux.pc).sum +
      2 * Real.sqrt d * s * ∑ u ∈ Finset.Icc 2 runs.length, (u : ℝ) ^ (-(1 / (d : ℝ))) := by
  suffices H : ∀ (k : ℕ) (runs : List (List (Dim.Pt d))), runs.length = k + 1 →
      (∀ R ∈ runs, R ≠ []) → (∀ R ∈ runs, ∀ p ∈ R, ∀ i, p i ∈ Icc (a i) (a i + s)) →
      ∃ l : List (Dim.Pt d), l.Perm runs.flatten ∧ Dim.TGAux.pc l ≤ (runs.map Dim.TGAux.pc).sum +
        2 * Real.sqrt d * s * ∑ u ∈ Finset.Icc 2 (k + 1), (u : ℝ) ^ (-(1 / (d : ℝ))) by
    obtain ⟨k, hk⟩ : ∃ k, runs.length = k + 1 := by
      cases h : runs.length with
      | zero => exact absurd (List.length_eq_zero_iff.1 h) hne
      | succ k => exact ⟨k, rfl⟩
    have := H k runs hk hR hbox
    rwa [hk]
  intro k
  induction k with
  | zero =>
    intro runs hlen _ _
    obtain ⟨R, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact ⟨R, by simp, by simp⟩
  | succ k ih =>
    intro runs hlen hR hbox
    obtain ⟨runs', hl', hR', hp', hc'⟩ := merge_step hd a hs runs (by omega) hR hbox
    obtain ⟨R, hRp, hRc⟩ := ih runs' (by omega) hR' (fun R' hR'm p hp i => by
      obtain ⟨R0, hR0, hp0⟩ := List.mem_flatten.1 (hp'.subset (List.mem_flatten.2 ⟨R', hR'm, hp⟩))
      exact hbox R0 hR0 p hp0 i)
    refine ⟨R, hRp.trans hp', ?_⟩
    rw [hlen] at hc'
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1 + 1)]
    have h0 : 0 ≤ 2 * Real.sqrt d * s := by positivity
    have : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := rfl
    push_cast at hc' ⊢
    nlinarith

/-- **D-PS_d (path closing).**  Nonempty runs `R₁..R_r` (`r ≥ 1`) of points of a closed cube of side
`s ≥ 0`: some ordering `l` of all their points has
`cc l ≤ ∑ᵢ pc Rᵢ + √d s (2d/(d-1) r^α + 1)`. -/
theorem exists_closing (hd : 2 ≤ d) (a : Dim.Pt d) {s : ℝ} (hs : 0 ≤ s)
    (runs : List (List (Dim.Pt d))) (hne : runs ≠ []) (hR : ∀ R ∈ runs, R ≠ [])
    (hbox : ∀ R ∈ runs, ∀ p ∈ R, ∀ i, p i ∈ Icc (a i) (a i + s)) :
    ∃ l : List (Dim.Pt d), l.Perm runs.flatten ∧
      Dim.TGAux.cc l ≤ (runs.map Dim.TGAux.pc).sum +
        Real.sqrt d * s * (2 * d / ((d : ℝ) - 1) * (runs.length : ℝ) ^ Dim.alpha d + 1) := by
  obtain ⟨R, hRp, hRc⟩ := merge_all hd a hs runs hne hR hbox
  have hbox' : ∀ p ∈ runs.flatten, ∀ i, p i ∈ Icc (a i) (a i + s) := fun p hp i => by
    obtain ⟨R0, hR0, hp0⟩ := List.mem_flatten.1 hp
    exact hbox R0 hR0 p hp0 i
  obtain ⟨R0, hR0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ (hR R0 hR0)
  have hRne : R ≠ [] := by
    intro h
    rw [h] at hRp
    have := hRp.symm.eq_nil
    have hm : p0 ∈ runs.flatten := List.mem_flatten.2 ⟨R0, hR0, hp0⟩
    rw [this] at hm; simp at hm
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hRne
  refine ⟨x :: t, hRp, ?_⟩
  have hmem : ∀ q ∈ x :: t, ∀ i, q i ∈ Icc (a i) (a i + s) := fun q hq => hbox' q (hRp.subset hq)
  have hcc : cc (x :: t) = pc (x :: t) + Dim.euclidDist (t.getLastD x) x := by
    simp only [cc]
    rw [pc_append x t x []]; simp [pc]
  have hlast : t.getLastD x ∈ x :: t := by
    have h := slot_mem x hRne true
    simp only [slot, ite_true, List.getLastD_cons] at h
    exact h
  have hcl := euclidDist_le_box hs (hmem _ hlast) (hmem x (List.mem_cons_self))
  have hS := sum_rpow_neg_le hd runs.length
  have hα := Dim.alpha_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hαe : Dim.alpha d = ((d : ℝ) - 1) / d := rfl
  have h0 : 0 ≤ Real.sqrt d * s := by positivity
  have hS' : 2 * Real.sqrt d * s * ∑ u ∈ Finset.Icc 2 runs.length, (u : ℝ) ^ (-(1 / (d : ℝ))) ≤
      Real.sqrt d * s * (2 * d / ((d : ℝ) - 1) * (runs.length : ℝ) ^ Dim.alpha d) := by
    calc _ ≤ 2 * Real.sqrt d * s * ((runs.length : ℝ) ^ Dim.alpha d / Dim.alpha d) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = _ := by rw [hαe]; field_simp
  rw [hcc]
  nlinarith

end

end DimDens

end BHHLean
