import BHHLean.NearestNeighbor

/-!
# Nearest neighbor: the ratio `NN / OPT` is unbounded (layered-ring lower bound)

Hard family (Pritchard, arXiv cs/0702114, App. A; see `docs/proofs/M2_nearest_neighbor.md`, 2.8),
re-indexed by binary digit sums.  Fix `m, k`, `N = 2^m`, ring of `N + 1` positions.  A point is a pair
`(stage σ, position p)` with `σ ≤ k`, `p ≤ N`, and it is present iff `σ = 0` (backbone: every position)
or `pc p + σ ≤ k + 1` (`pc` = number of binary ones; stage `σ ≥ 1` is the paper's layer `L_{k+1-σ}`).
Metric: `d u v = 0` if `u = v`, else `max 1 (ring distance of the positions)`.

* `OPT ≤ n`: visit the points sorted by position (every position is on the backbone, so consecutive
  positions differ by at most 1 and every edge, including the closing edge `N → 0`, has length 1).
* NN order = the points sorted lexicographically by `(σ, p)`; relabelling the points by this order
  makes the NN order the identity *for the smallest-index tie-breaking of `nnNext`*, because the
  intended successor is a nearest unvisited point and has the smallest unvisited index.
  Its cost is `(k+1) (N+1)` (verified numerically); we only formalize `≥ (k+1) N`.
* `n ≤ N + 1 + k (m+2)^k`, so for fixed `k` the ratio tends to `≥ k + 1`.

Numerics (`/tmp/nnlower`, python): for all `m ≤ 10`, `k ≤ m + 3` the order is NN with the
smallest-index rule, `nnCost = (k+1)(N+1)`, the sorted-by-position tour has length `n = OPT`
(exact DP for `n ≤ 14`), and `n ≤ N + 1 + k (m+2)^k`.  E.g. `m = 8, k = 3`: `n = 399`, NN `= 1028`.

Main result `nn_ratio_unbounded`: for every `R` there is a metric instance with `R * OPT < NN`.
The `log n` growth (Pritchard Thm 2.9, `k = ⌊m/4⌋`) needs a binomial-tail estimate and is not stated here.
-/

open Classical

namespace BHHLean

namespace NNLower

/-! ## Binary digit sum -/

/-- Number of ones in the binary expansion. -/
def pc : ℕ → ℕ
  | 0 => 0
  | n + 1 => pc ((n + 1) / 2) + (n + 1) % 2
decreasing_by omega

lemma pc_zero : pc 0 = 0 := by simp [pc]

lemma pc_two_mul (n : ℕ) : pc (2 * n) = pc n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [pc]
  · obtain ⟨j, hj⟩ : ∃ j, 2 * n = j + 1 := ⟨2 * n - 1, by omega⟩
    rw [hj, pc]
    have h1 : (j + 1) / 2 = n := by omega
    have h2 : (j + 1) % 2 = 0 := by omega
    rw [h1, h2]; rfl

lemma pc_two_mul_add_one (n : ℕ) : pc (2 * n + 1) = pc n + 1 := by
  rw [pc]
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 1) % 2 = 1 := by omega
  rw [h1, h2]

lemma pc_two_pow (j : ℕ) : pc (2 ^ j) = 1 := by
  induction j with
  | zero => simpa [pc_zero] using pc_two_mul_add_one 0
  | succ j ih => rw [pow_succ, mul_comm, pc_two_mul, ih]

lemma pc_pos {n : ℕ} (hn : 0 < n) : 1 ≤ pc n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hc : 0 < c := by omega
      rw [pc_two_mul]; exact ih c (by omega) hc
    · rw [pc_two_mul_add_one]; omega

lemma pc_succ_le (n : ℕ) : pc (n + 1) ≤ pc n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [pc_two_mul, pc_two_mul_add_one]
    · have : 2 * c + 1 + 1 = 2 * (c + 1) := by ring
      rw [this, pc_two_mul, pc_two_mul_add_one]
      have := ih c (by omega)
      omega

lemma pc_add_of_lt (x s : ℕ) : ∀ r, r < 2 ^ s → pc (x * 2 ^ s + r) = pc x + pc r := by
  induction s with
  | zero => intro r hr; have : r = 0 := by simpa using hr
            subst this; simp [pc_zero]
  | succ s ih =>
    intro r hr
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' r
    · have h1 : x * 2 ^ (s + 1) + 2 * c = 2 * (x * 2 ^ s + c) := by ring
      rw [h1, pc_two_mul, pc_two_mul, ih c (by rw [pow_succ] at hr; omega)]
    · have h1 : x * 2 ^ (s + 1) + (2 * c + 1) = 2 * (x * 2 ^ s + c) + 1 := by ring
      rw [h1, pc_two_mul_add_one, pc_two_mul_add_one, ih c (by rw [pow_succ] at hr; omega)]
      ring

/-! ## Generic facts about `nnNext` when the labelling is already an NN order -/

section Generic

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

lemma getElem?_finRange' (i : ℕ) : (List.finRange n)[i]? = if h : i < n then some ⟨i, h⟩ else none := by
  by_cases h : i < n
  · rw [List.getElem?_eq_getElem (by simpa using h), dif_pos h]
    simp [List.getElem_finRange]
  · rw [List.getElem?_eq_none (by simpa using h), dif_neg h]

lemma mem_take_finRange (j : Fin n) (p : ℕ) : j ∈ (List.finRange n).take p ↔ j.val < p := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_take] at hi
    split_ifs at hi with h
    · rw [getElem?_finRange'] at hi
      split_ifs at hi with h2
      · have := Option.some.inj hi
        have h3 := congrArg Fin.val this
        simp at h3; omega
  · intro h
    refine ⟨j.val, ?_⟩
    rw [List.getElem?_take, if_pos h, getElem?_finRange', dif_pos j.2]

lemma nnList_eq_take (hn : 0 < n) (x : Fin n → X)
    (hNN : ∀ i j : Fin n, i < j → dist (x i) (x (finRotate n i)) ≤ dist (x i) (x j)) :
    ∀ k, nnList x ⟨0, hn⟩ k = (List.finRange n).take (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp only [nnList]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [List.finRange_succ]
  | succ k ih =>
    show nnList x ⟨0, hn⟩ k ++ (if (nnList x ⟨0, hn⟩ k).toFinset = Finset.univ then [] else
        [nnNext x (nnList x ⟨0, hn⟩ k).toFinset ((nnList x ⟨0, hn⟩ k).getLastD ⟨0, hn⟩)]) = _
    rw [ih]
    by_cases hk : k + 1 < n
    · have hU : ((List.finRange n).take (k + 1)).toFinset ≠ Finset.univ := by
        intro h
        have : (⟨k + 1, hk⟩ : Fin n) ∈ ((List.finRange n).take (k + 1)).toFinset := by
          rw [h]; exact Finset.mem_univ _
        rw [List.mem_toFinset, mem_take_finRange] at this
        simp at this
      rw [if_neg hU]
      have hlast : ((List.finRange n).take (k + 1)).getLastD ⟨0, hn⟩ = ⟨k, by omega⟩ := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
        simp only [List.length_take, List.length_finRange]
        rw [show min (k + 1) n = k + 1 by omega, Nat.add_sub_cancel, List.getElem?_take,
          if_pos (by omega), getElem?_finRange', dif_pos (by omega)]
        rfl
      have hnext : nnNext x ((List.finRange n).take (k + 1)).toFinset ⟨k, by omega⟩ =
          ⟨k + 1, hk⟩ := by
        have hne : (((List.finRange n).take (k + 1)).toFinset)ᶜ.Nonempty := by
          refine ⟨⟨k + 1, hk⟩, ?_⟩
          rw [Finset.mem_compl, List.mem_toFinset, mem_take_finRange]; simp
        have hv := nnNext_mem_compl x (⟨k, by omega⟩ : Fin n) hne
        rw [Finset.mem_compl, List.mem_toFinset, mem_take_finRange] at hv
        set v := nnNext x ((List.finRange n).take (k + 1)).toFinset ⟨k, by omega⟩ with hvdef
        have hk1 : (⟨k + 1, hk⟩ : Fin n) ∈ (((List.finRange n).take (k + 1)).toFinset)ᶜ := by
          rw [Finset.mem_compl, List.mem_toFinset, mem_take_finRange]; simp
        have hmin := nnNext_min x (⟨k, by omega⟩ : Fin n) hne _ hk1
        have hkv : (⟨k, by omega⟩ : Fin n) < v := by
          rw [Fin.lt_def]; simp only; omega
        have hfr : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [Fin.ext_iff, coe_finRotate_of_ne_last (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)]
        have h1 := hNN _ _ hkv
        rw [hfr] at h1
        have hEq : dist (x ⟨k, by omega⟩) (x ⟨k + 1, hk⟩) = dist (x ⟨k, by omega⟩) (x v) :=
          le_antisymm h1 hmin
        have := nnNext_tiebreak x (⟨k, by omega⟩ : Fin n) hne ⟨k + 1, hk⟩ hk1 hEq
        rw [Fin.le_def] at this
        exact Fin.ext (by simp only at this ⊢; omega)
      rw [hlast, hnext]
      conv_rhs => rw [List.take_add_one]
      rw [getElem?_finRange', dif_pos hk]
      simp
    · have hfull : (List.finRange n).take (k + 1) = List.finRange n :=
        List.take_of_length_le (by simp; omega)
      have hU : ((List.finRange n).take (k + 1)).toFinset = Finset.univ := by
        ext j; simp [mem_take_finRange]; omega
      rw [if_pos hU, List.append_nil, hfull, List.take_of_length_le (by simp; omega)]

lemma nnOrder_eq_self (hn : 0 < n) (x : Fin n → X)
    (hNN : ∀ i j : Fin n, i < j → dist (x i) (x (finRotate n i)) ≤ dist (x i) (x j)) (i : Fin n) :
    nnOrder x ⟨0, hn⟩ i = i := by
  unfold nnOrder
  rw [nnList_eq_take hn x hNN, List.take_of_length_le (by simp)]
  have hlen : i.val < (List.finRange n).length := by simp
  rw [List.getD_eq_getElem _ _ hlen]
  simp [List.getElem_finRange]

lemma sum_edges_ge (n' : ℕ) (x : Fin (n' + 1) → X) (ψ : X → ℝ)
    (h : ∀ i : Fin n', ψ (x i.succ) - ψ (x i.castSucc) ≤ dist (x i.castSucc) (x i.succ)) :
    ψ (x (Fin.last n')) - ψ (x 0) ≤ ∑ i : Fin (n' + 1), dist (x i) (x (finRotate (n' + 1) i)) := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin n', finRotate (n' + 1) i.castSucc = i.succ := by
    intro i
    exact finRotate_of_lt i.2
  simp only [h1]
  have h2 : ψ (x (Fin.last n')) - ψ (x 0) =
      ∑ i : Fin n', (ψ (x i.succ) - ψ (x i.castSucc)) := by
    set F : ℕ → ℝ := fun i => if hi : i < n' + 1 then ψ (x ⟨i, hi⟩) else 0 with hF
    have e1 : ∀ i : Fin n', ψ (x i.succ) - ψ (x i.castSucc) = F (i.val + 1) - F i.val := by
      intro i
      simp only [hF, dif_pos (show i.val + 1 < n' + 1 by omega), dif_pos (show i.val < n' + 1 by omega)]
      rfl
    simp only [e1]
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i) n', Finset.sum_range_sub]
    simp only [hF, dif_pos (show n' < n' + 1 by omega), dif_pos (show 0 < n' + 1 by omega)]
    rfl
  rw [h2]
  have : 0 ≤ dist (x (Fin.last n')) (x (finRotate (n' + 1) (Fin.last n'))) := dist_nonneg
  have h3 : ∑ i : Fin n', (ψ (x i.succ) - ψ (x i.castSucc)) ≤ ∑ i : Fin n', dist (x i.castSucc) (x i.succ) :=
    Finset.sum_le_sum fun i _ => h i
  linarith

lemma sum_edges_ge' (hn : 0 < n) (x : Fin n → X) (ψ : X → ℝ)
    (h : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ψ (x ⟨i.val + 1, hi⟩) - ψ (x i) ≤ dist (x i) (x ⟨i.val + 1, hi⟩)) :
    ψ (x ⟨n - 1, by omega⟩) - ψ (x ⟨0, hn⟩) ≤ ∑ i : Fin n, dist (x i) (x (finRotate n i)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact sum_edges_ge n' x ψ (fun i => h i.castSucc (by simp))

lemma finRotate_eq_succ {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    finRotate n i = ⟨i.val + 1, hi⟩ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi'⟩ := i
  exact finRotate_of_lt (by simp only at hi; omega)

lemma finRotate_eq_zero {n : ℕ} (i : Fin n) (hi : ¬ i.val + 1 < n) :
    finRotate n i = ⟨0, by have := i.2; omega⟩ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨i, hi'⟩ := i
  have : i = n' := by simp only at hi; omega
  subst this
  exact finRotate_last'

end Generic

/-! ## The metric space -/

/-- Distance on the ring `ℤ/M` of positions `a, b < M`. -/
def ringDist (M a b : ℕ) : ℕ := min (a - b + (b - a)) (M - (a - b + (b - a)))

/-- A point of the layered ring: stage `σ ≤ k`, position `p ≤ 2^m`. -/
structure LRPt (m k : ℕ) where
  stage : Fin (k + 1)
  pos : Fin (2 ^ m + 1)
  deriving DecidableEq, Fintype

variable {m k : ℕ}

/-- Natural-number valued distance. -/
def lrDistN (u v : LRPt m k) : ℕ :=
  if u = v then 0 else max 1 (ringDist (2 ^ m + 1) u.pos v.pos)

lemma lrDistN_self (u : LRPt m k) : lrDistN u u = 0 := by simp [lrDistN]

lemma lrDistN_comm (u v : LRPt m k) : lrDistN u v = lrDistN v u := by
  unfold lrDistN ringDist
  by_cases h : u = v
  · subst h; simp
  · have h' : ¬ v = u := fun e => h e.symm
    simp only [h, h', ↓reduceIte]
    omega

lemma lrDistN_triangle (u v w : LRPt m k) : lrDistN u w ≤ lrDistN u v + lrDistN v w := by
  by_cases huv : u = v
  · subst huv; simp [lrDistN_self]
  by_cases hvw : v = w
  · subst hvw; simp [lrDistN_self]
  by_cases huw : u = w
  · subst huw; simp [lrDistN_self]
  unfold lrDistN ringDist
  simp only [huv, hvw, huw, ↓reduceIte]
  have h1 := u.pos.2
  have h2 := v.pos.2
  have h3 := w.pos.2
  omega

lemma one_le_lrDistN {u v : LRPt m k} (h : u ≠ v) : 1 ≤ lrDistN u v := by
  unfold lrDistN; simp only [h, ↓reduceIte]; omega

noncomputable instance instMetricSpace (m k : ℕ) : MetricSpace (LRPt m k) where
  dist u v := (lrDistN u v : ℝ)
  dist_self u := by simp [lrDistN_self]
  dist_comm u v := by simp [lrDistN_comm u v]
  dist_triangle u v w := by
    have := lrDistN_triangle u v w
    exact_mod_cast this
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne
    have h1 := one_le_lrDistN hne
    have h2 : (lrDistN u v : ℝ) = 0 := h
    have : lrDistN u v = 0 := by exact_mod_cast h2
    omega

lemma dist_eq_lrDistN (u v : LRPt m k) : dist u v = (lrDistN u v : ℝ) := rfl

lemma one_le_dist {u v : LRPt m k} (h : u ≠ v) : (1 : ℝ) ≤ dist u v := by
  rw [dist_eq_lrDistN]; exact_mod_cast one_le_lrDistN h

/-! ## The point set and its lexicographic order -/

/-- Lexicographic key `(stage, position)`. -/
def lrKey (u : LRPt m k) : ℕ ×ₗ ℕ := toLex (u.stage.val, u.pos.val)

lemma lrKey_injective : Function.Injective (lrKey (m := m) (k := k)) := by
  intro u v h
  have h' : (u.stage.val, u.pos.val) = (v.stage.val, v.pos.val) := toLex.injective h
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := u
  obtain ⟨⟨s', hs'⟩, ⟨p', hp'⟩⟩ := v
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

noncomputable instance instLinearOrder (m k : ℕ) : LinearOrder (LRPt m k) :=
  LinearOrder.lift' lrKey lrKey_injective

lemma lt_iff {u v : LRPt m k} :
    u < v ↔ u.stage.val < v.stage.val ∨ (u.stage.val = v.stage.val ∧ u.pos.val < v.pos.val) := by
  show lrKey u < lrKey v ↔ _
  unfold lrKey
  rw [Prod.Lex.toLex_lt_toLex]

lemma le_iff {u v : LRPt m k} :
    u ≤ v ↔ u.stage.val < v.stage.val ∨ (u.stage.val = v.stage.val ∧ u.pos.val ≤ v.pos.val) := by
  show lrKey u ≤ lrKey v ↔ _
  unfold lrKey
  rw [Prod.Lex.toLex_le_toLex]

/-- Presence rule: backbone (stage `0`) has every position; stage `σ ≥ 1` keeps positions with at
most `k + 1 - σ` binary ones. -/
def lrMem (m k : ℕ) (u : LRPt m k) : Prop :=
  u.stage.val = 0 ∨ pc u.pos.val + u.stage.val ≤ k + 1

/-- The point set (a `Finset` of the finite type `LRPt m k`). -/
noncomputable def lrSet (m k : ℕ) : Finset (LRPt m k) := Finset.univ.filter (lrMem m k)

lemma mem_lrSet {u : LRPt m k} : u ∈ lrSet m k ↔ lrMem m k u := by
  simp [lrSet]

/-- Smallest point of the set: backbone position `0`. -/
def lrBot (m k : ℕ) : LRPt m k := ⟨⟨0, by omega⟩, ⟨0, by positivity⟩⟩

/-- Largest point of the set: stage `k`, position `2^m`. -/
def lrTop (m k : ℕ) : LRPt m k := ⟨⟨k, by omega⟩, ⟨2 ^ m, by omega⟩⟩

lemma bot_mem : lrBot m k ∈ lrSet m k := by
  rw [mem_lrSet]; left; rfl

lemma top_mem : lrTop m k ∈ lrSet m k := by
  rw [mem_lrSet]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · left; simp [lrTop, hk]
  · right; simp only [lrTop, pc_two_pow]; omega

lemma bot_le (u : LRPt m k) : lrBot m k ≤ u := by
  rw [le_iff]; simp only [lrBot]
  rcases Nat.eq_zero_or_pos u.stage.val with h | h
  · right; exact ⟨h.symm, Nat.zero_le _⟩
  · left; exact h

lemma le_top (u : LRPt m k) : u ≤ lrTop m k := by
  rw [le_iff]; simp only [lrTop]
  have := u.stage.2
  rcases (Nat.lt_succ_iff_lt_or_eq.1 this) with h | h
  · left; exact h
  · right; exact ⟨h, by have := u.pos.2; omega⟩

lemma card_pos : 0 < (lrSet m k).card :=
  Finset.card_pos.2 ⟨_, bot_mem⟩

/-- At least two points: positions `0` and `1` of the backbone. -/
lemma two_le_card : 2 ≤ (lrSet m k).card := by
  have h1 : (⟨⟨0, by omega⟩, ⟨1, by have := Nat.one_le_two_pow (n := m); omega⟩⟩ : LRPt m k) ∈
      lrSet m k := by
    rw [mem_lrSet]; left; rfl
  have h0 := bot_mem (m := m) (k := k)
  have hne : lrBot m k ≠ (⟨⟨0, by omega⟩, ⟨1, by have := Nat.one_le_two_pow (n := m); omega⟩⟩ :
      LRPt m k) := by
    intro h
    have := congrArg (fun u : LRPt m k => u.pos.val) h
    simp [lrBot] at this
  have := Finset.card_le_card (show ({lrBot m k, (⟨⟨0, by omega⟩, ⟨1, by
      have := Nat.one_le_two_pow (n := m); omega⟩⟩ : LRPt m k)} : Finset (LRPt m k)) ⊆ lrSet m k from by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1)
  rw [Finset.card_pair hne] at this
  exact this

/-- The instance: points in lexicographic `(stage, position)` order. -/
noncomputable def lrPts (m k : ℕ) (i : Fin (lrSet m k).card) : LRPt m k :=
  (lrSet m k).orderEmbOfFin rfl i

/-- Start vertex: the smallest point. -/
def lrStart (m k : ℕ) : Fin (lrSet m k).card := ⟨0, card_pos⟩

/-! ## The enumeration -/

lemma lrPts_mem (i : Fin (lrSet m k).card) : lrPts m k i ∈ lrSet m k :=
  Finset.orderEmbOfFin_mem _ _ _

lemma lrPts_lt_iff {i j : Fin (lrSet m k).card} : lrPts m k i < lrPts m k j ↔ i < j :=
  ((lrSet m k).orderEmbOfFin rfl).lt_iff_lt

lemma lrPts_injective : Function.Injective (lrPts m k) :=
  ((lrSet m k).orderEmbOfFin rfl).injective

lemma exists_lrPts {t : LRPt m k} (ht : t ∈ lrSet m k) : ∃ j, lrPts m k j = t := by
  have : t ∈ Set.range ((lrSet m k).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact ht
  exact this

/-- `lrPts (i+1)` is the successor of `lrPts i` in the point set. -/
lemma lrPts_succ_le (i : Fin (lrSet m k).card) (hi : i.val + 1 < (lrSet m k).card)
    {t : LRPt m k} (ht : t ∈ lrSet m k) (hlt : lrPts m k i < t) :
    lrPts m k ⟨i.val + 1, hi⟩ ≤ t := by
  obtain ⟨j, rfl⟩ := exists_lrPts ht
  have : i < j := lrPts_lt_iff.1 hlt
  exact ((lrSet m k).orderEmbOfFin rfl).le_iff_le.2 (by
    rw [Fin.le_def]; have := Fin.lt_def.1 this; simp only; omega)

/-! ## Combinatorial core (binary digit sums) -/

/-- **Claims A and B of the paper** (`docs/proofs/M2_nearest_neighbor.md`, 2.8), in terms of `pc`.
`a < b` consecutive among the numbers with `pc ≤ t`, with gap `≥ 2`.  Then `b ≤ 2a` and every `q` with
`pc q < t` is outside `(2a - b, b)`.
Proof sketch: `a + 1` has larger `pc` than `a`, so `a` is even and `pc a = t`; write
`a = c * 2^(v+1) + 2^v` (`2^v` the lowest set bit).  Then `b = a + 2^v = (c+1) * 2^(v+1)`,
`b ≤ 2a` since `a ≥ 2^v`, and every `q ∈ (a - 2^v, b) = (c * 2^(v+1), (c+1) * 2^(v+1))` equals
`c * 2^(v+1) + r` with `0 < r < 2^(v+1)`, hence `pc q = pc c + pc r ≥ pc c + 1 = t`.
(Checked numerically for all `t ≤ 12`, `a, b < 2^13`.) -/
lemma pc_gap {t a b : ℕ} (ht : 1 ≤ t) (ha : pc a ≤ t) (hb : pc b ≤ t) (hab : a + 2 ≤ b)
    (hgap : ∀ q, a < q → q < b → t < pc q) :
    b ≤ 2 * a ∧ ∀ q, pc q + 1 ≤ t → q + b ≤ 2 * a ∨ b ≤ q := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := hgap 1 (by omega) (by omega)
    have h1 : pc 1 = 1 := by simpa using pc_two_pow 0
    omega
  obtain ⟨v, c', hodd, haeq⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  obtain ⟨c, rfl⟩ := hodd
  have hsucc := hgap (a + 1) (by omega) (by omega)
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h1 : a + 1 = 2 * (c + 1) := by rw [haeq]; ring
    have h2 : a = 2 * c + 1 := by rw [haeq]; ring
    have := pc_succ_le c
    rw [h1, pc_two_mul] at hsucc
    rw [h2, pc_two_mul_add_one] at ha
    omega
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  set g := 2 ^ (w + 1) with hg
  have hg2 : 2 ≤ g := by
    rw [hg, pow_succ]; have := Nat.one_le_two_pow (n := w); omega
  have h2g : 2 ^ (w + 1 + 1) = 2 * g := by rw [hg]; ring
  have hae : a = c * (2 * g) + g := by rw [haeq]; ring
  have hpca : pc a = pc c + 1 := by
    have := pc_add_of_lt c (w + 1 + 1) g (by rw [h2g]; omega)
    rw [h2g] at this
    rw [hae, this, hg, pc_two_pow]
  have hpca1 : pc (a + 1) = pc c + 2 := by
    have h1 : a + 1 = c * 2 ^ (w + 1 + 1) + (1 * 2 ^ (w + 1) + 1) := by rw [hae, h2g]; ring
    have h3 : pc (1 * 2 ^ (w + 1) + 1) = 2 := by
      rw [pc_add_of_lt 1 (w + 1) 1 (by omega), show pc 1 = 1 by simpa using pc_two_pow 0]
    rw [h1, pc_add_of_lt c (w + 1 + 1) _ (by rw [h2g]; omega), h3]
  have hpct : pc c + 1 = t := by omega
  -- b = a + g
  have hb1 : b ≤ a + g := by
    by_contra hcon
    have hpc : pc (a + g) ≤ t := by
      have h1 : a + g = (c + 1) * 2 ^ (w + 1 + 1) + 0 := by rw [hae, h2g]; ring
      rw [h1, pc_add_of_lt (c + 1) (w + 1 + 1) 0 (by positivity), pc_zero]
      have := pc_succ_le c
      omega
    have := hgap (a + g) (by omega) (by omega)
    omega
  have hb2 : a + g ≤ b := by
    by_contra hcon
    have h1 : b = c * 2 ^ (w + 1 + 1) + (1 * 2 ^ (w + 1) + (b - a)) := by rw [hae, h2g]; omega
    have h3 : pc (1 * 2 ^ (w + 1) + (b - a)) = 1 + pc (b - a) := by
      rw [pc_add_of_lt 1 (w + 1) (b - a) (by omega), show pc 1 = 1 by simpa using pc_two_pow 0]
    have h4 := pc_pos (show 0 < b - a by omega)
    rw [h1, pc_add_of_lt c (w + 1 + 1) _ (by rw [h2g]; omega), h3] at hb
    omega
  have hbeq : b = a + g := le_antisymm hb1 hb2
  refine ⟨?_, ?_⟩
  · have : g ≤ a := by rw [hae]; nlinarith
    omega
  · intro q hq
    by_contra hcon
    push Not at hcon
    have h1 : q = c * 2 ^ (w + 1 + 1) + (q - c * (2 * g)) := by rw [h2g]; omega
    have h4 := pc_pos (show 0 < q - c * (2 * g) by omega)
    rw [h1, pc_add_of_lt c (w + 1 + 1) _ (by rw [h2g]; omega)] at hq
    omega

/-- Counting `m`-bit numbers with few ones. -/
lemma card_pc_lt_le (m : ℕ) : ∀ t : ℕ,
    ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).card ≤ (m + 1) ^ t := by
  induction m with
  | zero =>
    intro t
    simp only [pow_zero, Finset.range_one]
    calc _ ≤ ({0} : Finset ℕ).card := Finset.card_filter_le _ _
      _ = 1 := rfl
      _ ≤ _ := by simp
  | succ m ih =>
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : (Finset.range (2 ^ (m + 1))).filter (fun p => pc p ≤ 0) ⊆ {0} := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_singleton]
        by_contra h
        have := pc_pos (show 0 < p by omega)
        omega
      simpa using (Finset.card_le_card this)
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hsub : (Finset.range (2 ^ (m + 1))).filter (fun p => pc p ≤ t' + 1) ⊆
          ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t' + 1)).image (fun q => 2 * q) ∪
          ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t')).image (fun q => 2 * q + 1) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' p
        · left
          refine ⟨c, ⟨by rw [pow_succ] at hp; omega, by rw [pc_two_mul] at hp; exact hp.2⟩, by ring⟩
        · right
          refine ⟨c, ⟨by rw [pow_succ] at hp; omega, ?_⟩, by ring⟩
          have := hp.2; rw [pc_two_mul_add_one] at this; omega
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t' + 1)).card +
            ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t')).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ (m + 1) ^ (t' + 1) + (m + 1) ^ t' := add_le_add (ih _) (ih _)
        _ ≤ (m + 1 + 1) ^ (t' + 1) := by
          calc (m + 1) ^ (t' + 1) + (m + 1) ^ t' = (m + 2) * (m + 1) ^ t' := by ring
            _ ≤ (m + 2) * (m + 2) ^ t' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            _ = _ := by ring

lemma card_pc_le (m t : ℕ) :
    ((Finset.range (2 ^ m + 1)).filter (fun p => pc p ≤ t)).card ≤ (m + 2) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : (Finset.range (2 ^ m + 1)).filter (fun p => pc p ≤ 0) ⊆ {0} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_singleton]
      by_contra h
      have := pc_pos (show 0 < p by omega)
      omega
    simpa using (Finset.card_le_card this)
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [Finset.range_add_one, Finset.filter_insert]
    have h1 := card_pc_lt_le m (t' + 1)
    have h2 : ((if pc (2 ^ m) ≤ t' + 1 then insert (2 ^ m) ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t' + 1))
        else (Finset.range (2 ^ m)).filter (fun p => pc p ≤ t' + 1))).card ≤
        ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t' + 1)).card + 1 := by
      split_ifs
      · exact Finset.card_insert_le _ _
      · omega
    have h3 : (m + 1) ^ (t' + 1) + 1 ≤ (m + 2) ^ (t' + 1) := by
      calc (m + 1) ^ (t' + 1) + 1 ≤ (m + 1) ^ (t' + 1) + (m + 1) ^ t' :=
            Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
        _ = (m + 2) * (m + 1) ^ t' := by ring
        _ ≤ (m + 2) * (m + 2) ^ t' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    omega

/-- Size of the instance: backbone `2^m + 1` plus at most `(m+2)^k` points in each of the `k` layers. -/
lemma lr_card_le (m k : ℕ) : (lrSet m k).card ≤ 2 ^ m + 1 + k * (m + 2) ^ k := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := lrSet m k) (t := (Finset.univ : Finset (Fin (k + 1))))
    (f := fun u => u.stage) (fun u _ => Finset.mem_univ _)
  have hc : ∀ σ : Fin (k + 1), ((lrSet m k).filter (fun u => u.stage = σ)).card ≤
      ((Finset.range (2 ^ m + 1)).filter (fun p => σ.val = 0 ∨ pc p + σ.val ≤ k + 1)).card := by
    intro σ
    refine Finset.card_le_card_of_injOn (fun u => u.pos.val) ?_ ?_
    · intro u hu
      simp only [Finset.coe_filter, mem_lrSet, Set.mem_setOf_eq] at hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨by have := u.pos.2; omega, ?_⟩
      rcases hu.1 with h | h
      · left; rw [← hu.2]; exact h
      · right; rw [← hu.2]; exact h
    · intro u hu v hv huv
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hv
      obtain ⟨⟨s1, h1⟩, ⟨p1, hp1⟩⟩ := u
      obtain ⟨⟨s2, h2⟩, ⟨p2, hp2⟩⟩ := v
      have hs : s1 = s2 := by have := hu.2; have := hv.2; simp_all [Fin.ext_iff]
      have hp : p1 = p2 := huv
      subst hs; subst hp; rfl
  rw [hfib, Fin.sum_univ_succ]
  have h0 : ((lrSet m k).filter (fun u => u.stage = 0)).card ≤ 2 ^ m + 1 := by
    refine (hc 0).trans ?_
    calc _ ≤ (Finset.range (2 ^ m + 1)).card := Finset.card_filter_le _ _
      _ = _ := Finset.card_range _
  have h1 : ∀ i : Fin k, ((lrSet m k).filter (fun u => u.stage = i.succ)).card ≤ (m + 2) ^ k := by
    intro i
    refine (hc i.succ).trans ?_
    refine (Finset.card_le_card ?_).trans ((card_pc_le m (k + 1 - (i.succ : Fin (k + 1)).val)).trans ?_)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨hp.1, ?_⟩
      rcases hp.2 with h | h
      · simp at h
      · omega
    · exact pow_le_pow_right₀ (by omega) (by simp)
  have h2 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k)) _ _ (fun i _ => h1 i)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-! ## Nearest-neighbor validity -/

lemma lrDistN_ne {σ a σ' b : ℕ} (hσ : σ < k + 1) (ha : a < 2 ^ m + 1) (hσ' : σ' < k + 1)
    (hb : b < 2 ^ m + 1) (h : ¬ (σ = σ' ∧ a = b)) :
    lrDistN (⟨⟨σ, hσ⟩, ⟨a, ha⟩⟩ : LRPt m k) ⟨⟨σ', hσ'⟩, ⟨b, hb⟩⟩ =
      max 1 (ringDist (2 ^ m + 1) a b) := by
  have hne : (⟨⟨σ, hσ⟩, ⟨a, ha⟩⟩ : LRPt m k) ≠ ⟨⟨σ', hσ'⟩, ⟨b, hb⟩⟩ := by
    intro e
    simp only [LRPt.mk.injEq, Fin.mk.injEq] at e
    exact h e
  unfold lrDistN
  simp only [hne, ↓reduceIte]

/-- Structure of a successor pair `u = (σ, a) < v = (σ', b)` in the point set. -/
lemma lr_succ_cases {σ a σ' b : ℕ} (hσ : σ < k + 1) (ha : a < 2 ^ m + 1) (hσ' : σ' < k + 1)
    (hb : b < 2 ^ m + 1)
    (hu : σ = 0 ∨ pc a + σ ≤ k + 1) (hv : σ' = 0 ∨ pc b + σ' ≤ k + 1)
    (huv : σ < σ' ∨ (σ = σ' ∧ a < b))
    (hsucc : ∀ (τ q : ℕ), τ < k + 1 → q < 2 ^ m + 1 → (τ = 0 ∨ pc q + τ ≤ k + 1) →
      (σ < τ ∨ (σ = τ ∧ a < q)) → (σ' < τ ∨ (σ' = τ ∧ b ≤ q))) :
    (σ' = σ ∧ b = a + 1) ∨
    (σ' = σ ∧ a + 2 ≤ b ∧ 1 ≤ σ ∧ pc a + σ ≤ k + 1 ∧ pc b + σ ≤ k + 1 ∧ b ≤ 2 ^ m ∧
      ∀ q, a < q → q < b → k + 1 < pc q + σ) ∨
    (a = 2 ^ m ∧ σ' = σ + 1 ∧ b = 0) := by
  have hN : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  by_cases haN : a < 2 ^ m
  · have h1 := hsucc σ (2 ^ m) hσ (by omega) (by
      rcases Nat.eq_zero_or_pos σ with h | h
      · exact Or.inl h
      · right; rw [pc_two_pow]; omega) (Or.inr ⟨rfl, haN⟩)
    have hs : σ' = σ ∧ a < b ∧ b ≤ 2 ^ m := by omega
    obtain ⟨rfl, hab, hbN⟩ := hs
    by_cases hb1 : b = a + 1
    · exact Or.inl ⟨rfl, hb1⟩
    · right; left
      have hgap : ∀ q, a < q → q < b → k + 1 < pc q + σ' ∧ σ' ≠ 0 := by
        intro q h1 h2
        by_contra hcon
        have hmem : σ' = 0 ∨ pc q + σ' ≤ k + 1 := by
          by_cases h0 : σ' = 0
          · exact Or.inl h0
          · right; by_contra h3
            exact hcon ⟨by omega, h0⟩
        have := hsucc σ' q hσ' (by omega) hmem (Or.inr ⟨rfl, h1⟩)
        omega
      have hq1 := hgap (a + 1) (by omega) (by omega)
      have hσ0 : σ' ≠ 0 := hq1.2
      refine ⟨rfl, by omega, by omega, ?_, ?_, hbN, fun q h1 h2 => (hgap q h1 h2).1⟩
      · rcases hu with h | h
        · exact absurd h hσ0
        · exact h
      · rcases hv with h | h
        · exact absurd h hσ0
        · exact h
  · have haN' : a = 2 ^ m := by omega
    have hσσ : σ < σ' := by omega
    have h1 := hsucc (σ + 1) 0 (by omega) (by omega) (Or.inr (by rw [pc_zero]; omega))
      (Or.inl (by omega))
    right; right
    refine ⟨haN', ?_, ?_⟩ <;> omega

/-- **NN validity.**  If `v` is the successor of `u` in the point set (so `v` is a nearest unvisited
point once `u` is current and all earlier points are visited), then `v` is at least as close to `u`
as any later point `w`.  Proof from `lr_succ_cases` and `pc_gap`:
* `d u v = 1` (unit step or stage change `(σ, N) → (σ+1, 0)`): trivial, distinct points are `≥ 1` apart;
* otherwise `u = (σ, a)`, `v = (σ, b)`, `b ≥ a + 2`, `t = k + 1 - σ`.  `pc_gap` gives `b ≤ 2a` and that
  later stages (`pc p ≤ t - 1`) have `p + b ≤ 2a` or `p ≥ b`; same-stage later points have `p ≥ b`.
  All such `p` have ring distance `≥ b - a` from `a` (no wrap-around shortcut since `b - a ≤ a` and
  `b ≤ N`), while `d u v = b - a`. -/
lemma lr_nn_step {u v w : LRPt m k} (hu : u ∈ lrSet m k) (hv : v ∈ lrSet m k) (hw : w ∈ lrSet m k)
    (huv : u < v) (hsucc : ∀ t ∈ lrSet m k, u < t → v ≤ t) (huw : u < w) :
    dist u v ≤ dist u w := by
  obtain ⟨⟨σ, hσ⟩, ⟨a, ha⟩⟩ := u
  obtain ⟨⟨σ', hσ'⟩, ⟨b, hb⟩⟩ := v
  obtain ⟨⟨τ, hτ⟩, ⟨p, hp⟩⟩ := w
  rw [mem_lrSet] at hu hv hw
  simp only [lrMem] at hu hv hw
  rw [lt_iff] at huv huw
  simp only at huv huw
  have hsucc' : ∀ (τ' q : ℕ), τ' < k + 1 → q < 2 ^ m + 1 → (τ' = 0 ∨ pc q + τ' ≤ k + 1) →
      (σ < τ' ∨ (σ = τ' ∧ a < q)) → (σ' < τ' ∨ (σ' = τ' ∧ b ≤ q)) := by
    intro τ' q hτ' hq hm hlt
    have := hsucc ⟨⟨τ', hτ'⟩, ⟨q, hq⟩⟩ (mem_lrSet.2 hm) (lt_iff.2 hlt)
    exact (le_iff.1 this)
  have hcases := lr_succ_cases hσ ha hσ' hb hu hv huv hsucc'
  rw [dist_eq_lrDistN, dist_eq_lrDistN]
  have hN : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hne_uw : ¬ (σ = τ ∧ a = p) := by omega
  have hne_uv : ¬ (σ = σ' ∧ a = b) := by omega
  rw [lrDistN_ne hσ ha hσ' hb hne_uv]
  rw [lrDistN_ne hσ ha hτ hp hne_uw]
  refine Nat.cast_le.2 ?_
  unfold ringDist
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3⟩
  · omega
  · subst h1
    have ht : 1 ≤ k + 1 - σ' := by omega
    obtain ⟨hA, hB⟩ := pc_gap ht (by omega) (by omega) h2 (fun q hq1 hq2 => by
      have := h7 q hq1 hq2; omega)
    rcases huw with huw | ⟨huw1, huw2⟩
    · have hτ0 : τ ≠ 0 := by omega
      have hpc : pc p + τ ≤ k + 1 := by
        rcases hw with h | h
        · exact absurd h hτ0
        · exact h
      have := hB p (by omega)
      omega
    · subst huw1
      have := hsucc' _ p hτ hp (by
        rcases hw with h | h
        · exact Or.inl h
        · exact Or.inr h) (Or.inr ⟨rfl, huw2⟩)
      omega
  · subst h3
    omega

/-- Potential `ψ(σ, p) = p + 2^m σ`; along the NN order it climbs by at most the step length. -/
def lrPsi (u : LRPt m k) : ℝ := (u.pos.val : ℝ) + 2 ^ m * (u.stage.val : ℝ)

/-- **Step lower bound.**  For consecutive points `u < v`: `ψ v - ψ u ≤ d u v`.  Same stage: `d u v`
is the position gap `b - a` (as in `lr_nn_step`; `≥ 1` for unit steps); stage change
`(σ, N) → (σ+1, 0)`: `ψ` is unchanged and `d ≥ 0`. -/
lemma lr_psi_step {u v : LRPt m k} (hu : u ∈ lrSet m k) (hv : v ∈ lrSet m k)
    (huv : u < v) (hsucc : ∀ t ∈ lrSet m k, u < t → v ≤ t) :
    lrPsi v - lrPsi u ≤ dist u v := by
  obtain ⟨⟨σ, hσ⟩, ⟨a, ha⟩⟩ := u
  obtain ⟨⟨σ', hσ'⟩, ⟨b, hb⟩⟩ := v
  rw [mem_lrSet] at hu hv
  simp only [lrMem] at hu hv
  rw [lt_iff] at huv
  simp only at huv
  have hsucc' : ∀ (τ' q : ℕ), τ' < k + 1 → q < 2 ^ m + 1 → (τ' = 0 ∨ pc q + τ' ≤ k + 1) →
      (σ < τ' ∨ (σ = τ' ∧ a < q)) → (σ' < τ' ∨ (σ' = τ' ∧ b ≤ q)) := by
    intro τ' q hτ' hq hm hlt
    have := hsucc ⟨⟨τ', hτ'⟩, ⟨q, hq⟩⟩ (mem_lrSet.2 hm) (lt_iff.2 hlt)
    exact (le_iff.1 this)
  have hcases := lr_succ_cases hσ ha hσ' hb hu hv huv hsucc'
  rw [dist_eq_lrDistN]
  have hN : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hne_uv : ¬ (σ = σ' ∧ a = b) := by omega
  rw [lrDistN_ne hσ ha hσ' hb hne_uv]
  have hD0 : (0 : ℝ) ≤ ((max 1 (ringDist (2 ^ m + 1) a b) : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3⟩
  · subst h1
    have hD : b ≤ a + max 1 (ringDist (2 ^ m + 1) a b) := by unfold ringDist; omega
    have hD' : (b : ℝ) ≤ a + ((max 1 (ringDist (2 ^ m + 1) a b) : ℕ) : ℝ) := by exact_mod_cast hD
    simp only [lrPsi]; linarith
  · subst h1
    have ht : 1 ≤ k + 1 - σ' := by omega
    obtain ⟨hA, hB⟩ := pc_gap ht (by omega) (by omega) h2 (fun q hq1 hq2 => by
      have := h7 q hq1 hq2; omega)
    have hD : b ≤ a + max 1 (ringDist (2 ^ m + 1) a b) := by unfold ringDist; omega
    have hD' : (b : ℝ) ≤ a + ((max 1 (ringDist (2 ^ m + 1) a b) : ℕ) : ℝ) := by exact_mod_cast hD
    simp only [lrPsi]; linarith
  · subst h1 h2 h3
    simp only [lrPsi]; push_cast at hD0 ⊢; nlinarith

/-! ## Optimal tour -/

lemma ringDist_le_one {M a b : ℕ} (h : (a ≤ b + 1 ∧ b ≤ a + 1) ∨ (a = 0 ∧ b + 1 = M) ∨ (b = 0 ∧ a + 1 = M)) :
    ringDist M a b ≤ 1 := by
  unfold ringDist; omega

lemma dist_le_one_of_ringDist {u v : LRPt m k} (h : ringDist (2 ^ m + 1) u.pos v.pos ≤ 1) :
    dist u v ≤ 1 := by
  rw [dist_eq_lrDistN]
  have : lrDistN u v ≤ 1 := by
    unfold lrDistN
    split_ifs
    · omega
    · omega
  exact_mod_cast this

/-- **`OPT ≤ n`.**  Tour: points sorted by `(position, stage)`.  Every position `0..N` carries a
backbone point, so consecutive positions differ by `≤ 1` and every edge has length `1`; the closing
edge goes from position `N` to position `0` (ring distance `1`). -/
lemma lr_tourLength_le (m k : ℕ) : tourLength (lrPts m k) ≤ (lrSet m k).card := by
  set n := (lrSet m k).card with hn
  set x := lrPts m k with hx
  set κ : Fin n → ℕ ×ₗ ℕ := fun i => toLex ((x i).pos.val, (x i).stage.val) with hκ
  set σ := Tuple.sort κ with hσ
  have hmono : Monotone (κ ∘ σ) := Tuple.monotone_sort κ
  -- the backbone point at position `p`, as an index
  have hbb' : ∀ p (hp : p < 2 ^ m + 1), ∃ j : Fin n, (x j).pos.val = p ∧ (x j).stage.val = 0 := by
    intro p hp
    obtain ⟨j, hj⟩ := exists_lrPts (m := m) (k := k) (t := ⟨⟨0, by omega⟩, ⟨p, hp⟩⟩) (by
      rw [mem_lrSet]; left; rfl)
    refine ⟨j, ?_, ?_⟩
    · have := congrArg (fun u : LRPt m k => u.pos.val) hj
      simpa [hx] using this
    · have := congrArg (fun u : LRPt m k => u.stage.val) hj
      simpa [hx] using this
  have hκlt : ∀ i j : Fin n, κ i < κ j ↔
      (x i).pos.val < (x j).pos.val ∨
        ((x i).pos.val = (x j).pos.val ∧ (x i).stage.val < (x j).stage.val) := by
    intro i j
    simp only [hκ]
    rw [Prod.Lex.toLex_lt_toLex]
  have hκle : ∀ i j : Fin n, κ i ≤ κ j ↔
      (x i).pos.val < (x j).pos.val ∨
        ((x i).pos.val = (x j).pos.val ∧ (x i).stage.val ≤ (x j).stage.val) := by
    intro i j
    simp only [hκ]
    rw [Prod.Lex.toLex_le_toLex]
  -- positions are monotone along the sorted order
  have hpos_mono : ∀ i j : Fin n, i ≤ j → (x (σ i)).pos.val ≤ (x (σ j)).pos.val := by
    intro i j hij
    have := (hκle _ _).1 (hmono hij)
    omega
  -- every edge of the sorted cycle has length at most `1`
  have hedge : ∀ i : Fin n, dist (x (σ i)) (x (σ (finRotate n i))) ≤ 1 := by
    intro i
    by_cases hi : i.val + 1 < n
    · rw [finRotate_eq_succ i hi]
      apply dist_le_one_of_ringDist
      apply ringDist_le_one
      left
      have h1 := hpos_mono i ⟨i.val + 1, hi⟩ (Fin.le_def.2 (by simp))
      refine ⟨by omega, ?_⟩
      by_contra hcon
      have hp : (x (σ i)).pos.val + 1 < 2 ^ m + 1 := by
        have := (x (σ ⟨i.val + 1, hi⟩)).pos.2; omega
      obtain ⟨j, hj1, hj2⟩ := hbb' ((x (σ i)).pos.val + 1) hp
      have hlt1 : κ (σ i) < κ j := (hκlt _ _).2 (Or.inl (by omega))
      have hlt2 : κ j < κ (σ ⟨i.val + 1, hi⟩) := (hκlt _ _).2 (Or.inl (by omega))
      set i'' := σ.symm j with hi''
      have hσi'' : σ i'' = j := by simp [hi'']
      rw [← hσi''] at hlt1 hlt2
      have h3 : i < i'' := by
        by_contra h
        have := hmono (not_lt.1 h)
        simp only [Function.comp] at this
        exact absurd hlt1 (not_lt.2 this)
      have h4 : i'' < ⟨i.val + 1, hi⟩ := by
        by_contra h
        have := hmono (not_lt.1 h)
        simp only [Function.comp] at this
        exact absurd hlt2 (not_lt.2 this)
      rw [Fin.lt_def] at h3 h4
      simp only at h3 h4
      omega
    · rw [finRotate_eq_zero i hi]
      apply dist_le_one_of_ringDist
      apply ringDist_le_one
      right; right
      obtain ⟨j0, hj0, _⟩ := hbb' 0 (Nat.succ_pos _)
      obtain ⟨jN, hjN, _⟩ := hbb' (2 ^ m) (Nat.lt_succ_self _)
      have hi2 := i.2
      have h0 : (x (σ ⟨0, by omega⟩)).pos.val ≤ 0 := by
        have := hpos_mono ⟨0, by omega⟩ (σ.symm j0) (Fin.le_def.2 (Nat.zero_le _))
        simpa [hj0] using this
      have hN : 2 ^ m ≤ (x (σ i)).pos.val := by
        have := hpos_mono (σ.symm jN) i (Fin.le_def.2 (by have := (σ.symm jN).2; omega))
        simpa [hjN] using this
      have := (x (σ i)).pos.2
      refine ⟨by omega, by omega⟩
  refine (tourLength_le_cycleLength x σ).trans ?_
  unfold cycleLength
  calc ∑ i : Fin n, dist (x (σ i)) (x (σ (finRotate n i))) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => hedge i
    _ = n := by simp

/-! ## Glue: the NN order is the identity, cost and ratio -/

lemma lrPts_zero (m k : ℕ) : lrPts m k ⟨0, card_pos⟩ = lrBot m k := by
  obtain ⟨j, hj⟩ := exists_lrPts (bot_mem (m := m) (k := k))
  refine le_antisymm ?_ (bot_le _)
  rw [← hj]
  exact ((lrSet m k).orderEmbOfFin rfl).le_iff_le.2 (Fin.le_def.2 (Nat.zero_le _))

lemma lrPts_last (m k : ℕ) : lrPts m k ⟨(lrSet m k).card - 1, by have := card_pos (m := m) (k := k); omega⟩ =
    lrTop m k := by
  obtain ⟨j, hj⟩ := exists_lrPts (top_mem (m := m) (k := k))
  refine le_antisymm (le_top _) ?_
  rw [← hj]
  exact ((lrSet m k).orderEmbOfFin rfl).le_iff_le.2 (Fin.le_def.2 (by have := j.2; simp only; omega))

/-- The labelling by `lrPts` is an NN order for every tie-breaking rule. -/
lemma lr_isNN (m k : ℕ) (i j : Fin (lrSet m k).card) (hij : i < j) :
    dist (lrPts m k i) (lrPts m k (finRotate _ i)) ≤ dist (lrPts m k i) (lrPts m k j) := by
  have hi : i.val + 1 < (lrSet m k).card := by have := j.2; have := Fin.lt_def.1 hij; omega
  rw [finRotate_eq_succ i hi]
  refine lr_nn_step (lrPts_mem _) (lrPts_mem _) (lrPts_mem _) ?_ ?_ (lrPts_lt_iff.2 hij)
  · rw [lrPts_lt_iff, Fin.lt_def]; simp
  · intro t ht hlt; exact lrPts_succ_le i hi ht hlt

/-- With the smallest-index tie-breaking of `nnNext`, the NN order from `lrStart` is the identity. -/
lemma lr_nnOrder (m k : ℕ) (i : Fin (lrSet m k).card) : nnOrder (lrPts m k) (lrStart m k) i = i :=
  nnOrder_eq_self card_pos (lrPts m k) (lr_isNN m k) i

/-- **NN cost lower bound** (exact value is `(k+1)(2^m+1)`). -/
lemma lr_nnCost_ge (m k : ℕ) :
    ((k : ℝ) + 1) * 2 ^ m ≤ nnCost (lrPts m k) (lrStart m k) := by
  unfold nnCost nnEdge
  simp only [lr_nnOrder]
  have h := sum_edges_ge' (card_pos (m := m) (k := k)) (lrPts m k) lrPsi (by
    intro i hi
    refine lr_psi_step (lrPts_mem _) (lrPts_mem _) ?_ ?_
    · rw [lrPts_lt_iff, Fin.lt_def]; simp
    · intro t ht hlt; exact lrPts_succ_le i hi ht hlt)
  rw [lrPts_last, lrPts_zero] at h
  have e : lrPsi (lrTop m k) - lrPsi (lrBot m k) = ((k : ℝ) + 1) * 2 ^ m := by
    simp only [lrPsi, lrTop, lrBot]; push_cast; ring
  linarith

/-! ## Final glue -/

open Filter Topology in
/-- Exponentials beat polynomials. -/
lemma exists_m_big (k : ℕ) : ∃ m : ℕ, k + k ^ 2 * (m + 2) ^ k < 2 ^ m := by
  set C : ℝ := (k : ℝ) + (k : ℝ) ^ 2 + 1 with hC
  have hCpos : 0 < C := by positivity
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have h2 := (Filter.tendsto_add_atTop_iff_nat 2).2 h
  have h3 := h2.const_mul 4
  have h4 : ∀ᶠ m : ℕ in atTop, 4 * (((m + 2 : ℕ) : ℝ) ^ k / 2 ^ (m + 2)) < 1 / C := by
    refine h3.eventually (gt_mem_nhds ?_)
    rw [mul_zero]; positivity
  obtain ⟨m, hm⟩ := h4.exists
  refine ⟨m, ?_⟩
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have e : 4 * (((m + 2 : ℕ) : ℝ) ^ k / 2 ^ (m + 2)) = ((m : ℝ) + 2) ^ k / 2 ^ m := by
    rw [pow_add]; push_cast; field_simp; norm_num
  rw [e, div_lt_div_iff₀ hp hCpos] at hm
  have h1 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ k := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have : ((k : ℝ) + (k : ℝ) ^ 2 * ((m : ℝ) + 2) ^ k) < 2 ^ m := by
    nlinarith [sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact_mod_cast this

/-- **Tightness of nearest neighbor (unbounded ratio).**  For every `R` there is a finite metric
instance (distinct points, `n ≥ 2`) on which the nearest-neighbor tour from some start, with the
smallest-index tie-breaking of `nnNext`, is more than `R` times the optimal tour. -/
theorem nn_ratio_unbounded (R : ℝ) :
    ∃ (X : Type) (_ : MetricSpace X) (n : ℕ) (x : Fin n → X) (s : Fin n),
      2 ≤ n ∧ Function.Injective x ∧ R * tourLength x < nnCost x s := by
  obtain ⟨m, hm⟩ := exists_m_big ⌈R⌉₊
  set k := ⌈R⌉₊ with hk
  refine ⟨LRPt m k, instMetricSpace m k, (lrSet m k).card, lrPts m k, lrStart m k,
    two_le_card, lrPts_injective, ?_⟩
  have h1 := lr_nnCost_ge m k
  have h2 := lr_tourLength_le m k
  have h3 := lr_card_le m k
  have hT := tourLength_nonneg (lrPts m k)
  have hRk : R ≤ k := Nat.le_ceil R
  have hm' : (k : ℝ) + (k : ℝ) ^ 2 * ((m : ℝ) + 2) ^ k < 2 ^ m := by exact_mod_cast hm
  have h3' : ((lrSet m k).card : ℝ) ≤ 2 ^ m + 1 + k * ((m : ℝ) + 2) ^ k := by exact_mod_cast h3
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc R * tourLength (lrPts m k) ≤ k * tourLength (lrPts m k) := mul_le_mul_of_nonneg_right hRk hT
    _ ≤ k * (2 ^ m + 1 + k * ((m : ℝ) + 2) ^ k) :=
        mul_le_mul_of_nonneg_left (h2.trans h3') hk0
    _ < ((k : ℝ) + 1) * 2 ^ m := by nlinarith
    _ ≤ _ := h1

end NNLower

end BHHLean
