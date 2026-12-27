import BHHLean.Defs

/-!
# Nearest-neighbor tours (Rosenkrantz–Stearns–Lewis)

Skeleton (DRAFT).  Points are `x : Fin n → X` in a pseudo-metric space, start index `s : Fin n`.
The NN order visits `s` first, then repeatedly moves to an unvisited index whose point is nearest to
the current one, ties broken by smallest index.  `nnCost` is the closed tour length including the
closing edge.

Reference: D. J. Rosenkrantz, R. E. Stearns, P. M. Lewis II, "An analysis of several heuristics for
the traveling salesman problem", SIAM J. Comput. 6 (1977) 563–581, Thm 1 and Lemmas 1–2:
`NN ≤ (⌈log₂ n⌉ + 1)/2 · OPT` for metric instances with `n ≥ 2`.
-/

open Classical

namespace BHHLean

noncomputable section

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Next NN vertex from `c` given visited set `S`: among unvisited indices, a nearest one to `x c`,
smallest index among ties.  Returns `c` if everything is visited. -/
def nnNext (x : Fin n → X) (S : Finset (Fin n)) (c : Fin n) : Fin n :=
  let M := Sᶜ.filter fun j => ∀ k ∈ Sᶜ, dist (x c) (x j) ≤ dist (x c) (x k)
  if h : M.Nonempty then M.min' h else c

/-- Visit list after `k` steps (length `min (k+1) n`), starting at `s`. -/
def nnList (x : Fin n → X) (s : Fin n) : ℕ → List (Fin n)
  | 0 => [s]
  | k + 1 =>
    let l := nnList x s k
    l ++ (if l.toFinset = Finset.univ then [] else [nnNext x l.toFinset (l.getLastD s)])

/-- NN visiting order: position `i` ↦ vertex index. -/
def nnOrder (x : Fin n → X) (s : Fin n) (i : Fin n) : Fin n :=
  (nnList x s n).getD i s

/-- Length of the NN edge leaving position `i` (position `n-1` gives the closing edge). -/
def nnEdge (x : Fin n → X) (s : Fin n) (i : Fin n) : ℝ :=
  dist (x (nnOrder x s i)) (x (nnOrder x s (finRotate n i)))

/-- Cost of the NN closed tour started at `s`, including the closing edge. -/
def nnCost (x : Fin n → X) (s : Fin n) : ℝ := ∑ i : Fin n, nnEdge x s i

/-! ## Basic API -/

private lemma nnNext_M_nonempty (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n)
    (h : Sᶜ.Nonempty) :
    (Sᶜ.filter fun j => ∀ k ∈ Sᶜ, dist (x c) (x j) ≤ dist (x c) (x k)).Nonempty := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Sᶜ (fun j => dist (x c) (x j)) h
  exact ⟨j, Finset.mem_filter.2 ⟨hj, hmin⟩⟩

private lemma nnNext_spec (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    nnNext x S c ∈ (Sᶜ.filter fun j => ∀ k ∈ Sᶜ, dist (x c) (x j) ≤ dist (x c) (x k)) ∧
    ∀ j ∈ (Sᶜ.filter fun j => ∀ k ∈ Sᶜ, dist (x c) (x j) ≤ dist (x c) (x k)),
      nnNext x S c ≤ j := by
  have hM := nnNext_M_nonempty x c h
  have : nnNext x S c = (Sᶜ.filter fun j => ∀ k ∈ Sᶜ, dist (x c) (x j) ≤ dist (x c) (x k)).min'
      hM := by
    unfold nnNext; rw [dif_pos hM]
  rw [this]
  exact ⟨Finset.min'_mem _ _, fun j hj => Finset.min'_le _ _ hj⟩

lemma nnNext_mem_compl (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    nnNext x S c ∈ Sᶜ :=
  (Finset.mem_filter.1 (nnNext_spec x c h).1).1

lemma nnNext_min (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    ∀ k ∈ Sᶜ, dist (x c) (x (nnNext x S c)) ≤ dist (x c) (x k) :=
  (Finset.mem_filter.1 (nnNext_spec x c h).1).2

lemma nnNext_tiebreak (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    ∀ k ∈ Sᶜ, dist (x c) (x k) = dist (x c) (x (nnNext x S c)) → nnNext x S c ≤ k := by
  intro k hk hd
  refine (nnNext_spec x c h).2 k (Finset.mem_filter.2 ⟨hk, fun k' hk' => ?_⟩)
  rw [hd]; exact nnNext_min x c h k' hk'

/-- One step of the list. -/
private lemma nnList_succ (x : Fin n → X) (s : Fin n) (k : ℕ) :
    nnList x s (k + 1) = nnList x s k ++
      (if (nnList x s k).toFinset = Finset.univ then []
        else [nnNext x (nnList x s k).toFinset ((nnList x s k).getLastD s)]) := rfl

private lemma nnList_prefix (x : Fin n → X) (s : Fin n) (k : ℕ) :
    nnList x s k <+: nnList x s (k + 1) := by
  rw [nnList_succ]; exact List.prefix_append _ _

private lemma nnList_prefix_of_le (x : Fin n → X) (s : Fin n) {i k : ℕ} (h : i ≤ k) :
    nnList x s i <+: nnList x s k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (nnList_prefix x s k)

private lemma nnList_ne_nil (x : Fin n → X) (s : Fin n) (k : ℕ) : nnList x s k ≠ [] := by
  induction k with
  | zero => simp [nnList]
  | succ k ih => rw [nnList_succ]; simp [ih]

lemma nnList_nodup_length (x : Fin n → X) (s : Fin n) (k : ℕ) :
    (nnList x s k).Nodup ∧ (nnList x s k).length = min (k + 1) n := by
  induction k with
  | zero => simp [nnList]; exact Fin.pos s
  | succ k ih =>
    obtain ⟨hnd, hlen⟩ := ih
    rw [nnList_succ]
    by_cases hU : (nnList x s k).toFinset = Finset.univ
    · have hn : (nnList x s k).length = n := by
        rw [← List.toFinset_card_of_nodup hnd, hU]; simp
      rw [if_pos hU]
      refine ⟨by simpa using hnd, ?_⟩
      simp only [List.append_nil]; omega
    · rw [if_neg hU]
      have hne : ((nnList x s k).toFinset)ᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff]; exact hU
      have hmem := Finset.mem_compl.1 (nnNext_mem_compl x ((nnList x s k).getLastD s) hne)
      have hlt : (nnList x s k).length < n := by
        rw [← List.toFinset_card_of_nodup hnd]
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro hab; subst hab
        exact hmem (List.mem_toFinset.2 ha)
      · simp; omega

lemma nnList_nodup (x : Fin n → X) (s : Fin n) (k : ℕ) : (nnList x s k).Nodup :=
  (nnList_nodup_length x s k).1

lemma nnList_length (x : Fin n → X) (s : Fin n) (k : ℕ) :
    (nnList x s k).length = min (k + 1) n :=
  (nnList_nodup_length x s k).2

lemma nnOrder_zero (x : Fin n → X) (s : Fin n) (h : 0 < n) :
    nnOrder x s ⟨0, h⟩ = s := by
  have hp : nnList x s 0 <+: nnList x s n := nnList_prefix_of_le x s (Nat.zero_le _)
  have hlen : 0 < (nnList x s n).length := by rw [nnList_length]; omega
  unfold nnOrder
  rw [List.getD_eq_getElem _ _ hlen]
  have := hp.getElem (i := 0) (by simp [nnList])
  simpa [nnList] using this.symm

private lemma nnOrder_eq (x : Fin n → X) (s : Fin n) (i : Fin n) {k : ℕ} (hk : i.val ≤ k)
    (hkn : k ≤ n) : (nnList x s k)[i.val]? = some (nnOrder x s i) := by
  have hlen : i.val < (nnList x s n).length := by rw [nnList_length]; omega
  have hlen' : i.val < (nnList x s k).length := by rw [nnList_length]; omega
  unfold nnOrder
  rw [List.getD_eq_getElem _ _ hlen, List.getElem?_eq_getElem hlen']
  exact congrArg some ((nnList_prefix_of_le x s hkn).getElem hlen')

private lemma nnList_get_succ (x : Fin n → X) (s : Fin n) {k : ℕ} (hk : k + 1 < n) :
    (nnList x s (k + 1))[k + 1]? =
      some (nnNext x (nnList x s k).toFinset ((nnList x s k).getLastD s)) := by
  have hlen : (nnList x s k).length = k + 1 := by rw [nnList_length]; omega
  have hnd := nnList_nodup x s k
  have hU : (nnList x s k).toFinset ≠ Finset.univ := by
    intro h
    have := List.toFinset_card_of_nodup hnd
    rw [h] at this; simp at this; omega
  rw [nnList_succ, if_neg hU, List.getElem?_append_right (by omega)]
  simp [hlen]

private lemma finRotate_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate_of_ne_last (by intro h'; subst h'; simp at h)]

/-- The NN order is a bijection (a Hamiltonian cycle). -/
lemma nnOrder_bijective (x : Fin n → X) (s : Fin n) : Function.Bijective (nnOrder x s) := by
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  have hi := nnOrder_eq x s i (k := n) (by omega) le_rfl
  have hj := nnOrder_eq x s j (k := n) (by omega) le_rfl
  have hnd := nnList_nodup x s n
  rw [hij] at hi
  have hi' : i.val < (nnList x s n).length := by rw [nnList_length]; omega
  have hj' : j.val < (nnList x s n).length := by rw [nnList_length]; omega
  rw [List.getElem?_eq_getElem hi'] at hi
  rw [List.getElem?_eq_getElem hj'] at hj
  have := (List.Nodup.getElem_inj_iff hnd).1 (Option.some.inj (hi.trans hj.symm))
  exact Fin.ext this

/-- The NN order as a permutation. -/
def nnPerm (x : Fin n → X) (s : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (nnOrder_bijective x s)

lemma nnCost_eq_cycleLength (x : Fin n → X) (s : Fin n) :
    nnCost x s = cycleLength dist x (nnPerm x s) := rfl

lemma tourLength_le_nnCost (x : Fin n → X) (s : Fin n) : tourLength x ≤ nnCost x s :=
  tourLengthWith_le_cycleLength (fun _ _ => dist_nonneg) x (nnPerm x s)

/-! ## Generic metric lemmas (shortcutting and charging) -/

private lemma tele_Ico (g : ℕ → ℝ) (q : ℕ → ℕ) (m : ℕ) (hq : ∀ i, i < m → q i ≤ q (i + 1)) :
    ∀ N ≤ m, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.Ico (q i) (q (i + 1)), g k =
      ∑ k ∈ Finset.Ico (q 0) (q N), g k := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hN
    rw [Finset.sum_range_succ, ih (by omega)]
    have h0 : q 0 ≤ q N := by
      clear ih
      induction N with
      | zero => exact le_rfl
      | succ N ih' => exact (ih' (by omega)).trans (hq N (by omega))
    exact Finset.sum_Ico_consecutive g h0 (hq N (by omega))

lemma seq_shortcut (F : ℕ → X) (n m : ℕ) (hFper : F n = F 0) (q : Fin (m + 1) → ℕ)
    (hq : StrictMono q) (hqn : ∀ j, q j < n) :
    ∑ j : Fin (m + 1), dist (F (q j)) (F (q (finRotate (m + 1) j))) ≤
      ∑ i ∈ Finset.range n, dist (F i) (F (i + 1)) := by
  set g : ℕ → ℝ := fun i => dist (F i) (F (i + 1)) with hg
  rw [Fin.sum_univ_castSucc]
  have hfr1 : ∀ i : Fin m, finRotate (m + 1) (Fin.castSucc i) = Fin.succ i := by
    intro i; refine Fin.ext ?_
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]; simp
  have hfr2 : finRotate (m + 1) (Fin.last m) = 0 := by
    exact finRotate_last
  simp only [hfr1, hfr2]
  set q' : ℕ → ℕ := fun i => if h : i < m + 1 then q ⟨i, h⟩ else 0 with hq'
  have hq'1 : ∀ i : Fin (m + 1), q' i = q i := by intro i; simp only [hq']; rw [dif_pos i.2]
  have h1 : ∀ i : Fin m, dist (F (q (Fin.castSucc i))) (F (q (Fin.succ i))) ≤
      ∑ k ∈ Finset.Ico (q' i) (q' (i + 1)), g k := by
    intro i
    have e1 : q' i = q (Fin.castSucc i) := by
      have := hq'1 (Fin.castSucc i); simpa using this
    have e2 : q' (i + 1) = q (Fin.succ i) := by
      have := hq'1 (Fin.succ i); simpa using this
    rw [e1, e2]
    exact dist_le_Ico_sum_dist F (hq (Fin.castSucc_lt_succ)).le
  have h2 : ∑ i : Fin m, dist (F (q (Fin.castSucc i))) (F (q (Fin.succ i))) ≤
      ∑ k ∈ Finset.Ico (q' 0) (q' m), g k := by
    calc _ ≤ ∑ i : Fin m, ∑ k ∈ Finset.Ico (q' i) (q' (i + 1)), g k := Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i ∈ Finset.range m, ∑ k ∈ Finset.Ico (q' i) (q' (i + 1)), g k :=
        Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.Ico (q' i) (q' (i + 1)), g k) m
      _ = _ := by
        refine tele_Ico g q' m ?_ m le_rfl
        intro i hi
        have a1 := hq'1 ⟨i, by omega⟩
        have a2 := hq'1 ⟨i + 1, by omega⟩
        simp only at a1 a2
        rw [a1, a2]
        exact (hq (by simp [Fin.lt_def] : (⟨i, by omega⟩ : Fin (m+1)) < ⟨i + 1, by omega⟩)).le
  have e0 : q' 0 = q 0 := by simpa using hq'1 0
  have em : q' m = q (Fin.last m) := by simpa using hq'1 (Fin.last m)
  rw [e0, em] at h2
  have h3 : dist (F (q (Fin.last m))) (F (q 0)) ≤
      ∑ k ∈ Finset.Ico (q (Fin.last m)) n, g k + ∑ k ∈ Finset.Ico 0 (q 0), g k := by
    calc _ ≤ dist (F (q (Fin.last m))) (F n) + dist (F n) (F (q 0)) := dist_triangle _ _ _
      _ ≤ _ := by
        refine add_le_add (dist_le_Ico_sum_dist F (hqn _).le) ?_
        rw [hFper]
        exact dist_le_Ico_sum_dist F (Nat.zero_le (q 0))
  have hq0 : q 0 ≤ q (Fin.last m) := hq.monotone (Fin.zero_le _)
  have hsplit : ∑ k ∈ Finset.Ico 0 (q 0), g k + ∑ k ∈ Finset.Ico (q 0) (q (Fin.last m)), g k +
      ∑ k ∈ Finset.Ico (q (Fin.last m)) n, g k = ∑ i ∈ Finset.range n, g i := by
    rw [Finset.sum_Ico_consecutive g (Nat.zero_le _) hq0,
      Finset.sum_Ico_consecutive g (Nat.zero_le _) (hqn _).le, Finset.range_eq_Ico]
  linarith

private lemma finRotate_val_of_lt' {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate_of_ne_last (by intro h'; subst h'; simp at h)]

lemma shortcut {n : ℕ} (z : Fin n → X) (τ : Equiv.Perm (Fin n)) {M : ℕ} (S : Finset (Fin n))
    (hS : S.card = M + 1) :
    ∃ u : Fin (M + 1) → Fin n, Function.Injective u ∧ Finset.univ.image u = S ∧
      ∑ j, dist (z (u j)) (z (u (finRotate (M + 1) j))) ≤ cycleLength dist z τ := by
  have hP : (S.image τ.symm).card = M + 1 := by
    rw [Finset.card_image_of_injective _ τ.symm.injective, hS]
  set q := (S.image τ.symm).orderEmbOfFin hP with hq
  have hn : 0 < n := Fin.pos (q 0)
  refine ⟨fun j => τ (q j), fun a b h => q.injective (τ.injective h), ?_, ?_⟩
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have := Finset.orderEmbOfFin_mem (S.image τ.symm) hP j
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 this
      rw [← hq] at this
      rw [← hwe]; simpa using hw
    · intro hv
      have : τ.symm v ∈ Set.range q := by
        rw [hq, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)
      obtain ⟨j, hj⟩ := this
      exact ⟨j, by rw [hj]; simp⟩
  · set F : ℕ → X := fun i => if h : i < n then z (τ ⟨i, h⟩) else z (τ ⟨0, hn⟩) with hF
    have hFi : ∀ p : Fin n, F p.val = z (τ p) := by intro p; simp [hF]
    have hFper : F n = F 0 := by simp [hF, hn]
    have key := seq_shortcut F n M hFper (fun j => (q j).val)
      (fun a b hab => q.strictMono hab) (fun j => (q j).2)
    have e1 : ∑ j : Fin (M + 1), dist (F (q j).val) (F (q (finRotate (M + 1) j)).val) =
        ∑ j, dist (z (τ (q j))) (z (τ (q (finRotate (M + 1) j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hFi, hFi]
    have e2 : ∑ i ∈ Finset.range n, dist (F i) (F (i + 1)) = cycleLength dist z τ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => dist (F i) (F (i + 1))) n]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hFi]
      congr 1
      by_cases hp : p.val + 1 < n
      · rw [show (p.val + 1) = (finRotate n p).val from (finRotate_val_of_lt' hp).symm, hFi]
      · have hpn : p.val + 1 = n := by have := p.2; omega
        have : finRotate n p = ⟨0, hn⟩ := by
          cases n with
          | zero => exact absurd hn (lt_irrefl _)
          | succ n' =>
            have : p = Fin.last n' := Fin.ext (by simp; omega)
            subst this; exact finRotate_last
        rw [this, hpn, hFper]; simp [hF, hn]
    rw [← e2, ← e1]; exact key


lemma nn_finRotate_ne_self {M : ℕ} (hM : 2 ≤ M) (j : Fin M) : finRotate M j ≠ j := by
  intro h
  by_cases hj : j.val + 1 < M
  · have := finRotate_val_of_lt' hj
    rw [h] at this; omega
  · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hj' : j = Fin.last M' := Fin.ext (by simp; omega)
    subst hj'
    rw [finRotate_last] at h
    have := congrArg Fin.val h
    simp at this; omega

/-- RSL Lemma 3 (charging on a cycle). -/
lemma cycle_charge {M n : ℕ} (hM : 2 ≤ M) (u : Fin M → Fin n) (hu : Function.Injective u)
    (w : Fin n → ℝ) (top : Fin n) (htop : ∀ j, u j ≤ top) (Small : Finset (Fin n))
    (hS : Small ⊆ Finset.univ.image u) (θ : ℝ) (h1 : ∀ a ∈ Small, w a ≤ θ)
    (h2 : ∀ b ∈ Finset.univ.image u, b ∉ Small → b ≠ top → θ ≤ w b) :
    2 * ∑ a ∈ Small, w a + θ * ((M : ℝ) - 2 * Small.card) ≤
      ∑ j, w (min (u j) (u (finRotate M j))) := by
  set a : Fin M → Fin n := fun j => min (u j) (u (finRotate M j)) with ha
  set V := Finset.univ.image u with hV
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin M)), a j ∈ V := by
    intro j _
    rcases min_choice (u j) (u (finRotate M j)) with h | h
    · simp only [ha, h, hV, Finset.mem_image]; exact ⟨j, Finset.mem_univ _, rfl⟩
    · simp only [ha, h, hV, Finset.mem_image]; exact ⟨_, Finset.mem_univ _, rfl⟩
  set μ : Fin n → ℕ := fun v => (Finset.univ.filter fun j => a j = v).card with hμ
  have hμ2 : ∀ v, μ v ≤ 2 := by
    intro v
    have hsub : (Finset.univ.filter fun j => a j = v) ⊆
        (Finset.univ.filter fun j => u j = v) ∪ (Finset.univ.filter fun j => u (finRotate M j) = v) := by
      intro j hj
      have hj := (Finset.mem_filter.1 hj).2
      rcases min_choice (u j) (u (finRotate M j)) with h | h
      · apply Finset.mem_union_left; simp only [ha, h] at hj; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
      · apply Finset.mem_union_right; simp only [ha, h] at hj; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    have c1 : (Finset.univ.filter fun j => u j = v).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      exact hu ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have c2 : (Finset.univ.filter fun j => u (finRotate M j) = v).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      exact (finRotate M).injective (hu ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm))
    calc μ v ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hμtop : μ top = 0 := by
    simp only [hμ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have h1 : top ≤ u j := by simp only [ha] at hj; rw [← hj]; exact min_le_left _ _
    have h2 : top ≤ u (finRotate M j) := by simp only [ha] at hj; rw [← hj]; exact min_le_right _ _
    have := hu (le_antisymm (htop j) h1 |>.trans (le_antisymm (htop _) h2).symm)
    exact nn_finRotate_ne_self hM j this.symm
  have hsum : ∑ v ∈ V, (μ v : ℝ) = M := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin M))) (t := V) (f := a) hmaps
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [← Nat.cast_sum, ← this]
  have hE : ∑ j, w (a j) = ∑ v ∈ V, (μ v : ℝ) * w v := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun j => w (a j))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => w v) (fun j hj => by rw [(Finset.mem_filter.1 hj).2])]
    simp [hμ]
  have hE' : ∑ j, w (a j) - θ * M = ∑ v ∈ V, (μ v : ℝ) * (w v - θ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hE]
    ring
  have hsplit := Finset.sum_sdiff hS (f := fun v => (μ v : ℝ) * (w v - θ))
  have hrest : 0 ≤ ∑ v ∈ V \ Small, (μ v : ℝ) * (w v - θ) := by
    refine Finset.sum_nonneg fun v hv => ?_
    obtain ⟨hvV, hvS⟩ := Finset.mem_sdiff.1 hv
    by_cases hvt : v = top
    · subst hvt; simp [hμtop]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (h2 v hvV hvS hvt))
  have hsm : ∑ v ∈ Small, 2 * (w v - θ) ≤ ∑ v ∈ Small, (μ v : ℝ) * (w v - θ) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have := h1 v hv
    have h2' : (μ v : ℝ) ≤ 2 := by exact_mod_cast hμ2 v
    nlinarith
  have hsm2 : ∑ v ∈ Small, 2 * (w v - θ) = 2 * ∑ v ∈ Small, w v - 2 * Small.card * θ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp; ring
  show _ ≤ ∑ j, w (a j)
  nlinarith


lemma key_K {n : ℕ} (z : Fin n → X)
    (hNN : ∀ i j : Fin n, i < j → dist (z i) (z (finRotate n i)) ≤ dist (z i) (z j))
    (τ : Equiv.Perm (Fin n)) {m : ℕ} (y : Fin m → Fin n) (hy : Function.Injective y)
    (hlast : ∀ j, (y j).val + 1 < n)
    (hanti : Antitone fun j => dist (z (y j)) (z (finRotate n (y j)))) :
    2 * ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => m / 2 ≤ j.val),
        dist (z (y j)) (z (finRotate n (y j))) ≤ cycleLength dist z τ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using cycleLength_nonneg (fun _ _ => dist_nonneg) z τ
  have hn : 0 < n := by have := hlast ⟨0, hm⟩; omega
  set w : Fin n → ℝ := fun i => dist (z i) (z (finRotate n i)) with hw
  set top : Fin n := ⟨n - 1, by omega⟩ with htopdef
  set S : Finset (Fin n) := insert top (Finset.univ.image y) with hSdef
  have htopn : top ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have := hlast j
    have h2 := congrArg Fin.val hj
    simp [htopdef] at h2; omega
  have hSc : S.card = m + 1 := by
    rw [hSdef, Finset.card_insert_of_notMem htopn, Finset.card_image_of_injective _ hy]; simp
  obtain ⟨u, hu, himg, hsum⟩ := shortcut z τ S hSc
  set Small : Finset (Fin n) :=
    ((Finset.univ : Finset (Fin m)).filter (fun j => m / 2 ≤ j.val)).image y with hSmall
  have hSmallcard : Small.card = m - m / 2 := by
    rw [hSmall, Finset.card_image_of_injective _ hy]
    have : (Finset.univ.filter fun j : Fin m => m / 2 ≤ j.val) =
        (Finset.Ico (m / 2) m).attachFin (fun a ha => (Finset.mem_Ico.1 ha).2) := by
      ext j; simp
    rw [this, Finset.card_attachFin]; simp
  have hθidx : m / 2 < m := by omega
  set θ : ℝ := w (y ⟨m / 2, hθidx⟩) with hθ
  have hcharge := cycle_charge (M := m + 1) (by omega) u hu w top
    (fun j => by
      have : u j ∈ S := by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      show (u j).val ≤ n - 1
      have := (u j).2; omega) Small
    (by
      rw [himg]
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    θ
    (by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      have hj' := (Finset.mem_filter.1 hj).2
      exact hanti (show (⟨m / 2, hθidx⟩ : Fin m) ≤ j from Fin.mk_le_of_le_val hj'))
    (by
      intro b hb hbS hbt
      rw [himg] at hb
      rcases Finset.mem_insert.1 hb with h | h
      · exact absurd h hbt
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
        have : ¬ (m / 2 ≤ j.val) := fun h' =>
          hbS (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩, rfl⟩)
        exact hanti (show j ≤ (⟨m / 2, hθidx⟩ : Fin m) from Fin.le_def.2 (by simp; omega)))
  have hterm : ∀ j, w (min (u j) (u (finRotate (m + 1) j))) ≤
      dist (z (u j)) (z (u (finRotate (m + 1) j))) := by
    intro j
    have hne : u j ≠ u (finRotate (m + 1) j) := fun h => nn_finRotate_ne_self (by omega) j (hu h).symm
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le]; exact hNN _ _ h
    · rw [min_eq_right h.le, dist_comm]; exact hNN _ _ h
  have hSmallsum : ∑ a ∈ Small, w a =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => m / 2 ≤ j.val), w (y j) :=
    Finset.sum_image fun a _ b _ h => hy h
  have hθnn : 0 ≤ θ := dist_nonneg
  have hcoef : 0 ≤ θ * (((m + 1 : ℕ) : ℝ) - 2 * Small.card) := by
    apply mul_nonneg hθnn
    rw [hSmallcard]
    have : 2 * (m - m / 2) ≤ m + 1 := by omega
    have : ((2 * (m - m / 2) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (show m / 2 ≤ m by omega)] at this ⊢
    linarith
  rw [hSmallsum] at hcharge
  calc _ ≤ _ := by linarith
    _ ≤ ∑ j, dist (z (u j)) (z (u (finRotate (m + 1) j))) := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ _ := hsum


/-- Two-point bound: for distinct vertices, twice the distance is at most any tour. -/
lemma two_mul_dist_le_cycleLength {n : ℕ} (z : Fin n → X) (τ : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) : 2 * dist (z a) (z b) ≤ cycleLength dist z τ := by
  have hS : ({a, b} : Finset (Fin n)).card = 1 + 1 := by simp [hab]
  obtain ⟨u, hu, himg, hsum⟩ := shortcut z τ {a, b} hS
  have hu0 : u 0 ∈ ({a, b} : Finset (Fin n)) := by
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hu1 : u 1 ∈ ({a, b} : Finset (Fin n)) := by
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hne : u 0 ≠ u 1 := fun h => by have := hu h; exact absurd this (by decide)
  have hr : ∀ j : Fin 2, finRotate 2 j = j + 1 := by decide
  rw [Fin.sum_univ_two, hr, hr] at hsum
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  have h01 : (0 : Fin 2) + 1 = 1 := by decide
  rw [h11, h01] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu0 hu1
  rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1, dist_comm (z b) (z a)] at hsum; linarith
  · rw [h0, h1, dist_comm (z b) (z a)] at hsum; linarith [dist_comm (z a) (z b)]
  · exact absurd (h0.trans h1.symm) hne

/-! ## RSL auxiliary lemmas (positions are indices into the NN order) -/

/-- RSL Lemma 1: if position `i` precedes `j`, the NN edge leaving `i` is at most `d(c_i, c_j)`
(`c_j` was still unvisited when `c_i` chose its successor).  Requires `i` not the last position. -/
lemma nnEdge_le_dist (x : Fin n → X) (s : Fin n) {i j : Fin n} (hij : i < j) :
    nnEdge x s i ≤ dist (x (nnOrder x s i)) (x (nnOrder x s j)) := by
  have hi1 : i.val + 1 < n := by have := j.2; have := hij; omega
  have hlen : (nnList x s i.val).length = i.val + 1 := by rw [nnList_length]; omega
  have hnd : (nnList x s i.val).Nodup := nnList_nodup x s _
  have hU : (nnList x s i.val).toFinset ≠ Finset.univ := by
    intro h
    have := List.toFinset_card_of_nodup hnd
    rw [h] at this; simp at this; omega
  have hne : ((nnList x s i.val).toFinset)ᶜ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff]; exact hU
  have hlast : (nnList x s i.val).getLastD s = nnOrder x s i := by
    have h1 := nnOrder_eq x s i (k := i.val) le_rfl (by omega)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp only [hlen, Nat.add_sub_cancel]
    rw [h1]; rfl
  have hsucc : nnOrder x s (finRotate n i) = nnNext x (nnList x s i.val).toFinset (nnOrder x s i) := by
    have hfr : (finRotate n i) = ⟨i.val + 1, hi1⟩ := Fin.ext (finRotate_val_of_lt hi1)
    have h1 := nnOrder_eq x s (finRotate n i) (k := i.val + 1) (by rw [finRotate_val_of_lt hi1]) (by omega)
    rw [finRotate_val_of_lt hi1, nnList_get_succ x s hi1, hlast] at h1
    exact (Option.some.inj h1).symm
  have hjnot : nnOrder x s j ∈ ((nnList x s i.val).toFinset)ᶜ := by
    rw [Finset.mem_compl, List.mem_toFinset]
    intro hmem
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hmem
    have hp' : p < n := by omega
    have h1 := nnOrder_eq x s ⟨p, hp'⟩ (k := i.val) (by simp; omega) (by omega)
    rw [List.getElem?_eq_getElem hp, hpe] at h1
    have h2 := (nnOrder_bijective x s).1 (Option.some.inj h1).symm
    have := congrArg Fin.val h2
    simp at this; omega
  unfold nnEdge
  rw [hsucc]
  exact nnNext_min x _ hne _ hjnot

private lemma nnOrder_tourLength (x : Fin n → X) (s : Fin n) :
    ∃ τ : Equiv.Perm (Fin n), cycleLength dist (fun i => x (nnOrder x s i)) τ = tourLength x := by
  obtain ⟨τ, hτ⟩ := exists_optimal_tourLength (fun i => x (nnOrder x s i))
  refine ⟨τ, hτ.trans ?_⟩
  exact tourLength_comp_equiv (nnPerm x s) x

/-- The closing edge is at most half the optimal tour (any edge of a tour is ≤ OPT/2). -/
lemma nnEdge_last_le (x : Fin n → X) (s : Fin n) (hn : 2 ≤ n) :
    nnEdge x s ⟨n - 1, by omega⟩ ≤ tourLength x / 2 := by
  obtain ⟨τ, hτ⟩ := nnOrder_tourLength x s
  have hfr : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact finRotate_last'
  have := two_mul_dist_le_cycleLength (fun i => x (nnOrder x s i)) τ
    (a := ⟨n - 1, by omega⟩) (b := ⟨0, by omega⟩) (by simp [Fin.ext_iff]; omega)
  rw [hτ] at this
  unfold nnEdge
  rw [hfr]
  linarith

/-- RSL Lemma 2: for `m` distinct non-last positions `y 0, …, y (m-1)` whose NN edge lengths are
antitone (`ℓ_1 ≥ ⋯ ≥ ℓ_m`), `OPT ≥ 2 Σ_{j=⌊m/2⌋+1}^{m} ℓ_j` (1-indexed), i.e. twice the sum of the
`⌈m/2⌉` smallest.  (Corrected from `⌈m/2⌉`: the paper's Lemma K gives `⌈m/2⌉` terms, which is what
the induction in `nnCost_le` needs; the previous indexing gave only `⌊m/2⌋` terms.) -/
lemma two_mul_sum_nnEdge_le_tourLength (x : Fin n → X) (s : Fin n) {m : ℕ} (y : Fin m → Fin n)
    (hy : Function.Injective y) (hlast : ∀ j, (y j).val + 1 < n)
    (hanti : Antitone fun j => nnEdge x s (y j)) :
    2 * ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => m / 2 ≤ j.val),
        nnEdge x s (y j) ≤ tourLength x := by
  obtain ⟨τ, hτ⟩ := nnOrder_tourLength x s
  rw [← hτ]
  exact key_K (fun i => x (nnOrder x s i)) (fun i j h => nnEdge_le_dist x s h) τ y hy hlast hanti

/-- Halving induction (RSL Lemma 2 iterated). -/
private lemma nn_sum_le (x : Fin n → X) (s : Fin n) :
    ∀ (J : ℕ) (A : Finset (Fin n)), (∀ a ∈ A, a.val + 1 < n) → A.card < 2 ^ J →
      ∑ a ∈ A, nnEdge x s a ≤ J * tourLength x / 2 := by
  intro J
  induction J with
  | zero =>
    intro A _ hA
    have : A = ∅ := Finset.card_eq_zero.1 (by simpa using hA)
    subst this; simp
  | succ J ih =>
    intro A hlast hA
    set k := A.card with hk
    set F : Fin k → ℝ := fun j => - nnEdge x s (A.equivFin.symm j : Fin n) with hF
    set σ := Tuple.sort F with hσ
    set y : Fin k → Fin n := fun j => (A.equivFin.symm (σ j) : Fin n) with hy
    have hyinj : Function.Injective y := by
      intro a b h
      exact σ.injective (A.equivFin.symm.injective (Subtype.ext h))
    have hyA : ∀ j, y j ∈ A := fun j => (A.equivFin.symm (σ j)).2
    have hanti : Antitone fun j => nnEdge x s (y j) := by
      intro a b hab
      have := Tuple.monotone_sort F hab
      simp only [Function.comp, hF, hy] at this ⊢
      linarith
    have hsumA : ∑ a ∈ A, nnEdge x s a = ∑ j : Fin k, nnEdge x s (y j) := by
      rw [← Finset.sum_coe_sort A]
      rw [← Equiv.sum_comp A.equivFin.symm (fun a : A => nnEdge x s a)]
      rw [← Equiv.sum_comp σ (fun j => nnEdge x s (A.equivFin.symm j : Fin n))]
    have hk2 : k / 2 < 2 ^ J := by
      have : k < 2 ^ J * 2 := by rw [pow_succ] at hA; exact hA
      omega
    have h2 := two_mul_sum_nnEdge_le_tourLength x s y hyinj (fun j => hlast _ (hyA j)) hanti
    set Bset := (Finset.univ : Finset (Fin k)).filter (fun j => ¬ (k / 2 ≤ j.val)) with hB
    have hBcard : Bset.card ≤ k / 2 := by
      calc Bset.card ≤ (Finset.range (k / 2)).card := by
            refine Finset.card_le_card_of_injOn (fun j => j.val) ?_ ?_
            · intro j hj
              simp only [hB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
              simp [Finset.mem_range]; omega
            · intro a _ b _ h; exact Fin.ext h
        _ = k / 2 := by simp
    have h1 := ih (Bset.image y) (by
        intro a ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
        exact hlast _ (hyA j))
      (lt_of_le_of_lt (Finset.card_image_le.trans hBcard) hk2)
    rw [Finset.sum_image fun a _ b _ h => hyinj h] at h1
    rw [hsumA, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => k / 2 ≤ j.val)]
    push_cast
    linarith

/-! ## Main theorem -/

/-- Rosenkrantz–Stearns–Lewis (1977): `NN ≤ ½ (⌈log₂ n⌉ + 1) · OPT` for every metric instance,
`n ≥ 2` and every start vertex. -/
theorem nnCost_le (x : Fin n → X) (s : Fin n) (hn : 2 ≤ n) :
    nnCost x s ≤ ((Nat.clog 2 n : ℝ) + 1) / 2 * tourLength x := by
  set A : Finset (Fin n) := Finset.univ.filter (fun a : Fin n => a.val + 1 < n) with hA
  have hAcard : A.card < 2 ^ Nat.clog 2 n := by
    have h1 : A.card < n := by
      have : A ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro h
        have : (⟨n - 1, by omega⟩ : Fin n) ∈ A := by rw [h]; exact Finset.mem_univ _
        simp [hA] at this; omega
      simpa using Finset.card_lt_card this
    exact h1.trans_le (Nat.le_pow_clog (by norm_num) n)
  have h1 := nn_sum_le x s (Nat.clog 2 n) A (fun a ha => (Finset.mem_filter.1 ha).2) hAcard
  have h2 := nnEdge_last_le x s hn
  have hsplit : nnCost x s = ∑ a ∈ A, nnEdge x s a + nnEdge x s ⟨n - 1, by omega⟩ := by
    unfold nnCost
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => a.val + 1 < n)]
    congr 1
    have : Finset.univ.filter (fun a : Fin n => ¬ a.val + 1 < n) = {⟨n - 1, by omega⟩} := by
      ext i; simp [Fin.ext_iff]; omega
    rw [this, Finset.sum_singleton]
  rw [hsplit]
  linarith

/-- Lower-bound family (RSL, Thm 2): NN can be `Ω(log n)` times worse.  DRAFT: the exact constant
`(1/3) log₂ (n+1) + 4/9` and range of `n` are from memory; verify against the paper. -/
theorem exists_nn_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : MetricSpace X) (x : Fin n → X) (s : Fin n),
      (1 / 3 * Real.logb 2 (n + 1) + 4 / 9) * tourLength x ≤ nnCost x s := by sorry

end

end BHHLean
