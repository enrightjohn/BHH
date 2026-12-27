import BHHLean.BetaStrip.Walk

/-!
# BetaStrip, module 3: edge counts and the pointwise inequalities

Deterministic facts about `succSum` (all in `Phi`-coordinates `q`):
`succSum 1 = n + k` (Fact C), `Σ Δτ = k` (Fact T), monotonicity/linearity in the weight `f`,
Cauchy-Schwarz and L1 bounds.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

/-- Linearity of `succSum` in the weight. -/
theorem succSum_add {n : ℕ} (k : ℕ) (f g : ℝ → ℝ → ℝ) (q : Fin n → Pt) :
    succSum k (fun t u => f t u + g t u) q = succSum k f q + succSum k g q := by
  unfold succSum augEdge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- Monotonicity of `succSum` in the weight. -/
theorem succSum_mono {n : ℕ} (k : ℕ) {f g : ℝ → ℝ → ℝ} (h : ∀ t u, f t u ≤ g t u)
    (q : Fin n → Pt) : succSum k f q ≤ succSum k g q := by
  unfold succSum augEdge
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs
  · exact h _ _
  · exact le_rfl

/-! ### Per-strip chain lemmas -/

section Chain
variable {ι K : Type*} [Fintype ι] [LinearOrder K]

/-- Successor relation inside a finite set `S` for the key. -/
def chainRel (key : ι → K) (S : Finset ι) (a b : ι) : Prop :=
  a ∈ S ∧ b ∈ S ∧ key a < key b ∧ ∀ c ∈ S, ¬ (key a < key c ∧ key c < key b)

lemma chainRel_insert_iff {key : ι → K} (hinj : Function.Injective key) {s : Finset ι} {a m : ι}
    (ha : a ∉ s) (hmax : ∀ x ∈ s, key x ≤ key a) (hm : m ∈ s) (hmm : ∀ x ∈ s, key x ≤ key m)
    (x y : ι) :
    chainRel key (insert a s) x y ↔ chainRel key s x y ∨ (x = m ∧ y = a) := by
  have hma : key m < key a := lt_of_le_of_ne (hmax m hm) (fun h => ha (hinj h ▸ hm))
  constructor
  · rintro ⟨hx, hy, hxy, hc⟩
    rcases Finset.mem_insert.mp hy with rfl | hys
    · rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact absurd hxy (lt_irrefl _)
      · right
        refine ⟨?_, rfl⟩
        rcases lt_or_eq_of_le (hmm x hxs) with h | h
        · exact absurd ⟨h, hma⟩ (hc m (Finset.mem_insert_of_mem hm))
        · exact hinj h
    · left
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact absurd (lt_of_lt_of_le hxy (hmax y hys)) (lt_irrefl _)
      · exact ⟨hxs, hys, hxy, fun c hc' => hc c (Finset.mem_insert_of_mem hc')⟩
  · rintro (⟨hx, hy, hxy, hc⟩ | ⟨rfl, rfl⟩)
    · refine ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hy, hxy, fun c hc' => ?_⟩
      rcases Finset.mem_insert.mp hc' with rfl | hcs
      · rintro ⟨_, h⟩; exact absurd (lt_of_lt_of_le h (hmax y hy)) (lt_irrefl _)
      · exact hc c hcs
    · refine ⟨Finset.mem_insert_of_mem hm, Finset.mem_insert_self _ _, hma, fun c hc' => ?_⟩
      rcases Finset.mem_insert.mp hc' with rfl | hcs
      · rintro ⟨_, h⟩; exact lt_irrefl _ h
      · rintro ⟨h, _⟩; exact absurd (hmm c hcs) (not_le.mpr h)

lemma chainSum_empty (key : ι → K) (g : ι → ι → ℝ) :
    ∑ x, ∑ y, (if chainRel key (∅ : Finset ι) x y then g x y else 0) = 0 := by
  simp [chainRel]

lemma chainSum_single (key : ι → K) (g : ι → ι → ℝ) (a : ι) :
    ∑ x, ∑ y, (if chainRel key {a} x y then g x y else 0) = 0 := by
  have : ∀ x y, ¬ chainRel key {a} x y := by
    rintro x y ⟨hx, hy, h, -⟩
    simp at hx hy; subst hx; subst hy; exact lt_irrefl _ h
  simp [this]

lemma chainSum_insert {key : ι → K} (hinj : Function.Injective key) (g : ι → ι → ℝ)
    {s : Finset ι} {a m : ι}
    (ha : a ∉ s) (hmax : ∀ x ∈ s, key x ≤ key a) (hm : m ∈ s) (hmm : ∀ x ∈ s, key x ≤ key m) :
    ∑ x, ∑ y, (if chainRel key (insert a s) x y then g x y else 0) =
      ∑ x, ∑ y, (if chainRel key s x y then g x y else 0) + g m a := by
  have hdis : ∀ x y, ¬ (chainRel key s x y ∧ (x = m ∧ y = a)) := by
    rintro x y ⟨⟨_, hy, _⟩, -, rfl⟩; exact ha hy
  have : ∀ x y, (if chainRel key (insert a s) x y then g x y else 0) =
      (if chainRel key s x y then g x y else 0) + (if x = m ∧ y = a then g x y else 0) := by
    intro x y
    rw [show chainRel key (insert a s) x y ↔ _ from chainRel_insert_iff hinj ha hmax hm hmm x y]
    by_cases h1 : chainRel key s x y
    · have : ¬ (x = m ∧ y = a) := fun h => hdis x y ⟨h1, h⟩
      simp [h1, this]
    · simp [h1]
  simp only [this, Finset.sum_add_distrib]
  congr 1
  simp [ite_and]

lemma chainSum_one {key : ι → K} (hinj : Function.Injective key) (s : Finset ι) (hs : s.Nonempty) :
    ∑ x, ∑ y, (if chainRel key s x y then (1 : ℝ) else 0) = (s.card : ℝ) - 1 := by
  induction s using Finset.induction_on_max_value key with
  | empty => exact absurd hs (by simp)
  | insert a s ha hmax ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have := chainSum_single key (fun _ _ => (1:ℝ)) a
      simp only [insert_empty_eq, this]; simp
    · obtain ⟨m, hm, hmm⟩ := s.exists_max_image key hne
      rw [chainSum_insert hinj _ ha hmax hm hmm, ih hne, Finset.card_insert_of_notMem ha]
      push_cast; ring

lemma chainSum_tele {key : ι → K} (hinj : Function.Injective key) (h : ι → ℝ) (s : Finset ι) :
    ∀ lo ∈ s, ∀ hi ∈ s, (∀ c ∈ s, key lo ≤ key c) → (∀ c ∈ s, key c ≤ key hi) →
    ∑ x, ∑ y, (if chainRel key s x y then h y - h x else 0) = h hi - h lo := by
  induction s using Finset.induction_on_max_value key with
  | empty => intro lo hlo; simp at hlo
  | insert a s ha hmax ih =>
    intro lo hlo hi hhi hlo' hhi'
    have hhia : hi = a := by
      rcases Finset.mem_insert.mp hhi with h | h
      · exact h
      · exact absurd (hinj (le_antisymm (hmax hi h) (hhi' a (Finset.mem_insert_self _ _)))) 
          (fun e => ha (e ▸ h))
    subst hhia
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : lo = hi := by simpa using hlo
      subst this
      have := chainSum_single key (fun x y => h y - h x) lo
      simp only [insert_empty_eq, this]; simp
    · obtain ⟨m, hm, hmm⟩ := s.exists_max_image key hne
      have hlos : lo ∈ s := by
        rcases Finset.mem_insert.mp hlo with h | h
        · subst h
          have := hlo' m (Finset.mem_insert_of_mem hm)
          exact absurd (hinj (le_antisymm (hmax m hm) this)).symm (fun e => ha (e ▸ hm))
        · exact h
      rw [chainSum_insert hinj _ ha hmax hm hmm,
        ih lo hlos m hm (fun c hc => hlo' c (Finset.mem_insert_of_mem hc)) hmm]
      ring
end Chain

section Strip
variable {n : ℕ} (k : ℕ) (q : Fin n → Pt)

def stripSet (j : ℕ) : Finset (Ix n k) := Finset.univ.filter (fun a => augStrip k q a = j)

lemma chainRel_stripSet_iff (j : ℕ) (a b : Ix n k) :
    chainRel (augKey k q) (stripSet k q j) a b ↔ augStrip k q a = j ∧ IsSuccIn k q a b := by
  unfold chainRel stripSet IsSuccIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hb, hab, hc⟩
    refine ⟨ha, ha.trans hb.symm, hab, fun c ⟨h1, h2, h3⟩ => hc c (h1.trans ha) ⟨h2, h3⟩⟩
  · rintro ⟨ha, hs, hab, hc⟩
    refine ⟨ha, hs.symm.trans ha, hab, fun c hc' ⟨h2, h3⟩ => hc c ⟨hc'.trans ha.symm, h2, h3⟩⟩

lemma succSum_eq_strips (hk : 1 ≤ k) (f : ℝ → ℝ → ℝ) :
    succSum k f q = ∑ j ∈ Finset.range k, ∑ a, ∑ b,
      if chainRel (augKey k q) (stripSet k q j) a b then augEdge k q f a b else 0 := by
  unfold succSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range k)
    (g := augStrip k q) (fun a _ => Finset.mem_range.2 (augStrip_lt hk q a))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : augStrip k q a = j
  · simp [ha, chainRel_stripSet_iff]
  · simp [ha, chainRel_stripSet_iff]

lemma stripSet_card_sum (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, (stripSet k q j).card = n + 2 * k := by
  have := Finset.card_eq_sum_card_fiberwise (f := augStrip k q) (s := (Finset.univ : Finset (Ix n k)))
    (t := Finset.range k) (fun a _ => by simpa using augStrip_lt hk q a)
  unfold stripSet
  rw [← this]
  simp [Fintype.card_sum]; ring

lemma lo_mem (j : ℕ) (hj : j < k) : (Sum.inr (⟨j, hj⟩, false) : Ix n k) ∈ stripSet k q j := by
  simp only [stripSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

lemma hi_mem (j : ℕ) (hj : j < k) : (Sum.inr (⟨j, hj⟩, true) : Ix n k) ∈ stripSet k q j := by
  simp only [stripSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

lemma lo_le (j : ℕ) (hj : j < k) (c : Ix n k) (hc : c ∈ stripSet k q j) :
    augKey k q (Sum.inr (⟨j, hj⟩, false)) ≤ augKey k q c := by
  simp only [stripSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases c with i | ⟨j', b⟩
  · simp [augKey, augRank, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]
  · simp only [augStrip] at hc
    subst hc
    cases b <;> simp [augKey, augRank, augPt, augIdx, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]

lemma le_hi (j : ℕ) (hj : j < k) (c : Ix n k) (hc : c ∈ stripSet k q j) :
    augKey k q c ≤ augKey k q (Sum.inr (⟨j, hj⟩, true)) := by
  simp only [stripSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases c with i | ⟨j', b⟩
  · simp [augKey, augRank, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]
  · simp only [augStrip] at hc
    subst hc
    cases b <;> simp [augKey, augRank, augPt, augIdx, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]

lemma tau_mono (hq : ∀ i, q i ∈ unitSquare) {a b : Ix n k} (h : augKey k q a < augKey k q b) :
    (augPt k q a).1 ≤ (augPt k q b).1 := by
  have hI : ∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 := fun i => by
    have := hq i; simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at this; exact this.1
  rcases a with i | ⟨j, b'⟩ <;> rcases b with i' | ⟨j', b''⟩
  · simp [augKey, augRank, augPt, Prod.Lex.toLex_lt_toLex] at h ⊢
    rcases h with h | h <;> linarith
  · cases b'' <;> simp [augKey, augRank, augPt, Prod.Lex.toLex_lt_toLex] at h ⊢ <;> linarith [hI i]
  · cases b' <;> simp [augKey, augRank, augPt, Prod.Lex.toLex_lt_toLex] at h ⊢ <;> linarith [hI i']
  · cases b' <;> cases b'' <;> simp [augKey, augRank, augPt, Prod.Lex.toLex_lt_toLex] at h ⊢
end Strip

/-- **Fact C.** Each strip with `m_j` real points contributes `m_j + 1` successor pairs. -/
theorem succSum_one {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : Fin n → Pt) :
    succSum k (fun _ _ => 1) q = n + k := by
  rw [succSum_eq_strips k q hk]
  have h1 : ∀ j ∈ Finset.range k, (∑ a, ∑ b, if chainRel (augKey k q) (stripSet k q j) a b
      then augEdge k q (fun _ _ => 1) a b else 0) = ((stripSet k q j).card : ℝ) - 1 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    exact chainSum_one (augKey_injective k q) (stripSet k q j) ⟨_, lo_mem k q j hj'⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Nat.cast_sum, stripSet_card_sum k q hk]
  simp; ring

/-- **Fact T.** Each strip telescopes `0 → 1`; `|Δτ| = Δτ` needs the points in the unit square. -/
theorem succSum_abs_tau {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : Fin n → Pt)
    (hq : ∀ i, q i ∈ unitSquare) : succSum k (fun t _ => |t|) q = k := by
  rw [succSum_eq_strips k q hk]
  have h1 : ∀ j ∈ Finset.range k, (∑ a, ∑ b, if chainRel (augKey k q) (stripSet k q j) a b
      then augEdge k q (fun t _ => |t|) a b else 0) = 1 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h2 : (∑ a, ∑ b, if chainRel (augKey k q) (stripSet k q j) a b
        then augEdge k q (fun t _ => |t|) a b else 0) =
        ∑ a, ∑ b, if chainRel (augKey k q) (stripSet k q j) a b
          then (augPt k q b).1 - (augPt k q a).1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : chainRel (augKey k q) (stripSet k q j) a b
      · rw [if_pos h, if_pos h]
        unfold augEdge
        exact abs_of_nonneg (sub_nonneg.2 (tau_mono k q hq h.2.2.1))
      · rw [if_neg h, if_neg h]
    rw [h2, chainSum_tele (augKey_injective k q) (fun a => (augPt k q a).1) (stripSet k q j)
      _ (lo_mem k q j hj') _ (hi_mem k q j hj') (lo_le k q j hj') (le_hi k q j hj')]
    simp [augPt]
  rw [Finset.sum_congr rfl h1]
  simp

/-- Cauchy-Schwarz over the exactly `n + k` successor pairs (generic in the indicator weights). -/
theorem succSum_dEdge_le {n : ℕ} (k : ℕ) (q : Fin n → Pt) :
    succSum k dEdge q ≤
      Real.sqrt (succSum k (fun _ _ => 1) q * succSum k (fun t u => t ^ 2 + u ^ 2) q) := by
  set P : Ix n k × Ix n k → Prop := fun x => IsSuccIn k q x.1 x.2 with hP
  set f : Ix n k × Ix n k → ℝ := fun x => if P x then 1 else 0 with hf
  set g : Ix n k × Ix n k → ℝ := fun x => if P x then augEdge k q dEdge x.1 x.2 else 0 with hg
  have e1 : succSum k dEdge q = ∑ x, g x := by
    unfold succSum; rw [Fintype.sum_prod_type]
  have e2 : succSum k (fun _ _ => 1) q = ∑ x, f x ^ 2 := by
    unfold succSum; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hf, hP, augEdge]; split_ifs <;> simp
  have e3 : succSum k (fun t u => t ^ 2 + u ^ 2) q = ∑ x, g x ^ 2 := by
    unfold succSum; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hg, hP, augEdge, dEdge]
    split_ifs
    · rw [Real.sq_sqrt (by positivity)]
    · simp
  have hfg : ∀ x, f x * g x = g x := by
    intro x; simp only [hf, hg]; split_ifs <;> simp
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ix n k × Ix n k)) f g
  simp only [hfg] at key
  rw [e1, e2, e3]
  have hnn : 0 ≤ ∑ x, g x := by
    refine Finset.sum_nonneg fun x _ => ?_
    simp only [hg]; split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  exact Real.le_sqrt_of_sq_le key

lemma dEdge_le_abs (t u : ℝ) : dEdge t u ≤ |t| + |u| := by
  unfold dEdge
  calc Real.sqrt (t ^ 2 + u ^ 2) ≤ Real.sqrt ((|t| + |u|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [abs_nonneg t, abs_nonneg u, sq_abs t, sq_abs u]
    _ = |t| + |u| := Real.sqrt_sq (by positivity)

/-- L1 bound on the walk: `Σ d ≤ k + Σ |Δy|`. -/
theorem succSum_dEdge_le_l1 {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : Fin n → Pt)
    (hq : ∀ i, q i ∈ unitSquare) :
    succSum k dEdge q ≤ k + succSum k (fun _ u => |u|) q := by
  have h1 := succSum_mono k (f := dEdge) (g := fun t u => |t| + |u|) dEdge_le_abs q
  rw [succSum_add, succSum_abs_tau k hk q hq] at h1
  exact h1

end

end BetaStrip

end BHHLean
