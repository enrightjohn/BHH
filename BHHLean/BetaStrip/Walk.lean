import BHHLean.BetaStrip.Index

/-!
# BetaStrip, module 2: the sorted walk (Lemma D), split into small lemmas

`walk_le`: for every `p` (no a.e., no tie assumption) and `k ≥ 1`,
`L(p) ≤ succSum k dEdge (Phi ∘ p) + (1 - 1/k) + √2`.

Plan (reviewer's mitigation: a GENERIC successor lemma in a linear order, then specialise).
* `exists_sorted_equiv`, `cycle_sum_split`, `sum_isSucc_reindex`, `sorted_endpoints` give the
  generic `euclidTourLengthOn_le_succ_add_wrap` (cyclic order = sorted order, closing edge).
* `isSucc_augGKey_iff` classifies the global successors of the augmented family:
  within-strip successors (type (a)) or connectors `E_j → S_{j+1}` (type (b)).
* geometry: same-strip distance in `Phi`-coordinates, connector length `1/k`, wrap `≤ √2`.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

/-! ## Generic sorted walk -/

/-- Strictly sorted enumeration of a finite family with injective key. -/
theorem exists_sorted_equiv {ι K : Type*} [Fintype ι] [LinearOrder K] (key : ι → K)
    (hkey : Function.Injective key) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (key ∘ e) := by
  let _ : LinearOrder ι := LinearOrder.lift' key hkey
  refine ⟨(Fintype.orderIsoFinOfCardEq ι rfl).toEquiv, ?_⟩
  intro a b hab
  have : (Fintype.orderIsoFinOfCardEq ι rfl) a < (Fintype.orderIsoFinOfCardEq ι rfl) b :=
    (Fintype.orderIsoFinOfCardEq ι rfl).strictMono hab
  exact this

/-- Cyclic sum over `Fin m` splits into the `m - 1` consecutive pairs and the closing pair. -/
theorem cycle_sum_split {m : ℕ} (hm : 0 < m) (g : Fin m → Fin m → ℝ) :
    ∑ i : Fin m, g i (finRotate m i) =
      (∑ i : Fin m, ∑ j : Fin m, if j.val = i.val + 1 then g i j else 0) +
        g ⟨m - 1, by omega⟩ ⟨0, hm⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have key : ∀ i : Fin (n + 1),
      g i (finRotate (n + 1) i) =
        (∑ j : Fin (n + 1), if j.val = i.val + 1 then g i j else 0) +
          if i = Fin.last n then g ⟨n + 1 - 1, by omega⟩ ⟨0, hm⟩ else 0 := by
    intro i
    by_cases h : i = Fin.last n
    · subst h
      have h1 : finRotate (n + 1) (Fin.last n) = ⟨0, hm⟩ := by
        ext; simp
      rw [h1, if_pos rfl]
      have : (∑ j : Fin (n + 1), if j.val = (Fin.last n).val + 1 then g (Fin.last n) j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [if_neg]; have := j.2; simp; omega
      rw [this, zero_add]
      rfl
    · rw [if_neg h, add_zero]
      have h2 : i.val ≠ n := fun e => h (Fin.ext e)
      have h1 : finRotate (n + 1) i = ⟨i.val + 1, by have := i.2; omega⟩ := by
        exact Fin.ext (coe_finRotate_of_ne_last h)
      rw [h1, Finset.sum_eq_single (⟨i.val + 1, by have := i.2; omega⟩ : Fin (n + 1))]
      · simp
      · intro j _ hj
        rw [if_neg]; intro hh; apply hj; ext; simpa using hh
      · simp
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  simp

theorem isSucc_iff_fin {ι K : Type*} [Fintype ι] [LinearOrder K] (key : ι → K)
    (e : Fin (Fintype.card ι) ≃ ι) (he : StrictMono (key ∘ e)) (i j : Fin (Fintype.card ι)) :
    IsSucc key (e i) (e j) ↔ j.val = i.val + 1 := by
  unfold IsSucc
  have hlt : ∀ a b, key (e a) < key (e b) ↔ a < b := fun a b => he.lt_iff_lt
  constructor
  · rintro ⟨h1, h2⟩
    have hij : i < j := (hlt i j).1 h1
    by_contra hne
    have hl : i.val + 1 < Fintype.card ι := by have := j.2; have : i.val < j.val := hij; omega
    apply h2 (e ⟨i.val + 1, hl⟩)
    refine ⟨(hlt _ _).2 ?_, (hlt _ _).2 ?_⟩
    · show i.val < i.val + 1; omega
    · show i.val + 1 < j.val
      have : i.val < j.val := hij
      omega
  · intro h
    refine ⟨(hlt _ _).2 (by show i.val < j.val; omega), ?_⟩
    rintro c ⟨h1, h2⟩
    obtain ⟨l, rfl⟩ := e.surjective c
    have a1 := (hlt _ _).1 h1
    have a2 := (hlt _ _).1 h2
    have : i.val < l.val := a1
    have : l.val < j.val := a2
    omega

/-- For a strictly sorted enumeration, key-successor pairs are exactly consecutive positions. -/
theorem sum_isSucc_reindex {ι K : Type*} [Fintype ι] [LinearOrder K] (key : ι → K)
    (e : Fin (Fintype.card ι) ≃ ι) (he : StrictMono (key ∘ e)) (g : ι → ι → ℝ) :
    ∑ a, ∑ b, (if IsSucc key a b then g a b else 0) =
      ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        if j.val = i.val + 1 then g (e i) (e j) else 0 := by
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [isSucc_iff_fin key e he]

/-- The first and last sorted positions are the minimum and maximum of the key. -/
theorem sorted_endpoints {ι K : Type*} [Fintype ι] [LinearOrder K] (key : ι → K)
    (e : Fin (Fintype.card ι) ≃ ι) (he : StrictMono (key ∘ e)) (hm : 0 < Fintype.card ι)
    (lo hi : ι) (hlo : ∀ a, key lo ≤ key a) (hhi : ∀ a, key a ≤ key hi) :
    e ⟨0, hm⟩ = lo ∧ e ⟨Fintype.card ι - 1, by omega⟩ = hi := by
  constructor
  · obtain ⟨l, rfl⟩ := e.surjective lo
    have h := hlo (e ⟨0, hm⟩)
    have : l ≤ ⟨0, hm⟩ := he.le_iff_le.1 h
    have : l = ⟨0, hm⟩ := le_antisymm this (Fin.mk_le_of_le_val (Nat.zero_le _))
    rw [this]
  · obtain ⟨l, rfl⟩ := e.surjective hi
    have h := hhi (e ⟨Fintype.card ι - 1, by omega⟩)
    have h1 : (⟨Fintype.card ι - 1, by omega⟩ : Fin (Fintype.card ι)) ≤ l := he.le_iff_le.1 h
    have : l = ⟨Fintype.card ι - 1, by omega⟩ := by
      apply le_antisymm _ h1
      have := l.2
      rw [Fin.le_def]
      show l.val ≤ Fintype.card ι - 1
      omega
    rw [this]

/-- **Generic sorted walk**: a shortest tour is at most the sorted walk (sum over key-successors)
plus the closing edge `hi → lo`. -/
theorem euclidTourLengthOn_le_succ_add_wrap {ι K : Type*} [Fintype ι] [LinearOrder K]
    (x : ι → Pt) (key : ι → K) (hkey : Function.Injective key) (lo hi : ι)
    (hlo : ∀ a, key lo ≤ key a) (hhi : ∀ a, key a ≤ key hi) :
    euclidTourLengthOn x ≤
      (∑ a, ∑ b, if IsSucc key a b then euclidDist (x a) (x b) else 0) + euclidDist (x hi) (x lo) := by
  have hm : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨lo⟩
  obtain ⟨e, he⟩ := exists_sorted_equiv key hkey
  obtain ⟨h0, h1⟩ := sorted_endpoints key e he hm lo hi hlo hhi
  have hL : euclidTourLengthOn x = euclidTourLength (x ∘ e) := by
    rw [← euclidTourLengthOn_comp_equiv e x, euclidTourLengthOn_fin]
  have hc := euclidTourLength_le_cycleLength (x ∘ e) 1
  rw [hL]
  refine hc.trans (le_of_eq ?_)
  unfold cycleLength
  simp only [Equiv.Perm.coe_one, id_eq, Function.comp]
  rw [cycle_sum_split hm (fun i j => euclidDist (x (e i)) (x (e j))), sum_isSucc_reindex key e he,
    h0, h1]

/-! ## The augmented family: positions in the plane -/

/-- Positions of the augmented family in the ORIGINAL plane coordinates (`Phi` is an involution). -/
def augPtP {n : ℕ} (k : ℕ) (q : Fin n → Pt) (a : Ix n k) : Pt := Phi k (augPt k q a)

lemma augPtP_inl {n : ℕ} (k : ℕ) (p : Fin n → Pt) (i : Fin n) :
    augPtP k (fun i => Phi k (p i)) (Sum.inl i) = p i := by
  simp [augPtP, augPt, Phi_Phi]

lemma augStrip_lt {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (a : Ix n k) : augStrip k q a < k := by
  cases a with
  | inl i => exact strip_lt hk _
  | inr jb => exact jb.1.2

lemma augGKey_lt_iff {n k : ℕ} (q : Fin n → Pt) (a b : Ix n k) :
    augGKey k q a < augGKey k q b ↔
      augStrip k q a < augStrip k q b ∨ (augStrip k q a = augStrip k q b ∧ augKey k q a < augKey k q b) := by
  unfold augGKey
  rw [Prod.Lex.toLex_lt_toLex]

lemma augKey_lt_E {n k : ℕ} (q : Fin n → Pt) (a : Ix n k) (j : Fin k)
    (h : augStrip k q a = j.val) (hne : a ≠ Sum.inr (j, true)) :
    augKey k q a < augKey k q (Sum.inr (j, true)) := by
  unfold augKey
  rw [Prod.Lex.toLex_lt_toLex]
  left
  cases a with
  | inl i => simp [augRank]
  | inr jb =>
    obtain ⟨j', b⟩ := jb
    cases b
    · simp [augRank]
    · exfalso; apply hne
      have : j' = j := Fin.ext (by simpa [augStrip] using h)
      rw [this]

lemma augKey_S_lt {n k : ℕ} (q : Fin n → Pt) (a : Ix n k) (j : Fin k)
    (h : augStrip k q a = j.val) (hne : a ≠ Sum.inr (j, false)) :
    augKey k q (Sum.inr (j, false)) < augKey k q a := by
  unfold augKey
  rw [Prod.Lex.toLex_lt_toLex]
  left
  cases a with
  | inl i => simp [augRank]
  | inr jb =>
    obtain ⟨j', b⟩ := jb
    cases b
    · exfalso; apply hne
      have : j' = j := Fin.ext (by simpa [augStrip] using h)
      rw [this]
    · simp [augRank]

/-- Global successors are the within-strip successors or the connectors `E_j → S_{j+1}`. -/
theorem isSucc_augGKey_iff {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (a b : Ix n k) :
    IsSucc (augGKey k q) a b ↔ IsSuccIn k q a b ∨
      ∃ j j' : Fin k, j'.val = j.val + 1 ∧ a = Sum.inr (j, true) ∧ b = Sum.inr (j', false) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (augGKey_lt_iff q a b).1 h1 with hs | ⟨hs, hK⟩
    · right
      -- a is maximal in its strip
      have haE : ∃ j : Fin k, a = Sum.inr (j, true) := by
        refine ⟨⟨augStrip k q a, augStrip_lt hk q a⟩, ?_⟩
        by_contra hne
        apply h2 (Sum.inr (⟨augStrip k q a, augStrip_lt hk q a⟩, true))
        rw [augGKey_lt_iff, augGKey_lt_iff]
        refine ⟨Or.inr ⟨rfl, augKey_lt_E q a _ rfl hne⟩, Or.inl ?_⟩
        exact hs
      obtain ⟨j, rfl⟩ := haE
      have hbS : ∃ j' : Fin k, b = Sum.inr (j', false) := by
        refine ⟨⟨augStrip k q b, augStrip_lt hk q b⟩, ?_⟩
        by_contra hne
        apply h2 (Sum.inr (⟨augStrip k q b, augStrip_lt hk q b⟩, false))
        rw [augGKey_lt_iff, augGKey_lt_iff]
        refine ⟨Or.inl hs, Or.inr ⟨rfl, augKey_S_lt q b _ rfl hne⟩⟩
      obtain ⟨j', rfl⟩ := hbS
      refine ⟨j, j', ?_, rfl, rfl⟩
      simp only [augStrip] at hs
      by_contra hne
      have hl : j.val + 1 < k := by have := j'.2; omega
      apply h2 (Sum.inr (⟨j.val + 1, hl⟩, false))
      rw [augGKey_lt_iff, augGKey_lt_iff]
      refine ⟨Or.inl ?_, Or.inl ?_⟩ <;> simp only [augStrip] <;> omega
    · left
      refine ⟨hs, hK, ?_⟩
      rintro c ⟨hc, hc1, hc2⟩
      apply h2 c
      rw [augGKey_lt_iff, augGKey_lt_iff]
      exact ⟨Or.inr ⟨hc.symm, hc1⟩, Or.inr ⟨hc.trans hs, hc2⟩⟩
  · rintro (⟨hs, hK, hc⟩ | ⟨j, j', hj, rfl, rfl⟩)
    · refine ⟨(augGKey_lt_iff q a b).2 (Or.inr ⟨hs, hK⟩), ?_⟩
      rintro c ⟨h1, h2⟩
      rw [augGKey_lt_iff] at h1 h2
      have hcs : augStrip k q c = augStrip k q a := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first | omega | (exact h1.1.symm) | (exact h2.1.trans hs.symm)
      apply hc c
      refine ⟨hcs, ?_, ?_⟩
      · rcases h1 with h1 | h1
        · omega
        · exact h1.2
      · rcases h2 with h2 | h2
        · omega
        · exact h2.2
    · have hlt : augStrip k q (Sum.inr (j, true) : Ix n k) < augStrip k q (Sum.inr (j', false) : Ix n k) := by
        simp only [augStrip]; omega
      refine ⟨(augGKey_lt_iff q _ _).2 (Or.inl hlt), ?_⟩
      rintro c ⟨h1, h2⟩
      rw [augGKey_lt_iff] at h1 h2
      have e1 : augStrip k q (Sum.inr (j, true) : Ix n k) = j.val := rfl
      have e2 : augStrip k q (Sum.inr (j', false) : Ix n k) = j'.val := rfl
      rw [e1] at h1
      rw [e2] at h2
      rcases h1 with h1 | ⟨h1, h1'⟩
      · rcases h2 with h2 | ⟨h2, h2'⟩
        · omega
        · have hne : c ≠ Sum.inr (j', false) := by
            rintro rfl; exact lt_irrefl _ h2'
          exact absurd h2' (not_lt.2 (augKey_S_lt q c j' (by omega) hne).le)
      · have hne : c ≠ Sum.inr (j, true) := by
          rintro rfl; exact lt_irrefl _ h1'
        exact absurd h1' (not_lt.2 (augKey_lt_E q c j h1.symm hne).le)

/-- Splitting a successor sum into within-strip successors and connectors. -/
theorem succ_sum_split {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (g : Ix n k → Ix n k → ℝ) :
    (∑ a, ∑ b, if IsSucc (augGKey k q) a b then g a b else 0) =
      (∑ a, ∑ b, if IsSuccIn k q a b then g a b else 0) +
        ∑ j : Fin k, ∑ j' : Fin k,
          if j'.val = j.val + 1 then g (Sum.inr (j, true)) (Sum.inr (j', false)) else 0 := by
  have hconn : (∑ a : Ix n k, ∑ b : Ix n k, if (∃ j j' : Fin k, j'.val = j.val + 1 ∧
        a = Sum.inr (j, true) ∧ b = Sum.inr (j', false)) then g a b else 0) =
      ∑ j : Fin k, ∑ j' : Fin k,
        if j'.val = j.val + 1 then g (Sum.inr (j, true)) (Sum.inr (j', false)) else 0 := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← hconn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [isSucc_augGKey_iff hk]
  by_cases h1 : IsSuccIn k q a b
  · have h2 : ¬ (∃ j j' : Fin k, j'.val = j.val + 1 ∧
        a = Sum.inr (j, true) ∧ b = Sum.inr (j', false)) := by
      rintro ⟨j, j', hj, rfl, rfl⟩
      have := h1.1
      simp only [augStrip] at this
      omega
    simp [h1, h2]
  · by_cases h2 : (∃ j j' : Fin k, j'.val = j.val + 1 ∧
        a = Sum.inr (j, true) ∧ b = Sum.inr (j', false))
    · simp [h1, h2]
    · simp [h1, h2]

/-- The first global key is `S_0` and the last is `E_{k-1}`. -/
theorem augGKey_endpoints {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) :
    (∀ a, augGKey k q (Sum.inr (⟨0, by omega⟩, false)) ≤ augGKey k q a) ∧
    (∀ a, augGKey k q a ≤ augGKey k q (Sum.inr (⟨k - 1, by omega⟩, true))) := by
  constructor
  · intro a
    by_cases ha : a = Sum.inr (⟨0, by omega⟩, false)
    · rw [ha]
    · apply le_of_lt
      rw [augGKey_lt_iff]
      by_cases hs : augStrip k q a = 0
      · right
        refine ⟨hs.symm, augKey_S_lt q a ⟨0, by omega⟩ hs ha⟩
      · left
        show 0 < augStrip k q a
        omega
  · intro a
    by_cases ha : a = Sum.inr (⟨k - 1, by omega⟩, true)
    · rw [ha]
    · apply le_of_lt
      rw [augGKey_lt_iff]
      have hl := augStrip_lt hk q a
      by_cases hs : augStrip k q a = k - 1
      · right
        exact ⟨hs, augKey_lt_E q a ⟨k - 1, by omega⟩ hs ha⟩
      · left
        show augStrip k q a < k - 1
        omega

lemma strip_augPt {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (a : Ix n k) :
    strip k (augPt k q a).2 = augStrip k q a := by
  cases a with
  | inl i => rfl
  | inr jb =>
    obtain ⟨j, b⟩ := jb
    cases b
    · exact strip_cen j.2
    · exact strip_cen j.2

/-- Same-strip edge in the plane: its length is `√(Δτ² + Δy²)` (the orientation flip is common). -/
theorem euclidDist_augPtP_same_strip {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (a b : Ix n k)
    (h : augStrip k q a = augStrip k q b) :
    euclidDist (augPtP k q a) (augPtP k q b) =
      dEdge ((augPt k q b).1 - (augPt k q a).1) ((augPt k q b).2 - (augPt k q a).2) := by
  have hs : strip k (augPt k q a).2 = strip k (augPt k q b).2 := by
    rw [strip_augPt hk, strip_augPt hk, h]
  unfold euclidDist sqDist dEdge augPtP Phi tau
  simp only
  rw [← hs]
  split_ifs
  · congr 1; ring
  · congr 1; ring

/-- Connector `E_j → S_{j+1}` is vertical of length `1/k`. -/
theorem connector_dist {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (j j' : Fin k)
    (hj : j'.val = j.val + 1) :
    euclidDist (augPtP k q (Sum.inr (j, true))) (augPtP k q (Sum.inr (j', false))) = 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : strip k (cen k j) = j.val := strip_cen j.2
  have e2 : strip k (cen k j') = j'.val := strip_cen j'.2
  have hy : cen k j' - cen k j = 1 / (k : ℝ) := by
    unfold cen; rw [hj]; push_cast; field_simp; ring
  have hx : (tau k (1, cen k j)) = tau k (0, cen k j') := by
    unfold tau
    simp only [e1, e2]
    rw [hj]
    by_cases hp : Even j.val
    · have : ¬ Even (j.val + 1) := by simpa [Nat.even_add_one] using hp
      simp [hp, this]
    · have : Even (j.val + 1) := by simpa [Nat.even_add_one] using hp
      simp [hp, this]
  unfold euclidDist sqDist augPtP Phi augPt
  simp only
  rw [hx]
  have : cen k j - cen k j' = -(1 / (k : ℝ)) := by linarith
  rw [this]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_sq, zero_add]
  rw [Real.sqrt_sq (by positivity)]

lemma augPt_mem {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) (j : Fin k) (b : Bool) :
    augPtP k q (Sum.inr (j, b)) ∈ unitSquare := by
  apply Phi_mem_unitSquare
  have h := cen_mem (k := k) j.2
  simp only [Set.mem_Icc] at h
  cases b <;> simp [augPt, unitSquare, h.1, h.2]

/-- The wrap edge `E_{k-1} → S_0` joins two points of the unit square. -/
theorem wrap_dist_le {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) :
    euclidDist (augPtP k q (Sum.inr (⟨k - 1, by omega⟩, true)))
      (augPtP k q (Sum.inr (⟨0, by omega⟩, false))) ≤ Real.sqrt 2 := by
  have h1 := augPt_mem hk q ⟨k - 1, by omega⟩ true
  have h2 := augPt_mem hk q ⟨0, by omega⟩ false
  simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at h1 h2
  unfold euclidDist sqDist
  apply Real.sqrt_le_sqrt
  nlinarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2.1, h2.2.2]

/-- The `k - 1` connectors have total length `(k - 1)/k ≤ 1`. -/
theorem connector_sum_le {n k : ℕ} (hk : 1 ≤ k) (q : Fin n → Pt) :
    (∑ j : Fin k, ∑ j' : Fin k,
      if j'.val = j.val + 1 then
        euclidDist (augPtP k q (Sum.inr (j, true))) (augPtP k q (Sum.inr (j', false))) else 0)
      ≤ 1 - 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ∀ j : Fin k, (∑ j' : Fin k,
      if j'.val = j.val + 1 then
        euclidDist (augPtP k q (Sum.inr (j, true))) (augPtP k q (Sum.inr (j', false))) else 0)
      = if j.val + 1 < k then 1 / (k : ℝ) else 0 := by
    intro j
    by_cases hj : j.val + 1 < k
    · rw [if_pos hj, Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin k)]
      · simp [connector_dist hk q j ⟨j.val + 1, hj⟩ rfl]
      · intro b _ hb
        rw [if_neg]; intro hh; apply hb; ext; simpa using hh
      · simp
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [if_neg]; have := j'.2; omega
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 < m + 1 then 1 / ((m + 1 : ℕ) : ℝ) else 0),
    Finset.sum_range_succ]
  rw [Finset.sum_congr rfl (fun j hj => if_pos (by have := Finset.mem_range.1 hj; omega))]
  simp only [lt_irrefl, if_false, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- **Lemma D (deterministic, all inputs).** -/
theorem walk_le {n k : ℕ} (hk : 1 ≤ k) (p : Fin n → Pt) :
    euclidTourLength p ≤
      succSum k dEdge (fun i => Phi k (p i)) + (1 - 1 / (k : ℝ)) + Real.sqrt 2 := by
  set q : Fin n → Pt := fun i => Phi k (p i) with hq
  have h1 := euclidTourLength_le_aug p (augPtP k q) (fun i => augPtP_inl k p i)
  have h2 := euclidTourLengthOn_le_succ_add_wrap (augPtP k q) (augGKey k q)
    (augGKey_injective k q) (Sum.inr (⟨0, by omega⟩, false))
    (Sum.inr (⟨k - 1, by omega⟩, true)) (augGKey_endpoints hk q).1 (augGKey_endpoints hk q).2
  rw [succ_sum_split hk q] at h2
  have h3 : (∑ a, ∑ b, if IsSuccIn k q a b then euclidDist (augPtP k q a) (augPtP k q b) else 0) =
      succSum k dEdge q := by
    unfold succSum augEdge
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : IsSuccIn k q a b
    · rw [if_pos h, if_pos h]; exact euclidDist_augPtP_same_strip hk q a b h.1
    · rw [if_neg h, if_neg h]
  rw [h3] at h2
  have h4 := connector_sum_le hk q
  have h5 := wrap_dist_le hk q
  linarith

end

end BetaStrip

end BHHLean
