import BHHLean.Dens.GeneralSquare

/-!
# D3(b), item 8: the shell lemma `W` (deterministic geometry)

For points `x_1..x_n ∈ ℝ²`, `out = {‖x_i‖ > R}` (sup norm).  Dyadic shells
`S_k = {2^k R < ‖x‖ ≤ 2^{k+1} R}`, `m_k = #S_k`, `A = ∑_k 2^k R √m_k`.  Then

* `L(x_out) ≤ 16 A + 55 M` for every `M ≥ max_{out} ‖x_i‖` (`outTour_le_shell`),
* `A ≤ c_δ R^{-δ/2} (∑_{out} ‖x_i‖^{2+δ})^{1/2}` (`shellA_le`),

where `c_δ = (1 - 2^{-δ})^{-1/2}`.  No probability here.
-/

open MeasureTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

/-- `x ∈ Q_R ↔ ‖x‖ ≤ R` (sup norm on `ℝ × ℝ`). -/
theorem mem_sqR_iff {R : ℝ} {x : Pt} : x ∈ sqR R ↔ ‖x‖ ≤ R := by
  simp only [sqR, Set.mem_prod, Set.mem_Icc, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]

/-- The out-of-`Q_R` part of a tuple, as a family indexed by a subtype. -/
def outTour {n : ℕ} (x : Fin n → Pt) (R : ℝ) : ℝ :=
  euclidTourLengthOn (fun i : {i : Fin n // R < ‖x i‖} => x i)

/-- Number of points of `x` in the shell `2^k R < ‖x_i‖ ≤ 2^{k+1} R`. -/
def shellCount {n : ℕ} (x : Fin n → Pt) (R : ℝ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R).card

/-- `A = ∑_{k<K} 2^k R √m_k`. -/
def shellA {n : ℕ} (x : Fin n → Pt) (R : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, 2 ^ k * R * Real.sqrt (shellCount x R k)

/-- `p`-th power of the norm, on the points outside `Q_R` only. -/
def outFn (p R : ℝ) (x : Pt) : ℝ := if R < ‖x‖ then ‖x‖ ^ p else 0

/-- `∑_{out} ‖x_i‖^p`. -/
def outSum {n : ℕ} (x : Fin n → Pt) (R p : ℝ) : ℝ := ∑ i, outFn p R (x i)

/-- `c_δ = (1 - 2^{-δ})^{-1/2}`. -/
def shellConst (δ : ℝ) : ℝ := (Real.sqrt (1 - (2 : ℝ) ^ (-δ)))⁻¹

theorem outFn_nonneg (p R : ℝ) (x : Pt) : 0 ≤ outFn p R x := by
  unfold outFn
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_refl _

theorem outSum_nonneg {n : ℕ} (x : Fin n → Pt) (R p : ℝ) : 0 ≤ outSum x R p :=
  Finset.sum_nonneg fun _ _ => outFn_nonneg _ _ _

theorem shellConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < shellConst δ := by
  unfold shellConst
  have : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact inv_pos.2 (Real.sqrt_pos.2 (by linarith))

/-- **Strip bound in a centred square.**  `‖y_i‖ ≤ r` for all `i` gives
`L(y) ≤ 2r (4 √k + 4)` (scaling of `euclidTourLength_unitSquare_le`). -/
theorem euclidTourLengthOn_le_of_norm_le {ι : Type*} [Fintype ι] (y : ι → Pt) {r : ℝ} (hr : 0 < r)
    (hy : ∀ i, ‖y i‖ ≤ r) :
    euclidTourLengthOn y ≤ 2 * r * (4 * Real.sqrt (Fintype.card ι) + 4) := by
  unfold euclidTourLengthOn
  set z : Fin (Fintype.card ι) → Pt := fun k => y ((Fintype.equivFin ι).symm k) with hz
  have h1 := euclidTourLength_affToUnit hr z
  have h2 := euclidTourLength_unitSquare_le (fun k => affToUnit r (z k))
    (fun k => affToUnit_mem hr (mem_sqR_iff.2 (hy _)))
  rw [h1] at h2
  have h3 : 0 < 2 * r := by positivity
  rw [inv_mul_le_iff₀ h3] at h2
  exact h2

theorem euclidDist_zero_le (a : Pt) : euclidDist a 0 ≤ Real.sqrt 2 * ‖a‖ := by
  unfold euclidDist
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : a.1 ^ 2 ≤ ‖a‖ ^ 2 := by
    have := norm_fst_le a
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg a.1, sq_abs a.1]
  have h2 : a.2 ^ 2 ≤ ‖a‖ ^ 2 := by
    have := norm_snd_le a
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg a.2, sq_abs a.2]
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [sqDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
  linarith

theorem euclidDist_le_norm_add (a b : Pt) : euclidDist a b ≤ Real.sqrt 2 * (‖a‖ + ‖b‖) := by
  have h := euclidDist_triangle a 0 b
  have h2 := euclidDist_zero_le a
  have h3 := euclidDist_zero_le b
  rw [euclidDist_comm 0 b] at h
  linarith

/-- Insertion of a class `a ∉ S`. -/
def insertClassEquiv {ι : Type*} (c : ι → ℕ) (S : Finset ℕ) (a : ℕ) (ha : a ∉ S) :
    {i // c i ∈ S} ⊕ {i // c i = a} ≃ {i // c i ∈ insert a S} where
  toFun := Sum.elim (fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
    (fun i => ⟨i.1, by rw [i.2]; exact Finset.mem_insert_self _ _⟩)
  invFun := fun i => if h : c i.1 = a then Sum.inr ⟨i.1, h⟩ else
    Sum.inl ⟨i.1, by have := i.2; rw [Finset.mem_insert] at this; tauto⟩
  left_inv := by
    rintro (i | i)
    · have : c i.1 ≠ a := fun h => ha (h ▸ i.2)
      simp [this]
    · simp [i.2]
  right_inv := by
    rintro ⟨i, hi⟩
    by_cases h : c i = a <;> simp [h]

/-- Chain of G3 merges over the nonempty shells. -/
theorem chain_le {ι : Type*} [Fintype ι] (y : ι → Pt) (c : ι → ℕ) {R : ℝ} (hR : 0 < R)
    (hy : ∀ i, 2 ^ c i * R < ‖y i‖ ∧ ‖y i‖ ≤ 2 ^ (c i + 1) * R) (S : Finset ℕ) :
    (∀ k ∈ S, ∃ i, c i = k) →
      euclidTourLengthOn (fun i : {i // c i ∈ S} => y i) ≤
        ∑ k ∈ S, euclidTourLengthOn (fun i : {i // c i = k} => y i) +
          8 * Real.sqrt 2 * R * ∑ k ∈ S, (2:ℝ) ^ k := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro _
    have hE : IsEmpty {i // c i ∈ (∅ : Finset ℕ)} := ⟨fun i => by simpa using i.2⟩
    simp [euclidTourLengthOn_isEmpty]
  | insert a S hlt ih =>
    intro hne
    have ha : a ∉ S := fun h => lt_irrefl _ (hlt a h)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hxa : euclidTourLengthOn (fun i : {i // c i ∈ insert a S} => y i) =
        euclidTourLengthOn (Sum.elim (fun i : {i // c i ∈ S} => y i)
          (fun i : {i // c i = a} => y i)) := by
      rw [← euclidTourLengthOn_comp_equiv (insertClassEquiv c S a ha)]
      congr 1
      funext i; rcases i with i | i <;> rfl
    rw [hxa]
    have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hne' : ∀ k ∈ S, ∃ i, c i = k := fun k hk => hne k (Finset.mem_insert_of_mem hk)
    have ih' := ih hne'
    have hpos : ∀ k : ℕ, (0:ℝ) < 2 ^ k := fun k => by positivity
    rcases S.eq_empty_or_nonempty with rfl | ⟨b, hbS⟩
    · have hE : IsEmpty {i // c i ∈ (∅ : Finset ℕ)} := ⟨fun i => by simpa using i.2⟩
      have h1 := euclidTourLengthOn_comp_equiv
        (Equiv.emptySum {i // c i ∈ (∅ : Finset ℕ)} {i // c i = a})
        (fun i : {i // c i = a} => y i)
      have h2 : ((fun i : {i // c i = a} => y i) ∘
          (Equiv.emptySum {i // c i ∈ (∅ : Finset ℕ)} {i // c i = a})) =
          Sum.elim (fun i : {i // c i ∈ (∅ : Finset ℕ)} => y i) (fun i : {i // c i = a} => y i) := by
        funext i; rcases i with i | i
        · exact isEmptyElim i
        · rfl
      rw [h2] at h1
      rw [h1]
      simp only [Finset.sum_empty, add_zero]
      have : 0 ≤ 8 * Real.sqrt 2 * R * (2:ℝ) ^ a := by positivity
      linarith
    · obtain ⟨i₁, hi₁⟩ := hne' b hbS
      obtain ⟨i₂, hi₂⟩ := hne a (Finset.mem_insert_self _ _)
      have hmerge := euclidTourLengthOn_sum_le (fun i : {i // c i ∈ S} => y i)
        (fun i : {i // c i = a} => y i) ⟨i₁, by rw [hi₁]; exact hbS⟩ ⟨i₂, hi₂⟩
      have hba : (2:ℝ) ^ b ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (hlt b hbS).le
      have hd : euclidDist (y i₁) (y i₂) ≤ Real.sqrt 2 * (4 * 2 ^ a * R) := by
        refine (euclidDist_le_norm_add _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ hsqrt
        have t1 := (hy i₁).2
        have t2 := (hy i₂).2
        rw [hi₁] at t1
        rw [hi₂] at t2
        have : (2:ℝ) ^ (b + 1) * R ≤ 2 ^ a * 2 * R := by
          rw [pow_succ]; nlinarith [hpos b, hR]
        have : (2:ℝ) ^ (a + 1) * R = 2 ^ a * 2 * R := by rw [pow_succ]
        nlinarith
      simp only [] at hmerge
      have : 2 * euclidDist (y i₁) (y i₂) ≤ 8 * Real.sqrt 2 * R * 2 ^ a := by nlinarith
      nlinarith

theorem exists_shell_idx {R r : ℝ} {K : ℕ} (h1 : R < r) (h2 : r ≤ 2 ^ K * R) :
    ∃ k, k < K ∧ 2 ^ k * R < r ∧ r ≤ 2 ^ (k + 1) * R := by
  have hK : K ≠ 0 := by
    rintro rfl; simp at h2; linarith
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  have hex : ∃ k, r ≤ 2 ^ (k + 1) * R := ⟨K', h2⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · exact Nat.lt_succ_of_le (Nat.find_min' hex h2)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; simpa using h1
    · have := Nat.find_min hex (Nat.sub_lt h one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at this
      exact not_le.1 this

theorem sum_two_pow_le (m : ℕ) : ∑ k ∈ Finset.range m, (2:ℝ) ^ k ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; nlinarith

/-- **Shell lemma, tour half (W1).**  `L(x_out) ≤ 16 A + 55 M` for every `M` bounding the norms of
the out-points; `K` shells cover the points (`‖x_i‖ ≤ 2^K R`). -/
theorem outTour_le_shell {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) {K : ℕ}
    (hK : ∀ i, ‖x i‖ ≤ 2 ^ K * R) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, R < ‖x i‖ → ‖x i‖ ≤ M) :
    outTour x R ≤ 16 * shellA x R K + 55 * M := by
  classical
  set y : {i : Fin n // R < ‖x i‖} → Pt := fun i => x i.1 with hydef
  have hex : ∀ i : {i : Fin n // R < ‖x i‖}, ∃ k, k < K ∧ 2 ^ k * R < ‖x i.1‖ ∧
      ‖x i.1‖ ≤ 2 ^ (k + 1) * R := fun i => exists_shell_idx i.2 (hK i.1)
  choose c hcK hc1 hc2 using hex
  have hy : ∀ i, 2 ^ c i * R < ‖y i‖ ∧ ‖y i‖ ≤ 2 ^ (c i + 1) * R := fun i => ⟨hc1 i, hc2 i⟩
  set S : Finset ℕ := Finset.univ.image c with hS
  have hSne : ∀ k ∈ S, ∃ i, c i = k := fun k hk => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hk
    exact ⟨i, hi⟩
  have hSK : S ⊆ Finset.range K := fun k hk => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (hcK i)
  have hchain := chain_le y c hR hy S hSne
  have hall : euclidTourLengthOn (fun i : {i // c i ∈ S} => y i) = outTour x R := by
    have := euclidTourLengthOn_comp_equiv (Equiv.subtypeUnivEquiv
      (p := fun i => c i ∈ S) (fun i => Finset.mem_image_of_mem c (Finset.mem_univ i))) y
    unfold outTour
    rw [← this]
    rfl
  rw [hall] at hchain
  -- per-shell strip bound
  have hshell : ∀ k ∈ S, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      16 * (2 ^ k * R * Real.sqrt (shellCount x R k)) + 16 * (2 ^ k * R) := by
    intro k _
    have hr : (0:ℝ) < 2 ^ (k + 1) * R := by positivity
    have h1 := euclidTourLengthOn_le_of_norm_le (fun i : {i // c i = k} => y i.1) hr
      (fun i => by have := (hy i.1).2; rw [i.2] at this; exact this)
    have hcard : (Fintype.card {i // c i = k} : ℝ) ≤ shellCount x R k := by
      have : Fintype.card {i // c i = k} ≤ shellCount x R k := by
        unfold shellCount
        rw [← Fintype.card_coe]
        have hmem : ∀ i : {i // c i = k}, i.1.1 ∈
            Finset.univ.filter fun j : Fin n => 2 ^ k * R < ‖x j‖ ∧ ‖x j‖ ≤ 2 ^ (k + 1) * R := by
          intro i
          have h := hy i.1
          rw [i.2] at h
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        refine Fintype.card_le_of_injective (fun i => ⟨i.1.1, hmem i⟩) ?_
        intro i j hij
        have : i.1.1 = j.1.1 := congrArg Subtype.val (a₁ := (⟨i.1.1, hmem i⟩ : ↥(Finset.univ.filter fun j : Fin n => 2 ^ k * R < ‖x j‖ ∧ ‖x j‖ ≤ 2 ^ (k + 1) * R))) (a₂ := ⟨j.1.1, hmem j⟩) hij
        exact Subtype.ext (Subtype.ext this)
      exact_mod_cast this
    have hsq := Real.sqrt_le_sqrt hcard
    have e : 2 * (2 ^ (k + 1) * R) = 4 * (2 ^ k * R) := by ring
    calc _ ≤ _ := h1
      _ = 4 * (2 ^ k * R) * (4 * Real.sqrt (Fintype.card {i // c i = k}) + 4) := by rw [e]
      _ ≤ 4 * (2 ^ k * R) * (4 * Real.sqrt (shellCount x R k) + 4) := by
          gcongr
      _ = _ := by ring
  have hA : ∑ k ∈ S, 2 ^ k * R * Real.sqrt (shellCount x R k) ≤ shellA x R K :=
    Finset.sum_le_sum_of_subset_of_nonneg hSK (fun k _ _ => by positivity)
  have hG : R * ∑ k ∈ S, (2:ℝ) ^ k ≤ 2 * M := by
    rcases S.eq_empty_or_nonempty with h | hne
    · rw [h]; simp; linarith
    · set kmax := S.max' hne
      obtain ⟨i, hi⟩ := hSne kmax (S.max'_mem hne)
      have hsub : S ⊆ Finset.range (kmax + 1) := fun k hk =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (S.le_max' k hk))
      have h1 : ∑ k ∈ S, (2:ℝ) ^ k ≤ 2 ^ (kmax + 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (sum_two_pow_le _)
      have h2 := hc1 i
      have h3 := hM i.1 i.2
      rw [hi] at h2
      have : R * 2 ^ (kmax + 1) = 2 * (2 ^ kmax * R) := by ring
      nlinarith
  have hsum : ∑ k ∈ S, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      16 * shellA x R K + 16 * (R * ∑ k ∈ S, (2:ℝ) ^ k) := by
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    nlinarith [hA]
  have hs2 : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have : 8 * Real.sqrt 2 * R * ∑ k ∈ S, (2:ℝ) ^ k ≤ 8 * Real.sqrt 2 * (2 * M) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  nlinarith [Real.sqrt_nonneg 2]

theorem shell_key {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (shellCount x R k : ℝ) * (2 ^ k * R) ^ (2 + δ) ≤
      ∑ i ∈ Finset.univ.filter (fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R),
        ‖x i‖ ^ (2 + δ) := by
  have h := Finset.card_nsmul_le_sum
    (Finset.univ.filter (fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R))
    (fun i => ‖x i‖ ^ (2 + δ)) ((2 ^ k * R) ^ (2 + δ)) (by
      intro i hi
      have := (Finset.mem_filter.1 hi).2.1
      exact Real.rpow_le_rpow (by positivity) this.le (by linarith))
  simpa [shellCount, nsmul_eq_mul] using h

/-- Shell sums are bounded by the out-sum (shells are disjoint). -/
theorem shell_sum_le_outSum {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) (δ : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      ∑ i ∈ Finset.univ.filter (fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R),
        ‖x i‖ ^ (2 + δ) ≤ outSum x R (2 + δ) := by
  have hdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint
      (fun k => Finset.univ.filter (fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hia hib
    have h1 := (Finset.mem_filter.1 hia).2
    have h2 := (Finset.mem_filter.1 hib).2
    rcases lt_or_gt_of_ne hab with h | h
    · have : (2:ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h
      nlinarith [h1.2, h2.1, mul_le_mul_of_nonneg_right this hR.le]
    · have : (2:ℝ) ^ (b + 1) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
      nlinarith [h1.1, h2.2, mul_le_mul_of_nonneg_right this hR.le]
  rw [← Finset.sum_biUnion hdisj]
  unfold outSum
  calc _ = ∑ i ∈ (Finset.range K).biUnion
        (fun k => Finset.univ.filter (fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R)),
        outFn (2 + δ) R (x i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hi
        have h1 := (Finset.mem_filter.1 hk).2
        have hR' : R < ‖x i‖ := by
          have : R ≤ 2 ^ k * R := by
            have := one_le_pow₀ (M₀ := ℝ) (by norm_num : (1:ℝ) ≤ 2) (n := k)
            nlinarith
          linarith [h1.1]
        simp [outFn, hR']
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => outFn_nonneg _ _ _)

/-- **Shell lemma, Cauchy-Schwarz half (W2).** -/
theorem shellA_le {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    shellA x R K ≤ shellConst δ * R ^ (-δ / 2) * Real.sqrt (outSum x R (2 + δ)) := by
  set q : ℝ := (2 : ℝ) ^ (-δ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqk : ∀ k : ℕ, 0 < q ^ k := fun k => pow_pos hq0 k
  have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR _
  -- Cauchy-Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun k => Real.sqrt (q ^ k))
    (fun k => 2 ^ k * R * Real.sqrt (shellCount x R k) / Real.sqrt (q ^ k))
  have hfg : ∀ k ∈ Finset.range K, Real.sqrt (q ^ k) *
      (2 ^ k * R * Real.sqrt (shellCount x R k) / Real.sqrt (q ^ k)) =
      2 ^ k * R * Real.sqrt (shellCount x R k) := by
    intro k _
    have : 0 < Real.sqrt (q ^ k) := Real.sqrt_pos.2 (hqk k)
    field_simp
  rw [Finset.sum_congr rfl hfg] at hcs
  change shellA x R K ^ 2 ≤ _ at hcs
  have hgeom : ∑ k ∈ Finset.range K, Real.sqrt (q ^ k) ^ 2 ≤ (1 - q)⁻¹ := by
    have h1 := mul_neg_geom_sum q K
    have : ∑ k ∈ Finset.range K, Real.sqrt (q ^ k) ^ 2 = ∑ k ∈ Finset.range K, q ^ k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hqk k).le
    rw [this]
    have h2 : (1 - q) * ∑ k ∈ Finset.range K, q ^ k ≤ 1 := by
      rw [h1]; have := hqk K; linarith
    have h3 : (0:ℝ) < 1 - q := by linarith
    calc ∑ k ∈ Finset.range K, q ^ k
        = (1 - q)⁻¹ * ((1 - q) * ∑ k ∈ Finset.range K, q ^ k) := by field_simp
      _ ≤ (1 - q)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 h3.le)
      _ = _ := mul_one _
  have hg : ∑ k ∈ Finset.range K,
      (2 ^ k * R * Real.sqrt (shellCount x R k) / Real.sqrt (q ^ k)) ^ 2 ≤
      R ^ (-δ) * outSum x R (2 + δ) := by
    have hterm : ∀ k ∈ Finset.range K,
        (2 ^ k * R * Real.sqrt (shellCount x R k) / Real.sqrt (q ^ k)) ^ 2 ≤
        R ^ (-δ) * ∑ i ∈ Finset.univ.filter
          (fun i => 2 ^ k * R < ‖x i‖ ∧ ‖x i‖ ≤ 2 ^ (k + 1) * R), ‖x i‖ ^ (2 + δ) := by
      intro k _
      have hk1 : ((2:ℝ) ^ k) ^ δ * q ^ k = 1 := by
        rw [hq, ← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 ^ (-δ) : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        have : (k:ℝ) * δ + -δ * k = 0 := by ring
        rw [this, Real.rpow_zero]
      have hkey := shell_key x hR hδ k
      have hexp : (2 ^ k * R : ℝ) ^ (2 + δ) = (2 ^ k * R) ^ 2 * (((2:ℝ) ^ k) ^ δ * R ^ δ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_two, Real.mul_rpow (by positivity) hR.le]
      have hRneg : R ^ (-δ) = (R ^ δ)⁻¹ := Real.rpow_neg hR.le δ
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hqk k).le]
      rw [hexp] at hkey
      have hqk' : q ^ k = (((2:ℝ) ^ k) ^ δ)⁻¹ := by
        exact eq_inv_of_mul_eq_one_right hk1
      rw [hqk', hRneg]
      have hp : (0:ℝ) < ((2:ℝ) ^ k) ^ δ := by positivity
      rw [div_inv_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hRδ]
      nlinarith [hkey]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (shell_sum_le_outSum x hR δ K) (by positivity)
  have hA0 : 0 ≤ shellA x R K := Finset.sum_nonneg fun k _ => by positivity
  have hA2 : shellA x R K ^ 2 ≤ (1 - q)⁻¹ * (R ^ (-δ) * outSum x R (2 + δ)) :=
    hcs.trans (mul_le_mul hgeom hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.2 (by linarith)))
  have hO := outSum_nonneg x R (2 + δ)
  have := Real.sqrt_le_sqrt hA2
  rw [Real.sqrt_sq hA0] at this
  refine this.trans (le_of_eq ?_)
  unfold shellConst
  have hRs : Real.sqrt (R ^ (-δ)) = R ^ (-δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
    congr 1; ring
  rw [Real.sqrt_mul (by exact inv_nonneg.2 (by linarith)), Real.sqrt_mul (by positivity),
    Real.sqrt_inv, hRs]
  ring

/-- **Shell lemma W** (both halves). -/
theorem outTour_le {n : ℕ} (x : Fin n → Pt) {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, R < ‖x i‖ → ‖x i‖ ≤ M) :
    outTour x R ≤ 16 * (shellConst δ * R ^ (-δ / 2) * Real.sqrt (outSum x R (2 + δ))) + 55 * M := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i, ‖x i‖ ≤ 2 ^ K * R := by
    choose K hK using fun i => pow_unbounded_of_one_lt (‖x i‖ / R) (by norm_num : (1 : ℝ) < 2)
    refine ⟨Finset.univ.sup K, fun i => ?_⟩
    have h2 : (2 : ℝ) ^ (K i) ≤ 2 ^ (Finset.univ.sup K) :=
      pow_le_pow_right₀ (by norm_num) (Finset.le_sup (Finset.mem_univ i))
    have := (div_lt_iff₀ hR).1 ((hK i).trans_le h2)
    linarith
  have h1 := outTour_le_shell x hR hK hM0 hM
  have h2 := shellA_le x hR hδ K
  linarith

end

end Dens

end BHHLean
