import BHHLean.BetaStrip.Count

/-!
# BetaStrip, module 4: indexed edge sums (no `Finset P`) and the bridge to `succSum`

`pairSum` (RR), `startSum` (SR), `endSum` (RE), `emptySum` (SE) are indicator-weighted indexed sums
of functions of the `Phi`-images `q` (so no strip parity appears).  On the full-measure event
`NoTies` the within-strip successor sum equals their total.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

variable {n : ℕ}

/-- RR: real `a, b` in a common strip, `τ_a < τ_b`, no real point strictly between. -/
def pairSum (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) : ℝ :=
  ∑ a, ∑ b,
    if a ≠ b ∧ strip k (q a).2 = strip k (q b).2 ∧ (q a).1 < (q b).1 ∧
        ∀ c, c ≠ a → c ≠ b →
          ¬ (strip k (q c).2 = strip k (q a).2 ∧ (q a).1 < (q c).1 ∧ (q c).1 < (q b).1)
    then f ((q b).1 - (q a).1) ((q b).2 - (q a).2) else 0

/-- SR: `(S_j, b)` with `b` the first real point of its strip. -/
def startSum (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) : ℝ :=
  ∑ b, if ∀ c, c ≠ b → ¬ (strip k (q c).2 = strip k (q b).2 ∧ (q c).1 < (q b).1)
    then f (q b).1 ((q b).2 - cen k (strip k (q b).2)) else 0

/-- RE: `(a, E_j)` with `a` the last real point of its strip. -/
def endSum (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) : ℝ :=
  ∑ a, if ∀ c, c ≠ a → ¬ (strip k (q c).2 = strip k (q a).2 ∧ (q a).1 < (q c).1)
    then f (1 - (q a).1) (cen k (strip k (q a).2) - (q a).2) else 0

/-- SE: `(S_j, E_j)` for every strip `j` without a real point. -/
def emptySum (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) : ℝ :=
  ∑ j : Fin k, if ∀ c, strip k (q c).2 ≠ j.val then f 1 0 else 0

/-- Total edge sum. -/
def edgeSum (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) : ℝ :=
  pairSum k f q + startSum k f q + endSum k f q + emptySum k f q

/-- No two distinct real points of one strip share a `τ`-coordinate (the event `D`). -/
def NoTies (k : ℕ) (q : Fin n → Pt) : Prop :=
  ∀ a b, a ≠ b → strip k (q a).2 = strip k (q b).2 → (q a).1 ≠ (q b).1

lemma ae_fst_ne {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ∀ᵐ q ∂(unitSquarePi n), (q a).1 ≠ (q b).1 := by
  have hind : ProbabilityTheory.iIndepFun (fun (i : Fin n) (q : Fin n → Pt) => (q i).1)
      (unitSquarePi n) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => unitSquareMeasure)
      (X := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)
  have h2 := (hind.indepFun hab)
  have hma : Measurable (fun q : Fin n → Pt => (q a).1) := measurable_fst.comp (measurable_pi_apply a)
  have hmb : Measurable (fun q : Fin n → Pt => (q b).1) := measurable_fst.comp (measurable_pi_apply b)
  have hmap := h2.map_prod_eq_prod_map_map hma.aemeasurable hmb.aemeasurable
  have hfst : ∀ c : Fin n, (unitSquarePi n).map (fun q : Fin n → Pt => (q c).1) =
      unitSquareMeasure.map Prod.fst := by
    intro c
    have := (measurePreserving_eval (fun _ : Fin n => unitSquareMeasure) c).map_eq
    rw [← this, Measure.map_map measurable_fst (measurable_pi_apply c)]
    rfl
  have hnoatom : NullSingletonClass (unitSquareMeasure.map Prod.fst) := by
    refine ⟨fun x => ?_⟩
    have hx : MeasurableSet ({x} : Set ℝ) := measurableSet_singleton x
    rw [Measure.map_apply measurable_fst hx]
    have : Prod.fst ⁻¹' ({x} : Set ℝ) = ({x} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext z; simp
    rw [this]
    unfold unitSquareMeasure
    rw [Measure.prod_prod]
    simp
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hae : ∀ᵐ z ∂((unitSquarePi n).map (fun q : Fin n → Pt => ((q a).1, (q b).1))),
      z.1 ≠ z.2 := by
    rw [hmap, hfst a, hfst b]
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have : ∀ᵐ y ∂(unitSquareMeasure.map Prod.fst), y ∉ ({x} : Set ℝ) :=
      (Set.countable_singleton x).ae_notMem _
    filter_upwards [this] with y hy
    simpa [eq_comm] using hy
  rwa [ae_map_iff (hma.prodMk hmb).aemeasurable hs] at hae

/-- `NoTies` holds a.s. (diagonal of `ℝ²` is null). -/
theorem ae_noTies (n k : ℕ) : ∀ᵐ q ∂(unitSquarePi n), NoTies k q := by
  unfold NoTies
  rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
  by_cases hab : a = b
  · exact Filter.Eventually.of_forall fun q h => absurd hab h
  · filter_upwards [ae_fst_ne a b hab] with q hq _ _ using hq

/-- Transfer along `Phi`. -/
theorem ae_noTies_Phi (n k : ℕ) :
    ∀ᵐ p ∂(unitSquarePi n), NoTies k (fun i => Phi k (p i)) :=
  (unitSquarePi_map_Phi n k).quasiMeasurePreserving.ae (ae_noTies n k)

section Bridge
variable {k : ℕ}

lemma augKey_lt_iff (q : Fin n → Pt) (a b : Ix n k) :
    augKey k q a < augKey k q b ↔ augRank a < augRank b ∨ augRank a = augRank b ∧
      ((augPt k q a).1 < (augPt k q b).1 ∨
        (augPt k q a).1 = (augPt k q b).1 ∧ augIdx a < augIdx b) := by
  unfold augKey
  simp only [Prod.Lex.toLex_lt_toLex]

lemma succIn_ll (q : Fin n → Pt) (i j : Fin n) :
    IsSuccIn k q (Sum.inl i) (Sum.inl j) ↔ strip k (q i).2 = strip k (q j).2 ∧
      ((q i).1 < (q j).1 ∨ (q i).1 = (q j).1 ∧ i.val < j.val) ∧
      ∀ c : Fin n, ¬(strip k (q c).2 = strip k (q i).2 ∧
        ((q i).1 < (q c).1 ∨ (q i).1 = (q c).1 ∧ i.val < c.val) ∧
        ((q c).1 < (q j).1 ∨ (q c).1 = (q j).1 ∧ c.val < j.val)) := by
  unfold IsSuccIn
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, augKey_lt_iff, augStrip, augRank, augPt,
    augIdx]
  simp

lemma succIn_lr_false (q : Fin n → Pt) (i : Fin n) (j : Fin k) :
    ¬ IsSuccIn k q (Sum.inl i) (Sum.inr (j, false)) := by
  unfold IsSuccIn
  simp [augKey_lt_iff, augRank]

lemma succIn_lr_true (q : Fin n → Pt) (i : Fin n) (j : Fin k) :
    IsSuccIn k q (Sum.inl i) (Sum.inr (j, true)) ↔ strip k (q i).2 = j.val ∧
      ∀ c : Fin n, ¬(strip k (q c).2 = strip k (q i).2 ∧
        ((q i).1 < (q c).1 ∨ (q i).1 = (q c).1 ∧ i.val < c.val)) := by
  unfold IsSuccIn
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, augKey_lt_iff, augStrip, augRank, augPt,
    augIdx]
  simp
  intro h1 h2 a ha
  rw [Fin.le_def]; omega

lemma succIn_rl (q : Fin n → Pt) (i : Fin n) (j : Fin k) :
    IsSuccIn k q (Sum.inr (j, false)) (Sum.inl i) ↔ j.val = strip k (q i).2 ∧
      ∀ c : Fin n, ¬(strip k (q c).2 = j.val ∧
        ((q c).1 < (q i).1 ∨ (q c).1 = (q i).1 ∧ c.val < i.val)) := by
  unfold IsSuccIn
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, augKey_lt_iff, augStrip, augRank, augPt,
    augIdx]
  simp
  intro h1 h2 a ha
  rw [Fin.le_def]; omega

lemma succIn_rr_ft (q : Fin n → Pt) (j j' : Fin k) :
    IsSuccIn k q (Sum.inr (j, false)) (Sum.inr (j', true)) ↔ j.val = j'.val ∧
      ∀ c : Fin n, strip k (q c).2 ≠ j.val := by
  unfold IsSuccIn
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, augKey_lt_iff, augStrip, augRank, augPt,
    augIdx]
  simp
  intro h1 h2 a
  constructor <;> intro ha <;> rw [Fin.le_def] <;> omega

lemma succIn_rr_ff (q : Fin n → Pt) (j j' : Fin k) :
    ¬ IsSuccIn k q (Sum.inr (j, false)) (Sum.inr (j', false)) := by
  unfold IsSuccIn
  simp [augKey_lt_iff, augRank, augPt, augIdx]
  intro h hlt
  simp only [augStrip] at h
  rw [Fin.lt_def] at hlt
  omega

lemma succIn_rr_tt (q : Fin n → Pt) (j j' : Fin k) :
    ¬ IsSuccIn k q (Sum.inr (j, true)) (Sum.inr (j', true)) := by
  unfold IsSuccIn
  simp [augKey_lt_iff, augRank, augPt, augIdx]
  intro h hlt
  simp only [augStrip] at h
  rw [Fin.lt_def] at hlt
  omega

lemma succIn_tl (q : Fin n → Pt) (j : Fin k) (i : Fin n) :
    ¬ IsSuccIn k q (Sum.inr (j, true)) (Sum.inl i) := by
  unfold IsSuccIn
  simp [augKey_lt_iff, augRank]

lemma succIn_tf (q : Fin n → Pt) (j j' : Fin k) :
    ¬ IsSuccIn k q (Sum.inr (j, true)) (Sum.inr (j', false)) := by
  unfold IsSuccIn
  simp [augKey_lt_iff, augRank]


/-- one term of the successor sum -/
def Tm (k : ℕ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) (a b : Ix n k) : ℝ :=
  if IsSuccIn k q a b then augEdge k q f a b else 0

lemma sum_fin_eq {k : ℕ} (s : ℕ) (hs : s < k) (P : Prop) [Decidable P] (g : Fin k → ℝ) :
    ∑ j : Fin k, (if j.val = s ∧ P then g j else 0) = if P then g ⟨s, hs⟩ else 0 := by
  rw [Finset.sum_eq_single ⟨s, hs⟩]
  · simp
  · intro j _ hj
    have : j.val ≠ s := fun h => hj (Fin.ext h)
    simp [this]
  · simp

lemma hlex {q : Fin n → Pt} (hD : NoTies k q) (i c : Fin n)
    (hs : strip k (q c).2 = strip k (q i).2) :
    ((q i).1 < (q c).1 ∨ (q i).1 = (q c).1 ∧ i.val < c.val) ↔ (i ≠ c ∧ (q i).1 < (q c).1) := by
  by_cases hic : i = c
  · subst hic; simp
  · have hne := hD i c hic hs.symm
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact ⟨hic, h⟩
      · exact absurd h hne
    · exact fun h => Or.inl h.2



lemma bridge_RR {q : Fin n → Pt} (hD : NoTies k q) (f : ℝ → ℝ → ℝ) :
    ∑ a, ∑ b, Tm k f q (Sum.inl a) (Sum.inl b) = pairSum k f q := by
  unfold pairSum Tm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine if_congr ?_ (by simp [augEdge, augPt]) rfl
  rw [succIn_ll]
  constructor
  · rintro ⟨hs, hlt, hbet⟩
    have hab : a ≠ b := by
      rintro rfl; simp at hlt
    have h1 := (hlex hD a b hs.symm).1 hlt
    refine ⟨hab, hs, h1.2, fun c hca hcb ⟨hcs, h2, h3⟩ => hbet c ⟨hcs, Or.inl h2, Or.inl h3⟩⟩
  · rintro ⟨hab, hs, hlt, hbet⟩
    refine ⟨hs, Or.inl hlt, fun c ⟨hcs, h2, h3⟩ => ?_⟩
    have hcb : strip k (q b).2 = strip k (q c).2 := hs.symm.trans hcs.symm
    have h2' := (hlex hD a c hcs).1 h2
    have h3' := (hlex hD c b hcb).1 h3
    exact hbet c (Ne.symm h2'.1) h3'.1 ⟨hcs, h2'.2, h3'.2⟩

lemma bridge_SR {q : Fin n → Pt} (hD : NoTies k q) (hk : 1 ≤ k) (f : ℝ → ℝ → ℝ) :
    ∑ j : Fin k, ∑ i, Tm k f q (Sum.inr (j, false)) (Sum.inl i) = startSum k f q := by
  rw [Finset.sum_comm]
  unfold startSum Tm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : ∀ j : Fin k, IsSuccIn k q (Sum.inr (j, false)) (Sum.inl i) ↔
      (j.val = strip k (q i).2 ∧ ∀ c, c ≠ i → ¬ (strip k (q c).2 = strip k (q i).2 ∧
        (q c).1 < (q i).1)) := by
    intro j
    rw [succIn_rl]
    refine and_congr_right fun hj => ?_
    constructor
    · intro hb c hci ⟨hcs, hlt⟩
      exact hb c ⟨hj ▸ hcs ▸ rfl, Or.inl hlt⟩
    · intro hP c ⟨hcs, hL⟩
      have hcs' : strip k (q c).2 = strip k (q i).2 := hcs.trans hj
      have := (hlex hD c i hcs'.symm).1 hL
      exact hP c this.1 ⟨hcs', this.2⟩
  simp only [hiff]
  rw [sum_fin_eq (strip k (q i).2) (strip_lt hk _)]
  refine if_congr Iff.rfl ?_ rfl
  simp [augEdge, augPt]

lemma bridge_RE {q : Fin n → Pt} (hD : NoTies k q) (hk : 1 ≤ k) (f : ℝ → ℝ → ℝ) :
    ∑ i, ∑ j : Fin k, Tm k f q (Sum.inl i) (Sum.inr (j, true)) = endSum k f q := by
  unfold endSum Tm
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : ∀ j : Fin k, IsSuccIn k q (Sum.inl i) (Sum.inr (j, true)) ↔
      (j.val = strip k (q i).2 ∧ ∀ c, c ≠ i → ¬ (strip k (q c).2 = strip k (q i).2 ∧
        (q i).1 < (q c).1)) := by
    intro j
    rw [succIn_lr_true, eq_comm]
    refine and_congr_right fun hj => ?_
    constructor
    · intro hb c hci ⟨hcs, hlt⟩
      exact hb c ⟨hcs, Or.inl hlt⟩
    · intro hP c ⟨hcs, hL⟩
      have := (hlex hD i c hcs).1 hL
      exact hP c (Ne.symm this.1) ⟨hcs, this.2⟩
  simp only [hiff]
  rw [sum_fin_eq (strip k (q i).2) (strip_lt hk _)]
  refine if_congr Iff.rfl ?_ rfl
  simp [augEdge, augPt]

lemma bridge_SE (q : Fin n → Pt) (f : ℝ → ℝ → ℝ) :
    ∑ j : Fin k, ∑ j' : Fin k, Tm k f q (Sum.inr (j, false)) (Sum.inr (j', true)) =
      emptySum k f q := by
  unfold emptySum Tm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · refine if_congr ?_ ?_ rfl
    · rw [succIn_rr_ft]; simp
    · simp [augEdge, augPt]
  · intro j' _ hj'
    refine ite_eq_right_iff.2 fun h => ?_
    rw [succIn_rr_ft] at h
    exact absurd (Fin.ext h.1.symm) hj'
  · simp

end Bridge

/-- **Bridge** (the only place where `NoTies` is used): successor sum = RR + SR + RE + SE. -/
theorem succSum_eq_edgeSum {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt)
    (hD : NoTies k q) : succSum k f q = edgeSum k f q := by
  have h0 : succSum k f q = ∑ a, ∑ b, Tm k f q a b := rfl
  have z1 : ∀ i (j : Fin k), Tm k f q (Sum.inl i) (Sum.inr (j, false)) = 0 := fun i j => by
    simp [Tm, succIn_lr_false]
  have z2 : ∀ (j j' : Fin k), Tm k f q (Sum.inr (j, false)) (Sum.inr (j', false)) = 0 :=
    fun j j' => by simp [Tm, succIn_rr_ff]
  have z3 : ∀ (j j' : Fin k), Tm k f q (Sum.inr (j, true)) (Sum.inr (j', true)) = 0 :=
    fun j j' => by simp [Tm, succIn_rr_tt]
  have z4 : ∀ (j : Fin k) i, Tm k f q (Sum.inr (j, true)) (Sum.inl i) = 0 := fun j i => by
    simp [Tm, succIn_tl]
  have z5 : ∀ (j j' : Fin k), Tm k f q (Sum.inr (j, true)) (Sum.inr (j', false)) = 0 :=
    fun j j' => by simp [Tm, succIn_tf]
  rw [h0]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, z1, z2, z3, z4, z5,
    add_zero, zero_add, Finset.sum_const_zero, Finset.sum_add_distrib]
  rw [bridge_RR hD, bridge_SR hD hk, bridge_RE hD hk, bridge_SE]
  unfold edgeSum
  ring

theorem edgeSum_add (k : ℕ) (f g : ℝ → ℝ → ℝ) (q : Fin n → Pt) :
    edgeSum k (fun t u => f t u + g t u) q = edgeSum k f q + edgeSum k g q := by
  unfold edgeSum pairSum startSum endSum emptySum
  simp only [← Finset.sum_add_distrib]
  have : ∀ (s : Prop) [Decidable s] (x y : ℝ), (if s then x + y else 0) = (if s then x else 0) + (if s then y else 0) := by
    intro s _ x y; split_ifs <;> simp
  simp only [this, Finset.sum_add_distrib]
  ring

theorem measurable_edgeSum (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (edgeSum (n := n) k f) := by
  have hs : ∀ i : Fin n, Measurable fun q : Fin n → Pt => strip k (q i).2 := fun i =>
    (measurable_strip k).comp (measurable_snd.comp (measurable_pi_apply i))
  have h1 : ∀ i : Fin n, Measurable fun q : Fin n → Pt => (q i).1 :=
    fun i => measurable_fst.comp (measurable_pi_apply i)
  have h2 : ∀ i : Fin n, Measurable fun q : Fin n → Pt => (q i).2 :=
    fun i => measurable_snd.comp (measurable_pi_apply i)
  have hcen : ∀ i : Fin n, Measurable fun q : Fin n → Pt => cen k (strip k (q i).2) := fun i =>
    (measurable_from_top (f := cen k)).comp (hs i)
  have hF : ∀ {g1 g2 : (Fin n → Pt) → ℝ}, Measurable g1 → Measurable g2 →
      Measurable fun q => f (g1 q) (g2 q) := fun hg1 hg2 => hf.comp (hg1.prodMk hg2)
  have hP : Measurable (pairSum (n := n) k f) := by
    unfold pairSum
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    refine Measurable.ite ?_ (hF ((h1 b).sub (h1 a)) ((h2 b).sub (h2 a))) measurable_const
    simp only [Set.ofPred_and]
    refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ ?_))
    · exact measurableSet_eq_fun (hs a) (hs b)
    · exact measurableSet_lt (h1 a) (h1 b)
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun c => ?_
      by_cases hca : c = a
      · simp [hca]
      by_cases hcb : c = b
      · simp [hcb]
      have hm := MeasurableSet.compl (MeasurableSet.inter (measurableSet_eq_fun (hs c) (hs a))
        (MeasurableSet.inter (measurableSet_lt (h1 a) (h1 c)) (measurableSet_lt (h1 c) (h1 b))))
      convert hm using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, hca, hcb, ne_eq, not_false_eq_true, forall_const]
  have hS : Measurable (startSum (n := n) k f) := by
    unfold startSum
    refine Finset.measurable_sum _ fun b _ => ?_
    refine Measurable.ite ?_ (hF (h1 b) ((h2 b).sub (hcen b))) measurable_const
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun c => ?_
    by_cases hcb : c = b
    · simp [hcb]
    have hm := MeasurableSet.compl (MeasurableSet.inter (measurableSet_eq_fun (hs c) (hs b))
      (measurableSet_lt (h1 c) (h1 b)))
    convert hm using 1
    ext x; simp [hcb]; tauto
  have hE : Measurable (endSum (n := n) k f) := by
    unfold endSum
    refine Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.ite ?_ (hF (measurable_const.sub (h1 a)) ((hcen a).sub (h2 a)))
      measurable_const
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun c => ?_
    by_cases hca : c = a
    · simp [hca]
    have hm := MeasurableSet.compl (MeasurableSet.inter (measurableSet_eq_fun (hs c) (hs a))
      (measurableSet_lt (h1 a) (h1 c)))
    convert hm using 1
    ext x; simp [hca]; tauto
  have hM : Measurable (emptySum (n := n) k f) := by
    unfold emptySum
    refine Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun c => ?_
    exact (measurableSet_eq_fun (hs c) measurable_const).compl
  exact ((hP.add hS).add hE).add hM

/-- Crude bound on the unit square (at most `n² + 2n + k` terms): gives integrability. -/
theorem edgeSum_abs_le (k : ℕ) {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ t u, |t| ≤ 1 → |u| ≤ 1 → |f t u| ≤ C) (q : Fin n → Pt) (hq : ∀ i, q i ∈ unitSquare) :
    |edgeSum k f q| ≤ ((n : ℝ) ^ 2 + 2 * n + k) * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 (by simp) (by simp))
  have h1 : ∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1 := fun i => by
    have := hq i
    simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  have hcen : ∀ i, 0 ≤ cen k (strip k (q i).2) ∧ cen k (strip k (q i).2) ≤ 1 := fun i => by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp [cen]
    · have := cen_mem (strip_lt hpos (q i).2)
      exact ⟨this.1, this.2⟩
  have hite : ∀ (P : Prop) [Decidable P] (x : ℝ), (P → |x| ≤ C) → |if P then x else 0| ≤ C :=
    fun P _ x h => by split_ifs with hp; exact h hp; simpa using hC0
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ) (D : ℝ), (∀ i ∈ s, |g i| ≤ D) →
      |∑ i ∈ s, g i| ≤ s.card * D := fun s g D h =>
    (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using Finset.sum_le_card_nsmul s _ D h)
  have hpair : |pairSum k f q| ≤ n * (n * C) := by
    unfold pairSum
    have := hsum (Finset.univ : Finset (Fin n)) (fun a => ∑ b : Fin n, if a ≠ b ∧ strip k (q a).2 = strip k (q b).2 ∧ (q a).1 < (q b).1 ∧
        ∀ c, c ≠ a → c ≠ b →
          ¬ (strip k (q c).2 = strip k (q a).2 ∧ (q a).1 < (q c).1 ∧ (q c).1 < (q b).1)
        then f ((q b).1 - (q a).1) ((q b).2 - (q a).2) else 0) ((n : ℝ) * C) ?_
    · simpa using this
    · intro a _
      have := hsum (Finset.univ : Finset (Fin n)) (fun b => if a ≠ b ∧ strip k (q a).2 = strip k (q b).2 ∧ (q a).1 < (q b).1 ∧
        ∀ c, c ≠ a → c ≠ b →
          ¬ (strip k (q c).2 = strip k (q a).2 ∧ (q a).1 < (q c).1 ∧ (q c).1 < (q b).1)
        then f ((q b).1 - (q a).1) ((q b).2 - (q a).2) else 0) C ?_
      · simpa using this
      · intro b _
        refine hite _ _ fun _ => hC _ _ ?_ ?_
        · rw [abs_le]; constructor <;> linarith [h1 a, h1 b]
        · rw [abs_le]; constructor <;> linarith [h1 a, h1 b]
  have hstart : |startSum k f q| ≤ n * C := by
    unfold startSum
    have := hsum (Finset.univ : Finset (Fin n)) (fun b => if ∀ c, c ≠ b → ¬ (strip k (q c).2 = strip k (q b).2 ∧ (q c).1 < (q b).1)
      then f (q b).1 ((q b).2 - cen k (strip k (q b).2)) else 0) C ?_
    · simpa using this
    · intro b _
      refine hite _ _ fun _ => hC _ _ ?_ ?_
      · rw [abs_le]; constructor <;> linarith [h1 b]
      · rw [abs_le]; constructor <;> linarith [h1 b, hcen b]
  have hend : |endSum k f q| ≤ n * C := by
    unfold endSum
    have := hsum (Finset.univ : Finset (Fin n)) (fun a => if ∀ c, c ≠ a → ¬ (strip k (q c).2 = strip k (q a).2 ∧ (q a).1 < (q c).1)
      then f (1 - (q a).1) (cen k (strip k (q a).2) - (q a).2) else 0) C ?_
    · simpa using this
    · intro a _
      refine hite _ _ fun _ => hC _ _ ?_ ?_
      · rw [abs_le]; constructor <;> linarith [h1 a]
      · rw [abs_le]; constructor <;> linarith [h1 a, hcen a]
  have hempty : |emptySum k f q| ≤ k * C := by
    unfold emptySum
    have := hsum (Finset.univ : Finset (Fin k)) (fun j => if ∀ c, strip k (q c).2 ≠ j.val then f 1 0 else 0)
      C ?_
    · simpa using this
    · intro j _
      exact hite _ _ fun _ => hC _ _ (by simp) (by simp)
  unfold edgeSum
  calc _ ≤ |pairSum k f q| + |startSum k f q| + |endSum k f q| + |emptySum k f q| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ n * (n * C) + n * C + n * C + k * C := by linarith
    _ = _ := by ring

theorem integrable_edgeSum (k : ℕ) {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : Measurable (Function.uncurry f)) (hC : ∀ t u, |t| ≤ 1 → |u| ≤ 1 → |f t u| ≤ C) :
    Integrable (edgeSum (n := n) k f) (unitSquarePi n) := by
  refine Integrable.of_bound (measurable_edgeSum k hf).aestronglyMeasurable
    (((n : ℝ) ^ 2 + 2 * n + k) * C) ?_
  filter_upwards [ae_mem_unitSquare_pi n] with q hq
  rw [Real.norm_eq_abs]
  exact edgeSum_abs_le k hC q hq

theorem edgeSum_nonneg (k : ℕ) {f : ℝ → ℝ → ℝ} (hf : ∀ t u, 0 ≤ f t u) (q : Fin n → Pt) :
    0 ≤ edgeSum k f q := by
  unfold edgeSum pairSum startSum endSum emptySum
  have h : ∀ (s : Prop) [Decidable s] (x : ℝ), 0 ≤ x → 0 ≤ (if s then x else 0) :=
    fun s _ x hx => by split_ifs <;> simp [hx]
  have h1 : ∀ s : Finset (Fin n), ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) → 0 ≤ ∑ i ∈ s, g i :=
    fun s g hg => Finset.sum_nonneg fun i _ => hg i
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact h1 _ _ fun a => h1 _ _ fun b => h _ _ (hf _ _)
  · exact h1 _ _ fun b => h _ _ (hf _ _)
  · exact h1 _ _ fun a => h _ _ (hf _ _)
  · exact Finset.sum_nonneg fun (j : Fin k) _ => h _ _ (hf _ _)

/-- `Vsum`: vertical total `Σ |Δy|`. -/
def Vsum (k : ℕ) (q : Fin n → Pt) : ℝ := edgeSum k (fun _ u => |u|) q

/-- `Zsum`: total squared edge length `Σ (Δτ² + Δy²)`. -/
def Zsum (k : ℕ) (q : Fin n → Pt) : ℝ := edgeSum k (fun t u => t ^ 2 + u ^ 2) q

theorem integrable_Vsum (k : ℕ) : Integrable (Vsum (n := n) k) (unitSquarePi n) :=
  integrable_edgeSum k (C := 1) (by fun_prop)
    (fun t u _ hu => by simpa using hu)

theorem integrable_Zsum (k : ℕ) : Integrable (Zsum (n := n) k) (unitSquarePi n) :=
  integrable_edgeSum k (C := 2) (by fun_prop)
    (fun t u ht hu => by
      have h1 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
      have h2 : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
      rw [abs_of_nonneg (by positivity)]; linarith)

/-- **Pointwise L1 bound** (deterministic part of Theorem L). -/
theorem pointwise_L1 {k : ℕ} (hk : 1 ≤ k) (p : Fin n → Pt) (hp : ∀ i, p i ∈ unitSquare)
    (hD : NoTies k (fun i => Phi k (p i))) :
    euclidTourLength p ≤ k + Vsum k (fun i => Phi k (p i)) + 1 + Real.sqrt 2 := by
  have hq : ∀ i, Phi k (p i) ∈ unitSquare := fun i => Phi_mem_unitSquare k (hp i)
  have h1 := walk_le hk p
  have h2 := succSum_dEdge_le_l1 k hk _ hq
  have h3 : (1 : ℝ) / k > 0 := by positivity
  rw [Vsum, ← succSum_eq_edgeSum hk _ _ hD]
  linarith

/-- **Pointwise Cauchy-Schwarz bound** (deterministic part of Theorem J). -/
theorem pointwise_J {k : ℕ} (hk : 1 ≤ k) (p : Fin n → Pt)
    (hD : NoTies k (fun i => Phi k (p i))) :
    euclidTourLength p ≤
      Real.sqrt (((n : ℝ) + k) * Zsum k (fun i => Phi k (p i))) + 1 + Real.sqrt 2 := by
  have h1 := walk_le hk p
  have h2 := succSum_dEdge_le k (fun i => Phi k (p i))
  rw [succSum_one k hk] at h2
  have h3 : (1 : ℝ) / k > 0 := by positivity
  rw [Zsum, ← succSum_eq_edgeSum hk _ _ hD]
  linarith

end

end BetaStrip

end BHHLean
