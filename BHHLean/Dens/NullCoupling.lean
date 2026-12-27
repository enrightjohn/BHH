import BHHLean.Dens.CellsTour
import BHHLean.Dens.TVCoupling

/-!
# D3(a), item 4 (C4): D-TV for couplings that differ only on a null set sitting in few cells

`κ` a coupling of `μ` and `ν` (both carried by `S`).  `N` measurable.  Assume
* (`hdiff`) the coordinates can differ only when `p.1 ∈ N`;
* (`hcell`) when `p.1 ∈ N` lies in a cell of `Wc`, `p.2` lies in the closed square of that cell;
* (`hrest`) `κ{p.1 ∈ N, cell(p.1) ∉ Wc} ≤ ε`;
* `#Wc ≤ ε m²`.
Then `|lawTour μ n - lawTour ν n| ≤ 16 √(n ε) + C(m)`, `C(m)` independent of `n`.

Proof: index sets from `X_i` alone: `G = {X_i ∉ N}` (`Y = X` there), `D1 = {X_i ∈ N, cell ∈ Wc}`,
`D2 = {X_i ∈ N, cell ∉ Wc}`.  Pointwise (G1 + two G3 merges, each `≤ 2√2`):
`L(X) ≤ L(Y) + L(X_{D1}) + L(X_{D2}) + 4√2` and symmetrically; C2 on `D1`, strip on `D2`;
`E √|D1| ≤ √n`, `E √|D2| ≤ √(n ε)` (Jensen/AM-GM).  Clone of `TVCoupling.lean`.
The constant 16 (not 8) is the D3 review F2 (the proof gives 8; 16 is a safe weakening).
-/

open MeasureTheory Set

namespace BHHLean
namespace Dens
noncomputable section

open Classical in
/-- Generic two-way split: `L A ≤ L (A|p) + L (A|¬p) + 2√2`. -/
lemma tourOn_split_le {ι : Type*} [Fintype ι] (A : ι → Pt) (hA : ∀ i, A i ∈ unitSquare)
    (p : ι → Prop) :
    euclidTourLengthOn A ≤ euclidTourLengthOn (fun i : {i // p i} => A i) +
      euclidTourLengthOn (fun i : {i // ¬ p i} => A i) + 2 * Real.sqrt 2 := by
  have h0 : ∀ {κ : Type _} [Fintype κ] (B : κ → Pt), 0 ≤ euclidTourLengthOn B := fun B => by
    unfold euclidTourLengthOn; exact euclidTourLength_nonneg _
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  by_cases h1 : IsEmpty {i // p i}
  · let e : {i // ¬ p i} ≃ ι := Equiv.subtypeUnivEquiv (fun i => fun h => h1.false ⟨i, h⟩)
    have := euclidTourLengthOn_comp_equiv e A
    have h2 : euclidTourLengthOn (fun i : {i // ¬ p i} => A i) = euclidTourLengthOn A := by
      convert this using 2 <;> (funext i; rfl)
    have := h0 (fun i : {i // p i} => A i)
    linarith
  by_cases h2 : IsEmpty {i // ¬ p i}
  · let e : {i // p i} ≃ ι := Equiv.subtypeUnivEquiv (fun i => by
      by_contra h; exact h2.false ⟨i, h⟩)
    have := euclidTourLengthOn_comp_equiv e A
    have h3 : euclidTourLengthOn (fun i : {i // p i} => A i) = euclidTourLengthOn A := by convert this using 2 <;> (funext i; rfl)
    have := h0 (fun i : {i // ¬ p i} => A i)
    linarith
  rw [not_isEmpty_iff] at h1 h2
  obtain ⟨a⟩ := h1
  obtain ⟨b⟩ := h2
  have hm := euclidTourLengthOn_sum_le (fun i : {i // p i} => A i) (fun i : {i // ¬ p i} => A i) a b
  have hd : euclidDist (A a) (A b) ≤ Real.sqrt 2 := euclidDist_le_sqrt_two (hA _) (hA _)
  have he : euclidTourLengthOn A = euclidTourLengthOn (Sum.elim (fun i : {i // p i} => A i)
      (fun i : {i // ¬ p i} => A i)) := by
    have := euclidTourLengthOn_comp_equiv (Equiv.sumCompl p) A
    rw [← this]
    congr 1
    funext s; cases s <;> simp
  rw [he]; linarith

open Classical in
/-- Three-way split by `q`, then `r` inside `q`. -/
lemma tourOn_split3 {n : ℕ} (z : Fin n → Pt) (hz : ∀ i, z i ∈ unitSquare) (q r : Fin n → Prop) :
    euclidTourLength z ≤ euclidTourLengthOn (fun i : {i // ¬ q i} => z i) +
      euclidTourLengthOn (fun i : {i // q i ∧ r i} => z i) +
      euclidTourLengthOn (fun i : {i // q i ∧ ¬ r i} => z i) + 4 * Real.sqrt 2 := by
  have h1 := tourOn_split_le z hz q
  rw [euclidTourLengthOn_fin] at h1
  have h2 := tourOn_split_le (fun i : {i // q i} => z i) (fun i => hz _) (fun i => r i.1)
  have e1 := euclidTourLengthOn_comp_equiv (Equiv.subtypeSubtypeEquivSubtypeInter q r)
    (fun i : {i // q i ∧ r i} => z i)
  have e2 := euclidTourLengthOn_comp_equiv (Equiv.subtypeSubtypeEquivSubtypeInter q (fun i => ¬ r i))
    (fun i : {i // q i ∧ ¬ r i} => z i)
  have e1' : euclidTourLengthOn (fun i : {i // q i} => z i) = 0 ∨ True := Or.inr trivial
  have a1 : euclidTourLengthOn (fun i : {i : {i // q i} // r i.1} => z i.1) =
      euclidTourLengthOn (fun i : {i // q i ∧ r i} => z i) := e1
  have a2 : euclidTourLengthOn (fun i : {i : {i // q i} // ¬ r i.1} => z i.1) =
      euclidTourLengthOn (fun i : {i // q i ∧ ¬ r i} => z i) := e2
  linarith

lemma tourOn_cells {m : ℕ} [NeZero m] (Wc : Finset (Fin m × Fin m)) {ι : Type*} [Fintype ι]
    (z : ι → Pt) (hz : ∀ i, ∃ c ∈ Wc, inCell m c (z i)) :
    euclidTourLengthOn z ≤ 4 * Real.sqrt (Wc.card * Fintype.card ι) / m + 4 * Wc.card / m +
      cellSubaddConst * m := by
  unfold euclidTourLengthOn
  exact euclidTourLength_le_of_mem_cells (NeZero.pos m) Wc _ (fun k => hz _)

open Classical in
/-- The deterministic core: `z` in the unit square, `w` equal to `z` off `q`. -/
lemma null_core {n : ℕ} (z w : Fin n → Pt) (hz : ∀ i, z i ∈ unitSquare)
    (hw : ∀ i, w i ∈ unitSquare) {m : ℕ} [NeZero m] (Wc : Finset (Fin m × Fin m))
    (q r : Fin n → Prop) (hG : ∀ i, ¬ q i → w i = z i)
    (hD : ∀ i, q i → r i → ∃ c ∈ Wc, inCell m c (z i)) :
    euclidTourLength z ≤ euclidTourLength w +
      (4 * Real.sqrt (Wc.card * (Finset.univ.filter fun i => q i ∧ r i).card)
          / m + 4 * Wc.card / m + cellSubaddConst * m) +
      (4 * Real.sqrt (Finset.univ.filter fun i => q i ∧ ¬ r i).card + 4) +
      4 * Real.sqrt 2 := by
  have h3 := tourOn_split3 z hz q r
  have hA : euclidTourLengthOn (fun i : {i // ¬ q i} => z i) ≤ euclidTourLength w := by
    have : (fun i : {i // ¬ q i} => z i) = w ∘ Subtype.val := by
      funext i; exact (hG i.1 i.2).symm
    rw [this]; exact tvAux_on_le w _ Subtype.val_injective
  have hB := tourOn_cells Wc (fun i : {i // q i ∧ r i} => z i) (fun i => hD i.1 i.2.1 i.2.2)
  have hC := tvAux_on_strip (fun i : {i // q i ∧ ¬ r i} => z i) (fun i => hz _)
  rw [Fintype.card_subtype] at hB hC
  linarith

open Classical in
theorem euclidTourLength_le_add_null {n : ℕ} (x y : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare)
    (hy : ∀ i, y i ∈ unitSquare) {m : ℕ} [NeZero m] (Wc : Finset (Fin m × Fin m)) (N : Set Pt)
    (hG : ∀ i, x i ∉ N → y i = x i) :
    euclidTourLength x ≤ euclidTourLength y +
      (4 * Real.sqrt (Wc.card * (Finset.univ.filter fun i => x i ∈ N ∧ cellIdx m (x i) ∈ Wc).card)
          / m + 4 * Wc.card / m + cellSubaddConst * m) +
      (4 * Real.sqrt (Finset.univ.filter fun i => x i ∈ N ∧ cellIdx m (x i) ∉ Wc).card + 4) +
      4 * Real.sqrt 2 := by
  convert null_core x y hx hy Wc (fun i => x i ∈ N) (fun i => cellIdx m (x i) ∈ Wc) hG
    (fun i _ h => ⟨_, h, inCell_cellIdx (hx i)⟩)

open Classical in
theorem euclidTourLength_le_add_null' {n : ℕ} (x y : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare)
    (hy : ∀ i, y i ∈ unitSquare) {m : ℕ} [NeZero m] (Wc : Finset (Fin m × Fin m)) (N : Set Pt)
    (hG : ∀ i, x i ∉ N → y i = x i)
    (hD : ∀ i, x i ∈ N → cellIdx m (x i) ∈ Wc → inCell m (cellIdx m (x i)) (y i)) :
    euclidTourLength y ≤ euclidTourLength x +
      (4 * Real.sqrt (Wc.card * (Finset.univ.filter fun i => x i ∈ N ∧ cellIdx m (x i) ∈ Wc).card)
          / m + 4 * Wc.card / m + cellSubaddConst * m) +
      (4 * Real.sqrt (Finset.univ.filter fun i => x i ∈ N ∧ cellIdx m (x i) ∉ Wc).card + 4) +
      4 * Real.sqrt 2 := by
  convert null_core y x hy hx Wc (fun i => x i ∈ N) (fun i => cellIdx m (x i) ∈ Wc)
    (fun i h => (hG i h).symm) (fun i hq hr => ⟨_, hr, hD i hq hr⟩)

open Classical in
/-- Sum of indicators equals the filter card. -/
lemma card_filter_eq_sum {α : Type*} {n : ℕ} (B : Set α) (w : Fin n → α) :
    ((Finset.univ.filter fun i => w i ∈ B).card : ℝ) =
      ∑ i, Set.indicator {w : Fin n → α | w i ∈ B} (fun _ => (1:ℝ)) w := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i ∈ B <;> simp [Set.indicator, h]

open Classical in
theorem integral_sqrt_card_le {α : Type*} [MeasurableSpace α] (κ : Measure α)
    [IsProbabilityMeasure κ] {B : Set α} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 ≤ ε)
    (hκ : κ B ≤ ENNReal.ofReal ε) (n : ℕ) :
    ∫ w, Real.sqrt ((Finset.univ.filter fun i => w i ∈ B).card : ℝ)
        ∂(Measure.pi fun _ : Fin n => κ) ≤ Real.sqrt (n * ε) := by
  set P : Measure (Fin n → α) := Measure.pi fun _ => κ with hP
  let Dr : (Fin n → α) → ℝ := fun w =>
    ∑ i, Set.indicator {w : Fin n → α | w i ∈ B} (fun _ => (1:ℝ)) w
  have hSm : ∀ i : Fin n, MeasurableSet {w : Fin n → α | w i ∈ B} :=
    fun i => hB.preimage (measurable_pi_apply i)
  have hDm : Measurable Dr :=
    Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hSm i))
  have hDcard : ∀ w, ((Finset.univ.filter fun i => w i ∈ B).card : ℝ) = Dr w :=
    fun w => card_filter_eq_sum B w
  have hrw : ∫ w, Real.sqrt ((Finset.univ.filter fun i => w i ∈ B).card : ℝ) ∂P =
      ∫ w, Real.sqrt (Dr w) ∂P :=
    integral_congr_ae (ae_of_all _ fun w => by show Real.sqrt _ = Real.sqrt _; rw [hDcard w])
  rw [hrw]
  have hDnn : ∀ w, 0 ≤ Dr w := fun w =>
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hDle : ∀ w, Dr w ≤ n := by
    intro w
    calc Dr w ≤ ∑ _i : Fin n, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = n := by simp
  have iD : Integrable Dr P :=
    Integrable.of_bound hDm.aestronglyMeasurable n (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hDnn w)]; exact hDle w)
  have iSD : Integrable (fun w => Real.sqrt (Dr w)) P := by
    refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp hDm).aestronglyMeasurable
      (Real.sqrt n) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hDle w)
  have hED : ∫ w, Dr w ∂P ≤ n * ε := by
    have : ∫ w, Dr w ∂P = ∑ i : Fin n, (κ B).toReal := by
      simp only [Dr]
      rw [integral_finsetSum _ (fun i _ => (integrable_const (1:ℝ)).indicator (hSm i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun _ : Fin n → α => (1:ℝ)) = 1 from rfl, integral_indicator_one (hSm i)]
      have hpres := measurePreserving_eval (fun _ : Fin n => κ) i
      have := hpres.measure_preimage hB.nullMeasurableSet
      simp only [Measure.real]
      congr 1
    rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact ENNReal.toReal_le_of_le_ofReal hε hκ
  have hle : ∀ w, Real.sqrt (Dr w) ≤ Dr w ∨ 1 ≤ Dr w ∨ Dr w = 0 := by
    intro w; by_cases h : Dr w = 0
    · right; right; exact h
    · right; left
      have : ∀ w, ∃ k : ℕ, Dr w = k := fun w => by
        refine ⟨(Finset.univ.filter fun i => w i ∈ B).card, (hDcard w).symm⟩
      obtain ⟨k, hk⟩ := this w
      rw [hk] at h ⊢
      have : k ≠ 0 := by intro h0; apply h; simp [h0]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  rcases (Real.sqrt_nonneg (n * ε)).eq_or_lt with h0 | hpos
  · have h0' : (n:ℝ) * ε ≤ 0 := Real.sqrt_eq_zero'.1 h0.symm
    have hle' : ∀ w, Real.sqrt (Dr w) ≤ Dr w := by
      intro w
      rcases hle w with h | h | h
      · exact h
      · calc Real.sqrt (Dr w) ≤ Real.sqrt (Dr w) * Real.sqrt (Dr w) := by
              nlinarith [Real.sqrt_nonneg (Dr w), Real.one_le_sqrt.2 h]
          _ = Dr w := Real.mul_self_sqrt (hDnn w)
      · rw [h]; simp
    have := integral_mono iSD iD hle'
    rw [← h0]; linarith
  · set t := Real.sqrt (n * ε) with ht
    have htt : t * t = n * ε := Real.mul_self_sqrt (by positivity)
    have hpt : ∀ w, Real.sqrt (Dr w) ≤ (Dr w / t + t) / 2 := by
      intro w
      have h := Real.sq_sqrt (hDnn w)
      rw [div_add' _ _ _ hpos.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt (Dr w) - t)]
    have iR : Integrable (fun w => (Dr w / t + t) / 2) P :=
      ((iD.div_const t).add (integrable_const t)).div_const 2
    have := integral_mono iSD iR hpt
    refine this.trans ?_
    rw [integral_div, integral_add (iD.div_const t) (integrable_const t), integral_div]
    have h3 : (∫ w, Dr w ∂P) / t ≤ t := by
      rw [div_le_iff₀ hpos]; nlinarith
    simp
    linarith

open Classical in
lemma integrable_sqrt_card {α : Type*} [MeasurableSpace α] (κ : Measure α)
    [IsProbabilityMeasure κ] {B : Set α} (hB : MeasurableSet B) (n : ℕ) :
    Integrable (fun w : Fin n → α => Real.sqrt ((Finset.univ.filter fun i => w i ∈ B).card : ℝ))
      (Measure.pi fun _ : Fin n => κ) := by
  let Dr : (Fin n → α) → ℝ := fun w =>
    ∑ i, Set.indicator {w : Fin n → α | w i ∈ B} (fun _ => (1:ℝ)) w
  have hSm : ∀ i : Fin n, MeasurableSet {w : Fin n → α | w i ∈ B} :=
    fun i => hB.preimage (measurable_pi_apply i)
  have hDm : Measurable Dr :=
    Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hSm i))
  have hDle : ∀ w, Dr w ≤ n := by
    intro w
    calc Dr w ≤ ∑ _i : Fin n, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = n := by simp
  have hfun : (fun w : Fin n → α => Real.sqrt ((Finset.univ.filter fun i => w i ∈ B).card : ℝ)) =
      fun w => Real.sqrt (Dr w) := by
    funext w; show Real.sqrt _ = Real.sqrt _; rw [card_filter_eq_sum B w]
  rw [hfun]
  refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp hDm).aestronglyMeasurable
    (Real.sqrt n) (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hDle w)

lemma sqrt_mul_div_le {r ε : ℝ} {m n : ℕ} (hm : 0 < m) (hε : 0 ≤ ε) (hr : r ≤ ε * (m:ℝ) ^ 2) :
    Real.sqrt (r * n) / m ≤ Real.sqrt (n * ε) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  have : r * n ≤ (m:ℝ) ^ 2 * (n * ε) := by
    have := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    nlinarith
  calc Real.sqrt (r * n) ≤ Real.sqrt ((m:ℝ) ^ 2 * (n * ε)) := Real.sqrt_le_sqrt this
    _ = Real.sqrt (n * ε) * m := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm'.le, mul_comm]

open Classical in
theorem abs_lawTour_sub_le_of_null_coupling (μ ν : Measure Pt) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ unitSquareᶜ = 0) (hν : ν unitSquareᶜ = 0)
    (κ : Measure (Pt × Pt)) [IsProbabilityMeasure κ]
    (h1 : κ.map Prod.fst = μ) (h2 : κ.map Prod.snd = ν)
    {m : ℕ} [NeZero m] (Wc : Finset (Fin m × Fin m)) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : (Wc.card : ℝ) ≤ ε * (m : ℝ) ^ 2)
    {N : Set Pt} (hN : MeasurableSet N)
    (hdiff : ∀ᵐ p ∂κ, p.1 ≠ p.2 → p.1 ∈ N)
    (hcell : ∀ᵐ p ∂κ, p.1 ∈ N → cellIdx m p.1 ∈ Wc → inCell m (cellIdx m p.1) p.2)
    (hrest : κ {p | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc} ≤ ENNReal.ofReal ε) (n : ℕ) :
    |lawTour μ n - lawTour ν n| ≤
      16 * Real.sqrt (n * ε) +
        (8 * Wc.card / m + 2 * cellSubaddConst * m + 8 + 8 * Real.sqrt 2) := by
  set P : Measure (Fin n → Pt × Pt) := Measure.pi fun _ => κ with hP
  have hXm : Measurable (fun (w : Fin n → Pt × Pt) i => (w i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hYm : Measurable (fun (w : Fin n → Pt × Pt) i => (w i).2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hmapX : P.map (fun (w : Fin n → Pt × Pt) i => (w i).1) = Measure.pi fun _ : Fin n => μ := by
    have := Measure.pi_map_pi (μ := fun _ : Fin n => κ) (f := fun _ => Prod.fst)
      (fun _ => measurable_fst.aemeasurable)
    rw [← h1]; exact this
  have hmapY : P.map (fun (w : Fin n → Pt × Pt) i => (w i).2) = Measure.pi fun _ : Fin n => ν := by
    have := Measure.pi_map_pi (μ := fun _ : Fin n => κ) (f := fun _ => Prod.snd)
      (fun _ => measurable_snd.aemeasurable)
    rw [← h2]; exact this
  have hLX : lawTour μ n = ∫ w, euclidTourLength (fun i => (w i).1) ∂P := by
    unfold lawTour; rw [← hmapX, integral_map hXm.aemeasurable
      (measurable_euclidTourLength n).aestronglyMeasurable]
  have hLY : lawTour ν n = ∫ w, euclidTourLength (fun i => (w i).2) ∂P := by
    unfold lawTour; rw [← hmapY, integral_map hYm.aemeasurable
      (measurable_euclidTourLength n).aestronglyMeasurable]
  have iLX : Integrable (fun w => euclidTourLength (fun i => (w i).1)) P := by
    have := integrable_euclidTourLength_gen μ hμ n
    rw [← hmapX] at this
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hXm.aemeasurable).1 this
  have iLY : Integrable (fun w => euclidTourLength (fun i => (w i).2)) P := by
    have := integrable_euclidTourLength_gen ν hν n
    rw [← hmapY] at this
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hYm.aemeasurable).1 this
  have aeX : ∀ᵐ w ∂P, ∀ i, (w i).1 ∈ unitSquare := by
    have := ae_mem_unitSquare_pi_gen μ hμ n
    rw [← hmapX] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have aeY : ∀ᵐ w ∂P, ∀ i, (w i).2 ∈ unitSquare := by
    have := ae_mem_unitSquare_pi_gen ν hν n
    rw [← hmapY] at this
    exact ae_of_ae_map hYm.aemeasurable this
  -- coordinatewise a.e. hypotheses
  have ae_coord : ∀ {Q : Pt × Pt → Prop}, (∀ᵐ p ∂κ, Q p) → ∀ᵐ w ∂P, ∀ i, Q (w i) := by
    intro Q hQ
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => κ) i).quasiMeasurePreserving.ae hQ
  have aeD := ae_coord hdiff
  have aeC := ae_coord hcell
  -- the bad set and the count
  set B : Set (Pt × Pt) := {p | p.1 ∈ N ∧ cellIdx m p.1 ∉ Wc} with hBdef
  have hBm : MeasurableSet B :=
    (hN.preimage measurable_fst).inter
      ((measurable_cellIdx m).comp measurable_fst (MeasurableSet.of_discrete (s := {j | j ∉ Wc})))
  have hint := integral_sqrt_card_le κ hBm hε hrest n
  have iSD := integrable_sqrt_card κ hBm n
  set g : (Fin n → Pt × Pt) → ℝ := fun w =>
    Real.sqrt ((Finset.univ.filter fun i => w i ∈ B).card : ℝ) with hg
  have hmr : (Wc.card : ℝ) ≤ ε * (m : ℝ) ^ 2 := hW
  have hK : 4 * (Real.sqrt (Wc.card * n) / m) ≤ 4 * Real.sqrt (n * ε) :=
    mul_le_mul_of_nonneg_left (sqrt_mul_div_le (NeZero.pos m) hε hW) (by norm_num)
  set K : ℝ := 4 * Real.sqrt (n * ε) + 4 * Wc.card / m + cellSubaddConst * m + 4 + 4 * Real.sqrt 2
    with hKdef
  have hD1le : ∀ w : Fin n → Pt × Pt,
      (Finset.univ.filter fun i => (w i).1 ∈ N ∧ cellIdx m (w i).1 ∈ Wc).card ≤ n := by
    intro w
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hsq : ∀ w : Fin n → Pt × Pt,
      4 * Real.sqrt (Wc.card * ((Finset.univ.filter fun i => (w i).1 ∈ N ∧
        cellIdx m (w i).1 ∈ Wc).card : ℕ) : ℝ) / m ≤ 4 * Real.sqrt (n * ε) := by
    intro w
    have h1 : Real.sqrt (Wc.card * ((Finset.univ.filter fun i => (w i).1 ∈ N ∧
        cellIdx m (w i).1 ∈ Wc).card : ℕ) : ℝ) ≤ Real.sqrt (Wc.card * n) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hD1le w) (Nat.cast_nonneg _))
    have : 4 * Real.sqrt (Wc.card * ((Finset.univ.filter fun i => (w i).1 ∈ N ∧
        cellIdx m (w i).1 ∈ Wc).card : ℕ) : ℝ) / m ≤ 4 * (Real.sqrt (Wc.card * n) / m) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
        (by norm_num)
    linarith
  have mainX : ∀ᵐ w ∂P, euclidTourLength (fun i => (w i).1) ≤
      euclidTourLength (fun i => (w i).2) + K + 4 * g w := by
    filter_upwards [aeX, aeY, aeD] with w hx hy hd
    have := euclidTourLength_le_add_null (fun i => (w i).1) (fun i => (w i).2) hx hy Wc N
      (fun i hi => by
        by_contra hne
        exact hi (hd i (fun h => hne h.symm)))
    have h5 := hsq w
    have hgw : g w = Real.sqrt ((Finset.univ.filter fun i => (w i).1 ∈ N ∧
        cellIdx m (w i).1 ∉ Wc).card : ℝ) := by
      simp only [hg, hBdef]; congr 3
    rw [hgw, hKdef]
    linarith
  have mainY : ∀ᵐ w ∂P, euclidTourLength (fun i => (w i).2) ≤
      euclidTourLength (fun i => (w i).1) + K + 4 * g w := by
    filter_upwards [aeX, aeY, aeD, aeC] with w hx hy hd hc
    have := euclidTourLength_le_add_null' (fun i => (w i).1) (fun i => (w i).2) hx hy Wc N
      (fun i hi => by
        by_contra hne
        exact hi (hd i (fun h => hne h.symm)))
      (fun i hi hr => hc i hi hr)
    have h5 := hsq w
    have hgw : g w = Real.sqrt ((Finset.univ.filter fun i => (w i).1 ∈ N ∧
        cellIdx m (w i).1 ∉ Wc).card : ℝ) := by
      simp only [hg, hBdef]; congr 3
    rw [hgw, hKdef]
    linarith
  have key : ∀ (F G : (Fin n → Pt × Pt) → ℝ), Integrable F P → Integrable G P →
      (∀ᵐ w ∂P, F w ≤ G w + K + 4 * g w) → ∫ w, F w ∂P ≤ ∫ w, G w ∂P + K + 4 * Real.sqrt (n * ε) := by
    intro F G iF iG hFG
    have iSg : Integrable g P := by convert iSD
    have hi : Integrable (fun w => G w + K + 4 * g w) P :=
      (iG.add (integrable_const K)).add (iSg.const_mul 4)
    have := integral_mono_ae iF hi hFG
    refine this.trans ?_
    have e : ∫ w, (G w + K + 4 * g w) ∂P = (∫ w, G w ∂P) + K + 4 * ∫ w, g w ∂P := by
      have e1 := integral_add (iG.add (integrable_const K)) (iSg.const_mul 4) (μ := P)
      have e2 := integral_add iG (integrable_const K) (μ := P)
      have e3 := integral_const_mul 4 g (μ := P)
      simp only [Pi.add_apply] at e1 e2
      rw [e1, e2, e3]
      simp
    rw [e]
    have : ∫ w, g w ∂P ≤ Real.sqrt (n * ε) := by convert hint
    linarith
  have k1 := key _ _ iLX iLY mainX
  have k2 := key _ _ iLY iLX mainY
  rw [hLX, hLY, abs_le]
  have hs2 := Real.sqrt_nonneg 2
  have hsn := Real.sqrt_nonneg ((n:ℝ) * ε)
  have hK' : K ≤ 4 * Real.sqrt (n * ε) + 4 * Wc.card / m + cellSubaddConst * m + 4 + 4 * Real.sqrt 2 :=
    le_rfl
  have e8 : 8 * (Wc.card : ℝ) / m = 2 * (4 * Wc.card / m) := by ring
  constructor <;> nlinarith [e8]

end
end Dens
end BHHLean
