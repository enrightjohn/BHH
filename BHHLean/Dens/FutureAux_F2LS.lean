import BHHLean.Dens.StratifyWId
import BHHLean.Binomial
import BHHLean.TourGeomAux_a

/-!
# FutureAux_F2LS: helper lemmas for `lawTour_stepMeasure_ge` (D2 doc §2.5 ring estimate)

Pointwise (deterministic) lemma
`∑ⱼ L(xʲ) ≤ L(x) + 4 √R + 7 m/η` and the expectation wrapper.
The separated superadditivity `sum_tour_le_tour_add_of_separated` lives in `Future.lean`, so it is
taken here as the hypothesis `SepSuper` (the same statement at universe `0`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BHHLean

namespace Dens

noncomputable section

open Classical

/-- Separated superadditivity (D-SA), at universe 0; hypothesis form of
`sum_tour_le_tour_add_of_separated`. -/
def SepSuper : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (y : ι → Pt) (c : ι → κ) {s γ : ℝ}, 0 ≤ s → 0 < γ →
    (∀ k : κ, ∃ a : Pt, ∀ i, c i = k → y i ∈ Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s)) →
    (∀ i j, c i ≠ c j → γ ≤ euclidDist (y i) (y j)) →
    ∑ k : κ, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      euclidTourLengthOn y + 9 * s ^ 2 * (Fintype.card κ : ℝ) / (2 * γ) +
        Real.sqrt 2 * s * (Fintype.card κ : ℝ)

/-- Tour length of the sub-family indexed by a finset. -/
def TL {ι : Type*} (y : ι → Pt) (S : Finset ι) : ℝ := euclidTourLengthOn (fun i : S => y i)

theorem TL_nonneg {ι : Type*} (y : ι → Pt) (S : Finset ι) : 0 ≤ TL y S := by
  unfold TL euclidTourLengthOn; exact euclidTourLength_nonneg _

/-- G1 for `euclidTourLengthOn`. -/
theorem tourOn_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → Pt) (g : κ → ι)
    (hg : Function.Injective g) : euclidTourLengthOn (y ∘ g) ≤ euclidTourLengthOn y := by
  unfold euclidTourLengthOn
  set eι := Fintype.equivFin ι
  set eκ := Fintype.equivFin κ
  have hf : Function.Injective (fun k : Fin (Fintype.card κ) => eι (g (eκ.symm k))) := by
    intro a b h
    have := eι.injective h
    exact eκ.symm.injective (hg this)
  have := euclidTourLength_comp_le (fun k : Fin (Fintype.card ι) => y (eι.symm k)) _ hf
  simpa [Function.comp_def] using this

theorem TL_mono {ι : Type*} (y : ι → Pt) {S S' : Finset ι} (h : S ⊆ S') : TL y S ≤ TL y S' := by
  unfold TL
  have := tourOn_comp_le (fun i : S' => y i) (fun a : S => (⟨a.1, h a.2⟩ : S'))
    (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
  exact this

theorem TL_le_card {ι : Type*} (y : ι → Pt) (S : Finset ι) (hy : ∀ i ∈ S, y i ∈ unitSquare) :
    TL y S ≤ 4 * Real.sqrt (S.card : ℝ) + 4 := by
  unfold TL euclidTourLengthOn
  have := euclidTourLength_unitSquare_le
    (fun k : Fin (Fintype.card S) => y ((Fintype.equivFin S).symm k))
    (fun k => hy _ ((Fintype.equivFin S).symm k).2)
  simpa using this

theorem TL_union {ι : Type*} [DecidableEq ι] (y : ι → Pt) {S₁ S₂ : Finset ι} (hd : Disjoint S₁ S₂) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ a ∈ S₁ ∪ S₂, ∀ b ∈ S₁ ∪ S₂, euclidDist (y a) (y b) ≤ D) :
    TL y (S₁ ∪ S₂) ≤ TL y S₁ + TL y S₂ + 2 * D := by
  have key : TL y (S₁ ∪ S₂) = euclidTourLengthOn (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i)) := by
    unfold TL
    have := euclidTourLengthOn_comp_equiv (Equiv.Finset.union S₁ S₂ hd) (fun i : (S₁ ∪ S₂ : Finset ι) => y i)
    rw [← this]
    congr 1
    funext a
    rcases a with a | a <;> rfl
  rw [key]
  have hS1 := TL_nonneg y S₁
  have hS2 := TL_nonneg y S₂
  rcases isEmpty_or_nonempty S₁ with h1 | ⟨⟨i⟩⟩
  · have h0 : euclidTourLengthOn (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i)) = TL y S₂ := by
      show _ = euclidTourLengthOn (fun i : S₂ => y i)
      have := euclidTourLengthOn_comp_equiv (Equiv.emptySum S₁ S₂) (fun i : S₂ => y i)
      rw [← this]
      congr 1
      funext a
      rcases a with a | a
      · exact (h1.false a).elim
      · rfl
    rw [h0]; linarith
  rcases isEmpty_or_nonempty S₂ with h2 | ⟨⟨j⟩⟩
  · have h0 : euclidTourLengthOn (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i)) = TL y S₁ := by
      show _ = euclidTourLengthOn (fun i : S₁ => y i)
      have := euclidTourLengthOn_comp_equiv (Equiv.sumEmpty S₁ S₂) (fun i : S₁ => y i)
      rw [← this]
      congr 1
      funext a
      rcases a with a | a
      · rfl
      · exact (h2.false a).elim
    rw [h0]; linarith
  have := euclidTourLengthOn_sum_le (fun i : S₁ => y i) (fun i : S₂ => y i) i j
  refine this.trans ?_
  have hd : euclidDist ((fun i : S₁ => y i) i) ((fun i : S₂ => y i) j) ≤ D :=
    hD i.1 (Finset.mem_union_left _ i.2) j.1 (Finset.mem_union_right _ j.2)
  unfold TL
  have hh : euclidDist (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i) (Sum.inl i))
      (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i) (Sum.inr j)) ≤ D := hd
  linarith


theorem TL_univ {ι : Type*} [Fintype ι] (y : ι → Pt) : TL y Finset.univ = euclidTourLengthOn y := by
  unfold TL
  have := euclidTourLengthOn_comp_equiv
    (Equiv.subtypeUnivEquiv (p := fun a : ι => a ∈ (Finset.univ : Finset ι))
      (fun a => Finset.mem_univ a)) y
  exact this

/-! ### Cells -/

theorem tourOn_cellMap {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m)
    (z : ι → Pt) :
    euclidTourLengthOn (fun i => cellMap m (j, z i)) = (1 / (m : ℝ)) * euclidTourLengthOn z := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (fun i => cellMap m (j, z i)) =
      fun i => (1 / (m : ℝ)) • (z i + (((j.1 : ℕ) : ℝ), ((j.2 : ℕ) : ℝ))) := by
    funext i
    simp only [cellMap]
    ext <;> simp [div_eq_inv_mul] <;> ring
  rw [this, euclidTourLengthOn_smul _ (by positivity), euclidTourLengthOn_translate]

theorem TL_cell {ι : Type*} {m : ℕ} (hm : 0 < m) (x z : ι → Pt) (j : Fin m × Fin m)
    (S : Finset ι) (hx : ∀ i ∈ S, x i = cellMap m (j, z i)) :
    TL x S = (1 / (m : ℝ)) * TL z S := by
  unfold TL
  rw [← tourOn_cellMap hm j (fun i : S => z i)]
  congr 1
  funext i
  exact hx i.1 i.2

/-- the core of a cell: `Z ∈ [η, 1-η]²`. -/
def coreSet (η : ℝ) : Set Pt := Icc η (1 - η) ×ˢ Icc η (1 - η)

theorem abs_fst_le_euclidDist (a b : Pt) : |a.1 - b.1| ≤ euclidDist a b := by
  unfold euclidDist sqDist
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a.2 - b.2)]

theorem abs_snd_le_euclidDist (a b : Pt) : |a.2 - b.2| ≤ euclidDist a b := by
  unfold euclidDist sqDist
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a.1 - b.1)]

theorem sep1 {m : ℕ} (hm : 0 < m) {η z z' : ℝ} (hz : z ∈ Icc η (1 - η)) (hz' : z' ∈ Icc η (1 - η))
    (a a' : ℕ) (h : a ≠ a') :
    2 * η / m ≤ |((a : ℝ) + z) / m - ((a' : ℝ) + z') / m| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ((a : ℝ) + z) / m - ((a' : ℝ) + z') / m = (((a : ℝ) + z) - ((a' : ℝ) + z')) / m := by
    ring
  rw [e, abs_div, abs_of_pos hm']
  apply div_le_div_of_nonneg_right _ hm'.le
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · have : (a : ℝ) + 1 ≤ a' := by exact_mod_cast h1
    refine le_abs.2 (Or.inr ?_)
    linarith [hz.1, hz.2, hz'.1, hz'.2]
  · have : (a' : ℝ) + 1 ≤ a := by exact_mod_cast h1
    refine le_abs.2 (Or.inl ?_)
    linarith [hz.1, hz.2, hz'.1, hz'.2]

theorem sep_core {m : ℕ} (hm : 0 < m) {η : ℝ} {J J' : Fin m × Fin m} (hJ : J ≠ J') {Z Z' : Pt}
    (hZ : Z ∈ coreSet η) (hZ' : Z' ∈ coreSet η) :
    2 * η / m ≤ euclidDist (cellMap m (J, Z)) (cellMap m (J', Z')) := by
  by_cases h1 : (J.1 : ℕ) = J'.1
  · have h2 : (J.2 : ℕ) ≠ J'.2 := by
      intro h2
      exact hJ (Prod.ext (Fin.ext h1) (Fin.ext h2))
    exact (sep1 hm hZ.2 hZ'.2 _ _ h2).trans (abs_snd_le_euclidDist _ _)
  · exact (sep1 hm hZ.1 hZ'.1 _ _ h1).trans (abs_fst_le_euclidDist _ _)

theorem euclidDist_cellMap_le {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) {z z' : Pt}
    (hz : z ∈ unitSquare) (hz' : z' ∈ unitSquare) :
    euclidDist (cellMap m (j, z)) (cellMap m (j, z')) ≤ Real.sqrt 2 / m := by
  have h1 := cellMap_near_centre hm j hz
  have h2 := cellMap_near_centre hm j hz'
  have := euclidDist_triangle (cellMap m (j, z)) (cellCentre m j) (cellMap m (j, z'))
  rw [euclidDist_comm (cellCentre m j)] at this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : Real.sqrt 2 / m = Real.sqrt 2 / (2 * m) + Real.sqrt 2 / (2 * m) := by
    field_simp; ring
  linarith

theorem cellMap_mem_box {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) {z : Pt} (hz : z ∈ unitSquare) :
    cellMap m (j, z) ∈ Icc (((j.1 : ℕ) : ℝ) / m) (((j.1 : ℕ) : ℝ) / m + 1 / m) ×ˢ
      Icc (((j.2 : ℕ) : ℝ) / m) (((j.2 : ℕ) : ℝ) / m + 1 / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show ((j.1 : ℕ) : ℝ) / m ≤ (((j.1 : ℕ) : ℝ) + z.1) / m
    exact div_le_div_of_nonneg_right (by linarith) hm'.le
  · show (((j.1 : ℕ) : ℝ) + z.1) / m ≤ ((j.1 : ℕ) : ℝ) / m + 1 / m
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm'.le
  · show ((j.2 : ℕ) : ℝ) / m ≤ (((j.2 : ℕ) : ℝ) + z.2) / m
    exact div_le_div_of_nonneg_right (by linarith) hm'.le
  · show (((j.2 : ℕ) : ℝ) + z.2) / m ≤ ((j.2 : ℕ) : ℝ) / m + 1 / m
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm'.le


theorem TL_filter_equiv {n : ℕ} {κ : Type*} [DecidableEq κ] (x : Fin n → Pt) (C : Finset (Fin n)) (J : Fin n → κ)
    (k : κ) :
    euclidTourLengthOn (fun i : {i : C // J i.1 = k} => x i.1) = TL x (C.filter (fun i => J i = k)) := by
  unfold TL
  let e : (C.filter (fun i => J i = k)) ≃ {i : C // J i.1 = k} :=
    { toFun := fun i => ⟨⟨i.1, (Finset.mem_filter.1 i.2).1⟩, (Finset.mem_filter.1 i.2).2⟩
      invFun := fun a => ⟨a.1.1, Finset.mem_filter.2 ⟨a.1.2, a.2⟩⟩
      left_inv := fun i => rfl
      right_inv := fun a => rfl }
  have := euclidTourLengthOn_comp_equiv e (fun i : {i : C // J i.1 = k} => x i.1)
  exact this.symm

theorem core_SA (hSA : SepSuper) {m n : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η)
    (J : Fin n → Fin m × Fin m) (Z : Fin n → Pt) (hZ : ∀ i, Z i ∈ unitSquare) :
    ∑ j : Fin m × Fin m,
      TL (fun i => cellMap m (J i, Z i))
        ((Finset.univ.filter (fun i => Z i ∈ coreSet η)).filter (fun i => J i = j)) ≤
      TL (fun i => cellMap m (J i, Z i)) (Finset.univ.filter (fun i => Z i ∈ coreSet η)) +
        9 * m / (4 * η) + Real.sqrt 2 * m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set x : Fin n → Pt := fun i => cellMap m (J i, Z i) with hx
  set C := Finset.univ.filter (fun i => Z i ∈ coreSet η) with hC
  have hbox : ∀ k : Fin m × Fin m, ∃ a : Pt, ∀ i : C, J i.1 = k →
      x i.1 ∈ Icc a.1 (a.1 + 1 / (m : ℝ)) ×ˢ Icc a.2 (a.2 + 1 / (m : ℝ)) := by
    intro k
    refine ⟨(((k.1 : ℕ) : ℝ) / m, ((k.2 : ℕ) : ℝ) / m), fun i hi => ?_⟩
    have := cellMap_mem_box hm k (hZ i.1)
    simp only [hx, hi]
    exact this
  have hsep : ∀ i i' : C, J i.1 ≠ J i'.1 → 2 * η / m ≤ euclidDist (x i.1) (x i'.1) := by
    intro i i' h
    exact sep_core hm h (Finset.mem_filter.1 i.2).2 (Finset.mem_filter.1 i'.2).2
  have := hSA (fun i : C => x i.1) (fun i : C => J i.1) (s := 1 / (m : ℝ)) (γ := 2 * η / m)
    (by positivity) (by positivity) hbox hsep
  have hcard : (Fintype.card (Fin m × Fin m) : ℝ) = (m : ℝ) ^ 2 := by
    simp [sq]
  rw [hcard] at this
  have e1 : 9 * (1 / (m : ℝ)) ^ 2 * (m : ℝ) ^ 2 / (2 * (2 * η / m)) = 9 * m / (4 * η) := by
    field_simp; ring
  have e2 : Real.sqrt 2 * (1 / (m : ℝ)) * (m : ℝ) ^ 2 = Real.sqrt 2 * m := by
    field_simp
  rw [e1, e2] at this
  have h3 : ∑ k : Fin m × Fin m, TL x (C.filter (fun i => J i = k)) =
      ∑ k : Fin m × Fin m, euclidTourLengthOn (fun i : {i : C // J i.1 = k} => x i.1) :=
    Finset.sum_congr rfl fun k _ => (TL_filter_equiv x C J k).symm
  have h4 : TL x C = euclidTourLengthOn (fun i : C => x i.1) := rfl
  rw [h3, h4]
  exact this


theorem sum_sqrt_le {ι : Type*} (T : Finset ι) (a : ι → ℕ) :
    ∑ j ∈ T, Real.sqrt (a j : ℝ) ≤ Real.sqrt ((T.card : ℝ) * ∑ j ∈ T, (a j : ℝ)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun j => Real.sqrt (a j : ℝ))
  have hS0 : 0 ≤ ∑ j ∈ T, Real.sqrt (a j : ℝ) := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have : ∑ j ∈ T, Real.sqrt (a j : ℝ) ^ 2 = ∑ j ∈ T, (a j : ℝ) :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Nat.cast_nonneg _)
  rw [this] at h
  calc _ = Real.sqrt ((∑ j ∈ T, Real.sqrt (a j : ℝ)) ^ 2) := (Real.sqrt_sq hS0).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

theorem sum_TL_le (hSA : SepSuper) {m n : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2)
    (J : Fin n → Fin m × Fin m) (Z : Fin n → Pt) (hZ : ∀ i, Z i ∈ unitSquare) :
    ∑ j : Fin m × Fin m, TL (fun i => cellMap m (J i, Z i)) (Finset.univ.filter (fun i => J i = j)) ≤
      euclidTourLength (fun i => cellMap m (J i, Z i)) +
        4 * Real.sqrt ((Finset.univ.filter (fun i => Z i ∉ coreSet η)).card : ℝ) + 7 * m / η := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set x : Fin n → Pt := fun i => cellMap m (J i, Z i) with hx
  set C := Finset.univ.filter (fun i => Z i ∈ coreSet η) with hC
  set Rs := Finset.univ.filter (fun i => Z i ∉ coreSet η) with hRs
  set R : ℕ := Rs.card with hR
  have hSA' := core_SA hSA hm hη J Z hZ
  -- Step A
  have hA : ∀ j : Fin m × Fin m,
      TL x (Finset.univ.filter (fun i => J i = j)) ≤ TL x (C.filter (fun i => J i = j)) +
        ((1 / (m : ℝ)) * (4 * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) + 4) +
          2 * (Real.sqrt 2 / m)) := by
    intro j
    have hsplit : Finset.univ.filter (fun i => J i = j) =
        C.filter (fun i => J i = j) ∪ Rs.filter (fun i => J i = j) := by
      ext i
      simp only [hC, hRs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hdisj : Disjoint (C.filter (fun i => J i = j)) (Rs.filter (fun i => J i = j)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [hC, hRs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.1 h1.1
    have hD : ∀ a ∈ C.filter (fun i => J i = j) ∪ Rs.filter (fun i => J i = j),
        ∀ b ∈ C.filter (fun i => J i = j) ∪ Rs.filter (fun i => J i = j),
        euclidDist (x a) (x b) ≤ Real.sqrt 2 / m := by
      intro a ha b hb
      rw [← hsplit] at ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [hx, ha, hb]
      exact euclidDist_cellMap_le hm j (hZ a) (hZ b)
    have hU := TL_union x hdisj (by positivity) hD
    rw [← hsplit] at hU
    have hN : TL x (Rs.filter (fun i => J i = j)) ≤ (1 / (m : ℝ)) *
        (4 * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) + 4) := by
      rw [TL_cell hm x Z j _ (fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        simp only [hx, this])]
      exact mul_le_mul_of_nonneg_left (TL_le_card Z _ fun i _ => hZ i) (by positivity)
    linarith
  have hsum : ∑ j : Fin m × Fin m, TL x (Finset.univ.filter (fun i => J i = j)) ≤
      ∑ j : Fin m × Fin m, TL x (C.filter (fun i => J i = j)) +
        ∑ j : Fin m × Fin m, ((1 / (m : ℝ)) * (4 * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) + 4) +
          2 * (Real.sqrt 2 / m)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hA j
  -- counting
  have hcnt : ∑ j : Fin m × Fin m, ((Rs.filter (fun i => J i = j)).card : ℝ) = R := by
    have := Finset.card_eq_sum_card_fiberwise (s := Rs) (t := Finset.univ) (f := J)
      (fun i _ => Finset.mem_univ _)
    rw [hR]
    exact_mod_cast this.symm
  have hCS := sum_sqrt_le (Finset.univ : Finset (Fin m × Fin m))
    (fun j => (Rs.filter (fun i => J i = j)).card)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hCS
  rw [hcnt] at hCS
  have hCS2 : ∑ j : Fin m × Fin m, Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) ≤
      m * Real.sqrt (R : ℝ) := by
    refine hCS.trans (le_of_eq ?_)
    rw [show ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 by push_cast; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hm'.le]
  have hconst : ∑ j : Fin m × Fin m, ((1 / (m : ℝ)) * (4 * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) + 4) +
          2 * (Real.sqrt 2 / m)) ≤ 4 * Real.sqrt (R : ℝ) + (4 + 2 * Real.sqrt 2) * m := by
    have e : ∑ j : Fin m × Fin m, ((1 / (m : ℝ)) * (4 * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) + 4) +
          2 * (Real.sqrt 2 / m)) =
        (4 / (m : ℝ)) * ∑ j : Fin m × Fin m, Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) +
          (m : ℝ) ^ 2 * ((4 + 2 * Real.sqrt 2) / m) := by
      have hj : ∀ j : Fin m × Fin m, (1 / (m : ℝ)) * (4 * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) + 4) +
          2 * (Real.sqrt 2 / m) = (4 / (m : ℝ)) * Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) +
            (4 + 2 * Real.sqrt 2) / m := by
        intro j; ring
      simp_rw [hj]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    rw [e]
    have : (4 / (m : ℝ)) * ∑ j : Fin m × Fin m, Real.sqrt ((Rs.filter (fun i => J i = j)).card : ℝ) ≤
        (4 / (m : ℝ)) * (m * Real.sqrt (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hCS2 (by positivity)
    have e2 : (4 / (m : ℝ)) * (m * Real.sqrt (R : ℝ)) = 4 * Real.sqrt R := by field_simp
    have e3 : (m : ℝ) ^ 2 * ((4 + 2 * Real.sqrt 2) / m) = (4 + 2 * Real.sqrt 2) * m := by
      field_simp
    linarith
  have hL : TL x C ≤ euclidTourLength x := by
    have := TL_mono x (Finset.subset_univ C)
    rw [TL_univ, euclidTourLengthOn_fin] at this
    exact this
  -- constants
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  set u : ℝ := m / η with hu
  have hu0 : 0 < u := by positivity
  have hmu : (m : ℝ) = u * η := by rw [hu]; field_simp
  have h1 : 9 * (m : ℝ) / (4 * η) = 9 / 4 * u := by rw [hu]; field_simp
  have h2 : 7 * (m : ℝ) / η = 7 * u := by rw [hu]; ring
  have h3 : (m : ℝ) ≤ u / 2 := by rw [hmu]; nlinarith
  rw [h1] at hSA'
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left hs2 (by positivity : (0:ℝ) ≤ m)]


theorem measurableSet_coreSet (η : ℝ) : MeasurableSet (coreSet η) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem unitSquareMeasure_noncore {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    unitSquareMeasure.real (coreSet η)ᶜ ≤ 4 * η := by
  rw [probReal_compl_eq_one_sub (measurableSet_coreSet η)]
  have h : unitSquareMeasure (coreSet η) = ENNReal.ofReal (1 - 2 * η) * ENNReal.ofReal (1 - 2 * η) := by
    unfold unitSquareMeasure coreSet
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Icc_subset_Icc (by linarith) (by linarith)), Real.volume_Icc]
    congr 2 <;> ring
  have h2 : unitSquareMeasure.real (coreSet η) = (1 - 2 * η) * (1 - 2 * η) := by
    rw [Measure.real, h, ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal
      (mul_nonneg (by linarith) (by linarith))]
  rw [h2]
  nlinarith

theorem TL_filter' {n : ℕ} {κ : Type*} [DecidableEq κ] (x : Fin n → Pt) (J : Fin n → κ) (k : κ) :
    TL x (Finset.univ.filter (fun i => J i = k)) = euclidTourLengthOn (fun i : {i // J i = k} => x i) := by
  unfold TL
  let e : (Finset.univ.filter (fun i => J i = k)) ≃ {i // J i = k} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  have := euclidTourLengthOn_comp_equiv e (fun i : {i // J i = k} => x i)
  exact this

/-- AM-GM: `4 √R ≤ 2 (R/t + t)`. -/
theorem four_sqrt_le {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) : 4 * Real.sqrt R ≤ 2 * (R / t + t) := by
  have h1 := Real.sq_sqrt hR
  have h2 : 2 * Real.sqrt R ≤ R / t + t := by
    rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
    nlinarith [sq_nonneg (Real.sqrt R - t)]
  linarith


theorem lawTour_stepMeasure_ge_aux (hSA : SepSuper) {m : ℕ} (hm : 0 < m)
    {w : Fin m × Fin m → ℝ} (hw : IsWeight w) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (n : ℕ) :
    (1 / (m : ℝ)) * ∑ j : Fin m × Fin m,
        ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j))
      - 8 * Real.sqrt (η * n) - 7 * m / η ≤ lawTour (stepMeasure m w) n := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hprob := isProbabilityMeasure_cellLaw hw
  have hP : IsProbabilityMeasure (cellPairW m w) := by unfold cellPairW; infer_instance
  have hν := isProbabilityMeasure_stepMeasure hw
  set P : Measure (Fin n → (Fin m × Fin m) × Pt) := Measure.pi fun _ : Fin n => cellPairW m w
    with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) :=
    measurable_pi_iff.2 fun i => (measurable_cellMap m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map_w hw n
  have hνc : stepMeasure m w unitSquareᶜ = 0 := by
    rw [stepMeasure_eq_dens hm hw]; exact dens_compl _
  have hL : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLength (fun i => cellMap m (ω i))) P := by
    have : Integrable (fun x : Fin n → Pt => euclidTourLength x)
        (Measure.map (fun ω : Fin n → (Fin m × Fin m) × Pt => fun i => cellMap m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_euclidTourLength_gen _ hνc n
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : lawTour (stepMeasure m w) n =
      ∫ ω, euclidTourLength (fun i => cellMap m (ω i)) ∂P := by
    unfold lawTour
    rw [← hmap, integral_map hmeas.aemeasurable (measurable_euclidTourLength n).aestronglyMeasurable]
  have hF : ∀ j : Fin m × Fin m, Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i))) P :=
    fun j => integrable_stratumTour_w hm hw n j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ unitSquare := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairW m w) i).ae
      (p := fun q : (Fin m × Fin m) × Pt => q.2 ∈ unitSquare) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLaw w) (ν := unitSquareMeasure)).ae
      ae_mem_unitSquare
  -- the number of non-core points
  let Rf : (Fin n → (Fin m × Fin m) × Pt) → ℝ := fun ω =>
    ((Finset.univ.filter (fun i => (ω i).2 ∉ coreSet η)).card : ℝ)
  let A : Fin n → Set (Fin n → (Fin m × Fin m) × Pt) := fun i => {ω | (ω i).2 ∈ (coreSet η)ᶜ}
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_coreSet η).compl.preimage
      ((measurable_snd).comp (measurable_pi_apply i))
  have hRf : ∀ ω, Rf ω = ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [Rf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (ω i).2 ∈ coreSet η
    · have : ω ∉ A i := by simp [A, h]
      simp [h, Set.indicator_of_notMem this]
    · have : ω ∈ A i := by simp [A, h]
      simp [h, Set.indicator_of_mem this]
  have hPA : ∀ i, P.real (A i) ≤ 4 * η := by
    intro i
    have hmp : MeasurePreserving (fun ω : Fin n → (Fin m × Fin m) × Pt => (ω i).2) P
        unitSquareMeasure :=
      (measurePreserving_snd (μ := cellLaw w) (ν := unitSquareMeasure)).comp
        (measurePreserving_eval (fun _ : Fin n => cellPairW m w) i)
    have : P (A i) = unitSquareMeasure (coreSet η)ᶜ :=
      hmp.measure_preimage (measurableSet_coreSet η).compl.nullMeasurableSet
    have h2 := unitSquareMeasure_noncore hη hη2
    unfold Measure.real at h2 ⊢
    rw [this]; exact h2
  have hIntRf : Integrable Rf P := by
    have : Rf = fun ω => ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω := funext hRf
    rw [this]
    exact integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hAm i)
  have hERf : ∫ ω, Rf ω ∂P ≤ 4 * η * n := by
    have : Rf = fun ω => ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω := funext hRf
    rw [this, integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hAm i)]
    have : ∀ i, ∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂P = P.real (A i) := by
      intro i
      rw [integral_indicator_const _ (hAm i)]; simp
    simp_rw [this]
    calc ∑ i, P.real (A i) ≤ ∑ _i : Fin n, 4 * η := Finset.sum_le_sum fun i _ => hPA i
      _ = 4 * η * n := by simp [mul_comm]
  -- the AM-GM majorant
  obtain ⟨H, hHint, hHpt, hHle⟩ : ∃ H : (Fin n → (Fin m × Fin m) × Pt) → ℝ, Integrable H P ∧
      (∀ ω, 4 * Real.sqrt (Rf ω) ≤ H ω) ∧ ∫ ω, H ω ∂P ≤ 8 * Real.sqrt (η * n) := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => 0, integrable_zero _ _ _, fun ω => ?_, by simp⟩
      simp [Rf]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      set t : ℝ := 2 * Real.sqrt (η * n) with ht
      have ht0 : 0 < t := by rw [ht]; positivity
      have ht2 : t ^ 2 = 4 * η * n := by
        rw [ht, mul_pow, Real.sq_sqrt (by positivity)]; ring
      refine ⟨fun ω => 2 * (Rf ω / t + t), ?_, fun ω => ?_, ?_⟩
      · exact ((hIntRf.div_const t).add (integrable_const t)).const_mul 2
      · exact four_sqrt_le (Nat.cast_nonneg _) ht0
      · rw [integral_const_mul, integral_add (hIntRf.div_const t) (integrable_const t),
          integral_div]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        have : (∫ ω, Rf ω ∂P) / t ≤ t := by
          rw [div_le_iff₀ ht0]; nlinarith
        rw [ht] at this ⊢
        nlinarith
  -- pointwise inequality
  have hpt : ∀ᵐ ω ∂P, ∑ j : Fin m × Fin m,
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) ≤
      euclidTourLength (fun i => cellMap m (ω i)) + H ω + 7 * m / η := by
    filter_upwards [hae] with ω hω
    have := sum_TL_le hSA hm hη hη2 (fun i => (ω i).1) (fun i => (ω i).2) hω
    have e : ∀ j : Fin m × Fin m,
        TL (fun i => cellMap m ((ω i).1, (ω i).2)) (Finset.univ.filter (fun i => (ω i).1 = j)) =
        euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) :=
      fun j => TL_filter' (fun i => cellMap m (ω i)) (fun i => (ω i).1) j
    simp_rw [e] at this
    have := hHpt ω
    simp only [Rf] at this
    linarith
  have hI : Integrable (fun ω : Fin n → (Fin m × Fin m) × Pt =>
      euclidTourLength (fun i => cellMap m (ω i)) + H ω) P := hL.add hHint
  have hle : ∫ ω, ∑ j : Fin m × Fin m,
      euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => cellMap m (ω i)) ∂P ≤
      ∫ ω, (euclidTourLength (fun i => cellMap m (ω i)) + H ω + 7 * m / η) ∂P :=
    integral_mono_ae (integrable_finsetSum _ fun j _ => hF j)
      (hI.add (integrable_const _)) hpt
  rw [integral_add hI (integrable_const _), integral_add hL hHint,
    integral_finsetSum _ fun j _ => hF j] at hle
  have hstrat := stratified_identity_w hm hw n
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

end

end Dens

end BHHLean
