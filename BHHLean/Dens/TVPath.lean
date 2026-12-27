import BHHLean.Dens.Defs

/-!
# D-TV, part 1: the deterministic (pathwise) comparison (D2 doc §2.2)

If two point configurations in the unit square differ in `D` coordinates, then
`L(x) ≤ L(y) + 4 √D + 7`.  Proof: split indices into `{x = y}` and `D`;
G3 (`euclidTourLength_append_le`, joining edge `≤ √2` so `2√2`), the strip bound
`L(x|_D) ≤ 4√|D| + 4` (`euclidTourLength_unitSquare_le`), and G1
(`euclidTourLength_comp_le`: `L(y|_{x=y}) ≤ L(y)`), with `4 + 2√2 ≤ 7`.
Degenerate cases: `D = ∅` (then `x = y`) and `{x = y} = ∅`.
Indexing: `euclidTourLengthOn` over subtypes (`euclidTourLengthOn_comp_equiv`, `_fin`,
`euclidTourLengthOn_sum_le`).
-/

open MeasureTheory

namespace BHHLean

namespace Dens

noncomputable section

lemma tvAux_on_le {ι : Type*} [Fintype ι] (y : Fin n → Pt) (f : ι → Fin n)
    (hf : Function.Injective f) : euclidTourLengthOn (y ∘ f) ≤ euclidTourLength y := by
  unfold euclidTourLengthOn
  have := euclidTourLength_comp_le y (fun k : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm k))
    (fun a b h => (Fintype.equivFin ι).symm.injective (hf h))
  exact this

lemma tvAux_on_strip {ι : Type*} [Fintype ι] (z : ι → Pt) (hz : ∀ i, z i ∈ unitSquare) :
    euclidTourLengthOn z ≤ 4 * Real.sqrt (Fintype.card ι : ℝ) + 4 := by
  unfold euclidTourLengthOn
  exact euclidTourLength_unitSquare_le _ (fun k => hz _)

open scoped Classical in
/-- **D-TV (pathwise).**  `x, y : Fin n → Pt` in the unit square, `D = #{i | x i ≠ y i}`:
`L x ≤ L y + 4 √D + 7`. -/
theorem euclidTourLength_le_add_sqrt_card_ne {n : ℕ} (x y : Fin n → Pt)
    (hx : ∀ i, x i ∈ unitSquare) (hy : ∀ i, y i ∈ unitSquare) :
    euclidTourLength x ≤
      euclidTourLength y + 4 * Real.sqrt (Fintype.card {i // x i ≠ y i}) + 7 := by
  have hs0 : 0 ≤ Real.sqrt (Fintype.card {i // x i ≠ y i}) := Real.sqrt_nonneg _
  have hL0 := euclidTourLength_nonneg y
  by_cases hD : IsEmpty {i // x i ≠ y i}
  · have : x = y := by
      funext i; by_contra h; exact hD.false ⟨i, h⟩
    subst this; linarith
  rw [not_isEmpty_iff] at hD
  obtain ⟨d, hd⟩ := hD
  by_cases hA : IsEmpty {i // ¬ x i ≠ y i}
  · have hall : ∀ i, x i ≠ y i := fun i => Classical.byContradiction fun h => hA.false ⟨i, h⟩
    let e : Fin n ≃ {i // x i ≠ y i} := (Equiv.subtypeUnivEquiv hall).symm
    have h1 := tvAux_on_strip (fun i : {i // x i ≠ y i} => x i) (fun i => hx _)
    have h2 := euclidTourLengthOn_comp_equiv e (fun i : {i // x i ≠ y i} => x i)
    have h3 : ((fun i : {i // x i ≠ y i} => x i) ∘ e) = x := by
      funext i; simp [e]
    rw [h3, euclidTourLengthOn_fin] at h2
    rw [← h2] at h1
    linarith
  rw [not_isEmpty_iff] at hA
  obtain ⟨a, ha⟩ := hA
  have e := (Equiv.sumCompl (fun i : Fin n => ¬ x i ≠ y i))
  have hxe : euclidTourLength x =
      euclidTourLengthOn (Sum.elim (fun i : {i // ¬ x i ≠ y i} => x i)
        (fun i : {i // ¬ ¬ x i ≠ y i} => x i)) := by
    rw [← euclidTourLengthOn_fin]
    have := euclidTourLengthOn_comp_equiv (Equiv.sumCompl (fun i : Fin n => ¬ x i ≠ y i)) x
    rw [← this]
    congr 1
    funext s; cases s <;> simp
  have hm := euclidTourLengthOn_sum_le (fun i : {i // ¬ x i ≠ y i} => x i)
    (fun i : {i // ¬ ¬ x i ≠ y i} => x i) ⟨a, ha⟩ ⟨d, by simpa using hd⟩
  have hdist : euclidDist (x a) (x d) ≤ Real.sqrt 2 := euclidDist_le_sqrt_two (hx _) (hx _)
  have hA1 : euclidTourLengthOn (fun i : {i // ¬ x i ≠ y i} => x i) ≤ euclidTourLength y := by
    have : (fun i : {i // ¬ x i ≠ y i} => x i) = y ∘ Subtype.val := by
      funext i; simpa using i.2
    rw [this]; exact tvAux_on_le y _ Subtype.val_injective
  have hD1 := tvAux_on_strip (fun i : {i // ¬ ¬ x i ≠ y i} => x i) (fun i => hx _)
  have hcard : Fintype.card {i // ¬ ¬ x i ≠ y i} = Fintype.card {i // x i ≠ y i} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i => by simp)
  rw [hcard] at hD1
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hxe]; linarith

end

end Dens

end BHHLean
