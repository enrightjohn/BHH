import BHHLean.DimDens.Defs

/-!
# D-TV_d, part 1: pathwise comparison (X1 §2.2)

Fork of `Dens.TVPath`.  If two configurations in the cube differ in `D` coordinates then
`L(x) ≤ L(y) + c_S D^α + 2√d`: split indices into `{x = y}` and `D`, G3 (`Dim.euclidTourLength_append_le`,
joining edge `≤ √d`), strip bound on `x|_D`, G1 on `x|_{x=y} = y|_{x=y}`.
-/

open MeasureTheory

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

lemma tvAux_on_le {ι : Type*} [Fintype ι] (y : Fin n → (Dim.Pt d)) (f : ι → Fin n)
    (hf : Function.Injective f) : Dim.euclidTourLengthOn (y ∘ f) ≤ Dim.euclidTourLength y := by
  unfold Dim.euclidTourLengthOn
  have := Dim.euclidTourLength_comp_le y (fun k : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm k))
    (fun a b h => (Fintype.equivFin ι).symm.injective (hf h))
  exact this

lemma tvAux_on_strip (hd : 2 ≤ d) {ι : Type*} [Fintype ι] (z : ι → (Dim.Pt d))
    (hz : ∀ i, z i ∈ (Dim.unitCube d)) :
    Dim.euclidTourLengthOn z ≤ Dim.stripConst d * (Fintype.card ι : ℝ) ^ Dim.alpha d := by
  unfold Dim.euclidTourLengthOn
  exact Dim.euclidTourLength_unitCube_le hd _ (fun k => hz _)

open scoped Classical in
/-- **D-TV_d (pathwise).**  `x, y : Fin n → Pt d` in the cube, `D = #{i | x i ≠ y i}`:
`L x ≤ L y + c_S D^α + 2√d`. -/
theorem euclidTourLength_le_add_pow_card_ne (hd : 2 ≤ d) {n : ℕ} (x y : Fin n → (Dim.Pt d))
    (hx : ∀ i, x i ∈ (Dim.unitCube d)) (hy : ∀ i, y i ∈ (Dim.unitCube d)) :
    Dim.euclidTourLength x ≤
      Dim.euclidTourLength y + Dim.stripConst d * (Fintype.card {i // x i ≠ y i} : ℝ) ^ Dim.alpha d +
        2 * Real.sqrt d := by
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hL0 := Dim.euclidTourLength_nonneg y
  have hS0 : 0 ≤ Dim.stripConst d * (Fintype.card {i // x i ≠ y i} : ℝ) ^ Dim.alpha d :=
    mul_nonneg (Dim.stripConst_pos d).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hD : IsEmpty {i // x i ≠ y i}
  · have : x = y := by
      funext i; by_contra h; exact hD.false ⟨i, h⟩
    subst this; linarith
  rw [not_isEmpty_iff] at hD
  obtain ⟨e0, he0⟩ := hD
  by_cases hA : IsEmpty {i // ¬ x i ≠ y i}
  · have hall : ∀ i, x i ≠ y i := fun i => Classical.byContradiction fun h => hA.false ⟨i, h⟩
    let e : Fin n ≃ {i // x i ≠ y i} := (Equiv.subtypeUnivEquiv hall).symm
    have h1 := tvAux_on_strip hd (fun i : {i // x i ≠ y i} => x i) (fun i => hx _)
    have h2 := Dim.euclidTourLengthOn_comp_equiv e (fun i : {i // x i ≠ y i} => x i)
    have h3 : ((fun i : {i // x i ≠ y i} => x i) ∘ e) = x := by
      funext i; simp [e]
    rw [h3, Dim.euclidTourLengthOn_fin] at h2
    rw [← h2] at h1
    linarith
  rw [not_isEmpty_iff] at hA
  obtain ⟨a, ha⟩ := hA
  have e := (Equiv.sumCompl (fun i : Fin n => ¬ x i ≠ y i))
  have hxe : Dim.euclidTourLength x =
      Dim.euclidTourLengthOn (Sum.elim (fun i : {i // ¬ x i ≠ y i} => x i)
        (fun i : {i // ¬ ¬ x i ≠ y i} => x i)) := by
    rw [← Dim.euclidTourLengthOn_fin]
    have := Dim.euclidTourLengthOn_comp_equiv (Equiv.sumCompl (fun i : Fin n => ¬ x i ≠ y i)) x
    rw [← this]
    congr 1
    funext s; cases s <;> simp
  have hm := Dim.euclidTourLengthOn_sum_le (fun i : {i // ¬ x i ≠ y i} => x i)
    (fun i : {i // ¬ ¬ x i ≠ y i} => x i) ⟨a, ha⟩ ⟨e0, by simpa using he0⟩
  have hdist : Dim.euclidDist (x a) (x e0) ≤ Real.sqrt d := Dim.euclidDist_le_sqrt_dim (hx _) (hx _)
  have hA1 : Dim.euclidTourLengthOn (fun i : {i // ¬ x i ≠ y i} => x i) ≤ Dim.euclidTourLength y := by
    have : (fun i : {i // ¬ x i ≠ y i} => x i) = y ∘ Subtype.val := by
      funext i; simpa using i.2
    rw [this]; exact tvAux_on_le y _ Subtype.val_injective
  have hD1 := tvAux_on_strip hd (fun i : {i // ¬ ¬ x i ≠ y i} => x i) (fun i => hx _)
  have hcard : Fintype.card {i // ¬ ¬ x i ≠ y i} = Fintype.card {i // x i ≠ y i} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i => by simp)
  rw [hcard] at hD1
  rw [hxe]; linarith

end

end DimDens

end BHHLean
