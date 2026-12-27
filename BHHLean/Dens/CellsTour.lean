import BHHLean.Dens.CellIdx
import BHHLean.TourGeom

/-!
# D3(a), item 3 (C2): deterministic tour bound for points in few cells

`k` points, each in the closed square of some cell of `Wc` (`inCell`, sup-norm form, review F4):
`L ≤ 4 √(r k)/m + 4 r/m + C' m`, `r = #Wc`.  With `r ≤ ε m²` this is `≤ 4 √(ε k) + 4 ε m + C' m`.
-/

open MeasureTheory Set

namespace BHHLean

namespace Dens

noncomputable section

/-- **C2a.** A family in the closed square of one cell `j` has tour `≤ (4 √k + 4)/m`
(strip bound on the unit square, scaled by `1/m`, translated). -/
theorem euclidTourLengthOn_le_of_inCell {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m)
    {ι : Type*} [Fintype ι] (y : ι → Pt) (hy : ∀ i, inCell m j (y i)) :
    euclidTourLengthOn y ≤ (4 * Real.sqrt (Fintype.card ι) + 4) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have aux : ∀ (t k : ℝ), |t - (k + 1 / 2) / m| ≤ 1 / (2 * m) →
      0 ≤ (m : ℝ) * (t + -(k / m)) ∧ (m : ℝ) * (t + -(k / m)) ≤ 1 := by
    intro t k h
    have e : (m : ℝ) * (t + -(k / m)) = m * (t - (k + 1 / 2) / m) + 1 / 2 := by
      field_simp; ring
    have e2 : (m : ℝ) * (1 / (2 * m)) = 1 / 2 := by field_simp
    rw [abs_le] at h
    have a := mul_le_mul_of_nonneg_left h.1 hm'.le
    have b := mul_le_mul_of_nonneg_left h.2 hm'.le
    rw [mul_neg, e2] at a
    rw [e2] at b
    rw [e]
    constructor <;> linarith
  set v : Pt := (-((j.1 : ℕ) / (m : ℝ)), -((j.2 : ℕ) / (m : ℝ))) with hv
  set z : ι → Pt := fun i => (m : ℝ) • (y i + v) with hz
  have hzS : ∀ i, z i ∈ unitSquare := by
    intro i
    obtain ⟨h1, h2⟩ := hy i
    obtain ⟨a1, a2⟩ := aux _ _ h1
    obtain ⟨b1, b2⟩ := aux _ _ h2
    exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  have hsm := euclidTourLengthOn_smul (m : ℝ) hm'.le (fun i => y i + v)
  have htr := euclidTourLengthOn_translate v y
  have hle : euclidTourLengthOn z ≤ 4 * Real.sqrt (Fintype.card ι) + 4 :=
    euclidTourLength_unitSquare_le _ (fun k => hzS _)
  have hzy : euclidTourLengthOn z = m * euclidTourLengthOn y := by
    rw [hz]; exact hsm.trans (by rw [htr])
  rw [le_div_iff₀ hm']
  rw [hzy] at hle
  linarith

/-- **C2 (D3 item 3, review F4).**  `k` points, each in the closed square of some cell of `Wc`
(`r = #Wc` cells of side `1/m`): `L ≤ 4 √(r k)/m + 4 r/m + C' m`.  Proof: G4 with `c i ∈ Wc`
the cell of `y i`; empty groups contribute `0`; C2a per group; Cauchy-Schwarz. -/
theorem euclidTourLength_le_of_mem_cells {m : ℕ} (hm : 0 < m) (Wc : Finset (Fin m × Fin m))
    {k : ℕ} (y : Fin k → Pt) (hy : ∀ i, ∃ c ∈ Wc, inCell m c (y i)) :
    euclidTourLength y ≤
      4 * Real.sqrt (Wc.card * k) / m + 4 * Wc.card / m + cellSubaddConst * m := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  choose c hcW hc using hy
  have hG := euclidTourLength_cells_le m k hm c y (fun i => euclidDist_le_of_inCell hm (hc i))
  have hgrp : ∀ j : Fin m × Fin m, euclidTourLengthOn (fun i : {i // c i = j} => y i) ≤
      if j ∈ Wc then (4 * Real.sqrt (Fintype.card {i // c i = j}) + 4) / m else 0 := by
    intro j
    split_ifs with hj
    · exact euclidTourLengthOn_le_of_inCell hm j _ (fun i => by
        have := hc i.1; rwa [i.2] at this)
    · have : IsEmpty {i // c i = j} := ⟨fun i => hj (i.2 ▸ hcW i.1)⟩
      have h0 : euclidTourLengthOn (fun i : {i // c i = j} => y i) = 0 := by
        rw [← euclidTourLengthOn_comp_equiv (Equiv.equivOfIsEmpty (Fin 0) {i // c i = j}),
          euclidTourLengthOn_fin, euclidTourLength_fin_zero]
      exact h0.le
  have hsum : ∑ j, euclidTourLengthOn (fun i : {i // c i = j} => y i) ≤
      ∑ j ∈ Wc, (4 * Real.sqrt (Fintype.card {i // c i = j}) + 4) / m := by
    refine (Finset.sum_le_sum fun j _ => hgrp j).trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hfib : ∑ j ∈ Wc, (Fintype.card {i // c i = j} : ℝ) = k := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k))) (t := Wc)
      (f := c) (fun i _ => hcW i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have h2 : ∀ j, Fintype.card {i // c i = j} = (Finset.univ.filter fun i => c i = j).card :=
      fun j => Fintype.card_subtype _
    simp only [h2]
    exact_mod_cast this.symm
  have hcs : ∑ j ∈ Wc, Real.sqrt (Fintype.card {i // c i = j}) ≤
      Real.sqrt (Wc.card * k) := by
    have := Real.sum_sqrt_mul_sqrt_le (s := Wc) (f := fun _ => (1 : ℝ))
      (g := fun j => (Fintype.card {i // c i = j} : ℝ)) (fun _ => zero_le_one)
      (fun _ => Nat.cast_nonneg _)
    simpa [hfib] using this
  have : ∑ j ∈ Wc, (4 * Real.sqrt (Fintype.card {i // c i = j}) + 4) / m =
      (4 * ∑ j ∈ Wc, Real.sqrt (Fintype.card {i // c i = j}) + 4 * Wc.card) / m := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  have h4 : (4 * ∑ j ∈ Wc, Real.sqrt (Fintype.card {i // c i = j}) + 4 * Wc.card) / m ≤
      4 * Real.sqrt (Wc.card * k) / m + 4 * Wc.card / m := by
    rw [← add_div]
    gcongr
  linarith

end

end Dens

end BHHLean
