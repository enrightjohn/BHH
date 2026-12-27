import Mathlib

/-!
# BetaHat, module 1: hat/ramp machinery (F5 strip-expectation route, `docs/proofs/SKELETON_BH.md`)

Independent route (`B3_exact_strip.md`, `B3_REVIEW.md`).  NOTHING in `BHHLean/BetaHat` may use the
ported strip lemma (see `docs/proofs/strip_independence_check.lean` for the forbidden constants).

Nodes `0, 1/4, 1/2, 1, 2` in `x = √n Δτ`; per-node quadratic majorant `Q_i(y) = q_i0 + q_i1 y + q_i2 y²`
of `√(x_i² + y²)` on `y ∈ [0, 7/4]` (the 1/1000 certificate table `qTab`).
`Afun j x` (`j = 0,1,2`) is the piecewise linear interpolation of `i ↦ qTab i j` on the nodes, constant
beyond `x = 2`, plus the Lipschitz tail ramp `(x - 2)₊` for `j = 0`.  Written in ramp form so that
the only integral needed is `∫₀^∞ (x - a)₊ e^{-λx} = e^{-λa}/λ²`.
-/

namespace BHHLean

namespace BetaHat

noncomputable section

/-- `(x - a)₊`. -/
def ramp (a x : ℝ) : ℝ := max (x - a) 0

/-- The five hat nodes. -/
def nodeX : Fin 5 → ℝ := ![0, 1 / 4, 1 / 2, 1, 2]

/-- Certificate table `qTab i j` = coefficient of `y^j` of the node-`i` quadratic (1/1000 grid). -/
def qTab : Fin 5 → Fin 3 → ℝ :=
  ![![1 / 1000, 1, 0], ![251 / 1000, 543 / 1000, 241 / 1000], ![501 / 1000, 289 / 1000, 333 / 1000],
    ![1001 / 1000, 91 / 1000, 325 / 1000], ![2001 / 1000, 17 / 1000, 220 / 1000]]

/-- Slope of `i ↦ qTab i j` on the `i`-th cell `[nodeX i, nodeX (i+1)]`. -/
def slope (j : Fin 3) (i : Fin 4) : ℝ :=
  (qTab i.succ j - qTab i.castSucc j) / (nodeX i.succ - nodeX i.castSucc)

/-- Piecewise linear interpolation of the node values (ramp form), constant beyond `x = 2`. -/
def interpA (j : Fin 3) (x : ℝ) : ℝ :=
  qTab 0 j + ∑ i : Fin 4, slope j i * (ramp (nodeX i.castSucc) x - ramp (nodeX i.succ) x)

/-- `A_j(x)`: interpolation (plus the Lipschitz tail `(x-2)₊` when `j = 0`). -/
def Afun (j : Fin 3) (x : ℝ) : ℝ := interpA j x + if j = 0 then ramp 2 x else 0

/-- Relative position of `x` in the `i`-th cell. -/
def cellS (i : Fin 4) (x : ℝ) : ℝ := (x - nodeX i.castSucc) / (nodeX i.succ - nodeX i.castSucc)

theorem ramp_nonneg (a x : ℝ) : 0 ≤ ramp a x := le_max_right _ _

theorem continuous_ramp (a : ℝ) : Continuous (ramp a) :=
  (continuous_id.sub continuous_const).max continuous_const

theorem qTab_nonneg (i : Fin 5) (j : Fin 3) : 0 ≤ qTab i j := by
  fin_cases i <;> fin_cases j <;> simp [qTab] <;> norm_num

theorem continuous_interpA (j : Fin 3) : Continuous (interpA j) := by
  unfold interpA ramp
  fun_prop

theorem continuous_Afun (j : Fin 3) : Continuous (Afun j) := by
  unfold Afun
  by_cases h : j = 0
  · simp only [h, ite_true]; exact (continuous_interpA _).add (continuous_ramp _)
  · simp only [h, ite_false, add_zero]; exact continuous_interpA _

/-- (S) Values at the nodes. -/
theorem interpA_node (i : Fin 5) (j : Fin 3) : interpA j (nodeX i) = qTab i j := by
  fin_cases i <;> fin_cases j <;>
    simp [interpA, slope, ramp, nodeX, qTab, Fin.sum_univ_four] <;> norm_num

set_option maxHeartbeats 2000000 in
/-- (S) On the `i`-th cell the interpolation is the chord of the node values. -/
theorem interpA_cell (i : Fin 4) (j : Fin 3) {x : ℝ} (h1 : nodeX i.castSucc ≤ x)
    (h2 : x ≤ nodeX i.succ) :
    interpA j x = (1 - cellS i x) * qTab i.castSucc j + cellS i x * qTab i.succ j := by
  fin_cases i <;> fin_cases j <;>
    simp [interpA, slope, ramp, cellS, nodeX, qTab, Fin.sum_univ_four] at h1 h2 ⊢ <;>
    simp only [max_def] <;> split_ifs <;> first | (exfalso; linarith) | linarith | (ring_nf; linarith) | (norm_num at *; linarith)

/-- (S) Constant beyond the last node. -/
theorem interpA_tail (j : Fin 3) {x : ℝ} (hx : 2 ≤ x) : interpA j x = qTab 4 j := by
  fin_cases j <;>
    simp [interpA, slope, ramp, nodeX, qTab, Fin.sum_univ_four] <;>
    simp only [max_def] <;> split_ifs <;> first | (exfalso; linarith) | linarith | (ring_nf; linarith) | (norm_num at *; linarith)

/-- (S) `interpA j x ≥ 0` for all `x` (for `x ≤ 0` all ramps vanish and it equals `qTab 0 j`). -/
theorem interpA_nonneg (j : Fin 3) (x : ℝ) : 0 ≤ interpA j x := by
  fin_cases j <;>
    simp [interpA, slope, ramp, nodeX, qTab, Fin.sum_univ_four] <;>
    simp only [max_def] <;> split_ifs <;> first | (exfalso; linarith) | linarith | (ring_nf; linarith) | (norm_num at *; linarith)

theorem Afun_nonneg (j : Fin 3) (x : ℝ) : 0 ≤ Afun j x := by
  unfold Afun
  have := interpA_nonneg j x
  have := ramp_nonneg 2 x
  split_ifs <;> linarith

theorem Afun_tail (j : Fin 3) {x : ℝ} (hx : 2 ≤ x) :
    Afun j x = qTab 4 j + if j = 0 then x - 2 else 0 := by
  unfold Afun
  rw [interpA_tail j hx]
  have : ramp 2 x = x - 2 := by unfold ramp; exact max_eq_left (by linarith)
  rw [this]

end

end BetaHat

end BHHLean
