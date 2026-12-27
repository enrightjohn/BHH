import BHHLean.BetaStrip.Pairs
import BHHLean.BetaHat.Majorant

/-!
# BetaHat, module 3: the edge weight `fH` and the deterministic bound `pointwise_H`

`fH n t u = (1/√n)(A₀(x) + A₁(x) y + A₂(x) y²)`, `x = √n t`, `y = √n |u|`, written as the three product
terms `aA n j t * bB j u` (`bB = 1, |u|, u²`), so that `expect_pairSum/startSum/endSum/emptySum`
apply verbatim.  `dEdge ≤ fH` holds only for `t ≥ 0` and `|u| ≤ 1/k` (hence `y ≤ √n/k ≤ 7/4`), so a
conditional monotonicity lemma for `edgeSum` is needed (`edgeSum_mono_on`).
-/

open BHHLean.BetaStrip

namespace BHHLean

namespace BetaHat

noncomputable section

open scoped Classical

/-- `aA n j t = (√n)^j/√n · A_j(√n t)`: `1/√n, 1, √n` times `A_j(√n t)`. -/
def aA (n : ℕ) (j : Fin 3) (t : ℝ) : ℝ :=
  Real.sqrt n ^ (j : ℕ) / Real.sqrt n * Afun j (Real.sqrt n * t)

/-- `bB 0 = 1`, `bB 1 = |u|`, `bB 2 = u²`. -/
def bB : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun u => |u|, fun u => u ^ 2]

/-- The majorant of the edge length `dEdge t u = √(t²+u²)`. -/
def fH (n : ℕ) (t u : ℝ) : ℝ := ∑ j : Fin 3, aA n j t * bB j u

theorem aA_nonneg (n : ℕ) (j : Fin 3) (t : ℝ) : 0 ≤ aA n j t := by
  unfold aA
  have := Afun_nonneg j (Real.sqrt n * t)
  positivity

theorem bB_nonneg (j : Fin 3) (u : ℝ) : 0 ≤ bB j u := by
  fin_cases j <;> simp [bB] <;> positivity

theorem bB_even (j : Fin 3) (u : ℝ) : bB j (-u) = bB j u := by
  fin_cases j <;> simp [bB]

theorem continuous_aA (n : ℕ) (j : Fin 3) : Continuous (aA n j) := by
  unfold aA
  have := continuous_Afun j
  fun_prop

theorem continuous_bB (j : Fin 3) : Continuous (bB j) := by
  fin_cases j <;> simp [bB] <;> fun_prop

theorem fH_nonneg (n : ℕ) (t u : ℝ) : 0 ≤ fH n t u :=
  Finset.sum_nonneg fun j _ => mul_nonneg (aA_nonneg n j t) (bB_nonneg j u)

theorem continuous_fH (n : ℕ) : Continuous (Function.uncurry (fH n)) := by
  unfold fH Function.uncurry
  have h1 := fun j => continuous_aA n j
  have h2 := fun j => continuous_bB j
  fun_prop

/-! ## Strip-width facts -/

private theorem Pointwise_strip_bounds {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (strip k y : ℝ) ≤ k * y ∧ (k : ℝ) * y ≤ strip k y + 1 := by
  obtain ⟨h0, h1⟩ := hy
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hky0 : 0 ≤ (k : ℝ) * y := by positivity
  have hky1 : (k : ℝ) * y ≤ k := by nlinarith
  have hf1 : (⌊(k : ℝ) * y⌋₊ : ℝ) ≤ k * y := Nat.floor_le hky0
  have hf2 : (k : ℝ) * y < ⌊(k : ℝ) * y⌋₊ + 1 := Nat.lt_floor_add_one _
  unfold strip
  rcases le_total ⌊(k : ℝ) * y⌋₊ (k - 1) with h | h
  · rw [min_eq_left h]; exact ⟨hf1, hf2.le⟩
  · rw [min_eq_right h]
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
    rw [this]
    have h' : ((k - 1 : ℕ) : ℝ) ≤ ⌊(k : ℝ) * y⌋₊ := by exact_mod_cast h
    rw [this] at h'
    constructor <;> linarith

/-- (S) Two points of `[0,1]` in the same strip are within `1/k` (also for the clipped top strip `y = 1`). -/
theorem abs_sub_le_of_strip_eq {k : ℕ} (hk : 1 ≤ k) {y y' : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hy' : y' ∈ Set.Icc (0 : ℝ) 1) (h : strip k y = strip k y') : |y' - y| ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨a1, a2⟩ := Pointwise_strip_bounds hk hy
  obtain ⟨b1, b2⟩ := Pointwise_strip_bounds hk hy'
  rw [← h] at b1 b2
  have h1 : |(k : ℝ) * (y' - y)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hk0] at h1
  rw [le_div_iff₀ hk0]; linarith

/-- (S) A point of `[0,1]` is within `1/(2k)` of its strip centre (also for `y = 1`). -/
theorem abs_sub_cen_le {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y - cen k (strip k y)| ≤ 1 / (2 * (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨a1, a2⟩ := Pointwise_strip_bounds hk hy
  have hc : (k : ℝ) * cen k (strip k y) = (strip k y : ℝ) + 1 / 2 := by
    unfold cen; field_simp
  have h1 : |(k : ℝ) * (y - cen k (strip k y))| ≤ 1 / 2 := by
    rw [mul_sub, hc, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hk0] at h1
  rw [show (1 : ℝ) / (2 * k) = (1 / 2) / k by field_simp, le_div_iff₀ hk0]
  linarith

/-! ## Linearity and conditional monotonicity of `edgeSum` -/

/-- (S) -/
theorem edgeSum_zero {n : ℕ} (k : ℕ) (q : Fin n → Pt) : edgeSum k (fun _ _ => (0 : ℝ)) q = 0 := by
  simp [edgeSum, pairSum, startSum, endSum, emptySum]

/-- (S) -/
theorem edgeSum_smul {n : ℕ} (k : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) (q : Fin n → Pt) :
    edgeSum k (fun t u => c * f t u) q = c * edgeSum k f q := by
  unfold edgeSum pairSum startSum endSum emptySum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  have : ∀ (s : Prop) [Decidable s] (x : ℝ), c * (if s then x else 0) = (if s then c * x else 0) := by
    intro s _ x; split_ifs <;> simp
  simp only [this]

/-- (S) Finite-sum linearity (induction with `edgeSum_zero`, `edgeSum_add`). -/
theorem edgeSum_finsetSum {n : ℕ} (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (q : Fin n → Pt) :
    edgeSum k (fun t u => ∑ i ∈ s, f i t u) q = ∑ i ∈ s, edgeSum k (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using edgeSum_zero k q
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [edgeSum_add, ih]

/-- (S) **Conditional monotonicity.**  Termwise on the four edge types: RR has `t = τ_b - τ_a > 0` and
`|Δy| ≤ 1/k` (`abs_sub_le_of_strip_eq`); SR/RE have `t ≥ 0`, `|Δy| ≤ 1/(2k) ≤ 1/k`
(`abs_sub_cen_le`); SE is `(1, 0)`. -/
theorem edgeSum_mono_on {n k : ℕ} (hk : 1 ≤ k) {f g : ℝ → ℝ → ℝ} (q : Fin n → Pt)
    (hq : ∀ i, q i ∈ unitSquare)
    (h : ∀ t u, 0 ≤ t → |u| ≤ 1 / (k : ℝ) → f t u ≤ g t u) :
    edgeSum k f q ≤ edgeSum k g q := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq1 : ∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1 := fun i => by
    have := hq i
    simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at this
    tauto
  have hk1 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hP : pairSum k f q ≤ pairSum k g q := by
    unfold pairSum
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with hc
    · obtain ⟨_, hs, hlt, _⟩ := hc
      refine h _ _ (by linarith) ?_
      exact abs_sub_le_of_strip_eq hk ⟨(hq1 a).2.2.1, (hq1 a).2.2.2⟩ ⟨(hq1 b).2.2.1, (hq1 b).2.2.2⟩ hs
    · exact le_rfl
  have hS : startSum k f q ≤ startSum k g q := by
    unfold startSum
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hc
    · refine h _ _ (hq1 b).1 ?_
      refine (abs_sub_cen_le hk ⟨(hq1 b).2.2.1, (hq1 b).2.2.2⟩).trans ?_
      rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
    · exact le_rfl
  have hE : endSum k f q ≤ endSum k g q := by
    unfold endSum
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with hc
    · refine h _ _ (by linarith [(hq1 a).2.1]) ?_
      rw [abs_sub_comm]
      refine (abs_sub_cen_le hk ⟨(hq1 a).2.2.1, (hq1 a).2.2.2⟩).trans ?_
      rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
    · exact le_rfl
  have hZ : emptySum k f q ≤ emptySum k g q := by
    unfold emptySum
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hc
    · exact h 1 0 zero_le_one (by simpa using hk1)
    · exact le_rfl
  unfold edgeSum
  linarith

/-! ## The pointwise bound -/

/-- (S) **Edge-length majorant** (scaling `x = √n t`, `y = √n |u| ≤ √n/k ≤ 7/4` from `dist_le_hat`). -/
theorem dEdge_le_fH {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hsk : Real.sqrt n ≤ 7 / 4 * k) {t u : ℝ}
    (ht : 0 ≤ t) (hu : |u| ≤ 1 / (k : ℝ)) : dEdge t u ≤ fH n t u := by
  have hn0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hs] at hn0 hsk
  have hy1 : s * |u| ≤ 7 / 4 := by
    have : |u| * k ≤ 1 := by rwa [le_div_iff₀ hk0] at hu
    nlinarith [abs_nonneg u]
  have key := dist_le_hat (x := s * t) (y := s * |u|) (by positivity) (by positivity) hy1
  have e1 : Real.sqrt ((s * t) ^ 2 + (s * |u|) ^ 2) = s * dEdge t u := by
    unfold dEdge
    rw [show (s * t) ^ 2 + (s * |u|) ^ 2 = s ^ 2 * (t ^ 2 + u ^ 2) by rw [mul_pow, mul_pow, sq_abs]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0.le]
  rw [e1] at key
  have e2 : fH n t u = (Afun 0 (s * t) + Afun 1 (s * t) * (s * |u|) + Afun 2 (s * t) * (s * |u|) ^ 2) / s := by
    unfold fH aA bB
    simp only [Fin.sum_univ_three]
    simp only [← hs]
    simp
    field_simp
    rw [sq_abs]
    ring
  rw [e2, le_div_iff₀ hn0]
  linarith

/-- **Pointwise bound** (deterministic part of the F5 theorem). -/
theorem pointwise_H {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hsk : Real.sqrt n ≤ 7 / 4 * k)
    (p : Fin n → Pt) (hp : ∀ i, p i ∈ unitSquare) (hD : NoTies k (fun i => Phi k (p i))) :
    euclidTourLength p ≤ edgeSum k (fH n) (fun i => Phi k (p i)) + 1 + Real.sqrt 2 := by
  have hq : ∀ i, Phi k (p i) ∈ unitSquare := fun i => Phi_mem_unitSquare k (hp i)
  have h1 := walk_le hk p
  rw [succSum_eq_edgeSum hk dEdge _ hD] at h1
  have h2 : edgeSum k dEdge (fun i => Phi k (p i)) ≤ edgeSum k (fH n) (fun i => Phi k (p i)) :=
    edgeSum_mono_on hk _ hq fun t u ht hu => dEdge_le_fH hn hk hsk ht hu
  have h3 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  linarith

end

end BetaHat

end BHHLean
