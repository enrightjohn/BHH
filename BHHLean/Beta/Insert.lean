import BHHLean.Beta.Lower

/-!
# Beta bounds, item 2: `β ≤ 2` and `β_M ≤ 1` by insertion plus Clark-Evans

Independent of the ported strip lemma.  Insertion (G2) `a(k+1) ≤ a k + 2 e_k`
(`e_k = E_{nnLaw k} d(z; y)`), resp. `M(k+1) ≤ M k + e_k` (`mstE_le_add_nnDist`); exchangeability
and Clark-Evans give `√k e_k → 1/2`; the only mathematical content left is the real-analysis lemma
`limit_le_two_mul_of_increment_bound` (`a_{k+1} - a_k ≤ b_k`, `b_k √k → c` forces `lim a_n/√n ≤ 2c`).
The factor `2` comes once from `∑_{k<n} k^{-1/2} ≤ 2 √n` and, for the tour only, once more from the
insertion `2 d`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Beta

noncomputable section

/-- **Generic one-step insertion bound in expectation** (copy of the proof of
`expectedTourLength_succ_le` with the functional abstracted):
if `F (k+1) x ≤ F k (x ∘ castSucc) + c · d_{last}(x)` pointwise then
`E F_{k+1} ≤ E F_k + c · E_{nnLaw k} d`. -/
theorem integral_succ_le_of_insertion (F : ∀ n : ℕ, (Fin n → Pt) → ℝ) (c : ℝ) (k : ℕ)
    (hmeas : ∀ n, Measurable (F n)) (hint : ∀ n, Integrable (F n) (unitSquarePi n))
    (hins : ∀ x : Fin (k + 1) → Pt, F (k + 1) x ≤ F k (x ∘ Fin.castSucc) + c * nnDist x (Fin.last k)) :
    ∫ x, F (k + 1) x ∂(unitSquarePi (k + 1)) ≤
      ∫ x, F k x ∂(unitSquarePi k) + c * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) := by
  have hmeas' : Measurable (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)
  have hmap := unitSquarePi_map_comp (Fin.castSucc : Fin k → Fin (k + 1))
    (Fin.castSucc_injective k)
  have hasm := (hmeas k).aestronglyMeasurable (μ := (unitSquarePi (k + 1)).map
    (fun x : Fin (k + 1) → Pt => x ∘ Fin.castSucc))
  have hI : Integrable (fun x : Fin (k + 1) → Pt => F k (x ∘ Fin.castSucc)) (unitSquarePi (k + 1)) := by
    have h := hint k
    rw [← hmap] at h
    exact (integrable_map_measure hasm hmeas'.aemeasurable).1 h
  have hk0 : ∫ x, F k x ∂(unitSquarePi k) =
      ∫ x, F k (x ∘ Fin.castSucc) ∂(unitSquarePi (k + 1)) := by
    rw [← hmap, integral_map hmeas'.aemeasurable hasm]
  have hd := integrable_nnDist k (Fin.last k)
  have hle : ∫ x, F (k + 1) x ∂(unitSquarePi (k + 1)) ≤
      ∫ x, (F k (x ∘ Fin.castSucc) + c * nnDist x (Fin.last k)) ∂(unitSquarePi (k + 1)) :=
    integral_mono (hint (k + 1)) (hI.add (hd.const_mul c)) hins
  rw [integral_add hI (hd.const_mul c), integral_const_mul, ← hk0] at hle
  have h3 := integral_nnDist_eq k (Fin.last k) id measurable_id
  simp only [id] at h3
  rw [h3] at hle
  exact hle

/-- **Tour insertion in expectation.** `a(k+1) ≤ a k + 2 e_k` for `k ≥ 1` (G2). -/
theorem expectedTourLength_succ_le_two_mul {k : ℕ} (hk : 1 ≤ k) :
    expectedTourLength (k + 1) ≤
      expectedTourLength k + 2 * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) := by
  refine integral_succ_le_of_insertion (fun n x => euclidTourLength x) 2 k
    (fun n => measurable_euclidTourLength n) integrable_euclidTourLength ?_
  intro x
  have := euclidTourLength_le_succAbove_add hk x (Fin.last k)
  simpa [Fin.succAbove_last, Function.comp_def] using this

/-- **MST insertion in expectation.** `E M_{k+1} ≤ E M_k + e_k` (`mstE_le_add_nnDist`; all `k`). -/
theorem expectedMST_succ_le_add (k : ℕ) :
    expectedMST (k + 1) ≤ expectedMST k + ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k) := by
  have := integral_succ_le_of_insertion (fun n x => mstE x) 1 k
    (fun n => measurable_mstE n) integrable_mstE (by
      intro x
      have := mstE_le_add_nnDist x (Fin.last k)
      simpa [Fin.succAbove_last, Function.comp_def] using this)
  simpa [expectedMST] using this

/-- **Clark-Evans for one point against `k`:** `√k · E_{nnLaw k} d(z; y) → 1/2`
(`tendsto_expectation_nnSum`, `integral_nnSum_eq`: `E N_{k+1} = (k+1) e_k`, then shift the index and
use `√k/√(k+1) → 1`). -/
theorem tendsto_sqrt_mul_integral_nnDistTo :
    Tendsto (fun k : ℕ => Real.sqrt k * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun k : ℕ => Real.sqrt ((k + 1 : ℕ) : ℝ) *
      ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (∫ x, nnSum x ∂(unitSquarePi n)) /
      Real.sqrt n) 1).2 tendsto_expectation_nnSum
    refine this.congr fun k => ?_
    rw [integral_nnSum_eq]
    have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [div_eq_iff hpos.ne']
    push_cast at hsq ⊢
    linear_combination (∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) * hsq.symm
  have h2 : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 : ℝ))
    simp only [Real.sqrt_one] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [Real.sqrt_div (Nat.cast_nonneg k)]
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- **Real analysis (the only mathematical content of this module).**  If `a_{k+1} ≤ a_k + b_k`
for `k ≥ 1`, `b_k √k → c ≥ 0` and `a_n/√n → β`, then `β ≤ 2 c`.
Proof: given `ε > 0`, `b_k ≤ (c+ε)/√k` for `k ≥ K`; telescoping with `∑_{k<n} k^{-1/2} ≤ 2√n`
gives `a_n ≤ a_K + 2(c+ε)√n`; divide by `√n` and let `n → ∞`. -/
theorem limit_le_two_mul_of_increment_bound {a b : ℕ → ℝ} {β c : ℝ} (hc : 0 ≤ c)
    (hab : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k + b k)
    (hb : Tendsto (fun k : ℕ => b k * Real.sqrt k) atTop (𝓝 c))
    (ha : Tendsto (fun n : ℕ => a n / Real.sqrt n) atTop (𝓝 β)) : β ≤ 2 * c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- eventual bound `b k √k ≤ c + ε/2`
  set C : ℝ := c + ε / 4 with hC
  have hC0 : 0 ≤ C := by rw [hC]; linarith
  have hev : ∀ᶠ k : ℕ in atTop, b k * Real.sqrt k < C :=
    hb.eventually (gt_mem_nhds (by rw [hC]; linarith))
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 hev
  set K : ℕ := max K0 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hbK : ∀ k : ℕ, K ≤ k → b k * Real.sqrt k ≤ C := fun k hk =>
    (hK0 k (le_trans (le_max_left _ _) hk)).le
  -- key one-step inequality
  have hstep : ∀ n : ℕ, K ≤ n → b n ≤ 2 * C * (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hK1 hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have ht : 0 ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_nonneg _
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
    have htt : Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) = (n : ℝ) - 1 :=
      Real.mul_self_sqrt (by linarith)
    have hle : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    have h1 : 1 ≤ 2 * Real.sqrt n * (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) := by
      nlinarith
    have h2 := hbK n hn
    have h3 : b n * Real.sqrt n ≤ (2 * C * (Real.sqrt n - Real.sqrt ((n : ℝ) - 1))) * Real.sqrt n := by
      nlinarith
    exact le_of_mul_le_mul_right h3 hs
  -- telescoped bound
  have hind : ∀ n : ℕ, K ≤ n → a n ≤ a K + 2 * C * Real.sqrt ((n : ℝ) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Real.sqrt_nonneg (((K : ℕ) : ℝ) - 1)]
    | succ n hn ih =>
      have h1 := hab n (le_trans hK1 hn)
      have h2 := hstep n hn
      push_cast
      have : (n : ℝ) + 1 - 1 = n := by ring
      rw [this]
      nlinarith
  -- divide by `√n` and pass to the limit
  have hlim : Tendsto (fun n : ℕ => a K / Real.sqrt n + 2 * C) atTop (𝓝 (0 + 2 * C)) := by
    refine Tendsto.add (tendsto_const_nhds.div_atTop ?_) tendsto_const_nhds
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hle : β ≤ 0 + 2 * C := by
    refine le_of_tendsto_of_tendsto ha hlim ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hK1 hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
    have hle' : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    have := hind n hn
    nlinarith
  rw [hC] at hle
  linarith

/-- **`β ≤ 2`** for every BHH constant, independent of the strip lemma. -/
theorem le_two_of_isBHHConstant {β : ℝ} (h : IsBHHConstant β) : β ≤ 2 := by
  have hb : Tendsto (fun k : ℕ => (2 * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) * Real.sqrt k) atTop
      (𝓝 1) := by
    have := tendsto_sqrt_mul_integral_nnDistTo.const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at this
    refine this.congr fun k => ?_
    ring
  have := limit_le_two_mul_of_increment_bound (a := expectedTourLength)
    (b := fun k => 2 * ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) (c := 1) zero_le_one
    (fun k hk => expectedTourLength_succ_le_two_mul hk) hb
    (tendsto_expectedTourLength_of_isBHHConstant h)
  linarith

/-- **`β_M ≤ 1`** for the random-MST constant. -/
theorem le_one_of_isMSTConstant {β : ℝ} (h : IsMSTConstant β) : β ≤ 1 := by
  have hb : Tendsto (fun k : ℕ => (∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) * Real.sqrt k) atTop
      (𝓝 (1 / 2)) := by
    refine tendsto_sqrt_mul_integral_nnDistTo.congr fun k => ?_
    ring
  have := limit_le_two_mul_of_increment_bound (a := expectedMST)
    (b := fun k => ∫ p, nnDistTo p.1 p.2 ∂(nnLaw k)) (c := 1 / 2) (by norm_num)
    (fun k _ => expectedMST_succ_le_add k) hb (tendsto_expectedMST_of_isMSTConstant h)
  linarith

end

end Beta

end BHHLean
