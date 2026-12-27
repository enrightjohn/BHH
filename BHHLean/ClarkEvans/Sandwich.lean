import Mathlib

/-!
# Clark–Evans, deterministic quasi-monotone sandwich (C1 §2.5 step 3, §4 `Sandwich`)

`N` is NOT monotone, so the monotone sandwich `tendsto_div_sqrt_of_monotone_sq` does not apply.
Replacement (pure analysis, Cauchy–Schwarz is used later in `AS`, not here): if increments satisfy
`|ℓ(l+1) - ℓ l| ≤ w l`, `ℓ(k²)/k → β` and the block sums `W_k = ∑_{l∈[k²,(k+1)²)} w l` satisfy
`W_k/k → 0`, then `ℓ n/√n → β`.  For `k = ⌊√n⌋`:
`|ℓ n/√n - β| ≤ (k/√n)|ℓ(k²)/k - β| + W_k/√n + |β||k/√n - 1|`, `k/√n ∈ [k/(k+1), 1]`.
-/

open Filter Topology

namespace BHHLean

/-- Telescoping: `|ℓ n - ℓ m| ≤ ∑_{l ∈ [m,n)} w l` for `2 ≤ m ≤ n`. -/
theorem abs_sub_le_sum_Ico {ℓ w : ℕ → ℝ} (hstep : ∀ l, 2 ≤ l → |ℓ (l + 1) - ℓ l| ≤ w l)
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    |ℓ n - ℓ m| ≤ ∑ l ∈ Finset.Ico m n, w l := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have h := hstep n (by omega)
    calc |ℓ (n + 1) - ℓ m| = |(ℓ (n + 1) - ℓ n) + (ℓ n - ℓ m)| := by ring_nf
      _ ≤ |ℓ (n + 1) - ℓ n| + |ℓ n - ℓ m| := abs_add_le _ _
      _ ≤ w n + ∑ l ∈ Finset.Ico m n, w l := add_le_add h ih
      _ = _ := add_comm _ _

/-- **Quasi-monotone sandwich.** -/
theorem tendsto_div_sqrt_of_quasi_monotone {ℓ w : ℕ → ℝ} {β : ℝ} (hw : ∀ l, 0 ≤ w l)
    (hstep : ∀ l, 2 ≤ l → |ℓ (l + 1) - ℓ l| ≤ w l)
    (hsq : Tendsto (fun k : ℕ => ℓ (k ^ 2) / k) atTop (𝓝 β))
    (hW : Tendsto (fun k : ℕ => (∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), w l) / k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ℓ n / Real.sqrt n) atTop (𝓝 β) := by
  set W : ℕ → ℝ := fun k => ∑ l ∈ Finset.Ico (k ^ 2) ((k + 1) ^ 2), w l with hWdef
  have hg : Tendsto Nat.sqrt atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun a ha => by rw [Nat.le_sqrt']; exact ha⟩
  have h1 : Tendsto (fun n : ℕ => |ℓ (Nat.sqrt n ^ 2) / (Nat.sqrt n : ℝ) - β|) atTop (𝓝 0) := by
    have := (hsq.sub_const β).abs.comp hg
    simp only [sub_self, abs_zero] at this
    exact this
  have h2 : Tendsto (fun n : ℕ => W (Nat.sqrt n) / (Nat.sqrt n : ℝ)) atTop (𝓝 0) := hW.comp hg
  have h3 : Tendsto (fun n : ℕ => |β| / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hg)
  have hB := (h1.add h2).add h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by simpa using hB)
  filter_upwards [eventually_ge_atTop 4] with n hn
  set k := Nat.sqrt n with hk
  have hk2 : 2 ≤ k := by
    rw [hk, Nat.le_sqrt]; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkn : (k : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hnk : Real.sqrt n < k + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hspos : 0 < Real.sqrt n := lt_of_lt_of_le hkpos hkn
  have hsq_le : k ^ 2 ≤ n := Nat.sqrt_le' n
  have htel := abs_sub_le_sum_Ico hstep (m := k ^ 2) (n := n) (by nlinarith) hsq_le
  have hWn : |ℓ n - ℓ (k ^ 2)| ≤ W k := by
    refine htel.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i))
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    refine ⟨hi.1, lt_of_lt_of_le hi.2 ?_⟩
    exact (Nat.lt_succ_sqrt' n).le
  have hW0 : 0 ≤ W k := Finset.sum_nonneg (fun i _ => hw i)
  have hid : ℓ n / Real.sqrt n - β =
      (ℓ (k ^ 2) / k - β) * (k / Real.sqrt n) + (ℓ n - ℓ (k ^ 2)) / Real.sqrt n
        + β * (k / Real.sqrt n - 1) := by
    have : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    field_simp
    ring
  have hr0 : 0 ≤ (k : ℝ) / Real.sqrt n := by positivity
  have hr1 : (k : ℝ) / Real.sqrt n ≤ 1 := (div_le_one hspos).2 hkn
  have hr2 : 1 - (k : ℝ) / Real.sqrt n ≤ 1 / k := by
    have : 1 - (k : ℝ) / Real.sqrt n = (Real.sqrt n - k) / Real.sqrt n := by field_simp
    rw [this, div_le_div_iff₀ hspos hkpos]
    nlinarith
  have hT1 : |(ℓ (k ^ 2) / k - β) * (k / Real.sqrt n)| ≤ |ℓ (k ^ 2) / k - β| := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right (abs_nonneg _) hr1
  have hT2 : |(ℓ n - ℓ (k ^ 2)) / Real.sqrt n| ≤ W k / k := by
    rw [abs_div, abs_of_pos hspos]
    calc |ℓ n - ℓ (k ^ 2)| / Real.sqrt n ≤ W k / Real.sqrt n :=
          div_le_div_of_nonneg_right hWn hspos.le
      _ ≤ W k / k := div_le_div_of_nonneg_left hW0 hkpos hkn
  have hT3 : |β * (k / Real.sqrt n - 1)| ≤ |β| / k := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - (k : ℝ) / Real.sqrt n),
      ]
    calc |β| * (1 - (k : ℝ) / Real.sqrt n) ≤ |β| * (1 / k) :=
          mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
      _ = |β| / k := by ring
  rw [norm_norm, Real.norm_eq_abs, hid]
  calc _ ≤ |(ℓ (k ^ 2) / k - β) * (k / Real.sqrt n)| + |(ℓ n - ℓ (k ^ 2)) / Real.sqrt n|
        + |β * (k / Real.sqrt n - 1)| := abs_add_three _ _ _
    _ ≤ _ := by
      have := add_le_add (add_le_add hT1 hT2) hT3
      simpa [Real.norm_eq_abs, abs_abs, hWdef] using this

end BHHLean
