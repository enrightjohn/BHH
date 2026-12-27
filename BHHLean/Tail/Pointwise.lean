import Mathlib

/-!
# T1 §3.1, §3.5: the pure-real inputs of the moment ladder (`docs/proofs/T1_tail.md`)

No probability and no tours here.  Four statements:

* `abs_pow_sub_pow_le`, `sum_sq_pow_sub_le`: the deterministic pointwise inequality (P) of T1 §3.1;
* `key_numeric`, `ladder_le`: the induction `N_k ≤ 7k` of T1 §3.5 ((K) and the ladder);
* `tail_numeric`: the choice `k = ⌊t/14⌋` in the Markov step of T1 §3.5 "Tail".

Proved.
-/

namespace BHHLean

namespace Tail

noncomputable section

/-- T1 §3.1, one factor: `|x^(k+1) - y^(k+1)| ≤ (k+1) |x - y| max(|x|,|y|)^k`. -/
theorem abs_pow_sub_pow_le (x y : ℝ) (k : ℕ) :
    |x ^ (k + 1) - y ^ (k + 1)| ≤ (k + 1) * |x - y| * (max |x| |y|) ^ k := by
  have h := geom_sum₂_mul x y (k + 1)
  rw [← h, abs_mul, mul_comm]
  have hM : ∀ j ∈ Finset.range (k + 1), |x ^ j * y ^ (k + 1 - 1 - j)| ≤ (max |x| |y|) ^ k := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, abs_pow, abs_pow]
    calc |x| ^ j * |y| ^ (k + 1 - 1 - j) ≤ (max |x| |y|) ^ j * (max |x| |y|) ^ (k + 1 - 1 - j) := by
          apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
      _ = (max |x| |y|) ^ k := by rw [← pow_add]; congr 1; omega
  calc |x - y| * |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k + 1 - 1 - i)|
      ≤ |x - y| * ((k + 1 : ℕ) * (max |x| |y|) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc _ ≤ ∑ i ∈ Finset.range (k + 1), |x ^ i * y ^ (k + 1 - 1 - i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (k + 1), (max |x| |y|) ^ k := Finset.sum_le_sum hM
          _ = _ := by simp
    _ = _ := by push_cast; ring

/-- **(P)** (T1 §3.1).  `a` real, `δ i ∈ [0, b]`, `∑ δ i² ≤ 32`, `k ≥ 1`:
`∑ᵢ (a^k - (a - δ i)^k)² ≤ 32 k² (|a| + b)^(2k-2)`. -/
theorem sum_sq_pow_sub_le {ι : Type*} [Fintype ι] (a b : ℝ) (hb : 0 ≤ b) (δ : ι → ℝ)
    (h0 : ∀ i, 0 ≤ δ i) (hb' : ∀ i, δ i ≤ b) (hV : ∑ i, δ i ^ 2 ≤ 32) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i, (a ^ k - (a - δ i) ^ k) ^ 2 ≤ 32 * (k : ℝ) ^ 2 * (|a| + b) ^ (2 * k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hexp : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [hexp]
  calc ∑ i, (a ^ (m + 1) - (a - δ i) ^ (m + 1)) ^ 2
      ≤ ∑ i, ((m + 1 : ℝ) ^ 2 * (δ i) ^ 2 * (|a| + b) ^ (2 * m)) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := abs_pow_sub_pow_le a (a - δ i) m
        have h2 : max |a| |a - δ i| ≤ |a| + b := by
          apply max_le (by linarith [hb' i, h0 i])
          calc |a - δ i| ≤ |a| + |δ i| := abs_sub _ _
            _ ≤ |a| + b := by rw [abs_of_nonneg (h0 i)]; linarith [hb' i]
        have h3 : (max |a| |a - δ i|) ^ m ≤ (|a| + b) ^ m :=
          pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) h2 m
        have h4 : |a ^ (m + 1) - (a - δ i) ^ (m + 1)| ≤ (m + 1) * δ i * (|a| + b) ^ m := by
          have : |a - (a - δ i)| = δ i := by simp [abs_of_nonneg (h0 i)]
          rw [this] at h1
          refine h1.trans ?_
          have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (h0 i) : (0:ℝ) ≤ (m + 1) * δ i)
          linarith [this]
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [sq_abs] at h5
        calc _ ≤ ((m + 1 : ℝ) * δ i * (|a| + b) ^ m) ^ 2 := h5
          _ = _ := by ring
    _ = (m + 1 : ℝ) ^ 2 * (∑ i, δ i ^ 2) * (|a| + b) ^ (2 * m) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by
        have : (0:ℝ) ≤ (m + 1 : ℝ) ^ 2 * (|a| + b) ^ (2 * m) := by positivity
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hV this]

/-- **(K)** (T1 §3.5), with the constant `49 = C²` (`C = 7`):
`32 k² (k - 1/2)^(2k-2) ≤ 49 (k^(2k) - (k-1)^(2k))` for `k ≥ 2`. -/
theorem key_numeric (k : ℕ) (hk : 2 ≤ k) :
    32 * (k : ℝ) ^ 2 * ((k : ℝ) - 1 / 2) ^ (2 * k - 2) ≤
      49 * ((k : ℝ) ^ (2 * k) - ((k : ℝ) - 1) ^ (2 * k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  push_cast
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  -- Bernoulli: (m+1)^m ≥ 2 m^m
  have hB : 2 * (m:ℝ) ^ m ≤ ((m:ℝ) + 1) ^ m := by
    have h := one_add_mul_le_pow (a := 1 / (m:ℝ)) (by
      have : 0 ≤ 1 / (m:ℝ) := by positivity
      linarith) m
    have e : (1 + 1 / (m:ℝ)) ^ m * (m:ℝ) ^ m = ((m:ℝ) + 1) ^ m := by
      rw [← mul_pow]; congr 1; field_simp
    have h2 : (2:ℝ) ≤ (1 + 1 / (m:ℝ)) ^ m := by
      have : (m:ℝ) * (1 / (m:ℝ)) = 1 := by field_simp
      linarith [h, show (m:ℕ) • (1 / (m:ℝ)) = 1 by rw [nsmul_eq_mul]; exact this]
    rw [← e]
    nlinarith [pow_pos (by linarith : (0:ℝ) < m) m]
  have hk1 : (m + 1 : ℝ) - 1 = m := by ring
  rw [hk1]
  have hpow2 : ((m:ℝ) + 1) ^ (2 * (m + 1)) = (((m:ℝ) + 1) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
  have hpow3 : (m:ℝ) ^ (2 * (m + 1)) = ((m:ℝ) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
  -- 2 m^(m+1) ≤ (m+1)^(m+1)
  have hC : 2 * (m:ℝ) ^ (m + 1) ≤ ((m:ℝ) + 1) ^ (m + 1) := by
    have : 2 * (m:ℝ) ^ (m + 1) ≤ ((m:ℝ) + 1) * (2 * (m:ℝ) ^ m) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0:ℝ) < m) m]
    calc _ ≤ _ := this
      _ ≤ ((m:ℝ) + 1) * ((m:ℝ) + 1) ^ m := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hD : 4 * (m:ℝ) ^ (2 * (m + 1)) ≤ ((m:ℝ) + 1) ^ (2 * (m + 1)) := by
    rw [hpow2, hpow3]
    have h0 : 0 ≤ 2 * (m:ℝ) ^ (m + 1) := by positivity
    nlinarith [mul_self_le_mul_self h0 hC]
  have hE : ((m:ℝ) + 1 - 1 / 2) ^ (2 * (m + 1) - 2) ≤ ((m:ℝ) + 1) ^ (2 * (m + 1) - 2) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hF : ((m:ℝ) + 1) ^ 2 * ((m:ℝ) + 1) ^ (2 * (m + 1) - 2) = ((m:ℝ) + 1) ^ (2 * (m + 1)) := by
    rw [← pow_add]; congr 1; omega
  have hP : 0 ≤ ((m:ℝ) + 1) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hE hP
  have hG : 0 ≤ ((m:ℝ) + 1) ^ (2 * (m + 1)) := by positivity
  nlinarith

/-- **Ladder** (T1 §3.5, `(*)` + induction).  If `N 1 ≤ 4√2` and
`N_k^(2k) ≤ N_{k-1}^(2k) + 32 k² (N_{k-1} + 2√2)^(2k-2)` for `k ≥ 2` (nonneg `N`), then
`N_k ≤ 7k` for all `k ≥ 1`. -/
theorem ladder_le (N : ℕ → ℝ) (h0 : ∀ k, 0 ≤ N k) (h1 : N 1 ≤ 4 * Real.sqrt 2)
    (hstep : ∀ k, 2 ≤ k →
      N k ^ (2 * k) ≤ N (k - 1) ^ (2 * k) + 32 * (k : ℝ) ^ 2 * (N (k - 1) + 2 * Real.sqrt 2) ^ (2 * k - 2)) :
    ∀ k, 1 ≤ k → N k ≤ 7 * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this
      have : Real.sqrt 2 ≤ 7 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      push_cast; linarith
    · have hprev := ih (k - 1) (by omega) (by omega)
      have hs := hstep k h
      have hs2 : 2 * Real.sqrt 2 ≤ 7 / 2 := by
        have : Real.sqrt 2 ≤ 7 / 4 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hkr : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hkr] at hprev
      have hk2 : (2:ℝ) ≤ k := by exact_mod_cast h
      have hkey := key_numeric k h
      have hn0 := h0 (k - 1)
      have hA : N (k - 1) ^ (2 * k) ≤ (7 * ((k:ℝ) - 1)) ^ (2 * k) := by
        exact pow_le_pow_left₀ hn0 hprev _
      have hB : (N (k - 1) + 2 * Real.sqrt 2) ^ (2 * k - 2) ≤ (7 * ((k:ℝ) - 1/2)) ^ (2 * k - 2) := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      have hC : N k ^ (2 * k) ≤ (7 * (k:ℝ)) ^ (2 * k) := by
        have e1 : (7 * ((k:ℝ) - 1)) ^ (2 * k) = 7 ^ (2 * k - 2) * (49 * ((k:ℝ) - 1) ^ (2 * k)) := by
          rw [mul_pow]
          have : (7:ℝ) ^ (2 * k) = 7 ^ (2 * k - 2) * 49 := by
            rw [show 2 * k = (2 * k - 2) + 2 by omega, pow_add]; norm_num
          rw [this]; ring
        have e2 : (7 * ((k:ℝ) - 1/2)) ^ (2 * k - 2) = 7 ^ (2 * k - 2) * ((k:ℝ) - 1/2) ^ (2 * k - 2) := by
          rw [mul_pow]
        have e3 : (7 * (k:ℝ)) ^ (2 * k) = 7 ^ (2 * k - 2) * (49 * (k:ℝ) ^ (2 * k)) := by
          rw [mul_pow]
          have : (7:ℝ) ^ (2 * k) = 7 ^ (2 * k - 2) * 49 := by
            rw [show 2 * k = (2 * k - 2) + 2 by omega, pow_add]; norm_num
          rw [this]; ring
        have hB' := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 32 * (k:ℝ) ^ 2)
        have hp : (0:ℝ) ≤ 7 ^ (2 * k - 2) := by positivity
        have := mul_le_mul_of_nonneg_left hkey hp
        calc N k ^ (2 * k) ≤ _ := hs
          _ ≤ (7 * ((k:ℝ) - 1)) ^ (2 * k) + 32 * (k:ℝ) ^ 2 * (7 * ((k:ℝ) - 1/2)) ^ (2 * k - 2) := by linarith
          _ = 7 ^ (2 * k - 2) * (49 * ((k:ℝ) - 1) ^ (2 * k) + 32 * (k:ℝ) ^ 2 * ((k:ℝ) - 1/2) ^ (2 * k - 2)) := by
              rw [e1, e2]; ring
          _ ≤ _ := by rw [e3]; apply mul_le_mul_of_nonneg_left _ hp; linarith
      exact (pow_le_pow_iff_left₀ (h0 k) (by positivity) (by omega)).mp hC

/-- T1 §3.5 "Tail" arithmetic: for `t ≥ 14` and `k = ⌊t/14⌋`, `(7k/t)^(2k) ≤ 4 · 2^(-t/7)`. -/
theorem tail_numeric (t : ℝ) (ht : 14 ≤ t) :
    (7 * (⌊t / 14⌋₊ : ℝ) / t) ^ (2 * ⌊t / 14⌋₊) ≤ 4 * (2 : ℝ) ^ (-t / 7) := by
  set k := ⌊t / 14⌋₊ with hkdef
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa using (by linarith : (1:ℝ) ≤ t / 14))
  have hkle : (k:ℝ) ≤ t / 14 := Nat.floor_le (by linarith)
  have hklt : t / 14 < k + 1 := Nat.lt_floor_add_one _
  have htpos : 0 < t := by linarith
  have hr0 : 0 ≤ 7 * (k:ℝ) / t := by positivity
  have hr1 : 7 * (k:ℝ) / t ≤ 1 / 2 := by
    rw [div_le_iff₀ htpos]; linarith
  have h1 : (7 * (k:ℝ) / t) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) := pow_le_pow_left₀ hr0 hr1 _
  have h2 : (1 / 2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (-((2 * k : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h3 : (2 : ℝ) ^ (-((2 * k : ℕ) : ℝ)) ≤ (2:ℝ) ^ (2 + -t / 7) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have h4 : (2:ℝ) ^ (2 + -t / 7) = 4 * (2:ℝ) ^ (-t / 7) := by
    rw [Real.rpow_add (by norm_num)]; norm_num
  linarith

end

end Tail

end BHHLean
