import BHHLean.NNLower

/-!
# Nearest neighbor: the ratio `NN / OPT` grows like `log n`

Logarithmic tightness (Pritchard, arXiv cs/0702114, Thm 2.9; `docs/proofs/M2_nearest_neighbor.md`, T2b)
from the layered-ring family of `NNLower`, with `m = 4k` (so `k = m/4`).

The crude layer bound `(m+2)^k` of `NNLower.lr_card_le` is useless for `k ~ m`.  Replaced by a Chernoff-type
count of binary words with few ones, proved by Pascal-style induction (no `Nat.choose`):

    #{p < 2^m : pc p <= t} * 3^m <= 4^m * 3^t        (`card_pc_range_mul_le`)

(i.e. `<= (4/3)^m 3^t`; this is `sum_{i<=t} C(m,i) <= x^{-t} (1+x)^m` at `x = 1/3`.)  For `m = 4k`:
`k * (#layer) <= 2^m - 1` since `k 768^k + (k+1) 81^k <= 1296^k`, hence `n <= 2^(m+1)`, and
`NN >= (k+1) 2^m`, `OPT <= n` give ratio `>= (k+1)/2 >= (m+1)/8 >= (log n)/8`.

Numerics (`/tmp/nnlog/num.py`, exact counts verified against brute force for `m <= 12, k <= 4`):
`k = m/4`: `n/2^m = 1.19, 1.05, 1.005, 1.0` and `NN/OPT >= 2.5, 4.8, 9.0, 16.0` for `m = 8, 16, 32, 60`;
`ratio / log2 n = 0.305, 0.296, 0.28, 0.267, 0.26 (m = 100)`, tending to `1/4`.

Main result `nn_ratio_log`: with `c = 1/8`, for every `N` there is an instance with `n >= N` points on which
`c * log n * OPT <= NN`.
-/

open Classical

namespace BHHLean

namespace NNLower

/-! ## Counting binary words with few ones -/

/-- Pascal-type recursion for `#{p < 2^(m+1) : pc p ≤ t+1}`. -/
lemma card_pc_succ_le (m t : ℕ) :
    ((Finset.range (2 ^ (m + 1))).filter (fun p => pc p ≤ t + 1)).card ≤
      ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t + 1)).card +
        ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).card := by
  have hsub : (Finset.range (2 ^ (m + 1))).filter (fun p => pc p ≤ t + 1) ⊆
      ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t + 1)).image (fun q => 2 * q) ∪
      ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).image (fun q => 2 * q + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' p
    · left
      refine ⟨c, ⟨by rw [pow_succ] at hp; omega, by rw [pc_two_mul] at hp; exact hp.2⟩, by ring⟩
    · right
      refine ⟨c, ⟨by rw [pow_succ] at hp; omega, ?_⟩, by ring⟩
      have := hp.2; rw [pc_two_mul_add_one] at this; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := add_le_add Finset.card_image_le Finset.card_image_le

/-- **Chernoff-type count** (`sum_{i ≤ t} C(m,i) ≤ 3^{-t} (4/3)^m`-style, here for `pc`):
`#{p < 2^m : pc p ≤ t} * 3^m ≤ 4^m * 3^t`. -/
lemma card_pc_range_mul_le (m : ℕ) : ∀ t : ℕ,
    ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).card * 3 ^ m ≤ 4 ^ m * 3 ^ t := by
  induction m with
  | zero =>
    intro t
    simp only [pow_zero, Finset.range_one, one_mul, mul_one]
    calc _ ≤ ({0} : Finset ℕ).card := Finset.card_filter_le _ _
      _ = 1 := rfl
      _ ≤ _ := Nat.one_le_pow _ _ (by norm_num)
  | succ m ih =>
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : (Finset.range (2 ^ (m + 1))).filter (fun p => pc p ≤ 0) ⊆ {0} := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_singleton]
        by_contra h
        have := pc_pos (show 0 < p by omega)
        omega
      have h1 := Finset.card_le_card this
      simp only [Finset.card_singleton] at h1
      calc _ ≤ 1 * 3 ^ (m + 1) := Nat.mul_le_mul_right _ h1
        _ ≤ 4 ^ (m + 1) * 3 ^ 0 := by
          rw [pow_zero, mul_one, one_mul]
          exact Nat.pow_le_pow_left (by norm_num) _
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h1 := card_pc_succ_le m t'
      have i1 := ih (t' + 1)
      have i0 := ih t'
      set A := ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t' + 1)).card
      set B := ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t')).card
      calc _ ≤ (A + B) * 3 ^ (m + 1) := Nat.mul_le_mul_right _ h1
        _ = 3 * (A * 3 ^ m) + 3 * (B * 3 ^ m) := by ring
        _ ≤ 3 * (4 ^ m * 3 ^ (t' + 1)) + 3 * (4 ^ m * 3 ^ t') := by omega
        _ = 4 ^ (m + 1) * 3 ^ (t' + 1) := by ring

/-- Same with the extra position `2^m` (`range (2^m + 1)`): `F * 3^m ≤ 4^m 3^t + 3^m`. -/
lemma card_pc_le_mul_le (m t : ℕ) :
    ((Finset.range (2 ^ m + 1)).filter (fun p => pc p ≤ t)).card * 3 ^ m ≤ 4 ^ m * 3 ^ t + 3 ^ m := by
  have h1 : ((Finset.range (2 ^ m + 1)).filter (fun p => pc p ≤ t)).card ≤
      ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).card + 1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · omega
  have := card_pc_range_mul_le m t
  calc _ ≤ (((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).card + 1) * 3 ^ m :=
        Nat.mul_le_mul_right _ h1
    _ = ((Finset.range (2 ^ m)).filter (fun p => pc p ≤ t)).card * 3 ^ m + 3 ^ m := by ring
    _ ≤ _ := by omega

/-! ## Size of the instance -/

variable {m k : ℕ}

/-- **Improved size bound.**  Backbone `2^m + 1` plus at most `k` layers, each inside
`{p ≤ 2^m : pc p ≤ k}`. -/
lemma lr_card_le_log (m k : ℕ) :
    (lrSet m k).card ≤ 2 ^ m + 1 +
      k * ((Finset.range (2 ^ m + 1)).filter (fun p => pc p ≤ k)).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := lrSet m k)
    (t := (Finset.univ : Finset (Fin (k + 1)))) (f := fun u => u.stage) (fun u _ => Finset.mem_univ _)
  have hc : ∀ σ : Fin (k + 1), ((lrSet m k).filter (fun u => u.stage = σ)).card ≤
      ((Finset.range (2 ^ m + 1)).filter (fun p => σ.val = 0 ∨ pc p + σ.val ≤ k + 1)).card := by
    intro σ
    refine Finset.card_le_card_of_injOn (fun u => u.pos.val) ?_ ?_
    · intro u hu
      simp only [Finset.coe_filter, mem_lrSet, Set.mem_setOf_eq] at hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨by have := u.pos.2; omega, ?_⟩
      rcases hu.1 with h | h
      · left; rw [← hu.2]; exact h
      · right; rw [← hu.2]; exact h
    · intro u hu v hv huv
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hu hv
      obtain ⟨⟨s1, h1⟩, ⟨p1, hp1⟩⟩ := u
      obtain ⟨⟨s2, h2⟩, ⟨p2, hp2⟩⟩ := v
      have hs : s1 = s2 := by have := hu.2; have := hv.2; simp_all [Fin.ext_iff]
      have hp : p1 = p2 := huv
      subst hs; subst hp; rfl
  rw [hfib, Fin.sum_univ_succ]
  have h0 : ((lrSet m k).filter (fun u => u.stage = 0)).card ≤ 2 ^ m + 1 := by
    refine (hc 0).trans ?_
    calc _ ≤ (Finset.range (2 ^ m + 1)).card := Finset.card_filter_le _ _
      _ = _ := Finset.card_range _
  have h1 : ∀ i : Fin k, ((lrSet m k).filter (fun u => u.stage = i.succ)).card ≤
      ((Finset.range (2 ^ m + 1)).filter (fun p => pc p ≤ k)).card := by
    intro i
    refine (hc i.succ).trans (Finset.card_le_card ?_)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rcases hp.2 with h | h
    · simp at h
    · simp only [Fin.val_succ] at h; omega
  have h2 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k)) _ _ (fun i _ => h1 i)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- Elementary inequality behind the choice `m = 4k`. -/
lemma pow_ineq (k : ℕ) (hk : 2 ≤ k) : k * 768 ^ k + (k + 1) * 81 ^ k ≤ 1296 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have ha : 0 ≤ 768 ^ k := Nat.zero_le _
    have hb : 0 ≤ 81 ^ k := Nat.zero_le _
    calc (k + 1) * 768 ^ (k + 1) + (k + 1 + 1) * 81 ^ (k + 1)
        = 768 * ((k + 1) * 768 ^ k) + 81 * ((k + 2) * 81 ^ k) := by ring
      _ ≤ 1296 * (k * 768 ^ k) + 1296 * ((k + 1) * 81 ^ k) := by
          have h1 : 768 * (k + 1) ≤ 1296 * k := by omega
          have h2 : 81 * (k + 2) ≤ 1296 * (k + 1) := by omega
          nlinarith [Nat.mul_le_mul_right (768 ^ k) h1, Nat.mul_le_mul_right (81 ^ k) h2]
      _ ≤ 1296 * 1296 ^ k := by nlinarith
      _ = _ := by ring

/-- **Instance size with `m = 4k`:** `n ≤ 2^(m+1)`. -/
lemma lr_card_le_two_pow (k : ℕ) (hk : 2 ≤ k) : (lrSet (4 * k) k).card ≤ 2 ^ (4 * k + 1) := by
  have h1 := lr_card_le_log (4 * k) k
  set F := ((Finset.range (2 ^ (4 * k) + 1)).filter (fun p => pc p ≤ k)).card with hF
  have h2 := card_pc_le_mul_le (4 * k) k
  rw [← hF] at h2
  have h3 := pow_ineq k hk
  have e1 : (4 : ℕ) ^ (4 * k) = 256 ^ k := by rw [pow_mul]; norm_num
  have e2 : (3 : ℕ) ^ (4 * k) = 81 ^ k := by rw [pow_mul]; norm_num
  have e3 : (2 : ℕ) ^ (4 * k) * 81 ^ k = 1296 ^ k := by
    rw [pow_mul]; rw [← mul_pow]; norm_num
  have e4 : (256 : ℕ) ^ k * 3 ^ k = 768 ^ k := by rw [← mul_pow]; norm_num
  rw [e1, e2] at h2
  -- `(k F + 1) * 81^k ≤ 2^(4k) * 81^k`
  have h4 : (k * F + 1) * 81 ^ k ≤ 2 ^ (4 * k) * 81 ^ k := by
    calc (k * F + 1) * 81 ^ k = k * (F * 81 ^ k) + 81 ^ k := by ring
      _ ≤ k * (256 ^ k * 3 ^ k + 81 ^ k) + 81 ^ k := by
          have := Nat.mul_le_mul_left k h2; omega
      _ = k * 768 ^ k + (k + 1) * 81 ^ k := by rw [← e4]; ring
      _ ≤ _ := h3.trans_eq e3.symm
  have h5 : k * F + 1 ≤ 2 ^ (4 * k) :=
    Nat.le_of_mul_le_mul_right h4 (by positivity)
  calc _ ≤ _ := h1
    _ ≤ 2 ^ (4 * k + 1) := by rw [pow_succ]; omega

/-! ## Main theorem -/

/-- **Tightness of nearest neighbor (logarithmic ratio).**  There is `c > 0` (namely `1/8`) such that for
every `N` there is a finite metric instance with `n ≥ N` distinct points on which the nearest-neighbor tour
(from some start, smallest-index tie-breaking of `nnNext`) costs at least `c * log n` times the optimal
tour length.  (Pritchard Thm 2.9: asymptotically `(1/4 - o(1)) log₂ n`.) -/
theorem nn_ratio_log :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ (X : Type) (_ : MetricSpace X) (n : ℕ) (x : Fin n → X) (s : Fin n),
      N ≤ n ∧ 2 ≤ n ∧ Function.Injective x ∧ c * Real.log n * tourLength x ≤ nnCost x s := by
  refine ⟨1 / 8, by norm_num, fun N => ?_⟩
  set k := N + 2 with hk
  have hk2 : 2 ≤ k := by omega
  set m := 4 * k with hm
  refine ⟨LRPt m k, instMetricSpace m k, (lrSet m k).card, lrPts m k, lrStart m k,
    ?_, two_le_card, lrPts_injective, ?_⟩
  · -- `N ≤ n`
    have h1 : 2 ^ m ≤ (lrSet m k).card := by
      have h2 : 2 ^ m ≤ (lrSet m k).card := by
        let f : Fin (2 ^ m) → LRPt m k := fun p => ⟨⟨0, by omega⟩, ⟨p.val, by omega⟩⟩
        have hf : Function.Injective f := by
          intro p q h
          have := congrArg (fun u : LRPt m k => u.pos.val) h
          exact Fin.ext this
        have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (2 ^ m))))
          (t := lrSet m k) f (fun p _ => by rw [Finset.mem_coe, mem_lrSet]; left; rfl)
          (fun p _ q _ h => hf h)
        simpa using this
      exact h2
    have h3 : N < 2 ^ m := by
      calc N < 4 * k := by omega
        _ < 2 ^ (4 * k) := Nat.lt_two_pow_self
    omega
  · have h1 := lr_nnCost_ge m k
    have h2 := lr_tourLength_le m k
    have h3 := lr_card_le_two_pow k hk2
    have hT := tourLength_nonneg (lrPts m k)
    set n := (lrSet m k).card with hn
    have hn0 : 0 < n := card_pos
    -- `log n ≤ m + 1`
    have hlog : Real.log n ≤ (m : ℝ) + 1 := by
      have h4 : (n : ℝ) ≤ 2 ^ (m + 1) := by
        have : n ≤ 2 ^ (m + 1) := by simpa [hm] using h3
        exact_mod_cast this
      have h5 : Real.log n ≤ Real.log (2 ^ (m + 1)) :=
        Real.log_le_log (by exact_mod_cast hn0) h4
      rw [Real.log_pow] at h5
      push_cast at h5
      have : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      nlinarith [(by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1))]
    have hT' : tourLength (lrPts m k) ≤ 2 ^ (m + 1) := by
      have : (n : ℝ) ≤ 2 ^ (m + 1) := by
        have : n ≤ 2 ^ (m + 1) := by simpa [hm] using h3
        exact_mod_cast this
      exact h2.trans this
    have hmk : (m : ℝ) + 1 ≤ 4 * ((k : ℝ) + 1) := by
      rw [hm]; push_cast; linarith
    have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    calc 1 / 8 * Real.log n * tourLength (lrPts m k)
        ≤ 1 / 8 * (4 * ((k : ℝ) + 1)) * tourLength (lrPts m k) := by
          apply mul_le_mul_of_nonneg_right _ hT
          nlinarith
      _ ≤ 1 / 8 * (4 * ((k : ℝ) + 1)) * 2 ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hT' (by positivity)
      _ = ((k : ℝ) + 1) * 2 ^ m := by ring
      _ ≤ _ := h1

end NNLower

end BHHLean
