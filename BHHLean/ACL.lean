import Mathlib

/-!
# ACL: abstract convergence lemma (M4 §1, §2.6)

SKELETON v2.  PURE ANALYSIS: no probability, no TSP.  Self-contained (imports only Mathlib).

Proof (M4 §2.6): dividing the cell inequality by `√n = m √μ`, `μ = n/m² ∈ (κ-1, κ]`, gives
`g n ≤ ρ_κ g κ + ε_κ`, `ρ_κ = √(κ/(κ-1))`, `ε_κ = C₃ κ^{1/4}/√(κ-1)`, valid for every integer
`κ ≥ 2` and every `n ≥ 4κ³` (take `m = ⌈√(n/κ)⌉ ≥ 2κ`, so `n > κ (m-1)² ≥ (κ-1) m²`).
Hence `limsup g ≤ ρ_κ g(κ) + ε_κ`; let `κ → ∞` along a sequence with `g κ → liminf g`.

Quantifier structure (checked): the hypothesis `hcell` is for ALL `κ ≥ 2` and ALL `n, m ≥ 1`
with `(κ-1) m² < n ≤ κ m²`; this forces `n ≥ 2` so `a 0`, `a 1` never enter `hcell`.
-/

open Filter Topology

namespace BHHLean

/-- helper -/
lemma acl_cover (κ n : ℕ) (hκ : 2 ≤ κ) (hn : 4 * κ ^ 3 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ (κ - 1) * m ^ 2 < n ∧ n ≤ κ * m ^ 2 := by
  have hκr : (2:ℝ) ≤ κ := by exact_mod_cast hκ
  have hκpos : (0:ℝ) < κ := by linarith
  have hnr : (4:ℝ) * κ ^ 3 ≤ n := by exact_mod_cast hn
  set r : ℝ := Real.sqrt (n / κ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = n / κ := Real.sq_sqrt (by positivity)
  have hnk : (n:ℝ) = κ * r ^ 2 := by rw [hrsq]; field_simp
  have h2κ : 2 * (κ:ℝ) ≤ r := by
    by_contra h
    replace h := not_le.mp h
    have h1 : r ^ 2 < (2 * (κ:ℝ)) ^ 2 := pow_lt_pow_left₀ h hr0 two_ne_zero
    have := mul_lt_mul_of_pos_left h1 hκpos
    nlinarith
  have hm1 : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
  have hm2 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  set m := ⌈r⌉₊ with hm
  have hmr : (4:ℝ) ≤ m := by linarith
  refine ⟨m, ?_, ?_, ?_⟩
  · have : (1:ℝ) ≤ m := by linarith
    exact_mod_cast this
  · have hc : ((κ - 1 : ℕ) : ℝ) = (κ:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have : ((κ:ℝ) - 1) * (m:ℝ) ^ 2 < n := by
      rw [hnk]
      have h3 : (m:ℝ) - 1 < r := by linarith
      have h4 : 0 ≤ (m:ℝ) - 1 := by linarith
      have h5 : ((m:ℝ) - 1) ^ 2 < r ^ 2 := by nlinarith
      nlinarith [mul_pos hκpos (sub_pos.2 h5), mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ m - 2 * κ)]
    have h2 : (((κ - 1) * m ^ 2 : ℕ) : ℝ) < n := by
      push_cast [hc]; exact this
    exact_mod_cast h2
  · have : (n:ℝ) ≤ κ * (m:ℝ) ^ 2 := by
      rw [hnk]; apply mul_le_mul_of_nonneg_left _ hκpos.le
      exact pow_le_pow_left₀ hr0 hm1 2
    exact_mod_cast this


lemma acl_alg (x t s g C D : ℝ) (ht : 0 < t) (ht4 : t ^ 4 = x) (hs : 0 < s) (hs2 : s ^ 2 = x - 1)
    (hx : 2 ≤ x) (hg0 : 0 ≤ g) (hgC : g ≤ C) (hD : 0 ≤ D) :
    (g * t ^ 2 + D * t) / s ≤ g + 2 * C / x + 2 * D / t := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hsl : t ^ 2 ≤ 2 * s := by
    by_contra h
    push Not at h
    have : (2 * s) ^ 2 < (t ^ 2) ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    nlinarith
  have hd : (t ^ 2 - s) * t ^ 2 ≤ 1 := by nlinarith
  have hC : 0 ≤ C := le_trans hg0 hgC
  have hx0 : 0 < x := by linarith
  have hA : D * t ≤ 2 * D / t * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith [mul_nonneg hD (sub_nonneg.2 hsl)]
  have hB : C / t ^ 2 ≤ 2 * C / x * s := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ ht2 hx0, ← ht4]
    have : 0 ≤ C * (2 * s - t ^ 2) := mul_nonneg hC (sub_nonneg.2 hsl)
    nlinarith [this, ht2]
  have hE : g * (t ^ 2 - s) ≤ C / t ^ 2 := by
    have h1 : t ^ 2 - s ≤ 1 / t ^ 2 := by rw [le_div_iff₀ ht2]; exact hd
    calc g * (t ^ 2 - s) ≤ C * (t ^ 2 - s) := by
          apply mul_le_mul_of_nonneg_right hgC
          have : 0 ≤ 1 / t ^ 2 := by positivity
          nlinarith [sq_nonneg (t ^ 2 - s)]
      _ ≤ C * (1 / t ^ 2) := mul_le_mul_of_nonneg_left h1 hC
      _ = C / t ^ 2 := by ring
  rw [div_le_iff₀ hs]
  nlinarith


lemma acl_key (a : ℕ → ℝ) (C₃ c₀ C₂ : ℝ) (hc₀ : 0 < c₀)
    (hup : ∀ n : ℕ, 1 ≤ n → a n / Real.sqrt n ≤ C₂)
    (hlow : ∀ n : ℕ, 2 ≤ n → c₀ ≤ a n / Real.sqrt n)
    (hcell : ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      a n ≤ m * a κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ))
    (κ n : ℕ) (hκ : 2 ≤ κ) (hn : 4 * κ ^ 3 ≤ n) :
    a n / Real.sqrt n ≤ a κ / Real.sqrt κ + 2 * C₂ / κ + 2 * |C₃| / (κ : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨m, hm1, hm2, hm3⟩ := acl_cover κ n hκ hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ κ ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have H := hcell κ hκ n m hn1 hm1 hm2 hm3
  have hκr : (2:ℝ) ≤ κ := by exact_mod_cast hκ
  have hκpos : (0:ℝ) < κ := by linarith
  set t : ℝ := (κ : ℝ) ^ (1 / 4 : ℝ) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hκpos _
  have ht4 : t ^ 4 = κ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hκpos.le]; norm_num
  have hsk : Real.sqrt κ = t ^ 2 := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  set s : ℝ := Real.sqrt ((κ : ℝ) - 1) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = (κ : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hmr : (0:ℝ) < m := by exact_mod_cast hm1
  have hms : (m:ℝ) * s ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have hc : ((κ - 1 : ℕ) : ℝ) = (κ:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have : (((κ - 1) * m ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm2.le
    push_cast [hc] at this
    nlinarith
  have haκ : 0 < a κ := by
    have := hlow κ hκ
    rw [le_div_iff₀ (Real.sqrt_pos.2 hκpos)] at this
    have := mul_pos hc₀ (Real.sqrt_pos.2 hκpos)
    linarith
  have hg0 : 0 ≤ a κ / Real.sqrt κ := div_nonneg haκ.le (Real.sqrt_nonneg _)
  have hgC : a κ / Real.sqrt κ ≤ C₂ := hup κ (by omega)
  have hP : 0 ≤ a κ + |C₃| * t := by positivity
  have h1 : a n ≤ m * (a κ + |C₃| * t) := by
    have : C₃ * m * t ≤ |C₃| * m * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hmr.le
    nlinarith
  have h2 : a n / Real.sqrt n ≤ (a κ + |C₃| * t) / s := by
    rw [div_le_div_iff₀ hsn hs]
    calc a n * s ≤ m * (a κ + |C₃| * t) * s := mul_le_mul_of_nonneg_right h1 hs.le
      _ = (m * s) * (a κ + |C₃| * t) := by ring
      _ ≤ Real.sqrt n * (a κ + |C₃| * t) := mul_le_mul_of_nonneg_right hms hP
      _ = (a κ + |C₃| * t) * Real.sqrt n := by ring
  refine h2.trans ?_
  have := acl_alg κ t s (a κ / Real.sqrt κ) C₂ |C₃| ht ht4 hs hs2 hκr hg0 hgC (abs_nonneg _)
  have e : a κ / Real.sqrt κ * t ^ 2 = a κ := by
    rw [hsk]; field_simp
  rw [e] at this
  exact this



/-- **ACL.**  If `a n/√n ≤ C₂` (`n ≥ 1`), `c₀ ≤ a n/√n` (`n ≥ 2`, `c₀ > 0`) and
`a n ≤ m a κ + C₃ m κ^{1/4}` whenever `κ ≥ 2`, `(κ-1) m² < n ≤ κ m²`, then `a n/√n` converges to a
`β ∈ [c₀, C₂]`. -/
lemma tendsto_of_cell_ineq (a : ℕ → ℝ) (C₃ c₀ C₂ : ℝ) (hc₀ : 0 < c₀)
    (hup : ∀ n : ℕ, 1 ≤ n → a n / Real.sqrt n ≤ C₂)
    (hlow : ∀ n : ℕ, 2 ≤ n → c₀ ≤ a n / Real.sqrt n)
    (hcell : ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ - 1) * m ^ 2 < n → n ≤ κ * m ^ 2 →
      a n ≤ m * a κ + C₃ * m * (κ : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ β : ℝ, c₀ ≤ β ∧ β ≤ C₂ ∧ Tendsto (fun n : ℕ => a n / Real.sqrt n) atTop (𝓝 β) := by
  set g : ℕ → ℝ := fun n => a n / Real.sqrt n with hg
  have hC2 : c₀ ≤ C₂ := (hlow 2 le_rfl).trans (hup 2 (by norm_num))
  have hbdd : IsBoundedUnder (· ≤ ·) atTop g :=
    isBoundedUnder_of_eventually_le (a := C₂) (eventually_atTop.2 ⟨1, hup⟩)
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (a := c₀) (eventually_atTop.2 ⟨2, hlow⟩)
  set l := liminf g atTop with hl
  have hlim : limsup g atTop ≤ l := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hε : Tendsto (fun κ : ℕ => 2 * C₂ / (κ : ℝ) + 2 * |C₃| / (κ : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun κ : ℕ => 2 * C₂ / (κ : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Tendsto (fun κ : ℕ => 2 * |C₃| / (κ : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      simpa using h1.add h2
    have hev : ∀ᶠ κ : ℕ in atTop, 2 ≤ κ ∧
        2 * C₂ / (κ : ℝ) + 2 * |C₃| / (κ : ℝ) ^ (1 / 4 : ℝ) < δ / 2 :=
      (eventually_ge_atTop 2).and (hε.eventually (gt_mem_nhds (by linarith)))
    have hfr : ∃ᶠ κ : ℕ in atTop, g κ < l + δ / 2 :=
      frequently_lt_of_liminf_lt hbdd.isCoboundedUnder_ge (by linarith)
    obtain ⟨κ, hκg, hκ2, hκε⟩ := (hfr.and_eventually hev).exists
    refine limsup_le_of_le hbdd'.isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop (4 * κ ^ 3)] with n hn
    have := acl_key a C₃ c₀ C₂ hc₀ hup hlow hcell κ n hκ2 hn
    simp only [hg] at hκg ⊢
    linarith
  have ht : Tendsto g atTop (𝓝 l) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl hlim hbdd hbdd'
  refine ⟨l, ge_of_tendsto ht (eventually_atTop.2 ⟨2, hlow⟩),
    le_of_tendsto ht (eventually_atTop.2 ⟨1, hup⟩), ht⟩

end BHHLean
