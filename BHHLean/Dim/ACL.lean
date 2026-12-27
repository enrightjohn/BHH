import BHHLean.Dim.Defs

/-!
# ACL: abstract convergence lemma in dimension `d` (D1 §1.7)

SKELETON.  PURE ANALYSIS (no probability, no TSP); imports only `Dim.Defs` for `alpha`.
Split as D1 recommends:

* (a) `tendsto_of_normal_form` (dimension-free ACL'): `g` bounded (`c₀ ≤ g ≤ C₂`), `ρ → 1`, `ε → 0`
  and `∀ κ ≥ 2, ∃ N, ∀ n ≥ N, g n ≤ ρ κ g κ + ε κ` give `g → β ∈ [c₀, C₂]`
  (the limsup/liminf argument of the 2D `tendsto_of_cell_ineq`; the `t⁴ = κ` trick disappears);
* (b) `acl_cover` (coverage with the CORRECTED threshold `n ≥ κ (d κ)^d`, not `4κ³`) and
  `acl_div` (divide the cell inequality by `n^α`, `n > (κ-1) m^d`);
* (c) `tendsto_rho`, `tendsto_eps`, and the glue `tendsto_of_cell_ineq`.

Quantifier structure (checked): `hcell` is for ALL `κ ≥ 2` and ALL `n, m ≥ 1` with
`(κ-1) m^d < n ≤ κ m^d`; this forces `n ≥ 2`, so `a 0`, `a 1` never enter.
-/

open Filter Topology

namespace BHHLean
namespace Dim

variable {d : ℕ}

/-- (a) **Normal-form ACL'.** -/
lemma tendsto_of_normal_form (g : ℕ → ℝ) (c₀ C₂ : ℝ) (hc₀ : 0 < c₀)
    (hup : ∀ n : ℕ, 1 ≤ n → g n ≤ C₂) (hlow : ∀ n : ℕ, 2 ≤ n → c₀ ≤ g n)
    (ρ ε : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 1)) (hε : Tendsto ε atTop (𝓝 0))
    (hcell : ∀ κ : ℕ, 2 ≤ κ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ ρ κ * g κ + ε κ) :
    ∃ β : ℝ, c₀ ≤ β ∧ β ≤ C₂ ∧ Tendsto g atTop (𝓝 β) := by
  have hC2 : c₀ ≤ C₂ := (hlow 2 le_rfl).trans (hup 2 (by norm_num))
  have hbdd : IsBoundedUnder (· ≤ ·) atTop g :=
    isBoundedUnder_of_eventually_le (a := C₂) (eventually_atTop.2 ⟨1, hup⟩)
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (a := c₀) (eventually_atTop.2 ⟨2, hlow⟩)
  set l := liminf g atTop with hl
  have hC2pos : 0 < C₂ := lt_of_lt_of_le hc₀ hC2
  have hlim : limsup g atTop ≤ l := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set η : ℝ := δ / (2 * (C₂ + 1)) with hη
    have hη0 : 0 < η := by positivity
    have hηC : η * (C₂ + 1) = δ / 2 := by rw [hη]; field_simp
    have hev : ∀ᶠ κ : ℕ in atTop, 2 ≤ κ ∧ |ρ κ - 1| < η ∧ ε κ < η :=
      (eventually_ge_atTop 2).and
        (((Metric.tendsto_nhds.1 hρ η hη0).mono fun κ h => by simpa [Real.dist_eq] using h).and
          (hε.eventually (gt_mem_nhds hη0)))
    have hfr : ∃ᶠ κ : ℕ in atTop, g κ < l + δ / 2 :=
      frequently_lt_of_liminf_lt hbdd.isCoboundedUnder_ge (by linarith)
    obtain ⟨κ, hκg, hκ2, hκρ, hκε⟩ := (hfr.and_eventually hev).exists
    obtain ⟨N, hN⟩ := hcell κ hκ2
    refine limsup_le_of_le hbdd'.isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN n hn
    have hg0 : 0 ≤ g κ := by have := hlow κ hκ2; linarith
    have hgC : g κ ≤ C₂ := hup κ (by omega)
    have h2 : (ρ κ - 1) * g κ ≤ η * C₂ := by
      calc (ρ κ - 1) * g κ ≤ |ρ κ - 1| * g κ := mul_le_mul_of_nonneg_right (le_abs_self _) hg0
        _ ≤ η * C₂ := mul_le_mul hκρ.le hgC hg0 hη0.le
    nlinarith
  have ht : Tendsto g atTop (𝓝 l) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl hlim hbdd hbdd'
  refine ⟨l, ge_of_tendsto ht (eventually_atTop.2 ⟨2, hlow⟩),
    le_of_tendsto ht (eventually_atTop.2 ⟨1, hup⟩), ht⟩

/-- The ratio `ρ_κ = (κ/(κ-1))^α → 1` (`α = (d-1)/d`). -/
noncomputable def rho (d κ : ℕ) : ℝ := ((κ : ℝ) / ((κ : ℝ) - 1)) ^ alpha d

/-- The error `ε_κ = C₃ κ^{-θ} ρ_κ → 0` (`θ = 1/(2d)`). -/
noncomputable def eps (d : ℕ) (C₃ : ℝ) (κ : ℕ) : ℝ :=
  C₃ * (κ : ℝ) ^ (-(1 / (2 * (d : ℝ)))) * rho d κ

lemma tendsto_rho (hd : 1 ≤ d) : Tendsto (rho d) atTop (𝓝 1) := by
  have h1 : Tendsto (fun κ : ℕ => (κ : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun κ : ℕ => (κ : ℝ) / ((κ : ℝ) - 1)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun κ : ℕ => 1 + 1 / ((κ : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with κ hκ
    have : (κ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    field_simp
    ring
  have h4 := h2.rpow_const (p := alpha d) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h4
  exact h4

lemma tendsto_eps (hd : 1 ≤ d) (C₃ : ℝ) : Tendsto (eps d C₃) atTop (𝓝 0) := by
  have hθ : 0 < 1 / (2 * (d : ℝ)) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have h1 : Tendsto (fun κ : ℕ => (κ : ℝ) ^ (-(1 / (2 * (d : ℝ))))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  have h2 := ((h1.const_mul C₃).mul (tendsto_rho hd))
  rw [mul_zero, zero_mul] at h2
  exact h2

/-- **Coverage (corrected threshold).**  `κ ≥ 2`, `d ≥ 1`, `n ≥ κ (d κ)^d`: there is `m ≥ 1` with
`(κ-1) m^d < n ≤ κ m^d`.  (`m` = least integer with `κ m^d ≥ n`; minimality gives `n > κ (m-1)^d`;
`(1-1/m)^d ≥ 1 - d/m ≥ 1 - 1/κ` (Bernoulli) as `m ≥ d κ`, so `κ (m-1)^d ≥ (κ-1) m^d`.) -/
lemma acl_cover (hd : 1 ≤ d) (κ n : ℕ) (hκ : 2 ≤ κ) (hn : κ * (d * κ) ^ d ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ (κ - 1) * m ^ d < n ∧ n ≤ κ * m ^ d := by
  classical
  have hd0 : d ≠ 0 := by omega
  have hn1 : 1 ≤ n := by
    have : 1 ≤ κ * (d * κ) ^ d := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Nat.mul_ne_zero hd0 (by omega))))
    omega
  have hex : ∃ m : ℕ, n ≤ κ * m ^ d :=
    ⟨n, le_trans (Nat.le_self_pow hd0 n) (Nat.le_mul_of_pos_left _ (by omega))⟩
  set m := Nat.find hex with hmdef
  have hm : n ≤ κ * m ^ d := Nat.find_spec hex
  have hmin : ∀ k < m, ¬ n ≤ κ * k ^ d := fun k hk => Nat.find_min hex hk
  have hm1 : 1 ≤ m := by
    by_contra h
    have h0 : m = 0 := by omega
    rw [h0, zero_pow hd0, mul_zero] at hm
    omega
  have hdκ : d * κ ≤ m := by
    by_contra h
    push Not at h
    have h3 := Nat.pow_lt_pow_left h hd0
    have h4 : κ * m ^ d < κ * (d * κ) ^ d := Nat.mul_lt_mul_of_pos_left h3 (by omega)
    omega
  refine ⟨m, hm1, ?_, hm⟩
  have h2 := hmin (m - 1) (by omega)
  push Not at h2
  have key : (κ - 1) * m ^ d ≤ κ * (m - 1) ^ d := by
    have hx : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hx0 : (0 : ℝ) < m := by linarith
    have hκr : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    have hdk : (d : ℝ) * κ ≤ m := by exact_mod_cast hdκ
    have hb : 1 + (d : ℝ) * (-(1 / (m : ℝ))) ≤ (1 + -(1 / (m : ℝ))) ^ d :=
      one_add_mul_le_pow (by
        have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hx0]; exact hx
        linarith) d
    have hdm : (d : ℝ) / m ≤ 1 / κ := by
      rw [div_le_div_iff₀ hx0 (by linarith)]; linarith
    have hpow : ((m : ℝ) - 1) ^ d = (m : ℝ) ^ d * (1 + -(1 / (m : ℝ))) ^ d := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have hR : ((κ : ℝ) - 1) * (m : ℝ) ^ d ≤ κ * ((m : ℝ) - 1) ^ d := by
      rw [hpow]
      have hmd : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
      have h5 : 1 - 1 / (κ : ℝ) ≤ (1 + -(1 / (m : ℝ))) ^ d := by
        have : (d : ℝ) * (1 / (m : ℝ)) = (d : ℝ) / m := by ring
        nlinarith
      have h6 : ((κ : ℝ) - 1) = κ * (1 - 1 / (κ : ℝ)) := by field_simp
      rw [h6]
      calc (κ : ℝ) * (1 - 1 / (κ : ℝ)) * (m : ℝ) ^ d = κ * ((m : ℝ) ^ d * (1 - 1 / (κ : ℝ))) := by ring
        _ ≤ κ * ((m : ℝ) ^ d * (1 + -(1 / (m : ℝ))) ^ d) := by gcongr
    have hcast : (((κ - 1) * m ^ d : ℕ) : ℝ) ≤ ((κ * (m - 1) ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ κ), Nat.cast_pow,
        Nat.cast_pow, Nat.cast_sub hm1]
      simpa using hR
    exact_mod_cast hcast
  omega

/-- **Division step.**  From the cell inequality
`a n ≤ m^(d-1) a κ + C₃ m^(d-1) κ^ν` (`ν = α - 1/(2d)`, `(κ-1) m^d < n`, `a κ ≥ 0`, `C₃ ≥ 0`),
`a n / n^α ≤ ρ_κ (a κ / κ^α) + ε_κ`. -/
lemma acl_div (hd : 2 ≤ d) (a : ℕ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃) {κ n m : ℕ} (hκ : 2 ≤ κ)
    (hm : 1 ≤ m) (hn : (κ - 1) * m ^ d < n) (haκ : 0 ≤ a κ)
    (hcell : a n ≤ (m : ℝ) ^ (d - 1) * a κ +
      C₃ * (m : ℝ) ^ (d - 1) * (κ : ℝ) ^ (alpha d - 1 / (2 * (d : ℝ)))) :
    a n / (n : ℝ) ^ alpha d ≤ rho d κ * (a κ / (κ : ℝ) ^ alpha d) + eps d C₃ κ := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hκr : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκ1 : (0 : ℝ) < (κ : ℝ) - 1 := by linarith
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hα0 : 0 ≤ alpha d := (alpha_pos hd).le
  have hdα : (d : ℝ) * alpha d = ((d - 1 : ℕ) : ℝ) := by
    unfold alpha; field_simp; rw [Nat.cast_sub hd1]; simp
  have hnR : ((κ : ℝ) - 1) * (m : ℝ) ^ d < n := by
    have : (((κ - 1) * m ^ d : ℕ) : ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ κ), Nat.cast_pow] at this
    simpa using this
  have hmd : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
  have hnα : ((κ : ℝ) - 1) ^ alpha d * (m : ℝ) ^ (d - 1) ≤ (n : ℝ) ^ alpha d := by
    calc _ = (((κ : ℝ) - 1) * (m : ℝ) ^ d) ^ alpha d := by
          rw [Real.mul_rpow hκ1.le (by positivity), ← Real.rpow_natCast (m : ℝ) d,
            ← Real.rpow_mul hM.le, ← Real.rpow_natCast (m : ℝ) (d - 1), hdα]
      _ ≤ (n : ℝ) ^ alpha d := Real.rpow_le_rpow (by positivity) hnR.le hα0
  have hpos : 0 < ((κ : ℝ) - 1) ^ alpha d := Real.rpow_pos_of_pos hκ1 _
  have hκα : 0 < (κ : ℝ) ^ alpha d := Real.rpow_pos_of_pos hκ0 _
  have hnpos : 0 < (n : ℝ) ^ alpha d := lt_of_lt_of_le (mul_pos hpos hmd) hnα
  set B : ℝ := a κ + C₃ * (κ : ℝ) ^ (alpha d - 1 / (2 * (d : ℝ))) with hB
  have hκν : (κ : ℝ) ^ (alpha d - 1 / (2 * (d : ℝ))) =
      (κ : ℝ) ^ alpha d * (κ : ℝ) ^ (-(1 / (2 * (d : ℝ)))) := by
    rw [← Real.rpow_add hκ0, ← sub_eq_add_neg]
  have hB0 : 0 ≤ B := by
    have : 0 ≤ C₃ * (κ : ℝ) ^ (alpha d - 1 / (2 * (d : ℝ))) :=
      mul_nonneg hC₃ (Real.rpow_nonneg hκ0.le _)
    linarith
  have h1 : a n ≤ (m : ℝ) ^ (d - 1) * B := by rw [hB]; linarith
  have h2 : a n / (n : ℝ) ^ alpha d ≤ B / ((κ : ℝ) - 1) ^ alpha d := by
    rw [div_le_div_iff₀ hnpos hpos]
    calc a n * ((κ : ℝ) - 1) ^ alpha d ≤ (m : ℝ) ^ (d - 1) * B * ((κ : ℝ) - 1) ^ alpha d :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = B * (((κ : ℝ) - 1) ^ alpha d * (m : ℝ) ^ (d - 1)) := by ring
      _ ≤ B * (n : ℝ) ^ alpha d := mul_le_mul_of_nonneg_left hnα hB0
  refine h2.trans (le_of_eq ?_)
  have hρ : rho d κ = (κ : ℝ) ^ alpha d / ((κ : ℝ) - 1) ^ alpha d := by
    unfold rho; exact Real.div_rpow hκ0.le hκ1.le _
  unfold eps
  rw [hρ, hB, hκν]
  field_simp

/-- **ACL (dimension `d`).**  If `a n/n^α ≤ C₂` (`n ≥ 1`), `c₀ ≤ a n/n^α` (`n ≥ 2`, `c₀ > 0`) and
`a n ≤ m^(d-1) a κ + C₃ m^(d-1) κ^(α - 1/(2d))` whenever `κ ≥ 2`, `(κ-1) m^d < n ≤ κ m^d`, then
`a n/n^α` converges to some `β ∈ [c₀, C₂]`. -/
lemma tendsto_of_cell_ineq (hd : 2 ≤ d) (a : ℕ → ℝ) (C₃ c₀ C₂ : ℝ) (hC₃ : 0 ≤ C₃) (hc₀ : 0 < c₀)
    (hup : ∀ n : ℕ, 1 ≤ n → a n / (n : ℝ) ^ alpha d ≤ C₂)
    (hlow : ∀ n : ℕ, 2 ≤ n → c₀ ≤ a n / (n : ℝ) ^ alpha d)
    (hcell : ∀ κ : ℕ, 2 ≤ κ → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (κ - 1) * m ^ d < n → n ≤ κ * m ^ d →
      a n ≤ (m : ℝ) ^ (d - 1) * a κ +
        C₃ * (m : ℝ) ^ (d - 1) * (κ : ℝ) ^ (alpha d - 1 / (2 * (d : ℝ)))) :
    ∃ β : ℝ, c₀ ≤ β ∧ β ≤ C₂ ∧
      Tendsto (fun n : ℕ => a n / (n : ℝ) ^ alpha d) atTop (𝓝 β) := by
  refine tendsto_of_normal_form (fun n => a n / (n : ℝ) ^ alpha d) c₀ C₂ hc₀ hup hlow (rho d)
    (eps d C₃) (tendsto_rho (by omega)) (tendsto_eps (by omega) C₃) fun κ hκ => ?_
  refine ⟨κ * (d * κ) ^ d, fun n hn => ?_⟩
  obtain ⟨m, hm, h1, h2⟩ := acl_cover (by omega) κ n hκ hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ κ * (d * κ) ^ d := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega))))
    omega
  have hpos : 0 < (κ : ℝ) ^ alpha d := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < κ)) _
  have haκ : 0 ≤ a κ := by
    have := hlow κ hκ
    rw [le_div_iff₀ hpos] at this
    nlinarith
  exact acl_div hd a C₃ hC₃ hκ hm h1 haκ (hcell κ hκ n m hn1 hm h1 h2)

end Dim

end BHHLean
