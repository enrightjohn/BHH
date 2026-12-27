import BHHLean.Dens.UpperDensity
import BHHLean.TourGeomAux_a
import BHHLean.Dens.FutureAux_F2LSG
import BHHLean.Dens.FutureAux_SB
import BHHLean.Dens.FutureAux_PS
import BHHLean.Dens.FutureAux_F2SA
import BHHLean.Dens.FutureAux_F2LS

/-!
# FUTURE TARGETS (NOT in the Track-F one-day swarm): lower bound and the BHH equality for densities

Everything in this file is a `sorry`-ed STATEMENT for a later swarm-day (D2 doc §2.5, §2.6, §5
"second swarm-day"), except the two glue theorems at the end, which are proved from the others.
Nothing in `UpperDensity` depends on this file.

* `exists_closing`      D-PS   (path closing, greedy pigeonhole, doc §2.5)
* `sum_tour_le_tour_add_of_separated`   D-SA   (separated superadditivity)
* `expectedTourLength_ge_affine_sqrt` (support), `integral_sqrt_binomial_ge`,
  `lawTour_stepMeasure_ge`, `liminf_step_ge`   D-step⁻
* `liminf_lawTour_density_ge`   lower half for densities
* `tendsto_lawTour_density`, `bhh_density`   the final equality `L_n/√n → β ∫_S √f`.

Corrections to the doc statements are marked CORRECTION.  Reviewer-round corrections: (1) the lower
affine bound `expectedTourLength_ge_affine_sqrt` (the lower analogue of `StepUpper`'s
`expectedTourLength_le_affine_sqrt`) was missing and is now stated; (2) `lawTour_stepMeasure_ge`
should be proved in two pieces, a deterministic pointwise lemma
`∑ⱼ L(xʲ) ≤ L(x) + 4 √R + C m/η` plus an expectation wrapper (`stratified_identity_w`,
`E √R ≤ √(4 η n)`); its statement is unchanged; (3) in `D2_density.md`, §2.5 now says `ε ≤ β`,
D-SA in §1 now has `0 ≤ s`, and §2.6 is noted as already done (`AlmostSureGen`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

/-! ## D-PS and D-SA (geometry) -/

/-- **D-PS (path closing).**  Nonempty runs `R₁..R_r` (`r ≥ 1`) of points of a closed square of
side `s`: some ordering `l` of all their points has
`cc l ≤ ∑ᵢ pc Rᵢ + √2 s (3 √r + 1)`.  (`pc` = path cost, `cc` = closed cost, `TGAux`.)
Proof: greedy pigeonhole on `g = ⌊√(k-1)⌋` per merge; the `k`-th merge costs `≤ √2 s / g`. -/
theorem exists_closing (a : Pt) (s : ℝ) (runs : List (List Pt)) (hne : runs ≠ [])
    (hR : ∀ R ∈ runs, R ≠ [])
    (hbox : ∀ R ∈ runs, ∀ p ∈ R, p ∈ Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s)) :
    ∃ l : List Pt, l.Perm runs.flatten ∧
      TGAux.cc l ≤ (runs.map TGAux.pc).sum +
        Real.sqrt 2 * s * (3 * Real.sqrt (runs.length : ℝ) + 1) :=
  PSAux.closing_main a s runs hne hR hbox

/-- **D-SA (separated superadditivity).**  Labels `c : ι → κ` (`M = |κ|` classes), each class in a
square of side `s ≥ 0`, points of different classes `≥ γ > 0` apart:
`∑ₖ L(y|_{c=k}) ≤ L(y) + 9 s² M/(2γ) + √2 s M`.
CORRECTION: the doc omits `0 ≤ s`; without it the statement is FALSE for empty `ι` and `s < 0`
(RHS `= 9 s² M/(2γ) + √2 s M` can be negative while LHS `= 0`). -/
theorem sum_tour_le_tour_add_of_separated {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (y : ι → Pt) (c : ι → κ) {s γ : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ)
    (hbox : ∀ k : κ, ∃ a : Pt, ∀ i, c i = k → y i ∈ Icc a.1 (a.1 + s) ×ˢ Icc a.2 (a.2 + s))
    (hsep : ∀ i j, c i ≠ c j → γ ≤ euclidDist (y i) (y j)) :
    ∑ k : κ, euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      euclidTourLengthOn y + 9 * s ^ 2 * (Fintype.card κ : ℝ) / (2 * γ) +
        Real.sqrt 2 * s * (Fintype.card κ : ℝ) :=
  SAAux.sa_aux (fun a s runs hne hR hbox => exists_closing a s runs hne hR hbox)
    y c hs hγ hbox hsep

/-! ## D-step⁻ -/

/-- CORRECTION (support lemma, new): the lower affine bound on `a(N) = expectedTourLength N`,
`a(N) ≥ (β-ε) √N - B` for all `N`; the lower analogue of `expectedTourLength_le_affine_sqrt`.
(`N ≥ N₀` from `hbeta`; `N < N₀` from `a ≥ 0` with `B = |β-ε| √N₀`.  True for every `ε > 0`; if
`ε > β` it is trivial with `B = 0`.  In `liminf_step_ge` use `ε ≤ β`, so `β - ε ≥ 0` can be
multiplied through the binomial lower bound `E √N ≥ √(n p) - 1`; `β ≥ 0` follows from `a ≥ 0`.) -/
theorem expectedTourLength_ge_affine_sqrt {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, (β - ε) * Real.sqrt N - B ≤ expectedTourLength N := by
  obtain ⟨N0, hN0⟩ := (hbeta.eventually (Ici_mem_nhds (sub_lt_self β hε))).exists_forall_of_atTop
  refine ⟨∑ N ∈ Finset.range N0, |(β - ε) * Real.sqrt N|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun N => ?_⟩
  have hB0 : 0 ≤ ∑ N ∈ Finset.range N0, |(β - ε) * Real.sqrt N| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha := expectedTourLength_nonneg N
  by_cases hN : N0 ≤ N
  · rcases Nat.eq_zero_or_pos N with rfl | hpos
    · have : Real.sqrt ((0:ℕ):ℝ) = 0 := by simp
      rw [this]; linarith
    · have h := hN0 N hN
      have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
      have h' : β - ε ≤ expectedTourLength N / Real.sqrt N := h
      rw [le_div_iff₀ hs] at h'
      linarith
  · have hlt : N ∈ Finset.range N0 := Finset.mem_range.2 (not_le.1 hN)
    have := Finset.single_le_sum (f := fun N : ℕ => |(β - ε) * Real.sqrt N|)
      (fun _ _ => abs_nonneg _) hlt
    have h2 := le_abs_self ((β - ε) * Real.sqrt (N : ℝ))
    linarith

/-- Lower binomial moment: `E √N ≥ √(n p) - 1` for `N ∼ Bin(n, p)`
(`√N ≥ √μ - |N - μ|/√μ`, `E|N - μ| ≤ √Var ≤ √μ`; trivial if `n p ≤ 1`). -/
theorem integral_sqrt_binomial_ge (n : ℕ) (p : unitInterval) :
    Real.sqrt (n * (p : ℝ)) - 1 ≤ ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) := by
  exact integral_sqrt_binomial_ge_aux n p

/-- Ring estimate (doc §2.5): there is an absolute `C` such that for `η ∈ (0, 1/2)`:
`(1/m) ∑ⱼ E a(Nⱼ) - 8 √(η n) - C m/η ≤ a_ν(n)`, `ν = stepMeasure m w`.
(Core of cell `j`: `Z ∈ [η,1-η]²`; `R` = number of non-core points, `E R ≤ 4 η n`; G3 + strip bound,
`SA` with `s = 1/m`, `M = m²`, `γ = 2η/m`, G1; Cauchy–Schwarz over cells.)
CORRECTION (proof structure only, statement unchanged): split into a deterministic pointwise lemma
`∑ⱼ L(xʲ) ≤ L(x) + 4 √R + C m/η` (any cell-labelled points, core predicate `Z ∈ [η,1-η]²`,
`R` = number of non-core points) and an expectation wrapper using `stratified_identity_w` and
`E √R ≤ √(4 η n)`. -/
theorem lawTour_stepMeasure_ge : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 0 < m → ∀ (w : Fin m × Fin m → ℝ),
    IsWeight w → ∀ (η : ℝ), 0 < η → η < 1 / 2 → ∀ n : ℕ,
      (1 / (m : ℝ)) * ∑ j : Fin m × Fin m, ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j))
          - 8 * Real.sqrt (η * n) - C * m / η ≤ lawTour (stepMeasure m w) n := by
  refine ⟨7, by norm_num, fun m hm w hw η hη hη2 n => ?_⟩
  have hSA : SepSuper := fun {ι κ} _ _ _ y c {s γ} hs hγ hbox hsep =>
    sum_tour_le_tour_add_of_separated y c hs hγ hbox hsep
  exact lawTour_stepMeasure_ge_aux hSA hm hw hη hη2 n

/-- **D-step⁻.**  `liminf a_ν(n)/√n ≥ β S_m`. -/
theorem liminf_step_ge {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    LiminfGE (fun n : ℕ => lawTour (stepMeasure m w) n / Real.sqrt n)
      (β * ((1 / (m : ℝ)) * ∑ j, Real.sqrt (w j))) := by
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S : ℝ := (1 / (m : ℝ)) * ∑ j, Real.sqrt (w j) with hS
  have hS1 : S ≤ 1 := by
    rw [hS, one_div, inv_mul_le_iff₀ hm']
    simpa using sum_sqrt_weight_le hw
  have hS0 : 0 ≤ S := by
    rw [hS]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  apply liminfGE_of_affine
  intro ε hε
  rcases hβ0.eq_or_lt with h0 | hpos
  · -- β = 0: trivial
    refine ⟨0, fun n => ?_⟩
    rw [← h0]
    have := lawTour_nonneg (stepMeasure m w) n
    have : 0 ≤ ε * Real.sqrt n := by positivity
    nlinarith
  · obtain ⟨C, hC, hlow⟩ := lawTour_stepMeasure_ge
    set δ : ℝ := min (ε / 2) β with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) hpos
    have hδβ : δ ≤ β := min_le_right _ _
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    obtain ⟨B, hB0, hB⟩ := expectedTourLength_ge_affine_sqrt hbeta hδ0
    -- choose η
    set η : ℝ := min (1 / 4) ((ε / 32) ^ 2) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη2 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h8 : 8 * Real.sqrt η ≤ ε / 4 := by
      have : Real.sqrt η ≤ ε / 32 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact min_le_right _ _
      linarith
    refine ⟨(β - δ) * m + B * m + C * m / η, fun n => ?_⟩
    have hcell : ∀ j : Fin m × Fin m,
        (β - δ) * (Real.sqrt n * Real.sqrt (w j) - 1) - B ≤
          ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) := by
      intro j
      have hI : Integrable (fun k : ℕ => Real.sqrt (k : ℝ)) (binomial n (cellProbW w j)) :=
        integrable_binomial _
      have hI2 : Integrable (fun k : ℕ => (β - δ) * Real.sqrt (k : ℝ) - B)
          (binomial n (cellProbW w j)) := (hI.const_mul (β - δ)).sub (integrable_const B)
      have h1 : ∫ k : ℕ, ((β - δ) * Real.sqrt (k : ℝ) - B) ∂(binomial n (cellProbW w j)) ≤
          ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) :=
        integral_mono hI2 (integrable_binomial _) hB
      rw [integral_sub (hI.const_mul (β - δ)) (integrable_const B), integral_const_mul] at h1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      have h2 := integral_sqrt_binomial_ge n (cellProbW w j)
      rw [coe_cellProbW hw j, Real.sqrt_mul (Nat.cast_nonneg n)] at h2
      have : 0 ≤ β - δ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 this]
    have hsum : (β - δ) * (Real.sqrt n * (∑ j, Real.sqrt (w j))) - (β - δ) * m * m - B * m * m ≤
        ∑ j : Fin m × Fin m, ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j)) := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hcell j)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hE := hlow m hm w hw η hη0 hη2 n
    have hsn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (η * n) = Real.sqrt η * Real.sqrt n := Real.sqrt_mul hη0.le _
    have hmS : (1 / (m : ℝ)) * (Real.sqrt n * (∑ j, Real.sqrt (w j))) = Real.sqrt n * S := by
      rw [hS]; ring
    have e1 : (1 / (m : ℝ)) * ((β - δ) * (Real.sqrt n * (∑ j, Real.sqrt (w j))) -
        (β - δ) * m * m - B * m * m) = (β - δ) * (Real.sqrt n * S) - (β - δ) * m - B * m := by
      rw [← hmS]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [e1] at h3
    -- (β - δ) S ≥ β S - δ
    have h4 : (β - δ) * (Real.sqrt n * S) ≥ β * S * Real.sqrt n - δ * Real.sqrt n := by
      have : δ * S ≤ δ := mul_le_of_le_one_right hδ0.le hS1
      nlinarith [mul_le_mul_of_nonneg_right this hsn]
    have h5 : 8 * (Real.sqrt η * Real.sqrt n) ≤ ε / 4 * Real.sqrt n :=
      by nlinarith [mul_le_mul_of_nonneg_right h8 hsn]
    have h6 : δ * Real.sqrt n ≤ ε / 2 * Real.sqrt n := mul_le_mul_of_nonneg_right hδε hsn
    rw [hsq] at hE
    nlinarith

/-! ## Lower bound and equality for densities -/

/-- **Lower half for densities** (doc §2.5 last line: D-TV in the other direction and
`S_m ≥ ∫√f - √(2 TV)`, `abs_sqrtInt_sub_le`). -/
theorem liminf_lawTour_density_ge {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f) :
    LiminfGE (fun n : ℕ => lawTour (dens f) n / Real.sqrt n) (β * sqrtInt f) := by
  intro ε hε
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (expectedTourLength_nonneg n) (Real.sqrt_nonneg _)
  set T : ℕ → ℝ := fun m => tvDens f (stepDens m f) with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_tvDens_stepDens hf
  have hφ : Tendsto (fun m : ℕ => 4 * Real.sqrt (T m) + β * Real.sqrt (2 * T m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (T m)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hT
      rw [Real.sqrt_zero] at this
      exact this
    have h2 : Tendsto (fun m => Real.sqrt (2 * T m)) atTop (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => Real.sqrt (2 * x)) :=
        Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      have := (hc.tendsto 0).comp hT
      simp only [mul_zero, Real.sqrt_zero] at this
      exact this
    simpa using (h1.const_mul 4).add (h2.const_mul β)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧
      4 * Real.sqrt (T m) + β * Real.sqrt (2 * T m) < ε / 2 :=
    ((eventually_gt_atTop 0).and (hφ.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))).exists
  set w := cellWeight m f with hwdef
  have hw : IsWeight w := isWeight_cellWeight hm0 hf
  have hfm : IsDens (stepDens m f) := isDens_stepDens hm0 hf
  have hν : stepMeasure m w = dens (stepDens m f) := stepMeasure_eq_dens hm0 hw
  have hSm : (1 / (m : ℝ)) * ∑ j, Real.sqrt (w j) = sqrtInt (stepDens m f) :=
    (sqrtInt_stepFun hm0 hw).symm
  have hSle : sqrtInt f ≤ sqrtInt (stepDens m f) + Real.sqrt (2 * T m) := by
    have := (abs_le.1 (abs_sqrtInt_sub_le hf hfm)).2
    linarith
  have hTnn : 0 ≤ T m := tvDens_nonneg _ _
  have hstep := liminf_step_ge hbeta hm0 hw (ε / 4) (by linarith)
  rw [hν, hSm] at hstep
  have h7 : ∀ᶠ n : ℕ in atTop, 7 / Real.sqrt (n : ℝ) < ε / 4 := by
    have : Tendsto (fun n : ℕ => 7 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact this.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  filter_upwards [hstep, h7, eventually_gt_atTop 0] with n h1 h2 hn0
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hD := lawTour_le_add_tvDens hfm hf n
  rw [tvDens_comm (stepDens m f) f] at hD
  have hsq : Real.sqrt ((n : ℝ) * T m) = Real.sqrt n * Real.sqrt (T m) :=
    Real.sqrt_mul (Nat.cast_nonneg n) _
  have hdiv : lawTour (dens (stepDens m f)) n / Real.sqrt n - 4 * Real.sqrt (T m) -
      7 / Real.sqrt n ≤ lawTour (dens f) n / Real.sqrt n := by
    rw [← sub_nonneg]
    have e : lawTour (dens f) n / Real.sqrt n -
        (lawTour (dens (stepDens m f)) n / Real.sqrt n - 4 * Real.sqrt (T m) - 7 / Real.sqrt n) =
        (lawTour (dens f) n - lawTour (dens (stepDens m f)) n +
          4 * (Real.sqrt n * Real.sqrt (T m)) + 7) / Real.sqrt n := by
      field_simp
      ring
    rw [e]
    apply div_nonneg _ hs.le
    have hD' : lawTour (dens (stepDens m f)) n ≤ lawTour (dens f) n +
        4 * (Real.sqrt n * Real.sqrt (T m)) + 7 := by rw [← hsq]; exact hD
    linarith
  have hβS : β * sqrtInt f - β * Real.sqrt (2 * T m) ≤ β * sqrtInt (stepDens m f) := by
    have := mul_le_mul_of_nonneg_left hSle hβ0
    linarith
  linarith

/-- **Final equality (expectation).**  `a_f(n)/√n → β ∫_S √f`. -/
theorem tendsto_lawTour_density {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f) :
    Tendsto (fun n : ℕ => lawTour (dens f) n / Real.sqrt n) atTop (𝓝 (β * sqrtInt f)) :=
  tendsto_of_limsupLE_of_liminfGE (limsup_lawTour_density_le hbeta hf)
    (liminf_lawTour_density_ge hbeta hf)

/-- **BHH for a density (D2 doc §1 D).**  For `IsDens f`, `β` the uniform constant, and every iid
sequence of law `dens f`: `L_n/√n → β ∫_S √f` almost surely AND in `L²`. -/
theorem bhh_density {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Pt) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = dens f) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt n)
        atTop (𝓝 (β * sqrtInt f))) ∧
    Tendsto (fun n : ℕ =>
        ∫ ω, (euclidTourLength (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) - β * sqrtInt f) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have := hf.isProbabilityMeasure
  exact ⟨ae_tendsto_of_expectation_limit_gen (dens f) (dens_compl f)
      (tendsto_lawTour_density hbeta hf) P X hX hind hlaw,
    tendsto_L2_of_expectation_limit_gen (dens f) (dens_compl f)
      (tendsto_lawTour_density hbeta hf) P X hX hind hlaw⟩

end

end Dens

end BHHLean
