import BHHLean.Dens.UpperDensity
import BHHLean.TourGeomAux_a

/-!
# FUTURE TARGETS (NOT in the Track-F one-day swarm): lower bound and the BHH equality for densities

Everything in this file is a `sorry`-ed STATEMENT for a later swarm-day (D2 doc §2.5, §2.6, §5
"second swarm-day"), except the two glue theorems at the end, which are proved from the others.
Nothing in `UpperDensity` depends on this file.

* `exists_closing`      D-PS   (path closing, greedy pigeonhole, doc §2.5)
* `sum_tour_le_tour_add_of_separated`   D-SA   (separated superadditivity)
* `integral_sqrt_binomial_ge`, `lawTour_stepMeasure_ge`, `liminf_step_ge`   D-step⁻
* `liminf_lawTour_density_ge`   lower half for densities
* `tendsto_lawTour_density`, `bhh_density`   the final equality `L_n/√n → β ∫_S √f`.

Corrections to the doc statements are marked CORRECTION.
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
        Real.sqrt 2 * s * (3 * Real.sqrt (runs.length : ℝ) + 1) := by
  sorry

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
        Real.sqrt 2 * s * (Fintype.card κ : ℝ) := by
  sorry

/-! ## D-step⁻ -/

/-- Lower binomial moment: `E √N ≥ √(n p) - 1` for `N ∼ Bin(n, p)`
(`√N ≥ √μ - |N - μ|/√μ`, `E|N - μ| ≤ √Var ≤ √μ`; trivial if `n p ≤ 1`). -/
theorem integral_sqrt_binomial_ge (n : ℕ) (p : unitInterval) :
    Real.sqrt (n * (p : ℝ)) - 1 ≤ ∫ k : ℕ, Real.sqrt (k : ℝ) ∂(binomial n p) := by
  sorry

/-- Ring estimate (doc §2.5): there is an absolute `C` such that for `η ∈ (0, 1/2)`:
`(1/m) ∑ⱼ E a(Nⱼ) - 8 √(η n) - C m/η ≤ a_ν(n)`, `ν = stepMeasure m w`.
(Core of cell `j`: `Z ∈ [η,1-η]²`; `R` = number of non-core points, `E R ≤ 4 η n`; G3 + strip bound,
`SA` with `s = 1/m`, `M = m²`, `γ = 2η/m`, G1; Cauchy–Schwarz over cells.) -/
theorem lawTour_stepMeasure_ge : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 0 < m → ∀ (w : Fin m × Fin m → ℝ),
    IsWeight w → ∀ (η : ℝ), 0 < η → η < 1 / 2 → ∀ n : ℕ,
      (1 / (m : ℝ)) * ∑ j : Fin m × Fin m, ∫ k, expectedTourLength k ∂(binomial n (cellProbW w j))
          - 8 * Real.sqrt (η * n) - C * m / η ≤ lawTour (stepMeasure m w) n := by
  sorry

/-- **D-step⁻.**  `liminf a_ν(n)/√n ≥ β S_m`. -/
theorem liminf_step_ge {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {m : ℕ} (hm : 0 < m) {w : Fin m × Fin m → ℝ} (hw : IsWeight w) :
    LiminfGE (fun n : ℕ => lawTour (stepMeasure m w) n / Real.sqrt n)
      (β * ((1 / (m : ℝ)) * ∑ j, Real.sqrt (w j))) := by
  sorry

/-! ## Lower bound and equality for densities -/

/-- **Lower half for densities** (doc §2.5 last line: D-TV in the other direction and
`S_m ≥ ∫√f - √(2 TV)`, `abs_sqrtInt_sub_le`). -/
theorem liminf_lawTour_density_ge {β : ℝ}
    (hbeta : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β))
    {f : Pt → ℝ} (hf : IsDens f) :
    LiminfGE (fun n : ℕ => lawTour (dens f) n / Real.sqrt n) (β * sqrtInt f) := by
  sorry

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
