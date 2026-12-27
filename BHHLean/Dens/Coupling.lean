import BHHLean.Dens.Defs

/-!
# D-TV, part 2: the maximal coupling of two densities (D2 doc §2.2)

`f, g` densities, `w = min f g`, `s = TV(f,g) = 1 - ∫_S w` (`∫ f = ∫ g = 1`).
If `s = 0` then `f = g` a.e. and `κ = diag_* (dens f)`.  Else
`κ = diag_*(w dx) + s⁻¹ ((f - w) dx ⊗ (g - w) dx)` on `Pt × Pt`:
marginals `w + (f-w) = f`, `w + (g-w) = g` (each residual has mass `s`), total mass
`(1 - s) + s⁻¹ s s = 1`, and `κ {x ≠ y} ≤ s⁻¹ s s = s`.
Pitfalls: `s = 0` case; `min f g` measurable; `Measure.map (fun x => (x, x))` for the diagonal part;
`Measure.map_fst_prod`/`map_snd_prod` for the product part; use `withDensity` throughout.
-/

open MeasureTheory

namespace BHHLean

namespace Dens

noncomputable section

/-- Pointwise splitting `f = min f g + (f - min f g)` as measures. -/
private lemma dens_split {f g : Pt → ℝ} (hf : IsDens f) (hg : IsDens g) :
    dens f = (volume.restrict unitSquare).withDensity (fun x => ENNReal.ofReal (min (f x) (g x))) +
      (volume.restrict unitSquare).withDensity
        (fun x => ENNReal.ofReal (f x - min (f x) (g x))) := by
  unfold dens
  rw [← withDensity_add_left (hf.measurable.min hg.measurable).ennreal_ofReal]
  congr 1
  funext x
  show _ = ENNReal.ofReal (min (f x) (g x)) + ENNReal.ofReal (f x - min (f x) (g x))
  rw [← ENNReal.ofReal_add (le_min (hf.nonneg x) (hg.nonneg x)) (by simp)]
  simp

private lemma resid_univ {f g : Pt → ℝ} (hf : IsDens f) (hg : IsDens g) :
    ((volume.restrict unitSquare).withDensity
        (fun x => ENNReal.ofReal (f x - min (f x) (g x)))) Set.univ
      = ENNReal.ofReal (tvDens f g) := by
  have hmi : IntegrableOn (fun x => min (f x) (g x)) unitSquare :=
    hf.integrableOn.mono' (hf.measurable.min hg.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min (hf.nonneg x) (hg.nonneg x))]; exact min_le_left _ _)
  have hgi := hg.integrableOn
  have key : tvDens f g = 1 - ∫ x in unitSquare, min (f x) (g x) := by
    unfold tvDens
    have : ∀ x, |f x - g x| = f x + g x - 2 * min (f x) (g x) := by
      intro x
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp_rw [this]
    have e1 : ∫ x in unitSquare, (f x + g x - 2 * min (f x) (g x)) =
        (∫ x in unitSquare, f x) + (∫ x in unitSquare, g x) -
          2 * ∫ x in unitSquare, min (f x) (g x) := by
      rw [integral_sub (f := fun x => f x + g x) (hf.integrableOn.add hgi) (hmi.const_mul 2),
        integral_add hf.integrableOn hgi, integral_const_mul]
    rw [e1, hf.integral_eq_one, hg.integral_eq_one]
    ring
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := ofReal_integral_eq_lintegral_ofReal (hf.integrableOn.sub hmi)
      (Filter.Eventually.of_forall fun x => by simp)
  simp only [Pi.sub_apply] at this
  rw [← this, key, integral_sub hf.integrableOn hmi, hf.integral_eq_one]

/-- **Maximal coupling.**  For densities `f, g` there is a probability measure `κ` on `Pt × Pt`
with marginals `dens f`, `dens g` and `κ(x ≠ y) ≤ TV(f,g)`. -/
theorem exists_maximal_coupling {f g : Pt → ℝ} (hf : IsDens f) (hg : IsDens g) :
    ∃ κ : Measure (Pt × Pt), IsProbabilityMeasure κ ∧ κ.map Prod.fst = dens f ∧
      κ.map Prod.snd = dens g ∧ κ {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (tvDens f g) := by
  set μ : Measure Pt := volume.restrict unitSquare with hμ
  set W : Measure Pt := μ.withDensity (fun x => ENNReal.ofReal (min (f x) (g x))) with hW
  set A : Measure Pt := μ.withDensity (fun x => ENNReal.ofReal (f x - min (f x) (g x))) with hA
  set B : Measure Pt := μ.withDensity (fun x => ENNReal.ofReal (g x - min (f x) (g x))) with hB
  have hfW : dens f = W + A := dens_split hf hg
  have hgW : dens g = W + B := by
    have := dens_split hg hf
    simp only [min_comm (g _) (f _)] at this
    exact this
  have hAu : A Set.univ = ENNReal.ofReal (tvDens f g) := resid_univ hf hg
  have hBu : B Set.univ = ENNReal.ofReal (tvDens f g) := by
    have := resid_univ hg hf
    rw [tvDens_comm] at this
    simp only [min_comm (g _) (f _)] at this
    exact this
  set c : ENNReal := ENNReal.ofReal (tvDens f g) with hc
  have : IsFiniteMeasure A := ⟨by rw [hAu]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure B := ⟨by rw [hBu]; exact ENNReal.ofReal_lt_top⟩
  have hd : Measurable (fun x : Pt => (x, x)) := measurable_id.prodMk measurable_id
  have hc_ne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- residual scaling
  have hscale : ∀ C : Measure Pt, C Set.univ = c → c⁻¹ • (c • C) = C := by
    intro C hC
    by_cases h0 : c = 0
    · have : C = 0 := Measure.measure_univ_eq_zero.1 (by rw [hC, h0])
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 hc_ne, one_smul]
  set κ : Measure (Pt × Pt) := W.map (fun x => (x, x)) + c⁻¹ • A.prod B with hκ
  have h1 : κ.map Prod.fst = dens f := by
    rw [hκ, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_fst_prod,
      Measure.map_map measurable_fst hd]
    simp only [Function.comp_def]
    rw [Measure.map_id', hBu, hscale A hAu, hfW]
    exact measurable_fst.aemeasurable
  have h2 : κ.map Prod.snd = dens g := by
    rw [hκ, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_snd_prod,
      Measure.map_map measurable_snd hd]
    simp only [Function.comp_def]
    rw [Measure.map_id', hAu, hscale B hBu, hgW]
    exact measurable_snd.aemeasurable
  refine ⟨κ, ?_, h1, h2, ?_⟩
  · have hf1 := hf.isProbabilityMeasure
    refine ⟨?_⟩
    have := congrArg (fun m => m Set.univ) h1
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
    rw [this]; exact measure_univ
  · have hm : MeasurableSet {p : Pt × Pt | p.1 ≠ p.2} := (measurableSet_diagonal).compl
    have h0 : (W.map (fun x => (x, x))) {p : Pt × Pt | p.1 ≠ p.2} = 0 := by
      rw [Measure.map_apply hd hm]
      simp
    rw [hκ, add_apply, h0, zero_add, smul_apply, smul_eq_mul]
    calc c⁻¹ * (A.prod B) {p : Pt × Pt | p.1 ≠ p.2}
        ≤ c⁻¹ * (A.prod B) Set.univ := by gcongr; exact Set.subset_univ _
      _ = c⁻¹ * (c * c) := by rw [← Set.univ_prod_univ, Measure.prod_prod, hAu, hBu]
      _ ≤ c := by
        by_cases h0 : c = 0
        · simp [h0]
        · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hc_ne, one_mul]

end

end Dens

end BHHLean
