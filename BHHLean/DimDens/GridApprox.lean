import BHHLean.DimDens.StratifyW
import BHHLean.Dens.GridApprox
import BHHLean.DimDens.GridApproxAux

/-!
# D-grid_d and stability of `powInt` (X1 §2.3 second half)

Fork of `Dens.GridApprox` (`√ ↦ (·)^α`).
* `tendsto_tvDensD_stepDensD`: `TV(f, f_m) → 0` (approximate `f` in `L¹` by a compactly supported
  continuous `g`, uniform continuity, `‖f_m - g_m‖₁ ≤ ‖f - g‖₁` since cell averaging is an `L¹` contraction;
  `m^d` cells, half-open, `[0,1]^d \ [0,1)^d` is null);
* `abs_rpow_sub_rpow_le`: `|a^α - b^α| ≤ |a-b|^α` (`Real.rpow_add_le_add_rpow`);
* `integral_rpow_le_rpow_integral`: `∫_Q h^α ≤ (∫_Q h)^α` on `vol Q = 1` (AM-GM trick, no Jensen);
* `abs_powInt_sub_le`: `|powInt f - powInt g| ≤ (2 TV(f,g))^α`;
* `powInt_stepDensD_le`: `powInt (f_m) ≤ powInt f + (2 TV(f, f_m))^α` (and the reverse, via `abs_`).
-/

open MeasureTheory Filter Topology

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- `f^α` is integrable on the cube for a density `f` (`f^α ≤ 1 + f`, `0 ≤ α ≤ 1`). -/
theorem integrableOn_rpow (hd : 1 ≤ d) {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    IntegrableOn (fun x => f x ^ Dim.alpha d) (Dim.unitCube d) := by
  have hα0 : 0 ≤ Dim.alpha d := by
    unfold Dim.alpha
    exact div_nonneg (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                         linarith) (by positivity)
  have hα1 := (Dim.alpha_lt_one hd).le
  have h1 : IntegrableOn (fun x => 1 + f x) (Dim.unitCube d) :=
    (integrableOn_const (by rw [volume_unitCube]; simp)).add hf.integrableOn
  refine h1.mono' (hf.measurable.pow_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf.nonneg x) _)]
  exact rpow_le_one_add (hf.nonneg x) hα0 hα1

theorem powInt_nonneg {f : Dim.Pt d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ powInt d f :=
  setIntegral_nonneg (Dim.measurableSet_unitCube d) fun x _ => Real.rpow_nonneg (hf x) _

/-- `|a^α - b^α| ≤ |a - b|^α` for `a, b ≥ 0`, `0 < α ≤ 1`. -/
theorem abs_rpow_sub_rpow_le {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ^ α - b ^ α ≤ (a - b) ^ α := by
    intro a b hb hba
    have := Real.rpow_add_le_add_rpow (sub_nonneg.2 hba) hb hα0.le hα1
    rw [sub_add_cancel] at this
    linarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb h hα0.le))]
    exact key a b hb h
  · rw [abs_sub_comm a b, abs_sub_comm]
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha h hα0.le))]
    exact key b a ha h

/-- Jensen for `(·)^α` on the cube (`vol Q = 1`), by the AM-GM trick:
`∫_Q h^α ≤ (∫_Q h)^α` for `h ≥ 0` integrable on `Q`, `0 < α ≤ 1`. -/
theorem integral_rpow_le_rpow_integral {h : Dim.Pt d → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (hi : IntegrableOn h (Dim.unitCube d)) :
    ∫ x in Dim.unitCube d, h x ^ α ≤ (∫ x in Dim.unitCube d, h x) ^ α := by
  have hfin : volume (Dim.unitCube d) ≠ ⊤ := by rw [volume_unitCube]; simp
  have hprob : IsProbabilityMeasure (volume.restrict (Dim.unitCube d)) := by
    rw [← Dim.cubeMeasure_eq_restrict]; infer_instance
  have hI0 : 0 ≤ ∫ x in Dim.unitCube d, h x := integral_nonneg h0
  have hα1' : α ≤ 1 := hα1
  have hsq : Integrable (fun x => h x ^ α) (volume.restrict (Dim.unitCube d)) := by
    have h1 : IntegrableOn (fun x => 1 + h x) (Dim.unitCube d) :=
      (integrableOn_const hfin).add hi
    refine h1.mono' (hm.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 x) _)]
    exact rpow_le_one_add (h0 x) hα0.le hα1
  -- tangent-line bound
  have key : ∀ c : ℝ, 0 < c →
      ∫ x in Dim.unitCube d, h x ^ α ≤ c ^ α * (α * ((∫ x in Dim.unitCube d, h x) / c) + (1 - α)) := by
    intro c hc
    have hI : Integrable (fun x => h x / c) (volume.restrict (Dim.unitCube d)) := hi.div_const c
    have hle : ∫ x in Dim.unitCube d, h x ^ α ≤
        ∫ x in Dim.unitCube d, c ^ α * (α * (h x / c) + (1 - α)) := by
      refine integral_mono hsq ((((hI.const_mul α).add (integrable_const (1 - α)))).const_mul _) ?_
      intro x
      have hk := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
        (div_nonneg (h0 x) hc.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, Real.div_rpow (h0 x) hc.le] at hk
      show h x ^ α ≤ c ^ α * (α * (h x / c) + (1 - α))
      have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc _
      rw [div_le_iff₀ hcα] at hk
      linarith
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hI.const_mul α) (integrable_const _), integral_const_mul,
      integral_div]
    simp
  by_cases hpos : 0 < ∫ x in Dim.unitCube d, h x
  · have := key _ hpos
    have e : α * ((∫ x in Dim.unitCube d, h x) / (∫ x in Dim.unitCube d, h x)) + (1 - α) = 1 := by
      rw [div_self hpos.ne']; ring
    rwa [e, mul_one] at this
  · have h0' : (∫ x in Dim.unitCube d, h x) = 0 := le_antisymm (not_lt.1 hpos) hI0
    rw [h0', Real.zero_rpow hα0.ne']
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key ((ε / 2) ^ (1 / α)) (by positivity)
    rw [h0', zero_div, mul_zero, zero_add, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hα0.ne', Real.rpow_one] at this
    nlinarith

/-- **D-grid_d.** `IsDensD d f ⟹ TV(f, f_m) → 0` as `m → ∞`. -/
theorem tendsto_tvDensD_stepDensD (hd : 1 ≤ d) {f : Dim.Pt d → ℝ} (hf : IsDensD d f) :
    Tendsto (fun m : ℕ => tvDensD d f (stepDensD d m f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfI : Integrable ((Dim.unitCube d).indicator f) :=
    (integrable_indicator_iff (Dim.measurableSet_unitCube d)).2 hf.integrableOn
  obtain ⟨g, hgs, hfg, hgc, hgi⟩ :=
    hfI.exists_hasCompactSupport_integral_sub_le (ε := ε / 2) (by linarith)
  have huc := hgs.uniformContinuous_of_continuous hgc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun m hmN => ?_⟩
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hm : 0 < m := by
    have : 0 < N := by exact_mod_cast hNpos
    omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmN' : (N : ℝ) ≤ m := by exact_mod_cast hmN
  have hsmall : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm']
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hosc : ∀ j, ∀ x ∈ cellSetD d m j, ∀ y ∈ cellSetD d m j, |g y - g x| ≤ ε / 2 := by
    intro j x hx y hy
    have := hδ' (a := y) (b := x) (lt_trans (dist_lt_of_mem_cellSetD hm hy hx) hsmall)
    rw [Real.dist_eq] at this
    exact this.le
  have hfU : IntegrableOn f (gridUD d) := hf.integrableOn.mono_set gridUD_subset
  have hgU : IntegrableOn g (gridUD d) := hgi.integrableOn
  have hsf : IntegrableOn (stepDensD d m f) (gridUD d) := (integrable_stepFunD hm _).integrableOn
  have hsg : IntegrableOn (stepDensD d m g) (gridUD d) := (integrable_stepFunD hm _).integrableOn
  have t1 : ∫ x in gridUD d, |f x - g x| ≤ ε / 2 := by
    have e : ∫ x in gridUD d, |f x - g x| =
        ∫ x in gridUD d, ‖(Dim.unitCube d).indicator f x - g x‖ := by
      refine setIntegral_congr_fun measurableSet_gridUD fun x hx => ?_
      simp only [Real.norm_eq_abs]
      rw [Set.indicator_of_mem (gridUD_subset hx)]
    rw [e]
    exact (setIntegral_le_integral (hfI.sub hgi).norm
      (Filter.Eventually.of_forall fun x => norm_nonneg _)).trans hfg
  have t2 := integral_abs_sub_stepDensD_le hm hgi hosc
  have t3 := integral_abs_stepDensD_sub_le hm hfU hgU
  have hI1 : IntegrableOn (fun x => |f x - g x|) (gridUD d) := (hfU.sub hgU).abs
  have hI2 : IntegrableOn (fun x => |g x - stepDensD d m g x|) (gridUD d) := (hgU.sub hsg).abs
  have hI3 : IntegrableOn (fun x => |stepDensD d m g x - stepDensD d m f x|) (gridUD d) :=
    (hsg.sub hsf).abs
  have hmain : ∫ x in gridUD d, |f x - stepDensD d m f x| ≤
      (∫ x in gridUD d, |f x - g x|) + (∫ x in gridUD d, |g x - stepDensD d m g x|) +
        ∫ x in gridUD d, |stepDensD d m g x - stepDensD d m f x| := by
    have hpt : ∀ x, |f x - stepDensD d m f x| ≤ |f x - g x| + |g x - stepDensD d m g x| +
        |stepDensD d m g x - stepDensD d m f x| := fun x => by
      linarith [abs_sub_le (f x) (g x) (stepDensD d m f x),
        abs_sub_le (g x) (stepDensD d m g x) (stepDensD d m f x)]
    refine (integral_mono (g := fun x => |f x - g x| + |g x - stepDensD d m g x| +
      |stepDensD d m g x - stepDensD d m f x|) (hfU.sub hsf).abs ((hI1.add hI2).add hI3) hpt).trans ?_
    refine le_of_eq ?_
    have e1 := integral_add (μ := volume.restrict (gridUD d)) hI1 hI2
    have e2 := integral_add (μ := volume.restrict (gridUD d)) (hI1.add hI2) hI3
    simp only [Pi.add_apply] at e1 e2
    rw [e2, e1]
  have hnn := tvDensD_nonneg (d := d) f (stepDensD d m f)
  have hTV : tvDensD d f (stepDensD d m f) = (1 / 2) * ∫ x in gridUD d, |f x - stepDensD d m f x| := by
    unfold tvDensD; rw [setIntegral_unitCube_eq_gridUD]
  have habs3 : ∫ x in gridUD d, |stepDensD d m g x - stepDensD d m f x| ≤ ε / 2 := by
    refine t3.trans ?_
    have e : ∫ x in gridUD d, |g x - f x| = ∫ x in gridUD d, |f x - g x| :=
      setIntegral_congr_fun measurableSet_gridUD fun x _ => abs_sub_comm _ _
    rw [e]; exact t1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hTV]
  linarith

/-- **`powInt` is Hölder in TV.**  `|∫_Q f^α - ∫_Q g^α| ≤ (2 TV(f,g))^α`. -/
theorem abs_powInt_sub_le (hd : 2 ≤ d) {f g : Dim.Pt d → ℝ} (hf : IsDensD d f) (hg : IsDensD d g) :
    |powInt d f - powInt d g| ≤ (2 * tvDensD d f g) ^ Dim.alpha d := by
  have hd1 : 1 ≤ d := by omega
  have hα0 := Dim.alpha_pos hd
  have hα1 := (Dim.alpha_lt_one hd1).le
  have hif := integrableOn_rpow hd1 hf
  have hig := integrableOn_rpow hd1 hg
  have hdd : IntegrableOn (fun x => |f x - g x|) (Dim.unitCube d) :=
    (hf.integrableOn.sub hg.integrableOn).abs
  have hmeas : Measurable (fun x => |f x - g x|) := (hf.measurable.sub hg.measurable).abs
  have hJ := integral_rpow_le_rpow_integral hα0 hα1 hmeas (fun x => abs_nonneg _) hdd
  have hsq : IntegrableOn (fun x => |f x - g x| ^ Dim.alpha d) (Dim.unitCube d) := by
    have h1 : IntegrableOn (fun x => 1 + |f x - g x|) (Dim.unitCube d) :=
      (integrableOn_const (by rw [volume_unitCube]; simp)).add hdd
    refine h1.mono' (hmeas.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact rpow_le_one_add (abs_nonneg _) hα0.le hα1
  have e : 2 * tvDensD d f g = ∫ x in Dim.unitCube d, |f x - g x| := by
    unfold tvDensD; ring
  rw [e]
  unfold powInt
  rw [← integral_sub hif hig]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hif.sub hig).abs hsq ?_).trans hJ)
  intro x
  exact abs_rpow_sub_rpow_le (hf.nonneg x) (hg.nonneg x) hα0 hα1

/-- Upper form used in D-up: `S_m = powInt f_m ≤ powInt f + (2 TV(f, f_m))^α`. -/
theorem powInt_stepDensD_le (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m) {f : Dim.Pt d → ℝ}
    (hf : IsDensD d f) :
    powInt d (stepDensD d m f) ≤ powInt d f + (2 * tvDensD d f (stepDensD d m f)) ^ Dim.alpha d := by
  have h := abs_powInt_sub_le hd hf (isDensD_stepDensD (by omega) hm hf)
  have := (abs_le.1 h).1
  linarith

end

end DimDens

end BHHLean
