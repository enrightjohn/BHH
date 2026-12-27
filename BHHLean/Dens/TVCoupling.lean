import BHHLean.Dens.Defs
import BHHLean.Dens.TVPath
import BHHLean.Dens.Coupling

/-!
# D-TV: `|a_μ(n) - a_ν(n)| ≤ 4 √(n TV) + 7` (D2 doc §1 D-TV, §2.2)

* `lawTour_le_of_coupling`: for ANY probability laws `μ, ν` carried by `S` and any coupling `κ` with
  `κ(x ≠ y) ≤ s`: `a_μ(n) ≤ a_ν(n) + 4 √(n s) + 7`.  Proof: iid `(Xᵢ, Yᵢ) ∼ κ` (`Measure.pi κ`,
  marginals by `Measure.pi_map_pi`), `D = #{i | Xᵢ ≠ Yᵢ}`, pathwise `TVPath`, `E D ≤ n s`
  (linearity of expectation over `Fin n`) and the AM-GM trick `√D ≤ (D/t + t)/2`, `t = √(n s)`,
  so `E √D ≤ √(n s)` without Jensen (case `n s = 0`: `D = 0` a.s.).
  Needs integrability of `L` and of `D ↦ √D` (bounded by `√n`) and measurability of `D`.
* `lawTour_le_add_tvDens`, `abs_lawTour_sub_le`: glue with the maximal coupling (proved).
-/

open MeasureTheory

namespace BHHLean

namespace Dens

noncomputable section

/-- **D-TV (coupling form).** -/
theorem lawTour_le_of_coupling (μ ν : Measure Pt) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ unitSquareᶜ = 0) (hν : ν unitSquareᶜ = 0)
    (κ : Measure (Pt × Pt)) [IsProbabilityMeasure κ]
    (h1 : κ.map Prod.fst = μ) (h2 : κ.map Prod.snd = ν)
    {s : ℝ} (hs : 0 ≤ s) (hκ : κ {p | p.1 ≠ p.2} ≤ ENNReal.ofReal s) (n : ℕ) :
    lawTour μ n ≤ lawTour ν n + 4 * Real.sqrt (n * s) + 7 := by
  classical
  set P : Measure (Fin n → Pt × Pt) := Measure.pi fun _ => κ with hP
  have hXm : Measurable (fun (w : Fin n → Pt × Pt) i => (w i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hYm : Measurable (fun (w : Fin n → Pt × Pt) i => (w i).2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hmapX : P.map (fun (w : Fin n → Pt × Pt) i => (w i).1) = Measure.pi fun _ : Fin n => μ := by
    have := Measure.pi_map_pi (μ := fun _ : Fin n => κ) (f := fun _ => Prod.fst)
      (fun _ => measurable_fst.aemeasurable)
    rw [← h1]; exact this
  have hmapY : P.map (fun (w : Fin n → Pt × Pt) i => (w i).2) = Measure.pi fun _ : Fin n => ν := by
    have := Measure.pi_map_pi (μ := fun _ : Fin n => κ) (f := fun _ => Prod.snd)
      (fun _ => measurable_snd.aemeasurable)
    rw [← h2]; exact this
  have hLX : lawTour μ n = ∫ w, euclidTourLength (fun i => (w i).1) ∂P := by
    unfold lawTour; rw [← hmapX, integral_map hXm.aemeasurable
      (measurable_euclidTourLength n).aestronglyMeasurable]
  have hLY : lawTour ν n = ∫ w, euclidTourLength (fun i => (w i).2) ∂P := by
    unfold lawTour; rw [← hmapY, integral_map hYm.aemeasurable
      (measurable_euclidTourLength n).aestronglyMeasurable]
  have iLX : Integrable (fun w => euclidTourLength (fun i => (w i).1)) P := by
    have := integrable_euclidTourLength_gen μ hμ n
    rw [← hmapX] at this
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hXm.aemeasurable).1 this
  have iLY : Integrable (fun w => euclidTourLength (fun i => (w i).2)) P := by
    have := integrable_euclidTourLength_gen ν hν n
    rw [← hmapY] at this
    exact (integrable_map_measure (measurable_euclidTourLength n).aestronglyMeasurable
      hYm.aemeasurable).1 this
  have aeX : ∀ᵐ w ∂P, ∀ i, (w i).1 ∈ unitSquare := by
    have := ae_mem_unitSquare_pi_gen μ hμ n
    rw [← hmapX] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have aeY : ∀ᵐ w ∂P, ∀ i, (w i).2 ∈ unitSquare := by
    have := ae_mem_unitSquare_pi_gen ν hν n
    rw [← hmapY] at this
    exact ae_of_ae_map hYm.aemeasurable this
  -- the number of disagreements
  have hAm : MeasurableSet {p : Pt × Pt | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  let Dr : (Fin n → Pt × Pt) → ℝ := fun w =>
    ∑ i, Set.indicator {w : Fin n → Pt × Pt | (w i).1 ≠ (w i).2} (fun _ => (1:ℝ)) w
  have hSm : ∀ i : Fin n, MeasurableSet {w : Fin n → Pt × Pt | (w i).1 ≠ (w i).2} :=
    fun i => hAm.preimage (measurable_pi_apply i)
  have hDm : Measurable Dr :=
    Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hSm i))
  have hDcard : ∀ w, Dr w =
      (Fintype.card {i // (fun i => (w i).1) i ≠ (fun i => (w i).2) i} : ℝ) := by
    intro w
    simp [Dr, Set.indicator, Fintype.card_subtype, Finset.card_filter]
  have hDnn : ∀ w, 0 ≤ Dr w := fun w => Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hDle : ∀ w, Dr w ≤ n := by
    intro w
    calc Dr w ≤ ∑ _i : Fin n, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = n := by simp
  have iD : Integrable Dr P :=
    Integrable.of_bound hDm.aestronglyMeasurable n (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hDnn w)]; exact hDle w)
  have iSD : Integrable (fun w => Real.sqrt (Dr w)) P := by
    refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp hDm).aestronglyMeasurable (Real.sqrt n)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hDle w)
  have hED : ∫ w, Dr w ∂P ≤ n * s := by
    have : ∫ w, Dr w ∂P = ∑ i : Fin n, (κ {p : Pt × Pt | p.1 ≠ p.2}).toReal := by
      simp only [Dr]
      rw [integral_finsetSum _ (fun i _ => (integrable_const (1:ℝ)).indicator (hSm i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun _ : Fin n → Pt × Pt => (1:ℝ)) = 1 from rfl, integral_indicator_one (hSm i)]
      have hpres := measurePreserving_eval (fun _ : Fin n => κ) i
      have := hpres.measure_preimage hAm.nullMeasurableSet
      simp only [Measure.real]
      congr 1
    rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact ENNReal.toReal_le_of_le_ofReal hs hκ
  have hsq : ∫ w, Real.sqrt (Dr w) ∂P ≤ Real.sqrt (n * s) := by
    rcases (Real.sqrt_nonneg (n * s)).eq_or_lt with h0 | hpos
    · have h0' : (n:ℝ) * s ≤ 0 := by
        have := Real.sqrt_eq_zero'.1 h0.symm
        exact this
      have hle : ∀ w, Real.sqrt (Dr w) ≤ Dr w := by
        intro w
        rw [hDcard w]
        generalize Fintype.card {i // (fun i => (w i).1) i ≠ (fun i => (w i).2) i} = m
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · have : (1:ℝ) ≤ m := by exact_mod_cast hm
          calc Real.sqrt m ≤ Real.sqrt m * Real.sqrt m := by
                nlinarith [Real.sqrt_nonneg (m:ℝ), Real.one_le_sqrt.2 this]
            _ = m := Real.mul_self_sqrt (by positivity)
      have := integral_mono iSD iD hle
      rw [← h0]; linarith
    · set t := Real.sqrt (n * s) with ht
      have htt : t * t = n * s := Real.mul_self_sqrt (by positivity)
      have hpt : ∀ w, Real.sqrt (Dr w) ≤ (Dr w / t + t) / 2 := by
        intro w
        have h := Real.sq_sqrt (hDnn w)
        rw [div_add' _ _ _ hpos.ne', div_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt (Dr w) - t)]
      have iR : Integrable (fun w => (Dr w / t + t) / 2) P :=
        ((iD.div_const t).add (integrable_const t)).div_const 2
      have := integral_mono iSD iR hpt
      refine this.trans ?_
      rw [integral_div, integral_add (iD.div_const t) (integrable_const t), integral_div]
      have h3 : (∫ w, Dr w ∂P) / t ≤ t := by
        rw [div_le_iff₀ hpos]; nlinarith
      simp
      linarith
  have hmain : ∀ᵐ w ∂P, euclidTourLength (fun i => (w i).1) ≤
      euclidTourLength (fun i => (w i).2) + 4 * Real.sqrt (Dr w) + 7 := by
    filter_upwards [aeX, aeY] with w hx hy
    rw [hDcard w]
    exact euclidTourLength_le_add_sqrt_card_ne _ _ hx hy
  have hi : Integrable (fun w => euclidTourLength (fun i => (w i).2) + 4 * Real.sqrt (Dr w) + 7) P :=
    (iLY.add (iSD.const_mul 4)).add (integrable_const 7)
  have := integral_mono_ae iLX hi hmain
  rw [hLX, hLY]
  refine this.trans ?_
  have e : ∫ w, (euclidTourLength (fun i => (w i).2) + 4 * Real.sqrt (Dr w) + 7) ∂P =
      (∫ w, euclidTourLength (fun i => (w i).2) ∂P) + 4 * ∫ w, Real.sqrt (Dr w) ∂P + 7 := by
    have h1 := integral_add (iLY.add (iSD.const_mul 4)) (integrable_const (7:ℝ)) (μ := P)
    have h2 := integral_add iLY (iSD.const_mul 4) (μ := P)
    have h3 := integral_const_mul 4 (fun w => Real.sqrt (Dr w)) (μ := P)
    simp only [Pi.add_apply] at h1 h2
    simp at h1
    rw [h1, h2, h3]
  rw [e]
  linarith

/-- One-sided D-TV for densities. -/
theorem lawTour_le_add_tvDens {f g : Pt → ℝ} (hf : IsDens f) (hg : IsDens g) (n : ℕ) :
    lawTour (dens f) n ≤ lawTour (dens g) n + 4 * Real.sqrt (n * tvDens f g) + 7 := by
  have := hf.isProbabilityMeasure
  have := hg.isProbabilityMeasure
  obtain ⟨κ, hκp, h1, h2, hκ⟩ := exists_maximal_coupling hf hg
  exact lawTour_le_of_coupling (dens f) (dens g) (dens_compl f) (dens_compl g) κ h1 h2
    (tvDens_nonneg f g) hκ n

/-- **D-TV.** `IsDens f, g`: `|a_f(n) - a_g(n)| ≤ 4 √(n TV(f,g)) + 7`. -/
theorem abs_lawTour_sub_le {f g : Pt → ℝ} (hf : IsDens f) (hg : IsDens g) (n : ℕ) :
    |lawTour (dens f) n - lawTour (dens g) n| ≤ 4 * Real.sqrt (n * tvDens f g) + 7 := by
  rw [abs_le]
  have h1 := lawTour_le_add_tvDens hf hg n
  have h2 := lawTour_le_add_tvDens hg hf n
  rw [tvDens_comm g f] at h2
  constructor <;> linarith

end

end Dens

end BHHLean
