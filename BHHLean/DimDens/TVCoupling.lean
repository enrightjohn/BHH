import BHHLean.DimDens.Defs
import BHHLean.DimDens.TVPath
import BHHLean.DimDens.Coupling

/-!
# D-TV_d: `|a_μ(n) - a_ν(n)| ≤ c_S (n TV)^α + 2√d` (X1 §2.2)

Fork of `Dens.TVCoupling`.  `lawTourD_le_of_coupling`: for ANY probability laws `μ, ν` carried by the
cube and any coupling `κ` with `κ(x ≠ y) ≤ s`: `a_μ(n) ≤ a_ν(n) + c_S (n s)^α + 2√d`.
Proof: iid `(Xᵢ, Yᵢ) ∼ κ`, `D = #{i | Xᵢ ≠ Yᵢ}`, pathwise `TVPath`, `E D ≤ n s`, and the
linear AM-GM `D^α t^(1-α) ≤ α D + (1-α) t`, `t = n s` (no Jensen; case `n s = 0`: `D^α ≤ D`, `D ∈ ℕ`),
so `E D^α ≤ (n s)^α`.  `lawTourD_le_add_tvDensD`, `abs_lawTourD_sub_le`: glue with `Coupling`.
-/

open MeasureTheory

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- **D-TV (coupling form).** -/
theorem lawTourD_le_of_coupling (hd : 2 ≤ d) (μ ν : Measure (Dim.Pt d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Dim.unitCube d)ᶜ = 0) (hν : ν (Dim.unitCube d)ᶜ = 0)
    (κ : Measure ((Dim.Pt d) × (Dim.Pt d))) [IsProbabilityMeasure κ]
    (h1 : κ.map Prod.fst = μ) (h2 : κ.map Prod.snd = ν)
    {s : ℝ} (hs : 0 ≤ s) (hκ : κ {p | p.1 ≠ p.2} ≤ ENNReal.ofReal s) (n : ℕ) :
    lawTourD μ n ≤ lawTourD ν n + Dim.stripConst d * ((n : ℝ) * s) ^ Dim.alpha d + 2 * Real.sqrt d := by
  classical
  set P : Measure (Fin n → (Dim.Pt d) × (Dim.Pt d)) := Measure.pi fun _ => κ with hP
  have hXm : Measurable (fun (w : Fin n → (Dim.Pt d) × (Dim.Pt d)) i => (w i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hYm : Measurable (fun (w : Fin n → (Dim.Pt d) × (Dim.Pt d)) i => (w i).2) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hmapX : P.map (fun (w : Fin n → (Dim.Pt d) × (Dim.Pt d)) i => (w i).1) = Measure.pi fun _ : Fin n => μ := by
    have := Measure.pi_map_pi (μ := fun _ : Fin n => κ) (f := fun _ => Prod.fst)
      (fun _ => measurable_fst.aemeasurable)
    rw [← h1]; exact this
  have hmapY : P.map (fun (w : Fin n → (Dim.Pt d) × (Dim.Pt d)) i => (w i).2) = Measure.pi fun _ : Fin n => ν := by
    have := Measure.pi_map_pi (μ := fun _ : Fin n => κ) (f := fun _ => Prod.snd)
      (fun _ => measurable_snd.aemeasurable)
    rw [← h2]; exact this
  have hLX : lawTourD μ n = ∫ w, Dim.euclidTourLength (fun i => (w i).1) ∂P := by
    unfold lawTourD; rw [← hmapX, integral_map hXm.aemeasurable
      (Dim.measurable_euclidTourLength n).aestronglyMeasurable]
  have hLY : lawTourD ν n = ∫ w, Dim.euclidTourLength (fun i => (w i).2) ∂P := by
    unfold lawTourD; rw [← hmapY, integral_map hYm.aemeasurable
      (Dim.measurable_euclidTourLength n).aestronglyMeasurable]
  have iLX : Integrable (fun w => Dim.euclidTourLength (fun i => (w i).1)) P := by
    have := integrable_euclidTourLength_gen μ hμ n
    rw [← hmapX] at this
    exact (integrable_map_measure (Dim.measurable_euclidTourLength n).aestronglyMeasurable
      hXm.aemeasurable).1 this
  have iLY : Integrable (fun w => Dim.euclidTourLength (fun i => (w i).2)) P := by
    have := integrable_euclidTourLength_gen ν hν n
    rw [← hmapY] at this
    exact (integrable_map_measure (Dim.measurable_euclidTourLength n).aestronglyMeasurable
      hYm.aemeasurable).1 this
  have aeX : ∀ᵐ w ∂P, ∀ i, (w i).1 ∈ (Dim.unitCube d) := by
    have := ae_mem_unitCube_pi_gen μ hμ n
    rw [← hmapX] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have aeY : ∀ᵐ w ∂P, ∀ i, (w i).2 ∈ (Dim.unitCube d) := by
    have := ae_mem_unitCube_pi_gen ν hν n
    rw [← hmapY] at this
    exact ae_of_ae_map hYm.aemeasurable this
  -- the number of disagreements
  have hAm : MeasurableSet {p : (Dim.Pt d) × (Dim.Pt d) | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  let Dr : (Fin n → (Dim.Pt d) × (Dim.Pt d)) → ℝ := fun w =>
    ∑ i, Set.indicator {w : Fin n → (Dim.Pt d) × (Dim.Pt d) | (w i).1 ≠ (w i).2} (fun _ => (1:ℝ)) w
  have hSm : ∀ i : Fin n, MeasurableSet {w : Fin n → (Dim.Pt d) × (Dim.Pt d) | (w i).1 ≠ (w i).2} :=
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
  have hα0 : 0 < Dim.alpha d := Dim.alpha_pos hd
  have hα1 : Dim.alpha d < 1 := Dim.alpha_lt_one (by omega)
  have iSD : Integrable (fun w => Dr w ^ Dim.alpha d) P := by
    refine Integrable.of_bound (hDm.pow_const _).aestronglyMeasurable ((n : ℝ) ^ Dim.alpha d)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hDnn w) _)]
    exact Real.rpow_le_rpow (hDnn w) (hDle w) hα0.le
  have hED : ∫ w, Dr w ∂P ≤ n * s := by
    have : ∫ w, Dr w ∂P = ∑ i : Fin n, (κ {p : (Dim.Pt d) × (Dim.Pt d) | p.1 ≠ p.2}).toReal := by
      simp only [Dr]
      rw [integral_finsetSum _ (fun i _ => (integrable_const (1:ℝ)).indicator (hSm i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun _ : Fin n → (Dim.Pt d) × (Dim.Pt d) => (1:ℝ)) = 1 from rfl, integral_indicator_one (hSm i)]
      have hpres := measurePreserving_eval (fun _ : Fin n => κ) i
      have := hpres.measure_preimage hAm.nullMeasurableSet
      simp only [Measure.real]
      congr 1
    rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact ENNReal.toReal_le_of_le_ofReal hs hκ
  have hsq : ∫ w, Dr w ^ Dim.alpha d ∂P ≤ ((n : ℝ) * s) ^ Dim.alpha d := by
    have hns : 0 ≤ (n : ℝ) * s := by positivity
    rcases hns.eq_or_lt with h0 | hpos
    · have hle : ∀ w, Dr w ^ Dim.alpha d ≤ Dr w := by
        intro w
        rw [hDcard w]
        generalize Fintype.card {i // (fun i => (w i).1) i ≠ (fun i => (w i).2) i} = m
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [Real.zero_rpow hα0.ne']
        · have : (1:ℝ) ≤ m := by exact_mod_cast hm
          calc (m : ℝ) ^ Dim.alpha d ≤ (m : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le this hα1.le
            _ = m := Real.rpow_one _
      have := integral_mono iSD iD hle
      rw [← h0, Real.zero_rpow hα0.ne']; linarith
    · set t := (n : ℝ) * s with ht
      have hc : 0 < t ^ (1 - Dim.alpha d) := Real.rpow_pos_of_pos hpos _
      have hpt : ∀ w, Dr w ^ Dim.alpha d * t ^ (1 - Dim.alpha d) ≤ Dim.alpha d * Dr w + (1 - Dim.alpha d) * t := by
        intro w
        exact Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith) (hDnn w) hpos.le
          (by ring)
      have iR : Integrable (fun w => Dim.alpha d * Dr w + (1 - Dim.alpha d) * t) P :=
        (iD.const_mul _).add (integrable_const _)
      have h1 := integral_mono (iSD.mul_const (t ^ (1 - Dim.alpha d))) iR hpt
      rw [integral_mul_const, integral_add (iD.const_mul _) (integrable_const _),
        integral_const_mul] at h1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      have h2 : Dim.alpha d * ∫ w, Dr w ∂P ≤ Dim.alpha d * t :=
        mul_le_mul_of_nonneg_left hED hα0.le
      have h3 : (∫ w, Dr w ^ Dim.alpha d ∂P) * t ^ (1 - Dim.alpha d) ≤ t := by nlinarith
      have h4 : t ^ Dim.alpha d = t / t ^ (1 - Dim.alpha d) := by
        have := Real.rpow_sub hpos 1 (1 - Dim.alpha d)
        rw [Real.rpow_one] at this
        rw [← this]; congr 1; ring
      rw [h4, le_div_iff₀ hc]; exact h3
  have hmain : ∀ᵐ w ∂P, Dim.euclidTourLength (fun i => (w i).1) ≤
      Dim.euclidTourLength (fun i => (w i).2) + Dim.stripConst d * Dr w ^ Dim.alpha d +
        2 * Real.sqrt d := by
    filter_upwards [aeX, aeY] with w hx hy
    rw [hDcard w]
    exact euclidTourLength_le_add_pow_card_ne hd _ _ hx hy
  have hi : Integrable (fun w => Dim.euclidTourLength (fun i => (w i).2) +
      Dim.stripConst d * Dr w ^ Dim.alpha d + 2 * Real.sqrt d) P :=
    (iLY.add (iSD.const_mul _)).add (integrable_const _)
  have := integral_mono_ae iLX hi hmain
  rw [hLX, hLY]
  refine this.trans ?_
  have e : ∫ w, (Dim.euclidTourLength (fun i => (w i).2) + Dim.stripConst d * Dr w ^ Dim.alpha d +
      2 * Real.sqrt d) ∂P =
      (∫ w, Dim.euclidTourLength (fun i => (w i).2) ∂P) +
        Dim.stripConst d * ∫ w, Dr w ^ Dim.alpha d ∂P + 2 * Real.sqrt d := by
    have h1 := integral_add (iLY.add (iSD.const_mul (Dim.stripConst d)))
      (integrable_const (2 * Real.sqrt d)) (μ := P)
    have h2 := integral_add iLY (iSD.const_mul (Dim.stripConst d)) (μ := P)
    have h3 := integral_const_mul (Dim.stripConst d) (fun w => Dr w ^ Dim.alpha d) (μ := P)
    simp only [Pi.add_apply] at h1 h2
    simp at h1
    rw [h1, h2, h3]
  rw [e]
  have := mul_le_mul_of_nonneg_left hsq (Dim.stripConst_pos d).le
  linarith

/-- One-sided D-TV for densities. -/
theorem lawTourD_le_add_tvDensD (hd : 2 ≤ d) {f g : (Dim.Pt d) → ℝ} (hf : IsDensD d f) (hg : IsDensD d g) (n : ℕ) :
    lawTourD (densD d f) n ≤ lawTourD (densD d g) n +
      Dim.stripConst d * ((n : ℝ) * tvDensD d f g) ^ Dim.alpha d + 2 * Real.sqrt d := by
  have := hf.isProbabilityMeasure
  have := hg.isProbabilityMeasure
  obtain ⟨κ, hκp, h1, h2, hκ⟩ := exists_maximal_coupling hf hg
  exact lawTourD_le_of_coupling hd (densD d f) (densD d g) (densD_compl f) (densD_compl g) κ h1 h2
    (tvDensD_nonneg f g) hκ n

/-- **D-TV.** `IsDensD d f, g`: `|a_f(n) - a_g(n)| ≤ 4 √(n TV(f,g)) + 7`. -/
theorem abs_lawTourD_sub_le (hd : 2 ≤ d) {f g : (Dim.Pt d) → ℝ} (hf : IsDensD d f) (hg : IsDensD d g) (n : ℕ) :
    |lawTourD (densD d f) n - lawTourD (densD d g) n| ≤
      Dim.stripConst d * ((n : ℝ) * tvDensD d f g) ^ Dim.alpha d + 2 * Real.sqrt d := by
  rw [abs_le]
  have h1 := lawTourD_le_add_tvDensD hd hf hg n
  have h2 := lawTourD_le_add_tvDensD hd hg hf n
  rw [tvDensD_comm g f] at h2
  constructor <;> linarith

end

end DimDens

end BHHLean
