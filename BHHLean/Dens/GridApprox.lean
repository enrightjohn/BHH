import BHHLean.Dens.Defs
import BHHLean.Dens.StratifyW

/-!
# D-grid: grid averages approximate `f` in `L¹` (D2 doc §2.4) and the `√`-functional is `√TV`-Hölder

* `tendsto_tvDens_stepDens` (D-grid): `TV(f, stepDens m f) → 0`.  Proof: continuous compactly
  supported `g` with `‖f - g‖₁ ≤ ε` (`Integrable.exists_hasCompactSupport_integral_sub_le`; apply it
  to `f` on `S`); averaging is an `L¹` contraction (`‖f_m - g_m‖₁ ≤ ‖f - g‖₁`, cell by cell) and
  `‖g_m - g‖_∞ ≤ ω_g(√2/m)` by uniform continuity; triangle inequality.
* `abs_sqrtInt_sub_le`: `|∫_S √f - ∫_S √g| ≤ √(2 TV(f,g))`, from `|√a - √b| ≤ √|a-b|` and
  `∫_S √h ≤ √(∫_S h)` (`vol S = 1`, Cauchy–Schwarz or Jensen for the probability `vol|_S`).
  Both directions are used: `≤` here for the upper bound (D-up), `≥` for the future lower bound.
-/

open MeasureTheory Filter Topology Set

namespace BHHLean

namespace Dens

noncomputable section

theorem volume_unitSquare_lt_top : volume unitSquare < ⊤ := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- `√f` is integrable on `S` for a density `f` (`√f ≤ 1 + f`). -/
theorem integrableOn_sqrt {f : Pt → ℝ} (hf : IsDens f) :
    IntegrableOn (fun x => Real.sqrt (f x)) unitSquare := by
  have hfin : volume unitSquare < ⊤ := by
    rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have h1 : IntegrableOn (fun x => 1 + f x) unitSquare :=
    (integrableOn_const hfin.ne).add hf.integrableOn
  refine h1.mono' (hf.measurable.sqrt.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h0 := hf.nonneg x
  nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (f x) - 1)]

/-- `|√a - √b| ≤ √|a - b|` for `a, b ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
    intro a b hb hba
    have h1 := Real.sqrt_nonneg b
    have h2 := Real.sqrt_nonneg (a - b)
    have h3 := Real.sq_sqrt hb
    have h4 := Real.sq_sqrt (sub_nonneg.2 hba)
    have : Real.sqrt a ≤ Real.sqrt b + Real.sqrt (a - b) := by
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg h1 h2]
    linarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h))]
    exact key a b hb h
  · rw [abs_sub_comm a b, abs_sub_comm]
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h))]
    exact key b a ha h

/-- Jensen for `√` on `S` (`vol S = 1`), by the AM-GM trick:
`∫_S √h ≤ √(∫_S h)` for `h ≥ 0` integrable on `S`. -/
theorem integral_sqrt_le_sqrt_integral {h : Pt → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (hi : IntegrableOn h unitSquare) :
    ∫ x in unitSquare, Real.sqrt (h x) ≤ Real.sqrt (∫ x in unitSquare, h x) := by
  have hprob : IsProbabilityMeasure (volume.restrict unitSquare) := by
    rw [← unitSquareMeasure_eq_restrict]; infer_instance
  have hI0 : 0 ≤ ∫ x in unitSquare, h x := integral_nonneg h0
  have hsq : Integrable (fun x => Real.sqrt (h x)) (volume.restrict unitSquare) := by
    have h1 : IntegrableOn (fun x => 1 + h x) unitSquare :=
      (integrableOn_const volume_unitSquare_lt_top.ne).add hi
    refine h1.mono' hm.sqrt.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (h0 x), sq_nonneg (Real.sqrt (h x) - 1)]
  have key : ∀ t : ℝ, 0 < t →
      ∫ x in unitSquare, Real.sqrt (h x) ≤ ((∫ x in unitSquare, h x) / t + t) / 2 := by
    intro t ht
    have hI : Integrable (fun x => h x / t) (volume.restrict unitSquare) := hi.div_const t
    have hle : ∫ x in unitSquare, Real.sqrt (h x) ≤ ∫ x in unitSquare, (h x / t + t) / 2 := by
      refine integral_mono hsq ((hI.add (integrable_const t)).div_const 2) ?_
      intro x
      have hk := Real.sq_sqrt (h0 x)
      show Real.sqrt (h x) ≤ (h x / t + t) / 2
      generalize Real.sqrt (h x) = r at hk ⊢
      rw [← hk, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have e : r ^ 2 / t + t - r * 2 = (r - t) ^ 2 / t := by field_simp; ring
      have h2 : 0 ≤ (r - t) ^ 2 / t := by positivity
      linarith
    refine hle.trans (le_of_eq ?_)
    rw [integral_div, integral_add hI (integrable_const t), integral_div]
    simp
  by_cases hpos : 0 < ∫ x in unitSquare, h x
  · have hs := Real.sqrt_pos.2 hpos
    have := key _ hs
    have e : ((∫ x in unitSquare, h x) / Real.sqrt (∫ x in unitSquare, h x) +
        Real.sqrt (∫ x in unitSquare, h x)) / 2 = Real.sqrt (∫ x in unitSquare, h x) := by
      field_simp
      rw [Real.sq_sqrt hI0]; ring
    rwa [e] at this
  · have h0' : (∫ x in unitSquare, h x) = 0 := le_antisymm (not_lt.1 hpos) hI0
    rw [h0', Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (2 * ε) (by linarith)
    rw [h0'] at this
    simp only [zero_div, zero_add] at this
    linarith

/-! ### Helpers for D-grid -/

/-- The half-open unit square `[0,1)²`, the union of the grid cells. -/
def gridU : Set Pt := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

theorem measurableSet_gridU : MeasurableSet gridU :=
  measurableSet_Ico.prod measurableSet_Ico

theorem gridU_subset : gridU ⊆ unitSquare :=
  fun _ hx => ⟨Ico_subset_Icc_self hx.1, Ico_subset_Icc_self hx.2⟩

theorem volume_diff_gridU : volume (unitSquare \ gridU) = 0 := by
  have h1 : volume (({1} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have h2 : volume ((univ : Set ℝ) ×ˢ ({1} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  refine measure_mono_null (t := ({1} ×ˢ univ) ∪ (univ ×ˢ {1})) ?_ (measure_union_null h1 h2)
  intro x ⟨hxS, hxU⟩
  by_contra hcon
  simp only [mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true, true_and, not_or] at hcon
  apply hxU
  exact ⟨⟨hxS.1.1, lt_of_le_of_ne hxS.1.2 hcon.1⟩, ⟨hxS.2.1, lt_of_le_of_ne hxS.2.2 hcon.2⟩⟩

theorem restrict_unitSquare_eq_gridU :
    (volume : Measure Pt).restrict unitSquare = volume.restrict gridU := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨volume_diff_gridU, ?_⟩
  rw [sdiff_eq_empty.2 gridU_subset]; simp

theorem setIntegral_unitSquare_eq_gridU (F : Pt → ℝ) :
    ∫ x in unitSquare, F x = ∫ x in gridU, F x := by
  rw [restrict_unitSquare_eq_gridU]

theorem volume_gridU : volume gridU = 1 := by
  rw [gridU, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem index_unique {m : ℕ} (hm : (0 : ℝ) < m) {k l : ℕ} {a : ℝ}
    (h1 : (k : ℝ) / m ≤ a) (h2 : a < ((k : ℝ) + 1) / m)
    (h3 : (l : ℝ) / m ≤ a) (h4 : a < ((l : ℝ) + 1) / m) : k = l := by
  have e1 : (k : ℝ) < l + 1 := by
    have := lt_of_le_of_lt h1 h4
    rwa [div_lt_div_iff_of_pos_right hm] at this
  have e2 : (l : ℝ) < k + 1 := by
    have := lt_of_le_of_lt h3 h2
    rwa [div_lt_div_iff_of_pos_right hm] at this
  have e1' : k < l + 1 := by exact_mod_cast e1
  have e2' : l < k + 1 := by exact_mod_cast e2
  omega

theorem gridCellSet_disjoint {m : ℕ} (hm : 0 < m) {i j : Fin m × Fin m} (hij : i ≠ j) :
    Disjoint (cellSet m i) (cellSet m j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Set.disjoint_left]
  intro x hxi hxj
  apply hij
  have a1 := index_unique hm' hxi.1.1 hxi.1.2 hxj.1.1 hxj.1.2
  have a2 := index_unique hm' hxi.2.1 hxi.2.2 hxj.2.1 hxj.2.2
  exact Prod.ext (Fin.ext a1) (Fin.ext a2)

theorem iUnion_gridCellSet {m : ℕ} (hm : 0 < m) : (⋃ j, cellSet m j) = gridU := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    have hj1 : ((j.1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.1.2
    have hj2 : ((j.2 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.2.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_trans (by positivity) hj.1.1
    · exact lt_of_lt_of_le hj.1.2 ((div_le_one hm').2 hj1)
    · exact le_trans (by positivity) hj.2.1
    · exact lt_of_lt_of_le hj.2.2 ((div_le_one hm').2 hj2)
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have key : ∀ a : ℝ, 0 ≤ a → a < 1 →
        ∃ k : Fin m, (k : ℝ) / m ≤ a ∧ a < ((k : ℝ) + 1) / m := by
      intro a ha0 ha1
      have hn : 0 ≤ a * m := by positivity
      have hk : ⌊a * m⌋₊ < m := (Nat.floor_lt hn).2 (by nlinarith)
      refine ⟨⟨⌊a * m⌋₊, hk⟩, ?_, ?_⟩
      · simp only
        rw [div_le_iff₀ hm']
        exact Nat.floor_le hn
      · simp only
        rw [lt_div_iff₀ hm']
        exact Nat.lt_floor_add_one _
    obtain ⟨k1, hk1, hk1'⟩ := key _ h1 h2
    obtain ⟨k2, hk2, hk2'⟩ := key _ h3 h4
    exact ⟨(k1, k2), ⟨hk1, hk1'⟩, ⟨hk2, hk2'⟩⟩

theorem cellSet_subset_gridU {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) : cellSet m j ⊆ gridU := by
  rw [← iUnion_gridCellSet hm]; exact subset_iUnion (fun j => cellSet m j) j

theorem volume_real_cellSet {m : ℕ} (hm : 0 < m) (j : Fin m × Fin m) :
    volume.real (cellSet m j) = 1 / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : volume (cellSet m j) = ENNReal.ofReal (1 / (m : ℝ)) * ENNReal.ofReal (1 / (m : ℝ)) := by
    rw [cellSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    have e : ∀ k : ℕ, ((k : ℝ) + 1) / m - (k : ℝ) / m = 1 / m := fun k => by ring
    rw [e, e]
  rw [Measure.real, h, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem stepFun_on_cell {m : ℕ} (hm : 0 < m) (w : Fin m × Fin m → ℝ) {j : Fin m × Fin m}
    {x : Pt} (hx : x ∈ cellSet m j) : stepFun m w x = (m : ℝ) ^ 2 * w j := by
  unfold stepFun
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro i _ hij
    refine Set.indicator_of_notMem ?_ _
    exact fun h => Set.disjoint_left.1 (gridCellSet_disjoint hm hij) h hx
  · intro h; exact absurd (Finset.mem_univ j) h

theorem volume_cellSet_lt_top (m : ℕ) (j : Fin m × Fin m) : volume (cellSet m j) < ⊤ := by
  rw [cellSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem integrable_stepFun {m : ℕ} (w : Fin m × Fin m → ℝ) :
    Integrable (stepFun m w) := by
  unfold stepFun
  refine integrable_finsetSum _ fun j _ => ?_
  rw [integrable_indicator_iff (measurableSet_cellSet m j)]
  exact integrableOn_const (volume_cellSet_lt_top m j).ne

theorem integral_gridU_eq_sum {m : ℕ} (hm : 0 < m) {F : Pt → ℝ} (hF : IntegrableOn F gridU) :
    ∫ x in gridU, F x = ∑ j, ∫ x in cellSet m j, F x := by
  have := integral_biUnion_finset (μ := volume) (f := F) Finset.univ
    (fun j _ => measurableSet_cellSet m j)
    (fun i _ j _ hij => gridCellSet_disjoint hm hij)
    (fun j _ => hF.mono_set (cellSet_subset_gridU hm j))
  rw [← iUnion_gridCellSet hm]
  simpa using this

/-- Term 3: averaging is an `L¹` contraction. -/
theorem integral_abs_stepDens_sub_le {m : ℕ} (hm : 0 < m) {f g : Pt → ℝ}
    (hf : IntegrableOn f gridU) (hg : IntegrableOn g gridU) :
    ∫ x in gridU, |stepDens m g x - stepDens m f x| ≤ ∫ x in gridU, |g x - f x| := by
  have hI : IntegrableOn (fun x => |stepDens m g x - stepDens m f x|) gridU :=
    (((integrable_stepFun _).sub (integrable_stepFun _)).abs).integrableOn
  have hJ : IntegrableOn (fun x => |g x - f x|) gridU := (hg.sub hf).abs
  rw [integral_gridU_eq_sum hm hI, integral_gridU_eq_sum hm hJ]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcf : IntegrableOn f (cellSet m j) := hf.mono_set (cellSet_subset_gridU hm j)
  have hcg : IntegrableOn g (cellSet m j) := hg.mono_set (cellSet_subset_gridU hm j)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∫ x in cellSet m j, |stepDens m g x - stepDens m f x| =
      |cellWeight m g j - cellWeight m f j| := by
    have : ∫ x in cellSet m j, |stepDens m g x - stepDens m f x| =
        ∫ x in cellSet m j, (m : ℝ) ^ 2 * |cellWeight m g j - cellWeight m f j| := by
      refine setIntegral_congr_fun (measurableSet_cellSet m j) fun x hx => ?_
      show |stepFun m (cellWeight m g) x - stepFun m (cellWeight m f) x| = _
      rw [stepFun_on_cell hm _ hx, stepFun_on_cell hm _ hx, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity)]
    rw [this, setIntegral_const, smul_eq_mul, volume_real_cellSet hm]
    field_simp
  rw [e]
  unfold cellWeight
  rw [← integral_sub hcg hcf]
  exact abs_integral_le_integral_abs

/-- Term 2 (pointwise): if `g` oscillates by at most `ε` on each cell, the grid average is
within `ε` of `g` on `[0,1)²`. -/
theorem abs_sub_stepDens_le {m : ℕ} (hm : 0 < m) {g : Pt → ℝ} (hg : Integrable g) {ε : ℝ}
    (hε : ∀ j, ∀ x ∈ cellSet m j, ∀ y ∈ cellSet m j, |g y - g x| ≤ ε) {x : Pt}
    (hx : x ∈ gridU) : |g x - stepDens m g x| ≤ ε := by
  have hx' : x ∈ ⋃ j, cellSet m j := by rw [iUnion_gridCellSet hm]; exact hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcg : IntegrableOn g (cellSet m j) := hg.integrableOn
  have hfin : volume (cellSet m j) ≠ ⊤ := (volume_cellSet_lt_top m j).ne
  have h1 : cellWeight m g j - volume.real (cellSet m j) * g x =
      ∫ y in cellSet m j, (g y - g x) := by
    rw [integral_sub hcg (integrableOn_const hfin), setIntegral_const, smul_eq_mul]; rfl
  have h2 : ‖∫ y in cellSet m j, (g y - g x)‖ ≤ ε * volume.real (cellSet m j) :=
    norm_setIntegral_le_of_norm_le_const (volume_cellSet_lt_top m j)
      (fun y hy => by simpa [Real.norm_eq_abs] using hε j x hj y hy)
  rw [← h1, Real.norm_eq_abs, volume_real_cellSet hm] at h2
  have h3 : g x - stepDens m g x = -((m : ℝ) ^ 2) * (cellWeight m g j - 1 / (m : ℝ) ^ 2 * g x) := by
    show g x - stepFun m (cellWeight m g) x = _
    rw [stepFun_on_cell hm _ hj]
    field_simp
    ring
  rw [h3, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc (m : ℝ) ^ 2 * |cellWeight m g j - 1 / (m : ℝ) ^ 2 * g x|
      ≤ (m : ℝ) ^ 2 * (ε * (1 / (m : ℝ) ^ 2)) := by gcongr
    _ = ε := by field_simp

/-- Points of one cell are `1/m`-close. -/
theorem dist_lt_of_mem_cellSet {m : ℕ} (hm : 0 < m) {j : Fin m × Fin m} {x y : Pt}
    (hx : x ∈ cellSet m j) (hy : y ∈ cellSet m j) : dist x y < 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ k : ℕ, ((k : ℝ) + 1) / m = (k : ℝ) / m + 1 / m := fun k => by ring
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_lt_iff, abs_sub_lt_iff]
  have a1 := hx.1.1; have a2 := hx.1.2; have a3 := hy.1.1; have a4 := hy.1.2
  have b1 := hx.2.1; have b2 := hx.2.2; have b3 := hy.2.1; have b4 := hy.2.2
  rw [e] at a2 a4 b2 b4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem integral_abs_sub_stepDens_le {m : ℕ} (hm : 0 < m) {g : Pt → ℝ} (hg : Integrable g) {ε : ℝ}
    (_hε0 : 0 ≤ ε) (hε : ∀ j, ∀ x ∈ cellSet m j, ∀ y ∈ cellSet m j, |g y - g x| ≤ ε) :
    ∫ x in gridU, |g x - stepDens m g x| ≤ ε := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := gridU) (C := ε)
    (f := fun x => |g x - stepDens m g x|) (by rw [volume_gridU]; exact ENNReal.one_lt_top)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_sub_stepDens_le hm hg hε hx)
  rw [Real.norm_eq_abs, Measure.real, volume_gridU] at h
  simp only [ENNReal.toReal_one, mul_one] at h
  exact (le_abs_self _).trans h

/-- **D-grid.** `IsDens f ⟹ TV(f, f_m) → 0` as `m → ∞`. -/
theorem tendsto_tvDens_stepDens {f : Pt → ℝ} (hf : IsDens f) :
    Tendsto (fun m : ℕ => tvDens f (stepDens m f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfI : Integrable (unitSquare.indicator f) :=
    (integrable_indicator_iff measurableSet_unitSquare).2 hf.integrableOn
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
  have hosc : ∀ j, ∀ x ∈ cellSet m j, ∀ y ∈ cellSet m j, |g y - g x| ≤ ε / 2 := by
    intro j x hx y hy
    have := hδ' (a := y) (b := x) (lt_trans (dist_lt_of_mem_cellSet hm hy hx) hsmall)
    rw [Real.dist_eq] at this
    exact this.le
  have hfU : IntegrableOn f gridU := hf.integrableOn.mono_set gridU_subset
  have hgU : IntegrableOn g gridU := hgi.integrableOn
  have hsf : IntegrableOn (stepDens m f) gridU := (integrable_stepFun _).integrableOn
  have hsg : IntegrableOn (stepDens m g) gridU := (integrable_stepFun _).integrableOn
  -- term 1
  have t1 : ∫ x in gridU, |f x - g x| ≤ ε / 2 := by
    have e : ∫ x in gridU, |f x - g x| = ∫ x in gridU, ‖unitSquare.indicator f x - g x‖ := by
      refine setIntegral_congr_fun measurableSet_gridU fun x hx => ?_
      simp only [Real.norm_eq_abs]
      rw [Set.indicator_of_mem (gridU_subset hx)]
    rw [e]
    exact (setIntegral_le_integral (hfI.sub hgi).norm
      (Filter.Eventually.of_forall fun x => norm_nonneg _)).trans hfg
  have t2 := integral_abs_sub_stepDens_le hm hgi (by linarith : 0 ≤ ε / 2) hosc
  have t3 := integral_abs_stepDens_sub_le hm hfU hgU
  have hI1 : IntegrableOn (fun x => |f x - g x|) gridU := (hfU.sub hgU).abs
  have hI2 : IntegrableOn (fun x => |g x - stepDens m g x|) gridU := (hgU.sub hsg).abs
  have hI3 : IntegrableOn (fun x => |stepDens m g x - stepDens m f x|) gridU := (hsg.sub hsf).abs
  have hmain : ∫ x in gridU, |f x - stepDens m f x| ≤
      (∫ x in gridU, |f x - g x|) + (∫ x in gridU, |g x - stepDens m g x|) +
        ∫ x in gridU, |stepDens m g x - stepDens m f x| := by
    have hpt : ∀ x, |f x - stepDens m f x| ≤ |f x - g x| + |g x - stepDens m g x| +
        |stepDens m g x - stepDens m f x| := fun x => by
      linarith [abs_sub_le (f x) (g x) (stepDens m f x),
        abs_sub_le (g x) (stepDens m g x) (stepDens m f x)]
    refine (integral_mono (g := fun x => |f x - g x| + |g x - stepDens m g x| +
      |stepDens m g x - stepDens m f x|) (hfU.sub hsf).abs ((hI1.add hI2).add hI3) hpt).trans ?_
    refine le_of_eq ?_
    have e1 := integral_add (μ := volume.restrict gridU) hI1 hI2
    have e2 := integral_add (μ := volume.restrict gridU) (hI1.add hI2) hI3
    simp only [Pi.add_apply] at e1 e2
    rw [e2, e1]
  have hnn := tvDens_nonneg f (stepDens m f)
  have hTV : tvDens f (stepDens m f) = (1 / 2) * ∫ x in gridU, |f x - stepDens m f x| := by
    unfold tvDens; rw [setIntegral_unitSquare_eq_gridU]
  have habs3 : ∫ x in gridU, |stepDens m g x - stepDens m f x| ≤ ε / 2 := by
    refine t3.trans ?_
    have e : ∫ x in gridU, |g x - f x| = ∫ x in gridU, |f x - g x| :=
      setIntegral_congr_fun measurableSet_gridU fun x _ => abs_sub_comm _ _
    rw [e]; exact t1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hTV]
  linarith

/-- **`√`-functional is Hölder in TV.**  `|∫_S √f - ∫_S √g| ≤ √(2 TV(f,g))`. -/
theorem abs_sqrtInt_sub_le {f g : Pt → ℝ} (hf : IsDens f) (hg : IsDens g) :
    |sqrtInt f - sqrtInt g| ≤ Real.sqrt (2 * tvDens f g) := by
  have hif := integrableOn_sqrt hf
  have hig := integrableOn_sqrt hg
  have hd : IntegrableOn (fun x => |f x - g x|) unitSquare :=
    (hf.integrableOn.sub hg.integrableOn).abs
  have hmeas : Measurable (fun x => |f x - g x|) := (hf.measurable.sub hg.measurable).abs
  have hJ := integral_sqrt_le_sqrt_integral hmeas (fun x => abs_nonneg _) hd
  have hsq : IntegrableOn (fun x => Real.sqrt |f x - g x|) unitSquare := by
    have h1 : IntegrableOn (fun x => 1 + |f x - g x|) unitSquare :=
      (integrableOn_const volume_unitSquare_lt_top.ne).add hd
    refine h1.mono' hmeas.sqrt.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (abs_nonneg (f x - g x)), sq_nonneg (Real.sqrt |f x - g x| - 1)]
  have e : 2 * tvDens f g = ∫ x in unitSquare, |f x - g x| := by
    unfold tvDens; ring
  rw [e]
  unfold sqrtInt
  rw [← integral_sub hif hig]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hif.sub hig).abs hsq ?_).trans hJ)
  intro x
  exact abs_sqrt_sub_sqrt_le (hf.nonneg x) (hg.nonneg x)

/-- Upper form used in D-up: `S_m = ∫_S √(f_m) ≤ ∫_S √f + √(2 TV(f, f_m))`. -/
theorem sqrtInt_stepDens_le {m : ℕ} (hm : 0 < m) {f : Pt → ℝ} (hf : IsDens f) :
    sqrtInt (stepDens m f) ≤ sqrtInt f + Real.sqrt (2 * tvDens f (stepDens m f)) := by
  have h := abs_sqrtInt_sub_le hf (isDens_stepDens hm hf)
  have := (abs_le.1 h).1
  linarith

end

end Dens

end BHHLean
