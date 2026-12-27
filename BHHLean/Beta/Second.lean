import BHHLean.Beta.Lower
import BHHLean.ClarkEvans.Expect

/-!
# Beta bounds, item 4: `β ≥ 5/8` from `L ≥ (1/2) ∑ (d₁ + d₂)` and Clark-Evans for `d₂`

* Part A (deterministic): for `n ≥ 3`, `N + N₂ ≤ 2 L`, where `N₂ = ∑ᵢ d₂(xᵢ; x_{-i})` (`nn2Sum`), `d₂`
  the second smallest distance with multiplicity (`nn2To`).  Each vertex has two tour edges to two
  distinct other indices; the shorter is `≥ d₁`, the longer `≥ d₂`; and `2 L = ∑ᵢ (e_in + e_out)`.
* Part B (probabilistic): `E N₂_n/√n → 3/4`, i.e. the second-neighbour Clark-Evans limit
  `∫₀^∞ e^{-π s²}(1 + π s²) ds = 1/2 + 1/4`.  Same route as `ClarkEvans/ExpectTail` and `Expect`.
* Glue: `β ≥ (1/2)(1/2 + 3/4) = 5/8`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Beta

noncomputable section

/-- `N₂(x) = ∑ᵢ d₂(xᵢ; x_{-i})`, `x_{-i} = x ∘ i.succAbove`; `0` for `n = 0`.  (Defined by cases on
`n` so that it is definitionally the `Fin (m+1)` form used by exchangeability; `n ≤ 2` gives the
junk values of `nn2To`, which are never used: all uses have `n ≥ 3`.) -/
def nn2Sum : {n : ℕ} → (Fin n → Pt) → ℝ
  | 0, _ => 0
  | _ + 1, x => ∑ i, nn2To (x i) (x ∘ i.succAbove)

theorem nn2Sum_succ {m : ℕ} (x : Fin (m + 1) → Pt) :
    nn2Sum x = ∑ i, nn2To (x i) (x ∘ i.succAbove) := rfl

/-! ## Part A: the deterministic inequality `N + N₂ ≤ 2 L` -/

/-- Second smallest distance is at most the larger of any two distinct distances. -/
theorem nn2To_le_max {k : ℕ} (z : Pt) (y : Fin k → Pt) {a b : Fin k} (hab : a ≠ b) :
    nn2To z y ≤ max (euclidDist z (y a)) (euclidDist z (y b)) := by
  haveI : Nonempty (Fin k) := ⟨a⟩
  refine ciSup_le fun i => ?_
  have hbdd : ∀ i : Fin k, BddBelow (Set.range fun c : {c : Fin k // c ≠ i} => euclidDist z (y c)) :=
    fun i => ⟨0, by rintro _ ⟨c, rfl⟩; exact euclidDist_nonneg _ _⟩
  by_cases hia : i = a
  · have hb : b ≠ i := fun h => hab (hia.symm.trans h.symm)
    exact (ciInf_le (hbdd i) ⟨b, hb⟩).trans (le_max_right _ _)
  · exact (ciInf_le (hbdd i) ⟨a, fun h => hia h.symm⟩).trans (le_max_left _ _)

/-- Pointwise form of the charging: if `j, k` are two distinct indices other than `i`, then
`d₁(i) + d₂(i) ≤ |x_i - x_j| + |x_i - x_k|`. -/
theorem nnDist_add_nn2To_le {m : ℕ} (x : Fin (m + 1) → Pt) (i j k : Fin (m + 1))
    (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    nnDist x i + nn2To (x i) (x ∘ i.succAbove) ≤ euclidDist (x i) (x j) + euclidDist (x i) (x k) := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hk
  have hne : j' ≠ k' := fun h => hjk (by rw [← hj', ← hk', h])
  have h2 := nn2To_le_max (x i) (x ∘ i.succAbove) hne
  have h1j := nnDistTo_le (x i) (x ∘ i.succAbove) j'
  have h1k := nnDistTo_le (x i) (x ∘ i.succAbove) k'
  simp only [Function.comp_apply, hj', hk'] at h2 h1j h1k
  unfold nnDist
  rcases le_total (euclidDist (x i) (x j)) (euclidDist (x i) (x k)) with h | h
  · rw [max_eq_right h] at h2; linarith
  · rw [max_eq_left h] at h2; linarith

/-- **Two tour neighbours (bookkeeping content of Part A).**  For `n = m + 3 ≥ 3` points there are
maps `f, g` (previous and next vertex of an optimal tour, as indices) with `f i, g i, i` pairwise
distinct and `2 L = ∑ᵢ (|x_i - x_{f i}| + |x_i - x_{g i}|)`.  Proof: optimal `σ`
(`exists_optimal_euclidTour`), `g i = σ (finRotate _ (σ⁻¹ i))`, `f i = σ ((finRotate _)⁻¹ (σ⁻¹ i))`;
distinctness because `finRotate` has no fixed point and `finRotate² ≠ id` for `n ≥ 3`; the two
sums are both `L` (reindex by `σ` and by `finRotate`). -/
theorem exists_two_tour_neighbours {m : ℕ} (x : Fin (m + 3) → Pt) :
    ∃ f g : Fin (m + 3) → Fin (m + 3), (∀ i, f i ≠ i ∧ g i ≠ i ∧ f i ≠ g i) ∧
      2 * euclidTourLength x =
        ∑ i, (euclidDist (x i) (x (f i)) + euclidDist (x i) (x (g i))) := by
  obtain ⟨σ, hσ⟩ := exists_optimal_euclidTour x
  have hR1 : ∀ j : Fin (m+3), finRotate (m+3) j ≠ j := fun j => finRotate_ne_self j
  have hR2 : ∀ j : Fin (m+3), finRotate (m+3) (finRotate (m+3) j) ≠ j := by
    intro j h
    rw [finRotate_apply, finRotate_apply] at h
    have h' : (1 + 1 : Fin (m+3)) = 0 := by
      rw [add_assoc] at h; simpa using h
    have := congrArg Fin.val h'
    rw [Fin.val_add] at this
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by norm_num)
  unfold cycleLength at hσ
  generalize finRotate (m + 3) = R at hR1 hR2 hσ
  refine ⟨fun i => σ (R.symm (σ.symm i)), fun i => σ (R (σ.symm i)), ?_, ?_⟩
  · intro i
    have h2 : ∀ j, R.symm j ≠ j := fun j h => hR1 j (by
      have := congrArg R h; simpa using this.symm)
    have h3 : ∀ j, R.symm j ≠ R j := fun j h => hR2 j (by
      have := congrArg R h; simpa using this.symm)
    refine ⟨?_, ?_, ?_⟩
    · intro h; apply h2 (σ.symm i); apply σ.injective; simpa using h
    · intro h; apply hR1 (σ.symm i); apply σ.injective; simpa using h
    · intro h; apply h3 (σ.symm i); exact σ.injective h
  · have e1 : ∑ i, euclidDist (x i) (x (σ (R (σ.symm i)))) = euclidTourLength x := by
      rw [← hσ]
      rw [← Equiv.sum_comp σ]; simp
    have e2 : ∑ i, euclidDist (x i) (x (σ (R.symm (σ.symm i)))) = euclidTourLength x := by
      rw [← hσ]
      rw [← Equiv.sum_comp σ]; simp only [Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp R]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [euclidDist_comm]
    rw [Finset.sum_add_distrib, e1, e2]; ring

/-- **`N + N₂ ≤ 2 L`** for `n ≥ 3` points. -/
theorem nnSum_add_nn2Sum_le_two_mul {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Pt) :
    nnSum x + nn2Sum x ≤ 2 * euclidTourLength x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨f, g, hfg, hsum⟩ := exists_two_tour_neighbours x
  rw [hsum, nnSum_eq_sum_nnDist, nn2Sum_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact nnDist_add_nn2To_le x i (f i) (g i) (hfg i).1 (hfg i).2.1 (hfg i).2.2

/-! ## Part B: `E N₂_n/√n → 3/4` -/

theorem measurable_nn2Sum (n : ℕ) : Measurable (fun x : Fin n → Pt => nn2Sum x) := by
  cases n with
  | zero => exact measurable_const
  | succ m =>
    simp only [nn2Sum_succ]
    refine Finset.measurable_sum _ fun i _ => ?_
    have h2 : Measurable (fun x : Fin (m + 1) → Pt => ((x i, x ∘ i.succAbove) : Pt × (Fin m → Pt))) :=
      Measurable.prodMk (measurable_pi_apply i)
        (measurable_pi_iff.mpr fun j => measurable_pi_apply (i.succAbove j))
    exact ((measurable_nn2To m).comp h2 :)

/-- `d₂ ≤ √2` for points in the square. -/
theorem nn2To_le_sqrt_two {k : ℕ} (z : Pt) (y : Fin k → Pt) (hz : z ∈ unitSquare)
    (hy : ∀ j, y j ∈ unitSquare) : nn2To z y ≤ Real.sqrt 2 := by
  unfold nn2To
  refine Real.iSup_le (fun i => ?_) (Real.sqrt_nonneg _)
  by_cases hne : Nonempty {a : Fin k // a ≠ i}
  · obtain ⟨a⟩ := hne
    exact (ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact euclidDist_nonneg _ _⟩ a).trans
      (euclidDist_le_sqrt_two hz (hy _))
  · rw [not_nonempty_iff] at hne
    simp

theorem ae_nn2To_le (k : ℕ) : ∀ᵐ p ∂(nnLaw k), nn2To p.1 p.2 ≤ Real.sqrt 2 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := unitSquareMeasure)
    (ν := unitSquarePi k)).ae ae_mem_unitSquare
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := unitSquareMeasure)
    (ν := unitSquarePi k)).ae (ae_mem_unitSquare_pi k)
  filter_upwards [h1, h2] with p hp1 hp2
  exact nn2To_le_sqrt_two _ _ hp1 hp2

theorem integrable_nn2To (k : ℕ) :
    Integrable (fun p : Pt × (Fin k → Pt) => nn2To p.1 p.2) (nnLaw k) := by
  refine Integrable.of_bound (C := Real.sqrt 2) (measurable_nn2To k).aestronglyMeasurable ?_
  filter_upwards [ae_nn2To_le k] with p hp
  rw [Real.norm_of_nonneg (nn2To_nonneg _ _)]; exact hp

theorem integrable_nn2Sum (n : ℕ) : Integrable (fun x : Fin n → Pt => nn2Sum x) (unitSquarePi n) := by
  refine Integrable.of_bound (C := n * Real.sqrt 2) (measurable_nn2Sum n).aestronglyMeasurable ?_
  filter_upwards [ae_mem_unitSquare_pi n] with x hx
  cases n with
  | zero => simp [nn2Sum]
  | succ m =>
    rw [nn2Sum_succ]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => nn2To_nonneg _ _)]
    calc ∑ i, nn2To (x i) (x ∘ i.succAbove) ≤ ∑ _i : Fin (m + 1), Real.sqrt 2 :=
          Finset.sum_le_sum fun i _ => nn2To_le_sqrt_two _ _ (hx i) (fun j => hx _)
      _ = _ := by simp

def tail2Int (k : ℕ) (r : ℝ) (z : Pt) : ℝ :=
  (1 - discArea z r) ^ k + k * discArea z r * (1 - discArea z r) ^ (k - 1)

def tailG2 (n : ℕ) (s : ℝ) : ℝ :=
  ∫ z, tail2Int (n - 1) (s / Real.sqrt n) z ∂unitSquareMeasure

theorem measurable_tail2Int (k : ℕ) (r : ℝ) : Measurable (tail2Int k r) := by
  unfold tail2Int
  have := measurable_discArea r
  fun_prop

theorem tail2Int_nonneg (k : ℕ) (r : ℝ) (z : Pt) : 0 ≤ tail2Int k r z := by
  unfold tail2Int
  have h0 : 0 ≤ 1 - discArea z r := sub_nonneg.2 (discArea_le_one z r)
  have := discArea_nonneg z r
  positivity

theorem measurable_tailG2 (n : ℕ) : Measurable (tailG2 n) := by
  have hT : MeasurableSet {q : (ℝ × Pt) × Pt | euclidDist q.1.2 q.2 ≤ q.1.1 / Real.sqrt n} := by
    refine measurableSet_le ?_ (by fun_prop)
    unfold euclidDist sqDist
    fun_prop
  have hD : Measurable (fun q : ℝ × Pt => discArea q.2 (q.1 / Real.sqrt n)) := by
    have h := measurable_measure_prodMk_left (ν := unitSquareMeasure) hT
    unfold discArea
    simp only [measureReal_def]
    exact h.ennreal_toReal
  have hH : Measurable (fun q : ℝ × Pt =>
      tail2Int (n - 1) (q.1 / Real.sqrt n) q.2) := by
    unfold tail2Int
    fun_prop
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := unitSquareMeasure)).measurable

theorem tailG2_nonneg (n : ℕ) (s : ℝ) : 0 ≤ tailG2 n s :=
  integral_nonneg fun z => tail2Int_nonneg _ _ z

theorem integral_nn2Sum_eq (k : ℕ) :
    ∫ x, nn2Sum x ∂(unitSquarePi (k + 1)) = (k + 1) * ∫ p, nn2To p.1 p.2 ∂(nnLaw k) := by
  simp_rw [nn2Sum_succ]
  have hint : ∀ i : Fin (k + 1), Integrable (fun x : Fin (k + 1) → Pt => nn2To (x i) (x ∘ i.succAbove))
      (unitSquarePi (k + 1)) := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => unitSquareMeasure) i
    exact (hmp.integrable_comp (integrable_nn2To k).aestronglyMeasurable).2 (integrable_nn2To k)
  rw [integral_finsetSum _ (fun i _ => hint i)]
  have h : ∀ i : Fin (k + 1), ∫ x, nn2To (x i) (x ∘ i.succAbove) ∂(unitSquarePi (k + 1)) =
      ∫ p, nn2To p.1 p.2 ∂(nnLaw k) := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => unitSquareMeasure) i
    exact hmp.integral_comp' (g := fun q : Pt × (Fin k → Pt) => nn2To q.1 q.2)
  simp [h]

/-- Characterisation: `r < d₂` iff all but at most one of the `y_j` lie outside the closed disc. -/
theorem lt_nn2To_iff {k : ℕ} (hk : 2 ≤ k) (z : Pt) (y : Fin k → Pt) (r : ℝ) :
    r < nn2To z y ↔ ∃ i : Fin k, ∀ a : Fin k, a ≠ i → r < euclidDist z (y a) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ i : Fin k, Nonempty {a : Fin k // a ≠ i} := fun i => by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨⟨1, by omega⟩, by simp [h, Fin.ext_iff]⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun h' => h h'.symm⟩⟩
  unfold nn2To
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin k => ⨅ a : {a : Fin k // a ≠ i}, euclidDist z (y a))
  constructor
  · intro h
    refine ⟨i0, fun a ha => ?_⟩
    rw [← hi0] at h
    exact lt_of_lt_of_le h (ciInf_le (f := fun a : {a : Fin k // a ≠ i0} => euclidDist z (y a))
      (Set.finite_range _).bddBelow ⟨a, ha⟩)
  · rintro ⟨i, hi⟩
    have := hne i
    obtain ⟨b, hb⟩ := exists_eq_ciInf_of_finite (f := fun a : {a : Fin k // a ≠ i} => euclidDist z (y a))
    have h1 : r < ⨅ a : {a : Fin k // a ≠ i}, euclidDist z (y a) := by
      rw [← hb]; exact hi b b.2
    exact lt_of_lt_of_le h1 (le_ciSup (f := fun i : Fin k => ⨅ a : {a : Fin k // a ≠ i}, euclidDist z (y a))
      (Set.finite_range _).bddAbove i)

lemma pi_tail2 (k : ℕ) (hk : 2 ≤ k) (z : Pt) (r : ℝ) :
    (unitSquarePi k).real {y | r < nn2To z y} = tail2Int k r z := by
  set D : Set Pt := {p | euclidDist z p ≤ r} with hD
  have hDm : MeasurableSet D := measurableSet_disc_slice z r
  have hmc : ∀ p, p ∈ Dᶜ ↔ r < euclidDist z p := fun p => by simp [hD]
  set E0 : Set (Fin k → Pt) := Set.pi Set.univ (fun _ => Dᶜ) with hE0
  set E : Fin k → Set (Fin k → Pt) :=
    fun j => Set.pi Set.univ (Function.update (fun _ : Fin k => Dᶜ) j D) with hE
  have hset : {y : Fin k → Pt | r < nn2To z y} = E0 ∪ ⋃ j ∈ (Finset.univ : Finset (Fin k)), E j := by
    ext y
    simp only [Set.mem_ofPred_eq, lt_nn2To_iff hk, hE0, hE, Set.mem_union, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_iUnion, Finset.mem_univ, exists_true_left, hmc]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hyi : r < euclidDist z (y i)
      · left; intro a; by_cases h : a = i
        · subst h; exact hyi
        · exact hi a h
      · right; refine ⟨i, fun a => ?_⟩
        by_cases h : a = i
        · subst h; rw [Function.update_self]; exact not_lt.1 hyi
        · rw [Function.update_of_ne h, hmc]; exact hi a h
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨⟨0, by omega⟩, fun a _ => h a⟩
      · refine ⟨j, fun a ha => ?_⟩
        have := hj a
        rwa [Function.update_of_ne ha, hmc] at this
  have hE0m : MeasurableSet E0 := MeasurableSet.univ_pi fun _ => hDm.compl
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    MeasurableSet.univ_pi fun i => by
      by_cases h : i = j
      · subst h; rw [Function.update_self]; exact hDm
      · rw [Function.update_of_ne h]; exact hDm.compl
  have hdisj1 : Disjoint E0 (⋃ j ∈ (Finset.univ : Finset (Fin k)), E j) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, hE, Set.mem_pi, Set.mem_univ,
      true_implies] at hy'
    obtain ⟨j, hj⟩ := hy'
    have h1 := hj j
    rw [Function.update_self] at h1
    exact (hy j (Set.mem_univ _)) h1
  have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) E := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro y ha hb
    have h1 := ha a (Set.mem_univ _)
    have h2 := hb a (Set.mem_univ _)
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hab] at h2
    exact h2 h1
  have hmE : ∀ j : Fin k, (unitSquarePi k).real (E j) = discArea z r * (1 - discArea z r) ^ (k - 1) := by
    intro j
    rw [hE, measureReal_def, unitSquarePi, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    have : ∏ i ∈ Finset.univ.erase j, unitSquareMeasure.real (Function.update (fun _ : Fin k => Dᶜ) j D i)
        = ∏ i ∈ Finset.univ.erase j, unitSquareMeasure.real Dᶜ :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, probReal_compl_eq_one_sub hDm]
    rfl
  have hm0 : (unitSquarePi k).real E0 = (1 - discArea z r) ^ k := by
    rw [hE0, measureReal_def, unitSquarePi, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, probReal_compl_eq_one_sub hDm]
    simp [discArea, hD]
  rw [hset, measureReal_union hdisj1 (Finset.measurableSet_biUnion _ fun j _ => hEm j)
      (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset hdisj2 (fun j _ => hEm j), hm0]
  simp only [hmE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold tail2Int
  ring

theorem tail2Int_le_one (k : ℕ) (hk : 2 ≤ k) (r : ℝ) (z : Pt) : tail2Int k r z ≤ 1 := by
  rw [← pi_tail2 k hk z r]; exact measureReal_le_one

theorem nnLaw_tail2_eq (k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 ≤ r) :
    (nnLaw k).real {p | r < nn2To p.1 p.2} = ∫ z, tail2Int k r z ∂unitSquareMeasure := by
  have hms : MeasurableSet {p : Pt × (Fin k → Pt) | r < nn2To p.1 p.2} :=
    measurableSet_lt measurable_const (measurable_nn2To k)
  have hm := measurable_measure_prodMk_left (ν := unitSquarePi k) hms
  rw [measureReal_def, nnLaw, Measure.prod_apply hms,
    ← integral_toReal hm.aemeasurable (Filter.Eventually.of_forall fun z => measure_lt_top _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have := pi_tail2 k hk z r
  rw [measureReal_def] at this
  simpa using this

theorem integral_nn2To_eq_tail (k : ℕ) (hk : 2 ≤ k) :
    ∫ p, nn2To p.1 p.2 ∂(nnLaw k) =
      ∫ r in Set.Ioi (0 : ℝ), ∫ z, tail2Int k r z ∂unitSquareMeasure := by
  have hnn : 0 ≤ᵐ[nnLaw k] fun p : Pt × (Fin k → Pt) => nn2To p.1 p.2 :=
    Filter.Eventually.of_forall fun p => nn2To_nonneg _ _
  rw [(integrable_nn2To k).integral_eq_integral_meas_lt hnn]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => nnLaw_tail2_eq k hk r (le_of_lt hr)

theorem expectation_nn2Sum_div_sqrt (n : ℕ) (hn : 3 ≤ n) :
    (∫ x, nn2Sum x ∂(unitSquarePi n)) / Real.sqrt n = ∫ s in Set.Ioi (0 : ℝ), tailG2 n s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  rw [integral_nn2Sum_eq, integral_nn2To_eq_tail k hk]
  set g : ℝ → ℝ := fun r => ∫ z, tail2Int k r z ∂unitSquareMeasure with hg
  have hpos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  set b : ℝ := (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ with hb
  have hbpos : 0 < b := inv_pos.2 hpos
  have htail : ∀ s, tailG2 (k + 1) s = g (b * s) := by
    intro s
    simp only [tailG2, hg, hb, Nat.add_sub_cancel, inv_mul_eq_div]
  simp_rw [htail]
  rw [integral_comp_mul_left_Ioi g 0 hbpos, mul_zero, hb, inv_inv, smul_eq_mul]
  have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  rw [div_eq_iff hpos.ne']
  push_cast at hsq ⊢
  linear_combination (-(∫ r in Set.Ioi (0 : ℝ), g r)) * hsq

/-- `A(z, r) ≤ π r²`. -/
theorem discArea_le_pi_mul_sq (z : Pt) (r : ℝ) (hr : 0 ≤ r) : discArea z r ≤ Real.pi * r ^ 2 := by
  have hms : MeasurableSet {p : Pt | euclidDist z p ≤ r} := measurableSet_disc_slice z r
  have hvol : (volume : Measure Pt) {p : Pt | euclidDist z p ≤ r} = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    have : (Complex.measurableEquivRealProd ⁻¹' {p : Pt | euclidDist z p ≤ r}) =
        Metric.closedBall (⟨z.1, z.2⟩ : ℂ) r := by
      ext w
      have e : Complex.measurableEquivRealProd w = (w.re, w.im) := rfl
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, Complex.dist_eq_re_im, e]
      unfold euclidDist sqDist
      simp only []
      rw [show (z.1 - w.re) ^ 2 + (z.2 - w.im) ^ 2 = (w.re - z.1) ^ 2 + (w.im - z.2) ^ 2 by ring]
    rw [this, Complex.volume_closedBall, ← ENNReal.ofReal_pow hr]
    have : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [this, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  unfold discArea
  rw [measureReal_def, unitSquareMeasure_eq_restrict]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← hvol]
  exact Measure.restrict_le_self _

/-- Uniform bound: `tail2Int ≤ (1 + π s²) (1 - A)^(n-2)` for `n ≥ 3`, `r = s/√n`. -/
theorem tail2Int_le (n : ℕ) (hn : 3 ≤ n) (s : ℝ) (hs : 0 ≤ s) (z : Pt) :
    tail2Int (n - 1) (s / Real.sqrt n) z ≤
      (1 + Real.pi * s ^ 2) * (1 - discArea z (s / Real.sqrt n)) ^ (n - 2) := by
  set r := s / Real.sqrt n with hr
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by positivity)
  have hr0 : 0 ≤ r := div_nonneg hs hpos.le
  have hn1 : n - 1 - 1 = n - 2 := by omega
  have hk : (n - 1 : ℕ) = (n - 2) + 1 := by omega
  have hB0 : 0 ≤ 1 - discArea z r := sub_nonneg.2 (discArea_le_one z r)
  have hB1 : 1 - discArea z r ≤ 1 := by linarith [discArea_nonneg z r]
  have hrs : ((n - 1 : ℕ) : ℝ) * r ^ 2 ≤ s ^ 2 := by
    rw [hr, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hnpos : (0 : ℝ) < n := by positivity
    rw [mul_div_assoc', div_le_iff₀ hnpos]
    nlinarith [sq_nonneg s]
  unfold tail2Int
  rw [hn1, hk]
  rw [hk] at hrs
  have hA := discArea_le_pi_mul_sq z r hr0
  have hApos := discArea_nonneg z r
  have hpow : 0 ≤ (1 - discArea z r) ^ (n - 2) := pow_nonneg hB0 _
  have e1 : (1 - discArea z r) ^ (n - 2 + 1) ≤ (1 - discArea z r) ^ (n - 2) :=
    pow_le_pow_of_le_one hB0 hB1 (Nat.le_succ _)
  have e2 : (((n - 2 + 1 : ℕ) : ℝ)) * discArea z r ≤ Real.pi * s ^ 2 := by
    calc (((n - 2 + 1 : ℕ) : ℝ)) * discArea z r ≤ (((n - 2 + 1 : ℕ) : ℝ)) * (Real.pi * r ^ 2) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ = Real.pi * (((n - 2 + 1 : ℕ) : ℝ) * r ^ 2) := by ring
      _ ≤ Real.pi * s ^ 2 := mul_le_mul_of_nonneg_left hrs Real.pi_pos.le
  calc (1 - discArea z r) ^ (n - 2 + 1) + (((n - 2 + 1 : ℕ) : ℝ)) * discArea z r * (1 - discArea z r) ^ (n - 2)
      ≤ (1 - discArea z r) ^ (n - 2) + Real.pi * s ^ 2 * (1 - discArea z r) ^ (n - 2) := by
        gcongr
    _ = _ := by ring

theorem tailG2_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ s : ℝ, 0 ≤ s →
    tailG2 n s ≤ C * (1 + s ^ 2) * Real.exp (-(s ^ 2 / 24)) := by
  refine ⟨4, by norm_num, fun n hn s hs => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hpos : (0 : ℝ) < Real.sqrt ((m + 3 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hpos' : (0 : ℝ) < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  set s' : ℝ := s * Real.sqrt ((m + 2 : ℕ) : ℝ) / Real.sqrt ((m + 3 : ℕ) : ℝ) with hs'
  have hs'0 : 0 ≤ s' := by positivity
  have hrad : s' / Real.sqrt ((m + 2 : ℕ) : ℝ) = s / Real.sqrt ((m + 3 : ℕ) : ℝ) := by
    rw [hs']; field_simp
  have hint1 : ∀ r, Integrable (fun z => (1 - discArea z r) ^ (m + 3 - 2)) unitSquareMeasure :=
    fun r => integrable_tailInt _ r
  have hbound : tailG2 (m + 3) s ≤ (1 + Real.pi * s ^ 2) * tailG (m + 2) s' := by
    unfold tailG2 tailG
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => tail2Int_nonneg _ _ _) ?_ 
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (integrable_tailInt (m + 2 - 1) _).const_mul _ |>.congr (by
        refine Filter.Eventually.of_forall fun z => ?_
        rw [hrad])
    · rw [hrad]
      have := tail2Int_le (m + 3) (by omega) s hs z
      simpa using this
  have hG := tailG_le (m + 2) (by omega) s' hs'0
  have hexp : Real.exp (-(s' ^ 2 / 16)) ≤ Real.exp (-(s ^ 2 / 24)) := by
    apply Real.exp_le_exp.2
    have : s' ^ 2 = s ^ 2 * (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) := by
      rw [hs', div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have h23 : (2 : ℝ) / 3 ≤ ((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have : s ^ 2 * (2 / 3) ≤ s' ^ 2 := by rw [this]; exact mul_le_mul_of_nonneg_left h23 (sq_nonneg s)
    linarith
  have h1 : 1 + Real.pi * s ^ 2 ≤ 4 * (1 + s ^ 2) := by
    nlinarith [Real.pi_lt_four, sq_nonneg s]
  calc tailG2 (m + 3) s ≤ (1 + Real.pi * s ^ 2) * tailG (m + 2) s' := hbound
    _ ≤ (1 + Real.pi * s ^ 2) * Real.exp (-(s ^ 2 / 24)) := by
        have h0 : 0 ≤ 1 + Real.pi * s ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (hG.trans hexp) h0
    _ ≤ 4 * (1 + s ^ 2) * Real.exp (-(s ^ 2 / 24)) := by gcongr

/-- `(1 + x/n)^(n-a) → e^x`. -/
theorem tendsto_one_add_div_pow_sub (x : ℝ) (a : ℕ) :
    Tendsto (fun n : ℕ => (1 + x / n) ^ (n - a)) atTop (𝓝 (Real.exp x)) := by
  have h1 := Real.tendsto_one_add_div_pow_exp x
  have h2 : Tendsto (fun n : ℕ => 1 + x / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  have h3 := h1.div (h2.pow a) (by norm_num)
  rw [add_zero, one_pow, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop a, h2.eventually_ne (by norm_num : (1:ℝ) + 0 ≠ 0)] with n hn hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Pi.div_apply]
  rw [Nat.add_sub_cancel_left, pow_add]
  have : (1 + x / ((a + m : ℕ) : ℝ)) ^ a ≠ 0 := pow_ne_zero _ (by simpa using hne)
  field_simp

theorem ae_mem_interior : ∀ᵐ z ∂unitSquareMeasure, z ∈ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) 1 := by
  rw [ae_iff, unitSquareMeasure_eq_restrict, Measure.restrict_apply' (by
    unfold unitSquare; exact measurableSet_Icc.prod measurableSet_Icc)]
  refine measure_mono_null ?_ (show (volume : Measure Pt) (({0} ∪ {1} : Set ℝ) ×ˢ (Set.univ : Set ℝ) ∪
      (Set.univ : Set ℝ) ×ˢ ({0} ∪ {1} : Set ℝ)) = 0 by
    refine measure_union_null ?_ ?_ <;>
    · rw [Measure.volume_eq_prod, Measure.prod_prod,
        (Set.toFinite ({0} ∪ {1} : Set ℝ)).measure_zero]
      simp)
  rintro ⟨x, y⟩ ⟨hxy, hmem⟩
  simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo, not_and, not_lt] at hxy
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hmem
  simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
    true_and]
  by_cases hx : 0 < x ∧ x < 1
  · right
    by_contra hc
    push_neg at hc
    have := hxy hx
    have hy' : 0 < y ∧ y < 1 := ⟨lt_of_le_of_ne hy0 (Ne.symm hc.1), lt_of_le_of_ne hy1 hc.2⟩
    linarith [hy'.2, this hy'.1]
  · left
    rcases not_and_or.1 hx with h | h
    · left; exact le_antisymm (not_lt.1 h) hx0
    · right; exact le_antisymm hx1 (not_lt.1 h)

theorem tendsto_tailG2 (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => tailG2 n s) atTop
      (𝓝 (Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2))) := by
  set c : ℝ := Real.pi * s ^ 2 with hc
  rw [← tendsto_add_atTop_iff_nat 3]
  have hint : Tendsto (fun n : ℕ => ∫ z, tail2Int (n + 3 - 1) (s / Real.sqrt ((n + 3 : ℕ) : ℝ)) z ∂unitSquareMeasure)
      atTop (𝓝 (∫ _z, Real.exp (-c) * (1 + c) ∂unitSquareMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (measurable_tail2Int _ _).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (tail2Int_nonneg _ _ _)]
      exact tail2Int_le_one _ (by omega) _ _
    · filter_upwards [ae_mem_interior] with z hz
      obtain ⟨⟨hz1, hz1'⟩, hz2, hz2'⟩ := hz
      set δ := min (min z.1 (1 - z.1)) (min z.2 (1 - z.2)) with hδ
      have hδpos : 0 < δ := lt_min (lt_min hz1 (by linarith)) (lt_min hz2 (by linarith))
      have hsq : Tendsto (fun n : ℕ => s / Real.sqrt ((n + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
          ((tendsto_add_atTop_iff_nat 3).2 tendsto_natCast_atTop_atTop))
      have hev : ∀ᶠ n : ℕ in atTop, s / Real.sqrt ((n + 3 : ℕ) : ℝ) ≤ δ :=
        hsq.eventually (ge_mem_nhds hδpos)
      -- the limit of the explicit expression
      have ha : Tendsto (fun n : ℕ => (1 + (-c) / ((n + 3 : ℕ) : ℝ)) ^ (n + 3 - 1)) atTop (𝓝 (Real.exp (-c))) :=
        (tendsto_add_atTop_iff_nat 3).2 (tendsto_one_add_div_pow_sub (-c) 1)
      have hb : Tendsto (fun n : ℕ => (1 + (-c) / ((n + 3 : ℕ) : ℝ)) ^ (n + 3 - 2)) atTop (𝓝 (Real.exp (-c))) :=
        (tendsto_add_atTop_iff_nat 3).2 (tendsto_one_add_div_pow_sub (-c) 2)
      have hr : Tendsto (fun n : ℕ => ((n + 3 - 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) * c) atTop (𝓝 (1 * c)) := by
        refine Tendsto.mul_const _ ?_
        have : Tendsto (fun n : ℕ => 1 - 1 / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat 1).comp
            (tendsto_add_atTop_iff_nat 3 |>.2 tendsto_id))
        rw [sub_zero] at this
        refine this.congr fun n => ?_
        have h3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        rw [show n + 3 - 1 = n + 2 by omega]
        push_cast
        field_simp
        ring
      have hlim := ha.add (hr.mul hb)
      have hval : Real.exp (-c) + 1 * c * Real.exp (-c) = Real.exp (-c) * (1 + c) := by ring
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev] with n hn
      have hd := discArea_eq_pi_mul_sq z (s / Real.sqrt ((n + 3 : ℕ) : ℝ))
        (div_nonneg hs (Real.sqrt_nonneg _))
        (hn.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by have := hn.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith)
        (hn.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by have := hn.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith)
      have h3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
      unfold tail2Int
      rw [hd, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have e1 : 1 - Real.pi * (s ^ 2 / ((n + 3 : ℕ) : ℝ)) = 1 + (-c) / ((n + 3 : ℕ) : ℝ) := by
        rw [hc]; ring
      have e2 : ((n + 3 - 1 : ℕ) : ℝ) * (Real.pi * (s ^ 2 / ((n + 3 : ℕ) : ℝ))) =
          ((n + 3 - 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) * c := by rw [hc]; ring
      rw [e1, e2, show n + 3 - 1 - 1 = n + 3 - 2 by omega]
  unfold tailG2
  simpa using hint

theorem integral_exp_neg_pi_sq' : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi * s ^ 2)) = 1 / 2 := by
  have h := integral_gaussian_Ioi Real.pi
  simp only [neg_mul] at h
  rw [h, div_self Real.pi_pos.ne', Real.sqrt_one]

theorem integrableOn_exp_neg_pi_sq :
    IntegrableOn (fun s : ℝ => Real.exp (-(Real.pi * s ^ 2))) (Set.Ioi 0) := by
  have := (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn (s := Set.Ioi (0:ℝ))
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only; congr 1; ring

theorem integrableOn_sq_mul_exp_neg_pi_sq :
    IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(Real.pi * s ^ 2))) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (s := 2) (by norm_num)
  refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_two]; congr 2; ring

theorem integral_sq_mul_exp_neg_pi_sq :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-(Real.pi * s ^ 2)) = 1 / (4 * Real.pi) := by
  have hpi := Real.pi_pos
  set v : ℝ → ℝ := fun s => -(Real.exp (-(Real.pi * s ^ 2)) / (2 * Real.pi)) with hv
  have hu : ∀ x ∈ Set.Ioi (0:ℝ), HasDerivAt (fun x : ℝ => x) 1 x := fun x _ => hasDerivAt_id x
  have hvd : ∀ x ∈ Set.Ioi (0:ℝ), HasDerivAt v (x * Real.exp (-(Real.pi * x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(Real.pi * x ^ 2)) (-(Real.pi * (2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).const_mul Real.pi).fun_neg
      simpa using this
    have h2 := ((h1.exp).div_const (2 * Real.pi)).neg
    convert h2 using 1
    field_simp
  have hint1 : IntegrableOn ((fun x : ℝ => x) * fun x => x * Real.exp (-(Real.pi * x ^ 2))) (Set.Ioi 0) := by
    refine integrableOn_sq_mul_exp_neg_pi_sq.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have hint2 : IntegrableOn ((fun _ : ℝ => (1:ℝ)) * v) (Set.Ioi 0) := by
    have this : IntegrableOn (fun s : ℝ => -(Real.exp (-(Real.pi * s ^ 2)) / (2 * Real.pi)))
        (Set.Ioi 0) := (Integrable.div_const integrableOn_exp_neg_pi_sq (2 * Real.pi)).neg
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp [hv]
  have h0 : Tendsto ((fun x : ℝ => x) * v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun x : ℝ => x) * v) := by
      simp only [hv]; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hv] using this
  have hinf : Tendsto ((fun x : ℝ => x) * v) atTop (𝓝 0) := by
    have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg Real.pi_pos 1).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0)))
    simp only [Real.rpow_one] at h
    have := (h.div_const (2 * Real.pi)).neg
    simp only [neg_zero, zero_div] at this
    refine this.congr fun x => ?_
    simp only [Pi.mul_apply, hv]
    rw [show -(Real.pi * x ^ 2) = -Real.pi * x ^ 2 by ring]
    ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hvd hint1 hint2 h0 hinf
  simp only [one_mul, zero_sub, sub_zero] at key
  have e1 : ∫ x in Set.Ioi (0:ℝ), x * (x * Real.exp (-(Real.pi * x ^ 2))) =
      ∫ x in Set.Ioi (0:ℝ), x ^ 2 * Real.exp (-(Real.pi * x ^ 2)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only []; ring)
  have e2 : ∫ x in Set.Ioi (0:ℝ), v x = -(1 / (4 * Real.pi)) := by
    simp only [hv]
    rw [integral_neg, integral_div, integral_exp_neg_pi_sq']
    field_simp
    ring
  rw [e1] at key
  rw [e2] at key
  linarith

/-- `∫₀^∞ e^{-π s²}(1 + π s²) ds = 1/2 + π · 1/(4π) = 3/4`. -/
theorem integral_exp_neg_pi_sq_mul : ∫ s in Set.Ioi (0 : ℝ),
    Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2) = 3 / 4 := by
  have hpi := Real.pi_pos
  have h1 : ∀ s : ℝ, Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2) =
      Real.exp (-(Real.pi * s ^ 2)) + Real.pi * (s ^ 2 * Real.exp (-(Real.pi * s ^ 2))) := fun s => by ring
  simp_rw [h1]
  rw [integral_add integrableOn_exp_neg_pi_sq (integrableOn_sq_mul_exp_neg_pi_sq.const_mul _),
    integral_const_mul, integral_exp_neg_pi_sq', integral_sq_mul_exp_neg_pi_sq]
  field_simp
  norm_num

theorem tendsto_integral_tailG2 :
    Tendsto (fun n : ℕ => ∫ s in Set.Ioi (0 : ℝ), tailG2 n s) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2))) := by
  obtain ⟨C, hC, hCb⟩ := tailG2_le
  rw [← tendsto_add_atTop_iff_nat 3]
  have hdom : IntegrableOn (fun s : ℝ => C * (1 + s ^ 2) * Real.exp (-(s ^ 2 / 24))) (Set.Ioi 0) := by
    have h1 := integrableOn_exp_neg_pi_sq
    have h2 := (integrable_exp_neg_mul_sq (b := 1 / 24) (by norm_num)).integrableOn (s := Set.Ioi (0:ℝ))
    have h3 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 24) (by norm_num) (s := 2) (by norm_num)
    have h4 : IntegrableOn (fun s : ℝ => C * (Real.exp (-(1 / 24) * s ^ 2) + s ^ (2:ℝ) * Real.exp (-(1 / 24) * s ^ 2)))
        (Set.Ioi 0) := (h2.add h3).const_mul C
    refine h4.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_two]
    have : -(s ^ 2 / 24) = -(1 / 24) * s ^ 2 := by ring
    rw [this]; ring
  refine tendsto_integral_of_dominated_convergence (fun s => C * (1 + s ^ 2) * Real.exp (-(s ^ 2 / 24)))
    ?_ hdom ?_ ?_
  · intro n
    exact (measurable_tailG2 (n + 3)).aestronglyMeasurable
  · intro n
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tailG2_nonneg _ s)]
    exact hCb (n + 3) (by omega) s (le_of_lt hs)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    exact (tendsto_add_atTop_iff_nat 3).2 (tendsto_tailG2 s (le_of_lt hs))

/-- **Second-neighbour Clark-Evans (expectation).** `E N₂_n/√n → 3/4`. -/
theorem tendsto_expectation_nn2Sum :
    Tendsto (fun n : ℕ => (∫ x, nn2Sum x ∂(unitSquarePi n)) / Real.sqrt n) atTop (𝓝 (3 / 4)) := by
  have h := tendsto_integral_tailG2
  rw [integral_exp_neg_pi_sq_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (expectation_nn2Sum_div_sqrt n hn).symm

/-! ## Glue: `β ≥ 5/8` -/

/-- `E N + E N₂ ≤ 2 a n` for `n ≥ 3`. -/
theorem integral_nnSum_add_nn2Sum_le {n : ℕ} (hn : 3 ≤ n) :
    ∫ x, nnSum x ∂(unitSquarePi n) + ∫ x, nn2Sum x ∂(unitSquarePi n) ≤ 2 * expectedTourLength n := by
  rw [← integral_add ((memLp_nnSum n).integrable (by norm_num)) (integrable_nn2Sum n),
    expectedTourLength, ← integral_const_mul]
  exact integral_mono (((memLp_nnSum n).integrable (by norm_num)).add (integrable_nn2Sum n))
    ((integrable_euclidTourLength n).const_mul 2) fun x => nnSum_add_nn2Sum_le_two_mul hn x

/-- **`β ≥ 5/8`** for any limit of `a n/√n`. -/
theorem five_eighths_le_of_tendsto {β : ℝ}
    (h : Tendsto (fun n : ℕ => expectedTourLength n / Real.sqrt n) atTop (𝓝 β)) : 5 / 8 ≤ β := by
  have h1 := (tendsto_expectation_nnSum.add tendsto_expectation_nn2Sum).div_const 2
  have h2 := le_of_tendsto_of_tendsto h1 h (by
    filter_upwards [eventually_ge_atTop 3] with n hn
    show (_ / _ + _ / _) / 2 ≤ _
    rw [← add_div, div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith [integral_nnSum_add_nn2Sum_le hn])
      (Real.sqrt_nonneg _))
  linarith

end

end Beta

end BHHLean
