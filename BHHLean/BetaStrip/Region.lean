import BHHLean.BetaStrip.Pairs
import BHHLean.NNTail

/-!
# BetaStrip, module 5: region avoidance (F0, F1) and region measures (F2)

Everything is in `Phi`-coordinates: the iid points `q i` are uniform on the square and strip
parity never appears.  `μ := unitSquareMeasure`.
-/

open MeasureTheory

namespace BHHLean

namespace BetaStrip

noncomputable section

open scoped Classical

/-- **F0.** `P(no point in R) = (1 - μ R)^n`. -/
theorem prob_avoid (n : ℕ) {R : Set Pt} (hR : MeasurableSet R) :
    (unitSquarePi n).real {q | ∀ c, q c ∉ R} = (1 - unitSquareMeasure.real R) ^ n := by
  have h1 : {q : Fin n → Pt | ∀ c, q c ∉ R} = Set.univ.pi (fun _ : Fin n => Rᶜ) := by
    ext q; simp
  rw [h1]
  unfold Measure.real unitSquarePi
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow]
  congr 1
  have := probReal_compl_eq_one_sub (μ := unitSquareMeasure) hR
  simpa [Measure.real] using this


/-! ## F1 helpers: peeling coordinates -/

lemma peel1 (m : ℕ) (a : Fin (m + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Pt) a)
      (unitSquarePi (m + 1)) (unitSquareMeasure.prod (unitSquarePi m)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unitSquareMeasure) a

/-- Peel two coordinates `a` and `a.succAbove b'`. -/
def peel2 (m : ℕ) (a : Fin (m + 2)) (b' : Fin (m + 1)) :
    (Fin (m + 2) → Pt) ≃ᵐ (Pt × Pt) × (Fin m → Pt) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Pt) a).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Pt)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Pt) b')).trans
      MeasurableEquiv.prodAssoc.symm)

lemma peel2_apply (m : ℕ) (a : Fin (m + 2)) (b' : Fin (m + 1)) (q : Fin (m + 2) → Pt) :
    peel2 m a b' q = ((q a, q (a.succAbove b')), fun i => q (a.succAbove (b'.succAbove i))) := by
  rfl

lemma peel2_mp (m : ℕ) (a : Fin (m + 2)) (b' : Fin (m + 1)) :
    MeasurePreserving (peel2 m a b') (unitSquarePi (m + 2))
      ((unitSquareMeasure.prod unitSquareMeasure).prod (unitSquarePi m)) := by
  have h1 := peel1 (m + 1) a
  have h2 : MeasurePreserving
      (Prod.map (id : Pt → Pt) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Pt) b'))
      (unitSquareMeasure.prod (unitSquarePi (m + 1)))
      (unitSquareMeasure.prod (unitSquareMeasure.prod (unitSquarePi m))) :=
    (MeasurePreserving.id unitSquareMeasure).prod (peel1 m b')
  have h3 := (measurePreserving_prodAssoc unitSquareMeasure unitSquareMeasure
    (unitSquarePi m)).symm
  exact h3.comp (h2.comp h1)

lemma measurableSet_avoid1 {m : ℕ} (R : Pt → Set Pt)
    (hR : MeasurableSet {x : Pt × Pt | x.2 ∈ R x.1}) :
    MeasurableSet {x : Pt × (Fin m → Pt) | ∀ i, x.2 i ∉ R x.1} := by
  have : {x : Pt × (Fin m → Pt) | ∀ i, x.2 i ∉ R x.1} =
      ⋂ i, (fun x : Pt × (Fin m → Pt) => (x.1, x.2 i)) ⁻¹' {x : Pt × Pt | x.2 ∈ R x.1}ᶜ := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hR.compl

lemma measurableSet_avoid2 {m : ℕ} (R : Pt → Pt → Set Pt)
    (hR : MeasurableSet {x : Pt × Pt × Pt | x.2.2 ∈ R x.1 x.2.1}) :
    MeasurableSet {x : (Pt × Pt) × (Fin m → Pt) | ∀ i, x.2 i ∉ R x.1.1 x.1.2} := by
  have : {x : (Pt × Pt) × (Fin m → Pt) | ∀ i, x.2 i ∉ R x.1.1 x.1.2} =
      ⋂ i, (fun x : (Pt × Pt) × (Fin m → Pt) => (x.1.1, x.1.2, x.2 i)) ⁻¹'
        {x : Pt × Pt × Pt | x.2.2 ∈ R x.1 x.2.1}ᶜ := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))) hR.compl

lemma avoid_inner (m : ℕ) {S : Set Pt} (hS : MeasurableSet S) :
    ∫ r, (if ∀ i, r i ∉ S then (1 : ℝ) else 0) ∂(unitSquarePi m) =
      (1 - unitSquareMeasure.real S) ^ m := by
  have h1 : (fun r : Fin m → Pt => if ∀ i, r i ∉ S then (1 : ℝ) else 0) =
      Set.indicator {r : Fin m → Pt | ∀ c, r c ∉ S} 1 := by
    ext r; by_cases h : ∀ i, r i ∉ S <;> simp [Set.indicator, h]
  rw [h1, integral_indicator_one, prob_avoid m hS]
  have : {r : Fin m → Pt | ∀ c, r c ∉ S} = Set.univ.pi (fun _ : Fin m => Sᶜ) := by
    ext q; simp
  rw [this]
  exact MeasurableSet.univ_pi fun _ => hS.compl

/-- **F1, one-point.**  `E Σ_a F(q_a) 1[∀ c ≠ a, q_c ∉ R(q_a)] = n ∫ F(u) (1 - μ R(u))^{n-1} dμ`.
Proved by exchangeability: peel coordinate `a` with `measurePreserving_piFinSuccAbove`, then F0. -/
theorem expect_single_avoid (n : ℕ) (hn : 1 ≤ n) (F : Pt → ℝ) (R : Pt → Set Pt)
    (hFm : Measurable F) (hF0 : ∀ u, 0 ≤ F u) (hFi : Integrable F unitSquareMeasure)
    (hR : MeasurableSet {x : Pt × Pt | x.2 ∈ R x.1}) :
    ∫ q, (∑ a : Fin n, if ∀ c, c ≠ a → q c ∉ R (q a) then F (q a) else 0) ∂(unitSquarePi n) =
      n * ∫ u, F u * (1 - unitSquareMeasure.real (R u)) ^ (n - 1) ∂unitSquareMeasure := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : Pt × (Fin m → Pt) → ℝ,
      h = fun x => F x.1 * (if ∀ i, x.2 i ∉ R x.1 then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have hmeas : Measurable h := by
    rw [hh]
    exact (hFm.comp measurable_fst).mul
      (Measurable.ite (measurableSet_avoid1 R hR) measurable_const measurable_const)
  have hint : Integrable h (unitSquareMeasure.prod (unitSquarePi m)) := by
    refine (hFi.comp_fst (unitSquarePi m)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [hh, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_nonneg (hF0 x.1), hF0 x.1]
  have hterm : ∀ a : Fin (m + 1),
      (fun q : Fin (m + 1) → Pt => if ∀ c, c ≠ a → q c ∉ R (q a) then F (q a) else 0) =
        fun q => h (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Pt) a q) := by
    intro a
    funext q
    have hiff : (∀ c, c ≠ a → q c ∉ R (q a)) ↔ ∀ i, q (a.succAbove i) ∉ R (q a) := by
      rw [Fin.forall_iff_succAbove a]
      simp [Fin.succAbove_ne]
    rw [hh]
    show _ = F (q a) * (if ∀ i, q (a.succAbove i) ∉ R (q a) then (1 : ℝ) else 0)
    by_cases hc : ∀ c, c ≠ a → q c ∉ R (q a)
    · rw [if_pos hc, if_pos (hiff.1 hc), mul_one]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h')), mul_zero]
  have hI : ∀ a : Fin (m + 1),
      Integrable (fun q : Fin (m + 1) → Pt => if ∀ c, c ≠ a → q c ∉ R (q a) then F (q a) else 0)
        (unitSquarePi (m + 1)) := by
    intro a
    rw [hterm a]
    exact ((peel1 m a).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Pt) a).measurableEmbedding).2 hint
  rw [integral_finsetSum _ (fun a _ => hI a)]
  have hE : ∀ a : Fin (m + 1),
      ∫ q, (if ∀ c, c ≠ a → q c ∉ R (q a) then F (q a) else 0) ∂(unitSquarePi (m + 1)) =
      ∫ u, F u * (1 - unitSquareMeasure.real (R u)) ^ m ∂unitSquareMeasure := by
    intro a
    rw [hterm a, (peel1 m a).integral_comp' h, integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hRu : MeasurableSet (R u) := measurable_prodMk_left hR
    simp only [hh]
    rw [integral_const_mul, avoid_inner m hRu]
  rw [Finset.sum_congr rfl (fun a _ => hE a)]
  simp

/-- **F1, labelled pairs.**  `E Σ_{a≠b} F(q_a,q_b) 1[∀ c ∉ {a,b}, q_c ∉ R(q_a,q_b)]
= n (n-1) ∫∫ F(u,v) (1 - μ R(u,v))^{n-2}`.  Peel two coordinates (twice
`measurePreserving_piFinSuccAbove`). -/
theorem expect_pair_avoid (n : ℕ) (hn : 2 ≤ n) (F : Pt → Pt → ℝ) (R : Pt → Pt → Set Pt)
    (hFm : Measurable (Function.uncurry F)) (hF0 : ∀ u v, 0 ≤ F u v)
    (hFi : Integrable (Function.uncurry F) (unitSquareMeasure.prod unitSquareMeasure))
    (hR : MeasurableSet {x : Pt × Pt × Pt | x.2.2 ∈ R x.1 x.2.1}) :
    ∫ q, (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → q c ∉ R (q a) (q b) then F (q a) (q b) else 0)
        ∂(unitSquarePi n) =
      n * (n - 1) * ∫ u, ∫ v, F u v * (1 - unitSquareMeasure.real (R u v)) ^ (n - 2)
        ∂unitSquareMeasure ∂unitSquareMeasure := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : (Pt × Pt) × (Fin m → Pt) → ℝ,
      h = fun x => F x.1.1 x.1.2 * (if ∀ i, x.2 i ∉ R x.1.1 x.1.2 then (1 : ℝ) else 0) :=
    ⟨_, rfl⟩
  have hmeas : Measurable h := by
    rw [hh]
    exact (hFm.comp measurable_fst).mul
      (Measurable.ite (measurableSet_avoid2 R hR) measurable_const measurable_const)
  have hint : Integrable h ((unitSquareMeasure.prod unitSquareMeasure).prod (unitSquarePi m)) := by
    refine (hFi.comp_fst (unitSquarePi m)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [hh, Real.norm_eq_abs]
    have := hF0 x.1.1 x.1.2
    split_ifs <;> simp [abs_of_nonneg this, this, Function.uncurry]
  have hterm : ∀ (a : Fin (m + 2)) (b' : Fin (m + 1)) (q : Fin (m + 2) → Pt),
      (if a ≠ a.succAbove b' ∧ ∀ c, c ≠ a → c ≠ a.succAbove b' → q c ∉ R (q a) (q (a.succAbove b'))
        then F (q a) (q (a.succAbove b')) else 0) = h (peel2 m a b' q) := by
    intro a b' q
    rw [hh, peel2_apply]
    show _ = F (q a) (q (a.succAbove b')) *
      (if ∀ i, q (a.succAbove (b'.succAbove i)) ∉ R (q a) (q (a.succAbove b')) then (1 : ℝ) else 0)
    have hne : a ≠ a.succAbove b' := (Fin.succAbove_ne a b').symm
    have hiff : (∀ c, c ≠ a → c ≠ a.succAbove b' → q c ∉ R (q a) (q (a.succAbove b'))) ↔
        ∀ i, q (a.succAbove (b'.succAbove i)) ∉ R (q a) (q (a.succAbove b')) := by
      rw [Fin.forall_iff_succAbove a]
      simp only [ne_eq, not_true_eq_false, false_implies, true_and, Fin.succAbove_ne,
        not_false_eq_true, forall_const, a.succAbove_right_inj]
      rw [Fin.forall_iff_succAbove b']
      simp [Fin.succAbove_ne]
    by_cases hc : ∀ c, c ≠ a → c ≠ a.succAbove b' → q c ∉ R (q a) (q (a.succAbove b'))
    · rw [if_pos ⟨hne, hc⟩, if_pos (hiff.1 hc), mul_one]
    · rw [if_neg (fun h' => hc h'.2), if_neg (fun h' => hc (hiff.2 h')), mul_zero]
  have hI : ∀ a b : Fin (m + 2),
      Integrable (fun q : Fin (m + 2) → Pt =>
        if a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → q c ∉ R (q a) (q b) then F (q a) (q b) else 0)
        (unitSquarePi (m + 2)) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simpa using integrable_zero _ _ _
    · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
      have : (fun q : Fin (m + 2) → Pt =>
        if a ≠ a.succAbove b' ∧ ∀ c, c ≠ a → c ≠ a.succAbove b' →
          q c ∉ R (q a) (q (a.succAbove b')) then F (q a) (q (a.succAbove b')) else 0) =
          fun q => h (peel2 m a b' q) := funext (hterm a b')
      rw [this]
      exact ((peel2_mp m a b').integrable_comp_emb (peel2 m a b').measurableEmbedding).2 hint
  have hmeasW : Measurable fun p : Pt × Pt => unitSquareMeasure.real (R p.1 p.2) := by
    have hS : MeasurableSet {x : (Pt × Pt) × Pt | x.2 ∈ R x.1.1 x.1.2} :=
      (measurable_fst.comp measurable_fst |>.prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hR
    exact (measurable_measure_prodMk_left (ν := unitSquareMeasure) hS).ennreal_toReal
  set I : ℝ := ∫ u, ∫ v, F u v * (1 - unitSquareMeasure.real (R u v)) ^ m ∂unitSquareMeasure
    ∂unitSquareMeasure with hIdef
  have hgint : Integrable (fun p : Pt × Pt =>
      F p.1 p.2 * (1 - unitSquareMeasure.real (R p.1 p.2)) ^ m)
      (unitSquareMeasure.prod unitSquareMeasure) := by
    refine hFi.mono' ((hFm.mul ((measurable_const.sub hmeasW).pow_const m)).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    have h0 : 0 ≤ unitSquareMeasure.real (R p.1 p.2) := measureReal_nonneg
    have h1 : unitSquareMeasure.real (R p.1 p.2) ≤ 1 := measureReal_le_one
    have hp : (1 - unitSquareMeasure.real (R p.1 p.2)) ^ m ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hp0 : 0 ≤ (1 - unitSquareMeasure.real (R p.1 p.2)) ^ m := pow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 _ _) hp0)]
    simpa [Function.uncurry] using mul_le_of_le_one_right (hF0 p.1 p.2) hp
  have hV : ∀ a b : Fin (m + 2),
      ∫ q, (if a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → q c ∉ R (q a) (q b) then F (q a) (q b) else 0)
        ∂(unitSquarePi (m + 2)) = if a ≠ b then I else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_pos hab]
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
      have : (fun q : Fin (m + 2) → Pt =>
        if a ≠ a.succAbove b' ∧ ∀ c, c ≠ a → c ≠ a.succAbove b' →
          q c ∉ R (q a) (q (a.succAbove b')) then F (q a) (q (a.succAbove b')) else 0) =
          fun q => h (peel2 m a b' q) := funext (hterm a b')
      rw [this, (peel2_mp m a b').integral_comp' h, integral_prod _ hint]
      have h2 : ∀ p : Pt × Pt, ∫ r, h (p, r) ∂(unitSquarePi m) =
          F p.1 p.2 * (1 - unitSquareMeasure.real (R p.1 p.2)) ^ m := by
        intro p
        have hRp : MeasurableSet (R p.1 p.2) :=
          measurable_prodMk_left (measurable_prodMk_left hR)
        rw [hh]
        simp only
        rw [integral_const_mul, avoid_inner m hRp]
      simp_rw [h2]
      rw [integral_prod _ hgint]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hI a b))]
  have hS1 : ∀ a : Fin (m + 2), ∫ q, (∑ b : Fin (m + 2),
      if a ≠ b ∧ ∀ c, c ≠ a → c ≠ b → q c ∉ R (q a) (q b) then F (q a) (q b) else 0)
        ∂(unitSquarePi (m + 2)) = ((m + 2 : ℕ) - 1 : ℝ) * I := by
    intro a
    rw [integral_finsetSum _ (fun b _ => hI a b)]
    simp_rw [hV a]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter fun b : Fin (m + 2) => a ≠ b) = Finset.univ.erase a := by
      ext b; simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
    ring
  rw [Finset.sum_congr rfl (fun a _ => hS1 a)]
  simp
  ring

/-! ## F2: region measures (strip of height `1/k` times an interval of `τ`) -/

/-! ## F2 helpers -/

/-- Band between `s` and `t` inside strip `j`. -/
def band (k j : ℕ) (s t : ℝ) : Set Pt := {z | strip k z.2 = j ∧ s < z.1 ∧ z.1 < t}

lemma strip_set_sub {k j : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (h : strip k y = j) :
    (j : ℝ) / k ≤ y ∧ y ≤ ((j : ℝ) + 1) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold strip at h
  have h1 : j ≤ ⌊(k : ℝ) * y⌋₊ := by omega
  have h2 : (j : ℝ) ≤ k * y := by
    have := (Nat.le_floor_iff (by nlinarith [hy.1] : (0:ℝ) ≤ k * y)).1 h1
    exact this
  constructor
  · rw [div_le_iff₀ hk']; linarith
  · rw [le_div_iff₀ hk']
    by_cases hf : ⌊(k : ℝ) * y⌋₊ ≤ k - 1
    · have hj : ⌊(k : ℝ) * y⌋₊ = j := by omega
      have := Nat.lt_floor_add_one ((k : ℝ) * y)
      rw [hj] at this; linarith
    · have hj : k - 1 = j := by omega
      have : (j : ℝ) + 1 = k := by
        have : ((j + 1 : ℕ) : ℝ) = k := by exact_mod_cast (by omega : j + 1 = k)
        simpa using this
      rw [this]; nlinarith [hy.2]

lemma strip_set_sup {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) {y : ℝ}
    (hy : y ∈ Set.Ioo ((j : ℝ) / k) (((j : ℝ) + 1) / k)) : strip k y = j := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨h1, h2⟩ := hy
  rw [div_lt_iff₀ hk'] at h1
  rw [lt_div_iff₀ hk'] at h2
  unfold strip
  have : ⌊(k : ℝ) * y⌋₊ = j := by
    rw [Nat.floor_eq_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) j])]
    constructor <;> linarith
  rw [this]; omega

lemma restrict_strip_set {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    (volume.restrict (Set.Icc (0:ℝ) 1)) {y : ℝ | strip k y = j} = ENNReal.ofReal (1 / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj1 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [Measure.restrict_apply' measurableSet_Icc]
  apply le_antisymm
  · calc volume ({y : ℝ | strip k y = j} ∩ Set.Icc 0 1)
        ≤ volume (Set.Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k)) := by
          apply measure_mono
          intro y hy
          exact strip_set_sub hk hy.2 hy.1
      _ = ENNReal.ofReal (1 / k) := by
          rw [Real.volume_Icc]; congr 1; field_simp; ring
  · calc ENNReal.ofReal (1 / k) = volume (Set.Ioo ((j : ℝ) / k) (((j : ℝ) + 1) / k)) := by
          rw [Real.volume_Ioo]; congr 1; field_simp; ring
      _ ≤ _ := by
          apply measure_mono
          intro y hy
          refine ⟨strip_set_sup hk hj hy, ?_, ?_⟩
          · have := hy.1
            have : 0 ≤ (j : ℝ) / k := by positivity
            linarith
          · have := hy.2
            have : ((j : ℝ) + 1) / k ≤ 1 := by rw [div_le_one hk']; exact hj1
            linarith

lemma real_prod_strip {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) (A : Set ℝ) :
    unitSquareMeasure.real (A ×ˢ {y : ℝ | strip k y = j}) =
      (volume.restrict (Set.Icc (0:ℝ) 1)).real A * (1 / k) := by
  unfold Measure.real unitSquareMeasure
  rw [Measure.prod_prod, restrict_strip_set hk hj, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma strip_set_eq (k j : ℕ) (s t : ℝ) : band k j s t = Set.Ioo s t ×ˢ {y : ℝ | strip k y = j} := by
  ext z; simp only [band, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]; tauto



theorem measure_band {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : unitSquareMeasure.real (band k j s t) = (t - s) / k := by
  rw [strip_set_eq, real_prod_strip hk hj]
  have : (volume.restrict (Set.Icc (0:ℝ) 1)).real (Set.Ioo s t) = t - s := by
    unfold Measure.real
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : Set.Ioo s t ∩ Set.Icc 0 1 = Set.Ioo s t := Set.inter_eq_left.2
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  rw [this]; ring

/-- `{strip = j, τ < t}` has measure `t / k`. -/
theorem measure_band_left {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    unitSquareMeasure.real {z : Pt | strip k z.2 = j ∧ z.1 < t} = t / k := by
  have : {z : Pt | strip k z.2 = j ∧ z.1 < t} = Set.Iio t ×ˢ {y : ℝ | strip k y = j} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Iio]; tauto
  rw [this, real_prod_strip hk hj]
  have : (volume.restrict (Set.Icc (0:ℝ) 1)).real (Set.Iio t) = t := by
    unfold Measure.real
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : Set.Iio t ∩ Set.Icc 0 1 = Set.Ico 0 t := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [this]; ring

/-- `{strip = j, τ > s}` has measure `(1 - s) / k`. -/
theorem measure_band_right {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    unitSquareMeasure.real {z : Pt | strip k z.2 = j ∧ s < z.1} = (1 - s) / k := by
  have : {z : Pt | strip k z.2 = j ∧ s < z.1} = Set.Ioi s ×ˢ {y : ℝ | strip k y = j} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioi]; tauto
  rw [this, real_prod_strip hk hj]
  have : (volume.restrict (Set.Icc (0:ℝ) 1)).real (Set.Ioi s) = 1 - s := by
    unfold Measure.real
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : Set.Ioi s ∩ Set.Icc 0 1 = Set.Ioc s 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
    rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [this]; ring

/-- `{strip = j}` has measure `1 / k`. -/
theorem measure_strip {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    unitSquareMeasure.real {z : Pt | strip k z.2 = j} = 1 / k := by
  have : {z : Pt | strip k z.2 = j} = Set.univ ×ˢ {y : ℝ | strip k y = j} := by
    ext z; simp
  rw [this, real_prod_strip hk hj]
  have : (volume.restrict (Set.Icc (0:ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real]
  rw [this]; ring

theorem measurableSet_band (k j : ℕ) (s t : ℝ) : MeasurableSet (band k j s t) := by
  unfold band
  exact ((measurable_strip k).comp measurable_snd (measurableSet_singleton j)).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))

end

end BetaStrip

end BHHLean
