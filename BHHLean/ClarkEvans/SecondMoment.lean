import BHHLean.ClarkEvans.Defs

/-!
# Clark–Evans, second-neighbour moment L3 (C1 §2.3, §4 `SecondMoment`)

`E d₂(z; y)² ≤ 48/k` for `z, y₁..y_k` iid uniform, `k ≥ 2`.  Split the `k = a + b` points into two
halves (`a = ⌊k/2⌋`); two distinct points realise `d(z; y_A)` and `d(z; y_B)`, so
`d₂ ≤ max(d(z; y_A), d(z; y_B))`; the marginals of the iid law are iid, so existing P1
(`integral_nnDistTo_sq_le`, constant 8) gives `8/a + 8/b ≤ 48/k` (`a ≥ k/3`).  No new tail analysis.
-/

open MeasureTheory

namespace BHHLean

noncomputable section

/-- Peeling for `d₂` (same proof as `integral_nnDist_eq`): the second-neighbour distance of `xⱼ` to
the rest has the law of `d₂(z; y)` under `nnLaw n`. -/
theorem integral_nn2To_sq_peel (n : ℕ) (j : Fin (n + 1)) :
    ∫ x, nn2To (x j) (x ∘ j.succAbove) ^ 2 ∂(unitSquarePi (n + 1)) =
      ∫ p, nn2To p.1 p.2 ^ 2 ∂(nnLaw n) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitSquareMeasure) j
  exact hmp.integral_comp' (g := fun q : Pt × (Fin n → Pt) => nn2To q.1 q.2 ^ 2)

/-- Deterministic split: `d₂² ≤ d(z; y_A)² + d(z; y_B)²` for `y : Fin (a+b) → Pt`, `a, b ≥ 1`. -/
theorem nn2To_sq_le_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : Pt) (y : Fin (a + b) → Pt) :
    nn2To z y ^ 2 ≤
      nnDistTo z (y ∘ Fin.castAdd b) ^ 2 + nnDistTo z (y ∘ Fin.natAdd a) ^ 2 := by
  have hbdd : ∀ i : Fin (a + b), BddBelow (Set.range fun c : {c : Fin (a + b) // c ≠ i} =>
      euclidDist z (y c)) := fun i => ⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩
  have hle : nn2To z y ≤ max (nnDistTo z (y ∘ Fin.castAdd b)) (nnDistTo z (y ∘ Fin.natAdd a)) := by
    have : Nonempty (Fin (a + b)) := ⟨⟨0, by omega⟩⟩
    refine ciSup_le fun i => ?_
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · refine le_trans ?_ (le_max_right _ _)
      have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
      refine le_ciInf fun j => ?_
      refine (ciInf_le (hbdd _) ⟨Fin.natAdd a j, ?_⟩).trans le_rfl
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · refine le_trans ?_ (le_max_left _ _)
      have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
      refine le_ciInf fun j => ?_
      refine (ciInf_le (hbdd _) ⟨Fin.castAdd b j, ?_⟩).trans le_rfl
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
  have h0 := nn2To_nonneg z y
  have hA := nnDistTo_nonneg z (y ∘ Fin.castAdd b)
  have hB := nnDistTo_nonneg z (y ∘ Fin.natAdd a)
  rcases max_cases (nnDistTo z (y ∘ Fin.castAdd b)) (nnDistTo z (y ∘ Fin.natAdd a)) with h | h
  · rw [h.1] at hle; nlinarith [sq_nonneg (nnDistTo z (y ∘ Fin.natAdd a))]
  · rw [h.1] at hle; nlinarith [sq_nonneg (nnDistTo z (y ∘ Fin.castAdd b))]

/-- Joint split of the iid law into first `a` and last `b` points. -/
theorem measurePreserving_split (a b : ℕ) :
    MeasurePreserving (fun x : Fin (a + b) → Pt => (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a))
      (unitSquarePi (a + b)) ((unitSquarePi a).prod (unitSquarePi b)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (a + b) => unitSquareMeasure)
    (finSumFinEquiv (m := a) (n := b))).symm
  have h2 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : Fin a ⊕ Fin b => Pt) (fun _ => unitSquareMeasure)
  have h3 := h2.comp h1
  unfold unitSquarePi
  convert h3 using 2
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]

/-- Marginal of the first `a` points of `nnLaw (a+b)` (`measurePreserving_sumPiEquivProdPi`). -/
theorem measurePreserving_castAdd (a b : ℕ) :
    MeasurePreserving (fun p : Pt × (Fin (a + b) → Pt) => (p.1, p.2 ∘ Fin.castAdd b))
      (nnLaw (a + b)) (nnLaw a) :=
  (MeasurePreserving.id unitSquareMeasure).prod
    ((measurePreserving_fst (μ := unitSquarePi a) (ν := unitSquarePi b)).comp
      (measurePreserving_split a b))

theorem measurePreserving_natAdd (a b : ℕ) :
    MeasurePreserving (fun p : Pt × (Fin (a + b) → Pt) => (p.1, p.2 ∘ Fin.natAdd a))
      (nnLaw (a + b)) (nnLaw b) :=
  (MeasurePreserving.id unitSquareMeasure).prod
    ((measurePreserving_snd (μ := unitSquarePi a) (ν := unitSquarePi b)).comp
      (measurePreserving_split a b))

/-- Marginal of the first `a` points of `nnLaw (a+b)` (`measurePreserving_sumPiEquivProdPi`). -/
theorem map_nnLaw_castAdd (a b : ℕ) :
    (nnLaw (a + b)).map (fun p => (p.1, p.2 ∘ Fin.castAdd b)) = nnLaw a :=
  (measurePreserving_castAdd a b).map_eq

/-- Marginal of the last `b` points of `nnLaw (a+b)`. -/
theorem map_nnLaw_natAdd (a b : ℕ) :
    (nnLaw (a + b)).map (fun p => (p.1, p.2 ∘ Fin.natAdd a)) = nnLaw b :=
  (measurePreserving_natAdd a b).map_eq

theorem nn2To_le_sqrt_two {k : ℕ} {z : Pt} {y : Fin k → Pt} (hz : z ∈ unitSquare)
    (hy : ∀ i, y i ∈ unitSquare) : nn2To z y ≤ Real.sqrt 2 := by
  unfold nn2To
  refine Real.iSup_le (fun i => ?_) (Real.sqrt_nonneg _)
  by_cases hne : Nonempty {a : Fin k // a ≠ i}
  · obtain ⟨c⟩ := hne
    exact (ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩ c).trans
      (euclidDist_le_sqrt_two hz (hy _))
  · rw [not_nonempty_iff] at hne
    simp

/-- `d₂²` is integrable for `nnLaw k` (measurable, `≤ 2` a.e.). -/
theorem integrable_nn2To_sq (k : ℕ) :
    Integrable (fun p : Pt × (Fin k → Pt) => nn2To p.1 p.2 ^ 2) (nnLaw k) := by
  refine Integrable.of_bound (C := 2)
    ((measurable_nn2To k).pow_const 2).aestronglyMeasurable ?_
  have h1 : ∀ᵐ p ∂(nnLaw k), p.1 ∈ unitSquare :=
    (measurePreserving_fst (μ := unitSquareMeasure) (ν := unitSquarePi k)).quasiMeasurePreserving.ae
      ae_mem_unitSquare
  have h2 : ∀ᵐ p ∂(nnLaw k), ∀ i, p.2 i ∈ unitSquare :=
    (measurePreserving_snd (μ := unitSquareMeasure) (ν := unitSquarePi k)).quasiMeasurePreserving.ae
      (ae_mem_unitSquare_pi k)
  filter_upwards [h1, h2] with p hp1 hp2
  have := nn2To_le_sqrt_two hp1 hp2
  have h0 := nn2To_nonneg p.1 p.2
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith

/-- Split form: `E d₂² ≤ 8/a + 8/b` for `a + b` points. -/
theorem integral_nn2To_sq_le_split {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ p, nn2To p.1 p.2 ^ 2 ∂(nnLaw (a + b)) ≤ 8 / a + 8 / b := by
  have hA : Integrable (fun p : Pt × (Fin (a + b) → Pt) =>
      nnDistTo p.1 (p.2 ∘ Fin.castAdd b) ^ 2) (nnLaw (a + b)) :=
    (measurePreserving_castAdd a b).integrable_comp_of_integrable
      (g := fun q : Pt × (Fin a → Pt) => nnDistTo q.1 q.2 ^ 2) (integrable_d2_B a ha)
  have hB : Integrable (fun p : Pt × (Fin (a + b) → Pt) =>
      nnDistTo p.1 (p.2 ∘ Fin.natAdd a) ^ 2) (nnLaw (a + b)) :=
    (measurePreserving_natAdd a b).integrable_comp_of_integrable
      (g := fun q : Pt × (Fin b → Pt) => nnDistTo q.1 q.2 ^ 2) (integrable_d2_B b hb)
  calc ∫ p, nn2To p.1 p.2 ^ 2 ∂(nnLaw (a + b))
      ≤ ∫ p, (nnDistTo p.1 (p.2 ∘ Fin.castAdd b) ^ 2 + nnDistTo p.1 (p.2 ∘ Fin.natAdd a) ^ 2)
          ∂(nnLaw (a + b)) :=
        integral_mono (integrable_nn2To_sq _) (hA.add hB) fun p => nn2To_sq_le_add ha hb _ _
    _ = ∫ q, nnDistTo q.1 q.2 ^ 2 ∂(nnLaw a) + ∫ q, nnDistTo q.1 q.2 ^ 2 ∂(nnLaw b) := by
        rw [integral_add hA hB]
        congr 1
        · have h := integral_map (μ := nnLaw (a + b)) (measurePreserving_castAdd a b).measurable.aemeasurable
            (f := fun q : Pt × (Fin a → Pt) => nnDistTo q.1 q.2 ^ 2)
            ((measurable_nnDistTo a).pow_const 2).aestronglyMeasurable
          rw [(measurePreserving_castAdd a b).map_eq] at h
          exact h.symm
        · have h := integral_map (μ := nnLaw (a + b)) (measurePreserving_natAdd a b).measurable.aemeasurable
            (f := fun q : Pt × (Fin b → Pt) => nnDistTo q.1 q.2 ^ 2)
            ((measurable_nnDistTo b).pow_const 2).aestronglyMeasurable
          rw [(measurePreserving_natAdd a b).map_eq] at h
          exact h.symm
    _ ≤ 8 / a + 8 / b := add_le_add (integral_d2_le_B a ha) (integral_d2_le_B b hb)

/-- **L3.** `k ≥ 2`: `E d₂(z; y₁..y_k)² ≤ 48/k` for `(z, y) ∼ nnLaw k`. -/
theorem integral_nn2To_sq_le (k : ℕ) (hk : 2 ≤ k) :
    ∫ p, nn2To p.1 p.2 ^ 2 ∂(nnLaw k) ≤ 48 / k := by
  obtain ⟨a, b, ha, hab, hba, rfl⟩ : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ 2 * a ∧ k = a + b :=
    ⟨k / 2, k - k / 2, by omega, by omega, by omega, by omega⟩
  have hb1 : 1 ≤ b := by omega
  refine (integral_nn2To_sq_le_split (a := a) (b := b) ha hb1).trans ?_
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hba' : (b : ℝ) ≤ 2 * a := by exact_mod_cast hba
  push_cast
  have hb' : (0 : ℝ) < b := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_pos (show (0:ℝ) < a by linarith) hb']

end

end BHHLean
