import BHHLean.Growth

/-!
# Auxiliary lemmas for `Stratify` (prover A): law of a cell count under a product measure.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BHHLean

noncomputable section

/-- Law of the number of coordinates equal to `j` among `n` iid draws from `ν` is `Bin(n, ν {j})`. -/
lemma map_card_pi_eq_binomial {α : Type*} [MeasurableSpace α] [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] (j : α)
    (p : unitInterval) (hp : ν {j} = ENNReal.ofReal p) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ν).map (fun J : Fin n → α => Fintype.card {i // J i = j}) =
      binomial n p := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k), binomial_singleton]
  let box : Finset (Fin n) → Set (Fin n → α) := fun S =>
    Set.pi Set.univ (fun i => if i ∈ S then {j} else {j}ᶜ)
  have hset : (fun J : Fin n → α => Fintype.card {i // J i = j}) ⁻¹' {k} =
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, box S := by
    ext J
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exists_prop, box, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h
      refine ⟨Finset.univ.filter (fun i => J i = j), ?_, ?_⟩
      · rw [← h, Fintype.card_subtype]
      · intro i; by_cases hi : J i = j <;> simp [hi]
    · rintro ⟨S, hS, hJ⟩
      have : Finset.univ.filter (fun i => J i = j) = S := by
        ext i
        have := hJ i
        by_cases hi : i ∈ S <;> simp_all
      rw [Fintype.card_subtype, this, hS]
  have hbox : ∀ S, MeasurableSet (box S) := fun S =>
    MeasurableSet.univ_pi fun i => by
      by_cases hi : i ∈ S <;> simp [hi, measurableSet_singleton]
  rw [hset, measure_biUnion_finset]
  · have hb : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Measure.pi fun _ : Fin n => ν) (box S) =
          ENNReal.ofReal p ^ k * ENNReal.ofReal (1 - p) ^ (n - k) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      simp only [box]
      rw [Measure.pi_pi]
      have h1 : ν {j}ᶜ = ENNReal.ofReal (1 - p) := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton j), hp]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p.2.1]
      have : ∀ i : Fin n, ν (if i ∈ S then {j} else {j}ᶜ) =
          if i ∈ S then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
        intro i; by_cases hi : i ∈ S <;> simp [hi, hp, h1]
      simp_rw [this]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      · simp [Finset.filter_mem_eq_inter, hS.2]
      · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        simp [Finset.filter_mem_eq_inter, hS.2]
    rw [Finset.sum_congr rfl hb, Finset.sum_const, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hq0 : (0 : ℝ) ≤ 1 - p := by have := p.2.2; linarith
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow hq0, ENNReal.ofReal_natCast]
    ring
  · intro S _ T _ hST
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro J hS hT
    simp only [box, Set.mem_pi, Set.mem_univ, forall_true_left] at hS hT
    apply hST
    ext i
    have h1 := hS i
    have h2 := hT i
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ T <;> simp_all
  · intro S _; exact hbox S

end

end BHHLean
