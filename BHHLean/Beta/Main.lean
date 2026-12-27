import BHHLean.Beta.Insert
import BHHLean.Beta.MstLower
import BHHLean.Beta.Second

/-!
# Beta bounds: final statements (glue only, no `sorry` in this file)

* BHH (TSP): `5/8 ≤ β ≤ 2` for every `IsBHHConstant β`, via `Lower` (`1/2`), `Second` (`5/8`) and
  `Insert` (`2`); the upper bound does not depend on the ported strip lemma.
* Random MST: `1/2 ≤ β_M ≤ 1` for every `IsMSTConstant β_M` (`MstLower`, `Insert`).
* Steiner: `5/16 ≤ β_S ≤ 1` for every `IsSteinerConstant β_S`: lower from `β_T/2` (existing
  comparison) with `β_T ≥ 5/8`; upper from `S ≤ MST` (`steinerOn_le_mstOn`) and `β_M ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Beta

noncomputable section

/-- **TSP constant, improved range.** -/
theorem bhh_bounds {β : ℝ} (h : IsBHHConstant β) : 5 / 8 ≤ β ∧ β ≤ 2 :=
  ⟨five_eighths_le_of_tendsto (tendsto_expectedTourLength_of_isBHHConstant h),
    le_two_of_isBHHConstant h⟩

/-- **MST constant, improved range.** -/
theorem mst_bounds {β : ℝ} (h : IsMSTConstant β) : 1 / 2 ≤ β ∧ β ≤ 1 :=
  ⟨half_le_of_isMSTConstant h, le_one_of_isMSTConstant h⟩

/-- Pathwise `S ≤ MST` (a Steiner tree with no extra points is a spanning tree). -/
theorem steinerLen_le_mstE {n : ℕ} (x : Fin n → Pt) : Steiner.steinerLen x ≤ mstE x :=
  (Steiner.steinerOn_le_mstOn x).trans (Steiner.mstOn_fin x).le

/-- `β_S ≤ β_M`. -/
theorem steinerConstant_le_mstConstant {βS βM : ℝ} (hS : Steiner.IsSteinerConstant βS)
    (hM : IsMSTConstant βM) : βS ≤ βM := by
  obtain ⟨hm, hi, hl⟩ := exists_iid_uniform_sequence
  have h1 := hS (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  have h2 := hM (ℕ → Pt) unitSquareInf (fun i ω => ω i) hm hi hl
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  exact le_of_tendsto_of_tendsto hω1 hω2 (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (steinerLen_le_mstE _) (Real.sqrt_nonneg _))

/-- **Steiner constant, improved range.** -/
theorem steiner_bounds {β : ℝ} (hS : Steiner.IsSteinerConstant β) : 5 / 16 ≤ β ∧ β ≤ 1 := by
  obtain ⟨βT, -, hT, -⟩ := bhh_existence_free
  obtain ⟨βM, -, hM, -⟩ := randMST_ae_L2
  have h1 := (bhh_bounds hT).1
  have h2 := (Steiner.steinerConstant_comparison hS hT).1
  have h3 := (mst_bounds hM).2
  have h4 := steinerConstant_le_mstConstant hS hM
  constructor <;> linarith

/-- **Existence with the improved range** (strip-free): the BHH constant exists in `[5/8, 2]`. -/
theorem bhh_existence_improved :
    ∃ β : ℝ, 5 / 8 ≤ β ∧ β ≤ 2 ∧ IsBHHConstant β ∧ IsBHHConstantL2 β := by
  obtain ⟨β, -, h, hL2⟩ := bhh_existence_free
  exact ⟨β, (bhh_bounds h).1, (bhh_bounds h).2, h, hL2⟩

/-- **MST constant with the improved range**, and the comparison with every BHH constant. -/
theorem randMST_improved :
    ∃ β : ℝ, 1 / 2 ≤ β ∧ β ≤ 1 ∧ IsMSTConstant β ∧ IsMSTConstantL2 β ∧
      ∀ βT : ℝ, IsBHHConstant βT → βT / 2 ≤ β ∧ β ≤ βT := by
  obtain ⟨β, -, hae, hL2⟩ := randMST_ae_L2
  exact ⟨β, (mst_bounds hae).1, (mst_bounds hae).2, hae, hL2,
    fun _ h => mstConstant_tsp_bounds hae h⟩

/-- **Steiner constant with the improved range.** -/
theorem steiner_improved :
    ∃ β : ℝ, 5 / 16 ≤ β ∧ β ≤ 1 ∧ Steiner.IsSteinerConstant β ∧ Steiner.IsSteinerConstantL2 β ∧
      ∀ βT : ℝ, IsBHHConstant βT → βT / 2 ≤ β ∧ β ≤ βT := by
  obtain ⟨β, -, hlim⟩ := exists_tendsto_expectedSteiner_div_sqrt_free
  have hA : Steiner.IsSteinerConstant β := by
    intro Ω _ P _ X hX hind hlaw
    exact Steiner.ae_tendsto_of_expectation_limit_steiner hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  have hL2 : Steiner.IsSteinerConstantL2 β := by
    intro Ω _ P _ X hX hind hlaw
    exact Steiner.tendsto_L2_of_expectation_limit_steiner hlim P X hX hind
      (fun i => (hlaw i).trans unitSquareMeasure_eq_restrict.symm)
  exact ⟨β, (steiner_bounds hA).1, (steiner_bounds hA).2, hA, hL2,
    fun _ h => Steiner.steinerConstant_comparison hA h⟩

end

end Beta

end BHHLean
