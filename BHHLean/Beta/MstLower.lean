import BHHLean.Beta.Basic
import BHHLean.Beta.Lower
import BHHLean.RandMST.Half

/-!
# Beta bounds, item 3: `β_M ≥ 1/2` by rooted charging

`N ≤ 2 MST` (`nnSum_le_two_mul_mstE`) wastes a factor 2.  Rooted version: for a connected edge set
`F` and a root `r`, every `v ≠ r` has an incident edge `{v, p v}` of `F` towards the root
(`ρ (p v) < ρ v` for the BFS distance `ρ`), `v ↦ {v, p v}` is injective on `v ≠ r` (no acyclicity
needed), and `|{v, p v}| ≥ d_v`.  So `∑_{v ≠ r} d_v ≤ connWeight F`, hence `N ≤ MST + d_r ≤ MST + √2`
on the unit square, and `E N_n/√n → 1/2` (Clark-Evans) gives `β_M ≥ 1/2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace BHHLean

namespace Beta

noncomputable section

/-- Nearest-neighbour distance `d_v` of the `v`-th point among the others, in the intrinsic
(`nnSum`) form; `0` if there is no other point. -/
def nnd {n : ℕ} (x : Fin n → Pt) (v : Fin n) : ℝ :=
  ⨅ j : {j : Fin n // j ≠ v}, euclidDist (x v) (x j)

theorem nnSum_eq_sum_nnd {n : ℕ} (x : Fin n → Pt) : nnSum x = ∑ v, nnd x v := rfl

theorem nnd_nonneg {n : ℕ} (x : Fin n → Pt) (v : Fin n) : 0 ≤ nnd x v :=
  Real.iInf_nonneg fun _ => euclidDist_nonneg _ _

/-- `d_v ≤ |x_v - x_p|` for any `p ≠ v`. -/
theorem nnd_le_edgeLen {n : ℕ} (x : Fin n → Pt) {v p : Fin n} (hp : p ≠ v) :
    nnd x v ≤ edgeLen x s(v, p) :=
  ciInf_le (⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩ :
    BddBelow (Set.range fun j : {j : Fin n // j ≠ v} => euclidDist (x v) (x j))) ⟨p, hp⟩

/-- `d_v ≤ √2` for points of the unit square (also if `v` has no neighbour: `d_v = 0`). -/
theorem nnd_le_sqrt_two {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) (v : Fin n) :
    nnd x v ≤ Real.sqrt 2 := by
  by_cases hne : Nonempty {j : Fin n // j ≠ v}
  · obtain ⟨j⟩ := hne
    exact (nnd_le_edgeLen x j.2).trans (euclidDist_le_sqrt_two (hx _) (hx _))
  · rw [not_nonempty_iff] at hne
    simp [nnd]

/-- **Parent lemma (combinatorial content).**  A connected edge set `F` and a root `r`: there is a
rank `ρ` (the graph distance to `r` in `fromEdgeSet F`) such that every `v ≠ r` has an `F`-edge
`{v, p}` to a vertex `p ≠ v` of strictly smaller rank. -/
theorem exists_decreasing_parent {ι : Type*} [Fintype ι] (F : Finset (Sym2 ι)) (hF : IsConnEdges F)
    (r : ι) : ∃ ρ : ι → ℕ, ∀ v, v ≠ r → ∃ p, p ≠ v ∧ s(v, p) ∈ F ∧ ρ p < ρ v := by
  classical
  refine ⟨fun v => (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).dist v r, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := (hF v r).exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd rfl hv
  | cons h w' =>
    rename_i p
    rw [SimpleGraph.fromEdgeSet_adj] at h
    refine ⟨p, fun e => h.2 e.symm, by simpa using h.1, ?_⟩
    have := SimpleGraph.dist_le w'
    simp only [SimpleGraph.Walk.length_cons] at hw
    show (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).dist p r <
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).dist v r
    omega

/-- **Injectivity of the parent edges (no acyclicity needed).** -/
theorem parentEdge_injOn {ι : Type*} (p : ι → ι) (ρ : ι → ℕ) (r : ι)
    (hp : ∀ v, v ≠ r → p v ≠ v ∧ ρ (p v) < ρ v) :
    Set.InjOn (fun v => s(v, p v)) {v | v ≠ r} := by
  intro u hu v hv huv
  simp only [Set.mem_setOf_eq] at hu hv
  rw [Sym2.eq_iff] at huv
  rcases huv with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have a := (hp u hu).2
    have b := (hp v hv).2
    rw [h2] at a
    rw [← h1] at b
    omega

/-- **Rooted charging.** `∑_{v ≠ r} d_v ≤ connWeight F` for a connected `F`. -/
theorem sum_nnd_erase_le_connWeight {n : ℕ} (x : Fin n → Pt) (F : Finset (Sym2 (Fin n)))
    (hF : IsConnEdges F) (r : Fin n) :
    ∑ v ∈ Finset.univ.erase r, nnd x v ≤ connWeight x F := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_decreasing_parent F hF r
  choose! p hp1 hp2 hp3 using hρ
  have hinj := parentEdge_injOn p ρ r (fun v hv => ⟨hp1 v hv, hp3 v hv⟩)
  calc ∑ v ∈ Finset.univ.erase r, nnd x v
      ≤ ∑ v ∈ Finset.univ.erase r, edgeLen x s(v, p v) :=
        Finset.sum_le_sum fun v hv => nnd_le_edgeLen x (hp1 v (Finset.ne_of_mem_erase hv))
    _ = ∑ e ∈ (Finset.univ.erase r).image (fun v => s(v, p v)), edgeLen x e := by
        rw [Finset.sum_image]
        intro u hu v hv huv
        exact hinj (by simpa using hu) (by simpa using hv) huv
    _ ≤ connWeight x F := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => edgeLen_nonneg x e
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
        exact hp2 v (Finset.ne_of_mem_erase hv)

/-- **`N - d_r ≤ MST`** for every root `r`. -/
theorem nnSum_sub_nnd_le_mstE {n : ℕ} (x : Fin n → Pt) (r : Fin n) :
    nnSum x - nnd x r ≤ mstE x := by
  obtain ⟨T, hT, hw⟩ := exists_isConnEdges_eq_mstOn x
  rw [← mstOn_eq_mstE, ← hw]
  have := sum_nnd_erase_le_connWeight x T hT r
  rw [nnSum_eq_sum_nnd, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  linarith

/-- **`N ≤ MST + √2`** on the unit square (all `n`; `n = 0` trivial). -/
theorem nnSum_le_mstE_add_sqrt_two {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    nnSum x ≤ mstE x + Real.sqrt 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : nnSum x = 0 := by simp [nnSum]
    rw [this]; linarith [mstE_nonneg x, Real.sqrt_nonneg 2]
  · have h1 := nnSum_sub_nnd_le_mstE x ⟨0, hn⟩
    have h2 := nnd_le_sqrt_two x hx ⟨0, hn⟩
    linarith

/-- `E N_n ≤ E M_n + √2`. -/
theorem integral_nnSum_le_expectedMST_add (n : ℕ) :
    ∫ x, nnSum x ∂(unitSquarePi n) ≤ expectedMST n + Real.sqrt 2 := by
  have hI := ((memLp_nnSum n).integrable (by norm_num)).mono_measure (le_refl _)
  have : ∫ x, nnSum x ∂(unitSquarePi n) ≤ ∫ x, (mstE x + Real.sqrt 2) ∂(unitSquarePi n) :=
    integral_mono_ae hI ((integrable_mstE n).add (integrable_const (Real.sqrt 2)))
    ((ae_mem_unitSquare_pi n).mono fun x hx => by
      simpa using nnSum_le_mstE_add_sqrt_two x hx)
  rw [integral_add (integrable_mstE n) (integrable_const _)] at this
  simpa [expectedMST] using this

/-- **`β_M ≥ 1/2`** for any limit of `E M_n/√n` (Clark-Evans; `√2/√n → 0`). -/
theorem half_le_of_tendsto_mst {β : ℝ}
    (h : Tendsto (fun n : ℕ => expectedMST n / Real.sqrt n) atTop (𝓝 β)) : 1 / 2 ≤ β := by
  have h0 : Tendsto (fun n : ℕ => Real.sqrt 2 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := h.add h0
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto tendsto_expectation_nnSum h1 (Eventually.of_forall fun n => ?_)
  show _ ≤ _ / _ + _ / _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (integral_nnSum_le_expectedMST_add n) (Real.sqrt_nonneg _)

/-- **`β_M ≥ 1/2`** for the random-MST constant (strip-free). -/
theorem half_le_of_isMSTConstant {β : ℝ} (h : IsMSTConstant β) : 1 / 2 ≤ β :=
  half_le_of_tendsto_mst (tendsto_expectedMST_of_isMSTConstant h)

end

end Beta

end BHHLean
