import BHHLean.Dens.CellIdx

/-!
# D3(a), item 2 (C1): covering a Lebesgue-null set by few grid cells

`ν` finite on `S`, carried by a Lebesgue-null set `N`.  For every `ε > 0` there is a grid level `m`
and a set `Wc` of at most `ε m²` cells whose union carries all but `ε` of the mass of `ν`.
Convention: the PARTITION `cellSetC` of `S` (closed last cells; D3 review F1), so atoms on `x = 1`
or `y = 1` are covered (with the existing half-open `cellSet` the statement is FALSE).

Proof plan: outer regularity `U ⊇ N` open, `vol U < ε`; for `m = 2^k` let `W_m` be the cells with
`cellSetC ⊆ U`; they increase in `k` (dyadic nesting of clamped floors), cover `U ∩ S ⊇ N ∩ S` in
the limit (cell diameter `≤ 1/m` in sup norm); continuity from below; area `≤ vol U < ε`.
-/

open MeasureTheory Set

namespace BHHLean

namespace Dens

noncomputable section

/-- Half-open box of cell `c` (volume `1/m²`, pairwise disjoint). -/
def boxC (m : ℕ) (c : Fin m × Fin m) : Set Pt :=
  Ico ((c.1 : ℕ) / (m : ℝ)) (((c.1 : ℕ) + 1) / (m : ℝ)) ×ˢ
    Ico ((c.2 : ℕ) / (m : ℝ)) (((c.2 : ℕ) + 1) / (m : ℝ))

lemma idx_eq_of_mem {m : ℕ} (hm : 0 < m) {a b : ℕ} {t : ℝ}
    (ha : t ∈ Ico ((a : ℝ) / m) (((a : ℝ) + 1) / m))
    (hb : t ∈ Ico ((b : ℝ) / m) (((b : ℝ) + 1) / m)) : a = b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  rw [div_le_iff₀ hm'] at a1 b1
  rw [lt_div_iff₀ hm'] at a2 b2
  have h1 : (a : ℝ) < b + 1 := by nlinarith
  have h2 : (b : ℝ) < a + 1 := by nlinarith
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

lemma pairwise_disjoint_boxC {m : ℕ} (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint (boxC m)) := by
  intro c d hcd
  refine Set.disjoint_left.2 fun y hc hd => hcd ?_
  have e1 := idx_eq_of_mem hm hc.1 hd.1
  have e2 := idx_eq_of_mem hm hc.2 hd.2
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

lemma measurableSet_boxC (m : ℕ) (c : Fin m × Fin m) : MeasurableSet (boxC m c) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_boxC {m : ℕ} (hm : 0 < m) (c : Fin m × Fin m) :
    volume (boxC m c) = ENNReal.ofReal (1 / (m : ℝ)) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ a : ℕ, ((a : ℝ) + 1) / m - (a : ℝ) / m = 1 / m := by
    intro a; field_simp; ring
  rw [boxC, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, e, e, sq]

lemma inCell_of_mem_boxC {m : ℕ} (hm : 0 < m) {c : Fin m × Fin m} {y : Pt}
    (h : y ∈ boxC m c) : inCell m c y := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have aux : ∀ (k t : ℝ), t ∈ Ico (k / m) ((k + 1) / m) →
      |t - (k + 1 / 2) / m| ≤ 1 / (2 * m) := by
    intro k t ht
    obtain ⟨h1, h2⟩ := ht
    have e : t - (k + 1 / 2) / m = (t * m - k - 1 / 2) / m := by field_simp; ring
    have e2 : 1 / (2 * (m : ℝ)) = (1 / 2) / m := by field_simp
    rw [div_le_iff₀ hm'] at h1
    rw [lt_div_iff₀ hm'] at h2
    rw [e, e2, abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm', abs_le]
    constructor <;> linarith
  exact ⟨by simpa [cellCentre] using aux _ _ h.1, by simpa [cellCentre] using aux _ _ h.2⟩

/-- Cells whose closed square lies in `U`. -/
def goodCells (U : Set Pt) (m : ℕ) : Finset (Fin m × Fin m) :=
  open Classical in Finset.univ.filter fun c => ∀ y, inCell m c y → y ∈ U

lemma card_goodCells_le {U : Set Pt} {m : ℕ} (hm : 0 < m) :
    ((goodCells U m).card : ℝ) ≤ (m : ℝ) ^ 2 * (volume U).toReal ∨ volume U = ⊤ := by
  by_cases hU : volume U = ⊤
  · exact Or.inr hU
  left
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : (⋃ c ∈ goodCells U m, boxC m c) ⊆ U := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨c, hc, hy⟩ := hy
    have : ∀ y, inCell m c y → y ∈ U := by
      simpa [goodCells] using hc
    exact this y (inCell_of_mem_boxC hm hy)
  have hvol : volume (⋃ c ∈ goodCells U m, boxC m c) =
      ∑ c ∈ goodCells U m, volume (boxC m c) :=
    measure_biUnion_finset (fun a _ b _ hab => pairwise_disjoint_boxC hm hab)
      (fun c _ => measurableSet_boxC m c)
  have hle : ∑ c ∈ goodCells U m, volume (boxC m c) ≤ volume U := hvol ▸ measure_mono hsub
  simp only [volume_boxC hm, Finset.sum_const, nsmul_eq_mul] at hle
  have h2 := ENNReal.toReal_mono hU hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast] at h2
  have : (m : ℝ) ^ 2 * ((goodCells U m).card * (1 / (m : ℝ)) ^ 2) = (goodCells U m).card := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]

/-- **C1.** -/
theorem exists_cells_cover {ν : Measure Pt} [IsFiniteMeasure ν] {N : Set Pt}
    (hN : MeasurableSet N) (h0 : volume N = 0) (hν : ν Nᶜ = 0) (hS : ν unitSquareᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : NeZero m) (Wc : Finset (Fin m × Fin m)),
      (Wc.card : ℝ) ≤ ε * (m : ℝ) ^ 2 ∧
      ν ((⋃ c ∈ Wc, cellSetC m c)ᶜ) ≤ ENNReal.ofReal ε := by
  obtain ⟨U, hNU, hUo, hUv⟩ := N.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (by rw [h0]; exact ENNReal.ofReal_pos.2 hε)
  have hUtop : volume U ≠ ⊤ := ne_top_of_lt hUv
  have hUreal : (volume U).toReal ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUv.le
    rwa [ENNReal.toReal_ofReal hε.le] at this
  -- the complement sets
  let A : ℕ → Set Pt := fun k =>
    have : NeZero (k + 1) := ⟨by omega⟩
    (⋃ c ∈ goodCells U (k + 1), cellSetC (k + 1) c)ᶜ
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k
    have : NeZero (k + 1) := ⟨by omega⟩
    exact (Finset.measurableSet_biUnion _ fun c _ => measurableSet_cellSetC (k + 1) c).compl
  have hlim : Filter.Tendsto (fun k => ν (A k)) Filter.atTop (nhds 0) := by
    have key : Filter.Tendsto (fun k => ∫⁻ x, (A k).indicator 1 x ∂ν) Filter.atTop
        (nhds (∫⁻ _, (0 : ENNReal) ∂ν)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ENNReal))
        (fun k => (measurable_const.indicator (hAm k))) ?_ (by simp) ?_
      · intro k
        exact Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ A k <;> simp [hx, Set.indicator]
      · have h1 : ∀ᵐ x ∂ν, x ∈ N := by
          rw [ae_iff]; show ν (Nᶜ) = 0
          exact hν
        have h2 : ∀ᵐ x ∂ν, x ∈ unitSquare := by
          rw [ae_iff]; show ν (unitSquareᶜ) = 0
          exact hS
        filter_upwards [h1, h2] with x hxN hxS
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo x (hNU hxN)
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have : NeZero (k + 1) := ⟨by omega⟩
        have hx0 := inCell_cellIdx (m := k + 1) hxS
        have hgood : cellIdx (k + 1) x ∈ goodCells U (k + 1) := by
          have : ∀ y, inCell (k + 1) (cellIdx (k + 1) x) y → y ∈ U := by
            intro y hy
            apply hball
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (K : ℝ) ≤ k := by exact_mod_cast hk
              linarith
            have e : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ))
                = 1 / ((k : ℝ) + 1) := by
              push_cast; field_simp; ring
            have a1 := abs_sub_le y.1 (cellCentre (k + 1) (cellIdx (k + 1) x)).1 x.1
            have a2 := abs_sub_le y.2 (cellCentre (k + 1) (cellIdx (k + 1) x)).2 x.2
            have b1 := hy.1
            have b2 := hy.2
            have c1 := hx0.1
            have c2 := hx0.2
            rw [abs_sub_comm (cellCentre _ _).1] at a1
            rw [abs_sub_comm (cellCentre _ _).2] at a2
            refine max_lt ?_ ?_ <;> linarith
          simpa [goodCells] using this
        have : x ∉ A k := by
          simp only [A, Set.mem_compl_iff, not_not, mem_iUnion]
          exact ⟨_, hgood, hxS, rfl⟩
        simp [this, Set.indicator]
    simpa [lintegral_indicator_one (hAm _)] using key
  have hev : ∀ᶠ k in Filter.atTop, ν (A k) < ENNReal.ofReal ε :=
    hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨k, hk⟩ := hev.exists
  have : NeZero (k + 1) := ⟨by omega⟩
  refine ⟨k + 1, this, goodCells U (k + 1), ?_, hk.le⟩
  have hm : 0 < k + 1 := by omega
  rcases card_goodCells_le (U := U) hm with h | h
  · push_cast at h ⊢
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  · exact absurd h hUtop

end

end Dens

end BHHLean
