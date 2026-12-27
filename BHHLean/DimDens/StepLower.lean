import BHHLean.DimDens.StepUpper
import BHHLean.DimDens.SeparatedSuper
import BHHLean.Dens.FutureAux_SB

/-!
# D-step⁻_d: lower half for step densities (X1 §2.6)

Fork of `Dens.FutureAux_F2LS`, `FutureAux_SB`, `FutureAux_F2LSG` and the `D-step⁻` part of `Dens.Future`.
`x_i = (J_i + Z_i)/m`, `η ∈ (0,1/2)`, core `Z ∈ [η,1-η]^d` (`coreSetD`), `R` = number of non-core
points (a function of `Z` only), `E R = n (1 - (1-2η)^d) ≤ 2 d η n` (Bernoulli).
* `sep_coreD`: core points of different cells are `≥ 2η/m` apart (they differ in some coordinate by
  `≥ 2η/m`; Euclid `≥` coordinate gap, `Dim.abs_sub_le_euclidDist`).
* `sum_TL_le_D` (deterministic, any `J`, `Z`; cells `s = 1/m`, `M = m^d`, `γ = 2η/m`):
  `∑ⱼ L(x^j) ≤ ∑ⱼ [L(V_j) + L(ring_j) + 2√d/m] ≤ ∑ⱼ L(V_j) + c_S R^α + 2√d m^(d-1)`
  (strip per cell scaled by `1/m`, `∑ⱼ R_j^α ≤ m R^α` power mean), `≤ L(x) + c_S R^α + C_d m^(d-1) η^(1-d)`
  (SA, G1), `C_d = 3√d + 2 d^(d/2)/(d-1)`.
* `lawTourD_stepMeasureD_ge`: expectation wrapper (S1, `E R^α ≤ (2 d η n)^α`).
* `integral_rpow_binomial_ge`: `E N^α ≥ (np)^α - 1`, from `g(u) = 1 + α(u-1) - u^α ≤ (u-1)²` (`u ≥ 0`),
  `u = N/μ`, `Var N ≤ μ`; trivial if `μ ≤ 1`.
* `liminf_stepD_ge`: `liminf a_ν(n)/n^α ≥ β S_m` (take `ε ≤ β`, then `ε, η → 0` with `n → ∞` first;
  `m^(d-1) η^(1-d)/n^α → 0` as `α > 0`).
D-SA enters as the hypothesis `SepSuperD d` (universe 0, avoids universe trouble in the expectation).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace BHHLean

namespace DimDens

noncomputable section

variable {d : ℕ}

/-- D-SA at universe 0, as a hypothesis (statement of `sum_tour_le_tour_add_of_separated`). -/
def SepSuperD (d : ℕ) : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (y : ι → Dim.Pt d) (c : ι → κ) {s γ : ℝ}, 0 ≤ s → 0 < γ →
    (∀ k : κ, ∃ a : Dim.Pt d, ∀ i, c i = k → ∀ j, y i j ∈ Icc (a j) (a j + s)) →
    (∀ i j, c i ≠ c j → γ ≤ Dim.euclidDist (y i) (y j)) →
    ∑ k : κ, Dim.euclidTourLengthOn (fun i : {i // c i = k} => y i) ≤
      Dim.euclidTourLengthOn y +
        2 ^ d * Real.sqrt d ^ d / ((d : ℝ) - 1) * s ^ d * (Fintype.card κ : ℝ) / γ ^ (d - 1) +
          Real.sqrt d * s * (Fintype.card κ : ℝ)

/-- The ring constant `C_d = 3√d + 2 d^(d/2)/(d-1)`. -/
def ringConstD (d : ℕ) : ℝ := 3 * Real.sqrt d + 2 * Real.sqrt d ^ d / ((d : ℝ) - 1)

/-- The core `[η, 1-η]^d`. -/
def coreSetD (d : ℕ) (η : ℝ) : Set (Dim.Pt d) := Set.univ.pi fun _ => Icc η (1 - η)

theorem measurableSet_coreSetD (η : ℝ) : MeasurableSet (coreSetD d η) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem abs_sub_le_euclidDist' (a b : Dim.Pt d) (i : Fin d) : |a i - b i| ≤ Dim.euclidDist a b := by
  unfold Dim.euclidDist Dim.sqDist
  apply Real.abs_le_sqrt
  calc (a i - b i) ^ 2 = ∑ j ∈ {i}, (a j - b j) ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun _ _ _ => sq_nonneg _)

/-- Core points of different cells are `≥ 2η/m` apart. -/
theorem sep_coreD (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η)
    {J J' : Fin d → Fin m} (hJ : J ≠ J') {Z Z' : Dim.Pt d} (hZ : Z ∈ coreSetD d η)
    (hZ' : Z' ∈ coreSetD d η) :
    2 * η / m ≤ Dim.euclidDist (Dim.cellMap d m (J, Z)) (Dim.cellMap d m (J', Z')) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hJ
  refine le_trans ?_ (abs_sub_le_euclidDist' _ _ i)
  have h1 := hZ i (Set.mem_univ i)
  have h2 := hZ' i (Set.mem_univ i)
  simp only [Dim.cellMap]
  rw [← sub_div, abs_div, abs_of_pos hm']
  apply div_le_div_of_nonneg_right _ hm'.le
  have hne : ((J i : ℕ) : ℝ) ≠ ((J' i : ℕ) : ℝ) := by
    intro h; exact hi (Fin.ext (by exact_mod_cast h))
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((J i : ℕ) : ℝ) + 1 ≤ ((J' i : ℕ) : ℝ) := by
      have : (J i : ℕ) < (J' i : ℕ) := by exact_mod_cast h
      exact_mod_cast this
    refine le_abs.2 (Or.inr ?_)
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have : ((J' i : ℕ) : ℝ) + 1 ≤ ((J i : ℕ) : ℝ) := by
      have : (J' i : ℕ) < (J i : ℕ) := by exact_mod_cast h
      exact_mod_cast this
    refine le_abs.2 (Or.inl ?_)
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- Tour length of the sub-family indexed by a finset. -/
def TLd {ι : Type*} (y : ι → Dim.Pt d) (S : Finset ι) : ℝ :=
  Dim.euclidTourLengthOn (fun i : S => y i)

theorem TLd_nonneg {ι : Type*} (y : ι → Dim.Pt d) (S : Finset ι) : 0 ≤ TLd y S := by
  unfold TLd Dim.euclidTourLengthOn; exact Dim.euclidTourLength_nonneg _

theorem tourOn_comp_leD {ι κ : Type*} [Fintype ι] [Fintype κ] (y : ι → Dim.Pt d) (g : κ → ι)
    (hg : Function.Injective g) :
    Dim.euclidTourLengthOn (y ∘ g) ≤ Dim.euclidTourLengthOn y := by
  unfold Dim.euclidTourLengthOn
  set eι := Fintype.equivFin ι
  set eκ := Fintype.equivFin κ
  have hf : Function.Injective (fun k : Fin (Fintype.card κ) => eι (g (eκ.symm k))) := by
    intro a b h
    have := eι.injective h
    exact eκ.symm.injective (hg this)
  have := Dim.euclidTourLength_comp_le (fun k : Fin (Fintype.card ι) => y (eι.symm k)) _ hf
  simpa [Function.comp_def] using this

theorem TLd_mono {ι : Type*} (y : ι → Dim.Pt d) {S S' : Finset ι} (h : S ⊆ S') :
    TLd y S ≤ TLd y S' := by
  unfold TLd
  exact tourOn_comp_leD (fun i : S' => y i) (fun a : S => (⟨a.1, h a.2⟩ : S'))
    (fun a b hab => Subtype.ext (Subtype.mk.inj hab))

theorem TLd_le_card (hd : 2 ≤ d) {ι : Type*} (y : ι → Dim.Pt d) (S : Finset ι)
    (hy : ∀ i ∈ S, y i ∈ Dim.unitCube d) :
    TLd y S ≤ Dim.stripConst d * (S.card : ℝ) ^ Dim.alpha d := by
  unfold TLd Dim.euclidTourLengthOn
  have := Dim.euclidTourLength_unitCube_le hd
    (fun k : Fin (Fintype.card S) => y ((Fintype.equivFin S).symm k))
    (fun k => hy _ ((Fintype.equivFin S).symm k).2)
  simpa using this

theorem TLd_union {ι : Type*} [DecidableEq ι] (y : ι → Dim.Pt d) {S₁ S₂ : Finset ι}
    (hdj : Disjoint S₁ S₂) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ a ∈ S₁ ∪ S₂, ∀ b ∈ S₁ ∪ S₂, Dim.euclidDist (y a) (y b) ≤ D) :
    TLd y (S₁ ∪ S₂) ≤ TLd y S₁ + TLd y S₂ + 2 * D := by
  have key : TLd y (S₁ ∪ S₂) =
      Dim.euclidTourLengthOn (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i)) := by
    unfold TLd
    have := Dim.euclidTourLengthOn_comp_equiv (Equiv.Finset.union S₁ S₂ hdj)
      (fun i : (S₁ ∪ S₂ : Finset ι) => y i)
    rw [← this]
    congr 1
    funext a
    rcases a with a | a <;> rfl
  rw [key]
  have hS1 := TLd_nonneg y S₁
  have hS2 := TLd_nonneg y S₂
  rcases isEmpty_or_nonempty S₁ with h1 | ⟨⟨i⟩⟩
  · have h0 : Dim.euclidTourLengthOn (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i)) =
        TLd y S₂ := by
      show _ = Dim.euclidTourLengthOn (fun i : S₂ => y i)
      have := Dim.euclidTourLengthOn_comp_equiv (Equiv.emptySum S₁ S₂) (fun i : S₂ => y i)
      rw [← this]
      congr 1
      funext a
      rcases a with a | a
      · exact (h1.false a).elim
      · rfl
    rw [h0]; linarith
  rcases isEmpty_or_nonempty S₂ with h2 | ⟨⟨j⟩⟩
  · have h0 : Dim.euclidTourLengthOn (Sum.elim (fun i : S₁ => y i) (fun i : S₂ => y i)) =
        TLd y S₁ := by
      show _ = Dim.euclidTourLengthOn (fun i : S₁ => y i)
      have := Dim.euclidTourLengthOn_comp_equiv (Equiv.sumEmpty S₁ S₂) (fun i : S₁ => y i)
      rw [← this]
      congr 1
      funext a
      rcases a with a | a
      · rfl
      · exact (h2.false a).elim
    rw [h0]; linarith
  have := Dim.euclidTourLengthOn_sum_le (fun i : S₁ => y i) (fun i : S₂ => y i) i j
  refine this.trans ?_
  have hdd : Dim.euclidDist ((fun i : S₁ => y i) i) ((fun i : S₂ => y i) j) ≤ D :=
    hD i.1 (Finset.mem_union_left _ i.2) j.1 (Finset.mem_union_right _ j.2)
  unfold TLd
  linarith

theorem TLd_univ {ι : Type*} [Fintype ι] (y : ι → Dim.Pt d) :
    TLd y Finset.univ = Dim.euclidTourLengthOn y := by
  unfold TLd
  exact Dim.euclidTourLengthOn_comp_equiv
    (Equiv.subtypeUnivEquiv (p := fun a : ι => a ∈ (Finset.univ : Finset ι))
      (fun a => Finset.mem_univ a)) y

theorem tourOn_cellMapD {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m)
    (z : ι → Dim.Pt d) :
    Dim.euclidTourLengthOn (fun i => Dim.cellMap d m (j, z i)) =
      (1 / (m : ℝ)) * Dim.euclidTourLengthOn z := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (fun i => Dim.cellMap d m (j, z i)) =
      fun i => (1 / (m : ℝ)) • (z i + (fun k => ((j k : ℕ) : ℝ))) := by
    funext i
    funext k
    simp only [Dim.cellMap, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  rw [this, Dim.euclidTourLengthOn_smul _ (by positivity), Dim.euclidTourLengthOn_translate]

theorem TLd_cell {ι : Type*} {m : ℕ} (hm : 0 < m) (x z : ι → Dim.Pt d) (j : Fin d → Fin m)
    (S : Finset ι) (hx : ∀ i ∈ S, x i = Dim.cellMap d m (j, z i)) :
    TLd x S = (1 / (m : ℝ)) * TLd z S := by
  unfold TLd
  rw [← tourOn_cellMapD hm j (fun i : S => z i)]
  congr 1
  funext i
  exact hx i.1 i.2

theorem euclidDist_cellMap_leD {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) {z z' : Dim.Pt d}
    (hz : z ∈ Dim.unitCube d) (hz' : z' ∈ Dim.unitCube d) :
    Dim.euclidDist (Dim.cellMap d m (j, z)) (Dim.cellMap d m (j, z')) ≤ Real.sqrt d / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Dim.euclidDist_le_sqrt_mul (Dim.cellMap d m (j, z)) (Dim.cellMap d m (j, z'))
    (δ := 1 / (m : ℝ)) (by positivity) (fun i => by
      have h1 := hz i (Set.mem_univ i)
      have h2 := hz' i (Set.mem_univ i)
      simp only [Dim.cellMap]
      rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos hm']
      rw [one_div]
      rw [div_eq_mul_inv]
      have : |z i - z' i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      simpa using mul_le_mul_of_nonneg_right this (inv_nonneg.2 hm'.le))
  calc _ ≤ _ := h
    _ = _ := by ring

theorem cellMap_mem_boxD {m : ℕ} (hm : 0 < m) (j : Fin d → Fin m) {z : Dim.Pt d}
    (hz : z ∈ Dim.unitCube d) (i : Fin d) :
    Dim.cellMap d m (j, z) i ∈ Icc (((j i : ℕ) : ℝ) / m) (((j i : ℕ) : ℝ) / m + 1 / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨a0, a1⟩ := hz i (Set.mem_univ i)
  refine ⟨?_, ?_⟩
  · show ((j i : ℕ) : ℝ) / m ≤ (((j i : ℕ) : ℝ) + z i) / m
    exact div_le_div_of_nonneg_right (by linarith) hm'.le
  · show (((j i : ℕ) : ℝ) + z i) / m ≤ ((j i : ℕ) : ℝ) / m + 1 / m
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm'.le

theorem TLd_filter_equiv {n : ℕ} {κ : Type*} [DecidableEq κ] (x : Fin n → Dim.Pt d)
    (C : Finset (Fin n)) (J : Fin n → κ) (k : κ) :
    Dim.euclidTourLengthOn (fun i : {i : C // J i.1 = k} => x i.1) =
      TLd x (C.filter (fun i => J i = k)) := by
  unfold TLd
  let e : (C.filter (fun i => J i = k)) ≃ {i : C // J i.1 = k} :=
    { toFun := fun i => ⟨⟨i.1, (Finset.mem_filter.1 i.2).1⟩, (Finset.mem_filter.1 i.2).2⟩
      invFun := fun a => ⟨a.1.1, Finset.mem_filter.2 ⟨a.1.2, a.2⟩⟩
      left_inv := fun i => rfl
      right_inv := fun a => rfl }
  exact (Dim.euclidTourLengthOn_comp_equiv e (fun i : {i : C // J i.1 = k} => x i.1)).symm

theorem TLd_filter' {n : ℕ} {κ : Type*} [DecidableEq κ] (x : Fin n → Dim.Pt d) (J : Fin n → κ)
    (k : κ) :
    TLd x (Finset.univ.filter (fun i => J i = k)) =
      Dim.euclidTourLengthOn (fun i : {i // J i = k} => x i) := by
  unfold TLd
  let e : (Finset.univ.filter (fun i => J i = k)) ≃ {i // J i = k} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  exact Dim.euclidTourLengthOn_comp_equiv e (fun i : {i // J i = k} => x i)


open scoped Classical in
theorem core_SAD (hSA : SepSuperD d) (hd : 2 ≤ d) {m n : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η)
    (J : Fin n → Fin d → Fin m) (Z : Fin n → Dim.Pt d) (hZ : ∀ i, Z i ∈ Dim.unitCube d) :
    ∑ j : Fin d → Fin m,
      TLd (fun i => Dim.cellMap d m (J i, Z i))
        ((Finset.univ.filter (fun i => Z i ∈ coreSetD d η)).filter (fun i => J i = j)) ≤
      TLd (fun i => Dim.cellMap d m (J i, Z i)) (Finset.univ.filter (fun i => Z i ∈ coreSetD d η)) +
        (2 * Real.sqrt d ^ d / ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) / η ^ (d - 1) +
          Real.sqrt d * (m : ℝ) ^ (d - 1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set x : Fin n → Dim.Pt d := fun i => Dim.cellMap d m (J i, Z i) with hx
  set C := Finset.univ.filter (fun i => Z i ∈ coreSetD d η) with hC
  have hbox : ∀ k : Fin d → Fin m, ∃ a : Dim.Pt d, ∀ i : C, J i.1 = k →
      ∀ l, x i.1 l ∈ Icc (a l) (a l + 1 / (m : ℝ)) := by
    intro k
    refine ⟨fun l => ((k l : ℕ) : ℝ) / m, fun i hi l => ?_⟩
    have := cellMap_mem_boxD hm k (hZ i.1) l
    simp only [hx, hi]
    exact this
  have hsep : ∀ i i' : C, J i.1 ≠ J i'.1 → 2 * η / m ≤ Dim.euclidDist (x i.1) (x i'.1) := by
    intro i i' h
    exact sep_coreD (by omega) hm hη h (Finset.mem_filter.1 i.2).2 (Finset.mem_filter.1 i'.2).2
  have := hSA (fun i : C => x i.1) (fun i : C => J i.1) (s := 1 / (m : ℝ)) (γ := 2 * η / m)
    (by positivity) (by positivity) hbox hsep
  have hcard : (Fintype.card (Fin d → Fin m) : ℝ) = (m : ℝ) ^ d := by
    simp
  rw [hcard] at this
  have hd1 : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2d : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hηp : 0 < η ^ (d - 1) := by positivity
  have hmp : 0 < (m : ℝ) ^ (d - 1) := by positivity
  have e1 : 2 ^ d * Real.sqrt d ^ d / ((d : ℝ) - 1) * (1 / (m : ℝ)) ^ d * (m : ℝ) ^ d /
      (2 * η / m) ^ (d - 1) =
      2 * Real.sqrt d ^ d / ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) / η ^ (d - 1) := by
    have e : (2 * η / m) ^ (d - 1) = 2 ^ (d - 1) * η ^ (d - 1) / (m : ℝ) ^ (d - 1) := by
      rw [div_pow, mul_pow]
    rw [e, h2d, one_div, inv_pow, hd1]
    field_simp
  have e2 : Real.sqrt d * (1 / (m : ℝ)) * (m : ℝ) ^ d = Real.sqrt d * (m : ℝ) ^ (d - 1) := by
    rw [hd1]; field_simp
  rw [e1, e2] at this
  have h3 : ∑ k : Fin d → Fin m, TLd x (C.filter (fun i => J i = k)) =
      ∑ k : Fin d → Fin m, Dim.euclidTourLengthOn (fun i : {i : C // J i.1 = k} => x i.1) :=
    Finset.sum_congr rfl fun k _ => (TLd_filter_equiv x C J k).symm
  have h4 : TLd x C = Dim.euclidTourLengthOn (fun i : C => x i.1) := rfl
  rw [h3, h4]
  linarith


open scoped Classical in
/-- **Pointwise ring lemma** (deterministic; any cell labels `J`, any `Z` in the cube).
`R` = number of non-core points. -/
theorem sum_tour_cells_le (hSA : SepSuperD d) (hd : 2 ≤ d) {m n : ℕ} (hm : 0 < m) {η : ℝ}
    (hη : 0 < η) (hη2 : η < 1 / 2) (J : Fin n → Fin d → Fin m) (Z : Fin n → Dim.Pt d)
    (hZ : ∀ i, Z i ∈ Dim.unitCube d) :
    ∑ j : Fin d → Fin m, Dim.euclidTourLengthOn
        (fun i : {i // J i = j} => Dim.cellMap d m (J i, Z i)) ≤
      Dim.euclidTourLength (fun i => Dim.cellMap d m (J i, Z i)) +
        Dim.stripConst d *
          ((Finset.univ.filter (fun i => Z i ∉ coreSetD d η)).card : ℝ) ^ Dim.alpha d +
        ringConstD d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hα0 : 0 < Dim.alpha d := Dim.alpha_pos hd
  set x : Fin n → Dim.Pt d := fun i => Dim.cellMap d m (J i, Z i) with hx
  set C := Finset.univ.filter (fun i => Z i ∈ coreSetD d η) with hC
  set Rs := Finset.univ.filter (fun i => Z i ∉ coreSetD d η) with hRs
  set R : ℕ := Rs.card with hR
  have hSA' := core_SAD hSA hd hm hη J Z hZ
  set cS := Dim.stripConst d with hcS
  have hcS0 : 0 < cS := Dim.stripConst_pos d
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hA : ∀ j : Fin d → Fin m,
      TLd x (Finset.univ.filter (fun i => J i = j)) ≤ TLd x (C.filter (fun i => J i = j)) +
        ((1 / (m : ℝ)) * (cS * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d) +
          2 * (Real.sqrt d / m)) := by
    intro j
    have hsplit : Finset.univ.filter (fun i => J i = j) =
        C.filter (fun i => J i = j) ∪ Rs.filter (fun i => J i = j) := by
      ext i
      simp only [hC, hRs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hdisj : Disjoint (C.filter (fun i => J i = j)) (Rs.filter (fun i => J i = j)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [hC, hRs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.1 h1.1
    have hD : ∀ a ∈ C.filter (fun i => J i = j) ∪ Rs.filter (fun i => J i = j),
        ∀ b ∈ C.filter (fun i => J i = j) ∪ Rs.filter (fun i => J i = j),
        Dim.euclidDist (x a) (x b) ≤ Real.sqrt d / m := by
      intro a ha b hb
      rw [← hsplit] at ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [hx, ha, hb]
      exact euclidDist_cellMap_leD hm j (hZ a) (hZ b)
    have hU := TLd_union x hdisj (by positivity) hD
    rw [← hsplit] at hU
    have hN : TLd x (Rs.filter (fun i => J i = j)) ≤ (1 / (m : ℝ)) *
        (cS * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d) := by
      rw [TLd_cell hm x Z j _ (fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        simp only [hx, this])]
      exact mul_le_mul_of_nonneg_left (TLd_le_card hd Z _ fun i _ => hZ i) (by positivity)
    linarith
  have hsum : ∑ j : Fin d → Fin m, TLd x (Finset.univ.filter (fun i => J i = j)) ≤
      ∑ j : Fin d → Fin m, TLd x (C.filter (fun i => J i = j)) +
        ∑ j : Fin d → Fin m, ((1 / (m : ℝ)) *
          (cS * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d) +
          2 * (Real.sqrt d / m)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hA j
  have hcnt : ∑ j : Fin d → Fin m, ((Rs.filter (fun i => J i = j)).card : ℝ) = R := by
    have := Finset.card_eq_sum_card_fiberwise (s := Rs) (t := Finset.univ) (f := J)
      (fun i _ => Finset.mem_univ _)
    rw [hR]
    exact_mod_cast this.symm
  have hCS := sum_rpow_le_card_rpow_mul hd (fun j : Fin d → Fin m => ((Rs.filter (fun i => J i = j)).card : ℝ))
    (fun _ => Nat.cast_nonneg _)
  rw [hcnt] at hCS
  have hcardm : (Fintype.card (Fin d → Fin m) : ℝ) ^ (1 / (d : ℝ)) = m := by
    have : (Fintype.card (Fin d → Fin m) : ℝ) = (m : ℝ) ^ (d : ℝ) := by
      simp [Real.rpow_natCast]
    rw [this, ← Real.rpow_mul hm'.le, mul_one_div_cancel (by exact_mod_cast (by omega : d ≠ 0)),
      Real.rpow_one]
  rw [hcardm] at hCS
  have hmd : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hconst : ∑ j : Fin d → Fin m, ((1 / (m : ℝ)) *
          (cS * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d) +
          2 * (Real.sqrt d / m)) ≤ cS * (R : ℝ) ^ Dim.alpha d + 2 * Real.sqrt d * (m : ℝ) ^ (d - 1) := by
    have e : ∑ j : Fin d → Fin m, ((1 / (m : ℝ)) *
          (cS * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d) +
          2 * (Real.sqrt d / m)) =
        (cS / (m : ℝ)) * ∑ j : Fin d → Fin m, ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d +
          (m : ℝ) ^ d * (2 * (Real.sqrt d / m)) := by
      have hj : ∀ j : Fin d → Fin m, (1 / (m : ℝ)) *
          (cS * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d) +
          2 * (Real.sqrt d / m) = (cS / (m : ℝ)) * ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d +
            2 * (Real.sqrt d / m) := by intro j; ring
      simp_rw [hj]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [e]
    have h1 : (cS / (m : ℝ)) * ∑ j : Fin d → Fin m, ((Rs.filter (fun i => J i = j)).card : ℝ) ^ Dim.alpha d ≤
        (cS / (m : ℝ)) * (m * (R : ℝ) ^ Dim.alpha d) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    have e2 : (cS / (m : ℝ)) * (m * (R : ℝ) ^ Dim.alpha d) = cS * (R : ℝ) ^ Dim.alpha d := by
      field_simp
    have e3 : (m : ℝ) ^ d * (2 * (Real.sqrt d / m)) = 2 * Real.sqrt d * (m : ℝ) ^ (d - 1) := by
      rw [hmd]; field_simp
    linarith
  have hL : TLd x C ≤ Dim.euclidTourLength x := by
    have := TLd_mono x (Finset.subset_univ C)
    rw [TLd_univ, Dim.euclidTourLengthOn_fin] at this
    exact this
  have hη1 : η ^ (d - 1) ≤ 1 := pow_le_one₀ hη.le (by linarith)
  have hηp : 0 < η ^ (d - 1) := by positivity
  have hmp : 0 < (m : ℝ) ^ (d - 1) := by positivity
  have hring : 3 * Real.sqrt d * (m : ℝ) ^ (d - 1) + 2 * Real.sqrt d ^ d / ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) / η ^ (d - 1)
      ≤ ringConstD d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) := by
    unfold ringConstD
    have : 3 * Real.sqrt d * (m : ℝ) ^ (d - 1) ≤ 3 * Real.sqrt d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) := by
      rw [le_div_iff₀ hηp]
      have : 0 ≤ 3 * Real.sqrt d * (m : ℝ) ^ (d - 1) := by positivity
      nlinarith
    have e : (3 * Real.sqrt d + 2 * Real.sqrt d ^ d / ((d : ℝ) - 1)) * (m : ℝ) ^ (d - 1) / η ^ (d - 1) =
      3 * Real.sqrt d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) +
        2 * Real.sqrt d ^ d / ((d : ℝ) - 1) * (m : ℝ) ^ (d - 1) / η ^ (d - 1) := by ring
    rw [e]; linarith
  have e5 : ∀ j : Fin d → Fin m, TLd x (Finset.univ.filter (fun i => J i = j)) =
      Dim.euclidTourLengthOn (fun i : {i : Fin n // J i = j} => Dim.cellMap d m (J i, Z i)) :=
    fun j => TLd_filter' x J j
  simp_rw [e5] at hsum
  show _ ≤ Dim.euclidTourLength x + cS * (R : ℝ) ^ Dim.alpha d + _
  linarith


/-- `u^a ≥ 1 + a(u-1) - (u-1)^2` for `u ≥ 0`, `0<a<1`. -/
theorem rpow_ge_quad {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {u : ℝ} (hu : 0 ≤ u) :
    1 + a * (u - 1) - (u - 1) ^ 2 ≤ u ^ a := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [Real.zero_rpow ha0.ne']; nlinarith
  have hup : 0 < u ^ a := Real.rpow_pos_of_pos hu a
  have hAM : (1 / u) ^ a * (1:ℝ) ^ (1 - a) ≤ a * (1 / u) + (1 - a) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted ha0.le (by linarith) (by positivity) (by norm_num)
      (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow zero_le_one hu.le, Real.one_rpow] at hAM
  -- 1/u^a ≤ a/u + 1 - a
  have h2 : 1 ≤ u ^ a * (a / u + (1 - a)) := by
    have := mul_le_mul_of_nonneg_left hAM hup.le
    rw [mul_one_div_cancel hup.ne'] at this
    have e : a * (1 / u) = a / u := by ring
    rw [e] at this
    exact this
  have hden : 0 < a / u + (1 - a) := by
    have : 0 < a / u := by positivity
    linarith
  -- u ≥ q (a + (1-a) u) , q ≤ u^a
  by_contra hcon
  push Not at hcon
  have h3 : u ^ a * (a / u + (1 - a)) < (1 + a * (u - 1) - (u - 1) ^ 2) * (a / u + (1 - a)) :=
    mul_lt_mul_of_pos_right hcon hden
  have h4 : (1 + a * (u - 1) - (u - 1) ^ 2) * (a / u + (1 - a)) ≤ 1 := by
    have e : (1 + a * (u - 1) - (u - 1) ^ 2) * (a / u + (1 - a)) =
        (1 + a * (u - 1) - (u - 1) ^ 2) * (a + (1 - a) * u) / u := by field_simp
    rw [e, div_le_one hu]
    nlinarith [mul_nonneg (sq_nonneg (u - 1)) (by nlinarith : 0 ≤ (1 - a) * u + a * a),
      sq_nonneg (u-1), mul_nonneg ha0.le (sq_nonneg (u - 1))]
  linarith

/-- Lower binomial moment: `E N^a ≥ (n p)^a - 1` for `N ∼ Bin(n, p)`, `0 < a < 1`. -/
theorem integral_rpow_binomial_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (p : unitInterval) :
    ((n : ℝ) * (p : ℝ)) ^ a - 1 ≤ ∫ k : ℕ, (k : ℝ) ^ a ∂(binomial n p) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hm0 : 0 ≤ (n : ℝ) * p := by positivity
  have hnn : 0 ≤ ∫ k : ℕ, (k : ℝ) ^ a ∂(binomial n p) :=
    integral_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hμ : (n : ℝ) * p ≤ 1
  · have : ((n : ℝ) * p) ^ a ≤ 1 := Real.rpow_le_one hm0 hμ ha0.le
    linarith
  · push Not at hμ
    have hμ0 : 0 < (n : ℝ) * p := by linarith
    set μ := (n : ℝ) * p with hμdef
    have hI : Integrable (fun k : ℕ => (k : ℝ)) (binomial n p) := integrable_binomial _
    have hI2 : Integrable (fun k : ℕ => ((k : ℝ) - μ) ^ 2) (binomial n p) := integrable_binomial _
    -- pointwise: k^a ≥ μ^a (1 + a (k/μ - 1) - (k/μ-1)^2)
    have hpt : ∀ k : ℕ, μ ^ a * (1 + a * ((k : ℝ) / μ - 1) - ((k : ℝ) / μ - 1) ^ 2) ≤ (k : ℝ) ^ a := by
      intro k
      have h := rpow_ge_quad ha0 ha1 (div_nonneg (Nat.cast_nonneg k) hμ0.le)
      rw [Real.div_rpow (Nat.cast_nonneg k) hμ0.le] at h
      have hμa : 0 < μ ^ a := Real.rpow_pos_of_pos hμ0 a
      have := mul_le_mul_of_nonneg_left h hμa.le
      rw [mul_div_cancel₀ _ hμa.ne'] at this
      exact this
    have hle : ∫ k : ℕ, μ ^ a * (1 + a * ((k : ℝ) / μ - 1) - ((k : ℝ) / μ - 1) ^ 2) ∂(binomial n p)
        ≤ ∫ k : ℕ, (k : ℝ) ^ a ∂(binomial n p) := by
      refine integral_mono ?_ (integrable_binomial _) hpt
      refine Integrable.const_mul ?_ _
      have e : ∀ k : ℕ, 1 + a * ((k : ℝ) / μ - 1) - ((k : ℝ) / μ - 1) ^ 2 =
          (1 - a) + (a / μ) * (k : ℝ) - (1 / μ ^ 2) * ((k : ℝ) - μ) ^ 2 := by
        intro k; field_simp; ring
      simp_rw [e]
      exact ((integrable_const _).add (hI.const_mul _)).sub (hI2.const_mul _)
    have hint : ∫ k : ℕ, μ ^ a * (1 + a * ((k : ℝ) / μ - 1) - ((k : ℝ) / μ - 1) ^ 2) ∂(binomial n p)
        = μ ^ a * (1 + a * ((∫ k : ℕ, (k : ℝ) ∂(binomial n p)) / μ - 1)
          - (∫ k : ℕ, ((k : ℝ) - μ) ^ 2 ∂(binomial n p)) / μ ^ 2) := by
      rw [integral_const_mul]
      congr 1
      have e : ∀ k : ℕ, 1 + a * ((k : ℝ) / μ - 1) - ((k : ℝ) / μ - 1) ^ 2 =
          (1 - a) + (a / μ) * (k : ℝ) - (1 / μ ^ 2) * ((k : ℝ) - μ) ^ 2 := by
        intro k; field_simp; ring
      simp_rw [e]
      have h1 : Integrable (fun k : ℕ => (1 - a) + a / μ * (k : ℝ)) (binomial n p) :=
        (integrable_const _).add (hI.const_mul _)
      rw [integral_sub (f := fun k : ℕ => (1 - a) + a / μ * (k : ℝ))
          (g := fun k : ℕ => 1 / μ ^ 2 * ((k : ℝ) - μ) ^ 2) h1 (hI2.const_mul _),
        integral_add (f := fun _ : ℕ => (1 - a)) (g := fun k : ℕ => a / μ * (k : ℝ))
          (integrable_const _) (hI.const_mul _), integral_const_mul, integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      field_simp
      ring
    have hmean : ∫ k : ℕ, (k : ℝ) ∂(binomial n p) = μ := Dens.integral_binomial_id n p
    have hv := Dens.integral_sq_sub_binomial_le n p
    rw [hint, hmean] at hle
    have hμa : 0 < μ ^ a := Real.rpow_pos_of_pos hμ0 a
    have hvar : (∫ k : ℕ, ((k : ℝ) - μ) ^ 2 ∂(binomial n p)) / μ ^ 2 ≤ 1 / μ := by
      rw [div_le_div_iff₀ (by positivity) hμ0]; nlinarith
    have hμ1 : μ ^ a * (1 / μ) ≤ 1 := by
      have : μ ^ a ≤ μ := by
        calc μ ^ a ≤ μ ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hμ.le ha1.le
          _ = μ := Real.rpow_one μ
      rw [mul_one_div]; exact (div_le_one hμ0).2 this
    have : μ ^ a * (1 + a * (μ / μ - 1) - (∫ k : ℕ, ((k : ℝ) - μ) ^ 2 ∂(binomial n p)) / μ ^ 2) ≥ μ ^ a - 1 := by
      rw [div_self hμ0.ne']
      have := mul_le_mul_of_nonneg_left hvar hμa.le
      nlinarith
    linarith

theorem cubeMeasure_coreSetD {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    (Dim.cubeMeasure d).real (coreSetD d η) = (1 - 2 * η) ^ d := by
  unfold coreSetD Dim.cubeMeasure
  rw [Measure.real, Measure.pi_pi]
  have : (volume.restrict (Icc (0 : ℝ) 1)) (Icc η (1 - η)) =
      ENNReal.ofReal (1 - 2 * η) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Icc_subset_Icc (by linarith) (by linarith)), Real.volume_Icc]
    congr 1; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

theorem cubeMeasure_noncoreD {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    (Dim.cubeMeasure d).real (coreSetD d η)ᶜ ≤ 2 * d * η := by
  rw [probReal_compl_eq_one_sub (measurableSet_coreSetD η), cubeMeasure_coreSetD hη hη2]
  have := one_add_mul_le_pow (a := -2 * η) (by linarith) d
  have e : (1 + -2 * η) = 1 - 2 * η := by ring
  rw [e] at this
  nlinarith

theorem integrable_stratumTourWD {m : ℕ} (hm : 0 < m) {w : (Fin d → Fin m) → ℝ}
    (hw : IsWeightD d m w) (n : ℕ) (j : Fin d → Fin m) :
    Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)))
      (Measure.pi fun _ : Fin n => cellPairWD d m w) := by
  classical
  have := isProbabilityMeasure_cellLawD hw
  have : IsProbabilityMeasure (cellPairWD d m w) := by unfold cellPairWD; infer_instance
  refine Integrable.of_bound (Dim.measurable_stratumTour j).aestronglyMeasurable
    (n * Real.sqrt d) ?_
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => cellPairWD d m w), ∀ i, (ω i).2 ∈ Dim.unitCube d := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairWD d m w) i).ae
      (p := fun q : (Fin d → Fin m) × Dim.Pt d => q.2 ∈ Dim.unitCube d) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLawD d m w) (ν := Dim.cubeMeasure d)).ae
      Dim.ae_mem_unitCube
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (by unfold Dim.euclidTourLengthOn; exact Dim.euclidTourLength_nonneg _)]
  unfold Dim.euclidTourLengthOn
  refine (Dim.euclidTourLength_le_mul_sqrt_dim _ fun k => Dim.cellMap_mem_unitCube hm _ (hω _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

theorem rpow_le_tangent {α R t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) (ht : 0 < t) :
    R ^ α ≤ (α * (R / t) + (1 - α)) * t ^ α := by
  have h : (R / t) ^ α * (1:ℝ) ^ (1 - α) ≤ α * (R / t) + (1 - α) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith) (by positivity) (by norm_num)
      (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hR ht.le] at h
  have htp : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have := mul_le_mul_of_nonneg_right h htp.le
  rwa [div_mul_cancel₀ _ htp.ne'] at this


open scoped Classical in
/-- **Ring estimate (expectation).** -/
theorem lawTourD_stepMeasureD_ge (hSA : SepSuperD d) (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m)
    {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2)
    (n : ℕ) :
    (1 / (m : ℝ)) * ∑ j : Fin d → Fin m,
        ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j))
      - Dim.stripConst d * (2 * d * η * n) ^ Dim.alpha d
      - ringConstD d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) ≤ lawTourD (stepMeasureD d m w) n := by
  have hd1 : 1 ≤ d := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hα0 : 0 < Dim.alpha d := Dim.alpha_pos hd
  have hα1 : Dim.alpha d < 1 := Dim.alpha_lt_one hd1
  have hcS0 : 0 < Dim.stripConst d := Dim.stripConst_pos d
  have hprob := isProbabilityMeasure_cellLawD hw
  have hP : IsProbabilityMeasure (cellPairWD d m w) := by unfold cellPairWD; infer_instance
  have hν := isProbabilityMeasure_stepMeasureD hw
  set P : Measure (Fin n → (Fin d → Fin m) × Dim.Pt d) :=
    Measure.pi fun _ : Fin n => cellPairWD d m w with hPdef
  have hmeas : Measurable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      fun i => Dim.cellMap d m (ω i)) :=
    measurable_pi_iff.2 fun i => (Dim.measurable_cellMap d m).comp (measurable_pi_apply i)
  have hmap := cellMap_pi_map_wD hw n
  have hνc : stepMeasureD d m w (Dim.unitCube d)ᶜ = 0 := by
    rw [stepMeasureD_eq_densD hd1 hm hw]; exact densD_compl _
  have hL : Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i))) P := by
    have : Integrable (fun x : Fin n → Dim.Pt d => Dim.euclidTourLength x)
        (Measure.map (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d => fun i => Dim.cellMap d m (ω i)) P) := by
      rw [hPdef, hmap]; exact integrable_euclidTourLength_gen _ hνc n
    exact (integrable_map_measure (Dim.measurable_euclidTourLength n).aestronglyMeasurable
      hmeas.aemeasurable).1 this
  have h1 : lawTourD (stepMeasureD d m w) n =
      ∫ ω, Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i)) ∂P := by
    unfold lawTourD
    rw [← hmap, integral_map hmeas.aemeasurable
      (Dim.measurable_euclidTourLength n).aestronglyMeasurable]
  have hF : ∀ j : Fin d → Fin m, Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i))) P :=
    fun j => integrable_stratumTourWD hm hw n j
  have hae : ∀ᵐ ω ∂P, ∀ i, (ω i).2 ∈ Dim.unitCube d := by
    rw [ae_all_iff]
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => cellPairWD d m w) i).ae
      (p := fun q : (Fin d → Fin m) × Dim.Pt d => q.2 ∈ Dim.unitCube d) ?_
    exact (Measure.quasiMeasurePreserving_snd (μ := cellLawD d m w)
      (ν := Dim.cubeMeasure d)).ae Dim.ae_mem_unitCube
  -- the number of non-core points
  let Rf : (Fin n → (Fin d → Fin m) × Dim.Pt d) → ℝ := fun ω =>
    ((Finset.univ.filter (fun i => (ω i).2 ∉ coreSetD d η)).card : ℝ)
  let A : Fin n → Set (Fin n → (Fin d → Fin m) × Dim.Pt d) := fun i => {ω | (ω i).2 ∈ (coreSetD d η)ᶜ}
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_coreSetD η).compl.preimage
      ((measurable_snd).comp (measurable_pi_apply i))
  have hRf : ∀ ω, Rf ω = ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [Rf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (ω i).2 ∈ coreSetD d η
    · have : ω ∉ A i := by simp [A, h]
      simp [h, Set.indicator_of_notMem this]
    · have : ω ∈ A i := by simp [A, h]
      simp [h, Set.indicator_of_mem this]
  have hPA : ∀ i, P.real (A i) ≤ 2 * d * η := by
    intro i
    have hmp : MeasurePreserving (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d => (ω i).2) P
        (Dim.cubeMeasure d) :=
      (measurePreserving_snd (μ := cellLawD d m w) (ν := Dim.cubeMeasure d)).comp
        (measurePreserving_eval (fun _ : Fin n => cellPairWD d m w) i)
    have : P (A i) = Dim.cubeMeasure d (coreSetD d η)ᶜ :=
      hmp.measure_preimage (measurableSet_coreSetD η).compl.nullMeasurableSet
    have h2 := cubeMeasure_noncoreD (d := d) hη hη2
    unfold Measure.real at h2 ⊢
    rw [this]; exact h2
  have hIntRf : Integrable Rf P := by
    have : Rf = fun ω => ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω := funext hRf
    rw [this]
    exact integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hAm i)
  have hERf : ∫ ω, Rf ω ∂P ≤ 2 * d * η * n := by
    have : Rf = fun ω => ∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω := funext hRf
    rw [this, integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hAm i)]
    have : ∀ i, ∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂P = P.real (A i) := by
      intro i
      rw [integral_indicator_const _ (hAm i)]; simp
    simp_rw [this]
    calc ∑ i, P.real (A i) ≤ ∑ _i : Fin n, 2 * d * η := Finset.sum_le_sum fun i _ => hPA i
      _ = 2 * d * η * n := by simp [mul_comm]
  -- the majorant
  obtain ⟨H, hHint, hHpt, hHle⟩ : ∃ H : (Fin n → (Fin d → Fin m) × Dim.Pt d) → ℝ, Integrable H P ∧
      (∀ ω, Dim.stripConst d * (Rf ω) ^ Dim.alpha d ≤ H ω) ∧
        ∫ ω, H ω ∂P ≤ Dim.stripConst d * (2 * d * η * n) ^ Dim.alpha d := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => 0, integrable_zero _ _ _, fun ω => ?_, by simp [Real.zero_rpow hα0.ne']⟩
      simp [Rf, Real.zero_rpow hα0.ne']
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      set t : ℝ := 2 * d * η * n with ht
      have ht0 : 0 < t := by positivity
      refine ⟨fun ω => Dim.stripConst d * ((Dim.alpha d * (Rf ω / t) + (1 - Dim.alpha d)) * t ^ Dim.alpha d),
        ?_, fun ω => ?_, ?_⟩
      · exact (((hIntRf.div_const t).const_mul _).add (integrable_const _) |>.mul_const _).const_mul _
      · exact mul_le_mul_of_nonneg_left (rpow_le_tangent hα0 hα1 (Nat.cast_nonneg _) ht0) hcS0.le
      · rw [integral_const_mul, integral_mul_const, integral_add ((hIntRf.div_const t).const_mul _)
          (integrable_const _), integral_const_mul, integral_div]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hq : (∫ ω, Rf ω ∂P) / t ≤ 1 := by
          rw [div_le_one ht0]; exact hERf
        have htp : 0 < t ^ Dim.alpha d := Real.rpow_pos_of_pos ht0 _
        refine mul_le_mul_of_nonneg_left ?_ hcS0.le
        calc (Dim.alpha d * ((∫ ω, Rf ω ∂P) / t) + (1 - Dim.alpha d)) * t ^ Dim.alpha d
            ≤ (Dim.alpha d * 1 + (1 - Dim.alpha d)) * t ^ Dim.alpha d := by
              apply mul_le_mul_of_nonneg_right _ htp.le
              nlinarith
          _ = t ^ Dim.alpha d := by ring
  -- pointwise inequality
  have hpt : ∀ᵐ ω ∂P, ∑ j : Fin d → Fin m,
      Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)) ≤
      Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i)) + H ω +
        ringConstD d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) := by
    filter_upwards [hae] with ω hω
    have := sum_tour_cells_le hSA hd hm hη hη2 (fun i => (ω i).1) (fun i => (ω i).2) hω
    simp only [Prod.mk.eta] at this
    have := hHpt ω
    simp only [Rf] at this
    linarith
  have hI : Integrable (fun ω : Fin n → (Fin d → Fin m) × Dim.Pt d =>
      Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i)) + H ω) P := hL.add hHint
  have hle : ∫ ω, ∑ j : Fin d → Fin m,
      Dim.euclidTourLengthOn (fun i : {i : Fin n // (ω i).1 = j} => Dim.cellMap d m (ω i)) ∂P ≤
      ∫ ω, (Dim.euclidTourLength (fun i => Dim.cellMap d m (ω i)) + H ω +
        ringConstD d * (m : ℝ) ^ (d - 1) / η ^ (d - 1)) ∂P :=
    integral_mono_ae (integrable_finsetSum _ fun j _ => hF j)
      (hI.add (integrable_const _)) hpt
  rw [integral_add hI (integrable_const _), integral_add hL hHint,
    integral_finsetSum _ fun j _ => hF j] at hle
  have hstrat := stratified_identity_wD hd1 hm hw n
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [h1]
  linarith

/-- Lower affine bound: `a(N) ≥ (β-ε) N^α - B` for all `N`. -/
theorem expectedTourLength_ge_affine_pow (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      (β - ε) * (N : ℝ) ^ Dim.alpha d - B ≤ Dim.expectedTourLength d N := by
  obtain ⟨N0, hN0⟩ := (hbeta.eventually (Ici_mem_nhds (sub_lt_self β hε))).exists_forall_of_atTop
  have hB0 : 0 ≤ ∑ N ∈ Finset.range N0, |(β - ε) * (N : ℝ) ^ Dim.alpha d| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, hB0, fun N => ?_⟩
  have ha : 0 ≤ Dim.expectedTourLength d N := Dim.expectedTourLength_nonneg d N
  by_cases hN : N0 ≤ N
  · rcases Nat.eq_zero_or_pos N with rfl | hpos
    · rw [Nat.cast_zero, Real.zero_rpow (Dim.alpha_pos hd).ne']; linarith
    · have h : β - ε ≤ Dim.expectedTourLength d N / (N : ℝ) ^ Dim.alpha d := hN0 N hN
      have hs : 0 < (N : ℝ) ^ Dim.alpha d := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
      rw [le_div_iff₀ hs] at h
      linarith
  · have hlt : N ∈ Finset.range N0 := Finset.mem_range.2 (not_le.1 hN)
    have := Finset.single_le_sum (f := fun N : ℕ => |(β - ε) * (N : ℝ) ^ Dim.alpha d|)
      (fun _ _ => abs_nonneg _) hlt
    have h2 := le_abs_self ((β - ε) * (N : ℝ) ^ Dim.alpha d)
    linarith

/-- Affine lower bounds with slack `ε n^α` give `LiminfGE`. -/
theorem liminfGE_of_affine_pow {α : ℝ} (hα : 0 < α) {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, (c - ε) * (n : ℝ) ^ α - K ≤ u n) :
    Dens.LiminfGE (fun n : ℕ => u n / (n : ℝ) ^ α) c := by
  intro e he
  obtain ⟨K, hK⟩ := h (e / 2) (by linarith)
  have hlim : Tendsto (fun n : ℕ => K / (n : ℝ) ^ α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < e / 2)),
    eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have h2 : K / (n : ℝ) ^ α < e / 2 := hn
  rw [div_lt_iff₀ hs] at h2
  rw [le_div_iff₀ hs]
  have := hK n
  nlinarith

/-- **D-step⁻_d.**  `liminf a_ν(n)/n^α ≥ β S_m`. -/
theorem liminf_stepD_ge (hSA : SepSuperD d) (hd : 2 ≤ d) {β : ℝ} (hbeta : BetaLim d β) {m : ℕ}
    (hm : 0 < m) {w : (Fin d → Fin m) → ℝ} (hw : IsWeightD d m w) :
    Dens.LiminfGE (fun n : ℕ => lawTourD (stepMeasureD d m w) n / (n : ℝ) ^ Dim.alpha d)
      (β * ((1 / (m : ℝ)) * ∑ j, w j ^ Dim.alpha d)) := by
  have hα0 : 0 < Dim.alpha d := Dim.alpha_pos hd
  have hα1 : Dim.alpha d < 1 := Dim.alpha_lt_one (by omega)
  have hβ0 : 0 ≤ β := ge_of_tendsto' hbeta fun n =>
    div_nonneg (Dim.expectedTourLength_nonneg d n)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set α := Dim.alpha d with hαdef
  set S : ℝ := (1 / (m : ℝ)) * ∑ j, w j ^ α with hS
  have hS1 : S ≤ 1 := by
    rw [hS, one_div, inv_mul_le_iff₀ hm']
    simpa using sum_rpow_weight_le hd hm hw
  have hS0 : 0 ≤ S := by
    rw [hS]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hw.nonneg j) _)
  have hmd : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  apply liminfGE_of_affine_pow hα0
  intro ε hε
  rcases hβ0.eq_or_lt with h0 | hpos
  · refine ⟨0, fun n => ?_⟩
    rw [← h0]
    have := lawTourD_nonneg (stepMeasureD d m w) n
    have : 0 ≤ ε * (n : ℝ) ^ α := by positivity
    nlinarith
  · set δ : ℝ := min (ε / 2) β with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) hpos
    have hδβ : δ ≤ β := min_le_right _ _
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    obtain ⟨B, hB0, hB⟩ := expectedTourLength_ge_affine_pow hd hbeta hδ0
    set cS := Dim.stripConst d with hcS
    have hcS0 : 0 < cS := Dim.stripConst_pos d
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    -- choose η
    set t : ℝ := (ε / (4 * cS)) ^ (1 / α) / (2 * d) with ht
    have ht0 : 0 < t := by positivity
    set η : ℝ := min (1 / 4) t with hη
    have hη0 : 0 < η := lt_min (by norm_num) ht0
    have hη2 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηt : 2 * d * η ≤ (ε / (4 * cS)) ^ (1 / α) := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * d)).1 (min_le_right (1/4) t)
      nlinarith
    have hring : cS * (2 * d * η) ^ α ≤ ε / 4 := by
      have h1 : (2 * d * η) ^ α ≤ ((ε / (4 * cS)) ^ (1 / α)) ^ α :=
        Real.rpow_le_rpow (by positivity) hηt hα0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
      have := mul_le_mul_of_nonneg_left h1 hcS0.le
      have e : cS * (ε / (4 * cS)) = ε / 4 := by field_simp
      linarith
    set K : ℝ := (β - δ) * (m : ℝ) ^ (d - 1) + B * (m : ℝ) ^ (d - 1) +
      ringConstD d * (m : ℝ) ^ (d - 1) / η ^ (d - 1) with hK
    refine ⟨K, fun n => ?_⟩
    have hnα : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hcell : ∀ j : Fin d → Fin m,
        (β - δ) * ((n : ℝ) ^ α * w j ^ α - 1) - B ≤
          ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) := by
      intro j
      have hI : Integrable (fun k : ℕ => (k : ℝ) ^ α) (binomial n (cellProbWD w j)) :=
        integrable_binomial _
      have hI2 : Integrable (fun k : ℕ => (β - δ) * (k : ℝ) ^ α - B)
          (binomial n (cellProbWD w j)) := (hI.const_mul (β - δ)).sub (integrable_const B)
      have h1 : ∫ k : ℕ, ((β - δ) * (k : ℝ) ^ α - B) ∂(binomial n (cellProbWD w j)) ≤
          ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) :=
        integral_mono hI2 (integrable_binomial _) hB
      rw [integral_sub (hI.const_mul (β - δ)) (integrable_const B), integral_const_mul] at h1
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      have h2 := integral_rpow_binomial_ge hα0 hα1 n (cellProbWD w j)
      rw [coe_cellProbWD hw j, Real.mul_rpow (Nat.cast_nonneg n) (hw.nonneg j)] at h2
      have : 0 ≤ β - δ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 this]
    have hsum : (β - δ) * ((n : ℝ) ^ α * (∑ j, w j ^ α)) - (β - δ) * (m : ℝ) ^ d - B * (m : ℝ) ^ d ≤
        ∑ j : Fin d → Fin m, ∫ k, Dim.expectedTourLength d k ∂(binomial n (cellProbWD w j)) := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hcell j)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hE := lawTourD_stepMeasureD_ge hSA hd hm hw hη0 hη2 n
    have hmul : (2 * d * η * n) ^ α = (2 * d * η) ^ α * (n : ℝ) ^ α :=
      Real.mul_rpow (by positivity) (Nat.cast_nonneg n)
    have hmS : (1 / (m : ℝ)) * ((n : ℝ) ^ α * (∑ j, w j ^ α)) = (n : ℝ) ^ α * S := by
      rw [hS]; ring
    have e1 : (1 / (m : ℝ)) * ((β - δ) * ((n : ℝ) ^ α * (∑ j, w j ^ α)) - (β - δ) * (m : ℝ) ^ d
        - B * (m : ℝ) ^ d) = (β - δ) * ((n : ℝ) ^ α * S) - (β - δ) * (m : ℝ) ^ (d - 1)
          - B * (m : ℝ) ^ (d - 1) := by
      rw [← hmS, hmd]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [e1] at h3
    have h4 : (β - δ) * ((n : ℝ) ^ α * S) ≥ β * S * (n : ℝ) ^ α - δ * (n : ℝ) ^ α := by
      have : δ * S ≤ δ := mul_le_of_le_one_right hδ0.le hS1
      nlinarith [mul_le_mul_of_nonneg_right this hnα]
    have h5 : cS * ((2 * d * η) ^ α * (n : ℝ) ^ α) ≤ ε / 4 * (n : ℝ) ^ α := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hring hnα
    have h6 : δ * (n : ℝ) ^ α ≤ ε / 2 * (n : ℝ) ^ α := mul_le_mul_of_nonneg_right hδε hnα
    rw [hmul] at hE
    nlinarith

end

end DimDens

end BHHLean
