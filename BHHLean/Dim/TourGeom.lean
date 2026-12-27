import BHHLean.Dim.Defs
import BHHLean.Dim.TourGeomAux

/-!
# Tour geometry in dimension `d` (D1 §1.1: G1, G2, G3, G5, scaling/translation, conventions)

Port of `BHHLean.TourGeom` to `Pt d = Fin d → ℝ` with `Dim.euclidDist` (D1: "no change in the
proof"; the list lemmas live in `Dim.TourGeomAux`, a mechanical `Pt ↦ Pt d` port of `TourGeomAux_a`).
The strip / space-filling bound S (D1 §1.1) needs G4 and therefore lives in `Dim.CellSubadd`.
Everything here is proved.
-/

open Set Finset MeasureTheory

namespace BHHLean
namespace Dim

noncomputable section

variable {d : ℕ}

/-! ## Conventions: `L = 0` for `n ≤ 1`, `L = 2|x₀ - x₁|` for `n = 2` -/

/-! ### Helpers for TG_b -/

lemma euclidDist_smul (s : ℝ) (hs : 0 ≤ s) (a b : Pt d) :
    euclidDist (s • a) (s • b) = s * euclidDist a b := by
  unfold euclidDist sqDist
  have h : ∀ i, ((s • a) i - (s • b) i) ^ 2 = s ^ 2 * (a i - b i) ^ 2 := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [h]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma euclidDist_add_right (v a b : Pt d) : euclidDist (a + v) (b + v) = euclidDist a b := by
  unfold euclidDist sqDist
  congr 1
  simp

lemma euclidTourLength_reindex {m n : ℕ} (h : m = n) (π : Fin m ≃ Fin n) (y : Fin n → Pt d) :
    euclidTourLength (y ∘ π) = euclidTourLength y := by
  subst h
  exact euclidTourLength_comp_equiv π y

lemma continuous_euclidDist_pair : Continuous (fun p : Pt d × Pt d => euclidDist p.1 p.2) := by
  unfold euclidDist sqDist
  fun_prop

/-- Coordinatewise control: if `|a_i - b_i| ≤ δ` for all `i` then `|a - b| ≤ √d δ`. -/
lemma euclidDist_le_sqrt_mul (a b : Pt d) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |a i - b i| ≤ δ) :
    euclidDist a b ≤ Real.sqrt d * δ := by
  unfold euclidDist sqDist
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, (a i - b i) ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have := h i
          nlinarith [abs_nonneg (a i - b i), sq_abs (a i - b i)]
    _ = d * δ ^ 2 := by simp

/-- Diameter of the unit cube: `|a - b| ≤ √d`. -/
lemma euclidDist_le_sqrt_dim {a b : Pt d} (ha : a ∈ unitCube d) (hb : b ∈ unitCube d) :
    euclidDist a b ≤ Real.sqrt d := by
  unfold euclidDist
  apply Real.sqrt_le_sqrt
  unfold sqDist
  calc ∑ i, (a i - b i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := ha i (Set.mem_univ _)
        have h2 := hb i (Set.mem_univ _)
        obtain ⟨a0, a1⟩ := h1
        obtain ⟨b0, b1⟩ := h2
        nlinarith
    _ = d := by simp

lemma finRotate_ne_self {n : ℕ} (i : Fin (n + 2)) : finRotate (n + 2) i ≠ i := by
  rw [finRotate_apply]
  intro h
  have : (1 : Fin (n + 2)) = 0 := by
    have := congrArg (fun t => t - i) h
    simp at this
  exact one_ne_zero this

/-- Convention `L () = 0`. -/
theorem euclidTourLength_fin_zero (x : Fin 0 → Pt d) : euclidTourLength x = 0 :=
  tourLengthWith_zero x

/-- Convention `L (x₀) = 0`. -/
theorem euclidTourLength_fin_one (x : Fin 1 → Pt d) : euclidTourLength x = 0 := by
  rw [euclidTourLength_eq_tourLength_toE]; exact tourLength_one _

/-- Convention `L (x₀, x₁) = 2 |x₀ - x₁|`. -/
theorem euclidTourLength_fin_two (x : Fin 2 → Pt d) :
    euclidTourLength x = 2 * euclidDist (x 0) (x 1) := by
  rw [euclidTourLength_eq_tourLength_toE, tourLength_two, euclidDist_eq_dist_toE]

/-! ## Tours indexed by an arbitrary finite type (subtuples of M4 G4 / P3) -/

/-- Tour length of a family indexed by a finite type `ι` (via `Fintype.equivFin`); this is the
`L (fun i : {i // c i = j} => x i)` of M4 G4/P3. -/
def euclidTourLengthOn {ι : Type*} [Fintype ι] (x : ι → Pt d) : ℝ :=
  euclidTourLength fun k : Fin (Fintype.card ι) => x ((Fintype.equivFin ι).symm k)

/-- (G0a for `euclidTourLengthOn`) Reindexing by an equivalence does not change the tour length. -/
theorem euclidTourLengthOn_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x : κ → Pt d) : euclidTourLengthOn (x ∘ e) = euclidTourLengthOn x := by
  unfold euclidTourLengthOn
  have h : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  have := euclidTourLength_reindex h
    ((Fintype.equivFin ι).symm.trans (e.trans (Fintype.equivFin κ)))
    (fun k : Fin (Fintype.card κ) => x ((Fintype.equivFin κ).symm k))
  rw [← this]
  congr 1
  funext k
  simp

/-- `euclidTourLengthOn` agrees with `euclidTourLength` on `Fin n`-indexed families. -/
theorem euclidTourLengthOn_fin {n : ℕ} (x : Fin n → Pt d) :
    euclidTourLengthOn x = euclidTourLength x := by
  unfold euclidTourLengthOn
  exact euclidTourLength_reindex (Fintype.card_fin n) (Fintype.equivFin (Fin n)).symm x

/-! ## Scaling / translation (M3 G0b, used in P3) -/

/-- Scaling: `L (s • x) = s * L x` for `s ≥ 0`. -/
theorem euclidTourLength_smul {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x : Fin n → Pt d) :
    euclidTourLength (fun i => s • x i) = s * euclidTourLength x := by
  unfold euclidTourLength tourLengthWith
  have : ∀ σ : Equiv.Perm (Fin n), cycleLength euclidDist (fun i => s • x i) σ
      = s * cycleLength euclidDist x σ := by
    intro σ
    unfold cycleLength
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => euclidDist_smul s hs _ _
  simp only [this]
  exact (Real.mul_iInf_of_nonneg hs _).symm

/-- Translation invariance: `L (x + v) = L x`. -/
theorem euclidTourLength_translate {n : ℕ} (v : Pt d) (x : Fin n → Pt d) :
    euclidTourLength (fun i => x i + v) = euclidTourLength x := by
  unfold euclidTourLength tourLengthWith
  have : ∀ σ : Equiv.Perm (Fin n), cycleLength euclidDist (fun i => x i + v) σ
      = cycleLength euclidDist x σ := by
    intro σ
    unfold cycleLength
    exact Finset.sum_congr rfl fun i _ => euclidDist_add_right v _ _
  simp only [this]

/-- Scaling for `euclidTourLengthOn` (reduces to `euclidTourLength_smul`). -/
theorem euclidTourLengthOn_smul {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 ≤ s) (x : ι → Pt d) :
    euclidTourLengthOn (fun i => s • x i) = s * euclidTourLengthOn x := by
  unfold euclidTourLengthOn
  exact euclidTourLength_smul s hs _

/-- Translation invariance for `euclidTourLengthOn` (reduces to `euclidTourLength_translate`). -/
theorem euclidTourLengthOn_translate {ι : Type*} [Fintype ι] (v : Pt d) (x : ι → Pt d) :
    euclidTourLengthOn (fun i => x i + v) = euclidTourLengthOn x := by
  unfold euclidTourLengthOn
  exact euclidTourLength_translate v _

/-- **G4 interface (merge for `euclidTourLengthOn`).** For families `A : ι₁ → Pt d`, `B : ι₂ → Pt d`
and any `i`, `j`: `L_on (A ⊔ B) ≤ L_on A + L_on B + 2 |A_i - B_j|` (reduces to G3
`euclidTourLength_append_le` via `Fintype.equivFin`; the G4 induction uses it). -/
theorem euclidTourLengthOn_sum_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : ι₁ → Pt d)
    (B : ι₂ → Pt d) (i : ι₁) (j : ι₂) :
    euclidTourLengthOn (Sum.elim A B) ≤
      euclidTourLengthOn A + euclidTourLengthOn B + 2 * euclidDist (A i) (B j) :=
  TGAux.on_sum_le A B i j

/-! ## Nearest-neighbour distance -/

/-- `d(z; x) = min_j |z - x_j|` (`0` if the tuple is empty, by the `iInf`-over-empty convention). -/
def nnDistTo {n : ℕ} (z : Pt d) (x : Fin n → Pt d) : ℝ := ⨅ j : Fin n, euclidDist z (x j)

/-- `d_i = d(x_i; x_{-i})`, the distance from `x i` to the other points (`x_{-i} = x ∘ i.succAbove`). -/
def nnDist {n : ℕ} (x : Fin (n + 1) → Pt d) (i : Fin (n + 1)) : ℝ :=
  nnDistTo (x i) (x ∘ i.succAbove)

lemma nnDistTo_nonneg {n : ℕ} (z : Pt d) (x : Fin n → Pt d) : 0 ≤ nnDistTo z x :=
  Real.iInf_nonneg fun _ => euclidDist_nonneg _ _

lemma nnDistTo_le {n : ℕ} (z : Pt d) (x : Fin n → Pt d) (j : Fin n) :
    nnDistTo z x ≤ euclidDist z (x j) :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩ j

lemma exists_nnDistTo_eq {n : ℕ} [NeZero n] (z : Pt d) (x : Fin n → Pt d) :
    ∃ j, nnDistTo z x = euclidDist z (x j) := by
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => euclidDist z (x j))
  exact ⟨j, hj.symm⟩

lemma nnDist_nonneg {n : ℕ} (x : Fin (n + 1) → Pt d) (i : Fin (n + 1)) : 0 ≤ nnDist x i :=
  nnDistTo_nonneg _ _

/-- `nnDist x 0 = d(x₀; x₁, …, xₙ)`: the form used by P1 (`k = n` other points). -/
lemma nnDist_zero {n : ℕ} (x : Fin (n + 1) → Pt d) :
    nnDist x 0 = nnDistTo (x 0) (fun j : Fin n => x j.succ) := by
  simp [nnDist, Function.comp_def, Fin.succAbove_zero]

/-- `nnDist x (last n) = d(x_n; x₀, …, x_{n-1})`: the form used by G2 on `Fin.snoc`. -/
lemma nnDist_last {n : ℕ} (x : Fin (n + 1) → Pt d) :
    nnDist x (Fin.last n) = nnDistTo (x (Fin.last n)) (fun j : Fin n => x j.castSucc) := by
  simp [nnDist, Function.comp_def, Fin.succAbove_last]

/-! ## Measurability and trivial bounds -/

lemma measurable_euclidDist_pair : Measurable (fun p : Pt d × Pt d => euclidDist p.1 p.2) := by
  unfold euclidDist sqDist
  fun_prop

lemma measurable_edge {n : ℕ} (i j : Fin n) :
    Measurable (fun x : Fin n → Pt d => euclidDist (x i) (x j)) := by
  unfold euclidDist sqDist
  fun_prop

/-- `L : (Fin n → Pt d) → ℝ` is measurable (finite infimum of continuous functions). -/
theorem measurable_euclidTourLength (n : ℕ) :
    Measurable (fun x : Fin n → Pt d => euclidTourLength x) := by
  have hf : ∀ σ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → Pt d =>
      ∑ i : Fin n, euclidDist (x (σ i)) (x (σ (finRotate n i)))) := fun σ =>
    Finset.measurable_sum _ fun i _ => measurable_edge (σ i) (σ (finRotate n i))
  unfold euclidTourLength tourLengthWith cycleLength
  exact Measurable.iInf hf

/-- `x ↦ d(z; x)` is jointly measurable. -/
theorem measurable_nnDistTo (n : ℕ) :
    Measurable (fun p : Pt d × (Fin n → Pt d) => nnDistTo p.1 p.2) := by
  have hf : ∀ j : Fin n, Measurable (fun p : Pt d × (Fin n → Pt d) => euclidDist p.1 (p.2 j)) := by
    intro j
    unfold euclidDist sqDist
    fun_prop
  unfold nnDistTo
  exact Measurable.iInf hf

/-- Trivial bound `L ≤ n √d` on the unit cube (each of the `n` edges has length `≤ √d`). -/
theorem euclidTourLength_le_mul_sqrt_dim {n : ℕ} (x : Fin n → Pt d) (hx : ∀ i, x i ∈ unitCube d) :
    euclidTourLength x ≤ n * Real.sqrt d := by
  refine le_trans (euclidTourLength_le_cycleLength x 1) ?_
  unfold cycleLength
  calc _ ≤ ∑ _i : Fin n, Real.sqrt d :=
        Finset.sum_le_sum fun i _ => euclidDist_le_sqrt_dim (hx _) (hx _)
    _ = n * Real.sqrt d := by simp

/-- `L ∈ L²(cubePi d n)`: measurable and bounded by `n √d` a.e. (Variance T2 needs `MemLp 2`
for `f = L` and for each `gᵢ = L ∘ succAbove`-type comparison function). -/
theorem memLp_euclidTourLength (n : ℕ) :
    MemLp (fun x : Fin n → Pt d => euclidTourLength x) 2 (cubePi d n) := by
  refine MemLp.of_bound (measurable_euclidTourLength n).aestronglyMeasurable (n * Real.sqrt d) ?_
  filter_upwards [ae_mem_unitCube_pi n] with x hx
  rw [Real.norm_of_nonneg (euclidTourLength_nonneg x)]
  exact euclidTourLength_le_mul_sqrt_dim x hx

/-! ## G1, G2, G3, G5 -/

/-- **G1 (monotone under injective reindex).** `L (x ∘ f) ≤ L x` for injective `f : Fin m → Fin n`. -/
theorem euclidTourLength_comp_le {m n : ℕ} (x : Fin n → Pt d) (f : Fin m → Fin n)
    (hf : Function.Injective f) : euclidTourLength (x ∘ f) ≤ euclidTourLength x :=
  TGAux.comp_le x f hf

/-- G1, removal form: deleting the point `i` does not increase `L`. -/
theorem euclidTourLength_succAbove_le {n : ℕ} (x : Fin (n + 1) → Pt d) (i : Fin (n + 1)) :
    euclidTourLength (x ∘ i.succAbove) ≤ euclidTourLength x :=
  euclidTourLength_comp_le x _ (Fin.succAbove_right_injective)

/-- **G2 (insertion).** For `n ≥ 1` other points, `L x ≤ L x_{-i} + 2 d(x_i; x_{-i})`
(`n ≥ 1` since `d` over the empty tuple is undefined). -/
theorem euclidTourLength_le_succAbove_add {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → Pt d)
    (i : Fin (n + 1)) :
    euclidTourLength x ≤ euclidTourLength (x ∘ i.succAbove) + 2 * nnDist x i := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, hj⟩ := exists_nnDistTo_eq (x i) (x ∘ i.succAbove)
  have : nnDist x i = euclidDist (x i) (x (i.succAbove j)) := hj
  rw [this]
  exact TGAux.le_succAbove_add x i j

/-- **G3 (merge).** `L (A ++ B) ≤ L A + L B + 2 |A_i - B_j|` for any `i`, `j` (holds for
singletons by the `L = 0` conventions). -/
theorem euclidTourLength_append_le {a b : ℕ} (A : Fin a → Pt d) (B : Fin b → Pt d) (i : Fin a)
    (j : Fin b) :
    euclidTourLength (Fin.append A B) ≤
      euclidTourLength A + euclidTourLength B + 2 * euclidDist (A i) (B j) :=
  TGAux.tour_merge_le _ A B (by rw [List.ofFn_fin_append]) i j

/-- **G5 (nearest-neighbour lower bound).** For `n + 2 ≥ 2` points, `∑ᵢ dᵢ ≤ L x`. -/
theorem sum_nnDist_le_euclidTourLength {n : ℕ} (x : Fin (n + 2) → Pt d) :
    ∑ i, nnDist x i ≤ euclidTourLength x := by
  obtain ⟨σ, hσ⟩ := exists_optimal_euclidTour x
  rw [← hσ]
  unfold cycleLength
  have hsum := Equiv.sum_comp σ (fun j => euclidDist (x j) (x (σ (finRotate (n + 2) (σ.symm j)))))
  simp only [Equiv.symm_apply_apply] at hsum
  rw [hsum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨i, rfl⟩ := σ.surjective j
  simp only [Equiv.symm_apply_apply]
  have hne : σ (finRotate (n + 2) i) ≠ σ i := fun h => finRotate_ne_self i (σ.injective h)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  unfold nnDist
  refine le_trans (nnDistTo_le _ _ k) ?_
  simp [Function.comp, hk]

end

end Dim

end BHHLean
