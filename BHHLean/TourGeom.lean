import BHHLean.Defs
import BHHLean.TourGeomAux_strip
import BHHLean.TourGeomAux_a

/-!
# Tour geometry (M4 items G1, G2, G3, G5, scaling/translation, conventions)

SKELETON v2.  Deterministic statements about `euclidTourLength` (Defs); no probability here
except measurability/boundedness of `L`.  Points live in `Pt = ℝ × ℝ` with the explicit Euclidean
distance `euclidDist` (Defs docstring: Mathlib's `ℝ × ℝ` carries the sup metric, so the M4 text's
`EuclideanSpace ℝ (Fin 2)` is replaced by `Pt` + `euclidDist`; the bridge
`euclidTourLength_eq_tourLength_toE` is in Defs).  (Historical note: this file was a skeleton; all statements are now proved.)
-/

open Set Finset MeasureTheory

namespace BHHLean

noncomputable section

/-! ## Conventions: `L = 0` for `n ≤ 1`, `L = 2|x₀ - x₁|` for `n = 2` -/

/-! ### Helpers for TG_b -/

lemma euclidDist_smul (s : ℝ) (hs : 0 ≤ s) (a b : Pt) :
    euclidDist (s • a) (s • b) = s * euclidDist a b := by
  unfold euclidDist sqDist
  have h : (s • a).1 - (s • b).1 = s * (a.1 - b.1) := by simp [mul_sub]
  have h2 : (s • a).2 - (s • b).2 = s * (a.2 - b.2) := by simp [mul_sub]
  rw [h, h2, show (s * (a.1 - b.1)) ^ 2 + (s * (a.2 - b.2)) ^ 2
      = s ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

lemma euclidDist_add_right (v a b : Pt) : euclidDist (a + v) (b + v) = euclidDist a b := by
  unfold euclidDist sqDist
  congr 1
  simp

lemma euclidTourLength_reindex {m n : ℕ} (h : m = n) (π : Fin m ≃ Fin n) (y : Fin n → Pt) :
    euclidTourLength (y ∘ π) = euclidTourLength y := by
  subst h
  exact euclidTourLength_comp_equiv π y

lemma continuous_euclidDist_pair : Continuous (fun p : Pt × Pt => euclidDist p.1 p.2) := by
  unfold euclidDist sqDist
  refine Real.continuous_sqrt.comp (Continuous.add (Continuous.pow (Continuous.sub ?_ ?_) 2)
    (Continuous.pow (Continuous.sub ?_ ?_) 2)) <;> fun_prop

lemma euclidDist_le_sqrt_two {a b : Pt} (ha : a ∈ unitSquare) (hb : b ∈ unitSquare) :
    euclidDist a b ≤ Real.sqrt 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := ha
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hb
  unfold euclidDist sqDist
  apply Real.sqrt_le_sqrt
  nlinarith

lemma finRotate_ne_self {n : ℕ} (i : Fin (n + 2)) : finRotate (n + 2) i ≠ i := by
  rw [finRotate_apply]
  intro h
  have : (1 : Fin (n + 2)) = 0 := by
    have := congrArg (fun t => t - i) h
    simpa using this
  exact one_ne_zero this

/-- Convention `L () = 0`. -/
theorem euclidTourLength_fin_zero (x : Fin 0 → Pt) : euclidTourLength x = 0 :=
  tourLengthWith_zero x

/-- Convention `L (x₀) = 0`. -/
theorem euclidTourLength_fin_one (x : Fin 1 → Pt) : euclidTourLength x = 0 := by
  rw [euclidTourLength_eq_tourLength_toE]; exact tourLength_one _

/-- Convention `L (x₀, x₁) = 2 |x₀ - x₁|`. -/
theorem euclidTourLength_fin_two (x : Fin 2 → Pt) :
    euclidTourLength x = 2 * euclidDist (x 0) (x 1) := by
  rw [euclidTourLength_eq_tourLength_toE, tourLength_two, euclidDist_eq_dist_toE]

/-! ## Tours indexed by an arbitrary finite type (subtuples of M4 G4 / P3) -/

/-- Tour length of a family indexed by a finite type `ι` (via `Fintype.equivFin`); this is the
`L (fun i : {i // c i = j} => x i)` of M4 G4/P3. -/
def euclidTourLengthOn {ι : Type*} [Fintype ι] (x : ι → Pt) : ℝ :=
  euclidTourLength fun k : Fin (Fintype.card ι) => x ((Fintype.equivFin ι).symm k)

/-- (G0a for `euclidTourLengthOn`) Reindexing by an equivalence does not change the tour length. -/
theorem euclidTourLengthOn_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x : κ → Pt) : euclidTourLengthOn (x ∘ e) = euclidTourLengthOn x := by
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
theorem euclidTourLengthOn_fin {n : ℕ} (x : Fin n → Pt) :
    euclidTourLengthOn x = euclidTourLength x := by
  unfold euclidTourLengthOn
  exact euclidTourLength_reindex (Fintype.card_fin n) (Fintype.equivFin (Fin n)).symm x

/-! ## Scaling / translation (M3 G0b, used in P3) -/

/-- Scaling: `L (s • x) = s * L x` for `s ≥ 0`. -/
theorem euclidTourLength_smul {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x : Fin n → Pt) :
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
theorem euclidTourLength_translate {n : ℕ} (v : Pt) (x : Fin n → Pt) :
    euclidTourLength (fun i => x i + v) = euclidTourLength x := by
  unfold euclidTourLength tourLengthWith
  have : ∀ σ : Equiv.Perm (Fin n), cycleLength euclidDist (fun i => x i + v) σ
      = cycleLength euclidDist x σ := by
    intro σ
    unfold cycleLength
    exact Finset.sum_congr rfl fun i _ => euclidDist_add_right v _ _
  simp only [this]

/-- Scaling for `euclidTourLengthOn` (reduces to `euclidTourLength_smul`). -/
theorem euclidTourLengthOn_smul {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 ≤ s) (x : ι → Pt) :
    euclidTourLengthOn (fun i => s • x i) = s * euclidTourLengthOn x := by
  unfold euclidTourLengthOn
  exact euclidTourLength_smul s hs _

/-- Translation invariance for `euclidTourLengthOn` (reduces to `euclidTourLength_translate`). -/
theorem euclidTourLengthOn_translate {ι : Type*} [Fintype ι] (v : Pt) (x : ι → Pt) :
    euclidTourLengthOn (fun i => x i + v) = euclidTourLengthOn x := by
  unfold euclidTourLengthOn
  exact euclidTourLength_translate v _

/-- **G4 interface (merge for `euclidTourLengthOn`).** For families `A : ι₁ → Pt`, `B : ι₂ → Pt`
and any `i`, `j`: `L_on (A ⊔ B) ≤ L_on A + L_on B + 2 |A_i - B_j|` (reduces to G3
`euclidTourLength_append_le` via `Fintype.equivFin`; the G4 induction uses it). -/
theorem euclidTourLengthOn_sum_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : ι₁ → Pt)
    (B : ι₂ → Pt) (i : ι₁) (j : ι₂) :
    euclidTourLengthOn (Sum.elim A B) ≤
      euclidTourLengthOn A + euclidTourLengthOn B + 2 * euclidDist (A i) (B j) :=
  TGAux.on_sum_le A B i j

/-! ## Nearest-neighbour distance -/

/-- `d(z; x) = min_j |z - x_j|` (`0` if the tuple is empty, by the `iInf`-over-empty convention). -/
def nnDistTo {n : ℕ} (z : Pt) (x : Fin n → Pt) : ℝ := ⨅ j : Fin n, euclidDist z (x j)

/-- `d_i = d(x_i; x_{-i})`, the distance from `x i` to the other points (`x_{-i} = x ∘ i.succAbove`). -/
def nnDist {n : ℕ} (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) : ℝ :=
  nnDistTo (x i) (x ∘ i.succAbove)

lemma nnDistTo_nonneg {n : ℕ} (z : Pt) (x : Fin n → Pt) : 0 ≤ nnDistTo z x :=
  Real.iInf_nonneg fun _ => euclidDist_nonneg _ _

lemma nnDistTo_le {n : ℕ} (z : Pt) (x : Fin n → Pt) (j : Fin n) :
    nnDistTo z x ≤ euclidDist z (x j) :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact euclidDist_nonneg _ _⟩ j

lemma exists_nnDistTo_eq {n : ℕ} [NeZero n] (z : Pt) (x : Fin n → Pt) :
    ∃ j, nnDistTo z x = euclidDist z (x j) := by
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => euclidDist z (x j))
  exact ⟨j, hj.symm⟩

lemma nnDist_nonneg {n : ℕ} (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) : 0 ≤ nnDist x i :=
  nnDistTo_nonneg _ _

/-- `nnDist x 0 = d(x₀; x₁, …, xₙ)`: the form used by P1 (`k = n` other points). -/
lemma nnDist_zero {n : ℕ} (x : Fin (n + 1) → Pt) :
    nnDist x 0 = nnDistTo (x 0) (fun j : Fin n => x j.succ) := by
  simp [nnDist, Function.comp_def, Fin.succAbove_zero]

/-- `nnDist x (last n) = d(x_n; x₀, …, x_{n-1})`: the form used by G2 on `Fin.snoc`. -/
lemma nnDist_last {n : ℕ} (x : Fin (n + 1) → Pt) :
    nnDist x (Fin.last n) = nnDistTo (x (Fin.last n)) (fun j : Fin n => x j.castSucc) := by
  simp [nnDist, Function.comp_def, Fin.succAbove_last]

/-! ## Measurability and trivial bounds -/

lemma measurable_euclidDist_pair : Measurable (fun p : Pt × Pt => euclidDist p.1 p.2) := by
  unfold euclidDist sqDist
  fun_prop

lemma measurable_edge {n : ℕ} (i j : Fin n) :
    Measurable (fun x : Fin n → Pt => euclidDist (x i) (x j)) := by
  unfold euclidDist sqDist
  fun_prop

/-- `L : (Fin n → Pt) → ℝ` is measurable (finite infimum of continuous functions). -/
theorem measurable_euclidTourLength (n : ℕ) :
    Measurable (fun x : Fin n → Pt => euclidTourLength x) := by
  have hf : ∀ σ : Equiv.Perm (Fin n), Measurable (fun x : Fin n → Pt =>
      ∑ i : Fin n, euclidDist (x (σ i)) (x (σ (finRotate n i)))) := fun σ =>
    Finset.measurable_sum _ fun i _ => measurable_edge (σ i) (σ (finRotate n i))
  have h2 := Measurable.iInf hf
  exact h2

/-- `x ↦ d(z; x)` is jointly measurable. -/
theorem measurable_nnDistTo (n : ℕ) :
    Measurable (fun p : Pt × (Fin n → Pt) => nnDistTo p.1 p.2) := by
  have hf : ∀ j : Fin n, Measurable (fun p : Pt × (Fin n → Pt) => euclidDist p.1 (p.2 j)) := by
    intro j
    unfold euclidDist sqDist
    fun_prop
  have h2 := Measurable.iInf hf
  exact h2

/-- Trivial bound `L ≤ n √2` on the unit square (each of the `n` edges has length `≤ √2`). -/
theorem euclidTourLength_le_mul_sqrt_two {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    euclidTourLength x ≤ n * Real.sqrt 2 := by
  refine le_trans (euclidTourLength_le_cycleLength x 1) ?_
  unfold cycleLength
  calc _ ≤ ∑ _i : Fin n, Real.sqrt 2 :=
        Finset.sum_le_sum fun i _ => euclidDist_le_sqrt_two (hx _) (hx _)
    _ = n * Real.sqrt 2 := by simp

/-- `L ∈ L²(unitSquarePi n)`: measurable and bounded by `n √2` a.e. (Variance T2 needs `MemLp 2`
for `f = L` and for each `gᵢ = L ∘ succAbove`-type comparison function). -/
theorem memLp_euclidTourLength (n : ℕ) :
    MemLp (fun x : Fin n → Pt => euclidTourLength x) 2 (unitSquarePi n) := by
  refine MemLp.of_bound (measurable_euclidTourLength n).aestronglyMeasurable (n * Real.sqrt 2) ?_
  filter_upwards [ae_mem_unitSquare_pi n] with x hx
  rw [Real.norm_of_nonneg (euclidTourLength_nonneg x)]
  exact euclidTourLength_le_mul_sqrt_two x hx

/-- Prior art (`BHHBounds.Asymptotics.tourLength_unitSquare_le`, Route B of M3): any `n` points
in `[0,1]²` admit a tour of length `≤ 4√n + 4`.  REQUIRED: `Main`'s `β ≤ 4` and
`expectedTourLength_le_strip` depend on it. -/
theorem euclidTourLength_unitSquare_le {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    euclidTourLength x ≤ 4 * Real.sqrt (n : ℝ) + 4 :=
  euclidTourLength_unitSquare_le_aux x hx

/-! ## G1, G2, G3, G5 -/

/-- **G1 (monotone under injective reindex).** `L (x ∘ f) ≤ L x` for injective `f : Fin m → Fin n`. -/
theorem euclidTourLength_comp_le {m n : ℕ} (x : Fin n → Pt) (f : Fin m → Fin n)
    (hf : Function.Injective f) : euclidTourLength (x ∘ f) ≤ euclidTourLength x :=
  TGAux.comp_le x f hf

/-- G1, removal form: deleting the point `i` does not increase `L`. -/
theorem euclidTourLength_succAbove_le {n : ℕ} (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) :
    euclidTourLength (x ∘ i.succAbove) ≤ euclidTourLength x :=
  euclidTourLength_comp_le x _ (Fin.succAbove_right_injective)

/-- **G2 (insertion).** For `n ≥ 1` other points, `L x ≤ L x_{-i} + 2 d(x_i; x_{-i})`
(`n ≥ 1` since `d` over the empty tuple is undefined). -/
theorem euclidTourLength_le_succAbove_add {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → Pt)
    (i : Fin (n + 1)) :
    euclidTourLength x ≤ euclidTourLength (x ∘ i.succAbove) + 2 * nnDist x i := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, hj⟩ := exists_nnDistTo_eq (x i) (x ∘ i.succAbove)
  have : nnDist x i = euclidDist (x i) (x (i.succAbove j)) := hj
  rw [this]
  exact TGAux.le_succAbove_add x i j

/-- **G3 (merge).** `L (A ++ B) ≤ L A + L B + 2 |A_i - B_j|` for any `i`, `j` (holds for
singletons by the `L = 0` conventions). -/
theorem euclidTourLength_append_le {a b : ℕ} (A : Fin a → Pt) (B : Fin b → Pt) (i : Fin a)
    (j : Fin b) :
    euclidTourLength (Fin.append A B) ≤
      euclidTourLength A + euclidTourLength B + 2 * euclidDist (A i) (B j) :=
  TGAux.tour_merge_le _ A B (by rw [List.ofFn_fin_append]) i j

/-- **G5 (nearest-neighbour lower bound).** For `n + 2 ≥ 2` points, `∑ᵢ dᵢ ≤ L x`. -/
theorem sum_nnDist_le_euclidTourLength {n : ℕ} (x : Fin (n + 2) → Pt) :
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

end BHHLean
