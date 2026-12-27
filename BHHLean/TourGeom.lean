import BHHLean.Defs

/-!
# Tour geometry (M4 items G1, G2, G3, G5, scaling/translation, conventions)

SKELETON v2.  Deterministic statements about `euclidTourLength` (Defs); no probability here
except measurability/boundedness of `L`.  Points live in `Pt = ℝ × ℝ` with the explicit Euclidean
distance `euclidDist` (Defs docstring: Mathlib's `ℝ × ℝ` carries the sup metric, so the M4 text's
`EuclideanSpace ℝ (Fin 2)` is replaced by `Pt` + `euclidDist`; the bridge
`euclidTourLength_eq_tourLength_toE` is in Defs).  Every `sorry` is a FROZEN target.
-/

open Set Finset MeasureTheory

namespace BHHLean

noncomputable section

/-! ## Conventions: `L = 0` for `n ≤ 1`, `L = 2|x₀ - x₁|` for `n = 2` -/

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
  sorry

/-- `euclidTourLengthOn` agrees with `euclidTourLength` on `Fin n`-indexed families. -/
theorem euclidTourLengthOn_fin {n : ℕ} (x : Fin n → Pt) :
    euclidTourLengthOn x = euclidTourLength x := by
  sorry

/-! ## Scaling / translation (M3 G0b, used in P3) -/

/-- Scaling: `L (s • x) = s * L x` for `s ≥ 0`. -/
theorem euclidTourLength_smul {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x : Fin n → Pt) :
    euclidTourLength (fun i => s • x i) = s * euclidTourLength x := by
  sorry

/-- Translation invariance: `L (x + v) = L x`. -/
theorem euclidTourLength_translate {n : ℕ} (v : Pt) (x : Fin n → Pt) :
    euclidTourLength (fun i => x i + v) = euclidTourLength x := by
  sorry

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
      euclidTourLengthOn A + euclidTourLengthOn B + 2 * euclidDist (A i) (B j) := by
  sorry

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

/-- `L : (Fin n → Pt) → ℝ` is measurable (finite infimum of continuous functions). -/
theorem measurable_euclidTourLength (n : ℕ) :
    Measurable (fun x : Fin n → Pt => euclidTourLength x) := by
  sorry

/-- `x ↦ d(z; x)` is jointly measurable. -/
theorem measurable_nnDistTo (n : ℕ) :
    Measurable (fun p : Pt × (Fin n → Pt) => nnDistTo p.1 p.2) := by
  sorry

/-- Trivial bound `L ≤ n √2` on the unit square (each of the `n` edges has length `≤ √2`). -/
theorem euclidTourLength_le_mul_sqrt_two {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    euclidTourLength x ≤ n * Real.sqrt 2 := by
  sorry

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
    euclidTourLength x ≤ 4 * Real.sqrt (n : ℝ) + 4 := by
  sorry

/-! ## G1, G2, G3, G5 -/

/-- **G1 (monotone under injective reindex).** `L (x ∘ f) ≤ L x` for injective `f : Fin m → Fin n`. -/
theorem euclidTourLength_comp_le {m n : ℕ} (x : Fin n → Pt) (f : Fin m → Fin n)
    (hf : Function.Injective f) : euclidTourLength (x ∘ f) ≤ euclidTourLength x := by
  sorry

/-- G1, removal form: deleting the point `i` does not increase `L`. -/
theorem euclidTourLength_succAbove_le {n : ℕ} (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) :
    euclidTourLength (x ∘ i.succAbove) ≤ euclidTourLength x :=
  euclidTourLength_comp_le x _ (Fin.succAbove_right_injective)

/-- **G2 (insertion).** For `n ≥ 1` other points, `L x ≤ L x_{-i} + 2 d(x_i; x_{-i})`
(`n ≥ 1` since `d` over the empty tuple is undefined). -/
theorem euclidTourLength_le_succAbove_add {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → Pt)
    (i : Fin (n + 1)) :
    euclidTourLength x ≤ euclidTourLength (x ∘ i.succAbove) + 2 * nnDist x i := by
  sorry

/-- **G3 (merge).** `L (A ++ B) ≤ L A + L B + 2 |A_i - B_j|` for any `i`, `j` (holds for
singletons by the `L = 0` conventions). -/
theorem euclidTourLength_append_le {a b : ℕ} (A : Fin a → Pt) (B : Fin b → Pt) (i : Fin a)
    (j : Fin b) :
    euclidTourLength (Fin.append A B) ≤
      euclidTourLength A + euclidTourLength B + 2 * euclidDist (A i) (B j) := by
  sorry

/-- **G5 (nearest-neighbour lower bound).** For `n + 2 ≥ 2` points, `∑ᵢ dᵢ ≤ L x`. -/
theorem sum_nnDist_le_euclidTourLength {n : ℕ} (x : Fin (n + 2) → Pt) :
    ∑ i, nnDist x i ≤ euclidTourLength x := by
  sorry

end

end BHHLean
