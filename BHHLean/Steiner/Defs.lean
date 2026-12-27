import BHHLean.Steiner.Mst
import BHHLean.NNTail

/-!
# Steiner, step 2: the Steiner functional and its elementary properties (S1 §1, §3)

SKELETON S.  For terminals `x : ι → Pt` (`ι` finite),
`steinerOn x = inf over (m, y : Fin m → Pt) of mstOn (x ⊔ y)` (`x ⊔ y = Sum.elim x y`):
Steiner points are FREE extra vertices of the spanning tree, `m` unbounded.  This is the Steiner
minimal tree length (a planar straight-line tree through `x` with extra vertices `y` has length
`≥ mstOn (x ⊔ y)`, and `mstOn (x ⊔ y)` is itself such a tree).  Attainment (Gilbert–Pollak,
`m ≤ n-2`) is NEVER used: every property is "for every `(m, y)` …, then take the inf"
(`le_ciInf`, `ciInf_le`).  `steinerLen` is the `Fin n` case (the name `S` is taken by finsets in
`Stratify`/`CellSubadd`, S1 pitfall 6).

Doc labels: L0 (`steinerOn_nonneg`, `steinerOn_le_mstOn`, small cases), S1 (`steinerOn_comp_le`),
S2 (`steinerLen_le_succAbove_add`), S3 (`steinerOn_sumElim_le`), S4 (`steinerOn_smul`,
`steinerOn_translate`), S5 (tour sandwich).  LR for `S` is `steinerOn_comp_equiv`.
-/

open MeasureTheory

namespace BHHLean

namespace Steiner

noncomputable section

/-- **Steiner minimal tree length** of the terminals `x : ι → Pt`: the infimum, over all finite
families `y : Fin m → Pt` of extra (Steiner) points, of the MST weight of `x ⊔ y` (S1 §1). -/
def steinerOn {ι : Type*} [Fintype ι] (x : ι → Pt) : ℝ :=
  ⨅ p : (Σ m : ℕ, Fin m → Pt), mstOn (Sum.elim x p.2)

/-- Steiner tree length of `n` points in the plane. -/
def steinerLen {n : ℕ} (x : Fin n → Pt) : ℝ := steinerOn x

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### L0: well-definedness -/

theorem bddBelow_steinerOn (x : ι → Pt) :
    BddBelow (Set.range fun p : (Σ m : ℕ, Fin m → Pt) => mstOn (Sum.elim x p.2)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact mstOn_nonneg _⟩

/-- `S ≥ 0`. -/
theorem steinerOn_nonneg (x : ι → Pt) : 0 ≤ steinerOn x :=
  Real.iInf_nonneg fun p => mstOn_nonneg _

/-- `(m, y) = (0, ∅)` gives `S x ≤ T x`. -/
theorem steinerOn_le_mstOn (x : ι → Pt) : steinerOn x ≤ mstOn x := by
  have h : mstOn (Sum.elim x (fun i : Fin 0 => (default : Pt)))
      = mstOn x := by
    have := mstOn_comp_equiv (Equiv.sumEmpty ι (Fin 0)) x
    rw [← this]
    congr 1
    funext s
    cases s with
    | inl a => rfl
    | inr b => exact b.elim0
  calc steinerOn x ≤ mstOn (Sum.elim x (fun i : Fin 0 => (default : Pt))) :=
        ciInf_le (bddBelow_steinerOn x) (⟨0, fun i => default⟩ : Σ m : ℕ, Fin m → Pt)
    _ = mstOn x := h

/-- Any Steiner data indexed by an arbitrary finite type `κ` gives an upper bound
(reindex `κ ≃ Fin m`, LR). -/
theorem steinerOn_le_mstOn_sumElim (x : ι → Pt) (y : κ → Pt) :
    steinerOn x ≤ mstOn (Sum.elim x y) := by
  have e := Fintype.equivFin κ
  calc steinerOn x ≤ mstOn (Sum.elim x (y ∘ e.symm)) :=
        ciInf_le (bddBelow_steinerOn x) (⟨Fintype.card κ, y ∘ e.symm⟩ : Σ m : ℕ, Fin m → Pt)
    _ = mstOn (Sum.elim x y) := by
        have := mstOn_comp_equiv (Equiv.sumCongr (Equiv.refl ι) e) (Sum.elim x (y ∘ e.symm))
        rw [← this]
        congr 1
        funext s
        cases s <;> simp

/-- Greatest-lower-bound principle: a bound valid for EVERY Steiner family bounds `S`
(`le_ciInf`; the index type is nonempty and bounded below by `0`). -/
theorem le_steinerOn {x : ι → Pt} {c : ℝ}
    (h : ∀ (m : ℕ) (y : Fin m → Pt), c ≤ mstOn (Sum.elim x y)) : c ≤ steinerOn x :=
  le_ciInf fun p => h p.1 p.2

/-- `S = 0` for an empty terminal set. -/
theorem steinerOn_isEmpty [IsEmpty ι] (x : ι → Pt) : steinerOn x = 0 :=
  le_antisymm ((steinerOn_le_mstOn x).trans (mstOn_isEmpty x).le) (steinerOn_nonneg x)

/-- `S = 0` for at most one terminal (conventions `a 0 = a 1 = 0`): `S ≤ T = 0`. -/
theorem steinerOn_eq_zero_of_card_le_one (h : Fintype.card ι ≤ 1) (x : ι → Pt) :
    steinerOn x = 0 :=
  le_antisymm ((steinerOn_le_mstOn x).trans (mstOn_eq_zero_of_card_le_one h x).le)
    (steinerOn_nonneg x)

theorem steinerLen_nonneg {n : ℕ} (x : Fin n → Pt) : 0 ≤ steinerLen x := steinerOn_nonneg x

theorem steinerLen_fin_zero (x : Fin 0 → Pt) : steinerLen x = 0 :=
  steinerOn_eq_zero_of_card_le_one (by simp) x

theorem steinerLen_fin_one (x : Fin 1 → Pt) : steinerLen x = 0 :=
  steinerOn_eq_zero_of_card_le_one (by simp) x

/-! ### LR, S1, S3, S4 for general finite index types -/

/-- **LR for `S`.** `S (x ∘ e) = S x` for a bijection `e : ι ≃ κ`
(`(m, y) ↦ (m, y)`, `mstOn_comp_equiv` for `Sum.map e id`). -/
theorem steinerOn_comp_equiv (e : ι ≃ κ) (x : κ → Pt) : steinerOn (x ∘ e) = steinerOn x := by
  unfold steinerOn
  congr 1
  funext p
  rw [← mstOn_comp_equiv (Equiv.sumCongr e (Equiv.refl (Fin p.1))) (Sum.elim x p.2)]
  congr 1
  funext s
  cases s <;> rfl

/-- **S1 (monotone, G1).** `S (x ∘ f) ≤ S x` for injective `f : κ → ι` (sub-tuple).
Deleted terminals become Steiner points: with `D = ι \ range f`, use the Steiner family
`(x|_D, y)`; then `(x ∘ f) ⊔ (x|_D ⊔ y)` re-indexes `x ⊔ y` (LR). -/
theorem steinerOn_comp_le (x : ι → Pt) (f : κ → ι) (hf : Function.Injective f) :
    steinerOn (x ∘ f) ≤ steinerOn x := by
  classical
  apply le_steinerOn
  intro m y
  let D := {i : ι // i ∉ Set.range f}
  let B : κ ⊕ D ≃ ι := Equiv.ofBijective (Sum.elim f Subtype.val) (by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg _ (hf h)
      · exact absurd ⟨a, h⟩ b.2
      · exact absurd ⟨b, h.symm⟩ a.2
      · exact congrArg _ (Subtype.ext h)
    · intro i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨k, hk⟩ := hi
        exact ⟨Sum.inl k, hk⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩)
  let G : κ ⊕ (D ⊕ Fin m) ≃ ι ⊕ Fin m :=
    (Equiv.sumAssoc κ D (Fin m)).symm.trans (Equiv.sumCongr B (Equiv.refl _))
  have h1 : steinerOn (x ∘ f) ≤ mstOn (Sum.elim (x ∘ f) (Sum.elim (fun d : D => x d.1) y)) :=
    steinerOn_le_mstOn_sumElim _ _
  have h2 : mstOn (Sum.elim x y ∘ G)
      = mstOn (Sum.elim x y) := mstOn_comp_equiv G _
  have h3 : Sum.elim x y ∘ G = Sum.elim (x ∘ f) (Sum.elim (fun d : D => x d.1) y) := by
    funext s
    rcases s with k | d | j <;> rfl
  rw [h3] at h2
  exact h1.trans h2.le

/-- **S3 (merge, G3 without the factor 2).** `S (A ⊔ B) ≤ S A + S B + |A a - B b|`
(two independent `le_ciInf`, no near-minimiser; LG with the terminal indices). -/
theorem steinerOn_sumElim_le (A : ι → Pt) (B : κ → Pt) (a : ι) (b : κ) :
    steinerOn (Sum.elim A B) ≤ steinerOn A + steinerOn B + euclidDist (A a) (B b) := by
  have key : ∀ (mA : ℕ) (yA : Fin mA → Pt) (mB : ℕ) (yB : Fin mB → Pt),
      steinerOn (Sum.elim A B) ≤
        mstOn (Sum.elim A yA) + mstOn (Sum.elim B yB) + euclidDist (A a) (B b) := by
    intro mA yA mB yB
    let G : (ι ⊕ κ) ⊕ (Fin mA ⊕ Fin mB) ≃ (ι ⊕ Fin mA) ⊕ (κ ⊕ Fin mB) :=
      Equiv.sumSumSumComm ι κ (Fin mA) (Fin mB)
    have h1 := steinerOn_le_mstOn_sumElim (Sum.elim A B) (Sum.elim yA yB)
    have h2 := mstOn_comp_equiv G (Sum.elim (Sum.elim A yA) (Sum.elim B yB))
    have h3 : Sum.elim (Sum.elim A yA) (Sum.elim B yB) ∘ G
        = Sum.elim (Sum.elim A B) (Sum.elim yA yB) := by
      funext s
      rcases s with (i | k) | (i | k) <;> rfl
    rw [h3] at h2
    have h4 := mstOn_sumElim_le_merge (Sum.elim A yA) (Sum.elim B yB) (Sum.inl a) (Sum.inl b)
    simp only [Sum.elim_inl] at h4
    linarith
  have hA : ∀ (mA : ℕ) (yA : Fin mA → Pt),
      steinerOn (Sum.elim A B) - steinerOn B - euclidDist (A a) (B b) ≤ mstOn (Sum.elim A yA) := by
    intro mA yA
    have : steinerOn (Sum.elim A B) - euclidDist (A a) (B b) - mstOn (Sum.elim A yA)
        ≤ steinerOn B :=
      le_steinerOn fun mB yB => by have := key mA yA mB yB; linarith
    linarith
  have hA' : steinerOn (Sum.elim A B) - steinerOn B - euclidDist (A a) (B b) ≤ steinerOn A :=
    le_steinerOn hA
  linarith

/-- **S4 (scaling).** `S (s • x) = s * S x` for `s > 0` (`(m, y) ↦ (m, s • y)` is a bijection of
Steiner data; do `s` and `1/s`). -/
theorem steinerOn_smul (s : ℝ) (hs : 0 < s) (x : ι → Pt) :
    steinerOn (fun i => s • x i) = s * steinerOn x := by
  have hle : ∀ (t : ℝ), 0 < t → ∀ x : ι → Pt, steinerOn (fun i => t • x i) ≤ t * steinerOn x := by
    intro t ht x
    have : steinerOn (fun i => t • x i) * t⁻¹ ≤ steinerOn x := by
      apply le_steinerOn
      intro m y
      have h1 := steinerOn_le_mstOn_sumElim (fun i => t • x i) (fun j : Fin m => t • y j)
      have h2 : Sum.elim (fun i => t • x i) (fun j : Fin m => t • y j)
          = fun i => t • Sum.elim x y i := by
        funext s; cases s <;> rfl
      rw [h2, mstOn_smul t ht.le] at h1
      calc steinerOn (fun i => t • x i) * t⁻¹ ≤ (t * mstOn (Sum.elim x y)) * t⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 ht.le)
        _ = mstOn (Sum.elim x y) := by field_simp
    calc steinerOn (fun i => t • x i) = (steinerOn (fun i => t • x i) * t⁻¹) * t := by
          field_simp
      _ ≤ steinerOn x * t := mul_le_mul_of_nonneg_right this ht.le
      _ = t * steinerOn x := mul_comm _ _
  apply le_antisymm (hle s hs x)
  have h := hle s⁻¹ (inv_pos.2 hs) (fun i => s • x i)
  have e : (fun i => s⁻¹ • s • x i) = x := by
    funext i; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [e] at h
  calc s * steinerOn x ≤ s * (s⁻¹ * steinerOn (fun i => s • x i)) :=
        mul_le_mul_of_nonneg_left h hs.le
    _ = steinerOn (fun i => s • x i) := by field_simp

/-- **S4 (translation).** `S (x + v) = S x`. -/
theorem steinerOn_translate (v : Pt) (x : ι → Pt) : steinerOn (fun i => x i + v) = steinerOn x := by
  have hle : ∀ (v : Pt) (x : ι → Pt), steinerOn (fun i => x i + v) ≤ steinerOn x := by
    intro v x
    apply le_steinerOn
    intro m y
    have h1 := steinerOn_le_mstOn_sumElim (fun i => x i + v) (fun j : Fin m => y j + v)
    have h2 : Sum.elim (fun i => x i + v) (fun j : Fin m => y j + v)
        = fun i => Sum.elim x y i + v := by
      funext s; cases s <;> rfl
    rw [h2, mstOn_translate] at h1
    exact h1
  apply le_antisymm (hle v x)
  have h := hle (-v) (fun i => x i + v)
  simpa using h

/-! ### S1, S2, S3 for `Fin n`-tuples (interfaces used by growth, variance, a.s. convergence) -/

/-- **S1, `Fin` form.** `S (x ∘ f) ≤ S x` for injective `f : Fin m → Fin n` (cf.
`euclidTourLength_comp_le`). -/
theorem steinerLen_comp_le {m n : ℕ} (x : Fin n → Pt) (f : Fin m → Fin n)
    (hf : Function.Injective f) : steinerLen (x ∘ f) ≤ steinerLen x :=
  steinerOn_comp_le x f hf

/-- S1, removal form. -/
theorem steinerLen_succAbove_le {n : ℕ} (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) :
    steinerLen (x ∘ i.succAbove) ≤ steinerLen x :=
  steinerLen_comp_le x _ Fin.succAbove_right_injective

/-- **S2 (insertion, G2' with constant `1`).** For `n ≥ 1` other terminals,
`S x ≤ S x_{-i} + d (x i; x_{-i})` (for any `(m, y)`: `S (x_{-i}, x i) ≤ T ((x_{-i} ⊔ y), x i)`
`≤ T (x_{-i} ⊔ y) + |x i - x_{j*}|` by LM with `κ = Unit`, `j*` the nearest terminal; inf over
`(m, y)`).  TSP has the constant `2`. -/
theorem steinerLen_le_succAbove_add {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → Pt) (i : Fin (n + 1)) :
    steinerLen x ≤ steinerLen (x ∘ i.succAbove) + nnDist x i := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, hj⟩ := exists_nnDistTo_eq (x i) (x ∘ i.succAbove)
  have hd : nnDist x i = euclidDist (x i) (x (i.succAbove j)) := hj
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    Equiv.ofBijective (Sum.elim i.succAbove (fun _ => i)) (by
      constructor
      · rintro (a | a) (b | b) h
        · exact congrArg _ (Fin.succAbove_right_injective h)
        · exact absurd h (Fin.succAbove_ne i a)
        · exact absurd h.symm (Fin.succAbove_ne i b)
        · rfl
      · intro k
        by_cases hk : k = i
        · exact ⟨Sum.inr (), hk.symm⟩
        · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hk
          exact ⟨Sum.inl z, hz⟩)
  have h1 : steinerOn (x ∘ e) = steinerOn x := steinerOn_comp_equiv e x
  have h2 : x ∘ e = Sum.elim (x ∘ i.succAbove) (fun _ : Unit => x i) := by
    funext s; cases s <;> rfl
  have h3 := steinerOn_sumElim_le (x ∘ i.succAbove) (fun _ : Unit => x i) j ()
  have h4 : steinerOn (fun _ : Unit => x i) = 0 :=
    steinerOn_eq_zero_of_card_le_one (by simp) _
  rw [← h2, h1, h4] at h3
  unfold steinerLen
  rw [hd, euclidDist_comm]
  simpa using h3

/-- **S3, `Fin.append` form** (reindex `Fin (a+b) ≃ Fin a ⊕ Fin b` and `steinerOn_sumElim_le`). -/
theorem steinerLen_append_le {a b : ℕ} (A : Fin a → Pt) (B : Fin b → Pt) (i : Fin a) (j : Fin b) :
    steinerLen (Fin.append A B) ≤ steinerLen A + steinerLen B + euclidDist (A i) (B j) := by
  have h := steinerOn_sumElim_le A B i j
  have e : Fin.append A B = Sum.elim A B ∘ (finSumFinEquiv (m := a) (n := b)).symm := by
    funext k
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp
  have h2 : steinerOn (Fin.append A B) = steinerOn (Sum.elim A B) := by
    rw [e]; exact steinerOn_comp_equiv _ _
  unfold steinerLen
  rw [h2]; exact h

/-! ### S5: tour sandwich -/

/-- **S5 (upper).** `S x ≤ OPT x` (`OPT = euclidTourLength`): `S ≤ T ≤ OPT` (T1). -/
theorem steinerLen_le_euclidTourLength {n : ℕ} (x : Fin n → Pt) :
    steinerLen x ≤ euclidTourLength x := by
  by_cases hn : 2 ≤ n
  · calc steinerLen x ≤ mstOn x := steinerOn_le_mstOn x
      _ ≤ euclidTourLengthOn x := mstOn_le_euclidTourLengthOn (by simpa using hn) x
      _ = euclidTourLength x := euclidTourLengthOn_fin x
  · have h0 : steinerLen x = 0 := steinerOn_eq_zero_of_card_le_one (by simp; omega) x
    rw [h0]
    exact euclidTourLength_nonneg x

/-- **S5 (lower).** `OPT x ≤ 2 S x` (corrects the scout's `OPT/4`).  For every `(m, y)`, with
`N = n + m`: `OPT x ≤ OPT (x ⊔ y) ≤ 2 T (x ⊔ y)` (tour monotonicity, T3); inf over `(m, y)`.
Trivial for `n ≤ 1` (`OPT = 0`). -/
theorem euclidTourLength_le_two_mul_steinerLen {n : ℕ} (x : Fin n → Pt) :
    euclidTourLength x ≤ 2 * steinerLen x := by
  by_cases hn : 2 ≤ n
  · have : euclidTourLength x / 2 ≤ steinerOn x := by
      apply le_steinerOn
      intro m y
      have hc : 2 ≤ Fintype.card (Fin n ⊕ Fin m) := by simpa using Nat.le_add_right_of_le hn
      have h1 := euclidTourLengthOn_le_two_mul_mstOn hc (Sum.elim x y)
      let z : Fin (n + m) → Pt := Fin.append x y
      have e : Sum.elim x y = z ∘ (finSumFinEquiv (m := n) (n := m)) := by
        funext s
        cases s with
        | inl a => simp [z]
        | inr a => simp [z]
      have h2 : euclidTourLengthOn (Sum.elim x y) = euclidTourLength z := by
        rw [e, euclidTourLengthOn_comp_equiv, euclidTourLengthOn_fin]
      have h3 : euclidTourLength (z ∘ Fin.castAdd m) ≤ euclidTourLength z :=
        euclidTourLength_comp_le z _ (Fin.castAdd_injective n m)
      have h4 : z ∘ Fin.castAdd m = x := by funext k; simp [z]
      rw [h4] at h3
      rw [h2] at h1
      linarith
    unfold steinerLen
    linarith
  · have h0 : n = 0 ∨ n = 1 := by omega
    have : euclidTourLength x = 0 := by
      rcases h0 with rfl | rfl
      · exact euclidTourLength_fin_zero x
      · exact euclidTourLength_fin_one x
    rw [this]; exact mul_nonneg (by norm_num) (steinerLen_nonneg x)

/-- Sanity check (non-vacuity of the definition): two terminals give exactly their distance
(`≤` from `S ≤ T`, `T (2 points) = d`; `≥` from the tour sandwich `L = 2 d ≤ 2 S`). -/
theorem steinerLen_two (x : Fin 2 → Pt) : steinerLen x = euclidDist (x 0) (x 1) := by
  apply le_antisymm
  · have h := steinerOn_sumElim_le (fun _ : Fin 1 => x 0) (fun _ : Fin 1 => x 1) 0 0
    have e : x = Sum.elim (fun _ : Fin 1 => x 0) (fun _ : Fin 1 => x 1)
        ∘ (finSumFinEquiv (m := 1) (n := 1)).symm := by
      funext k; fin_cases k <;> rfl
    have h0 : ∀ (c : Pt), steinerOn (fun _ : Fin 1 => c) = 0 := fun c =>
      steinerOn_eq_zero_of_card_le_one (by simp) _
    have h2 : steinerOn x = steinerOn (Sum.elim (fun _ : Fin 1 => x 0) (fun _ : Fin 1 => x 1)) := by
      conv_lhs => rw [e]
      exact steinerOn_comp_equiv _ _
    unfold steinerLen
    rw [h2]
    simpa [h0] using h
  · have h := euclidTourLength_le_two_mul_steinerLen x
    rw [euclidTourLength_fin_two] at h
    linarith


/-- Trivial bound `S ≤ n √2` on the unit square (from `S ≤ OPT` and `OPT ≤ n √2`). -/
theorem steinerLen_le_mul_sqrt_two {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    steinerLen x ≤ n * Real.sqrt 2 :=
  (steinerLen_le_euclidTourLength x).trans (euclidTourLength_le_mul_sqrt_two x hx)

/-- Strip bound `S ≤ 4 √n + 4` on the unit square (from `S ≤ OPT`; needed for `β_S ≤ 4`). -/
theorem steinerLen_unitSquare_le {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    steinerLen x ≤ 4 * Real.sqrt (n : ℝ) + 4 :=
  (steinerLen_le_euclidTourLength x).trans (euclidTourLength_unitSquare_le x hx)

end

end Steiner

end BHHLean
