import BHHLean.ClarkEvans.Cone

/-!
# Clark–Evans, deletion lemma L2 (C1 §2.2, §4 `Delete`)

**Not** `|Δ| ≤ 7 dⱼ` (false: C1 top, 647/3000 random counterexamples; mutual nearest pairs).
Correct: `|N(x) - N(x₋ⱼ)| ≤ (K-2) dⱼ + Dⱼ ≤ (K-1) Dⱼ` with `Dⱼ = d₂(xⱼ; x₋ⱼ)`; Lean `K = 8`
(from `cone_card_le`), so `6 dⱼ + Dⱼ ≤ 7 Dⱼ`.  Holds for ALL `x` (ties and coincident points allowed,
Case A of C1 §2.2).  Needs `n ≥ 3` points (so `x₋ⱼ` has `≥ 2` points).
-/

namespace BHHLean

noncomputable section


/-! ### Helpers for `nnSum_sub_le` -/

/-- the `i`-th term of `nnSum`. -/
def eTerm {k : ℕ} (y : Fin k → Pt) (i : Fin k) : ℝ :=
  ⨅ b : {b : Fin k // b ≠ i}, euclidDist (y i) (y b)

lemma nonempty_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Nonempty {b : Fin k // b ≠ i} := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨b, hb⟩ := exists_ne i
  exact ⟨⟨b, hb⟩⟩

lemma eTerm_nonneg {k : ℕ} (y : Fin k → Pt) (i : Fin k) : 0 ≤ eTerm y i :=
  Real.iInf_nonneg fun _ => euclidDist_nonneg _ _

lemma eTerm_le {k : ℕ} (y : Fin k → Pt) (i b : Fin k) (h : b ≠ i) :
    eTerm y i ≤ euclidDist (y i) (y b) :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact euclidDist_nonneg _ _⟩ (⟨b, h⟩ : {b : Fin k // b ≠ i})

lemma le_eTerm {k : ℕ} (hk : 2 ≤ k) (y : Fin k → Pt) (i : Fin k) (c : ℝ)
    (h : ∀ b, b ≠ i → c ≤ euclidDist (y i) (y b)) : c ≤ eTerm y i := by
  have := nonempty_ne hk i
  exact le_ciInf fun b => h b.1 b.2

lemma eTerm_succAbove {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → Pt) (j : Fin (n + 1))
    (i : Fin n) :
    eTerm x (j.succAbove i) =
      min (euclidDist (x j) (x (j.succAbove i))) (eTerm (x ∘ j.succAbove) i) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [euclidDist_comm]
      exact eTerm_le x _ j (Fin.succAbove_ne j i).symm
    · refine le_eTerm hn _ i _ fun b hb => ?_
      exact eTerm_le x _ (j.succAbove b) fun h => hb (Fin.succAbove_right_injective h)
  · refine le_eTerm (by omega) x _ _ fun m hm => ?_
    by_cases hmj : m = j
    · subst hmj
      rw [euclidDist_comm]; exact min_le_left _ _
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hmj
      refine (min_le_right _ _).trans (eTerm_le (x ∘ j.succAbove) i b ?_)
      intro h; exact hm (by rw [h])

lemma eTerm_self {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → Pt) (j : Fin (n + 1)) :
    eTerm x j = nnDistTo (x j) (x ∘ j.succAbove) := by
  apply le_antisymm
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact le_ciInf fun b => eTerm_le x j (j.succAbove b) (Fin.succAbove_ne j b)
  · refine le_eTerm (by omega) x j _ fun m hm => ?_
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hm
    exact nnDistTo_le _ _ b

/-- `nnSum` of a point set minus `nnSum` of the others, as `dⱼ - ∑ tᵢ`. -/
lemma nnSum_sub_eq {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → Pt) (j : Fin (n + 1)) :
    nnSum x - nnSum (x ∘ j.succAbove) =
      nnDistTo (x j) (x ∘ j.succAbove) -
        ∑ i : Fin n, (eTerm (x ∘ j.succAbove) i -
          min (euclidDist (x j) (x (j.succAbove i))) (eTerm (x ∘ j.succAbove) i)) := by
  have h1 : nnSum x = ∑ i, eTerm x i := rfl
  have h2 : nnSum (x ∘ j.succAbove) = ∑ i, eTerm (x ∘ j.succAbove) i := rfl
  rw [h1, h2, Fin.sum_univ_succAbove _ j, eTerm_self hn, Finset.sum_sub_distrib]
  simp_rw [eTerm_succAbove hn]
  ring

/-- The bound on the number of `i` with `a_i < e_i` and `a_i > 0`. -/
lemma card_pos_le {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → Pt) (j : Fin (n + 1))
    (P : Finset (Fin n))
    (hP : ∀ i ∈ P, 0 < euclidDist (x j) (x (j.succAbove i)) ∧
      euclidDist (x j) (x (j.succAbove i)) < eTerm (x ∘ j.succAbove) i) :
    P.card ≤ 8 := by
  classical
  calc P.card ≤ (coneSet x j).card := by
        refine Finset.card_le_card_of_injOn j.succAbove (fun i hi => ?_)
          (fun a _ b _ h => Fin.succAbove_right_injective h)
        obtain ⟨h0, h1⟩ := hP i hi
        rw [Finset.mem_coe]
        unfold coneSet
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.succAbove_ne j i, by rwa [euclidDist_comm], fun m hm hmj => ?_⟩
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hmj
        rw [euclidDist_comm]
        refine h1.le.trans (eTerm_le (x ∘ j.succAbove) i b ?_)
        intro h; exact hm (by rw [h])
    _ ≤ 8 := cone_card_le x j

/-- **L2 (deletion).** `n + 1 ≥ 3` points, delete `xⱼ`: `|N(x) - N(x₋ⱼ)| ≤ 6 dⱼ + Dⱼ`.
Proof (C1 §2.2): `Δ = dⱼ - ∑_{i∈P}(eᵢ - dᵢ)`, `P ⊆ Q` unless a coincident point (Case A);
nearest neighbour `m₀` of `j` and `m'` realising `Dⱼ` bound the `P`-terms. Hard part of Track C:
`iInf`/`min'` case analysis. -/
theorem nnSum_sub_le {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → Pt) (j : Fin (n + 1)) :
    |nnSum x - nnSum (x ∘ j.succAbove)| ≤
      6 * nnDist x j + nn2To (x j) (x ∘ j.succAbove) := by
  classical
  have hNZ : NeZero n := ⟨by omega⟩
  rw [nnSum_sub_eq hn]
  have hdn : nnDist x j = nnDistTo (x j) (x ∘ j.succAbove) := rfl
  rw [hdn]
  set y : Fin n → Pt := x ∘ j.succAbove with hy
  set dj := nnDistTo (x j) y with hdj
  set D := nn2To (x j) y with hD
  set a : Fin n → ℝ := fun i => euclidDist (x j) (y i) with ha
  set e : Fin n → ℝ := fun i => eTerm y i with he
  set t : Fin n → ℝ := fun i => e i - min (a i) (e i) with ht
  have ha0 : ∀ i, 0 ≤ a i := fun i => euclidDist_nonneg _ _
  have he0 : ∀ i, 0 ≤ e i := fun i => eTerm_nonneg _ _
  have ht0 : ∀ i, 0 ≤ t i := fun i => sub_nonneg.2 (min_le_right _ _)
  have hdj0 : 0 ≤ dj := nnDistTo_nonneg _ _
  have hdja : ∀ i, dj ≤ a i := fun i => nnDistTo_le _ _ i
  have hD0 : 0 ≤ D := nn2To_nonneg _ _
  have hDge : ∀ i : Fin n, (⨅ b : {b : Fin n // b ≠ i}, euclidDist (x j) (y b)) ≤ D :=
    fun i => le_ciSup (f := fun i : Fin n => ⨅ b : {b : Fin n // b ≠ i}, euclidDist (x j) (y b))
      (Set.finite_range _).bddAbove i
  have tri : ∀ p q, euclidDist (y p) (y q) ≤ a p + a q := by
    intro p q
    have := euclidDist_triangle (y p) (x j) (y q)
    rw [euclidDist_comm (y p) (x j)] at this
    exact this
  have hsum : ∑ i, t i ≤ 7 * dj + D := by
    by_cases hA : ∃ i0, 0 < t i0 ∧ a i0 = 0
    · obtain ⟨i0, hi0, ha0'⟩ := hA
      have hdj_eq : dj = 0 := le_antisymm (ha0' ▸ hdja i0) hdj0
      have hother : ∀ i, i ≠ i0 → t i = 0 := by
        intro i hi
        have h1 : e i ≤ a i := by
          have := (eTerm_le y i i0 hi.symm).trans (tri i i0)
          show eTerm y i ≤ a i
          linarith
        have : min (a i) (e i) = e i := min_eq_right h1
        simp only [ht, this, sub_self]
      have hmin0 : 0 ≤ min (a i0) (e i0) := le_min (ha0 _) (he0 _)
      have hei0 : e i0 ≤ D := by
        refine le_trans ?_ (hDge i0)
        have := nonempty_ne (k := n) hn i0
        refine le_ciInf fun b => ?_
        have h := (eTerm_le y i0 b.1 b.2).trans (tri i0 b.1)
        show eTerm y i0 ≤ a b.1
        linarith
      rw [Finset.sum_eq_single i0 (fun i _ hi => hother i hi) (by simp)]
      have : t i0 ≤ e i0 := by simp only [ht]; linarith
      linarith
    · push Not at hA
      -- nearest neighbour and second neighbour
      obtain ⟨m0, hm0⟩ := exists_nnDistTo_eq (x j) y
      have hm0' : dj = a m0 := hm0
      have hne : Nonempty {b : Fin n // b ≠ m0} := nonempty_ne hn m0
      obtain ⟨b', hb'⟩ := exists_eq_ciInf_of_finite
        (f := fun b : {b : Fin n // b ≠ m0} => euclidDist (x j) (y b))
      have hMD : a b'.1 ≤ D := by
        have := hDge m0
        rw [← hb'] at this
        exact this
      have hdjD : dj ≤ D := (hdja b'.1).trans hMD
      set P : Finset (Fin n) := Finset.univ.filter fun i => 0 < t i with hP
      have hlt : ∀ i, 0 < t i → a i < e i := by
        intro i hi
        by_contra hc
        push Not at hc
        have : min (a i) (e i) = e i := min_eq_right hc
        simp only [ht, this, sub_self] at hi
        exact lt_irrefl _ hi
      have hPmem : ∀ i ∈ P, 0 < a i ∧ a i < e i := by
        intro i hi
        have hi' : 0 < t i := (Finset.mem_filter.1 hi).2
        exact ⟨lt_of_le_of_ne (ha0 i) (Ne.symm (hA i hi')), hlt i hi'⟩
      have hcard : P.card ≤ 8 := card_pos_le hn x j P hPmem
      have hsumP : ∑ i, t i = ∑ i ∈ P, t i :=
        (Finset.sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne (ht0 i) (Ne.symm hi))).symm
      have hti : ∀ i, i ≠ m0 → t i ≤ dj := by
        intro i hi
        have h1 : e i ≤ a i + dj := by
          have := (eTerm_le y i m0 hi.symm).trans (tri i m0)
          rw [hm0']
          exact this
        simp only [ht]
        rcases le_total (a i) (e i) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have htm : t m0 ≤ D := by
        have h1 : e m0 ≤ a m0 + a b'.1 := (eTerm_le y m0 b'.1 b'.2).trans (tri m0 b'.1)
        have : t m0 ≤ a b'.1 := by
          simp only [ht]
          rcases le_total (a m0) (e m0) with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith [ha0 b'.1]
        linarith
      rw [hsumP]
      by_cases hm : m0 ∈ P
      · rw [← Finset.add_sum_erase P t hm]
        have h1 : ∑ i ∈ P.erase m0, t i ≤ (P.erase m0).card • dj :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi => hti i (Finset.ne_of_mem_erase hi)
        have h2 : (P.erase m0).card ≤ 7 := by
          rw [Finset.card_erase_of_mem hm]; omega
        have h3 : (((P.erase m0).card : ℕ) : ℝ) ≤ 7 := by exact_mod_cast h2
        rw [nsmul_eq_mul] at h1
        nlinarith
      · have h1 : ∑ i ∈ P, t i ≤ P.card • dj :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            hti i (fun h => hm (h ▸ hi))
        have h3 : ((P.card : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hcard
        rw [nsmul_eq_mul] at h1
        nlinarith
  have hsum0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht0 i
  show |dj - ∑ i, t i| ≤ 6 * dj + D
  rw [abs_le]
  constructor <;> linarith

/-- Corollary used by the variance and a.s. steps: `|Δⱼ| ≤ 7 Dⱼ`. -/
theorem nnSum_sub_le_seven {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → Pt) (j : Fin (n + 1)) :
    |nnSum x - nnSum (x ∘ j.succAbove)| ≤ 7 * nn2To (x j) (x ∘ j.succAbove) := by
  have h1 := nnSum_sub_le hn x j
  have h2 : nnDist x j ≤ nn2To (x j) (x ∘ j.succAbove) :=
    nnDistTo_le_nn2To hn _ _
  linarith

/-- Incremental form for a sequence `y : ℕ → Pt`, `l ≥ 2`: adding the point `y l` to `y₀..y_{l-1}`
changes `N` by at most `7 d₂(y_l; y_{<l})` (C1 §2.5). -/
theorem nnSum_succ_sub_le (y : ℕ → Pt) {l : ℕ} (hl : 2 ≤ l) :
    |nnSum (fun i : Fin (l + 1) => y i) - nnSum (fun i : Fin l => y i)| ≤
      7 * nn2To (y l) (fun i : Fin l => y i) := by
  have h := nnSum_sub_le_seven hl (fun i : Fin (l + 1) => y i) (Fin.last l)
  simpa [Function.comp_def, Fin.succAbove_last] using h

end

end BHHLean
