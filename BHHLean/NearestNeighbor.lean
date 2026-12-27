import BHHLean.Defs

/-!
# Nearest-neighbor tours (Rosenkrantz–Stearns–Lewis)

Skeleton (DRAFT).  Points are `x : Fin n → X` in a pseudo-metric space, start index `s : Fin n`.
The NN order visits `s` first, then repeatedly moves to an unvisited index whose point is nearest to
the current one, ties broken by smallest index.  `nnCost` is the closed tour length including the
closing edge.

Reference: D. J. Rosenkrantz, R. E. Stearns, P. M. Lewis II, "An analysis of several heuristics for
the traveling salesman problem", SIAM J. Comput. 6 (1977) 563–581, Thm 1 and Lemmas 1–2:
`NN ≤ (⌈log₂ n⌉ + 1)/2 · OPT` for metric instances with `n ≥ 2`.
-/

open Classical

namespace BHHLean

noncomputable section

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Next NN vertex from `c` given visited set `S`: among unvisited indices, a nearest one to `x c`,
smallest index among ties.  Returns `c` if everything is visited. -/
def nnNext (x : Fin n → X) (S : Finset (Fin n)) (c : Fin n) : Fin n :=
  let M := Sᶜ.filter fun j => ∀ k ∈ Sᶜ, dist (x c) (x j) ≤ dist (x c) (x k)
  if h : M.Nonempty then M.min' h else c

/-- Visit list after `k` steps (length `min (k+1) n`), starting at `s`. -/
def nnList (x : Fin n → X) (s : Fin n) : ℕ → List (Fin n)
  | 0 => [s]
  | k + 1 =>
    let l := nnList x s k
    l ++ (if l.toFinset = Finset.univ then [] else [nnNext x l.toFinset (l.getLastD s)])

/-- NN visiting order: position `i` ↦ vertex index. -/
def nnOrder (x : Fin n → X) (s : Fin n) (i : Fin n) : Fin n :=
  (nnList x s n).getD i s

/-- Length of the NN edge leaving position `i` (position `n-1` gives the closing edge). -/
def nnEdge (x : Fin n → X) (s : Fin n) (i : Fin n) : ℝ :=
  dist (x (nnOrder x s i)) (x (nnOrder x s (finRotate n i)))

/-- Cost of the NN closed tour started at `s`, including the closing edge. -/
def nnCost (x : Fin n → X) (s : Fin n) : ℝ := ∑ i : Fin n, nnEdge x s i

/-! ## Basic API -/

lemma nnNext_mem_compl (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    nnNext x S c ∈ Sᶜ := by sorry

lemma nnNext_min (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    ∀ k ∈ Sᶜ, dist (x c) (x (nnNext x S c)) ≤ dist (x c) (x k) := by sorry

lemma nnNext_tiebreak (x : Fin n → X) {S : Finset (Fin n)} (c : Fin n) (h : Sᶜ.Nonempty) :
    ∀ k ∈ Sᶜ, dist (x c) (x k) = dist (x c) (x (nnNext x S c)) → nnNext x S c ≤ k := by sorry

lemma nnList_length (x : Fin n → X) (s : Fin n) (k : ℕ) :
    (nnList x s k).length = min (k + 1) n := by sorry

lemma nnList_nodup (x : Fin n → X) (s : Fin n) (k : ℕ) : (nnList x s k).Nodup := by sorry

lemma nnOrder_zero (x : Fin n → X) (s : Fin n) (h : 0 < n) :
    nnOrder x s ⟨0, h⟩ = s := by sorry

/-- The NN order is a bijection (a Hamiltonian cycle). -/
lemma nnOrder_bijective (x : Fin n → X) (s : Fin n) : Function.Bijective (nnOrder x s) := by
  sorry

/-- The NN order as a permutation. -/
def nnPerm (x : Fin n → X) (s : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (nnOrder_bijective x s)

lemma nnCost_eq_cycleLength (x : Fin n → X) (s : Fin n) :
    nnCost x s = cycleLength dist x (nnPerm x s) := rfl

lemma tourLength_le_nnCost (x : Fin n → X) (s : Fin n) : tourLength x ≤ nnCost x s :=
  tourLengthWith_le_cycleLength (fun _ _ => dist_nonneg) x (nnPerm x s)

/-! ## RSL auxiliary lemmas (positions are indices into the NN order) -/

/-- RSL Lemma 1: if position `i` precedes `j`, the NN edge leaving `i` is at most `d(c_i, c_j)`
(`c_j` was still unvisited when `c_i` chose its successor).  Requires `i` not the last position. -/
lemma nnEdge_le_dist (x : Fin n → X) (s : Fin n) {i j : Fin n} (hij : i < j) :
    nnEdge x s i ≤ dist (x (nnOrder x s i)) (x (nnOrder x s j)) := by sorry

/-- The closing edge is at most half the optimal tour (any edge of a tour is ≤ OPT/2). -/
lemma nnEdge_last_le (x : Fin n → X) (s : Fin n) (hn : 2 ≤ n) :
    nnEdge x s ⟨n - 1, by omega⟩ ≤ tourLength x / 2 := by sorry

/-- RSL Lemma 2: for `m` distinct non-last positions `y 0, …, y (m-1)` whose NN edge lengths are
antitone (`ℓ_1 ≥ ⋯ ≥ ℓ_m`), `OPT ≥ 2 Σ_{j=⌈m/2⌉+1}^{m} ℓ_j` (1-indexed). -/
lemma two_mul_sum_nnEdge_le_tourLength (x : Fin n → X) (s : Fin n) {m : ℕ} (y : Fin m → Fin n)
    (hy : Function.Injective y) (hlast : ∀ j, (y j).val + 1 < n)
    (hanti : Antitone fun j => nnEdge x s (y j)) :
    2 * ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => (m + 1) / 2 ≤ j.val),
        nnEdge x s (y j) ≤ tourLength x := by sorry

/-! ## Main theorem -/

/-- Rosenkrantz–Stearns–Lewis (1977): `NN ≤ ½ (⌈log₂ n⌉ + 1) · OPT` for every metric instance,
`n ≥ 2` and every start vertex. -/
theorem nnCost_le (x : Fin n → X) (s : Fin n) (hn : 2 ≤ n) :
    nnCost x s ≤ ((Nat.clog 2 n : ℝ) + 1) / 2 * tourLength x := by sorry

/-- Lower-bound family (RSL, Thm 2): NN can be `Ω(log n)` times worse.  DRAFT: the exact constant
`(1/3) log₂ (n+1) + 4/9` and range of `n` are from memory; verify against the paper. -/
theorem exists_nn_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : MetricSpace X) (x : Fin n → X) (s : Fin n),
      (1 / 3 * Real.logb 2 (n + 1) + 4 / 9) * tourLength x ≤ nnCost x s := by sorry

end

end BHHLean
